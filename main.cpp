#include <Geode/Geode.hpp>
#include <Geode/modify/PlayLayer.hpp>
#include <Geode/modify/PauseLayer.hpp>
#include <Geode/modify/CCScheduler.hpp>
#include <Geode/modify/GJBaseGameLayer.hpp>
#include <Geode/ui/Popup.hpp>
#include <Geode/ui/GeodeUI.hpp>
#include <Geode/utils/file.hpp>
#include <Geode/utils/async.hpp>
#include <Geode/ui/Notification.hpp>
#include <Geode/ui/TextInput.hpp>
#include <sstream>
#include <deque>
#include <chrono>
#include <Geode/modify/PlayerObject.hpp>
#include <Geode/utils/file.hpp>
#include <Geode/utils/async.hpp>
#include <filesystem>
#include <fstream>
#include <set>
#include <map>
#include <array>
#include <algorithm>
#include <cmath>
#include <cctype>
#include <limits>
#include <vector>

#ifdef GEODE_IS_ANDROID64
#include <dlfcn.h>
#endif

using namespace geode::prelude;

static bool flag(char const* key) { return Mod::get()->getSettingValue<bool>(key); }
static float rawSpeed() { return static_cast<float>(Mod::get()->getSettingValue<double>("speed")); }
// Each hack reports the game's normal value while its box is unchecked
static float speed() { return flag("speed-on") ? rawSpeed() : 1.f; }
// Physics bypass adapted from Eclipse Menu (src/hacks/Global/TPSBypass.cpp),
// Eclipse Public License 2.0, https://www.eclipse.org/legal/epl-2.0/
// A patch makes GJBaseGameLayer::update read its step count from here.
static uint32_t g_expectedTicks = 1;

static Patch* physicsPatch() {
#ifdef GEODE_IS_ANDROID64
    static Patch* patch = []() -> Patch* {
        auto func = reinterpret_cast<uint8_t*>(dlsym(RTLD_DEFAULT, "_ZN15GJBaseGameLayer6updateEf"));
        if (!func) return nullptr;
        static uint8_t const pattern[] = { 0x0B, 0x19, 0x2B, 0x1E, 0x0F, 0x10, 0x62, 0x1E, 0x00, 0x10, 0x2E, 0x1E };
        auto end = func + 0x500;
        auto found = std::search(func, end, std::begin(pattern), std::end(pattern));
        if (found == end) return nullptr;

        std::vector<uint8_t> bytes;
        auto emit = [&bytes](uint32_t op) {
            for (int i = 0; i < 4; i++) bytes.push_back((op >> (i * 8)) & 0xff);
        };
        auto address = reinterpret_cast<uint64_t>(&g_expectedTicks);
        for (uint32_t part = 0; part < 4; part++) { // mov x9, address
            uint32_t base = part == 0 ? 0xD2800000u : 0xF2800000u;
            emit(base | (part << 21) | (static_cast<uint32_t>((address >> (16 * part)) & 0xffff) << 5) | 9u);
        }
        emit(0xB9400120u); // ldr w0, [x9]
        emit(0x14000000u | ((0x2c - 20) / 4)); // b past the game's own calculation

        auto result = Mod::get()->patch(static_cast<void*>(found), bytes);
        if (!result) return nullptr;
        auto made = result.unwrap();
        (void) made->disable();
        return made;
    }();
    return patch;
#else
    return nullptr;
#endif
}

static bool physicsOn() { return flag("physics-on") && PlayLayer::get() && physicsPatch(); }
static int tps() { return physicsOn() ? static_cast<int>(Mod::get()->getSettingValue<int64_t>("physics")) : 240; }

// ---------- replay ----------
enum class Mode { Off, Record, Play };
struct Input { int tick; int button; bool down; bool p1; float x; float y; double vy; };

// Player state that practice checkpoints don't restore exactly
struct PlayerState { CCPoint pos; float rot = 0; double vy = 0, vx = 0; bool ground = false; };

static PlayerState capture(PlayerObject* p) {
    return { p->getPosition(), p->getRotation(), p->m_yVelocity, p->m_platformerXVelocity, p->m_isOnGround };
}

static void restore(PlayerObject* p, PlayerState const& s) {
    p->setPosition(s.pos);
    p->setRotation(s.rot);
    p->m_yVelocity = s.vy;
    p->m_platformerXVelocity = s.vx;
    p->m_isOnGround = s.ground;
}

static Mode g_mode = Mode::Off;
static std::vector<Input> macro;
static std::string macroLevel;
static bool g_unsaved = false;
static int g_tab = 0;
static size_t nextInput = 0;
static std::string g_selected;       // name of the macro in use
static bool g_continuing = false;    // play the macro, then record after it
static std::vector<Input> g_base;    // the macro as it was before continuing
static bool injecting = false;
static bool resetting = false;

// ---------- click counter ----------
static std::deque<std::chrono::steady_clock::time_point> g_recentClicks;
static int g_totalClicks = 0;
static bool g_holding = false;
static int g_fps = 0; // measured frames per second

static void trackClick(bool down, int button) {
    if (button != static_cast<int>(PlayerButton::Jump)) return;
    g_holding = down;
    if (!down) return;
    ++g_totalClicks;
    g_recentClicks.push_back(std::chrono::steady_clock::now());
}
static bool stepRequested = false;
static bool normalCBS = false; // the game's own click settings for this level
static bool normalCOS = false;

static bool cheating() {
    return flag("nomirror") || flag("hitboxes") || flag("layout") ||
        flag("noclip") || flag("stepper") || speed() != 1.f ||
        tps() != 240 || g_mode != Mode::Off;
}



// Slot 1 keeps the old file name, so earlier replays still load
static void writeInputs(std::ostream& out) {
    out.precision(17);
    for (auto& i : macro) {
        out << i.tick << ' ' << i.button << ' ' << i.down << ' ' << i.p1 << ' '
            << i.x << ' ' << i.y << ' ' << i.vy << '\n';
    }
}

static bool readInputs(std::istream& in) {
    // Parse into a temporary vector so a bad import never destroys the
    // currently loaded macro. Keep limits to reject malformed/oversized data.
    constexpr size_t maxInputs = 1'000'000;
    constexpr float maxCoordinate = 10'000'000.f;
    constexpr double maxVelocity = 1'000'000.0;
    std::vector<Input> parsed;
    Input i{};
    int down = 0;
    int p1 = 0;
    int previousTick = -1;

    while (true) {
        if (!(in >> i.tick)) {
            if (in.eof()) break;
            return false;
        }
        if (!(in >> i.button >> down >> p1 >> i.x >> i.y >> i.vy)) return false;

        if (i.tick < 0 || i.tick < previousTick ||
            i.button < 0 || i.button > 255 ||
            (down != 0 && down != 1) || (p1 != 0 && p1 != 1) ||
            !std::isfinite(i.x) || !std::isfinite(i.y) ||
            !std::isfinite(i.vy) ||
            std::abs(i.x) > maxCoordinate ||
            std::abs(i.y) > maxCoordinate ||
            std::abs(i.vy) > maxVelocity ||
            parsed.size() >= maxInputs) {
            return false;
        }

        i.down = down != 0;
        i.p1 = p1 != 0;
        previousTick = i.tick;
        parsed.push_back(i);
    }

    if (parsed.empty()) return false;
    macro = std::move(parsed);
    return true;
}

static std::string levelKey(GJGameLevel* level) {
    return fmt::format("{}-{}", level->m_levelID.value(), std::string(level->m_levelName));
}

static void note(std::string const& text, bool good) {
    Notification::create(text, good ? NotificationIcon::Success : NotificationIcon::Error)->show();
}

static bool hasMacro(GJGameLevel* level) {
    return !macro.empty() && macroLevel == levelKey(level);
}

// Saving only happens when the Save button is pressed
static std::string safeName(std::string const& text) {
    std::string out;
    for (char c : text) {
        if (std::isalnum(static_cast<unsigned char>(c)) || c == ' ' || c == '-' || c == '_') out += c;
    }
    return out;
}

static std::filesystem::path macroDir(GJGameLevel* level) {
    return std::filesystem::path(Mod::get()->getSaveDir().string()) / "macros" / safeName(levelKey(level));
}

static std::filesystem::path macroFile(GJGameLevel* level, std::string const& name) {
    return macroDir(level) / (name + ".mhr");
}

static std::vector<std::string> listMacros(GJGameLevel* level) {
    std::error_code error;
    auto dir = macroDir(level);
    std::filesystem::create_directories(dir, error);
    // Move macros from the old numbered slots into the list
    auto root = std::filesystem::path(Mod::get()->getSaveDir().string());
    for (int n = 1; n <= 5; n++) {
        auto suffix = n == 1 ? std::string() : fmt::format("-slot{}", n);
        auto old = root / (levelKey(level) + suffix + ".mhr");
        auto target = dir / fmt::format("slot {}.mhr", n);
        if (std::filesystem::exists(old, error) && !std::filesystem::exists(target, error)) {
            std::filesystem::rename(old, target, error);
        }
    }
    std::vector<std::string> names;
    for (auto const& entry : std::filesystem::directory_iterator(dir, error)) {
        if (entry.path().extension() == ".mhr") names.push_back(entry.path().stem().string());
    }
    std::sort(names.begin(), names.end());
    return names;
}

// Buttons still held after all inputs up to a tick
static std::set<std::pair<int, bool>> heldAt(std::vector<Input> const& inputs, int tick) {
    std::set<std::pair<int, bool>> held;
    for (auto const& i : inputs) {
        if (i.tick > tick) break;
        if (i.down) held.insert({ i.button, i.p1 });
        else held.erase({ i.button, i.p1 });
    }
    return held;
}

// Adds the part of another macro that comes after the end of the current one
static bool combine(std::vector<Input> const& other) {
    if (macro.empty()) return false;
    Input end = macro.back();
    size_t first = 0;
    while (first < other.size() && other[first].tick <= end.tick) ++first;
    if (first == other.size()) return false;
    auto mine = heldAt(macro, end.tick);
    auto theirs = heldAt(other, end.tick);
    for (auto const& [button, p1] : mine) {
        if (!theirs.count({ button, p1 })) macro.push_back({ end.tick + 1, button, false, p1, end.x, end.y, end.vy });
    }
    for (auto const& [button, p1] : theirs) {
        if (!mine.count({ button, p1 })) macro.push_back({ end.tick + 1, button, true, p1, end.x, end.y, end.vy });
    }
    macro.insert(macro.end(), other.begin() + first, other.end());
    g_unsaved = true;
    return true;
}

// ---------- menu ----------
class HackPopup : public Popup {
protected:
    PauseLayer* m_pause = nullptr;
    CCLabelBMFont* m_info = nullptr;
    CCLabelBMFont* m_speedText = nullptr;
    std::vector<CCNode*> m_pages[4];
    TextInput* m_name = nullptr;
    CCLabelBMFont* m_rows[3] = {};
    CCNode* m_use[3] = {};
    CCLabelBMFont* m_pageText = nullptr;
    std::string m_pending;   // action waiting for a second tap
    int m_listPage = 0;
    bool m_combining = false;
    int m_page = -1; // -1 means visible on every tab
    bool m_discard = false;

    void track(CCNode* node) {
        if (m_page >= 0) m_pages[m_page].push_back(node);
    }

    static bool bright() { return Mod::get()->getSavedValue<bool>("bright", false); }

    CCLabelBMFont* label(std::string const& text, float x, float y, float scale) {
        auto l = CCLabelBMFont::create(text.c_str(), "bigFont.fnt");
        l->setScale(scale);
        l->setPosition({ x, y });
        m_mainLayer->addChild(l, 2);
        track(l);
        return l;
    }

    void title(char const* text, float x, float y) {
        auto l = CCLabelBMFont::create(text, "goldFont.fnt");
        l->setScale(.65f);
        l->setPosition({ x, y });
        m_mainLayer->addChild(l, 2);
        track(l);
    }

    // Flat colour blocks, no gradient
    void block(float x, float y, float width, float height, ccColor3B c) {
        auto layer = CCLayerColor::create({ c.r, c.g, c.b, 255 }, width, height);
        layer->setPosition({ x, y });
        m_mainLayer->addChild(layer, 1);
    }

    CCNode* button(char const* text, float x, float y, float scale, std::function<void()> action) {
        auto sprite = ButtonSprite::create(text);
        sprite->setScale(scale);
        auto item = CCMenuItemExt::createSpriteExtra(sprite, [action](CCMenuItemSpriteExtra*) { action(); });
        item->setPosition({ x, y });
        m_buttonMenu->addChild(item);
        track(item);
        return item;
    }

    void toggle(char const* name, char const* key, float x, float y) {
        std::string setting = key;
        auto item = CCMenuItemExt::createTogglerWithStandardSprites(.6f, [this, setting](CCMenuItemToggler* t) {
            bool on = !t->isToggled();
            Mod::get()->setSettingValue<bool>(setting, on);
            if (on && setting == "physics-on" && !physicsPatch()) {
                note("Physics bypass can't start on this game version", false);
            }
        });
        item->toggle(flag(key));
        item->setPosition({ x, y });
        m_buttonMenu->addChild(item);
        track(item);
        label(name, x + 17.f, y, .35f)->setAnchorPoint({ 0.f, .5f });
    }

    GJGameLevel* level() { return PlayLayer::get()->m_level; }

    void onSpeed(CCObject* sender) {
        float value = .1f + static_cast<SliderThumb*>(sender)->getValue() * 2.9f;
        double rounded = std::round(value * 10) / 10.0;
        Mod::get()->setSettingValue<double>("speed", rounded);
        m_speedText->setString(fmt::format("{:.1f}x", rounded).c_str());
    }

    bool confirm(std::string const& key, char const* warning) {
        if (m_pending == key) {
            m_pending.clear();
            return true;
        }
        m_pending = key;
        note(warning, false);
        return false;
    }

    void refresh() {
        std::string state = g_mode == Mode::Record ? "Recording" : g_mode == Mode::Play ? "Playing" : "Idle";
        size_t count = hasMacro(level()) ? macro.size() : 0;
        auto info = fmt::format("{} | Actions: {}{}", state, count, count && g_unsaved ? " | Not saved" : "");
        m_info->setString(info.c_str());

        auto names = listMacros(level());
        int pages = std::max(1, static_cast<int>((names.size() + 2) / 3));
        m_listPage = std::clamp(m_listPage, 0, pages - 1);
        for (int i = 0; i < 3; i++) {
            size_t index = m_listPage * 3 + i;
            bool exists = index < names.size();
            std::string text = exists ? names[index] : (index == 0 ? "No saved macros" : "");
            if (exists && names[index] == g_selected) text = "> " + text;
            m_rows[i]->setString(text.c_str());
            m_use[i]->setVisible(exists && g_tab == 2);
        }
        m_pageText->setString(fmt::format("{}/{}", m_listPage + 1, pages).c_str());
    }

    // Tapping a row loads it, or adds it on to the current macro
    void useRow(int row) {
        auto names = listMacros(level());
        size_t index = m_listPage * 3 + row;
        if (index >= names.size()) return;
        auto name = names[index];
        if (!m_combining && g_unsaved && !macro.empty() && !confirm("use" + name, "Not saved! Tap again to discard")) return;
        auto backup = macro;
        std::ifstream in(macroFile(level(), name));
        if (!in || !readInputs(in)) {
            macro = std::move(backup);
            m_combining = false;
            return note("That saved macro is invalid or unreadable", false);
        }
        g_mode = Mode::Off;
        if (m_combining) {
            auto other = macro;
            macro = backup;
            m_combining = false;
            bool added = combine(other);
            note(added ? "Combined. Tap Save to keep it" : "That one ends before yours, nothing to add", added);
        } else {
            macroLevel = levelKey(level());
            g_selected = name;
            g_unsaved = false;
            m_name->setString(name);
        }
        refresh();
    }

    void save() {
        if (!hasMacro(level())) return note("Nothing to save", false);
        auto names = listMacros(level());
        auto name = safeName(m_name->getString());
        for (int n = 1; name.empty(); n++) {
            auto candidate = fmt::format("macro {}", n);
            if (std::find(names.begin(), names.end(), candidate) == names.end()) name = candidate;
        }
        bool exists = std::find(names.begin(), names.end(), name) != names.end();
        if (exists && !confirm("save" + name, "Name taken. Tap Save again to replace")) return;
        std::ofstream out(macroFile(level(), name));
        writeInputs(out);
        out.close();
        if (!out) return note("Could not save the macro", false);
        g_selected = name;
        g_unsaved = false;
        m_name->setString(name);
        note("Saved " + name, true);
        refresh();
    }

    void remove() {
        if (g_selected.empty()) return note("Pick a macro first", false);
        if (!confirm("delete" + g_selected, "Tap Delete again to remove it")) return;
        std::error_code error;
        std::filesystem::remove(macroFile(level(), g_selected), error);
        g_selected.clear();
        g_unsaved = hasMacro(level()); // it now exists only in memory
        m_name->setString("");
        refresh();
    }

    void showTab(int tab) {
        g_tab = tab;
        for (int i = 0; i < 4; i++) {
            for (auto node : m_pages[i]) node->setVisible(i == tab);
        }
        refresh(); // hides the buttons of empty rows
    }

    void startReplay(Mode mode, bool carryOn = false) {
        bool running = carryOn ? g_continuing && g_mode != Mode::Off : g_mode == mode;
        if (running) { // the button reads Stop
            g_mode = Mode::Off;
            g_continuing = false;
            return this->onClose(nullptr);
        }
        if (mode == Mode::Play) {
            if (!hasMacro(level())) return note("Pick or record a macro first", false);
        } else {
            if (g_unsaved && !macro.empty() && !confirm("record", "Not saved! Tap Record again to discard")) return;
            macro.clear();
            macroLevel = levelKey(level());
            g_selected.clear();
            g_unsaved = false;
        }
        g_continuing = carryOn;
        if (carryOn) g_base = macro;
        g_mode = mode;
        // Copy first: closing destroys this popup
        auto pause = m_pause;
        this->onClose(nullptr);
        auto play = PlayLayer::get();
        if (mode == Mode::Play && play->m_isPracticeMode) play->togglePracticeMode(false);
        pause->onRestartFull(nullptr);
    }

    void exportMacro() {
        if (!hasMacro(level())) return note("Pick or record a macro first", false);
        std::ostringstream out;
        writeInputs(out);
        auto data = out.str();
        geode::utils::file::FilePickOptions options;
        auto name = safeName(g_selected.empty() ? "lolbot macro" : g_selected) + ".txt";
        options.defaultPath = asp::fs::Path{ name };
        geode::async::spawn(
            geode::utils::file::pick(geode::utils::file::PickMode::SaveFile, options),
            [data](geode::utils::file::PickResult result) {
                if (result.isErr()) return note("Could not open the file picker", false);
                if (!result.unwrap().has_value()) return; // cancelled
                std::ofstream file(result.unwrap().value().string());
                file << data;
                file.close();
                note(file ? "Macro exported" : "Could not write that file", static_cast<bool>(file));
            }
        );
    }

    void importMacro() {
        Ref<HackPopup> self = this; // the picker answers later
        auto key = levelKey(level());
        geode::async::spawn(
            geode::utils::file::pick(geode::utils::file::PickMode::OpenFile, {}),
            [self, key](geode::utils::file::PickResult result) {
                if (result.isErr()) return note("Could not open the file picker", false);
                if (!result.unwrap().has_value()) return; // cancelled
                auto path = result.unwrap().value().string();
                std::ifstream file(path);
                if (!file) return note("Could not read that file", false);
                auto backup = macro;
                if (!readInputs(file)) {
                    macro = std::move(backup);
                    return note("Clipboard does not contain a valid macro", false);
                }
                g_mode = Mode::Off;
                macroLevel = key;
                g_unsaved = true;
                g_selected.clear();
                if (!self->getParent() || levelKey(self->level()) != key) {
                    return note("Imported, but not saved. Tap Save to keep it", false);
                }
                // Save it straight into this level's macro list, without replacing one
                auto base = safeName(std::filesystem::path(path).stem().string());
                if (base.empty()) base = "imported";
                auto name = base;
                std::error_code error;
                for (int n = 2; std::filesystem::exists(macroFile(self->level(), name), error); n++) {
                    name = fmt::format("{} {}", base, n);
                }
                std::filesystem::create_directories(macroDir(self->level()), error);
                std::ofstream saved(macroFile(self->level(), name));
                writeInputs(saved);
                saved.close();
                if (!saved) return note("Imported, but saving failed. Tap Save", false);
                g_selected = name;
                g_unsaved = false;
                note("Imported and saved as " + name, true);
                if (self->getParent()) {
                    self->m_name->setString(g_selected);
                    self->refresh();
                }
            }
        );
    }

    bool init(PauseLayer* pause) {
        if (!Popup::init(460.f, 290.f)) return false;
        m_pause = pause;
        m_bgSprite->setVisible(false);
        bool light = bright();
        ccColor3B back = light ? ccColor3B { 225, 227, 235 } : ccColor3B { 24, 24, 30 };
        ccColor3B card = light ? ccColor3B { 165, 170, 190 } : ccColor3B { 44, 44, 56 };
        block(0.f, 0.f, 460.f, 290.f, back);
        block(10.f, 150.f, 215.f, 130.f, card);  // macro
        block(10.f, 10.f, 215.f, 132.f, card);   // bypass
        block(235.f, 10.f, 215.f, 270.f, card);  // paged settings
        m_buttonMenu->setZOrder(3); // keep buttons above the colour blocks

        m_page = -1; // left side is always visible
        title("Macro", 117.f, 265.f);
        m_info = label("", 117.f, 246.f, .28f);
        bool carrying = g_continuing && g_mode != Mode::Off;
        button(g_mode == Mode::Record && !carrying ? "Stop" : "Record", 60.f, 220.f, .65f, [this] { startReplay(Mode::Record); });
        button(g_mode == Mode::Play && !carrying ? "Stop" : "Play", 175.f, 220.f, .65f, [this] { startReplay(Mode::Play); });
        button(carrying ? "Stop" : "Continue", 117.f, 193.f, .5f, [this] { startReplay(Mode::Play, true); });
        button("Save", 50.f, 166.f, .55f, [this] { save(); });
        button("Load", 117.f, 166.f, .55f, [this] { showTab(2); });
        button("Delete", 185.f, 166.f, .55f, [this] { remove(); });

        title("Bypass", 117.f, 128.f);
        toggle("Physics", "physics-on", 28.f, 102.f);
        auto input = TextInput::create(110.f, "TPS");
        input->setCommonFilter(CommonFilter::Uint);
        input->setString(fmt::format("{}", Mod::get()->getSettingValue<int64_t>("physics")));
        input->setScale(.7f);
        input->setPosition({ 175.f, 102.f });
        input->setCallback([](std::string const& text) {
            int value = geode::utils::numFromString<int>(text).unwrapOr(-1);
            if (value >= 60) Mod::get()->setSettingValue<int64_t>("physics", std::min(value, 100000));
        });
        m_mainLayer->addChild(input, 2);
        toggle("Speed", "speed-on", 28.f, 72.f);
        m_speedText = label(fmt::format("{:.1f}x", rawSpeed()), 190.f, 72.f, .4f);
        auto slider = Slider::create(this, menu_selector(HackPopup::onSpeed), .6f);
        slider->setValue((rawSpeed() - .1f) / 2.9f);
        slider->setPosition({ 117.f, 50.f });
        m_mainLayer->addChild(slider, 2);
        button(light ? "Dark theme" : "Bright theme", 117.f, 26.f, .45f, [this, light] {
            Mod::get()->setSavedValue<bool>("bright", !light);
            auto pause = m_pause; // closing destroys this popup
            this->onClose(nullptr);
            if (auto popup = HackPopup::create(pause)) popup->show();
        });

        button("<", 252.f, 262.f, .45f, [this] { showTab(g_tab == 0 ? 3 : g_tab == 3 ? 1 : 0); });
        button(">", 433.f, 262.f, .45f, [this] { showTab(g_tab == 0 ? 1 : g_tab == 1 ? 3 : 0); });

        m_page = 0;
        title("Cheats", 342.f, 262.f);
        toggle("Noclip", "noclip", 260.f, 220.f);
        toggle("Safe mode", "safe-mode", 260.f, 185.f);
        toggle("Frame stepper", "stepper", 260.f, 150.f);
        toggle("Extrapolation", "extrapolate", 260.f, 115.f);
        toggle("Click between steps", "cbs", 260.f, 80.f);
        toggle("Click on steps", "cos", 260.f, 45.f);

        m_page = 1;
        title("Extras", 342.f, 262.f);
        char const* extras[7][2] = {
            { "Show hitboxes", "hitboxes" }, { "Show layout", "layout" },
            { "Show clicks", "clicks" },
            { "Instant respawn", "respawn" }, { "StartPos switcher", "startpos" },
            { "No death effect", "nodeath" }, { "No mirror", "nomirror" },
        };
        for (int i = 0; i < 7; i++) toggle(extras[i][0], extras[i][1], 260.f, 228.f - 28.f * i);

        m_page = 3;
        title("Labels", 342.f, 262.f);
        toggle("Show FPS", "fps-label", 260.f, 232.f);
        toggle("Show TPS", "tps-label", 260.f, 206.f);
        toggle("Show CPS", "cps", 260.f, 180.f);
        toggle("Noclip stats", "noclip-stats", 260.f, 154.f);
        toggle("Custom text", "custom-label", 260.f, 128.f);
        auto custom = TextInput::create(180.f, "Your text");
        custom->setCommonFilter(CommonFilter::Any);
        custom->setString(Mod::get()->getSavedValue<std::string>("custom-text", ""));
        custom->setScale(.7f);
        custom->setPosition({ 342.f, 100.f });
        custom->setCallback([](std::string const& text) {
            Mod::get()->setSavedValue<std::string>("custom-text", text);
        });
        m_mainLayer->addChild(custom, 2);
        track(custom);

        static char const* corners[4] = { "Top left", "Top right", "Bottom left", "Bottom right" };
        auto saved = [](char const* key, int fallback) {
            return static_cast<int>(Mod::get()->getSavedValue<int64_t>(key, fallback));
        };
        auto cornerText = label(corners[saved("label-corner", 1) % 4], 325.f, 68.f, .35f);
        button("Move", 418.f, 68.f, .45f, [cornerText, saved] {
            int next = (saved("label-corner", 1) + 1) % 4;
            Mod::get()->setSavedValue<int64_t>("label-corner", next);
            cornerText->setString(corners[next]);
        });
        auto nudge = [this, saved](char const* text, float x, char const* key, int by) {
            button(text, x, 34.f, .45f, [saved, key, by] {
                Mod::get()->setSavedValue<int64_t>(key, saved(key, 0) + by);
            });
        };
        nudge("X-", 265.f, "label-x", -10);
        nudge("X+", 313.f, "label-x", 10);
        nudge("Y-", 371.f, "label-y", -10);
        nudge("Y+", 419.f, "label-y", 10);

        m_page = 2;
        title("Load Macro", 342.f, 262.f);
        m_name = TextInput::create(180.f, "Macro name");
        m_name->setCommonFilter(CommonFilter::Any);
        m_name->setString(g_selected);
        m_name->setScale(.7f);
        m_name->setPosition({ 342.f, 232.f });
        m_mainLayer->addChild(m_name, 2);
        track(m_name);
        for (int i = 0; i < 3; i++) {
            float y = 198.f - 30.f * i;
            m_rows[i] = label("", 247.f, y, .33f);
            m_rows[i]->setAnchorPoint({ 0.f, .5f });
            m_use[i] = button("Use", 425.f, y, .4f, [this, i] { useRow(i); });
        }
        button("Prev", 270.f, 100.f, .45f, [this] { --m_listPage; refresh(); });
        m_pageText = label("", 342.f, 100.f, .35f);
        button("Next", 415.f, 100.f, .45f, [this] { ++m_listPage; refresh(); });
        button("Combine", 342.f, 68.f, .5f, [this] {
            if (!hasMacro(level())) return note("Pick the first macro, then Combine", false);
            m_combining = true;
            note("Now tap Use on the macro to add", true);
        });
        button("Export", 295.f, 34.f, .5f, [this] { exportMacro(); });
        button("Import", 390.f, 34.f, .5f, [this] { importMacro(); });

        m_page = -1;
        if (g_tab == 2) g_tab = 0; // the list only opens from Load
        refresh();
        showTab(g_tab);
        return true;
    }

public:
    static HackPopup* create(PauseLayer* pause) {
        auto popup = new HackPopup();
        if (popup->init(pause)) {
            popup->autorelease();
            return popup;
        }
        delete popup;
        return nullptr;
    }
};

// ---------- game hooks ----------
class $modify(HackBase, GJBaseGameLayer) {
    struct Fields { CCPoint p1, p2, layer, v1, v2, vl; bool shifted = false; double carry = 0; };

    bool inLevel() { return static_cast<GJBaseGameLayer*>(PlayLayer::get()) == this; }

    void handleButton(bool down, int button, bool isPlayer1) {
        if (!injecting && inLevel()) {
            if (g_mode == Mode::Play) return;
            auto player = isPlayer1 ? m_player1 : m_player2;
            if (g_mode == Mode::Record && !resetting && player) {
                auto pos = player->getPosition();
                g_unsaved = true;
                macro.push_back({ static_cast<int>(m_gameState.m_currentProgress), button, down, isPlayer1,
                    pos.x, pos.y, player->m_yVelocity });
            }
        }
        if (inLevel()) trackClick(down, button);
        GJBaseGameLayer::handleButton(down, button, isPlayer1);
    }

    void processCommands(float dt, bool isHalfTick, bool isLastTick) {
        GJBaseGameLayer::processCommands(dt, isHalfTick, isLastTick);
        if (g_mode != Mode::Play || !inLevel()) return;
        int now = m_gameState.m_currentProgress;
        while (nextInput < macro.size() && macro[nextInput].tick <= now) {
            auto i = macro[nextInput++];
            auto player = i.p1 ? m_player1 : m_player2;
            // Correct drift only if the player is visibly off the recorded spot
            if (player && ccpDistance(player->getPosition(), { i.x, i.y }) > .5f) {
                player->setPosition({ i.x, i.y });
                player->m_yVelocity = i.vy;
            }
            trackClick(i.down, i.button);
            injecting = true;
            GJBaseGameLayer::handleButton(i.down, i.button, i.p1);
            injecting = false;
        }
        // Continue: once the last input has played, hand control back and record
        if (g_continuing && nextInput >= macro.size() && (macro.empty() || now >= macro.back().tick)) {
            g_mode = Mode::Record;
            for (auto const& [button, p1] : heldAt(macro, now)) {
                auto player = p1 ? m_player1 : m_player2;
                auto pos = player->getPosition();
                macro.push_back({ now, button, false, p1, pos.x, pos.y, player->m_yVelocity });
                injecting = true;
                GJBaseGameLayer::handleButton(false, button, p1);
                injecting = false;
            }
            g_unsaved = true;
            note("Your turn: recording", true);
        }
    }


    // No mirror: block flipping, but always allow flipping back
    void toggleFlipped(bool flip, bool noEffects) {
        if (flip && flag("nomirror")) return;
        GJBaseGameLayer::toggleFlipped(flip, noEffects);
    }

    double getModifiedDelta(float dt) {
        if (!physicsOn() || !inLevel()) return GJBaseGameLayer::getModifiedDelta(dt);
        if (m_resumeTimer > 0) {
            --m_resumeTimer;
            dt = 0.f;
        }
        double step = std::min(m_gameState.m_timeWarp, 1.f) / static_cast<double>(tps());
        double total = dt + m_extraDelta;
        double result = std::round(total / step) * step;
        m_extraDelta = total - result;
        return result;
    }

    // Visual only: moves sprites, never the physics state
    void shiftVisuals(CCPoint const& a, CCPoint const& b, CCPoint const& c) {
        m_player1->CCSprite::setPosition(a);
        m_player2->CCSprite::setPosition(b);
        m_objectLayer->CCNode::setPosition(c);
    }

    void update(float dt) {
        if (!inLevel() || !m_player1 || !m_player2 || !m_objectLayer) {
            // The patched game still needs a step count on this path
            if (physicsOn()) g_expectedTicks = static_cast<uint32_t>(std::round(dt * tps()));
            GJBaseGameLayer::update(dt);
            return;
        }
        // Click on steps wins if both are ticked
        m_clickOnSteps = flag("cos") || (!flag("cbs") && normalCOS);
        m_clickBetweenSteps = !flag("cos") && (flag("cbs") || normalCBS);
        auto f = m_fields.self();
        if (f->shifted) {
            shiftVisuals(f->p1, f->p2, f->layer);
            f->shifted = false;
        }
        if (flag("stepper")) {
            if (!stepRequested) return;
            stepRequested = false;
            m_extraDelta = 0;
            g_expectedTicks = 1;
            GJBaseGameLayer::update(1.f / tps());
            return;
        }
        if (physicsOn()) {
            // Whole steps of 1/TPS; carry the remainder to the next frame
            f->carry += dt;
            double step = std::min(m_gameState.m_timeWarp, 1.f) / static_cast<double>(tps());
            double steps = std::round(f->carry / step);
            if (steps > 4000) { // slow down rather than freeze
                steps = 4000;
                f->carry = steps * step;
            }
            f->carry -= steps * step;
            g_expectedTicks = static_cast<uint32_t>(std::max(steps, 0.0));
            dt = static_cast<float>(steps * step);
        }
        auto before1 = m_player1->CCNode::getPosition();
        auto before2 = m_player2->CCNode::getPosition();
        auto beforeLayer = m_objectLayer->CCNode::getPosition();
        int start = m_gameState.m_currentProgress;
        GJBaseGameLayer::update(dt);
        if (!flag("extrapolate") || g_mode == Mode::Record) return;

        f->p1 = m_player1->CCNode::getPosition();
        f->p2 = m_player2->CCNode::getPosition();
        f->layer = m_objectLayer->CCNode::getPosition();
        int ticks = static_cast<int>(m_gameState.m_currentProgress) - start;
        if (ticks > 0) {
            f->v1 = (f->p1 - before1) * (1.f / ticks);
            f->v2 = (f->p2 - before2) * (1.f / ticks);
            f->vl = (f->layer - beforeLayer) * (1.f / ticks);
        }
        // Skip teleports and respawns
        if (std::hypot(f->v1.x, f->v1.y) > 20.f || std::hypot(f->vl.x, f->vl.y) > 20.f) return;
        float part = std::clamp(static_cast<float>(m_extraDelta * tps()), -.5f, .5f);
        shiftVisuals(f->p1 + f->v1 * part, f->p2 + f->v2 * part, f->layer + f->vl * part);
        f->shifted = true;
    }
};

class $modify(HackPlayLayer, PlayLayer) {
    struct Fields {
        bool used = false;
        std::map<CheckpointObject*, std::array<PlayerState, 2>> saves;
        CCDrawNode* boxes = nullptr; // our own hitbox drawing
        CCLabelBMFont* stats = nullptr;
        int deaths = 0, deadTicks = 0, lastDead = -10, startTick = 0;
        std::chrono::steady_clock::time_point measured;
        int measuredTick = 0, tpsNow = 0;
        CCLabelBMFont* click = nullptr;
        CCLabelBMFont* startText = nullptr;
        CCMenu* startMenu = nullptr;
        std::vector<StartPosObject*> starts;
        int start = -1;
        // Original object/glow/color opacity values while Layout mode is on.
        std::map<GameObject*, std::array<GLubyte, 3>> decorationOpacity;
    };

    void restoreDecorationOpacity() {
        for (auto const& [object, opacity] : m_fields->decorationOpacity) {
            if (!object) continue;
            object->setOpacity(opacity[0]);
            if (object->m_glowSprite) object->m_glowSprite->setOpacity(opacity[1]);
            if (object->m_colorSprite) object->m_colorSprite->setOpacity(opacity[2]);
        }
        m_fields->decorationOpacity.clear();
    }

    // Practice fix: remember the exact player state at each checkpoint while recording
    void storeCheckpoint(CheckpointObject* checkpoint) {
        if (g_mode == Mode::Record && m_player1 && m_player2) {
            m_fields->saves[checkpoint] = { capture(m_player1), capture(m_player2) };
        }
        PlayLayer::storeCheckpoint(checkpoint);
    }

    void loadFromCheckpoint(CheckpointObject* checkpoint) {
        PlayLayer::loadFromCheckpoint(checkpoint);
        if (g_mode != Mode::Record) return;
        auto saved = m_fields->saves.find(checkpoint);
        if (saved == m_fields->saves.end()) return;
        restore(m_player1, saved->second[0]);
        restore(m_player2, saved->second[1]);
    }

    // Leaving practice restarts the level, so keep what was recorded first
    void togglePracticeMode(bool practiceMode) {
        // Stop first, so the restart does not wipe the recording
        if (!practiceMode && g_mode == Mode::Record) g_mode = Mode::Off;
        PlayLayer::togglePracticeMode(practiceMode);
    }

    void setupHasCompleted() {
        PlayLayer::setupHasCompleted();
        normalCBS = m_clickBetweenSteps;
        normalCOS = m_clickOnSteps;
        if (!m_uiLayer) return;
        auto button = CCMenuItemExt::createSpriteExtra(ButtonSprite::create("Step"),
            [](CCMenuItemSpriteExtra*) { stepRequested = true; });
        auto menu = CCMenu::create();
        menu->addChild(button);
        menu->setPosition({ CCDirector::sharedDirector()->getWinSize().width - 50.f, 70.f });
        menu->setVisible(flag("stepper"));
        m_uiLayer->addChild(menu, 100, 7301);
        setupHud();
    }

    void addObject(GameObject* object) {
        PlayLayer::addObject(object);
        if (object && object->m_objectID == 31) m_fields->starts.push_back(static_cast<StartPosObject*>(object));
    }

    CCLabelBMFont* hudLabel(float x, float y, float scale) {
        auto text = CCLabelBMFont::create("", "bigFont.fnt");
        text->setScale(scale);
        text->setPosition({ x, y });
        text->setOpacity(200);
        m_uiLayer->addChild(text, 100);
        return text;
    }

    void setupHud() {
        auto f = m_fields.self();
        auto win = CCDirector::sharedDirector()->getWinSize();
        f->stats = hudLabel(0.f, 0.f, .35f);
        f->click = hudLabel(40.f, 40.f, .5f);

        std::sort(f->starts.begin(), f->starts.end(), [](StartPosObject* a, StartPosObject* b) {
            return a->getPositionX() < b->getPositionX();
        });
        for (int i = 0; i < static_cast<int>(f->starts.size()); i++) {
            if (f->starts[i] == m_startPosObject) f->start = i;
        }
        f->startMenu = CCMenu::create();
        f->startMenu->setPosition({ 0.f, 0.f });
        for (int d : { -1, 1 }) {
            auto item = CCMenuItemExt::createSpriteExtra(ButtonSprite::create(d < 0 ? "<" : ">"),
                [this, d](CCMenuItemSpriteExtra*) { switchStart(d); });
            item->setPosition({ win.width / 2.f + 55.f * d, 22.f });
            item->setScale(.6f);
            item->m_baseScale = .6f;
            f->startMenu->addChild(item);
        }
        m_uiLayer->addChild(f->startMenu, 100);
        f->startText = hudLabel(win.width / 2.f, 22.f, .4f);
        updateHud();
    }

    void updateStats(std::chrono::steady_clock::time_point now) {
        auto f = m_fields.self();
        int tick = m_gameState.m_currentProgress;
        // Real physics ticks per second, measured twice a second
        float seconds = std::chrono::duration<float>(now - f->measured).count();
        if (seconds >= .5f) {
            f->tpsNow = static_cast<int>(std::round(std::max(tick - f->measuredTick, 0) / seconds));
            f->measured = now;
            f->measuredTick = tick;
        }
        std::string text;
        if (flag("fps-label")) text += fmt::format("FPS: {}\n", g_fps);
        if (flag("tps-label")) text += fmt::format("TPS: {}\n", f->tpsNow);
        if (flag("cps")) text += fmt::format("CPS: {} | Clicks: {}\n", g_recentClicks.size(), g_totalClicks);
        if (flag("noclip-stats") && flag("noclip")) {
            int total = std::max(tick - f->startTick, 1);
            float accuracy = 100.f * std::max(total - f->deadTicks, 0) / total;
            text += fmt::format("Deaths: {}\nAccuracy: {:.2f}%\n", f->deaths, accuracy);
        }
        if (flag("custom-label")) text += Mod::get()->getSavedValue<std::string>("custom-text", "");

        auto win = CCDirector::sharedDirector()->getWinSize();
        int corner = static_cast<int>(Mod::get()->getSavedValue<int64_t>("label-corner", 1));
        bool right = corner % 2 == 1;
        bool top = corner < 2;
        float x = (right ? win.width - 6.f : 6.f) + Mod::get()->getSavedValue<int64_t>("label-x", 0);
        float y = (top ? win.height - 28.f : 6.f) + Mod::get()->getSavedValue<int64_t>("label-y", 0);
        f->stats->setString(text.c_str());
        f->stats->setAlignment(right ? kCCTextAlignmentRight : kCCTextAlignmentLeft);
        f->stats->setAnchorPoint({ right ? 1.f : 0.f, top ? 1.f : 0.f });
        f->stats->setPosition({ x, y });
    }

    // -1 is the normal start of the level
    void switchStart(int direction) {
        auto f = m_fields.self();
        int count = static_cast<int>(f->starts.size());
        if (count == 0) return;
        if (m_isPracticeMode) return note("Leave practice mode to switch StartPos", false);
        f->start += direction;
        if (f->start >= count) f->start = -1;
        if (f->start < -1) f->start = count - 1;
        auto object = f->start >= 0 ? f->starts[f->start] : nullptr;
        CCPoint position = object ? object->getPosition() : CCPoint { 0.f, 105.f };
        g_mode = Mode::Off;
        m_startPosObject = object;
        m_isTestMode = object != nullptr;
        m_player1->setStartPos(position);
        m_player2->setStartPos(position);
        this->resetLevel();
        this->startMusic();
    }

    void updateHud() {
        auto f = m_fields.self();
        if (!f->stats) return;
        auto now = std::chrono::steady_clock::now();
        while (!g_recentClicks.empty() && now - g_recentClicks.front() > std::chrono::seconds(1)) {
            g_recentClicks.pop_front();
        }
        updateStats(now);
        f->click->setVisible(flag("clicks"));
        f->click->setString("CLICK");
        f->click->setColor(g_holding ? ccColor3B { 0, 255, 80 } : ccColor3B { 255, 255, 255 });
        bool starts = flag("startpos") && !f->starts.empty();
        f->startMenu->setVisible(starts);
        f->startText->setVisible(starts);
        f->startText->setString(fmt::format("{}/{}", f->start + 1, f->starts.size()).c_str());
    }

    void postUpdate(float dt) {
        if (cheating()) m_fields->used = true;
        PlayLayer::postUpdate(dt);
        drawAids();
        updateHud();
    }

    void drawBox(CCRect const& r, ccColor4F const& color) {
        CCPoint points[4] = {
            { r.getMinX(), r.getMinY() }, { r.getMaxX(), r.getMinY() },
            { r.getMaxX(), r.getMaxY() }, { r.getMinX(), r.getMaxY() }
        };
        m_fields->boxes->drawPolygon(points, 4, { 0.f, 0.f, 0.f, 0.f }, .5f, color);
    }

    // The game only draws hitboxes in some modes, so draw them ourselves.
    // Layout mode makes decoration see-through after the game has styled it.
    void drawAids() {
        if (!m_fields->boxes && m_objectLayer) {
            m_fields->boxes = CCDrawNode::create();
            m_objectLayer->addChild(m_fields->boxes, 10000);
        }
        if (!m_fields->boxes) return;
        m_fields->boxes->clear();
        bool boxes = flag("hitboxes");
        bool layout = flag("layout");
        if (!layout && !m_fields->decorationOpacity.empty()) {
            restoreDecorationOpacity();
        }
        if ((!boxes && !layout) || !m_player1 || !m_objects) return;

        float center = m_player1->getPositionX();
        for (auto object : CCArrayExt<GameObject*>(m_objects)) {
            if (std::abs(object->getPositionX() - center) > 700.f) continue;
            auto type = object->m_objectType;
            if (type == GameObjectType::Decoration) {
                if (!layout) continue;
                m_fields->decorationOpacity.try_emplace(object, std::array<GLubyte, 3>{
                    object->getOpacity(),
                    object->m_glowSprite ? object->m_glowSprite->getOpacity() : static_cast<GLubyte>(255),
                    object->m_colorSprite ? object->m_colorSprite->getOpacity() : static_cast<GLubyte>(255)
                });
                object->setOpacity(0);
                if (object->m_glowSprite) object->m_glowSprite->setOpacity(0);
                if (object->m_colorSprite) object->m_colorSprite->setOpacity(0);
                continue;
            }
            if (!boxes) continue;
            ccColor4F color = { 0.f, 1.f, 0.f, 1.f }; // orbs, pads, portals
            if (type == GameObjectType::Solid || type == GameObjectType::Slope) color = { 0.f, .4f, 1.f, 1.f };
            if (type == GameObjectType::Hazard || type == GameObjectType::AnimatedHazard) color = { 1.f, 0.f, 0.f, 1.f };
            float radius = object->m_objectRadius * std::max(std::abs(object->getScaleX()), std::abs(object->getScaleY()));
            if (radius > 0.f) { // saw blades are circles
                CCPoint points[20];
                for (int n = 0; n < 20; n++) {
                    float angle = n * 6.2831853f / 20.f;
                    points[n] = object->getPosition() + CCPoint { std::cos(angle), std::sin(angle) } * radius;
                }
                m_fields->boxes->drawPolygon(points, 20, { 0.f, 0.f, 0.f, 0.f }, .5f, color);
            } else {
                drawBox(object->getObjectRect(), color);
            }
        }
        if (boxes) {
            drawBox(m_player1->getObjectRect(), { 1.f, 1.f, 0.f, 1.f });
            if (m_player2 && m_player2->isVisible()) drawBox(m_player2->getObjectRect(), { 1.f, 1.f, 0.f, 1.f });
        }
    }

    void resetLevel() {
        restoreDecorationOpacity();
        g_recentClicks.clear();
        g_totalClicks = 0;
        g_holding = false;
        resetting = true;
        PlayLayer::resetLevel();
        resetting = false;
        {
            auto f = m_fields.self();
            f->deaths = 0;
            f->deadTicks = 0;
            f->lastDead = -10;
            f->startTick = f->measuredTick = m_gameState.m_currentProgress;
        }
        m_fields->used = cheating();
        nextInput = 0;
        int now = m_gameState.m_currentProgress;
        if (g_continuing && g_mode == Mode::Record && now == 0) {
            // Died after taking over: replay the original part and try again
            macro = g_base;
            g_mode = Mode::Play;
        }
        if (g_mode == Mode::Play) {
            if (!hasMacro(m_level)) g_mode = Mode::Off;
            while (now > 0 && nextInput < macro.size() && macro[nextInput].tick <= now) ++nextInput;
        }
        if (g_mode == Mode::Record) {
            // Keep only the inputs before the checkpoint we respawned at
            std::erase_if(macro, [now](Input const& i) { return now == 0 || i.tick > now; });
            std::set<std::pair<int, bool>> held;
            for (auto& i : macro) {
                if (i.down) held.insert({ i.button, i.p1 });
                else held.erase({ i.button, i.p1 });
            }
            for (auto& [button, p1] : held) {
                auto player = p1 ? m_player1 : m_player2;
                auto pos = player->getPosition();
                macro.push_back({ now, button, false, p1, pos.x, pos.y, player->m_yVelocity });
            }
        }
    }

    // Safe mode: attempts that used a hack don't save progress
    void destroyPlayer(PlayerObject* player, GameObject* object) {
        if (flag("noclip") && object != m_anticheatSpike) {
            // Count ticks spent inside something that would have killed
            auto f = m_fields.self();
            int tick = m_gameState.m_currentProgress;
            if (tick != f->lastDead) {
                if (tick - f->lastDead > 1) ++f->deaths;
                ++f->deadTicks;
                f->lastDead = tick;
            }
            return;
        }
        // A death means the playback has drifted, so stop the macro
        if (g_mode == Mode::Play && object != m_anticheatSpike) {
            g_mode = Mode::Off;
            note("Macro stopped: the player died", false);
        }
        bool old = m_isTestMode;
        if (flag("safe-mode") && m_fields->used) m_isTestMode = true;
        PlayLayer::destroyPlayer(player, object);
        // Instant respawn: swap the game's delayed reset for an immediate one
        if (flag("respawn")) {
            if (auto wait = this->getActionByTag(0x10)) {
                this->stopAction(wait);
                auto quick = CCSequence::createWithTwoActions(CCDelayTime::create(.05f),
                    CCCallFunc::create(this, callfunc_selector(PlayLayer::delayedResetLevel)));
                quick->setTag(0x10);
                this->runAction(quick);
            }
        }
        m_isTestMode = old;
    }

    void levelComplete() {
        bool old = m_isTestMode;
        if (flag("safe-mode") && (m_fields->used || cheating())) m_isTestMode = true;
        if (g_mode == Mode::Record) {
            g_mode = Mode::Off;
            note("Finished. Open Hack and tap Save", true);
        }
        PlayLayer::levelComplete();
        m_isTestMode = old;
    }

    void onQuit() {
        g_mode = Mode::Off;
        restoreDecorationOpacity();
        PlayLayer::onQuit();
    }
};

static bool physicsPatchMade = false;

class $modify(HackPlayer, PlayerObject) {
    void playDeathEffect() {
        if (!flag("nodeath")) PlayerObject::playDeathEffect();
    }
};

class $modify(HackScheduler, CCScheduler) {
    void update(float dt) {
        // Frames per second, from the real clock
        static int frames = 0;
        static auto since = std::chrono::steady_clock::now();
        ++frames;
        float seconds = std::chrono::duration<float>(std::chrono::steady_clock::now() - since).count();
        if (seconds >= .5f) {
            g_fps = static_cast<int>(std::round(frames / seconds));
            frames = 0;
            since = std::chrono::steady_clock::now();
        }
        float s = speed();
        // The patch is only active while a level is open
        if (auto patch = flag("physics-on") || physicsPatchMade ? physicsPatch() : nullptr) {
            physicsPatchMade = true;
            bool wanted = physicsOn();
            if (patch->isEnabled() != wanted) (void) patch->toggle(wanted);
        }
        auto level = PlayLayer::get();
        if (level && level->m_uiLayer) {
            if (auto menu = level->m_uiLayer->getChildByTag(7301)) menu->setVisible(flag("stepper"));
        }
        FMOD::ChannelGroup* group = nullptr;
        auto engine = FMODAudioEngine::sharedEngine();
        if (engine->m_system && engine->m_system->getMasterChannelGroup(&group) == FMOD_OK) {
            group->setPitch(s);
            // Silence the music while frame stepping
            static bool wasFrozen = false;
            bool frozen = level && !level->m_isPaused && flag("stepper");
            if (frozen != wasFrozen) group->setPaused(frozen);
            wasFrozen = frozen;
        }
        CCScheduler::update(dt * s);
    }
};

class $modify(HackPauseLayer, PauseLayer) {
    void customSetup() {
        PauseLayer::customSetup();
        // The logo, or a plain text button if the image can't be loaded
        CCNode* logo = CCSprite::create("logo.png"_spr);
        if (logo && logo->getContentSize().width > 0.f) logo->setScale(34.f / logo->getContentSize().width);
        else logo = ButtonSprite::create("LoL");
        auto button = CCMenuItemSpriteExtra::create(
            logo, this, menu_selector(HackPauseLayer::onHack)
        );
        auto menu = CCMenu::create();
        menu->addChild(button);
        auto win = CCDirector::sharedDirector()->getWinSize();
        menu->setPosition({ win.width - 22.f, 22.f }); // bottom right
        this->addChild(menu, 100);
    }

    void onHack(CCObject*) {
        if (auto popup = HackPopup::create(this)) popup->show();
    }
};
