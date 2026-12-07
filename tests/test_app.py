"""Logic and window tests with a fake screen, fake OCR and a fake card database.
Run:  python tests/test_app.py"""
import json
import os
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import fake_env  # noqa: E402

fake_env.install()
os.environ["HOME"] = tempfile.mkdtemp()            # keep test files out of the real Documents folder

import cv2  # noqa: E402
import numpy as np  # noqa: E402

import pokemon_card_scanner as app  # noqa: E402

app.DATA_DIR = Path(os.environ["HOME"]) / "Documents" / "Pokemon Card Scanner"
for k in ("SCANS_DIR", "EXPORT_DIR", "DEBUG_DIR", "BACKUP_DIR", "DECKS_DIR"):
    setattr(app, k, app.DATA_DIR / getattr(app, k).name)
for k in ("RECENT_FILE", "CARDS_FILE", "SETTINGS_FILE", "NAMES_FILE", "SETS_FILE"):
    setattr(app, k, app.DATA_DIR / getattr(app, k).name)
app.REQUEST_GAP = 0.0

PASSED = []


def check(name, cond, info=""):
    if not cond:
        raise AssertionError(f"FAILED: {name} {info}")
    PASSED.append(name)


# ------------------------------------------------------------------ fake database
def make_card(cid, name, number, set_id, set_name, code, total, prices=None, supertype="Pokémon",
              types=("Lightning",), subtypes=("Basic",)):
    d = {"id": cid, "name": name, "supertype": supertype, "subtypes": list(subtypes), "hp": "60",
         "types": list(types), "number": number, "rarity": "Common",
         "set": {"id": set_id, "name": set_name, "ptcgoCode": code, "printedTotal": total,
                 "series": "Test", "releaseDate": "2023/01/01"},
         "images": {"small": f"img://{cid}", "large": f"img://{cid}/large"}}
    if prices is not None:
        d["tcgplayer"] = {"url": "x", "updatedAt": "2026/10/15",
                          "prices": {k: {"market": v, "low": v / 2} for k, v in prices.items()}}
    return d


DB = [
    make_card("sv3pt5-25", "Pikachu", "25", "sv3pt5", "151", "MEW", 165, {"normal": 0.5, "reverseHolofoil": 1.5}),
    make_card("sv1-62", "Pikachu", "62", "sv1", "Scarlet & Violet", "SVI", 198, {"normal": 0.3}),
    make_card("base1-58", "Pikachu", "58", "base1", "Base", "", 102, {"normal": 4.0, "1stEditionNormal": 40.0}),
    make_card("sv1-63", "Raichu", "63", "sv1", "Scarlet & Violet", "SVI", 198, {"holofoil": 0.8}),
    make_card("sv1-200", "Professor's Research", "189", "sv1", "Scarlet & Violet", "SVI", 198, {"normal": 0.2},
              supertype="Trainer", types=(), subtypes=("Supporter",)),
    make_card("bw9-40", "Nidoran ♀", "40", "bw9", "Plasma Freeze", "PLF", 116, {"normal": 0.3}, types=("Psychic",)),
    make_card("bw9-43", "Nidoran ♂", "43", "bw9", "Plasma Freeze", "PLF", 116, {"normal": 0.3}, types=("Psychic",)),
    make_card("sve-4", "Basic Lightning Energy", "4", "sve", "SV Energies", "SVE", 8, None,
              supertype="Energy", types=(), subtypes=("Basic",)),
]
CALLS = []


class Resp:
    def __init__(self, data, status=200):
        self._d, self.status_code = data, status

    def json(self):
        return self._d

    def raise_for_status(self):
        if self.status_code >= 400:
            raise RuntimeError(self.status_code)


def fake_api(path, params=None, timeout=20):
    CALLS.append((path, dict(params or {})))
    params = params or {}
    if path == "/sets":
        sets = {}
        for c in DB:
            s = c["set"]
            sets[s["id"]] = s
        return Resp({"data": list(sets.values())})
    q = params.get("q", "")
    if path.startswith("/cards/"):
        cid = path.split("/")[-1]
        hit = [c for c in DB if c["id"] == cid]
        return Resp({"data": hit[0]}) if hit else Resp({"error": "not found"}, 404)
    if params.get("select") == "name" and not q:
        page = int(params.get("page", 1))
        names = [{"name": c["name"]} for c in DB]
        return Resp({"data": names if page == 1 else [], "totalCount": len(names)})
    import re as _re
    out = []
    exact = _re.findall(r'!name:"([^"]+)"', q)
    if exact:      # like the real database: an exact search with a ♀ sign finds nothing
        out = [c for c in DB if c["name"].lower() in [e.lower() for e in exact] and "♀" not in c["name"]]
    elif q.startswith("name:") and params.get("select") == "name":
        t = q[5:].strip('"*').lower()
        out = [c for c in DB if c["name"].lower().startswith(t)]
    elif "number:" in q:
        assert "(" not in q and "printedTotal" not in q, q      # only the simple form the API accepts
        nums = _re.findall(r'number:([A-Za-z0-9]+)', q)
        out = [c for c in DB if c["number"].upper() in nums]
    elif "id:" in q:
        ids = _re.findall(r'id:"([^"]+)"', q)
        out = [c for c in DB if c["id"] in ids]
    elif q.startswith("name:"):
        t = q[5:].strip('"*').lower()
        out = [c for c in DB if t in c["name"].lower()]
    if params.get("select") == "name":
        out = [{"name": c["name"]} for c in out]
    return Resp({"data": out, "totalCount": len(out)})


# official pictures: each card gets its own random artwork, so the art comparison can be tested
RNG = np.random.default_rng(7)
IMAGES = {}
for c in DB:
    img = np.full((app.CARD_H, app.CARD_W, 3), 200, np.uint8)
    for _ in range(25):
        x, y = int(RNG.integers(0, app.CARD_W)), int(RNG.integers(80, 460))
        col = tuple(int(v) for v in RNG.integers(0, 255, 3))
        cv2.circle(img, (x, y), int(RNG.integers(20, 90)), col, -1)
    IMAGES[c["images"]["small"]] = img


def fake_fetch(url):
    img = IMAGES.get(url)
    if img is None:
        return None
    ok, buf = cv2.imencode(".jpg", cv2.resize(img, (245, 342)))
    return buf.tobytes()


REAL_CARD_API = app.card_api
app.card_api = fake_api
app.fetch_bytes = fake_fetch

# ------------------------------------------------------------------ fake OCR
OCR = {"title": [], "number": []}


def fake_engine(img):
    h, w = img.shape[:2]
    lines = OCR["number"] if w / h > 7 else OCR["title"]
    res = []
    for i, (text, conf) in enumerate(lines):
        y = 10 + 40 * i
        res.append([[[0, y], [100, y], [100, y + 30], [0, y + 30]], text, conf])
    return res, 0.01


app._OCR["engine"] = fake_engine
app.OCR_READY.set()

# ------------------------------------------------------------------ tests: data layer
p = app._parse_card(DB[0])
check("parse name/set/number", (p["name"], p["set"], p["number"], p["set_code"], p["set_total"]) ==
      ("Pikachu", "151", "25", "MEW", 165))
check("parse prices", p["prices"] == {"normal": 0.5, "reverseHolofoil": 1.5}, p["prices"])
check("parse price date", p["price_date"] == "2026/10/15")
check("finishes from prices", app.card_finishes(p) == ["normal", "reverseHolofoil", "textureFoil"])
check("texture foil label", app.finish_label("textureFoil") == "Texture foil" and app.finish_key("Texture foil") == "textureFoil")
check("texture foil price is unknown", app.apply_finish(dict(p), "textureFoil")["price"] == 0.0)
check("finishes default when no prices", app.card_finishes(app._parse_card(next(c for c in DB if c["id"] == "sve-4"))) == app.BASIC_FINISHES)
check("finish labels", app.finish_label("reverseHolofoil") == "Reverse holo" and
      app.finish_key("Reverse holo") == "reverseHolofoil" and app.finish_label("weirdFinishType") == "Weird finish type")
c = app.apply_finish(dict(p), "reverseHolofoil")
check("apply finish price", c["price"] == 1.5)
c["custom_price"] = 9.0
check("custom price wins", app.apply_finish(c, "normal")["price"] == 9.0)

check("norm_number", [app.norm_number(x) for x in ("025", "TG05", "sv001", "58a")] == ["25", "TG5", "SV1", "58A"])
check("typed 025/165", app.parse_typed_number("025/165") == ("025", "165", None))
check("typed SVI 25", app.parse_typed_number("SVI 25") == ("25", None, "SVI"))
check("typed name is not a number", app.parse_typed_number("Pikachu ex") is None)

sets = app.SetCatalog(Path(tempfile.mkdtemp()) / "sets.json")
sets._run()
check("set catalog", sets.ready and sets.known_code("MEW") and sets.known_total(198))

g = app.parse_number(["Illus. Atsuko Nishida", "O25/I65 ●"], sets)
check("number with misread O and I", g and g[0]["number"] == "025" and g[0]["total"] == "165", g)
g = app.parse_number(["G SVI EN 062/198"], sets)
check("number with set code", g and g[0]["code"] == "SVI" and g[0]["total"] == "198", g)
g = app.parse_number(["TG05/TG30"], sets)
check("trainer gallery number", g and g[0]["number"] == "TG05", g)
g = app.parse_number(["SWSH123"], sets)
check("promo number", g and g[0]["number"] == "SWSH123" and g[0]["total"] is None, g)
g = app.parse_number(["eat ★ 33/1240"], sets)
check("rarity symbol read as extra digit", g and g[0]["total"] == "124", g)
g = app.parse_number(["x 63/1980"], sets)
check("extra digit dropped, real total kept", g and g[0]["total"] == "198", g)
class CodeSets:
    ready = True
    codes = {"SCR": {}, "RS": {}, "PRE": {}}

    @staticmethod
    def known_code(c):
        return c in ("SCR", "RS", "PRE")

    @staticmethod
    def known_total(t):
        return int(t) in (142, 109, 131)


g = app.parse_number(["llusAmelicart This Rotom has possessed", "H SCREN mow down grass",
                      "008/1420 aroundwithpride atits"], CodeSets())
check("set code stuck to EN, not letters from a word", g and g[0]["code"] == "SCR" and g[0]["total"] == "142", g)
check("PREEN read as PRE", app.parse_number(["H PREEN 016/131"], CodeSets())[0]["code"] == "PRE")
check("no number in plain text", app.parse_number(["Illus. Ken Sugimori"], sets) == [])

m = app._parse_card(DB[0])
check("number fit full", app.number_fit(m, [{"number": "025", "total": "165", "code": None}]) == app.NUMBER_BONUS_FULL)
check("number fit part", app.number_fit(m, [{"number": "25", "total": "999", "code": None}]) == app.NUMBER_BONUS_PART)
en = app._parse_card(next(c for c in DB if c["id"] == "sve-4"))
check("wrong card type penalised", app.score_printing(en, {en["name"]: 0.77}, [], "pokemon", 0.25)[0] <
      app.score_printing(en, {en["name"]: 0.77}, [], "energy", 0.25)[0] - 0.1)
check("number fit none", app.number_fit(m, [{"number": "26", "total": "200", "code": None}]) == 0.0)

check("title variants drop HP and BASIC", "Pikachu" in app.title_variants("BASIC Pikachu HP 60"),
      app.title_variants("BASIC Pikachu HP 60"))
check("evolves-from line skipped", app.title_variants("Evolves from Pikachu") == [])
check("misread BASIC label dropped", "Yamask" in app.title_variants("ASIS Yamask"), app.title_variants("ASIS Yamask"))
check("BAS1C label dropped", "Pikachu ex" in app.title_variants("BAS1C Pikachu ex HP 200"))
check("misread evolves line skipped", app.title_variants("volvesfromLarvitar") == [] and
      app.title_variants("Evolves from Larvitar") == [])
check("NP (holo misread of HP) dropped", "Okidogi" in app.title_variants("BASIC Okidogi NP"),
      app.title_variants("BASIC Okidogi NP"))
check("STAGE label misread dropped", "Pupitar" in app.title_variants("STAGG1 Pupitar"))
check("clean reads looked up first", app.lookup_texts([("volvesfromLarvitar", 0.96), ("STAGG1 Pupitar", 0.87),
                                                         ("Pupitar", 0.87)])[0] == "Pupitar")
check("label-only line is not a name", app.title_variants("BASIC") == [] and app.title_variants("STAGE 1") == []
      and app.title_variants("BASlC") == [])
check("name cut at LV / misread HP", "Nidorand" in app.title_variants("Nidorand LV. 60HI")
      and "Nidorand" in app.title_variants("Nidorand IV, 60HI") and "Mew ex" in app.title_variants("Mew ex HP180"),
      (app.title_variants("Nidorand LV. 60HI"), app.title_variants("Mew ex HP180")))
check("copyright line skipped", app.title_variants("G2025 PokemonNintendoCreaturesGAME FREAx") == [])

cat = app.NameCatalog(Path(tempfile.mkdtemp()) / "names.json")
cat._run()
check("name catalog downloads", cat.ready and len(cat.entries) == 6 and "ready" in cat.status())
check("name rank", cat.rank([("Pikachu", 0.9)])[0][0] == "Pikachu")
check("name suggest", cat.suggest("pika")[0] == "Pikachu")

# the name list keeps going after a server error, and resumes from a saved part
FLAKY2 = {"n": 0}


def flaky_names(path, params=None, timeout=20):
    FLAKY2["n"] += 1
    if FLAKY2["n"] in (1, 2):
        return Resp({}, 503)
    return fake_api(path, params, timeout)


app.card_api = flaky_names
real_sleep = app.time.sleep
app.time.sleep = lambda s: None
cat2 = app.NameCatalog(Path(tempfile.mkdtemp()) / "names.json")
check("name list survives server errors", cat2._download() is not None and FLAKY2["n"] >= 3)
app.card_api = fake_api
app.time.sleep = real_sleep

# ------------------------------------------------------------------ tests: recognition
photo = IMAGES["img://sv3pt5-25"].copy()
# no name list yet: the clean read is looked up, not the misread evolves line
empty = app.NameCatalog(Path(tempfile.mkdtemp()) / "none.json")
OCR["title"] = [("volvesfromRaichu", 0.96), ("STAGG1 Pikachu", 0.87)]
OCR["number"] = []
res = app.recognize([IMAGES["img://sv1-62"].copy()], empty, sets=sets)
check("works without the name list", res["matches"] and res["matches"][0]["name"] == "Pikachu", res.get("note"))

OCR["title"] = [("BASIC Pikachu HP 60", 0.95)]
OCR["number"] = [("Illus. Someone", 0.9), ("025/165", 0.9)]
events = []
res = app.recognize([photo], cat, emit=lambda k, v: events.append((k, v)), sets=sets)
check("recognize finds printings", res["matches"] and res["matches"][0]["sid"] == "sv3pt5-25",
      [(x["sid"], x["final"], x["detail"]) for x in res["matches"] or []])
check("recognize confirmed by number", res["confirmed"] == "sv3pt5-25")
check("recognize emits names then art", [k for k, _ in events][-1] == "art" and events[0][0] == "names")
check("batch confident", app.batch_confident(res))

photo = IMAGES["img://base1-58"].copy()
OCR["title"] = [("Pikaxhu", 0.6)]
OCR["number"] = [("58/102", 0.8)]
res = app.recognize([photo], cat, sets=sets)
check("misread name still right printing", res["matches"][0]["sid"] == "base1-58",
      [(x["sid"], x["final"]) for x in res["matches"]])

photo = IMAGES["img://sv1-63"].copy()
OCR["title"] = []
OCR["number"] = [("063/198", 0.9)]
res = app.recognize([photo], cat, sets=sets)
check("number only finds the card", res["matches"] and res["matches"][0]["name"] == "Raichu", res.get("note"))

OCR["title"], OCR["number"] = [], []
res = app.recognize([photo], cat, sets=sets)
check("nothing read gives a note", not res["matches"] and "Couldn't read" in res["note"])

# upside-down card: nothing at the bottom, the number is found once the card is turned round
FLIP = {"n": 0}


def flip_engine(img):
    h, w = img.shape[:2]
    if w / h > 7:
        FLIP["n"] += 1
        lines = [("063/198", 0.9)] if FLIP["n"] > 3 else []     # the first try (3 treatments) finds nothing
    else:
        lines = [("Raichu", 0.9)] if FLIP["n"] > 3 else []
    return [[[[0, 10], [100, 10], [100, 40], [0, 40]], t, c] for t, c in lines], 0.01


app._OCR["engine"] = flip_engine
res = app.recognize([IMAGES["img://sv1-63"].copy()], cat, sets=sets)
check("upside-down card turned round", res["matches"] and res["matches"][0]["sid"] == "sv1-63"
      and any("upside down" in t for t in res["number_reads"]), res.get("number_reads"))
app._OCR["engine"] = fake_engine

dbg = Path(tempfile.mkdtemp())
OCR["title"] = [("Pikachu", 0.9)]
OCR["number"] = [("025/165", 0.9)]
app.recognize([IMAGES["img://sv3pt5-25"].copy()], cat, debug_dir=dbg, sets=sets)
run = next(dbg.iterdir())
check("debug files", (run / "result.txt").exists() and (run / "crop_title.jpg").exists()
      and (run / "crop_number.jpg").exists() and (run / "crop_art.jpg").exists())

check("search by name", len(app.search_by_name("Pikachu")) == 3)
app._PRINT_CACHE.clear()
check("symbol names found by a looser search", any(m["sid"] == "bw9-40" for m in app.prints_for_names(["Nidoran ♀", "Nidoran ♂"])))


def no_number_api(path, params=None, timeout=20):
    if path.startswith("/cards/"):
        return Resp({}, 503)
    return fake_api(path, params, timeout)


app.card_api = no_number_api
app._PRINT_CACHE.clear()
OCR["title"], OCR["number"] = [("Pikachu", 0.9)], [("077/198", 0.9)]
res = app.recognize([IMAGES["img://sv1-62"].copy()], cat, sets=sets)
check("number lookup error keeps the name results", res["matches"] and res["matches"][0]["name"] == "Pikachu"
      and any("number lookup failed" in n for n in res["notes"]), res["notes"])
app.card_api = fake_api
app._PRINT_CACHE.clear()
check("cards by number with code", [x["sid"] for x in app.cards_by_number("62", None, "SVI")] == ["sv1-62"])
CALLS.clear()
app._PRINT_CACHE.clear()
check("number by id via set list", [x["sid"] for x in app.cards_by_number("025", "165", None, sets)] == ["sv3pt5-25"]
      and CALLS[0][0] == "/cards/sv3pt5-25", CALLS)
check("number by id with code", [x["sid"] for x in app.cards_by_number("62", None, "SVI", sets)] == ["sv1-62"])


def broken_api(path, params=None, timeout=20):
    return Resp({}, 503)


app.card_api = broken_api
app._PRINT_CACHE.clear()
OCR["title"] = [("Raichu", 0.9)]
OCR["number"] = []
res = app.recognize([IMAGES["img://sv1-63"].copy()], cat, sets=sets)
check("server errors explained, not 'not found'", "didn't answer" in res["note"], res["note"])
app.card_api = fake_api
app._PRINT_CACHE.clear()
FLAKY = {"n": 0}
real_once = app._card_api_once


def flaky_once(path, params, timeout):
    FLAKY["n"] += 1
    if FLAKY["n"] == 1:
        return Resp({}, 500)
    return fake_api(path, params, timeout)


app._card_api_once = flaky_once
check("server error is retried once", REAL_CARD_API("/sets").status_code == 200 and FLAKY["n"] == 2)
app._card_api_once = real_once
app.card_api = fake_api
check("cards by ids", {x["sid"] for x in app.cards_by_ids(["sv1-62", "base1-58"])} == {"sv1-62", "base1-58"})

# ------------------------------------------------------------------ tests: lists, export, import, prices
cards = []
for cid, fin, q in (("sv3pt5-25", "reverseHolofoil", 2), ("sv1-200", "normal", 4), ("sve-4", "normal", 10)):
    cc = app._parse_card(next(x for x in DB if x["id"] == cid))
    app.apply_finish(cc, fin)
    cc.update(qty=q, id=cid, scanned_at=time.time())
    cards.append(cc)
check("filter by type", [x["name"] for x in app.get_view(cards, "Name: A to Z", "Trainer", "All")] == ["Professor's Research"])
check("filter by energy", [x["name"] for x in app.get_view(cards, "Name: A to Z", "All", "Lightning")] == ["Pikachu"])
lines, missing = app.site_text_lines(cards)
check("live list sections", lines[0] == "Pokémon: 2" and "2 Pikachu MEW 25" in lines and "Trainer: 4" in lines
      and lines[-1] == "Total Cards: 16", lines)
back = app.parse_decklist("\n".join(lines))
check("live list round trip", [(e["qty"], e["name"], e["set"], e["number"]) for e in back] ==
      [(2, "Pikachu", "MEW", "25"), (4, "Professor's Research", "SVI", "189"), (10, "Basic Lightning Energy", "SVE", "4")], back)
tmp = Path(tempfile.mkdtemp())
app.write_site_csv(tmp / "x.csv", cards)
back = app.parse_decklist((tmp / "x.csv").read_text(encoding="utf-8"))
check("csv round trip", [(e["qty"], e["name"]) for e in back] == [(2, "Pikachu"), (4, "Professor's Research"),
                                                                   (10, "Basic Lightning Energy")], back)
app.write_export(tmp / "a.txt", cards, ["h"], show_prices=False)
txt = (tmp / "a.txt").read_text(encoding="utf-8")
check("export without prices", "Reverse holo" in txt and "$" not in txt and "25/165" in txt)
app.write_export(tmp / "b.txt", cards, ["h"], show_prices=True)
check("export with prices", "$1.50" in (tmp / "b.txt").read_text(encoding="utf-8"))
cmp_ = app.compare_decklist(app.parse_decklist("4 Pikachu MEW 25\n4 Raichu"), cards)
check("compare", cmp_["have"] == 2 and cmp_["short"] == 6)
recs = app.cards_by_ids([x["sid"] for x in cards])
recs[0]["prices"]["reverseHolofoil"] = 2.5
upd = app.apply_price_update(cards, recs, now=1.0)
check("price update", cards[0]["price"] == 2.5 and cards[0]["price_added"] == 1.5 and upd["missing"] == 0)
st = app.deck_stats(cards)
check("deck stats", st["supertypes"] == {"Pokémon": 2, "Trainer": 4, "Energy": 10} and st["types"]["Lightning"] == 2
      and st["trainer_kinds"] == {"Supporter": 4})
d2 = app.load_cards(tmp / "missing.json")
check("load missing deck", d2 == [])
(tmp / "old.json").write_text(json.dumps([{"name": "X", "price": 1}]), encoding="utf-8")
d3 = app.load_cards(tmp / "old.json")
check("load fills defaults", d3[0]["finish"] == "normal" and d3[0]["prices"] == {} and d3[0]["types"] == [])

# ------------------------------------------------------------------ tests: finding the card in a photo
synthetic = np.full((1080, 1920, 3), (40, 60, 90), np.uint8)
cv2.randn(synthetic, (40, 60, 90), (18, 18, 18))
card_img = np.full((700, 500, 3), (200, 200, 205), np.uint8)
card_img[30:670, 25:475] = (180, 120, 190)
synthetic[190:890, 710:1210] = card_img
q = app.detect_card(synthetic)
check("card on textured table found", q is not None and abs(q[0][0] - 710) < 25 and abs(q[2][1] - 890) < 25, q)

white = np.full((1080, 1920, 3), 228, np.uint8)
cv2.randn(white, (228, 228, 228), (6, 6, 6))
yc = np.full((700, 500, 3), (60, 205, 235), np.uint8)        # yellow border (BGR) ...
yc[28:672, 24:476] = (170, 110, 160)                          # ... around a purple card
white[190:890, 710:1210] = yc
q = app.detect_card(white)
check("yellow card on white table found", q is not None and abs(q[0][0] - 710) < 25 and abs(q[2][1] - 890) < 25, q)

# a light table area running into the picture edges (card-shaped by chance) with the card on it
tbl = np.full((1280, 720, 3), 30, np.uint8)
tbl[0:1150, 0:720] = (225, 225, 225)
cv2.randn(tbl[0:1150], (225, 225, 225), (5, 5, 5))
c2 = np.full((700, 500, 3), (60, 205, 235), np.uint8)
c2[28:672, 24:476] = (200, 140, 60)
tbl[250:950, 110:610] = c2
q = app.detect_card(tbl)
check("card chosen over the table around it", q is not None and abs(q[0][0] - 110) < 25 and abs(q[2][1] - 950) < 25, q)

# batch: several cards on a patterned dark table and on a white one
bat_rng = np.random.default_rng(3)
for bg in ((40, 55, 80), (225, 225, 228)):
    scene = np.zeros((1080, 1920, 3), np.uint8)
    scene[:] = bg
    cv2.randn(scene, bg, (14, 14, 14))
    for k in range(0, 1920, 37):
        cv2.line(scene, (k, 0), (k + 60, 1080), tuple(max(0, v - 25) for v in bg), 3)
    for i in range(6):
        x, y = 120 + (i % 3) * 600, 80 + (i // 3) * 520
        cd = np.full((440, 316, 3), (60, 205, 235) if i % 2 == 0 else (205, 205, 210), np.uint8)
        cd[18:422, 14:302] = tuple(int(v) for v in bat_rng.integers(40, 220, 3))
        scene[y:y + 440, x:x + 316] = cd
    qs = app.find_cards(scene)
    check(f"batch finds 6 cards on table {bg}", len(qs) == 6 and
          all(120000 < cv2.contourArea(q.astype("float32")) < 165000 for q in qs),
          [int(cv2.contourArea(q.astype("float32"))) for q in qs])
# batch: four cards lying against each other in a square (they merge into blobs)
touch = np.full((1280, 720, 3), (45, 58, 75), np.uint8)
cv2.randn(touch, (45, 58, 75), (12, 12, 12))
for i, (x, y) in enumerate(((70, 170), (400, 170), (70, 600), (400, 600))):
    cd = np.full((430, 308, 3), (60, 205, 235) if i in (0, 3) else (200, 200, 205), np.uint8)
    cd[16:414, 14:294] = (60 + 40 * i, 150, 200 - 30 * i)
    touch[y:y + 430, x:x + 308] = cd
    cv2.line(touch, (x, y + 429), (x + 307, y + 429), (35, 40, 50), 2)      # a thin shadow between rows
qs = app.find_cards(touch)
check("batch finds 4 touching cards", len(qs) == 4 and
      all(105000 < cv2.contourArea(q.astype("float32")) < 160000 for q in qs),
      [q.astype(int).tolist() for q in qs])
# batch: a 2 x 2 group with only thin gaps merges into one card-shaped block
blk = np.full((1280, 720, 3), (45, 58, 75), np.uint8)
cv2.randn(blk, (45, 58, 75), (12, 12, 12))
for i, (x, y) in enumerate(((66, 190), (378, 196), (66, 626), (378, 632))):
    cd = np.full((428, 304, 3), (60, 205, 235) if i in (0, 3) else (200, 200, 205), np.uint8)
    cd[16:412, 14:290] = (70 + 40 * i, 170, 210 - 30 * i)
    blk[y:y + 428, x:x + 304] = cd
qs = app.find_cards(blk)
check("batch splits a 2x2 block", len(qs) == 4 and
      all(105000 < cv2.contourArea(q.astype("float32")) < 160000 for q in qs),
      [q.astype(int).tolist() for q in qs])
# sideways cards: a single sideways card must not be mistaken for a 2x2 group
side = np.full((1080, 1920, 3), (45, 58, 75), np.uint8)
cv2.randn(side, (45, 58, 75), (12, 12, 12))
for i in range(3):
    cd = np.full((440, 316, 3), (200, 200, 205), np.uint8)
    cd[18:422, 14:302] = (200, 205, 210)
    cd[40:230, 20:296] = (90 + 30 * i, 120, 160)        # picture box: dark edge across the middle
    cd[232:236, 14:302] = (30, 30, 30)
    side[300:616, 200 + i * 560:640 + i * 560] = cv2.rotate(cd, cv2.ROTATE_90_CLOCKWISE)
qs = app.find_cards(side)
check("sideways cards found whole", len(qs) == 3 and
      all(120000 < cv2.contourArea(q.astype("float32")) < 165000 for q in qs),
      [int(cv2.contourArea(q.astype("float32"))) for q in qs])
check("clear name asked alone", app.lookup_names([("Bronzor", 0.99), ("Bronzong", 0.79)]) == ["Bronzor"])
check("tied names asked together", app.lookup_names([("Nidoran ♂", 0.97), ("Nidoran ♀", 0.97), ("Nidorino", 0.7)])
      == ["Nidoran ♂", "Nidoran ♀"])
check("unsure names asked together", len(app.lookup_names([("Pikachu", 0.8), ("Raichu", 0.6), ("Pichu", 0.5)])) == 3)

CORNER = {"calls": 0}


def corner_engine(img):        # nothing readable in the long strip; the number shows up in a corner crop
    h, w = img.shape[:2]
    CORNER["calls"] += 1
    lines = [("43/108", 0.8)] if 3 < w / h < 7 and CORNER["calls"] > 3 else []
    return [[[[0, 10], [100, 10], [100, 40], [0, 40]], t, c] for t, c in lines], 0.01


app._OCR["engine"] = corner_engine
g, raw = app.read_number(IMAGES["img://sv1-63"].copy(), sets)
check("number found in a corner crop", g and g[0]["number"] == "43" and g[0]["total"] == "108", (g, raw))
app._OCR["engine"] = fake_engine

# ------------------------------------------------------------------ tests: windows (fake screen)
app.CameraStream = type("Cam", (), {"__init__": lambda self, *a, **k: setattr(self, "state", "none"),
                                    "stop": lambda self: None, "send": lambda self, *a: None,
                                    "latest": lambda self: (None, 0), "index": 0})
root = app.tk.Tk()
a = app.ScannerApp(root)
check("app starts with prices off", a.prices_on is False)
check("price columns hidden", "each" not in a.tree._opts.get("displaycolumns", ["each"]))
a.catalog, a.sets = cat, sets
OCR["title"] = [("Pikachu", 0.9)]
OCR["number"] = [("025/165", 0.9)]
evs = []
res = app.recognize([IMAGES["img://sv3pt5-25"].copy()], cat, emit=lambda k, v: evs.append((k, v)), sets=sets)
dlg = app.AddCardDialog(root, [IMAGES["img://sv3pt5-25"].copy()], cat, "reverseHolofoil", replay=evs)
dlg._replay(evs)
check("dialog shows printings", dlg.matches and dlg.cands_are_prints and dlg.tree.selection() == ("0",))
check("dialog offers finishes", dlg.finish_var.get() == "Reverse holo", dlg.finish_var.get())
dlg.add()
check("dialog result", dlg.result and dlg.result["finish"] == "reverseHolofoil" and dlg.result["qty"] == 1
      and dlg.result["sid"] == "sv3pt5-25" and "final" not in dlg.result)
card = dlg.result
card.update(id="x1", scanned_at=time.time(), price_added=card["price"], image="")
a.add_to_collection(card)
a.add_to_collection(dict(card, qty=2, id="x2"))
check("same printing adds up", len(a.cards) == 1 and a.cards[0]["qty"] == 3)
a.refresh_table()
a.tree.selection_set(a.cards[0]["id"])
a.flip_selected()
check("change finish cycles", a.cards[0]["finish"] == "textureFoil", a.cards[0]["finish"])
a.flip_selected()
check("change finish wraps round", a.cards[0]["finish"] == "normal", a.cards[0]["finish"])
for _ in range(3):
    a.toggle_finish()
check("T key reaches texture foil", a.finish.get() == "textureFoil", a.finish.get())
a.toggle_finish()
check("T key wraps to normal", a.finish.get() == "normal")

dlg2 = app.AddCardDialog(root, [], cat, "normal")
dlg2.name_var.set("025/165")
dlg2.search()
dlg2._on_number(dlg2._job, True, app.cards_by_number("025", "165"), "025", "165", None, None)
check("typed number finds card", dlg2.matches and dlg2.matches[0]["sid"] == "sv3pt5-25")
dlg2._on_printings(dlg2._job, True, app.search_by_name("Pikachu"))
check("load printings by name", len(dlg2.matches) == 3)

a.set_option("prices_on", True)
check("prices can be turned on", a.prices_on and "each" in a.tree._opts["displaycolumns"])
dlg3 = app.AddCardDialog(root, [], cat, "normal", show_prices=True)
dlg3._fill_printings(app.search_by_name("Pikachu"))
check("dialog price column", any("$" in str(v.get("values")) for v in dlg3.tree._rows.values()))
a.set_option("prices_on", False)

for cls in (app.SettingsWindow, app.StatsWindow, app.PricesWindow, app.RecentWindow, app.ImportWindow):
    cls(root, a)
check("windows build", True)
pw = app.PricesWindow(root, a)
pw.start()
check("price refresh blocked when off", "turned off" in pw.prog.get())
iw = app.ImportWindow(root, a)
iw.text.get = lambda *x: "4 Pikachu MEW 25\n2 Raichu SVI 63"
iw.compare()
check("import compare runs", iw.cmp["need"] == 6)
a.debug_var.set(True)
a.on_debug_change()
check("ticking diagnostics makes the folder", app.DEBUG_DIR.is_dir())
# the webcam turns off while the phone link is open (setting on by default)
class FakeLink:
    def __init__(self, *a, **k):
        import queue as _q
        self.incoming, self.received, self.stopped = _q.Queue(), 0, False

    def start(self):
        pass

    def stop(self):
        self.stopped = True


app.PhoneLink = FakeLink
app.PhoneWindow = lambda *a, **k: fake_env.FakeWidget()
started = []
real_start = a.start_camera
a.start_camera = lambda: (started.append(1), real_start())
a.stream = app.CameraStream()
a.open_phone()
check("webcam off while phone is open", a.camera_paused and a.stream is None)
a._update_preview_once()
check("preview explains the webcam is off", "phone" in str(a.canvas.itemconfig.call_args))
a.snap()
check("snap explains the webcam is off", "phone" in str(app.messagebox.showinfo.call_args))
a.close_phone()
check("webcam back when phone closes", not a.camera_paused and started)
a.set_option("phone_camera_off", False)
a.open_phone()
check("setting off keeps the webcam on", not a.camera_paused)
a.close_phone()
a.set_option("phone_camera_off", True)
a.show_find(dict(a.cards[0]))
check("find runs", True)
a.export_view
a.on_close()
print(f"All {len(PASSED)} checks passed.")
