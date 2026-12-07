# Pokemon Card Scanner

A Windows desktop app that identifies Pokémon cards from a webcam or a phone camera and keeps
sortable, exportable lists of your cards on your own computer. It is built for organising and
keeping track of a collection: install it, hold up a card, confirm the guess.

> This is an unofficial fan project. It is not affiliated with or endorsed by Nintendo, Creatures,
> GAME FREAK, The Pokémon Company, or the Pokémon TCG API. The card reader can be wrong. Read the
> [Warnings](#warnings) before relying on it for anything that matters.

---

## What it does

- **Scans cards** from a webcam, from your phone's camera, from a photo file, or by typing a
  name or the number at the bottom of the card (for example `025/165`, or `SVI 25`).
- **Shows a guess list** with the card picture next to each guess, so you can pick the right
  one at a glance. You always confirm before a card is added.
- **Finds the exact printing.** Many cards share a name (there are hundreds of Pikachu), so the
  app reads the number at the bottom and compares the picture to tell them apart.
- **Keeps track of the finish:** Normal, Holo, Reverse holo, Texture foil, 1st Edition and so on.
- **Counts copies.** Scanning the same printing and finish again adds to its quantity.
- **Sorts and filters** by name, set, quantity, scan order, card type (Pokémon / Trainer / Energy)
  and energy type.
- **Exports** your list to a text file, a Pokémon TCG Live style list, or a CSV spreadsheet.
- **Saves everything locally** in your Documents folder. No account, no cloud.
- **Updates itself** with one click.
- **Prices are optional and OFF by default** (see [Prices](#prices-off-by-default)).

---

## Install

1. Run `Pokemon-Card-Scanner-Setup.exe` and follow the steps. It installs for your user only and
   does not ask for administrator rights. Nothing else needs to be installed.
2. Windows may show a blue **"Windows protected your PC"** screen because the installer is not
   code-signed. Click **More info**, then **Run anyway**. See [Warnings](#warnings).
3. Start **Pokemon Card Scanner** from the Start menu or the desktop shortcut.

The first time it starts, the app downloads the list of every card name in the background. That
takes a few minutes. You can scan straight away; suggestions just get better once it has finished.

To update later, use the **Update** button in the app. You do not need to uninstall first.

---

## How to use it

### Scan with the webcam
1. Put a card in front of the camera, fill the frame, hold it flat, and keep light on it
   without glare (holo cards reflect a lot, so tilt them slightly away from the lamp).
2. The status pill under the camera tells you what to fix: *Place the card inside the frame*,
   *Too dark*, *Blurry*, *Ready*.
3. Press **Space** (or click **Snap card**). A window opens with the straightened photo and a
   list of best guesses with pictures.
4. Pick the right printing, choose the finish, set the quantity, and click **Add card**.

### Card type: Pokémon, Trainer or Energy
Under **Capture** there is a **Card type** switch (key **M** cycles it). It tells the reader where
to look for the name:

- **Pokémon** - the name at the top-left (HP at the top-right is ignored).
- **Trainer** - Items, Supporters, Stadiums and Tools, whose name can sit lower on the card.
- **Energy** - basic Energy cards share one name across many sets, so the number at the bottom
  and the picture decide which printing it is.

### The number at the bottom
Every card has a collector number at the bottom, like `025/165`: card 25 of a set with 165 cards.
Newer cards also print a short set code such as `SVI`. The app reads it and uses both parts: the
first number is the card, the second number (or the code) tells it the set. When they match, the
app says so and selects that printing for you. If the number can't be read, nothing is lost: the
name and the picture still work. You can also type it: `025/165` or `SVI 25` in the name box, or
in the two small boxes under *Printings*. Turn reading off in **Settings > General** only if your
camera is too blurry to read it.

### Finishes
The **New scans are** switch (key **T**) sets the finish you usually scan: Normal, Holo,
Reverse holo or Texture foil. In the confirm window the **Finish** list shows the finishes that
printing comes in (when the card database knows them), plus **Texture foil**, which is always on
offer because the card database doesn't record it (so it has no price either). **Change finish** under your list (key **F**) moves the
selected cards to the next finish. The app can't see the finish from the photo, so check it
yourself.

### When scanned: Add or Find
The **When scanned** switch (key **S**):

- **Add to deck** - confirm the card and it is added to the deck you are showing.
- **Find a card** - scan a card to see which decks it is in and how many copies you have.
  An exact match on printing is marked with `*`. **Go to deck** jumps to it.

### Batch mode: many cards in one photo
Switch **Capture** to **Batch** (key **B**).

1. Spread the cards out on a plain table, **not touching**. Pokémon card edges are yellow or
   silver, so a **dark, plain table should work best** (this has not been tested with real
   Pokémon cards yet). Keep them all in the camera view in good light.
2. Press **Snap** once (or use **Photo file...** / the phone link with a picture of the table).
3. The app cuts each card out and reads them all (you can press **Stop reading**).
4. Then you confirm them one at a time. Cards it **can't tell go to the back of the line**, and
   you can press **Set aside** on any card to do it last.

Aim for 6 to 9 cards per photo on a 1080p webcam; the phone camera gives a sharper picture.
Batch mode only adds cards and uses the same Card type for every card, so keep Trainers and Energy
in their own batches.

### Auto mode
Switch **Capture** from *Manual* to *Auto*. When the card is sharp and held still for about a
second, the app snaps it for you and opens the same confirm window, so nothing is added without
your OK. Take the card away before showing the next one.

### Scan with your phone
1. Click **Phone...**. A QR code appears.
2. Connect your phone to the **same Wi-Fi** as the PC and scan the QR code with the phone's camera.
3. The first time, Safari or Chrome says the connection is not private. That is expected (see
   [How the phone link works](#how-the-phone-link-works)). On an iPhone tap **Show Details**,
   then **visit this website**. Then allow the camera.
4. Hold a card inside the frame on your phone. When it is sharp and still, the phone sends one
   full-resolution photo to the PC, where you confirm it.
5. While the phone window is open the webcam is switched off (its light goes out and the PC does
   less work); it comes back when you close the phone window. Turn this off in **Settings > General**
   if you want both at once.
6. Don't want it to send by itself? Turn **Auto send** off on the phone page. The frame still turns
   green when the card is ready, and you press **Send this card**. The phone remembers your choice.

### Add without a camera
Click **Add by name / number...** and type part of a name (suggestions appear as you type), or
the number from the bottom of the card such as `025/165`.

### Decks (keeping separate lists)
Above the list is a **Deck** box. Each deck is its own list: one per binder, box, set or trade pile.
**New deck** (Ctrl+N), **Rename**, **Delete** (moves it to `Decks/Deleted/`), and **D** goes to the
next deck. New scans go into the deck you are showing.

### Your list
- **Qty** shows how many copies you have. Use **+1** and **-1** on the selected rows.
- **Change finish** moves the selected cards to their next finish. **Remove** deletes them.
- **Type**, **Energy** and **Sort** change what is shown. The tiles at the top count the cards.
- **Export view** / **Export all** save a readable text report. **My files** opens your data folder.

### Export for other websites
**Export for websites...** makes either:

- a **Pokémon TCG Live style list**, grouped under `Pokémon:`, `Trainer:` and `Energy:` with lines
  like `4 Pikachu ex SVI 57`. The finish isn't part of this format. Older sets that have no set code
  get the name only.
- a **CSV file** with quantity, name, set, set code, number, printed total, finish, rarity and card id,
  for spreadsheets and collection sites.

These formats have not been tested against every site. Check the preview a site shows before
you confirm an import.

### Import a list and compare
**Import a list...** takes a pasted Pokémon TCG Live list, a plain list (`4 Pikachu ex`) or one of
this app's own CSV exports, and shows what you have, what you only partly have and what is missing.
**Copy missing list** gives you a shopping list.

### Deck stats
**Deck stats** opens a window that updates as the deck changes: card types, Trainer kinds, energy
types, rarity, sets, and the cards you have most copies of.

### Prices (off by default)
Prices are **turned off** when you install the app, because the only price data available is
out of date. Turn them on in **Settings > Prices** if you still want a rough idea. Read the
warning there first:

- Prices come from the Pokémon TCG API, which **stopped updating them in October 2026**. They are
  **last-known prices**, not current ones, and many cards have none (`n/a`).
- The API itself is being shut down by its owners. Access is only promised until **1 March 2027**.

With prices on, the list gets *Each*, *Change* and *Total* columns, the tiles show values, and
**Prices...** can refresh the stored prices and highlight cards above an amount you choose.

### Recent adds and Undo
**Recent adds / Undo** (or **Ctrl+Z** for the very last one) lists the last 20 cards you added and
takes back just that add. It works across decks and survives closing the app.

### Looks, performance, backups and keys
These work the same as in the MTG Card Scanner:

- **Settings > Appearance**: themes (Midnight, Grass, Fire, Water, Lightning, Psychic, High
  contrast), accent colour, header picture, animations, row height and text size. No card art is used.
- **Settings > Performance**: Smooth / Balanced / Light. Pick a lighter level if the live picture lags.
- **Settings > Data**: back up and restore your decks, automatic backups on close, and how many
  diagnostic pictures to keep.
- **Settings > Keys**: every action can have its own key. Defaults: Space snap, A Manual/Auto,
  S scan action, B batch, T finish for new scans, M card type, P phone, O photo file, N add by name,
  + and - quantity, F change finish, Delete remove, Ctrl+N new deck, D next deck, Ctrl+E export view,
  Ctrl+Z undo, Ctrl+comma settings, Ctrl+Q exit.

---

## How it works

1. **Finding the card.** The app looks for a card-shaped outline and straightens it into a flat,
   upright image, even if the card is tilted.
2. **Reading the name.** It reads the top of the card with an offline text reader that is bundled
   inside the app, and ignores words like BASIC, STAGE 1 and the HP.
3. **Matching the name.** The text is compared with a local list of every card name (downloaded
   once, refreshed every two weeks), which fixes misreads.
4. **Reading the number.** The small print along the bottom is read for a number like `025/165`
   and a set code like `SVI`. Codes are checked against the real list of sets.
5. **Choosing the printing.** Every printing of the likely names is fetched in one request. Each
   one is scored on the name, the number and how much its official picture looks like your photo.
6. **You confirm.** Nothing is added until you click **Add card** (Ctrl+Enter also works).

### How the phone link works
The PC runs a small web page that only your local network can reach. The QR code contains its
address, which includes a long random secret. Phone browsers only allow camera access on secure
`https://` pages, so the app creates its own certificate (in `PhoneCertificate`). It is encrypted
but not vouched for by a public authority, which is why the browser warns you the first time.

---

## Where your data lives

`Documents/Pokemon Card Scanner/`

| Item | What it is |
| --- | --- |
| `Decks/` | One file per deck (`Deck name.json`). Back these up to keep your lists safe |
| `Decks/Deleted/` | Decks you deleted, kept until you remove them |
| `settings.json` | Your settings and key binds |
| `Scans/` | A photo of every card you scanned |
| `Exports/` | Default place for exported files |
| `card_names.json`, `sets.json` | Cached lists of card names and sets |
| `PhoneCertificate/` | The phone link's certificate and private key |
| `Debug/` | Diagnostic pictures. Made when you tick *Save diagnostic pictures*; open it from **Settings > Data** |
| `Backups/` | Safety copies and automatic backups |
| `recent_adds.json` | The last 20 adds, for Undo |
| `error log.txt` | Only exists if something went wrong; send it if you report a problem |

---

## Warnings

**The card database**
- Card names, sets, numbers and pictures come from the **Pokémon TCG API**, a service its owners
  have deprecated. It is only promised to keep working until **1 March 2027**, and it sometimes
  fails a request that works a moment later (the app tries again once). If it stops, the app can't
  look cards up until it is switched to another source. Your saved decks are not affected.
- New sets released after the service stops updating will not be found.

**Accuracy**
- The card reader is not perfect. Dim light, glare, holo shine, a blurry webcam, sleeves, worn
  cards, full-art and special frames, and non-English cards can all cause wrong guesses. Check the
  guess, the set and the number before you click **Add card**.
- The **finish is not detected** from the photo. Choose it yourself.
- **Recognition has not been tuned on real cards yet.** Where the app looks for the name, the
  number and the picture are first guesses. Expect to pick the printing by hand more often until
  they are adjusted from real photos (see [Troubleshooting](#troubleshooting)).
- English cards only.

**Prices** (only if you turn them on)
- They are last-known prices from October 2026 or earlier, often missing, and never updated again.
  They are not offers, buylist prices or appraisals. Do not use them to buy, sell, trade or insure cards.

**Internet and privacy**
- The app needs the internet to look up cards. Card names and numbers you scan are sent to the
  card database. Your photos are not uploaded; they are analysed on your PC.
- The app asks the database at most about once every two seconds, because use without a key has
  low limits. If you see *the card database is busy*, wait a minute.
- The update check contacts GitHub (`api.github.com`) and sends no personal data. You can turn it
  off in Settings.

**Phone link**
- Use it only on a network you trust, such as your own home Wi-Fi. Anyone on the same network who
  gets the link could send pictures to your app.
- When Windows asks about the firewall, choose **Private networks** only.
- Guest networks and routers with "client isolation" stop the phone and PC reaching each other.
- The certificate warning on the phone is expected, but don't tap through that kind of warning on
  other websites.

**Windows and security software**
- The installer is **not code-signed**, so Windows SmartScreen shows "Windows protected your PC",
  and some antivirus programs may flag it. Only install copies built from your own GitHub repository.
- The update button downloads and runs an installer from your repository's releases. Keep that
  GitHub account secure (use two-factor authentication).

**Your data**
- Everything is stored in plain files. Back up `Documents/Pokemon Card Scanner/` if your
  collection matters. Uninstalling the app does not delete it.
- *Remove*, and *-1* on a card with quantity 1, delete rows (Undo only covers adds).

**General**
- This software is provided as is, with no warranty. It is a hobby tool for organising cards.
- Pokémon, the Pokémon TCG, card names, artwork and symbols are trademarks and property of
  Nintendo, Creatures, GAME FREAK and The Pokémon Company. Card data and images come from the
  Pokémon TCG API. This project is not affiliated with any of them and uses no official logos.

---

## Troubleshooting

| Problem | Try this |
| --- | --- |
| *No camera found* | Close other apps using the camera, try another camera number under **Camera**, or use Phone / Photo file |
| Status keeps saying *Blurry* | Add light, hold the card steadier, or lower the sharpness setting in **Settings > Scanning** |
| Right name, wrong printing | Check the number at the bottom and type it in the two boxes under *Printings* (for example 25 and 165) |
| Trainer or Energy names not read | Switch **Card type** to Trainer or Energy first |
| *The card database is busy* | Wait about a minute, then try again |
| No suggestions while typing | The card name list is still downloading on first start; give it a few minutes |
| Phone can't connect | Same Wi-Fi? Not a guest network? Firewall prompt allowed? |
| *No release found* when updating | Make sure the GitHub repository is public and the build finished with a green check |

To help tune the reader, turn on **Camera > Save diagnostic pictures**, scan a few cards, then click
**Settings > Data > Open the diagnostics folder** (it is `Documents/Pokemon Card Scanner/Debug/`). Each scan saves `result.txt` (what was read and how each
guess scored) and the crops it looked at: `crop_title.jpg`, `crop_number.jpg` and `crop_art.jpg`.
Sending those is the fastest way to improve the reading.

---

## For the person who builds it (developer notes)

- The app is one Python file, `pokemon_card_scanner.py` (Tkinter, OpenCV, RapidOCR, Pillow,
  requests, cryptography). Run from source with `pip install -r requirements.txt` then
  `python pokemon_card_scanner.py`.
- All card-database code is in the section headed *card data (Pokémon TCG API)*, plus the
  `NameCatalog` and `SetCatalog` classes. Swapping the data source means rewriting that section.
- Where the reader looks on a card is set by `TITLE_BOXES`, `NUMBER_BOX` and `ART_BOX`. Tune them
  from the `crop_*.jpg` diagnostic pictures of real cards.
- Tests: `python tests/test_app.py` runs the logic and window code with a fake screen, a fake text
  reader and a fake card database.
- **Building:** push to the repository's `main` branch (or click *Run workflow* on the **Actions**
  tab). The workflow builds with PyInstaller, wraps it with Inno Setup (`installer.iss`), and
  attaches `Pokemon-Card-Scanner-Setup.exe` to a new **release**.
- **Versions:** `APP_BASE_VERSION` in the Python file plus the workflow run number.
- The repository must be **public** for the Update button to work without a sign-in.
- Don't reduce `REQUEST_GAP`: it keeps the app within the card database's limits.
- Before sharing publicly, check The Pokémon Company's own rules for fan projects and adjust
  the name and disclaimer if needed.
