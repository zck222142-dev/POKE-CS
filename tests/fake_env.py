"""Fakes so the app can be imported and exercised without a screen, OCR engine or internet."""
import sys
import types
from unittest.mock import MagicMock


class FakeVar:
    DEFAULT = ""

    def __init__(self, master=None, value=None, **kw):
        self._v = self.DEFAULT if value is None else value

    def get(self):
        return self._v

    def set(self, v):
        self._v = v


class FakeWidget:
    _n = 0

    def __init__(self, *a, **kw):
        FakeWidget._n += 1
        self._opts = dict(kw)
        self._sel = ()
        self._rows = {}
        self._kids = []

    # anything not defined returns a harmless mock
    def __getattr__(self, name):
        if name.startswith("__"):
            raise AttributeError(name)
        m = MagicMock(name=name)
        object.__setattr__(self, name, m)
        return m

    # tree-like behaviour used by the app
    def insert(self, parent, index, iid=None, **kw):
        self._rows[str(iid)] = kw
        return iid

    def delete(self, *items):
        for i in items:
            self._rows.pop(str(i), None)

    def get_children(self, *a):
        return tuple(self._rows)

    def selection(self):
        return self._sel

    def selection_set(self, *items):
        flat = []
        for i in items:
            flat += list(i) if isinstance(i, (list, tuple)) else [i]
        self._sel = tuple(str(x) for x in flat)

    def exists(self, iid):
        return str(iid) in self._rows

    def winfo_exists(self):
        return True

    def winfo_children(self):
        return []

    def winfo_width(self):
        return 1200

    def winfo_height(self):
        return 800

    def winfo_rootx(self):
        return 0

    def winfo_rooty(self):
        return 0

    def winfo_screenwidth(self):
        return 1920

    def winfo_screenheight(self):
        return 1080

    def after(self, ms, fn=None, *a):
        return "after#1"

    def cget(self, k):
        return self._opts.get(k, "")

    def configure(self, **kw):
        self._opts.update(kw)

    config = configure

    def create_text(self, *a, **kw):
        return 1

    def create_image(self, *a, **kw):
        return 2

    def create_polygon(self, *a, **kw):
        return 3

    def create_oval(self, *a, **kw):
        return 4

    def create_rectangle(self, *a, **kw):
        return 5


def install():
    tk = types.ModuleType("tkinter")
    for name in ("Tk", "Toplevel", "Frame", "Label", "Canvas", "Text", "Entry", "Button", "Listbox"):
        setattr(tk, name, type(name, (FakeWidget,), {}))
    for name, d in (("StringVar", ""), ("BooleanVar", False), ("DoubleVar", 0.0), ("IntVar", 0)):
        setattr(tk, name, type(name, (FakeVar,), {"DEFAULT": d}))
    tk.TclError = type("TclError", (Exception,), {})
    tk.END = "end"
    ttk = types.ModuleType("tkinter.ttk")
    for name in ("Frame", "Label", "Button", "Entry", "Combobox", "Spinbox", "Treeview", "Scrollbar",
                 "Radiobutton", "Checkbutton", "Notebook", "Progressbar", "Scale", "Widget"):
        setattr(ttk, name, type(name, (FakeWidget,), {}))
    ttk.Style = lambda *a, **k: MagicMock()
    tk.ttk = ttk
    for sub in ("messagebox", "filedialog", "colorchooser"):
        m = MagicMock(name=sub)
        setattr(tk, sub, m)
        sys.modules["tkinter." + sub] = m
    sys.modules["tkinter"] = tk
    sys.modules["tkinter.ttk"] = ttk
    pil_tk = types.ModuleType("PIL.ImageTk")
    pil_tk.PhotoImage = lambda *a, **k: MagicMock()
    sys.modules["PIL.ImageTk"] = pil_tk
    import PIL
    PIL.ImageTk = pil_tk
