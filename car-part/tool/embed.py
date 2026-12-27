"""Puts the built car part into page2car.py and page2car-no.py. With --check it only compares."""
import base64, io, pathlib, re, sys, textwrap, zipfile

built = zipfile.ZipFile(sys.argv[1])
ok = True
for script in sorted(pathlib.Path(__file__).resolve().parents[2].glob("page2car*.py")):
    text = script.read_text(encoding="utf-8")
    old = zipfile.ZipFile(io.BytesIO(base64.b64decode(re.search(r'TEMPLATE = """(.*?)"""', text, re.S).group(1))))
    if "--check" in sys.argv:
        diff = [n for n in sorted(set(built.namelist()) | set(old.namelist()))
                if n not in built.namelist() or n not in old.namelist() or built.read(n) != old.read(n)]
        print(script.name, "matches the source" if not diff else "DIFFERS: " + ", ".join(diff))
        ok = ok and not diff
        continue
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w") as z:
        for n in built.namelist():
            z.writestr(zipfile.ZipInfo(n, (1980, 1, 1, 1, 1, 2)), built.read(n), zipfile.ZIP_DEFLATED, 9)
    blob = "\n".join(textwrap.wrap(base64.b64encode(out.getvalue()).decode(), 120))
    text = re.sub(r'TEMPLATE = """.*?"""', lambda m: 'TEMPLATE = """\n' + blob + '\n"""', text, flags=re.S)
    script.write_text(text, encoding="utf-8")
    print("updated", script.name)
sys.exit(not ok)
