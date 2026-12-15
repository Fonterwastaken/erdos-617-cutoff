"""Read the public source archive without executing its contents."""
from pathlib import Path
import zipfile, json, hashlib, re, sys
p=Path(sys.argv[1]); z=zipfile.ZipFile(p)
names=z.namelist()
assert all(not Path(n).is_absolute() and ".." not in Path(n).parts for n in names)
print("Archive SHA256", hashlib.sha256(p.read_bytes()).hexdigest())
print("Lean files",sum(n.endswith(".lean") for n in names))
for n in names:
    if n.endswith(("rows.tsv","rectangles.tsv","cover.tsv","Plan.lean","Arithmetic.lean","Erdos617.lean","README.md","lean-toolchain","lakefile.toml")):
        print("SOURCE",n)
        s=z.read(n).decode()
        print("LINES",len(s.splitlines()))
        if n.endswith(".tsv"):
            print("\n".join(s.splitlines()[:3]))
        elif n.endswith(("Arithmetic.lean","Erdos617.lean","Plan.lean")):
            for i,l in enumerate(s.splitlines(),1):
                if re.search(r"\b(?:def|theorem|lemma|structure)\b.*(?:rowOK|fixed|scheduleOK|completeCheck|uniform|eps|rankApplies|seed|star|load)",l):
                    print(i,l)
        else:
            print(s[:7000])
receipt={"sha256":hashlib.sha256(p.read_bytes()).hexdigest(),"lean_file_count":sum(n.endswith(".lean") for n in names),"names":names,"target":999,"status":"SOURCE_INSPECTED_NOT_PROVED"}
Path("v40-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
