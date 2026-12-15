"""Prepare an uncompiled, conditional Lean integration into a hash-verified
local upstream reconstruction. Does NOT download or execute upstream code.
Use a fresh destination. Build only +Candidate9300; legacy 9825 targets are not
part of this test. Never advertise Candidate9300 as an unconditional theorem.
"""
import argparse,hashlib,re,shutil,json
from pathlib import Path
HERE=Path(__file__).resolve().parent
PIN='ae193aeb7acba177219a70394197460b6ce2701d'
ALLOWED={'Cutoff298/CaseAMass.lean','New617/Config.lean','New617/Rank.lean','New617/RankCredit.lean','New617/RankRestart.lean','New617/Frame.lean'}
def run(root,manifest,dest,overlay):
 assert not dest.exists(), 'destination must be fresh'
 assert hashlib.sha256(manifest.read_bytes()).hexdigest()=='c747212a6f82589b76f66f5e70cb2c39748d7484eaffbb1bc914974d3f01ff42', 'wrong pinned manifest'
 entries={n:h for h,n in (l.split() for l in manifest.read_text().splitlines())}
 assert len(entries)==174, 'expected pinned 174-file manifest'
 assert entries['New617/Config.lean']=='2c3dfb6c54b2d3f6ee01cba4641bd685db1f56f718b009b37bcbfffe84576073'
 for n,h in entries.items():
  path=Path(n);assert not path.is_absolute() and '..' not in path.parts
  assert hashlib.sha256((root/path).read_bytes()).hexdigest()==h,n
 dest.mkdir(parents=True)
 for n in entries:
  t=dest/n;t.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(root/n,t)
 counts={};unreviewed=[]
 for p in dest.rglob('*.lean'):
  rel=p.relative_to(dest).as_posix();s=p.read_text()
  if re.fullmatch(r'New617/Table\d+\.lean',rel) or rel=='New617/Selector.lean':
   p.unlink();continue
  if rel in ALLOWED:
   assert '9825' in s,rel;counts[rel]=s.count('9825');s=s.replace('9825','9300')
   if rel=='New617/RankCredit.lean':
    assert '(1629:ℝ)/10000' in s and '0.8371' in s
    s=s.replace('(1629:ℝ)/10000','(2288:ℝ)/10000').replace('0.8371','0.7712')
   p.write_text(s)
  elif re.search(r'(?<!\d)9825(?!\d)', s) and rel not in {'New617/StrongPair.lean','Bound.lean','Result.lean','Challenge.lean'}:
   unreviewed.append(rel)
 assert set(counts)==ALLOWED,counts
 assert not unreviewed,('additional threshold dependencies require review',unreviewed)
 # Keep legacy StrongPair, Result, Bound and Challenge untouched but not imported.
 # Only candidate dependency build is supported.
 files=list((overlay/'New617').glob('Table*.lean'));assert len(files)==20
 for f in files+ [overlay/'New617/Selector.lean']:
  shutil.copyfile(f,dest/'New617'/f.name)
 shutil.copyfile(HERE/'Candidate9300.lean',dest/'Candidate9300.lean')
 lake=dest/'lakefile.toml';lake.write_text(lake.read_text()+'\n[[lean_lib]]\nname = "Candidate9300"\n')
 (dest/'INTEGRATION_RECEIPT.json').write_text(json.dumps({'upstream':PIN,'input_files_hash_checked':len(entries),'replaced_literals':counts,'status':'UNCOMPILED CONDITIONAL CANDIDATE'},indent=2)+'\n')
 print('Prepared conditional candidate. Next: cd',dest,'&& lake build +Candidate9300')
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('root',type=Path);p.add_argument('manifest',type=Path);p.add_argument('dest',type=Path);p.add_argument('overlay',type=Path);a=p.parse_args();run(a.root,a.manifest,a.dest,a.overlay)
