"""One Order supplement. Run under Lean 4.19.0 with matching Mathlib on LEAN_PATH."""
from pathlib import Path
import os, re, shutil, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parent
src=(root/'SmallCases.lean').read_text(encoding='utf-8')
if not __debug__:raise SystemExit("Enable assertions")
lean=shutil.which("lean")
if lean is None:raise SystemExit("Lean is required")
version=subprocess.check_output([lean,'--version'],text=True).strip()
print(version)
assert 'version 4.19.0,' in version
prefix=subprocess.check_output([lean,'--print-prefix'],text=True).strip()
lean=str(Path(prefix)/'bin'/('lean.exe' if os.name=='nt' else 'lean'))
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p)
decls=re.findall(r'^theorem (\w+)',src,re.M)
assert len(decls)==len(set(decls))==16
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',src)
def build(source):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/'SmallCases.lean').write_text(source,encoding='utf-8')
        return subprocess.run([lean,'-DautoImplicit=false','-DwarningAsError=true','SmallCases.lean'],
            env=env,cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8')
r=build(src)
if r.returncode:raise SystemExit(r.stdout)
reports=re.findall(r"'OneOrder\.Small\.(\w+)' depends on axioms: \[([^\]]*)\]",r.stdout)
assert [n for n,_ in reports]==decls
assert all(set(a.split(', '))<={'propext','Classical.choice','Quot.sound'} for _,a in reports)
print(r.stdout,end='')
edits=[('charge only the last weight at the second step','then X.2 + Y.2 else X.2 + Y.2 + Z.2','then Y.2 else X.2 + Y.2 + Z.2'),
       ('reduce the three-job uniform guarantee','has3 2 X Y Z := by\n  obtain','has3 (19/10) X Y Z := by\n  obtain'),
       ('replace the scheduling value by the bidding value','(4,6)} (9/5)','(4,6)} (3/2)')]
def mutate(change):
    tag,old,new=change
    assert src.count(old)==1,tag
    r=build(src.replace(old,new))
    assert r.returncode and 'error:' in r.stdout,tag
    return 'Rejected alteration: '+tag+' | '+next(l for l in r.stdout.splitlines() if 'error:' in l)[:130]
with ThreadPoolExecutor(2) as workers:
    for line in workers.map(mutate,edits): print(line)
print("PASS. 16 theorem reports and 3 rejected alterations.")
