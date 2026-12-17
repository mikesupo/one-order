"""Run from the extracted package with Lean and Mathlib 4.19.0 on LEAN_PATH. Uses the SAIL directory."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
MODULES='Margin Groups Orders Table Rounding FactorFour Checks Expansion AllTargets Universal CommonCost Split Grid Count History Reach Bound Transfer Converse RecordBlocks'.split()
ALLOWED={'propext','Classical.choice','Quot.sound'}

def check_lean():
    lean=shutil.which('lean')
    if not lean:raise SystemExit('Missing Lean. See README.md for toolchain setup.')
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    print(version,flush=True)
    # Pin the executable before leaving the original elan toolchain directory.
    prefix=subprocess.check_output([lean,'--print-prefix'],text=True).strip()
    lean=str(Path(prefix)/'bin'/('lean.exe' if os.name=='nt' else 'lean'))
    if 'version 4.19.0,' not in version:raise SystemExit('Expected Lean 4.19.0')
    count=0
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        shutil.copytree(ROOT/'SAIL',folder/'SAIL',ignore=shutil.ignore_patterns('*.olean','*.ilean'))
        env=os.environ.copy()
        paths=[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
        env['LEAN_PATH']=os.pathsep.join([str(folder)]+paths)
        def run(args):
            return subprocess.run([lean,'-DwarningAsError=true']+args,env=env,cwd=folder,
                text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        for name in MODULES:
            path='SAIL/'+name
            source=(folder/(path+'.lean')).read_text(encoding='utf-8')
            if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source):
                raise SystemExit('Unexpected token in '+name)
            declarations=re.findall(r'^theorem (\w+)',source,re.M)
            proc=run(['-o',path+'.olean',path+'.lean'])
            print(proc.stdout,end='',flush=True)
            if proc.returncode:raise SystemExit(name+' failed')
            reports=re.findall(r"'SAIL\.(?:J3\.)?(\w+)' depends on axioms: \[([^\]]*)\]",proc.stdout)
            if [x for x,_ in reports]!=declarations:raise SystemExit('Missing axiom report in '+name)
            for x,axs in reports:
                if not set(re.split(r',\s*',axs)).issubset(ALLOWED):raise SystemExit('Unexpected axiom in '+x)
            count+=len(reports)
        print('Clean build passed:',len(MODULES),'modules,',count,'theorem reports.')
        for name,old,new in [
                ('Split','x-28*t ≤ p ∧ p ≤ x','x-4*t ≤ p ∧ p ≤ x'),
                ('Grid','∃ b : ℕ, 36*k^2 ≤ b','∃ b : ℕ, 72*k^2 ≤ b'),
                ('Count','U.card ≤ k^3','U.card ≤ 2*k^3'),
                ('History','(4-e)*(1+e/8) ≤ 4-e/2','(4-e)*(1+e/8) ≤ 4-e'),
                ('Bound','(4-e) * weighted U w','(4-2*e) * weighted U w'),
                ('Converse','R*(w (i+1)-w i) ≤ mass w (paid B i)','R*(w (i+1)-w i) ≤ 2 * mass w (paid B i)'),
                ('Converse','if j ∈ B then 2*n-j else j','if j ∈ B then 2*n-j else n-j'),
                ('RecordBlocks','toLex (n - b j,j)','toLex (n + b j,j)'),
                ('RecordBlocks','mass w (insert j P) ≤ R * mass w E','mass w (insert j P) ≤ R * mass w E + w j'),
                ('Transfer','def demand (i : ℕ) : ℝ := 2^i','def demand (i : ℕ) : ℝ := 1^i')]:
            src=(folder/'SAIL'/(name+'.lean')).read_text(encoding='utf-8')
            if src.count(old)!=1:raise SystemExit('Mutation target changed')
            (folder/'Mutation.lean').write_text(src.replace(old,new),encoding='utf-8')
            proc=run(['Mutation.lean'])
            if proc.returncode==0 or 'error:' not in proc.stdout:raise SystemExit('Negative control failed')
            print('Rejected proof mutation in',name,':',old,'->',new)
            print('  ',next(l for l in proc.stdout.splitlines() if 'error:' in l))
if __name__=='__main__':
    check_lean()
