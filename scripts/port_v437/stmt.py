# compare declaration headers (text from theorem/def/... to ':= ' at depth 0) old vs new after normalising projections
# usage: stmt.py [REV]  (default HEAD); run from the worktree root
import subprocess,re,sys
REV=sys.argv[1] if len(sys.argv)>1 else 'HEAD'
fs=[f for f in subprocess.run("git diff --name-only --diff-filter=MD "+REV,shell=True,capture_output=True,text=True).stdout.split() if f.endswith('.lean')]
def heads(t):
    t=re.sub(r'/-.*?-/','',t,flags=re.S); t=re.sub(r'--.*','',t)
    out=[];
    for m in re.finditer(r'^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|local) )*(theorem|lemma|def|abbrev|structure|class|instance)\b',t,flags=re.M):
        s=t[m.start():]; d=0;i=0
        while i<len(s):
            c=s[i]
            if c in '([{⟨⦃': d+=1
            elif c in ')]}⟩⦄': d-=1
            elif d==0 and s.startswith(':=',i): break
            elif d==0 and s[i]=='\n' and re.match(r'\n(where|  \||\n)',s[i:]): break
            i+=1
        out.append(' '.join(s[:i].split()))
    return out
def norm(h):
    h=re.sub(r'\.(val|property|isLt|is_lt|1|2)(?![A-Za-z0-9_])',lambda m:{'val':'.1','1':'.1'}.get(m.group(1),'.2'),h); return re.sub(r'\s+','',h)
n=0
for f in fs:
    o=heads(subprocess.run(["git","show",REV+":"+f],capture_output=True,text=True).stdout); w=heads(open(f).read())
    if len(o)!=len(w): print("COUNT",f,len(o),len(w))
    for a in o:
        if a in w: continue
        n+=1
        b=[x for x in w if norm(x)==norm(a)]
        if not b:
            print("==",f); print("OLD",a[:700]); 
            k=a.split()[1]; print("NEW",[x[:700] for x in w if x not in o and norm(x)not in map(norm,o)])
print(n)
