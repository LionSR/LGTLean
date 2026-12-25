import re,sys,collections
log=open(sys.argv[1]).read().replace('\r','\n')
fix=collections.defaultdict(set)
for m in re.finditer(r"^warning: (LGTLean/\S+?\.lean):(\d+):(\d+): Numeric projections are disallowed\.\n\n\s*\[apply\] Instead, use `\.(\w+)`",log,re.M):
    fix[m[1]].add((int(m[2]),int(m[3]),'num',m[4]))
for m in re.finditer(r"^warning: (LGTLean/\S+?\.lean):(\d+):(\d+): This simp argument is unused:\n  (.*)$",log,re.M):
    fix[m[1]].add((int(m[2]),int(m[3]),'simp',m[4]))
n=k=0
for f,S in fix.items():
    L=open(f).read().split('\n')
    for l,c,t,x in sorted(S,reverse=True):
        s=L[l-1]
        if t=='num':
            if s[c-1:c+1] in('.1','.2','.3','.4','.5','.6') : L[l-1]=s[:c]+x+s[c+1:]; n+=1
            else: print('SKIP',f,l,c,x,s)
        else:
            if s[c:c+len(x)]!=x: print('SKIP',f,l,c,x); continue
            a,b=s[:c],s[c+len(x):]
            if b.startswith(', '): L[l-1]=a+b[2:]
            elif b==',': L[l-1]=a.rstrip() if a.strip() else None
            elif a.endswith(', '): L[l-1]=a[:-2]+b
            elif not a.strip() and L[l-2].endswith(','): L[l-2]=L[l-2][:-1]+b; L[l-1]=None
            elif a.endswith('simp [') and b.startswith(']'): L[l-1]=a[:-2]+b[1:]
            else: print('SKIP2',f,l,c,x,s); continue
            k+=1
        
    open(f,'w').write('\n'.join(y for y in L if y is not None))
print(n,k)
