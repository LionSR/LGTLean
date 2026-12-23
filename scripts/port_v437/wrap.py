import glob,re
for f in glob.glob('LGTLean/**/*.lean',recursive=True):
    L=open(f).read().split('\n'); ch=False; i=0
    while i<len(L):
        l=L[i]
        if len(l)>100:
            k=l.rfind(', ',0,100)
            if k<0: print('MANUAL',f,i+1,l); i+=1; continue
            ind=len(l)-len(l.lstrip())
            s=l.lstrip()
            if re.match(r"(·|rw|simp|simpa|conv|exact|erw|refine|have|nth_rw|·)",s): 
                ind+=2
                if s.startswith('· '): ind+=2
            rest=l[k+2:]
            L[i]=l[:k+1]
            # merge with next line when it is a continuation with the same indentation
            nxt=L[i+1] if i+1<len(L) else ''
            nind=len(nxt)-len(nxt.lstrip())
            if rest.endswith(',') and nind==ind and len(nxt)+len(rest)+1<=100: L[i+1]=' '*ind+rest+' '+nxt.lstrip()
            else: L.insert(i+1,' '*ind+rest)
            print(f,i+1); print(L[i]); print(L[i+1]); ch=True
        i+=1
    if ch: open(f,'w').write('\n'.join(L))
