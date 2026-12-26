"""python3 theirs.py FILE... : resolve every conflict hunk to the merged-in side, keeping the rest of the merge."""
import re,sys
for f in sys.argv[1:]:
    t=open(f).read()
    t,n=re.subn(r"<<<<<<< [^\n]*\n.*?(?:\|\|\|\|\|\|\| [^\n]*\n.*?)?=======\n(.*?)>>>>>>> [^\n]*\n",r"\1",t,flags=re.S)
    open(f,'w').write(t); print(f,n)
