#!/usr/bin/env python3
"""python3 port.py [--base REV] FILE.lean ... : port LGTLean sources from Lean/Mathlib v4.36 to v4.37.

Applies the renames that can be made without elaborating the file, and prints the lines to check.
Lines that occur verbatim in the version of the file at REV (default HEAD, which must be the ported
branch) are taken to be ported already and are left alone, so the script can be run on the result
of a merge into the ported branch before that merge is committed, and can be run twice.
Edits only the files named."""
import re,subprocess,sys
A=sys.argv[1:]; base='HEAD'
if A and A[0]=='--base': base=A[1]; A=A[2:]
N=r"(?<![A-Za-z0-9_.'])"; Z=r"(?![A-Za-z0-9_'])"; M=r"(?:Matrix\.)?"
SUBS=[
# protected Matrix lemmas: must come before the rules that produce the root names
('Matrix',N+r"(mul|one|neg|star|sum|smul|add|sub|zero)_apply"+Z,r"Matrix.\1_apply"),
('MvPolynomial',N+r"coeff_smul"+Z,"AddMonoidAlgebra.coeff_smul_apply"),
(None,N+r"MvPolynomial\.coeff_smul"+Z,"AddMonoidAlgebra.coeff_smul_apply"),
(None,N+r"Module\.End\.mul_apply"+Z,"mul_apply_eq_comp"),
(None,N+r"Module\.End\.one_apply"+Z,"one_apply_eq_self"),
(None,N+r"LinearEquiv\.coe_coe"+Z,"LinearEquiv.coe_toLinearMap"),
(None,N+r"(Real|Complex)\.exp_nat_mul"+Z,r"\1.exp_natCast_mul"),
(None,N+r"Int\.even_coe_nat"+Z,"Int.even_natCast"),
(None,N+r"ContinuousMap\.coe_(smul|sum)"+Z,r"FunLike.coe_\1"),
(None,N+r"ContinuousMap\.(add|mul|smul|sum)_apply"+Z,r"\1_apply"),
(None,N+r"(?:MeasureTheory\.)?Measure\.smul_apply"+Z,"smul_apply"),
(None,N+r"(Submodule\.)?closed_of_finiteDimensional"+Z,r"\1isClosed_of_finiteDimensional"),
(None,N+r"continuous_subtype_val"+Z,"continuous_subtypeVal"),
(None,N+r"Finset\.nonempty_iff_ne_empty\.mp"+Z,"Finset.ne_empty_iff_nonempty.mpr"),
(None,N+r"Finset\.nonempty_iff_ne_empty\.mpr"+Z,"Finset.ne_empty_iff_nonempty.mp"),
(None,N+r"Finset\.nonempty_iff_ne_empty\.1"+Z,"Finset.ne_empty_iff_nonempty.2"),
(None,N+r"Finset\.nonempty_iff_ne_empty\.2"+Z,"Finset.ne_empty_iff_nonempty.1"),
(None,r"← Finset\.nonempty_iff_ne_empty"+Z,"Finset.ne_empty_iff_nonempty"),
(None,r"(?<!← )"+N+r"Finset\.nonempty_iff_ne_empty"+Z,"← Finset.ne_empty_iff_nonempty"),
(None,r"rectangularTraceNorm","traceNorm"),
(None,N+r"FiniteDimensional\.complete"+Z,"FiniteDimensional.completeSpace"),
(None,N+r"MultilinearMap (𝕜|𝕂|ℂ|ℝ|R|K)(?= )",r"MultilinearMap (RingHom.id \1)"),
(None,N+r"Matrix\.spectralRadius_rectangularKrausMap_mul_comm"+Z,"Kraus.spectralRadius_mapLM_mul_comm"),
(None,N+r"rectangularKrausMap_comp"+Z,"Kraus.mapLM_comp"),
(None,N+r"rectangularKrausMap"+Z,"Kraus.mapLM"),
(None,N+r"Kraus\.transferMap_apply"+Z,"Kraus.mapLM_apply, Kraus.map_apply"),
(None,N+r"Kraus\.transferMap"+Z,"Kraus.mapLM"),
(None,N+r"Kraus\.transferMap_isCPMap"+Z,"Kraus.isCPMap_mapLM"),
(None,N+M+r"trace_toLin'_eq"+Z,"Matrix.trace_mulVecLin_eq"),
(None,N+r"LinearMap\.det_toLin'"+Z,"Matrix.det_mulVecLin"),
(None,r"← (?:Matrix\.)?toLin'_apply"+Z,"← Matrix.mulVecLin_apply"),
(None,N+M+r"toLin'_apply"+Z,"Matrix.toLin'_apply', Matrix.mulVecLin_apply"),
(None,N+M+r"toLin'_mul"+Z,"Matrix.mulVecLin_mul"),
(None,N+M+r"toLin'_one"+Z,"Matrix.mulVecLin_one"),
(None,N+M+r"toLin'_toMatrix'"+Z,"LinearMap.mulVecLin_toMatrix'"),
(None,r"^(\s+)commutes' (\w+) := by.*$",r"\1map_smul' r a := by simp"),
(None,r"^import QICLean\.Channel\.Peripheral\.Irreducible\.PeripheralUnitary$",
  "import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors"),
(None,r"(?<!Alternating)(Map\.map_update_smul)"+Z+r"(?!, RingHom)",r"\1, RingHom.id_apply"),
]
LOOK=[
(r"map_smul_univ","in `rw` the RingHom.id is under a product: follow with `simp only [RingHom.id_apply]`"),
(r"map_update_smul'","the field now has `RingHom.id _ c` on the right: start with `simp only [RingHom.id_apply]`"),
(r"map_smul' r a := by simp","was commutes'; delete the rest of the old proof"),
(r"toLin'_apply', Matrix\.mulVecLin_apply","in `rw` before a mulVecLin lemma keep only toLin'_apply'"),
(r"mulVecLin_(mul|one)"+Z,"needs `Matrix.toLin'_apply'` before it if the goal still says toLin'"),
(r"toLin'\.injective|toLin'_inj|det_toLin|toMatrix'_toLin'","toLin' lemma: use the mulVecLin one"),
(N+r"blockKron ","is now Matrix.piKronecker fun _ : Fin N ↦ U"),
(r"_of_irreducible_cp","QICLean: use the …_of_positive version"),
(r"Kraus\.fixed_eq_scalar_of_irreducible_unital","QICLean: SchwarzMap.…"),
(r"RitzSubspace$","import moved: QICLean.Spectral.Eigenvalue.PositiveRayleighEigenvalue"),
]
def enclosing(t,i):
    """The tactic whose argument list contains position i: 'rw', 'simp', or ''."""
    d=0
    for k in range(i-1,-1,-1):
        c=t[k]
        if c==']': d+=1
        elif c=='[':
            if d==0:
                w=t[max(0,k-40):k]
                return 'simp' if re.search(r"simpa?(?:_rw)?(?: only|!|\?)* $",w) else 'rw' if re.search(r"(rw|rwa|erw) $",w) else ''
            d-=1
    return ''
def port(f):
    o=open(f).read(); r=subprocess.run(["git","show",f"{base}:{f}"],capture_output=True,text=True)
    done=set(r.stdout.split('\n')) if r.returncode==0 else set()
    L=o.split('\n')
    opened={ns for ns in ('Matrix','MvPolynomial') if re.search(r"^(open\b.*\b|namespace )%s\b"%ns,o,flags=re.M)}
    for i,l in enumerate(L):
        if l in done or re.match(r"\s*(--|/-)",l): continue
        for ns,a,b in SUBS:
            if ns and ns not in opened: continue
            l=re.sub(a,b,l)
        L[i]=l
    t='\n'.join(L)
    # map_smul_univ: RingHom.id_apply can be added inside `simp only`
    out=[];p=0
    for m in re.finditer(r"(?<!Alternating)Map\.map_smul_univ(?!, RingHom)"+Z,t):
        ln=t[t.rfind('\n',0,m.start())+1:t.find('\n',m.end())]
        if ln in done or enclosing(t,m.start())!='simp': continue
        out.append(t[p:m.end()]+", RingHom.id_apply"); p=m.end()
    t=''.join(out)+t[p:]
    if t!=o: open(f,'w').write(t)
    for i,l in enumerate(t.split('\n'),1):
        if l in done: continue
        for p,m in LOOK:
            if re.search(p,l): print(f"{f}:{i}: {m}: {l.strip()[:80]}")
    return t!=o
if __name__=='__main__':
    print(sum([port(f) for f in A]),"files changed",file=sys.stderr)
