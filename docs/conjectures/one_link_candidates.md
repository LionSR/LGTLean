# Candidates after the `SU(N)` one-link integral

Search of 2026-12-25 for claims that their authors leave unproved, about group integrals, large-`N`
formulas and exactly solvable lattice gauge models. The TeX sources on arXiv were searched by
keyword; the search was not exhaustive.

| Claim | Source | Remark |
|---|---|---|
| The numerators `B_s(z)` of the coefficients of the planar one-link integral, `R_s(u) = u B_s(−u)/(1+u)^{3s+1}`, count the description trees of type `(2,2)` with `s` edges by the statistic `ν − 2` | Voloshyn, arXiv:2611.11670, `eq:gww-tree-refinement`; arXiv:2609.31189; OEIS A336110 | **Chosen.** Stated as a conjecture, checked there for `s ≤ 9`; checked here for `s ≤ 18`. No proof found. **Proved** in Lean for every `s`, see `description_trees.md` |
| Leading term of the `SU(N)` Weingarten function: `Wg^{N,q}(σ) = N^{−r} (N!)^{−q} (δ_{σ,1} + O(1/N))` | Borisenko, Chelnokov, Voloshyn, arXiv:1812.06069, `WgSUN_asymp` | False for `q ≥ 2`: the prefactor is `∏_{i<N} i!/(i+q)!`, for `q = 2` equal to `1/(N! (N+1)!)`; true for `q ≤ 1`. Second choice. **Refuted** in Lean for `q ≥ 2`, with the correct leading term proved, see `weingarten_su_asymptotics.md` |
| No further phase transition of the mean-field `SU(N)` Polyakov-loop model above its critical surface: "we could not prove it analytically" | arXiv:2111.00474, text after `Fren_sun_large_beta` | Reachable with the free energy proved here, but the claim depends on the range of couplings. Third choice. **Proved** in Lean for `S_g = b ρ²`, `0 ≤ b < 1`, with the source's saddle-point free energy, see `polyakov_no_further_transition.md` |
| Factorization of the generic discriminant of the hierarchy of differential recursions | arXiv:2609.31189, Conjecture "Universal discriminant" | Resultants of growing degree; far from the present tools |
| Orders of the transitions of a unitary matrix model with determinant insertions, "more rigorous ways" wanted | arXiv:2102.11305, conclusions | Not one precise statement |
| Eigenvalue-density formula for the average of characters at a large representation | arXiv:1108.2712 | Asymptotic conjecture supported by a saddle point; status after 2011 not checked |
| Pressure `p ~ N_c` in the baryon-condensed regime of heavy dense QCD to all orders in the hopping expansion | arXiv:1908.03136 | Known through three orders; no closed statement to all orders |
| Exact Polyakov-loop models with static determinant at large `N` | arXiv:2512.07026, arXiv:2507.00689 | Derivations by saddle point, no isolated conjecture found |
