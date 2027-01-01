# Candidates: tensor networks

Search of 1 January 2027 for statements that the authors of papers on tensor networks leave unproved. 17 arXiv queries (tensor networks, matrix product
states and projected entangled pair states together with gauge theory, gauging, topological order, symmetry, parent Hamiltonians, conjectures) gave 947
papers; the sources of 943 of them were searched for the wording of conjectures, missing proofs and numerical observations. The hits were read in
context only where they looked like finite statements, so the search is not complete. Papers that occur elsewhere in this repository were left out.

**Status.** Nothing here is in Lean. *Paper argument* means a short argument of ours, unrefereed and not read by anyone else. *Checked* means the exact
computation in `scripts/numerics/check_tensor_network_candidates.py`. For each of sections 1–4 a short web search was made for a later proof, which does
not establish novelty. Line numbers refer to the sources fetched by `scripts/fetch_papers.py`.

| | Claim | Source | Result |
|---|---|---|---|
| 1 | Gauging exchanges the degeneracy of the cocycle and the broken part of a finite abelian symmetry | arXiv:2504.14380 | True for every finite abelian group; paper argument, checked |
| 2 | Transfer matrices and correlation lengths of `SU(N)` AKLT states | arXiv:1904.01822 | True; the whole spectrum for the first family; paper argument up to one binomial identity, checked for `N ≤ 60` |
| 3 | Two properties of the boundary of the Levin–Gu state | arXiv:2210.12750 | True; paper argument, checked |
| 4 | The entropy of a cube in Haah's code is `6l² - 6l + 2` | arXiv:1710.04220 | True; paper argument, checked for `l ≤ 8` |
| 5 | The two parity sectors of a one-dimensional Gibbs state have equal weight | arXiv:1210.5601 | Open here |
| 6 | The set of uniform matrix product states has the expected dimension | arXiv:1904.07563 | Open here; no exception in 57 cases |

**Recommended order for Lean.** Section 1 first: it is about gauged matrix product states, needs only finite abelian groups, and removes a hypothesis of the
source. Then section 2, whose adjoint family needs only Casimir values. Sections 3 and 4 are short but are not gauge theory in the strict sense.

## 1. Gauging a finite abelian symmetry: cocycle degeneracy and symmetry breaking

**Source.** Blanik, Garre-Rubio, Schuch, arXiv:2504.14380v2, `main.tex`, lines 1984–1991: "For abelian symmetry groups, degenerate SPT phases are dual to SSB
phases under untwisted gauging." And: "the degeneracy of the original SPT will become the broken symmetry after gauging, while the degeneracy of the SPT
after gauging will be given by the broken part of the original symmetry." The source proves this if the group is the product of an unbroken and a
broken part, and asks how restrictive that is (line 1993).

**Statement.** `G` finite abelian. A gapped phase is a pair `(H, ω)` of the unbroken subgroup and a class in `H²(H, U(1))`, that is, an alternating bicharacter
`b` on `H`. Let `K = {h ∈ H : b(h, ·) = 1}`. After gauging `G` the phase of the dual group `Ĝ` is `(H', b')` with

`H' = K^⊥`, `K' = H^⊥`, so `Ĝ/H' ≅ K̂` is broken and the degenerate part `K'` is the dual of `G/H`.

No complement of `H` in `G` is needed.

*Paper argument.* To `(H, b)` belongs the subgroup `L = {(h, χ) : h ∈ H, χ|_H = b(h, ·)}` of `G × Ĝ`. It is Lagrangian for the pairing of `G` with `Ĝ`:
`|L| = |H| |G/H|`, and it is isotropic because `b` is alternating. `H` is its projection to `G`. Gauging `G` exchanges the two factors. The projection of `L` to `Ĝ` is
the set of `χ` whose restriction to `H` lies in the image of `b`, which is the annihilator of `K` in `Ĥ`; so `H' = K^⊥`. The kernel `K'` consists of the `χ` with `(1, χ) ∈ L`, that is
`χ|_H = 1`.

**What is used and not proved here:** that gauging of matrix product states, as defined in the source, acts on `L` by the exchange of the factors. This is the usual
description through the boundaries of the quantum double of `G`. A formalization for the source's states has to prove it, and that is most of the work.

*Checked:* the two formulas for all 169 pairs `(H, b)` of ten groups, among them `ℤ₄`, `ℤ₂ × ℤ₄`, `ℤ₄ × ℤ₄`, `ℤ₃ × ℤ₉` and `ℤ₂ × ℤ₂ × ℤ₄`. In 43 of them `H` has no complement,
so the hypothesis of the source fails.

## 2. `SU(N)` AKLT states

**Source.** Gozel, Poilblanc, Affleck, Mila, arXiv:1904.01822v2, `aklt.tex`. The states have a self-conjugate virtual representation `V` and a physical irreducible representation `P ⊂ V ⊗ V`.

* Lines 777–783: the eigenvalues of the transfer matrix have the dimensions of the irreducible parts of `V ⊗ V` as multiplicities, the largest one is not degenerate and equals
  `dim P / (dim V)²`: "We have not been able to prove the degeneracy of the eigenvalues nor Eq. […]".
* Lines 831–834: `N` even, `V` antisymmetric with `N/2` boxes, `P` the representation with two columns of `N/2` boxes: "From numerical diagonalization of the transfer matrix up to `N = 12` we
  conjecture" `ξ = 1 / ln(N+1)`.
* Lines 837–840: the same `V` and `P` the adjoint representation: "we conjecture" `ξ⁻¹ = ln((N+1)/(N-3))`.
* Lines 342–352: `SU(2)`, physical spin `S`, virtual spin `s = S/2` or `s > S`: `ξ = -1 / ln|1 - C₂(S)/(2 C₂(s))|`, "empirically established", "but can be proved rigorously" with a reference to a
  private communication.

*Paper argument.* Up to a normalization the transfer matrix is the channel `T(X) = ∑_σ A_σ X A_σ†` on `End V ≅ V ⊗ V`, and it commutes with the group.

1. *Degeneracy.* By Schur's lemma `T` acts on the part of type `ν` as `t_ν ⊗ 1`, with `t_ν` a matrix on the multiplicity space. So every eigenvalue comes with multiplicity `dim ν`. This is the
   claim; if `ν` occurs twice, as the adjoint does in `8 ⊗ 8` of `SU(3)`, the two eigenvalues of `t_ν` may differ.
2. *Largest eigenvalue.* `T(1) = (dim P / dim V) 1` if the Clebsch–Gordan coefficients are normalized, and `T` is positive, so this is the spectral radius. (The factor `1/dim V` to the formula of the source is
   its normalization of the bonds.) The eigenvalue is simple when the `A_σ` generate `End V`. For `P` nontrivial they do: the algebra they generate with their adjoints is stable under the connected group, hence a factor,
   and `V` is not a tensor product of two nontrivial projective representations of `SU(N)`. For trivial `P` the claim is false, `T` is the identity; that case is not an AKLT state.
3. *Adjoint family.* `T` is a multiple of `X ↦ ∑_a T_a X T_a`, so its value on the type `ν` is `1 - C(ν) / (2 C(V))` times the largest one. Here `V ⊗ V` contains the representations `ν_p`, `0 ≤ p ≤ N/2`, with
   columns of `N - p` and `p` boxes, once each, and the ratio is `1 - 4p(N+1-p) / (N(N+1))`. It decreases from `(N-3)/(N+1)` at `p = 1` to `-1/(N+1)` at `p = N/2`. So the formula of the source holds for every
   even `N ≥ 4`. For `N = 2` the state is the AKLT state with `ξ = 1/ln 3`, and the printed formula is not defined.
4. *Two columns.* On the operators that are diagonal in the basis of the `N/2`-subsets `A` of the `N` colours, `T` has the kernel `1 / (1 + |A ∩ B|)`: two subsets that differ in `2j` colours give `2j` spins `1/2`, half of them up, and
   the singlets have the weight `1/(j+1)`. These operators contain nonzero vectors of every `ν_p`, and the vectors of type `ν_p` form the `p`-th eigenspace of the Johnson scheme. So the ratios are eigenvalues in this scheme, and they are

   `λ_p / λ_0 = (-1)^p / binom(N+1, p)`, `0 ≤ p ≤ N/2`.

   This contains the conjecture, `p = 1`, for every even `N`. The value of the sum over the scheme is the one step not written out.

*Checked:* the formulas of 3 and 4 and `λ_0` exactly for all even `N ≤ 60`; the whole transfer matrices for `N = 4` by brute force (not in the script). For `SU(2)`, `S ≤ 7` and `s ≤ 2S + 2`, the printed formula holds wherever the source
claims it. It fails for all `S/2 < s < S` in this range, and for `s = S` only at `S = 2`, where the eigenvalue ratio `-4/7` exceeds `1/2`. The source leaves these cases out.

**Open:** a proof for `SU(2)` for all `S` and `s > S`; the largest ratio is then the one of spin 1, a statement on `6j` symbols.

## 3. The boundary of the Levin–Gu state

**Source.** Azses, Mross, Sela, arXiv:2210.12750v2, `main.tex`, appendix on the reduced density matrix, for the state `U_CCZ U_CZ U_Z |+⟩` on the triangular lattice.

* Line 685: "We verified numerically that `[M, M†] = 0` (we have yet to have an analytical proof for this)", for the matrix `M` of signs between the spins on the two sides of a cut, with `ρ_A = M M†`.
* Line 689: "We conjecture (the proof can be done by induction) that `X_A |σ⟩ = (-1)^{D+1} |σ̄⟩` where `D` is the number of domain walls on the boundary of `A` divided by 2". Here `|σ⟩` is the sum over the spins inside `A` with the
  sign `(-1)^{N_A}`, `N_A` the number of domain wall loops when the spins outside are up.

*Paper argument, first claim,* for a straight periodic cut of length `L`, spins `a_i` and `b_i` on its sides. Up to naming the sides,
`M(a, b) = ∏_i (-1)^{a_i a_{i+1} b_i + b_i b_{i+1} a_{i+1} + a_i b_i + b_i a_{i+1}}`. Exchanging `a` and `b` gives the same product with one row shifted by one site. So `Mᵀ = M τ`, `τ` a translation, and `M` commutes with `τ`.
Hence `Mᵀ M = M² τ = M Mᵀ`, and `M` is real.

*Paper argument, second claim,* for a disk `A`. Close the disk to a sphere by one spin up outside. On a sphere every loop is on the boundary of exactly one region of up spins, and a region with `b` boundary loops has Euler characteristic `2 - b`. So
`N ≡ χ(up) (mod 2)`. Let `U` and `D'` be the up and down spins of the disk and `R` its boundary ring. Then `N(s) + N(s̄) ≡ χ(U) + χ(D') - χ(U ∩ R) - χ(D' ∩ R)`. Edges and triangles with both kinds of spins contribute `-1` for
every open domain wall and `0` for every loop, so `χ(U) + χ(D') = 1 + D`, and `χ(U ∩ R) + χ(D' ∩ R) = 2D`. The sum is `1 + D` modulo 2. ∎

*Checked:* the first claim with the relation `Mᵀ = M τ` for `3 ≤ L ≤ 9`; the second for all states of a disk of 7 spins and random states of 19, 37 and 61 spins. The geometry of the cut was read from the formulas of the source, not from its
figure; another cut needs its own check of the symmetry.

## 4. The entropy of a cube in Haah's code

**Source.** He, Zheng, Bernevig, Regnault, arXiv:1710.04220v2, `TNS_StabilizerCode_Draft_20180213HHYQZ.tex`. The source derives the upper bound `S / log 2 ≤ 6l² - 6l + 2` for a cube of `l³` sites, and says at line 1778: "If the region `Ā` is much larger than
the region `A`, we conjecture that the region `Ā` will not impose any additional constraint. In that case, the upper bound would be saturated", with a computation for small `l`.

*Paper argument,* on the infinite lattice, for the state in which every Pauli operator outside the stabilizer group has expectation zero. Then `S / log 2 = 2l³ - dim G_A`, where `G_A` are the stabilizers supported in the cube. A
product of generators of one type is given by a Laurent polynomial `f` over `𝔽₂`, and acts on the two qubits of a site by `f·a` and `f·b`, for one type with `a = 1 + x + y + z`, and with the inverse variables for the other. Suppose `f·a` is supported in `[0, l-1]³`. As a polynomial in `x`,
`a` has the top coefficient `1` and the bottom coefficient `1 + y + z`. The Laurent polynomials are a domain, so `f` has its degrees in `x` between `0` and `l - 2`; the same holds for `y` and `z`. So `G_A` is generated by the `2(l-1)³` generators inside the
cube, which are independent for the same reason, and `2l³ - 2(l-1)³ = 6l² - 6l + 2`. ∎

*Checked:* the rank over `𝔽₂` for `l ≤ 8`. On a finite torus the argument needs a further step, since `f` is then not unique. The counting of qubits and generators is simple and may well be known to experts. Not a gauge theory; listed
because the source derives it with tensor networks.

## 5. Parity sectors of a Gibbs state in one dimension

**Source.** Schuch, Poilblanc, Cirac, Pérez-García, arXiv:1210.5601v3, `paper.tex`, lines 704–717, Conjecture of the appendix "Asymptotic equiprobability of parity blocks in the Gibbs state": for a periodic chain of `N` sites, terms `h_i` with `‖h_i‖ ≤ 1` and bounded
range that commute with `Z^{⊗N}`, `Z² = 1`, and any `β < ∞`, the quotient `tr(Z^{⊗N} e^{-βH}) / tr e^{-βH}` tends to zero. The source proves it for small `β`. It matters for the local boundary Hamiltonian of a topological projected entangled pair state.

* Both eigenvalues `±1` of `Z` must occur; otherwise the quotient is `±1`.
* Not proved and not refuted here. For random nearest-neighbour terms with `β ≤ 2` and up to 10 qubits the quotient was small and decreased on the whole, not monotonically (floating point, not in the script).
* A bounded local perturbation changes a one-dimensional Gibbs state by a bounded factor, uniformly in `N`. This bounds the quotient away from one. It does not give the limit zero without an argument for many distant sites at once.
  One search found results on the decay of correlations for these states, and none on this quotient.

## 6. Dimension of the set of uniform matrix product states

**Source.** Czapliński, Michałek, Seynnaeve, arXiv:1904.07563v1, `uMPS-final.tex`, `conj:exp` (line 312): for all `D`, `d`, `N` the closure of the set of states `∑ tr(A_{i₁} ⋯ A_{i_N}) |i₁ … i_N⟩` with `D × D` matrices and `d` values has the dimension
`min(D²(d-1) + 1, dim Cyc^N(ℂ^d))`. The source proves it for large `N` and for large `D`.

*Checked:* 57 cases with `2 ≤ D ≤ 5`, `2 ≤ d ≤ 4`, `N ≤ 9`, by the rank of the Jacobian at a random point modulo a prime, which is a lower bound. The expected value is an upper bound, and the two agree in all cases, so the claim holds there. No idea for a general proof. The same paper has two more conjectures, on when the set is closed and on
quadratic equations, which were not examined.

## Considered and not chosen

| Source | Statement | Reason |
|---|---|---|
| arXiv:2611.02785v1, `main.tex`, line 223 | the rank of a Floquet operator of a matrix product unitary with a twist by `a` steps, derived for `t = 2, 3`, "which we conjecture to hold for arbitrary `t`" | a good next candidate: finite and algebraic; not examined |
| arXiv:2606.04470v2, `main.tex`, `conjecture:higher n` | a reflection minimizes a free energy over all permutations, checked there up to `(q, n) = (3, 4)` | finite for every `(q, n)`, but not a gauge theory; not examined |
| arXiv:2405.17379v1, `main.tex`, line 3574 | string operators of the Levin–Wen model reproduce the `F`- and `R`-symbols of the Drinfeld centre: "a folk theorem widely believed by experts, but to our knowledge there is no proof in the literature" | close to gauge theory and precise, but a long piece of work on fusion categories |
| arXiv:2311.18733v3, `nonhermitian.tex`, line 437 | the minimal canonical form of a tensor restores a normal transfer matrix, "we were not able to prove that this result holds more generally" | the general statement is not made precise |

In the other papers the hits are phase diagrams, central charges, complexity or holography, or general programmes, and not finite statements.
