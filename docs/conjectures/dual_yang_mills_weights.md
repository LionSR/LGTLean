# Signs of the dual weights of pure Yang–Mills theory

**Status: refuted by a paper argument with an exact computer evaluation; not formalized.**

## The claim

Sources: G. Gagliardi and W. Unger, *Towards a Dual Representation of Lattice QCD*,
arXiv:1811.02817, and, by the same authors, *A new dual representation for staggered lattice QCD*,
arXiv:1911.08389. Line numbers refer to the TeX sources on arXiv.

The strong coupling expansion of the Wilson action (equation `Yang_exp` of the first paper) is

`Z = ∑_{n, n̄} ∏_p (β/2N)^{n_p + n̄_p} / (n_p! n̄_p!) · W(n, n̄)`,
`W(n, n̄) = ∫ ∏_ℓ dU_ℓ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p}`.

The integral over a link is decomposed into irreducible representations `λ_ℓ`, `W(n, n̄) = ∑_λ W(n, n̄, λ)`.

- 1811.02817, line 189, equation `final_form`: `W({n_p, n̄_p}, {λ_ℓ}) ≥ 0`, written over the brace.
- 1811.02817, line 197: "Therefore, by adding partitions λ_ℓ as an auxiliary degree of freedom, we end up
  with a partition function that contains only positive terms."
- 1911.08389, line 647: "Our representation is also valid for pure Yang Mills theory, which is sign problem
  free after contracting the tensor network."

No proof is given in either text. The dimension of the lattice and the group (`U(N)`, `SU(N)`) are general;
the second abstract says that the method is not limited to any dimension or gauge group. In two dimensions
the weights are nonnegative, because every link is in at most two plaquettes.

## The counterexample

In four dimensions `W(n, n̄)` is negative for some occupation numbers, for every `SU(N)`, `N ≥ 2`. Then
`W(n, n̄, λ)` is negative for some `λ`.

Let `c` be the boundary of a plaquette `D` of `ℤ⁴`, and let `S` be a surface of plaquettes such that every link
outside `c` is in no or two plaquettes of `S`, every link of `c` is in two, `D` is not in `S`, and `S` cut
along `c` is a disc whose boundary runs twice around `c` in the same direction. Uncut, `S` is a projective plane
and `c` a one-sided curve in it. Take `n = 1` on `S`, with the orientation of the cut disc, and `n = N - 2` on `D`.
Integrate the links outside `c` with `∫ dU tr(AU) tr(BU†) = tr(AB)/N`. This glues the plaquettes of `S` to the disc,
and with the holonomy `C` of `c`

`W = N^{1 - |S|} ∫ dC tr(C²) (tr C)^{N-2} = - N^{1 - |S|}`.

The last integral is the multiplicity of the determinant in `p_2 p_1^{N-2}`, the character of the sign
representation at a transposition.

Such a surface exists in `ℤ⁴` with `|S| = 34`, found by integer programming; it lies in a box of
`2 × 3 × 3 × 3` sites, has 68 links, and touches itself at no site. For `SU(3)` the
configuration has 35 plaquettes with occupation number one.

For `U(N)`, `N ≥ 2`, take instead `n̄ = 2` on a disc `D` of `F ≥ 2` plaquettes with boundary `c`. Then

`W = N^{1 - |S|} (d_2^{1-F} - d_{11}^{1-F}) < 0`, `d_2 = N(N+1)/2`, `d_{11} = N(N-1)/2`,

since `tr(C²) = s_2 - s_{11}` and `d_2 > d_{11}`. This case was not evaluated on an explicit surface.

## Exact evaluation

The contraction of the link integrals `∫ U U† = δδ/N` and `∫ U^{⊗N} = εε/N!` over the color indices of the 34
or 35 plaquettes, in floating point with exact integer contractions, gives

| Group | Plaquettes | `W` | `-N^{-33}` |
|---|---|---|---|
| `SU(2)` | 34 | `-1.1641532182693481e-10` | `-1.1641532182693481e-10` |
| `SU(3)` | 35 | `-1.7988650924514e-16` | `-1.7988650924514e-16` |
| `SU(4)` | 34, and one with `n = 2` | `-1.3552527156069e-20` | `-1.3552527156069e-20` |

The surface, as (base site; directions of the plaquette), directions `1, …, 4`, with `D = (0,0,0,0; 1,2)`:

(0,-1,-1,-1; 2,3), (0,-1,-1,-1; 2,4), (0,-1,-1,-1; 3,4), (0,-1,-1,0; 1,2), (0,-1,-1,0; 1,3), (0,-1,0,-1;
2,3), (0,-1,0,-1; 3,4), (0,-1,0,0; 1,3), (0,-1,1,-1; 2,4), (0,-1,1,0; 1,2), (0,0,-1,-1; 2,3), (0,0,-1,-1;
2,4), (0,0,-1,0; 1,2), (0,0,0,-1; 2,4), (0,0,0,-1; 3,4), (0,0,0,0; 1,3), (0,0,0,0; 1,4), (0,0,0,0; 2,4),
(0,0,0,1; 1,2), (0,1,-1,-1; 3,4), (0,1,-1,0; 1,3), (0,1,0,0; 1,4), (1,-1,-1,0; 2,4), (1,-1,-1,0; 3,4),
(1,-1,-1,1; 2,3), (1,-1,0,0; 3,4), (1,-1,0,1; 2,3), (1,-1,1,0; 2,4), (1,0,-1,0; 2,3), (1,0,-1,0; 3,4),
(1,0,0,0; 2,3), (1,0,0,1; 2,3), (1,0,1,0; 2,4), (1,1,0,0; 3,4).

## Consequences and limits

- Pure Yang–Mills theory in this representation has negative terms in four dimensions, before and after the
  contraction over `λ`. They appear at order `β^{34}` or lower; the order is not claimed to be minimal, and
  nothing is said about how severe the sign problem is.
- The argument needs a one-sided curve on a surface that is embedded up to touching at sites. In three
  dimensions a projective plane does not embed, and the claim is open there.
- One search in December 2026 found no published discussion of negative weights of this kind. It is well known
  that nonorientable surfaces enter the strong coupling expansion for `SU(2)`; the search was not thorough.

## Plan for a formal proof

`SU(2)` first: only `∫ dU U_{ij} Ū_{kl} = δδ/2` and `tr C² = (tr C)² - 2` are needed. State the gluing lemma for
words in the links, let the kernel check the order of the 33 gluings, and conclude `W = -2^{-33}` for the
integral over the Haar measure of the links. For `SU(3)` one needs in addition `∫ dU (tr U)³ = 1`.
