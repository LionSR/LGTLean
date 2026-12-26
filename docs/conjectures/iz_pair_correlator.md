# The character expansion of the pair correlator of the Itzykson–Zuber integral

Sources: A. Morozov and H. Sifat, arXiv:2611.34829, TeX lines 210–233, `master201`: "We propose the following Schur formula for
the IZ pair correlator at arbitrary matrix size `N`"; arXiv:2612.07961, TeX lines 3944–3951 `coffa` ("we arrive at the
conjecture"), boxed formulas `master201`, `master301`, and line 4218, among "the most important open problems": "Establishing a
general representation-theoretic proof of (`master201`) and (`master301`), explaining the matching of removable corners and
the structure of the corresponding coefficients".

**Status.** Statement by Morozov and Sifat. Proof on paper below, unrefereed; formalization in Lean in progress. Checked exactly
in small cases. A proof was claimed in the preprint Z. He, "Skew-path character formulas for Itzykson–Zuber correlators"
(2026), Zenodo record 25066726. That record was removed on 2026-12-18, and the text was not available here, so
neither its argument nor its normalization was compared. The argument below was written without it, and no priority is claimed. The
later paper arXiv:2612.16307 expresses the correlators by Dunkl kernels and does not prove this formula.

**Claim.** For `X = diag(x)`, `Y = diag(y)`, `N × N`, with the Haar measure of `U(N)`,

`∫ U_{ij} (U†)_{ji} exp(Tr X U Y U†) dU = Σ_λ Σ_{μ=λ−□} (d_λ)² / (s_λ(1^N) d_μ) · P^{(i)}_{λμ}(x) P^{(j)}_{λμ}(y)`,

`λ` nonempty with at most `N` rows, `d_λ = f^λ/|λ|!`, `f^λ` the number of standard tableaux, and `P^{(i)}_{λμ}` the component of
`∂s_λ/∂x_i` of eigenvalue `c(λ/μ)` (column minus row) for `J_i = x_i ∂_i + Σ_{a≠i} x_a/(x_i−x_a) (1 − P_{ia})`. All other matrix
elements vanish by invariance under diagonal unitaries. (The source writes the upper index `i` on both factors; the
definition of the second one uses `j`.)

This is the link correlator of the Kazakov–Migdal model of induced lattice gauge theory.

## Proof on paper

Let `n = m + 1`, `V = ℂ^N`, and let `S_n` permute the factors of `V^{⊗n}`, `S_m` the first `m`.

1. The part of degree `m` in the exponential gives `(1/m!) Tr(A · ∫ U^{⊗n} B U^{†⊗n} dU)`, `A = X^{⊗m} ⊗ E_{ii}`, `B = Y^{⊗m} ⊗ E_{jj}`.
2. The average of `B` commutes with every `U^{⊗n}`, so it lies in the image of `ℂ[S_n]`. It commutes with `S_m`, because `B` does.
   The branching from `S_n` to `S_m` is multiplicity free, so it is a combination of the projections `Π_{λμ} = π_λ π_μ`, `μ = λ−□`.
   These are orthogonal, with `Tr Π_{λμ} = f^μ s_λ(1^N)`. Hence the average is `Σ Tr(B Π_{λμ})/(f^μ s_λ(1^N)) Π_{λμ}`.
3. The integral in degree `m` is `(1/m!) Σ Q_{λμ}(x) Q_{λμ}(y) / (f^μ s_λ(1^N))`, `Q_{λμ}(x) = Tr(X^{⊗m} ⊗ E_{ii} · Π_{λμ})`.
4. `Σ_μ Q_{λμ} = Tr(A π_λ) = (1/n) ∂_i Tr(π_λ X^{⊗n}) = (f^λ/n) ∂_i s_λ`.
5. For `F(a) = Tr(A a)`, `a ∈ ℂ[S_n]` commuting with `S_m`, `F(X_n a) = J_i F(a)`, `X_n = Σ_{k≤m} (k n)` the Jucys–Murphy element. On `Π_{λμ}`
   the element `X_n` is the content `c(λ/μ)`. So `Q_{λμ} = (f^λ/n) P_{λμ}`.
6. The coefficient is `(f^λ)²/(n² m! f^μ s_λ(1^N)) = (d_λ)²/(s_λ(1^N) d_μ)`.

The corners are matched because `Π_{λμ}Π_{λν} = 0` for `μ ≠ ν`; the factor `d_λ/d_μ` compared with the partition function is the dimension
of the multiplicity space of `μ`.

## Check

`scripts/check_iz_pair_correlator.py`: both sides are equal as exact rational numbers at one rational point for each `N`, degree by
degree: `|λ| ≤ 6` for `N = 2, 3` and `|λ| ≤ 5` for `N = 4`. The case `λ = (3,2,1)`, `N = 3`, with three removable boxes, is included;
the source has no check with three boxes.

## Plan for Lean

QICLean has most of the ingredients, in `Representation/SchurWeyl/`: the commutant, the branching rule (`branchMult_eq_one_iff`), the
eigenvalue of the Jucys–Murphy element on a branch (`starElement`, `starOp_mul_branch`), and `Tr(π_λ diag(y)^{⊗k}) = f^λ χ_λ(y)`
(`trace_labelProj_mul_tensorPow`). To be written: the average of `B` as a combination of the `Π_{λμ}`; steps 4 and 5, of which the
intertwining `F(X_n a) = J_i F(a)` is the new computation; the exponential series and its exchange with the integral.
