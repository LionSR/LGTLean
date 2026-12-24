/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.KernelSecondOrder
import LGTLean.Reduction.GaussPenaltyLattice

/-!
# The effective Hamiltonian of an energy penalty for the Gauss law

Let `G_v` be Gauss laws over the vertices of any finite lattice, self-adjoint with integer spectrum
(`LGT.IsGaussFamily`): the generators of a `U(1)` theory, or the projections `1 - P_v` for a finite
or compact group. For the Hamiltonian `λ N + Σ_i h_i` with

* the penalty `N = Σ_v G_v²`, or
* the linear protection `N = Σ_v c_v G_v` with integer coefficients,

and local terms `h_i`, which need not be gauge invariant, with
`Σ_{i : v ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at every vertex, there is an effective Hamiltonian
`Y (λ N + Σ_i h_i) Y* = λ N + D̂ + V̂` of every order `1 ≤ n ≤ λ / λ₁`, with
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')` (`ManyBody.IsEffectiveHamiltonian`). A gauge-invariant term is
equal to its average over the period of `N`, so that up to `(λ₁ / λ) J` per vertex
`D̂` is the gauge-invariant part of the Hamiltonian together with the averages of the terms that
break the gauge invariance.

* For the penalty, `D̂` maps the space `G_v ψ = 0` for all `v` to itself, term by term
  (`LGT.IsGaussFamily.mul_diag_mul_eq_zero`).
* On this space, for `H₀ + Σ_j W_j` with a gauge-invariant `H₀`, the effective Hamiltonian is
  `H₀ + P W P - λ⁻¹ Σ_{j, k} P W_j N⁻¹ W_k P` with an error of the third order per vertex, uniformly
  in the volume; only the pairs of terms whose supports meet contribute
  (`LGT.IsGaussFamily.norm_conj_mul_proj_sub_le`).
* For the linear protection, a term `D̂_Z` commutes with the Gauss laws whose values the
  coefficients separate on `Z` (`LGT.IsGaussFamily.commute_diag_of_separates`). A term on a region
  too large for the coefficients need not do so; such a term is small, since the norm `‖D̂‖_{κ'}`
  contains the weight `e^{κ' |Z|}`.

`LGT.GaugeSystem.KogutSusskind.exists_isEffectiveHamiltonian` is the theorem for a Kogut–Susskind
Hamiltonian with gauge-breaking terms on any lattice, with the strength `J(κ₀)` of
`LGT.GaugeSystem.KogutSusskind.TermBounds`, and for any leading term `N` with
`exp (2 π i N) = 1` that is locally generated.

Source: arXiv:1509.05386, `thm: mainstatic`, lines 777–813, for the transformation;
arXiv:2007.00668, lines 196–236, for its use with the linear protection, where the constant in
`‖D̂ - D‖` is not given and `D̂` is said to commute with `N` and not with every `G_v` (lines
199–202 and 252). The form for the penalty, the statement that its `D̂` preserves the
gauge-invariant space, and the commutation of `D̂_Z` with the separated Gauss laws are ours.

## Main results

* `LGT.IsGaussFamily.exists_isEffectiveHamiltonian_penalty`,
  `LGT.IsGaussFamily.exists_isEffectiveHamiltonian_linear`.
* `LGT.IsGaussFamily.proj_mul_eq_iff`, `LGT.IsGaussFamily.norm_conj_mul_proj_sub_le`.
* `LGT.IsGaussFamily.mul_diag_mul_eq_zero`, `LGT.IsGaussFamily.commute_diag_of_separates`.
* `LGT.GaugeSystem.KogutSusskind.exists_isEffectiveHamiltonian`.
-/

open Finset NormedSpace
open scoped NNReal

namespace LGT

open ManyBody ManyBody.Potential PeriodicAverage

/-- In a C⋆-algebra a sum of squares of self-adjoint elements annihilates `X` from the left only if
every one of them does. -/
theorem mul_eq_zero_of_sum_mul_self {ι A : Type*} [Fintype ι] [CStarAlgebra A] {G : ι → A}
    (hG : ∀ i, IsSelfAdjoint (G i)) {X : A} (h : (∑ i, G i * G i) * X = 0) (i : ι) :
    G i * X = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have h1 : ∑ i, star (G i * X) * (G i * X) = 0 := by
    calc _ = star X * ((∑ i, G i * G i) * X) := by
          rw [sum_mul, mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [star_mul, (hG i).star_eq]
          simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero]
  exact star_mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun i _ ↦ star_mul_self_nonneg _).mp h1 i (mem_univ i))

namespace IsGaussFamily

variable {V : Type*} {A : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
  {G : V → A} (hG : IsGaussFamily 𝔄 G) {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A}
  {κ₀ κ' lam J : ℝ} {n : ℕ}
include hG

section Exists

variable (hs : star (gather T h) = gather T h) (hh : ∀ i, h i ∈ 𝔄.region (T i))
  (hT : ∀ i, (T i).Nonempty) (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
  (hJ0 : 0 ≤ J) (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
  (hlam : n * energyScale J κ₀ κ' ≤ lam)
include hs hh hT hl hκ' hκ hn hJ0 hJ hlam

/-- **The effective Hamiltonian of the linear protection** `λ Σ_v c_v G_v` with integer
coefficients, for every order `n ≥ 1` with `λ ≥ n λ₁`. -/
theorem exists_isEffectiveHamiltonian_linear (c : V → ℤ) :
    ∃ Y D' V' K₂, IsSecondOrderEffectiveHamiltonian 𝔄 (∑ v, (c v : ℝ) • G v) T h lam κ₀ κ' J n
      Y D' V' K₂ :=
  exists_isSecondOrderEffectiveHamiltonian (hG.isSelfAdjoint_linear c) hs hl (hG.exp_linear c)
    (hG.isLocallyGenerated_linear c) hh hT hκ' hκ hn hJ0 hJ hlam

/-- **The effective Hamiltonian of the penalty** `λ Σ_v G_v²`, for every order `n ≥ 1` with
`λ ≥ n λ₁`. -/
theorem exists_isEffectiveHamiltonian_penalty :
    ∃ Y D' V' K₂, IsSecondOrderEffectiveHamiltonian 𝔄 (∑ v, G v * G v) T h lam κ₀ κ' J n
      Y D' V' K₂ := by
  simpa only [Int.cast_one, one_smul] using
    hG.square.exists_isEffectiveHamiltonian_linear hs hh hT hl hκ' hκ hn hJ0 hJ hlam fun _ ↦ 1

end Exists

variable {Y : A} {D' V' : Finset V → A}

/-- **The effective Hamiltonian of the penalty preserves the gauge-invariant states**: if
`G_v X = 0` for all `v`, then `G_v D̂_Z X = 0` for all `v` and `Z`. -/
theorem mul_diag_mul_eq_zero
    (H : IsEffectiveHamiltonian 𝔄 (∑ v, G v * G v) T h lam κ₀ κ' J n Y D' V') {X : A}
    (hX : ∀ v, G v * X = 0) (Z : Finset V) (v : V) : G v * (D' Z * X) = 0 := by
  refine mul_eq_zero_of_sum_mul_self hG.isSelfAdjoint ?_ v
  rw [← mul_assoc, (H.commute_diag Z).eq, mul_assoc, sum_mul,
    sum_eq_zero fun v _ ↦ by rw [mul_assoc, hX, mul_zero], mul_zero]

omit [DecidableEq V] in
/-- **The kernel of the penalty is the gauge-invariant space**: `P X = X` for the projection `P`
onto the kernel of `Σ_v G_v²` if and only if `G_v X = 0` for all `v`. -/
theorem proj_mul_eq_iff {P R : A} (hP : IsReducedResolvent P (∑ v, G v * G v) 0 R) {X : A} :
    P * X = X ↔ ∀ v, G v * X = 0 := by
  rw [hP.proj_mul_eq_iff, zero_smul]
  refine ⟨mul_eq_zero_of_sum_mul_self hG.isSelfAdjoint, fun h ↦ ?_⟩
  rw [sum_mul]
  exact sum_eq_zero fun v _ ↦ by rw [mul_assoc, h, mul_zero]

/-- **The effective Hamiltonian of the penalty on the gauge-invariant space, to second order**, for
a Hamiltonian `H₀ + Σ_j W_j` with a gauge-invariant `H₀`: with `P` the projection onto the
gauge-invariant space and `R` the inverse of `N = Σ_v G_v²` on its complement it is
`H₀ + P W P - λ⁻¹ Σ_{j, k} P W_j R W_k P`, with the sum over the pairs of terms whose supports meet,
up to `2^{-n} · 2 J + (5 / 8) n (λ₁ / λ)² J` per vertex. -/
theorem norm_conj_mul_proj_sub_le {ι' : Type*} [Fintype ι'] {T' : ι' → Finset V} {W : ι' → A}
    {K₂ : Finset V → A}
    (H : IsSecondOrderEffectiveHamiltonian 𝔄 (∑ v, G v * G v) (Sum.elim T T') (Sum.elim h W) lam κ₀
      κ' J n Y D' V' K₂) (hW : ∀ j, W j ∈ 𝔄.region (T' j)) (hc : ∀ v, Commute (G v) (∑ i, h i))
    {P R : A} (hP : IsReducedResolvent P (∑ v, G v * G v) 0 R) :
    ‖Y * (lam • ∑ v, G v * G v + (∑ i, h i + ∑ j, W j)) * star Y * P -
      ((∑ i, h i) * P + P * (∑ j, W j) * P -
        lam⁻¹ • ∑ p : ι' × ι' with ¬Disjoint (T' p.1) (T' p.2), P * W p.1 * R * W p.2 * P)‖ ≤
      Fintype.card V * ((1 / 2) ^ n * (2 * J) +
        5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  have e : ∑ v, ((1 : ℤ) : ℝ) • (G v * G v) = ∑ v, G v * G v := by simp
  have h1 := H.norm_conj_mul_proj_sub_le_of_commute (q := 0) (P := P) (R := R)
    (e ▸ hG.square.isSelfAdjoint_linear fun _ ↦ 1) (e ▸ hG.square.exp_linear fun _ ↦ 1)
    (e ▸ hG.square.isLocallyGenerated_linear fun _ ↦ 1) hW
    (Commute.sum_left _ _ _ fun v _ ↦ (hc v).mul_left (hc v))
    (by rwa [Complex.ofReal_zero])
  rwa [mul_zero, zero_smul, zero_add] at h1

/-- **A term of the effective Hamiltonian of the linear protection commutes with every Gauss law
that the coefficients separate on its region**, and with all Gauss laws outside. -/
theorem commute_diag_of_separates {c : V → ℤ}
    (H : IsEffectiveHamiltonian 𝔄 (∑ v, (c v : ℝ) • G v) T h lam κ₀ κ' J n Y D' V')
    {Z : Finset V} {v : V} (hc : v ∈ Z → Separates G (fun u ↦ (c u : ℝ)) Z v) :
    Commute (D' Z) (G v) :=
  commute_of_separates hG.isSelfAdjoint hG.hasIntegerSpectrum hG.commute
    (fun v ↦ 𝔄.region_le_closure _ (hG.mem_region v)) hc (H.isLocal_diag Z) (H.commute_diag Z)

end IsGaussFamily

namespace GaugeSystem.KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v} [LinearOrder V]
  [Fintype V] {P H : Type*} [Fintype P] [Fintype H] [Fintype E] {K : S.KogutSusskind P H}
  {h : E ⊕ V ⊕ P ⊕ H → 𝒜} {J : Type*} [Fintype J] {T : J → Finset V} {W : J → 𝒜}
  (B : K.TermBounds h T W) (hτ : ∀ v, τ v * τ v = 1) {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q)
  (hs : star (gather K.vertexSupport h) = gather K.vertexSupport h) (hW : ∀ j, IsSelfAdjoint (W j))
  (hh : ∀ i, h i ∈ (S.vertexNet hτ hQ).region (K.vertexSupport i))
  (hWT : ∀ j, W j ∈ (S.vertexNet hτ hQ).region (T j)) (hT : ∀ j, (T j).Nonempty) {κ₀ κ' lam : ℝ}
  {m : ℕ} (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
  (hlam : m * energyScale (B.strength κ₀) κ₀ κ' ≤ lam)
include hs hW hh hWT hT hl hκ' hκ hm hlam

/-- **The effective Hamiltonian of a lattice gauge theory with a large term `λ N`**, for a
Kogut–Susskind Hamiltonian `H₀ = Σ_i h_i` with arbitrary terms `W_j` localized in nonempty sets
`T_j` of vertices, on any finite lattice: `N` is self-adjoint with `exp (2 π i N) = 1` and locally
generated in the net over the vertices, such as the penalty, a linear protection, or the sum of the
squares of the electric fields of a `U(1)` theory. The strength per vertex is `J(κ₀)`. -/
theorem exists_isEffectiveHamiltonian {N : 𝒜} (hN : IsSelfAdjoint N)
    (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1)
    (hloc : IsLocallyGenerated (S.vertexNet hτ hQ).closure N) :
    ∃ Y D' V' K₂, IsSecondOrderEffectiveHamiltonian (S.vertexNet hτ hQ) N
      (Sum.elim K.vertexSupport T) (Sum.elim h W) lam κ₀ κ' (B.strength κ₀) m Y D' V' K₂ :=
  ManyBody.exists_isSecondOrderEffectiveHamiltonian hN (star_gather_sumElim (T := T) hs hW) hl hper
    hloc
    (by rintro (i | j); exacts [hh i, hWT j])
    (by rintro (i | j); exacts [K.vertexSupport_nonempty i, hT j]) hκ' hκ hm (B.strength_nonneg κ₀)
    (B.siteStrength_le (hκ'.trans hκ.le)) hlam

variable (hsa : ∀ v, IsSelfAdjoint (Q v)) (hint : ∀ v, HasIntegerSpectrum (Q v))
include hsa hint

/-- **The effective Hamiltonian of the penalty `λ Σ_v Q_v²`** for a Kogut–Susskind Hamiltonian with
arbitrary gauge-breaking terms. -/
theorem exists_isEffectiveHamiltonian_penalty :
    ∃ Y D' V' K₂, IsSecondOrderEffectiveHamiltonian (S.vertexNet hτ hQ) (∑ v, Q v * Q v)
      (Sum.elim K.vertexSupport T) (Sum.elim h W) lam κ₀ κ' (B.strength κ₀) m Y D' V' K₂ :=
  (hQ.isGaussFamily hτ hsa hint).exists_isEffectiveHamiltonian_penalty
    (star_gather_sumElim (T := T) hs hW) (by rintro (i | j); exacts [hh i, hWT j])
    (by rintro (i | j); exacts [K.vertexSupport_nonempty i, hT j]) hl hκ' hκ hm
    (B.strength_nonneg κ₀) (B.siteStrength_le (hκ'.trans hκ.le)) hlam

end GaugeSystem.KogutSusskind

end LGT
