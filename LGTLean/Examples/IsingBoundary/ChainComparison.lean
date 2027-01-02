/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldBulk
import LGTLean.Gauge.Lattices.TorusTraversal
import LGTLean.Net.FlipCost
import LGTLean.Net.IsingEdgeMode
import LGTLean.Net.IsingTwoCopies

/-!
# Magnetization and the odd gap of the periodic square from an open chain

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. In a longitudinal field `u` the matrix is `M_u = M + u S`, where `S = ∑_x Z_x`
(`addField M spinTotal u`). `fieldDensity L a b u j = L⁻² ⟨v_j, S v_j⟩` is the magnetization per
site in the normalized eigenvector `v_j` of `M_u`. `HasOddGap L a b m` means that
`⟨f, M f⟩ ≤ (Λ − m) ‖f‖²` for all `f` that are odd under the flip of all spins, where `Λ` is the
largest eigenvalue of `M`.

An open chain of `L²` sites with the same couplings runs through every site of the torus and starts
at a given site `x`. Its largest eigenvalue, its response to a field at its end and its edge mode
are explicit. Three results follow.

* For `0 ≤ b < a` and `u ≥ 0`, the magnetization `μ` per site in the field `u` satisfies
  `u μ ≥ u √(1 − (b/a)²) − b (b/a)^(L² − 1)`. An inequality for two copies of the system shows that
  the largest eigenvalue for the chain rises by at most `u μ` when a field `±u` is added at its
  first site. Hence there is residual order for `b < a`.
* The odd gap satisfies `m √(∑_{j < L²} (b/a)^(2j)) ≤ 2b (b/a)^(L² − 1)`, so for `b < a` it is
  exponentially small in the number of sites. The same comparison shows that changing signs of
  bonds, weakening bonds and increasing the transverse field do not lower the odd gap.
* The odd gap is at least `2 (b + 4a) (b / (e (b + 4a)))^(L²)`. Every order of the `L²` single spin
  flips is a path from a configuration to its negative, and there are `(L²)!` of them.

For a comparison for the full gap at equal transverse fields see `LGT.Ising.graphMatrix_gap`.

## Main results

* `LGT.Ising.Boundary.site_magnetization_ge`, `LGT.Ising.Boundary.fieldDensity_ge`: the lower bounds
  on the magnetization.
* `LGT.Ising.Boundary.residual_of_lt`: residual order for `0 ≤ b < a`.
* `LGT.Ising.Boundary.signed_odd_bound`: the odd gap with arbitrary signs of the bonds.
* `LGT.Ising.Boundary.oddGap_mul_norm_le`, `LGT.Ising.Boundary.hasOddGap_exp`: the upper and the
  lower bound on the odd gap.
-/

open LGT.GroupElement (sgn)
open Filter Topology Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse TwoCopies

variable {L : ℕ} [NeZero L] {a b u : ℝ}

local notation "ℤ₂" => Multiplicative (ZMod 2)
local notation "V" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → ℤ₂
local notation "𝔼" => (Fin 2 → ZMod L) × Fin 2
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_addField (𝕄) spinTotal u

private def flip (p : V) : 𝕌 := flipSpin p 1

omit [NeZero L] in
private theorem flip_mul (p : V) (U : 𝕌) : U * flip p = flipSpin p U := by
  ext x
  by_cases hx : x = p
  · subst x
    simp [flip, flipSpin, mul_comm]
  · simp [flip, flipSpin, Function.update_of_ne hx]

private theorem flip_sq (p : V) : flip p * flip p = 1 := by
  rw [flip_mul, flip, flipSpin_flipSpin]

private def spin (p : V) : 𝕌 →* ℤˣ where
  toFun U := signEquiv (U p)
  map_one' := show signEquiv 1 = 1 by decide
  map_mul' U W := signEquiv_mul (U p) (W p)

omit [NeZero L] in
private theorem separates : TwoCopies.Separates (𝕌) := by
  intro U W h
  by_contra! h'
  exact h (funext fun x ↦ signEquiv.injective (h' (spin x)))

private def bond (e : 𝔼) (U : 𝕌) : ℝ :=
  sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1))

private def interaction : (𝔼) ⊕ (V) → (𝕌) →* ℤˣ
  | .inl e => spin e.1 * spin (e.1 + Pi.single e.2 1)
  | .inr p => spin p

omit [NeZero L] in
private theorem bond_sign (e : 𝔼) (U : 𝕌) :
    sgnR (interaction (.inl e) U) = bond e U := by
  simp [interaction, spin, sgnR, bond, sgn]

omit [NeZero L] in
private theorem site_sign (p : V) (U : 𝕌) :
    sgnR (interaction (.inr p) U) = sgn (U p) := rfl

private def offset (L : ℕ) [NeZero L] (a b : ℝ) : ℝ :=
  -(b * Fintype.card (Fin 2 → ZMod L)) - a * Fintype.card ((Fin 2 → ZMod L) × Fin 2)

private theorem signed_apply (J : (𝔼) → ℤˣ) (a b : ℝ) (g : 𝕌 → ℝ) (U : 𝕌) :
    (twistedMatrix J a b *ᵥ g) U =
      (offset L a b + a * ∑ e, sgnR (J e) * bond e U) * g U +
        b * ∑ i, g (U * flip i) := by
  rw [twistedMatrix_mulVec_real]
  simp only [isingPotential, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, flip_mul,
    offset, bond]
  ring

private theorem signed_action (J : (𝔼) → ℤˣ) (a b : ℝ) :
    HasAction (twistedMatrix J a b) flip (fun _ ↦ b)
      interaction (Sum.elim (fun e ↦ a * sgnR (J e)) (fun _ ↦ 0)) (offset L a b) := by
  intro g U
  rw [signed_apply, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, bond_sign, zero_mul, sum_const_zero, add_zero,
    ← sum_mul, mul_assoc a, ← mul_sum]
  ring

private theorem periodic_action (a b : ℝ) :
    HasAction (periodicMatrix L a b) flip (fun _ ↦ b)
      interaction (Sum.elim (fun _ ↦ a) (fun _ ↦ 0)) (offset L a b) := by
  simpa only [show sgnR 1 = 1 by simp [sgnR], mul_one] using
    signed_action (L := L) (fun _ ↦ 1) a b

private theorem full_action (a b u : ℝ) :
    HasAction (addField (periodicMatrix L a b) spinTotal u) flip (fun _ ↦ b)
      interaction (Sum.elim (fun _ ↦ a) (fun _ ↦ u)) (offset L a b) := by
  intro g U
  rw [addField, add_mulVec, Pi.add_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
    periodic_action, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, site_sign, zero_mul, sum_const_zero, ← sum_mul,
    ← mul_sum, spinTotal]
  ring

private theorem point_action {M : Matrix (𝕌) (𝕌) ℝ}
    {J : (𝔼) → ℝ} {K : (V) → ℝ} {c : ℝ}
    (h : HasAction M flip (fun _ ↦ b) interaction (Sum.elim J K) c)
    (x : V) (t : ℝ) :
    HasAction (addField M (fun U ↦ sgn (U x)) t) flip (fun _ ↦ b)
      interaction (Sum.elim J (fun y ↦ K y + if y = x then t else 0)) c := by
  intro g U
  rw [addField, add_mulVec, Pi.add_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
    h, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ↓reduceIte, site_sign]
  ring

open TorusTraversal

private def lineBonds (x : V) : Finset (𝔼) :=
  (range (L ^ 2 - 1)).image (fun j ↦ (site x j, direction L 2 j))

private def linePotential (x : V) (U : 𝕌) : ℝ := ∑ e ∈ lineBonds x, bond e U

private def lineMatrix (x : V) (a b : ℝ) : Matrix (𝕌) (𝕌) ℝ :=
  addField (periodicMatrix L 0 b) (linePotential x) a

private theorem line_apply (x : V) (a b : ℝ) (g : 𝕌 → ℝ) (U : 𝕌) :
    (lineMatrix x a b *ᵥ g) U = (offset L 0 b + a * linePotential x U) * g U +
      b * ∑ i, g (U * flip i) := by
  have hh := signed_apply (fun _ ↦ 1) 0 b g U
  simp only [add_zero, zero_mul] at hh
  rw [lineMatrix, addField, add_mulVec, Pi.add_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_diagonal, periodicMatrix, hh]
  ring

private theorem line_action (x : V) (a b : ℝ) :
    HasAction (lineMatrix x a b) flip (fun _ ↦ b)
      interaction (Sum.elim (fun e ↦ if e ∈ lineBonds x then a else 0) (fun _ ↦ 0))
        (offset L 0 b) := by
  intro g U
  rw [line_apply, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, bond_sign, zero_mul, sum_const_zero, add_zero,
    ite_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, ← mul_sum, linePotential]
  ring

private def lineSpin (x : V) (j : ℕ) (U : 𝕌) := sgn (U (site x j))

private theorem isChain (x : V) (a b : ℝ) :
    EdgeMode.IsChain (lineMatrix x a b) flip (site x) (lineSpin x) (L ^ 2 - 1)
      a b (offset L 0 b) := by
  refine ⟨site_inj x, flip_sq, ?_, ?_, ?_⟩
  · intro j _ U
    exact unit_sq (signEquiv (U (site x j)))
  · intro j _ i U
    rw [lineSpin, flip_mul, flipSpin, lineSpin]
    split_ifs with he
    · subst i
      rw [Function.update_self, signR_ofAdd_mul]
    · rw [Function.update_of_ne (Ne.symm he)]
  · intro g U
    rw [line_apply, linePotential, lineBonds, sum_image]
    · congr 4
      refine sum_congr rfl fun j hj ↦ ?_
      rw [bond, lineSpin, lineSpin, site_succ x (by have := mem_range.mp hj; omega)]
    · intro i hi j hj he
      exact site_inj x (mem_range.mp hi).le (mem_range.mp hj).le (congrArg Prod.fst he)

private theorem field_transfer (x : V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) {i : 𝕌}
    (hi : ∀ k, (ℍ).eigenvalues k ≤ (ℍ).eigenvalues i)
    {v : ℝ} (hv : ∀ g, form (lineMatrix x a b) g ≤ v * ∑ U, g U ^ 2)
    {t : ℝ} (ht : |t| = u) (g : 𝕌 → ℝ) :
    form (addField (lineMatrix x a b) (lineSpin x 0) t) g ≤
      (v + u * (∑ U, sgn (U x) * ((ℍ).eigenfunction i U) ^ 2)) * ∑ U, g U ^ 2 := by
  let f := (ℍ).eigenfunction i
  have hf : ∑ U, f U ^ 2 = 1 := by
    simpa only [f, sq, ite_true] using (ℍ).sum_eigenfunction_mul i i
  have hs : lineSpin x 0 = fun U ↦ sgn (U x) := by
    funext U
    simp only [lineSpin, site_zero]
  rw [hs]
  have hM := full_action (L := L) a b u
  have hN := line_action x a b
  refine TwoCopies.response_le separates (point_action hM x (-u)) (point_action hN x t)
    hM hN flip_sq (fun _ ↦ hb) ?_ hf rfl ?_ hv g
  · rintro (e | y) ε
    · simp only [Sum.elim_inl]
      apply abs_le.mpr
      refine ⟨?_, le_rfl⟩
      rcases Int.units_eq_one_or ε with rfl | rfl <;> split_ifs <;> simp [sgnR] <;> linarith
    · by_cases he : y = x
      · have hv' : |sgnR ε| = 1 := by
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [sgnR]
        simp [he, abs_mul, hv', ht]
      · simp [he, abs_of_nonneg hu]
  · intro w
    rw [form_addField _ (-u) f, show form (addField (periodicMatrix L a b) spinTotal u) f =
      (ℍ).eigenvalues i from top_form _ _]
    have hc := form_le_max (ℍ) hi w
    dsimp only [f]
    linarith only [hc]

/-- For `0 ≤ b < a`, `u ≥ 0` and every site `x`, the magnetization `μ = ⟨v, Z_x v⟩` in a normalized
ground state `v` in the field `u` satisfies `u μ ≥ u √(1 − (b/a)²) − b (b/a)^(L² − 1)`. -/
theorem site_magnetization_ge (x : V) (hb : 0 ≤ b) (hba : b < a) (hu : 0 ≤ u) {i : 𝕌}
    (hi : ∀ k, (ℍ).eigenvalues k ≤ (ℍ).eigenvalues i) :
    u * √(1 - (b / a) ^ 2) - b * (b / a) ^ (L ^ 2 - 1) ≤
      u * (∑ U, sgn (U x) * ((ℍ).eigenfunction i U) ^ 2) := by
  have ha := hb.trans_lt hba
  have hN : (lineMatrix x a b).IsHermitian :=
    isHermitian_addField (isHermitian_twistedMatrix (fun _ ↦ 1) 0 b) _ _
  obtain ⟨j, _, hj⟩ := exists_max_image univ hN.eigenvalues univ_nonempty
  have htop := form_le_max hN (i := j) (fun k ↦ hj k (mem_univ k))
  have hg : ∑ U, hN.eigenfunction j U ^ 2 = 1 := by
    simpa only [sq, ite_true] using hN.sum_eigenfunction_mul j j
  exact EdgeMode.response (isChain x a b) (div_mul_cancel₀ _ ha.ne') (div_nonneg hb ha.le)
    ((div_le_one ha).mpr hba.le) hb hg (hN.mulVec_eigenfunction j)
    (field_transfer x ha.le hb hu hi htop (abs_of_nonneg hu))
    (field_transfer x ha.le hb hu hi htop ((abs_neg u).trans (abs_of_nonneg hu)))

/-- **Magnetization on the square torus.** For `0 ≤ b < a` and `u ≥ 0`, the magnetization per site
`μ` in the field `u` satisfies `u μ ≥ u √(1 − (b/a)²) − b (b/a)^(L² − 1)`. -/
theorem fieldDensity_ge (hb : 0 ≤ b) (hba : b < a) (hu : 0 ≤ u) {i : 𝕌}
    (hi : ∀ k, (ℍ).eigenvalues k ≤ (ℍ).eigenvalues i) :
    u * √(1 - (b / a) ^ 2) - b * (b / a) ^ (L ^ 2 - 1) ≤ u * fieldDensity L a b u i := by
  have hp := NeZero.pos L
  have ht := sum_le_sum (s := univ) (fun x _ ↦ site_magnetization_ge x hb hba hu hi)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm] at ht
  have hc : (Fintype.card (V) : ℝ) = (L : ℝ) ^ 2 := by simp [ZMod.card]
  rw [hc, mul_comm ((L : ℝ) ^ 2)] at ht
  rw [fieldDensity, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  simpa only [spinTotal, sum_mul] using ht

/-- For `0 ≤ b < a` there is residual order: a positive lower bound on the magnetization per site
that holds for all small fields `u > 0` on arbitrarily large squares of odd width. -/
theorem residual_of_lt (hb : 0 ≤ b) (hba : b < a) : ResidualOrder a b := by
  have ha := hb.trans_lt hba
  have hq := div_nonneg hb ha.le
  have hq' := (div_lt_one ha).mpr hba
  have hs : 0 < 1 - (b / a) ^ 2 := by nlinarith
  let m := √(1 - (b / a) ^ 2) / 2
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨m, hm, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  have ht : Tendsto (fun n : ℕ ↦ b * (b / a) ^ ((2 * n + 1) ^ 2 - 1)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (2 * n + 1) ^ 2 - 1) atTop atTop := by
      refine tendsto_atTop_mono (f := id) (fun n ↦ ?_) tendsto_id
      have h : n + 1 ≤ (2 * n + 1) ^ 2 := by nlinarith
      exact Nat.le_sub_one_of_lt h
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').comp hlim).const_mul b
  apply Eventually.frequently
  filter_upwards [ht.eventually_lt_const (mul_pos hu hm)] with n hn
  let A := isHermitian_addField
    (isHermitian_twistedMatrix (l := 2 * n + 1) (fun _ ↦ 1) a b) spinTotal u
  obtain ⟨j, hj⟩ := Finite.exists_max A.eigenvalues
  refine ⟨j, hj, le_of_mul_le_mul_left ?_ hu⟩
  have hh := fieldDensity_ge hb hba hu.le hj
  dsimp only [m] at *
  linarith only [hn, hh]

/-! ## The first odd energy -/

variable {m : ℝ}

private theorem odd_transfer (hb : 0 < b) (h : HasOddGap L a b m)
    {N : Matrix (𝕌) (𝕌) ℝ} {b' c v : ℝ} {J : (𝔼) → ℝ}
    (hN : HasAction N flip (fun _ ↦ b') interaction
      (Sum.elim J (fun _ ↦ 0)) c)
    (hj : ∀ e, |J e| ≤ a) (hb' : b ≤ b')
    (hv : ∀ g, form N g ≤ v * ∑ U, g U ^ 2)
    (g : 𝕌 → ℝ) (hg : ∀ U, g (flipAll U) = -g U) :
    form N g ≤ (v - m) * ∑ U, g U ^ 2 := by
  obtain ⟨i, hi⟩ := Finite.exists_max (𝕄).eigenvalues
  let f := (𝕄).eigenfunction i
  have he := (twistedMatrix_top _ a hb hi).2
  have hr (U : 𝕌) : U * (fun _ ↦ Multiplicative.ofAdd 1 : 𝕌) = flipAll U := mul_comm _ _
  have hx := TwoCopies.sector_le separates (periodic_action a b) hN flip_sq
    (fun _ ↦ (abs_of_pos hb).le.trans hb') (by
      rintro (e | y)
      · exact hj e
      · simp)
    (fun _ : Unit ↦ (fun _ ↦ Multiplicative.ofAdd 1 : 𝕌))
    (ε := fun _ ↦ 1) (η := fun _ ↦ -1) (fun _ ↦ by norm_num)
    (f := f) (g := g) (fun _ U ↦ by rw [hr, one_mul]; exact he U)
    (fun _ U ↦ by rw [hr, hg, neg_one_mul])
    (u := (𝕄).eigenvalues i - m)
    (fun o ho ↦ h _ ⟨⟨i, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hi k⟩ o
      (fun U ↦ by simpa only [hr, one_mul, neg_one_mul] using ho () U)) hv
  have h₁ : ∑ U, f U ^ 2 = 1 := sum_eigenfunction_sq a b i
  have h₂ : form (periodicMatrix L a b) f = (𝕄).eigenvalues i := top_form _ _
  rw [h₁, h₂] at hx
  linarith only [hx]

/-- **Odd gap under frustration.** Let `b > 0` and let `HasOddGap L a b m` hold. Consider the matrix
with arbitrary signs of the bonds, a bond coupling `|a'| ≤ a` and a transverse field `b' ≥ b`, and
let `v` be an upper bound for its quadratic form on normalized functions. Then on normalized odd
functions the form is at most `v − m`. -/
theorem signed_odd_bound (hb : 0 < b) (h : HasOddGap L a b m)
    {a' b' : ℝ} (ha' : |a'| ≤ a) (hb' : b ≤ b') (J : (𝔼) → ℤˣ)
    {v : ℝ} (hv : ∀ g, form (twistedMatrix J a' b') g ≤ v * ∑ U, g U ^ 2)
    (g : 𝕌 → ℝ) (hg : ∀ U, g (flipAll U) = -g U) :
    form (twistedMatrix J a' b') g ≤ (v - m) * ∑ U, g U ^ 2 := by
  refine odd_transfer hb h (signed_action J a' b') (fun e ↦ ?_) hb' hv g hg
  rcases sgnR_eq (J e) with he | he <;> simpa [he] using ha'

private theorem line_top (x : V) (hb : 0 < b) (hN : (lineMatrix x a b).IsHermitian)
    {i : 𝕌} (hi : ∀ k, hN.eigenvalues k ≤ hN.eigenvalues i) (U : 𝕌) :
    hN.eigenfunction i (flipAll U) = hN.eigenfunction i U := by
  have he (U W : 𝕌) (hne : U ≠ W) : lineMatrix x a b U W = periodicMatrix L 0 b U W := by
    rw [lineMatrix, addField, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_ne _ hne,
      smul_zero, add_zero]
  have hp (U W : 𝕌) (hne : U ≠ W) : 0 ≤ lineMatrix x a b U W := by
    rw [he U W hne]
    exact twistedMatrix_nonneg _ _ hb.le _ _ hne
  have hm := hN.eigenvalue_lt_of_connected hp (by
    intro Z U₀ h₀ hc
    exact twistedMatrix_connected _ 0 hb Z U₀ h₀ fun P hP W hh hne ↦
      hc P hP W (hh.trans_eq (he P W hne).symm) hne) hi
  refine hN.top_comp_eq hm hp flipAll ?_ U
  intro P W
  have hP : linePotential x (flipAll P) = linePotential x P :=
    sum_congr rfl fun e _ ↦ pairSign_flipAll e.1 (e.1 + Pi.single e.2 1) P
  simp only [lineMatrix, addField, Matrix.add_apply, periodicMatrix, twistedMatrix_flipAll,
    Matrix.smul_apply, diagonal_apply, Equiv.apply_eq_iff_eq, hP]

omit [NeZero L] in
private theorem mode_odd (x : V) (n : ℕ) (q : ℝ) {g : 𝕌 → ℝ}
    (hg : ∀ U, g (flipAll U) = g U) (U : 𝕌) :
    EdgeMode.mode flip (site x) (lineSpin x) n q g (flipAll U) =
      -EdgeMode.mode flip (site x) (lineSpin x) n q g U := by
  rw [EdgeMode.mode, EdgeMode.mode, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have he (W : 𝕌) : flipAll U * W = flipAll (U * W) := mul_assoc _ _ _
  have hs : lineSpin x j (flipAll U) = -lineSpin x j U := signR_ofAdd_mul _
  rw [EdgeMode.majorana, he, hg, hs, EdgeMode.majorana, neg_mul, mul_neg]

/-- **Upper bound on the odd gap.** For `a, b > 0` and `HasOddGap L a b m`, one has
`m √(∑_{j < L²} (b/a)^(2j)) ≤ 2b (b/a)^(L² − 1)`. The trial function is the edge mode of an open
chain through all `L²` sites. -/
theorem oddGap_mul_norm_le (ha : 0 < a) (hb : 0 < b) (h : HasOddGap L a b m) :
    m * √(∑ j ∈ range (L ^ 2), ((b / a) ^ 2) ^ j) ≤ 2 * b * (b / a) ^ (L ^ 2 - 1) := by
  let x : V := 0
  have hN : (lineMatrix x a b).IsHermitian :=
    isHermitian_addField (isHermitian_twistedMatrix (fun _ ↦ 1) 0 b) _ _
  obtain ⟨i, hi⟩ := Finite.exists_max hN.eigenvalues
  have hg : ∑ U, hN.eigenfunction i U ^ 2 = 1 := by
    simpa only [sq, ite_true] using hN.sum_eigenfunction_mul i i
  have hj (e : 𝔼) : |if e ∈ lineBonds x then a else 0| ≤ a := by
    split_ifs <;> simp [abs_of_pos ha, ha.le]
  have ho := odd_transfer hb h (line_action x a b) hj le_rfl (form_le_max _ hi) _
    (mode_odd x (L ^ 2 - 1) (b / a) (line_top x hb hN hi))
  have hs := EdgeMode.gap_le (isChain x a b) (div_mul_cancel₀ _ ha.ne') (div_nonneg hb.le ha.le)
    hb.le hg (hN.mulVec_eigenfunction i) ho
  rwa [Nat.sub_add_cancel (show 1 ≤ L ^ 2 from pow_pos (NeZero.pos L) 2)] at hs

/-! ## The lower bound from all orders of the flips -/

private theorem flip_product (U : 𝕌) : U * ∏ x, flip x = flipAll U := by
  ext p
  rw [Pi.mul_apply, Finset.prod_apply, prod_eq_single_of_mem p (mem_univ _)]
  · change U p * flip p p = Multiplicative.ofAdd 1 * U p
    simp [flip, flipSpin, mul_comm]
  · intro j _ hj
    simp [flip, flipSpin, Function.update_of_ne hj.symm]

private theorem potential_bounds (ha : 0 ≤ a) (U : 𝕌) :
    -(4 * a * (L : ℝ) ^ 2) ≤ isingPotential (fun _ ↦ 1) a U ∧
      isingPotential (fun _ ↦ 1) a U ≤ 0 := by
  let W (e : 𝔼) := 1 - sgnR 1 * bond e U
  have he (e : 𝔼) : 0 ≤ W e ∧ W e ≤ 2 := by
    rcases GroupElement.sgn_eq (U e.1) with h | h <;>
      rcases GroupElement.sgn_eq (U (e.1 + Pi.single e.2 1)) with k | k <;>
      norm_num [W, bond, sgnR, h, k]
  have h₀ : 0 ≤ ∑ e, W e := sum_nonneg (fun e _ ↦ (he e).1)
  have h₁ : ∑ e, W e ≤ ∑ _ : (𝔼), (2 : ℝ) := sum_le_sum (fun e _ ↦ (he e).2)
  have hc : ∑ _ : (𝔼), (2 : ℝ) = 4 * (L : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card]
    ring
  change _ ≤ -(a * ∑ e, W e) ∧ -(a * ∑ e, W e) ≤ 0
  exact ⟨neg_le_neg ((mul_le_mul_of_nonneg_left (h₁.trans_eq hc) ha).trans_eq (by ring)),
    neg_nonpos.mpr (mul_nonneg ha h₀)⟩

private theorem form_nonpos (ha : 0 ≤ a) (hb : 0 ≤ b) (f : 𝕌 → ℝ) :
    form (periodicMatrix L a b) f ≤ 0 := by
  have hk : 0 ≤ ∑ U, f U * (∑ p, (f U - f (flipSpin p U))) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_nonneg fun p _ ↦ ?_
    have he := sum_flipSpin p (fun U ↦ f U ^ 2)
    have hh := sum_nonneg (s := univ) (fun U _ ↦ sq_nonneg (f U - f (flipSpin p U)))
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, mul_sub, mul_assoc (2 : ℝ), ← mul_sum,
      ← sq (f _)] at hh ⊢
    linarith only [hh, he]
  have hp := sum_nonpos (s := univ) fun U _ ↦
    mul_nonpos_of_nonpos_of_nonneg (potential_bounds ha U).2 (sq_nonneg (f U))
  rw [form]
  simp only [periodicMatrix, twistedMatrix_mulVec_real, mul_add, mul_neg,
    mul_left_comm (f _) b, mul_left_comm (f _) (isingPotential _ _ _), ← sq,
    sum_add_distrib, sum_neg_distrib, ← mul_sum]
  exact add_nonpos (neg_nonpos.mpr (mul_nonneg hb hk)) hp

private theorem dominates_flips (ha : 0 ≤ a) (b : ℝ) :
    FlipCost.Dominates (FlipCost.shift (periodicMatrix L a b) ((L : ℝ) ^ 2 * (b + 4 * a)))
      flip (fun _ ↦ b) := by
  intro f hf U
  rw [FlipCost.shift_apply, periodicMatrix, twistedMatrix_mulVec_real]
  simp only [flip_mul, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (V) : ℝ) = (L : ℝ) ^ 2 := by simp [ZMod.card]
  rw [hc]
  linarith only [mul_le_mul_of_nonneg_right (potential_bounds ha U).1 (hf U)]

/-- **Lower bound on the odd gap.** For `a ≥ 0` and `b > 0` the odd gap on the square of width `L`
is at least `2 (b + 4a) (b / (e (b + 4a)))^(L²)`. -/
theorem hasOddGap_exp (L : ℕ) [NeZero L] (ha : 0 ≤ a) (hb : 0 < b) :
    HasOddGap L a b (2 * (b + 4 * a) * (b / (Real.exp 1 * (b + 4 * a))) ^ (L ^ 2)) := by
  intro Λ hΛ f hf
  have hn : Λ ≤ 0 := by
    obtain ⟨i, rfl⟩ := hΛ.1
    rw [← top_form]
    exact form_nonpos ha hb.le _
  have hh := FlipCost.cost_uniform (isHermitian_twistedMatrix _ _ _) hΛ
    (dominates_flips ha b) hb.le (show 0 < b + 4 * a by positivity) univ univ_nonempty
    (by simpa [ZMod.card] using hn) (f := f) (by simpa only [flip_product] using hf)
  simpa only [card_univ, show Fintype.card (Fin 2 → ZMod L) = L ^ 2 by simp [ZMod.card]] using hh

end LGT.Ising.Boundary
