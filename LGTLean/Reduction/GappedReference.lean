/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.DiagonalPenalty
import LGTLean.Reduction.FluxTailDynamics
import LGTLean.Reduction.UnboundedSplitting

/-!
# A reference state with a gap for the changes on small sets

Let `d` be a real function on `X`, the unperturbed energy, and let `Ω` be a vector of `ℓ²(X)` with a
definite energy, for example a straight string of flux between two static charges. `Ω` need not have
the least energy. `LGT.IsGappedReference` describes that every change of `Ω` by a local operator on
a small set changes the energy by at least `g`, upwards or downwards:

* for every small set `Z` there is a local projection `P_Z` with `P_Z Ω = Ω`, and
  `P_Z T Ω = c Ω` for every local operator `T` on `Z`;
* the vectors in the range of `(1 - P_Z) T P_Z` have an energy `e_Z` inside `Z` that is higher or
  lower by at least `g`. This is required for every state in the range of `P_Z`,
  whatever it is outside `Z`.

In comparison with `LGT.PatternGap.IsReference` the energy of a change is not required to control
the sum of the absolute values of the local changes, and `P_Z` need not be a projection on labels.
In return the perturbation has to be bounded in norm.

`LGT.IsGappedReference.splitting` is the splitting of the local operators: `𝒟_Z` removes
`(1 - P_Z) T P_Z` and its adjoint if `Z` is small, and `𝒮_Z` divides these parts by the change of
the energy. For the other sets `𝒟_Z` is the identity.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody ManyBody.Potential LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT

variable {X V : Type*}

/-- **A reference vector `Ω` with a gap for the changes on small sets.** `d` is the energy, `e_Z`
its part inside `Z`, with the value `E_Z` in the reference, and `Sm` the small sets. -/
structure IsGappedReference (𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) (d : X → ℝ)
    (Sm : Finset V → Prop) (g : ℝ) (e : Finset V → X → ℝ) (E : Finset V → ℝ)
    (P : Finset V → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (E₀ : ℝ) (Ω : ℓ²(X, ℂ)) : Prop where
  gap_pos : 0 < g
  isClosed : ∀ Z, IsClosed (𝔄.region Z : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))
  star_mem : ∀ Z, ∀ T ∈ 𝔄.region Z, star T ∈ 𝔄.region Z
  proj_mem : ∀ Z, Sm Z → P Z ∈ 𝔄.region Z
  star_proj : ∀ Z, Sm Z → star (P Z) = P Z
  proj_mul_self : ∀ Z, Sm Z → P Z * P Z = P Z
  /-- The bounded functions of the energy inside `Z` are local. -/
  cutoff_mem : ∀ Z, Sm Z → ∀ (θ : ℝ → ℝ) (C : ℝ) (hθ : ∀ a, |θ a| ≤ C),
    mulOp (fun x ↦ θ (e Z x)) C (fun _ ↦ hθ _) ∈ 𝔄.region Z
  /-- A local operator changes the energy only inside its set. -/
  energy : ∀ Z, Sm Z → ∀ T ∈ 𝔄.region Z, ∀ x y, T (ketL2 y) x ≠ 0 → d x - d y = e Z x - e Z y
  low : ∀ Z, Sm Z → ∀ ψ x, P Z ψ x ≠ 0 → e Z x = E Z
  /-- A change on a small set changes the energy, upwards or downwards. -/
  gap : ∀ Z, Sm Z → ∀ T ∈ 𝔄.region Z, ∀ ψ x, ((1 - P Z) * T * P Z) ψ x ≠ 0 → g ≤ |e Z x - E Z|
  scalar : ∀ Z, Sm Z → ∀ T ∈ 𝔄.region Z, ∃ c : ℂ, P Z (T Ω) = c • Ω
  norm_state : ‖Ω‖ = 1
  proj_state : ∀ Z, Sm Z → P Z Ω = Ω
  energy_state : ∀ x, Ω x ≠ 0 → d x = E₀

/-- The inverse of the change of the energy, cut off below `g`. -/
def changeInv (g E a : ℝ) : ℝ := if g ≤ |a - E| then (a - E)⁻¹ else 0

theorem abs_changeInv_le {g : ℝ} (hg : 0 < g) (E a : ℝ) : |changeInv g E a| ≤ g⁻¹ := by
  rw [changeInv]
  split_ifs with h
  · rw [abs_inv]
    exact inv_anti₀ hg h
  · rw [abs_zero]; positivity

namespace IsGappedReference

variable {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {d : X → ℝ} {Sm : Finset V → Prop} {g : ℝ}
  {e : Finset V → X → ℝ} {E : Finset V → ℝ} {P : Finset V → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {E₀ : ℝ}
  {Ω : ℓ²(X, ℂ)} (hR : IsGappedReference 𝔄 d Sm g e E P E₀ Ω)
include hR

/-- The inverse of the change of the energy inside `Z`. -/
def inv (Z : Finset V) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (fun x ↦ changeInv g (E Z) (e Z x)) g⁻¹ fun _ ↦ abs_changeInv_le hR.gap_pos _ _

theorem norm_inv_le (Z : Finset V) : ‖hR.inv Z‖ ≤ g⁻¹ :=
  norm_mulOp_le _ _ _ (inv_nonneg.2 hR.gap_pos.le)

theorem inv_mem {Z : Finset V} (hZ : Sm Z) : hR.inv Z ∈ 𝔄.region Z :=
  hR.cutoff_mem Z hZ (changeInv g (E Z)) g⁻¹ (abs_changeInv_le hR.gap_pos _)

theorem star_inv (Z : Finset V) : star (hR.inv Z) = hR.inv Z :=
  isSelfAdjoint_mulOp _ _ _

variable {Z : Finset V} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem norm_proj_le (hZ : Sm Z) : ‖P Z‖ ≤ 1 :=
  IsStarProjection.norm_le _ ⟨hR.proj_mul_self Z hZ, hR.star_proj Z hZ⟩

theorem norm_one_sub_proj_le (hZ : Sm Z) : ‖1 - P Z‖ ≤ 1 :=
  IsStarProjection.norm_le _ (IsStarProjection.one_sub ⟨hR.proj_mul_self Z hZ, hR.star_proj Z hZ⟩)

theorem norm_up_le (hZ : Sm Z) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖(1 - P Z) * T * P Z‖ ≤ ‖T‖ := by
  calc _ ≤ ‖1 - P Z‖ * ‖T‖ * ‖P Z‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖T‖ * 1 := by
        gcongr
        exacts [hR.norm_one_sub_proj_le hZ, hR.norm_proj_le hZ]
    _ = _ := by ring

theorem norm_down_le (hZ : Sm Z) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖P Z * T * (1 - P Z)‖ ≤ ‖T‖ := by
  calc _ ≤ ‖P Z‖ * ‖T‖ * ‖1 - P Z‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖T‖ * 1 := by
        gcongr
        exacts [hR.norm_proj_le hZ, hR.norm_one_sub_proj_le hZ]
    _ = _ := by ring

theorem up_mem (hZ : Sm Z) (hT : T ∈ 𝔄.region Z) : (1 - P Z) * T * P Z ∈ 𝔄.region Z :=
  mul_mem (mul_mem (sub_mem (one_mem _) (hR.proj_mem Z hZ)) hT) (hR.proj_mem Z hZ)

theorem down_mem (hZ : Sm Z) (hT : T ∈ 𝔄.region Z) : P Z * T * (1 - P Z) ∈ 𝔄.region Z :=
  mul_mem (mul_mem (hR.proj_mem Z hZ) hT) (sub_mem (one_mem _) (hR.proj_mem Z hZ))

theorem star_up (hZ : Sm Z) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    star ((1 - P Z) * T * P Z) = P Z * star T * (1 - P Z) := by
  rw [star_mul, star_mul, star_sub, star_one, hR.star_proj Z hZ, mul_assoc]

theorem star_down (hZ : Sm Z) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    star (P Z * T * (1 - P Z)) = (1 - P Z) * star T * P Z := by
  rw [star_mul, star_mul, star_sub, star_one, hR.star_proj Z hZ, mul_assoc]

/-- **The commutator equation** for an operator from the range of `P_Z` to its complement. -/
theorem hasEnergyCommutator_up (hZ : Sm Z) (hT : T ∈ 𝔄.region Z) :
    HasEnergyCommutator d (hR.inv Z * ((1 - P Z) * T * P Z)) (-((1 - P Z) * T * P Z)) := by
  refine hasEnergyCommutator_of_matrix fun x y ↦ ?_
  set K := (1 - P Z) * T * P Z with hK
  change (changeInv g (E Z) (e Z x) : ℂ) * K (ketL2 y) x * d y - -(K (ketL2 y) x) =
    d x * ((changeInv g (E Z) (e Z x) : ℂ) * K (ketL2 y) x)
  by_cases h0 : K (ketL2 y) x = 0
  · rw [h0]; ring
  have h1 := hR.gap Z hZ T hT _ _ h0
  have h2 := hR.energy Z hZ K (hR.up_mem hZ hT) x y h0
  -- the energy of `y`
  have h3 : e Z y = E Z := by
    by_contra h4
    have h5 : P Z (ketL2 y) = 0 := by
      have h6 : ∀ z, P Z (ketL2 y) z = 0 := fun z ↦ by
        have h7 : P Z (ketL2 z) y = 0 := by
          by_contra h8
          exact h4 (hR.low Z hZ _ _ h8)
        rw [← inner_ketL2 z, ← hR.star_proj Z hZ, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ketL2, h7, map_zero]
      exact lp.ext (funext h6)
    apply h0
    change ((1 - P Z) * T) (P Z (ketL2 y)) x = 0
    rw [h5, map_zero]
    rfl
  have hg := hR.gap_pos
  have h4 : ((d x : ℂ) - d y) * changeInv g (E Z) (e Z x) = 1 := by
    rw [changeInv, ite_eq_left h1, ← Complex.ofReal_sub, h2, h3, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (abs_pos.1 (hg.trans_le h1)), Complex.ofReal_one]
  linear_combination (-K (ketL2 y) x) * h4

theorem hasEnergyCommutator_down (hZ : Sm Z) (hT : T ∈ 𝔄.region Z) :
    HasEnergyCommutator d (P Z * T * (1 - P Z) * hR.inv Z) (P Z * T * (1 - P Z)) := by
  have h1 := (hR.hasEnergyCommutator_up hZ (hR.star_mem Z T hT)).adjoint
  rwa [star_mul, star_neg, neg_neg, hR.star_inv, hR.star_up hZ, star_star] at h1

open Classical in
/-- **The splitting of the local operators at a reference vector.** -/
def splitting : LocalSplitting 𝔄 (2 / g) 3 where
  diag Z := if Sm Z then LinearMap.id - LinearMap.mulLeftRight ℂ (1 - P Z, P Z) -
    LinearMap.mulLeftRight ℂ (P Z, 1 - P Z) else LinearMap.id
  prim Z := if Sm Z then LinearMap.mulLeftRight ℂ (hR.inv Z * (1 - P Z), P Z) -
    LinearMap.mulLeftRight ℂ (P Z, (1 - P Z) * hR.inv Z) else 0
  nonneg := div_nonneg zero_le_two hR.gap_pos.le
  one_le := by norm_num
  diag_diag Z T := by
    split_ifs with hZ
    · have hPP := hR.proj_mul_self Z hZ
      have h1 : (1 - P Z) * P Z = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
      have h2 : P Z * (1 - P Z) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
      set D := T - (1 - P Z) * T * P Z - P Z * T * (1 - P Z) with hD
      have h3 : D = P Z * T * P Z + (1 - P Z) * T * (1 - P Z) := by rw [hD]; noncomm_ring
      change D - (1 - P Z) * D * P Z - P Z * D * (1 - P Z) = D
      have h4 : (1 - P Z) * D * P Z = 0 := by
        calc _ = ((1 - P Z) * P Z) * T * P Z * P Z +
              (1 - P Z) * (1 - P Z) * T * ((1 - P Z) * P Z) := by rw [h3]; noncomm_ring
          _ = 0 := by rw [h1]; simp
      have h5 : P Z * D * (1 - P Z) = 0 := by
        calc _ = P Z * P Z * T * (P Z * (1 - P Z)) +
              (P Z * (1 - P Z)) * T * (1 - P Z) * (1 - P Z) := by rw [h3]; noncomm_ring
          _ = 0 := by rw [h2]; simp
      rw [h4, h5, sub_zero, sub_zero]
    · rfl
  norm_diag_le Z T := by
    split_ifs with hZ
    · change ‖T - (1 - P Z) * T * P Z - P Z * T * (1 - P Z)‖ ≤ _
      have h1 := hR.norm_up_le hZ T
      have h2 := hR.norm_down_le hZ T
      have h3 := norm_sub_le (T - (1 - P Z) * T * P Z) (P Z * T * (1 - P Z))
      have h4 := norm_sub_le T ((1 - P Z) * T * P Z)
      linarith
    · change ‖T‖ ≤ _
      linarith [norm_nonneg T]
  norm_prim_le Z T := by
    have hg := hR.gap_pos
    split_ifs with hZ
    · change ‖hR.inv Z * (1 - P Z) * T * P Z - P Z * T * ((1 - P Z) * hR.inv Z)‖ ≤ _
      have h0 := hR.norm_inv_le Z
      have h1 : ‖hR.inv Z * (1 - P Z) * T * P Z‖ ≤ g⁻¹ * ‖T‖ := by
        rw [mul_assoc, mul_assoc, ← mul_assoc (1 - P Z)]
        exact (norm_mul_le _ _).trans (mul_le_mul h0 (hR.norm_up_le hZ T) (norm_nonneg _)
          (inv_nonneg.2 hg.le))
      have h2 : ‖P Z * T * ((1 - P Z) * hR.inv Z)‖ ≤ ‖T‖ * g⁻¹ := by
        rw [← mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_mul (hR.norm_down_le hZ T) h0 (norm_nonneg _)
          (norm_nonneg _))
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
    · change ‖(0 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ _
      rw [norm_zero]; positivity
  diag_mem Z T hT := by
    split_ifs with hZ
    · exact sub_mem (sub_mem hT (hR.up_mem hZ hT)) (hR.down_mem hZ hT)
    · exact hT
  prim_mem Z T hT := by
    split_ifs with hZ
    · have h1 := sub_mem (one_mem (𝔄.region Z)) (hR.proj_mem Z hZ)
      exact sub_mem (mul_mem (mul_mem (mul_mem (hR.inv_mem hZ) h1) hT) (hR.proj_mem Z hZ))
        (mul_mem (mul_mem (hR.proj_mem Z hZ) hT) (mul_mem h1 (hR.inv_mem hZ)))
    · exact zero_mem _

open Classical in
theorem splitting_diag (hZ : Sm Z) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    hR.splitting.diag Z T = T - (1 - P Z) * T * P Z - P Z * T * (1 - P Z) := by
  change (if Sm Z then _ else _ : _ →ₗ[ℂ] _) T = _
  rw [ite_eq_left hZ]
  rfl

open Classical in
theorem splitting_diag_of_not (hZ : ¬Sm Z) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    hR.splitting.diag Z T = T := by
  change (if Sm Z then _ else _ : _ →ₗ[ℂ] _) T = _
  rw [ite_eq_right hZ]
  rfl

open Classical in
theorem splitting_prim (hZ : Sm Z) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    hR.splitting.prim Z T =
      hR.inv Z * ((1 - P Z) * T * P Z) - P Z * T * (1 - P Z) * hR.inv Z := by
  change (if Sm Z then _ else _ : _ →ₗ[ℂ] _) T = _
  rw [ite_eq_left hZ]
  change hR.inv Z * (1 - P Z) * T * P Z - P Z * T * ((1 - P Z) * hR.inv Z) = _
  simp only [mul_assoc]

open Classical in
theorem splitting_prim_of_not (hZ : ¬Sm Z) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    hR.splitting.prim Z T = 0 := by
  change (if Sm Z then _ else _ : _ →ₗ[ℂ] _) T = _
  rw [ite_eq_right hZ]
  rfl

theorem isStar_splitting : hR.splitting.IsStar where
  star_diag Z T := by
    by_cases hZ : Sm Z
    · rw [hR.splitting_diag hZ, hR.splitting_diag hZ, star_sub, star_sub, hR.star_up hZ,
        hR.star_down hZ]
      abel
    · rw [hR.splitting_diag_of_not hZ, hR.splitting_diag_of_not hZ]
  star_prim Z T := by
    by_cases hZ : Sm Z
    · rw [hR.splitting_prim hZ, hR.splitting_prim hZ, star_sub, star_mul, star_mul _ (hR.inv Z),
        hR.star_inv, hR.star_up hZ, hR.star_down hZ]
      abel
    · rw [hR.splitting_prim_of_not hZ, hR.splitting_prim_of_not hZ, star_zero, neg_zero]

/-- **The commutator equation of the splitting.** -/
theorem hasEnergyCommutator_prim (hT : T ∈ 𝔄.region Z) (h0 : hR.splitting.diag Z T = 0) :
    HasEnergyCommutator d (hR.splitting.prim Z T) (-T) := by
  by_cases hZ : Sm Z
  · rw [hR.splitting_diag hZ, sub_sub, sub_eq_zero] at h0
    have h1 := (hR.hasEnergyCommutator_up hZ hT).add (hR.hasEnergyCommutator_down hZ hT).neg
    rw [← sub_eq_add_neg, ← hR.splitting_prim hZ, ← neg_add, ← h0] at h1
    exact h1
  · rw [hR.splitting_diag_of_not hZ] at h0
    rw [hR.splitting_prim_of_not hZ, h0, neg_zero]
    intro ψ φ _ x
    simp

/-- **On `Ω` the operators in the range of `𝒟_Z` are numbers.** -/
theorem exists_diag_state (hZ : Sm Z) (hT : T ∈ 𝔄.region Z) (hTs : IsSelfAdjoint T)
    (hD : hR.splitting.diag Z T = T) : ∃ c : ℝ, T Ω = (c : ℂ) • Ω := by
  obtain ⟨c, hc⟩ := hR.scalar Z hZ T hT
  have hPP := hR.proj_mul_self Z hZ
  have h1 : (1 - P Z) * T * P Z = 0 := by
    rw [← hD, hR.splitting_diag hZ]
    have h1 : (1 - P Z) * P Z = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
    have h2 : (1 - P Z) * (1 - P Z) = 1 - P Z := by rw [mul_sub, mul_one, h1, sub_zero]
    have h3 : (1 - P Z) * (T - (1 - P Z) * T * P Z - P Z * T * (1 - P Z)) * P Z =
        (1 - P Z) * T * P Z - (1 - P Z) * (1 - P Z) * T * (P Z * P Z) -
          (1 - P Z) * P Z * T * (1 - P Z) * P Z := by noncomm_ring
    rw [h3, h1, h2, hPP]
    simp
  have h2 : T * P Z = P Z * T * P Z := by
    have h3 : T * P Z = P Z * T * P Z + (1 - P Z) * T * P Z := by noncomm_ring
    rwa [h1, add_zero] at h3
  have h3 : T Ω = c • Ω := by
    have h4 := DFunLike.congr_fun h2 Ω
    change T (P Z Ω) = P Z (T (P Z Ω)) at h4
    rwa [hR.proj_state Z hZ, hc] at h4
  refine ⟨c.re, ?_⟩
  have h5 : starRingEnd ℂ c = c := by
    have h6 : inner ℂ (T Ω) Ω = inner ℂ Ω (T Ω) := by
      conv_lhs => rw [← hTs.star_eq, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    rw [h3, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hR.norm_state] at h6
    simpa using h6
  rw [h3, Complex.conj_eq_iff_re.1 h5]

end IsGappedReference

end LGT

end
