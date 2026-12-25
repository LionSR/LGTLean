/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitAverage

/-!
# A penalty on the kernels of commuting projections

Let `P_v` be finitely many commuting orthogonal projections on a complex vector space with an
orthonormal basis, and let the symmetric operator `X` commute with them.

* If `m ‖y‖² ≤ ⟨y, X y⟩` on the kernel of every single `P_v`, then the same holds on the kernel of
  the projection onto the vectors that are fixed by all `P_v`
  (`ManyBody.exists_projection_of_commuting`).
* For one projection the bound may be proved for the eigenvectors of a symmetric operator that
  commutes with `X` and `P` (`ManyBody.mul_le_of_eigenvectors`).
* If `X` agrees with `H` on the range `L` of a projection that commutes with `X`, and
  `m ‖y‖² ≤ ⟨y, X y⟩` on the kernel, then a lower bound `m` for the second min–max value of `H` on
  `L` is one for the second min–max value of `X` on all vectors
  (`ManyBody.le_of_mem_minMaxBoundsOn_one`), and the first min–max values agree if the forms are
  bounded by the first one (`ManyBody.minMaxValueOn_zero_eq_of_projection`).

The file mentions no gauge theory; it belongs in QICLean once `ManyBody.basisInner` is there.
-/

open Module

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {X T P H : Module.End ℂ M}

/-- **A bound on the kernel of a projection may be tested on eigenvectors** of a symmetric operator
`T` that commutes with `X` and with the projection. -/
theorem mul_le_of_eigenvectors (hT : IsAdjoint b T T)
    (hfin : ∀ f, ∃ W : Submodule ℂ M, FiniteDimensional ℂ W ∧ f ∈ W ∧ ∀ g ∈ W, T g ∈ W)
    (hX : Commute T X) (hP2 : P * P = P) (hTP : Commute T P) {m : ℝ}
    (h : ∀ (q : ℝ) z, T z = (q : ℂ) • z → P z = 0 →
      m * (basisInner b z z).re ≤ (basisInner b z (X z)).re) {y : M} (hy : P y = 0) :
    m * (basisInner b y y).re ≤ (basisInner b y (X y)).re := by
  obtain ⟨s, z, hz, hTz⟩ := exists_sum_eigenvectors hT hfin y
  set w : ℝ → M := fun q ↦ z q - P (z q) with hw
  have hyw : y = ∑ q ∈ s, w q := by
    rw [hw]
    dsimp only
    rw [Finset.sum_sub_distrib, ← map_sum, ← hz, hy, sub_zero]
  have hTw : ∀ q, T (w q) = (q : ℂ) • w q := fun q ↦ by
    rw [hw]
    dsimp only
    rw [map_sub, ← mul_apply_eq_comp T P, hTP.eq, mul_apply_eq_comp, hTz, map_smul, smul_sub]
  have hPw : ∀ q, P (w q) = 0 := fun q ↦ by
    rw [hw]
    dsimp only
    rw [map_sub, ← mul_apply_eq_comp, hP2, sub_self]
  have horth : ∀ {Y : Module.End ℂ M}, Commute T Y → ∀ q q', q ≠ q' →
      basisInner b (w q) (Y (w q')) = 0 := fun {Y} hY q q' hq ↦ by
    have h1 := hT (w q) (Y (w q'))
    rw [← mul_apply_eq_comp T Y, hY.eq, mul_apply_eq_comp, hTw, hTw] at h1
    simp only [map_smulₛₗ, LinearMap.smul_apply, Complex.conj_ofReal, smul_eq_mul,
      RingHom.id_apply] at h1
    rw [← sub_eq_zero, ← sub_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (by exact_mod_cast hq))
  have hsum : ∀ {Y : Module.End ℂ M}, Commute T Y →
      basisInner b y (Y y) = ∑ q ∈ s, basisInner b (w q) (Y (w q)) := fun {Y} hY ↦ by
    rw [hyw, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [map_sum, map_sum]
    exact Finset.sum_eq_single q (fun q' _ hne ↦ horth hY q q' hne.symm) fun h ↦ absurd hq h
  have h1 := hsum (Commute.one_right T)
  simp only [one_apply_eq_self] at h1
  rw [h1, hsum hX, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ ↦ h q _ (hTw q) (hPw q)

/-- **The projection onto the vectors that are fixed by finitely many commuting projections**, and
the bound on its kernel. -/
theorem exists_projection_of_commuting {ι : Type*} {P : ι → Module.End ℂ M}
    (hP : ∀ i, IsAdjoint b (P i) (P i)) (hP2 : ∀ i, P i * P i = P i)
    (hPP : ∀ i j, Commute (P i) (P j)) (hX : ∀ i, Commute (P i) X) {m : ℝ}
    (h : ∀ i y, P i y = 0 → m * (basisInner b y y).re ≤ (basisInner b y (X y)).re)
    (s : Finset ι) :
    ∃ R : Module.End ℂ M, IsAdjoint b R R ∧ R * R = R ∧
      (∀ Y, (∀ i ∈ s, Commute (P i) Y) → Commute R Y) ∧
      (∀ y, R y = y ↔ ∀ i ∈ s, P i y = y) ∧
      (∀ φ : M →ₗ[ℂ] ℂ, (∀ i ∈ s, ∀ y, φ (P i y) = φ y) → ∀ y, φ (R y) = φ y) ∧
      ∀ y, R y = 0 → m * (basisInner b y y).re ≤ (basisInner b y (X y)).re := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, .one, one_mul 1, fun Y _ ↦ .one_left Y, fun y ↦ by simp, fun _ _ _ ↦ rfl,
      fun y hy ↦ ?_⟩
    rw [one_apply_eq_self] at hy
    simp [hy]
  | insert i s hi ih =>
    obtain ⟨R, hR, hR2, hRc, hRf, hRφ, hRb⟩ := ih
    have hc : Commute R (P i) := hRc _ fun j _ ↦ hPP j i
    refine ⟨P i * R, ?_, ?_, fun Y hY ↦ ?_, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩,
      fun φ hφ y ↦ ?_, fun y hy ↦ ?_⟩
    · have h1 := (hP i).mul hR
      rwa [hc.eq] at h1
    · rw [mul_assoc, ← mul_assoc R, hc.eq, mul_assoc, hR2, ← mul_assoc, hP2]
    · exact (hY i (Finset.mem_insert_self _ _)).mul_left
        (hRc Y fun j hj ↦ hY j (Finset.mem_insert_of_mem hj))
    · have h1 : P i y = y := by
        rw [← hy, ← mul_apply_eq_comp, ← mul_assoc, hP2]
      have h2 : R y = y := by
        rw [← hy, ← mul_apply_eq_comp, ← mul_assoc, hc.eq, mul_assoc, hR2]
      exact fun j hj ↦ (Finset.mem_insert.1 hj).elim (fun h ↦ h ▸ h1) fun h ↦ (hRf y).1 h2 j h
    · rw [mul_apply_eq_comp, (hRf y).2 fun j hj ↦ hy j (Finset.mem_insert_of_mem hj),
        hy i (Finset.mem_insert_self _ _)]
    · rw [mul_apply_eq_comp, hφ i (Finset.mem_insert_self _ _),
        hRφ φ fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)]
    · -- split `y` with `P i`
      have h1 : P i (P i y) = P i y := by rw [← mul_apply_eq_comp, hP2]
      have h2 : P i (y - P i y) = 0 := by rw [map_sub, h1, sub_self]
      have h3 := re_basisInner_add_of_projection (hP i) (hX i) h1 h2
      have h4 := re_basisInner_add_of_projection (H := 1) (hP i) (Commute.one_right _) h1 h2
      simp only [one_apply_eq_self, add_sub_cancel] at h3 h4
      rw [h3, h4, mul_add]
      refine add_le_add (hRb _ ?_) (h i _ h2)
      rw [← mul_apply_eq_comp, hc.eq, hy]

/-- **A bound on the kernel of a functional.** Let `X` commute with the projection `P` and satisfy
`X ≥ m` on the kernel of `P`, and on the vectors of the range on which the functional `φ` vanishes.
If `φ (P y) = φ y`, then `X ≥ m` on the kernel of `φ`. -/
theorem mul_le_of_projection_of_functional (hP : IsAdjoint b P P) (hP2 : P * P = P)
    (hPX : Commute P X) {m : ℝ} {φ : M →ₗ[ℂ] ℂ} (hφ : ∀ y, φ (P y) = φ y)
    (hrange : ∀ y, P y = y → φ y = 0 →
      m * (basisInner b y y).re ≤ (basisInner b y (X y)).re)
    (hker : ∀ y, P y = 0 → m * (basisInner b y y).re ≤ (basisInner b y (X y)).re) {y : M}
    (hy : φ y = 0) : m * (basisInner b y y).re ≤ (basisInner b y (X y)).re := by
  have h1 : P (P y) = P y := by rw [← mul_apply_eq_comp, hP2]
  have h2 : P (y - P y) = 0 := by rw [map_sub, h1, sub_self]
  have h3 := re_basisInner_add_of_projection hP hPX h1 h2
  have h4 := re_basisInner_add_of_projection (H := 1) hP (Commute.one_right _) h1 h2
  simp only [one_apply_eq_self, add_sub_cancel] at h3 h4
  rw [h3, h4, mul_add]
  exact add_le_add (hrange _ h1 ((hφ y).trans hy)) (hker _ h2)

/-! ### Min–max values -/

variable {L : Submodule ℂ M}

/-- **The second min–max value with a penalty.** Let `X` commute with the projection `P` onto `L`,
agree with `H` on `L` and satisfy `X ≥ m` on the kernel of `P`. If the second min–max value of `H`
on `L` is at least `m`, so is the second min–max value of `X` on all vectors. -/
theorem le_of_mem_minMaxBoundsOn_one (hP : IsAdjoint b P P) (hP2 : P * P = P)
    (hL : ∀ y, P y = y ↔ y ∈ L) (hPX : Commute P X) (hXH : ∀ y ∈ L, X y = H y) {m : ℝ}
    (hker : ∀ y, P y = 0 → m * (basisInner b y y).re ≤ (basisInner b y (X y)).re)
    (hgap : ∀ e ∈ minMaxBoundsOn b H L 1, m ≤ e) {e : ℝ} (he : e ∈ minMaxBoundsOn b X ⊤ 1) :
    m ≤ e := by
  obtain ⟨W, -, hW, hWe⟩ := he
  by_contra! hlt
  have hPm : ∀ y, P y ∈ L := fun y ↦ (hL _).1 (by rw [← mul_apply_eq_comp, hP2])
  have hinj : ∀ y ∈ W, P y = 0 → y = 0 := fun y hy hy0 ↦ by
    by_contra hne
    have h1 := (hker y hy0).trans (hWe y hy)
    exact absurd (le_of_mul_le_mul_right h1 (re_basisInner_self_pos hne)) (not_le.2 hlt)
  refine absurd (hgap e ⟨W.map P, ?_, ?_, ?_⟩) (not_le.2 hlt)
  · rintro _ ⟨y, -, rfl⟩
    exact hPm y
  · have h1 : Function.Injective (P.domRestrict W) := (injective_iff_map_eq_zero _).2 fun y hy ↦
      Subtype.ext (hinj y y.property hy)
    rw [← hW, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj h1
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : P (P y) = P y := by rw [← mul_apply_eq_comp, hP2]
    have h2 : P (y - P y) = 0 := by rw [map_sub, h1, sub_self]
    have h3 := re_basisInner_add_of_projection hP hPX h1 h2
    have h4 := re_basisInner_add_of_projection (H := 1) hP (Commute.one_right _) h1 h2
    simp only [one_apply_eq_self, add_sub_cancel] at h3 h4
    have h5 := hWe y hy
    have h6 := hker _ h2
    have h7 := mul_le_mul_of_nonneg_right hlt.le
      (re_basisInner_self_nonneg (b := b) (y - P y))
    rw [h3, h4, mul_add] at h5
    rw [← hXH _ (hPm y)]
    linarith

/-- **The lowest min–max value with a penalty.** If `X` agrees with `H` on `L` and the form of `X`
is at least the lowest min–max value of `H` on `L`, the lowest min–max values agree. -/
theorem minMaxValueOn_zero_eq_of_projection (hXH : ∀ y ∈ L, X y = H y)
    (hne : (minMaxBoundsOn b H L 0).Nonempty)
    (h : ∀ y, minMaxValueOn b H L 0 * (basisInner b y y).re ≤ (basisInner b y (X y)).re) :
    minMaxValueOn b X ⊤ 0 = minMaxValueOn b H L 0 := by
  have hsub : minMaxBoundsOn b H L 0 ⊆ minMaxBoundsOn b X ⊤ 0 := by
    rintro e ⟨W, hWL, hW, hWe⟩
    exact ⟨W, le_top, hW, fun y hy ↦ by rw [hXH y (hWL hy)]; exact hWe y hy⟩
  have hlow : ∀ e ∈ minMaxBoundsOn b X ⊤ 0, minMaxValueOn b H L 0 ≤ e := fun e he ↦
    le_of_mem_minMaxBoundsOn (fun y _ ↦ h y) he
  exact le_antisymm (csInf_le_csInf ⟨_, hlow⟩ hne hsub) (le_csInf (hne.mono hsub) hlow)

end ManyBody
