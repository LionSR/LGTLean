/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwoPatterns
import LGTLean.Reduction.VacuumExchange

/-!
# Local operators whose images under an exchange of the vacua are local

`LGT.PatternGap.IsExchange` asks that a unitary operator `C` that exchanges two vacua maps the
spaces of the local operators to themselves. For given spaces `𝒞_X` this holds for the spaces of
the `T ∈ 𝒞_X` with `C T C* ∈ 𝒞_X` and `C² T (C*)² = T` (`LGT.PatternGap.exchangeSpace`), whatever
`C` is. They contain the operators in `𝒞_X` that commute with `C`, and the functions of the
configuration that `C` maps to such functions.

* `LGT.PatternGap.isLocalSpace_exchangeSpace`: they are local if the `𝒞_X` are.
* `LGT.PatternGap.conj_labelCut`: the conjugation of a function of the energies, if `C` has matrix
  elements only between configurations whose energies determine each other.
* `LGT.PatternGap.vacCut_mul_mul_vacCut`: an even operator on a region is a constant on a
  configuration that is determined in the region by its energies.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {C T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {X : Finset 𝔼}

/-! ### The spaces -/

/-- **The operators in `𝒞_X` whose images under the conjugation with `C` are in `𝒞_X`**, and for
which the conjugation is an involution. -/
def exchangeSpace (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) where
  carrier := {T | T ∈ 𝒞 X ∧ conj C T ∈ 𝒞 X ∧ conj C (conj C T) = T}
  zero_mem' := by
    have h0 : conj C (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) = 0 := by simp [conj]
    refine ⟨zero_mem _, ?_, ?_⟩
    · rw [h0]; exact zero_mem _
    · rw [h0, h0]
  add_mem' := fun hT hT' ↦ ⟨add_mem hT.1 hT'.1, by rw [conj_add]; exact add_mem hT.2.1 hT'.2.1, by
    rw [conj_add, conj_add, hT.2.2, hT'.2.2]⟩
  smul_mem' := fun z _ hT ↦ ⟨Submodule.smul_mem _ z hT.1, by
    rw [conj_smul]; exact Submodule.smul_mem _ z hT.2.1, by
    rw [conj_smul, conj_smul, hT.2.2]⟩

omit [DecidableEq 𝔼] in
theorem mem_exchangeSpace :
    T ∈ exchangeSpace 𝒞 C X ↔ T ∈ 𝒞 X ∧ conj C T ∈ 𝒞 X ∧ conj C (conj C T) = T := Iff.rfl

omit [DecidableEq 𝔼] in
theorem exchangeSpace_le (X : Finset 𝔼) : exchangeSpace 𝒞 C X ≤ 𝒞 X := fun _ hT ↦ hT.1

omit [DecidableEq 𝔼] in
theorem conj_mem_exchangeSpace (hT : T ∈ exchangeSpace 𝒞 C X) :
    conj C T ∈ exchangeSpace 𝒞 C X :=
  ⟨hT.2.1, by rw [hT.2.2]; exact hT.1, by rw [hT.2.2]⟩

omit [DecidableEq 𝔼] in
/-- An operator that commutes with `C` is in the space. -/
theorem conj_eq_of_commute (hC : C * star C = 1) (hT : Commute C T) : conj C T = T := by
  rw [conj, hT.eq, mul_assoc, hC, mul_one]

omit [DecidableEq 𝔼] in
theorem mem_exchangeSpace_of_commute (hC : C * star C = 1) (hT : Commute C T) (h : T ∈ 𝒞 X) :
    T ∈ exchangeSpace 𝒞 C X := by
  have h1 := conj_eq_of_commute hC hT
  exact ⟨h, by rwa [h1], by rw [h1, h1]⟩

/-- **The spaces are local.** -/
theorem isLocalSpace_exchangeSpace (h𝒞 : IsLocalSpace h I 𝒞) (hC : star C * C = 1) :
    IsLocalSpace h I (exchangeSpace 𝒞 C) where
  isClosed X := by
    have h1 : Continuous fun T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ conj C T := by
      unfold conj
      fun_prop
    exact (h𝒞.isClosed X).inter (((h𝒞.isClosed X).preimage h1).inter
      (isClosed_eq (h1.comp h1) continuous_id))
  admissible X A hA := h𝒞.admissible X A hA.1
  star_mem X A hA := ⟨h𝒞.star_mem X A hA.1, by
    rw [conj_star]; exact h𝒞.star_mem X _ hA.2.1, by rw [conj_star, conj_star, hA.2.2]⟩
  mul_mem X Y hXY A hA A' hA' := ⟨h𝒞.mul_mem X Y hXY A hA.1 A' hA'.1, by
    rw [conj_mul hC]; exact h𝒞.mul_mem X Y hXY _ hA.2.1 _ hA'.2.1, by
    rw [conj_mul hC, conj_mul hC, hA.2.2, hA'.2.2]⟩
  commute X Y hXY A hA A' hA' := h𝒞.commute X Y hXY A hA.1 A' hA'.1

/-! ### Functions of the energies -/

omit [DecidableEq 𝔼] in
theorem labelCut_ketL2 [DecidableEq (𝔼 → κ)] {L : Type*} [DecidableEq L] {ℓ : (𝔼 → κ) → L} (k : L)
    (y : 𝔼 → κ) : labelCut ℓ k (ketL2 y) = if ℓ y = k then ketL2 y else 0 :=
  lp.ext (funext fun z ↦ by
    rw [labelCut_apply]
    by_cases hz : z = y
    · subst hz
      split_ifs <;> rfl
    · have h1 : ketL2 y z = 0 := by rw [ketL2_apply, ite_eq_right hz]
      split_ifs
      exacts [rfl, h1, h1.symm, rfl])

omit [DecidableEq 𝔼] in
/-- **The conjugation of the restriction to a label**: if `C` has matrix elements only between
configurations with the labels `l` and `φ l`, for an involution `φ`, then it maps the restriction to
`k` to that to `φ k`. -/
theorem conj_labelCut [Fintype 𝔼] {L : Type*} {ℓ : (𝔼 → κ) → L} {φ : L → L}
    (hC : C * star C = 1) (hφ : Function.Involutive φ)
    (hℓ : ∀ x y, C (ketL2 y) x ≠ 0 → ℓ x = φ (ℓ y)) (k : L) :
    conj C (labelCut ℓ k) = labelCut ℓ (φ k) := by
  classical
  have h1 : C * labelCut ℓ k = labelCut ℓ (φ k) * C := by
    refine ext_ketL2_apply fun x y ↦ ?_
    change C (labelCut ℓ k (ketL2 y)) x = labelCut ℓ (φ k) (C (ketL2 y)) x
    rw [labelCut_ketL2, labelCut_apply]
    by_cases h3 : C (ketL2 y) x = 0
    · rw [h3, ite_self]
      split_ifs
      · exact h3
      · rw [map_zero]; rfl
    · rw [hℓ x y h3]
      by_cases hy : ℓ y = k
      · rw [ite_eq_left hy, hy, ite_eq_left rfl]
      · rw [ite_eq_right hy, ite_eq_right fun h4 ↦ hy (hφ.injective h4), map_zero]; rfl
  rw [conj, h1, mul_assoc, hC, mul_one]

omit [DecidableEq 𝔼] in
/-- **The conjugation of a function of the label.** -/
theorem conj_apply_of_label {L : Type*} {ℓ : (𝔼 → κ) → L} {φ : L → L} (hC : star C * C = 1)
    (hφ : Function.Involutive φ) (hcut : ∀ k, conj C (labelCut ℓ k) = labelCut ℓ (φ k))
    {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {g : L → ℂ} (hD : ∀ ψ x, D ψ x = g (ℓ x) * ψ x)
    (ψ : ConfigL2 𝔼 κ) (x : 𝔼 → κ) : conj C D ψ x = g (φ (ℓ x)) * ψ x := by
  classical
  set k := ℓ x with hk
  have h1 : labelCut ℓ (φ k) * D = g (φ k) • labelCut ℓ (φ k) := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun y ↦ ?_)
    change labelCut _ _ (D ψ) y = g (φ k) * labelCut _ _ ψ y
    rw [labelCut_apply, labelCut_apply, hD]
    split_ifs with hy
    · rw [hy]
    · rw [mul_zero]
  have h2 : labelCut ℓ k * conj C D = g (φ k) • labelCut ℓ k := by
    have h3 : labelCut ℓ k = conj C (labelCut ℓ (φ k)) := by rw [hcut, hφ]
    rw [h3, ← conj_mul hC, h1, conj_smul]
  have h4 := congrArg (fun T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ T ψ x) h2
  change labelCut _ k (conj C D ψ) x = g (φ k) * labelCut _ k ψ x at h4
  rwa [labelCut_apply, ite_eq_left rfl, labelCut_apply, ite_eq_left rfl] at h4

/-- The products with the functions of the energies inside `X`. -/
theorem diagonal_mul_mem_exchangeSpace {φ : (B → ℝ) → B → ℝ} (hC : star C * C = 1)
    (hφ : Function.Involutive φ)
    (hcut : ∀ k, conj C (labelCut (energyLabel h I X) k) = labelCut (energyLabel h I X) (φ k))
    (hdiag : ∀ A ∈ 𝒞 X, ∀ (D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (g : (B → ℝ) → ℂ),
      (∀ ψ x, D ψ x = g (energyLabel h I X x) * ψ x) → D * A ∈ 𝒞 X)
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hA : A ∈ exchangeSpace 𝒞 C X)
    {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {g : (B → ℝ) → ℂ}
    (hD : ∀ ψ x, D ψ x = g (energyLabel h I X x) * ψ x) : D * A ∈ exchangeSpace 𝒞 C X := by
  have h1 := conj_apply_of_label hC hφ hcut hD
  have h2 := conj_apply_of_label hC hφ hcut (g := fun l ↦ g (φ l)) h1
  refine ⟨hdiag A hA.1 D g hD, ?_, ?_⟩
  · rw [conj_mul hC]
    exact hdiag _ hA.2.1 _ (fun l ↦ g (φ l)) h1
  · rw [conj_mul hC, conj_mul hC, hA.2.2]
    congr 1
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    rw [h2, hφ, hD]

/-! ### Operators between the vacua -/

section Region

variable [Fintype 𝔼] {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop} [DecidableRel r]
  {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {w w' : 𝔼 → κ}

/-- **An even operator on `X` is a constant on `w`**, if the energies inside `X` determine `w`
there. -/
theorem vacCut_mul_mul_vacCut (hA : A ∈ fermionRegion p r X) (hAs : IsSelfAdjoint A)
    (hw : ∀ x, energyLabel h I X x = energyLabel h I X w → ∀ e ∈ X, x e = w e) :
    vacCut h I w X * A * vacCut h I w X = ((A (ketL2 w) w).re : ℂ) • vacCut h I w X := by
  classical
  have hreal : ((A (ketL2 w) w).re : ℂ) = A (ketL2 w) w := by
    refine Complex.conj_eq_iff_re.1 ?_
    have h1 := star_ketL2_apply A w w
    rw [hAs.star_eq] at h1
    exact h1.symm
  rw [hreal]
  refine ext_ketL2_apply fun x y ↦ ?_
  change labelCut _ _ (A (labelCut _ _ (ketL2 y))) x = A (ketL2 w) w * labelCut _ _ (ketL2 y) x
  rw [labelCut_ketL2]
  by_cases hy : energyLabel h I X y = energyLabel h I X w
  swap
  · rw [ite_eq_right hy, map_zero, map_zero]
    simp
  rw [ite_eq_left hy, labelCut_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left hy, ketL2_apply, ite_eq_left rfl, mul_one]
    exact apply_self_congr hA (hw x hy)
  · rw [ketL2_apply, ite_eq_right hxy, mul_zero]
    split_ifs with hx
    swap
    · rfl
    refine apply_eq_zero_of_mem_fermionRegion hA ?_
    by_contra! hout
    exact hxy (funext fun e ↦ by
      by_cases he : e ∈ X
      exacts [(hw x hx e he).trans (hw y hy e he).symm, hout e he])

/-- **An even operator on `X` that does not change the energies `h'` outside `X` does not connect
`w` and `w'`**, if `w` has no energy `h'` and `w'` inside `X` and `w` outside have one, which is not
inside `X`. -/
theorem vacCut_mul_mul_vacCut_of_ne {B' : Type*} {h' : B' → (𝔼 → κ) → ℝ} {I' : B' → Finset 𝔼}
    (hA : A ∈ fermionRegion p r X) (hA' : IsAdmissible h' I' X A)
    (hw : ∀ x, energyLabel h I X x = energyLabel h I X w → ∀ e ∈ X, x e = w e)
    (hw' : ∀ x, energyLabel h I X x = energyLabel h I X w' → ∀ e ∈ X, x e = w' e)
    (h0 : ∀ b, h' b w = 0) (h1 : ∃ b, ¬I' b ⊆ X ∧ h' b (X.piecewise w' w) ≠ 0) :
    vacCut h I w X * A * vacCut h I w' X = 0 := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  change labelCut _ _ (A (labelCut _ _ (ketL2 y))) x = 0
  rw [labelCut_ketL2]
  by_cases hy : energyLabel h I X y = energyLabel h I X w'
  swap
  · rw [ite_eq_right hy, map_zero, map_zero]; rfl
  rw [ite_eq_left hy, labelCut_apply]
  split_ifs with hx
  swap
  · rfl
  by_cases hout : ∃ e ∉ X, x e ≠ y e
  · exact apply_eq_zero_of_mem_fermionRegion hA hout
  push Not at hout
  refine apply_eq_zero_congr hA (x' := w) (y' := X.piecewise w' w) (hw x hx)
    (fun e he ↦ by rw [hw' y hy e he, Finset.piecewise_eq_of_mem _ _ _ he]) hout
    (fun e he ↦ (Finset.piecewise_eq_of_notMem _ _ _ he).symm) ?_
  obtain ⟨b, hb, hb'⟩ := h1
  by_contra h2
  exact hb' ((hA' b hb _ _ h2).symm.trans (h0 b))

/-- **The configurations that an even operator on `X` reaches from `w`**: if the operator does not
change the energies `h'` outside `X`, and `w` has no energy `h'`, then the configuration that it
reaches, continued by `w` outside `X`, has the energies `h'` only inside `X`. -/
theorem piecewise_eq_zero_of_apply_ne_zero {B' : Type*} {h' : B' → (𝔼 → κ) → ℝ}
    {I' : B' → Finset 𝔼} (hA : A ∈ fermionRegion p r X) (hA' : IsAdmissible h' I' X A)
    (hAw : A * vacCut h I w X = A)
    (hw : ∀ x, energyLabel h I X x = energyLabel h I X w → ∀ e ∈ X, x e = w e)
    (h0 : ∀ b, h' b w = 0) {ψ : ConfigL2 𝔼 κ} {x : 𝔼 → κ} (hx : A ψ x ≠ 0) {b : B'}
    (hb : ¬I' b ⊆ X) : h' b (X.piecewise x w) = 0 := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, A (ketL2 y) x ≠ 0 := by
    by_contra! hall
    refine hx ?_
    have h1 : labelCut (id : (𝔼 → κ) → 𝔼 → κ) x * A = 0 := ext_ketL2_apply fun z y ↦ by
      change labelCut id x (A (ketL2 y)) z = 0
      rw [labelCut_apply]
      split_ifs with hz
      · rw [show z = x from hz]; exact hall y
      · rfl
    have h2 := congrArg (fun T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ T ψ x) h1
    change labelCut id x (A ψ) x = 0 at h2
    rwa [labelCut_apply, ite_eq_left (id_eq x)] at h2
  have hyw : energyLabel h I X y = energyLabel h I X w := by
    by_contra h1
    refine hy ?_
    rw [← hAw]
    change A (labelCut _ _ (ketL2 y)) x = 0
    rw [labelCut_ketL2, ite_eq_right h1, map_zero]; rfl
  have hout : ∀ e ∉ X, x e = y e := fun e he ↦ by
    by_contra h1
    exact hy (apply_eq_zero_of_mem_fermionRegion hA ⟨e, he, h1⟩)
  have h3 : A (ketL2 w) (X.piecewise x w) ≠ 0 := fun h1 ↦
    hy (apply_eq_zero_congr hA (fun e he ↦ (Finset.piecewise_eq_of_mem _ _ _ he).symm)
      (hw y hyw) hout (fun e he ↦ Finset.piecewise_eq_of_notMem _ _ _ he) h1)
  exact (hA' b hb _ _ h3).trans (h0 b)

end Region

end PatternGap

end LGT

end
