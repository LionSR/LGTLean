/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNet
import LGTLean.Reduction.FluxTailDynamics

/-!
# The bounded local operators on the links

On `ℓ²(E → F)`, the Hilbert space of the fluxes of the links `E` with values in a commutative group
`F`, the integers for `U(1)` and `ZMod N` for `ℤ_N`, a bounded operator is localized in the set of
links `Y` if it commutes with the bounded functions of the fluxes outside `Y` and with the
translations of the fluxes outside `Y`. These are all bounded operators on the links of `Y`: the
matrix elements `⟨x, A z⟩` vanish unless `x = z` outside `Y`, and depend only on the restrictions of
`x` and `z` to `Y`. Operators localized in disjoint sets commute, so these algebras form a net
(`LGT.FluxTail.linkNet`).

The definition as a commutant makes the region algebras subalgebras for free; the commutation of
disjoint regions is proved with the matrix elements.

## Main definitions

* `LGT.FluxTail.kernel` — the matrix elements of a bounded operator on `ℓ²(X)`.
* `LGT.FluxTail.linkRegion`, `LGT.FluxTail.linkNet` — **the net of the bounded operators on the
  links**.

## Main results

* `LGT.FluxTail.kernel_mul_of_unique` — the product of two matrices when a single intermediate
  configuration contributes.
* `LGT.FluxTail.commute_of_mem_linkRegion` — disjoint regions commute.
* `LGT.FluxTail.mulOp_mem_linkRegion`, `LGT.FluxTail.hopOp_addRight_add_adjoint_mem_linkRegion` —
  functions of the fluxes and plaquette terms are localized.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

/-! ### Matrix elements -/

section Kernel

variable {X : Type*} [DecidableEq X]

/-- The matrix element `⟨x, A z⟩` of a bounded operator on `ℓ²(X)`. -/
def kernel (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (x z : X) : ℂ :=
  A (lp.single 2 z 1) x

theorem apply_eq_of_kernel {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ψ : ℓ²(X, ℂ)} {x : X} {y₀ : X}
    (h : ∀ y ≠ y₀, kernel A x y * ψ y = 0) : A ψ x = kernel A x y₀ * ψ y₀ := by
  have h1 := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) ψ
  have h2 : HasSum (fun y ↦ A (lp.single 2 y (ψ y)) x) (A ψ x) := by
    have h3 := h1.mapL A
    exact h3.mapL (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
  have h4 : ∀ y, A (lp.single 2 y (ψ y)) x = kernel A x y * ψ y := fun y ↦ by
    have h5 : lp.single 2 y (ψ y) = ψ y • (lp.single 2 y (1 : ℂ) : ℓ²(X, ℂ)) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [h5, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  simp only [h4] at h2
  exact h2.unique (hasSum_single y₀ h)

/-- **The product of two matrices** when only the intermediate configuration `y₀` contributes. -/
theorem kernel_mul_of_unique {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {x z y₀ : X}
    (h : ∀ y ≠ y₀, kernel A x y * kernel B y z = 0) :
    kernel (A * B) x z = kernel A x y₀ * kernel B y₀ z :=
  apply_eq_of_kernel h

/-- A bounded operator is determined by its matrix elements. -/
theorem ext_kernel {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : ∀ x z, kernel A x z = kernel B x z) :
    A = B := by
  refine lp.ext_continuousLinearMap (by norm_num) fun z ↦ ?_
  refine ContinuousLinearMap.ext_ring ?_
  exact lp.ext <| funext fun x ↦ h x z

theorem mulOp_single {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C) (z : X) :
    mulOp G C hG (lp.single 2 z 1) = (G z : ℂ) • (lp.single 2 z (1 : ℂ) : ℓ²(X, ℂ)) := by
  refine lp.ext <| funext fun y ↦ ?_
  rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = z
  · rw [hy]
  · rw [lp.single_apply_ne _ _ _ hy, mul_zero, mul_zero]

/-- An operator that commutes with a bounded function `G` has no matrix elements between
configurations with different values of `G`. -/
theorem eq_of_kernel_ne_zero {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {G : X → ℝ} {C : ℝ}
    {hG : ∀ x, |G x| ≤ C} (h : Commute (mulOp G C hG) A) {x z : X} (hA : kernel A x z ≠ 0) :
    G x = G z := by
  have h2 := congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (lp.single 2 z 1) x) h.eq
  change (G x : ℂ) * kernel A x z = A (mulOp G C hG (lp.single 2 z 1)) x at h2
  rw [mulOp_single, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h2
  exact_mod_cast mul_right_cancel₀ hA h2

/-- An operator without matrix elements between configurations with different values of a bounded
function `G` commutes with `G`. -/
theorem commute_mulOp_of_kernel {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {G : X → ℝ} {C : ℝ}
    (hG : ∀ x, |G x| ≤ C) (h : ∀ x z, kernel A x z ≠ 0 → G x = G z) :
    Commute A (mulOp G C hG) := by
  refine ext_kernel fun x z ↦ ?_
  change A (mulOp G C hG (lp.single 2 z 1)) x = (G x : ℂ) * kernel A x z
  rw [mulOp_single, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : kernel A x z = 0
  · rw [h1, show A (lp.single 2 z 1) x = 0 from h1, mul_zero, mul_zero]
  · rw [h x z h1]
    rfl

end Kernel

/-! ### The net -/

variable {E F : Type*} [AddCommGroup F]

/-- The translation of the fluxes, `(T_v ψ)(l) = ψ(l + v)`, for fluxes in a commutative group `F`.
-/
def linkShift (v : E → F) : ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ) :=
  hopOp (fun _ ↦ 1) (C := 1) (fun _ ↦ by simp) (Equiv.addRight v)

theorem linkShift_apply (v : E → F) (ψ : ℓ²(E → F, ℂ)) (l : E → F) :
    linkShift v ψ l = ψ (l + v) :=
  one_mul _

/-- The bounded functions and the translations of the fluxes outside `Y`. -/
def linkOutside (Y : Finset E) : Set (ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ)) :=
  {A | ∃ (G : (E → F) → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C),
      (∀ x y, (∀ e ∉ Y, x e = y e) → G x = G y) ∧ A = mulOp G C hG} ∪
    {A | ∃ v : E → F, (∀ e ∈ Y, v e = 0) ∧ A = linkShift v}

/-- **The bounded operators localized in the set `Y` of links**: those that commute with the bounded
functions and the translations of the fluxes outside `Y`. -/
def linkRegion (Y : Finset E) : Subalgebra ℂ (ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ)) :=
  Subalgebra.centralizer ℂ (linkOutside Y)

theorem mem_linkRegion {Y : Finset E} {A : ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ)} :
    A ∈ linkRegion Y ↔
      (∀ (G : (E → F) → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C),
        (∀ x y, (∀ e ∉ Y, x e = y e) → G x = G y) → Commute (mulOp G C hG) A) ∧
      ∀ v : E → F, (∀ e ∈ Y, v e = 0) → Commute (linkShift v) A := by
  rw [linkRegion, Subalgebra.mem_centralizer_iff]
  constructor
  · exact fun h ↦ ⟨fun G C hG h1 ↦ h _ (Or.inl ⟨G, C, hG, h1, rfl⟩),
      fun v hv ↦ h _ (Or.inr ⟨v, hv, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ B (⟨G, C, hG, h3, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact h1 G C hG h3
    · exact h2 v hv

theorem linkRegion_mono : Monotone (linkRegion (E := E) (F := F)) := fun Y Z hYZ A hA ↦ by
  rw [mem_linkRegion] at hA ⊢
  exact ⟨fun G C hG h ↦ hA.1 G C hG fun x y hxy ↦ h x y fun e he ↦ hxy e fun h1 ↦ he (hYZ h1),
    fun v hv ↦ hA.2 v fun e he ↦ hv e (hYZ he)⟩

/-- The bounded functions of the fluxes of `Y` are localized in `Y`. -/
theorem mulOp_mem_linkRegion {Y : Finset E} {G : (E → F) → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C)
    (h : ∀ x y, (∀ e ∈ Y, x e = y e) → G x = G y) : mulOp G C hG ∈ linkRegion Y := by
  refine mem_linkRegion.2 ⟨fun G' C' hG' _ ↦ ?_, fun v hv ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change (G' l : ℂ) * ((G l : ℂ) * ψ l) = (G l : ℂ) * ((G' l : ℂ) * ψ l)
    ring
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change linkShift v (mulOp G C hG ψ) l = mulOp G C hG (linkShift v ψ) l
    rw [linkShift_apply, mulOp_apply, mulOp_apply, linkShift_apply,
      h (l + v) l fun e he ↦ by rw [Pi.add_apply, hv e he, add_zero]]

/-- A translation of the fluxes of `Y` with a constant coefficient is localized in `Y`. -/
theorem hopOp_addRight_mem_linkRegion {Y : Finset E} (c : ℂ) {C : ℝ} (hc : ‖c‖ ≤ C) {w : E → F}
    (hw : ∀ e ∉ Y, w e = 0) :
    hopOp (fun _ ↦ c) (fun _ ↦ hc) (Equiv.addRight w) ∈ linkRegion Y := by
  refine mem_linkRegion.2 ⟨fun G C' hG h ↦ ?_, fun v _ ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change (G l : ℂ) * (c * ψ (l + w)) = c * ((G (l + w) : ℂ) * ψ (l + w))
    rw [h (l + w) l fun e he ↦ by rw [Pi.add_apply, hw e he, add_zero]]
    ring
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change linkShift v (hopOp (fun _ ↦ c) (fun _ ↦ hc) (Equiv.addRight w) ψ) l =
      c * linkShift v ψ (l + w)
    rw [linkShift_apply, linkShift_apply, hopOp_apply, Equiv.coe_addRight, add_right_comm]

/-- The translation and its adjoint: a plaquette term. -/
theorem hopOp_addRight_add_adjoint_mem_linkRegion {Y : Finset E} (c : ℂ) {C : ℝ} (hc : ‖c‖ ≤ C)
    {w : E → F} (hw : ∀ e ∉ Y, w e = 0) :
    hopOp (fun _ ↦ c) (fun _ ↦ hc) (Equiv.addRight w) +
      ContinuousLinearMap.adjoint (hopOp (fun _ ↦ c) (fun _ ↦ hc) (Equiv.addRight w)) ∈
        linkRegion Y := by
  refine add_mem (hopOp_addRight_mem_linkRegion c hc hw) ?_
  rw [adjoint_hopOp]
  exact hopOp_addRight_mem_linkRegion (conj c) (by simpa using hc) (w := -w) fun e he ↦ by
    rw [Pi.neg_apply, hw e he, neg_zero]

variable [DecidableEq (E → F)]

/-- The matrix elements of a local operator vanish unless the fluxes outside the region agree. -/
theorem eq_of_kernel_ne_zero_of_mem {Y : Finset E} {A : ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ)}
    (hA : A ∈ linkRegion Y) {x z : E → F} (h : kernel A x z ≠ 0) {e : E} (he : e ∉ Y) :
    x e = z e := by
  classical
  have h1 := eq_of_kernel_ne_zero ((mem_linkRegion.1 hA).1 (fun x ↦ if x e = z e then 1 else 0) 1
    (fun x ↦ by split_ifs <;> simp) fun x y hxy ↦ by rw [hxy e he]) h
  by_contra h2
  simp [h2] at h1

/-- The matrix elements of a local operator do not change under translations outside the region. -/
theorem kernel_add_of_mem {Y : Finset E} {A : ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ)}
    (hA : A ∈ linkRegion Y) (x z : E → F) {v : E → F} (hv : ∀ e ∈ Y, v e = 0) :
    kernel A (x + v) (z + v) = kernel A x z := by
  have h1 : linkShift v (lp.single 2 (z + v) 1) = lp.single 2 z (1 : ℂ) := by
    refine lp.ext <| funext fun y ↦ ?_
    rw [linkShift_apply]
    by_cases hy : y = z
    · rw [hy, lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hy, lp.single_apply_ne _ _ _ fun h ↦ hy (add_right_cancel h)]
  have h2 := congrArg (fun T : ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ) ↦ T (lp.single 2 (z + v) 1) x)
    ((mem_linkRegion.1 hA).2 v hv).eq
  change linkShift v (A (lp.single 2 (z + v) 1)) x = A (linkShift v (lp.single 2 (z + v) 1)) x at h2
  rwa [h1, linkShift_apply] at h2

open Classical in
/-- The product of two operators localized in disjoint regions. -/
private theorem kernel_mul_aux {Y Z : Finset E} (hYZ : Disjoint Y Z)
    {A B : ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ)} (hA : A ∈ linkRegion Y) (hB : B ∈ linkRegion Z)
    (x z : E → F) :
    kernel (A * B) x z = if ∀ e, e ∉ Y → e ∉ Z → x e = z e then
      kernel A x (fun e ↦ if e ∈ Y then z e else x e) *
        kernel B x (fun e ↦ if e ∈ Z then z e else x e) else 0 := by
  set y₀ : E → F := fun e ↦ if e ∈ Y then z e else x e with hy₀
  have h1 : kernel (A * B) x z = kernel A x y₀ * kernel B y₀ z := by
    refine kernel_mul_of_unique fun y hy ↦ ?_
    by_contra h
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h
    refine hy (funext fun e ↦ ?_)
    by_cases he : e ∈ Y
    · rw [hy₀]
      simp only [ite_eq_left he]
      exact eq_of_kernel_ne_zero_of_mem hB h3 (Finset.disjoint_left.1 hYZ he)
    · rw [hy₀]
      simp only [ite_eq_right he]
      exact (eq_of_kernel_ne_zero_of_mem hA h2 he).symm
  rw [h1]
  split_ifs with h
  · congr 1
    set v : E → F := y₀ - x with hv
    have hv0 : ∀ e ∈ Z, v e = 0 := fun e he ↦ by
      have : e ∉ Y := Finset.disjoint_right.1 hYZ he
      simp [hv, hy₀, this]
    rw [← kernel_add_of_mem hB x _ hv0]
    congr 1
    · simp [hv]
    · funext e
      rw [Pi.add_apply, hv, Pi.sub_apply, hy₀]
      by_cases he : e ∈ Y
      · have : e ∉ Z := Finset.disjoint_left.1 hYZ he
        simp [he, this]
      · by_cases he' : e ∈ Z
        · simp [he, he']
        · simp [he, he', h e he he']
  · push Not at h
    obtain ⟨e, he, he', hne⟩ := h
    refine mul_eq_zero_of_right _ ?_
    by_contra h2
    refine hne ?_
    have h3 := eq_of_kernel_ne_zero_of_mem hB h2 he'
    simpa [hy₀, he] using h3

omit [DecidableEq (E → F)] in
/-- **Operators localized in disjoint sets of links commute.** -/
theorem commute_of_mem_linkRegion {Y Z : Finset E} (hYZ : Disjoint Y Z)
    {A B : ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ)} (hA : A ∈ linkRegion Y) (hB : B ∈ linkRegion Z) :
    Commute A B := by
  classical
  refine ext_kernel fun x z ↦ ?_
  rw [kernel_mul_aux hYZ hA hB, kernel_mul_aux hYZ.symm hB hA]
  have h : (∀ e, e ∉ Y → e ∉ Z → x e = z e) ↔ ∀ e, e ∉ Z → e ∉ Y → x e = z e :=
    forall_congr' fun e ↦ ⟨fun h h1 h2 ↦ h h2 h1, fun h h1 h2 ↦ h h2 h1⟩
  by_cases h1 : ∀ e, e ∉ Y → e ∉ Z → x e = z e
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1), mul_comm]
  · rw [ite_eq_right h1, ite_eq_right fun h2 ↦ h1 (h.2 h2)]

variable (E F) in
omit [DecidableEq (E → F)] in
/-- **The net of the bounded operators on the links**. -/
def linkNet : ManyBody.LocalNet ℂ E (ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ)) where
  region := linkRegion
  mono := linkRegion_mono
  commute_of_disjoint _ _ h _ hA _ hB := commute_of_mem_linkRegion h hA hB

end FluxTail

end LGT
