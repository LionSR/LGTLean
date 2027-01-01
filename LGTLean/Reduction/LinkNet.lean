/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNet
import LGTLean.Reduction.FluxTailDynamics

/-!
# The bounded local operators on the links

Let `X` be a group of fluxes on the links `E` with values in a commutative group `F`, the integers
for `U(1)` and `ZMod N` for `ℤ_N` (`LGT.FluxTail.FluxConfig`). On a finite lattice `X = (E → F)`; on
an infinite one `X = (E →₀ F)`, the finitely many fluxes that differ from zero, which gives a
Hilbert space `ℓ²(X)` of countable dimension on which the electric energy is defined. On `ℓ²(X)` a
bounded operator is localized in the finite set of links `Y` if it commutes with the bounded
functions of the fluxes outside `Y` and with the translations of the fluxes outside `Y`. These are
all bounded operators on the links of `Y`: the matrix elements `⟨x, A z⟩` vanish unless `x = z`
outside `Y`, and depend only on the restrictions of `x` and `z` to `Y`. Operators localized in
disjoint sets commute, so these algebras form a net (`LGT.FluxTail.fluxNet`), for `X = (E → F)` the
net `LGT.FluxTail.linkNet`.

The definition as a commutant makes the region algebras subalgebras for free; the commutation of
disjoint regions is proved with the matrix elements.

## Main definitions

* `LGT.FluxTail.kernel` — the matrix elements of a bounded operator on `ℓ²(X)`.
* `LGT.FluxTail.FluxConfig` — a group of fluxes on the links: all functions
  (`LGT.FluxTail.FluxConfig.pi`), or the finitely supported ones
  (`LGT.FluxTail.FluxConfig.finsupp`).
* `LGT.FluxTail.linkRegion`, `LGT.FluxTail.fluxNet` — **the net of the bounded operators on the
  links**.
* `LGT.FluxTail.linkNet` — the net for all functions `E → F`.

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

section Compression

variable {X : Type*}

/-- A cut keeps the basis vectors of the configurations of the set. -/
theorem cut_single_of_mem [DecidableEq X] {C : Set X} {z : X} (hz : z ∈ C) :
    cut C (lp.single 2 z (1 : ℂ)) = lp.single 2 z 1 := by
  refine lp.ext <| funext fun x ↦ ?_
  by_cases hx : x ∈ C
  · rw [cut_apply_of_mem hx]
  · rw [cut_apply_of_notMem hx, lp.single_apply_ne _ _ _ fun h ↦ hx (by rwa [h])]

/-- The matrix elements of a compression between configurations of the set. -/
theorem kernel_conj_cut [DecidableEq X] {C : Set X} (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {x z : X}
    (hx : x ∈ C) (hz : z ∈ C) : kernel (cut C * A * cut C) x z = kernel A x z := by
  change cut C (A (cut C (lp.single 2 z 1))) x = _
  rw [cut_apply_of_mem hx, cut_single_of_mem hz]
  rfl

end Compression

/-! ### The fluxes of the links -/

/-- **The fluxes on the links**: a group `X` of functions `E → F` that contains with every function
its restrictions to the finite sets of links, extended by zero. -/
structure FluxConfig (X E F : Type*) [AddCommGroup X] [AddCommGroup F] where
  /-- the fluxes of a configuration -/
  flux : X →+ (E → F)
  /-- a configuration is determined by its fluxes -/
  injective : Function.Injective flux
  /-- the restriction to a finite set of links -/
  exists_restrict : ∀ (Y : Finset E) (x : X),
    ∃ y, (∀ e ∈ Y, flux y e = flux x e) ∧ ∀ e ∉ Y, flux y e = 0

/-- All functions on the links, for a finite lattice. -/
@[simps]
def FluxConfig.pi (E F : Type*) [AddCommGroup F] : FluxConfig (E → F) E F where
  flux := AddMonoidHom.id _
  injective := Function.injective_id
  exists_restrict Y x := by
    classical
    exact ⟨fun e ↦ if e ∈ Y then x e else 0, fun e he ↦ by simp [he], fun e he ↦ by simp [he]⟩

/-- The functions with finitely many nonzero values, for an infinite lattice. -/
@[simps]
def FluxConfig.finsupp (E F : Type*) [AddCommGroup F] : FluxConfig (E →₀ F) E F where
  flux := Finsupp.coeFnAddHom
  injective := DFunLike.coe_injective
  exists_restrict Y x := by
    classical
    exact ⟨x.filter (· ∈ Y), fun e he ↦ ite_eq_left he, fun e he ↦ ite_eq_right he⟩

/-! ### The net -/

variable {X E F : Type*} [AddCommGroup X] [AddCommGroup F] (c : FluxConfig X E F)

/-- The translation of the fluxes, `(T_v ψ)(l) = ψ(l + v)`. -/
def linkShift (v : X) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  hopOp (fun _ ↦ 1) (C := 1) (fun _ ↦ by simp) (Equiv.addRight v)

theorem linkShift_apply (v : X) (ψ : ℓ²(X, ℂ)) (l : X) : linkShift v ψ l = ψ (l + v) :=
  one_mul _

/-- The bounded functions and the translations of the fluxes outside `Y`. -/
def linkOutside (Y : Finset E) : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :=
  {A | ∃ (G : X → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C),
      (∀ x y, (∀ e ∉ Y, c.flux x e = c.flux y e) → G x = G y) ∧ A = mulOp G C hG} ∪
    {A | ∃ v : X, (∀ e ∈ Y, c.flux v e = 0) ∧ A = linkShift v}

/-- **The bounded operators localized in the set `Y` of links**: those that commute with the bounded
functions and the translations of the fluxes outside `Y`. -/
def linkRegion (Y : Finset E) : Subalgebra ℂ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :=
  Subalgebra.centralizer ℂ (linkOutside c Y)

variable {c}

theorem mem_linkRegion {Y : Finset E} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} :
    A ∈ linkRegion c Y ↔
      (∀ (G : X → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C),
        (∀ x y, (∀ e ∉ Y, c.flux x e = c.flux y e) → G x = G y) → Commute (mulOp G C hG) A) ∧
      ∀ v : X, (∀ e ∈ Y, c.flux v e = 0) → Commute (linkShift v) A := by
  rw [linkRegion, Subalgebra.mem_centralizer_iff]
  constructor
  · exact fun h ↦ ⟨fun G C hG h1 ↦ h _ (Or.inl ⟨G, C, hG, h1, rfl⟩),
      fun v hv ↦ h _ (Or.inr ⟨v, hv, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ B (⟨G, C, hG, h3, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact h1 G C hG h3
    · exact h2 v hv

theorem linkRegion_mono : Monotone (linkRegion c) := fun Y Z hYZ A hA ↦ by
  rw [mem_linkRegion] at hA ⊢
  exact ⟨fun G C hG h ↦ hA.1 G C hG fun x y hxy ↦ h x y fun e he ↦ hxy e fun h1 ↦ he (hYZ h1),
    fun v hv ↦ hA.2 v fun e he ↦ hv e (hYZ he)⟩

/-- The bounded functions of the fluxes of `Y` are localized in `Y`. -/
theorem mulOp_mem_linkRegion {Y : Finset E} {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C)
    (h : ∀ x y, (∀ e ∈ Y, c.flux x e = c.flux y e) → G x = G y) :
    mulOp G C hG ∈ linkRegion c Y := by
  refine mem_linkRegion.2 ⟨fun G' C' hG' _ ↦ ?_, fun v hv ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change (G' l : ℂ) * ((G l : ℂ) * ψ l) = (G l : ℂ) * ((G' l : ℂ) * ψ l)
    ring
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change linkShift v (mulOp G C hG ψ) l = mulOp G C hG (linkShift v ψ) l
    rw [linkShift_apply, mulOp_apply, mulOp_apply, linkShift_apply,
      h (l + v) l fun e he ↦ by rw [map_add, Pi.add_apply, hv e he, add_zero]]

/-- A translation of the fluxes of `Y` with a constant coefficient is localized in `Y`. -/
theorem hopOp_addRight_mem_linkRegion {Y : Finset E} (a : ℂ) {C : ℝ} (ha : ‖a‖ ≤ C) {w : X}
    (hw : ∀ e ∉ Y, c.flux w e = 0) :
    hopOp (fun _ ↦ a) (fun _ ↦ ha) (Equiv.addRight w) ∈ linkRegion c Y := by
  refine mem_linkRegion.2 ⟨fun G C' hG h ↦ ?_, fun v _ ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change (G l : ℂ) * (a * ψ (l + w)) = a * ((G (l + w) : ℂ) * ψ (l + w))
    rw [h (l + w) l fun e he ↦ by rw [map_add, Pi.add_apply, hw e he, add_zero]]
    ring
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change linkShift v (hopOp (fun _ ↦ a) (fun _ ↦ ha) (Equiv.addRight w) ψ) l =
      a * linkShift v ψ (l + w)
    rw [linkShift_apply, linkShift_apply, hopOp_apply, Equiv.coe_addRight, add_right_comm]

/-- The translation and its adjoint: a plaquette term. -/
theorem hopOp_addRight_add_adjoint_mem_linkRegion {Y : Finset E} (a : ℂ) {C : ℝ} (ha : ‖a‖ ≤ C)
    {w : X} (hw : ∀ e ∉ Y, c.flux w e = 0) :
    hopOp (fun _ ↦ a) (fun _ ↦ ha) (Equiv.addRight w) +
      ContinuousLinearMap.adjoint (hopOp (fun _ ↦ a) (fun _ ↦ ha) (Equiv.addRight w)) ∈
        linkRegion c Y := by
  refine add_mem (hopOp_addRight_mem_linkRegion a ha hw) ?_
  rw [adjoint_hopOp]
  exact hopOp_addRight_mem_linkRegion (conj a) (by simpa using ha) (w := -w) fun e he ↦ by
    rw [map_neg, Pi.neg_apply, hw e he, neg_zero]

variable [DecidableEq X]

/-- The matrix elements of a local operator vanish unless the fluxes outside the region agree. -/
theorem eq_of_kernel_ne_zero_of_mem {Y : Finset E} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hA : A ∈ linkRegion c Y) {x z : X} (h : kernel A x z ≠ 0) {e : E} (he : e ∉ Y) :
    c.flux x e = c.flux z e := by
  classical
  have h1 := eq_of_kernel_ne_zero ((mem_linkRegion.1 hA).1
    (fun x ↦ if c.flux x e = c.flux z e then 1 else 0) 1
    (fun x ↦ by split_ifs <;> simp) fun x y hxy ↦ by rw [hxy e he]) h
  by_contra h2
  simp [h2] at h1

/-- The matrix elements of a local operator do not change under translations outside the region. -/
theorem kernel_add_of_mem {Y : Finset E} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hA : A ∈ linkRegion c Y) (x z : X) {v : X} (hv : ∀ e ∈ Y, c.flux v e = 0) :
    kernel A (x + v) (z + v) = kernel A x z := by
  have h1 : linkShift v (lp.single 2 (z + v) 1) = lp.single 2 z (1 : ℂ) := by
    refine lp.ext <| funext fun y ↦ ?_
    rw [linkShift_apply]
    by_cases hy : y = z
    · rw [hy, lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hy, lp.single_apply_ne _ _ _ fun h ↦ hy (add_right_cancel h)]
  have h2 := congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (lp.single 2 (z + v) 1) x)
    ((mem_linkRegion.1 hA).2 v hv).eq
  change linkShift v (A (lp.single 2 (z + v) 1)) x = A (linkShift v (lp.single 2 (z + v) 1)) x at h2
  rwa [h1, linkShift_apply] at h2

/-- The product of two operators localized in disjoint regions: the matrix element vanishes unless
the configurations agree outside both regions, and then it is a product of matrix elements. -/
private theorem kernel_mul_aux {Y Z : Finset E} (hYZ : Disjoint Y Z)
    {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : A ∈ linkRegion c Y) (hB : B ∈ linkRegion c Z) (x z : X)
    {y w : X} (hy : ∀ e ∈ Y, c.flux y e = c.flux (z - x) e) (hy' : ∀ e ∉ Y, c.flux y e = 0)
    (hw : ∀ e ∈ Z, c.flux w e = c.flux (z - x) e) (hw' : ∀ e ∉ Z, c.flux w e = 0) :
    ((∀ e, e ∉ Y → e ∉ Z → c.flux x e = c.flux z e) →
      kernel (A * B) x z = kernel A x (x + y) * kernel B x (x + w)) ∧
    (¬(∀ e, e ∉ Y → e ∉ Z → c.flux x e = c.flux z e) → kernel (A * B) x z = 0) := by
  have h1 : kernel (A * B) x z = kernel A x (x + y) * kernel B (x + y) z := by
    refine kernel_mul_of_unique fun u hu ↦ ?_
    by_contra h
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h
    refine hu (c.injective (funext fun e ↦ ?_))
    rw [map_add, Pi.add_apply]
    by_cases he : e ∈ Y
    · rw [hy e he, map_sub, Pi.sub_apply, add_sub_cancel]
      exact eq_of_kernel_ne_zero_of_mem hB h3 (Finset.disjoint_left.1 hYZ he)
    · rw [hy' e he, add_zero]
      exact (eq_of_kernel_ne_zero_of_mem hA h2 he).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv0 : ∀ e ∈ Z, c.flux y e = 0 := fun e he ↦ hy' e (Finset.disjoint_right.1 hYZ he)
    have h2 : z = x + w + y := c.injective <| funext fun e ↦ by
      rw [map_add, map_add, Pi.add_apply, Pi.add_apply]
      by_cases he : e ∈ Y
      · rw [hy e he, hw' e (Finset.disjoint_left.1 hYZ he), map_sub, Pi.sub_apply]
        abel
      · by_cases he' : e ∈ Z
        · rw [hy' e he, hw e he', map_sub, Pi.sub_apply]
          abel
        · rw [hy' e he, hw' e he', add_zero, add_zero, h e he he']
    rw [h1, ← kernel_add_of_mem hB x (x + w) hv0, ← h2]
  · push Not at h
    obtain ⟨e, he, he', hne⟩ := h
    rw [h1]
    refine mul_eq_zero_of_right _ ?_
    by_contra h2
    refine hne ?_
    have h3 := eq_of_kernel_ne_zero_of_mem hB h2 he'
    rwa [map_add, Pi.add_apply, hy' e he, add_zero] at h3

omit [DecidableEq X] in
/-- **Operators localized in disjoint sets of links commute.** -/
theorem commute_of_mem_linkRegion {Y Z : Finset E} (hYZ : Disjoint Y Z)
    {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : A ∈ linkRegion c Y) (hB : B ∈ linkRegion c Z) :
    Commute A B := by
  classical
  refine ext_kernel fun x z ↦ ?_
  obtain ⟨y, hy, hy'⟩ := c.exists_restrict Y (z - x)
  obtain ⟨w, hw, hw'⟩ := c.exists_restrict Z (z - x)
  have h1 := kernel_mul_aux hYZ hA hB x z hy hy' hw hw'
  have h2 := kernel_mul_aux hYZ.symm hB hA x z hw hw' hy hy'
  by_cases h : ∀ e, e ∉ Y → e ∉ Z → c.flux x e = c.flux z e
  · rw [h1.1 h, h2.1 fun e h3 h4 ↦ h e h4 h3, mul_comm]
  · rw [h1.2 h, h2.2 fun h3 ↦ h fun e h4 h5 ↦ h3 e h5 h4]

variable (c) in
omit [DecidableEq X] in
/-- **The net of the bounded operators on the links**, on `ℓ²(X)` for a group `X` of fluxes. -/
def fluxNet : ManyBody.LocalNet ℂ E (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) where
  region := linkRegion c
  mono := linkRegion_mono
  commute_of_disjoint _ _ h _ hA _ hB := commute_of_mem_linkRegion h hA hB

variable (E F) in
omit [DecidableEq X] [AddCommGroup X] in
/-- The net of the bounded operators on the links for all functions `E → F`: a finite lattice. -/
abbrev linkNet : ManyBody.LocalNet ℂ E (ℓ²(E → F, ℂ) →L[ℂ] ℓ²(E → F, ℂ)) :=
  fluxNet (FluxConfig.pi E F)

end FluxTail

end LGT
