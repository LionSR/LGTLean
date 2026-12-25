/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FluxTail
import LGTLean.Reduction.LinkNet
import LGTLean.Reduction.UniformTrotter.FluxShift

/-!
# The bounded local operators of a gauge theory with fermions

On `ℓ²((V → Bool) × (E → ℤ))`, the Hilbert space of one fermionic mode on every vertex and an
integer flux on every link, the fermions are represented with Jordan–Wigner strings for an ordering
of the vertices. An operator on the vertices and links of a set `Y ⊆ V ⊕ E` is local in the
physical sense if it is even in the fermions of `Y`; in the representation it may carry strings over
the vertices between those of `Y`.

A bounded operator is defined to be localized in `Y` if it commutes with

* the bounded functions of the occupations and the fluxes outside `Y`,
* the translations of the fluxes outside `Y`,
* the Majorana operators `γ_v = ψ_v + ψ_v†` of the vertices `v ∉ Y`
  (`LGT.FluxMatter.majorana`), and
* the parity of the number of fermions.

These are the even bounded operators on `Y`. Operators localized in disjoint sets commute
(`LGT.FluxMatter.commute_of_mem_matterRegion`): the strings give the two products of matrix elements
the signs `Π_{w, u} σ(u, w)` and `Π_{w, u} σ(w, u)` over the vertices `w` flipped by the one and `u`
flipped by the other operator, which differ by `(-1)^{|W| |U|} = 1`. So these algebras form a net
(`LGT.FluxMatter.matterNet`).

## Main definitions

* `LGT.FluxMatter.majorana` — `γ_v = ψ_v + ψ_v†`.
* `LGT.FluxMatter.matterRegion`, `LGT.FluxMatter.matterNet` — **the net of the even bounded
  operators on the vertices and links**.

## Main results

* `LGT.FluxMatter.kernel_flipSet` — the matrix elements of a local operator under a change of the
  occupations outside its region.
* `LGT.FluxMatter.commute_of_mem_matterRegion` — disjoint regions commute.
-/

open scoped lp

noncomputable section

namespace LGT

namespace FluxMatter

open Finset FluxTail UniformTrotter

variable {V E : Type*} [DecidableEq V]

/-! ### Changing the occupations -/

/-- The occupations changed at the vertices of `W`. -/
def flipSet (W : Finset V) (occ : V → Bool) : V → Bool :=
  fun v ↦ if v ∈ W then !occ v else occ v

theorem flipSet_flipSet (W : Finset V) (occ : V → Bool) : flipSet W (flipSet W occ) = occ := by
  funext v
  by_cases hv : v ∈ W <;> simp [flipSet, hv]

theorem flipSet_empty (occ : V → Bool) : flipSet ∅ occ = occ := by
  funext v
  simp [flipSet]

theorem flipSet_insert {W : Finset V} {v : V} (hv : v ∉ W) (occ : V → Bool) :
    flipSet (insert v W) occ = flipSet {v} (flipSet W occ) := by
  funext w
  by_cases h : w = v
  · subst h
    simp [flipSet, hv]
  · simp [flipSet, h]

/-- Two occupations differ by a change on the set where they are different. -/
theorem flipSet_filter_ne [Fintype V] (occ occ' : V → Bool) :
    flipSet (univ.filter fun v ↦ occ v ≠ occ' v) occ = occ' := by
  funext v
  by_cases h : occ v = occ' v
  · simp [flipSet, h]
  · have : (!occ v) = occ' v := by
      cases h1 : occ v <;> cases h2 : occ' v <;> simp_all
    simp [flipSet, h, this]

/-- The sign of a string over `S` changes with every flipped vertex in `S`. -/
theorem paritySign_flipSet {𝕜 : Type*} [CommRing 𝕜] (S W : Finset V) (occ : V → Bool) :
    paritySign 𝕜 S (flipSet W occ) = (∏ w ∈ W, if w ∈ S then -1 else 1) * paritySign 𝕜 S occ := by
  have h1 : ∏ w ∈ W, (if w ∈ S then (-1 : 𝕜) else 1) = ∏ w ∈ S, if w ∈ W then (-1 : 𝕜) else 1 := by
    rw [prod_ite_mem, prod_ite_mem, inter_comm]
  rw [h1, paritySign, paritySign, ← prod_mul_distrib]
  refine prod_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ W <;> cases h : occ w <;> simp [flipSet, hw, h]

/-- The configurations with the occupations changed at the vertices of `W`. -/
def flipPerm (W : Finset V) : Equiv.Perm ((V → Bool) × (E → ℤ)) :=
  (Function.Involutive.toPerm (flipSet W) (flipSet_flipSet W)).prodCongr (Equiv.refl _)

theorem flipPerm_apply (W : Finset V) (x : (V → Bool) × (E → ℤ)) :
    flipPerm W x = (flipSet W x.1, x.2) :=
  rfl

theorem flipPerm_flipPerm (W : Finset V) (x : (V → Bool) × (E → ℤ)) :
    flipPerm W (flipPerm W x) = x :=
  Prod.ext (flipSet_flipSet W x.1) rfl

/-! ### The local operators -/

variable [Fintype V] [LinearOrder V]

/-- The vertices before `v`: the support of the Jordan–Wigner string of `v`. -/
abbrev before (v : V) : Finset V :=
  univ.filter (· < v)

/-- **The Majorana operator** `γ_v = ψ_v + ψ_v†`: it changes the occupation of `v`, with the sign
of the Jordan–Wigner string of the vertices before `v`. -/
def majorana (v : V) :
    ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) :=
  hopOp (fun x ↦ paritySign ℂ (before v) x.1) (C := 1) (fun _ ↦ (norm_paritySign _ _).le)
    (flipPerm {v})

theorem majorana_apply (v : V) (ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)) (x : (V → Bool) × (E → ℤ)) :
    majorana v ψ x = paritySign ℂ (before v) x.1 * ψ (flipPerm {v} x) :=
  rfl

omit [DecidableEq V] [Fintype V] [LinearOrder V] in
theorem abs_paritySign (S : Finset V) (occ : V → Bool) : |paritySign ℝ S occ| ≤ 1 := by
  rw [paritySign, abs_prod]
  exact (prod_eq_one fun v _ ↦ by split_ifs <;> simp).le

/-- The parity of the number of fermions. -/
def parityOp : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) :=
  mulOp (fun x ↦ paritySign ℝ univ x.1) 1 fun _ ↦ abs_paritySign _ _

/-- Two configurations agree on the vertices and links outside `Y`. -/
def AgreeOff (Y : Finset (V ⊕ E)) (x y : (V → Bool) × (E → ℤ)) : Prop :=
  (∀ v, Sum.inl v ∉ Y → x.1 v = y.1 v) ∧ ∀ e, Sum.inr e ∉ Y → x.2 e = y.2 e

/-- The operators outside `Y`, and the parity. -/
def matterOutside (Y : Finset (V ⊕ E)) :
    Set (ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)) :=
  {A | ∃ (G : (V → Bool) × (E → ℤ) → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C),
      (∀ x y, AgreeOff Y x y → G x = G y) ∧ A = mulOp G C hG} ∪
    {A | ∃ v : E → ℤ, (∀ e, Sum.inr e ∈ Y → v e = 0) ∧ A = shift v} ∪
    {A | ∃ v, Sum.inl v ∉ Y ∧ A = majorana v} ∪ {parityOp}

/-- **The even bounded operators localized in the set `Y` of vertices and links.** -/
def matterRegion (Y : Finset (V ⊕ E)) :
    Subalgebra ℂ (ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)) :=
  Subalgebra.centralizer ℂ (matterOutside Y)

theorem mem_matterRegion {Y : Finset (V ⊕ E)}
    {A : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)} :
    A ∈ matterRegion Y ↔
      (∀ (G : (V → Bool) × (E → ℤ) → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C),
        (∀ x y, AgreeOff Y x y → G x = G y) → Commute (mulOp G C hG) A) ∧
      (∀ v : E → ℤ, (∀ e, Sum.inr e ∈ Y → v e = 0) → Commute (shift v) A) ∧
      (∀ v, Sum.inl v ∉ Y → Commute (majorana v) A) ∧ Commute parityOp A := by
  rw [matterRegion, Subalgebra.mem_centralizer_iff]
  constructor
  · exact fun h ↦ ⟨fun G C hG h1 ↦ h _ (Or.inl (Or.inl (Or.inl ⟨G, C, hG, h1, rfl⟩))),
      fun v hv ↦ h _ (Or.inl (Or.inl (Or.inr ⟨v, hv, rfl⟩))),
      fun v hv ↦ h _ (Or.inl (Or.inr ⟨v, hv, rfl⟩)), h _ (Or.inr rfl)⟩
  · rintro ⟨h1, h2, h3, h4⟩ B (((⟨G, C, hG, h, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | rfl)
    · exact h1 G C hG h
    · exact h2 v hv
    · exact h3 v hv
    · exact h4

theorem matterRegion_mono : Monotone (matterRegion (V := V) (E := E)) := fun Y Z hYZ A hA ↦ by
  rw [mem_matterRegion] at hA ⊢
  exact ⟨fun G C hG h ↦ hA.1 G C hG fun x y hxy ↦ h x y
      ⟨fun v hv ↦ hxy.1 v fun h1 ↦ hv (hYZ h1), fun e he ↦ hxy.2 e fun h1 ↦ he (hYZ h1)⟩,
    fun v hv ↦ hA.2.1 v fun e he ↦ hv e (hYZ he), fun v hv ↦ hA.2.2.1 v fun h1 ↦ hv (hYZ h1),
    hA.2.2.2⟩

/-! ### Matrix elements -/

section Kernel

variable [DecidableEq ((V → Bool) × (E → ℤ))] {Y : Finset (V ⊕ E)}
  {A : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)}

/-- The matrix elements of a local operator vanish unless the configurations agree outside the
region. -/
theorem agreeOff_of_kernel_ne_zero (hA : A ∈ matterRegion Y) {x z : (V → Bool) × (E → ℤ)}
    (h : kernel A x z ≠ 0) : AgreeOff Y x z := by
  classical
  have h1 := eq_of_kernel_ne_zero ((mem_matterRegion.1 hA).1
    (fun x ↦ if AgreeOff Y x z then 1 else 0) 1 (fun x ↦ by split_ifs <;> simp) fun x y hxy ↦ by
      have : AgreeOff Y x z ↔ AgreeOff Y y z :=
        ⟨fun h ↦ ⟨fun v hv ↦ (hxy.1 v hv).symm.trans (h.1 v hv),
          fun e he ↦ (hxy.2 e he).symm.trans (h.2 e he)⟩,
          fun h ↦ ⟨fun v hv ↦ (hxy.1 v hv).trans (h.1 v hv),
            fun e he ↦ (hxy.2 e he).trans (h.2 e he)⟩⟩
      simp only [this]) h
  by_contra h2
  have h3 : AgreeOff Y z z := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  simp [h2, h3] at h1

/-- A local operator changes an even number of occupations. -/
theorem paritySign_eq_of_kernel_ne_zero (hA : A ∈ matterRegion Y) {x z : (V → Bool) × (E → ℤ)}
    (h : kernel A x z ≠ 0) : paritySign ℝ univ x.1 = paritySign ℝ univ z.1 :=
  eq_of_kernel_ne_zero (mem_matterRegion.1 hA).2.2.2 h

/-- The matrix elements of a local operator do not change under translations of the fluxes outside
the region. -/
theorem kernel_translate (hA : A ∈ matterRegion Y) (x z : (V → Bool) × (E → ℤ)) {v : E → ℤ}
    (hv : ∀ e, Sum.inr e ∈ Y → v e = 0) :
    kernel A (translate v x) (translate v z) = kernel A x z := by
  have h1 : shift v (lp.single 2 (translate v z) 1) =
      (lp.single 2 z (1 : ℂ) : ℓ²((V → Bool) × (E → ℤ), ℂ)) := by
    refine lp.ext <| funext fun y ↦ ?_
    rw [shift_apply]
    by_cases hy : y = z
    · rw [hy, lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hy, lp.single_apply_ne _ _ _ fun h ↦
        hy ((translate v).injective h)]
  have h2 := congrArg (fun T : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) ↦
    T (lp.single 2 (translate v z) 1) x) ((mem_matterRegion.1 hA).2.1 v hv).eq
  change shift v (A (lp.single 2 (translate v z) 1)) x =
    A (shift v (lp.single 2 (translate v z) 1)) x at h2
  rwa [h1, shift_apply] at h2

/-- The change of one occupation outside the region. -/
theorem kernel_flip (hA : A ∈ matterRegion Y) (x z : (V → Bool) × (E → ℤ)) {v : V}
    (hv : Sum.inl v ∉ Y) : kernel A (flipPerm {v} x) (flipPerm {v} z) =
      paritySign ℂ (before v) x.1 * paritySign ℂ (before v) z.1 * kernel A x z := by
  have h1 : majorana v (lp.single 2 (flipPerm {v} z) 1) =
      paritySign ℂ (before v) z.1 • (lp.single 2 z (1 : ℂ) : ℓ²((V → Bool) × (E → ℤ), ℂ)) := by
    refine lp.ext <| funext fun y ↦ ?_
    rw [majorana_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hy : y = z
    · rw [hy, lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hy, lp.single_apply_ne _ _ _ fun h ↦
        hy ((flipPerm {v}).injective h), mul_zero, mul_zero]
  have h2 := congrArg (fun T : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) ↦
    T (lp.single 2 (flipPerm {v} z) 1) x) ((mem_matterRegion.1 hA).2.2.1 v hv).eq
  change majorana v (A (lp.single 2 (flipPerm {v} z) 1)) x =
    A (majorana v (lp.single 2 (flipPerm {v} z) 1)) x at h2
  rw [h1, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, majorana_apply] at h2
  change paritySign ℂ (before v) x.1 * kernel A (flipPerm {v} x) (flipPerm {v} z) =
    paritySign ℂ (before v) z.1 * kernel A x z at h2
  rw [mul_assoc, ← h2, ← mul_assoc, paritySign_mul_self, one_mul]

/-- **The change of the occupations outside the region**: the matrix element is multiplied by the
sign of the strings. -/
theorem kernel_flipSet (hA : A ∈ matterRegion Y) (x z : (V → Bool) × (E → ℤ)) {W : Finset V}
    (hW : ∀ v ∈ W, Sum.inl v ∉ Y) : kernel A (flipPerm W x) (flipPerm W z) =
      (∏ v ∈ W, paritySign ℂ (before v) x.1 * paritySign ℂ (before v) z.1) * kernel A x z := by
  induction W using Finset.induction_on with
  | empty => simp [flipPerm_apply, flipSet_empty]
  | insert v W hv ih =>
    have h1 : ∀ y : (V → Bool) × (E → ℤ), flipPerm (insert v W) y = flipPerm {v} (flipPerm W y) :=
      fun y ↦ Prod.ext (flipSet_insert hv y.1) rfl
    rw [h1, h1, kernel_flip hA _ _ (hW v (mem_insert_self v W)),
      ih fun w hw ↦ hW w (mem_insert_of_mem hw), prod_insert hv, flipPerm_apply, flipPerm_apply,
      paritySign_flipSet, paritySign_flipSet]
    have h2 : (∏ w ∈ W, if w ∈ before v then (-1 : ℂ) else 1) *
        (∏ w ∈ W, if w ∈ before v then (-1 : ℂ) else 1) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun w _ ↦ by split_ifs <;> simp
    linear_combination (paritySign ℂ (before v) x.1 * paritySign ℂ (before v) z.1 *
      ((∏ v ∈ W, paritySign ℂ (before v) x.1 * paritySign ℂ (before v) z.1) * kernel A x z)) * h2

end Kernel

/-! ### Disjoint regions commute -/

/-- The two signs of a pair of sets of vertices. -/
private theorem sign_swap {W U : Finset V} (hWU : Disjoint W U) (hW : Even W.card) :
    ∏ u ∈ U, ∏ w ∈ W, (if w ∈ before u then (-1 : ℂ) else 1) =
      ∏ w ∈ W, ∏ u ∈ U, if u ∈ before w then (-1 : ℂ) else 1 := by
  rw [prod_comm]
  have h1 : (∏ w ∈ W, ∏ u ∈ U, if w ∈ before u then (-1 : ℂ) else 1) *
      (∏ w ∈ W, ∏ u ∈ U, if u ∈ before w then (-1 : ℂ) else 1) = 1 := by
    rw [← prod_mul_distrib]
    calc _ = ∏ _w ∈ W, (-1 : ℂ) ^ U.card := by
          refine prod_congr rfl fun w hw ↦ ?_
          rw [← prod_mul_distrib, ← prod_const]
          refine prod_congr rfl fun u hu ↦ ?_
          have hne : w ≠ u := fun h ↦ disjoint_left.1 hWU hw (h ▸ hu)
          rcases lt_or_gt_of_ne hne with h | h
          · simp [h, h.le]
          · simp [h, h.le]
      _ = 1 := by
          rw [prod_const, ← pow_mul]
          exact (hW.mul_left _).neg_one_pow
  have h2 : (∏ w ∈ W, ∏ u ∈ U, if u ∈ before w then (-1 : ℂ) else 1) *
      (∏ w ∈ W, ∏ u ∈ U, if u ∈ before w then (-1 : ℂ) else 1) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun w _ ↦ ?_
    rw [← prod_mul_distrib]
    exact prod_eq_one fun u _ ↦ by split_ifs <;> simp
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)

section Commute

variable [DecidableEq E] {Y Z : Finset (V ⊕ E)}

/-- The configuration `z` on `Y` and `x` outside. -/
private def mix (Y : Finset (V ⊕ E)) (x z : (V → Bool) × (E → ℤ)) : (V → Bool) × (E → ℤ) :=
  (fun v ↦ if Sum.inl v ∈ Y then z.1 v else x.1 v,
    fun e ↦ if Sum.inr e ∈ Y then z.2 e else x.2 e)

/-- The vertices of `Y` where `x` and `z` differ. -/
private def diff (Y : Finset (V ⊕ E)) (x z : (V → Bool) × (E → ℤ)) : Finset V :=
  univ.filter fun v ↦ Sum.inl v ∈ Y ∧ x.1 v ≠ z.1 v

omit [LinearOrder V] in
private theorem flipSet_diff (x z : (V → Bool) × (E → ℤ)) :
    flipSet (diff Y x z) x.1 = (mix Y x z).1 := by
  funext v
  by_cases hv : Sum.inl v ∈ Y
  · by_cases h : x.1 v = z.1 v
    · simp [flipSet, diff, mix, hv, h]
    · have : (!x.1 v) = z.1 v := by
        cases h1 : x.1 v <;> cases h2 : z.1 v <;> simp_all
      simp [flipSet, diff, mix, hv, h, this]
  · simp [flipSet, diff, mix, hv]

private theorem kernel_mul_mix [DecidableEq ((V → Bool) × (E → ℤ))] (hYZ : Disjoint Y Z)
    {A B : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hA : A ∈ matterRegion Y) (hB : B ∈ matterRegion Z) (x z : (V → Bool) × (E → ℤ)) :
    kernel (A * B) x z = kernel A x (mix Y x z) * kernel B (mix Y x z) z := by
  refine kernel_mul_of_unique fun y hy ↦ ?_
  by_contra h
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h
  have h4 := agreeOff_of_kernel_ne_zero hA h2
  have h5 := agreeOff_of_kernel_ne_zero hB h3
  refine hy (Prod.ext (funext fun v ↦ ?_) (funext fun e ↦ ?_))
  · by_cases hv : Sum.inl v ∈ Y
    · simp only [mix, ite_eq_left hv]
      exact h5.1 v (disjoint_left.1 hYZ hv)
    · simp only [mix, ite_eq_right hv]
      exact (h4.1 v hv).symm
  · by_cases he : Sum.inr e ∈ Y
    · simp only [mix, ite_eq_left he]
      exact h5.2 e (disjoint_left.1 hYZ he)
    · simp only [mix, ite_eq_right he]
      exact (h4.2 e he).symm

/-- The matrix element of an operator localized in `Y` after the change from `x` to `z` on `Z`. -/
private theorem kernel_mix [DecidableEq ((V → Bool) × (E → ℤ))] (hYZ : Disjoint Y Z)
    {A : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hA : A ∈ matterRegion Y) {x z : (V → Bool) × (E → ℤ)} (hxz : AgreeOff (Y ∪ Z) x z) :
    kernel A (mix Z x z) z =
      (∏ u ∈ diff Z x z, ∏ w ∈ diff Y x z, if w ∈ before u then (-1 : ℂ) else 1) *
        kernel A x (mix Y x z) := by
  set v : E → ℤ := fun e ↦ if Sum.inr e ∈ Z then z.2 e - x.2 e else 0 with hv
  have hv0 : ∀ e, Sum.inr e ∈ Y → v e = 0 := fun e he ↦ by
    have : Sum.inr e ∉ Z := disjoint_left.1 hYZ he
    simp [hv, this]
  have hW : ∀ u ∈ diff Z x z, Sum.inl u ∉ Y := fun u hu ↦
    disjoint_right.1 hYZ (mem_filter.1 hu).2.1
  have h1 : mix Z x z = translate v (flipPerm (diff Z x z) x) := by
    refine Prod.ext (flipSet_diff x z).symm (funext fun e ↦ ?_)
    change (if Sum.inr e ∈ Z then z.2 e else x.2 e) = x.2 e + v e
    by_cases he : Sum.inr e ∈ Z <;> simp [hv, he]
  have h2 : z = translate v (flipPerm (diff Z x z) (mix Y x z)) := by
    refine Prod.ext (funext fun u ↦ ?_) (funext fun e ↦ ?_)
    · change z.1 u = flipSet (diff Z x z) (mix Y x z).1 u
      by_cases hu : Sum.inl u ∈ Y
      · have : Sum.inl u ∉ Z := disjoint_left.1 hYZ hu
        simp [flipSet, diff, mix, hu, this]
      · by_cases hu' : Sum.inl u ∈ Z
        · by_cases h : x.1 u = z.1 u
          · simp [flipSet, diff, mix, hu, hu', h]
          · have : (!x.1 u) = z.1 u := by
              cases h1 : x.1 u <;> cases h2 : z.1 u <;> simp_all
            simp [flipSet, diff, mix, hu, hu', h, this]
        · have := hxz.1 u (by simp [hu, hu'])
          simp [flipSet, diff, mix, hu, hu', this]
    · change z.2 e = (mix Y x z).2 e + v e
      by_cases he : Sum.inr e ∈ Y
      · rw [hv0 e he]
        simp [mix, he]
      · by_cases he' : Sum.inr e ∈ Z
        · simp [mix, hv, he, he']
        · have := hxz.2 e (by simp [he, he'])
          simp [mix, hv, he, he', this]
  have h3 : kernel A (mix Z x z) z = kernel A (translate v (flipPerm (diff Z x z) x))
      (translate v (flipPerm (diff Z x z) (mix Y x z))) := congrArg₂ (kernel A) h1 h2
  rw [h3, kernel_translate hA _ _ hv0, kernel_flipSet hA _ _ hW]
  congr 1
  refine prod_congr rfl fun u _ ↦ ?_
  rw [← flipSet_diff, paritySign_flipSet, mul_left_comm, paritySign_mul_self, mul_one]

omit [DecidableEq E] in
/-- **Even operators localized in disjoint sets of vertices and links commute.** -/
theorem commute_of_mem_matterRegion (hYZ : Disjoint Y Z)
    {A B : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hA : A ∈ matterRegion Y) (hB : B ∈ matterRegion Z) : Commute A B := by
  classical
  refine ext_kernel fun x z ↦ ?_
  rw [kernel_mul_mix hYZ hA hB, kernel_mul_mix hYZ.symm hB hA]
  by_cases hxz : AgreeOff (Y ∪ Z) x z
  · rw [kernel_mix hYZ hA hxz, kernel_mix hYZ.symm hB (by rwa [union_comm])]
    by_cases h0 : kernel A x (mix Y x z) = 0
    · rw [h0]
      ring
    · -- the number of changed occupations is even
      have h1 := paritySign_eq_of_kernel_ne_zero hA h0
      rw [← flipSet_diff, paritySign_flipSet] at h1
      have h2 : ((-1 : ℝ)) ^ (diff Y x z).card = 1 := by
        have h3 := paritySign_mul_self (𝕜 := ℝ) univ x.1
        simp only [mem_univ, ite_true, prod_const] at h1
        have h4 : paritySign ℝ univ x.1 ≠ 0 := left_ne_zero_of_mul_eq_one h3
        exact mul_right_cancel₀ h4 (by rw [one_mul]; exact h1.symm)
      have h3 : Even (diff Y x z).card := by
        by_contra h4
        rw [Nat.not_even_iff_odd] at h4
        rw [h4.neg_one_pow] at h2
        norm_num at h2
      have hd : Disjoint (diff Y x z) (diff Z x z) := disjoint_left.2 fun v h4 h5 ↦
        disjoint_left.1 hYZ (mem_filter.1 h4).2.1 (mem_filter.1 h5).2.1
      rw [sign_swap hd h3]
      ring
  · have h1 : kernel A x (mix Y x z) * kernel B (mix Y x z) z = 0 := by
      by_contra h
      obtain ⟨-, h3⟩ := mul_ne_zero_iff.1 h
      have h5 := agreeOff_of_kernel_ne_zero hB h3
      refine hxz ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
      · rw [mem_union, not_or] at hv
        simpa [mix, hv.1] using h5.1 v hv.2
      · rw [mem_union, not_or] at he
        simpa [mix, he.1] using h5.2 e he.2
    have h2 : kernel B x (mix Z x z) * kernel A (mix Z x z) z = 0 := by
      by_contra h
      obtain ⟨-, h3⟩ := mul_ne_zero_iff.1 h
      have h5 := agreeOff_of_kernel_ne_zero hA h3
      refine hxz ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
      · rw [mem_union, not_or] at hv
        simpa [mix, hv.2] using h5.1 v hv.1
      · rw [mem_union, not_or] at he
        simpa [mix, he.2] using h5.2 e he.1
    rw [h1, h2]

variable (V E) in
/-- **The net of the even bounded operators on the vertices and links.** -/
def matterNet : ManyBody.LocalNet ℂ (V ⊕ E)
    (ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)) where
  region := matterRegion
  mono := matterRegion_mono
  commute_of_disjoint _ _ h _ hA _ hB := commute_of_mem_matterRegion h hA hB

end Commute

/-! ### The adjoint -/

theorem isSelfAdjoint_majorana (v : V) :
    IsSelfAdjoint (majorana v : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] _) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, majorana, adjoint_hopOp]
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  have h1 : (flipPerm {v}).symm x = flipPerm {v} x := rfl
  rw [hopOp_apply, hopOp_apply, h1, conj_paritySign, flipPerm_apply, paritySign_flipSet]
  simp

/-- The adjoint of a local operator is local. -/
theorem star_mem_matterRegion {Y : Finset (V ⊕ E)}
    {A : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hA : A ∈ matterRegion Y) : star A ∈ matterRegion Y := by
  have h : ∀ {T : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)},
      Commute (star T) A → Commute T (star A) := fun {T} hT ↦ by
    have := hT.star_star
    rwa [star_star] at this
  rw [mem_matterRegion] at hA ⊢
  refine ⟨fun G C hG hY ↦ h ?_, fun v hv ↦ h ?_, fun v hv ↦ h ?_, h ?_⟩
  · rw [(isSelfAdjoint_mulOp G C hG).star_eq]
    exact hA.1 G C hG hY
  · rw [star_shift]
    exact hA.2.1 (-v) fun e he ↦ by rw [Pi.neg_apply, hv e he, neg_zero]
  · rw [(isSelfAdjoint_majorana v).star_eq]
    exact hA.2.2.1 v hv
  · rw [show star (parityOp (V := V) (E := E)) = parityOp from isSelfAdjoint_mulOp _ _ _]
    exact hA.2.2.2

end FluxMatter

end LGT
