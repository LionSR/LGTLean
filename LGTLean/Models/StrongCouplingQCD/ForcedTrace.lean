/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrongCouplingQCD.ThreeFlavors

/-!
# Traces over all hadron states of a site with three flavors

`siteStates₃ k` is the space of the color singlets of the 18 modes of a site with three flavors and
`k` quarks of each color. For `k = 2, 3, 4` its dimension is `490, 980, 490`. This file computes
the trace of a product of pion operators over this space without a basis of it, for products of a
special form.

If the first operators of the product move so many quarks that only one occupation number state
`s₀` of the space survives, the product has rank one, and its trace is the coefficient of `s₀` in
the image of `s₀` (`trace_pionProduct₃`). This coefficient is computed by the kernel.
-/

open Finset

namespace LGT.StrongCoupling

/-! ### The space of a site -/

theorem mode₃_eq_iff (a b : Fin 6) (c d : Fin 3) : mode₃ a c = mode₃ b d ↔ a = b ∧ c = d := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  unfold mode₃ at h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem mode₃_lt (a : Fin 6) (c : Fin 3) : mode₃ a c < 18 := by unfold mode₃; omega

theorem sum_ite_sub_ite₃ {R : Type*} [Ring R] (X : R) (a b : Fin 6) (c d : Fin 3) :
    ∑ i : Fin 3, ∑ j : Fin 6,
      ((if b = j ∧ i = c then X else 0) - if j = a ∧ d = i then X else 0) = 0 := by
  simp [sum_sub_distrib, ite_and]

/-- The operators `E_{ab}` commute with the color generators. -/
theorem pion₃_mul_color₃ (a b : Fin 6) (c d : Fin 3) :
    pion₃ a b * color₃ c d = color₃ c d * pion₃ a b := by
  have h0 := sum_commutator (R := Module.End ℂ Fock)
    (fun i : Fin 3 ↦ create (mode₃ a i) * annihilate (mode₃ b i))
    (fun j : Fin 6 ↦ create (mode₃ j c) * annihilate (mode₃ j d))
  refine eq_of_sub_eq_zero (Eq.trans h0 ?_)
  have h (i : Fin 3) (j : Fin 6) : create (mode₃ a i) * annihilate (mode₃ b i) *
      (create (mode₃ j c) * annihilate (mode₃ j d)) -
      create (mode₃ j c) * annihilate (mode₃ j d) * (create (mode₃ a i) * annihilate (mode₃ b i)) =
      (if b = j ∧ i = c then create (mode₃ a c) * annihilate (mode₃ b d) else 0) -
        if j = a ∧ d = i then create (mode₃ a c) * annihilate (mode₃ b d) else 0 := by
    refine (commutator_bilinear _ _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)
    · by_cases h : b = j ∧ i = c
      · rw [if_pos h, if_pos ((mode₃_eq_iff _ _ _ _).mpr h), h.1, h.2]
      · rw [if_neg h, if_neg fun h' ↦ h ((mode₃_eq_iff _ _ _ _).mp h')]
    · by_cases h : j = a ∧ d = i
      · rw [if_pos h, if_pos ((mode₃_eq_iff _ _ _ _).mpr h), h.1, h.2]
      · rw [if_neg h, if_neg fun h' ↦ h ((mode₃_eq_iff _ _ _ _).mp h')]
  refine (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ h i j).trans ?_
  generalize create (mode₃ a c) * annihilate (mode₃ b d) = X
  exact sum_ite_sub_ite₃ X a b c d

/-- **All hadron states of a site with three flavors** and `k` quarks of each color. The baryon
number is `k - 3`. -/
noncomputable def siteStates₃ (k : ℕ) : Submodule ℂ Fock where
  carrier := {v | (∀ s, 2 ^ 18 ≤ s → v s = 0) ∧
    ∀ c d, color₃ c d v = if c = d then (k : ℂ) • v else 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun s hs ↦ by simp [h1 s hs, h3 s hs], fun c d ↦ ?_⟩
    rw [map_add, h2, h4]
    split_ifs <;> simp
  smul_mem' := by
    rintro x v ⟨h1, h2⟩
    refine ⟨fun s hs ↦ by simp [h1 s hs], fun c d ↦ ?_⟩
    rw [map_smul, h2]
    split_ifs
    · rw [smul_comm]
    · simp

instance (k : ℕ) : Module.Finite ℂ (siteStates₃ k) := by
  let j : siteStates₃ k →ₗ[ℂ] (Fin (2 ^ 18) → ℂ) :=
    { toFun := fun v s ↦ v.1 s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective j fun v w h ↦ Subtype.ext (Finsupp.ext fun s ↦ ?_)
  by_cases hs : s < 2 ^ 18
  · exact congrFun h ⟨s, hs⟩
  · rw [v.2.1 s (not_lt.mp hs), w.2.1 s (not_lt.mp hs)]

theorem pion₃_apply_eq_zero (a b : Fin 6) {v : Fock} (hv : ∀ s, 2 ^ 18 ≤ s → v s = 0) :
    ∀ s, 2 ^ 18 ≤ s → pion₃ a b v s = 0 := by
  intro s hs
  rw [pion₃, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun c _ ↦ ?_
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun t ht ↦ ?_
  have ht' : t < 2 ^ 18 := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ht) (hv t (not_lt.mp h))
  have hl {t m : ℕ} (ht : t < 2 ^ 18) (hm : m < 18) : toggle t m < 2 ^ 18 :=
    Nat.xor_lt_two_pow ht (Nat.pow_lt_pow_right (by norm_num) hm)
  rw [Module.End.mul_apply, annihilate_single]
  split_ifs
  · rw [create_single]
    split_ifs
    · simp
    · rw [Finsupp.single_apply, ite_eq_right]
      have := hl (hl ht' (mode₃_lt b c)) (mode₃_lt a c)
      omega
  · simp

theorem pion₃_mem (k : ℕ) (a b : Fin 6) {v : Fock} (hv : v ∈ siteStates₃ k) :
    pion₃ a b v ∈ siteStates₃ k := by
  refine ⟨pion₃_apply_eq_zero a b hv.1, fun c d ↦ ?_⟩
  have h := LinearMap.congr_fun (pion₃_mul_color₃ a b c d) v
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  rw [← h, hv.2 c d]
  split_ifs <;> simp

/-- The operator `E_{ab}` on the hadron states of a site with three flavors. -/
noncomputable def pionOn₃ (k : ℕ) (a b : Fin 6) : Module.End ℂ (siteStates₃ k) :=
  (pion₃ a b).restrict fun _ hv ↦ pion₃_mem k a b hv

/-- The product of the operators `E_{ab}` of a list. The last entry of the list acts first. -/
noncomputable def pionProduct₃ (k : ℕ) (l : List (Fin 6 × Fin 6)) :
    Module.End ℂ (siteStates₃ k) :=
  (l.map fun p ↦ pionOn₃ k p.1 p.2).prod

/-- The same product on the Fock space. -/
noncomputable def pionWord (l : List (Fin 6 × Fin 6)) : Module.End ℂ Fock :=
  (l.map fun p ↦ pion₃ p.1 p.2).prod

theorem pionProduct₃_apply (k : ℕ) (l : List (Fin 6 × Fin 6)) (v : siteStates₃ k) :
    (pionProduct₃ k l v : Fock) = pionWord l v := by
  induction l with
  | nil => simp [pionProduct₃, pionWord]
  | cons p l ih =>
    have h : pionProduct₃ k (p :: l) = pionOn₃ k p.1 p.2 * pionProduct₃ k l := by
      simp [pionProduct₃]
    have h' : pionWord (p :: l) = pion₃ p.1 p.2 * pionWord l := by simp [pionWord]
    rw [h, h', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    rfl

/-! ### Computation -/

/-- The modes in the operator `E_{ab}`. -/
def pionList₃ (a b : Fin 6) : List (ℕ × ℕ) :=
  [(3 * a.val, 3 * b.val), (3 * a.val + 1, 3 * b.val + 1), (3 * a.val + 2, 3 * b.val + 2)]

theorem bilinear_pionList₃ (a b : Fin 6) : bilinear (pionList₃ a b) = pion₃ a b := by
  simp [bilinear, pionList₃, pion₃, Fin.sum_univ_three, add_assoc, mode₃]

/-- The image of a vector under the operators of a list. -/
def applyPions₃ (l : List (Fin 6 × Fin 6)) (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  List.rec v (fun p _ ih ↦ addBilinear (pionList₃ p.1 p.2) 1 ih []) l

theorem pionWord_toFock (l : List (Fin 6 × Fin 6)) (v : List (ℕ × ℤ)) :
    pionWord l (toFock v) = toFock (applyPions₃ l v) := by
  induction l with
  | nil => simp [applyPions₃, pionWord]
  | cons p l ih =>
    have h : applyPions₃ (p :: l) v = addBilinear (pionList₃ p.1 p.2) 1 (applyPions₃ l v) [] := rfl
    have h' : pionWord (p :: l) = pion₃ p.1 p.2 * pionWord l := by simp [pionWord]
    rw [h', Module.End.mul_apply, ih, h, toFock_addBilinear, bilinear_pionList₃]
    simp [toFock]

/-- The coefficient of `s` in a vector that is a multiple of `|s⟩` up to terms with coefficient
`0`. -/
def isMultiple (s : ℕ) (c : ℤ) (v : List (ℕ × ℤ)) : Bool := vanishes (addTerm s (-c) v)

theorem toFock_of_isMultiple {s : ℕ} {c : ℤ} {v : List (ℕ × ℤ)} (h : isMultiple s c v = true) :
    toFock v = Finsupp.single s (c : ℂ) := by
  have := toFock_eq_zero h
  rw [toFock_addTerm, Int.cast_neg, Finsupp.single_neg] at this
  exact (neg_add_eq_zero.mp this).symm

/-! ### Counting -/

/-- The number of modes in `U` whose occupation is `β`. -/
def countIn (U : Finset ℕ) (β : Bool) (s : ℕ) : ℕ := (U.filter fun u ↦ s.testBit u = β).card

theorem countIn_toggle_of_notMem {U : Finset ℕ} {β : Bool} {s m : ℕ} (hm : m ∉ U) :
    countIn U β (toggle s m) = countIn U β s := by
  unfold countIn
  congr 1
  refine filter_congr fun u hu ↦ ?_
  have h : m ≠ u := by rintro rfl; exact hm hu
  rw [testBit_toggle, ite_eq_right h]

theorem countIn_toggle_of_mem {U : Finset ℕ} {β : Bool} {s m : ℕ} (hm : m ∈ U)
    (hs : s.testBit m = β) : countIn U β (toggle s m) + 1 = countIn U β s := by
  unfold countIn
  rw [← card_erase_add_one (s := U.filter fun u ↦ s.testBit u = β) (mem_filter.mpr ⟨hm, hs⟩)]
  congr 2
  ext u
  simp only [mem_filter, mem_erase, testBit_toggle]
  by_cases h : m = u
  · subst h; simp [hs]
  · simp [h, Ne.symm h]

/-- Whether the operator `E_{ab}` lowers the number of modes in `U` with occupation `β`: it empties
a mode in `U` if `β = true`, and it fills one if `β = false`. -/
def Lowers (U : Finset ℕ) (β : Bool) (p : Fin 6 × Fin 6) : Prop :=
  ∀ c : Fin 3, if β then mode₃ p.2 c ∈ U ∧ mode₃ p.1 c ∉ U else mode₃ p.1 c ∈ U ∧ mode₃ p.2 c ∉ U

instance (U : Finset ℕ) (β : Bool) (p : Fin 6 × Fin 6) : Decidable (Lowers U β p) := by
  unfold Lowers; infer_instance

theorem pion₃_single_apply {U : Finset ℕ} {β : Bool} {p : Fin 6 × Fin 6} (hp : Lowers U β p)
    (s : ℕ) (x : ℂ) {t : ℕ} (ht : pion₃ p.1 p.2 (Finsupp.single s x) t ≠ 0) :
    countIn U β t + 1 = countIn U β s := by
  rw [pion₃, LinearMap.sum_apply, Finsupp.finsetSum_apply] at ht
  obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero ht
  rw [Module.End.mul_apply, annihilate_single] at hc
  split_ifs at hc with h1
  · rw [create_single] at hc
    split_ifs at hc with h2
    · simp at hc
    · have h3 : toggle (toggle s (mode₃ p.2 c)) (mode₃ p.1 c) = t := by
        by_contra h
        rw [Finsupp.single_apply, ite_eq_right (Ne.symm h)] at hc
        exact hc rfl
      have hc' := hp c
      rw [← h3]
      cases β
      · simp only [Bool.false_eq_true, ite_false] at hc'
        rw [countIn_toggle_of_mem hc'.1 (by simpa using h2), countIn_toggle_of_notMem hc'.2]
      · simp only [ite_true] at hc'
        rw [countIn_toggle_of_notMem hc'.2, countIn_toggle_of_mem hc'.1 h1]
  · simp at hc

theorem pion₃_apply_ne_zero {U : Finset ℕ} {β : Bool} {p : Fin 6 × Fin 6} (hp : Lowers U β p)
    {v : Fock} {t : ℕ} (ht : pion₃ p.1 p.2 v t ≠ 0) :
    ∃ s, v s ≠ 0 ∧ countIn U β t + 1 = countIn U β s := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at ht
  obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero ht
  exact ⟨s, Finsupp.mem_support_iff.mp hs, pion₃_single_apply hp s _ h⟩

theorem pionWord_apply_ne_zero {U : Finset ℕ} {β : Bool} {l : List (Fin 6 × Fin 6)}
    (hl : ∀ p ∈ l, Lowers U β p) {v : Fock} {t : ℕ} (ht : pionWord l v t ≠ 0) :
    ∃ s, v s ≠ 0 ∧ countIn U β t + l.length = countIn U β s := by
  induction l generalizing t with
  | nil => exact ⟨t, by simpa [pionWord] using ht, by simp⟩
  | cons p l ih =>
    have h' : pionWord (p :: l) = pion₃ p.1 p.2 * pionWord l := by simp [pionWord]
    rw [h', Module.End.mul_apply] at ht
    obtain ⟨r, hr, h1⟩ := pion₃_apply_ne_zero (hl p List.mem_cons_self) ht
    obtain ⟨s, hs, h2⟩ := ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) hr
    exact ⟨s, hs, by rw [List.length_cons]; omega⟩

/-- Every occupation number state in a hadron state has `k` quarks of each color. -/
theorem colorCount₃_eq {k : ℕ} {v : Fock} (hv : v ∈ siteStates₃ k) {s : ℕ} (hs : v s ≠ 0)
    (c : Fin 3) : ∑ a : Fin 6, cond (s.testBit (mode₃ a c)) 1 0 = k := by
  let N (s : ℕ) : ℕ := ∑ a : Fin 6, cond (s.testBit (mode₃ a c)) 1 0
  have h1 (s : ℕ) (x : ℂ) : color₃ c c (Finsupp.single s x) = (N s : ℂ) • Finsupp.single s x := by
    rw [color₃, LinearMap.sum_apply, Nat.cast_sum, sum_smul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [bilinear_single rfl rfl]
    cases s.testBit (mode₃ a c) <;> simp
  have h2 : (color₃ c c v) s = N s * v s := by
    conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    simp only [h1, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hns; exact absurd (Finsupp.notMem_support_iff.mp hns) hs
  rw [hv.2 c c, ite_eq_left rfl, Finsupp.smul_apply, smul_eq_mul] at h2
  exact_mod_cast (mul_right_cancel₀ hs h2).symm

/-! ### The trace -/

/-- The state `s₀` is the only one with `k` quarks of each color in which all modes in `U` have the
occupation `β`. -/
def Forces (k : ℕ) (U : Finset ℕ) (β : Bool) (s₀ : ℕ) : Prop :=
  ∀ s < 2 ^ 18, (∀ c : Fin 3, ∑ a : Fin 6, cond (s.testBit (mode₃ a c)) 1 0 = k) →
    (∀ u ∈ U, s.testBit u = β) → s = s₀

theorem trace_rankOne {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (φ : V →ₗ[ℂ] ℂ) (u : V) : LinearMap.trace ℂ V (φ.smulRight u) = φ u := by
  have h : φ.smulRight u = LinearMap.toSpanSingleton ℂ V u ∘ₗ φ := by ext; simp
  rw [h, LinearMap.trace_comp_comm',
    LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.singleton Unit ℂ)]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

theorem trace_eq_of_forall {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (A : Module.End ℂ V) (φ : V →ₗ[ℂ] ℂ) (u : V) (h : ∀ v, A v = φ v • u) :
    LinearMap.trace ℂ V A = φ u := by
  rw [← trace_rankOne φ u]
  exact congrArg _ (LinearMap.ext h)

/-- The coefficient of a state. -/
noncomputable def coeffMap (k : ℕ) (c : ℂ) (s : ℕ) : siteStates₃ k →ₗ[ℂ] ℂ :=
  c • (Finsupp.lapply s ∘ₗ (siteStates₃ k).subtype)

theorem coeffMap_apply (k : ℕ) (c : ℂ) (s : ℕ) (v : siteStates₃ k) :
    coeffMap k c s v = c * v.1 s := rfl

/-- **The trace of a product of pion operators whose first factors leave one state.** The operators
in `l₂` act first; each of them lowers the number of modes in `U` with occupation `β`, and there
are as many as modes in `U`. -/
theorem trace_pionProduct₃ {k : ℕ} {U : Finset ℕ} {β : Bool} {s₀ : ℕ} (hF : Forces k U β s₀)
    (l₁ l₂ : List (Fin 6 × Fin 6)) (hl : ∀ p ∈ l₂, Lowers U β p) (hU : l₂.length = U.card) {c : ℤ}
    (h : isMultiple s₀ c (applyPions₃ (l₁ ++ l₂) [(s₀, 1)]) = true)
    (hmem : Finsupp.single s₀ (1 : ℂ) ∈ siteStates₃ k) :
    LinearMap.trace ℂ _ (pionProduct₃ k (l₁ ++ l₂)) = c := by
  have h1 : pionWord (l₁ ++ l₂) (Finsupp.single s₀ 1) = Finsupp.single s₀ (c : ℂ) := by
    rw [← toFock_of_isMultiple h, ← pionWord_toFock]; simp [toFock]
  have hw : pionWord (l₁ ++ l₂) = pionWord l₁ * pionWord l₂ := by simp [pionWord]
  refine (trace_eq_of_forall (V := siteStates₃ k) _ (coeffMap k c s₀)
    ⟨Finsupp.single s₀ 1, hmem⟩ fun v ↦ Subtype.ext ?_).trans ?_
  · rw [Submodule.coe_smul, coeffMap_apply]
    rw [pionProduct₃_apply]
    have h3 : pionWord l₂ (v.1 - v.1 s₀ • Finsupp.single s₀ 1) = 0 := by
      ext t
      by_contra ht
      obtain ⟨s, hs, hcount⟩ := pionWord_apply_ne_zero hl ht
      have hne : s ≠ s₀ := by rintro rfl; simp at hs
      have hv : v.1 s ≠ 0 := by simpa [Finsupp.single_apply, hne.symm] using hs
      refine hne (hF s ?_ (colorCount₃_eq v.2 hv) ?_)
      · by_contra hlt; exact hv (v.2.1 s (not_lt.mp hlt))
      · have h4 : (U.filter fun u ↦ s.testBit u = β).card = U.card :=
          le_antisymm (card_filter_le _ _) (by rw [hU] at hcount; unfold countIn at hcount; omega)
        exact card_filter_eq_iff.mp h4
    have h5 : pionWord l₂ v.1 = v.1 s₀ • pionWord l₂ (Finsupp.single s₀ 1) := by
      rw [map_sub, map_smul] at h3; exact sub_eq_zero.mp h3
    rw [hw, Module.End.mul_apply, h5, map_smul, ← Module.End.mul_apply, ← hw, h1]
    simp [mul_comm]
  · rw [coeffMap_apply]; simp

/-- An occupation number state in which every flavor label is empty or filled is a color singlet. -/
theorem single_mem {k s : ℕ} (hs : s < 2 ^ 18) (o : Fin 6 → Bool)
    (ho : ∀ a c, s.testBit (mode₃ a c) = o a) (hk : ∑ a, cond (o a) 1 0 = k) :
    Finsupp.single s (1 : ℂ) ∈ siteStates₃ k := by
  refine ⟨fun t ht ↦ ?_, fun c d ↦ ?_⟩
  · rw [Finsupp.single_apply, ite_eq_right]; omega
  · rw [color₃, LinearMap.sum_apply]
    simp only [bilinear_single (ho _ c) (ho _ d), mode₃_eq_iff, true_and]
    rw [← sum_smul]
    split_ifs with h
    · congr 1
      rw [← hk, Nat.cast_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      cases o a <;> simp [h]
    · simp [h]

end LGT.StrongCoupling
