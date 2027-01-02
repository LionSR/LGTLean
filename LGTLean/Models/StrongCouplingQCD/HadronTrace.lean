/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrongCouplingQCD.HadronStates

/-!
# Traces over the hadron states of a site

The trace of a product of pion operators over the color singlets with `k` quarks of each color is a
finite sum of integers divided by `1152` (`trace_pionProduct`). The proof uses the vectors
`singletVector s`, the images of the occupation number states under `1152` times the projector on
the singlets. That these vectors are singlets is checked by the kernel, for the 64, 216 and 64
neutral states with `k = 1, 2, 3` (`isSinglet_one`, `isSinglet_two`, `isSinglet_three`).
-/

open Finset

namespace LGT.StrongCoupling

theorem isSinglet_one : ∀ s ∈ neutralStates 1, isSinglet 1 (singletVector s) = true := by
  rw [← List.all_eq_true]; decide +kernel

theorem isSinglet_two : ∀ s ∈ neutralStates 2, isSinglet 2 (singletVector s) = true := by
  rw [← List.all_eq_true]; decide +kernel

theorem isSinglet_three : ∀ s ∈ neutralStates 3, isSinglet 3 (singletVector s) = true := by
  rw [← List.all_eq_true]; decide +kernel

theorem nodup_neutralStates (k : ℕ) : (neutralStates k).Nodup := List.nodup_range.filter _

theorem mem_neutralStates {k s : ℕ} (h : isNeutral k s = true) : s ∈ neutralStates k := by
  refine List.mem_filter.mpr ⟨?_, h⟩
  by_contra hlt
  have : Nat.blt s 4096 = false := by
    rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; simpa using hlt
  simp [isNeutral, this] at h

attribute [local irreducible] neutralStates singletVector

/-! ### The neutral states -/

theorem color_self_single (c : Fin 3) (s : ℕ) (x : ℂ) :
    color c c (Finsupp.single s x) = (colorCount s c : ℂ) • Finsupp.single s x := by
  have h (m : ℕ) : (create m * annihilate m) (Finsupp.single s x) =
      ((cond (occ s m) 1 0 : ℕ) : ℂ) • Finsupp.single s x := by
    rw [Module.End.mul_apply, annihilate_single, occ_eq]
    cases h : s.testBit m
    · simp
    · simp [create_single, testBit_toggle, h, toggle_toggle, sgn_toggle, mul_assoc,
        sgn_cast_mul_self]
  rw [color, LinearMap.sum_apply]
  simp only [h, ← sum_smul]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  simp only [Fin.sum_univ_four, mode, colorCount]
  simp [add_assoc]

/-- A hadron state is a combination of neutral states. -/
theorem apply_eq_zero {k : ℕ} {v : Fock} (hv : v ∈ hadronStates k) {s : ℕ}
    (hs : isNeutral k s = false) : v s = 0 := by
  by_cases h : 4096 ≤ s
  · exact hv.1 s h
  have hc (c : Fin 3) : ((colorCount s c : ℂ) - k) * v s = 0 := by
    have h1 := congrArg (fun w : Fock ↦ w s) (hv.2 c c)
    simp only [ite_true] at h1
    have h2 : (color c c v) s = colorCount s c * v s := by
      conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      simp only [color_self_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hb; simp [hb]
      · intro hns; simp [Finsupp.notMem_support_iff.mp hns]
    rw [h2] at h1
    rw [sub_mul, h1]; simp
  by_contra hne
  have hk (c : Fin 3) : colorCount s c = k := by
    have h3 := (mul_eq_zero.mp (hc c)).resolve_right hne
    exact_mod_cast sub_eq_zero.mp h3
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have hlt : Nat.blt s 4096 = true := Nat.blt_eq.mpr (not_le.mp h)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  simp [isNeutral, hlt, h0, h1, h2] at hs

/-- The coefficient of a state. -/
def coeff (s : ℕ) (v : List (ℕ × ℤ)) : ℤ :=
  List.rec 0 (fun p _ ih ↦ cond (Nat.beq p.1 s) (Int.add p.2 ih) ih) v

theorem toFock_apply (v : List (ℕ × ℤ)) (s : ℕ) : toFock v s = coeff s v := by
  induction v with
  | nil => simp [toFock, coeff]
  | cons p v ih =>
    have h1 : coeff s (p :: v) = cond (Nat.beq p.1 s) (p.2 + coeff s v) (coeff s v) := rfl
    rw [toFock_cons, Finsupp.add_apply, ih, h1, Finsupp.single_apply]
    cases h : Nat.beq p.1 s
    · have : p.1 ≠ s := fun h' ↦ by rw [h', Nat.beq_refl] at h; exact Bool.noConfusion h
      simp [this]
    · simp [Nat.eq_of_beq_eq_true h]

theorem toFock_eq_zero {v : List (ℕ × ℤ)} (h : vanishes v = true) : toFock v = 0 := by
  induction v with
  | nil => simp [toFock]
  | cons p v ih =>
    change cond (Nat.beq p.2.natAbs 0) (vanishes v) false = true at h
    cases h1 : Nat.beq p.2.natAbs 0
    · rw [h1] at h; exact absurd h (by simp)
    · rw [h1] at h
      have h2 : p.2 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h1)
      rw [toFock_cons, ih h, h2]; simp

/-- A vector that passes the check is a hadron state. -/
theorem toFock_mem {k : ℕ} {v : List (ℕ × ℤ)} (h : isSinglet k v = true) :
    toFock v ∈ hadronStates k := by
  rw [isSinglet, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hcount (s : ℕ) (hs : isNeutral k s = true) : s < 4096 ∧ ∀ c : Fin 3, colorCount s c = k := by
    unfold isNeutral at hs
    cases e0 : Nat.blt s 4096 <;> rw [e0] at hs
    · simp at hs
    cases e1 : Nat.beq (colorCount s 0) k <;> rw [e1] at hs
    · simp at hs
    cases e2 : Nat.beq (colorCount s 1) k <;> rw [e2] at hs
    · simp at hs
    refine ⟨Nat.blt_eq.mp e0, fun c ↦ ?_⟩
    fin_cases c
    · exact Nat.eq_of_beq_eq_true e1
    · exact Nat.eq_of_beq_eq_true e2
    · exact Nat.eq_of_beq_eq_true hs
  refine ⟨fun s hs ↦ ?_, fun c d ↦ ?_⟩
  · clear h2
    induction v with
    | nil => simp [toFock]
    | cons p v ih =>
      rw [toFock_cons, Finsupp.add_apply, ih fun q hq ↦ h1 q (List.mem_cons_of_mem _ hq),
        Finsupp.single_apply, ite_eq_right, add_zero]
      have := (hcount p.1 (h1 p List.mem_cons_self)).1
      omega
  · split_ifs with hcd
    · subst hcd
      clear h2
      induction v with
      | nil => simp [toFock]
      | cons p v ih =>
        rw [toFock_cons, map_add, ih fun q hq ↦ h1 q (List.mem_cons_of_mem _ hq),
          color_self_single, (hcount p.1 (h1 p List.mem_cons_self)).2 c, smul_add]
    · have h3 : (colorList d c, colorList c d) ∈ generatorTable := by
        rw [generatorTable_eq]
        refine List.mem_map.mpr ⟨(c, d), ?_, rfl⟩
        revert hcd; revert c d; decide
      have h4 := toFock_eq_zero (h2 _ h3)
      rw [toFock_addBilinear, bilinear_colorList] at h4
      simpa [toFock] using h4

/-! ### The trace -/

/-- The image of a hadron state under the projector. -/
theorem sum_smul_singletVector {k : ℕ} {v : Fock} (hv : v ∈ hadronStates k) :
    ∑ s ∈ (neutralStates k).toFinset, v s • toFock (singletVector s) = (1152 : ℂ) • v := by
  have h1 (s : ℕ) : toFock (singletVector s) =
      (casimirOp 6 * casimirOp 12 * casimirOp 16) (Finsupp.single s 1) := by
    unfold singletVector
    rw [toFock_casimirStep, toFock_casimirStep, toFock_casimirStep]
    simp [toFock]
  have h2 : ∑ s ∈ (neutralStates k).toFinset, v s • Finsupp.single s (1 : ℂ) = v := by
    ext t
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq']
    split_ifs with h
    · rfl
    · refine (apply_eq_zero hv ?_).symm
      by_contra hne
      exact h (List.mem_toFinset.mpr (mem_neutralStates (by simpa using hne)))
  simp only [h1, ← map_smul, ← map_sum]
  rw [h2, Module.End.mul_apply, Module.End.mul_apply, casimirOp_apply hv, map_smul,
    casimirOp_apply hv, map_smul, map_smul, casimirOp_apply hv, smul_smul, smul_smul]
  norm_num

instance (k : ℕ) : Module.Finite ℂ (hadronStates k) := by
  let j : hadronStates k →ₗ[ℂ] (Fin 4096 → ℂ) :=
    { toFun := fun v s ↦ v.1 s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective j fun v w h ↦ Subtype.ext (Finsupp.ext fun s ↦ ?_)
  by_cases hs : s < 4096
  · exact congrFun h ⟨s, hs⟩
  · rw [v.2.1 s (not_lt.mp hs), w.2.1 s (not_lt.mp hs)]

/-- The trace of an operator on a retract of another space. -/
theorem trace_retract {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (A : V →ₗ[ℂ] V) (j : V →ₗ[ℂ] W)
    (q : W →ₗ[ℂ] V) (h : q ∘ₗ j = LinearMap.id) :
    LinearMap.trace ℂ V A = LinearMap.trace ℂ W (j ∘ₗ (A ∘ₗ q)) := by
  rw [← LinearMap.trace_comp_comm', LinearMap.comp_assoc, h, LinearMap.comp_id]

/-- **The trace over the hadron states** as a sum over the neutral occupation number states. -/
theorem trace_eq {k : ℕ} (hk : ∀ s ∈ neutralStates k, isSinglet k (singletVector s) = true)
    (A : Module.End ℂ Fock) (hA : ∀ v ∈ hadronStates k, A v ∈ hadronStates k) :
    LinearMap.trace ℂ (hadronStates k) (A.restrict hA) =
      (1152 : ℂ)⁻¹ * ∑ s ∈ (neutralStates k).toFinset, A (toFock (singletVector s)) s := by
  let Ω := (neutralStates k).toFinset
  let u (s : Ω) : hadronStates k :=
    ⟨toFock (singletVector s), toFock_mem (hk s (List.mem_toFinset.mp s.2))⟩
  let j : hadronStates k →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun v s ↦ v.1 s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let q : (Ω → ℂ) →ₗ[ℂ] hadronStates k := (1152 : ℂ)⁻¹ • Fintype.linearCombination ℂ u
  have hqj : q ∘ₗ j = LinearMap.id := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    have h := sum_smul_singletVector v.2
    change ((1152 : ℂ)⁻¹ • ∑ s : Ω, v.1 s • u s : hadronStates k).1 = v.1
    rw [Submodule.coe_smul, Submodule.coe_sum]
    change (1152 : ℂ)⁻¹ • ∑ s : Ω, v.1 s • toFock (singletVector s) = v.1
    rw [sum_coe_sort Ω fun s ↦ v.1 s • toFock (singletVector s), h, smul_smul]
    norm_num
  have hret := trace_retract (V := hadronStates k) (W := Ω → ℂ) (A.restrict hA) j q hqj
  calc LinearMap.trace ℂ (hadronStates k) (A.restrict hA)
      = LinearMap.trace ℂ _ (j ∘ₗ (A.restrict hA ∘ₗ q)) := hret
    _ = _ := by
        rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Ω), Matrix.trace, mul_sum,
          ← sum_coe_sort Ω]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
        simp only [Pi.basisFun_apply, Pi.basisFun_repr]
        have h3 : q (Pi.single s 1) = (1152 : ℂ)⁻¹ • u s := by
          change (1152 : ℂ)⁻¹ • Fintype.linearCombination ℂ u (Pi.single s 1) = _
          rw [Fintype.linearCombination_apply_single, one_smul]
        rw [LinearMap.comp_apply, LinearMap.comp_apply, h3, map_smul, map_smul]
        rfl

/-- The product of the pion operators `E_{ab}` of a list, as an operator on the hadron states. The
last entry of the list acts first. -/
noncomputable def pionProduct (k : ℕ) (l : List (Fin 4 × Fin 4)) : Module.End ℂ (hadronStates k) :=
  (l.map fun p ↦ pionOn k p.1 p.2).prod

/-- The image of a vector under the pion operators of a list. -/
def applyPions (l : List (Fin 4 × Fin 4)) (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  List.rec v (fun p _ ih ↦ addBilinear (pionList p.1 p.2) 1 ih []) l

/-- The sum of the diagonal coefficients, `1152` times the trace. -/
def traceSum (k : ℕ) (l : List (Fin 4 × Fin 4)) : ℤ :=
  ((neutralStates k).map fun s ↦ coeff s (applyPions l (singletVector s))).sum

theorem sum_cast_toFinset {l : List ℕ} (hl : l.Nodup) (f : ℕ → ℤ) :
    ∑ s ∈ l.toFinset, (f s : ℂ) = ((l.map f).sum : ℤ) := by
  rw [← Int.cast_sum, List.sum_toFinset f hl]

theorem pionProduct_apply (k : ℕ) (l : List (Fin 4 × Fin 4)) (v : hadronStates k) :
    (pionProduct k l v : Fock) = (l.map fun p ↦ pion p.1 p.2).prod v := by
  induction l with
  | nil => simp [pionProduct]
  | cons p l ih =>
    have h : pionProduct k (p :: l) = pionOn k p.1 p.2 * pionProduct k l := by
      simp [pionProduct]
    rw [h, List.map_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply, ← ih]
    rfl

theorem prod_pion_toFock (l : List (Fin 4 × Fin 4)) (v : List (ℕ × ℤ)) :
    (l.map fun p ↦ pion p.1 p.2).prod (toFock v) = toFock (applyPions l v) := by
  induction l with
  | nil => simp [applyPions]
  | cons p l ih =>
    have h : applyPions (p :: l) v = addBilinear (pionList p.1 p.2) 1 (applyPions l v) [] := rfl
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, h, toFock_addBilinear,
      bilinear_pionList]
    simp [toFock]

/-- **The trace of a product of pion operators** over the hadron states. -/
theorem trace_pionProduct {k : ℕ}
    (hk : ∀ s ∈ neutralStates k, isSinglet k (singletVector s) = true) (l : List (Fin 4 × Fin 4)) :
    LinearMap.trace ℂ _ (pionProduct k l) = (1152 : ℂ)⁻¹ * traceSum k l := by
  let A : Module.End ℂ Fock := (l.map fun p ↦ pion p.1 p.2).prod
  have hA : ∀ v ∈ hadronStates k, A v ∈ hadronStates k := by
    intro v hv
    rw [← pionProduct_apply k l ⟨v, hv⟩]
    exact Subtype.property _
  have h1 : pionProduct k l = A.restrict hA := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    rw [LinearMap.coe_restrict_apply]
    exact pionProduct_apply k l v
  have h2 (v : List (ℕ × ℤ)) : A (toFock v) = toFock (applyPions l v) := prod_pion_toFock l v
  rw [h1, trace_eq hk A hA, traceSum]
  congr 1
  simp only [h2, toFock_apply]
  have hn := nodup_neutralStates k
  generalize neutralStates k = L at hn ⊢
  exact sum_cast_toFinset hn fun s ↦ coeff s (applyPions l (singletVector s))

end LGT.StrongCoupling
