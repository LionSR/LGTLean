/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrongCouplingQCD.NegativeWeight

/-!
# Three flavors: a negative weight without baryons

With three flavors a site has the six flavor labels `u, d, u', d', s, s'` (here `0, …, 5`) and 18
fermion modes. The color singlets with `k` quarks of each color have baryon number `k - 3`. The
exchange of pions made of `u` and `d` conserves the numbers of quarks with the labels `s` and `s'`
at every site.

For two flavors all weights are nonnegative if every site has baryon number zero
(`LGTLean/Models/StrongCouplingQCD/SignRule.lean`). For three flavors this fails: `strangeWeight_exchanges`
gives two sites, both with baryon number zero, and four exchanges with the weight `-160/9`. At the
first site the labels `s, s'` are empty, at the second site `s` is filled and `s'` is empty.

The reason is that a label which is empty or filled is a color singlet by itself. The states of a
site with such strange labels are the two-flavor states with `3` or `2` quarks of each color
(`trace_lightPionProduct`), so the example is that of `weight_exchanges`.

**Scope restriction (content of the sites):** the weight is summed over all hadron states of a site
with given numbers of quarks with the labels `s, s'`, not over these numbers. An example that is
negative after the sum over all hadron states is in
`LGTLean/Models/StrongCouplingQCD/ThreeFlavorsPlaquette.lean`. See
`docs/paper-gaps/strong_coupling_two_flavors.tex`.
-/

open Finset

namespace LGT.StrongCoupling

/-! ### The model of a site with three flavors -/

/-- The fermion mode of the flavor label `a` and the color `c`, for three flavors. -/
def mode₃ (a : Fin 6) (c : Fin 3) : ℕ := 3 * a.val + c.val

/-- The bilinear `E_{ab} = ∑_c ψ†_{ac} ψ_{bc}` for three flavors. For `a = b` it counts the quarks
with the label `a`. -/
noncomputable def pion₃ (a b : Fin 6) : Module.End ℂ Fock :=
  ∑ c, create (mode₃ a c) * annihilate (mode₃ b c)

/-- The generator `T_{cd} = ∑_a ψ†_{ac} ψ_{ad}` of the color group for three flavors. -/
noncomputable def color₃ (c d : Fin 3) : Module.End ℂ Fock :=
  ∑ a, create (mode₃ a c) * annihilate (mode₃ a d)

/-- **The hadron states of a site with three flavors** with `k` quarks of each color, `m` quarks
with the label `s` and `m'` quarks with the label `s'`. The baryon number is `k - 3`. -/
noncomputable def hadronStates₃ (k m m' : ℕ) : Submodule ℂ Fock where
  carrier := {v | (∀ s, 2 ^ 18 ≤ s → v s = 0) ∧
    (∀ c d, color₃ c d v = if c = d then (k : ℂ) • v else 0) ∧
    pion₃ 4 4 v = (m : ℂ) • v ∧ pion₃ 5 5 v = (m' : ℂ) • v}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨fun s hs ↦ by simp [h1 s hs, k1 s hs], fun c d ↦ ?_, ?_, ?_⟩
    · rw [map_add, h2, k2]
      split_ifs <;> simp
    · rw [map_add, h3, k3, smul_add]
    · rw [map_add, h4, k4, smul_add]
  smul_mem' := by
    rintro x v ⟨h1, h2, h3, h4⟩
    refine ⟨fun s hs ↦ by simp [h1 s hs], fun c d ↦ ?_, ?_, ?_⟩
    · rw [map_smul, h2]
      split_ifs
      · rw [smul_comm]
      · simp
    · rw [map_smul, h3, smul_comm]
    · rw [map_smul, h4, smul_comm]

/-- A flavor label of the light quarks as one of the six labels. -/
def light (a : Fin 4) : Fin 6 := a.castLE (by norm_num)

theorem pion₃_light (a b : Fin 4) : pion₃ (light a) (light b) = pion a b := rfl

theorem color₃_eq (c d : Fin 3) : color₃ c d = color c d +
    create (mode₃ 4 c) * annihilate (mode₃ 4 d) + create (mode₃ 5 c) * annihilate (mode₃ 5 d) := by
  rw [color₃, color, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

/-! ### Filling the strange labels -/

/-- The occupation of the modes of the strange labels which are both filled or empty. -/
def strangeModes (p q : Bool) : ℕ := (cond p (7 * 2 ^ 12) 0) + cond q (7 * 2 ^ 15) 0

/-- The map of the Fock space that changes the occupation of the modes in `t`. -/
noncomputable def flip (t : ℕ) : Fock →ₗ[ℂ] Fock := Finsupp.lmapDomain ℂ ℂ (· ^^^ t)

theorem flip_single (t s : ℕ) (x : ℂ) :
    flip t (Finsupp.single s x) = Finsupp.single (s ^^^ t) x := by
  simp [flip]

theorem flip_flip (t : ℕ) (v : Fock) : flip t (flip t v) = v := by
  have : flip t ∘ₗ flip t = LinearMap.id := by
    refine Finsupp.lhom_ext fun s c ↦ ?_
    simp [flip_single]
  exact LinearMap.congr_fun this v

theorem flip_apply (t : ℕ) (v : Fock) (s : ℕ) : flip t v s = v (s ^^^ t) := by
  have h : Function.Injective (· ^^^ t : ℕ → ℕ) := fun a b hab ↦ Nat.xor_left_inj.mp hab
  have h1 : flip t v ((s ^^^ t) ^^^ t) = v (s ^^^ t) := by
    rw [flip, Finsupp.lmapDomain_apply]
    exact Finsupp.mapDomain_apply_of_injective h v (s ^^^ t)
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
  exact h1

theorem testBit_strangeModes (p q : Bool) {m : ℕ} (hm : m < 12) :
    (strangeModes p q).testBit m = false := by
  revert m; revert p q; decide

theorem sgn_xor {t : ℕ} (s : ℕ) {m : ℕ} (h : ∀ n < m, t.testBit n = false) :
    sgn (s ^^^ t) m = sgn s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sgn, sgn, ih fun n hn ↦ h n (by omega), Nat.testBit_xor, h m (by omega), Bool.xor_false]

theorem flip_bilinear (p q : Bool) {m n : ℕ} (hm : m < 12) (hn : n < 12) (v : Fock) :
    (create m * annihilate n) (flip (strangeModes p q) v) =
      flip (strangeModes p q) ((create m * annihilate n) v) := by
  generalize ht : strangeModes p q = t
  have hb {j : ℕ} (hj : j < 12) : t.testBit j = false := ht ▸ testBit_strangeModes p q hj
  have hs (s : ℕ) {j : ℕ} (hj : j < 12) : sgn (s ^^^ t) j = sgn s j :=
    sgn_xor s fun i hi ↦ hb (hi.trans hj)
  have hc (s j : ℕ) : toggle (s ^^^ t) j = toggle s j ^^^ t := by
    simp only [toggle, Nat.xor_assoc, Nat.xor_comm t]
  have : (create m * annihilate n) ∘ₗ flip t = flip t ∘ₗ (create m * annihilate n) := by
    refine Finsupp.lhom_ext fun s c ↦ ?_
    simp only [LinearMap.comp_apply, flip_single, Module.End.mul_apply, annihilate_single,
      Nat.testBit_xor, hb hn, Bool.xor_false, hs _ hn, hc]
    split_ifs
    · simp only [create_single, Nat.testBit_xor, hb hm, Bool.xor_false, hs _ hm, hc]
      split_ifs
      · simp
      · rw [flip_single]
    · simp
  exact LinearMap.congr_fun this v

theorem flip_pion (p q : Bool) (a b : Fin 4) (v : Fock) :
    pion a b (flip (strangeModes p q) v) = flip (strangeModes p q) (pion a b v) := by
  simp only [pion, LinearMap.sum_apply, map_sum]
  exact sum_congr rfl fun c _ ↦ flip_bilinear p q (mode_lt a c) (mode_lt b c) v

theorem flip_color (p q : Bool) (c d : Fin 3) (v : Fock) :
    color c d (flip (strangeModes p q) v) = flip (strangeModes p q) (color c d v) := by
  simp only [color, LinearMap.sum_apply, map_sum]
  exact sum_congr rfl fun a _ ↦ flip_bilinear p q (mode_lt a c) (mode_lt a d) v

/-! ### Labels that are empty or filled -/

/-- A bilinear on a state with equal occupation `p` of its modes. -/
theorem bilinear_single {m n s : ℕ} {p : Bool} (hm : s.testBit m = p) (hn : s.testBit n = p)
    (x : ℂ) : (create m * annihilate n) (Finsupp.single s x) =
      (if m = n ∧ p = true then (1 : ℂ) else 0) • Finsupp.single s x := by
  rw [Module.End.mul_apply, annihilate_single, hn]
  cases p
  · simp
  · by_cases h : m = n
    · subst h
      simp [create_single, testBit_toggle, hm, toggle_toggle, sgn_toggle, mul_assoc,
        sgn_cast_mul_self]
    · simp [create_single, testBit_toggle, hm, h, Ne.symm h]

theorem bilinear_apply {m n : ℕ} {p : Bool} {v : Fock}
    (h : ∀ s, v s ≠ 0 → s.testBit m = p ∧ s.testBit n = p) :
    (create m * annihilate n) v = (if m = n ∧ p = true then (1 : ℂ) else 0) • v := by
  conv_lhs => rw [← Finsupp.sum_single v]
  conv_rhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, smul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  have := h s (Finsupp.mem_support_iff.mp hs)
  exact bilinear_single this.1 this.2 _

/-- If a state has `0` or `3` quarks with the label `a`, then the label is empty or filled in every
occupation number state that occurs in it. -/
theorem testBit_of_pion₃ {a : Fin 6} {p : Bool} {v : Fock}
    (h : pion₃ a a v = ((cond p 3 0 : ℕ) : ℂ) • v) {s : ℕ} (hs : v s ≠ 0) (c : Fin 3) :
    s.testBit (mode₃ a c) = p := by
  let N (s : ℕ) : ℕ := ∑ c, cond (s.testBit (mode₃ a c)) 1 0
  have h1 (s : ℕ) (x : ℂ) : pion₃ a a (Finsupp.single s x) = (N s : ℂ) • Finsupp.single s x := by
    rw [pion₃, LinearMap.sum_apply, Nat.cast_sum, sum_smul]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [bilinear_single rfl rfl]
    cases s.testBit (mode₃ a c) <;> simp
  have h2 : (pion₃ a a v) s = N s * v s := by
    conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    simp only [h1, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hns; exact absurd (Finsupp.notMem_support_iff.mp hns) hs
  rw [h, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : N s = cond p 3 0 := by exact_mod_cast (mul_right_cancel₀ hs h2).symm
  simp only [N, Fin.sum_univ_three] at h3
  revert h3
  fin_cases c <;> cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    cases s.testBit (mode₃ a 0) <;> cases s.testBit (mode₃ a 1) <;>
    cases s.testBit (mode₃ a 2) <;> simp

/-! ### The identification with two flavors -/

section Identification

variable {k : ℕ} {p q : Bool}

theorem color₃_apply {v : Fock} (h4 : ∀ s, v s ≠ 0 → ∀ c, s.testBit (mode₃ 4 c) = p)
    (h5 : ∀ s, v s ≠ 0 → ∀ c, s.testBit (mode₃ 5 c) = q) (c d : Fin 3) :
    color₃ c d v = color c d v + if c = d then ((p.toNat + q.toNat : ℕ) : ℂ) • v else 0 := by
  rw [color₃_eq, LinearMap.add_apply, LinearMap.add_apply,
    bilinear_apply fun s hs ↦ ⟨h4 s hs c, h4 s hs d⟩,
    bilinear_apply fun s hs ↦ ⟨h5 s hs c, h5 s hs d⟩, add_assoc, ← add_smul]
  have e (a : Fin 6) : mode₃ a c = mode₃ a d ↔ c = d := by simp [mode₃, Fin.ext_iff]
  simp only [e]
  congr 1
  by_cases h : c = d <;> cases p <;> cases q <;> simp [h, one_add_one_eq_two, ofNat_smul_eq_nsmul]

theorem testBit_flip {s : ℕ} (hs : s < 4096) (c : Fin 3) :
    (s ^^^ strangeModes p q).testBit (mode₃ 4 c) = p ∧
      (s ^^^ strangeModes p q).testBit (mode₃ 5 c) = q := by
  have h (m : ℕ) (hm : 12 ≤ m) : s.testBit m = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (n := 2) (by norm_num) hm))
  rw [Nat.testBit_xor, Nat.testBit_xor, h _ (by simp [mode₃]), h _ (by simp [mode₃]; omega)]
  revert c p q; decide

theorem flip_mem {v : Fock} (hv : v ∈ hadronStates k) : flip (strangeModes p q) v ∈
    hadronStates₃ (k + p.toNat + q.toNat) (cond p 3 0) (cond q 3 0) := by
  have hsupp (s : ℕ) (hs : flip (strangeModes p q) v s ≠ 0) (c : Fin 3) :
      s.testBit (mode₃ 4 c) = p ∧ s.testBit (mode₃ 5 c) = q := by
    rw [flip_apply] at hs
    have hlt : s ^^^ strangeModes p q < 4096 := by
      by_contra h
      exact hs (hv.1 _ (not_lt.mp h))
    have := testBit_flip (p := p) (q := q) hlt c
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  refine ⟨fun s hs ↦ ?_, fun c d ↦ ?_, ?_, ?_⟩
  · rw [flip_apply]
    refine hv.1 _ ?_
    by_contra h
    have h1 : s ^^^ strangeModes p q < 2 ^ 18 := by omega
    have h2 : strangeModes p q < 2 ^ 18 := by cases p <;> cases q <;> decide
    have h3 := Nat.xor_lt_two_pow h1 h2
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h3
    omega
  · rw [color₃_apply (fun s hs c ↦ (hsupp s hs c).1) (fun s hs c ↦ (hsupp s hs c).2), flip_color,
      hv.2]
    split_ifs
    · rw [map_smul, ← add_smul]; push_cast; ring_nf
    · simp
  · rw [pion₃, LinearMap.sum_apply]
    simp only [bilinear_apply fun s hs ↦ ⟨(hsupp s hs _).1, (hsupp s hs _).1⟩]
    cases p <;> simp [← Nat.cast_smul_eq_nsmul ℂ]
  · rw [pion₃, LinearMap.sum_apply]
    simp only [bilinear_apply fun s hs ↦ ⟨(hsupp s hs _).2, (hsupp s hs _).2⟩]
    cases q <;> simp [← Nat.cast_smul_eq_nsmul ℂ]

theorem mem_of_flip {v : Fock}
    (hv : v ∈ hadronStates₃ (k + p.toNat + q.toNat) (cond p 3 0) (cond q 3 0)) :
    flip (strangeModes p q) v ∈ hadronStates k := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have b4 (s : ℕ) (hs : v s ≠ 0) (c : Fin 3) := testBit_of_pion₃ h3 hs c
  have b5 (s : ℕ) (hs : v s ≠ 0) (c : Fin 3) := testBit_of_pion₃ h4 hs c
  refine ⟨fun s hs ↦ ?_, fun c d ↦ ?_⟩
  · rw [flip_apply]
    by_contra hne
    have hlt : s ^^^ strangeModes p q < 2 ^ 18 := by
      by_contra h
      exact hne (h1 _ (not_lt.mp h))
    refine absurd hs (not_le.mpr ?_)
    refine Nat.lt_pow_two_of_testBit (n := 12) s fun i hi ↦ ?_
    by_cases h18 : 18 ≤ i
    · have h2 : strangeModes p q < 2 ^ 18 := by cases p <;> cases q <;> decide
      have h3 := Nat.xor_lt_two_pow hlt h2
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h3
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) h18))
    · have e4 := b4 _ hne
      have e5 := b5 _ hne
      simp only [Nat.testBit_xor] at e4 e5
      have hz (c : Fin 3) := testBit_flip (p := p) (q := q) (s := 0) (by norm_num) c
      simp only [Nat.zero_xor] at hz
      have h4' (c : Fin 3) : s.testBit (mode₃ 4 c) = false := by
        have := e4 c; rw [(hz c).1] at this
        revert this; cases s.testBit (mode₃ 4 c) <;> cases p <;> simp
      have h5' (c : Fin 3) : s.testBit (mode₃ 5 c) = false := by
        have := e5 c; rw [(hz c).2] at this
        revert this; cases s.testBit (mode₃ 5 c) <;> cases q <;> simp
      have : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h4' 0, h4' 1, h4' 2, h5' 0, h5' 1, h5' 2]
  · have h := h2 c d
    rw [color₃_apply b4 b5] at h
    have h' : color c d v = if c = d then (k : ℂ) • v else 0 := by
      split_ifs at h ⊢
      · rw [eq_sub_of_add_eq h, ← sub_smul]; push_cast; ring_nf
      · simpa using h
    rw [flip_color, h']
    split_ifs <;> simp

/-- The states of a site with three flavors whose strange labels are empty or filled are the states
of a site with two flavors. -/
noncomputable def twoFlavorEquiv (k : ℕ) (p q : Bool) : hadronStates k ≃ₗ[ℂ]
    hadronStates₃ (k + p.toNat + q.toNat) (cond p 3 0) (cond q 3 0) where
  toFun v := ⟨flip (strangeModes p q) v, flip_mem v.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun v := ⟨flip (strangeModes p q) v, mem_of_flip v.2⟩
  left_inv _ := Subtype.ext (flip_flip _ _)
  right_inv _ := Subtype.ext (flip_flip _ _)

end Identification

/-! ### Traces and weights -/

/-- The pion operators of the light quarks commute with the bilinears of the strange quarks. -/
theorem pion_mul_bilinear (a b : Fin 4) {m n : ℕ} (hm : 12 ≤ m) (hn : 12 ≤ n) :
    pion a b * (create m * annihilate n) = create m * annihilate n * pion a b := by
  rw [pion, sum_mul, mul_sum]
  refine sum_congr rfl fun c _ ↦ sub_eq_zero.mp ?_
  have h1 : mode b c ≠ m := by have := mode_lt b c; omega
  have h2 : n ≠ mode a c := by have := mode_lt a c; omega
  rw [commutator_bilinear, ite_eq_right h1, ite_eq_right h2]
  exact sub_self (0 : Module.End ℂ Fock)

theorem pion_apply_eq_zero (a b : Fin 4) {v : Fock} (hv : ∀ s, 2 ^ 18 ≤ s → v s = 0) :
    ∀ s, 2 ^ 18 ≤ s → pion a b v s = 0 := by
  intro s hs
  rw [pion, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun c _ ↦ ?_
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun t ht ↦ ?_
  have ht' : t < 2 ^ 18 := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ht) (hv t (not_lt.mp h))
  have hl {t m : ℕ} (ht : t < 2 ^ 18) (hm : m < 12) : toggle t m < 2 ^ 18 :=
    Nat.xor_lt_two_pow ht (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [Module.End.mul_apply, annihilate_single]
  split_ifs
  · rw [create_single]
    split_ifs
    · simp
    · rw [Finsupp.single_apply, ite_eq_right]
      have := hl (hl ht' (mode_lt b c)) (mode_lt a c)
      omega
  · simp

theorem pion_mem₃ {k m m' : ℕ} (a b : Fin 4) {v : Fock} (hv : v ∈ hadronStates₃ k m m') :
    pion a b v ∈ hadronStates₃ k m m' := by
  have hs (A : Module.End ℂ Fock) (hA : pion a b * A = A * pion a b) :
      A (pion a b v) = pion a b (A v) := (LinearMap.congr_fun hA v).symm
  have hle (a : Fin 6) (ha : 4 ≤ a) (c : Fin 3) : 12 ≤ mode₃ a c := by
    have : 4 ≤ a.val := ha
    unfold mode₃; omega
  have hn (a' : Fin 6) (ha : 4 ≤ a') : pion a b * pion₃ a' a' = pion₃ a' a' * pion a b := by
    rw [pion₃, mul_sum, sum_mul]
    exact sum_congr rfl fun c _ ↦ pion_mul_bilinear a b (hle a' ha c) (hle a' ha c)
  refine ⟨pion_apply_eq_zero a b hv.1, fun c d ↦ ?_, ?_, ?_⟩
  · have hc : pion a b * color₃ c d = color₃ c d * pion a b := by
      rw [color₃_eq, mul_add, mul_add, add_mul, add_mul, pion_mul_color,
        pion_mul_bilinear a b (hle 4 (by decide) c) (hle 4 (by decide) d),
        pion_mul_bilinear a b (hle 5 (by decide) c) (hle 5 (by decide) d)]
    rw [hs _ hc, hv.2.1]
    split_ifs <;> simp
  · rw [hs _ (hn 4 (by decide)), hv.2.2.1, map_smul]
  · rw [hs _ (hn 5 (by decide)), hv.2.2.2, map_smul]

/-- The operator `E_{ab}` of two light labels on the hadron states of a site with three flavors. -/
noncomputable def lightPion (k m m' : ℕ) (a b : Fin 4) : Module.End ℂ (hadronStates₃ k m m') :=
  (pion₃ (light a) (light b)).restrict fun _ hv ↦ pion_mem₃ a b hv

/-- The product of the operators `E_{ab}` of a list. The last entry of the list acts first. -/
noncomputable def lightPionProduct (k m m' : ℕ) (l : List (Fin 4 × Fin 4)) :
    Module.End ℂ (hadronStates₃ k m m') :=
  (l.map fun p ↦ lightPion k m m' p.1 p.2).prod

theorem trace_conj_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (e : V ≃ₗ[ℂ] W) :
    LinearMap.trace ℂ W (e.conj A) = LinearMap.trace ℂ V A :=
  LinearMap.trace_conj' A e

/-- **The traces for three flavors** are traces for two flavors if the strange labels are empty or
filled. -/
theorem trace_lightPionProduct (k : ℕ) (p q : Bool) (l : List (Fin 4 × Fin 4)) :
    LinearMap.trace ℂ _
        (lightPionProduct (k + p.toNat + q.toNat) (cond p 3 0) (cond q 3 0) l) =
      LinearMap.trace ℂ _ (pionProduct k l) := by
  have h : lightPionProduct (k + p.toNat + q.toNat) (cond p 3 0) (cond q 3 0) l =
      (twoFlavorEquiv k p q).conj (pionProduct k l) := by
    induction l with
    | nil => simp [lightPionProduct, pionProduct, Module.End.one_eq_id]
    | cons e l ih =>
      have h1 : pionProduct k (e :: l) = pionOn k e.1 e.2 * pionProduct k l := by
        simp [pionProduct]
      have h2 : lightPionProduct (k + p.toNat + q.toNat) (cond p 3 0) (cond q 3 0) (e :: l) =
          lightPion _ _ _ e.1 e.2 * lightPionProduct _ _ _ l := by simp [lightPionProduct]
      rw [h1, h2, ih]
      refine Eq.trans ?_ (LinearEquiv.conj_comp _ _ _).symm
      refine congrArg (· * _) ?_
      refine LinearMap.ext fun v ↦ Subtype.ext ?_
      change pion e.1 e.2 v.1 = flip (strangeModes p q) (pion e.1 e.2 (flip (strangeModes p q) v.1))
      rw [flip_pion, flip_flip]
  rw [h]
  exact trace_conj_equiv (V := hadronStates k)
    (W := hadronStates₃ (k + p.toNat + q.toNat) (cond p 3 0) (cond q 3 0)) (pionProduct k l)
    (twoFlavorEquiv k p q)

/-- **The weight of a configuration with three flavors** in which light pions are exchanged. The
site `x` has the baryon number `k x - 3` and `m x`, `m' x` quarks with the labels `s, s'`. As in
`weight`, the last exchange of the list is the first in time, and the operators are `E / √3`. -/
noncomputable def strangeWeight {V : Type*} [Fintype V] [DecidableEq V] (k m m' : V → ℕ)
    (l : List (Exchange V)) : ℂ :=
  (3 : ℂ)⁻¹ ^ l.length *
    ∏ x, LinearMap.trace ℂ _ (lightPionProduct (k x) (m x) (m' x) (localOperators l x))

/-- **A negative weight without baryons for three flavors.** Both sites have baryon number zero. The
strange labels are empty at the first site; at the second site `s` is filled and `s'` is empty. -/
theorem strangeWeight_exchanges :
    strangeWeight ![3, 3] ![0, 3] ![0, 0] exchanges = -(160 / 9) := by
  rw [← weight_exchanges, strangeWeight, weight, Fin.prod_univ_two, Fin.prod_univ_two]
  have h0 := trace_lightPionProduct 3 false false (localOperators exchanges 0)
  have h1 := trace_lightPionProduct 2 true false (localOperators exchanges 1)
  exact congrArg _ (congrArg₂ (· * ·) h0 h1)

/-- **The sign depends on the strange quarks.** At baryon number zero the same product of four light
pion operators has the trace `36` or `-40`, according to the number of quarks with the label `s`. So
no signs attached to the operators make all traces nonnegative. -/
theorem trace_lightPionProduct_sign :
    LinearMap.trace ℂ _ (lightPionProduct 3 0 0 (localOperators exchanges 0)) = 36 ∧
      LinearMap.trace ℂ _ (lightPionProduct 3 3 0 (localOperators exchanges 0)) = -40 := by
  refine ⟨(trace_lightPionProduct 3 false false _).trans ((trace_first 3).trans ?_),
    (trace_lightPionProduct 2 true false _).trans ((trace_first 2).trans ?_)⟩ <;>
  norm_num [firstTraces]

end LGT.StrongCoupling
