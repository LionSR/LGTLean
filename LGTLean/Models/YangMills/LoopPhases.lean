/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CenterGroundState
import LGTLean.Reduction.ConnectedLinks
import LGTLean.Reduction.ResolventForms

/-!
# Selection by the centre in the two-loop resolvent

A central translation preserves the energy of each link. It follows that
matrix elements of the reduced electric resolvent can be nonzero only between
states with equal central phases. For two pairs, one test for each of the
participating loops distinguishes all pairs except opposite circuits of one
loop, provided the fourth power of the phase is different from one.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

section Pairs

variable {P : Type*} [DecidableEq P]

/-- The phase of an oriented label in the test at `p`. -/
def testPhase (p : P) (z : ℂˣ) (i : P × Bool) : ℂˣ :=
  if i.1 = p then (if i.2 then z⁻¹ else z) else 1

/-- Reversal acts on the orientation only. -/
def flipLoop (i : P × Bool) : P × Bool := (i.1, !i.2)

omit [DecidableEq P] in
@[simp] theorem flipLoop_flipLoop (i : P × Bool) : flipLoop (flipLoop i) = i := by
  simp [flipLoop]

omit [DecidableEq P] in
@[simp] theorem flipLoop_ne (i : P × Bool) : flipLoop i ≠ i := by
  obtain ⟨p, s⟩ := i
  cases s <;> simp [flipLoop]

private theorem phase_nontrivial {z : ℂˣ} (hz : z ^ 2 ≠ 1) (i : P × Bool) :
    testPhase i.1 z i ≠ 1 := by
  have h : z ≠ 1 := fun e ↦ hz (by rw [e, one_pow])
  cases he : i.2 <;> simp [testPhase, h, he]

private theorem phase_injective {z : ℂˣ} (hz : z ^ 2 ≠ 1) {i j : P × Bool}
    (h : i.1 = j.1) (he : testPhase i.1 z i = testPhase i.1 z j) : i = j := by
  have hn : z⁻¹ ≠ z := fun e ↦ hz (by
    rw [sq]
    exact (congrArg (z * ·) e.symm).trans (mul_inv_cancel _))
  apply Prod.ext h
  cases h₁ : i.2 <;> cases h₂ : j.2 <;> simp [testPhase, h, h₁, h₂, hn, Ne.symm hn] at he ⊢

private theorem eq_of_testPhase_mul {i r j u : P × Bool}
    (h : ∀ p : P, ∃ z : ℂˣ, z ^ 2 ≠ 1 ∧
      testPhase p z i * testPhase p z r = testPhase p z j * testPhase p z u)
    (hi : i.1 ≠ r.1) : i = j ∧ r = u ∨ i = u ∧ r = j := by
  have hmem : ∀ a b : P × Bool, a.1 ≠ b.1 →
      (∀ p : P, ∃ z : ℂˣ, z ^ 2 ≠ 1 ∧
        testPhase p z a * testPhase p z b = testPhase p z j * testPhase p z u) →
      a.1 = j.1 ∨ a.1 = u.1 := by
    intro a b hab hh
    by_contra! hne
    obtain ⟨z, hz, he⟩ := hh a.1
    have h1 : testPhase a.1 z b = 1 := ite_eq_right hab.symm
    have h2 : testPhase a.1 z j = 1 := ite_eq_right hne.1.symm
    have h3 : testPhase a.1 z u = 1 := ite_eq_right hne.2.symm
    rw [h1, h2, h3, mul_one, mul_one] at he
    exact phase_nontrivial hz a he
  have h1 := hmem i r hi h
  have h2 := hmem r i hi.symm fun p ↦ by
    obtain ⟨z, hz, he⟩ := h p
    exact ⟨z, hz, (mul_comm _ _).trans he⟩
  have heq : ∀ a b : P × Bool, i.1 = a.1 → r.1 = b.1 →
      (∀ p : P, ∃ z : ℂˣ, z ^ 2 ≠ 1 ∧
        testPhase p z i * testPhase p z r = testPhase p z a * testPhase p z b) →
      i = a ∧ r = b := by
    intro a b ha hb hh
    obtain ⟨z, hz, he⟩ := hh i.1
    obtain ⟨w, hw, hf⟩ := hh r.1
    have h3 : testPhase i.1 z r = 1 := ite_eq_right hi.symm
    have h4 : testPhase i.1 z b = 1 := ite_eq_right (hb ▸ hi.symm : b.1 ≠ i.1)
    have h5 : testPhase r.1 w i = 1 := ite_eq_right hi
    have h6 : testPhase r.1 w a = 1 := ite_eq_right (ha ▸ hi : a.1 ≠ r.1)
    rw [h3, h4, mul_one, mul_one] at he
    rw [h5, h6, one_mul, one_mul] at hf
    exact ⟨phase_injective hz ha he, phase_injective hw hb hf⟩
  rcases h1 with h1 | h1
  · exact .inl (heq j u h1 (h2.resolve_left (fun h2 ↦ hi (h1.trans h2.symm))) h)
  · refine .inr (heq u j h1 (h2.resolve_right (fun h2 ↦ hi (h1.trans h2.symm))) fun p ↦ ?_)
    obtain ⟨z, hz, he⟩ := h p
    exact ⟨z, hz, he.trans (mul_comm _ _)⟩

private theorem testPhase_pow {z : ℂˣ} {m : ℕ} (hz : z ^ m ≠ 1) (i : P × Bool) :
    testPhase i.1 z i ^ m ≠ 1 := by
  cases he : i.2 <;> simp [testPhase, he, inv_pow, hz]

@[simp] theorem testPhase_flipLoop (p : P) (z : ℂˣ) (i : P × Bool) :
    testPhase p z (flipLoop i) = (testPhase p z i)⁻¹ := by
  by_cases h : i.1 = p
  · cases h1 : i.2 <;> simp [testPhase, flipLoop, h, h1]
  · simp [testPhase, flipLoop, h]

omit [DecidableEq P] in
theorem eq_or_flipLoop_of_fst {i j : P × Bool} (h : i.1 = j.1) : i = j ∨ i = flipLoop j := by
  cases h₁ : i.2 <;> cases h₂ : j.2 <;> simp [Prod.ext_iff, flipLoop, h, h₁, h₂]

/-- A phase different from its inverse distinguishes orientations on distinct
squares. If the phase has order four there is one more possibility on a
single square, two copies of each orientation on opposite sides. -/
theorem match_of_testPhase_sq {i r j u : P × Bool}
    (h : ∀ p : P, ∃ z : ℂˣ, z ^ 2 ≠ 1 ∧
      testPhase p z i * testPhase p z r = testPhase p z j * testPhase p z u) :
    (i = j ∧ r = u) ∨ (i = u ∧ r = j) ∨ (r = flipLoop i ∧ u = flipLoop j) ∨
      (r = i ∧ j = flipLoop i ∧ u = j) := by
  by_cases ha : r.1 = i.1
  · by_cases hb : u.1 = j.1
    · obtain ⟨z, hz, he⟩ := h i.1
      obtain ⟨w, hw, hf⟩ := h j.1
      rcases eq_or_flipLoop_of_fst ha with hr | hr <;>
        rcases eq_or_flipLoop_of_fst hb with hu | hu <;> subst r <;> subst u
      · by_cases hq : j.1 = i.1
        · rcases eq_or_flipLoop_of_fst hq with hj | hj
          · exact .inl ⟨hj.symm, hj.symm⟩
          · exact .inr (.inr (.inr ⟨rfl, hj, rfl⟩))
        · have he' : testPhase i.1 z j = 1 := ite_eq_right hq
          rw [he', mul_one, ← sq] at he
          exact absurd he (testPhase_pow hz i)
      · rw [testPhase_flipLoop, mul_inv_cancel, ← sq] at he
        exact absurd he (testPhase_pow hz i)
      · rw [testPhase_flipLoop, mul_inv_cancel, ← sq] at hf
        exact absurd hf.symm (testPhase_pow hw j)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · have h' := eq_of_testPhase_mul (i := j) (r := u) (j := i) (u := r) (fun p ↦ by
        obtain ⟨z, hz, he⟩ := h p
        exact ⟨z, hz, he.symm⟩) (Ne.symm hb)
      exact h'.elim (fun h ↦ .inl ⟨h.1.symm, h.2.symm⟩)
        (fun h ↦ .inr (.inl ⟨h.2.symm, h.1.symm⟩))
  · exact (eq_of_testPhase_mul h (Ne.symm ha)).elim Or.inl (fun h ↦ .inr (.inl h))

/-- Two ordered pairs with the same phases are equal up to exchange, or
both are made up of a loop and its reverse. -/
theorem match_of_testPhase {i r j u : P × Bool}
    (h : ∀ p : P, ∃ z : ℂˣ, z ^ 4 ≠ 1 ∧
      testPhase p z i * testPhase p z r = testPhase p z j * testPhase p z u) :
    (i = j ∧ r = u) ∨ (i = u ∧ r = j) ∨ (r = flipLoop i ∧ u = flipLoop j) := by
  have h₂ : ∀ p : P, ∃ z : ℂˣ, z ^ 2 ≠ 1 ∧
      testPhase p z i * testPhase p z r = testPhase p z j * testPhase p z u := by
    intro p
    obtain ⟨z, hz, he⟩ := h p
    exact ⟨z, fun e ↦ hz (by rw [show 4 = 2 * 2 by rfl, pow_mul, e, one_pow]), he⟩
  rcases match_of_testPhase_sq h₂ with e | e | e | ⟨hr, hj, hu⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr e)
  subst r u j
  obtain ⟨z, hz, he⟩ := h i.1
  rw [testPhase_flipLoop, ← sq, ← sq, inv_pow] at he
  exfalso
  apply testPhase_pow hz i
  rw [show 4 = 2 * 2 by rfl, pow_mul, sq (testPhase i.1 z i ^ 2)]
  exact (congrArg (testPhase i.1 z i ^ 2 * ·) he).trans (mul_inv_cancel _)

end Pairs

section Translations

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D} {κ 𝔼 : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

include hb


variable [Fintype 𝔼]

/-- Discreteness of the electric energies on any finite set of links. -/
theorem IsLinkBasis.exists_gap_link_energy (hc : 0 < c) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : 𝔼 → κ,
      ∑ e, a * ev (x e) = a * y ∨ δ ≤ |∑ e, a * ev (x e) - a * y| := by
  obtain ⟨δ, hδ, h⟩ := exists_gap_sum (C := ev) hc (fun k ↦ by
    by_cases hk : k = o
    · exact .inl (hk ▸ hb.ev_vacuum)
    · exact .inr (hb.le_ev k hk)) hb.finite y
  refine ⟨a * δ, by positivity, fun x ↦ ?_⟩
  rw [← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_pos ha]
  rcases h x with h | h
  · exact .inl (by rw [h])
  · exact .inr (mul_le_mul_of_nonneg_left h ha.le)

variable [μ.IsMulLeftInvariant] [DecidableEq ι'] (hc : 0 < c) (hT : IsColourBasis T)

include hc hT

/-- Translations preserve the vacuum line. -/
theorem IsLinkBasis.translationL2_vacuum_phase (V : Type*) [Fintype V] (γ : 𝔼 → G) :
    ∃ w : ℂ, w ≠ 0 ∧ translationL2 b V γ (ketL2 fun _ ↦ o) = w • ketL2 fun _ ↦ o := by
  classical
  let S := translationL2 b V γ
  let v : ConfigL2 𝔼 κ := ketL2 fun _ ↦ o
  have h : S v = S v (fun _ ↦ o) • v := lp.ext (funext fun x ↦ by
    change S v x = S v (fun _ ↦ o) * v x
    by_cases hx : x = fun _ ↦ o
    · rw [hx, show v = ketL2 fun _ ↦ o from rfl, ketL2_apply, ite_eq_left rfl, mul_one]
    rw [show v = ketL2 fun _ ↦ o from rfl, ketL2_apply, ite_eq_right hx, mul_zero]
    by_contra h0
    refine hx (funext fun e ↦ ?_)
    by_contra h4
    have h5 := hb.ev_eq_of_translationL2_ne_zero hT h0 e
    rw [hb.ev_vacuum] at h5
    linarith [hb.le_ev _ h4])
  refine ⟨_, ?_, h⟩
  have hn : ‖S v‖ = ‖v‖ := hb.norm_translationL2_apply V γ v
  rw [h, norm_smul, show v = ketL2 fun _ ↦ o from rfl, LocalCutoff.norm_ketL2_eq_one,
    mul_one] at hn
  exact norm_ne_zero_iff.mp (ne_of_eq_of_ne hn one_ne_zero)

/-- If two operators transform by scalar phases, a nonzero reduced resolvent
between their states on the vacuum forces these phases to agree. -/
theorem IsLinkBasis.phase_eq_of_resolventForm_ne_zero (V : Type*) [Fintype V] (γ : 𝔼 → G)
    {a : ℝ} (ha : 0 < a) (y : ℝ) {A B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {z z' : ℂˣ}
    (hA : ∀ ψ, translationL2 b V γ (A ψ) = (z : ℂ) • A (translationL2 b V γ ψ))
    (hB : ∀ ψ, translationL2 b V γ (B ψ) = (z' : ℂ) • B (translationL2 b V γ ψ))
    (hn : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * y)
      (A (ketL2 fun _ ↦ o)) (B (ketL2 fun _ ↦ o)) ≠ 0) : z = z' := by
  obtain ⟨δ, hδ, hd⟩ := hb.exists_gap_link_energy (𝔼 := 𝔼) hc ha y
  obtain ⟨w, hw, hv⟩ := hb.translationL2_vacuum_phase hc hT V γ
  apply Units.ext
  apply mul_right_cancel₀ hw
  refine eq_phase_of_resolventForm_ne_zero hδ hd ?_ (hb.norm_translationL2_apply V γ) ?_ ?_ hn
  · intro x x' h
    exact Finset.sum_congr rfl fun e _ ↦ congrArg (a * ·)
      (hb.ev_eq_of_translationL2_ne_zero hT h e)
  · rw [hA, hv, map_smul, smul_smul]
  · rw [hB, hv, map_smul, smul_smul]

end Translations

end LGT.YangMills
