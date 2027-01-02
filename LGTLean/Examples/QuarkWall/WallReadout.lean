/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.WallArc

/-!
# The sets of vertices whose occupations determine the position of a wall

On a ring let `σ` map a free vertex (one with `s v = false`) to the next one, and let `φ_i` be an
orthonormal family of states in which the free vertices are alternately full and empty except at
the wall `(i, σ i)`, whose ends are both full or both empty, with small errors `δ₁`, `δ₂` in the
occupation numbers, `δ₁ + δ₂/2 < 1/2` (`IsWallShape`, `IsNumberProfile`).

Let the numbers of fermions be measurable only at the vertices of a fixed set `S`. The property
`HasWallReadout φ S` says that for every position `i` there is a yes or no question on the numbers
at at most two vertices of `S`, which is answered positively with probability greater than one
half in the state `φ_i` and less than one half in every other `φ_j`. We prove that it holds if and
only if `S` contains at least one end of every bond `(x, σ x)` of free vertices.

Necessity: moving the wall by two bonds changes the occupation numbers only at the two vertices
`σ i` and `σ² i`, so that one of them has to be in `S`. Sufficiency: if an end of the wall is not
in `S`, take the next vertex instead. It is known whether the wall is full or empty, and this
distinguishes the two bonds in question.

## Main definitions

* `LGT.YangMills.MatterSites.HasWallReadout`: the property above.

## Main results

* `LGT.YangMills.MatterSites.IsWallShape.readout_iff`: the characterization of the sets `S`.
-/

open ManyBody Finset LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.YangMills.MatterSites

variable {V : Type*} {N : ℕ} {s : V → Bool} {σ : Equiv.Perm V} {b : Bool}
  {c : {v // s v = false} → V → ℕ}

private theorem defect_ne (hN : 0 < N) (b : Bool) :
    (if b then N else 0) + (if b then N else 0) ≠ N := by
  split <;> omega

/-- The occupation numbers with the wall at `i` and at `σ² i` are equal except at the vertices
`σ i` and `σ² i`. -/
theorem IsWallShape.agree_off_pair (h : IsWallShape N s σ b c) (hN : 0 < N)
    (hs : ∀ x, s (σ x) = s x) (hm : ∀ x, s x = false → σ x ≠ x)
    (ht : ∀ x y, s x = false → s y = false → ∃ k : ℕ, σ^[k] x = y)
    (i j : {v // s v = false}) (he : σ (σ i) = j.val) :
    i ≠ j ∧ ∀ x, x ≠ σ i → x ≠ j.val → c i x = c j x := by
  have ha := defect_ne hN b
  obtain ⟨hi₀, hi₁⟩ := h.defect i
  obtain ⟨hj₀, hj₁⟩ := h.defect j
  have h₁ := hm _ i.property
  have h₂ : σ i ≠ j.val := by rw [← he]; exact (hm _ (by rw [hs, i.property])).symm
  have hfree : s (σ i) = false := (hs _).trans i.property
  have hi := h.elsewhere i _ hfree h₁
  have hj := h.elsewhere j _ hfree h₂
  rw [he] at hi hj
  have h₀ : i.val ≠ j.val := by
    intro heq
    rw [← heq] at hi
    omega
  have hstart := h.elsewhere j _ i.property h₀
  have hend := h.elsewhere i _ j.property h₀.symm
  refine ⟨fun e ↦ h₀ (congrArg Subtype.val e), fun x ↦ ?_⟩
  cases hx : s x with
  | true => rw [h.full i _ hx, h.full j _ hx]; simp
  | false =>
    obtain ⟨k, rfl⟩ := ht _ _ i.property hx
    induction k with
    | zero =>
      change i.val ≠ _ → i.val ≠ _ → c i i = c j i
      omega
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hx ⊢
      rw [hs] at hx
      intro hx₁ hx₂
      by_cases hk : σ^[k] i.val = j.val
      · rw [hk]
        omega
      · have hn : σ^[k] i.val ≠ i.val := fun e ↦ hx₁ (congrArg σ e)
        have hn' : σ^[k] i.val ≠ σ i := fun e ↦ hx₂ ((congrArg σ e).trans he)
        have h₃ := h.elsewhere i _ hx hn
        have h₄ := h.elsewhere j _ hx hk
        have h₅ := ih hx hn' hk
        omega

/-- Let `S` contain an end of every bond `(x, σ x)` of free vertices. For every position `i` there
is a set of at most two vertices of `S` such that only the wall at `i` has the occupation numbers
of `c i` on this set. -/
theorem IsWallShape.isolate_pair (h : IsWallShape N s σ b c) (hN : 0 < N)
    (hs : ∀ x, s (σ x) = s x) (hm : ∀ x, s x = false → σ x ≠ x)
    {S : Finset V} (hS : ∀ x, s x = false → x ∈ S ∨ σ x ∈ S)
    (i : {v // s v = false}) :
    ∃ T ⊆ S, T.card ≤ 2 ∧ ∀ j, (∀ x ∈ T, c j x = c i x) ↔ j = i := by
  classical
  suffices ∃ x ∈ S, ∃ y ∈ S, ∀ j, c j x = c i x → c j y = c i y → j = i by
    obtain ⟨x, hx, y, hy, hxy⟩ := this
    refine ⟨{x, y}, insert_subset hx (singleton_subset_iff.mpr hy), card_le_two, fun j ↦ ?_⟩
    exact ⟨fun h' ↦ hxy j (h' x (by simp)) (h' y (by simp)), by rintro rfl; simp⟩
  have ha := defect_ne hN b
  obtain ⟨hi₀, hi₁⟩ := h.defect i
  by_cases hi : i.val ∈ S
  · refine ⟨_, hi, ?_⟩
    by_cases hnext : σ i ∈ S
    · refine ⟨_, hnext, fun j hx hy ↦ ?_⟩
      by_contra hne
      have := h.elsewhere j _ i.property (fun e ↦ hne (Subtype.ext e.symm))
      omega
    · have hf := (hs i).trans i.property
      have hleft := h.elsewhere i _ hf (hm _ i.property)
      refine ⟨_, (hS _ hf).resolve_left hnext, fun j hx hy ↦ ?_⟩
      by_contra hne
      have hfirst := h.elsewhere j _ i.property (fun e ↦ hne (Subtype.ext e.symm))
      have hne' : σ i ≠ j.val := by
        intro he
        rw [he, (h.defect j).1] at hfirst
        omega
      have hlast := h.elsewhere j _ hf hne'
      omega
  · let x := σ.symm i
    have he : σ x = i.val := σ.apply_symm_apply _
    have hf : s x = false := by rw [← hs x, he, i.property]
    have hxi : x ≠ i.val := fun e ↦ hm _ i.property ((congrArg σ e.symm).trans he)
    have hx := (hS _ hf).resolve_right (by rwa [he])
    have hleft := h.elsewhere i _ hf hxi
    rw [he] at hleft
    refine ⟨_, hx, _, (hS _ i.property).resolve_left hi, fun j hx' hy ↦ ?_⟩
    by_contra hne
    have hlast := h.elsewhere j _ i.property (fun e ↦ hne (Subtype.ext e.symm))
    have hne' : x ≠ j.val := by
      intro he'
      rw [he', (h.defect j).1] at hx'
      rw [he'] at hleft
      omega
    have hfirst := h.elsewhere j _ hf hne'
    rw [he] at hfirst
    omega

variable [Fintype V] [DecidableEq V] {E κ n : Type*} [Fintype n] {δ₁ δ₂ : ℝ}
  {Ψ φ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n)}

/-- For every position `i` there is a condition on the numbers of fermions at at most two vertices
of `S` which holds with probability greater than one half in the state `φ_i` and less than one
half in every other state of the family. -/
def HasWallReadout (φ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n))
    (S : Finset V) : Prop :=
  ∀ i, ∃ T ⊆ S, T.card ≤ 2 ∧ ∃ P : (V → ℕ) → Prop,
    (∀ k k', (∀ v ∈ T, k v = k' v) → (P k ↔ P k')) ∧
    ∀ j, ‖⟪φ j, numberTest n κ E P (φ j)⟫_ℂ - (if j = i then 1 else 0)‖ < 1 / 2

omit [Fintype V] [DecidableEq V] in
private theorem test_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → V → ℕ}
    {Ψ φ : ι → ConfigL2 (E ⊕ V) (κ × Finset n)} (h : IsNumberProfile c Ψ φ δ₁ δ₂)
    (h₁ : 0 ≤ δ₁) (hsmall : δ₁ + δ₂ / 2 < 1 / 2) {T : Finset V} (ht : T.card ≤ 2)
    (P : (V → ℕ) → Prop) (hl : ∀ k k', (∀ v ∈ T, k v = k' v) → (P k ↔ P k')) (i j : ι) :
    ‖⟪φ j, numberTest n κ E P (φ j)⟫_ℂ - (if j = i then 1 else 0)‖ < 1 / 2 ↔
      (P (c j) ↔ j = i) := by
  classical
  let a := fun r : ι ↦ if r = j then (1 : ℂ) else 0
  have ha : ∑ r, ‖a r‖ ^ 2 = 1 := by
    rw [sum_eq_single j (by intro r _ hr; simp [a, hr]) (by simp)]
    simp [a]
  have he := h.test T P hl a a ha ha
  have he' : ‖⟪φ j, numberTest n κ E P (φ j)⟫_ℂ - (if P (c j) then 1 else 0)‖ < 1 / 2 := by
    have hcard : (T.card : ℝ) ≤ 2 := by exact_mod_cast ht
    have hlt : (δ₁ * T.card + δ₂) / 2 < 1 / 2 := by
      linarith only [hsmall, mul_le_mul_of_nonneg_left hcard h₁]
    simpa [a, ite_smul] using he.trans_lt hlt
  refine ⟨fun h' ↦ ?_, fun heq ↦ by simpa only [heq] using he'⟩
  have h0 := dist_triangle (if P (c j) then (1 : ℂ) else 0)
    ⟪φ j, numberTest n κ E P (φ j)⟫_ℂ (if j = i then 1 else 0)
  simp only [dist_eq_norm] at h0
  rw [norm_sub_rev (if P (c j) then (1 : ℂ) else 0) ⟪_, _⟫_ℂ] at h0
  have hlt := h0.trans_lt (add_lt_add he' h')
  by_cases hij : j = i
  · subst j
    refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    by_contra hp
    norm_num [hp] at hlt
  · refine ⟨fun hp ↦ ?_, fun h' ↦ (hij h').elim⟩
    norm_num [hp, hij] at hlt

/-- Let `φ` have the occupation numbers of a wall with errors `δ₁ ≥ 0`, `δ₂`, `δ₁ + δ₂/2 < 1/2`,
on a ring whose free vertices are permuted transitively by `σ` without fixed point. Then
`HasWallReadout φ S` holds if and only if `S` contains an end of every bond `(x, σ x)` of free
vertices. -/
theorem IsWallShape.readout_iff (h : IsWallShape (Fintype.card n) s σ b c)
    (hn : 0 < Fintype.card n) (hs : ∀ x, s (σ x) = s x)
    (hm : ∀ x, s x = false → σ x ≠ x)
    (ht : ∀ x y, s x = false → s y = false → ∃ k : ℕ, σ^[k] x = y)
    (hφ : IsNumberProfile c Ψ φ δ₁ δ₂) (h₁ : 0 ≤ δ₁)
    (hsmall : δ₁ + δ₂ / 2 < 1 / 2) (S : Finset V) :
    HasWallReadout φ S ↔ ∀ x, s x = false → x ∈ S ∨ σ x ∈ S := by
  constructor
  · intro hr x hx
    by_contra! hmiss
    let i : {v // s v = false} := ⟨σ.symm x, by rw [← hs, σ.apply_symm_apply, hx]⟩
    let j : {v // s v = false} := ⟨σ x, by rw [hs, hx]⟩
    have hi : σ i = x := σ.apply_symm_apply _
    obtain ⟨hne, hagree⟩ := h.agree_off_pair hn hs hm ht i j (congrArg σ hi)
    obtain ⟨T, hTS, hT, P, hl, hdet⟩ := hr i
    have hP := (test_iff hφ h₁ hsmall hT P hl i i).mp (hdet i)
    have hQ := (test_iff hφ h₁ hsmall hT P hl i j).mp (hdet j)
    apply hne.symm
    refine hQ.mp ((hl _ _ ?_).mp (hP.mpr rfl))
    intro y hy
    apply hagree y
    · rw [hi]
      exact ne_of_mem_of_not_mem (hTS hy) hmiss.1
    · exact ne_of_mem_of_not_mem (hTS hy) hmiss.2
  · intro hS i
    obtain ⟨T, hTS, hT, hsep⟩ := h.isolate_pair hn hs hm hS i
    let P := fun k : V → ℕ ↦ ∀ x ∈ T, k x = c i x
    have hl (k k' : V → ℕ) (he : ∀ x ∈ T, k x = k' x) : P k ↔ P k' :=
      ⟨fun hk x hx ↦ (he _ hx).symm.trans (hk _ hx), fun hk x hx ↦ (he _ hx).trans (hk _ hx)⟩
    exact ⟨T, hTS, hT, P, hl, fun j ↦ (test_iff hφ h₁ hsmall hT P hl i j).mpr (hsep j)⟩

end LGT.YangMills.MatterSites

end
