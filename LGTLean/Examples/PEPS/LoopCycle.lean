/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.LoopPattern

/-!
# The directed links near a loop as a cycle of hops

The directed links that contribute to the lowest order of a Wilson loop of the pure gauge `SU(2)`
state of arXiv:1607.08115 with `t = x = 0` are the links of the loop and the links from it to the
inside. From a link to the loop a virtual fermion goes along one or two links of the loop, then
along a link to the inside, and turns there. The determinant of the hopping matrix on these directed
links is a determinant on the links to the loop.

## Main definitions

* `LGT.LoopCycle.CycleSteps` — the five kinds of directed links, with the allowed hops.

## Main results

* `LGT.LoopCycle.CycleSteps.det_eq` — the determinant.
* `LGT.LoopCycle.CycleSteps.integral_eq` — the average of a loop with the first minor sum that
  contributes.
-/

open Finset Matrix ManyBody MeasureTheory Polynomial

noncomputable section

namespace LGT

namespace LoopCycle

open LoopMinor LoopOrder LoopPattern PlaquetteExpansion RectangleTransfer RectangleAverage
  RectangleMinor RectangleExpansion FermionicPEPS.SU2 FermionicPEPS.GaugedSU2 SU2Half SU2Irreps
  SquareTorus

variable {L : ℕ}

/-! ### Blocks of hops -/

section Blocks

variable {κ κ' : Type*} (y : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → SU2)

/-- The factor of one hop. -/
def hopFactor : ℂ :=
  Complex.I / √2

theorem hopFactor_pow_four : hopFactor ^ 4 = 1 / 4 := by
  have h : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hopFactor, div_pow, show ((√2 : ℝ) : ℂ) ^ 4 = (((√2 : ℝ) : ℂ) ^ 2) ^ 2 by ring, h,
    Complex.I_pow_four]
  norm_num

/-- The hops between two families of directed links. -/
def hopBlock (f : κ → Step) (f' : κ' → Step) : Matrix (κ × Fin 2) (κ' × Fin 2) ℂ :=
  of fun p q ↦ hopFactor * (hopSign (f p.1) (f' q.1) : ℂ) * doublet ((f p.1).element y g) p.2 q.2

/-- Products of `n` hops that start at the directed link `a`, with the signs `t` and the group
elements `v`. -/
def walkBlock (n : ℕ) (t : κ → κ' → ℤ) (v : κ → SU2) : Matrix (κ × Fin 2) (κ' × Fin 2) ℂ :=
  of fun p q ↦ hopFactor ^ n * (t p.1 q.1 : ℂ) * doublet (v p.1) p.2 q.2

theorem hopBlock_eq (f : κ → Step) (f' : κ' → Step) :
    hopBlock y g f f' = walkBlock 1 (fun p q ↦ hopSign (f p) (f' q)) fun p ↦ (f p).element y g := by
  ext p q
  simp [hopBlock, walkBlock]

variable {κ'' : Type*} [Fintype κ'] [DecidableEq κ']

/-- A hop that is determined by its start. -/
theorem hopBlock_mul_walkBlock {f : κ → Step} {f' : κ' → Step} {e : κ → κ'} {s : κ → ℤ}
    (h : ∀ a b, hopSign (f a) (f' b) = if b = e a then s a else 0) (n : ℕ) (t : κ' → κ'' → ℤ)
    (v : κ' → SU2) : hopBlock y g f f' * walkBlock n t v =
      walkBlock (n + 1) (fun a q ↦ s a * t (e a) q) fun a ↦ (f a).element y g * v (e a) := by
  ext ⟨a, r⟩ ⟨q, r'⟩
  simp only [hopBlock, walkBlock, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, h, map_mul]
  rw [sum_eq_single (e a) (fun b _ hb ↦ by simp [ite_eq_right hb])
    (fun h ↦ absurd (mem_univ _) h), mul_sum]
  refine sum_congr rfl fun r'' _ ↦ ?_
  simp only [ite_true]
  push_cast
  ring

omit [DecidableEq κ'] in
/-- A hop that is determined by its end. -/
theorem hopBlock_mul_walkBlock' [DecidableEq κ] {f : κ → Step} {f' : κ' → Step} {e : κ' → κ}
    {s : κ' → ℤ} (h : ∀ a b, hopSign (f a) (f' b) = if a = e b then s b else 0) (n : ℕ)
    (t : κ' → κ'' → ℤ) (v : κ' → SU2) : hopBlock y g f f' * walkBlock n t v =
      of fun p q ↦ ∑ b, hopFactor ^ (n + 1) * ((if p.1 = e b then s b * t b q.1 else 0 : ℤ) : ℂ) *
        doublet ((f (e b)).element y g * v b) p.2 q.2 := by
  ext ⟨a, r⟩ ⟨q, r'⟩
  simp only [hopBlock, walkBlock, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, h, map_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases hb : a = e b
  · subst hb
    rw [mul_sum]
    refine sum_congr rfl fun r'' _ ↦ ?_
    simp only [ite_true]
    push_cast
    ring
  · simp [ite_eq_right hb]

end Blocks

/-! ### The cycle -/

/-- The five kinds of directed links near a loop: to the loop (`out`), the first and the second link
of a corner, the middle links, and from the loop to the inside (`inn`). The only hops are
`out → fst → snd → inn → out` and `out → mid → inn`. -/
structure CycleSteps (ρ α μ : Type*) (n : ℕ) where
  /-- The directed links. -/
  step : (((ρ ⊕ α) ⊕ α) ⊕ μ) ⊕ ρ → Step
  step_injective : step.Injective
  within : ∀ k, (step k).Within n
  /-- The kinds. -/
  kind : (((ρ ⊕ α) ⊕ α) ⊕ μ) ⊕ ρ → Fin 5 :=
    Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun _ ↦ 0) fun _ ↦ 1) fun _ ↦ 2) fun _ ↦ 3) fun _ ↦ 4
  kind_eq : kind =
    Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun _ ↦ 0) fun _ ↦ 1) fun _ ↦ 2) fun _ ↦ 3) fun _ ↦ 4
  hopSign_eq_zero : ∀ p q, (kind p, kind q) ∉
    ({(0, 1), (1, 2), (2, 4), (4, 0), (0, 3), (3, 4)} : Finset (Fin 5 × Fin 5)) →
      hopSign (step p) (step q) = 0

namespace CycleSteps

variable {ρ α μ : Type*} {n : ℕ} (c : CycleSteps ρ α μ n)

/-- Both directions of a link belong to the directed links. -/
def Covers (e : (ℕ × ℕ) × Bool) : Prop :=
  (∃ k, c.step k = (e.1, (e.2, true))) ∧ ∃ k, c.step k = Step.rev (e.1, (e.2, true))

instance [Fintype ρ] [Fintype α] [Fintype μ] (e : (ℕ × ℕ) × Bool) : Decidable (c.Covers e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The links to the loop. -/
def out (o : ρ) : Step :=
  c.step (.inl (.inl (.inl (.inl o))))

/-- The first link of a corner. -/
def fst (a : α) : Step :=
  c.step (.inl (.inl (.inl (.inr a))))

/-- The second link of a corner. -/
def snd (a : α) : Step :=
  c.step (.inl (.inl (.inr a)))

/-- The middle links. -/
def mid (a : μ) : Step :=
  c.step (.inl (.inr a))

/-- The links from the loop. -/
def inn (o : ρ) : Step :=
  c.step (.inr o)

/-- The directed links with a colour. -/
abbrev Index (ρ α μ : Type*) : Type _ :=
  (((ρ × Fin 2 ⊕ α × Fin 2) ⊕ α × Fin 2) ⊕ μ × Fin 2) ⊕ ρ × Fin 2

instance [DecidableEq ρ] [DecidableEq α] [DecidableEq μ] : DecidableEq (Index ρ α μ) :=
  have : DecidableEq (ρ × Fin 2 ⊕ α × Fin 2) := inferInstance
  have : DecidableEq ((ρ × Fin 2 ⊕ α × Fin 2) ⊕ α × Fin 2) := inferInstance
  have : DecidableEq (((ρ × Fin 2 ⊕ α × Fin 2) ⊕ α × Fin 2) ⊕ μ × Fin 2) := inferInstance
  inferInstanceAs (DecidableEq ((((ρ × Fin 2 ⊕ α × Fin 2) ⊕ α × Fin 2) ⊕ μ × Fin 2) ⊕ ρ × Fin 2))

/-- The kind and the colour. -/
def split : Index ρ α μ → ((((ρ ⊕ α) ⊕ α) ⊕ μ) ⊕ ρ) × Fin 2 :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun p ↦ (.inl (.inl (.inl (.inl p.1))), p.2))
    fun p ↦ (.inl (.inl (.inl (.inr p.1))), p.2)) fun p ↦ (.inl (.inl (.inr p.1)), p.2))
      fun p ↦ (.inl (.inr p.1), p.2)) fun p ↦ (.inr p.1, p.2)

theorem split_injective : (split : Index ρ α μ → _).Injective := by
  rintro ((((⟨o, s⟩ | ⟨o, s⟩) | ⟨o, s⟩) | ⟨o, s⟩) | ⟨o, s⟩)
    ((((⟨o', s'⟩ | ⟨o', s'⟩) | ⟨o', s'⟩) | ⟨o', s'⟩) | ⟨o', s'⟩) h <;> simp_all [split]

theorem split_surjective : (split : Index ρ α μ → _).Surjective := by
  rintro ⟨(((o | o) | o) | o) | o, s⟩
  exacts [⟨.inl (.inl (.inl (.inl (o, s)))), rfl⟩, ⟨.inl (.inl (.inl (.inr (o, s)))), rfl⟩,
    ⟨.inl (.inl (.inr (o, s))), rfl⟩, ⟨.inl (.inr (o, s)), rfl⟩, ⟨.inr (o, s), rfl⟩]

/-- The directed links of the torus. -/
def mode (y : ZMod L × ZMod L) (hn : n < L) : Index ρ α μ ↪ HopMode L where
  toFun p := ((c.step (split p).1).at y, (split p).2)
  inj' p q h := split_injective <| by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    exact Prod.ext (c.step_injective (at_injOn y hn (c.within _) (c.within _) h1)) h2

/-- **The hopping matrix on the directed links near the loop.** -/
theorem hop_submatrix_mode (y : ZMod L × ZMod L) (hn : n < L)
    (g : (ZMod L × ZMod L) × Bool → SU2) :
    (hop g).submatrix (c.mode y hn) (c.mode y hn) =
      cycleBlocks (hopBlock y g c.out c.fst) (hopBlock y g c.fst c.snd) (hopBlock y g c.snd c.inn)
        (hopBlock y g c.inn c.out) (hopBlock y g c.out c.mid) (hopBlock y g c.mid c.inn) := by
  have h : ∀ p q, hop g (c.mode y hn p) (c.mode y hn q) =
      hopFactor * (hopSign (c.step (split p).1) (c.step (split q).1) : ℂ) *
        doublet ((c.step (split p).1).element y g) (split p).2 (split q).2 := fun p q ↦
    congrFun₂ (hop_submatrix y hn c.within c.within g) (split p) (split q)
  have h0 := c.hopSign_eq_zero
  rw [c.kind_eq] at h0
  ext ((((p | p) | p) | p) | p) ((((q | q) | q) | q) | q) <;>
    rw [submatrix_apply, h] <;> first
    | rfl
    | (rw [h0 _ _ (by simp [split]), Int.cast_zero, mul_zero, zero_mul]; rfl)

variable [Fintype ρ] [Fintype α] [Fintype μ] [DecidableEq ρ] [DecidableEq α] [DecidableEq μ]

/-- **The determinant of the hopping matrix near the loop.** -/
theorem det_eq (y : ZMod L × ZMod L) (hn : n < L) (g : (ZMod L × ZMod L) × Bool → SU2) (z : ℂ) :
    (1 + z • (hop g).submatrix (c.mode y hn) (c.mode y hn)).det =
      (1 - z ^ 4 • (hopBlock y g c.out c.fst * hopBlock y g c.fst c.snd * hopBlock y g c.snd c.inn *
        hopBlock y g c.inn c.out) + z ^ 3 • (hopBlock y g c.out c.mid * hopBlock y g c.mid c.inn *
          hopBlock y g c.inn c.out)).det := by
  rw [hop_submatrix_mode, det_one_add_smul_cycleBlocks]

variable [NeZero L]

/-- **The average of the loop with the first minor sum that contributes**, on the directed links
near the loop. -/
theorem integral_eq (y : ZMod L × ZMod L) (hn : n < L) {l w : ℕ} (hl : 2 ≤ l) (hw : 2 ≤ w)
    (hlL : l + 1 < L) (hwL : w + 1 < L)
    (hv : ∀ i j, InPattern l w i j → c.Covers ((i, j), true))
    (hh : ∀ i j, InPattern w l j i → c.Covers ((i, j), false)) :
    ∫ g, (doublet ((boxPath y l w).holonomy g)).trace * hopMinorSum g (6 * (l + w) - 8)
        ∂Measure.pi (fun _ ↦ haarSU2) =
      ∫ g, (doublet ((boxPath y l w).holonomy g)).trace *
        ∑ T ∈ univ.powersetCard (6 * (l + w) - 8),
          (((hop g).submatrix (c.mode y hn) (c.mode y hn)).submatrix
            (Subtype.val : T → Index ρ α μ) (Subtype.val : T → Index ρ α μ)).det
              ∂Measure.pi (fun _ ↦ haarSU2) := by
  refine integral_mul_hopMinorSum_eq (continuous_trace_holonomy _) _ _ fun T hc hT m hm ↦ ?_
  have key : ∀ i j a, linkOf m = (pos y i j, a) → (∃ k, c.step k = ((i, j), (a, true))) →
      (∃ k, c.step k = Step.rev ((i, j), (a, true))) → m ∈ Set.range (c.mode y hn) := by
    rintro i j a h ⟨k, hk⟩ ⟨k', hk'⟩
    rcases eq_at_of_linkOf y h with h1 | h1
    · obtain ⟨p, hp⟩ := split_surjective (k, m.2)
      exact ⟨p, Prod.ext (by rw [h1, ← hk]; exact congrArg (fun q ↦ (c.step q.1).at y) hp)
        (show (split p).2 = m.2 from congrArg Prod.snd hp)⟩
    · obtain ⟨p, hp⟩ := split_surjective (k', m.2)
      exact ⟨p, Prod.ext (by rw [h1, ← hk']; exact congrArg (fun q ↦ (c.step q.1).at y) hp)
        (show (split p).2 = m.2 from congrArg Prod.snd hp)⟩
  obtain ⟨i, j, ⟨h, hp⟩ | ⟨h, hp⟩⟩ := link_of_mem hT hl hw hlL hwL hc hm
  · exact key i j true h (hv i j hp).1 (hv i j hp).2
  · exact key i j false h (hh i j hp).1 (hh i j hp).2

end CycleSteps

end LoopCycle

end LGT

end
