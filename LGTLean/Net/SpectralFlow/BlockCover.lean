/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockGates

/-!
# A circuit layer for each batch of an ordered cover

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. Let `W R` be unitaries supported in the regions
`R` that act locally with respect to sets `B x` and weights `ω x` (`IsLocalAction`). To approximate
`W K` by a circuit, cover `K` by successive batches of blocks:

* the blocks of one batch are separated, that is, no `B x` meets two of them;
* when a batch with the union `T` is added to a region `S` covered before, to give the region `K`,
  then `S, T ⊆ K`, and for every `x` the set `K ∩ B x` is contained in `S` or in `T`.

`BlockCover B P K d n` says that `K` has such a cover with `d` batches and `n` blocks, all with the
property `P`. We assume `x ∈ B x`, and that every nonempty set with the property `P` is a gate of
cost at most one (`HasBlocks`). Each batch is implemented in one layer, by the gates of the family
`correction W S R = (W (R ∩ S))* (W R)` on its blocks. The result is a circuit of depth at most `d`
with at most `n` gates. Seen from `x`, its action on an observable with the tail `C (ω x)` is within
`coverCost E b d * τ * C` of the one of `W (K ∩ B x)`, if the error of `W` under restriction is
`b τ` and `∑ y ∉ B x, ω x y ≤ τ`. The constant `coverCost E b d` depends on the number of batches
but not on the number of blocks.

## Main definitions

* `ManyBody.SpectralFlow.Regional.BlockCover`: the ordered cover.
* `ManyBody.SpectralFlow.Regional.coverCost`: the constant in the error.

## Main results

* `ManyBody.SpectralFlow.Regional.BlockCover.compile`: the circuit.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

variable {V : Type} [DecidableEq V]

/-- The region `K` has an ordered cover by `d` batches with `n` blocks in total. The blocks have the
property `P`. Blocks of one batch are separated, and blocks of different batches may overlap. -/
inductive BlockCover (B : V → Finset V) (P : Finset V → Prop) :
    Finset V → ℕ → ℕ → Prop where
  /-- The empty region is covered by no batch. -/
  | empty : BlockCover B P ∅ 0 0
  /-- Let `S` be covered by `d` batches, and let the separated blocks `T i`, `i ∈ I`, have the
  property `P`. If `S` and `⋃ T i` are contained in `K`, and every `K ∩ B x` is contained in `S` or
  in `⋃ T i`, then `K` is covered by `d + 1` batches. -/
  | extend {ι : Type} {I : Finset ι} {T : ι → Finset V} {S K : Finset V} {d n : ℕ}
      (left : S ⊆ K) (right : I.biUnion T ⊆ K)
      (cover : ∀ x, K ∩ B x ⊆ S ∨ K ∩ B x ⊆ I.biUnion T)
      (prev : BlockCover B P S d n) (sep : Separated B I T) (small : ∀ i ∈ I, P (T i)) :
      BlockCover B P K (d + 1) (n + I.card)

/-- The factor in the error after `d` batches: zero for `d = 0`, and multiplied by `E ^ 2` and
increased by `1 + b (1 + E ^ 2)` for each further batch. -/
def coverCost (E b : ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => coverCost E b d * (E * E) + (1 + (b + b * (E * E)))

theorem coverCost_nonneg {E b : ℝ} (he : 0 ≤ E) (hb : 0 ≤ b) (d : ℕ) :
    0 ≤ coverCost E b d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [coverCost]; positivity

variable [Fintype V] {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  [∀ v, Nonempty (X v)] {Γ : QuantumCircuit.Geometry V} {B : V → Finset V}
  {ω : V → V → ℝ} {E b τ : ℝ} {P : Finset V → Prop}
  {W : Finset V → Matrix (Config X) (Config X) ℂ} {K : Finset V} {d n : ℕ}

/-- **One layer per batch.** Let `W` act locally with the constants `E` and `b τ`, let `x ∈ B x` and
`∑ y ∉ B x, ω x y ≤ τ` for every `x`. If `K` has an ordered cover by `d` batches with `n` blocks,
all of them gates of the geometry `Γ`, there is a circuit `c` inside `K` of depth at most `d` with
at most `n` gates such that, for every `x` and every `O` with the tail `C (ω x)`, `C ≥ 0`, the
conjugates of `O` by `c` and by `W (K ∩ B x)` differ by at most `coverCost E b d * τ * C`. -/
theorem BlockCover.compile (hc : BlockCover B P K d n)
    (hΓ : HasBlocks Γ P) (hB : ∀ x, x ∈ B x) (ht : ∀ x, ∑ y ∈ (B x)ᶜ, ω x y ≤ τ)
    (h : IsLocalAction B ω E (b * τ) W) :
    ∃ c : UnitaryCircuit Γ X, c.IsIn K ∧ c.depth ≤ d ∧ c.gateCount ≤ n ∧
      ∀ x {C : ℝ} {O : Matrix (Config X) (Config X) ℂ}, 0 ≤ C → HasTail (matrixNet X) (ω x) C O →
        ‖act c.op O - act (W (K ∩ B x)) O‖ ≤ coverCost E b d * τ * C := by
  induction hc with
  | empty =>
    refine ⟨UnitaryCircuit.id Γ X, isIn_id _, le_of_eq depth_id, le_of_eq gateCount_id, ?_⟩
    intro x C O hC hO
    rw [op_id, empty_inter, show act (1 : Matrix (Config X) (Config X) ℂ) O = O by
      simp [act], norm_sub_rev, norm_act_sub_self (h.isUnitary ∅)]
    simpa [coverCost] using hO _ _ (mem_matrixNet_region.2 (h.mem ∅))
  | @extend ι I T S K d n hS hT hcov _ hs hp ih =>
    let Y := correction W S
    have hy : IsLocalAction B ω (E * E) ((b + b * (E * E)) * τ) Y := by
      rw [show (b + b * (E * E)) * τ = b * τ + b * τ * (E * E) by ring]
      exact h.correction S
    obtain ⟨u, hu, du, gu, eu⟩ := ih
    obtain ⟨v, hv, dv, gv, ev⟩ := batch hΓ hB ht hy hs hp
    refine ⟨v.comp u, (hv.mono hT).comp (hu.mono hS), ?_, ?_, ?_⟩
    · rw [depth_comp, add_comm]
      exact Nat.add_le_add du dv
    · rw [gateCount_comp, add_comm]
      exact Nat.add_le_add gu gv
    intro x C O hC hO
    have hE := h.amp_nonneg
    have hY := (hy.test (I.biUnion T ∩ B x) x hC hO).1
    rw [op_comp, ← h.cancel hS hT x (hcov x), act_mul, act_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (act u.op (act (Y (I.biUnion T ∩ B x)) O))
      _).trans ?_
    rw [norm_act_sub u.op_mem_unitaryGroup]
    exact (add_le_add (ev x hC hO) (eu x (by positivity) hY)).trans_eq (by rw [coverCost]; ring)

end ManyBody.SpectralFlow.Regional

end
