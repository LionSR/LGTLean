/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockGates

/-!
# Compiling an ordered cover into a circuit

Add one batch of disjoint blocks at a time. If a test ball sees part of the region
outside the preceding batches, its intersection with this region must be covered
by the new batch. Fold the overlap correction into each new gate. The depth grows
by just one per batch.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

variable {V : Type} [DecidableEq V]

/-- An ordered cover with `d` batches and at most `n` blocks combined. `P` describes
the allowed blocks. Overlap is allowed between different batches. -/
inductive BlockCover (B : V → Finset V) (P : Finset V → Prop) :
    Finset V → ℕ → ℕ → Prop where
  | empty : BlockCover B P ∅ 0 0
  | extend {ι : Type} {I : Finset ι} {T : ι → Finset V} {S K : Finset V} {d n : ℕ}
      (left : S ⊆ K) (right : I.biUnion T ⊆ K)
      (cover : ∀ x, K ∩ B x ⊆ S ∨ K ∩ B x ⊆ I.biUnion T)
      (prev : BlockCover B P S d n) (sep : Separated B I T) (small : ∀ i ∈ I, P (T i)) :
      BlockCover B P K (d + 1) (n + I.card)

/-- Error factor for the clipped action. Its parameters are the amplification `E`,
the omission coefficient `b`, and the number of splitting levels. -/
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

/-- **Block circuit.** A parallel layer per batch, with all overlap corrections
already included. The circuit is on the original registers and lies in the given region. -/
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
