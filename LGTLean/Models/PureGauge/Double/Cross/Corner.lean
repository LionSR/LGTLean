/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.RecoverGauge

/-!
# Two local gates for the corner

Each gauge needed at the corner already occupies the longitudinal
slot across the wrap, one lattice spacing away.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

theorem last_slot (u : 𝒱 → G) (i : Bool → G) (b : Bool) (hL : 1 < L) :
    shortened r u i (line r b (L - 1)) = u ((squareTorus L).dst (r, b)) := by
  have h := tip_other r b hL
  have hn : (line r b (L - 1)).1 ≠ r := by
    intro ht
    apply h
    simp [marked, ht]
  rw [shortened, ite_eq_right hn, residue, ite_eq_right h, lifted,
    ite_eq_left ⟨line_mem .., h⟩, tip_dst]
  rfl

variable [Fintype G] [DecidableEq G]

variable (G) in
theorem finish (hΓ : HasBlocks Γ (Pair (allowed r t))) (ht : 0 < t) :
    ∃ F : 𝕐 → 𝕐, Localized Γ (region r) 1 2 F ∧
      ∀ (u : 𝒱 → G), u r = 1 → ∀ i, F (shortened r u i) = visible r u i := by
  by_cases hL : 1 < L
  · let s := fun b ↦ line r b (L - 1)
    let a : Bool → ℰ := fun b ↦ (r, b)
    have hd (b : Bool) (_ : b ∈ univ) (c : Bool) (_ : c ∈ univ) : s b ≠ a c := by
      intro eq
      have hh : marked r (a c) := tip_marked ..
      rw [← eq] at hh
      exact tip_other r b hL hh
    have ha (b : Bool) : a b ∈ region r := mem_region.2 (Or.inl rfl)
    obtain ⟨F, hc, he, hk⟩ := local_stream (S := region r) hΓ univ s a
      (fun _ (x y : G) ↦ y * x) (fun _ _ _ _ h ↦ congrArg Prod.snd h)
      (fun _ _ _ _ h ↦ congrArg Prod.snd h)
      (fun b _ ↦ ⟨ha b, line_mem .., tip_near _ _ ht⟩) hd
      (fun _ _ _ _ _ h ↦ mul_right_cancel h) (fun b _ ↦ ⟨line_mem .., ha b⟩)
    rw [card_univ, Fintype.card_bool] at hc
    refine ⟨F, hc, fun u _ i ↦ ?_⟩
    funext e
    by_cases hv : e.1 = r
    · have eq : e = a e.2 := Prod.ext hv rfl
      rw [eq, he _ _ (mem_univ _), show s e.2 = line r e.2 (L - 1) from rfl, last_slot u i _ hL]
      simp [shortened, visible, a]
    rw [hk _ _ (fun _ _ h ↦ hv (congrArg Prod.fst h)), shortened, visible, ite_eq_right hv,
      ite_eq_right hv]
  refine ⟨id, (Costed.id.mono (Nat.zero_le 1) (Nat.zero_le 2)).localize
    (fun _ _ _ ↦ rfl) (fun v hv _ _ eq ↦ eq v hv), ?_⟩
  intro u hu i
  funext e
  have := NeZero.pos L
  have hh : L = 1 := by omega
  have : Subsingleton (ZMod L) := by rw [hh]; infer_instance
  have he : (squareTorus L).dst e = r := Subsingleton.elim _ _
  rw [id, shortened, visible, he, hu, inv_one, mul_one]

end LGT.QuantumDouble.Cross

end
