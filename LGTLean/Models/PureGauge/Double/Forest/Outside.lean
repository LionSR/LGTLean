/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Reads

/-!
# Constant depth off the forest

Each direction gives a partial injection from sources to targets
and from destinations to targets. The four pair layers have range one.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

theorem separated {b c : Bool} {e f z : ℰ} (he : e ∈ dirs (forest L r)ᶜ c)
    (hf : f ∈ dirs (forest L r)ᶜ c) (hz : z ∈ deps r b e) (hz' : z ∈ deps r b f) : e = f := by
  obtain ⟨he, hc⟩ := mem_filter.1 he
  obtain ⟨hf, hd⟩ := mem_filter.1 hf
  rcases centers hz hz' with h | h | h
  · exact end_inj (congrArg Bool.toNat (hc.trans hd.symm)) h
  · exact (outside he h).elim
  · exact (outside hf h).elim

theorem pair_allowed (ht : 0 < t) (r : ℕ) (b : Bool) (e : ℰ) : Pair (near t) (deps r b e) := by
  by_cases h : endpoint b e ∈ roots L r
  · exact ⟨e, e, ((linkGeometry L).refl e).trans_le (Nat.zero_le _), by simp [deps, useAt, h]⟩
  exact ⟨e, _, (deps_dist (mem_insert_of_mem (mem_useAt.2 ⟨h, rfl⟩) :
    reg r (endpoint b e) ∈ deps r b e)).trans ht, by simp [deps, useAt, h]⟩

variable [Fintype G] [DecidableEq G]

theorem outside_cost (hr : 0 < r) (ht : 0 < t) (hΓ : HasBlocks Γ (Pair (near t))) (b : Bool) :
    Costed Γ 2 (L ^ 2 + (roots L r).card)
      (write (push (G := G) r b) (forest L r)ᶜ) := by
  have h (c : Bool) : Timed (dirs (forest L r)ᶜ c) (deps r b) (fun _ ↦ 0) 1 (Pair (near t)) :=
    ⟨fun e _ ↦ pair_allowed ht r b e, fun _ _ ↦ by decide, fun _ _ _ _ _ ↦ le_rfl,
      fun _ he _ hf _ _ ↦ separated he hf⟩
  have hh (c) := (h c).compile (push_reads r b) (reversible hr b (G := G)) hΓ
  have he := (hh false).then_do (hh true)
  rw [← outside_split, dir_card, forest_compl] at he
  exact he

variable {n d w u : ℕ}

theorem combine (ho : ∀ b, Costed Γ 2 n (write (push (G := G) r b) (forest L r)ᶜ))
    (hh : Costed Γ d w (write (push (G := G) r true) (dirs (forest L r) false)))
    (hv : Costed Γ d u (write (push (G := G) r true) (dirs (forest L r) true))) :
    Costed Γ (4 + 2 * d) (2 * n + (w + u)) (encode (G := G) r) := by
  have hs := hh.then_do hv
  rw [← tree_split] at hs
  have he : push (L := L) (G := G) r true =
      write (push r true) (forest L r) ∘ write (push r true) (forest L r)ᶜ := by
    rw [← (push_reads r true).write_union, union_comm, union_compl]
    · funext x e
      simp [write]
    intro e he
    refine disjoint_left.2 fun f hf hf' ↦ ?_
    rcases mem_insert.1 hf with rfl | h
    · exact (mem_compl.1 hf') he
    exact outside hf' h
  rw [encode_eq, he, Function.comp_assoc, two_mul, two_mul]
  exact ((ho false).then_do (ho true)).then_do hs

end LGT.QuantumDouble.Forest

end
