/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Padding
import LGTLean.Net.Routing.Transfer

/-!
# Coherent output with every other symbol restored

A single gate product works for all local input amplitudes. The
output has exactly the prescribed values on the image and vanishes
outside it. The adjoint realizes the corresponding clean decoder.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible

noncomputable section

namespace ManyBody.Routing

variable {S Ω G T : Type} [Fintype S] [DecidableEq S] [One G] [Fintype G] [DecidableEq G]
  {b n : ℕ} {o : S} {X : Ω → S → Fin b → G} {read : Ω → T} {Y : Ω → S → G}

/-- Specify physical amplitudes by their values on all promised inputs. -/
def ImageWave (Y : Ω → S → G) (read : Ω → T) (f : T → ℂ) (v : (S → G) → ℂ) : Prop :=
  (∀ x, v (Y x) = f (read x)) ∧ ∀ y, v y ≠ 0 → ∃ x, Y x = y

theorem Moves.encoder (h : Moves n X (embed b ∘ Y)) (hb : 0 < b) (hx : LocalInput X o read) :
    ∃ c : UnitaryCircuit (pairs S) (fun _ ↦ Fin b → G), c.gateCount ≤ n ∧
      ∀ (f : T → ℂ) (v : (S → G) → ℂ),
        c.op *ᵥ product X o read f = clean b v ↔ ImageWave Y read f v := by
  obtain ⟨U, F, ⟨c, hc, rfl⟩, hu, h⟩ := h
  refine ⟨c, hc, fun f v ↦ ?_⟩
  have ht := hu.apply c.op_mem_unitaryGroup (product X o read f)
  have hf := (hu.bijective c.op_mem_unitaryGroup).2
  have he (x) : (c.op *ᵥ product X o read f) (embed b (Y x)) = f (read x) := by
    simpa only [h, Function.comp_apply, hx.product_apply] using ht (X x)
  constructor
  · intro hv
    refine ⟨fun x ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← he, hv, clean_embed hb]
    obtain ⟨z, hz⟩ := hf (embed b y)
    obtain ⟨x, rfl⟩ := hx.product_support f
      (show product X o read f z ≠ 0 by rw [← ht, hz, hv, clean_embed hb]; exact hy)
    exact ⟨x, embed_injective hb ((h x).symm.trans hz)⟩
  rintro ⟨hv, hs⟩
  funext z
  by_cases hz : ∃ x, embed b (Y x) = z
  · obtain ⟨x, rfl⟩ := hz
    rw [he, clean_embed hb, hv]
  have h0 : clean b v z = 0 := by
    by_contra h'
    obtain ⟨y, hy⟩ := clean_support h'
    obtain ⟨x, rfl⟩ := hs y (by rwa [← hy, clean_embed hb] at h')
    exact hz ⟨x, hy⟩
  obtain ⟨y, rfl⟩ := hf z
  rw [ht, h0]
  by_contra h'
  obtain ⟨x, rfl⟩ := hx.product_support f h'
  exact hz ⟨x, (h x).symm⟩

end ManyBody.Routing

end
