/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Padding
import LGTLean.Net.Routing.Transfer

/-!
# Preparing superpositions with all auxiliary symbols reset

Let `S` be a finite set of sites, each with a register of `b ≥ 1` symbols of a finite alphabet `G`
with a distinguished symbol `1`. For an input `x : Ω` let `X x` be the initial contents of the
registers and `Y x : S → G` a configuration to be produced. Assume

* `LocalInput X o read`: the initial contents form a Cartesian product over the sites, and a
  function `read : Ω → T` of the input is determined by the contents at one site `o`;
* `Moves n X (embed b ∘ Y)`: at most `n` two-site unitary gates map the basis state `X x` for
  every `x` to the configuration `Y x` with its symbols in the slots zero and the symbol `1` in
  all other slots.

For amplitudes `f : T → ℂ` there is a product vector `product X o read f` with values `f (read x)`
at `X x` and zero outside the range of `X`. The main result is a single circuit `c` of at most `n`
two-site gates such that for all `f` and all wave functions `v` on `S → G`

    c.op (product X o read f) = clean b v
      ↔  v (Y x) = f (read x) for all x, and v vanishes outside the range of Y.

Here `clean b v` is the state with `v` in the slots zero and the symbol `1` in all others.

## Main definitions

* `ManyBody.Routing.ImageWave`: the condition on the right.

## Main results

* `ManyBody.Routing.Moves.encoder`: the equivalence.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible

noncomputable section

namespace ManyBody.Routing

variable {S Ω G T : Type} [Fintype S] [DecidableEq S] [One G] [Fintype G] [DecidableEq G]
  {b n : ℕ} {o : S} {X : Ω → S → Fin b → G} {read : Ω → T} {Y : Ω → S → G}

/-- The wave function `v` has the value `f (read x)` at the configuration `Y x` for every input
`x`, and vanishes outside the range of `Y`. -/
def ImageWave (Y : Ω → S → G) (read : Ω → T) (f : T → ℂ) (v : (S → G) → ℂ) : Prop :=
  (∀ x, v (Y x) = f (read x)) ∧ ∀ y, v y ≠ 0 → ∃ x, Y x = y

/-- **One circuit prepares all superpositions.** Suppose that at most `n` two-site gates map the
basis states `X x` to the padded configurations of `Y x`, and that the contents `X x` form a
Cartesian product with `read x` determined at the site `o`. Then there is a unitary circuit of at
most `n` two-site gates that, for all amplitudes `f`, maps the product vector with amplitudes `f`
to the state `clean b v` if and only if `v` has the value `f (read x)` at `Y x` and vanishes
outside the range of `Y`. -/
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
