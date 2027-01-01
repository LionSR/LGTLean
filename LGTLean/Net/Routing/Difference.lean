/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Stream

/-!
# In-place noncommutative differences on disjoint chains

Index `j` labels the edge from slot `j` to slot `j+1`. Its output replaces
slot `j+1`. The first slot of each chain survives. The leftmost operand
can be a fixed boundary value even if the register is in superposition.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible ManyBody.Routing
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible.Chain

variable {V G I : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype I] {Γ : QuantumCircuit.Geometry V}
  {A : V → V → Prop} {d n k : ℕ}

local notation "𝕏" => (fun _ : V ↦ G)

variable {a : I → ℕ → V} {m : I → ℕ} {T : I → Finset ℕ}
  {F H K : Config (fun _ : V ↦ G) →
  Config (fun _ : V ↦ G)} {f : I → ℕ → G → G → G}

/-- Disjoint chains with independent lengths. Strides through `2^k` must
be available on each chain, including its two endpoints. -/
structure Segments (a : I → ℕ → V) (m : I → ℕ) (k : ℕ) (A : V → V → Prop) : Prop where
  inj : ∀ {i j u v}, u ≤ m i → v ≤ m j → a i u = a j v → i = j ∧ u = v
  near : ∀ i u v, v ≤ u → u ≤ m i → u - v ≤ 2 ^ k → A (a i u) (a i v)

/-- Chains of a common length. -/
abbrev Fits (a : I → ℕ → V) (n k : ℕ) := Segments a (fun _ ↦ n) k

/-- Specification only on the chain edges in use. -/
structure Edits (a : I → ℕ → V) (T : I → Finset ℕ) (f : I → ℕ → G → G → G)
    (F : Config 𝕏 → Config 𝕏) : Prop where
  set : ∀ x i j, j ∈ T i → F x (a i (j + 1)) = f i j (x (a i j)) (x (a i (j + 1)))
  keep : ∀ x v, (∀ i j, j ∈ T i → v ≠ a i (j + 1)) → F x v = x v

abbrev Writes (a : I → ℕ → V) (T : Finset ℕ) := Edits (G := G) a (fun _ ↦ T)

/-- A difference `sub` for which one can remove the left subinterval
from a longer difference by `cut`. The two operations need only be
invertible in their second argument. -/
structure Difference (G : Type) where
  sub : G → G → G
  cut : G → G → G
  sub_inj : ∀ x, Function.Injective (sub x)
  cut_inj : ∀ x, Function.Injective (cut x)
  cancel : ∀ x y z, cut (sub x y) (sub x z) = sub y z

/-- The boundary acts only on the left input to the first edge. -/
def operand (B : I → G → G) (i : I) (j : ℕ) (x : G) : G := if j = 0 then B i x else x

def Difference.edge (D : Difference G) (B : I → G → G) (i : I) (j : ℕ) (x : G) :=
  D.sub (operand B i j x)

omit [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Nonempty G]
    [Fintype I] in
theorem Edits.other (h : Edits a T f F) (hfit : Segments a m k A)
    (hT : ∀ i, T i ⊆ range (m i)) (x) (i : I) (j : ℕ) (hj : j ≤ m i)
    (hne : ∀ t ∈ T i, j ≠ t + 1) : F x (a i j) = x (a i j) := by
  apply h.keep
  intro u t ht he
  obtain ⟨rfl, e⟩ := hfit.inj hj (mem_range.1 (hT u ht)) he
  exact hne t ht e

theorem Segments.pass (hfit : Segments a m k A) (hΓ : HasBlocks Γ (Pair A))
    (hT : ∀ i, T i ⊆ range (m i)) (time : I → ℕ → ℕ) (ht : ∀ i j, j ∈ T i → time i j < d)
    (ho : ∀ i j, j ∈ T i → j + 1 ∈ T i → time i (j + 1) < time i j)
    (hf : ∀ i j, j ∈ T i → ∀ x, Function.Injective (f i j x)) :
    ∃ F : Config 𝕏 → Config 𝕏, Costed Γ d (∑ i, (T i).card) F ∧ Edits a T f F := by
  let R := (univ : Finset I).sigma T
  have h (p : Σ _ : I, ℕ) (hp : p ∈ R) : p.2 < m p.1 :=
    mem_range.1 (hT p.1 (mem_sigma.1 hp).2)
  obtain ⟨F, hc, he, hk⟩ := stream hΓ R (fun p ↦ a p.1 p.2) (fun p ↦ a p.1 (p.2 + 1))
    (fun p ↦ time p.1 p.2) (fun p ↦ f p.1 p.2)
    (by
      rintro ⟨i, u⟩ hp ⟨j, v⟩ hq eq
      obtain ⟨rfl, rfl⟩ := hfit.inj (h _ hp).le (h _ hq).le eq
      rfl)
    (by
      rintro ⟨i, u⟩ hp ⟨j, v⟩ hq eq
      obtain ⟨rfl, hh⟩ := hfit.inj (h _ hp) (h _ hq) eq
      rw [show u = v from Nat.succ.inj hh])
    (fun p hp ↦ hfit.near p.1 _ _ (Nat.le_succ _) (h p hp) (by
      rw [Nat.add_sub_cancel_left]
      exact Nat.one_le_pow _ _ (by decide)))
    (fun _ hp ↦ ht _ _ (mem_sigma.1 hp).2)
    (by
      rintro ⟨i, u⟩ hp ⟨j, v⟩ hq eq
      have hh : i = j ∧ u = v + 1 := hfit.inj (h _ hp).le (h _ hq) eq
      obtain ⟨rfl, rfl⟩ := hh
      exact ho _ _ (mem_sigma.1 hq).2 (mem_sigma.1 hp).2)
    (fun _ hp ↦ hf _ _ (mem_sigma.1 hp).2)
  refine ⟨F, ?_, fun x i j hj ↦ he x ⟨i, j⟩ (mem_sigma.2 ⟨mem_univ _, hj⟩), ?_⟩
  · simpa only [R, card_sigma] using hc
  exact fun x v hv ↦ hk x v fun p hp ↦ hv p.1 p.2 (mem_sigma.1 hp).2

end ManyBody.Reversible.Chain

end
