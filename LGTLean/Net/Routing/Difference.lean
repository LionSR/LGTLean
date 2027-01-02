/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Stream

/-!
# Difference maps along disjoint chains of sites

Let `V` be a finite set of sites, each with the finite set `G` of basis labels. A family of chains
is given by sites `a i 0, …, a i (m i)`, for `i` in a finite type `I`, all distinct. The index `j`
denotes the edge from `a i j` to `a i (j + 1)`. Given sets `T i` of edges, one wants the map that
replaces, for each `j ∈ T i`, the label at `a i (j + 1)` by `f i j (x (a i j)) (x (a i (j + 1)))`,
computed from the initial labels, and keeps all other labels: this is the property
`Edits a T f F`.

The functions of interest are differences. A `Difference G` consists of `sub, cut : G → G → G`,
injective in the second argument, with

    cut (sub x y) (sub x z) = sub y z,

so that a short difference is obtained from two long ones with the same starting point. In a group
`sub x y = x⁻¹ y` and `cut = sub` is an example, and there is no commutativity assumption. At the
first edge of the chain `i` the left argument may be replaced by `B i x`, for an arbitrary map
`B i : G → G`.

Let sites at distance at most `2 ^ k` along a chain be allowed pairs for a relation `A`
(`Segments a m k A`), and let allowed pairs be cells of cost at most one in the circuit geometry. If
each edge in `T i` gets a time smaller than `d`, with the edge `j + 1` strictly before the edge `j`
when both are in `T i`, and if every `f i j g` is injective, then the updates on the edges in `T`
are realized in depth `d` with at most one gate for each edge.

## Main definitions

* `ManyBody.Reversible.Chain.Segments`, `ManyBody.Reversible.Chain.Fits`: disjoint chains with
  allowed pairs.
* `ManyBody.Reversible.Chain.Edits`, `ManyBody.Reversible.Chain.Writes`: the specification of an
  update.
* `ManyBody.Reversible.Chain.Difference`, `ManyBody.Reversible.Chain.Difference.edge`: differences
  with a boundary map.

## Main results

* `ManyBody.Reversible.Chain.Segments.pass`: the realization of an update.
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

/-- The sites `a i 0, …, a i (m i)`, for all `i`, are distinct, and `A (a i u) (a i v)` holds for
`v ≤ u ≤ m i` with `u - v ≤ 2 ^ k`. -/
structure Segments (a : I → ℕ → V) (m : I → ℕ) (k : ℕ) (A : V → V → Prop) : Prop where
  /-- Sites of the chains coincide only if the chain and the position along it do. -/
  inj : ∀ {i j u v}, u ≤ m i → v ≤ m j → a i u = a j v → i = j ∧ u = v
  /-- Two sites of one chain at distance at most `2 ^ k` along it are an allowed pair. -/
  near : ∀ i u v, v ≤ u → u ≤ m i → u - v ≤ 2 ^ k → A (a i u) (a i v)

/-- Disjoint chains `a i 0, …, a i n` of a common length, on which sites at distance at most
`2 ^ k` are allowed pairs. -/
abbrev Fits (a : I → ℕ → V) (n k : ℕ) := Segments a (fun _ ↦ n) k

/-- The map `F` replaces the label at `a i (j + 1)` by `f i j (x (a i j)) (x (a i (j + 1)))` for
every `j ∈ T i`, and keeps the labels at all other sites. -/
structure Edits (a : I → ℕ → V) (T : I → Finset ℕ) (f : I → ℕ → G → G → G)
    (F : Config 𝕏 → Config 𝕏) : Prop where
  /-- The new label at the end of an edge in `T i`, in terms of the initial labels at both ends. -/
  set : ∀ x i j, j ∈ T i → F x (a i (j + 1)) = f i j (x (a i j)) (x (a i (j + 1)))
  /-- The labels at all other sites are unchanged. -/
  keep : ∀ x v, (∀ i j, j ∈ T i → v ≠ a i (j + 1)) → F x v = x v

/-- The property `Edits` with the same set `T` of edges on every chain. -/
abbrev Writes (a : I → ℕ → V) (T : Finset ℕ) := Edits (G := G) a (fun _ ↦ T)

/-- Two operations on `G`, injective in the second argument, with
`cut (sub x y) (sub x z) = sub y z`. In a group both may be `(x, y) ↦ x⁻¹ y`. -/
structure Difference (G : Type) where
  /-- The difference of two labels. -/
  sub : G → G → G
  /-- The difference of two differences with the same starting point. -/
  cut : G → G → G
  /-- For a fixed first argument `sub` is injective. -/
  sub_inj : ∀ x, Function.Injective (sub x)
  /-- For a fixed first argument `cut` is injective. -/
  cut_inj : ∀ x, Function.Injective (cut x)
  /-- Removing the difference from `x` to `y` from the difference from `x` to `z` leaves the
  difference from `y` to `z`. -/
  cancel : ∀ x y z, cut (sub x y) (sub x z) = sub y z

/-- The left argument at the edge `j` of the chain `i`: the label `x` itself for `j ≥ 1`, and
`B i x` at the first edge `j = 0`. -/
def operand (B : I → G → G) (i : I) (j : ℕ) (x : G) : G := if j = 0 then B i x else x

/-- The update at the edge `j` of the chain `i`: the difference `sub` of the left and right
labels, with the boundary map `B i` applied to the left label at the first edge. -/
def Difference.edge (D : Difference G) (B : I → G → G) (i : I) (j : ℕ) (x : G) :=
  D.sub (operand B i j x)

omit [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Nonempty G]
    [Fintype I] in
/-- An update on the edges in `T` does not change the label at a position `j` of a chain that is
not the end of an edge in `T`. -/
theorem Edits.other (h : Edits a T f F) (hfit : Segments a m k A)
    (hT : ∀ i, T i ⊆ range (m i)) (x) (i : I) (j : ℕ) (hj : j ≤ m i)
    (hne : ∀ t ∈ T i, j ≠ t + 1) : F x (a i j) = x (a i j) := by
  apply h.keep
  intro u t ht he
  obtain ⟨rfl, e⟩ := hfit.inj hj (mem_range.1 (hT u ht)) he
  exact hne t ht e

/-- Let the edges `j ∈ T i` of the chains have times smaller than `d`, with the edge `j + 1`
strictly before the edge `j` whenever both are in `T i`, and let every `f i j g` be injective.
Then a map that updates exactly the ends of the edges in `T` by `f` is realized in depth `d` with
at most `∑ i, |T i|` gates. -/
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
