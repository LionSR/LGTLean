/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonAdjoint

/-!
# Choosing paths in a set of links

Connectivity is witnessed by paths of the original lattice. Concatenation
does not require a tree or a distinguished orientation.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

/-- A path connects the endpoints using only links of `S`. -/
def Routed (Λ : Lattice V E) (S : Finset E) (a b : V) :=
  ∃ p : Λ.Path a b, p.links ⊆ S

theorem Routed.refl (a : V) : Λ.Routed S a a := ⟨.nil _, empty_subset _⟩

theorem Routed.link {e : E} (he : e ∈ S) : Λ.Routed S (Λ.src e) (Λ.dst e) :=
  ⟨.forward e (.nil _), by simpa [Path.links] using he⟩

theorem Routed.symm (h : Λ.Routed S a b) : Λ.Routed S b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by rwa [Path.links_reverse]⟩

theorem Routed.trans (h : Λ.Routed S a b) (h' : Λ.Routed S b c) : Λ.Routed S a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, by rw [Path.links_append]; exact union_subset hp hq⟩

theorem Routed.mono (h : Λ.Routed S a b) (h' : S ⊆ M) : Λ.Routed M a b := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp.trans h'⟩

/-- Concatenate a finite chain of regional paths. -/
theorem Routed.chain (f : ℕ → V) {i j : ℕ} (h : i ≤ j)
    (he : ∀ n, i ≤ n → n < j → Λ.Routed S (f n) (f (n + 1))) :
    Λ.Routed S (f i) (f j) := by
  induction j, h using Nat.le_induction with
  | base => exact .refl _
  | succ j hj ih =>
    exact (ih (fun n hi hn ↦ he n hi (Nat.lt_succ_of_lt hn))).trans
      (he j hj (Nat.lt_succ_self _))

/-- A local pure gauge. No condition is imposed outside `S`. -/
def PotentialOn (Λ : Lattice V E) (S : Finset E) (x : E → G) (k : V → G) :=
  ∀ e ∈ S, x e = k (Λ.src e) * (k (Λ.dst e))⁻¹

omit [DecidableEq E] in
theorem PotentialOn.mono (h : Λ.PotentialOn S x k) (h' : M ⊆ S) : Λ.PotentialOn M x k :=
  fun e he ↦ h e (h' he)

/-- A boundary detector. The controls `C` connect one anchor to
every inner endpoint of a crossing link. The readout `K` contains
the controls and the crossing links. Interior links never cross. -/
structure Collar (Λ : Lattice V E) (D : Finset V) (C K : Finset E) (o : V) : Prop where
  subset : C ⊆ K
  inside : ∀ e ∈ C, Λ.src e ∈ D ∧ Λ.dst e ∈ D
  outward : ∀ e, Λ.src e ∈ D → Λ.dst e ∉ D → e ∈ K ∧ Λ.Routed C o (Λ.src e)
  inward : ∀ e, Λ.dst e ∈ D → Λ.src e ∉ D → e ∈ K ∧ Λ.Routed C o (Λ.dst e)

/-- Geometry needed to produce a witness. The gradient condition
will only be used on `S`, which need not contain the crossing links
away from the two routes. -/
structure Detour (Λ : Lattice V E) (D : Finset V) (S M N C K : Finset E)
    (o a b : V) : Prop extends Λ.Collar D C K o where
  inner : a ∈ D
  outer : b ∉ D
  route : Λ.Routed M a b
  alternative : Λ.Routed N a b
  first : M ⊆ S
  second : N ⊆ S
  interior : ∀ e, Λ.src e ∈ D → Λ.dst e ∈ D → e ∈ S

end LGT.Lattice

end
