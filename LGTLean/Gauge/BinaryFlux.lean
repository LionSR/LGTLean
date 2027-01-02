/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Binary representatives of integer charge classes

On any finite oriented graph, one can add an integral gradient and a
divergence-free integer flux to any integer flux and obtain a flux taking
only the values zero and one. These representatives correspond to discrete
orientations in the graph case of Backman, Baker and Yuen,
arXiv:1701.01051v3, Theorems 1.2.1 and 4.3.1. The proof uses the graph
case of their Proposition 4.1.2 (lines 704–710) in a weaker form. It only
needs a compatible circulation or cut through a prescribed edge.

We orient a link forwards for a positive flux and backwards otherwise.
Subtracting the circulation or cut through a link outside the interval
`[0,1]` decreases the sum of distances to the interval. This also handles
loops, multiple edges and disconnected graphs. There is no assertion
about general regular matroids or about uniqueness of the orientation.
-/

open Finset

namespace LGT.Lattice

variable {V E : Type*} (Λ : Lattice V E)

/-- The integer gradient with the orientation of the Gauss law. -/
def intGradient (φ : V → ℤ) (e : E) : ℤ := φ (Λ.src e) - φ (Λ.dst e)

namespace Orientation

variable (f : E → Bool)

/-- Initial endpoint in the chosen orientation. -/
def start (e : E) : V := if f e then Λ.src e else Λ.dst e

/-- Final endpoint in the chosen orientation. -/
def finish (e : E) : V := if f e then Λ.dst e else Λ.src e

/-- A unit of flow with this orientation, written in the original coordinates. -/
def direction (e : E) : ℤ := if f e then 1 else -1

variable [Fintype E] [DecidableEq V]

private theorem div_step [DecidableEq E] (e : E) (v : V) :
    Λ.divergence (Pi.single e (direction f e)) v =
      (if start Λ f e = v then 1 else 0) - (if finish Λ f e = v then 1 else 0) := by
  rw [divergence_single]
  cases h : f e <;> simp only [direction, start, finish, h, Bool.false_eq_true, ite_false, ite_true]
  split_ifs <;> omega

/-- The vertices of `S` can be reached from `x` by unit flows in the chosen
orientation, using only links in `A` and avoiding `e`. Every used
edge has its final endpoint in `S`. -/
private def Reached (A : Set E) (e : E) (x : V) (S : Finset V) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ∃ k : E → ℤ,
    (∀ v, Λ.divergence k v = (if x = v then 1 else 0) - (if y = v then 1 else 0)) ∧
    ∀ i, k i ≠ 0 → i ≠ e ∧ i ∈ A ∧ k i = direction f i ∧ finish Λ f i ∈ S

private theorem maximal_reached [Finite V] (A : Set E) (e : E) (x : V) :
    ∃ S : Finset V, Reached Λ f A e x S ∧
      ∀ i, i ≠ e → i ∈ A → start Λ f i ∈ S → finish Λ f i ∈ S := by
  classical
  let := Fintype.ofFinite V
  let B := univ.filter (Reached Λ f A e x)
  have hA (S : Finset V) : S ∈ B ↔ Reached Λ f A e x S := by simp [B]
  have hn : B.Nonempty := by
    refine ⟨{x}, (hA _).mpr ⟨by simp, fun y hy ↦ ?_⟩⟩
    rw [mem_singleton.mp hy]
    exact ⟨0, fun v ↦ by rw [divergence_zero, sub_self], by simp⟩
  obtain ⟨S, hS, hmax⟩ := B.exists_max_image Finset.card hn
  obtain ⟨hx, hreach⟩ := (hA _).mp hS
  refine ⟨S, ⟨hx, hreach⟩, fun i hi ha hu ↦ ?_⟩
  by_contra hv
  have he : Reached Λ f A e x (insert (finish Λ f i) S) := by
    refine ⟨mem_insert_of_mem hx, fun y hy ↦ ?_⟩
    rcases mem_insert.mp hy with rfl | hy
    · obtain ⟨k, hd, hk⟩ := hreach _ hu
      have hz : k i = 0 := by_contra fun h ↦ hv (hk i h).2.2.2
      refine ⟨k + Pi.single i (direction f i), fun v ↦ ?_, fun j hj ↦ ?_⟩
      · rw [divergence_add, hd, div_step]
        abel
      · by_cases h : j = i
        · subst j
          exact ⟨hi, ha, by simp [hz], mem_insert_self ..⟩
        · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero] at hj ⊢
          obtain ⟨hne, ha', hj', hs⟩ := hk j hj
          exact ⟨hne, ha', hj', mem_insert_of_mem hs⟩
    · obtain ⟨k, hd, hk⟩ := hreach _ hy
      refine ⟨k, hd, fun j hj ↦ ?_⟩
      obtain ⟨hne, ha', hj', hs⟩ := hk j hj
      exact ⟨hne, ha', hj', mem_insert_of_mem hs⟩
  have hc := hmax _ ((hA _).mpr he)
  rw [card_insert_of_notMem hv] at hc
  omega

/-- Cycle or cut for a partially oriented graph. A circulation uses
only edges in `A`. A cut need only respect the orientation on `A`. -/
theorem exists_step_on [Finite V] (A : Set E) (e : E) (heA : e ∈ A) :
    ∃ k : E → ℤ, k e = direction f e ∧
      (((∀ i, k i = 0 ∨ i ∈ A ∧ k i = direction f i) ∧ (∀ v, Λ.divergence k v = 0)) ∨
       ((∀ i, k i = 0 ∨ k i = direction f i ∨ i ∉ A ∧ k i = -direction f i) ∧
        ∃ φ, k = Λ.intGradient φ)) := by
  classical
  obtain ⟨S, ⟨hx, hreach⟩, hclosed⟩ := maximal_reached Λ f A e (finish Λ f e)
  by_cases hy : start Λ f e ∈ S
  · obtain ⟨k, hd, hk⟩ := hreach _ hy
    have hz : k e = 0 := by_contra fun h ↦ (hk e h).1 rfl
    refine ⟨k + Pi.single e (direction f e), by simp [hz], .inl ⟨fun i ↦ ?_, fun v ↦ ?_⟩⟩
    · by_cases he : i = e
      · subst i
        simp [hz, heA]
      rw [Pi.add_apply, Pi.single_eq_of_ne he, add_zero]
      exact or_iff_not_imp_left.mpr fun hi ↦ ⟨(hk i hi).2.1, (hk i hi).2.2.1⟩
    · rw [divergence_add, hd, div_step]
      abel
  · let φ : V → ℤ := fun v ↦ if v ∈ S then 0 else 1
    have he (i : E) : Λ.intGradient φ i =
        direction f i * (φ (start Λ f i) - φ (finish Λ f i)) := by
      cases h : f i <;> simp [intGradient, start, finish, direction, h]
    refine ⟨Λ.intGradient φ, by rw [he]; simp [φ, hx, hy], .inr ⟨fun i ↦ ?_, φ, rfl⟩⟩
    rw [he]
    by_cases h : start Λ f i ∈ S
    · by_cases h' : finish Λ f i ∈ S
      · simp [φ, h, h']
      · exact .inr (.inr ⟨fun hi ↦ h' (hclosed i (fun he ↦ hy (he ▸ h)) hi h),
          by simp [φ, h, h']⟩)
    · by_cases h' : finish Λ f i ∈ S <;> simp [φ, h, h']

/-- An edge in a finite oriented graph belongs to a compatible unit
circulation or a compatible directed cut. This is the existence part of
arXiv:1701.01051v3, Proposition 4.1.2, for graphs, without minimality of
the support. -/
theorem exists_step [Finite V] (e : E) :
    ∃ k : E → ℤ, k e = direction f e ∧ (∀ i, k i = 0 ∨ k i = direction f i) ∧
      ((∀ v, Λ.divergence k v = 0) ∨ ∃ φ, k = Λ.intGradient φ) := by
  obtain ⟨k, hk, h | h⟩ := exists_step_on Λ f Set.univ e (Set.mem_univ _)
  · exact ⟨k, hk, by simpa using h.1, .inl h.2⟩
  · exact ⟨k, hk, by simpa using h.1, .inr h.2⟩

end Orientation

/-- The sum of the distances from the link values to the interval `[0,1]`. -/
private def excess [Fintype E] (u : E → ℤ) : ℕ :=
  ∑ e, ((-u e).toNat + (u e - 1).toNat)

variable [Fintype E] [DecidableEq V] [Finite V]

/-- Every integer charge that occurs on the lattice differs from the
divergence of a binary field by the Laplacian of an integer potential.
This is the existence of representatives in the graphical case of
arXiv:1701.01051v3, Theorems 1.2.1 and 4.3.1, with no connectivity
assumption and with no choice of a canonical representative. -/
theorem exists_binary_flux (u : E → ℤ) :
    ∃ (z : E → ℤ) (φ : V → ℤ), (∀ e, z e = 0 ∨ z e = 1) ∧
      ∀ v, Λ.divergence u v = Λ.divergence (z + Λ.intGradient φ) v := by
  classical
  by_cases hu : ∀ e, u e = 0 ∨ u e = 1
  · exact ⟨u, 0, hu, fun v ↦ by
      rw [show Λ.intGradient 0 = 0 by ext; simp [intGradient], add_zero]⟩
  push Not at hu
  obtain ⟨e, he₀, he₁⟩ := hu
  let f := fun i ↦ decide (0 < u i)
  obtain ⟨k, he, hk, hkind⟩ := Orientation.exists_step Λ f e
  have hlt : excess (u - k) < excess u := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨e, mem_univ _, ?_⟩
    · rcases hk i with hi | hi
      · simp [hi]
      · simp only [Pi.sub_apply, hi, Orientation.direction, f, decide_eq_true_eq]
        split_ifs <;> omega
    · simp only [Pi.sub_apply, he, Orientation.direction, f, decide_eq_true_eq]
      split_ifs <;> omega
  obtain ⟨z, φ, hz, hd⟩ := exists_binary_flux (u - k)
  rcases hkind with hzero | ⟨ψ, rfl⟩
  · refine ⟨z, φ, hz, fun v ↦ ?_⟩
    simpa only [divergence_sub, hzero, sub_zero] using hd v
  · refine ⟨z, φ + ψ, hz, fun v ↦ ?_⟩
    have hg : Λ.intGradient (φ + ψ) = Λ.intGradient φ + Λ.intGradient ψ := by
      ext
      simp only [intGradient, Pi.add_apply]
      abel
    rw [hg, ← add_assoc, divergence_add]
    exact sub_eq_iff_eq_add.mp (by simpa only [divergence_sub] using hd v)
termination_by excess u

end LGT.Lattice
