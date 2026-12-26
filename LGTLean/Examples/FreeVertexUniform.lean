/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexDensity

/-!
# The energies of the fillings near a uniform filling

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertexDensity.lean`, with `q` links
at every vertex of `A` and `q'` links at every vertex of the full sublattice `B`. If the energy of
a filling is `Φ₀ + κ₁ K + W ∑_z n_z (n_z - 1) / 2`, the energy with a chemical potential `ξ` is, for
the vertices `m` whose filling is not that of a uniform state,

* `const + (κ₁ - N ξ) m + W ∑_z m_z (m_z - 1) / 2` near the empty sublattice
  (`LGT.YangMills.MatterSites.HasFillingEnergy.empty`);
* `const + (N ξ - κ₁ - q (q' - 1) W) m + W ∑_z m_z (m_z - 1) / 2` near the full one
  (`LGT.YangMills.MatterSites.HasFillingEnergy.full`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Count

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] {Λ : Lattice V E} {s : V → Bool}

omit [DecidableEq V] in
/-- The full vertices of the opposite filling. -/
theorem freeNumber_not_add (ν : V → Bool) : freeNumber s (fun v ↦ !ν v) + freeNumber s ν =
    (Finset.univ.filter fun v ↦ s v = false).card := by
  classical
  rw [freeNumber, freeNumber, ← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card (Finset.ext fun v ↦ ?_)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ν v <;> simp
  · rw [Finset.disjoint_filter]
    rintro v - ⟨-, h1⟩ ⟨-, h2⟩
    rw [h2] at h1
    exact Bool.false_ne_true h1

omit [Fintype V] in
/-- The full neighbours of the opposite filling. -/
theorem fullNeighbours_not_add (ν : V → Bool) (z : V) :
    fullNeighbours Λ s (fun v ↦ !ν v) z + fullNeighbours Λ s ν z =
      (Finset.univ.filter fun e ↦ fullEnd Λ s e = z).card := by
  classical
  rw [fullNeighbours, fullNeighbours, ← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ν (freeEnd Λ s e) <;> simp
  · rw [Finset.disjoint_filter]
    rintro e - ⟨-, h1⟩ ⟨-, h2⟩
    rw [h2] at h1
    exact Bool.false_ne_true h1

end Count

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {Ji m₀ : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}
  [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {J : ℝ} {r : V ↪ ℕ}
  {hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J} [Fintype P] {κ₁ W : ℝ}

/-- **The energies near the empty sublattice.** -/
theorem HasFillingEnergy.empty (hE : HasFillingEnergy r hm b plaq β t κ₁ W) (ξ : ℝ)
    (ν : V → Bool) : fillingEnergy b plaq β t r hm (fun v ↦ ν v ^^ false) -
      ξ * (Fintype.card n * fullNumber s fun v ↦ ν v ^^ false) =
        fillingEnergy b plaq β t r hm (fun _ ↦ false) -
          ξ * (Fintype.card n * (Finset.univ.filter fun v ↦ s v = true).card) +
        ((κ₁ - Fintype.card n * ξ) * freeNumber s ν +
          W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ)) := by
  simp only [Bool.xor_false]
  rw [hE.eq ν, fullNumber_eq]
  push_cast
  ring

/-- **The energies near the full sublattice.** -/
theorem HasFillingEnergy.full (hE : HasFillingEnergy r hm b plaq β t κ₁ W) {q q' : ℕ}
    (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = q)
    (hq' : ∀ z, s z = true → (Finset.univ.filter fun e ↦ fullEnd Λ s e = z).card = q') (ξ : ℝ) :
    ∃ e₀ : ℝ, ∀ ν : V → Bool, fillingEnergy b plaq β t r hm (fun v ↦ ν v ^^ true) -
      ξ * (Fintype.card n * fullNumber s fun v ↦ ν v ^^ true) =
        e₀ + ((Fintype.card n * ξ - κ₁ - q * (q' - 1) * W) * freeNumber s ν +
          W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ)) := by
  classical
  set A := (Finset.univ.filter fun v ↦ s v = false).card with hA
  set B := (Finset.univ.filter fun v ↦ s v = true).card with hB
  refine ⟨fillingEnergy b plaq β t r hm (fun _ ↦ false) + κ₁ * A +
    W * (B * (q' * (q' - 1) / 2)) - ξ * (Fintype.card n * (B + A)), fun ν ↦ ?_⟩
  simp only [Bool.xor_true]
  have h1 : (freeNumber s (fun v ↦ !ν v) : ℝ) = A - freeNumber s ν := by
    rw [hA, ← freeNumber_not_add ν]; push_cast; ring
  have h2 : ∑ z, ((fullNeighbours Λ s (fun v ↦ !ν v) z).choose 2 : ℝ) =
      B * (q' * (q' - 1) / 2) - (q' - 1) * (q * freeNumber s ν) +
        ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ) := by
    have h3 : ((q * freeNumber s ν : ℕ) : ℝ) = ∑ z, (fullNeighbours Λ s ν z : ℝ) := by
      rw [← sum_fullNeighbours hm.bipartite hq ν]; push_cast; rfl
    have h4 : (B : ℝ) * (q' * (q' - 1) / 2 : ℝ) =
        ∑ v, if s v = true then (q' * (q' - 1) / 2 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [← Nat.cast_mul, h3, h4, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : s z = true
    · have h5 := fullNeighbours_not_add (Λ := Λ) (s := s) ν z
      rw [hq' z hz] at h5
      have h6 : (fullNeighbours Λ s (fun v ↦ !ν v) z : ℝ) = q' - fullNeighbours Λ s ν z := by
        rw [← h5]; push_cast; ring
      rw [ite_eq_left hz, Nat.cast_choose_two, Nat.cast_choose_two, h6]
      ring
    · rw [Bool.not_eq_true] at hz
      rw [ite_eq_right (by rw [hz]; simp), fullNeighbours_eq_zero hm.bipartite hz,
        fullNeighbours_eq_zero hm.bipartite hz]
      simp
  rw [hE.eq, fullNumber_eq, h2]
  push_cast
  rw [h1]
  ring

end MatterSites

end YangMills

end LGT

end
