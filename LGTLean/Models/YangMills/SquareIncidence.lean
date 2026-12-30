/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbourCount
import LGTLean.Models.YangMills.GlueballStates
import LGTLean.Models.YangMills.PlaquetteContractions
import LGTLean.Reduction.ParityMatrix

/-!
# The boundary of an oriented square

The odd incidence matrix takes a sum of squares to its oriented edge
boundary. For the even matrix all incidence numbers are positive.
On a periodic lattice the sum of all translates of a fixed
oriented square, has zero boundary.
-/

open Matrix Finset

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ}

/-- Link by plaquette incidence. At odd parity this is the boundary
operator. At even parity all traversals of a link have weight one. -/
def squareIncidence (L D : ℕ) (r : Bool) :
    Matrix ((Fin D → ZMod L) × Fin D) (PlaquetteIndex L D) ℂ :=
  .of fun e p ↦ if e ∈ (hypercubicSquares L D p).2.links then
    if squareDirection (p, false) e then 1 else (bandSign r : ℂ)
  else 0

/-- Two different translates in the same coordinate plane run in
opposite directions on a common link. -/
theorem squareDirection_ne_of_plane_eq {p q : PlaquetteIndex L D} (hpq : p ≠ q)
    (hd : p.2 = q.2) {e : (Fin D → ZMod L) × Fin D}
    (hp : e ∈ (hypercubicSquares L D p).2.links)
    (hq : e ∈ (hypercubicSquares L D q).2.links) :
    squareDirection (p, false) e ≠ squareDirection (q, false) e := by
  intro he
  have h₁ := mem_squareDirection (i := (p, false)) hp
  have h₂ := mem_squareDirection (i := (q, false)) hq
  rw [he] at h₁
  generalize squareDirection (q, false) e = s at h₁ h₂
  obtain ⟨x, i⟩ := p
  obtain ⟨y, j⟩ := q
  change i = j at hd
  subst j
  have hij := i.property.ne
  apply hpq
  obtain ⟨z, a⟩ := e
  simp only [orientedSteps, Bool.false_eq_true, ite_false, hypercubicSquares, hypercubicPlaquette,
    Lattice.Path.steps_forward, Lattice.Path.steps_cast, Lattice.Path.steps_backward,
    Lattice.Path.steps_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h₁ h₂
  cases s <;> simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, or_false,
    false_or] at h₁ h₂ <;>
    rcases h₁ with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rcases h₂ with ⟨hy, h⟩ | ⟨hy, h⟩ <;>
    simp_all

variable [NeZero L]

theorem squareIncidence_gram (r : Bool) (p q : PlaquetteIndex L D) :
    ((squareIncidence L D r)ᴴ * squareIncidence L D r) p q =
      ∑ e ∈ (hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links,
        if squareDirection (p, false) e = squareDirection (q, false) e then (1 : ℂ)
        else (bandSign r : ℂ) := by
  have hf : (hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links =
      univ.filter (fun e ↦ e ∈ (hypercubicSquares L D p).2.links ∧
        e ∈ (hypercubicSquares L D q).2.links) := by ext; simp
  rw [Matrix.mul_apply, hf, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, squareIncidence, Matrix.of_apply]
  by_cases hp : e ∈ (hypercubicSquares L D p).2.links
  · by_cases hq : e ∈ (hypercubicSquares L D q).2.links
    · cases r <;> cases squareDirection (p, false) e <;> cases squareDirection (q, false) e <;>
        simp [hp, hq, bandSign]
    · simp [hq]
  · simp [hp]

variable [Fact (1 < L)]

theorem squareIncidence_gram_self (r : Bool) (p : PlaquetteIndex L D) :
    ((squareIncidence L D r)ᴴ * squareIncidence L D r) p p = 4 := by
  simp [squareIncidence_gram, card_links_hypercubicSquares]

/-- At each link the two incident translates of a fixed square have
opposite incidence numbers. -/
theorem sum_squareIncidence_odd (e : (Fin D → ZMod L) × Fin D) (q : Directions D) :
    ∑ y, squareIncidence L D true e (y, q) = 0 := by
  simp only [squareIncidence, Matrix.of_apply, ← Finset.sum_filter]
  have hc := card_filter_mem_links_directions q e
  split_ifs at hc
  · obtain ⟨u, v, huv, h⟩ := Finset.card_eq_two.1 hc
    have hm (w) (hw : w ∈ ({u, v} : Finset (Fin D → ZMod L))) :
        e ∈ (hypercubicSquares L D (w, q)).2.links := by
      rw [← h] at hw
      exact (Finset.mem_filter.1 hw).2
    have hd := squareDirection_ne_of_plane_eq (p := (u, q)) (q := (v, q))
      (by simp [huv]) rfl (hm u (by simp)) (hm v (by simp))
    rw [h, Finset.sum_pair huv]
    cases hu : squareDirection ((u, q), false) e <;>
      cases hv : squareDirection ((v, q), false) e <;> simp [hu, hv, bandSign] at hd ⊢
  · rw [Finset.card_eq_zero.1 hc, Finset.sum_empty]

/-- Every translation-invariant combination of squares is a cycle. -/
theorem squareIncidence_mulVec_const (v : Directions D → ℂ) :
    squareIncidence L D true *ᵥ (fun p ↦ v p.2) = 0 := by
  funext e
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp [← Finset.sum_mul, sum_squareIncidence_odd]

end LGT.YangMills
