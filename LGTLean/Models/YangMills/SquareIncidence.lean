/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SignedLinkWaves
import LGTLean.Reduction.ParityMatrix

/-!
# Incidence matrices of links and squares

On the torus `(ℤ/L)^D` let `squareIncidence L D r` be the matrix with a row for every link `e` and a
column for every plaquette `p` that is zero unless `e` is a link of `p`. For `r = false` (even) its
entries on the links of `p` are `1`; for `r = true` (odd) they are `±1` according to the direction
in which `p` traverses `e`, so that the matrix is, up to a sign, the boundary operator from squares
to links.

The Gram matrices `BᴴB` are the numbers of common links, for `r = false`, and the scalar products of
the boundaries, for `r = true`. At a momentum of the torus the matrices become the vectors
`linkWave` and `-boundaryWave`. The sum over all translates of a square with fixed plane and
orientation has zero boundary.

## Main definitions

* `LGT.YangMills.squareIncidence`: the two incidence matrices.

## Main results

* `LGT.YangMills.squareIncidence_gram_even`, `LGT.YangMills.squareIncidence_gram_odd`: the Gram
  matrices.
* `LGT.YangMills.sum_squareIncidence_character`: the Fourier transform.
* `LGT.YangMills.squareIncidence_mulVec_const`: translation-invariant combinations of squares are
  cycles.
-/

open Matrix Finset

noncomputable section

namespace LGT.YangMills

variable {L D : ℕ}

/-- The incidence matrix of links and plaquettes: the entry at a link of `p` is `1` if `p` traverses
it backward, and otherwise `1` for `r = false` and `-1` for `r = true`. All other entries are
zero. -/
def squareIncidence (L D : ℕ) (r : Bool) :
    Matrix ((Fin D → ZMod L) × Fin D) (PlaquetteIndex L D) ℂ :=
  .of fun e p ↦ if e ∈ (hypercubicSquares L D p).2.links then
    if squareDirection (p, false) e then 1 else (oddSign r : ℂ)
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

/-- The Gram matrix of the plaquettes: the sum over the common links of `1` if `p` and `q` traverse
the link in the same direction, and of `1` (even) or `-1` (odd) if they traverse it in opposite
directions. -/
theorem squareIncidence_gram (r : Bool) (p q : PlaquetteIndex L D) :
    ((squareIncidence L D r)ᴴ * squareIncidence L D r) p q =
      ∑ e ∈ (hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links,
        if squareDirection (p, false) e = squareDirection (q, false) e then (1 : ℂ)
        else (oddSign r : ℂ) := by
  have hf : (hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links =
      univ.filter (fun e ↦ e ∈ (hypercubicSquares L D p).2.links ∧
        e ∈ (hypercubicSquares L D q).2.links) := by ext; simp
  rw [Matrix.mul_apply, hf, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, squareIncidence, Matrix.of_apply]
  by_cases hp : e ∈ (hypercubicSquares L D p).2.links
  · by_cases hq : e ∈ (hypercubicSquares L D q).2.links
    · cases r <;> cases squareDirection (p, false) e <;> cases squareDirection (q, false) e <;>
        simp [hp, hq, oddSign]
    · simp [hq]
  · simp [hp]

/-- The Gram matrix of the unsigned incidence matrix counts the common links of two plaquettes. -/
theorem squareIncidence_gram_even (p q : PlaquetteIndex L D) :
    ((squareIncidence L D false)ᴴ * squareIncidence L D false) p q =
      ((faceLinks p ∩ faceLinks q).card : ℂ) := by
  simp [squareIncidence_gram, faceLinks, oddSign]

/-- The Gram matrix of the signed incidence matrix is `boundaryGram`. The entries of
`squareIncidence` have the opposite sign of `boundaryEntry`, which cancels in the product. -/
theorem squareIncidence_gram_odd (p q : PlaquetteIndex L D) :
    ((squareIncidence L D true)ᴴ * squareIncidence L D true) p q = boundaryGram p q := by
  rw [squareIncidence_gram, boundaryGram]
  refine sum_congr rfl fun e _ ↦ ?_
  cases hp : squareDirection (p, false) e <;> cases hq : squareDirection (q, false) e <;>
    simp [oddSign, boundaryEntry, hp, hq]

variable [Fact (1 < L)]

theorem squareIncidence_gram_self (r : Bool) (p : PlaquetteIndex L D) :
    ((squareIncidence L D r)ᴴ * squareIncidence L D r) p p = 4 := by
  simp [squareIncidence_gram, card_links_hypercubicSquares]

/-- Fourier transform of each row at a character of the torus. The odd
incidence is minus the oriented wave, the even incidence the unsigned wave. -/
theorem sum_squareIncidence_character {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (r : Bool) (e : TorusEdge L D) (q : Plane D) :
    ∑ y, χ (-y) * squareIncidence L D r e (y, q) =
      χ (-e.1) * (if r then -boundaryWave k e.2 q else linkWave k e.2 q) := by
  cases r
  · simpa [squareIncidence, oddSign, mul_ite] using sum_addChar_mem_links hk q e
  · rw [ite_eq_left rfl, mul_neg, ← sum_boundaryEntry hk q e, ← sum_neg_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    cases h : squareDirection ((z, q), false) e <;>
      simp [squareIncidence, oddSign, boundaryEntry, h, faceLinks, mul_ite, neg_ite]

/-- For every link the signed incidence numbers of all translates of a plaquette sum to zero: two
translates contain the link, and they traverse it in opposite directions. -/
theorem sum_squareIncidence_odd (e : (Fin D → ZMod L) × Fin D) (q : Plane D) :
    ∑ y, squareIncidence L D true e (y, q) = 0 := by
  simpa [boundaryWave_zero] using
    sum_squareIncidence_character (χ := 1) (k := 0) (by simp) true e q

/-- A combination of plaquettes whose coefficients depend only on the plane has zero boundary. -/
theorem squareIncidence_mulVec_const (v : Plane D → ℂ) :
    squareIncidence L D true *ᵥ (fun p ↦ v p.2) = 0 := by
  funext e
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp [← Finset.sum_mul, sum_squareIncidence_odd]

end LGT.YangMills
