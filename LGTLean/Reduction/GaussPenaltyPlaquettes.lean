/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.Reduction.GaussPenaltyPairs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Plaquette and matter terms of second order from a Gauss-law penalty

On a lattice with the sum Gauss law, a link raised by one unit raises the generators `G_v` at both
of its ends by one. Let `L₊e`, `L₋e` be raising and lowering operators of the links, with any
matrix elements, so that spins of any size, truncated rotors and condensates are included, and let
`Y_e`, `X_e` be operators of the matter that change the generators as `L₊e` and `L₋e` do, the hops
of fermions across the link. The perturbation is

`V = Ω Σ_p Σ_i ½ (L₊_{p,i} L₋_{p,i+1} + L₋_{p,i} L₊_{p,i+1}) + Σ_e (β (L₊e + L₋e) + X_e + Y_e)`,

an exchange between the links that meet at a corner of a plaquette `p`, with links
`(p,0), …, (p,3)` in cyclic order, a transverse field on the links, and the hops. For spins the
exchange is `Ω (L_x L_x' + L_y L_y')` and the field is `2 β L_x`. This file computes the
second-order term `P V² P` of the penalty: on a gauge-invariant `φ`, `P V² φ` is the sum of

* `Ω² Σ_p (L₊_{p,0} L₋_{p,1} L₊_{p,2} L₋_{p,3} + h.c.) φ`, the plaquettes;
* `Ω²/4 Σ_p Σ_i (L₊L₋ ⊗ L₋L₊ + L₋L₊ ⊗ L₊L₋)_{p,i;p,i+1} φ`, a diagonal term;
* `Σ_e (β² (L₊e L₋e + L₋e L₊e) + 2 β (L₊e X_e + L₋e Y_e) + X_e Y_e + Y_e X_e) φ`,

for every finite lattice without loops and parallel links in which the ordered pairs of opposite
corners determine the plaquette, such as the square torus with sides at least three. The effective
Hamiltonian is `-(2λ)⁻¹` times this operator (`LGT.GaussPenaltyBound.effectiveWith`).

Source: Zohar, Cirac and Reznik, arXiv:1204.6574, lines 176–202, and arXiv:1208.4299, lines
125–145 and 385–395. For the coefficients printed there see `LGTLean.Examples.PenaltySpinSpectrum` and
`docs/paper-gaps/zcr12_spin_penalty_coefficients.tex`.

## Main definitions

* `LGT.PenaltyLinks.ends` — the change of the generators when a link is raised.
* `LGT.PenaltyLinks.IsPlaquettes` — a family of plaquettes determined by opposite corners.
* `LGT.PenaltyLinks.exchange`, `LGT.PenaltyLinks.plaquette`, `LGT.PenaltyLinks.cornerDiagonal`.
* `LGT.PenaltyLinks.terms` — the terms of `V`, one for each shift of the generators.

## Main results

* `LGT.PenaltyLinks.sum_terms` — `V` is the sum of the terms.
* `LGT.PenaltyLinks.shifts_terms`, `LGT.PenaltyLinks.sum_sq_termShift` — every term shifts the
  generators, by vectors of square `2`.
* `LGT.PenaltyLinks.starProjection_sq_apply` — **`P V² φ`**, for any link terms.
* `LGT.PenaltyLinks.linkTerm_mul_add` — the link terms with a transverse field and matter.
-/

namespace LGT

namespace PenaltyLinks

open GaussPenalty GaussPenaltyBound

variable {V E S : Type*} [DecidableEq V]

/-- The change of the generators of the sum Gauss law when the link `e` is raised by one: one unit
at each of its ends. -/
def ends (Λ : Lattice V E) (e : E) : V → ℂ :=
  Pi.single (Λ.src e) 1 + Pi.single (Λ.dst e) 1

/-- **A family of plaquettes** with links `link p 0, …, link p 3` and corners
`vert p 0, …, vert p 3` in cyclic order: `link p i` joins `vert p i` and `vert p (i + 1)`, its four
links are distinct, and an ordered pair of opposite corners determines the plaquette and the
corner. -/
structure IsPlaquettes (Λ : Lattice V E) (link : S → Fin 4 → E) (vert : S → Fin 4 → V) :
    Prop where
  ends_link : ∀ p i, ends Λ (link p i) = Pi.single (vert p i) 1 + Pi.single (vert p (i + 1)) 1
  link_injective : ∀ p, Function.Injective (link p)
  diagonal_injective : Function.Injective fun k : S × Fin 4 ↦ (vert k.1 k.2, vert k.1 (k.2 + 2))

section Operators

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Operators of the links that raise and lower them; those of different links commute. -/
structure IsLadder (up down : E → Module.End ℂ M) : Prop where
  up_up : ∀ {e f}, e ≠ f → Commute (up e) (up f)
  up_down : ∀ {e f}, e ≠ f → Commute (up e) (down f)
  down_down : ∀ {e f}, e ≠ f → Commute (down e) (down f)

variable (up down : E → Module.End ℂ M) (link : S → Fin 4 → E)

/-- **The exchange between the links at the corners of the plaquettes**,
`Σ_p Σ_i ½ (L₊_{p,i} L₋_{p,i+1} + L₋_{p,i} L₊_{p,i+1})`. Source: arXiv:1204.6574, line 168, the sum
over `diag`; arXiv:1208.4299, equation `Hpb1`. -/
noncomputable def exchange [Fintype S] : Module.End ℂ M :=
  ∑ p, ∑ i, (1 / 2 : ℂ) • (up (link p i) * down (link p (i + 1)) +
    down (link p i) * up (link p (i + 1)))

/-- The plaquette operator `L₊_{p,0} L₋_{p,1} L₊_{p,2} L₋_{p,3} + h.c.` -/
def plaquette (p : S) : Module.End ℂ M :=
  up (link p 0) * down (link p 1) * up (link p 2) * down (link p 3) +
    down (link p 0) * up (link p 1) * down (link p 2) * up (link p 3)

/-- The diagonal operator of the corner between the links `i` and `i + 1` of a plaquette, with
both orders: `L₊L₋ ⊗ L₋L₊ + L₋L₊ ⊗ L₊L₋`. -/
def cornerDiagonal (p : S) (i : Fin 4) : Module.End ℂ M :=
  up (link p i) * down (link p i) * (down (link p (i + 1)) * up (link p (i + 1))) +
    down (link p i) * up (link p i) * (up (link p (i + 1)) * down (link p (i + 1)))

/-- The part of the exchange that moves a unit of the Gauss law from the corner `i + 2` to the
corner `i` of the plaquette `p`, along both paths. -/
def diagonalHop (p : S) (i : Fin 4) : Module.End ℂ M :=
  up (link p i) * down (link p (i + 1)) + down (link p (i + 2)) * up (link p (i + 3))

variable {up down link}

omit [DecidableEq V] in
theorem sum_diagonalHop [Fintype S] :
    ∑ k : S × Fin 4, (1 / 2 : ℂ) • diagonalHop up down link k.1 k.2 = exchange up down link := by
  rw [Fintype.sum_prod_type, exchange]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Fin.sum_univ_four, diagonalHop]
  change (1 / 2 : ℂ) • (up (link p 0) * down (link p 1) + down (link p 2) * up (link p 3)) +
      (1 / 2 : ℂ) • (up (link p 1) * down (link p 2) + down (link p 3) * up (link p 0)) +
      (1 / 2 : ℂ) • (up (link p 2) * down (link p 3) + down (link p 0) * up (link p 1)) +
      (1 / 2 : ℂ) • (up (link p 3) * down (link p 0) + down (link p 1) * up (link p 2)) =
    (1 / 2 : ℂ) • (up (link p 0) * down (link p 1) + down (link p 0) * up (link p 1)) +
      (1 / 2 : ℂ) • (up (link p 1) * down (link p 2) + down (link p 1) * up (link p 2)) +
      (1 / 2 : ℂ) • (up (link p 2) * down (link p 3) + down (link p 2) * up (link p 3)) +
      (1 / 2 : ℂ) • (up (link p 3) * down (link p 0) + down (link p 3) * up (link p 0))
  module

omit [DecidableEq V] in
/-- **The products of the exchange that restore the Gauss law on one plaquette**: four times the
plaquette operator, one for each pair of opposite corners and each order, and the diagonal terms
of the four corners. -/
theorem sum_diagonalHop_mul (hL : IsLadder up down) {p : S} (hp : Function.Injective (link p)) :
    ∑ i, diagonalHop up down link p i * diagonalHop up down link p (i + 2) =
      (4 : ℂ) • plaquette up down link p + ∑ i, cornerDiagonal up down link p i := by
  have h01 : link p 0 ≠ link p 1 := hp.ne (by decide)
  have h02 : link p 0 ≠ link p 2 := hp.ne (by decide)
  have h03 : link p 0 ≠ link p 3 := hp.ne (by decide)
  have h12 : link p 1 ≠ link p 2 := hp.ne (by decide)
  have h13 : link p 1 ≠ link p 3 := hp.ne (by decide)
  have h23 : link p 2 ≠ link p 3 := hp.ne (by decide)
  simp only [Fin.sum_univ_four, diagonalHop, cornerDiagonal, plaquette]
  change (up (link p 0) * down (link p 1) + down (link p 2) * up (link p 3)) *
        (up (link p 2) * down (link p 3) + down (link p 0) * up (link p 1)) +
      (up (link p 1) * down (link p 2) + down (link p 3) * up (link p 0)) *
        (up (link p 3) * down (link p 0) + down (link p 1) * up (link p 2)) +
      (up (link p 2) * down (link p 3) + down (link p 0) * up (link p 1)) *
        (up (link p 0) * down (link p 1) + down (link p 2) * up (link p 3)) +
      (up (link p 3) * down (link p 0) + down (link p 1) * up (link p 2)) *
        (up (link p 1) * down (link p 2) + down (link p 3) * up (link p 0)) =
    (4 : ℂ) • (up (link p 0) * down (link p 1) * up (link p 2) * down (link p 3) +
        down (link p 0) * up (link p 1) * down (link p 2) * up (link p 3)) +
      (up (link p 0) * down (link p 0) * (down (link p 1) * up (link p 1)) +
          down (link p 0) * up (link p 0) * (up (link p 1) * down (link p 1)) +
        (up (link p 1) * down (link p 1) * (down (link p 2) * up (link p 2)) +
          down (link p 1) * up (link p 1) * (up (link p 2) * down (link p 2))) +
        (up (link p 2) * down (link p 2) * (down (link p 3) * up (link p 3)) +
          down (link p 2) * up (link p 2) * (up (link p 3) * down (link p 3))) +
        (up (link p 3) * down (link p 3) * (down (link p 0) * up (link p 0)) +
          down (link p 3) * up (link p 3) * (up (link p 0) * down (link p 0))))
  generalize link p 0 = a at *
  generalize link p 1 = b at *
  generalize link p 2 = c at *
  generalize link p 3 = d at *
  -- products of two commuting pairs
  have key : ∀ {x x' y y' : Module.End ℂ M}, Commute x' y → x * x' * (y * y') = x * y * (x' * y') :=
    fun {x x' y y'} h ↦ by rw [mul_assoc, ← mul_assoc x', h.eq, mul_assoc y, ← mul_assoc]
  have swap : ∀ {x y : Module.End ℂ M}, Commute x y → x * y = y * x := fun h ↦ h.eq
  have e1 : up a * down b * (down a * up b) = up a * down a * (down b * up b) :=
    key (hL.down_down h01.symm)
  have e2 : down c * up d * (up c * down d) = down c * up c * (up d * down d) :=
    key (hL.up_up h23.symm)
  have e3 : down c * up d * (down a * up b) = down a * up b * (down c * up d) :=
    swap (((hL.down_down h02.symm).mul_right (hL.up_down h12).symm).mul_left
      ((hL.up_down h03.symm).mul_right (hL.up_up h13.symm)))
  have e4 : up b * down c * (up d * down a) = down a * up b * (down c * up d) := by
    rw [swap (hL.up_down h03.symm), ← mul_assoc, mul_assoc (up b), ← swap (hL.down_down h02),
      ← mul_assoc, swap (hL.up_down h01.symm), mul_assoc]
  have e5 : up b * down c * (down b * up c) = up b * down b * (down c * up c) :=
    key (hL.down_down h12.symm)
  have e6 : down d * up a * (up d * down a) = down d * up d * (up a * down a) :=
    key (hL.up_up h03)
  have e7 : down d * up a * (down b * up c) = up a * down b * (up c * down d) := by
    rw [← swap (hL.up_down h03), mul_assoc, ← mul_assoc (down d), swap (hL.down_down h13.symm),
      mul_assoc (down b), ← swap (hL.up_down h23), ← mul_assoc, ← mul_assoc]
  have e8 : up c * down d * (up a * down b) = up a * down b * (up c * down d) :=
    swap (((hL.up_up h02.symm).mul_right (hL.up_down h12.symm)).mul_left
      ((hL.up_down h03).symm.mul_right (hL.down_down h13.symm)))
  have e9 : up c * down d * (down c * up d) = up c * down c * (down d * up d) :=
    key (hL.down_down h23.symm)
  have e10 : down a * up b * (up a * down b) = down a * up a * (up b * down b) :=
    key (hL.up_up h01.symm)
  have e11 : up d * down a * (up b * down c) = down a * up b * (down c * up d) := by
    rw [swap (hL.up_down h03.symm), mul_assoc, ← mul_assoc (up d), swap (hL.up_up h13.symm),
      mul_assoc (up b), swap (hL.up_down h23.symm), ← mul_assoc, ← mul_assoc]
  have e12 : up d * down a * (down d * up a) = up d * down d * (down a * up a) :=
    key (hL.down_down h03)
  have e13 : down b * up c * (up b * down c) = down b * up b * (up c * down c) :=
    key (hL.up_up h12.symm)
  have e14 : down b * up c * (down d * up a) = up a * down b * (up c * down d) := by
    rw [← swap (hL.up_down h03), ← mul_assoc, mul_assoc (down b), ← swap (hL.up_up h02),
      ← mul_assoc, ← swap (hL.up_down h01), mul_assoc]
  simp only [add_mul, mul_add, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    mul_assoc _ (up c) (down d), mul_assoc _ (down c) (up d)]
  module

end Operators

/-! ### The terms of the perturbation and their shifts -/

section Terms

variable [Fintype V] {Λ : Lattice V E} {link : S → Fin 4 → E} {vert : S → Fin 4 → V}

/-- The shifts of the generators by the terms of `V`: from corner to opposite corner of a
plaquette, and at both ends of a link, up and down. -/
def termShift (Λ : Lattice V E) (vert : S → Fin 4 → V) : (S × Fin 4) ⊕ (E ⊕ E) → V → ℂ
  | .inl (p, i) => Pi.single (vert p i) 1 - Pi.single (vert p (i + 2)) 1
  | .inr (.inl e) => ends Λ e
  | .inr (.inr e) => -ends Λ e

theorem sum_ends (e : E) : ∑ v, ends Λ e v = 2 := by
  simp only [ends, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true]
  norm_num

theorem sum_diagonal (a b : V) :
    ∑ v, (Pi.single a 1 - Pi.single b 1 : V → ℂ) v = 0 := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true, sub_self]

omit [Fintype V] in
/-- Opposite corners of a plaquette are different. -/
theorem IsPlaquettes.vert_ne (h : IsPlaquettes Λ link vert) (p : S) (i : Fin 4) :
    vert p i ≠ vert p (i + 2) := by
  intro heq
  have h1 := h.diagonal_injective (a₁ := (p, i)) (a₂ := (p, i + 2)) (by
    dsimp only
    rw [add_assoc, show (2 + 2 : Fin 4) = 0 by decide, add_zero, ← heq])
  have h2 := (Prod.ext_iff.mp h1).2
  revert h2
  dsimp only
  fin_cases i <;> decide

/-- **Every term shifts the generators by a vector of square `2`.** -/
theorem sum_sq_termShift (h : IsPlaquettes Λ link vert) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (k : (S × Fin 4) ⊕ (E ⊕ E)) : ∑ v, termShift Λ vert k v ^ 2 = ((2 : ℝ) : ℂ) := by
  have key : ∀ {a b : V} (z : ℂ), a ≠ b → z ^ 2 = 1 →
      ∑ v, (Pi.single a 1 + z • Pi.single b 1 : V → ℂ) v ^ 2 = ((2 : ℝ) : ℂ) := by
    intro a b z hab hz
    have h1 : ∀ v, (Pi.single a 1 + z • Pi.single b 1 : V → ℂ) v ^ 2 =
        (Pi.single a 1 : V → ℂ) v + (Pi.single b 1 : V → ℂ) v := fun v ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with ha hb hb
      · exact absurd (ha.symm.trans hb) hab
      · simp
      · simp [hz]
      · simp
    rw [Finset.sum_congr rfl fun v _ ↦ h1 v, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    norm_num
  rcases k with ⟨p, i⟩ | e | e
  · have := key (-1) (h.vert_ne p i) (by norm_num)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  · have := key 1 (hΛ e) (by norm_num)
    rwa [one_smul] at this
  · have := key 1 (hΛ e) (by norm_num)
    rw [one_smul] at this
    simp only [termShift, Pi.neg_apply, neg_sq]
    exact this

omit [Fintype V] in
theorem single_sub_add_eq_zero_iff {a b c d : V} (hab : a ≠ b) :
    (Pi.single a 1 - Pi.single b 1 + (Pi.single c 1 - Pi.single d 1) : V → ℂ) = 0 ↔
      c = b ∧ d = a := by
  constructor
  · intro h
    have ha := congrFun h a
    have hb := congrFun h b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Pi.zero_apply, hab, hab.symm,
      ite_true, ite_false] at ha hb
    constructor
    · by_contra hcb
      rw [ite_eq_right (Ne.symm hcb)] at hb
      split_ifs at hb <;> norm_num at hb
    · by_contra hda
      rw [ite_eq_right (Ne.symm hda)] at ha
      split_ifs at ha <;> norm_num at ha
  · rintro ⟨rfl, rfl⟩
    abel

omit [Fintype V] in
/-- Two diagonal shifts cancel exactly when they are opposite to each other. -/
theorem termShift_inl_add_inl_eq_zero_iff (h : IsPlaquettes Λ link vert) (k j : S × Fin 4) :
    termShift Λ vert (.inl k) + termShift Λ vert (.inl j) = 0 ↔ j = (k.1, k.2 + 2) := by
  refine (single_sub_add_eq_zero_iff (h.vert_ne k.1 k.2)).trans ?_
  have h2 : k.2 + 2 + 2 = k.2 := by
    rw [add_assoc, show (2 + 2 : Fin 4) = 0 by decide, add_zero]
  constructor
  · rintro ⟨h3, h4⟩
    refine h.diagonal_injective (Prod.ext h3 ?_)
    dsimp only
    rw [h2, h4]
  · rintro rfl
    exact ⟨rfl, congrArg _ h2⟩

omit [Fintype V] in
/-- The sum of the entries of a shift distinguishes the plaquette terms from the link terms. -/
theorem termShift_add_ne_zero [Finite V] (k : S × Fin 4) (e f : E) :
    termShift Λ vert (.inl k) + ends Λ e ≠ 0 ∧ termShift Λ vert (.inl k) - ends Λ e ≠ 0 ∧
      ends Λ e + ends Λ f ≠ 0 := by
  cases nonempty_fintype V
  have h1 : ∑ v, termShift Λ vert (.inl k) v = 0 := sum_diagonal _ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (fun g : V → ℂ ↦ ∑ v, g v) h
    simp only [Pi.add_apply, Finset.sum_add_distrib, h1, sum_ends, Pi.zero_apply,
      Finset.sum_const_zero] at this
    norm_num at this
  · have := congrArg (fun g : V → ℂ ↦ ∑ v, g v) h
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, h1, sum_ends, Pi.zero_apply,
      Finset.sum_const_zero] at this
    norm_num at this
  · have := congrArg (fun g : V → ℂ ↦ ∑ v, g v) h
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ends, Pi.zero_apply,
      Finset.sum_const_zero] at this
    norm_num at this

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {up down : E → Module.End ℂ M}
  {G : V → Module.End ℂ M}

/-- **The terms of `V`**, one for each shift: `Ω/2` times the hop across a diagonal of a
plaquette, and the link terms `A_e`, `B_e` that raise and lower the generators at both ends of
`e`. -/
noncomputable def terms (up down : E → Module.End ℂ M) (link : S → Fin 4 → E) (Ω : ℂ)
    (A B : E → Module.End ℂ M) : (S × Fin 4) ⊕ (E ⊕ E) → Module.End ℂ M
  | .inl (p, i) => (Ω / 2) • diagonalHop up down link p i
  | .inr (.inl e) => A e
  | .inr (.inr e) => B e

omit [DecidableEq V] [Fintype V] in
/-- **`V` is the exchange at the corners plus the link terms.** -/
theorem sum_terms [Fintype E] [Fintype S] (Ω : ℂ) (A B : E → Module.End ℂ M) :
    ∑ k, terms up down link Ω A B k = Ω • exchange up down link + ∑ e, (A e + B e) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_diagonalHop, Finset.smul_sum,
    Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, mul_one_div]
  rfl

omit [Fintype V] in
/-- **Every term shifts the generators.** -/
theorem shifts_terms (h : IsPlaquettes Λ link vert) (hup : ∀ e, Shifts G (up e) (ends Λ e))
    (hdown : ∀ e, Shifts G (down e) (-ends Λ e)) (Ω : ℂ) {A B : E → Module.End ℂ M}
    (hA : ∀ e, Shifts G (A e) (ends Λ e)) (hB : ∀ e, Shifts G (B e) (-ends Λ e))
    (k : (S × Fin 4) ⊕ (E ⊕ E)) :
    Shifts G (terms up down link Ω A B k) (termShift Λ vert k) := by
  rcases k with ⟨p, i⟩ | e | e
  · have h1 := (hup (link p i)).mul (hdown (link p (i + 1)))
    have h2 := (hdown (link p (i + 2))).mul (hup (link p (i + 3)))
    have h4 : i + 3 + 1 = i := by
      rw [add_assoc, show (3 + 1 : Fin 4) = 0 by decide, add_zero]
    have h2' : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    have h3' : i + 2 + 1 = i + 3 := by rw [add_assoc]; rfl
    have e1 : ends Λ (link p i) + -ends Λ (link p (i + 1)) = termShift Λ vert (.inl (p, i)) := by
      rw [h.ends_link, h.ends_link, h2', termShift]
      abel
    have e2 : -ends Λ (link p (i + 2)) + ends Λ (link p (i + 3)) =
        termShift Λ vert (.inl (p, i)) := by
      rw [h.ends_link, h.ends_link, h3', h4, termShift]
      abel
    rw [e1] at h1
    rw [e2] at h2
    intro n
    rw [terms, mul_smul_comm, smul_mul_assoc, diagonalHop, mul_add, h1 n, h2 n, ← add_mul]
  · exact hA e
  · exact hB e

end Terms

/-! ### The second-order term -/

section SecondOrder

open scoped InnerProductSpace

variable [Finite V] {Λ : Lattice V E} {link : S → Fin 4 → E} {vert : S → Fin 4 → V}
  {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {up down : E → Module.End ℂ M}
  {G : V → Module.End ℂ M} [Fintype E] [Fintype S]

/-- **The second-order term of the exchange and of the link terms**: on a gauge-invariant `φ`,

`P V² φ = Ω² Σ_p (L₊L₋L₊L₋ + h.c.)_p φ + Ω²/4 Σ_p Σ_i (L₊L₋ ⊗ L₋L₊ + L₋L₊ ⊗ L₊L₋)_{p,i} φ
  + Σ_e (A_e B_e + B_e A_e) φ`,

for any raising and lowering operators of the links and any link terms `A_e`, `B_e` that shift the
generators as they do, on every finite lattice without parallel links whose plaquettes are
determined by their opposite corners. Source: arXiv:1204.6574, lines 180–184. -/
theorem starProjection_sq_apply [(gaugeInvariant G).HasOrthogonalProjection]
    (h : IsPlaquettes Λ link vert) (hinj : Function.Injective (ends Λ))
    (hG : ∀ n, (G n).IsSymmetric) (hL : IsLadder up down)
    (hup : ∀ e, Shifts G (up e) (ends Λ e)) (hdown : ∀ e, Shifts G (down e) (-ends Λ e)) (Ω : ℂ)
    {A B : E → Module.End ℂ M} (hA : ∀ e, Shifts G (A e) (ends Λ e))
    (hB : ∀ e, Shifts G (B e) (-ends Λ e)) {φ : M} (hφ : φ ∈ gaugeInvariant G) :
    (gaugeInvariant G).starProjection
        ((∑ k, terms up down link Ω A B k) ((∑ k, terms up down link Ω A B k) φ)) =
      (Ω ^ 2 • ∑ p, plaquette up down link p +
        (Ω ^ 2 / 4) • ∑ p, ∑ i, cornerDiagonal up down link p i +
        ∑ e, (A e * B e + B e * A e)) φ := by
  classical
  rw [starProjection_sum_sum_apply hG (shifts_terms h hup hdown Ω hA hB) hφ]
  have hE : ∀ e f, ends Λ e + -ends Λ f = 0 ↔ e = f := fun e f ↦ by
    rw [← sub_eq_add_neg, sub_eq_zero, hinj.eq_iff]
  have hE' : ∀ e f, -ends Λ e + ends Λ f = 0 ↔ e = f := fun e f ↦ by
    rw [neg_add_eq_zero, hinj.eq_iff]
  have hP : ∀ k e, ¬(termShift Λ vert (.inl k) + ends Λ e = 0) :=
    fun k e ↦ (termShift_add_ne_zero k e e).1
  have hP' : ∀ k e, ¬(termShift Λ vert (.inl k) + -ends Λ e = 0) := fun k e ↦ by
    rw [← sub_eq_add_neg]
    exact (termShift_add_ne_zero k e e).2.1
  have hQ : ∀ k e, ¬(ends Λ e + termShift Λ vert (.inl k) = 0) := fun k e ↦ by
    rw [add_comm]
    exact hP k e
  have hQ' : ∀ k e, ¬(-ends Λ e + termShift Λ vert (.inl k) = 0) := fun k e ↦ by
    rw [add_comm]
    exact hP' k e
  have hU : ∀ e f, ¬(ends Λ e + ends Λ f = 0) := fun e f h0 ↦ by
    cases nonempty_fintype V
    have h1 := congrArg (fun g : V → ℂ ↦ ∑ v, g v) h0
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ends, Pi.zero_apply,
      Finset.sum_const_zero] at h1
    norm_num at h1
  have hD : ∀ e f, ¬(-ends Λ e + -ends Λ f = 0) := fun e f h0 ↦ hU e f (by
    rw [← neg_add, neg_eq_zero] at h0
    exact h0)
  have hdiag : ∑ k : S × Fin 4, diagonalHop up down link k.1 k.2
        (diagonalHop up down link k.1 (k.2 + 2) φ) =
      ((4 : ℂ) • ∑ p, plaquette up down link p + ∑ p, ∑ i, cornerDiagonal up down link p i) φ := by
    rw [Fintype.sum_prod_type, Finset.smul_sum, ← Finset.sum_add_distrib, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← sum_diagonalHop_mul hL (h.link_injective p), LinearMap.sum_apply]
    rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type]
  have t1 : ∀ e, termShift Λ vert (.inr (.inl e)) = ends Λ e := fun _ ↦ rfl
  have t2 : ∀ e, termShift Λ vert (.inr (.inr e)) = -ends Λ e := fun _ ↦ rfl
  simp only [t1, t2, hP, hP', hQ, hQ', hU, hD, hE, hE', termShift_inl_add_inl_eq_zero_iff h,
    ite_false, Finset.sum_const_zero, add_zero, zero_add, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ,
    ite_true]
  have hk : ∀ k : S × Fin 4, terms up down link Ω A B (.inl k)
        (terms up down link Ω A B (.inl (k.1, k.2 + 2)) φ) =
      (Ω ^ 2 / 4) • diagonalHop up down link k.1 k.2
        (diagonalHop up down link k.1 (k.2 + 2) φ) := fun k ↦ by
    simp only [terms, LinearMap.smul_apply, map_smul, smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hk k, ← Finset.smul_sum, hdiag, ← Finset.sum_add_distrib]
  simp only [terms, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, smul_add, smul_smul]
  congr 3
  ring

omit [Finite V] [DecidableEq V] [Fintype E] in
/-- **The link terms with a transverse field and matter**: for `A = β L₊ + Y` and `B = β L₋ + X`
with `X`, `Y` operators of the matter,
`A B + B A = β² (L₊L₋ + L₋L₊) + 2 β (L₊ X + L₋ Y) + X Y + Y X`. The square of the transverse field
`2 β L_x = β (L₊ + L₋)` has the coefficient `β²`; the coupling `2 β (L₊ X + L₋ Y)` is the
gauge-invariant hop of the matter. Source: arXiv:1208.4299, lines 141–143 and 392–395. -/
theorem linkTerm_mul_add {P Q X Y : Module.End ℂ M} (β : ℂ) (hPX : Commute P X)
    (hQY : Commute Q Y) :
    (β • P + Y) * (β • Q + X) + (β • Q + X) * (β • P + Y) =
      β ^ 2 • (P * Q + Q * P) + (2 * β) • (P * X + Q * Y) + (X * Y + Y * X) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← hPX.eq, ← hQY.eq]
  module

end SecondOrder

end PenaltyLinks

end LGT
