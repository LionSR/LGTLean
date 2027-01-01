/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.Vertex

/-!
# Elimination of fermionic matter: hard-core bosons and the auxiliary modes

After the transformation every fermion `ψ_{x,m}` appears only in the combination
`η_{x,m} = c_x ψ_{x,m}` with the auxiliary Majorana mode `c_x` of its vertex (`etadef`). These
operators are hard-core bosons:

* `η` at different vertices commute, because each is a product of two fermionic operators;
* `η_m² = 0` when `ψ_m² = 0`;
* `ψ†_m ψ_n = η†_m η_n`, with `η† = ψ† c`, because `c² = 1` (`psieta`).

The auxiliary modes of type II on a link enter only through `f f† = ½(1 + i ζ ζ')`, and this
combination is invariant: both Majorana modes of the link pick up the same operator `P` of the
link, and `P² = 1`.

Source: Zohar and Cirac, arXiv:1805.05347, lines 259–273 (`etadef`, `psieta`) and lines
562–566 of the appendix (the invariance of `f f†`).

## Main results

* `LGT.FermionElimination.commute_eta`, `LGT.FermionElimination.eta_mul_self`,
  `LGT.FermionElimination.etaDag_mul_eta` — hard-core bosons.
* `LGT.FermionElimination.vConj_ff` — the invariance of `f f†` under one block, and
  `LGT.FermionElimination.mul_mul_mul_of_mul_self` its form for the two modes of a link.
-/

namespace LGT

namespace FermionElimination

variable {R : Type*} [Ring R]

/-- **Hard-core bosons at different vertices commute**: if `c_x, ψ_x` and `c_y, ψ_y` pairwise
anticommute, `η_x = c_x ψ_x` and `η_y = c_y ψ_y` commute. Source: arXiv:1805.05347, line 187. -/
theorem commute_eta {cx ψx cy ψy : R} (h1 : cx * cy = -(cy * cx)) (h2 : cx * ψy = -(ψy * cx))
    (h3 : ψx * cy = -(cy * ψx)) (h4 : ψx * ψy = -(ψy * ψx)) :
    Commute (cx * ψx) (cy * ψy) := by
  have a : Commute cx (cy * ψy) := commute_mul_of_anticomm h1 h2
  have b : Commute ψx (cy * ψy) := commute_mul_of_anticomm h3 h4
  exact a.mul_left b

/-- **`η² = 0`** when `ψ² = 0` and `c` anticommutes with `ψ`. Source: arXiv:1805.05347,
line 187. -/
theorem eta_mul_self {c ψ : R} (hcψ : c * ψ = -(ψ * c)) (hψ : ψ * ψ = 0) :
    c * ψ * (c * ψ) = 0 := by
  rw [show c * ψ * (c * ψ) = c * (ψ * c) * ψ by noncomm_ring,
    show ψ * c = -(c * ψ) by rw [hcψ, neg_neg],
    show c * -(c * ψ) * ψ = -(c * c * (ψ * ψ)) by noncomm_ring, hψ, mul_zero, neg_zero]

/-- **`ψ†_m ψ_n = η†_m η_n`** with `η = c ψ`, `η† = ψ† c` and `c² = 1`. Source:
arXiv:1805.05347, `psieta`, line 271. -/
theorem etaDag_mul_eta {c ψd ψ : R} (hc : c * c = 1) : ψd * c * (c * ψ) = ψd * ψ := by
  rw [mul_assoc, ← mul_assoc c c, hc, one_mul]

/-- `X u (X v) = u v` when `X` commutes with `u` and `X² = 1`. In particular the product `ζ ζ'` of
the two Majorana modes of a link is invariant when both pick up the same operator. -/
theorem mul_mul_mul_of_mul_self {X u v : R} (hX : X * X = 1) (hXu : Commute X u) :
    X * u * (X * v) = u * v := by
  rw [mul_assoc, ← mul_assoc u, ← hXu.eq, ← mul_assoc, ← mul_assoc, hX, one_mul]

variable [Algebra ℂ R]

/-- **`f f† = ½(1 + i ζ ζ')` is invariant** under a block `V` that sends both `ζ` and `ζ'` to
`P ζ` and `P ζ'`. Source: arXiv:1805.05347, lines 562–566. -/
theorem vConj_ff {C P ζ ζ' : R} (hC : C * C = 1) (hP : P * P = 1) (hCP : Commute C P)
    (hζ : vConj C P ζ = P * ζ) (hζ' : vConj C P ζ' = P * ζ') (hPζ : Commute P ζ) :
    vConj C P ((1 / 2 : ℂ) • (1 + Complex.I • (ζ * ζ'))) =
      (1 / 2 : ℂ) • (1 + Complex.I • (ζ * ζ')) := by
  rw [vConj_smul]
  congr 1
  unfold vConj at hζ hζ' ⊢
  rw [mul_add, add_mul, mul_one, vOp_mul_self hC hP hCP, mul_smul_comm, smul_mul_assoc]
  congr 2
  rw [show vOp C P * (ζ * ζ') * vOp C P =
      vOp C P * ζ * vOp C P * (vOp C P * ζ' * vOp C P) by
    rw [show vOp C P * ζ * vOp C P * (vOp C P * ζ' * vOp C P) =
      vOp C P * ζ * (vOp C P * vOp C P) * ζ' * vOp C P by noncomm_ring,
      vOp_mul_self hC hP hCP, mul_one]
    noncomm_ring,
    hζ, hζ', mul_mul_mul_of_mul_self hP hPζ]

end FermionElimination

end LGT
