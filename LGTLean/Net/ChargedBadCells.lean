/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TwistedBadCells

/-!
# Two charges force a cluster of bad cells between them

Spins `f` on the two-dimensional torus `(ℤ/M)²` with values in an abelian group, and twists `c` of
the bonds. The *flux* of `c` at a square is the product of the twists around it
(`LGT.SpaceTime.squareFlux`). Some of the vertices are bad, and between good neighbours the spins
satisfy the condition with the twist.

* `LGT.SpaceTime.exists_bad_between`: **if `c` has a nontrivial flux at the square `x`, and a
  trivial one at all squares but `x` and `y`, then a corner of `x` and a corner of `y` belong to
  one cluster of bad vertices**, neighbours if they are corners of one square.

*Proof.* The defect `φ(p, k) = f(p) c(p, k) f(p + k)⁻¹` has the same flux as `c`. It is trivial
between good vertices, so `x` has a bad corner. Let `C` be its cluster, and `φ_C` the part of `φ` at
the bonds that touch `C`. The bad corners of a square belong to one cluster, so at every square the
flux of `φ_C` is that of `φ` or trivial, and it is trivial if `C` has no corner there. The product
of the fluxes of any function of the bonds over all squares of the torus is trivial. So the flux at
`x` is balanced at another square, which can only be `y`. The holonomies of `c` around the torus do
not matter.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {M : ℕ} [NeZero M] {K : Type*} [CommGroup K]

/-- The product of a function of the bonds around a square. -/
def squareFlux (ψ : (Fin 2 → ZMod M) × Fin 2 → K) (p : Fin 2 → ZMod M) : K :=
  ψ (p, 0) * ψ (p + Pi.single 0 1, 1) / (ψ (p, 1) * ψ (p + Pi.single 1 1, 0))

/-- **The product of all fluxes on the torus is trivial.** -/
theorem prod_squareFlux (ψ : (Fin 2 → ZMod M) × Fin 2 → K) : ∏ p, squareFlux ψ p = 1 := by
  have h1 : ∀ i j : Fin 2, ∏ p : Fin 2 → ZMod M, ψ (p + Pi.single i 1, j) = ∏ p, ψ (p, j) :=
    fun i j ↦ Fintype.prod_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ ↦ rfl
  simp only [squareFlux, prod_div_distrib, prod_mul_distrib, h1]
  rw [mul_comm, div_self']

/-- The defect of the condition at a bond, for the twists `c`. -/
def linkDefect (c : (Fin 2 → ZMod M) × Fin 2 → K) (f : (Fin 2 → ZMod M) → K)
    (e : (Fin 2 → ZMod M) × Fin 2) : K := f e.1 * c e / f (e.1 + Pi.single e.2 1)

theorem squareFlux_linkDefect (c : (Fin 2 → ZMod M) × Fin 2 → K) (f : (Fin 2 → ZMod M) → K)
    (p : Fin 2 → ZMod M) : squareFlux (linkDefect c f) p = squareFlux c p := by
  have h3 : ∀ a b c s t : K, a * s / b * (b * t / c) = a / c * (s * t) := fun a b c s t ↦ by
    rw [mul_div_assoc', ← mul_assoc, div_mul_cancel, mul_assoc, mul_div_right_comm]
  simp only [squareFlux, linkDefect]
  rw [add_right_comm p (Pi.single 1 1), h3, h3, mul_div_mul_left_eq_div]

/-- **Two charges force a cluster of bad cells between them.** See the module docstring. -/
theorem exists_bad_between {c : (Fin 2 → ZMod M) × Fin 2 → K} {x y : Fin 2 → ZMod M}
    (hx : squareFlux c x ≠ 1) (hxy : ∀ p, p ≠ x → p ≠ y → squareFlux c p = 1)
    {Bad : (Fin 2 → ZMod M) → Prop} {f : (Fin 2 → ZMod M) → K}
    (hf : ∀ p k, ¬Bad p → ¬Bad (p + Pi.single k 1) → f p * c (p, k) = f (p + Pi.single k 1)) :
    ∃ u ∈ corners x 0 1, ∃ w ∈ corners y 0 1, Bad u ∧ Bad w ∧ (badGraph Bad).Reachable u w := by
  classical
  set φ := linkDefect c f with hφ
  have hgood : ∀ p k, ¬Bad p → ¬Bad (p + Pi.single k 1) → φ (p, k) = 1 := fun p k h1 h2 ↦ by
    rw [hφ, linkDefect, hf p k h1 h2, div_self']
  have hcomm : ∀ p : Fin 2 → ZMod M, p + Pi.single 1 1 + Pi.single 0 1 =
      p + Pi.single 0 1 + Pi.single 1 1 := fun p ↦ add_right_comm _ _ _
  -- the bonds of a square
  have hsq : ∀ ψ : (Fin 2 → ZMod M) × Fin 2 → K, ∀ p, (∀ q k, q ∈ corners p 0 1 →
      q + Pi.single k 1 ∈ corners p 0 1 → ψ (q, k) = 1) → squareFlux ψ p = 1 := fun ψ p h ↦ by
    rw [squareFlux, h p 0 (by simp [corners]) (by simp [corners]),
      h _ 1 (by simp [corners]) (by simp [corners]),
      h p 1 (by simp [corners]) (by simp [corners]),
      h _ 0 (by simp [corners]) (by rw [hcomm]; simp [corners])]
    simp
  have hsq' : ∀ ψ ψ' : (Fin 2 → ZMod M) × Fin 2 → K, ∀ p, (∀ q k, q ∈ corners p 0 1 →
      q + Pi.single k 1 ∈ corners p 0 1 → ψ (q, k) = ψ' (q, k)) →
        squareFlux ψ p = squareFlux ψ' p := fun ψ ψ' p h ↦ by
    rw [squareFlux, squareFlux, h p 0 (by simp [corners]) (by simp [corners]),
      h _ 1 (by simp [corners]) (by simp [corners]),
      h p 1 (by simp [corners]) (by simp [corners]),
      h _ 0 (by simp [corners]) (by rw [hcomm]; simp [corners])]
  -- a bad corner of `x`
  obtain ⟨u, hu, huB⟩ : ∃ u ∈ corners x 0 1, Bad u := by
    by_contra! h
    refine hx ?_
    rw [← squareFlux_linkDefect c f]
    exact hsq _ _ fun q k h1 h2 ↦ hgood q k (h q h1) (h _ h2)
  by_contra! hno
  let In : (Fin 2 → ZMod M) → Prop := fun p ↦ Bad p ∧ (badGraph Bad).Reachable u p
  let ψ : (Fin 2 → ZMod M) × Fin 2 → K := fun e ↦
    if In e.1 ∨ In (e.1 + Pi.single e.2 1) then φ e else 1
  have hsame : ∀ p q, Near p q → In p → Bad q → In q := fun p q hpq hp hq ↦ by
    refine ⟨hq, ?_⟩
    by_cases h : p = q
    · rw [← h]; exact hp.2
    · exact hp.2.trans (SimpleGraph.Adj.reachable (show (badGraph Bad).Adj p q from
        ⟨h, ⟨hp.1, hq⟩, hpq⟩))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  -- the flux of the part of the cluster
  have hin : ∀ p, (∃ q ∈ corners p 0 1, In q) → squareFlux ψ p = squareFlux c p := by
    rintro p ⟨w, hw, hwC⟩
    rw [← squareFlux_linkDefect c f]
    refine hsq' _ _ _ fun q k hq hq' ↦ ?_
    simp only [ψ]
    split_ifs with h
    · rfl
    · rw [not_or] at h
      exact (hgood q k (fun h5 ↦ h.1 (hsame w q ⟨p, 0, 1, h01, hw, hq⟩ hwC h5))
        fun h5 ↦ h.2 (hsame w _ ⟨p, 0, 1, h01, hw, hq'⟩ hwC h5)).symm
  have hout : ∀ p, (∀ q ∈ corners p 0 1, ¬In q) → squareFlux ψ p = 1 := fun p h ↦
    hsq _ _ fun q k h1 h2 ↦ ite_eq_right (not_or.2 ⟨h q h1, h _ h2⟩)
  have h1 := prod_squareFlux ψ
  rw [prod_eq_single x (fun p _ hp ↦ ?_) fun h ↦ (h (mem_univ x)).elim,
    hin x ⟨u, hu, huB, SimpleGraph.Reachable.refl u⟩] at h1
  · exact hx h1
  · by_cases hpC : ∃ q ∈ corners p 0 1, In q
    · by_cases hpy : p = y
      · subst hpy
        obtain ⟨w, hw, hwC⟩ := hpC
        exact (hno u hu w hw huB hwC.1 hwC.2).elim
      · rw [hin p hpC, hxy p hp hpy]
    · push Not at hpC
      exact hout p hpC

end LGT.SpaceTime

end
