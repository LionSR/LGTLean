/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupLattice.ShiftLattice
import LGTLean.Net.LimitGroundState

/-!
# The tori converge to the infinite lattice

Let local operators be given on the links, the plaquettes and the stars of the vertices of `ℤ^d`,
and the same for the tori `(ℤ/L)^d`, cut open and placed around the origin.

`LGT.GroupLattice.convergesTermwise_family`: **if the operators of the torus agree with those of
`ℤ^d` near the origin, the potentials `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) +
h Σ_e (1 - P'_e)` of the tori converge to that of `ℤ^d`, also if the couplings `b` and `h`
converge.**

The states of a link are indexed by any set.
-/

open Finset Filter Topology Function ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.GroupLattice

open Z2 (isNearShift_addRight isNearShift_torusShift torusShift)

/-- **The tori with couplings that converge.** See the module docstring. -/
theorem convergesTermwise_family {d : ℕ} (G : Type*) [Group G] {κ : Type*} (hd : 0 < d) (a J : ℝ)
    {b h : ℕ → ℝ} {b₀ h₀ M' M : ℝ} (hb : Tendsto b atTop (𝓝 b₀)) (hM' : ∀ n, |b n| ≤ M')
    (hh : Tendsto h atTop (𝓝 h₀)) (hM : ∀ n, |h n| ≤ M) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop)
    {P P' : (Fin d → ℤ) × Fin d → ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 _ κ}
    {Q : Equiv.Perm ℤ → (Fin d → ℤ) × Plane d →
      ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 _ κ}
    {R : Equiv.Perm ℤ → (Fin d → ℤ) → ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 _ κ}
    (hP : CellSystem.IsLocalFamily (fun e ↦ {e}) P)
    (hQ : ∀ s, CellSystem.IsLocalFamily (fun p ↦ ((shiftSystem d s).plaq p).2.links) (Q s))
    (hR : ∀ s, CellSystem.IsLocalFamily (shiftSystem d s).linksAt (R s))
    (hP' : CellSystem.IsLocalFamily (fun e ↦ {e}) P')
    (hQc : ∀ {s s' : Equiv.Perm ℤ} {R₀ : ℕ}, (∀ x : ℤ, x.natAbs ≤ R₀ + 1 → s x = s' x) →
      ∀ p : (Fin d → ℤ) × Plane d, size p.1 ≤ R₀ + 1 → Q s p = Q s' p)
    (hRc : ∀ {s s' : Equiv.Perm ℤ} {R₀ : ℕ}, (∀ x : ℤ, x.natAbs ≤ R₀ + 1 → s.symm x = s'.symm x) →
      ∀ v : Fin d → ℤ, size v ≤ R₀ + 1 → R s v = R s' v) :
    ConvergesTermwise atTop
      (fun n ↦ (shiftSystem d (torusShift (L n))).familyPotential P (Q (torusShift (L n)))
        (R (torusShift (L n))) P' a (b n) J (h n))
      (fun n ↦ univ.map (torusPlacement G hd (L n)).link)
      ((shiftSystem d (Equiv.addRight 1)).familyPotential P (Q (Equiv.addRight 1))
        (R (Equiv.addRight 1)) P' a b₀ J h₀)
      (fun e ↦ size e.1) 2 (2 * d + 4) (strength d |a| M' |J| M) (d * 3 ^ d) where
  limit := isFiniteRange_shift_family isNearShift_addRight hP (hQ _) (hR _) hP' le_rfl
    (le_of_tendsto hb.abs (Eventually.of_forall hM')) le_rfl
      (le_of_tendsto hh.abs (Eventually.of_forall hM))
  finite n := isFiniteRange_shift_family (isNearShift_torusShift (L n)) hP (hQ _) (hR _) hP' le_rfl
    (hM' n) le_rfl (hM n)
  ball_subset R₀ := by
    filter_upwards [hL.eventually_gt_atTop (2 * R₀)] with n hn e he
    exact mem_torusLinks hd (by omega)
  tendsto Z := by
    have hcont : Continuous fun x : ℝ × ℝ ↦ (shiftSystem d (Equiv.addRight 1)).familyPotential P
        (Q (Equiv.addRight 1)) (R (Equiv.addRight 1)) P' a x.1 J x.2 Z := by
      simp only [CellSystem.familyPotential, Pi.add_apply, Potential.ofCover]
      exact (continuous_const.add (continuous_finsetSum _ fun p _ ↦
        (Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)).add
          (continuous_const.add (continuous_finsetSum _ fun e _ ↦
            (Complex.continuous_ofReal.comp continuous_snd).smul continuous_const))
    refine ((hcont.tendsto (b₀, h₀)).comp (hb.prodMk_nhds hh)).congr' ?_
    filter_upwards [hL.eventually_gt_atTop (2 * (Z.sup fun e ↦ size e.1) + 4)] with n hn
    have h1 : ∀ x : ℤ, x.natAbs ≤ (Z.sup fun e ↦ size e.1) + 1 →
        Equiv.addRight 1 x = torusShift (L n) x := fun x hx ↦
      (Z2.torusShift_eq (L n) (by omega)).symm
    have h2 : ∀ x : ℤ, x.natAbs ≤ (Z.sup fun e ↦ size e.1) + 1 →
        (Equiv.addRight 1).symm x = (torusShift (L n)).symm x := fun x hx ↦
      (Z2.torusShift_symm_eq (L n) (by omega)).symm
    exact familyPotential_congr isNearShift_addRight (isNearShift_torusShift (L n)) h1 h2
      (fun p hp ↦ hQc h1 p hp) (fun v hv ↦ hRc h2 v hv) a (b n) J (h n)
      fun e he ↦ Finset.le_sup (f := fun e ↦ size e.1) he

end LGT.GroupLattice

end
