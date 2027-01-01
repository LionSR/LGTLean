/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.HaarHolonomy
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Haar law of an open or closed path

A single occurrence of one link suffices for the holonomy to have Haar law.
The averaging identity below allows arbitrary continuous tests, including
products of traces of different powers, as needed in the glueball problem
of `mission.yaml`.
-/

open MeasureTheory

namespace LGT

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V E : Type*} {Λ : Lattice V E}

namespace YangMills

/-- Holonomy along a fixed path is continuous in the link variables. -/
theorem continuous_holonomy : ∀ {x y : V} (p : Λ.Path x y),
    Continuous fun u : E → G ↦ p.holonomy u
  | _, _, .nil _ => continuous_const
  | _, _, .forward e p => (continuous_apply e).mul (continuous_holonomy p)
  | _, _, .backward e p => (continuous_apply e).inv.mul (continuous_holonomy p)

end YangMills

namespace CompactGroup

variable [Fintype E] [DecidableEq E] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- Integrating any continuous test of the holonomy of a path that uses some
link just once gives the single-group Haar integral. The traversed link may
have either orientation. -/
theorem integral_holonomy {x y : V} (p : Λ.Path x y) {e : E}
    (he : p.linkList.count e = 1) {f : G → ℂ} (hf : Continuous f) :
    ∫ g, f (p.holonomy g) ∂Measure.pi (fun _ : E ↦ μ) = ∫ h, f h ∂μ := by
  let ν := Measure.pi (fun _ : E ↦ μ)
  let F : G → (E → G) → ℂ := fun h g ↦ f (p.holonomy (g * Pi.mulSingle e h))
  have hc : Continuous (Function.uncurry F) :=
    hf.comp ((YangMills.continuous_holonomy p).comp
      (continuous_snd.mul ((continuous_mulSingle e).comp continuous_fst)))
  have ht (h : G) : ∫ g, F h g ∂ν = ∫ g, f (p.holonomy g) ∂ν :=
    integral_mul_right_eq_self (fun g ↦ f (p.holonomy g)) (Pi.mulSingle e h)
  have ha (a b : G) : ∫ h, f (a * h * b) ∂μ = ∫ h, f h ∂μ :=
    (integral_mul_left_eq_self (fun h ↦ f (h * b)) a).trans (integral_mul_right_eq_self f b)
  have hh (g : E → G) : ∫ h, F h g ∂μ = ∫ h, f h ∂μ := by
    obtain ⟨_, _, u, v, hu, hv, hp⟩ := p.exists_split_of_count_eq_one (G := G) he
    have hs {i j : V} (q : Λ.Path i j) (hq : e ∉ q.linkList) (h : G) :
        q.holonomy (g * Pi.mulSingle e h) = q.holonomy g := by
      apply q.holonomy_congr
      intro a hmem
      have hne : a ≠ e := fun h ↦ hq (h ▸ hmem)
      simp [hne]
    rcases hp with hp | hp
    · simp only [F, hp, hs u hu, hs v hv, Pi.mul_apply, Pi.mulSingle_eq_same]
      simpa only [mul_assoc] using ha (u.holonomy g * g e) (v.holonomy g)
    · simp only [F, hp, hs u hu, hs v hv, Pi.mul_apply, Pi.mulSingle_eq_same, mul_inv_rev]
      have h := integral_inv_eq_self (fun h ↦ f (u.holonomy g * h * ((g e)⁻¹ * v.holonomy g))) μ
      simpa only [mul_assoc] using h.trans (ha _ _)
  have h := integral_integral_swap (μ := μ) (ν := ν) (f := F)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [ht, hh, integral_const, probReal_univ, one_smul] at h
  exact h

end CompactGroup

end LGT
