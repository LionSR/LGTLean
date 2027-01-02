/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FreeLimit
import LGTLean.Examples.IsingBoundary.SlabMesh
import LGTLean.Examples.IsingBoundary.Symmetry

/-!
# A quantitative boundary lower bound from failure of the finite criterion

At a given coupling the only phase hypothesis is failure of the
criterion at every strictly larger coupling. Compactness of the
normalized moment vectors deals with equality at the transition.
No box estimate at the transition itself is required.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (HasFiniteCriterion pairCharge)

variable {L : ℕ} [NeZero L] {a b β A c : ℝ}

local notation "𝕁" => (Fin 2 → ZMod L) → ZMod 2
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a (-(2 * β))

theorem face_of_mesh_lower (ha : 0 < a) (hβ : β < 0)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    {T : ℕ} [NeZero T] {j₀ : ZMod L}
    (he : ∀ᶠ m : ℕ in atTop, ∃ j : Fin 2, c ≤
      faceResponse L (T * (m + 1)) (stepTime (-(2 * β)) m) (Real.tanh (a / (m + 1))) 0
        (Pi.single j j₀)) :
    c ≤ boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge 0 (Pi.single 0 j₀)) := by
  have hb : 0 < -(2 * β) := by linarith
  by_contra! h
  have hu (j : Fin 2) := free_end_eventually_lt ha hb hi T (Pi.single j j₀)
    (c := c) (by
      have hh := boundary_pair_axis ha hb hi 0 j j₀
      rw [zero_add] at hh
      exact hh.trans_lt h)
  obtain ⟨m, ⟨j, hj⟩, hm⟩ := (he.and (eventually_all.mpr hu)).exists
  exact hj.not_gt (hm j)

theorem face_of_failure (ha : 0 < a) (hβ : β < 0) (hA : a ≤ A)
    (hno : ¬ HasFiniteCriterion a β)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    {r : ℕ} (hr : 1 ≤ r) (hr' : 4 * r + 1 ≤ L) :
    1 / (65536 * (8 * (1024 + A)) ^ 2 * (L : ℝ) ^ 16) ≤
      boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge 0 (Pi.single 0 (2 * r))) := by
  obtain ⟨T, hT, he⟩ := mesh_face ha hβ hA hno hr hr'
  have : NeZero T := ⟨hT.ne'⟩
  exact face_of_mesh_lower ha hβ hi he

/-- Closed graph of the moment eigenvector, projected to the coupling. -/
theorem closed_amplitude_lower (b c : ℝ) (u : 𝕁) :
    IsClosed {k : ℝ | ∃ h : 𝕁 → ℝ, IsMoment h ∧ c ≤ h u ∧
      ∃ s : ℝ, squareAction L k b h = s • h} := by
  let X := {h : 𝕁 → ℝ | IsMoment h}
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_moment _)
  let F (z : ℝ × X) := squareAction L z.1 b z.2.val
  have hx : Continuous (fun z : ℝ × X ↦ z.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hv (v : 𝕁) : Continuous (fun z : ℝ × X ↦ z.2.val v) :=
    (continuous_apply v).comp hx
  have hf : Continuous F := by
    refine continuous_pi fun v ↦ ?_
    simp only [F, squareAction, momentAction_apply]
    exact (continuous_finsetSum _ (fun j _ ↦ continuous_fst.mul (hv _))).add
      (continuous_const.mul (hv v))
  let Y := {z : ℝ × X | c ≤ z.2.val u ∧ F z = (F z 0) • z.2.val}
  have hy : IsClosed Y := (isClosed_le (continuous_const (y := c)) (hv u)).inter
    (isClosed_eq hf (((continuous_apply 0).comp hf).smul hx))
  have he : {k : ℝ | ∃ h : 𝕁 → ℝ, IsMoment h ∧ c ≤ h u ∧
      ∃ s : ℝ, squareAction L k b h = s • h} = Prod.fst '' Y := by
    ext k
    constructor
    · rintro ⟨h, hh, hu, s, hs⟩
      refine ⟨(k, ⟨h, hh⟩), ⟨hu, ?_⟩, rfl⟩
      change squareAction L k b h = squareAction L k b h 0 • h
      rw [hs, Pi.smul_apply, hh.zero, smul_eq_mul, mul_one]
    · rintro ⟨z, ⟨hu, hz⟩, rfl⟩
      exact ⟨_, z.2.property, hu, _, hz⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hy

theorem critical_face (ha : 0 < a) (hβ : β < 0) (hA : a < A)
    (hno : ∀ y, a < y → ¬ HasFiniteCriterion y β)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    {r : ℕ} (hr : 1 ≤ r) (hr' : 4 * r + 1 ≤ L) :
    1 / (65536 * (8 * (1024 + A)) ^ 2 * (L : ℝ) ^ 16) ≤
      boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge 0 (Pi.single 0 (2 * r))) := by
  let c := 1 / (65536 * (8 * (1024 + A)) ^ 2 * (L : ℝ) ^ 16)
  let u : 𝕁 := pairCharge 0 (Pi.single 0 (2 * r))
  have hb : 0 < -(2 * β) := by linarith
  have hc : a ∈ closure (Set.Ioc a A) := by
    rw [closure_Ioc hA.ne]
    exact ⟨le_rfl, hA.le⟩
  have he : ∃ h : 𝕁 → ℝ, IsMoment h ∧ c ≤ h u ∧
      ∃ s : ℝ, squareAction L a (-(2 * β)) h = s • h := by
    refine closure_minimal ?_ (closed_amplitude_lower (-(2 * β)) c u) hc
    rintro y ⟨hy, hA'⟩
    obtain ⟨j, hj⟩ := Finite.exists_max
      (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) y (-(2 * β))).eigenvalues
    exact ⟨_, (ground_moment (ha.trans hy) hb hj).2,
      face_of_failure (ha.trans hy) hβ hA' (hno y hy) hj hr hr', _, boundary_eigenvector j⟩
  obtain ⟨h, hh, hu, s, hs⟩ := he
  rw [(hh.eq_ground ha hb hs hi).2]
  exact hu

end LGT.Ising.Boundary
