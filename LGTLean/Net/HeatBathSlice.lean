/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ActivationStability
import LGTLean.Net.BlockEntropy
import LGTLean.Net.ContinuousDepth

/-!
# Lifting local entropy inequalities from fixed exterior conditions

A slice varies an embedded family of coordinates. Both the entropy of
any sub-block and the angular energy disintegrate *without changing the
constants*. No regularity of a conditional optimizer in the exterior
configuration is needed.

For compact families of local actions, bounds on the two communication
heights give inverse rates with a common prefactor for every fixed
positive slack. This permits continuously varying boundary conditions.
-/

noncomputable section

open Finset Real MeasureTheory

namespace LGT.HeatBath

variable {E I G : Type*} [TopologicalSpace G] (j : I ↪ E) (x : E → G)

/-- Use the new spins at the embedded coordinates and `x` elsewhere. -/
def slice : C(I → G, E → G) where
  toFun y := Function.extend j y x
  continuous_toFun := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : ∃ i, j i = e
    · obtain ⟨i, rfl⟩ := he
      simp only [j.injective.extend_apply]
      exact continuous_apply _
    · simp only [Function.extend_apply' _ _ _ he]
      exact continuous_const

@[simp] theorem slice_apply (y : I → G) (i : I) : slice j x y (j i) = y i :=
  j.injective.extend_apply y x i

theorem slice_outside (y : I → G) (e : E) (he : ¬∃ i, j i = e) :
    slice j x y e = x e := Function.extend_apply' _ _ _ he

theorem slice_self : slice j x (x ∘ j) = x := by
  funext e
  by_cases he : ∃ i, j i = e
  · obtain ⟨i, rfl⟩ := he
    exact slice_apply _ _ _ _
  · exact slice_outside _ _ _ _ he

variable [DecidableEq E] [DecidableEq I]

theorem slice_update (y : I → G) (i : I) (t : G) :
    slice j x (Function.update y i t) = Function.update (slice j x y) (j i) t := by
  funext e
  by_cases he : ∃ a, j a = e
  · obtain ⟨a, rfl⟩ := he
    by_cases ha : a = i
    · simp [ha]
    · simp [ha]
  · rw [Function.update_of_ne (show e ≠ j i from fun h ↦ he ⟨i, h.symm⟩),
      slice_outside _ _ _ _ he, slice_outside _ _ _ _ he]

variable [Fintype E] [Fintype I] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)]

/-- Averaging any subfamily of the embedded coordinates commutes with slicing. -/
theorem resample_comp_slice (s : Finset I) (f : C(E → G, ℝ)) :
    (resample μ (s.image j) f).comp (slice j x) =
      resample (fun i ↦ μ (j i)) s (f.comp (slice j x)) := by
  induction s using Finset.induction_on with
  | empty => ext y; simp [resample_apply]
  | @insert i s hi ih =>
    rw [image_insert, ← singleton_union, ← singleton_union, ← resample_resample,
      ← resample_resample, ← ih]
    ext y
    simp only [ContinuousMap.comp_apply, resample_singleton, slice_update]

omit [DecidableEq I] in
theorem resample_slice (f : C(E → G, ℝ)) :
    resample μ (univ.image j) f x = mean (fun i ↦ μ (j i)) (f.comp (slice j x)) := by
  classical
  have he := DFunLike.congr_fun (resample_comp_slice j x μ univ f) (x ∘ j)
  rwa [ContinuousMap.comp_apply, slice_self, resample_univ] at he

namespace Weight

variable (W : Weight E G)

theorem proj_comp_slice (s : Finset I) (f : C(E → G, ℝ)) :
    (W.proj μ (s.image j) f).comp (slice j x) =
      (W.precompose (slice j x)).proj (fun i ↦ μ (j i)) s (f.comp (slice j x)) := by
  ext y
  rw [ContinuousMap.comp_apply, proj_apply, proj_apply]
  exact congrArg₂ (· / ·) (DFunLike.congr_fun (resample_comp_slice j x μ s (W.val * f)) y)
    (DFunLike.congr_fun (resample_comp_slice j x μ s W.val) y)

private def entropyDensity (A : Finset E) (f : C(E → G, ℝ)) : C(E → G, ℝ) :=
  W.val * (xlogx f - xlogx (W.proj μ A f))

private theorem mean_entropyDensity (A : Finset E) (f : C(E → G, ℝ)) :
    mean μ (W.entropyDensity μ A f) = W.entropyOf μ A f := by
  rw [entropyDensity, mul_sub, map_sub, entropyOf]
  rfl

private theorem resample_entropyDensity (s : Finset I) (f : C(E → G, ℝ)) :
    resample μ (univ.image j) (W.entropyDensity μ (s.image j) f) x =
      (W.precompose (slice j x)).entropyOf (fun i ↦ μ (j i)) s (f.comp (slice j x)) := by
  rw [resample_slice, ← mean_entropyDensity]
  apply congrArg
  ext y
  have he := DFunLike.congr_fun (W.proj_comp_slice j x μ s f) y
  simp only [ContinuousMap.comp_apply] at he
  simp only [entropyDensity, xlogx, mul_apply, sub_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, he, precompose]

variable {μ W} {K : ℝ}

/-- Tensorization conditional on each fixed exterior gives the same
tensorization constant inside the ambient law. -/
theorem Tensorizes.of_slice (h : ∀ x, (W.precompose (slice j x)).Tensorizes
    (fun i ↦ μ (j i)) univ K) : W.Tensorizes μ (univ.image j) K := by
  intro F
  have hh : resample μ (univ.image j) (W.entropyDensity μ (univ.image j) F.val) ≤
      K • ∑ i, resample μ (univ.image j) (W.entropyDensity μ {j i} F.val) := by
    refine ContinuousMap.le_def.mpr fun x ↦ ?_
    rw [resample_entropyDensity, smul_apply, smul_eq_mul, sum_apply]
    have he (i : I) := W.resample_entropyDensity j x μ {i} F.val
    simp only [image_singleton] at he
    simp_rw [he]
    exact (h x).entropyOf_le (fun y ↦ (F.pos _).le)
  have hm := mean_mono μ hh
  simpa only [map_smul, map_sum, mean_resample, mean_entropyDensity, sum_image j.injective.injOn,
    entropy_eq_entropyOf, smul_eq_mul] using hm

section Angular

variable (ν : Measure Circle) [IsProbabilityMeasure ν]

/-- Local angular log-Sobolev inequality in inverse-rate convention.
On `univ` this uses the full set of test functions. -/
def AngularLSI (W : Weight E Circle) (A : Finset E) (L : ℝ) : Prop :=
  ∀ (f : C(E → Circle, ℝ)) (D : E → C(E → Circle, ℝ)), HasAngularGradient f D →
    W.entropyOf (fun _ ↦ ν) A (f ^ 2) ≤ L * ∑ e ∈ A, W.sq (fun _ ↦ ν) (D e)

variable {ν} {U Z : Weight E Circle} {A : Finset E} {L L' : ℝ}

theorem angularLSI_iff (hL : 0 < L) :
    U.AngularLSI ν univ L ↔ L⁻¹ ∈ U.gradientEntropyRates ν Set.univ := by
  constructor
  · intro h f _ D hd
    exact (inv_mul_le_iff₀ hL).mpr (h f D hd)
  · intro h f D hd
    exact (inv_mul_le_iff₀ hL).mp (h f (Set.mem_univ f) D hd)

theorem AngularLSI.mono (h : U.AngularLSI ν A L) (hle : L ≤ L') :
    U.AngularLSI ν A L' := fun f D hd ↦
  (h f D hd).trans (mul_le_mul_of_nonneg_right hle
    (sum_nonneg fun _ _ ↦ U.sq_nonneg _ _))

theorem AngularLSI.compare (h : U.AngularLSI ν A L) (hL : 0 ≤ L) {b c : ℝ}
    (hb : 0 ≤ b) (h₁ : ∀ x, Z.val x ≤ b * U.val x) (h₂ : ∀ x, U.val x ≤ c * Z.val x) :
    Z.AngularLSI ν A (b * c * L) := by
  intro f D hd
  have he := sum_le_sum (s := A) fun i _ ↦ U.sq_le_mul (fun _ ↦ ν) h₂ (D i)
  rw [← mul_sum] at he
  refine (Z.entropyOf_le_mul _ h₁ A (show 0 ≤ f ^ 2 from fun x ↦ _root_.sq_nonneg (f x))).trans ?_
  apply (mul_le_mul_of_nonneg_left ((h f D hd).trans (mul_le_mul_of_nonneg_left he hL)) hb).trans_eq
  ring

theorem AngularLSI.of_slice (h : ∀ x, (U.precompose (slice j x)).AngularLSI ν univ L) :
    U.AngularLSI ν (univ.image j) L := by
  intro f D hd
  let μ : E → Measure Circle := fun _ ↦ ν
  have hh : resample μ (univ.image j) (U.entropyDensity μ (univ.image j) (f ^ 2)) ≤
      L • ∑ i, resample μ (univ.image j) (U.val * (D (j i)) ^ 2) := by
    refine ContinuousMap.le_def.mpr fun x ↦ ?_
    have h' : HasAngularGradient (f.comp (slice j x)) (fun i ↦ (D (j i)).comp (slice j x)) := by
      intro i y
      simpa only [ContinuousMap.comp_apply, slice_update, slice_apply] using!
        hd (j i) (slice j x y)
    rw [resample_entropyDensity, smul_apply, smul_eq_mul, sum_apply]
    have he (i : I) : resample μ (univ.image j) (U.val * (D (j i)) ^ 2) x =
        (U.precompose (slice j x)).sq (fun _ ↦ ν) ((D (j i)).comp (slice j x)) := by
      rw [resample_slice, sq]
      congr 1
    have hf : (f ^ 2).comp (slice j x) = (f.comp (slice j x)) ^ 2 := by
      ext y
      simp
    rw [hf]
    simp_rw [he]
    exact h x _ _ h'
  have hm := mean_mono μ hh
  simpa only [map_smul, map_sum, mean_resample, mean_entropyDensity, sum_image j.injective.injOn,
    sq, smul_eq_mul, μ] using hm

theorem BlockEntropy.angularLSI {ι : Type*} {B : Finset ι} {T : ι → Finset E} {δ : ℕ}
    (h : U.BlockEntropy (fun _ ↦ ν) B T K) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hd : ∀ e, #{i ∈ B | e ∈ T i} ≤ δ) (hl : ∀ i ∈ B, U.AngularLSI ν (T i) L) :
    U.AngularLSI ν univ (K * L * δ) := by
  intro f D hg
  exact h.bound hK hL hd (show 0 ≤ f ^ 2 from fun x ↦ _root_.sq_nonneg (f x))
    (fun e ↦ U.sq_nonneg _ (D e)) (fun i hi ↦ hl i hi f D hg)

end Angular

end Weight

namespace Landscape

variable {E : Type*} [DecidableEq E] [Fintype E]
  (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {S : Set C(E → Circle, ℝ)} {J D ε : ℝ}

private theorem fixed_lower {A : C(E → Circle, ℝ)} {z : E → Circle}
    (h : Passes A z J) (g : ContinuousPasses A z D) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β →
      (gibbs A β 0).Tensorizes (fun _ ↦ ν) univ (C * exp (β * (J + ε))) ∧
      (gibbs A β 0).AngularLSI ν univ (C * exp (β * (D + ε))) := by
  obtain ⟨a, ha, hh⟩ := h.tensorizes (fun _ ↦ ν) (lt_add_of_pos_right J he)
  obtain ⟨b, hb, hg⟩ := g.gradient_lower ν (lt_add_of_pos_right D he)
  refine ⟨max a b, ha.trans_le (le_max_left _ _), fun β hβ ↦ ?_⟩
  have hw : Law A β 0 (gibbs A β 0) := fun _ ↦ rfl
  refine ⟨(hh hβ hw).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le), ?_⟩
  have hh' := (Weight.angularLSI_iff (show 0 < b * exp (β * (D + ε)) by positivity)).mpr
    (hg hβ hw Set.univ)
  exact hh'.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

omit [DecidableEq E] [Fintype E] in
private theorem near_density {A A' : C(E → Circle, ℝ)} {β b c : ℝ} (hβ : 0 ≤ β)
    (hd : dist A' A < ε) {W : Weight E Circle}
    (hb : 0 < b)
    (h₁ : ∀ x, W.val x ≤ b * exp (β * -A' x)) (h₂ : ∀ x, exp (β * -A' x) ≤ c * W.val x) :
    (∀ x, W.val x ≤ b * exp (β * ε) * (gibbs A β 0).val x) ∧
    ∀ x, (gibbs A β 0).val x ≤ c * exp (β * ε) * W.val x := by
  have he (x) : |A' x - A x| < ε := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt hd
  have hv (x) : (gibbs A β 0).val x = exp (β * -A x) := by simp [gibbs]
  constructor
  · intro x
    rw [hv, mul_assoc, ← exp_add, ← mul_add]
    exact (h₁ x).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp (he x)).1]) hβ)) hb.le)
  · intro x
    rw [hv, mul_comm c, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₂ x) (exp_pos _).le)
    rw [← exp_add, ← mul_add]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp (he x)).2]) hβ)

/-- Uniform activation estimates over a compact family with common
bounds on the two depths. Multiplying the law by an arbitrary constant
has no effect since the comparison enters through the product `b * c`. -/
theorem compact_lower (hs : IsCompact S)
    (hp : ∀ A ∈ S, ∃ z, Passes A z J ∧ ContinuousPasses A z D) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A ∈ S, ∀ {β b c : ℝ}, 0 ≤ β → 0 < b → 0 < c →
      ∀ W : Weight E Circle,
      (∀ x, W.val x ≤ b * exp (β * -A x)) → (∀ x, exp (β * -A x) ≤ c * W.val x) →
      W.Tensorizes (fun _ ↦ ν) univ (b * c * C * exp (β * (J + ε))) ∧
      W.AngularLSI ν univ (b * c * C * exp (β * (D + ε))) := by
  obtain ⟨T, ht, htf, hcov⟩ := hs.finite_cover_balls (show 0 < ε / 4 by positivity)
  let := htf.fintype
  choose z h₁ h₂ using fun A : T ↦ hp A.val (ht A.property)
  choose k hk h using fun A : T ↦ fixed_lower ν (h₁ A) (h₂ A) (half_pos he)
  obtain ⟨u, hu⟩ := Finite.bddAbove_range k
  refine ⟨max 1 u, by positivity, ?_⟩
  intro B hB β b c hβ hb hc W hw hw'
  obtain ⟨A, ha, hd⟩ := Set.mem_iUnion₂.mp (hcov hB)
  obtain ⟨hg, hg'⟩ := near_density hβ (Metric.mem_ball.mp hd) hb hw hw'
  let i : T := ⟨A, ha⟩
  have hi := hk i
  have hle (d : ℝ) : b * exp (β * (ε / 4)) * (c * exp (β * (ε / 4))) *
      (k i * exp (β * (d + ε / 2))) ≤ b * c * max 1 u * exp (β * (d + ε)) := by
    calc
      _ = b * c * k i * exp (β * (d + ε)) := by
        rw [show β * (d + ε) = β * (ε / 4) + β * (ε / 4) + β * (d + ε / 2) by ring,
          exp_add, exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hu (Set.mem_range_self i)).trans (le_max_right _ _)) (by positivity)) (by positivity)
  obtain ⟨hT, hG⟩ := h i β hβ
  exact ⟨(hT.compare (by positivity) (by positivity) hg hg').mono (hle J),
    (hG.compare (by positivity) (by positivity) hg hg').mono (hle D)⟩

end Landscape

end LGT.HeatBath
