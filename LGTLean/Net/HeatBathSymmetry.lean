/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductHeatBath
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.UrysohnsLemma

/-!
# Extending a heat-bath bound by a local symmetry

Suppose a compact group acts coordinatewise, preserving the reference laws and the weight.
Suppose its support lies in a region `A` and one further site `e`, where the action is
transitive. Given Poincaré bounds on `A` and the support, their maximum suffices for `insert e A`.
This can be iterated without any loss or commutativity assumption on the different groups.

The invariant part of a function is controlled by the bound on `A`. Its orthogonal complement
has zero average over the support. The key fact is that the two parts are orthogonal *also
for each single-site form*, since conditional expectations preserve invariance.

This file belongs with the product heat-bath forms when their interface moves to QICLean.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.HeatBath.Weight

variable {E G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Fintype E] [DecidableEq E]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)] (W : Weight E G)
  {A B M : Finset E} {K K' : ℝ}

/-- A bound on the inverse heat-bath gap in a region, uniformly in the exterior spins. -/
def Poincare (A : Finset E) (K : ℝ) : Prop :=
  ∀ f, W.energy μ A f ≤ K * ∑ e ∈ A, W.energy μ {e} f

/-- With full support it suffices to exhibit two configurations differing
only in the indicated region to prove strict positivity of its energy. -/
theorem energy_pos_of_ne [(Measure.pi μ).IsOpenPosMeasure]
    {f : C(E → G, ℝ)} {x y : E → G} (hxy : ∀ i ∉ A, x i = y i) (hne : f x ≠ f y) :
    0 < W.energy μ A f := by
  let P := W.proj μ A f
  have h : ∃ z, f z ≠ P z := by
    by_contra! he
    exact hne ((he x).trans ((W.proj_off μ A f (fun i hi ↦ hxy i hi)).trans (he y).symm))
  obtain ⟨z, hz⟩ := h
  let H := W.val * (f - P) ^ 2
  exact H.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _)
    (fun t ↦ mul_nonneg (W.pos t).le (_root_.sq_nonneg _))
    (x := z) (mul_pos (W.pos z) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))).ne'

variable {μ W}

theorem Poincare.mono (h : W.Poincare μ A K) (hK : K ≤ K') : W.Poincare μ A K' :=
  fun f ↦ (h f).trans (mul_le_mul_of_nonneg_right hK
    (sum_nonneg fun e _ ↦ W.energy_nonneg μ {e} f))

/-- A one-coordinate test gives an inverse gap at least one on every nonempty
region when the reference measure has full support and spins are nontrivial. -/
theorem Poincare.one_le [Nontrivial G] [(Measure.pi μ).IsOpenPosMeasure]
    (h : W.Poincare μ A K) (hA : A.Nonempty) : 1 ≤ K := by
  obtain ⟨e, he⟩ := hA
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  obtain ⟨g, ha, hb, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X := G) (x := a)) (isClosed_singleton (X := G) (x := b))
    (Set.disjoint_singleton.mpr hab)
  let f : C(E → G, ℝ) := ⟨fun x ↦ g (x e), g.continuous.comp (continuous_apply _)⟩
  let x : E → G := fun _ ↦ a
  let y := Function.update x e b
  have hp : 0 < W.energy μ {e} f := by
    apply W.energy_pos_of_ne μ (x := x) (y := y)
      (fun i hi ↦ (Function.update_of_ne (by simpa using hi) _ _).symm)
    have h₀ : f x = 0 := ha (Set.mem_singleton _)
    have h₁ : f y = 1 := by
      change g (Function.update x e b e) = _
      rw [Function.update_self]
      exact hb (Set.mem_singleton _)
    rw [h₀, h₁]
    exact zero_ne_one
  have h₀ (b : E) (_ : b ∈ A) (hb : b ≠ e) : W.energy μ {b} f = 0 := by
    have ho : Off {b} f := fun _ _ hx ↦ congrArg g (hx e (by simp [Ne.symm hb]))
    rw [energy, W.proj_fixed μ ho, sub_self, sq_zero]
  have ht := (W.energy_mono μ (singleton_subset_iff.mpr he) f).trans (h f)
  rw [sum_eq_single_of_mem e he h₀] at ht
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using ht) hp

/-- Comparing two weights costs just the ratio of the extremal relative densities. -/
theorem Poincare.compare {U : Weight E G} (h : U.Poincare μ A K) (hK : 0 ≤ K)
    {b c : ℝ} (hb : 0 ≤ b) (h₁ : ∀ x, W.val x ≤ b * U.val x)
    (h₂ : ∀ x, U.val x ≤ c * W.val x) : W.Poincare μ A (b * c * K) := by
  intro f
  have he := sum_le_sum (s := A) fun e _ ↦ U.energy_le_mul μ h₂ {e} f
  rw [← mul_sum] at he
  refine (W.energy_le_mul μ h₁ A f).trans ?_
  calc b * U.energy μ A f
      ≤ b * (K * (c * ∑ e ∈ A, W.energy μ {e} f)) :=
        mul_le_mul_of_nonneg_left ((h f).trans (mul_le_mul_of_nonneg_left he hK)) hb
    _ = _ := by ring

/-- Restoring one bounded factor costs its oscillation ratio, independently of its support. -/
theorem Poincare.mul_factor {U : Weight E G} (h : U.Poincare μ A K) (hK : 0 ≤ K)
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) {φ : C(E → G, ℝ)}
    (hφ : ∀ x, a ≤ φ x ∧ φ x ≤ r * a) (he : ∀ x, W.val x = φ x * U.val x) :
    W.Poincare μ A (r * K) := by
  rw [show r * K = r * a * a⁻¹ * K by field_simp]
  apply h.compare hK (by positivity)
  · intro x
    rw [he]
    exact mul_le_mul_of_nonneg_right (hφ x).2 (U.pos x).le
  · intro x
    rw [he, le_inv_mul_iff₀ ha]
    exact mul_le_mul_of_nonneg_right (hφ x).1 (U.pos x).le

variable (μ)

/-- The two-region inequality for a cut. -/
theorem Cut.energy_union_le {r : ℝ} (h : W.Cut A B r) (hr : 0 ≤ r) (f : C(E → G, ℝ)) :
    W.energy μ (A ∪ B) f ≤ r * (W.energy μ A f + W.energy μ B f) := by
  obtain ⟨L, D, hL, hD, hw⟩ := h
  let U : Weight E G := ⟨L.val * D.val, fun x ↦ mul_pos (L.pos x) (D.pos x)⟩
  have hc : U.Cut A B 1 :=
    ⟨L, D, hL, hD, fun x ↦ ⟨le_rfl, (one_mul _).symm.le⟩⟩
  have hm (S : Finset E) : U.energy μ S f ≤ W.energy μ S f :=
    (U.energy_le_mul μ (U := W) (r := 1)
      (fun x ↦ (hw x).1.trans (one_mul _).symm.le) S f).trans (one_mul _).le
  have hp := hc.proj_off μ (U.proj_off μ B f)
  have he : U.energy μ (A ∪ B) (U.proj μ A f) ≤ U.energy μ B f := by
    refine (U.energy_le μ _ ((U.proj_off μ A (U.proj μ B f)).union hp)).trans ?_
    rw [← map_sub]
    exact U.sq_proj_le μ A _
  refine (W.energy_le_mul μ (U := U) (fun x ↦ (hw x).2) _ f).trans
    (mul_le_mul_of_nonneg_left ?_ hr)
  rw [← U.energy_add_energy_proj μ (subset_union_left (s₁ := A) (s₂ := B))]
  exact add_le_add (hm _) (he.trans (hm _))

/-- It suffices to control a cut in the law obtained by integrating some or all
of the overlap. Its variance is counted on both sides of the inequality. -/
theorem energy_union_of_marginal {q : ℝ} (hA : M ⊆ A) (hB : M ⊆ B)
    (hc : (W.marginal μ M).Cut A B q) (hq : 1 ≤ q) (f : C(E → G, ℝ)) :
    W.energy μ (A ∪ B) f ≤ q * (W.energy μ A f + W.energy μ B f) := by
  have hu := hA.trans (subset_union_left (s₂ := B))
  have hg := W.proj_off μ M f
  have h := hc.energy_union_le μ (zero_le_one.trans hq) (W.proj μ M f)
  rw [W.energy_marginal μ hu hg, W.energy_marginal μ hA hg, W.energy_marginal μ hB hg] at h
  rw [← W.energy_add_energy_proj μ hu f, ← W.energy_add_energy_proj μ hA f,
    ← W.energy_add_energy_proj μ hB f]
  nlinarith only [h, W.energy_nonneg μ M f, mul_nonneg
    (sub_nonneg.mpr hq) (W.energy_nonneg μ M f)]

/-- Combine overlapping local estimates. This bound uses the maximum
multiplicity two of the covering, independently of the size of the overlap. -/
theorem Poincare.union_of_marginal {μ : E → Measure G} [∀ e, IsProbabilityMeasure (μ e)]
    {W : Weight E G} (ha : W.Poincare μ A K) (hb : W.Poincare μ B K) (hK : 0 ≤ K)
    (hA : M ⊆ A) (hB : M ⊆ B) {q : ℝ} (hc : (W.marginal μ M).Cut A B q) (hq : 1 ≤ q) :
    W.Poincare μ (A ∪ B) (2 * q * K) := by
  intro f
  have h (S : Finset E) (hs : S ⊆ A ∪ B) (hp : W.Poincare μ S K) :
      W.energy μ S f ≤ K * ∑ e ∈ A ∪ B, W.energy μ {e} f :=
    (hp f).trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ ↦ W.energy_nonneg μ _ _)) hK)
  refine (energy_union_of_marginal μ hA hB hc hq f).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (h A subset_union_left ha) (h B subset_union_right hb))
    (zero_le_one.trans hq)).trans_eq ?_
  ring

variable {μ}

omit [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A finite region can be filled by insertions preserving a property if every
maximal intermediate region with that property contains all sites. -/
theorem extend_by_insert {P : Finset E → Prop} (h : P A) (hab : A ⊆ B)
    (hclose : ∀ S, A ⊆ S → S ⊆ B → P S →
      (∀ e ∈ B, P (insert e S) → e ∈ S) → B ⊆ S) : P B := by
  classical
  let F := {S ∈ B.powerset | A ⊆ S ∧ P S}
  have ha : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hab, subset_rfl, h⟩
  obtain ⟨S, hs, hm⟩ := F.exists_max_image card ⟨A, ha⟩
  obtain ⟨hsb, has, hp⟩ := mem_filter.mp hs
  have hsb := mem_powerset.mp hsb
  suffices B ⊆ S from (Subset.antisymm this hsb).symm ▸ hp
  apply hclose S has hsb hp
  intro e he hpe
  have hme := hm (insert e S) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset he hsb), has.trans (subset_insert _ _), hpe⟩)
  by_contra hne
  rw [card_insert_of_notMem hne] at hme
  omega

/-! ### A coordinatewise symmetry -/

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A continuous coordinatewise action on spins, preserving the reference laws and the
Boltzmann weight. Its support need not be minimal. -/
structure Symmetry (μ : E → Measure G) (W : Weight E G) (H : Type*) [Group H]
    [TopologicalSpace H] (M : Finset E) where
  /-- The action at a single site. -/
  act : E → H → G → G
  continuous : ∀ e, Continuous (act e).uncurry
  mul : ∀ e h k x, act e (h * k) x = act e h (act e k x)
  fixed : ∀ e ∉ M, ∀ h x, act e h x = x
  preserving : ∀ e h, MeasurePreserving (act e h) (μ e) (μ e)
  invariant : ∀ h x, W.val (fun e ↦ act e h (x e)) = W.val x

namespace Symmetry

variable (σ : Symmetry μ W H M)

/-- Simultaneous action on configurations. -/
def shift (h : H) (x : E → G) := fun e ↦ σ.act e h (x e)

/-- Invariance on each orbit. -/
def Fixed (f : C(E → G, ℝ)) : Prop := ∀ h x, f (σ.shift h x) = f x

omit [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [IsTopologicalGroup H] [∀ e, IsProbabilityMeasure (μ e)] in
theorem fixed_of_off {f : C(E → G, ℝ)} (hf : Off M f) : σ.Fixed f :=
  fun h x ↦ hf fun i hi ↦ σ.fixed i hi h (x i)

omit [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [IsTopologicalGroup H] [∀ e, IsProbabilityMeasure (μ e)] in
/-- For invariant functions, adding a single site in the support does not change the
exterior algebra if the symmetry acts transitively there. -/
theorem off_insert {e : E} (ht : ∀ a b, ∃ h, σ.act e h a = b)
    (hm : M ⊆ insert e A) {g : C(E → G, ℝ)} (hfix : σ.Fixed g) (hg : Off A g) :
    Off (insert e A) g := by
  intro x y hxy
  obtain ⟨h, hh⟩ := ht (x e) (y e)
  refine (hfix h x).symm.trans (hg fun i hi ↦ ?_)
  by_cases he : i = e
  · subst i; exact hh
  · have hi' : i ∉ insert e A := fun h ↦ (mem_insert.mp h).elim he hi
    exact (σ.fixed i (fun h ↦ hi' (hm h)) _ _).trans (hxy i hi')

omit [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [IsTopologicalGroup H] in
theorem shift_preserving (h : H) :
    MeasurePreserving (σ.shift h) (Measure.pi μ) (Measure.pi μ) :=
  measurePreserving_pi μ μ fun e ↦ σ.preserving e h

omit [IsTopologicalGroup H] in
private theorem resample_shift (A : Finset E) {g : C(E → G, ℝ)} (hg : σ.Fixed g)
    (h : H) (x : E → G) : resample μ A g (σ.shift h x) = resample μ A g x := by
  have hf : Continuous fun y ↦ g (A.piecewise y (σ.shift h x)) := by
    refine g.continuous.comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i ∈ A
    · simp only [piecewise_eq_of_mem _ _ _ hi]
      exact continuous_apply i
    · simp only [piecewise_eq_of_notMem _ _ _ hi]
      exact continuous_const
  have hs := σ.shift_preserving h
  have hh (y : E → G) : A.piecewise (σ.shift h y) (σ.shift h x) =
      σ.shift h (A.piecewise y x) := by
    funext i
    by_cases hi : i ∈ A <;> simp [shift, hi]
  rw [resample_apply, resample_apply]
  refine (congrArg (fun ν ↦ ∫ y, g (A.piecewise y (σ.shift h x)) ∂ν) hs.map_eq.symm).trans ?_
  rw [integral_map hs.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp; rw [hh, hg h])

omit [IsTopologicalGroup H] in
/-- A transitive symmetry removes all dependence of the marginal on the last
site of its support once it is independent of the other sites. -/
theorem off_marginal_insert {e : E} {J : Finset E} (ht : ∀ a b, ∃ h, σ.act e h a = b)
    (hm : M ⊆ insert e A) (h : Off A (W.marginal μ J).val) :
    Off (insert e A) (W.marginal μ J).val :=
  σ.off_insert ht hm (σ.resample_shift J σ.invariant) h

omit [IsTopologicalGroup H] in
theorem proj_fixed {f : C(E → G, ℝ)} (hf : σ.Fixed f) (A : Finset E) :
    σ.Fixed (W.proj μ A f) := by
  have hw : σ.Fixed W.val := σ.invariant
  have hwf : σ.Fixed (W.val * f) := fun h x ↦ by
    rw [mul_apply, mul_apply, hw h x, hf h x]
  intro h x
  rw [proj_apply, proj_apply, σ.resample_shift A hwf, σ.resample_shift A hw]

variable [CompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (ν : Measure H) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]

omit [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [IsTopologicalGroup H] [∀ e, IsProbabilityMeasure (μ e)]
  [CompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
theorem continuous_shift : Continuous (Function.uncurry σ.shift) :=
  continuous_pi fun e ↦ (σ.continuous e).comp
    (continuous_fst.prodMk ((continuous_apply e).comp continuous_snd))

/-- Orthogonal averaging over the local compact group. -/
def average (f : C(E → G, ℝ)) : C(E → G, ℝ) :=
  ⟨fun x ↦ ∫ h, f (σ.shift h x) ∂ν, by
    have h := continuous_parametric_integral_of_continuous (μ := ν)
      (f := fun x h ↦ f (σ.shift h x))
      (f.continuous.comp (σ.continuous_shift.comp continuous_swap)) isCompact_univ
    simpa using h⟩

omit [DecidableEq E] [BorelSpace G] [∀ e, IsProbabilityMeasure (μ e)]
  [SecondCountableTopology H] in
theorem average_fixed (f : C(E → G, ℝ)) : σ.Fixed (σ.average ν f) := by
  intro k x
  have hm (h : H) : σ.shift h (σ.shift k x) = σ.shift (h * k) x :=
    funext fun e ↦ (σ.mul e h k _).symm
  simp only [average, ContinuousMap.coe_mk, hm]
  exact integral_mul_right_eq_self (fun h ↦ f (σ.shift h x)) k

omit [DecidableEq E] [IsTopologicalGroup H] [ν.IsMulRightInvariant] in
private theorem mean_average (f : C(E → G, ℝ)) :
    mean μ (σ.average ν f) = mean μ f := by
  have hc : Continuous fun p : (E → G) × H ↦ f (σ.shift p.2 p.1) :=
    f.continuous.comp (σ.continuous_shift.comp continuous_swap)
  change (∫ x, ∫ h, f (σ.shift h x) ∂ν ∂Measure.pi μ) = ∫ x, f x ∂Measure.pi μ
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  have hm (h : H) : ∫ x, f (σ.shift h x) ∂Measure.pi μ = ∫ x, f x ∂Measure.pi μ := by
    have hp := σ.shift_preserving h
    rw [← integral_map hp.measurable.aemeasurable f.continuous.aestronglyMeasurable, hp.map_eq]
  simp [hm]

omit [DecidableEq E] [IsTopologicalGroup H] [ν.IsMulRightInvariant] in
private theorem orthogonal (f : C(E → G, ℝ)) {g : C(E → G, ℝ)} (hg : σ.Fixed g) :
    mean μ (W.val * ((f - σ.average ν f) * g)) = 0 := by
  have h : σ.average ν (W.val * (f * g)) = W.val * (σ.average ν f * g) := by
    ext x
    have hw : σ.Fixed W.val := σ.invariant
    unfold Fixed at hw hg
    simp only [average, ContinuousMap.coe_mk, mul_apply, hw, hg, integral_const_mul,
      integral_mul_const]
  rw [sub_mul, mul_sub, map_sub, ← h, mean_average, sub_self]

omit [DecidableEq E] in
private theorem sq_add (f : C(E → G, ℝ)) {g : C(E → G, ℝ)} (hg : σ.Fixed g) :
    W.sq μ (f - g) =
      W.sq μ (σ.average ν f - g) + W.sq μ (f - σ.average ν f) := by
  have h := σ.orthogonal ν f (g := σ.average ν f - g) fun h x ↦ by
    rw [sub_apply, sub_apply, σ.average_fixed ν f h x, hg h x]
  set a := σ.average ν f
  rw [sq, sq, sq, show W.val * (f - g) ^ 2 = W.val * (a - g) ^ 2 + W.val * (f - a) ^ 2 +
      (W.val * ((f - a) * (a - g)) + W.val * ((f - a) * (a - g))) by ring,
    map_add, map_add, map_add, h, add_zero, add_zero]

/-- Splitting off the invariant part loses nothing in any regional form. -/
private theorem energy_add (f : C(E → G, ℝ)) (A : Finset E) :
    W.energy μ A (σ.average ν f) + W.energy μ A (f - σ.average ν f) = W.energy μ A f := by
  set a := σ.average ν f
  have h := σ.orthogonal ν f (g := a - W.proj μ A a) fun h x ↦ by
    have ha : σ.Fixed a := σ.average_fixed ν f
    rw [sub_apply, sub_apply, ha h x, σ.proj_fixed ha A h x]
  have h' := W.orthogonal μ a (W.proj_off μ A (f - a))
  let m := W.proj μ A (f - a)
  let q := W.proj μ A a
  have hz : mean μ (W.val * (((f - a) - m) * (a - q))) = 0 := by
    rw [sub_mul, mul_sub, map_sub, mul_comm m, h, h', sub_self]
  have he : f - W.proj μ A f = (a - q) + ((f - a) - m) := by
    unfold q m
    rw [map_sub]
    abel
  unfold energy sq
  rw [he, show W.val * (a - q + (f - a - m)) ^ 2 =
    W.val * (a - q) ^ 2 + W.val * (f - a - m) ^ 2 +
      (W.val * ((f - a - m) * (a - q)) + W.val * ((f - a - m) * (a - q))) by ring,
    map_add, map_add, map_add, hz, add_zero, add_zero]

omit [IsTopologicalGroup H] [ν.IsMulRightInvariant] in
private theorem sq_sub_average (f : C(E → G, ℝ)) :
    W.sq μ (f - σ.average ν f) ≤ W.energy μ M (f - σ.average ν f) := by
  let u := f - σ.average ν f
  let p := W.proj μ M u
  have h := σ.orthogonal ν f (σ.fixed_of_off (W.proj_off μ M u))
  have he := W.orthogonal μ u (W.proj_off μ M u)
  change mean μ (W.val * (u * p)) = 0 at h
  change mean μ (W.val * ((u - p) * p)) = 0 at he
  rw [sub_mul, mul_sub, map_sub, h, zero_sub, neg_eq_zero] at he
  have hp : W.sq μ p = 0 := by rw [sq, pow_two, he]
  have hi := W.energy_add_sq_proj μ M u
  rw [show W.proj μ M u = p from rfl, hp, add_zero] at hi
  exact hi.ge

/-- Only the fluctuation along the symmetry orbit has to be controlled by
the local energy. No bound is needed for the invariant part on the support. -/
theorem poincare_insert_of_orbit {e : E} (ht : ∀ a b, ∃ h, σ.act e h a = b)
    (hm : M ⊆ insert e A) (hK : 0 ≤ K) (ha : W.Poincare μ A K)
    (hs : ∀ f, W.sq μ (f - σ.average ν f) ≤
      K * ∑ i ∈ M, W.energy μ {i} (f - σ.average ν f)) :
    W.Poincare μ (insert e A) K := by
  intro f
  let g := σ.average ν f
  let u := f - g
  have hfix := σ.proj_fixed (σ.average_fixed ν f) A
  have hoff := σ.off_insert ht hm hfix (W.proj_off μ A g)
  refine (W.energy_le μ f hoff).trans ?_
  rw [σ.sq_add ν f hfix]
  have hsum (S : Finset E) (hS : S ⊆ insert e A) (v : C(E → G, ℝ)) :
      ∑ i ∈ S, W.energy μ {i} v ≤ ∑ i ∈ insert e A, W.energy μ {i} v :=
    sum_le_sum_of_subset_of_nonneg hS fun i _ _ ↦ W.energy_nonneg μ _ _
  have h₁ := (ha g).trans
    (mul_le_mul_of_nonneg_left (hsum A (subset_insert _ _) g) hK)
  have h₂ := (hs f).trans
    (mul_le_mul_of_nonneg_left (hsum M hm u) hK)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add, ← sum_add_distrib]
  exact le_of_eq (congrArg _ (sum_congr rfl fun i _ ↦ σ.energy_add ν f {i}))

include ν in
/-- **A local transitive symmetry extends the region at no cost.** It suffices to have the
same bound on the old region and on the support of the action. The two regions can overlap
arbitrarily. -/
theorem poincare_insert {e : E} (ht : ∀ a b, ∃ h, σ.act e h a = b)
    (hm : M ⊆ insert e A) (hK : 0 ≤ K) (ha : W.Poincare μ A K) (hs : W.Poincare μ M K) :
    W.Poincare μ (insert e A) K := by
  exact σ.poincare_insert_of_orbit ν ht hm hK ha fun f ↦
    (σ.sq_sub_average ν f).trans (hs _)

end Symmetry
end LGT.HeatBath.Weight
