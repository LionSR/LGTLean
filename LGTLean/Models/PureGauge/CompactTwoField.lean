/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.LargeGroupEnergy
import LGTLean.Net.ExcitedDensities
import LGTLean.Net.InvariantL2
import LGTLean.Realization.CompactLatticeL2
import LGTLean.Realization.CompactRegularRep
import LGTLean.Realization.HaarPath
import LGTLean.Realization.LinkSlice

/-!
# The lowest energy in two fields for a compact gauge group

Let `G` be a compact group with a countable base and the normalized Haar measure `μ`, for instance
`SU(N)`, and let `B ⊆ G` be a measurable neighbourhood of `1`. On `L²(G^E)`, `E` the links of a
finite graph with plaquettes, let

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`,

with `P_e` the projection on the functions that do not change if `U_e` is multiplied by an element
of `G` (`LGT.CompactGroup.fluxFree`), `R_v` that on the functions that are invariant under the gauge
transformations at `v` (`LGT.CompactGroup.chargeFree`), and `Q_p`, `P'_e` those on the functions
that vanish unless the holonomy of `p`, or `U_e`, is in `B` (`LGT.CompactGroup.nearlyFlat`,
`LGT.CompactGroup.nearlyAligned`). The energy of a function is the quadratic form
`LGT.CompactGroup.twoFieldForm`.

* `LGT.CompactGroup.le_twoFieldForm`: **every function has at least the energy
  `(1 - √μ(B)) m ‖f‖²`**, `m = min (a |E| + h |E|) (min (b |P| + h |E|) (a |E| + J |V|))`.
* `LGT.CompactGroup.exists_twoFieldForm_le`: if `B` is invariant under conjugation, there is a
  function `f ≠ 0` with at most the energy `m ‖f‖²`.
* `LGT.CompactGroup.lowestEnergy_mem`, and `LGT.CompactGroup.lowestEnergy_pure_mem` for the
  gauge-invariant functions without the last two terms: so **the infimum of the energy is between
  `(1 - √μ(B)) m` and `m`**.

* `LGT.CompactGroup.exists_small_neighbourhood`: an infinite compact group has such sets `B` of
  arbitrarily small measure.

*Proof.* The set of the `k ∈ G` with `x k y ∈ B` has the measure `μ(B)`. So a function that is
invariant under the multiplications of a link, or under the gauge transformations at a vertex, is
nearly orthogonal to the functions with support in `B` (`LGT.sq_norm_inner_le`). The upper bound is
from the constant function and the indicators of two sets of positive measure.

**Finite groups.** A finite group with the discrete topology is a compact group, its Haar measure is
the normalized counting measure, and for `B = {1}` the operators are those of
`LGTLean/Models/PureGauge/LargeGroupEnergy.lean`, with `√μ(B) = 1/√q`. That file has in addition
that the infimum is an eigenvalue, and the densities in the ground states. This comparison is a
remark, not a theorem.

**What is not proved.** Whether the infimum is an eigenvalue for an infinite group. The electric
term is not the Casimir operator, and the term of the plaquettes is not that of Wilson. Nothing is
said on a transition.
-/

open Finset MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT.CompactGroup

open GroupElement (gaugeAct HasUniformLinks)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] (Λ : Lattice V E)
  (plaq : P → Σ x : V, Λ.Path x x) (B : Set G)

/-- The functions that do not change if `U_e` is multiplied by an element of `G`. -/
def fluxFree (e : E) : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
  invariantL2 (act := fun (k : G) (U : E → G) ↦ Pi.mulSingle e k * U) fun _ ↦
    measurePreserving_mul_left _ _

/-- The functions that are invariant under the gauge transformations at `v`. -/
def chargeFree (v : V) : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
  invariantL2 (act := fun (k : G) (U : E → G) ↦ gaugeAct (Λ := Λ) (Pi.mulSingle v k) U) fun _ ↦
    measurePreserving_gaugeAct μ Λ _

/-- The functions that vanish unless the holonomy of `p` is in `B`. -/
def nearlyFlat (p : P) : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
  supportedL2 _ {U | (plaq p).2.holonomy U ∈ B}

/-- The functions that vanish unless `U_e` is in `B`. -/
def nearlyAligned (e : E) : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
  supportedL2 _ {U | U e ∈ B}

instance (e : E) : CompleteSpace (fluxFree (E := E) μ e) := by unfold fluxFree; infer_instance

instance (v : V) : CompleteSpace (chargeFree μ Λ v) := by unfold chargeFree; infer_instance

instance (p : P) : CompleteSpace (nearlyFlat μ Λ plaq B p) := by unfold nearlyFlat; infer_instance

instance (e : E) : CompleteSpace (nearlyAligned (E := E) μ B e) := by
  unfold nearlyAligned; infer_instance

/-- **The energy in two fields** of a function in `L²(G^E)`, the quadratic form
`a Σ_e ‖(1 - P_e) f‖² + b Σ_p ‖(1 - Q_p) f‖² + J Σ_v ‖(1 - R_v) f‖² + h Σ_e ‖(1 - P'_e) f‖²`. -/
def twoFieldForm (a b J h : ℝ) (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) : ℝ :=
  a * excitedForm (fluxFree μ) f + b * excitedForm (nearlyFlat μ Λ plaq B) f +
    (J * excitedForm (chargeFree μ Λ) f + h * excitedForm (nearlyAligned μ B) f)

variable {μ Λ plaq B}

omit [SecondCountableTopology G] in
theorem twoFieldForm_nonneg {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) : 0 ≤ twoFieldForm μ Λ plaq B a b J h f :=
  add_nonneg (add_nonneg (mul_nonneg ha (excitedForm_nonneg _))
    (mul_nonneg hb (excitedForm_nonneg _))) (add_nonneg (mul_nonneg hJ (excitedForm_nonneg _))
      (mul_nonneg hh (excitedForm_nonneg _)))

/-! ### Nearly orthogonal functions -/

omit [CompactSpace G] [IsProbabilityMeasure μ] [Fintype E] in
omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem measurable_holonomy : ∀ {x y : V} (p : Λ.Path x y),
    Measurable fun U : E → G ↦ p.holonomy U
  | _, _, .nil _ => measurable_const
  | _, _, .forward e p => (measurable_pi_apply e).mul (measurable_holonomy p)
  | _, _, .backward e p => (measurable_pi_apply e).inv.mul (measurable_holonomy p)

omit [SecondCountableTopology G] in
theorem measure_mul_mul_mem (hB : MeasurableSet B) (x y : G) : μ {k | x * k * y ∈ B} = μ B := by
  have h1 := ((measurePreserving_mul_right μ y).comp
    (measurePreserving_mul_left μ x)).measure_preimage hB.nullMeasurableSet
  exact h1

omit [SecondCountableTopology G] in
theorem measure_mul_inv_mul_mem (hB : MeasurableSet B) (x y : G) :
    μ {k | x * k⁻¹ * y ∈ B} = μ B := by
  have h1 := (((measurePreserving_mul_right μ y).comp (measurePreserving_mul_left μ x)).comp
    (Measure.measurePreserving_inv μ)).measure_preimage hB.nullMeasurableSet
  exact h1

omit [CompactSpace G] [Fintype E] in
theorem measurable_linkAct (e : E) :
    Measurable fun p : G × (E → G) ↦ Pi.mulSingle e p.1 * p.2 := by
  refine measurable_pi_iff.2 fun e' ↦ ?_
  refine Measurable.mul ?_ ((measurable_pi_apply e').comp measurable_snd)
  by_cases h : e' = e
  · subst h
    simpa using measurable_fst
  · simp [Pi.mulSingle_eq_of_ne h]

omit [CompactSpace G] [DecidableEq E] [Fintype V] [Fintype E] in
theorem measurable_vertexAct (v : V) :
    Measurable fun p : G × (E → G) ↦ gaugeAct (Λ := Λ) (Pi.mulSingle v p.1) p.2 := by
  have h1 : ∀ w, Measurable fun p : G × (E → G) ↦ (Pi.mulSingle v p.1 : V → G) w := fun w ↦ by
    by_cases h : w = v
    · subst h
      simpa using measurable_fst
    · simp [Pi.mulSingle_eq_of_ne h]
  exact measurable_pi_iff.2 fun e ↦
    ((h1 _).mul ((measurable_pi_apply e).comp measurable_snd)).mul (h1 _).inv

omit [TopologicalSpace
  G] [IsTopologicalGroup
  G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype E] in
theorem mulSingle_mul_eq_update (e : E) (k : G) (U : E → G) :
    Pi.mulSingle e k * U = Function.update U e (k * U e) := by
  funext e'
  by_cases h : e' = e
  · subst h; simp
  · simp [h]

omit [DecidableEq V] [Fintype V] [Fintype P] in
/-- Zero flux of a link and a holonomy in `B` are nearly exclusive. -/
theorem fluxFree_nearlyFlat (hB : MeasurableSet B) {p : P} {e : E}
    (hp : #(plaq p).2.links = (plaq p).2.length) (he : e ∈ (plaq p).2.links)
    {f g : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)} (hf : f ∈ fluxFree μ e)
    (hg : g ∈ nearlyFlat μ Λ plaq B p) : ‖⟪f, g⟫_ℂ‖ ^ 2 ≤ μ.real B * ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  refine sq_norm_inner_le (ν := μ) _ (measurable_linkAct e) (measurable_holonomy _ hB)
    measureReal_nonneg (fun U ↦ ?_) hf hg
  rw [ofReal_measureReal]
  obtain ⟨x, y, h | h⟩ := Lattice.Path.exists_holonomy_update U (plaq p).2 hp he
  · refine le_trans (measure_mono fun k hk ↦ ?_) (measure_mul_mul_mem hB x (U e * y)).le
    change (plaq p).2.holonomy (Pi.mulSingle e k * U) ∈ B at hk
    rw [mulSingle_mul_eq_update, h] at hk
    exact show x * k * (U e * y) ∈ B by simpa only [mul_assoc] using hk
  · refine le_trans (measure_mono fun k hk ↦ ?_) (measure_mul_inv_mul_mem hB (x * (U e)⁻¹) y).le
    change (plaq p).2.holonomy (Pi.mulSingle e k * U) ∈ B at hk
    rw [mulSingle_mul_eq_update, h, _root_.mul_inv_rev] at hk
    exact show x * (U e)⁻¹ * k⁻¹ * y ∈ B by simpa only [mul_assoc] using hk

/-- Zero flux of a link and a value in `B` are nearly exclusive. -/
theorem fluxFree_nearlyAligned (hB : MeasurableSet B) {e : E}
    {f g : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)} (hf : f ∈ fluxFree μ e)
    (hg : g ∈ nearlyAligned μ B e) : ‖⟪f, g⟫_ℂ‖ ^ 2 ≤ μ.real B * ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  refine sq_norm_inner_le (ν := μ) _ (measurable_linkAct e) (measurable_pi_apply e hB)
    measureReal_nonneg (fun U ↦ ?_) hf hg
  rw [ofReal_measureReal]
  have h := measure_mul_mul_mem (μ := μ) hB 1 (U e)
  simp only [one_mul] at h
  simpa using h.le

omit [DecidableEq E] [Fintype V] in
/-- No charge at the source of a link and a value in `B` are nearly exclusive. -/
theorem chargeFree_nearlyAligned (hB : MeasurableSet B) {e : E} (he : Λ.src e ≠ Λ.dst e)
    {f g : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)} (hf : f ∈ chargeFree μ Λ (Λ.src e))
    (hg : g ∈ nearlyAligned μ B e) : ‖⟪f, g⟫_ℂ‖ ^ 2 ≤ μ.real B * ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  refine sq_norm_inner_le (ν := μ) _ (measurable_vertexAct _) (measurable_pi_apply e hB)
    measureReal_nonneg (fun U ↦ ?_) hf hg
  rw [ofReal_measureReal]
  have h := measure_mul_mul_mem (μ := μ) hB 1 (U e)
  simp only [one_mul] at h
  simpa [gaugeAct, Pi.mulSingle_eq_of_ne he.symm] using h.le

/-! ### The lower bound -/

open scoped Classical in
/-- **The lower bound for all functions.** Every plaquette has `r > 0` links and follows none twice,
every link is in the same number of plaquettes, no link is a loop, and the same number of links
begins at every vertex. -/
theorem le_twoFieldForm [Nonempty P] [Nonempty V] (hB : MeasurableSet B) (hB0 : μ B ≠ 0)
    {r k δ : ℕ} (hr : 0 < r) (hlen : ∀ p, #(plaq p).2.links = (plaq p).2.length)
    (hcard : ∀ p, #(plaq p).2.links = r) (haround : ∀ e, #{p | e ∈ (plaq p).2.links} = k)
    (HL : HasUniformLinks Λ δ) {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    (1 - √(μ.real B)) * min (a * Fintype.card E + h * Fintype.card E)
      (min (b * Fintype.card P + h * Fintype.card E) (a * Fintype.card E + J * Fintype.card V)) *
        ‖f‖ ^ 2 ≤ twoFieldForm μ Λ plaq B a b J h f := by
  by_cases hf : f = 0
  · rw [hf, norm_zero, sq, mul_zero, mul_zero]
    exact twoFieldForm_nonneg ha hb hJ hh _
  have hθ : 0 < μ.real B := ENNReal.toReal_pos hB0 (measure_ne_top _ _)
  obtain ⟨e, -⟩ := Finset.card_pos.1 (HL.card_out (Classical.arbitrary V) ▸ HL.pos)
  have : Nonempty E := ⟨e⟩
  have h1 := one_sub_sqrt_le_excitedMean (K := fluxFree (E := E) μ) (M := nearlyFlat μ Λ plaq B)
    (S := fun p ↦ (plaq p).2.links) hθ hr hcard (fun e ↦ by convert haround e)
    (fun p e he x hx y hy ↦ fluxFree_nearlyFlat hB (hlen p) he hx hy) hf
  have h2 := one_sub_sqrt_le_excitedMean (K := fluxFree (E := E) μ)
    (M := nearlyAligned (E := E) μ B)
    (S := fun e ↦ {e}) (k := 1) hθ one_pos (fun _ ↦ card_singleton _)
    (fun e ↦ card_eq_one.2 ⟨e, by ext; simp [eq_comm]⟩)
    (fun _ e he x hx y hy ↦ by
      rw [mem_singleton.1 he] at hx
      exact fluxFree_nearlyAligned hB hx hy) hf
  have h3 := one_sub_sqrt_le_excitedMean (K := nearlyAligned (E := E) μ B) (M := chargeFree μ Λ)
    (S := fun v ↦ {e | Λ.src e = v}) (k := 1) hθ HL.pos (fun v ↦ by convert HL.card_out v)
    (fun e ↦ card_eq_one.2 ⟨Λ.src e, by ext; simp [eq_comm]⟩) (fun v e he x hx y hy ↦ by
      rw [← (mem_filter.1 he).2] at hy
      rw [norm_inner_symm, mul_right_comm]
      exact chargeFree_nearlyAligned hB (HL.src_ne_dst e) hy hx) hf
  rw [add_comm] at h3
  have h4 := le_chain (A := a * Fintype.card E) (B := b * Fintype.card P) (C := J * Fintype.card V)
    (D := h * Fintype.card E) (by positivity) (by positivity) (by positivity) (by positivity)
    (excitedMean_nonneg f) (excitedMean_nonneg f) (excitedMean_nonneg f) (excitedMean_nonneg f)
    h1 h2 h3
  refine (mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖f‖)).trans_eq ?_
  rw [twoFieldForm, excitedForm_eq_mul, excitedForm_eq_mul (K := nearlyFlat μ Λ plaq B),
    excitedForm_eq_mul (K := chargeFree μ Λ), excitedForm_eq_mul (K := nearlyAligned μ B)]
  ring

/-! ### The upper bound -/

omit [SecondCountableTopology G] [DecidableEq E] [Fintype V] in
theorem gaugeInvariantL2_le_chargeFree (v : V) : gaugeInvariantL2 μ Λ ≤ chargeFree μ Λ v :=
  fun f hf ↦ mem_invariantL2_iff.2 fun k ↦
    (mem_gaugeInvariantL2_iff_ae μ Λ f).1 hf (Pi.mulSingle v k)

omit [SecondCountableTopology G] [DecidableEq V] [DecidableEq E] [Fintype V] in
/-- The indicator of a gauge-invariant set. -/
theorem indicator_mem_gaugeInvariantL2 {S : Set (E → G)} (hS : MeasurableSet S)
    (h : ∀ (k : V → G) U, gaugeAct (Λ := Λ) k U ∈ S ↔ U ∈ S) :
    indicatorConstLp 2 hS (measure_ne_top _ _) (1 : ℂ) ∈ gaugeInvariantL2 μ Λ :=
  (mem_gaugeInvariantL2_iff_ae μ Λ _).2 (mem_invariantL2_iff.1
    (indicator_mem_invariantL2 (fun k ↦ measurePreserving_gaugeAct μ Λ k) hS _ h))

/-- The set of the configurations with all holonomies in `B`. -/
def flatSet (plaq : P → Σ x : V, Λ.Path x x) (B : Set G) : Set (E → G) :=
  {U | ∀ p, (plaq p).2.holonomy U ∈ B}

omit [CompactSpace
  G] [SecondCountableTopology
  G] [MeasurableSpace G] [BorelSpace G] [DecidableEq V] [DecidableEq E] [Fintype V] in
omit [Fintype E] [Fintype P] in
/-- The configurations near `1` have all links and holonomies in `B`. -/
theorem eventually_mem [Finite E] [Finite P] (hB1 : B ∈ nhds 1) :
    ∀ᶠ U : E → G in nhds 1, U ∈ flatSet plaq B ∧ ∀ e, U e ∈ B := by
  refine Filter.Eventually.and ?_ ?_
  · refine Filter.eventually_all.2 fun p ↦ ?_
    have h1 := (YangMills.continuous_holonomy (G := G) (plaq p).2).tendsto 1
    rw [Lattice.Path.holonomy_one] at h1
    exact h1.eventually hB1
  · exact Filter.eventually_all.2 fun e ↦ (continuous_apply e).tendsto (1 : E → G) hB1

/-- **The upper bound**, from three functions. The first two are gauge invariant. -/
theorem exists_twoFieldForm_le (hB : MeasurableSet B) (hB1 : B ∈ nhds 1)
    (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) :
    (∃ f ∈ gaugeInvariantL2 μ Λ, f ≠ 0 ∧ twoFieldForm μ Λ plaq B a b J h f ≤
      (a * Fintype.card E + h * Fintype.card E) * ‖f‖ ^ 2) ∧
    (∃ f ∈ gaugeInvariantL2 μ Λ, f ≠ 0 ∧ twoFieldForm μ Λ plaq B a b J h f ≤
      (b * Fintype.card P + h * Fintype.card E) * ‖f‖ ^ 2) ∧
    ∃ f ≠ 0, twoFieldForm μ Λ plaq B a b J h f ≤
      (a * Fintype.card E + J * Fintype.card V) * ‖f‖ ^ 2 := by
  have hflat : MeasurableSet (flatSet plaq B) := by
    have : flatSet plaq B = ⋂ p, {U | (plaq p).2.holonomy U ∈ B} := by ext U; simp [flatSet]
    rw [this]
    exact MeasurableSet.iInter fun p ↦ measurable_holonomy _ hB
  have hall : MeasurableSet {U : E → G | ∀ e, U e ∈ B} := by
    have : {U : E → G | ∀ e, U e ∈ B} = ⋂ e, {U | U e ∈ B} := by ext U; simp
    rw [this]
    exact MeasurableSet.iInter fun e ↦ measurable_pi_apply e hB
  have hnhds := eventually_mem (plaq := plaq) hB1
  have hpos : ∀ {S : Set (E → G)}, S ∈ nhds 1 → (Measure.pi fun _ : E ↦ μ) S ≠ 0 := fun hS ↦
    (Measure.measure_pos_of_mem_nhds _ hS).ne'
  have hinv : ∀ (k : V → G) U, gaugeAct (Λ := Λ) k U ∈ flatSet plaq B ↔ U ∈ flatSet plaq B := by
    have h1 : ∀ (k : V → G) U, U ∈ flatSet plaq B → gaugeAct (Λ := Λ) k U ∈ flatSet plaq B :=
      fun k U hU p ↦ by
        rw [GroupElement.holonomy_gaugeAct]
        exact hconj _ _ (hU p)
    refine fun k U ↦ ⟨fun hU ↦ ?_, h1 k U⟩
    have h2 := h1 k⁻¹ _ hU
    rwa [GroupElement.gaugeAct_gaugeAct, inv_mul_cancel, GroupElement.gaugeAct_one] at h2
  refine ⟨⟨_, indicator_mem_gaugeInvariantL2 hflat hinv, indicator_ne_zero hflat _ (hpos (hnhds.mono
    fun U h ↦ h.1)), ?_⟩, ⟨_, indicator_mem_gaugeInvariantL2 MeasurableSet.univ fun _ _ ↦ by simp,
      indicator_ne_zero _ _ (by simp), ?_⟩, _,
        indicator_ne_zero (hflat.inter hall) (measure_ne_top _ _) (hpos hnhds), ?_⟩
  · rw [twoFieldForm, excitedForm_eq_zero (K := nearlyFlat μ Λ plaq B) fun p ↦
      indicator_mem_supportedL2 hflat _ (measurable_holonomy _ hB) fun U hU ↦ hU p,
      excitedForm_eq_zero (K := chargeFree μ Λ) fun v ↦ gaugeInvariantL2_le_chargeFree v
        (indicator_mem_gaugeInvariantL2 hflat hinv)]
    linarith [mul_excitedForm_le (fluxFree (E := E) μ) ha
        (indicatorConstLp 2 hflat (measure_ne_top _ _) (1 : ℂ)),
      mul_excitedForm_le (nearlyAligned (E := E) μ B) hh
        (indicatorConstLp 2 hflat (measure_ne_top _ _) (1 : ℂ))]
  · rw [twoFieldForm, excitedForm_eq_zero (K := fluxFree (E := E) μ) fun e ↦
      indicator_mem_invariantL2 _ MeasurableSet.univ _ fun _ _ ↦ by simp,
      excitedForm_eq_zero (K := chargeFree μ Λ) fun v ↦ gaugeInvariantL2_le_chargeFree v
        (indicator_mem_gaugeInvariantL2 MeasurableSet.univ fun _ _ ↦ by simp)]
    linarith [mul_excitedForm_le (nearlyFlat μ Λ plaq B) hb
        (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ)),
      mul_excitedForm_le (nearlyAligned (E := E) μ B) hh
        (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ))]
  · rw [twoFieldForm, excitedForm_eq_zero (K := nearlyFlat μ Λ plaq B) fun p ↦
      indicator_mem_supportedL2 (hflat.inter hall) _ (measurable_holonomy _ hB) fun U hU ↦ hU.1 p,
      excitedForm_eq_zero (K := nearlyAligned (E := E) μ B) fun e ↦
        indicator_mem_supportedL2 (hflat.inter hall) _ (measurable_pi_apply e hB) fun U hU ↦ hU.2 e]
    linarith [mul_excitedForm_le (fluxFree (E := E) μ) ha
        (indicatorConstLp 2 (hflat.inter hall) (measure_ne_top _ _) (1 : ℂ)),
      mul_excitedForm_le (chargeFree μ Λ) hJ
        (indicatorConstLp 2 (hflat.inter hall) (measure_ne_top _ _) (1 : ℂ))]

/-! ### The infimum of the energy -/

variable (μ Λ plaq B) in
/-- **The lowest energy** of the functions in a subspace `W` of `L²(G^E)`: the infimum of the
quadratic form over the functions of norm one. It need not be an eigenvalue. -/
def lowestEnergy (W : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))) (a b J h : ℝ) : ℝ :=
  lowestValue W (twoFieldForm μ Λ plaq B a b J h)

open scoped Classical in
/-- **The lowest energy in two fields** for a compact gauge group is between `(1 - √μ(B)) m` and
`m`, `m = min (a |E| + h |E|) (min (b |P| + h |E|) (a |E| + J |V|))`. See the module docstring. -/
theorem lowestEnergy_mem [Nonempty P] [Nonempty V] (hB : MeasurableSet B) (hB1 : B ∈ nhds 1)
    (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) {r k δ : ℕ} (hr : 0 < r)
    (hlen : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hcard : ∀ p, #(plaq p).2.links = r)
    (haround : ∀ e, #{p | e ∈ (plaq p).2.links} = k) (HL : HasUniformLinks Λ δ) {a b J h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    let m := min (a * Fintype.card E + h * Fintype.card E)
      (min (b * Fintype.card P + h * Fintype.card E) (a * Fintype.card E + J * Fintype.card V))
    (1 - √(μ.real B)) * m ≤ lowestEnergy μ Λ plaq B ⊤ a b J h ∧
      lowestEnergy μ Λ plaq B ⊤ a b J h ≤ m := by
  obtain ⟨⟨f₁, -, h₁⟩, ⟨f₂, -, h₂⟩, f₃, h₃⟩ := exists_twoFieldForm_le (μ := μ) (Λ := Λ)
    (plaq := plaq) hB hB1 hconj ha hb hJ hh
  have hpos := twoFieldForm_nonneg (μ := μ) (Λ := Λ) (plaq := plaq) (B := B) ha hb hJ hh
  exact ⟨le_lowestValue ⟨f₁, trivial, h₁.1⟩ fun f _ ↦ le_twoFieldForm hB
      (Measure.measure_pos_of_mem_nhds μ hB1).ne' hr hlen hcard haround HL ha hb hJ hh f,
    le_min (lowestValue_le hpos ⟨f₁, trivial, h₁⟩)
      (le_min (lowestValue_le hpos ⟨f₂, trivial, h₂⟩)
        (lowestValue_le hpos ⟨f₃, trivial, h₃⟩))⟩

open scoped Classical in
/-- **The lowest energy of the pure gauge theory**, over the gauge-invariant functions, is between
`(1 - √μ(B)) m` and `m`, `m = min (a |E|) (b |P|)`. -/
theorem lowestEnergy_pure_mem [Nonempty P] [Nonempty V] (hB : MeasurableSet B) (hB1 : B ∈ nhds 1)
    (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) {r k δ : ℕ} (hr : 0 < r)
    (hlen : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hcard : ∀ p, #(plaq p).2.links = r)
    (haround : ∀ e, #{p | e ∈ (plaq p).2.links} = k) (HL : HasUniformLinks Λ δ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - √(μ.real B)) * min (a * Fintype.card E) (b * Fintype.card P) ≤
        lowestEnergy μ Λ plaq B (gaugeInvariantL2 μ Λ) a b 0 0 ∧
      lowestEnergy μ Λ plaq B (gaugeInvariantL2 μ Λ) a b 0 0 ≤
        min (a * Fintype.card E) (b * Fintype.card P) := by
  obtain ⟨⟨f₁, hf₁, h₁⟩, ⟨f₂, hf₂, h₂⟩, -⟩ := exists_twoFieldForm_le (μ := μ) (Λ := Λ)
    (plaq := plaq) hB hB1 hconj ha hb le_rfl le_rfl
  simp only [zero_mul, add_zero] at h₁ h₂
  have hpos := twoFieldForm_nonneg (μ := μ) (Λ := Λ) (plaq := plaq) (B := B) ha hb le_rfl le_rfl
  refine ⟨le_lowestValue ⟨f₁, hf₁, h₁.1⟩ fun f _ ↦ ?_,
    le_min (lowestValue_le hpos ⟨f₁, hf₁, h₁⟩)
      (lowestValue_le hpos ⟨f₂, hf₂, h₂⟩)⟩
  have h3 := le_twoFieldForm (μ := μ) hB (Measure.measure_pos_of_mem_nhds μ hB1).ne' hr hlen hcard
    haround HL ha hb le_rfl le_rfl f
  rwa [zero_mul, zero_mul, add_zero, add_zero, min_comm (b * (Fintype.card P : ℝ)),
    ← min_assoc, min_self] at h3

/-! ### Small sets -/

omit [IsProbabilityMeasure μ] [CompactSpace G] [SecondCountableTopology G] in
/-- **A point has measure zero** in an infinite compact group. -/
theorem measure_singleton_eq_zero [T1Space G] [Infinite G] [IsProbabilityMeasure μ] (g : G) :
    μ {g} = 0 := by
  have hone : μ {(1 : G)} = 0 := by
    by_contra h
    have h2 : ∀ g : G, μ {g} = μ {(1 : G)} := fun g ↦ by
      have h3 := measure_preimage_mul μ g⁻¹ {(1 : G)}
      rw [← h3]
      congr 1
      ext x
      simp [eq_comm]
    have h4 := Measure.finite_const_le_meas_of_disjoint_iUnion μ (pos_iff_ne_zero.2 h)
      (As := fun g : G ↦ {g}) (fun g ↦ measurableSet_singleton g)
      (fun g g' hg ↦ Set.disjoint_singleton.2 hg) (measure_ne_top _ _)
    refine Set.infinite_univ (h4.subset fun g _ ↦ ?_)
    exact (h2 g).ge
  have h3 := measure_preimage_mul μ g⁻¹ {(1 : G)}
  rw [← hone, ← h3]
  congr 1
  ext x
  simp [eq_comm]

omit [IsProbabilityMeasure μ] [SecondCountableTopology G] in
/-- **Small neighbourhoods of `1` that are invariant under conjugation** in an infinite compact
group. -/
theorem exists_small_neighbourhood [T1Space G] [Infinite G] [IsProbabilityMeasure μ] {ε : ℝ}
    (hε : 0 < ε) : ∃ B : Set G, MeasurableSet B ∧ B ∈ nhds 1 ∧ (∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) ∧
      μ.real B < ε := by
  have h1 := measure_singleton_eq_zero (μ := μ) 1
  obtain ⟨U, hU, hUo, hUε⟩ := Set.exists_isOpen_lt_of_lt {(1 : G)} (ENNReal.ofReal ε)
    (by rw [h1]; exact ENNReal.ofReal_pos.2 hε)
  set B : Set G := {g | ∀ k : G, k * g * k⁻¹ ∈ U} with hB
  have hBo : IsOpen B := by
    refine isOpen_iff_mem_nhds.2 fun g hg ↦ ?_
    have h3 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := g)
      (P := fun g k : G ↦ k * g * k⁻¹ ∈ U) fun k _ ↦ by
        have h4 : Continuous fun p : G × G ↦ p.2 * p.1 * p.2⁻¹ := by fun_prop
        exact h4.continuousAt.eventually (hUo.mem_nhds (hg k))
    exact h3.mono fun g h k ↦ h k trivial
  have h1B : (1 : G) ∈ B := fun k ↦ by simpa using hU rfl
  refine ⟨B, hBo.measurableSet, hBo.mem_nhds h1B, fun k g hg k' ↦ ?_, ?_⟩
  · have h3 := hg (k' * k)
    rw [_root_.mul_inv_rev] at h3
    simpa only [mul_assoc] using h3
  · have h3 : B ⊆ U := fun g hg ↦ by simpa using hg 1
    exact (ENNReal.toReal_lt_of_lt_ofReal ((measure_mono h3).trans_lt hUε))

end LGT.CompactGroup

end
