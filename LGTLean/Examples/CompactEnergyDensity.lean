/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactEnergy
import LGTLean.Examples.LargeGroupEnergyDensity
import LGTLean.Realization.ProductTrial

/-!
# The energy per vertex converges for a compact gauge group

Let `G` be a compact group with a countable base, `B ⊆ G` measurable, and let `E₀(L)` be the infimum
of the energy in two fields on `L²` of the links of the torus `(ℤ/L)^d`
(`LGT.CompactGroup.lowestEnergy`), with couplings `a, b, J, h ≥ 0`.

* `LGT.CompactGroup.exists_compactEnergyDensity`: **`E₀(L) / L^d` converges as `L → ∞`**, over all
  `L`.

*Proof.* Let `c_L` be the infimum of the energy of those terms on the torus of side `L` that do not
cross the boundary of the cube `[0, L)^d`. If `k L ≤ M`, put `k^d` copies of a function for the side
`L` next to each other in the torus of side `M`. The energy of this product is at most `k^d` times
that of one copy, and the other terms cost at most their number times `a + b + J + h`
(`LGT.CompactGroup.cubeLowest_le`). So `c_L - w N_L`, `N_L` the number of the terms, is subadditive.
The terms across the boundary change the energy by `O(L^{d-1})`. Only products of functions are
used, no restriction of a function to a part of the links.

The limit is not computed here. Bounds of it are in `LGTLean/Examples/CompactEnergy.lean`. The
gauge-invariant functions of the pure theory are not treated.

For a finite group this is `LGT.GroupElement.exists_energyDensity_dimensions`, with the lowest
eigenvalue.
-/

open Finset Filter Topology MeasureTheory Function

noncomputable section

namespace LGT.CompactGroup

open GroupElement

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G) {d : ℕ}

/-! ### The terms on a torus -/

/-- The terms of the energy on the torus of side `L`. -/
abbrev TorusTerm (d L : ℕ) : Type :=
  (((Fin d → ZMod L) × Plane d) ⊕ (Fin d → ZMod L)) ⊕
    (((Fin d → ZMod L) × Fin d) ⊕ ((Fin d → ZMod L) × Fin d))

/-- The wave functions on the torus. -/
abbrev TorusL2 (d L : ℕ) [NeZero L] : Type :=
  Lp ℂ 2 (Measure.pi fun _ : (Fin d → ZMod L) × Fin d ↦ μ)

/-- The functions without excitation of a term. -/
def termSpace (L : ℕ) [NeZero L] : TorusTerm d L → Submodule ℂ (TorusL2 μ d L) :=
  Sum.elim (Sum.elim (nearlyFlat μ (hypercubicTorus L d) (hypercubicSquares L d) B)
    (chargeFree μ (hypercubicTorus L d))) (Sum.elim (fluxFree μ) (nearlyAligned μ B))

instance (L : ℕ) [NeZero L] (i : TorusTerm d L) : CompleteSpace (termSpace μ B L i) := by
  rcases i with (i | i) | (i | i)
  · exact inferInstanceAs (CompleteSpace
      (nearlyFlat μ (hypercubicTorus L d) (hypercubicSquares L d) B i))
  · exact inferInstanceAs (CompleteSpace (chargeFree μ (hypercubicTorus L d) i))
  · exact inferInstanceAs (CompleteSpace (fluxFree (E := (Fin d → ZMod L) × Fin d) μ i))
  · exact inferInstanceAs (CompleteSpace (nearlyAligned (E := (Fin d → ZMod L) × Fin d) μ B i))

omit [SecondCountableTopology G] in
theorem twoFieldForm_eq_sum {L : ℕ} [NeZero L] (a b J h : ℝ) (f : TorusL2 μ d L) :
    twoFieldForm μ (hypercubicTorus L d) (hypercubicSquares L d) B a b J h f =
      ∑ i, termWeight a b J h i * ‖f - (termSpace μ B L i).starProjection f‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, termWeight, Sum.elim_inl, Sum.elim_inr, ← mul_sum]
  rw [twoFieldForm]
  simp only [excitedForm]
  rw [add_comm (a * _), add_assoc, add_assoc, add_left_comm (a * _)]
  rfl

/-! ### Copies of a small torus in a large one -/

/-- The offset of the copy with the number `t`. -/
def offset {k : ℕ} (L : ℕ) (t : Fin d → Fin k) : Fin d → ℤ := fun i ↦ ((t i : ℕ) : ℤ) * L

/-- The link of the torus under a link of `ℤ^d` that is shifted by `t`. -/
def wrapLink (N : ℕ) (t : Fin d → ℤ) (e : IntLink d) : (Fin d → ZMod N) × Fin d :=
  (wrapPoint N (e.1 + t), e.2)

/-- The terms of a cube that is shifted by `t`, on a torus. -/
def cubeIndex {L : ℕ} (N : ℕ) (t : Fin d → ℤ) : CubeTerm d L → TorusTerm d N :=
  Sum.map (Sum.map (fun p ↦ (wrapPoint N (p.val.1 + t), p.val.2)) fun v ↦ wrapPoint N (v.val + t))
    (Sum.map (fun e ↦ wrapLink N t e.val) fun e ↦ wrapLink N t e.val)

theorem index_eq_cubeIndex {L N : ℕ} [NeZero N] (hL : L ≤ N) (t : Fin d → ℤ) (j : CubeTerm d L) :
    (embeds_cube hL t).index j = cubeIndex N t j := by
  obtain ((p | v) | (e | e)) := j <;> rfl

/-- The link of `ℤ^d` in the cube `[0, L)^d` above a link of the torus. -/
def liftLink {L : ℕ} (e : (Fin d → ZMod L) × Fin d) : IntLink d := (fun i ↦ ((e.1 i).val : ℤ), e.2)

theorem liftLink_mem {L : ℕ} [NeZero L] (e : (Fin d → ZMod L) × Fin d) :
    liftLink e ∈ cubeLinks d L := by
  rw [cubeLinks, mem_product, and_iff_left (mem_univ _), mem_latticeBox]
  exact fun i ↦ ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt (e.1 i))⟩

theorem link_liftLink {L : ℕ} [NeZero L] (e : (Fin d → ZMod L) × Fin d) :
    wrapLink L 0 (liftLink e) = e :=
  Prod.ext (funext fun i ↦ by
    change ((((e.1 i).val : ℤ) + 0 : ℤ) : ZMod L) = e.1 i
    rw [add_zero, Int.cast_natCast, ZMod.natCast_zmod_val]) rfl

theorem liftLink_link {L : ℕ} [NeZero L] {e : IntLink d} (he : e ∈ cubeLinks d L) :
    liftLink (wrapLink L 0 e) = e :=
  (embeds_cube (d := d) (le_refl L) 0).link_inj (liftLink_mem _) he (link_liftLink _)

/-- The link of the large torus in the copy `t`. -/
def tileLink {k L : ℕ} (M : ℕ) [NeZero M] (x : (Fin d → Fin k) × ((Fin d → ZMod L) × Fin d)) :
    (Fin d → ZMod M) × Fin d := wrapLink M (offset L x.1) (liftLink x.2)

theorem link_offset_inj {k L M : ℕ} [NeZero M] (hk : k * L ≤ M) {t t' : Fin d → Fin k}
    {e e' : IntLink d} (he : e ∈ cubeLinks d L) (he' : e' ∈ cubeLinks d L)
    (h : wrapLink M (offset L t) e = wrapLink M (offset L t') e') :
    t = t' ∧ e = e' := by
  have h1 := mem_latticeBox.1 (mem_product.1 he).1
  have h2 := mem_latticeBox.1 (mem_product.1 he').1
  have h3 := mem_latticeBox.1 (block_mem hk t (mem_product.1 he).1)
  have h4 := mem_latticeBox.1 (block_mem hk t' (mem_product.1 he').1)
  have h5 := Prod.ext_iff.1 h
  have h6 : e.1 + offset L t = e'.1 + offset L t' := by
    refine wrapPoint_shift_inj (N := M) (t := 0) (fun i ↦ ?_)
      (by rw [add_zero, add_zero]; exact h5.1)
    have h7 := h3 i
    have h8 := h4 i
    change (e.1 i + offset L t i) - (e'.1 i + offset L t' i) < M ∧
      (e'.1 i + offset L t' i) - (e.1 i + offset L t i) < M
    have h9 : (e.1 + fun i ↦ ((t i : ℕ) : ℤ) * L) i = e.1 i + offset L t i := rfl
    have h10 : (e'.1 + fun i ↦ ((t' i : ℕ) : ℤ) * L) i = e'.1 i + offset L t' i := rfl
    rw [h9] at h7
    rw [h10] at h8
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
  obtain ⟨h7, h8⟩ := block_inj h1 h2 h6
  exact ⟨h7, Prod.ext h8 h5.2⟩

theorem tileLink_injective {k L M : ℕ} [NeZero L] [NeZero M] (hk : k * L ≤ M) :
    Injective (tileLink (d := d) (k := k) (L := L) M) := fun x y h ↦ by
  obtain ⟨h1, h2⟩ := link_offset_inj hk (liftLink_mem _) (liftLink_mem _) h
  refine Prod.ext h1 ?_
  rw [← link_liftLink x.2, h2, link_liftLink]

/-- The configuration in the copy `t`. -/
def tile {k L M : ℕ} [NeZero M] (t : Fin d → Fin k) (U : (Fin d → ZMod M) × Fin d → G) :
    (Fin d → ZMod L) × Fin d → G := fun e ↦ U (tileLink M (t, e))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsMulLeftInvariant] in
theorem measurePreserving_tile {k L M : ℕ} [NeZero L] [NeZero M] (hk : k * L ≤ M) :
    MeasurePreserving (fun U (t : Fin d → Fin k) ↦ tile (G := G) (L := L) (M := M) t U)
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ) :=
  measurePreserving_tiles μ (tileLink_injective (d := d) hk)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [MeasurableSpace G] in
theorem tile_link {k L M : ℕ} [NeZero L] [NeZero M] (t : Fin d → Fin k)
    (U : (Fin d → ZMod M) × Fin d → G) {e : IntLink d} (he : e ∈ cubeLinks d L) :
    tile (L := L) t U (wrapLink L 0 e) =
      U (wrapLink M (offset L t) e) := by
  change U (wrapLink M (offset L t) (liftLink _)) = _
  rw [liftLink_link he]

variable {μ B}

/-- **A term in a copy** sees only the factor of this copy. -/
theorem productTrial_mem_termSpace (hB : MeasurableSet B) {k L M : ℕ} [NeZero L] [NeZero M]
    (hk : k * L ≤ M) (hL : L ≤ M) (t : Fin d → Fin k) (j : CubeTerm d L)
    {f : (Fin d → Fin k) → TorusL2 μ d L}
    (hf : f t ∈ termSpace μ B L (cubeIndex L 0 j)) :
    productTrial (measurePreserving_tile μ (d := d) hk) f ∈
      termSpace μ B M (cubeIndex M (offset L t) j) := by
  have E₀ := embeds_cube (d := d) (le_refl L) 0
  have E₁ := embeds_cube (d := d) hL (offset L t)
  -- every link of the small torus comes from the cube
  have hlift : ∀ P : (Fin d → ZMod L) × Fin d → Prop,
      (∀ e ∈ cubeLinks d L, P (wrapLink L 0 e)) → ∀ e, P e :=
    fun P h e ↦ link_liftLink e ▸ h _ (liftLink_mem e)
  obtain ((p | v) | (e | e)) := j
  · refine productTrial_mem_supportedL2 _ (measurable_holonomy _ hB) (measurable_holonomy _ hB) t
      (fun U hU ↦ ?_) hf
    have h : ∀ s ∈ infinitePlaquetteSteps p.val,
        tile t U (wrapLink L 0 s.1) = U (wrapLink M (offset L t) s.1) := fun s hs ↦
      tile_link t U (E₁.steps_mem p.val p.property s hs)
    have h1 : (hypercubicSquares M d (wrapPoint M (p.val.1 + offset L t), p.val.2)).2.holonomy U =
        stepsValue (fun e ↦ U (wrapLink M (offset L t) e)) (infinitePlaquetteSteps p.val) := by
      rw [holonomy_eq_stepsValue]
      exact (congrArg (stepsValue _) ((shiftPatch M (offset L t)).steps_plaquette p.val)).trans
        (stepsValue_map (wrapLink M (offset L t)) _ _)
    have h2 : (hypercubicSquares L d (wrapPoint L (p.val.1 + 0), p.val.2)).2.holonomy (tile t U) =
        stepsValue (fun e ↦ tile t U (wrapLink L 0 e)) (infinitePlaquetteSteps p.val) := by
      rw [holonomy_eq_stepsValue]
      exact (congrArg (stepsValue _) ((shiftPatch L (0 : Fin d → ℤ)).steps_plaquette p.val)).trans
        (stepsValue_map (wrapLink L 0) _ _)
    have h3 := h1.trans ((stepsValue_congr h).symm.trans h2.symm)
    exact Eq.mp (congrArg (· ∈ B) h3.symm) hU
  · refine productTrial_mem_invariantL2 _ t (fun c U ↦ ?_) (fun c U s hs ↦ ?_) hf
    · refine funext (hlift _ fun e he ↦ ?_)
      rw [tile_link t _ he]
      have h1 : ∀ x : Fin d → ℤ, (wrapPoint M (x + offset L t) = wrapPoint M (v.val + offset L t) →
          x = v.val) → (wrapPoint L (x + 0) = wrapPoint L (v.val + 0) → x = v.val) →
            (Pi.mulSingle (wrapPoint M (v.val + offset L t)) c : (Fin d → ZMod M) → G)
              (wrapPoint M (x + offset L t)) = (Pi.mulSingle (wrapPoint L (v.val + 0)) c :
                (Fin d → ZMod L) → G) (wrapPoint L (x + 0)) := fun x h h' ↦ by
        by_cases hx : x = v.val
        · rw [hx, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
        · rw [Pi.mulSingle_eq_of_ne fun h'' ↦ hx (h h''),
            Pi.mulSingle_eq_of_ne fun h'' ↦ hx (h' h'')]
      have h2 := h1 e.1 (E₁.src_eq e he v.val v.property) (E₀.src_eq e he v.val v.property)
      have h3 := h1 (e.1 + Pi.single e.2 1) (E₁.dst_eq e he v.val v.property)
        (E₀.dst_eq e he v.val v.property)
      have h4 := (shiftPatch M (offset L t)).dst_link e
      have h5 := (shiftPatch L (0 : Fin d → ℤ)).dst_link e
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) h2 (tile_link t U he).symm) (congrArg _ ?_)
      exact (congrArg _ h4).trans (h3.trans (congrArg _ h5).symm)
    · refine funext (hlift _ fun e he ↦ ?_)
      rw [tile_link s _ he, tile_link s _ he]
      have h1 : ∀ y, (y = (hypercubicTorus M d).src (wrapLink M (offset L s) e) ∨
          y = (hypercubicTorus M d).dst (wrapLink M (offset L s) e)) →
            (Pi.mulSingle (wrapPoint M (v.val + offset L t)) c : (Fin d → ZMod M) → G) y = 1 :=
        fun y hy ↦ Pi.mulSingle_eq_of_ne (fun h ↦ hs (by
          obtain ⟨e', he', h'⟩ := E₁.star_mem v.val v.property (wrapLink M (offset L s) e)
            (hy.imp (fun h'' ↦ h''.symm.trans h) fun h'' ↦ h''.symm.trans h)
          exact (link_offset_inj hk he' he h').1.symm)) _
      change _ * _ * _⁻¹ = _
      rw [h1 _ (Or.inl rfl), h1 _ (Or.inr rfl), one_mul, inv_one, mul_one]
  · refine productTrial_mem_invariantL2 _ t (fun c U ↦ ?_) (fun c U s hs ↦ ?_) hf
    · refine funext (hlift _ fun e' he' ↦ ?_)
      rw [tile_link t _ he', Pi.mul_apply, Pi.mul_apply, tile_link t _ he']
      congr 1
      by_cases h : e' = e.val
      · subst h
        exact (Pi.mulSingle_eq_same (M := fun _ ↦ G) _ c).trans
          (Pi.mulSingle_eq_same (M := fun _ ↦ G) _ c).symm
      · have h1 : wrapLink M (offset L t) e' ≠ wrapLink M (offset L t) e.val := fun h' ↦
          h (E₁.link_inj he' e.property h')
        have h2 : wrapLink L 0 e' ≠ wrapLink L 0 e.val := fun h' ↦
          h (E₀.link_inj he' e.property h')
        exact (Pi.mulSingle_eq_of_ne (M := fun _ ↦ G) h1 c).trans
          (Pi.mulSingle_eq_of_ne (M := fun _ ↦ G) h2 c).symm
    · refine funext (hlift _ fun e' he' ↦ ?_)
      rw [tile_link s _ he', Pi.mul_apply, tile_link s _ he']
      refine mul_eq_right.2 (Pi.mulSingle_eq_of_ne (fun h ↦ hs ?_) _)
      exact (link_offset_inj hk he' e.property h).1
  · refine productTrial_mem_supportedL2 _ (measurable_pi_apply _ hB) (measurable_pi_apply _ hB) t
      (fun U hU ↦ ?_) hf
    have h := tile_link t U e.property
    exact Eq.mp (congrArg (· ∈ B) h) hU

/-! ### The energy of a cube -/

variable (μ B) in
/-- The energy of the terms that do not cross the boundary of the cube `[0, L)^d`. -/
def cubeForm (L : ℕ) [NeZero L] (a b J h : ℝ) (f : TorusL2 μ d L) : ℝ :=
  ∑ j : CubeTerm d L, termWeight a b J h j *
    ‖f - (termSpace μ B L (cubeIndex L 0 j)).starProjection f‖ ^ 2

variable (μ B d) in
/-- The infimum of the energy of a cube. -/
def cubeLowest (L : ℕ) [NeZero L] (a b J h : ℝ) : ℝ :=
  lowestValue ⊤ (cubeForm (d := d) μ B L a b J h)

theorem termWeight_cubeIndex {L N : ℕ} (t : Fin d → ℤ) (a b J h : ℝ) (j : CubeTerm d L) :
    termWeight a b J h (cubeIndex N t j) = termWeight a b J h j := by
  obtain ((p | v) | (e | e)) := j <;> rfl

omit [Group
  G] [TopologicalSpace
  G] [IsTopologicalGroup
  G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [μ.IsMulLeftInvariant] in
theorem exists_ne_zero (L : ℕ) [NeZero L] : ∃ f ∈ (⊤ : Submodule ℂ (TorusL2 μ d L)), f ≠ 0 :=
  ⟨_, trivial, indicator_ne_zero MeasurableSet.univ (measure_ne_top _ _) (by simp)⟩

theorem sq_norm_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (f : H) :
    ‖f - K.starProjection f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [sq_norm_sub_projection]
  linarith [sq_nonneg ‖K.starProjection f‖]

variable {a b J h : ℝ}

omit [SecondCountableTopology G] in
theorem cubeForm_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {L : ℕ} [NeZero L]
    (f : TorusL2 μ d L) : 0 ≤ cubeForm μ B L a b J h f :=
  sum_nonneg fun j _ ↦ mul_nonneg (termWeight_nonneg ha hb hJ hh j) (sq_nonneg _)

/-- **Copies of a function for a small torus in a large one.** -/
theorem cubeLowest_le (hB : MeasurableSet B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    {k L M : ℕ} [NeZero L] [NeZero M] (hk0 : 0 < k) (hk : k * L ≤ M) :
    cubeLowest μ B d M a b J h ≤ (k : ℝ) ^ d * cubeLowest μ B d L a b J h +
      (a + b + J + h) *
        (Fintype.card (CubeTerm d M) - (k : ℝ) ^ d * Fintype.card (CubeTerm d L)) := by
  classical
  set w := a + b + J + h with hw
  have hw0 : 0 ≤ w := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hk0) d
  have hL : L ≤ M := (Nat.le_mul_of_pos_left L hk0).trans hk
  have hcard : (Fintype.card (Fin d → Fin k) : ℝ) = (k : ℝ) ^ d := by simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, -, hf, h1⟩ := exists_lt_of_lowestValue_lt (W := ⊤) (exists_ne_zero (μ := μ) (d := d) L)
    (lt_add_of_pos_right (cubeLowest μ B d L a b J h) (div_pos hε hk1))
  set F := productTrial (measurePreserving_tile μ (d := d) hk) fun _ ↦ f with hF
  have hn : 0 < ‖f‖ := norm_pos_iff.2 hf
  have hFn : ‖F‖ = ‖f‖ ^ Fintype.card (Fin d → Fin k) := by
    rw [hF, norm_productTrial, prod_const, card_univ]
  have hF0 : 0 < ‖F‖ := by rw [hFn]; positivity
  refine lowestValue_le (cubeForm_nonneg ha hb hJ hh) ⟨F, trivial, norm_pos_iff.1 hF0, ?_⟩
  -- the energy of a term in a copy
  have h2 : ∀ x : (Fin d → Fin k) × CubeTerm d L,
      ‖F - (termSpace μ B M (cubeIndex M 0 (blockTerm hk x))).starProjection F‖ ^ 2 * ‖f‖ ^ 2 ≤
        ‖f - (termSpace μ B L (cubeIndex L 0 x.2)).starProjection f‖ ^ 2 * ‖F‖ ^ 2 := fun x ↦ by
    have h3 : cubeIndex M 0 (blockTerm hk x) = cubeIndex M (offset L x.1) x.2 := by
      rw [← index_eq_cubeIndex (le_refl M), ← index_eq_cubeIndex hL]
      exact index_blockTerm hk hL (le_refl M) x
    rw [h3]
    have h4 := norm_sub_projection_productTrial_le (measurePreserving_tile μ (d := d) hk) x.1
      (fun _ ↦ f) fun g hg ↦ productTrial_mem_termSpace hB hk hL x.1 x.2
        (f := update (fun _ ↦ f) x.1 g) (by rwa [update_self])
    have h5 : ‖F‖ = ‖f‖ * ∏ s ∈ univ.erase x.1, ‖f‖ := by
      rw [hF, norm_productTrial]
      exact (mul_prod_erase univ (fun _ ↦ ‖f‖) (mem_univ x.1)).symm
    rw [← mul_pow, ← mul_pow, h5]
    refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right h4 hn.le).trans_eq ?_) 2
    ring
  -- the sum over the terms of the large cube
  set τ : ((Fin d → Fin k) × CubeTerm d L) ↪ CubeTerm d M := ⟨_, blockTerm_injective hk⟩ with hτ
  have h3 : ∑ i ∈ univ.map τ, termWeight a b J h i *
      ‖F - (termSpace μ B M (cubeIndex M 0 i)).starProjection F‖ ^ 2 ≤
        ((k : ℝ) ^ d * cubeLowest μ B d L a b J h + ε) * ‖F‖ ^ 2 := by
    rw [sum_map]
    refine le_of_mul_le_mul_right ?_ (pow_pos hn 2)
    rw [sum_mul]
    calc _ ≤ ∑ x : (Fin d → Fin k) × CubeTerm d L, termWeight a b J h x.2 *
          ‖f - (termSpace μ B L (cubeIndex L 0 x.2)).starProjection f‖ ^ 2 * ‖F‖ ^ 2 := by
          refine sum_le_sum fun x _ ↦ ?_
          rw [hτ, Embedding.coeFn_mk, termWeight_blockTerm, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (h2 x) (termWeight_nonneg ha hb hJ hh _)
      _ = (k : ℝ) ^ d * cubeForm μ B L a b J h f * ‖F‖ ^ 2 := by
          rw [← sum_mul, Fintype.sum_prod_type' (f := fun _ j ↦ termWeight a b J h j *
            ‖f - (termSpace μ B L (cubeIndex L 0 j)).starProjection f‖ ^ 2), sum_const, card_univ,
            nsmul_eq_mul, hcard, cubeForm]
      _ ≤ (k : ℝ) ^ d * ((cubeLowest μ B d L a b J h + ε / (k : ℝ) ^ d) * ‖f‖ ^ 2) * ‖F‖ ^ 2 := by
          gcongr
      _ = _ := by field_simp
  have h4 : ∑ i ∈ (univ.map τ)ᶜ, termWeight a b J h i *
      ‖F - (termSpace μ B M (cubeIndex M 0 i)).starProjection F‖ ^ 2 ≤
        w * (Fintype.card (CubeTerm d M) - (k : ℝ) ^ d * Fintype.card (CubeTerm d L)) *
          ‖F‖ ^ 2 := by
    refine (sum_le_card_nsmul _ _ (w * ‖F‖ ^ 2) fun i _ ↦ mul_le_mul (termWeight_le ha hb hJ hh i)
      (sq_norm_sub_le _ F) (sq_nonneg _) hw0).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, card_compl, card_map, card_univ,
      Nat.cast_sub (Fintype.card_le_of_injective τ τ.injective), Fintype.card_prod, Nat.cast_mul,
      hcard]
    ring
  rw [cubeForm, ← sum_add_sum_compl (univ.map τ)]
  linarith

/-! ### The limit -/

/-- The number of the terms of the torus that cross the boundary of the cube. -/
theorem card_torusTerm_sub (d L : ℕ) [NeZero L] :
    (Fintype.card (TorusTerm d L) : ℝ) - Fintype.card (CubeTerm d L) =
      (Fintype.card (Plane d) + 1) * ((L : ℝ) ^ d - ((L - 1 : ℕ) : ℝ) ^ d) := by
  rw [card_cubeTerm]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

omit [SecondCountableTopology G] in
/-- The energy of the torus is at least that of the cube, and the difference is at most that of the
terms across the boundary. -/
theorem cube_le_lowestEnergy (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (L : ℕ)
    [NeZero L] :
    let E₀ := lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h
    cubeLowest μ B d L a b J h ≤ E₀ ∧ E₀ ≤ cubeLowest μ B d L a b J h +
      (a + b + J + h) * ((Fintype.card (Plane d) + 1) * ((L : ℝ) ^ d - ((L - 1 : ℕ) : ℝ) ^ d)) := by
  classical
  intro E₀
  set w := a + b + J + h with hw
  set τ : CubeTerm d L ↪ TorusTerm d L := (embeds_cube (d := d) (le_refl L) 0).index with hτ
  have h1 : ∀ f : TorusL2 μ d L, ∑ i ∈ univ.map τ, termWeight a b J h i *
      ‖f - (termSpace μ B L i).starProjection f‖ ^ 2 = cubeForm μ B L a b J h f := fun f ↦ by
    rw [sum_map]
    refine sum_congr rfl fun j _ ↦ ?_
    have h2 : τ j = cubeIndex L 0 j := index_eq_cubeIndex (le_refl L) 0 j
    rw [h2, termWeight_cubeIndex]
  have h2 : ∀ f : TorusL2 μ d L, twoFieldForm μ (hypercubicTorus L d) (hypercubicSquares L d) B
      a b J h f = cubeForm μ B L a b J h f + ∑ i ∈ (univ.map τ)ᶜ, termWeight a b J h i *
        ‖f - (termSpace μ B L i).starProjection f‖ ^ 2 := fun f ↦ by
    rw [twoFieldForm_eq_sum, ← h1]
    exact (sum_add_sum_compl (univ.map τ) _).symm
  constructor
  · have h3 := lowestValue_le_add (W := ⊤) (q := cubeForm (d := d) μ B L a b J h) (c := 0)
      (q' := twoFieldForm μ (hypercubicTorus L d) (hypercubicSquares L d) B a b J h)
      (exists_ne_zero L) (cubeForm_nonneg ha hb hJ hh) fun f _ ↦ by
        rw [h2, zero_mul, add_zero]
        exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦
          mul_nonneg (termWeight_nonneg ha hb hJ hh i) (sq_nonneg _))
    rwa [add_zero] at h3
  · refine lowestValue_le_add (exists_ne_zero L) (twoFieldForm_nonneg ha hb hJ hh) fun f _ ↦ ?_
    rw [h2]
    refine (add_le_add_iff_left _).2 ((sum_le_card_nsmul _ _ (w * ‖f‖ ^ 2) fun i _ ↦ mul_le_mul
      (termWeight_le ha hb hJ hh i) (sq_norm_sub_le _ f) (sq_nonneg _) (by positivity)).trans
        (le_of_eq ?_))
    have h3 : ((univ.map τ)ᶜ.card : ℝ) =
        (Fintype.card (Plane d) + 1) * ((L : ℝ) ^ d - ((L - 1 : ℕ) : ℝ) ^ d) := by
      rw [card_compl, card_map, card_univ,
        Nat.cast_sub (Fintype.card_le_of_injective τ τ.injective)]
      exact card_torusTerm_sub d L
    rw [nsmul_eq_mul, h3]
    ring

/-- **The lowest energy per vertex converges for a compact gauge group**, over all sides of the
torus, in every dimension. -/
theorem exists_compactEnergyDensity (hB : MeasurableSet B) (hd : d ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) : ∃ e : ℝ, ∀ E₀ : ℕ → ℝ,
      (∀ (L : ℕ) [NeZero L], E₀ L =
        lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 e) := by
  set w := a + b + J + h with hw
  have hw0 : 0 ≤ w := by positivity
  set p : ℝ := Fintype.card (Plane d) + 1 with hp
  have hp0 : 0 ≤ p := by positivity
  have hN : ∀ L : ℕ, (Fintype.card (CubeTerm d L) : ℝ) =
      p * ((L - 1 : ℕ) : ℝ) ^ d + 2 * d * (L : ℝ) ^ d := fun L ↦ by
    rw [card_cubeTerm]
    push_cast
    rfl
  set c : ℕ → ℝ := fun L ↦ if hL : L = 0 then 0 else
    haveI : NeZero L := ⟨hL⟩; cubeLowest μ B d L a b J h with hc
  have hc1 : ∀ (L : ℕ) [NeZero L], c L = cubeLowest μ B d L a b J h := fun L _ ↦
    dite_eq_right (NeZero.ne L)
  have hc0 : ∀ L, 0 ≤ c L := fun L ↦ by
    by_cases hL : L = 0
    · exact ((dite_eq_left hL : c L = 0)).ge
    · have : NeZero L := ⟨hL⟩
      rw [hc1]
      exact lowestValue_nonneg (cubeForm_nonneg ha hb hJ hh)
  have hpow : ∀ L : ℕ, ((L - 1 : ℕ) : ℝ) ^ d ≤ (L : ℝ) ^ d := fun L ↦
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.sub_le L 1)) d
  -- the energy minus the largest value of the energy is subadditive
  have hsub : ∀ k L M : ℕ, k * L ≤ M → c M - w * Fintype.card (CubeTerm d M) ≤
      (k : ℝ) ^ d * (c L - w * Fintype.card (CubeTerm d L)) := fun k L M hk ↦ by
    have h0 : (k : ℝ) ^ d * (c L - w * Fintype.card (CubeTerm d L)) = 0 ∨ 0 < k ∧ L ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · left; rw [Nat.cast_zero, zero_pow hd, zero_mul]
      · rcases eq_or_ne L 0 with rfl | hL0
        · left
          rw [hN]
          simp [hc, zero_pow hd]
        · exact Or.inr ⟨hk0, hL0⟩
    rcases h0 with h0 | ⟨hk0, hL0⟩
    · rw [h0, sub_nonpos]
      rcases eq_or_ne M 0 with rfl | hM0
      · exact (dite_eq_left rfl : c 0 = 0).le.trans (by positivity)
      · have : NeZero M := ⟨hM0⟩
        obtain ⟨f, hf, hf0⟩ := exists_ne_zero (μ := μ) (d := d) M
        rw [hc1]
        refine lowestValue_le (cubeForm_nonneg ha hb hJ hh) ⟨f, hf, hf0, ?_⟩
        refine (sum_le_card_nsmul _ _ (w * ‖f‖ ^ 2) fun i _ ↦ mul_le_mul
          (termWeight_le ha hb hJ hh i) (sq_norm_sub_le _ f) (sq_nonneg _) hw0).trans_eq ?_
        rw [card_univ, nsmul_eq_mul]
        ring
    · have : NeZero L := ⟨hL0⟩
      have : NeZero M := ⟨fun hM ↦ by
        rw [hM, Nat.le_zero, Nat.mul_eq_zero] at hk
        omega⟩
      have h1 := cubeLowest_le (μ := μ) (d := d) hB ha hb hJ hh hk0 hk
      rw [hc1, hc1]
      linarith
  obtain ⟨e, he, -⟩ := FluxTail.exists_tendsto_div_pow (d := d) (C := w * (p + 2 * d))
    (fun L ↦ by
      rw [hN]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow L) hp0) hw0
      linarith [hc0 L]) hsub
  -- the limits of the two corrections
  have h2 : Tendsto (fun L : ℕ ↦ (((L - 1 : ℕ) : ℝ) / L) ^ d) atTop (𝓝 1) := by
    have h3 : Tendsto (fun L : ℕ ↦ 1 - (1 : ℝ) / L) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h3
    have h4 := h3.pow d
    rw [one_pow] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have : (L : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hL, Nat.cast_one, sub_div, div_self this]
  have h5 : Tendsto (fun L : ℕ ↦ c L / (L : ℝ) ^ d) atTop (𝓝 (e + w * (p * 1 + 2 * d))) := by
    refine (he.add (((h2.const_mul p).add_const (2 * d : ℝ)).const_mul w)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := by positivity
    rw [hN, div_pow]
    field_simp
    ring
  have h6 : Tendsto (fun L : ℕ ↦ c L / (L : ℝ) ^ d + w * (p * (1 - (((L - 1 : ℕ) : ℝ) / L) ^ d)))
      atTop (𝓝 (e + w * (p * 1 + 2 * d))) := by
    have h7 := h5.add (((h2.const_sub 1).const_mul p).const_mul w)
    rwa [sub_self, mul_zero, mul_zero, add_zero] at h7
  refine ⟨_, fun E₀ hE ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' h5 h6 ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have : NeZero L := ⟨by omega⟩
    rw [hE, hc1]
    exact div_le_div_of_nonneg_right (cube_le_lowestEnergy ha hb hJ hh L).1 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have : NeZero L := ⟨by omega⟩
    have hL0 : (0 : ℝ) < (L : ℝ) ^ d := by positivity
    rw [hE, hc1, div_le_iff₀ hL0]
    refine (cube_le_lowestEnergy ha hb hJ hh L).2.trans_eq ?_
    rw [div_pow]
    field_simp
    ring

end LGT.CompactGroup

end
