/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TwoFieldCurvature
import LGTLean.Models.PureGauge.TwoFieldHistory
import LGTLean.Net.CutLevels

/-!
# Two levels that are close, if intermediate densities are improbable

The theory in two fields of a finite group on any finite lattice, with `N` links, `a > 0` and
`b, J, h ≥ 0`. Each vertex is an end of at most `D ≤ N / 4` links. Cut the configurations of the
links at the density `1/2` of the links with `g_e = 1`.

* `LGT.TwoFieldCut.le_cutTop_side`: the cut costs at most `C ε`, if in the square of the ground
  state the densities between `1/4` and `3/4` have at most the part `ε` of the weight. `C` is the
  sum of all couplings.
* `LGT.TwoFieldCut.exists_plane`: if both parts have states with energies below `E₀ + δ`, there is a
  plane of states with energies below `E₀ + 2 δ`.
* `LGT.TwoFieldCut.hasGap_contra`: then there is not one ground state with a gap `g > 2 δ`.
* `LGT.TwoFieldCut.IsCrossing`: a field at which both parts have the same lowest energy.
* `LGT.TwoFieldCut.exists_crossing_field`: **if the density of the links with `g_e ≠ 1` is at least
  `3/4` at the field `h₁` and at most `1/4` at `h₂ > h₁`, and there is a gap at both fields, then at
  some field between them two levels are at most `E₀ + 2 C ε`.**

* `LGT.TwoFieldCut.exists_slope_of_crossing`: **if the two parts have the same lowest energy at the
  field `h₀`, then at a distance of at least a constant times `1 / N` from `h₀` the lowest energy
  has nearly the slope of one phase.**

The bound for the intermediate densities is a hypothesis here. For the square torus the same steps
are in `LGTLean/Examples/TwoFieldClosing.lean`.
-/

open Finset Filter Topology Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT.TwoFieldCut

open GroupElement CutLevels

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x, Λ.Path x x} {a b J h : ℝ}

/-! ### The matrix -/

/-- The number of the links with the value one. -/
def oneCount (g : E → G) : ℕ := #{e | g e = 1}

theorem eventMatrix_symm (g g' : E → G) :
    eventMatrix Λ plaq a b J h g g' = eventMatrix Λ plaq a b J h g' g := by
  classical
  have h1 := (isHermitian_eventMatrix (Λ := Λ) (plaq := plaq) (G := G) (a := a) (b := b) (J := J)
    (h := h)).apply g' g
  rwa [star_trivial] at h1

theorem eventMatrix_apply (g g' : E → G) : eventMatrix Λ plaq a b J h g g' =
    (eventMatrix Λ plaq a b J h *ᵥ Pi.single g' 1) g := by
  rw [mulVec_single_one]
  rfl

/-- The dependence on the field. -/
theorem eventMatrix_field (s t : ℝ) (g g' : E → G) : eventMatrix Λ plaq a b J s g g' =
    eventMatrix Λ plaq a b J t g g' + if g = g' then (s - t) * (oneCount g : ℝ) else 0 := by
  classical
  rw [eventMatrix_apply, eventMatrix_apply, eventMatrix_mulVec, eventMatrix_mulVec]
  have h1 : ∑ e, (if g e = 1 then (Pi.single g' (1 : ℝ) : (E → G) → ℝ) g else 0) =
      if g = g' then (oneCount g : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Pi.single_apply]
    split_ifs <;> simp [oneCount]
  rw [h1]
  split_ifs <;> ring

/-- A sum of indicators. -/
theorem sum_ite_le {ι : Type*} [Fintype ι] (Q : ι → Prop) [DecidablePred Q] :
    ∑ i, (if Q i then (1 : ℝ) else 0) ≤ Fintype.card ι := by
  rw [sum_boole]
  exact_mod_cast card_le_univ _

/-- The sums of the rows. -/
theorem sum_eventMatrix_le (hb : 0 ≤ b) (hh : 0 ≤ h) (g : E → G) :
    ∑ g', eventMatrix Λ plaq a b J h g g' ≤ totalCoupling V E P a b J h := by
  classical
  have h1 : ∑ g', eventMatrix Λ plaq a b J h g g' =
      (eventMatrix Λ plaq a b J h *ᵥ fun _ ↦ 1) g := by
    simp [mulVec, dotProduct]
  have hq : (Fintype.card G : ℝ)⁻¹ * ∑ _x : G, (1 : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [h1, eventMatrix_mulVec, totalCoupling]
  simp only [hq]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have h3 := mul_le_mul_of_nonneg_left (sum_ite_le fun p ↦ (plaq p).2.holonomy g = 1) hb
  have h4 := mul_le_mul_of_nonneg_left (sum_ite_le fun e ↦ g e = 1) hh
  linarith

/-- **An entry of the matrix changes the number of the links with the value one by at most `D`**, if
each vertex is an end of at most `D` links. -/
theorem oneCount_le_of_ne_zero {D : ℕ} (hD : 1 ≤ D)
    (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D) {g g' : E → G}
    (hne : eventMatrix Λ plaq a b J h g g' ≠ 0) : oneCount g' ≤ oneCount g + D := by
  classical
  have key : ∀ T : Finset E, #T ≤ D → (∀ e ∉ T, g' e = g e) →
      oneCount g' ≤ oneCount g + D := fun T hT h1 ↦ by
    refine le_trans (card_le_card (t := ({e | g e = 1} : Finset _) ∪ T) fun e he ↦ ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
    by_cases h2 : e ∈ T
    · exact mem_union_right _ h2
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [← h1 e h2]
      exact (mem_filter.1 he).2
  have hs : ∀ x : E → G, x ≠ g' → (Pi.single g' (1 : ℝ) : (E → G) → ℝ) x = 0 :=
    fun x hx ↦ Pi.single_eq_of_ne hx _
  by_contra hno
  refine hne ?_
  rw [eventMatrix_apply, eventMatrix_mulVec]
  have h0 : g ≠ g' := fun h2 ↦ hno (by rw [h2]; omega)
  have h1 : ∀ e x, Function.update g e x ≠ g' := fun e x h2 ↦
    hno (key {e} (by simpa using hD) fun e' he ↦ by
      rw [← h2, Function.update_of_ne (by simpa using he)])
  have h2 : ∀ v x, gaugeAct (Λ := Λ) (Pi.mulSingle v x) g ≠ g' := fun v x h2 ↦ by
    refine hno (key {e | Λ.src e = v ∨ Λ.dst e = v} (hv v) fun e he ↦ ?_)
    simp only [mem_filter, mem_univ, true_and, not_or] at he
    rw [← h2, gaugeAct_single_apply Λ he.1 he.2]
  simp [hs _ h0, hs _ (h1 _ _), hs _ (h2 _ _)]

/-! ### States -/

/-- The state of a real function. -/
def realState (F : (E → G) → ℝ) : EuclideanSpace ℂ (E → G) :=
  WithLp.toLp 2 fun g ↦ (F g : ℂ)

/-- The energy of a combination of two real functions. -/
theorem energy_combination (v w : (E → G) → ℝ) (α β : ℂ) :
    RCLike.re ⟪α • realState v + β • realState w,
      twoFieldHamiltonian Λ plaq a b J h (α • realState v + β • realState w)⟫_ℂ =
      totalCoupling V E P a b J h * ‖α • realState v + β • realState w‖ ^ 2 -
        (form (eventMatrix Λ plaq a b J h) (fun g ↦ α.re * v g + β.re * w g) +
          form (eventMatrix Λ plaq a b J h) fun g ↦ α.im * v g + β.im * w g) := by
  classical
  have h1 := re_inner_twoFieldHamiltonian (Λ := Λ) (plaq := plaq)
    (a := a) (b := b) (J := J) (h := h) (α • realState v + β • realState w)
  refine h1.trans ?_
  have h2 : ∀ g, ((α • realState v + β • realState w : EuclideanSpace ℂ (E → G)) g).re =
      α.re * v g + β.re * w g := fun g ↦ by simp [realState]
  have h3 : ∀ g, ((α • realState v + β • realState w : EuclideanSpace ℂ (E → G)) g).im =
      α.im * v g + β.im * w g := fun g ↦ by simp [realState]
  simp only [h2, h3, form, sum_add_distrib]

omit [Group G] [DecidableEq G] in
theorem norm_sq_combination {A B : Set (E → G)} (hAB : Disjoint A B)
    {v w : (E → G) → ℝ} (hv : v ∈ unitOn A) (hw : w ∈ unitOn B) (α β : ℂ) :
    ‖α • realState v + β • realState w‖ ^ 2 =
      (α.re ^ 2 + β.re ^ 2) + (α.im ^ 2 + β.im ^ 2) := by
  have h0 : ∀ x, v x * w x = 0 := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [hw.2 x (Set.disjoint_left.1 hAB hx), mul_zero]
    · rw [hv.2 x hx, zero_mul]
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∀ g, ‖(α • realState v + β • realState w : EuclideanSpace ℂ (E → G)) g‖ ^ 2 =
      (α.re ^ 2 + α.im ^ 2) * v g ^ 2 + (β.re ^ 2 + β.im ^ 2) * w g ^ 2 := fun g ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [realState, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.add_im, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
    linear_combination (2 * α.re * β.re + 2 * α.im * β.im) * h0 g
  simp only [h1, sum_add_distrib, ← mul_sum, hv.1, hw.1]
  ring

/-- **A plane of states with low energies.** -/
theorem exists_plane (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l ε : ℝ}
    {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω)
    {A B : Set (E → G)} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (h1 : l - ε ≤ cutTop (eventMatrix Λ plaq a b J h) A)
    (h2 : l - ε ≤ cutTop (eventMatrix Λ plaq a b J h) B) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (E → G)), Module.finrank ℂ W = 2 ∧
      ∀ f ∈ W, RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ ≤
        (totalCoupling V E P a b J h - l + 2 * ε) * ‖f‖ ^ 2 := by
  classical
  have h3 : ∀ u, form (eventMatrix Λ plaq a b J h) u ≤ l * ∑ x, u x ^ 2 :=
    LevelCount.sum_mul_mulVec_le (isHermitian_eventMatrix (Λ := Λ)
      (plaq := plaq)) (fun x y _ ↦ eventMatrix_nonneg ha.le hb hJ hh x y) hΩ hl
  obtain ⟨v, hv, w, hw, h4⟩ := CutLevels.exists_two_levels eventMatrix_symm h3 hA hB hAB h1 h2
  have hind : LinearIndependent ℂ ![realState v, realState w] := by
    rw [LinearIndependent.pair_iff]
    intro α β h5
    have h6 := norm_sq_combination hAB hv hw α β
    rw [h5, norm_zero] at h6
    have h7 : α.re = 0 ∧ β.re = 0 ∧ α.im = 0 ∧ β.im = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg α.re, sq_nonneg β.re, sq_nonneg α.im, sq_nonneg β.im]
    exact ⟨Complex.ext h7.1 h7.2.2.1, Complex.ext h7.2.1 h7.2.2.2⟩
  refine ⟨Submodule.span ℂ (Set.range ![realState v, realState w]),
    by rw [finrank_span_eq_card hind]; simp, fun f hf ↦ ?_⟩
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at hf
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hf
  rw [energy_combination, norm_sq_combination hAB hv hw]
  have h5 := h4 α.re β.re
  have h6 := h4 α.im β.im
  linarith

/-- The positive eigenvector as a lowest state. -/
theorem isLowest_realState (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l : ℝ}
    {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω) :
    IsLowestTwoField Λ plaq a b J h (totalCoupling V E P a b J h - l) (realState Ω) where
  ne_zero h0 := by
    have h1 := congrArg (fun f : EuclideanSpace ℂ (E → G) ↦ (f 1).re) h0
    simp only [realState, Complex.ofReal_re, PiLp.zero_apply, Complex.zero_re] at h1
    exact (hΩ 1).ne' h1
  energy := by
    classical
    ext g
    have h1 := twoFieldHamiltonian_ofReal (Λ := Λ) (plaq := plaq)
      (a := a) (b := b) (J := J) (h := h) Ω g
    refine h1.trans ?_
    have h2 : (eventMatrix Λ plaq a b J h *ᵥ Ω) g = l * Ω g :=
      congrFun hl g
    rw [h2, PiLp.smul_apply, realState, smul_eq_mul]
    push_cast
    ring
  lowest f := by
    classical
    have h1 := re_inner_twoFieldHamiltonian (Λ := Λ) (plaq := plaq)
      (a := a) (b := b) (J := J) (h := h) f
    have h2 := LevelCount.sum_mul_mulVec_le (isHermitian_eventMatrix (Λ := Λ)
      (plaq := plaq)) (fun x y _ ↦ eventMatrix_nonneg ha hb hJ hh x y) hΩ hl
    have h3 := add_le_add (h2 fun g ↦ (f g).re) (h2 fun g ↦ (f g).im)
    have h4 : ‖f‖ ^ 2 = ∑ g, (f g).re ^ 2 + ∑ g, (f g).im ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [← mul_add, ← h4, ← sum_add_distrib] at h3
    refine le_trans ?_ (le_of_eq h1.symm)
    linarith

/-- **A plane of low states excludes a gap.** -/
theorem hasGap_contra {g E₀ δ : ℝ} (hgap : HasGapTwoField G Λ plaq a b J h g)
    {f : EuclideanSpace ℂ (E → G)} (hf : IsLowestTwoField Λ plaq a b J h E₀ f)
    {W : Submodule ℂ (EuclideanSpace ℂ (E → G))} (hW : Module.finrank ℂ W = 2)
    (hlow : ∀ f ∈ W, RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ ≤
      (E₀ + δ) * ‖f‖ ^ 2) : g ≤ δ := by
  obtain ⟨E₁, f₁, hf₁, h1⟩ := hgap
  have hE : ∀ {x y : ℝ} {f f' : EuclideanSpace ℂ (E → G)}, IsLowestTwoField Λ plaq a b J h x f →
      IsLowestTwoField Λ plaq a b J h y f' → x ≤ y := fun {x y f f'} H H' ↦ by
    have h2 := H.lowest f'
    rw [H'.energy, inner_smul_right, inner_self_eq_norm_sq_to_K] at h2
    have h3 : RCLike.re ((y : ℂ) * (‖f'‖ : ℂ) ^ 2) = y * ‖f'‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    have h4 : 0 < ‖f'‖ ^ 2 := by have := norm_pos_iff.2 H'.ne_zero; positivity
    exact le_of_mul_le_mul_right (h2.trans_eq h3) h4
  obtain rfl : E₁ = E₀ := le_antisymm (hE hf₁ hf) (hE hf hf₁)
  -- a state of the plane that is orthogonal to the ground state
  obtain ⟨x, hx, hx0⟩ : ∃ x : W, ⟪f₁, (x : EuclideanSpace ℂ (E → G))⟫_ℂ = 0 ∧ x ≠ 0 := by
    set T : W →ₗ[ℂ] ℂ := (innerₛₗ ℂ f₁).comp W.subtype with hT
    have h2 : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [hW, Module.finrank_self]; norm_num)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    exact ⟨x, LinearMap.mem_ker.1 hx, hx0⟩
  have h2 := (h1 _ hx).trans (hlow _ x.property)
  have h3 : 0 < ‖(x : EuclideanSpace ℂ (E → G))‖ ^ 2 := by
    have := norm_pos_iff.2 fun h : (x : EuclideanSpace ℂ (E → G)) = 0 ↦ hx0 (Subtype.ext h)
    positivity
  have h4 := le_of_mul_le_mul_right h2 h3
  linarith

/-! ### The two parts -/

/-- At most half of the links have the value one. -/
def low (G E : Type*) [Group G] [DecidableEq G] [Fintype E] : Set (E → G) :=
  {g | 2 * oneCount g ≤ Fintype.card E}

/-- More than half of the links have the value one. -/
def high (G E : Type*) [Group G] [DecidableEq G] [Fintype E] : Set (E → G) :=
  {g | ¬ 2 * oneCount g ≤ Fintype.card E}

/-- The configurations of the links with a density between `1/k` and `1 - 1/k`. -/
def middle (G E : Type*) [Group G] [DecidableEq G] [Fintype E] (k : ℕ) : Set (E → G) :=
  {g | Fintype.card E ≤ k * oneCount g ∧
    k * oneCount g + Fintype.card E ≤ k * Fintype.card E}

/-- A step between the two parts begins and ends at an intermediate density. -/
theorem mem_middle_of_ne_zero {D k : ℕ} (hk : 4 ≤ k) (hD : 1 ≤ D)
    (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D) (hDE : 4 * D ≤ Fintype.card E)
    {A : Set (E → G)} (hA : A = low G E ∨ A = high G E) {x y : E → G} (hx : x ∈ A) (hy : y ∉ A)
    (hne : eventMatrix Λ plaq a b J h x y ≠ 0) : x ∈ middle G E k ∧ y ∈ middle G E k := by
  have h1 := oneCount_le_of_ne_zero hD hv hne
  have h2 := oneCount_le_of_ne_zero hD hv (Λ := Λ) (plaq := plaq) (a := a) (b := b) (J := J)
    (h := h) (g := y) (g' := x) (by rwa [eventMatrix_symm])
  have h3 : ∀ z : E → G, Fintype.card E ≤ 4 * oneCount z →
      4 * oneCount z + Fintype.card E ≤ 4 * Fintype.card E → z ∈ middle G E k := fun z h4 h5 ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h6 : oneCount z ≤ Fintype.card E := by omega
    have h7 := Nat.mul_le_mul_left m h6
    refine ⟨?_, ?_⟩
    · rw [add_mul]
      omega
    · rw [add_mul, add_mul]
      omega
  rcases hA with rfl | rfl <;>
    simp only [low, high, Set.mem_ofPred_eq, not_not] at hx hy <;>
      exact ⟨h3 x (by omega) (by omega), h3 y (by omega) (by omega)⟩

open scoped Classical in
/-- **The cut costs little** on a side with half of the weight. -/
theorem le_cutTop_side (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {D : ℕ} (hD : 1 ≤ D)
    (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D) (hDE : 4 * D ≤ Fintype.card E) {l ε : ℝ}
    {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω)
    (hε : ∑ g with g ∈ middle G E 4, Ω g ^ 2 ≤ ε * ∑ g, Ω g ^ 2) {A : Set (E → G)}
    (hA : A = low G E ∨ A = high G E)
    (hhalf : ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ A, Ω g ^ 2) :
    l - totalCoupling V E P a b J h * ε ≤ cutTop (eventMatrix Λ plaq a b J h) A := by
  refine le_cutTop eventMatrix_symm (fun x y ↦ eventMatrix_nonneg ha hb hJ hh x y) hl
    (sum_eventMatrix_le hb hh) (by unfold totalCoupling; positivity) A (middle G E 4)
      (fun x hx y hy hne ↦ mem_middle_of_ne_zero le_rfl hD hv hDE hA hx hy hne)
        (sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty) hε hhalf

omit [Fintype G] [DecidableEq E] in
theorem low_nonempty [Nontrivial G] : (low G E).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact ⟨fun _ ↦ x, by simp [low, oneCount, hx]⟩

omit [Fintype G] [DecidableEq E] in
theorem high_nonempty (hE : 0 < Fintype.card E) : (high G E).Nonempty := by
  refine ⟨1, ?_⟩
  simp only [high, oneCount, Pi.one_apply, filter_true, card_univ, Set.mem_ofPred_eq]
  omega

open scoped Classical in
/-- The two parts have together the whole weight. -/
theorem sum_parts (Ω : (E → G) → ℝ) : ∑ g with g ∈ low G E, Ω g ^ 2 +
    ∑ g with g ∈ high G E, Ω g ^ 2 = ∑ g, Ω g ^ 2 := by
  rw [← sum_filter_add_sum_filter_not univ fun g ↦ g ∈ low G E]
  congr 2
  ext g
  simp [low, high]

open scoped Classical in
/-- One of the parts has at least half of the weight. -/
theorem half_or_half (Ω : (E → G) → ℝ) :
    ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ low G E, Ω g ^ 2 ∨
      ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ high G E, Ω g ^ 2 := by
  have h1 := sum_parts Ω
  by_contra h2
  rw [not_or, not_le, not_le] at h2
  linarith [h2.1, h2.2]

/-- The density of the links with another value than one. -/
theorem fieldMean_realState (hE : 0 < Fintype.card E) {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) :
    fieldMean (realState Ω) * (Fintype.card E * ∑ g, Ω g ^ 2) =
      Fintype.card E * ∑ g, Ω g ^ 2 - ∑ g, (oneCount g : ℝ) * Ω g ^ 2 := by
  have h0 : ∀ g, ‖(Ω g : ℂ)‖ ^ 2 = Ω g ^ 2 := fun g ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : ‖realState Ω‖ ^ 2 = ∑ g, Ω g ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun g _ ↦ h0 g
  have h2 : ∑ e, ‖unitPart e (realState Ω)‖ ^ 2 = ∑ g, (oneCount g : ℝ) * Ω g ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, unitPart_apply]
    rw [sum_comm]
    refine sum_congr rfl fun g _ ↦ ?_
    have h3 : ∀ e, ‖(if g e = 1 then realState Ω g else 0 : ℂ)‖ ^ 2 =
        if g e = 1 then Ω g ^ 2 else 0 := fun e ↦ by
      split_ifs
      · exact h0 g
      · simp
    simp only [h3]
    rw [← sum_filter, sum_const, nsmul_eq_mul, oneCount]
  have h3 : (0 : ℝ) < ∑ g, Ω g ^ 2 := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have hE0 : (0 : ℝ) < Fintype.card E := Nat.cast_pos.2 hE
  rw [fieldMean, fieldForm, h1, div_mul_cancel₀ _ (by positivity), sum_sub_distrib, h2, sum_const,
    card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **The side with half of the weight**, from the density. -/
theorem half_of_density (hE : 0 < Fintype.card E) {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) :
    (fieldMean (realState Ω) ≤ 1 / 4 → ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ high G E, Ω g ^ 2) ∧
    (3 / 4 ≤ fieldMean (realState Ω) → ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ low G E, Ω g ^ 2) := by
  have h1 := fieldMean_realState hE hΩ
  have h2 := sum_parts Ω
  set N := ∑ g, Ω g ^ 2 with hN
  set μ := ∑ g with g ∈ low G E, Ω g ^ 2 with hμ
  set ν := ∑ g with g ∈ high G E, Ω g ^ 2 with hν
  have hN0 : 0 < N := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have hV : (0 : ℝ) < Fintype.card E := Nat.cast_pos.2 hE
  set M : ℝ := (Fintype.card E : ℝ) with hM
  have hfil : univ.filter (fun g ↦ g ∉ low G E) = univ.filter fun g ↦ g ∈ high G E :=
    filter_congr fun _ _ ↦ Iff.rfl
  have h3 : 2 * ∑ g, (oneCount g : ℝ) * Ω g ^ 2 ≤ M * μ + 2 * M * ν := by
    rw [← sum_filter_add_sum_filter_not univ (fun g ↦ g ∈ low G E), hfil, hμ, hν, mul_sum,
      mul_sum, mul_add, mul_sum, mul_sum]
    refine add_le_add (sum_le_sum fun g hg ↦ ?_) (sum_le_sum fun g _ ↦ ?_)
    · have h4 : 2 * oneCount g ≤ Fintype.card E := (mem_filter.1 hg).2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hM]; exact_mod_cast h4) (sq_nonneg _)
    · have h4 : oneCount g ≤ Fintype.card E := card_le_univ _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) two_pos.le
      rw [hM]
      exact_mod_cast h4
  have h4 : M * ν ≤ 2 * ∑ g, (oneCount g : ℝ) * Ω g ^ 2 := by
    rw [hν, mul_sum, mul_sum]
    refine (sum_le_sum fun g hg ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun g _ _ ↦ by positivity)
    have h4 : ¬ 2 * oneCount g ≤ Fintype.card E := (mem_filter.1 hg).2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [hM]; exact_mod_cast (not_le.1 h4).le) (sq_nonneg _)
  constructor
  · intro h5
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ M * N)
    refine le_of_mul_le_mul_left ?_ hV
    rw [← h2] at h6 h1 ⊢
    linarith
  · intro h5
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ M * N)
    refine le_of_mul_le_mul_left ?_ hV
    rw [← h2] at h6 h1 ⊢
    linarith

/-! ### The crossing -/

variable {D : ℕ} {ε : ℝ}

open scoped Classical in
/-- **The two parts at one field.** -/
theorem parts_cutTop (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hD : 1 ≤ D)
    (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D) (hDE : 4 * D ≤ Fintype.card E) {l : ℝ}
    {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω)
    (hε : ∑ g with g ∈ middle G E 4, Ω g ^ 2 ≤ ε * ∑ g, Ω g ^ 2) :
    (fieldMean (realState Ω) ≤ 1 / 4 → l - totalCoupling V E P a b J h * ε ≤
      cutTop (eventMatrix Λ plaq a b J h) (high G E)) ∧
    (3 / 4 ≤ fieldMean (realState Ω) → l - totalCoupling V E P a b J h * ε ≤
      cutTop (eventMatrix Λ plaq a b J h) (low G E)) ∧
    (l - totalCoupling V E P a b J h * ε ≤ cutTop (eventMatrix Λ plaq a b J h) (low G E) ∨
      l - totalCoupling V E P a b J h * ε ≤
        cutTop (eventMatrix Λ plaq a b J h) (high G E)) := by
  have h2 := fun {A} ↦ le_cutTop_side (A := A) ha hb hJ hh hD hv hDE hΩ hl hε
  obtain ⟨h4, h5⟩ := half_of_density (by omega : 0 < Fintype.card E) hΩ
  exact ⟨fun h ↦ h2 (.inr rfl) (h4 h), fun h ↦ h2 (.inl rfl) (h5 h),
    (half_or_half Ω).imp (fun h ↦ h2 (.inl rfl) h) fun h ↦ h2 (.inr rfl) h⟩

/-- **The field `h` is a crossing with the error `δ`**: the configurations with at most half of the
links equal to one and the others have the same lowest energy, this energy is at most `E₀ + δ`, `E₀`
the lowest energy, and a plane of states has energies of at most `E₀ + 2 δ`. -/
structure IsCrossing (G : Type*) [Group G] [Fintype G] [DecidableEq G] {V E P : Type*}
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] (Λ : Lattice V E)
    (plaq : P → Σ x, Λ.Path x x) (a b J h δ : ℝ) : Prop where
  /-- The two parts have the same lowest energy. -/
  cut_eq : cutTop (eventMatrix (G := G) Λ plaq a b J h) (low G E) =
    cutTop (eventMatrix Λ plaq a b J h) (high G E)
  /-- The lowest energy of a part, and two levels that are close. -/
  levels : ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (E → G)), IsLowestTwoField Λ plaq a b J h E₀ f ∧
    totalCoupling V E P a b J h - cutTop (eventMatrix (G := G) Λ plaq a b J h) (low G E) ≤ E₀ + δ ∧
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (E → G)), Module.finrank ℂ W = 2 ∧
      ∀ f ∈ W, RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ ≤ (E₀ + 2 * δ) * ‖f‖ ^ 2

open scoped Classical in
/-- **The crossing on one lattice.** -/
theorem exists_crossing_field [Nontrivial G] {h₁ h₂ g : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h₁) (hhh : h₁ ≤ h₂) (hD : 1 ≤ D) (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D)
    (hDE : 4 * D ≤ Fintype.card E) (hε0 : 0 ≤ ε)
    (hε : ∀ h, 0 ≤ h → ∀ (l : ℝ) (Ω : (E → G) → ℝ), (∀ g, 0 < Ω g) →
      eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω →
        ∑ g with g ∈ middle G E 4, Ω g ^ 2 ≤ ε * ∑ g, Ω g ^ 2)
    (hd₁ : ∀ E₀ (f : EuclideanSpace ℂ (E → G)), IsLowestTwoField Λ plaq a b J h₁ E₀ f →
      3 / 4 ≤ fieldMean f)
    (hd₂ : ∀ E₀ (f : EuclideanSpace ℂ (E → G)), IsLowestTwoField Λ plaq a b J h₂ E₀ f →
      fieldMean f ≤ 1 / 4)
    (hg₁ : HasGapTwoField G Λ plaq a b J h₁ g) (hg₂ : HasGapTwoField G Λ plaq a b J h₂ g)
    (hcost : 2 * (totalCoupling V E P a b J h₂ * ε) < g) :
    ∃ h ∈ Set.Icc h₁ h₂,
      IsCrossing G Λ plaq a b J h (totalCoupling V E P a b J h * ε) := by
  have hA0 : (low G E).Nonempty := low_nonempty
  have hB0 : (high G E).Nonempty := high_nonempty (by omega)
  have hAB : Disjoint (low G E) (high G E) := Set.disjoint_left.2 fun _ h h' ↦ h' h
  have key : ∀ h, 0 ≤ h → ∃ (l : ℝ) (Ω : (E → G) → ℝ), (∀ g, 0 < Ω g) ∧
      eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω := fun h hh ↦ exists_pos_eigenvector ha hb hJ hh
  have hh₂ : 0 ≤ h₂ := hh.trans hhh
  have hmono : totalCoupling V E P a b J h₁ * ε ≤ totalCoupling V E P a b J h₂ * ε := by
    unfold totalCoupling
    gcongr
  -- at `h₁` the first part has the lower energy
  have h1 : cutTop (eventMatrix Λ plaq a b J h₁) (high G E) ≤
      cutTop (eventMatrix Λ plaq a b J h₁) (low G E) := by
    obtain ⟨l, Ω, hΩ, hl⟩ := key h₁ hh
    have h2 := isLowest_realState ha.le hb hJ hh hΩ hl
    have h3 := (parts_cutTop ha.le hb hJ hh hD hv hDE hΩ hl (hε _ hh l Ω hΩ hl)).2.1 (hd₁ _ _ h2)
    by_contra! h4
    obtain ⟨W, hW, h5⟩ := exists_plane ha hb hJ hh hΩ hl hA0 hB0 hAB h3 (h3.trans h4.le)
    have h6 := hasGap_contra hg₁ h2 hW h5
    linarith
  have h2 : cutTop (eventMatrix Λ plaq a b J h₂) (low G E) ≤
      cutTop (eventMatrix Λ plaq a b J h₂) (high G E) := by
    obtain ⟨l, Ω, hΩ, hl⟩ := key h₂ hh₂
    have h2 := isLowest_realState ha.le hb hJ hh₂ hΩ hl
    have h3 := (parts_cutTop ha.le hb hJ hh₂ hD hv hDE hΩ hl (hε _ hh₂ l Ω hΩ hl)).1 (hd₂ _ _ h2)
    by_contra! h4
    obtain ⟨W, hW, h5⟩ := exists_plane ha hb hJ hh₂ hΩ hl hA0 hB0 hAB (h3.trans h4.le) h3
    have h6 := hasGap_contra hg₂ h2 hW h5
    linarith
  -- the crossing
  obtain ⟨h, hmem, h3⟩ := exists_crossing (fun h ↦ eventMatrix Λ plaq a b J h)
    (d := fun g ↦ (oneCount g : ℝ)) (fun s t x y ↦ eventMatrix_field s t x y) hA0 hB0 hhh h1 h2
  have hh0 : 0 ≤ h := hh.trans hmem.1
  obtain ⟨l, Ω, hΩ, hl⟩ := key h hh0
  have h5 : l - totalCoupling V E P a b J h * ε ≤
        cutTop (eventMatrix Λ plaq a b J h) (low G E) ∧
      l - totalCoupling V E P a b J h * ε ≤
        cutTop (eventMatrix Λ plaq a b J h) (high G E) := by
    have h3' : cutTop (eventMatrix Λ plaq a b J h) (low G E) =
        cutTop (eventMatrix Λ plaq a b J h) (high G E) := h3
    rcases (parts_cutTop ha.le hb hJ hh0 hD hv hDE hΩ hl (hε _ hh0 l Ω hΩ hl)).2.2 with h4 | h4
    · exact ⟨h4, h4.trans_eq h3'⟩
    · exact ⟨h4.trans_eq h3'.symm, h4⟩
  exact ⟨h, hmem, h3, _, _, isLowest_realState ha.le hb hJ hh0 hΩ hl, by linarith [h5.1],
    exists_plane ha hb hJ hh0 hΩ hl hA0 hB0 hAB h5.1 h5.2⟩

/-! ### Trial states at another field -/

open scoped Classical in
/-- **A trial state at another field** from a part with half of the weight. -/
theorem trial_ge {h' w l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hD : 1 ≤ D)
    (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D) (hDE : 4 * D ≤ Fintype.card E)
    {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω)
    (hw : ∑ g with g ∈ middle G E 128, Ω g ^ 2 ≤ w * ∑ g, Ω g ^ 2) {A : Set (E → G)}
    (hA : A = low G E ∨ A = high G E) (hhalf : ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ A, Ω g ^ 2) :
    (l - totalCoupling V E P a b J h * w) * ∑ g with g ∈ A, Ω g ^ 2 +
      (h' - h) * ∑ g with g ∈ A, (oneCount g : ℝ) * Ω g ^ 2 ≤
        cutTop (eventMatrix Λ plaq a b J h') A * ∑ g with g ∈ A, Ω g ^ 2 := by
  have hR : 0 ≤ totalCoupling V E P a b J h := by unfold totalCoupling; positivity
  have hN : 0 < ∑ g, Ω g ^ 2 := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp only [h, Set.mem_empty_iff_false, filter_false, sum_empty, mul_zero] at hhalf
    linarith
  have h1 := form_cut_ge eventMatrix_symm (fun x y ↦ eventMatrix_nonneg ha hb hJ hh x y) hl
    (sum_eventMatrix_le hb hh) A (middle G E 128)
      fun x hx y hy hne ↦ mem_middle_of_ne_zero (by norm_num) hD hv hDE hA hx hy hne
  have h2 := form_le (eventMatrix Λ plaq a b J h') hne (u := fun x ↦ if x ∈ A then Ω x else 0)
    fun x hx ↦ ite_eq_right hx
  have h3 := form_diagonal (fun h ↦ eventMatrix Λ plaq a b J h) (d := fun g ↦ (oneCount g : ℝ))
    (fun s t x y ↦ eventMatrix_field s t x y) h' h fun x ↦ if x ∈ A then Ω x else 0
  have h4 : ∀ c : (E → G) → ℝ, ∑ x, c x * (if x ∈ A then Ω x else 0) ^ 2 =
      ∑ g with g ∈ A, c g * Ω g ^ 2 := fun c ↦ by
    rw [sum_filter]
    exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have h5 := h4 fun _ ↦ 1
  simp only [one_mul] at h5
  rw [h4] at h3
  rw [h5] at h2
  have hw0 : 0 ≤ w := by
    by_contra h
    have h4 := mul_neg_of_neg_of_pos (not_le.1 h) hN
    have h5 : 0 ≤ ∑ g with g ∈ middle G E 128, Ω g ^ 2 := sum_nonneg fun x _ ↦ sq_nonneg _
    linarith
  have h6 := mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hhalf hw0))
    (by linarith : 0 ≤ totalCoupling V E P a b J h / 2)
  have h7 : form (eventMatrix Λ plaq a b J h') (fun x ↦ if x ∈ A then Ω x else 0) =
      form (eventMatrix Λ plaq a b J h) (fun x ↦ if x ∈ A then Ω x else 0) +
        (h' - h) * ∑ g with g ∈ A, (oneCount g : ℝ) * Ω g ^ 2 := h3
  rw [h7] at h2
  linarith

open scoped Classical in
/-- **A trial state with few links equal to one**, at a smaller field. -/
theorem low_part_trial {h' w l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hD : 1 ≤ D) (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D) (hDE : 4 * D ≤ Fintype.card E)
    (hle : h' ≤ h) {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω)
    (hw : ∑ g with g ∈ middle G E 128, Ω g ^ 2 ≤ w * ∑ g, Ω g ^ 2) (hw1 : w ≤ 1 / 500)
    (hhalf : ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ low G E, Ω g ^ 2) :
    l - totalCoupling V E P a b J h * w - (h - h') * (Fintype.card E / 80) ≤
      cutTop (eventMatrix Λ plaq a b J h') (low G E) := by
  have h1 := trial_ge (h' := h') ha hb hJ hh hD hv hDE hΩ hl hw (.inl rfl) hhalf
  set μ := ∑ g with g ∈ low G E, Ω g ^ 2 with hμ
  set W := ∑ g with g ∈ middle G E 128, Ω g ^ 2 with hWd
  have hN : 0 < ∑ g, Ω g ^ 2 := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have hμ0 : 0 < μ := by linarith
  set M : ℝ := (Fintype.card E : ℝ) with hM
  have hV : 0 ≤ M := Nat.cast_nonneg _
  have h2 : ∑ g with g ∈ low G E, (oneCount g : ℝ) * Ω g ^ 2 ≤ M / 128 * μ + M / 2 * W := by
    rw [hμ, hWd, mul_sum, mul_sum, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun g _ ↦ ?_
    have hs := sq_nonneg (Ω g)
    by_cases h3 : g ∈ low G E
    · rw [ite_eq_left h3, ite_eq_left h3]
      have h3' : (2 * oneCount g : ℝ) ≤ M := by rw [hM]; exact_mod_cast (show _ ≤ _ from h3)
      have h6 := mul_le_mul_of_nonneg_right h3' hs
      split_ifs with h4
      · have := mul_nonneg hV hs
        linarith
      · have h5 : 128 * oneCount g ≤ Fintype.card E := by
          by_contra h6
          have h7 : 2 * oneCount g ≤ Fintype.card E := h3
          exact h4 ⟨by omega, by omega⟩
        have h5' : (128 * oneCount g : ℝ) ≤ M := by rw [hM]; exact_mod_cast h5
        have := mul_le_mul_of_nonneg_right h5' hs
        linarith
    · rw [ite_eq_right h3, ite_eq_right h3, zero_add]
      split_ifs <;> positivity
  have h3 : W ≤ 1 / 250 * μ := by
    have h4 := mul_le_mul_of_nonneg_right hw1 hN.le
    linarith
  have h4 : ∑ g with g ∈ low G E, (oneCount g : ℝ) * Ω g ^ 2 ≤ M / 80 * μ := by
    have h5 := mul_le_mul_of_nonneg_left h3 hV
    have h6 := mul_nonneg hV hμ0.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hle)
  refine le_of_mul_le_mul_right ?_ hμ0
  linarith

open scoped Classical in
/-- **A trial state with most links equal to one**, at a larger field. -/
theorem high_part_trial {h' w l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hD : 1 ≤ D) (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D) (hDE : 4 * D ≤ Fintype.card E)
    (hle : h ≤ h') {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω)
    (hw : ∑ g with g ∈ middle G E 128, Ω g ^ 2 ≤ w * ∑ g, Ω g ^ 2) (hw1 : w ≤ 1 / 500)
    (hhalf : ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ high G E, Ω g ^ 2) :
    l - totalCoupling V E P a b J h * w +
      (h' - h) * (Fintype.card E - Fintype.card E / 80) ≤
        cutTop (eventMatrix Λ plaq a b J h') (high G E) := by
  have h1 := trial_ge (h' := h') ha hb hJ hh hD hv hDE hΩ hl hw (.inr rfl) hhalf
  set μ := ∑ g with g ∈ high G E, Ω g ^ 2 with hμ
  set W := ∑ g with g ∈ middle G E 128, Ω g ^ 2 with hWd
  have hN : 0 < ∑ g, Ω g ^ 2 := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have hμ0 : 0 < μ := by linarith
  set M : ℝ := (Fintype.card E : ℝ) with hM
  have hV : 0 ≤ M := Nat.cast_nonneg _
  have h2 : (M - M / 128) * μ ≤
      ∑ g with g ∈ high G E, (oneCount g : ℝ) * Ω g ^ 2 + M * W := by
    rw [hμ, hWd, mul_sum, mul_sum, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun g _ ↦ ?_
    have hs := sq_nonneg (Ω g)
    have hVs := mul_nonneg hV hs
    by_cases h3 : g ∈ high G E
    · rw [ite_eq_left h3, ite_eq_left h3]
      split_ifs with h4
      · have h5 : 0 ≤ (oneCount g : ℝ) * Ω g ^ 2 := by positivity
        linarith
      · have h5 : 128 * Fintype.card E ≤ 128 * oneCount g + Fintype.card E := by
          by_contra h6
          have h7 : ¬ 2 * oneCount g ≤ Fintype.card E := h3
          exact h4 ⟨by omega, by omega⟩
        have h5' : (128 * M : ℝ) ≤ 128 * oneCount g + M := by rw [hM]; exact_mod_cast h5
        have h6 := mul_le_mul_of_nonneg_right h5' hs
        linarith
    · rw [ite_eq_right h3, ite_eq_right h3, zero_add]
      split_ifs <;> positivity
  have h3 : W ≤ 1 / 250 * μ := by
    have h4 := mul_le_mul_of_nonneg_right hw1 hN.le
    linarith
  have h4 : (M - M / 80) * μ ≤ ∑ g with g ∈ high G E, (oneCount g : ℝ) * Ω g ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left h3 hV
    have h6 := mul_nonneg hV hμ0.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hle)
  refine le_of_mul_le_mul_right ?_ hμ0
  linarith

/-! ### The slopes of the two parts -/

/-- With few links equal to one the energy changes at least with the slope `N / 2`. -/
theorem cutTop_low_le [Nontrivial G] {h h' : ℝ} (hle : h ≤ h') :
    cutTop (eventMatrix Λ plaq a b J h') (low G E) ≤
      cutTop (eventMatrix Λ plaq a b J h) (low G E) + (h' - h) * (Fintype.card E / 2) := by
  obtain ⟨u, hu, h1, -⟩ := exists_cutTop (eventMatrix Λ plaq a b J h') (low_nonempty (G := G))
  obtain ⟨-, -, -, h2⟩ := exists_cutTop (eventMatrix Λ plaq a b J h) (low_nonempty (G := G))
  have h3 := form_diagonal (fun h ↦ eventMatrix Λ plaq a b J h) (d := fun g ↦ (oneCount g : ℝ))
    (fun s t x y ↦ eventMatrix_field s t x y) h' h u
  rw [← h1]
  refine (le_of_eq h3).trans (add_le_add (h2 u hu)
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hle)))
  calc _ ≤ ∑ x, (Fintype.card E / 2 : ℝ) * u x ^ 2 := sum_le_sum fun x _ ↦ by
        by_cases hx : x ∈ low G E
        · have h4 : (2 * oneCount x : ℝ) ≤ Fintype.card E := by exact_mod_cast (show _ ≤ _ from hx)
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        · simp [hu.2 x hx]
    _ = _ := by rw [← mul_sum, hu.1, mul_one]

/-- With most links equal to one it changes at most with this slope. -/
theorem le_cutTop_high (hE : 0 < Fintype.card E) {h h' : ℝ} (hle : h ≤ h') :
    cutTop (eventMatrix Λ plaq a b J h) (high G E) + (h' - h) * (Fintype.card E / 2) ≤
      cutTop (eventMatrix Λ plaq a b J h') (high G E) := by
  obtain ⟨u, hu, h1, -⟩ := exists_cutTop (eventMatrix Λ plaq a b J h) (high_nonempty (G := G) hE)
  obtain ⟨-, -, -, h2⟩ := exists_cutTop (eventMatrix Λ plaq a b J h') (high_nonempty (G := G) hE)
  have h3 := form_diagonal (fun h ↦ eventMatrix Λ plaq a b J h) (d := fun g ↦ (oneCount g : ℝ))
    (fun s t x y ↦ eventMatrix_field s t x y) h' h u
  rw [← h1]
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hle)) _)
    ((le_of_eq h3.symm).trans (h2 u hu))
  calc (Fintype.card E / 2 : ℝ) = ∑ x, (Fintype.card E / 2 : ℝ) * u x ^ 2 := by
        rw [← mul_sum, hu.1, mul_one]
    _ ≤ _ := sum_le_sum fun x _ ↦ by
        by_cases hx : x ∈ high G E
        · have h4 : (Fintype.card E : ℝ) ≤ 2 * oneCount x := by
            exact_mod_cast (not_le.1 (show ¬ _ ≤ _ from hx)).le
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        · simp [hu.2 x hx]

/-- The largest mean in a part is at most the largest eigenvalue. -/
theorem cutTop_le_top (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l : ℝ}
    {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω)
    {A : Set (E → G)} (hA : A.Nonempty) : cutTop (eventMatrix Λ plaq a b J h) A ≤ l := by
  classical
  obtain ⟨u, hu, h1, -⟩ := exists_cutTop (eventMatrix Λ plaq a b J h) hA
  have h2 := LevelCount.sum_mul_mulVec_le (isHermitian_eventMatrix (Λ := Λ) (plaq := plaq))
    (fun x y _ ↦ eventMatrix_nonneg ha hb hJ hh x y) hΩ hl u
  rw [hu.1, mul_one] at h2
  exact h1 ▸ h2

open scoped Classical in
/-- **The slope of the lowest energy on one side of a crossing.** Let the two parts have the same
lowest energy at the field `h₀`. Between `h` and the field in the middle between `h₀` and `h` the
lowest energy has the slope of one phase, up to `1/64` of the largest one, if `h` is not too near
to `h₀`. `w` bounds the weight of the intermediate densities. -/
theorem exists_slope_of_crossing [Nontrivial G] {h₀ w g : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (hh₀ : 0 ≤ h₀) (hD : 1 ≤ D)
    (hv : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ D) (hDE : 4 * D ≤ Fintype.card E) (hg : 0 < g)
    (hw : ∀ h, 0 ≤ h → ∀ (l : ℝ) (Ω : (E → G) → ℝ), (∀ g, 0 < Ω g) →
      eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω →
        ∑ g with g ∈ middle G E 128, Ω g ^ 2 ≤ w * ∑ g, Ω g ^ 2) (hw1 : w ≤ 1 / 500)
    (hcost : totalCoupling V E P a b J ((h + h₀) / 2) * w ≤ g / 5)
    (hcut : cutTop (eventMatrix Λ plaq a b J h₀) (low G E) =
      cutTop (eventMatrix Λ plaq a b J h₀) (high G E))
    (hfar : 64 * g ≤ |h - h₀| / 2 * Fintype.card E) :
    ∃ κ : Bool, 0 ≤ h + (bif κ then |h - h₀| / 2 else -(|h - h₀| / 2)) ∧
      ∃ (E₀ E₁ : ℝ) (f f' : EuclideanSpace ℂ (E → G)), IsLowestTwoField Λ plaq a b J h E₀ f ∧
        IsLowestTwoField Λ plaq a b J (h + bif κ then |h - h₀| / 2 else -(|h - h₀| / 2)) E₁ f' ∧
        E₀ + (bif κ then |h - h₀| / 2 * Fintype.card E else 0) ≤
          E₁ + |h - h₀| / 2 * Fintype.card E / 64 := by
  set h' := (h + h₀) / 2 with hh'd
  have hh' : 0 ≤ h' := by positivity
  have hE : 0 < Fintype.card E := by omega
  obtain ⟨l, Ω, hΩ, hl⟩ := exists_pos_eigenvector (Λ := Λ) (plaq := plaq) (G := G) ha hb hJ hh
  obtain ⟨l', Ω', hΩ', hl'⟩ := exists_pos_eigenvector (Λ := Λ) (plaq := plaq) (G := G) ha hb hJ hh'
  have hw' := hw h' hh' l' Ω' hΩ' hl'
  have hC : ∀ x y, totalCoupling V E P a b J x - totalCoupling V E P a b J y =
      (x - y) * Fintype.card E := fun x y ↦ by
    unfold totalCoupling
    ring
  have low₀ := isLowest_realState ha.le hb hJ hh hΩ hl
  have low' := isLowest_realState ha.le hb hJ hh' hΩ' hl'
  have top := fun {A} ↦ cutTop_le_top (A := A) ha.le hb hJ hh hΩ hl
  have top' := fun {A} ↦ cutTop_le_top (A := A) ha.le hb hJ hh' hΩ' hl'
  rcases le_total h₀ h with hle | hle
  · -- most links are equal to one
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at hfar ⊢
    have h2 : h - h' = (h - h₀) / 2 := by rw [hh'd]; ring
    have h3 : h' - h₀ = (h - h₀) / 2 := by rw [hh'd]; ring
    have h4 : h₀ ≤ h' := by linarith
    have h5 : h' ≤ h := by linarith
    have hhalf := (half_or_half Ω').resolve_left fun hbad ↦ by
      have h6 := low_part_trial ha.le hb hJ hh' hD hv hDE h4 hΩ' hl' hw' hw1 hbad
      have h7 := le_cutTop_high (G := G) (Λ := Λ) (plaq := plaq) (a := a) (b := b) (J := J) hE h4
      have h8 := top' (high_nonempty (G := G) hE)
      rw [h3] at h6 h7
      linarith
    have h6 := high_part_trial ha.le hb hJ hh' hD hv hDE h5 hΩ' hl' hw' hw1 hhalf
    have h7 := top (high_nonempty (G := G) hE)
    rw [h2] at h6
    have h8 : h + (bif false then (h - h₀) / 2 else -((h - h₀) / 2)) = h' := by
      simp only [Bool.cond_false]
      linarith
    refine ⟨false, by rw [h8]; exact hh', _, _, _, _, low₀, by rw [h8]; exact low', ?_⟩
    have h9 := hC h h'
    rw [h2] at h9
    simp only [Bool.cond_false]
    linarith
  · -- few links are equal to one
    rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hfar ⊢
    have h2 : h' - h = (h₀ - h) / 2 := by rw [hh'd]; ring
    have h3 : h₀ - h' = (h₀ - h) / 2 := by rw [hh'd]; ring
    have h4 : h' ≤ h₀ := by linarith
    have h5 : h ≤ h' := by linarith
    have hhalf := (half_or_half Ω').resolve_right fun hbad ↦ by
      have h6 := high_part_trial ha.le hb hJ hh' hD hv hDE h4 hΩ' hl' hw' hw1 hbad
      have h7 := cutTop_low_le (G := G) (Λ := Λ) (plaq := plaq) (a := a) (b := b) (J := J) h4
      have h8 := top' (low_nonempty (G := G))
      rw [h3] at h6 h7
      linarith
    have h6 := low_part_trial ha.le hb hJ hh' hD hv hDE h5 hΩ' hl' hw' hw1 hhalf
    have h7 := top (low_nonempty (G := G))
    rw [h2] at h6
    have h8 : h + (bif true then (h₀ - h) / 2 else -((h₀ - h) / 2)) = h' := by
      simp only [Bool.cond_true]
      linarith
    refine ⟨true, by rw [h8]; exact hh', _, _, _, _, low₀, by rw [h8]; exact low', ?_⟩
    have h9 := hC h' h
    rw [h2] at h9
    simp only [Bool.cond_true]
    linarith

end LGT.TwoFieldCut

end
