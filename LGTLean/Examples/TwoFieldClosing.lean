/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldDensity
import LGTLean.Examples.TwoFieldOneLevel
import LGTLean.Net.CutLevels

/-!
# Two levels that are exponentially close near the transition

The theory in two fields of a finite group on the `L × L` torus, `L = 2 ℓ`. Cut the configurations
of the links at the density `1/2` of the links with `g_e = 1`.

* `LGT.GroupElement.le_cutTop_side`: the cut costs at most `C L⁴ e^{-L/16}`, since intermediate
  densities are improbable in the ground state (`LGT.MatterCells.window_le`).
* `LGT.GroupElement.exists_plane`: if both parts have states with energies below `E₀ + ε`, there is
  a plane of states with energies below `E₀ + 2 ε`.
* `LGT.GroupElement.hasGap_contra`: then there is not one ground state with a gap `g > 2 ε`.
-/

open Finset Filter Topology Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open MatterCells CutLevels

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-! ### The matrix -/

section Matrix

variable {L : ℕ} [NeZero L] {a b J h : ℝ}

/-- The number of the links with the value one. -/
def oneCard (g : LinkConf G L) : ℕ := #{e | g e = 1}

/-- The matrix of the constant minus the Hamiltonian. -/
abbrev linkMatrix (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b J h : ℝ) : Matrix (LinkConf G L) (LinkConf G L) ℝ :=
  eventMatrix (squareTorus L) (squareTorusPlaquettes L) a b J h

/-- The constant. -/
abbrev linkConstant (L : ℕ) [NeZero L] (a b J h : ℝ) : ℝ :=
  totalCoupling (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) a b J h

theorem linkMatrix_symm (g g' : LinkConf G L) : linkMatrix G L a b J h g g' =
    linkMatrix G L a b J h g' g := by
  have h1 := (isHermitian_eventMatrix (Λ := squareTorus L) (plaq := squareTorusPlaquettes L)
    (G := G) (a := a) (b := b) (J := J) (h := h)).apply g' g
  rwa [star_trivial] at h1

theorem linkConstant_eq (L : ℕ) [NeZero L] (a b J h : ℝ) :
    linkConstant L a b J h = (2 * a + b + J + 2 * h) * (L : ℝ) ^ 2 := by
  rw [linkConstant, totalCoupling]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
  push_cast
  ring

theorem linkMatrix_apply (g g' : LinkConf G L) : linkMatrix G L a b J h g g' =
    (linkMatrix G L a b J h *ᵥ Pi.single g' 1) g := by
  rw [mulVec_single_one]
  rfl

/-- The dependence on the field. -/
theorem linkMatrix_field (s t : ℝ) (g g' : LinkConf G L) : linkMatrix G L a b J s g g' =
    linkMatrix G L a b J t g g' + if g = g' then (s - t) * (oneCard g : ℝ) else 0 := by
  rw [linkMatrix_apply, linkMatrix_apply, eventMatrix_mulVec, eventMatrix_mulVec]
  have h1 : ∑ e, (if g e = 1 then (Pi.single g' (1 : ℝ) : LinkConf G L → ℝ) g else 0) =
      if g = g' then (oneCard g : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Pi.single_apply]
    split_ifs <;> simp [oneCard]
  rw [h1]
  split_ifs <;> ring

/-- The sums of the rows. -/
theorem sum_linkMatrix_le (hb : 0 ≤ b) (hh : 0 ≤ h) (g : LinkConf G L) :
    ∑ g', linkMatrix G L a b J h g g' ≤ linkConstant L a b J h := by
  have h1 : ∑ g', linkMatrix G L a b J h g g' = (linkMatrix G L a b J h *ᵥ fun _ ↦ 1) g := by
    simp [mulVec, dotProduct]
  have hq : (Fintype.card G : ℝ)⁻¹ * ∑ _x : G, (1 : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have h2 : ∀ {ι : Type} [Fintype ι] (Q : ι → Prop) [DecidablePred Q],
      ∑ i, (if Q i then (1 : ℝ) else 0) ≤ Fintype.card ι := fun {ι} _ Q _ ↦ by
    rw [sum_boole]
    exact_mod_cast card_le_univ _
  rw [h1, eventMatrix_mulVec, linkConstant, totalCoupling]
  simp only [hq]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have h3 := mul_le_mul_of_nonneg_left (h2 fun p ↦ (squareTorusPlaquettes L p).2.holonomy g = 1) hb
  have h4 := mul_le_mul_of_nonneg_left (h2 fun e ↦ g e = 1) hh
  linarith

/-- **An entry of the matrix changes the number of the links with the value one by at most
four.** -/
theorem oneCard_le_of_ne_zero {g g' : LinkConf G L} (hne : linkMatrix G L a b J h g g' ≠ 0) :
    oneCard g' ≤ oneCard g + 4 := by
  have key : ∀ T : Finset ((ZMod L × ZMod L) × Bool), #T ≤ 4 → (∀ e ∉ T, g' e = g e) →
      oneCard g' ≤ oneCard g + 4 := fun T hT h1 ↦ by
    refine le_trans (card_le_card (t := ({e | g e = 1} : Finset _) ∪ T) fun e he ↦ ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
    by_cases h2 : e ∈ T
    · exact mem_union_right _ h2
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [← h1 e h2]
      exact (mem_filter.1 he).2
  have hs : ∀ x : LinkConf G L, x ≠ g' → (Pi.single g' (1 : ℝ) : LinkConf G L → ℝ) x = 0 :=
    fun x hx ↦ Pi.single_eq_of_ne hx _
  by_contra hno
  refine hne ?_
  rw [linkMatrix_apply, eventMatrix_mulVec]
  have h0 : g ≠ g' := fun h2 ↦ hno (by rw [h2]; omega)
  have h1 : ∀ e x, Function.update g e x ≠ g' := fun e x h2 ↦ hno (key {e} (by simp) fun e' he ↦ by
    rw [← h2, Function.update_of_ne (by simpa using he)])
  have h2 : ∀ v x, gaugeAct (Λ := squareTorus L) (Pi.mulSingle v x) g ≠ g' := fun v x h2 ↦ by
    refine hno (key {(v, false), (v, true), ((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true)}
      (card_le_four) fun e he ↦ ?_)
    simp only [mem_insert, mem_singleton, not_or] at he
    have h3 : (squareTorus L).src e ≠ v := fun h3 ↦ by
      obtain ⟨p, _ | _⟩ := e
      · exact he.1 (Prod.ext h3 rfl)
      · exact he.2.1 (Prod.ext h3 rfl)
    have h4 : (squareTorus L).dst e ≠ v := fun h4 ↦ by
      rw [dst_eq] at h4
      obtain ⟨p, _ | _⟩ := e
      · exact he.2.2.1 (Prod.ext (by rw [← h4]; simp [target]) rfl)
      · exact he.2.2.2 (Prod.ext (by rw [← h4]; simp [target]) rfl)
    rw [← h2]
    simp only [gaugeAct]
    rw [Pi.mulSingle_eq_of_ne h3, Pi.mulSingle_eq_of_ne h4, inv_one, one_mul, mul_one]
  simp [hs _ h0, hs _ (h1 _ _), hs _ (h2 _ _)]

/-! ### States -/

/-- The state of a real function. -/
def realState (F : LinkConf G L → ℝ) : EuclideanSpace ℂ (LinkConf G L) :=
  WithLp.toLp 2 fun g ↦ (F g : ℂ)

/-- The energy of a combination of two real functions. -/
theorem energy_combination (v w : LinkConf G L → ℝ) (α β : ℂ) :
    RCLike.re ⟪α • realState v + β • realState w,
      torusTwoFieldHamiltonian G L a b J h (α • realState v + β • realState w)⟫_ℂ =
      linkConstant L a b J h * ‖α • realState v + β • realState w‖ ^ 2 -
        (form (linkMatrix G L a b J h) (fun g ↦ α.re * v g + β.re * w g) +
          form (linkMatrix G L a b J h) fun g ↦ α.im * v g + β.im * w g) := by
  have h1 := re_inner_twoFieldHamiltonian (Λ := squareTorus L) (plaq := squareTorusPlaquettes L)
    (a := a) (b := b) (J := J) (h := h) (α • realState v + β • realState w)
  refine h1.trans ?_
  have h2 : ∀ g, ((α • realState v + β • realState w : EuclideanSpace ℂ (LinkConf G L)) g).re =
      α.re * v g + β.re * w g := fun g ↦ by simp [realState]
  have h3 : ∀ g, ((α • realState v + β • realState w : EuclideanSpace ℂ (LinkConf G L)) g).im =
      α.im * v g + β.im * w g := fun g ↦ by simp [realState]
  simp only [h2, h3, form, sum_add_distrib]

theorem norm_sq_combination {A B : Set (LinkConf G L)} (hAB : Disjoint A B)
    {v w : LinkConf G L → ℝ} (hv : v ∈ unitOn A) (hw : w ∈ unitOn B) (α β : ℂ) :
    ‖α • realState v + β • realState w‖ ^ 2 =
      (α.re ^ 2 + β.re ^ 2) + (α.im ^ 2 + β.im ^ 2) := by
  have h0 : ∀ x, v x * w x = 0 := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [hw.2 x (Set.disjoint_left.1 hAB hx), mul_zero]
    · rw [hv.2 x hx, zero_mul]
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∀ g, ‖(α • realState v + β • realState w : EuclideanSpace ℂ (LinkConf G L)) g‖ ^ 2 =
      (α.re ^ 2 + α.im ^ 2) * v g ^ 2 + (β.re ^ 2 + β.im ^ 2) * w g ^ 2 := fun g ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [realState, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.add_im, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
    linear_combination (2 * α.re * β.re + 2 * α.im * β.im) * h0 g
  simp only [h1, sum_add_distrib, ← mul_sum, hv.1, hw.1]
  ring

/-- **A plane of states with low energies.** -/
theorem exists_plane (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l ε : ℝ}
    {Ω : LinkConf G L → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : linkMatrix G L a b J h *ᵥ Ω = l • Ω)
    {A B : Set (LinkConf G L)} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (h1 : l - ε ≤ cutTop (linkMatrix G L a b J h) A)
    (h2 : l - ε ≤ cutTop (linkMatrix G L a b J h) B) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (LinkConf G L)), Module.finrank ℂ W = 2 ∧
      ∀ f ∈ W, RCLike.re ⟪f, torusTwoFieldHamiltonian G L a b J h f⟫_ℂ ≤
        (linkConstant L a b J h - l + 2 * ε) * ‖f‖ ^ 2 := by
  have h3 : ∀ u, form (linkMatrix G L a b J h) u ≤ l * ∑ x, u x ^ 2 :=
    LevelCount.sum_mul_mulVec_le (isHermitian_eventMatrix (Λ := squareTorus L)
      (plaq := squareTorusPlaquettes L)) (fun x y _ ↦ eventMatrix_nonneg ha.le hb hJ hh x y) hΩ hl
  obtain ⟨v, hv, w, hw, h4⟩ := CutLevels.exists_two_levels linkMatrix_symm h3 hA hB hAB h1 h2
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
    {Ω : LinkConf G L → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : linkMatrix G L a b J h *ᵥ Ω = l • Ω) :
    IsLowest a b J h (linkConstant L a b J h - l) (realState Ω) where
  ne_zero h0 := by
    have h1 := congrArg (fun f : EuclideanSpace ℂ (LinkConf G L) ↦ (f 1).re) h0
    simp only [realState, Complex.ofReal_re, PiLp.zero_apply, Complex.zero_re] at h1
    exact (hΩ 1).ne' h1
  energy := by
    ext g
    have h1 := twoFieldHamiltonian_ofReal (Λ := squareTorus L) (plaq := squareTorusPlaquettes L)
      (a := a) (b := b) (J := J) (h := h) Ω g
    refine h1.trans ?_
    have h2 : (eventMatrix (squareTorus L) (squareTorusPlaquettes L) a b J h *ᵥ Ω) g = l * Ω g :=
      congrFun hl g
    rw [h2, PiLp.smul_apply, realState, smul_eq_mul]
    push_cast
    ring
  lowest f := by
    have h1 := re_inner_twoFieldHamiltonian (Λ := squareTorus L) (plaq := squareTorusPlaquettes L)
      (a := a) (b := b) (J := J) (h := h) f
    have h2 := LevelCount.sum_mul_mulVec_le (isHermitian_eventMatrix (Λ := squareTorus L)
      (plaq := squareTorusPlaquettes L)) (fun x y _ ↦ eventMatrix_nonneg ha hb hJ hh x y) hΩ hl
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
theorem hasGap_contra {g E₀ δ : ℝ} (hgap : HasGap G L a b J h g)
    {f : EuclideanSpace ℂ (LinkConf G L)} (hf : IsLowest a b J h E₀ f)
    {W : Submodule ℂ (EuclideanSpace ℂ (LinkConf G L))} (hW : Module.finrank ℂ W = 2)
    (hlow : ∀ f ∈ W, RCLike.re ⟪f, torusTwoFieldHamiltonian G L a b J h f⟫_ℂ ≤
      (E₀ + δ) * ‖f‖ ^ 2) : g ≤ δ := by
  obtain ⟨E₁, f₁, hf₁, h1⟩ := hgap
  have hE : ∀ {E E' f f'}, IsLowest (G := G) (L := L) a b J h E f → IsLowest a b J h E' f' →
      E ≤ E' := fun {E E' f f'} H H' ↦ by
    have h2 := H.lowest f'
    rw [H'.energy, inner_smul_right, inner_self_eq_norm_sq_to_K] at h2
    have h3 : RCLike.re ((E' : ℂ) * (‖f'‖ : ℂ) ^ 2) = E' * ‖f'‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    have h4 : 0 < ‖f'‖ ^ 2 := by have := norm_pos_iff.2 H'.ne_zero; positivity
    exact le_of_mul_le_mul_right (h2.trans_eq h3) h4
  obtain rfl : E₁ = E₀ := le_antisymm (hE hf₁ hf) (hE hf hf₁)
  -- a state of the plane that is orthogonal to the ground state
  obtain ⟨x, hx, hx0⟩ : ∃ x : W, ⟪f₁, (x : EuclideanSpace ℂ (LinkConf G L))⟫_ℂ = 0 ∧ x ≠ 0 := by
    set T : W →ₗ[ℂ] ℂ := (innerₛₗ ℂ f₁).comp W.subtype with hT
    have h2 : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [hW, Module.finrank_self]; norm_num)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    exact ⟨x, LinearMap.mem_ker.1 hx, hx0⟩
  have h2 := (h1 _ hx).trans (hlow _ x.property)
  have h3 : 0 < ‖(x : EuclideanSpace ℂ (LinkConf G L))‖ ^ 2 := by
    have := norm_pos_iff.2 fun h : (x : EuclideanSpace ℂ (LinkConf G L)) = 0 ↦ hx0 (Subtype.ext h)
    positivity
  have h4 := le_of_mul_le_mul_right h2 h3
  linarith

/-! ### The two parts -/

open scoped Classical in
/-- **The cut costs little** on a side with half of the weight. -/
theorem le_cutTop_side (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hL : 4 ≤ L) {l ε : ℝ}
    {Ω : LinkConf G L → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : linkMatrix G L a b J h *ᵥ Ω = l • Ω)
    (hε : ∑ g with L ^ 2 ≤ 2 * oneCard g ∧ 2 * oneCard g ≤ 3 * L ^ 2, Ω g ^ 2 ≤
      ε * ∑ g, Ω g ^ 2) {A : Set (LinkConf G L)}
    (hA : A = {g | oneCard g ≤ L ^ 2} ∨ A = {g | ¬ oneCard g ≤ L ^ 2})
    (hhalf : ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ A, Ω g ^ 2) :
    l - linkConstant L a b J h * ε ≤ cutTop (linkMatrix G L a b J h) A := by
  have hV : 16 ≤ L ^ 2 := Nat.pow_le_pow_left hL 2
  refine le_cutTop linkMatrix_symm (fun x y ↦ eventMatrix_nonneg ha hb hJ hh x y) hl
    (sum_linkMatrix_le hb hh) ?_ A
      {g | L ^ 2 ≤ 2 * oneCard g ∧ 2 * oneCard g ≤ 3 * L ^ 2} (fun x hx y hy hne ↦ ?_)
      (sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty) (by simpa using hε) hhalf
  · rw [linkConstant_eq]
    positivity
  · have h1 := oneCard_le_of_ne_zero hne
    have h2 := oneCard_le_of_ne_zero (linkMatrix_symm x y ▸ hne)
    rcases hA with rfl | rfl <;> simp only [Set.mem_ofPred_eq, not_not] at hx hy ⊢ <;>
      constructor <;> constructor <;> omega

theorem nonempty_low [Nontrivial G] : {g : LinkConf G L | oneCard g ≤ L ^ 2}.Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact ⟨fun _ ↦ x, by simp [oneCard, hx]⟩

theorem nonempty_high : {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}.Nonempty := by
  refine ⟨1, ?_⟩
  have h1 : oneCard (1 : LinkConf G L) = L ^ 2 * 2 := by
    simp [oneCard, Fintype.card_prod, ZMod.card, sq]
  have h2 : 0 < L ^ 2 := pow_pos (NeZero.pos L) 2
  simp only [Set.mem_ofPred_eq, h1]
  omega

theorem disjoint_parts : Disjoint {g : LinkConf G L | oneCard g ≤ L ^ 2}
    {g | ¬ oneCard g ≤ L ^ 2} := Set.disjoint_left.2 fun _ h h' ↦ h' h

open scoped Classical in
/-- The two parts have together the whole weight. -/
theorem sum_parts (Ω : LinkConf G L → ℝ) :
    ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, Ω g ^ 2 +
      ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, Ω g ^ 2 = ∑ g, Ω g ^ 2 :=
  sum_filter_add_sum_filter_not _ _ _

open scoped Classical in
/-- One of the parts has at least half of the weight. -/
theorem half_or_half (Ω : LinkConf G L → ℝ) :
    ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, Ω g ^ 2 ∨
      ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, Ω g ^ 2 := by
  have h1 := sum_parts Ω
  by_contra h2
  rw [not_or, not_le, not_le] at h2
  linarith [h2.1, h2.2]

/-- The density of the links with another value than one. -/
theorem fieldDensity_realState {Ω : LinkConf G L → ℝ} (hΩ : ∀ g, 0 < Ω g) :
    fieldDensity (realState Ω) * (2 * (L ^ 2 * ∑ g, Ω g ^ 2)) =
      2 * (L ^ 2 * ∑ g, Ω g ^ 2) - ∑ g, (oneCard g : ℝ) * Ω g ^ 2 := by
  have h0 : ∀ g, ‖(Ω g : ℂ)‖ ^ 2 = Ω g ^ 2 := fun g ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hne : realState Ω ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : EuclideanSpace ℂ (LinkConf G L) ↦ (f 1).re) h
    simp only [realState, Complex.ofReal_re, PiLp.zero_apply, Complex.zero_re] at h1
    exact (hΩ 1).ne' h1
  have h1 : ‖realState Ω‖ ^ 2 = ∑ g, Ω g ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun g _ ↦ h0 g
  have h2 : ∑ e, ‖unitPart e (realState Ω)‖ ^ 2 = ∑ g, (oneCard g : ℝ) * Ω g ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, unitPart_apply]
    rw [sum_comm]
    refine sum_congr rfl fun g _ ↦ ?_
    have h3 : ∀ e, ‖(if g e = 1 then realState Ω g else 0 : ℂ)‖ ^ 2 =
        if g e = 1 then Ω g ^ 2 else 0 := fun e ↦ by
      split_ifs
      · exact h0 g
      · simp
    simp only [h3]
    rw [← sum_filter, sum_const, nsmul_eq_mul, oneCard]
  have h3 : (0 : ℝ) < ∑ g, Ω g ^ 2 := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have h4 := sq_L_pos (L := L)
  rw [fieldDensity_eq hne, h1, h2, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]

open scoped Classical in
/-- **The side with half of the weight**, from the density. -/
theorem half_of_density {Ω : LinkConf G L → ℝ} (hΩ : ∀ g, 0 < Ω g) :
    (fieldDensity (realState Ω) ≤ 1 / 4 → ∑ g, Ω g ^ 2 ≤
      2 * ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, Ω g ^ 2) ∧
    (3 / 4 ≤ fieldDensity (realState Ω) → ∑ g, Ω g ^ 2 ≤
      2 * ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, Ω g ^ 2) := by
  have h1 := fieldDensity_realState hΩ
  have h2 := sum_parts Ω
  set N := ∑ g, Ω g ^ 2 with hN
  set μ := ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, Ω g ^ 2 with hμ
  set ν := ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, Ω g ^ 2 with hν
  have hN0 : 0 < N := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have hV := sq_L_pos (L := L)
  have h3 : ∑ g, (oneCard g : ℝ) * Ω g ^ 2 ≤ L ^ 2 * μ + 2 * L ^ 2 * ν := by
    rw [← sum_filter_add_sum_filter_not univ (fun g ↦ g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}),
      hμ, hν, mul_sum, mul_sum]
    refine add_le_add (sum_le_sum fun g hg ↦ ?_) (sum_le_sum fun g _ ↦ ?_)
    · have h4 : oneCard g ≤ L ^ 2 := (mem_filter.1 hg).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (sq_nonneg _)
    · have h4 : oneCard g ≤ 2 * L ^ 2 := by
        refine (card_le_univ _).trans (le_of_eq ?_)
        simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
        ring
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (sq_nonneg _)
  have h4 : L ^ 2 * ν ≤ ∑ g, (oneCard g : ℝ) * Ω g ^ 2 := by
    rw [hν, mul_sum]
    refine (sum_le_sum fun g hg ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun g _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    have h4 : ¬ oneCard g ≤ L ^ 2 := (mem_filter.1 hg).2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (not_le.1 h4).le) (sq_nonneg _)
  constructor
  · intro h5
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2 * ((L : ℝ) ^ 2 * N))
    refine le_of_mul_le_mul_left ?_ hV
    rw [← h2] at h6 h1 ⊢
    linarith
  · intro h5
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2 * ((L : ℝ) ^ 2 * N))
    refine le_of_mul_le_mul_left ?_ hV
    rw [← h2] at h6 h1 ⊢
    linarith

end Matrix

end LGT.GroupElement

end
