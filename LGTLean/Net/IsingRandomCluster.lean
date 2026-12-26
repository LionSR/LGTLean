/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingSimonLieb
import LGTLean.Net.RandomCluster
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The order parameter of the Ising model above the critical coupling

The Ising model of `LGTLean/Net/IsingCorrelations.lean` on a finite graph, in random clusters
(`LGTLean/Net/RandomCluster.lean`), with `1 + a_e = (1 + t_e)/(1 - t_e)`, `t_e = tanh K_e`.

* The correlation `⟨σ_x σ_y⟩` is the probability that `σ_x σ_y = 1` for all configurations that are
  compatible with the open links (`LGT.Ising.mean_pair_eq_clusterMean`).
* Let the spins be `+1` on a set `B`, let `a_e = s c_e`, and let `θ(s)` be the probability that `x`
  is joined to `B`, which is the mean of `σ_x` (`LGT.Ising.joinedWith`). Suppose that for every set
  `S ∋ x` that does not meet `B` the correlations inside `S` from `x` to the links `e` that leave
  `S`, with the factors `t_e`, have at least the sum `p`. Then `s θ' ≥ p (1 - θ)`
  (`LGT.Ising.exists_hasDerivAt_joinedWith`), so `θ` is bounded below by a positive number that does
  not depend on the graph and the `c_e` (`LGT.Ising.le_joinedWith`, and `LGT.Ising.le_joined` for
  equal couplings).

*Proof.* The derivative of `θ` in the coupling of one link is a covariance. By stochastic domination
it is at least `1/(2 + a_e)`, `a_e/(2 + a_e) = t_e`, times the probability that the link is closed
and would join `x` to `B` if it were open. Let `𝒮` be the set of the vertices that are not joined to
`B` (`LGT.Ising.unforced`). Given `𝒮 = S`, the links that leave `S` are closed, and the model
inside `S` is free (`LGT.Ising.sum_unforced_trivOn`).

## Source

H. Duminil-Copin, V. Tassion, arXiv:1502.03050v3. The argument is the one of the source for
Bernoulli percolation (Lemma `lem:meanField`) with the independence replaced by stochastic
domination. For the Ising model the source uses random currents and has a better inequality for `θ²`
(Theorem `thm:Ising`, first item), which is not proved here.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### The random-cluster weights of the Ising model -/

section Expansion

variable (src dst : E → V)

/-- The configurations with equal spins at the two ends of a link. -/
def equalEnds (e : E) : Subgroup (V → ℤˣ) where
  carrier := {σ | σ (src e) = σ (dst e)}
  one_mem' := rfl
  mul_mem' {σ τ} h h' := by
    change σ (src e) * τ (src e) = σ (dst e) * τ (dst e)
    rw [show σ (src e) = σ (dst e) from h, show τ (src e) = τ (dst e) from h']
  inv_mem' {σ} h := by
    change (σ (src e))⁻¹ = (σ (dst e))⁻¹
    rw [show σ (src e) = σ (dst e) from h]

theorem mem_equalEnds {e : E} {σ : V → ℤˣ} :
    σ ∈ equalEnds src dst e ↔ σ (src e) = σ (dst e) := Iff.rfl

/-- The configurations with the spin `+1` on `B`. -/
def plus (B : Finset V) : Subgroup (V → ℤˣ) where
  carrier := {σ | ∀ b ∈ B, σ b = 1}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} h h' b hb := by
    change σ b * τ b = 1
    rw [h b hb, h' b hb, one_mul]
  inv_mem' {σ} h b hb := by
    change (σ b)⁻¹ = 1
    rw [h b hb, inv_one]

theorem mem_plus {B : Finset V} {σ : V → ℤˣ} : σ ∈ plus B ↔ ∀ b ∈ B, σ b = 1 := Iff.rfl

theorem plus_empty : plus (∅ : Finset V) = ⊤ := by
  ext σ
  simp [mem_plus]

variable {src dst}

open scoped Classical in
/-- The indicator function of a character that is trivial on a subgroup. -/
def trivOn (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) : ℝ := if ∀ σ ∈ H, χ σ = 1 then 1 else 0

theorem trivOn_nonneg (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) : 0 ≤ trivOn χ H := by
  unfold trivOn
  split_ifs <;> norm_num

theorem trivOn_le_one (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) : trivOn χ H ≤ 1 := by
  unfold trivOn
  split_ifs <;> norm_num

theorem trivOn_anti (χ : (V → ℤˣ) →* ℤˣ) {H H' : Subgroup (V → ℤˣ)} (h : H ≤ H') :
    trivOn χ H' ≤ trivOn χ H := by
  unfold trivOn
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 fun σ hσ ↦ h1 σ (h hσ)).elim
  · norm_num
  · exact le_rfl

open scoped Classical in
/-- The sum of a character over a subgroup. -/
theorem sum_character (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) :
    ∑ σ with σ ∈ H, ((χ σ : ℤ) : ℝ) = trivOn χ H * Nat.card H := by
  have hcard : (Nat.card H : ℝ) = #{σ | σ ∈ H} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold trivOn
  split_ifs with h
  · rw [one_mul, hcard, sum_congr rfl fun σ hσ ↦ by rw [h σ (mem_filter.1 hσ).2]]
    simp
  · push Not at h
    obtain ⟨τ, hτ, hχ⟩ := h
    have h1 : χ τ = -1 := (Int.units_eq_one_or _).resolve_left hχ
    have h2 : ∑ σ with σ ∈ H, ((χ σ : ℤ) : ℝ) = ∑ σ with σ ∈ H, ((χ (σ * τ) : ℤ) : ℝ) := by
      refine (sum_equiv (Equiv.mulRight τ) (fun σ ↦ ?_) fun σ _ ↦ rfl).symm
      simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight]
      exact (H.mul_mem_cancel_right hτ).symm
    simp only [map_mul, h1, Units.val_neg, mul_neg, mul_one,
      Int.cast_neg, sum_neg_distrib] at h2
    rw [zero_mul]
    linarith

variable (src dst) in
open scoped Classical in
/-- **The expansion in sets of open links.** -/
theorem sum_character_mul_prod (a : E → ℝ) (χ : (V → ℤˣ) →* ℤˣ) (D : Subgroup (V → ℤˣ)) :
    ∑ σ with σ ∈ D, ((χ σ : ℤ) : ℝ) * ∏ e, (1 + a e * if σ ∈ equalEnds src dst e then 1 else 0) =
      ∑ ω, trivOn χ (comp (equalEnds src dst) D ω) *
        RandomCluster.weight (equalEnds src dst) a D ω := by
  have h1 : ∀ σ : V → ℤˣ, ∏ e, (1 + a e * if σ ∈ equalEnds src dst e then (1 : ℝ) else 0) =
      ∑ ω : Finset E, (∏ e ∈ ω, a e) * if ∀ e ∈ ω, σ ∈ equalEnds src dst e then 1 else 0 :=
    fun σ ↦ by
      rw [prod_one_add, powerset_univ]
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [prod_mul_distrib]
      congr 1
      split_ifs with h
      · exact prod_eq_one fun e he ↦ ite_eq_left (h e he)
      · push Not at h
        obtain ⟨e, he, h⟩ := h
        exact prod_eq_zero he (ite_eq_right h)
  simp only [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ ↦ ?_
  have h2 := sum_character χ (comp (equalEnds src dst) D ω)
  have h3 : ∑ σ with σ ∈ D, ((χ σ : ℤ) : ℝ) * ((∏ e ∈ ω, a e) *
      if ∀ e ∈ ω, σ ∈ equalEnds src dst e then 1 else 0) =
        (∏ e ∈ ω, a e) * ∑ σ with σ ∈ comp (equalEnds src dst) D ω, ((χ σ : ℤ) : ℝ) := by
    simp only [mem_comp]
    rw [← filter_filter, sum_filter (p := fun σ ↦ ∀ e ∈ ω, σ ∈ equalEnds src dst e), mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> ring
  rw [h3, h2, RandomCluster.weight]
  ring

/-- The evaluation at a vertex. -/
def at' (x : V) : (V → ℤˣ) →* ℤˣ := Pi.evalMonoidHom _ x

/-- The mean of a character with the couplings `a_e = e^{2K_e} - 1` and the spins in `D`. -/
def clusterMean (src dst : E → V) (a : E → ℝ) (D : Subgroup (V → ℤˣ)) (χ : (V → ℤˣ) →* ℤˣ) : ℝ :=
  (∑ ω, trivOn χ (comp (equalEnds src dst) D ω) *
    RandomCluster.weight (equalEnds src dst) a D ω) /
      ∑ ω, RandomCluster.weight (equalEnds src dst) a D ω

/-- **The correlation of two spins is a probability of the random-cluster model**, for
`1 + a_e = (1 + t_e)/(1 - t_e)`. -/
theorem mean_pair_eq_clusterMean {t a : E → ℝ} (ht : ∀ e, t e < 1)
    (ha : ∀ e, a e * (1 - t e) = 2 * t e) (x y : V) :
    mean src dst t (fun σ ↦ spin {x} σ * spin {y} σ) =
      clusterMean src dst a ⊤ (at' x * at' y) := by
  classical
  have hw : ∀ σ : V → ℤˣ, Ising.weight src dst t σ = (∏ e, (1 - t e)) *
      ∏ e, (1 + a e * if σ ∈ equalEnds src dst e then 1 else 0) := fun σ ↦ by
    rw [Ising.weight_apply, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    have h1 := ha e
    have hb : bond src dst e σ = if σ ∈ equalEnds src dst e then 1 else -1 := by
      rw [bond_apply, mem_equalEnds]
      split_ifs with h
      · rw [h, unit_sq]
      · rcases Int.units_eq_one_or (σ (src e)) with h2 | h2 <;>
          rcases Int.units_eq_one_or (σ (dst e)) with h3 | h3 <;> simp [h2, h3] at h ⊢
    rw [hb]
    split_ifs
    · linarith
    · ring
  have hP : (∏ e, (1 - t e)) ≠ 0 := (prod_pos fun e _ ↦ sub_pos.2 (ht e)).ne'
  have h1 := sum_character_mul_prod src dst a (at' x * at' y) ⊤
  have h2 := sum_character_mul_prod src dst a 1 ⊤
  have h3 : ∀ H, trivOn (1 : (V → ℤˣ) →* ℤˣ) H = 1 := fun H ↦ ite_eq_left fun _ _ ↦ rfl
  simp only [h3, one_mul, MonoidHom.one_apply, Units.val_one, Int.cast_one, Subgroup.mem_top,
    filter_true] at h1 h2
  rw [mean_eq, clusterMean, ← h1, ← h2]
  simp only [hw]
  have h4 : ∀ σ : V → ℤˣ, spin {x} σ * spin {y} σ = ((((at' x * at' y) σ : ℤˣ) : ℤ) : ℝ) :=
    fun σ ↦ by
      simp only [spin, prod_singleton, MonoidHom.mul_apply, Units.val_mul, Int.cast_mul]
      rfl
  simp only [h4, mul_left_comm _ (∏ e, (1 - t e)), ← mul_sum]
  exact mul_div_mul_left _ _ hP

end Expansion

/-! ### The vertices that are not joined to the boundary -/

section Explore

variable (src dst : E → V)

open scoped Classical in
/-- The vertices with a spin that is not forced to be `+1` by the open links and the spins `+1` on
`B`: those not joined to `B`. -/
def unforced (B : Finset V) (ω : Finset E) : Finset V :=
  univ.filter fun v ↦ ∃ σ ∈ comp (equalEnds src dst) (plus B) ω, σ v ≠ 1

open scoped Classical in
/-- The links inside `S`. -/
def insideLinks (S : Finset V) : Finset E := univ.filter fun e ↦ Inside src dst S e

variable {src dst} {B S : Finset V} {ω : Finset E}

theorem mem_unforced {v : V} : v ∈ unforced src dst B ω ↔
    ∃ σ ∈ comp (equalEnds src dst) (plus B) ω, σ v ≠ 1 := by
  simp [unforced]

theorem mem_insideLinks {e : E} : e ∈ insideLinks src dst S ↔ src e ∈ S ∧ dst e ∈ S := by
  classical
  unfold insideLinks
  rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

/-- An open link does not leave the set of the unforced vertices. -/
theorem unforced_ends {e : E} (he : e ∈ ω) :
    src e ∈ unforced src dst B ω ↔ dst e ∈ unforced src dst B ω := by
  rw [mem_unforced, mem_unforced]
  refine exists_congr fun σ ↦ and_congr_right fun hσ ↦ ?_
  rw [show σ (src e) = σ (dst e) from (mem_comp.1 hσ).2 e he]

theorem eq_one_of_notMem {v : V} (hv : v ∉ unforced src dst B ω) {σ : V → ℤˣ}
    (hσ : σ ∈ comp (equalEnds src dst) (plus B) ω) : σ v = 1 := by
  by_contra h
  exact hv (mem_unforced.2 ⟨σ, hσ, h⟩)

/-- The links inside `S` do not matter for the event that `S` is the set of unforced vertices. -/
theorem unforced_eq_iff (hSB : Disjoint S B) :
    unforced src dst B ω = S ↔ unforced src dst B (ω \ insideLinks src dst S) = S := by
  constructor
  · intro h
    refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · by_contra hvS
      obtain ⟨σ, hσ, hσv⟩ := mem_unforced.1 hv
      obtain ⟨h1, h2⟩ := mem_comp.1 hσ
      -- the configuration that is `σ` off `S`
      have h3 : (fun w ↦ if w ∈ S then 1 else σ w) ∈
          comp (equalEnds src dst) (plus B) ω := by
        refine mem_comp.2 ⟨fun b hb ↦ ?_, fun e he ↦ ?_⟩
        · dsimp only
          split_ifs
          exacts [rfl, h1 b hb]
        · change (if src e ∈ S then 1 else σ (src e)) = if dst e ∈ S then 1 else σ (dst e)
          have h4 := unforced_ends (src := src) (dst := dst) (B := B) he
          rw [h] at h4
          by_cases h5 : dst e ∈ S
          · rw [ite_eq_left (h4.2 h5), ite_eq_left h5]
          · rw [ite_eq_right (mt h4.1 h5), ite_eq_right h5]
            exact h2 e (mem_sdiff.2 ⟨he, fun h6 ↦ h5 (mem_insideLinks.1 h6).2⟩)
      have h6 := eq_one_of_notMem (h ▸ hvS) h3
      rw [ite_eq_right hvS] at h6
      exact hσv h6
    · rw [← h] at hv
      obtain ⟨σ, hσ, hσv⟩ := mem_unforced.1 hv
      exact mem_unforced.2 ⟨σ, comp_mono le_rfl sdiff_subset hσ, hσv⟩
  · intro h
    refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · obtain ⟨σ, hσ, hσv⟩ := mem_unforced.1 hv
      rw [← h]
      exact mem_unforced.2 ⟨σ, comp_mono le_rfl sdiff_subset hσ, hσv⟩
    · refine mem_unforced.2 ⟨fun w ↦ if w ∈ S then -1 else 1, mem_comp.2 ⟨fun b hb ↦ ?_,
        fun e he ↦ ?_⟩, ?_⟩
      · exact ite_eq_right fun h1 ↦ disjoint_left.1 hSB h1 hb
      · change (if src e ∈ S then (-1 : ℤˣ) else 1) = if dst e ∈ S then -1 else 1
        have h4 : src e ∈ S ↔ dst e ∈ S := by
          by_cases h5 : e ∈ insideLinks src dst S
          · have h6 := mem_insideLinks.1 h5
            exact ⟨fun _ ↦ h6.2, fun _ ↦ h6.1⟩
          · have h6 := unforced_ends (src := src) (dst := dst) (B := B) (mem_sdiff.2 ⟨he, h5⟩)
            rwa [h] at h6
        simp only [h4]
      · simp [hv]

/-- The compatible configurations are products of a part inside `S` and a free part outside. -/
theorem card_comp_inside (hSB : Disjoint S B) (h : unforced src dst B ω = S) :
    Nat.card (comp (equalEnds src dst) ⊤ (ω ∩ insideLinks src dst S)) =
      Nat.card (comp (equalEnds src dst) (plus B) ω) * Nat.card (plus S) := by
  rw [← Nat.card_prod]
  have hends : ∀ e ∈ ω, src e ∈ S ↔ dst e ∈ S := fun e he ↦ by
    have h4 := unforced_ends (src := src) (dst := dst) (B := B) he
    rwa [h] at h4
  refine Nat.card_congr
    { toFun := fun σ ↦ (⟨fun v ↦ if v ∈ S then σ.val v else 1, mem_comp.2 ⟨fun b hb ↦ ?_,
          fun e he ↦ ?_⟩⟩, ⟨fun v ↦ if v ∈ S then 1 else σ.val v, fun v hv ↦ ?_⟩)
      invFun := fun p ↦ ⟨p.1.val * p.2.val, mem_comp.2 ⟨Subgroup.mem_top _, fun e he ↦ ?_⟩⟩
      left_inv := fun σ ↦ Subtype.ext (funext fun v ↦ ?_)
      right_inv := fun p ↦ Prod.ext (Subtype.ext (funext fun v ↦ ?_))
        (Subtype.ext (funext fun v ↦ ?_)) }
  · exact ite_eq_right fun h1 ↦ disjoint_left.1 hSB h1 hb
  · change (if src e ∈ S then σ.val (src e) else 1) = if dst e ∈ S then σ.val (dst e) else 1
    by_cases h5 : dst e ∈ S
    · rw [ite_eq_left ((hends e he).2 h5), ite_eq_left h5]
      exact (mem_comp.1 σ.property).2 e
        (mem_inter.2 ⟨he, mem_insideLinks.2 ⟨(hends e he).2 h5, h5⟩⟩)
    · rw [ite_eq_right (mt (hends e he).1 h5), ite_eq_right h5]
  · exact ite_eq_left hv
  · obtain ⟨h1, h2⟩ := mem_inter.1 he
    obtain ⟨h3, h4⟩ := mem_insideLinks.1 h2
    change p.1.val (src e) * p.2.val (src e) = p.1.val (dst e) * p.2.val (dst e)
    rw [show p.1.val (src e) = p.1.val (dst e) from (mem_comp.1 p.1.property).2 e h1,
      p.2.property _ h3, p.2.property _ h4]
  · change (if v ∈ S then σ.val v else 1) * (if v ∈ S then 1 else σ.val v) = σ.val v
    split_ifs <;> simp
  · change (if v ∈ S then p.1.val v * p.2.val v else 1) = p.1.val v
    split_ifs with h1
    · rw [p.2.property v h1, mul_one]
    · exact (eq_one_of_notMem (h ▸ h1) p.1.property).symm
  · change (if v ∈ S then 1 else p.1.val v * p.2.val v) = p.2.val v
    split_ifs with h1
    · exact (p.2.property v h1).symm
    · rw [eq_one_of_notMem (h ▸ h1) p.1.property, one_mul]

open scoped Classical in
/-- **Inside the set of the unforced vertices the model is free.** -/
theorem sum_unforced_eq (a : E → ℝ) (hSB : Disjoint S B) (g : Finset E → ℝ) :
    (∑ ω with unforced src dst B ω = S, g (ω ∩ insideLinks src dst S) *
      RandomCluster.weight (equalEnds src dst) a (plus B) ω) * Nat.card (plus S) =
    (∑ ω, g ω * RandomCluster.weight (equalEnds src dst) (inner src dst S a) ⊤ ω) *
      ∑ ω ∈ (insideLinks src dst S)ᶜ.powerset with unforced src dst B ω = S, ∏ e ∈ ω, a e := by
  set I := insideLinks src dst S with hI
  -- only the sets of links inside `S`
  have h1 : ∑ ω, g ω * RandomCluster.weight (equalEnds src dst) (inner src dst S a) ⊤ ω =
      ∑ ω ∈ I.powerset, g ω * RandomCluster.weight (equalEnds src dst) a ⊤ ω := by
    refine (sum_subset (subset_univ I.powerset) fun ω _ hω ↦ ?_).symm.trans
      (sum_congr rfl fun ω hω ↦ ?_)
    · rw [mem_powerset, not_subset] at hω
      obtain ⟨e, he, heI⟩ := hω
      have h2 : inner src dst S a e = 0 := ite_eq_right fun h ↦ heI (mem_insideLinks.2 h)
      rw [RandomCluster.weight, prod_eq_zero he h2, zero_mul, mul_zero]
    · rw [RandomCluster.weight, RandomCluster.weight]
      congr 2
      exact prod_congr rfl fun e he ↦ ite_eq_left (mem_insideLinks.1 (mem_powerset.1 hω he))
  rw [h1, sum_mul_sum, ← sum_product', sum_mul]
  refine sum_nbij' (fun ω ↦ (ω ∩ I, ω \ I)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro ω hω
    refine mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_filter.2 ⟨mem_powerset.2 ?_,
      (unforced_eq_iff hSB).1 (mem_filter.1 hω).2⟩⟩
    exact fun e he ↦ mem_compl.2 (mem_sdiff.1 he).2
  · rintro ⟨ω₁, ω₂⟩ hp
    obtain ⟨h2, h3⟩ := mem_product.1 hp
    obtain ⟨h3, h4⟩ := mem_filter.1 h3
    refine mem_filter.2 ⟨mem_univ _, (unforced_eq_iff hSB).2 ?_⟩
    have h5 : (ω₁ ∪ ω₂) \ I = ω₂ := by
      ext e
      have h6 : e ∈ ω₁ → e ∈ I := fun h ↦ mem_powerset.1 h2 h
      have h7 : e ∈ ω₂ → e ∈ Iᶜ := fun h ↦ mem_powerset.1 h3 h
      simp only [mem_compl] at h7
      simp only [mem_sdiff, mem_union]
      tauto
    rw [← hI, h5]
    exact h4
  · intro ω _
    exact by ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rintro ⟨ω₁, ω₂⟩ hp
    obtain ⟨h2, h3⟩ := mem_product.1 hp
    obtain ⟨h3, h4⟩ := mem_filter.1 h3
    refine Prod.ext ?_ ?_ <;>
    · ext e
      have h6 : e ∈ ω₁ → e ∈ I := fun h ↦ mem_powerset.1 h2 h
      have h7 : e ∈ ω₂ → e ∈ Iᶜ := fun h ↦ mem_powerset.1 h3 h
      simp only [mem_compl] at h7
      simp only [mem_sdiff, mem_union, mem_inter]
      tauto
  · intro ω hω
    have h2 := card_comp_inside hSB (mem_filter.1 hω).2
    have h3 : (Nat.card (comp (equalEnds src dst) ⊤ (ω ∩ I)) : ℝ) =
        Nat.card (comp (equalEnds src dst) (plus B) ω) * Nat.card (plus S) := by exact_mod_cast h2
    dsimp only
    rw [RandomCluster.weight, RandomCluster.weight, h3, ← prod_inter_mul_prod_sdiff ω I a]
    ring

open scoped Classical in
/-- The mean of a function of the links inside `S`, given that `S` is the set of the unforced
vertices. -/
theorem sum_unforced_trivOn {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (hSB : Disjoint S B)
    (χ : (V → ℤˣ) →* ℤˣ) :
    ∑ ω with unforced src dst B ω = S,
      trivOn χ (comp (equalEnds src dst) ⊤ (ω ∩ insideLinks src dst S)) *
        RandomCluster.weight (equalEnds src dst) a (plus B) ω =
      clusterMean src dst (inner src dst S a) ⊤ χ *
        ∑ ω with unforced src dst B ω = S,
          RandomCluster.weight (equalEnds src dst) a (plus B) ω := by
  have ha' : ∀ e, 0 ≤ inner src dst S a e := fun e ↦ by
    unfold inner
    split_ifs
    exacts [ha e, le_rfl]
  have hZ := RandomCluster.sum_weight_pos (K := equalEnds src dst) ha' ⊤
  have hc : (Nat.card (plus S) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 := sum_unforced_eq (src := src) (dst := dst) a hSB fun ω ↦
    trivOn χ (comp (equalEnds src dst) ⊤ ω)
  have h2 := sum_unforced_eq (src := src) (dst := dst) a hSB fun _ ↦ 1
  simp only [one_mul] at h2
  refine mul_right_cancel₀ hc ?_
  rw [h1, clusterMean, mul_assoc, h2, ← mul_assoc, div_mul_cancel₀ _ hZ.ne']

end Explore

/-! ### Pivotal links -/

section Pivotal

variable {src dst : E → V} {B : Finset V} {a : E → ℝ}

theorem disjoint_unforced (ω : Finset E) : Disjoint (unforced src dst B ω) B :=
  disjoint_left.2 fun v hv hB ↦ by
    obtain ⟨σ, hσ, h⟩ := mem_unforced.1 hv
    exact h ((mem_comp.1 hσ).1 v hB)

theorem trivOn_at' (x : V) (ω : Finset E) [Decidable (x ∈ unforced src dst B ω)] :
    trivOn (at' x) (comp (equalEnds src dst) (plus B) ω) =
      if x ∈ unforced src dst B ω then 0 else 1 := by
  unfold trivOn
  by_cases h : x ∈ unforced src dst B ω
  · obtain ⟨σ, hσ, h1⟩ := mem_unforced.1 h
    rw [ite_eq_left h, ite_eq_right fun h2 ↦ h1 (h2 σ hσ)]
  · rw [ite_eq_right h]
    exact ite_eq_left fun σ hσ ↦ eq_one_of_notMem h hσ

open scoped Classical in
/-- **The links that would join `x` to the boundary.** Let `τ_e ≥ 0`. If for every set `S` with
`x ∈ S` that does not meet `B` the correlations inside `S` from `x` to the links `e` that leave `S`,
with the factors `τ_e`, have at least the sum `p`, the expected sum of `τ_e` over the closed links
that would join `x` to `B` is at least `p` times the probability that `x` is not joined to `B`. -/
theorem sum_pivotal_ge (ha : ∀ e, 0 ≤ a e) (x : V)
    {τ : E → ℝ} (hτ : ∀ e, 0 ≤ τ e) {p : ℝ}
    (hψ : ∀ S : Finset V, x ∈ S → Disjoint S B → p ≤ ∑ e ∈ leaving src dst S,
      τ e * clusterMean src dst (inner src dst S a) ⊤ (at' x * at' (inEnd src dst S e))) :
    p * ∑ ω, (1 - trivOn (at' x) (comp (equalEnds src dst) (plus B) ω)) *
        RandomCluster.weight (equalEnds src dst) a (plus B) ω ≤
      ∑ e, τ e * ∑ ω, (trivOn (at' x) (comp (equalEnds src dst) (plus B) (insert e ω)) -
        trivOn (at' x) (comp (equalEnds src dst) (plus B) ω)) *
          RandomCluster.weight (equalEnds src dst) (Function.update a e 0) (plus B) ω := by
  set 𝒮 := unforced src dst B with h𝒮
  set w := RandomCluster.weight (equalEnds src dst) a (plus B) with hw
  set q : Finset V → E → Finset E → ℝ := fun S e ω ↦
    trivOn (at' x * at' (inEnd src dst S e))
      (comp (equalEnds src dst) ⊤ (ω ∩ insideLinks src dst S)) * w ω with hq
  -- the bound for one link
  have hpt : ∀ e ω, (if x ∈ 𝒮 ω ∧ e ∈ leaving src dst (𝒮 ω) then q (𝒮 ω) e ω else 0) ≤
      (trivOn (at' x) (comp (equalEnds src dst) (plus B) (insert e ω)) -
        trivOn (at' x) (comp (equalEnds src dst) (plus B) ω)) *
          RandomCluster.weight (equalEnds src dst) (Function.update a e 0) (plus B) ω := by
    intro e ω
    have ha' : ∀ i, 0 ≤ Function.update a e 0 i := fun i ↦ by
      by_cases h : i = e
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]; exact ha i
    have hw0 := RandomCluster.weight_nonneg (K := equalEnds src dst) ha' (plus B) ω
    have hmono : 0 ≤ trivOn (at' x) (comp (equalEnds src dst) (plus B) (insert e ω)) -
        trivOn (at' x) (comp (equalEnds src dst) (plus B) ω) :=
      sub_nonneg.2 (trivOn_anti _ (comp_mono le_rfl (subset_insert e ω)))
    split_ifs with h
    · obtain ⟨hx, he⟩ := h
      have he' := (mem_filter.1 he).2
      have heω : e ∉ ω := fun h1 ↦ he' (unforced_ends h1)
      have h1 : RandomCluster.weight (equalEnds src dst) (Function.update a e 0) (plus B) ω =
          w ω := by
        rw [hw, RandomCluster.weight, RandomCluster.weight]
        congr 1
        exact prod_congr rfl fun i hi ↦
          Function.update_of_ne (fun h' ↦ heω (by rw [← h']; exact hi)) _ _
      rw [h1, hq]
      dsimp only
      have hw1 : 0 ≤ w ω := RandomCluster.weight_nonneg ha _ _
      refine mul_le_mul_of_nonneg_right ?_ hw1
      rw [trivOn_at' x ω, ite_eq_left hx, sub_zero]
      unfold trivOn
      split_ifs with h2 h3
      · exact le_rfl
      · refine (h3 fun σ hσ ↦ ?_).elim
        have hσω := comp_mono (K := equalEnds src dst) (le_refl (plus B)) (subset_insert e ω) hσ
        have hσe : σ (src e) = σ (dst e) := (mem_comp.1 hσ).2 e (mem_insert_self e ω)
        have h4 := h2 σ (mem_comp.2 ⟨Subgroup.mem_top _, fun i hi ↦
          (mem_comp.1 hσω).2 i (mem_inter.1 hi).1⟩)
        have h5 : σ (inEnd src dst (𝒮 ω) e) = 1 := by
          unfold inEnd
          split_ifs with h6
          · rw [hσe]
            exact eq_one_of_notMem (fun h7 ↦ he' ⟨fun _ ↦ h7, fun _ ↦ h6⟩) hσω
          · rw [← hσe]
            exact eq_one_of_notMem h6 hσω
        change σ x * σ (inEnd src dst (𝒮 ω) e) = 1 at h4
        rwa [h5, mul_one] at h4
      · norm_num
      · exact le_rfl
    · exact mul_nonneg hmono hw0
  refine le_trans ?_ (sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ ↦ hpt e ω) (hτ e))
  simp only [mul_sum]
  rw [sum_comm]
  -- the sum over the sets of unforced vertices
  have h1 : ∀ ω, ∑ e, τ e * (if x ∈ 𝒮 ω ∧ e ∈ leaving src dst (𝒮 ω) then q (𝒮 ω) e ω else 0) =
      if x ∈ 𝒮 ω then ∑ e ∈ leaving src dst (𝒮 ω), τ e * q (𝒮 ω) e ω else 0 := fun ω ↦ by
    split_ifs with h
    · simp only [h, true_and, mul_ite, mul_zero]
      rw [sum_ite_mem, univ_inter]
    · simp [h]
  have h2 : ∀ ω, p * ((1 - trivOn (at' x) (comp (equalEnds src dst) (plus B) ω)) * w ω) =
      if x ∈ 𝒮 ω then p * w ω else 0 := fun ω ↦ by
    rw [trivOn_at' x ω]
    split_ifs <;> ring
  simp only [h1, h2]
  rw [← sum_fiberwise univ 𝒮 fun ω ↦ if x ∈ 𝒮 ω then p * w ω else 0, ← sum_fiberwise univ 𝒮 fun ω ↦
    if x ∈ 𝒮 ω then ∑ e ∈ leaving src dst (𝒮 ω), τ e * q (𝒮 ω) e ω else 0]
  refine sum_le_sum fun S _ ↦ ?_
  by_cases hx : x ∈ S
  swap
  · rw [sum_eq_zero, sum_eq_zero] <;>
    · intro ω hω
      rw [(mem_filter.1 hω).2]
      exact ite_eq_right hx
  by_cases hSB : Disjoint S B
  swap
  · have h3 : (univ.filter fun ω ↦ 𝒮 ω = S) = ∅ := filter_eq_empty_iff.2 fun ω _ h ↦
      hSB (h ▸ disjoint_unforced ω)
    rw [h3, sum_empty, sum_empty]
  have h3 : ∑ ω with 𝒮 ω = S, (if x ∈ 𝒮 ω then p * w ω else 0) = p * ∑ ω with 𝒮 ω = S, w ω := by
    rw [mul_sum]
    exact sum_congr rfl fun ω hω ↦ by rw [(mem_filter.1 hω).2, ite_eq_left hx]
  have h4 : ∑ ω with 𝒮 ω = S,
      (if x ∈ 𝒮 ω then ∑ e ∈ leaving src dst (𝒮 ω), τ e * q (𝒮 ω) e ω else 0) =
      (∑ e ∈ leaving src dst S, τ e * clusterMean src dst (inner src dst S a) ⊤
        (at' x * at' (inEnd src dst S e))) * ∑ ω with 𝒮 ω = S, w ω := by
    rw [sum_mul, sum_congr rfl fun ω hω ↦ by rw [(mem_filter.1 hω).2, ite_eq_left hx], sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← mul_sum, mul_assoc]
    exact congrArg (τ e * ·) (sum_unforced_trivOn ha hSB _)
  rw [h3, h4]
  exact mul_le_mul_of_nonneg_right (hψ S hx hSB)
    (sum_nonneg fun ω _ ↦ RandomCluster.weight_nonneg ha _ _)

end Pivotal

/-! ### The differential inequality -/

section Derivative

variable (src dst : E → V) (B : Finset V)

/-- The product of the two spins of a link. -/
def bondHom (e : E) : (V → ℤˣ) →* ℤˣ := at' (src e) * at' (dst e)

variable {src dst}

theorem card_comp_le (D : Subgroup (V → ℤˣ)) (e : E) (ω : Finset E) :
    Nat.card (comp (equalEnds src dst) D ω) ≤
      2 * Nat.card (comp (equalEnds src dst) (D ⊓ equalEnds src dst e) ω) := by
  set H := comp (equalEnds src dst) D ω with hH
  have h1 : comp (equalEnds src dst) (D ⊓ equalEnds src dst e) ω = equalEnds src dst e ⊓ H := by
    ext σ
    simp only [hH, mem_comp, Subgroup.mem_inf]
    tauto
  have h2 : equalEnds src dst e = (bondHom src dst e).ker := by
    ext σ
    rw [mem_equalEnds, MonoidHom.mem_ker]
    change _ ↔ σ (src e) * σ (dst e) = 1
    rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]
  have h3 : (equalEnds src dst e).relIndex H ≤ 2 := by
    refine (Subgroup.relIndex_le_of_le_right (le_top : H ≤ ⊤)
      Subgroup.FiniteIndex.index_ne_zero).trans ?_
    rw [Subgroup.relIndex_top_right, h2, Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective (Subtype.val : (bondHom src dst e).range → ℤˣ)
      Subtype.val_injective).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide
  rw [h1, ← Subgroup.relIndex_mul_card (equalEnds src dst e) H]
  exact Nat.mul_le_mul_right _ h3

/-- The sum of a function with the weights, with the couplings `s c_e`. -/
def clusterSum (src dst : E → V) (c : E → ℝ) (D : Subgroup (V → ℤˣ)) (f : Finset E → ℝ) (s : ℝ) :
    ℝ :=
  ∑ ω, f ω * RandomCluster.weight (equalEnds src dst) (fun e ↦ s * c e) D ω

variable {c : E → ℝ}

/-- The derivative of the sum in the common factor of the couplings, as a sum over the links. -/
theorem hasDerivAt_clusterSum (D : Subgroup (V → ℤˣ)) (f : Finset E → ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (clusterSum src dst c D f) ((∑ e, s * c e * ∑ ω, f (insert e ω) *
      RandomCluster.weight (equalEnds src dst) (Function.update (fun e ↦ s * c e) e 0)
        (D ⊓ equalEnds src dst e) ω) / s) s := by
  classical
  set a : E → ℝ := fun e ↦ s * c e with ha
  have h1 : HasDerivAt (clusterSum src dst c D f) (∑ ω, f ω * (((#ω : ℕ) * s ^ (#ω - 1)) *
      ((∏ e ∈ ω, c e) * Nat.card (comp (equalEnds src dst) D ω)))) s := by
    have h2 : clusterSum src dst c D f = fun s ↦ ∑ ω, f ω * (s ^ #ω *
        ((∏ e ∈ ω, c e) * Nat.card (comp (equalEnds src dst) D ω))) := funext fun s ↦ by
      simp only [clusterSum, RandomCluster.weight, prod_mul_distrib, prod_const, mul_assoc]
    rw [h2]
    exact HasDerivAt.fun_sum fun ω _ ↦ ((hasDerivAt_pow _ s).mul_const _).const_mul _
  convert h1 using 1
  rw [div_eq_iff hs.ne', mul_comm _ s]
  -- the sum over the sets that contain a link
  have h2 : ∀ e, s * c e * ∑ ω, f (insert e ω) *
      RandomCluster.weight (equalEnds src dst) (Function.update a e 0)
        (D ⊓ equalEnds src dst e) ω =
      ∑ ω, if e ∈ ω then f ω * RandomCluster.weight (equalEnds src dst) a D ω else 0 :=
    fun e ↦ by
      have h3 := RandomCluster.sum_mul_weight_eq (K := equalEnds src dst) (a := a) e D f
      have h4 : ∑ ω, f ω * RandomCluster.weight (equalEnds src dst) a D ω -
          ∑ ω, f ω * RandomCluster.weight (equalEnds src dst) (Function.update a e 0) D ω =
          ∑ ω, if e ∈ ω then f ω * RandomCluster.weight (equalEnds src dst) a D ω
            else 0 := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun ω _ ↦ ?_
        split_ifs with h
        · have h5 : ∏ i ∈ ω, Function.update a e 0 i = 0 :=
            prod_eq_zero h (Function.update_self ..)
          simp only [RandomCluster.weight, h5, zero_mul, mul_zero, sub_zero]
        · have h5 : ∏ i ∈ ω, Function.update a e 0 i = ∏ i ∈ ω, a i :=
            prod_congr rfl fun i hi ↦
              Function.update_of_ne (fun h' ↦ h (by rw [← h']; exact hi)) _ _
          simp only [RandomCluster.weight, h5, sub_self]
      change a e * _ = _
      linarith
  rw [sum_congr rfl fun e _ ↦ h2 e, sum_comm, mul_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, RandomCluster.weight]
  simp only [ha, prod_mul_distrib, prod_const]
  rcases Nat.eq_zero_or_pos #ω with h | h
  · simp [h]
  · have h3 : s ^ #ω = s * s ^ (#ω - 1) := by rw [← pow_succ', Nat.sub_add_cancel h]
    rw [h3]
    ring

variable {B}

/-- The probability that `x` is joined to `B`, which is the mean of the spin at `x` with the spins
`+1` on `B`, with the couplings `s c_e`. -/
def joinedWith (src dst : E → V) (c : E → ℝ) (B : Finset V) (x : V) (s : ℝ) : ℝ :=
  clusterMean src dst (fun e ↦ s * c e) (plus B) (at' x)

theorem joinedWith_mem_Icc (hc : ∀ e, 0 ≤ c e) (x : V) {s : ℝ} (hs : 0 ≤ s) :
    joinedWith src dst c B x s ∈ Set.Icc 0 1 := by
  have ha : ∀ e, 0 ≤ s * c e := fun e ↦ mul_nonneg hs (hc e)
  have hw := RandomCluster.weight_nonneg (K := equalEnds src dst) ha (plus B)
  have hZ := RandomCluster.sum_weight_pos (K := equalEnds src dst) ha (plus B)
  refine ⟨div_nonneg (sum_nonneg fun ω _ ↦ mul_nonneg (trivOn_nonneg _ _) (hw ω)) hZ.le, ?_⟩
  exact (div_le_one hZ).2 (sum_le_sum fun ω _ ↦
    mul_le_of_le_one_left (hw ω) (trivOn_le_one _ _))

/-- **The differential inequality** of Duminil-Copin and Tassion for the random-cluster model with
the couplings `a_e = s c_e`: `s θ' ≥ p (1 - θ)`, `θ` the probability that `x` is joined to `B`, if
for every set `S ∌ B`, `S ∋ x`, the correlations inside `S` from `x` to the links that leave `S`,
with the factors `t_e = a_e/(2 + a_e)` of these links, have at least the sum `p`. -/
theorem exists_hasDerivAt_joinedWith (hc : ∀ e, 0 ≤ c e) (x : V) {s : ℝ} (hs : 0 < s) {p : ℝ}
    (hψ : ∀ S : Finset V, x ∈ S → Disjoint S B → p ≤ ∑ e ∈ leaving src dst S,
      s * c e / (2 + s * c e) * clusterMean src dst (inner src dst S fun e ↦ s * c e) ⊤
        (at' x * at' (inEnd src dst S e))) :
    ∃ θ' : ℝ, HasDerivAt (joinedWith src dst c B x) θ' s ∧
      p * (1 - joinedWith src dst c B x s) / s ≤ θ' := by
  classical
  set K := equalEnds src dst with hK
  set D : Subgroup (V → ℤˣ) := plus B with hD
  set f : Finset E → ℝ := fun ω ↦ trivOn (at' x) (comp K D ω) with hf
  have hfm : Monotone f := fun ω ω' h ↦ trivOn_anti _ (comp_mono le_rfl h)
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω ↦ trivOn_nonneg _ _
  set a : E → ℝ := fun e ↦ s * c e with ha
  have ha0 : ∀ e, 0 ≤ a e := fun e ↦ mul_nonneg hs.le (hc e)
  have hu0 : ∀ e i, 0 ≤ Function.update a e 0 i := fun e i ↦ by
    by_cases h : i = e
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]; exact ha0 i
  set Z := clusterSum src dst c D (fun _ ↦ 1) s with hZ
  set N := clusterSum src dst c D f s with hN
  have hZ1 : Z = ∑ ω, RandomCluster.weight K a D ω := by
    rw [hZ, clusterSum]
    exact sum_congr rfl fun ω _ ↦ one_mul _
  have hZ0 : 0 < Z := by
    rw [hZ1]
    exact RandomCluster.sum_weight_pos ha0 D
  set N1 : E → ℝ := fun e ↦ ∑ ω, f (insert e ω) *
    RandomCluster.weight K (Function.update a e 0) (D ⊓ K e) ω with hN1
  set Z1 : E → ℝ := fun e ↦ ∑ ω, (1 : ℝ) *
    RandomCluster.weight K (Function.update a e 0) (D ⊓ K e) ω with hZ1'
  set N0 : E → ℝ := fun e ↦ ∑ ω, f ω * RandomCluster.weight K (Function.update a e 0) D ω with hN0
  set Z0 : E → ℝ := fun e ↦ ∑ ω, (1 : ℝ) *
    RandomCluster.weight K (Function.update a e 0) D ω with hZ0'
  have dN : HasDerivAt (clusterSum src dst c D f) ((∑ e, a e * N1 e) / s) s :=
    hasDerivAt_clusterSum D f hs
  have dZ : HasDerivAt (clusterSum src dst c D fun _ ↦ 1) ((∑ e, a e * Z1 e) / s) s :=
    hasDerivAt_clusterSum D _ hs
  have hj : joinedWith src dst c B x = fun s ↦
      clusterSum src dst c D f s / clusterSum src dst c D (fun _ ↦ 1) s := funext fun s ↦ by
    simp only [joinedWith, clusterMean, clusterSum, one_mul]
    rfl
  have hj' : joinedWith src dst c B x s = N / Z := by rw [hj]
  have hdiv : HasDerivAt (joinedWith src dst c B x)
      (((∑ e, a e * N1 e) / s * Z - N * ((∑ e, a e * Z1 e) / s)) / Z ^ 2) s := by
    rw [hj]
    exact dN.div dZ hZ0.ne'
  refine ⟨_, hdiv, ?_⟩
  rw [hj', le_div_iff₀ (by positivity)]
  -- one link
  have sN : ∀ e, N = N0 e + a e * N1 e := fun e ↦
    RandomCluster.sum_mul_weight_eq (K := K) (a := a) e D f
  have sZ : ∀ e, Z = Z0 e + a e * Z1 e := fun e ↦
    RandomCluster.sum_mul_weight_eq (K := K) (a := a) e D fun _ ↦ 1
  set q : E → ℝ := fun e ↦ ∑ ω, (f (insert e ω) - f ω) *
    RandomCluster.weight K (Function.update a e 0) D ω with hq
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ sum_nonneg fun ω _ ↦ mul_nonneg
    (sub_nonneg.2 (hfm (subset_insert e ω))) (RandomCluster.weight_nonneg (hu0 e) D ω)
  have hone : ∀ e, Z / (2 + a e) * q e ≤ N1 e * Z - N * Z1 e := fun e ↦ by
    have h0 : 0 < 2 + a e := by linarith [ha0 e]
    have h1 := RandomCluster.sum_mul_weight_mul_le (K := K) (a := Function.update a e 0) (hu0 e)
      (inf_le_left : D ⊓ K e ≤ D) (f := fun ω ↦ f (insert e ω)) (fun ω ↦ hf0 _)
      fun ω ω' h ↦ hfm (insert_subset_insert e h)
    have h2 : Z0 e ≤ 2 * Z1 e := by
      rw [hZ0', hZ1']
      dsimp only
      rw [mul_sum]
      refine sum_le_sum fun ω _ ↦ ?_
      have h3 : (Nat.card (comp K D ω) : ℝ) ≤ 2 * Nat.card (comp K (D ⊓ K e) ω) := by
        exact_mod_cast card_comp_le D e ω
      have h4 : 0 ≤ ∏ i ∈ ω, Function.update a e 0 i := prod_nonneg fun i _ ↦ hu0 e i
      rw [RandomCluster.weight, RandomCluster.weight]
      nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have h5 : Z / (2 + a e) ≤ Z1 e := by
      rw [div_le_iff₀ h0, sZ e]
      linarith
    have h6 : q e = (∑ ω, f (insert e ω) *
        RandomCluster.weight K (Function.update a e 0) D ω) - N0 e := by
      rw [hq, hN0]
      dsimp only
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun ω _ ↦ by ring
    have h7 : Z1 e * q e ≤ N1 e * Z0 e - N0 e * Z1 e := by
      have h8 : Z1 e = ∑ ω, RandomCluster.weight K (Function.update a e 0) (D ⊓ K e) ω :=
        sum_congr rfl fun ω _ ↦ one_mul _
      have h9 : Z0 e = ∑ ω, RandomCluster.weight K (Function.update a e 0) D ω :=
        sum_congr rfl fun ω _ ↦ one_mul _
      rw [← h8, ← h9] at h1
      rw [h6]
      linarith
    refine (mul_le_mul_of_nonneg_right h5 (hq0 e)).trans (h7.trans_eq ?_)
    rw [sN e, sZ e]
    ring
  have hsum : Z * ∑ e, a e / (2 + a e) * q e ≤
      (∑ e, a e * N1 e) * Z - N * ∑ e, a e * Z1 e := by
    rw [mul_sum, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hone e) (ha0 e)
    calc _ = a e * (Z / (2 + a e) * q e) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have hpiv : p * (Z - N) ≤ ∑ e, a e / (2 + a e) * q e := by
    refine le_trans (le_of_eq ?_) (sum_pivotal_ge (src := src) (dst := dst) ha0 x
      (τ := fun e ↦ a e / (2 + a e)) (fun e ↦ div_nonneg (ha0 e) (by linarith [ha0 e])) hψ)
    rw [hZ1, hN, clusterSum, ← sum_sub_distrib]
    exact congrArg (p * ·) (sum_congr rfl fun ω _ ↦ by ring)
  have h1 := (mul_le_mul_of_nonneg_left hpiv hZ0.le).trans hsum
  have h2 : p * (1 - N / Z) / s * Z ^ 2 = Z * (p * (Z - N)) / s := by
    field_simp
  have h3 : (∑ e, a e * N1 e) / s * Z - N * ((∑ e, a e * Z1 e) / s) =
      ((∑ e, a e * N1 e) * Z - N * ∑ e, a e * Z1 e) / s := by ring
  rw [h2, h3]
  exact div_le_div_of_nonneg_right h1 hs.le

/-- **The order parameter is positive above the critical coupling**, uniformly in the graph: if the
hypothesis of `LGT.Ising.exists_hasDerivAt_joinedWith` holds on `[s₁, s₂]`, `x` is joined to `B` at
`s₂` with at least the probability `min(1/2, p (s₂ - s₁)/(2 s₂))`. -/
theorem le_joinedWith (hc : ∀ e, 0 ≤ c e) (x : V) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    {p : ℝ} (hp : 0 ≤ p)
    (hψ : ∀ s ∈ Set.Icc s₁ s₂, ∀ S : Finset V, x ∈ S → Disjoint S B → p ≤
      ∑ e ∈ leaving src dst S, s * c e / (2 + s * c e) *
        clusterMean src dst (inner src dst S fun e ↦ s * c e) ⊤
          (at' x * at' (inEnd src dst S e))) :
    min (1 / 2) (p * (s₂ - s₁) / (2 * s₂)) ≤ joinedWith src dst c B x s₂ := by
  by_contra! hlt
  obtain ⟨hlt1, hlt2⟩ := lt_min_iff.1 hlt
  have hpos : ∀ s ∈ Set.Icc s₁ s₂, 0 < s := fun s h ↦ hs₁.trans_le h.1
  have hd := fun s (h : s ∈ Set.Icc s₁ s₂) ↦
    exists_hasDerivAt_joinedWith hc x (hpos s h) (hψ s h)
  choose! θ' hθ hθ1 using hd
  have hIcc := fun s (h : s ∈ Set.Icc s₁ s₂) ↦
    joinedWith_mem_Icc (src := src) (dst := dst) (B := B) hc x (hpos s h).le
  have hcont : ContinuousOn (joinedWith src dst c B x) (Set.Icc s₁ s₂) := fun s h ↦
    (hθ s h).continuousAt.continuousWithinAt
  have hsub : ∀ s ∈ interior (Set.Icc s₁ s₂), s ∈ Set.Icc s₁ s₂ := fun s h ↦ interior_subset h
  have hmono : MonotoneOn (joinedWith src dst c B x) (Set.Icc s₁ s₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
      (fun s h ↦ (hθ s (hsub s h)).differentiableAt.differentiableWithinAt) fun s h ↦ by
        rw [(hθ s (hsub s h)).deriv]
        refine le_trans (div_nonneg (mul_nonneg hp ?_) ?_) (hθ1 s (hsub s h))
        · linarith [(hIcc s (hsub s h)).2]
        · exact (hpos s (hsub s h)).le
  set k : ℝ := p / (2 * s₂) with hk
  have h2 : 0 < s₂ := hs₁.trans_le hs
  have hmono2 : MonotoneOn (fun s ↦ joinedWith src dst c B x s - k * s) (Set.Icc s₁ s₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont.sub (by fun_prop))
      (fun s h ↦ ((hθ s (hsub s h)).sub
        ((hasDerivAt_id s).const_mul k)).differentiableAt.differentiableWithinAt) fun s h ↦ by
        have h3 := (hθ s (hsub s h)).sub ((hasDerivAt_id s).const_mul k)
        rw [mul_one] at h3
        have h4 : deriv (fun s ↦ joinedWith src dst c B x s - k * s) s = θ' s - k := h3.deriv
        rw [h4, sub_nonneg]
        refine le_trans ?_ (hθ1 s (hsub s h))
        have h5 := hmono (hsub s h) (Set.right_mem_Icc.2 hs) (hsub s h).2
        have h6 := hpos s (hsub s h)
        rw [hk, div_le_div_iff₀ (by positivity) h6]
        have h7 : 1 / 2 ≤ 1 - joinedWith src dst c B x s := by linarith
        have h8 : p * s ≤ p * s₂ := mul_le_mul_of_nonneg_left (hsub s h).2 hp
        have h9 : p * (1 / 2) ≤ p * (1 - joinedWith src dst c B x s) :=
          mul_le_mul_of_nonneg_left h7 hp
        nlinarith
  have h3 := hmono2 (Set.left_mem_Icc.2 hs) (Set.right_mem_Icc.2 hs) hs
  dsimp only at h3
  have h4 := (hIcc s₁ (Set.left_mem_Icc.2 hs)).1
  have h5 : p * (s₂ - s₁) / (2 * s₂) = k * s₂ - k * s₁ := by rw [hk]; ring
  linarith

/-- The probability that `x` is joined to `B` if all couplings are equal. -/
def joined (src dst : E → V) (B : Finset V) (x : V) (s : ℝ) : ℝ :=
  clusterMean src dst (fun _ ↦ s) (plus B) (at' x)

/-- **Equal couplings**: if on `[s₁, s₂]` the correlations inside every set `S ∌ B`, `S ∋ x`, from
`x` to the links that leave `S` have at least the sum one, `x` is joined to `B` at `s₂` with at
least the probability `min(1/2, (s₂ - s₁) s₁/((2 + s₁) 2 s₂))`. -/
theorem le_joined (x : V) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    (hψ : ∀ s ∈ Set.Icc s₁ s₂, ∀ S : Finset V, x ∈ S → Disjoint S B → 1 ≤ ∑ e ∈ leaving src dst S,
      clusterMean src dst (inner src dst S fun _ ↦ s) ⊤ (at' x * at' (inEnd src dst S e))) :
    min (1 / 2) (s₁ / (2 + s₁) * (s₂ - s₁) / (2 * s₂)) ≤ joined src dst B x s₂ := by
  have h1 := le_joinedWith (src := src) (dst := dst) (B := B) (c := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) x hs₁ hs (p := s₁ / (2 + s₁)) (by positivity)
    fun s hs' S hx hS ↦ by
      have h2 := hψ s hs' S hx hS
      have h3 : 0 < s := hs₁.trans_le hs'.1
      simp only [mul_one]
      rw [← mul_sum]
      have h4 : s₁ / (2 + s₁) ≤ s / (2 + s) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hs'.1]
      calc _ ≤ s / (2 + s) * 1 := by rw [mul_one]; exact h4
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  simp only [joinedWith, mul_one] at h1
  exact h1

end Derivative

end LGT.Ising

end
