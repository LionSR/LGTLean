/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PlanarConstraints
import TNLean.PEPS.AreaLaw.SafeRectangleAreaLaw

/-!
# The moments of the heights, and the cost of a local symmetry of a planar Hamiltonian

Let `Ω` be an invariant ground state of a planar Hamiltonian with exponential tails of the heights
(`LGT.LocalCutoff.IsPlanarGroundState`), and let `Φ` be the invariant ground state of the
Hamiltonian with the heights cut off at `⌈log (n + d(e, c))⌉`, close to `Ω`.

* **The mean of `(1 + f(k_e))^a` in the state `Φ` is bounded uniformly** in the link `e`, in the
  cutoff and in the size of the region (`LGT.LocalCutoff.sum_mul_one_add_height_pow_le`).
* **The cost of the symmetry on a set `X` of sites is at most a constant times the boundary of `X`**
  (`LGT.LocalCutoff.IsPlanarHamiltonian.hasInvariantPins`). A member of the symmetry that acts on
  links in `X` and outside of `X` preserves the heights of its links and does not act on the others.
  So the cost is at most the sum, over the links near the boundary of `X`, of the mean logarithm of
  the number of states with the height of the link, and this logarithm is at most a constant times
  `(1 + f(k_e))^a`.

The statements mention no gauge theory.
-/

open ManyBody Matrix Entropy LGT.FluxTail LGT.ProductTerms
open TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped lp Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### The moments of the heights -/

/-- The bound of the mean of `(1 + f)^a` for tails with the threshold `m`. -/
def PlanarBounds.moment (D : PlanarBounds) (m : ℕ) : ℝ :=
  (1 + m) ^ D.a + 4 * D.a.factorial * Real.exp 2 + 4 * 5 ^ D.a

theorem PlanarBounds.moment_nonneg (D : PlanarBounds) (m : ℕ) : 0 ≤ D.moment m := by
  unfold PlanarBounds.moment
  positivity

/-- The weight of a function on a box in a set of configurations. -/
theorem norm_sq_cut_boxIncl {X I : Type*} [Fintype I] (e : I ↪ X) (v : EuclideanSpace ℂ I)
    (A : Set X) [DecidablePred fun i ↦ e i ∈ A] :
    ‖cut A (boxIncl e v)‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 * if e i ∈ A then 1 else 0 := by
  have h1 : cut A (boxIncl e v) =
      boxIncl e (WithLp.toLp 2 fun i ↦ if e i ∈ A then v i else 0) := by
    refine lp.ext (funext fun x ↦ ?_)
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx
      rw [boxIncl_apply_self]
      by_cases hA : e i ∈ A
      · rw [cut_apply_of_mem hA, boxIncl_apply_self]
        simp [hA]
      · rw [cut_apply_of_notMem hA]
        simp [hA]
    · rw [boxIncl_apply_of_notMem _ _ hx]
      by_cases hA : x ∈ A
      · rw [cut_apply_of_mem hA, boxIncl_apply_of_notMem _ _ hx]
      · rw [cut_apply_of_notMem hA]
  rw [h1, (boxIncl e).norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hA : e i ∈ A <;> simp [hA]

/-- **The moments of the heights with a cutoff.** Let the weights of `Ω` on heights above `M` at the
link `e` be at most `e^{-M}` for `M ≥ m`, let `Φ` be a function on heights at most `2 n` at `e`,
with `n ≥ m`, and let `‖Ω - Φ‖ ≤ n^{-(a + 1)}`. Then the mean of `(1 + f(k_e))^a` in `Φ` is at most
a number that depends on `a` and `m` only. -/
theorem sum_mul_one_add_height_pow_le (D : PlanarBounds) {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
    {f : κ → ℕ} {Ω : ConfigL2 𝔼 κ} {m n : ℕ} (hn1 : 1 ≤ n) (hmn : m ≤ n) {e : 𝔼}
    (htail : ∀ M : ℕ, m ≤ M → ‖cut {k : 𝔼 → κ | M < f (k e)} Ω‖ ≤ Real.exp (-(M : ℝ)))
    {s : 𝔼 → Finset κ} (hs : ∀ l ∈ s e, f l ≤ 2 * n) {Φ : EuclideanSpace ℂ (Config fun e ↦ ↥(s e))}
    (hΦ : ‖Φ‖ = 1) (hd : ‖Ω - boxIncl (boxConfig s) Φ‖ ≤ ((n : ℝ) ^ (D.a + 1))⁻¹) :
    ∑ x, ‖Φ x‖ ^ 2 * (1 + (f (x e) : ℝ)) ^ D.a ≤ D.moment m := by
  classical
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set δ : ℝ := ((n : ℝ) ^ (D.a + 1))⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hsum1 : ∑ x, ‖Φ x‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hΦ, one_pow]
  let A : ℕ → Set (𝔼 → κ) := fun j ↦ {k | m + j < f (k e)}
  -- the weight of `Φ` above a height
  have hP (j : ℕ) : ∑ x, ‖Φ x‖ ^ 2 * (if m + j < f (x e) then 1 else 0) ≤
      2 * Real.exp (-(j : ℝ)) * Real.exp (-((m + j : ℕ) : ℝ)) + 2 * δ ^ 2 := by
    have h1 := norm_sq_cut_boxIncl (boxConfig s) Φ (A j)
    have h2 : ‖cut (A j) (boxIncl (boxConfig s) Φ)‖ ≤ Real.exp (-((m + j : ℕ) : ℝ)) + δ := by
      have h3 : cut (A j) (boxIncl (boxConfig s) Φ) =
          cut (A j) Ω - cut (A j) (Ω - boxIncl (boxConfig s) Φ) := by
        rw [map_sub, sub_sub_cancel]
      rw [h3]
      exact (norm_sub_le _ _).trans (add_le_add (htail _ (Nat.le_add_right _ _))
        ((norm_cut_apply_le _ _).trans hd))
    have h4 : (Real.exp (-((m + j : ℕ) : ℝ)) + δ) ^ 2 ≤
        2 * Real.exp (-((m + j : ℕ) : ℝ)) ^ 2 + 2 * δ ^ 2 := by
      nlinarith [sq_nonneg (Real.exp (-((m + j : ℕ) : ℝ)) - δ)]
    have h5 : Real.exp (-((m + j : ℕ) : ℝ)) ≤ Real.exp (-(j : ℝ)) := by
      rw [Real.exp_le_exp]
      push_cast
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    refine le_trans (le_of_eq ?_) ((h1.symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)).trans
      (h4.trans ?_))
    · rfl
    · have := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-((m + j : ℕ) : ℝ))).le
      nlinarith
  -- the sum over the heights
  have hlayer (x : Config fun e ↦ ↥(s e)) : (1 + (f (x e) : ℝ)) ^ D.a ≤ (1 + m) ^ D.a +
      ∑ j ∈ Finset.range (2 * n), (2 + ((m + j : ℕ) : ℝ)) ^ D.a *
        (if m + j < f (x e) then 1 else 0) := by
    have hnn : ∀ j ∈ Finset.range (2 * n), 0 ≤ (2 + ((m + j : ℕ) : ℝ)) ^ D.a *
        (if m + j < f (x e) then (1 : ℝ) else 0) := fun j _ ↦ by
      split_ifs <;> positivity
    rcases le_or_gt (f (x e)) m with hf | hf
    · have h1 : (1 + (f (x e) : ℝ)) ^ D.a ≤ (1 + (m : ℝ)) ^ D.a := by gcongr
      linarith [Finset.sum_nonneg hnn]
    · obtain ⟨j, hj⟩ : ∃ j, f (x e) = m + j + 1 := ⟨f (x e) - m - 1, by omega⟩
      have h2 := hs _ (x e).property
      have h3 := Finset.single_le_sum hnn (Finset.mem_range.2 (by omega : j < 2 * n))
      rw [ite_eq_left (by omega : m + j < f (x e)), mul_one] at h3
      have h4 : (1 + (f (x e) : ℝ)) = 2 + ((m + j : ℕ) : ℝ) := by rw [hj]; push_cast; ring
      have h5 : (0 : ℝ) ≤ (1 + m) ^ D.a := by positivity
      rw [h4]
      linarith
  have hterm (j : ℕ) (hj : j ∈ Finset.range (2 * n)) : (2 + ((m + j : ℕ) : ℝ)) ^ D.a *
      ∑ x, ‖Φ x‖ ^ 2 * (if m + j < f (x e) then 1 else 0) ≤
      2 * D.a.factorial * Real.exp 2 * (1 / 2) ^ j + 2 * 5 ^ D.a / n := by
    have hj' : j < 2 * n := Finset.mem_range.1 hj
    have h1 : (2 + ((m + j : ℕ) : ℝ)) ^ D.a ≤ D.a.factorial * Real.exp (2 + ((m + j : ℕ) : ℝ)) := by
      have := Real.pow_div_factorial_le_exp (2 + ((m + j : ℕ) : ℝ)) (by positivity) D.a
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have h2 : (2 + ((m + j : ℕ) : ℝ)) ^ D.a ≤ 5 ^ D.a * n ^ D.a := by
      rw [← mul_pow]
      have h3 : ((m + j : ℕ) : ℝ) ≤ 3 * n := by exact_mod_cast (by omega : m + j ≤ 3 * n)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h4 : Real.exp (-(j : ℝ)) ≤ (1 / 2) ^ j := by
      rw [show -(j : ℝ) = (j : ℕ) * (-1 : ℝ) by ring, Real.exp_natCast_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.exp_one_gt_d9])
    have h5 : (n : ℝ) ^ D.a * δ ^ 2 ≤ (n : ℝ)⁻¹ := by
      rw [hδ, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
        le_div_iff₀ hn0, ← pow_succ, ← pow_mul]
      exact pow_le_pow_right₀ hn (by omega)
    refine (mul_le_mul_of_nonneg_left (hP j) (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · calc _ ≤ D.a.factorial * Real.exp (2 + ((m + j : ℕ) : ℝ)) *
            (2 * Real.exp (-(j : ℝ)) * Real.exp (-((m + j : ℕ) : ℝ))) := by gcongr
        _ = 2 * D.a.factorial * Real.exp 2 * Real.exp (-(j : ℝ)) *
            (Real.exp ((m + j : ℕ) : ℝ) * Real.exp (-((m + j : ℕ) : ℝ))) := by
          rw [Real.exp_add]; ring
        _ = 2 * D.a.factorial * Real.exp 2 * Real.exp (-(j : ℝ)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := by gcongr
    · calc _ ≤ 5 ^ D.a * n ^ D.a * (2 * δ ^ 2) := by gcongr
        _ = 2 * 5 ^ D.a * (n ^ D.a * δ ^ 2) := by ring
        _ ≤ 2 * 5 ^ D.a * (n : ℝ)⁻¹ := by gcongr
        _ = _ := by rw [div_eq_mul_inv]
  calc ∑ x, ‖Φ x‖ ^ 2 * (1 + (f (x e) : ℝ)) ^ D.a
      ≤ ∑ x, ‖Φ x‖ ^ 2 * ((1 + m) ^ D.a + ∑ j ∈ Finset.range (2 * n),
          (2 + ((m + j : ℕ) : ℝ)) ^ D.a * (if m + j < f (x e) then 1 else 0)) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hlayer x) (sq_nonneg _)
    _ = (1 + m) ^ D.a + ∑ j ∈ Finset.range (2 * n), (2 + ((m + j : ℕ) : ℝ)) ^ D.a *
          ∑ x, ‖Φ x‖ ^ 2 * (if m + j < f (x e) then 1 else 0) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul,
          Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    _ ≤ (1 + m) ^ D.a + ∑ j ∈ Finset.range (2 * n),
          (2 * D.a.factorial * Real.exp 2 * (1 / 2) ^ j + 2 * 5 ^ D.a / n) :=
        add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, PlanarBounds.moment, add_assoc]
        have h1 : ∑ j ∈ Finset.range (2 * n), (1 / 2 : ℝ) ^ j ≤ 2 := by
          simpa using sum_geometric_two_le (2 * n)
        have h2 : ((2 * n : ℕ) : ℝ) * (2 * 5 ^ D.a / n) = 4 * 5 ^ D.a := by
          push_cast
          field_simp
          ring
        have h3 : (0 : ℝ) ≤ 2 * D.a.factorial * Real.exp 2 := by positivity
        rw [h2]
        nlinarith [mul_le_mul_of_nonneg_left h1 h3]

/-! ### The cost of the symmetry -/

section Cost

variable {𝔼 κ : Type*} {P : Type} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
  {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
  {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼}

/-- The links at sites in `X` on which a member of the symmetry acts that also acts outside of
`X`. -/
def boundaryLinks (pos : 𝔼 → ↥Λ) (Sg : W → Finset 𝔼) (X : Finset ↥Λ) : Finset 𝔼 :=
  Finset.univ.filter fun e ↦ pos e ∈ X ∧ ∃ w, e ∈ Sg w ∧ ¬(Sg w).image pos ⊆ X

/-- The number of these links is at most a constant times the boundary of `X`. -/
theorem IsPlanarHamiltonian.card_boundaryLinks_le (h : IsPlanarHamiltonian D pos T S f u o)
    (hU : IsPlanarSymmetry D pos T f u 𝒰 Sg) (X : Finset ↥Λ) :
    (boundaryLinks pos Sg X).card ≤
      D.b * (2 * D.supportCard * (edgeBoundary (planeDomainGraph Λ) X).card) := by
  classical
  set Gr := planeDomainGraph Λ
  set Y : Finset ↥Λ := (edgeBoundary Gr X).biUnion fun e ↦ e.toFinset.biUnion fun v ↦
    graphBall Gr v D.R with hY
  have hball (v : ↥Λ) : (graphBall Gr v D.R).card ≤ D.supportCard := by
    have := card_graphBall_planeDomainGraph_le v D.R
    unfold PlanarBounds.supportCard
    exact_mod_cast this
  have hYcard : Y.card ≤ 2 * D.supportCard * (edgeBoundary Gr X).card := by
    calc _ ≤ ∑ e ∈ edgeBoundary Gr X, (e.toFinset.biUnion fun v ↦ graphBall Gr v D.R).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ edgeBoundary Gr X, 2 * D.supportCard := Finset.sum_le_sum fun e _ ↦ by
          have h1 : e.toFinset.card ≤ 2 := by
            induction e with
            | _ a b =>
              rw [Sym2.toFinset_mk_eq]
              exact Finset.card_le_two
          calc _ ≤ ∑ v ∈ e.toFinset, (graphBall Gr v D.R).card := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ e.toFinset, D.supportCard := Finset.sum_le_sum fun v _ ↦ hball v
            _ ≤ _ := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h1
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub : ∀ e ∈ boundaryLinks pos Sg X, pos e ∈ Y := fun e he ↦ by
    obtain ⟨heX, w, hew, hw⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨y, hy, hyX⟩ := Finset.not_subset.1 hw
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨a, b, -, -, hab, hae⟩ := exists_edgeBoundary_near heX hyX (hU.edist_le w e hew e' he')
    exact Finset.mem_biUnion.2 ⟨_, hab, Finset.mem_biUnion.2 ⟨a, by simp,
      mem_graphBall.2 (by rwa [SimpleGraph.edist_comm] at hae)⟩⟩
  calc _ ≤ D.b * Y.card := Finset.card_le_mul_card_image_of_maps_to hsub _ fun v _ ↦
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
          (h.card_pos_le v)
    _ ≤ _ := Nat.mul_le_mul_left _ hYcard

/-- **The cost of a local symmetry on a set `X` of sites.** Let `Φ` be invariant under the symmetry
on the functions with heights at most `M_e`, and let the mean of `(1 + f(k_e))^a` in `Φ` be at most
`μ` for every link. Then the cost of the symmetry on `X` is at most a constant times `μ` times the
number of edges at the boundary of `X`. -/
theorem IsPlanarHamiltonian.hasInvariantPins (h : IsPlanarHamiltonian D pos T S f u o)
    (hU : IsPlanarSymmetry D pos T f u 𝒰 Sg) {M : 𝔼 → ℕ}
    {Φ : EuclideanSpace ℂ (Config fun e ↦ ↥(states f (M e)))}
    (hΦ : (hU.boxSymmetry M).toOnsite.IsInvariantVector Φ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ e, ∑ x, ‖Φ x‖ ^ 2 * (1 + (f (x e) : ℝ)) ^ D.a ≤ μ) (X : Finset ↥Λ) :
    HasInvariantPins ((hU.boxSymmetry M).group pos).toOnsite (groupVector pos Φ) X
      (D.b * (2 * D.supportCard * (edgeBoundary (planeDomainGraph Λ) X).card) *
        (D.logStates * μ)) := by
  classical
  set N := boundaryLinks pos Sg X with hN
  -- the state of a link at a site in `X`
  let st : RegionConfig (fun v ↦ Fin (groupDim (fun e ↦ ↥(states f (M e))) pos v)) X →
      ∀ e, pos e ∈ X → ↥(states f (M e)) := fun y e he ↦
    (groupState (fun e ↦ ↥(states f (M e))) pos (pos e)).symm (y ⟨pos e, he⟩) ⟨e, rfl⟩
  have hst (σ : SiteConfig pos fun e ↦ states f (M e)) (e : 𝔼) (he : pos e ∈ X) :
      st (fun v ↦ σ v) e he = (groupEquiv (fun e ↦ ↥(states f (M e))) pos).symm σ e := rfl
  -- the class: the heights at the boundary, the states of the other links
  let c : RegionConfig (fun v ↦ Fin (groupDim (fun e ↦ ↥(states f (M e))) pos v)) X →
      𝔼 → ℕ ⊕ κ := fun y e ↦
    if he : pos e ∈ X then (if e ∈ N then Sum.inl (f (st y e he)) else Sum.inr (st y e he).val)
    else Sum.inl 0
  have hpin := hasInvariantPins_of_class ((hU.boxSymmetry M).group pos)
    (LocalSymmetry.isInvariantVector_group_iff.2 hΦ) X c fun w hw a ha σ τ hστ ↦ by
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨m, hm, rfl⟩ := hU.mem_boxSymmetry_carrier.1 ha
      by_contra h0
      refine hστ (funext fun e ↦ ?_)
      have h1 : m e ((groupEquiv (fun e ↦ ↥(states f (M e))) pos).symm σ e)
          ((groupEquiv (fun e ↦ ↥(states f (M e))) pos).symm τ e) ≠ 0 :=
        Finset.prod_ne_zero_iff.1 h0 e (Finset.mem_univ e)
      simp only [c]
      split_ifs with he heN
      · rw [hst, hst, (hU.eq_of_ne_zero w m hm e _ _ h1).1]
      · have h2 : e ∉ Sg w := fun h3 ↦
          heN (Finset.mem_filter.2 ⟨Finset.mem_univ e, he, w, h3, hw⟩)
        rw [hU.eq_one w m hm e h2] at h1
        rw [hst, hst]
        by_contra h3
        exact h1 (Matrix.one_apply_ne fun h4 ↦ h3 (congrArg Sum.inr h4))
      · rfl
  refine hpin.mono ?_
  -- the number of configurations in a class
  have hcount (σ : SiteConfig pos fun e ↦ states f (M e)) :
      Real.log (Finset.univ.filter fun y ↦ c y = c fun v ↦ σ v).card ≤
        ∑ e ∈ N, D.logStates *
          (1 + (f ((groupEquiv (fun e ↦ ↥(states f (M e))) pos).symm σ e) : ℝ)) ^ D.a := by
    set x := (groupEquiv (fun e ↦ ↥(states f (M e))) pos).symm σ with hx
    let B : N → Finset κ := fun e ↦ (states f (M e)).filter fun l ↦ f l = f (x e)
    have hNX : ∀ e : N, pos e.val ∈ X := fun e ↦ (Finset.mem_filter.1 e.property).2.1
    have h1 : (Finset.univ.filter fun y ↦ c y = c fun v ↦ σ v).card ≤
        (Fintype.piFinset B).card := by
      refine Finset.card_le_card_of_injOn (fun y e ↦ (st y e.val (hNX e)).val) (fun y hy ↦ ?_)
        fun y hy y' hy' hyy ↦ ?_
      · have hy1 := (Finset.mem_filter.1 hy).2
        refine Fintype.mem_piFinset.2 fun e ↦ Finset.mem_filter.2 ⟨(st y _ _).property, ?_⟩
        have h2 := congrFun hy1 e.val
        simp only [c, dite_eq_left (hNX e), ite_eq_left e.property] at h2
        exact Sum.inl_injective h2
      · have hy1 := (Finset.mem_filter.1 hy).2.trans (Finset.mem_filter.1 hy').2.symm
        have h2 : ∀ e (he : pos e ∈ X), st y e he = st y' e he := fun e he ↦ by
          by_cases heN : e ∈ N
          · exact Subtype.ext (congrFun hyy ⟨e, heN⟩)
          · have h3 := congrFun hy1 e
            simp only [c, dite_eq_left he, ite_eq_right heN] at h3
            exact Subtype.ext (Sum.inr_injective h3)
        funext ⟨v, hv⟩
        refine (groupState (fun e ↦ ↥(states f (M e))) pos v).symm.injective
          (funext fun ⟨e, he⟩ ↦ ?_)
        subst he
        exact h2 e hv
    have h3 : 0 < (Finset.univ.filter fun y ↦ c y = c fun v ↦ σ v).card :=
      Finset.card_pos.2 ⟨fun v ↦ σ v, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have h5 : ((Finset.univ.filter fun y ↦ c y = c fun v ↦ σ v).card : ℝ) ≤
        (Fintype.piFinset B).card := by exact_mod_cast h1
    refine (Real.log_le_log (by exact_mod_cast h3) h5).trans ?_
    rw [Fintype.card_piFinset, Nat.cast_prod, Real.log_prod fun e _ ↦ ?_]
    · rw [← Finset.sum_coe_sort N]
      exact Finset.sum_le_sum fun e _ ↦ h.log_card_le_pow e.val fun l hl ↦
        (Finset.mem_filter.1 hl).2.le
    · have h4 : (x e.val).val ∈ B e := Finset.mem_filter.2 ⟨(x e.val).property, rfl⟩
      exact_mod_cast (Finset.card_pos.2 ⟨_, h4⟩).ne'
  -- the mean
  calc ∑ σ, ‖groupVector pos Φ σ‖ ^ 2 *
        Real.log (Finset.univ.filter fun y ↦ c y = c fun v ↦ σ v).card
      ≤ ∑ σ, ‖groupVector pos Φ σ‖ ^ 2 * ∑ e ∈ N, D.logStates *
          (1 + (f ((groupEquiv (fun e ↦ ↥(states f (M e))) pos).symm σ e) : ℝ)) ^ D.a :=
        Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hcount σ) (sq_nonneg _)
    _ = ∑ x, ‖Φ x‖ ^ 2 * ∑ e ∈ N, D.logStates * (1 + (f (x e) : ℝ)) ^ D.a :=
        (groupEquiv (fun e ↦ ↥(states f (M e))) pos).symm.sum_comp fun x ↦
          ‖Φ x‖ ^ 2 * ∑ e ∈ N, D.logStates * (1 + (f (x e) : ℝ)) ^ D.a
    _ = ∑ e ∈ N, D.logStates * ∑ x, ‖Φ x‖ ^ 2 * (1 + (f (x e) : ℝ)) ^ D.a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    _ ≤ ∑ _e ∈ N, D.logStates * μ :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hμ e) D.logStates_nonneg
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_boundaryLinks_le hU X)
          (mul_nonneg D.logStates_nonneg hμ0)

end Cost

end LocalCutoff

end LGT

end
