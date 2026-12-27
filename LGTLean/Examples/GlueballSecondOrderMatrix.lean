/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballHopping
import LGTLean.Gauge.Lattices.HypercubicLinkWaves
import LGTLean.Reduction.BlochMatrix

/-!
# The glueballs of `SU(2)` at a momentum to the second order

On the hypercubic torus of the dimension `D`, with one coupling `β` for all plaquettes, the
Hamiltonian of one glueball at the momentum `k` is a matrix `ε(k)` with one row for each pair of
directions. With `x = (2 Re β)² / a` it is, up to the third order,

`E_0 + 3 a + (7 / 15 - (8 D - 16) / 21) x - (x / 21) B(k)ᵀ B(-k)`,

where `B(k)` is the incidence matrix of links and plaquettes at the momentum `k`, without signs
(`LGT.linkWave`, `LGT.YangMills.IsLinkBasis.IsGlueballBand.norm_blochMatrix_sub_second_le`).

*Proof.* The diagonal is that of `LGT.YangMills.glueballSecondOrder`, with `8 D - 12` plaquettes
that have a link in common with a given one (`LGT.card_common_link_all`). The hopping between two
different plaquettes with a common link is `- x / 21`, and two different plaquettes have at most one
common link, so the hopping is `- x / 21` times the number of common links.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable {D L : ℕ} [NeZero L]

/-- **The second order of the Hamiltonian of one glueball** at the momentum `k`, for
`x = (2 Re β)² / a`. -/
def secondOrderMatrix (x : ℝ) (k : Fin D → ℂ) :
    Matrix (Directions D) (Directions D) ℂ :=
  .of fun q q' ↦ (if q = q' then (((7 / 15 - (8 * D - 16) / 21) * x : ℝ) : ℂ) else 0) -
    ((x / 21 : ℝ) : ℂ) * ∑ κ, linkWave k κ q * linkWave (-k) κ q'

omit [NeZero L] in
/-- The matrix is a continuous function of the momentum. -/
theorem continuous_secondOrderMatrix (x : ℝ) : Continuous (secondOrderMatrix (D := D) x) := by
  refine continuous_pi fun q ↦ continuous_pi fun q' ↦ ?_
  change Continuous fun k : Fin D → ℂ ↦ _ - _ * ∑ κ, linkWave k κ q * linkWave (-k) κ q'
  have h1 : ∀ κ q, Continuous fun k : Fin D → ℂ ↦ linkWave k κ q := fun κ q ↦ by
    simp only [linkWave]
    split_ifs <;> fun_prop
  have h2 : ∀ κ q, Continuous fun k : Fin D → ℂ ↦ linkWave (-k) κ q := fun κ q ↦
    (h1 κ q).comp continuous_neg
  exact continuous_const.sub (continuous_const.mul
    (continuous_finsetSum _ fun κ _ ↦ (h1 κ q).mul (h2 κ q')))

/-- **A lower bound of the quadratic form** of the second order at the real momenta. -/
theorem secondOrderMatrix_form_ge (hD : 1 ≤ D) {x : ℝ} (hx : 0 ≤ x) (k : Fin D → ℝ)
    (v : Directions D → ℂ) : (7 / 15 - (16 * D - 24) / 21) * x * ∑ q, ‖v q‖ ^ 2 ≤
      (∑ q, starRingEnd ℂ (v q) * (secondOrderMatrix x (fun μ ↦ (k μ : ℂ)) *ᵥ v) q).re := by
  set w : Fin D → ℂ := fun κ ↦ ∑ q, linkWave (fun μ ↦ (k μ : ℂ)) κ q * starRingEnd ℂ (v q) with hw
  have h1 : ∑ q, starRingEnd ℂ (v q) * (secondOrderMatrix x (fun μ ↦ (k μ : ℂ)) *ᵥ v) q =
      (((7 / 15 - (8 * D - 16) / 21) * x * ∑ q, ‖v q‖ ^ 2 - x / 21 * ∑ κ, ‖w κ‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : ∀ q, (secondOrderMatrix x (fun μ ↦ (k μ : ℂ)) *ᵥ v) q =
        (((7 / 15 - (8 * D - 16) / 21) * x : ℝ) : ℂ) * v q -
          ((x / 21 : ℝ) : ℂ) * ∑ κ, linkWave (fun μ ↦ (k μ : ℂ)) κ q * starRingEnd ℂ (w κ) :=
      fun q ↦ by
        change ∑ q', ((if q = q' then _ else 0) - _ * ∑ κ, linkWave _ κ q * linkWave _ κ q') *
          v q' = _
        simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, linkWave_neg_ofReal, hw, map_sum, map_mul, Complex.conj_conj,
          Finset.mul_sum, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun q' _ ↦ by ring
    have h3 : ∑ κ, ((‖w κ‖ ^ 2 : ℝ) : ℂ) = ∑ q, starRingEnd ℂ (v q) *
        ∑ κ, linkWave (fun μ ↦ (k μ : ℂ)) κ q * starRingEnd ℂ (w κ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      conv_lhs => rw [hw]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [Complex.ofReal_sub, Complex.ofReal_mul (x / 21), Complex.ofReal_sum, h3,
      Complex.ofReal_mul _ (∑ q, ‖v q‖ ^ 2), Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [h2, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have h4 := sum_norm_sum_linkWave_sq_le k fun q ↦ starRingEnd ℂ (v q)
  simp_rw [RCLike.norm_conj] at h4
  rw [h1, Complex.ofReal_re]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ x / 21)
  rw [Nat.cast_sub hD, Nat.cast_one] at h5
  linarith

/-- At the momentum zero the constant vector is an eigenvector of the second order, with the least
possible eigenvalue. -/
theorem secondOrderMatrix_zero_mulVec (hD : 1 ≤ D) (x : ℝ) :
    secondOrderMatrix (D := D) x (fun μ ↦ ((0 : Fin D → ℝ) μ : ℂ)) *ᵥ (fun _ ↦ 1) =
      (((7 / 15 - (16 * D - 24) / 21) * x : ℝ) : ℂ) • fun _ ↦ 1 := by
  funext q
  have h0 : (fun μ ↦ ((0 : Fin D → ℝ) μ : ℂ)) = 0 := by
    funext μ
    simp
  rw [h0]
  change ∑ q', ((if q = q' then _ else 0) - _ * ∑ κ, linkWave _ κ q * linkWave _ κ q') * 1 = _
  simp_rw [mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum,
    sum_linkWave_zero, Pi.smul_apply, smul_eq_mul, mul_one, Nat.cast_sub hD]
  push_cast
  ring

/-- A bound of the matrix elements at the real momenta. -/
theorem norm_secondOrderMatrix_le (x : ℝ) (k : Fin D → ℝ)
    (q q' : Directions D) :
    ‖secondOrderMatrix x (fun μ ↦ (k μ : ℂ)) q q'‖ ≤
      |(7 / 15 - (8 * D - 16) / 21) * x| + |x / 21| * (D * 16) := by
  have h1 : ∀ (k : Fin D → ℝ) κ q, ‖linkWave (fun μ ↦ (k μ : ℂ)) κ q‖ ≤ 4 := fun k κ q ↦ by
    have h2 : ∀ μ, ‖1 + Complex.exp (Complex.I * k μ)‖ ≤ 2 := fun μ ↦ by
      refine (norm_add_le _ _).trans ?_
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
      norm_num
    rw [linkWave]
    refine (norm_add_le _ _).trans ?_
    have h3 := h2 q.val.1
    have h4 := h2 q.val.2
    split_ifs <;> (try simp only [norm_zero]) <;> linarith
  have h2 : (-fun μ ↦ (k μ : ℂ)) = fun μ ↦ (((-k) μ : ℝ) : ℂ) := by
    funext μ
    simp
  change ‖(if q = q' then _ else 0) - _ * ∑ κ, linkWave _ κ q * linkWave _ κ q'‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_zero]
      exact abs_nonneg _
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (16 : ℝ)) fun κ _ ↦ ?_).trans_eq ?_)) (abs_nonneg _)
    · rw [norm_mul, h2]
      refine (mul_le_mul (h1 k κ q) (h1 (-k) κ q') (norm_nonneg _) (by norm_num)).trans ?_
      norm_num
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem glueballSecondOrder_const (hL : 3 ≤ L) (β : ℂ) (a : ℝ) (p : PlaquetteIndex L D) :
    glueballSecondOrder (fun _ ↦ β) a p =
      (7 / 15 - (8 * D - 12) / 21) * ((2 * β.re) ^ 2 / a) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have h1 : (∑ r : PlaquetteIndex L D, if r ≠ p ∧ ¬Disjoint (hypercubicSquares L D p).2.links
      (hypercubicSquares L D r).2.links then (2 * β.re) ^ 2 / (21 * a) else 0) =
        (8 * D - 12) * ((2 * β.re) ^ 2 / (21 * a)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have h2 := congrArg (Nat.cast (R := ℝ)) (card_common_link_all hL p)
    push_cast at h2
    rw [← h2, add_sub_cancel_right]
  rw [glueballSecondOrder]
  have h2 : ∀ u v w : ℝ, v = w → u - v = u - w := fun u v w h ↦ by rw [h]
  refine (h2 _ _ _ (by convert h1)).trans ?_
  by_cases ha : a = 0
  · simp [ha]
  field_simp

omit [NeZero L] in
/-- The number of common links of two plaquettes. -/
theorem card_inter_links_eq (hL : 3 ≤ L) (p r : PlaquetteIndex L D) :
    ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D r).2.links).card =
      if r = p then 4 else if Disjoint (hypercubicSquares L D r).2.links
        (hypercubicSquares L D p).2.links then 0 else 1 := by
  have : Fact (1 < L) := ⟨by omega⟩
  by_cases hr : r = p
  · rw [hr, Finset.inter_self, card_links_hypercubicSquares, ite_eq_left rfl]
  · rw [ite_eq_right hr]
    split_ifs with h
    · rw [Finset.disjoint_iff_inter_eq_empty.1 h.symm, Finset.card_empty]
    · exact le_antisymm (card_inter_links_hypercubicSquares_le hL (Ne.symm hr))
        (Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 fun h' ↦ h h'.symm))

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {β : ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- The hopping matrix up to the third order, in terms of the numbers of common links. -/
theorem IsLinkBasis.IsGlueballBand.norm_matrix_sub_second_le (hL : 3 ≤ L)
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (p r : PlaquetteIndex L D) :
    ‖t r p - (((if r = p then E 0 + 3 * a + (7 / 15 - (8 * D - 16) / 21) * ((2 * β.re) ^ 2 / a)
        else 0) - (2 * β.re) ^ 2 / a / 21 * ((hypercubicSquares L D p).2.links ∩
          (hypercubicSquares L D r).2.links).card : ℝ) : ℂ)‖ ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist r.1 p.1)) := by
  rw [card_inter_links_eq hL]
  by_cases hr : r = p
  · subst hr
    have h2 := h.diagonal_second r
    rw [glueballSecondOrder_const hL] at h2
    rw [ite_eq_left rfl, ite_eq_left rfl, SimpleGraph.dist_self, Nat.cast_zero, mul_zero, neg_zero,
      Real.exp_zero, mul_one]
    refine (le_of_eq (congrArg (fun u : ℝ ↦ ‖t r r - (u : ℂ)‖) ?_)).trans h2
    push_cast
    ring
  · have h2 := h.hopping r p hr
    rw [← one_div_mul_eq_div (4 : ℝ)] at h2
    refine (le_of_eq (congrArg (fun u : ℂ ↦ ‖t r p - u‖) ?_)).trans h2
    rw [ite_eq_right hr, ite_eq_right hr, zero_sub]
    split_ifs
    · simp
    · congr 1
      push_cast
      by_cases ha : a = 0
      · simp [ha]
      field_simp

/-- **The Hamiltonian of one glueball at a momentum of the torus**, up to the third order. -/
theorem IsLinkBasis.IsGlueballBand.norm_blochMatrix_sub_second_le (hL : 3 ≤ L) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (q q' : Directions D) :
    ‖(blochMatrix t k - ((E 0 + 3 * a : ℝ) : ℂ) • 1 - secondOrderMatrix ((2 * β.re) ^ 2 / a) k)
        q q'‖ ≤ K * distanceSum D (1 / 4) * (θ ^ 3 / a ^ 2) := by
  have : Fact (1 < L) := ⟨by omega⟩
  set x := (2 * β.re) ^ 2 / a with hx
  set y := θ ^ 3 / a ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  set e : ℝ := E 0 + 3 * a + (7 / 15 - (8 * D - 16) / 21) * x with he
  let n : (Fin D → ZMod L) → ℕ := fun z ↦ ((hypercubicSquares L D (0, q')).2.links ∩
    (hypercubicSquares L D (z, q)).2.links).card
  let f : (Fin D → ZMod L) → ℝ := fun z ↦
    (if ((z, q) : PlaquetteIndex L D) = (0, q') then e else 0) - x / 21 * n z
  have h1 : ∀ z, ‖t (z, q) (0, q') - (f z : ℂ)‖ ≤
      K * y * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)) := fun z ↦ by
    rw [SimpleGraph.dist_comm]
    exact h.norm_matrix_sub_second_le hL (0, q') (z, q)
  have h2 : ∑ z, χ (-z) * (f z : ℂ) =
      ((E 0 + 3 * a : ℝ) : ℂ) * (if q = q' then 1 else 0) + secondOrderMatrix x k q q' := by
    have h3 : ∀ z, χ (-z) * (f z : ℂ) =
        (if ((z, q) : PlaquetteIndex L D) = (0, q') then (e : ℂ) else 0) -
          ((x / 21 : ℝ) : ℂ) * (χ (-z) * n z) := fun z ↦ by
      simp only [f]
      by_cases hz : ((z, q) : PlaquetteIndex L D) = (0, q')
      · have h4 : z = 0 := congrArg Prod.fst hz
        rw [ite_eq_left hz, ite_eq_left hz, h4, neg_zero, AddChar.map_zero_eq_one]
        push_cast
        ring
      · rw [ite_eq_right hz, ite_eq_right hz]
        push_cast
        ring
    have h5 : ∑ z : Fin D → ZMod L,
        (if ((z, q) : PlaquetteIndex L D) = (0, q') then (e : ℂ) else 0) =
          if q = q' then (e : ℂ) else 0 := by
      by_cases hq : q = q'
      · subst hq
        rw [ite_eq_left rfl, Finset.sum_eq_single 0]
        · rw [ite_eq_left rfl]
        · intro z _ hz
          rw [ite_eq_right fun h ↦ hz (congrArg Prod.fst h)]
        · simp
      · rw [ite_eq_right hq]
        exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun h ↦ hq (congrArg Prod.snd h)
    simp_rw [h3]
    rw [Finset.sum_sub_distrib, h5, ← Finset.mul_sum, sum_addChar_mul_card_inter_links hk,
      secondOrderMatrix, Matrix.of_apply, he]
    split_ifs
    · push_cast
      ring
    · simp
  have h6 : (blochMatrix t k - ((E 0 + 3 * a : ℝ) : ℂ) • 1 - secondOrderMatrix x k) q q' =
      blochMatrix t k q q' - ∑ z, χ (-z) * (f z : ℂ) := by
    rw [h2, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      sub_sub]
  rw [h6, blochMatrix_eq_of_addChar t hk, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun z ↦
    K * y * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z))) fun z _ ↦ ?_).trans ?_)
  · rw [norm_mul, AddChar.norm_apply, one_mul]
    exact h1 z
  · rw [← Finset.mul_sum, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_exp_neg_dist_le (by norm_num) 0) hK) hy0

end Band

end YangMills

end LGT

end
