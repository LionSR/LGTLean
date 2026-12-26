/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballHopping
import LGTLean.Gauge.Lattices.HypercubicNeighbourCount
import LGTLean.Net.NearlyRankOne
import LGTLean.Reduction.BlochNearest

/-!
# The glueballs of `SU(2)` at rest in three dimensions

On the cubic lattice a plaquette has one of three pairs of directions, so the states of one glueball
with the momentum zero are three states for each volume. For the coupling `β` of all plaquettes,
with `b = 2 Re β`, the Hamiltonian at the momentum zero is up to the third order the matrix

`E_0 + 3 a - (11 / 105) b² / a - (4 / 21) (b² / a) J`, all elements of `J` equal to one

(`LGT.YangMills.IsLinkBasis.IsGlueballBand.norm_restMatrix_sub_le`). So there is one state with the
excitation energy `3 a - (71 / 105) b² / a`, in leading order the sum of the three pairs of
directions, and there are two states with `3 a - (11 / 105) b² / a`
(`LGT.YangMills.exists_glueball_rest_cubic`). The splitting is `(4 / 7) b² / a`.

*Proof.* The diagonal is that of `LGT.YangMills.glueballSecondOrder` with twelve plaquettes that
have a link in common with a given one, four for each pair of directions
(`LGT.card_common_link_three`), and the hopping between plaquettes with a common link is
`- b² / (21 a)`.

The symmetry of the cubic lattice maps the three pairs of directions to each other. The first state
is invariant in leading order, and the other two transform as the two-dimensional representation of
the cubic group. That their energies agree exactly is not proved here.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The three pairs of directions of a plaquette of the cubic lattice. -/
abbrev CubicDirections : Type := {μν : Fin 3 × Fin 3 // μν.1 < μν.2}

theorem card_cubicDirections : Fintype.card CubicDirections = 3 := by decide

instance : Nonempty CubicDirections := ⟨⟨(0, 1), by decide⟩⟩

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L 3 → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ}
  {t : Matrix (PlaquetteIndex L 3) (PlaquetteIndex L 3) ℂ} {lam : (Fin 3 → ZMod L) → ℂ}

/-- The Hamiltonian of the band at the momentum zero. -/
def restMatrix (t : Matrix (PlaquetteIndex L 3) (PlaquetteIndex L 3) ℂ) :
    Matrix CubicDirections CubicDirections ℂ := .of fun q q' ↦ ∑ z, t (z, q) (0, q')

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
open Classical in
/-- On the cubic lattice a plaquette has a link in common with twelve others. -/
theorem glueballSecondOrder_cubic (hL : 3 ≤ L) (β : ℂ) (a : ℝ) (p : PlaquetteIndex L 3) :
    glueballSecondOrder (fun _ ↦ β) a p = -(11 / 105) * ((2 * β.re) ^ 2 / a) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h1 : (∑ r : PlaquetteIndex L 3, if r ≠ p ∧ ¬Disjoint (hypercubicSquares L 3 p).2.links
      (hypercubicSquares L 3 r).2.links then (2 * β.re) ^ 2 / (21 * a) else 0) =
        12 * ((2 * β.re) ^ 2 / (21 * a)) := by
    rw [Fintype.sum_prod_type_right]
    have h2 : ∀ q : CubicDirections, (∑ z : Fin 3 → ZMod L, if ((z, q) : PlaquetteIndex L 3) ≠ p ∧
        ¬Disjoint (hypercubicSquares L 3 p).2.links (hypercubicSquares L 3 (z, q)).2.links
          then (2 * β.re) ^ 2 / (21 * a) else 0) = 4 * ((2 * β.re) ^ 2 / (21 * a)) := fun q ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have h3 := card_common_link_three hL q p
      convert congrArg (Nat.cast (R := ℝ)) h3
    rw [Finset.sum_congr rfl fun q _ ↦ h2 q, Finset.sum_const, Finset.card_univ,
      card_cubicDirections, nsmul_eq_mul]
    push_cast
    ring
  rw [glueballSecondOrder, h1]
  by_cases ha : a = 0
  · simp [ha]
  field_simp
  ring

/-- **The Hamiltonian at the momentum zero** in three dimensions, up to the third order. -/
theorem IsLinkBasis.IsGlueballBand.norm_restMatrix_sub_le (hL : 5 ≤ L) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (q q' : CubicDirections) :
    ‖restMatrix t q q' - ((if q = q' then
      ((E 0 + 3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a) : ℝ) : ℂ) else 0) -
        ((4 / 21 * ((2 * β.re) ^ 2 / a) : ℝ) : ℂ))‖ ≤
      K * (θ ^ 3 / a ^ 2) * distanceSum 3 (1 / 4) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  set y : ℝ := θ ^ 3 / a ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  set w : ℝ := 1 / 21 * ((2 * β.re) ^ 2 / a) with hw
  set e : ℝ := E 0 + 3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a) with he
  -- the leading term
  set f : (Fin 3 → ZMod L) → ℝ := fun z ↦ (if ((z, q) : PlaquetteIndex L 3) = (0, q') then e else 0)
    - if ((z, q) : PlaquetteIndex L 3) ≠ (0, q') ∧ ¬Disjoint
      (hypercubicSquares L 3 (0, q')).2.links (hypercubicSquares L 3 (z, q)).2.links then w else 0
    with hf
  have h1 : ∀ z, ‖t (z, q) (0, q') - (f z : ℂ)‖ ≤
      K * y * Real.exp (-(1 / 4 * (hypercubicNeighbours L 3).dist 0 z)) := fun z ↦ by
    by_cases hz : ((z, q) : PlaquetteIndex L 3) = (0, q')
    · have h2 := h.diagonal_second (0, q')
      rw [glueballSecondOrder_cubic (by omega)] at h2
      have h3 : z = 0 := congrArg Prod.fst hz
      have h4 : f z = E 0 + 3 * a + -(11 / 105) * ((2 * β.re) ^ 2 / a) := by
        simp only [hf]
        rw [ite_eq_left hz, ite_eq_right fun h ↦ h.1 hz, he]
        ring
      rw [h4, hz, h3, SimpleGraph.dist_self, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero,
        mul_one]
      exact h2
    · have h2 := h.hopping _ _ hz
      dsimp only at h2
      rw [SimpleGraph.dist_comm, ← one_div_mul_eq_div (4 : ℝ)] at h2
      refine (le_of_eq (congrArg (fun u : ℂ ↦ ‖t (z, q) (0, q') - u‖) ?_)).trans h2
      simp only [hf]
      rw [ite_eq_right hz, zero_sub]
      by_cases hD : Disjoint (hypercubicSquares L 3 (z, q)).2.links
          (hypercubicSquares L 3 (0, q')).2.links
      · rw [ite_eq_right fun h ↦ h.2 hD.symm, ite_eq_left hD, neg_zero, Complex.ofReal_zero]
      · rw [ite_eq_left ⟨hz, fun h ↦ hD h.symm⟩, ite_eq_right hD, hw]
        congr 1
        by_cases ha : a = 0
        · simp [ha]
        field_simp
  have h2 : ((∑ z, f z : ℝ) : ℂ) = (if q = q' then (e : ℂ) else 0) -
      ((4 / 21 * ((2 * β.re) ^ 2 / a) : ℝ) : ℂ) := by
    have h3 : ∑ z, f z = (if q = q' then e else 0) - 4 * w := by
      rw [hf, Finset.sum_sub_distrib]
      congr 1
      · by_cases hq : q = q'
        · subst hq
          rw [ite_eq_left rfl, Finset.sum_eq_single 0]
          · rw [ite_eq_left rfl]
          · intro z _ hz
            rw [ite_eq_right fun h ↦ hz (congrArg Prod.fst h)]
          · simp
        · rw [ite_eq_right hq]
          exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun h ↦ hq (congrArg Prod.snd h)
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have h4 := card_common_link_three (L := L) (by omega) q (0, q')
        convert congrArg (Nat.cast (R := ℝ)) h4
    rw [h3, hw]
    split_ifs <;> push_cast <;> ring
  rw [← h2, restMatrix, Matrix.of_apply, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ ↦ h1 z).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le (by norm_num) 0) (by positivity)

/-- The matrix at the momentum zero is Hermitian. -/
theorem IsLinkBasis.IsGlueballBand.isHermitian_restMatrix
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) : (restMatrix t).IsHermitian := by
  ext q q'
  rw [Matrix.conjTranspose_apply]
  change star (∑ z, t (z, q') (0, q)) = ∑ z, t (z, q) (0, q')
  rw [star_sum, ← Equiv.sum_comp (Equiv.neg (Fin 3 → ZMod L))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h1 := h.shift_matrix z (-z, q') (0, q)
  have h2 : plaquetteShift z ((-z, q') : PlaquetteIndex L 3) = (0, q') :=
    Prod.ext (neg_add_cancel z) rfl
  have h3 : plaquetteShift z ((0, q) : PlaquetteIndex L 3) = (z, q) := Prod.ext (zero_add z) rfl
  rw [h2, h3] at h1
  rw [Equiv.neg_apply, ← h1]
  exact h.isHermitian.apply _ _

/-- The three states of one glueball at rest, from the eigenvectors of the matrix. -/
private theorem IsLinkBasis.IsGlueballBand.exists_rest_states_aux (hL : 5 ≤ L) (ha : 0 < a)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ (w : CubicDirections → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ) (e : CubicDirections → ℝ)
      (i₀ : CubicDirections), Orthonormal ℂ w ∧
      (∀ i, w i ∈ Submodule.span ℂ (Set.range Φ)) ∧
      (∀ v i, relabelL2 (torusLinkShift v) (w i) = lam v • w i) ∧
      (∀ i x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * w i x + (∑ p : PlaquetteIndex L 3,
        hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (w i) x = e i * w i x) ∧
      |e i₀ - (E 0 + 3 * a - 71 / 105 * ((2 * β.re) ^ 2 / a))| ≤
        15 * (K * (θ ^ 3 / a ^ 2) * distanceSum 3 (1 / 4)) ∧
      ∀ i ≠ i₀, |e i - (E 0 + 3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a))| ≤
        15 * (K * (θ ^ 3 / a ^ 2) * distanceSum 3 (1 / 4)) := by
  classical
  have hA := h.isHermitian_restMatrix
  have hD : 0 ≤ distanceSum 3 (1 / 4) := tsum_nonneg fun r ↦ by positivity
  obtain ⟨i₀, h1, h2⟩ := exists_eigenvalues_near hA (c := 4 / 21 * ((2 * β.re) ^ 2 / a))
    (by positivity) (by positivity) (h.norm_restMatrix_sub_le hL hK hθ)
  rw [card_cubicDirections] at h1 h2
  have h3 : ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 2) = 15 := by norm_num
  rw [h3] at h1 h2
  -- the plane waves with the momentum zero
  set N : ℕ := Fintype.card (Fin 3 → ZMod L) with hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  set W : CubicDirections → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ := fun q ↦ ∑ y, Φ (y, q) with hW
  have hWo : ∀ q q', ⟪W q, W q'⟫_ℂ = if q = q' then (N : ℂ) else 0 := fun q q' ↦ by
    have h4 := inner_planeWave h.basis_orthonormal (1 : AddChar (Fin 3 → ZMod L) ℂ) 1 q q'
    simpa only [_root_.one_apply, one_smul, true_and] using h4
  have hWe : ∀ q' x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * W q' x + (∑ p : PlaquetteIndex L 3,
      hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (W q') x =
        ∑ q, restMatrix t q q' * W q x := fun q' x ↦ by
    have h4 := LGT.energy_planeWave (d := fun x : (Fin 3 → ZMod L) × Fin 3 → κ ↦ ∑ e, a * ev (x e))
      (Φ := Φ) (t := t) h.basis_eigen (fun v x q y q' ↦ h.shift_matrix v (x, q) (y, q')) 1 q' x
    simp only [_root_.one_apply, one_smul, one_mul] at h4
    exact h4
  set r : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) with hr
  have hrr : starRingEnd ℂ r * r * N = 1 := by
    rw [hr, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN0.le]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hN0.ne')
  set v : CubicDirections → CubicDirections → ℂ := fun i ↦ (hA.eigenvectorBasis i).ofLp with hv
  have hvo : ∀ i j, ∑ q, starRingEnd ℂ (v i q) * v j q = if i = j then 1 else 0 := fun i j ↦ by
    have h4 := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal i j
    rw [← h4, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm]
  have hvA : ∀ i q, ∑ q', restMatrix t q q' * v i q' = hA.eigenvalues i * v i q := fun i q ↦ by
    have h4 := congrFun (hA.mulVec_eigenvectorBasis i) q
    exact h4
  refine ⟨fun i ↦ r • ∑ q, v i q • W q, hA.eigenvalues, i₀, ?_, ?_, ?_, ?_, ?_, h2⟩
  · refine orthonormal_iff_ite.2 fun i j ↦ ?_
    rw [inner_smul_left, inner_smul_right, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, hWo, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h4 : ∑ q, starRingEnd ℂ (v i q) * (v j q * N) = (if i = j then 1 else 0) * N := by
      rw [← hvo, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ (mul_assoc _ _ _).symm
    rw [h4]
    split_ifs
    · rw [one_mul, ← mul_assoc, hrr]
    · simp
  · exact fun i ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun y _ ↦ Submodule.subset_span (Set.mem_range_self _)))
  · intro u i
    have h4 : ∀ q, relabelL2 (torusLinkShift u) (W q) = lam u • W q := fun q ↦ by
      rw [hW, map_sum, Finset.smul_sum,
        ← Equiv.sum_comp (Equiv.addRight u) fun y ↦ lam u • Φ (y, q)]
      exact Finset.sum_congr rfl fun y _ ↦ h.shift_basis u (y, q)
    dsimp only
    rw [map_smul, map_sum, smul_comm (lam u)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, h4, smul_comm]
  · intro i x
    have h4 : ∀ f : CubicDirections → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ,
        (r • ∑ q, v i q • f q) x = r * ∑ q, v i q * f q x := fun f ↦ by
      change r * (∑ q, v i q • f q) x = _
      rw [lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h5 := hWe
    generalize (∑ p : PlaquetteIndex L 3,
      hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) = M at h5 ⊢
    have h6 : M (r • ∑ q, v i q • W q) = r • ∑ q, v i q • M (W q) := by
      rw [map_smul, map_sum]
      simp_rw [map_smul]
    rw [h6, h4, h4]
    calc _ = r * ∑ q', v i q' * (((∑ e, a * ev (x e) : ℝ) : ℂ) * W q' x + M (W q') x) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [mul_add, mul_left_comm, Finset.mul_sum]
          congr 2
          exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = r * ∑ q, (∑ q', restMatrix t q q' * v i q') * W q x := by
          congr 1
          simp_rw [h5, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ by ring
      _ = _ := by
          simp_rw [hvA, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
  · refine (le_of_eq (congrArg abs ?_)).trans h1
    push_cast
    ring

/-- **The three states of one glueball at rest** in three dimensions, with their energies to the
second order. -/
theorem IsLinkBasis.IsGlueballBand.exists_rest_states (hL : 5 ≤ L) (ha : 0 < a) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ (w : CubicDirections → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ) (e : CubicDirections → ℝ)
      (i₀ : CubicDirections), Orthonormal ℂ w ∧
      (∀ i, w i ∈ Submodule.span ℂ (Set.range Φ)) ∧
      (∀ v i, relabelL2 (torusLinkShift v) (w i) = lam v • w i) ∧
      (∀ i x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * w i x + (∑ p : PlaquetteIndex L 3,
        hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (w i) x = e i * w i x) ∧
      (∀ i, ∃ j : Fin m, e i = E j.succ) ∧
      |e i₀ - (E 0 + 3 * a - 71 / 105 * ((2 * β.re) ^ 2 / a))| ≤
        15 * (K * (θ ^ 3 / a ^ 2) * distanceSum 3 (1 / 4)) ∧
      ∀ i ≠ i₀, |e i - (E 0 + 3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a))| ≤
        15 * (K * (θ ^ 3 / a ^ 2) * distanceSum 3 (1 / 4)) := by
  obtain ⟨w, e, i₀, h1, h2, h3, h4, h5, h6⟩ := h.exists_rest_states_aux hL ha hK hθ
  refine ⟨w, e, i₀, h1, h2, h3, h4, fun i ↦ ?_, h5, h6⟩
  obtain ⟨j, hj⟩ := exists_eq_of_mem_span (Ψ := fun j : Fin m ↦ Ψ j.succ)
    (E := fun j ↦ (E j.succ : ℂ)) (h.orthonormal.comp _ (Fin.succ_injective m))
    (fun j x ↦ h.eigen j.succ x) (w := w i) (h.span_eq ▸ h2 i)
    (fun h0 ↦ by simpa [h0] using h1.1 i) (h4 i)
  exact ⟨j, by exact_mod_cast hj⟩

end Band

/-- **The glueballs of `SU(2)` at rest in three dimensions.** There are an orthonormal basis `b` of
the functions of a link and constants `x₀, K, K', g > 0` with the following property. On the cubic
torus of period `L ≥ 5` let `β` be the coupling of all plaquettes, `0 < a`, `0 < θ ≤ x₀ a` and
`|β| ≤ θ`, and let `H = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)`. In the band of one glueball
(`LGT.YangMills.IsLinkBasis.IsGlueballBand`), with the ground state `Ψ_0` of the energy `E_0`, there
are three orthonormal eigenvectors `w_i` of `H` that the translations multiply by the same phases
`λ_v` as `Ψ_0`, so with the momentum zero. With `b₀ = 2 Re β`, their energies are, up to
`K' θ³ / a²`,

* `E_0 + 3 a - (71 / 105) b₀² / a`, once;
* `E_0 + 3 a - (11 / 105) b₀² / a`, twice. -/
theorem exists_glueball_rest_cubic
    [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 ≤ K' ∧ 0 < g ∧
      ∀ {L : ℕ} [NeZero L] {β : ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        m = Fintype.card (PlaquetteIndex L 3) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L 3 → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L 3) (PlaquetteIndex L 3) ℂ) (lam : (Fin 3 → ZMod L) → ℂ)
          (w : CubicDirections → ConfigL2 ((Fin 3 → ZMod L) × Fin 3) (Σ J, d J × d J))
          (e : CubicDirections → ℝ) (i₀ : CubicDirections),
          hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧ Orthonormal ℂ w ∧
          (∀ i, w i ∈ Submodule.span ℂ (Set.range Φ)) ∧
          (∀ v i, relabelL2 (torusLinkShift v) (w i) = lam v • w i) ∧
          (∀ i x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w i x + (∑ p : PlaquetteIndex L 3,
            hb.magneticOperator β (hypercubicSquares L 3 p).2.steps) (w i) x = e i * w i x) ∧
          (∀ i, ∃ j : Fin m, e i = E j.succ) ∧
          |e i₀ - (E 0 + 3 * a - 71 / 105 * ((2 * β.re) ^ 2 / a))| ≤ K' * (θ ^ 3 / a ^ 2) ∧
          ∀ i ≠ i₀, |e i - (E 0 + 3 * a - 11 / 105 * ((2 * β.re) ^ 2 / a))| ≤
            K' * (θ ^ 3 / a ^ 2) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT 3
  have hD : 0 ≤ distanceSum 3 (1 / 4) := tsum_nonneg fun r ↦ by positivity
  refine ⟨b, C, o, hb, hR, x₀, K, 15 * (K * distanceSum 3 (1 / 4)), g, hx₀, hK, by positivity, hg,
    ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) hm
  obtain ⟨w, e, i₀, h1, h2, h3, h4, h5, h6, h7⟩ := h.exists_rest_states hL ha hK.le hθ.le
  have h8 : 15 * (K * (θ ^ 3 / a ^ 2) * distanceSum 3 (1 / 4)) =
      15 * (K * distanceSum 3 (1 / 4)) * (θ ^ 3 / a ^ 2) := by ring
  rw [h8] at h6 h7
  exact ⟨Ψ, E, Φ, t, lam, w, e, i₀, h, h1, h2, h3, h4, h5, h6, h7⟩

end YangMills

end LGT

end
