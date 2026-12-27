/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMass
import LGTLean.Gauge.Lattices.HypercubicNeighbourForm
import LGTLean.Reduction.BlochMinimum

/-!
# The least energy of a glueball of `SU(2)` is that at rest

In every dimension `D ≥ 2`, for one coupling `β` of all plaquettes and if `θ³ / a²` is small
compared with `(Re β)² / a`, the state with the least energy of one glueball has exactly the
momentum zero. On the torus the matrix `ε(k)` of the band satisfies

`Re ⟨v, ε(k) v⟩ ≥ (e + c ∑_μ (1 - cos k_μ)) |v|²`, `c = c₀ (2 Re β)² / a`,

where `e` is the eigenvalue of `ε(0)` for the vector with equal components
(`LGT.YangMills.IsLinkBasis.IsGlueballBand.exists_form_ge`). In infinite volume the mass gap `m` is
an eigenvalue of `M(0)`, and all eigenvalues of `M(k)` are at least
`m + c ∑_μ (1 - cos k_μ)` (`LGT.YangMills.exists_mass_gap_at_rest`).

*Proof.* The permutations of the axes act transitively on the pairs of directions, and the hopping
matrix `t` is invariant under them, under the translations and under the transposition, and real. So
all its rows have the same sum `e`, and `Re ⟨v, ε(k) v⟩ - e |v|²` is
`- ½ ∑ t_{(z, q), (0, q')} |v_q - χ(-z) v_{q'}|²` (`LGT.re_form_eq_sub`). For plaquettes with a
common link `- t` is `(2 Re β)² / (21 a)`, which gives a positive form
(`LGT.sum_le_neighbourForm`), and the other elements are of the third order and decay exponentially
(`LGT.sum_exp_mul_norm_sub_sq_le`).
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The permutations of the axes act transitively on the pairs of directions. -/
theorem exists_axisPair_eq {D : ℕ} (q q' : Directions D) :
    ∃ σ : Equiv.Perm (Fin D), axisPair σ q = q' := by
  obtain ⟨⟨μ, ν⟩, h⟩ := q
  obtain ⟨⟨μ', ν'⟩, h'⟩ := q'
  dsimp only at h h'
  set σ₁ := Equiv.swap μ μ' with hσ₁
  have h1 : σ₁ μ = μ' := Equiv.swap_apply_left _ _
  have h2 : μ' ≠ σ₁ ν := fun h3 ↦ h.ne (σ₁.injective (h1.trans h3))
  refine ⟨σ₁.trans (Equiv.swap (σ₁ ν) ν'), ?_⟩
  have h3 : (σ₁.trans (Equiv.swap (σ₁ ν) ν')) μ = μ' := by
    rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne h2 h'.ne]
  have h4 : (σ₁.trans (Equiv.swap (σ₁ ν) ν')) ν = ν' := by
    rw [Equiv.trans_apply, Equiv.swap_apply_left]
  simp only [axisPair, h3, h4, h', dite_true]

/-- The constant of the quadratic form of the neighbouring plaquettes. -/
def neighbourConstant (D : ℕ) : ℝ :=
  17 * D * Fintype.card (Directions D) + 4 * (Fintype.card (Directions D) : ℝ) ^ 2 + 1

theorem one_le_neighbourConstant (D : ℕ) : 1 ≤ neighbourConstant D :=
  le_add_of_nonneg_left (by positivity)

/-- The constant of the contribution of the third order. -/
def tailConstant (D : ℕ) : ℝ :=
  2 * distanceSum D (1 / 4) + 32 / (1 / 4) ^ 2 * D * Fintype.card (Directions D) *
    distanceSum D (1 / 4 / 2)

theorem tailConstant_nonneg (D : ℕ) : 0 ≤ tailConstant D := by
  have h : ∀ c : ℝ, 0 ≤ distanceSum D c := fun c ↦ tsum_nonneg fun r ↦ by positivity
  have h1 := h (1 / 4)
  have h2 := h (1 / 4 / 2)
  rw [tailConstant]
  positivity

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {D : ℕ} {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- **The rows and columns of the hopping matrix have the same sum.** -/
theorem IsLinkBasis.IsGlueballBand.exists_sum_eq
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ e : ℝ, (∀ q, ∑ z, ∑ q', (t (z, q) (0, q')).re = e) ∧
      ∀ q', ∑ z, ∑ q, (t (z, q) (0, q')).re = e := by
  rcases isEmpty_or_nonempty (Directions D) with h0 | ⟨⟨q₀⟩⟩
  · exact ⟨0, fun q ↦ (h0.false q).elim, fun q ↦ (h0.false q).elim⟩
  have h1 : ∀ q', ∑ z, ∑ q, (t (z, q) (0, q')).re = ∑ z, ∑ q, (t (z, q) (0, q₀)).re := fun q' ↦ by
    obtain ⟨σ, hσ⟩ := exists_axisPair_eq q₀ q'
    rw [← Fintype.sum_prod_type' fun z q ↦ (t (z, q) (0, q')).re,
      ← Fintype.sum_prod_type' fun z q ↦ (t (z, q) (0, q₀)).re,
      ← Equiv.sum_comp (axisPlaquettes L σ)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h2 := h.axis_matrix (fun _ _ ↦ rfl) σ p (0, q₀)
    have h3 : axisPlaquettes L σ (0, q₀) = (0, q') := Prod.ext rfl hσ
    rw [h3] at h2
    exact congrArg Complex.re h2
  refine ⟨_, fun q ↦ ?_, h1⟩
  rw [← h1 q, ← Equiv.sum_comp (Equiv.neg (Fin D → ZMod L))]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
  have h2 := h.shift_matrix z (-z, q) (0, q')
  have h3 : plaquetteShift z ((-z, q) : PlaquetteIndex L D) = (0, q) :=
    Prod.ext (neg_add_cancel z) rfl
  have h4 : plaquetteShift z ((0, q') : PlaquetteIndex L D) = (z, q') := Prod.ext (zero_add z) rfl
  rw [h3, h4] at h2
  rw [Equiv.neg_apply, ← h2, ← h.isHermitian.apply]
  exact Complex.conj_re _

/-- **The quadratic form of the band** as a sum of squares. -/
theorem IsLinkBasis.IsGlueballBand.exists_form_eq
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ e : ℝ, (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) = (e : ℂ) • (fun _ ↦ 1) ∧
      ∀ (χ : AddChar (Fin D → ZMod L) ℂ) (k : Fin D → ℝ),
        (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) → ∀ v : Directions D → ℂ,
          (∑ q, starRingEnd ℂ (v q) * (blochMatrix t (fun μ ↦ k μ) *ᵥ v) q).re =
            e * ∑ q, ‖v q‖ ^ 2 - 1 / 2 * ∑ z, ∑ q, ∑ q',
              (t (z, q) (0, q')).re * ‖v q - χ (-z) * v q'‖ ^ 2 := by
  obtain ⟨e, hrow, hcol⟩ := h.exists_sum_eq
  have hre : ∀ p q, ((t p q).re : ℂ) = t p q := fun p q ↦
    Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (h.im_eq_zero p q))
  refine ⟨e, ?_, fun χ k hk v ↦ ?_⟩
  · funext q
    change ∑ q', blochMatrix t (fun _ ↦ 0) q q' * 1 = (e : ℂ) * 1
    rw [mul_one, ← hrow q, Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [mul_one, blochMatrix_eq_of_addChar t (χ := 1) (fun μ ↦ by simp), Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hre, _root_.one_apply, one_mul]
  have h1 : ∀ q, (blochMatrix t (fun μ ↦ (k μ : ℂ)) *ᵥ v) q =
      ∑ q', (∑ z, χ (-z) * ((t (z, q) (0, q')).re : ℂ)) * v q' := fun q ↦ by
    change ∑ q', blochMatrix t (fun μ ↦ (k μ : ℂ)) q q' * v q' = _
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [blochMatrix_eq_of_addChar t hk]
    simp_rw [hre]
  simp_rw [h1]
  exact re_form_eq_sub hrow hcol (χ := fun z ↦ χ (-z)) (fun z ↦ AddChar.norm_apply _ _) v

/-- The hopping between different plaquettes is that of the neighbouring plaquettes, up to the third
order. -/
theorem IsLinkBasis.IsGlueballBand.abs_sum_hopping_add_le
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (χ : AddChar (Fin D → ZMod L) ℂ)
    (v : Directions D → ℂ) :
    |∑ z, ∑ q, ∑ q', (t (z, q) (0, q')).re * ‖v q - χ (-z) * v q'‖ ^ 2 +
        (2 * β.re) ^ 2 / (21 * a) * neighbourForm (fun z ↦ χ (-z)) v| ≤
      K * (θ ^ 3 / a ^ 2) * ∑ z, ∑ q, ∑ q',
        Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)) *
          ‖v q - χ (-z) * v q'‖ ^ 2 := by
  classical
  set w : ℝ := (2 * β.re) ^ 2 / (21 * a) with hw
  rw [neighbourForm]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q' _ ↦ ?_)
  by_cases hz : ((z, q) : PlaquetteIndex L D) = (0, q')
  · have h2 : z = 0 := congrArg Prod.fst hz
    have h3 : q = q' := congrArg Prod.snd hz
    have h4 : ¬IsNeighbour z q q' := fun h ↦ h.1 hz
    rw [ite_eq_right h4, h2, h3]
    simp
  have h2 := h.hopping (z, q) (0, q') hz
  dsimp only at h2
  rw [SimpleGraph.dist_comm, ← one_div_mul_eq_div (4 : ℝ)] at h2
  have h3 : |(t (z, q) (0, q')).re + if IsNeighbour z q q' then w else 0| ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)) := by
    have h4 := (Complex.abs_re_le_norm _).trans h2
    rw [Complex.sub_re] at h4
    have h5 : (if Disjoint (hypercubicSquares L D (z, q)).2.links
        (hypercubicSquares L D (0, q')).2.links then (0 : ℂ)
        else ((-(2 * β.re * (2 * β.re) / (21 * a)) : ℝ) : ℂ)).re =
          -(if IsNeighbour z q q' then w else 0) := by
      by_cases h6 : Disjoint (hypercubicSquares L D (z, q)).2.links
          (hypercubicSquares L D (0, q')).2.links
      · rw [ite_eq_left h6, ite_eq_right fun h : IsNeighbour z q q' ↦ h.2 h6, neg_zero,
          Complex.zero_re]
      · rw [ite_eq_right h6, ite_eq_left (show IsNeighbour z q q' from ⟨hz, h6⟩),
          Complex.ofReal_re, hw, sq]
    rwa [h5, sub_neg_eq_add] at h4
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v q - χ (-z) * v q'‖)
  rw [← abs_of_nonneg (sq_nonneg ‖v q - χ (-z) * v q'‖), ← abs_mul,
    abs_of_nonneg (sq_nonneg ‖v q - χ (-z) * v q'‖)] at h4
  refine (le_of_eq (congrArg abs ?_)).trans (h4.trans (le_of_eq (mul_assoc _ _ _)))
  split_ifs <;> ring

/-- **The energies of one glueball on the torus and that at rest.** The number `e` is the eigenvalue
of `ε(0)` for the vector with equal components. The form of `ε(k)` is at least
`e + c₀ x ∑_μ (1 - cos k_μ)`, and for this vector at most `e + C₀ x ∑_μ (1 - cos k_μ)`,
`x = (2 Re β)² / (21 a)`. -/
theorem IsLinkBasis.IsGlueballBand.exists_form_bounds (hL : 5 ≤ L) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hsm : 2 * neighbourConstant D * tailConstant D * (K * (θ ^ 3 / a ^ 2)) ≤
      (2 * β.re) ^ 2 / (21 * a)) (ha : 0 < a) :
    ∃ e : ℝ, (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) = (e : ℂ) • (fun _ ↦ 1) ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
        (∀ v : Directions D → ℂ, (e + (2 * β.re) ^ 2 / (21 * a) / (4 * neighbourConstant D) *
              ∑ μ, (1 - Real.cos (k μ))) * ∑ q, ‖v q‖ ^ 2 ≤
            (∑ q, starRingEnd ℂ (v q) * (blochMatrix t (fun μ ↦ k μ) *ᵥ v) q).re) ∧
        (∑ q, (blochMatrix t (fun μ ↦ k μ) *ᵥ fun _ ↦ 1) q).re ≤
          (e + (2 * β.re) ^ 2 / (21 * a) * (tailConstant D + 1) * ∑ μ, (1 - Real.cos (k μ))) *
            Fintype.card (Directions D) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨e, he, H⟩ := h.exists_form_eq
  refine ⟨e, he, fun k ⟨χ, hk⟩ ↦ ?_⟩
  set w : ℝ := (2 * β.re) ^ 2 / (21 * a) with hw
  have hw0 : 0 ≤ w := by positivity
  set M : ℝ := K * (θ ^ 3 / a ^ 2) with hM
  have hM0 : 0 ≤ M := by positivity
  set C := neighbourConstant D with hC
  have hC0 : 1 ≤ C := one_le_neighbourConstant D
  set T := tailConstant D with hT
  have hT0 : 0 ≤ T := tailConstant_nonneg D
  set s := ∑ μ, (1 - Real.cos (k μ)) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)
  refine ⟨fun v ↦ ?_, ?_⟩
  · have htail := sum_exp_mul_norm_sub_sq_le hk (c := 1 / 4) (by norm_num) v
    have hhop := h.abs_sum_hopping_add_le χ v
    rw [H χ k hk v]
    set S := s * ∑ q, ‖v q‖ ^ 2 with hS
    set W := ∑ q, ∑ q', ‖v q - v q'‖ ^ 2 with hW
    set P := neighbourForm (fun z ↦ χ (-z)) v with hP
    set R := ∑ z, ∑ q, ∑ q', Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)) *
      ‖v q - χ (-z) * v q'‖ ^ 2 with hR
    change R ≤ T * (S + W) at htail
    have hP0 : 0 ≤ P := neighbourForm_nonneg _ _
    have hW0 : 0 ≤ W := by positivity
    have hPS : S + W ≤ C * P := by
      refine (sum_le_neighbourForm (χ := fun z ↦ χ (-z)) (k := k) (by simp)
        (fun z ↦ AddChar.norm_apply _ _) (fun μ ↦ ?_) v).trans ?_
      · rw [AddChar.map_neg_eq_conj, hk, Complex.conj_re, mul_comm, Complex.exp_ofReal_mul_I_re]
      · refine mul_le_mul_of_nonneg_right ?_ hP0
        rw [hC, neighbourConstant]
        linarith
    have hsum := (abs_le.1 hhop).2
    have h2 : M * R ≤ w / 2 * P := by
      have h3 := mul_le_mul_of_nonneg_left (htail.trans (mul_le_mul_of_nonneg_left hPS hT0)) hM0
      have h4 := mul_le_mul_of_nonneg_right hsm hP0
      linarith
    have h3 : w / (4 * C) * S ≤ w / 4 * P := by
      have h4 : S ≤ C * P := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ w / (4 * C))
      refine h5.trans (le_of_eq ?_)
      field_simp
    rw [add_mul, mul_assoc]
    linarith
  · set n : ℝ := (Fintype.card (Directions D) : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have htail := sum_exp_mul_norm_sub_sq_le hk (c := 1 / 4) (by norm_num)
      fun _ : Directions D ↦ 1
    have hhop := h.abs_sum_hopping_add_le χ fun _ ↦ 1
    have h1 := H χ k hk fun _ ↦ 1
    simp_rw [map_one, one_mul] at h1
    rw [h1]
    set P := neighbourForm (fun z ↦ χ (-z)) fun _ : Directions D ↦ 1 with hP
    set R := ∑ z, ∑ q : Directions D, ∑ q' : Directions D,
      Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)) *
        ‖(1 : ℂ) - χ (-z) * 1‖ ^ 2 with hR
    have hV : ∑ _q : Directions D, ‖(1 : ℂ)‖ ^ 2 = n := by simp [hn]
    have hW : ∑ _q : Directions D, ∑ _q' : Directions D, ‖(1 : ℂ) - 1‖ ^ 2 = 0 := by simp
    rw [hV, hW, add_zero] at htail
    change R ≤ T * (s * n) at htail
    have hPR : P ≤ 2 * R := by
      rw [hP, hR, neighbourForm]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum
        fun q' _ ↦ ?_
      split_ifs with h2
      · rw [← mul_assoc]
        refine le_mul_of_one_le_left (sq_nonneg _) ?_
        have h3 : ((hypercubicNeighbours L D).dist 0 z : ℝ) ≤ 2 := by exact_mod_cast h2.dist_le
        have h4 := Real.add_one_le_exp (-(1 / 4 * ((hypercubicNeighbours L D).dist 0 z : ℝ)))
        linarith
      · positivity
    have hsum := (abs_le.1 hhop).1
    have hMT : M * T ≤ w / 2 := by
      have h2 := mul_le_mul_of_nonneg_right hC0 (mul_nonneg hT0 hM0)
      linarith
    have h2 := mul_le_mul_of_nonneg_left htail hM0
    have h3 := mul_le_mul_of_nonneg_left (hPR.trans (mul_le_mul_of_nonneg_left htail two_pos.le))
      hw0
    have h4 := mul_le_mul_of_nonneg_right hMT (mul_nonneg hs0 hn0)
    have h5 := mul_nonneg hw0 (mul_nonneg hs0 hn0)
    rw [hV, add_mul]
    linarith

end Band

end YangMills

end LGT

end
