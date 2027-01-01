/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PoissonWordOmission
import QICLean.ManyBody.PoissonWord.LocalConstraintProducts

/-!
# Omission and truncation of distant channels for sites of different dimensions

QICLean states the bounds for words of root channels for sites with `q` states each. The number `q`
does not occur in the bounds, and therefore they hold for sites with `q v` states, `v` the site.

*Reduction.* Let `Q` be the product of all `q v`. The space of `Q` states is the product of the
spaces of `q v` and of `Q / q v` states, and `A ↦ A ⊗ 1` (`ManyBody.padOperator`) carries the
operators of the given sites to those of sites with `Q` states each. It preserves products, the
order, square roots and supports, does not increase the norm, and commutes with the normalized
partial traces (`ManyBody.regionExpectation_padOperator`). Hence the uniform statement applies to
the operators `k_i ⊗ 1` and to the vector `Ω ⊗ η`, `η` a unit product vector. The size of `Q` is
irrelevant. The reduction does not apply to bounds that contain `log q`.

* `ManyBody.domainConstraintWord_omission_of_growth_sites`: the omission bound.
* `ManyBody.domainConstraintWord_truncation_sites`: the truncation bound, proved directly, with a
  bound for the number of labels at the sites near `S` only.

These statements mention no gauge theory and belong in QICLean.
-/

open QuantumCircuit SpectralFilter Matrix MeasureTheory
open scoped BigOperators Kronecker ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder
  ComplexOrder

namespace ManyBody

section Pad

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X β γ : ι → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
  [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]

/-- Splitting every site into two factors. -/
def splitSites (e : ∀ v, X v ≃ β v × γ v) : (∀ v, X v) ≃ (∀ v, β v) × (∀ v, γ v) :=
  (Equiv.piCongrRight e).trans (Equiv.arrowProdEquivProdArrow ι β γ)

/-- The operator `A ⊗ 1` on the split sites. -/
def padOperator (e : ∀ v, X v ≃ β v × γ v) (A : Matrix (∀ v, β v) (∀ v, β v) ℂ) :
    Matrix (∀ v, X v) (∀ v, X v) ℂ :=
  (A ⊗ₖ (1 : Matrix (∀ v, γ v) (∀ v, γ v) ℂ)).submatrix (splitSites e) (splitSites e)

variable (e : ∀ v, X v ≃ β v × γ v)

theorem padOperator_apply (A : Matrix (∀ v, β v) (∀ v, β v) ℂ) (σ τ : ∀ v, X v) :
    padOperator e A σ τ = A (fun v ↦ (e v (σ v)).1) (fun v ↦ (e v (τ v)).1) *
      if ∀ v, (e v (σ v)).2 = (e v (τ v)).2 then 1 else 0 := by
  simp only [padOperator, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, ← funext_iff]
  rfl

theorem padOperator_mul (A B : Matrix (∀ v, β v) (∀ v, β v) ℂ) :
    padOperator e (A * B) = padOperator e A * padOperator e B := by
  simp only [padOperator]
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

theorem padOperator_one : padOperator e 1 = 1 := by
  simp [padOperator]

theorem padOperator_sub (A B : Matrix (∀ v, β v) (∀ v, β v) ℂ) :
    padOperator e (A - B) = padOperator e A - padOperator e B := by
  ext σ τ
  simp only [padOperator_apply, Matrix.sub_apply, sub_mul]

theorem padOperator_nonneg {A : Matrix (∀ v, β v) (∀ v, β v) ℂ} (hA : 0 ≤ A) :
    0 ≤ padOperator e A :=
  Matrix.nonneg_iff_posSemidef.2
    (((Matrix.nonneg_iff_posSemidef.1 hA).kronecker PosSemidef.one).submatrix _)

theorem padOperator_le_one {A : Matrix (∀ v, β v) (∀ v, β v) ℂ} (hA : A ≤ 1) :
    padOperator e A ≤ 1 := by
  rw [← sub_nonneg, ← padOperator_one e, ← padOperator_sub]
  exact padOperator_nonneg e (sub_nonneg.2 hA)

theorem norm_padOperator_le (A : Matrix (∀ v, β v) (∀ v, β v) ℂ) :
    ‖padOperator e A‖ ≤ ‖A‖ :=
  (Matrix.norm_submatrix_equiv_le _ _).trans (l2_opNorm_kronecker_one_le _)

theorem sqrt_padOperator {A : Matrix (∀ v, β v) (∀ v, β v) ℂ} (hA : 0 ≤ A) :
    CFC.sqrt (padOperator e A) = padOperator e (CFC.sqrt A) := by
  refine CFC.sqrt_unique ?_ (padOperator_nonneg e (CFC.sqrt_nonneg A))
  rw [← padOperator_mul, CFC.sqrt_mul_sqrt_self A hA]

theorem padOperator_mem_supportedOperators {K : Finset ι}
    {A : Matrix (∀ v, β v) (∀ v, β v) ℂ} (hA : A ∈ supportedOperators β K) :
    padOperator e A ∈ supportedOperators X K := by
  change IsSupportedOn A K at hA
  change IsSupportedOn (padOperator e A) K
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [padOperator_apply]
    by_cases h : ∀ v, (e v (σ v)).2 = (e v (τ v)).2
    · rw [hA.1 _ _ ⟨v, hv, fun h' ↦ hne ((e v).injective (Prod.ext h' (h v)))⟩, zero_mul]
    · rw [ite_eq_right h, mul_zero]
  · rw [padOperator_apply, padOperator_apply, hA.2 _ _ (fun v ↦ (e v (σ' v)).1)
      (fun v ↦ (e v (τ' v)).1) (fun v hv ↦ by rw [h1 v hv]) (fun v hv ↦ by rw [h2 v hv])
      (fun v hv ↦ by rw [h3 v hv]) (fun v hv ↦ by rw [h4 v hv])]
    congr 1
    refine if_congr (forall_congr' fun v ↦ ?_) rfl rfl
    by_cases hv : v ∈ K
    · rw [h1 v hv, h2 v hv]
    · rw [h3 v hv, h4 v hv]; simp

/-- **The normalized partial trace of `A ⊗ 1`.** -/
theorem regionExpectation_padOperator [∀ v, Nonempty (γ v)] (K : Finset ι)
    (A : Matrix (∀ v, β v) (∀ v, β v) ℂ) :
    regionExpectation K (padOperator e A) = padOperator e (regionExpectation K A) := by
  classical
  ext σ τ
  let e' : ComplConfig X K ≃ ComplConfig β K × ComplConfig γ K :=
    (Equiv.piCongrRight fun v : {v // v ∉ K} ↦ e v).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hc : (Fintype.card (ComplConfig X K) : ℂ) =
      Fintype.card (ComplConfig β K) * Fintype.card (ComplConfig γ K) := by
    rw [Fintype.card_congr e', Fintype.card_prod, Nat.cast_mul]
  have hγ : (Fintype.card (ComplConfig γ K) : ℂ) ≠ 0 := by
    have : Nonempty (ComplConfig γ K) := ⟨fun v ↦ Classical.arbitrary _⟩
    exact_mod_cast Fintype.card_ne_zero
  have hglue (ρ : ∀ v, X v) (y : ComplConfig X K) :
      (fun v ↦ (e v ((cutEquiv X K).symm ((cutEquiv X K ρ).1, y) v)).1) =
        (cutEquiv β K).symm ((cutEquiv β K fun v ↦ (e v (ρ v)).1).1, (e' y).1) := by
    funext v
    by_cases hv : v ∈ K
    · rw [cutEquiv_symm_apply_mem _ _ hv, cutEquiv_symm_apply_mem _ _ hv]; rfl
    · rw [cutEquiv_symm_apply_not_mem _ _ hv, cutEquiv_symm_apply_not_mem _ _ hv]; rfl
  rw [regionExpectation_apply, padOperator_apply, regionExpectation_apply]
  by_cases h2 : ∀ v, (e v (σ v)).2 = (e v (τ v)).2
  · have hiff : (∀ v ∉ K, σ v = τ v) ↔ ∀ v ∉ K, (e v (σ v)).1 = (e v (τ v)).1 :=
      forall₂_congr fun v _ ↦ ⟨fun h ↦ by rw [h],
        fun h ↦ (e v).injective (Prod.ext h (h2 v))⟩
    by_cases h1 : ∀ v ∉ K, σ v = τ v
    · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1), ite_eq_left h2, mul_one]
      have hone (y : ComplConfig X K) :
          ∀ v, (e v ((cutEquiv X K).symm ((cutEquiv X K σ).1, y) v)).2 =
            (e v ((cutEquiv X K).symm ((cutEquiv X K τ).1, y) v)).2 := fun v ↦ by
        by_cases hv : v ∈ K
        · rw [cutEquiv_symm_apply_mem _ _ hv, cutEquiv_symm_apply_mem _ _ hv]; exact h2 v
        · rw [cutEquiv_symm_apply_not_mem _ _ hv, cutEquiv_symm_apply_not_mem _ _ hv]
      simp only [padOperator_apply, hone, hglue, implies_true, ite_true, mul_one]
      rw [Fintype.sum_equiv e' _ (fun p ↦ A
        ((cutEquiv β K).symm ((cutEquiv β K fun v ↦ (e v (σ v)).1).1, p.1))
        ((cutEquiv β K).symm ((cutEquiv β K fun v ↦ (e v (τ v)).1).1, p.1))) fun _ ↦ rfl,
        Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, hc]
      field_simp
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.2 h1), mul_zero, mul_zero, zero_mul]
  · rw [ite_eq_right h2, mul_zero]
    by_cases h1 : ∀ v ∉ K, σ v = τ v
    · rw [ite_eq_left h1, Finset.sum_eq_zero, mul_zero]
      intro y _
      rw [padOperator_apply, ite_eq_right, mul_zero]
      intro h
      refine h2 fun v ↦ ?_
      by_cases hv : v ∈ K
      · have := h v
        rwa [cutEquiv_symm_apply_mem _ _ hv, cutEquiv_symm_apply_mem _ _ hv] at this
      · rw [h1 v hv]
    · rw [ite_eq_right h1, mul_zero]

end Pad

set_option linter.unusedFintypeInType false in
/-- `(N ⊗ 1)(u ⊗ η) = (N u) ⊗ η`, in the coordinates of an equivalence `G`. -/
theorem kronecker_one_submatrix_mulVec {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq p] (G : m ≃ n × p) (N : Matrix n n ℂ) (u : n → ℂ) (η : p → ℂ) :
    (N ⊗ₖ (1 : Matrix p p ℂ)).submatrix G G *ᵥ (fun x ↦ u (G x).1 * η (G x).2) =
      fun x ↦ (N *ᵥ u) (G x).1 * η (G x).2 := by
  have h : (fun x ↦ u (G x).1 * η (G x).2) = (fun z : n × p ↦ u z.1 * η z.2) ∘ G := rfl
  rw [h, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  funext x
  simp only [Function.comp_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (G x).2 (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]; ring

theorem norm_toLp_mul_comp {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (G : m ≃ n × p) (u : n → ℂ) {η : p → ℂ} (hη : ‖WithLp.toLp 2 η‖ = 1) :
    ‖WithLp.toLp 2 (fun x ↦ u (G x).1 * η (G x).2)‖ = ‖WithLp.toLp 2 u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have h1 : ∑ j, ‖η j‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) hη
    simpa [EuclideanSpace.norm_sq_eq] using this
  have h2 := Fintype.sum_equiv G (fun x ↦ ‖u (G x).1 * η (G x).2‖ ^ 2)
    (fun z ↦ ‖u z.1 * η z.2‖ ^ 2) fun _ ↦ rfl
  simp only at h2 ⊢
  rw [h2, Fintype.sum_prod_type]
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, h1, mul_one]

section Spectator

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X β γ : ι → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
  [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
  (e : ∀ v, X v ≃ β v × γ v) {Aux : Type*} [Fintype Aux] [DecidableEq Aux]

/-- The split sites together with a spectator. -/
def splitSpectator (Aux : Type*) :
    (∀ v, X v) × Aux ≃ ((∀ v, β v) × Aux) × (∀ v, γ v) where
  toFun p := (((splitSites e p.1).1, p.2), (splitSites e p.1).2)
  invFun p := ((splitSites e).symm (p.1.1, p.2), p.1.2)
  left_inv p := by simp
  right_inv p := by simp

theorem padOperator_kronecker_one (M : Matrix (∀ v, β v) (∀ v, β v) ℂ) :
    padOperator e M ⊗ₖ (1 : Matrix Aux Aux ℂ) =
      ((M ⊗ₖ (1 : Matrix Aux Aux ℂ)) ⊗ₖ (1 : Matrix (∀ v, γ v) (∀ v, γ v) ℂ)).submatrix
        (splitSpectator e Aux) (splitSpectator e Aux) := by
  ext ⟨σ, x⟩ ⟨τ, y⟩
  simp only [padOperator, submatrix_apply, kroneckerMap_apply, splitSpectator, Equiv.coe_fn_mk]
  ring

theorem padOperator_list_prod (l : List (Matrix (∀ v, β v) (∀ v, β v) ℂ)) :
    (l.map (padOperator e)).prod = padOperator e l.prod := by
  induction l with
  | nil => simp [padOperator_one]
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, padOperator_mul]

end Spectator

/-- **Omission of distant events for sites of different dimensions.** The same bound as
`ManyBody.domainConstraintWord_omission_of_growth`: no dimension enters. -/
theorem domainConstraintWord_omission_of_growth_sites {C μ ν c α : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (hν : 0 ≤ ν) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) [∀ v, NeZero (q v)] (κ : Type*) [Fintype κ]
      (a : κ → ↥Λ) (k : κ → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ),
      (∀ i, 0 ≤ k i) → (∀ i, k i ≤ 1) →
      (∀ i (l : ℕ), ‖k i - regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (k i)‖ ≤
        C * Real.exp (-(c * (l : ℝ) ^ α))) →
      ∀ (S : Finset ↥Λ) (r : ℕ),
      (∀ x ∈ graphNeighborhood (planeDomainGraph Λ) S r,
        ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ) →
      (∀ x, ∀ s ∈ S, (planeDomainGraph Λ).Reachable x s →
        ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤
          ν * Real.exp (min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2 *
            ((planeDomainGraph Λ).dist x s : ℝ) ^ α)) →
      ∀ (Ω : EuclideanSpace ℂ (∀ v, Fin (q v))), ‖Ω‖ = 1 → (∀ i, k i *ᵥ WithLp.ofLp Ω = 0) →
      ∀ (Aux : Type*) [Fintype Aux] [DecidableEq Aux]
        (B : Matrix ((∀ v, Fin (q v)) × Aux) ((∀ v, Fin (q v)) × Aux) ℂ),
        (∀ x y : Aux, (Matrix.of fun σ τ => B (σ, x) (τ, y)) ∈
          supportedOperators (fun v ↦ Fin (q v)) S) →
        ∀ (ξ : Aux → ℂ), ‖WithLp.toLp 2 ξ‖ = 1 → ∀ t : ℝ≥0,
          let P := fun i : κ => a i ∈ graphNeighborhood (planeDomainGraph Λ) S r
          let D := fun u : List κ =>
            ((u.reverse.map fun i => CFC.sqrt (1 - k i)).prod ⊗ₖ (1 : Matrix Aux Aux ℂ)) *ᵥ
              (B *ᵥ fun x => WithLp.ofLp Ω x.1 * ξ x.2)
          let F := fun w : PoissonWord.Word κ =>
            ‖WithLp.toLp 2 (D (List.ofFn w.2) -
              D ((List.ofFn w.2).filter fun i => decide (P i)))‖
          Integrable F (PoissonWord.measure κ t) ∧
          (∫ w, F w ∂PoissonWord.measure κ t) ≤
            growthOmissionPrefactor C 2 c α * ν * t * S.card * ‖B‖ *
              Real.exp (channelOmissionRate C 2 μ c α * t -
                growthOmissionExponent c α * (r : ℝ) ^ α) := by
  intro Λ q _ κ _ a k hk₀ hk₁ htail S r hμx hgrow Ω hΩ hkΩ Aux _ _ B hB ξ hξ t P D F
  classical
  -- all sites are padded to the common dimension `Q`
  set Q := ∏ v, q v with hQ
  have hdvd (v : ↥Λ) : q v * (Q / q v) = Q :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem q (Finset.mem_univ v))
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ NeZero.ne (q v)
  have : NeZero Q := ⟨hQ0⟩
  have hm (v : ↥Λ) : NeZero (Q / q v) := ⟨fun h ↦ hQ0 (by rw [← hdvd v, h, mul_zero])⟩
  let e (v : ↥Λ) : Fin Q ≃ Fin (q v) × Fin (Q / q v) :=
    (finCongr (hdvd v).symm).trans finProdFinEquiv.symm
  let η : (∀ v, Fin (Q / q v)) → ℂ := fun s ↦ if s = 0 then 1 else 0
  have hη : ‖WithLp.toLp 2 η‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [η, hb]) (by simp)]
    simp [η]
  let G := splitSpectator e Aux
  let B' : Matrix ((↥Λ → Fin Q) × Aux) ((↥Λ → Fin Q) × Aux) ℂ :=
    (B ⊗ₖ (1 : Matrix (∀ v, Fin (Q / q v)) (∀ v, Fin (Q / q v)) ℂ)).submatrix G G
  let Ω' : EuclideanSpace ℂ (↥Λ → Fin Q) :=
    WithLp.toLp 2 fun σ ↦ Ω (splitSites e σ).1 * η (splitSites e σ).2
  have hB'n : ‖B'‖ ≤ ‖B‖ :=
    (Matrix.norm_submatrix_equiv_le _ _).trans (l2_opNorm_kronecker_one_le _)
  have h := domainConstraintWord_omission_of_growth (α := α) hC hμ hν hc hα hα₁ (q := Q) Λ κ a
    (fun i ↦ padOperator e (k i)) (fun i ↦ padOperator_nonneg e (hk₀ i))
    (fun i ↦ padOperator_le_one e (hk₁ i))
    (fun i l ↦ by
      rw [regionExpectation_padOperator, ← padOperator_sub]
      exact (norm_padOperator_le e _).trans (htail i l))
    S r hμx hgrow Ω' ((norm_toLp_mul_comp (splitSites e) _ hη).trans hΩ)
    (fun i ↦ by
      refine (kronecker_one_submatrix_mulVec (splitSites e) (k i) (WithLp.ofLp Ω) η).trans ?_
      rw [hkΩ i]; funext x; simp)
    Aux B' (fun x y ↦ by
      have := padOperator_mem_supportedOperators e (hB x y)
      convert this using 1
      ext σ τ
      simp only [B', G, padOperator, splitSpectator, submatrix_apply, kroneckerMap_apply,
        Matrix.of_apply, Equiv.coe_fn_mk]) ξ hξ t
  have hvec : (fun x : (↥Λ → Fin Q) × Aux ↦ WithLp.ofLp Ω' x.1 * ξ x.2) =
      fun x ↦ (fun z : (∀ v, Fin (q v)) × Aux ↦ WithLp.ofLp Ω z.1 * ξ z.2) (G x).1 *
        η (G x).2 := by
    funext x
    change WithLp.ofLp Ω (splitSites e x.1).1 * η (splitSites e x.1).2 * ξ x.2 =
      WithLp.ofLp Ω (splitSites e x.1).1 * ξ x.2 * η (splitSites e x.1).2
    ring
  have hD (u : List κ) :
      ((u.reverse.map fun i ↦ CFC.sqrt (1 - padOperator e (k i))).prod ⊗ₖ
          (1 : Matrix Aux Aux ℂ)) *ᵥ (B' *ᵥ fun x ↦ WithLp.ofLp Ω' x.1 * ξ x.2) =
        fun x ↦ D u (G x).1 * η (G x).2 := by
    have h1 : (u.reverse.map fun i ↦ CFC.sqrt (1 - padOperator e (k i))) =
        (u.reverse.map fun i ↦ CFC.sqrt (1 - k i)).map (padOperator e) := by
      rw [List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      rw [← padOperator_one e, ← padOperator_sub, sqrt_padOperator e (sub_nonneg.2 (hk₁ i))]
      rfl
    rw [h1, padOperator_list_prod, padOperator_kronecker_one, hvec,
      show B' *ᵥ _ = _ from kronecker_one_submatrix_mulVec G B
        (fun z : (∀ v, Fin (q v)) × Aux ↦ WithLp.ofLp Ω z.1 * ξ z.2) η]
    exact kronecker_one_submatrix_mulVec G _ _ η
  have hF (w : PoissonWord.Word κ) :
      ‖WithLp.toLp 2 (((((List.ofFn w.2).reverse.map fun i ↦
          CFC.sqrt (1 - padOperator e (k i))).prod ⊗ₖ (1 : Matrix Aux Aux ℂ)) *ᵥ
          (B' *ᵥ fun x ↦ WithLp.ofLp Ω' x.1 * ξ x.2)) -
        (((((List.ofFn w.2).filter fun i ↦ decide (P i)).reverse.map fun i ↦
          CFC.sqrt (1 - padOperator e (k i))).prod ⊗ₖ (1 : Matrix Aux Aux ℂ)) *ᵥ
          (B' *ᵥ fun x ↦ WithLp.ofLp Ω' x.1 * ξ x.2)))‖ = F w := by
    rw [hD, hD]
    refine Eq.trans (congrArg _ (congrArg _ ?_)) (norm_toLp_mul_comp G
      (D (List.ofFn w.2) - D ((List.ofFn w.2).filter fun i ↦ decide (P i))) hη)
    funext x
    simp only [Pi.sub_apply, sub_mul]
  obtain ⟨hi, hle⟩ := h
  refine ⟨(integrable_congr (Filter.Eventually.of_forall hF)).1 hi, ?_⟩
  rw [← integral_congr_ae (Filter.Eventually.of_forall hF)]
  refine hle.trans ?_
  have := growthOmissionPrefactor_nonneg C 2 c α
  gcongr

/-- The number of labels near `S`, with a bound for the labels at the sites near `S` only. -/
theorem card_filter_anchor_mem_graphNeighborhood_le_of_near {Λ : Finset (ℤ × ℤ)} {κ : Type*}
    [Fintype κ] (a : κ → ↥Λ) {μ : ℝ} (hμ : 0 ≤ μ) (S : Finset ↥Λ) (r : ℕ)
    (hfiber : ∀ x ∈ graphNeighborhood (planeDomainGraph Λ) S r,
      ((Finset.univ.filter fun i => a i = x).card : ℝ) ≤ μ) :
    ((Finset.univ.filter fun i => a i ∈ graphNeighborhood (planeDomainGraph Λ) S r).card : ℝ) ≤
      2 * μ * S.card * (1 + (r : ℝ)) ^ 2 := by
  classical
  let P := fun i ↦ a i ∈ graphNeighborhood (planeDomainGraph Λ) S r
  have h := card_filter_anchor_mem_graphNeighborhood_le (fun i : {i // P i} ↦ a i) hμ (fun x ↦ by
    by_cases hx : x ∈ graphNeighborhood (planeDomainGraph Λ) S r
    · exact (Nat.cast_le.2 (card_anchor_fiber_subtype_le a P x)).trans (hfiber x hx)
    · have h0 : (Finset.univ.filter fun i : {i // P i} => a i = x) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i _ hi ↦ hx (hi ▸ i.property)
      rw [h0, Finset.card_empty, Nat.cast_zero]
      exact hμ) S r
  refine le_trans (le_of_eq ?_) h
  have e : (Finset.univ.filter fun i : {i // P i} ↦
      a i ∈ graphNeighborhood (planeDomainGraph Λ) S r) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.property
  rw [e, Finset.card_univ, Fintype.card_subtype]

/-- **Truncation of the retained products for sites of different dimensions**, with a bound for the
number of labels at the sites within the distance `r` of `S` only. -/
theorem domainConstraintWord_truncation_sites {C μ c α : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ) :
    ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) (κ : Type*) [Fintype κ]
      (a : κ → ↥Λ) (k : κ → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ),
      (∀ i, 0 ≤ k i) → (∀ i, k i ≤ 1) →
      (∀ i (l : ℕ), ‖k i - regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (k i)‖ ≤
        C * Real.exp (-(c * (l : ℝ) ^ α))) →
      ∀ (S : Finset ↥Λ) (r : ℕ),
      (∀ x ∈ graphNeighborhood (planeDomainGraph Λ) S r,
        ((Finset.univ.filter fun i : κ => a i = x).card : ℝ) ≤ μ) →
      ∀ t : ℝ≥0,
      let P := fun i : κ => a i ∈ graphNeighborhood (planeDomainGraph Λ) S r
      let kr := fun i : {i // P i} =>
        regionExpectation (graphBall (planeDomainGraph Λ) (a i) r) (k i)
      let D := fun w : PoissonWord.Word κ =>
        contractionWord (fun i : {i // P i} => k i) (PoissonWord.partitionWords P w).1.1
          (PoissonWord.partitionWords P w).1.2
      let L := fun w : PoissonWord.Word κ =>
        contractionWord kr (PoissonWord.partitionWords P w).1.1
          (PoissonWord.partitionWords P w).1.2
      Integrable (fun w => ‖D w - L w‖) (PoissonWord.measure κ t) ∧
      (∫ w, ‖D w - L w‖ ∂PoissonWord.measure κ t) ≤
        constraintWordTruncationPrefactor μ C * t * S.card * (1 + (r : ℝ)) ^ 2 *
          Real.exp (-(c / 2 * (r : ℝ) ^ α)) ∧
      ∀ w, ‖L w‖ ≤ 1 ∧
        L w ∈ supportedOperators (fun v ↦ Fin (q v))
            (graphNeighborhood (planeDomainGraph Λ) S (2 * r) : Finset ↥Λ) := by
  unfold constraintWordTruncationPrefactor
  intro Λ q κ _ a k hk₀ hk₁ htail S r hfiber t P kr D L
  have hkr₀ (i : {i // P i}) : 0 ≤ kr i := Matrix.nonneg_iff_posSemidef.mpr
      (posSemidef_regionExpectation (Matrix.nonneg_iff_posSemidef.mp (hk₀ i)))
  have hkr₁ (i : {i // P i}) : kr i ≤ 1 := (regionExpectation_mono (hk₁ i)).trans_eq
      regionExpectation_one
  set ε := Real.sqrt C * Real.exp (-(c / 2 * (r : ℝ) ^ α)) with hε_def
  have hε (i : {i // P i}) : ‖CFC.sqrt (1 - k i) - CFC.sqrt (1 - kr i)‖ ≤ ε := by
    refine (norm_sqrt_one_sub_sub_le (hk₁ i) (hkr₁ i)).trans ?_
    calc Real.sqrt ‖k i - kr i‖ ≤ Real.sqrt (C * Real.exp (-(c * (r : ℝ) ^ α))) :=
          Real.sqrt_le_sqrt (htail i r)
      _ = ε := by
          rw [Real.sqrt_mul hC, ← Real.exp_half, hε_def]
          ring_nf
  have hmem (i : {i // P i}) : CFC.sqrt (1 - kr i) ∈ supportedOperators (fun v ↦ Fin (q v))
      (graphNeighborhood (planeDomainGraph Λ) S (2 * r) : Finset ↥Λ) :=
    supportedOperators_mono
      (by rw [two_mul]; exact_mod_cast graphBall_subset_graphNeighborhood_add i.property r)
      (sqrt_mem_supportedOperators
        (sub_mem (one_mem _) (regionExpectation_mem_supportedOperators _ (k i))))
  have hword : ∀ (m : ℕ) (u : Fin m → {i // P i}), contractionWord kr m u ∈
      supportedOperators (fun v ↦ Fin (q v))
        (graphNeighborhood (planeDomainGraph Λ) S (2 * r) : Finset ↥Λ) := by
    intro m
    induction m with
    | zero => intro u; rw [contractionWord_zero]; exact one_mem _
    | succ m ih => intro u; rw [contractionWord]; exact mul_mem (hmem _) (ih _)
  obtain ⟨hint, hle⟩ := integrable_and_integral_norm_contractionWord_retained_sub_le P
    (fun i : {i // P i} => k i) kr (fun i => hk₀ i) hkr₀ hε t
  refine ⟨hint, hle.trans ?_, fun w => ⟨norm_contractionWord_le_one kr hkr₀ _ _, hword _ _⟩⟩
  have hcardP : (Fintype.card {i // P i} : ℝ) ≤ 2 * μ * S.card * (1 + (r : ℝ)) ^ 2 := by
    rw [Fintype.card_subtype]
    exact card_filter_anchor_mem_graphNeighborhood_le_of_near a hμ S r hfiber
  have hε0 : 0 ≤ ε := by positivity
  calc ε * Fintype.card {i // P i} * t ≤ ε * (2 * μ * S.card * (1 + (r : ℝ)) ^ 2) * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardP hε0) t.property
    _ = _ := by rw [hε_def]; ring

end ManyBody
