/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.Symmetry
import QICLean.ManyBody.Entropy.Filter.Prefix

/-!
# Stationary filters in the algebra of a symmetry

The first step of the two-dimensional area law applies to the ground state `Ω` filters `K_j` on
nested regions `D_j` that maximize the norm of `K_{m-1} ⋯ K_0 Ω`. QICLean shows that each `K_j` then
commutes with the state on `D_j` of the result, and that its spectrum is clipped relative to the
spectrum of the state (`Entropy.exists_clipped_of_max_feasible`, `Entropy.forall_clipped_of_max`;
Lemma 3.2 of the area-law manuscript). This file proves the same for filters that maximize the norm
**among the filters that are invariant under an on-site symmetry** (`ManyBody.OnsiteSymmetry`).
The result `K_{m-1} ⋯ K_0 Ω` is then an invariant vector if `Ω` is, and a gap on the invariant
vectors can be applied to it. For the trivial symmetry the statements are those of QICLean.

*Proof.* The proof of QICLean tests the maximality with two families of filters.

* The conjugates `e^{tb} K e^{-tb}` with all skew-Hermitian `b`. The conclusion only uses
  `b = M - Mᴴ`, `M = K⁻¹ ρ K`, which is invariant since `K` and `ρ` are.
* A shift of weight between two eigenvectors common to `K` and `ρ`. Here the weight is shifted
  between two common eigenspaces, evenly over an orthonormal basis. The spectral projections of `K`
  and `ρ` are invariant.

The statements mention no gauge theory and belong in QICLean, where they contain those for all
filters.

## Main results

* `Entropy.commute_regionState_of_invariant_extr` — an invariant filter that maximizes or minimizes
  the norm among its conjugates by invariant unitary matrices commutes with the state.
* `Entropy.exists_clipped_of_max_invariant` — the spectrum of a maximizing invariant filter.
* `Entropy.forall_clipped_of_max_invariant` — the same for all filters of a nested product.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemma 3.2, as
  formalized in QICLean. The manuscript was not consulted for this file; the number is that recorded
  in QICLean. The invariant filters are the library's own.
-/

open Complex Matrix ManyBody
open scoped InnerProductSpace ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

namespace Entropy

section Diagonal

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The functional calculus of `W diag(d) W*`. -/
theorem cfc_conj_diagonal {W : Matrix m m ℂ} (hW : Wᴴ * W = 1) (d : m → ℝ) (g : ℝ → ℝ) :
    cfc g (W * diagonal (fun i ↦ (d i : ℂ)) * Wᴴ) =
      W * diagonal (fun i ↦ (g (d i) : ℂ)) * Wᴴ := by
  set Uu : unitary (Matrix m m ℂ) := ⟨W, by
    rw [Unitary.mem_iff, star_eq_conjTranspose]; exact ⟨hW, mul_eq_one_comm.mp hW⟩⟩
  have h := cfc_conj_unitary (A := diagonal (fun i ↦ (d i : ℂ)))
    (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)) g Uu
  simp only [Uu, star_eq_conjTranspose] at h
  rw [h, cfc_diagonal d g (Set.Finite.continuousOn (Set.finite_range d) g)]

theorem isHermitian_conj_diagonal (W : Matrix m m ℂ) (d : m → ℝ) :
    (W * diagonal (fun i ↦ (d i : ℂ)) * Wᴴ).IsHermitian := by
  refine isHermitian_mul_mul_conjTranspose W ?_
  exact isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)

theorem conj_diagonal_mul_conj_diagonal {W : Matrix m m ℂ} (hW : Wᴴ * W = 1) (c d : m → ℂ) :
    W * diagonal c * Wᴴ * (W * diagonal d * Wᴴ) = W * diagonal (fun i ↦ c i * d i) * Wᴴ := by
  rw [show W * diagonal c * Wᴴ * (W * diagonal d * Wᴴ) =
      W * (diagonal c * (Wᴴ * W) * diagonal d) * Wᴴ by simp only [Matrix.mul_assoc], hW,
    Matrix.mul_one, diagonal_mul_diagonal]

omit [DecidableEq m] in
/-- A matrix `M` is Hermitian if `Re tr (M (M - Mᴴ)) = 0`. -/
theorem isHermitian_of_re_trace_mul_sub_eq_zero {M : Matrix m m ℂ}
    (h : ((M * (M - Mᴴ)).trace).re = 0) : M.IsHermitian := by
  have h1 : (M - Mᴴ)ᴴ = -(M - Mᴴ) := by simp
  have h2 : (Mᴴ * (M - Mᴴ)).trace = -star ((M * (M - Mᴴ)).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul M, h1, Matrix.neg_mul, trace_neg, neg_neg,
      trace_mul_comm]
  have h3 : ((M - Mᴴ)ᴴ * (M - Mᴴ)).trace = 0 := by
    rw [h1, Matrix.neg_mul, trace_neg, Matrix.sub_mul, trace_sub, h2]
    apply Complex.ext <;> simp [h]
  exact (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 h3)).symm

end Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}
  {G : OnsiteSymmetry fun v ↦ Fin (n v)}

/-- **Functions of two commuting invariant matrices are invariant.** Let `W diag(k) W*` and
`W diag(q) W*` be invariant, and let `d` be constant where both `k` and `q` are. Then
`W diag(d) W*` is invariant. -/
theorem isInvariant_conj_diagonal {D : Finset V}
    {W : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ}
    (hW : Wᴴ * W = 1) {k q : RegionConfig (fun v ↦ Fin (n v)) D → ℝ}
    {d : RegionConfig (fun v ↦ Fin (n v)) D → ℂ}
    (hk : G.IsInvariant D (W * diagonal (fun i ↦ (k i : ℂ)) * Wᴴ))
    (hq : G.IsInvariant D (W * diagonal (fun i ↦ (q i : ℂ)) * Wᴴ))
    (hd : ∀ i j, k i = k j → q i = q j → d i = d j) :
    G.IsInvariant D (W * diagonal d * Wᴴ) := by
  classical
  -- the number of eigenvectors that `i` shares its eigenvalues with
  set c : RegionConfig (fun v ↦ Fin (n v)) D → ℕ := fun i ↦
    (Finset.univ.filter fun j ↦ k i = k j ∧ q i = q j).card
  have hc : ∀ i, (c i : ℂ) ≠ 0 := fun i ↦ by
    have : (Finset.univ.filter fun j ↦ k i = k j ∧ q i = q j).Nonempty := ⟨i, by simp⟩
    exact_mod_cast this.card_pos.ne'
  set E : RegionConfig (fun v ↦ Fin (n v)) D → Matrix _ _ ℂ := fun j ↦
    cfc (fun t ↦ if t = k j then (1 : ℝ) else 0) (W * diagonal (fun i ↦ (k i : ℂ)) * Wᴴ) *
      cfc (fun t ↦ if t = q j then (1 : ℝ) else 0) (W * diagonal (fun i ↦ (q i : ℂ)) * Wᴴ) with hE
  have h1 : W * diagonal d * Wᴴ = ∑ j, (d j / c j) • E j := by
    have h2 : ∀ j, (d j / c j) • E j = W * diagonal (fun i ↦
        if k i = k j ∧ q i = q j then d i / c i else 0) * Wᴴ := fun j ↦ by
      rw [hE]
      simp only
      rw [cfc_conj_diagonal hW, cfc_conj_diagonal hW, conj_diagonal_mul_conj_diagonal hW,
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3
      funext i
      by_cases h3 : k i = k j ∧ q i = q j
      · have h4 : c i = c j := by simp only [c, h3.1, h3.2]
        simp [h3.1, h3.2, hd i j h3.1 h3.2, h4]
      · rcases not_and_or.1 h3 with h4 | h4 <;> simp [h4]
    simp only [h2]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact (mul_div_cancel₀ _ (hc a)).symm
    · simp [diagonal_apply_ne _ hab]
  rw [h1]
  exact .sum _ fun j _ ↦ ((hk.cfc (isHermitian_conj_diagonal W k) _).mul
    (hq.cfc (isHermitian_conj_diagonal W q) _)).smul _

/-! ### Conjugation by unitary matrices -/

/-- **Stationarity of one invariant filter.** Let the invariant filter `K > 0` on `D` maximize or
minimize `‖A (K ⊗ 1) C w‖` among its conjugates by invariant unitary matrices, where `A` is the
product of a descending chain for the output `ψ = A (K ⊗ 1) C w` whose regions contain `D`, and let
`ψ` be invariant. Then `K` commutes with the state of `ψ` on `D`. -/
theorem commute_regionState_of_invariant_extr {D : Finset V}
    {K : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ}
    (hK : K.PosDef) (hKG : G.IsInvariant D K)
    {outer : List (RegionFilter (fun v ↦ Fin (n v)))} (C : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (w : EuclideanSpace ℂ (∀ v, Fin (n v))) (σ₀ : ∀ v, Fin (n v))
    (hext :
        (∀ U : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ,
          Uᴴ * U = 1 → G.IsInvariant D U →
      ‖toEuclideanLin (liftProd outer * place D (U * K * Uᴴ) * C) w‖ ≤
        ‖toEuclideanLin (liftProd outer * place D K * C) w‖) ∨
      (∀ U : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ,
          Uᴴ * U = 1 → G.IsInvariant D U →
        ‖toEuclideanLin (liftProd outer * place D K * C) w‖ ≤
          ‖toEuclideanLin (liftProd outer * place D (U * K * Uᴴ) * C) w‖))
    (hψG : G.IsInvariantVector (toEuclideanLin (liftProd outer * place D K * C) w))
    (hchain : IsDescendingChain (toEuclideanLin (liftProd outer * place D K * C) w) outer)
    (hsub : ∀ p ∈ outer, D ⊆ p.1) :
    K * regionState (toEuclideanLin (liftProd outer * place D K * C) w) D =
      regionState (toEuclideanLin (liftProd outer * place D K * C) w) D * K := by
  set A := liftProd outer
  set ψ := toEuclideanLin (A * place D K * C) w
  set ρ := regionState ψ D
  have hKu : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  set Φ := (LinearMap.mulRight ℂ C) ∘ₗ (placeHom (X := fun v ↦ Fin (n v)) D).toLinearMap
  have hΦ : ∀ M, A * Φ M = A * place D M * C := fun M ↦ by
    simp [Φ, Matrix.mul_assoc]
  -- the stationarity condition against every invariant skew-Hermitian generator
  have hstat : ∀ b : Matrix (RegionConfig (fun v ↦ Fin (n v)) D)
      (RegionConfig (fun v ↦ Fin (n v)) D) ℂ, bᴴ = -b → G.IsInvariant D b →
      ((K⁻¹ * ρ * K * b).trace).re = 0 := by
    intro b hb hbG
    have hexp : ∀ t : ℝ, G.IsInvariant D (NormedSpace.exp ((t : ℂ) • b)) := fun t ↦
      (hbG.smul _).exp
    have hloc : IsLocalExtr (fun t : ℝ ↦ ‖toEuclideanLin (A * Φ (NormedSpace.exp ((t : ℂ) • b) *
        K * NormedSpace.exp ((-(t : ℂ)) • b))) w‖ ^ 2) 0 := by
      rcases hext with hmax | hmin
      · refine Or.inr (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [hΦ, Complex.ofReal_zero, zero_smul, neg_zero, NormedSpace.exp_zero,
          Matrix.one_mul, Matrix.mul_one]
        rw [← exp_smul_conjTranspose_of_skew hb t]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmax _
          (exp_smul_conjTranspose_mul_self_of_skew hb t) (hexp t)) 2
      · refine Or.inl (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [hΦ, Complex.ofReal_zero, zero_smul, neg_zero, NormedSpace.exp_zero,
          Matrix.one_mul, Matrix.mul_one]
        rw [← exp_smul_conjTranspose_of_skew hb t]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmin _
          (exp_smul_conjTranspose_mul_self_of_skew hb t) (hexp t)) 2
    have h1 := re_inner_commutator_eq_zero_of_isLocalExtr Φ A K b w hloc
    rw [hΦ, hΦ] at h1
    -- the derivative, through the chain
    set Y := place (X := fun v ↦ Fin (n v)) D (b - K * b * K⁻¹)
    have hbK : b * K - K * b = (b - K * b * K⁻¹) * K := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (K * b), nonsing_inv_mul _ hKu, Matrix.mul_one]
    rw [hbK, toEuclideanLin_liftProd_localLift_mul hchain,
      inner_liftProd_conj σ₀ hchain fun p hp ↦
        (place_mem_supportedOperators _).mono (hsub p hp)] at h1
    have hskew : (place (X := fun v ↦ Fin (n v)) D b)ᴴ = -place D b := by
      rw [← place_conjTranspose, hb, place_neg]
    have h2 := re_inner_eq_zero_of_skew hskew ψ
    rw [inner_place] at h1 h2
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, h2, zero_sub, neg_eq_zero] at h1
    have hcyc : (ρ * (K * b * K⁻¹)).trace = (K⁻¹ * ρ * K * b).trace := by
      rw [show ρ * (K * b * K⁻¹) = (ρ * K * b) * K⁻¹ by simp only [Matrix.mul_assoc],
        trace_mul_comm, show K⁻¹ * (ρ * K * b) = K⁻¹ * ρ * K * b by simp only [Matrix.mul_assoc]]
    rw [← hcyc]
    exact h1
  -- the test with `b = M - Mᴴ`
  set M := K⁻¹ * ρ * K
  have hMG : G.IsInvariant D M := ((hKG.inv hKu).mul (hψG.regionState D)).mul hKG
  have h3 := hstat (M - Mᴴ) (by simp) (hMG.sub hMG.conjTranspose)
  have hherm := isHermitian_of_re_trace_mul_sub_eq_zero h3
  exact commute_of_isHermitian_inv_mul_mul hK (regionState_isHermitian D ψ) hherm

/-! ### Shifts of weight between eigenspaces -/

/-- **The derivative along a shift of weights.** Let `K = U diag(x^{a/2}) U*` with `x > 0`, and let
the filters `U diag((x + t v)^{a/2}) U*` have output norm at most that of `K` for small `t > 0`. If
`ρ_{ψ,D} = U diag(q) U*`, then `∑ q_j v_j / x_j ≤ 0`. -/
theorem sum_mul_div_nonpos_of_ray {D : Finset V}
    {U : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ}
    (hU : Uᴴ * U = 1) {x q v : RegionConfig (fun v ↦ Fin (n v)) D → ℝ} {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hxpos : ∀ i, 0 < x i) {outer : List (RegionFilter (fun v ↦ Fin (n v)))}
    (C : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) (w : EuclideanSpace ℂ (∀ v, Fin (n v)))
    (σ₀ : ∀ v, Fin (n v))
    (hmax : ∀ t ∈ Set.Ioo 0 δ, ‖toEuclideanLin (liftProd outer *
        place D (U * diagonal (fun i ↦ (((x i + t * v i) ^ (a / 2) : ℝ) : ℂ)) * Uᴴ) * C) w‖ ≤
      ‖toEuclideanLin (liftProd outer *
        place D (U * diagonal (fun i ↦ ((x i ^ (a / 2) : ℝ) : ℂ)) * Uᴴ) * C) w‖)
    (hρ : regionState (toEuclideanLin (liftProd outer *
        place D (U * diagonal (fun i ↦ ((x i ^ (a / 2) : ℝ) : ℂ)) * Uᴴ) * C) w) D =
      U * diagonal (fun i ↦ (q i : ℂ)) * Uᴴ)
    (hchain : IsDescendingChain (toEuclideanLin (liftProd outer *
        place D (U * diagonal (fun i ↦ ((x i ^ (a / 2) : ℝ) : ℂ)) * Uᴴ) * C) w) outer)
    (hsub : ∀ p ∈ outer, D ⊆ p.1) : ∑ j, q j * (v j / x j) ≤ 0 := by
  set A := liftProd outer
  set K := U * diagonal (fun i ↦ ((x i ^ (a / 2) : ℝ) : ℂ)) * Uᴴ
  set Φ := (LinearMap.mulRight ℂ C) ∘ₗ (placeHom (X := fun v ↦ Fin (n v)) D).toLinearMap
  have hΦ : ∀ M, A * Φ M = A * place D M * C := fun M ↦ by
    simp [Φ, Matrix.mul_assoc]
  have hcurve := hasDerivAt_conj_diagonal_rpow U hxpos v a
  have hder := re_inner_deriv_nonpos_of_le_right Φ A w hcurve hδ (fun t ht ↦ by
    simp only [zero_mul, add_zero, hΦ]
    exact hmax t ht)
  simp only [zero_mul, add_zero, hΦ] at hder
  have hGK : U * diagonal (fun j ↦ ((a / 2 * x j ^ (a / 2 - 1) * v j : ℝ) : ℂ)) * Uᴴ =
      U * diagonal (fun j ↦ ((a / 2 * (v j / x j) : ℝ) : ℂ)) * Uᴴ * K := by
    rw [conj_diagonal_mul_conj_diagonal hU]
    congr 3
    funext j
    rw [Real.rpow_sub_one (hxpos j).ne']
    push_cast
    field_simp
  rw [hGK, toEuclideanLin_liftProd_localLift_mul hchain _ K C w, inner_liftProd_conj σ₀ hchain
    (fun p hp ↦ (place_mem_supportedOperators _).mono (hsub p hp)), inner_place, hρ,
    trace_conj_diagonal_mul hU] at hder
  have hsum' : ∑ j, (q j : ℂ) * ((a / 2 * (v j / x j) : ℝ) : ℂ) =
      ((a / 2 * ∑ j, q j * (v j / x j) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum', Complex.ofReal_re] at hder
  by_contra h
  have := mul_pos (by linarith : 0 < a / 2) (not_le.1 h)
  linarith

/-- **Maximizing invariant filters are clipped.** Let the invariant feasible filter `K` on `D`
maximize the norm of `ψ = A (K ⊗ 1) C w` among the invariant feasible filters, where `A` is a
descending chain for `ψ ≠ 0` on regions that contain `D`, let `ψ` be invariant and `card · f < 1`.
Then `K` commutes with `ρ = ρ_{ψ,D}`, and in a common eigenbasis `K = W diag(l) W*`,
`ρ = W diag(q) W*` with `l > 0` and `|log l_i - log l_k| ≤ (a/2) |log q_i - log q_k|` for positive
`q_i, q_k`. This is `Entropy.exists_clipped_of_max_feasible` for invariant filters. -/
theorem exists_clipped_of_max_invariant {D : Finset V}
    {K : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ}
    {f a : ℝ} (hf : 0 < f) (ha : 0 < a)
    (hcard : Fintype.card (RegionConfig (fun v ↦ Fin (n v)) D) * f < 1)
    (hK : IsFeasibleFilter f a K) (hKG : G.IsInvariant D K)
    {outer : List (RegionFilter (fun v ↦ Fin (n v)))} (C : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (w : EuclideanSpace ℂ (∀ v, Fin (n v))) (σ₀ : ∀ v, Fin (n v))
    (hmax : ∀ K', IsFeasibleFilter f a K' → G.IsInvariant D K' →
      ‖toEuclideanLin (liftProd outer * place D K' * C) w‖ ≤
        ‖toEuclideanLin (liftProd outer * place D K * C) w‖)
    (hψG : G.IsInvariantVector (toEuclideanLin (liftProd outer * place D K * C) w))
    (hchain : IsDescendingChain (toEuclideanLin (liftProd outer * place D K * C) w) outer)
    (hsub : ∀ p ∈ outer, D ⊆ p.1)
    (hψ : toEuclideanLin (liftProd outer * place D K * C) w ≠ 0) :
    K * regionState (toEuclideanLin (liftProd outer * place D K * C) w) D =
        regionState (toEuclideanLin (liftProd outer * place D K * C) w) D * K ∧
      ∃ (W : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ)
          (l q : RegionConfig (fun v ↦ Fin (n v)) D → ℝ),
        Wᴴ * W = 1 ∧ (∀ i, 0 < l i) ∧ K = W * diagonal (fun i ↦ (l i : ℂ)) * Wᴴ ∧
        regionState (toEuclideanLin (liftProd outer * place D K * C) w) D =
          W * diagonal (fun i ↦ (q i : ℂ)) * Wᴴ ∧
        ∀ i k, 0 < q i → 0 < q k →
          |Real.log (l i) - Real.log (l k)| ≤ a / 2 * |Real.log (q i) - Real.log (q k)| := by
  classical
  have hpd := hK.posDef hf
  have hcomm := commute_regionState_of_invariant_extr hpd hKG C w σ₀
    (Or.inl fun U hU hUG ↦ hmax _ (hK.conj hU) ((hUG.mul hKG).mul hUG.conjTranspose)) hψG hchain
    hsub
  refine ⟨hcomm, ?_⟩
  obtain ⟨W, k, q, hW, hW', hKW, hρW⟩ :=
    exists_unitary_diagonal_of_commute hpd.1 (regionState_isHermitian D _) hcomm
  have hρG := hψG.regionState D
  obtain ⟨x, hx, hxs, hkx⟩ := hK.of_common_basis hf ha hW hKW
  have hxpos : ∀ i, 0 < x i := fun i ↦ hf.trans_le (hx i)
  have hKx : K = W * diagonal (fun i ↦ ((x i ^ (a / 2) : ℝ) : ℂ)) * Wᴴ := by
    rw [hKW]; congr 3; funext i; rw [hkx]
  have hinj : ∀ i j, x i ^ (a / 2) = x j ^ (a / 2) → x i = x j := fun i j h ↦
    (Real.rpow_left_inj (hxpos i).le (hxpos j).le (by positivity)).1 h
  -- the spectrum of the state
  have hq : ∀ i, 0 ≤ q i := by
    have hD : (diagonal (fun i ↦ (q i : ℂ))).PosSemidef := by
      have h := (regionState_posSemidef D
        (toEuclideanLin (liftProd outer * place D K * C) w)).conjTranspose_mul_mul_same W
      rwa [hρW, show Wᴴ * (W * diagonal (fun i ↦ (q i : ℂ)) * Wᴴ) * W =
        (Wᴴ * W) * diagonal (fun i ↦ (q i : ℂ)) * (Wᴴ * W) by simp only [Matrix.mul_assoc], hW,
        Matrix.one_mul, Matrix.mul_one] at h
    intro i
    have := posSemidef_diagonal_iff.mp hD i
    exact_mod_cast this
  have hqs : 0 < ∑ i, q i := by
    have htr := trace_regionState D (toEuclideanLin (liftProd outer * place D K * C) w)
    rw [hρW, trace_mul_cycle, hW, Matrix.one_mul, trace_diagonal, ← Complex.ofReal_sum] at htr
    rw [Complex.ofReal_injective htr]
    exact pow_pos (norm_pos_iff.mpr hψ) 2
  refine ⟨W, fun i ↦ x i ^ (a / 2), q, hW, fun i ↦ Real.rpow_pos_of_pos (hxpos i) _, hKx, hρW, ?_⟩
  subst hKx
  intro i k hi hk
  refine abs_log_rpow_sub_le_of_ratio_le hf ha.le hx hxs hcard hq hqs (fun i k hi ↦ ?_) hi hk
  -- the common eigenspace of an eigenvector
  set cl : RegionConfig (fun v ↦ Fin (n v)) D → Finset (RegionConfig (fun v ↦ Fin (n v)) D) :=
    fun i ↦ Finset.univ.filter fun j ↦ x j = x i ∧ q j = q i
  have hmem : ∀ i j, j ∈ cl i ↔ x j = x i ∧ q j = q i := fun i j ↦ by simp [cl]
  have hc : ∀ i, (1 : ℝ) ≤ (cl i).card := fun i ↦ by
    have : (cl i).Nonempty := ⟨i, by simp [cl]⟩
    exact_mod_cast this.card_pos
  by_cases hik : k ∈ cl i
  · obtain ⟨h1, h2⟩ := (hmem i k).1 hik
    rw [h1, h2]
  have hdis : ∀ j, j ∈ cl k → j ∉ cl i := fun j h1 h2 ↦ hik <| by
    rw [hmem] at h1 h2 ⊢
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  set v : RegionConfig (fun v ↦ Fin (n v)) D → ℝ := fun j ↦
    (if j ∈ cl k then ((cl k).card : ℝ)⁻¹ else 0) - if j ∈ cl i then ((cl i).card : ℝ)⁻¹ else 0
    with hv
  have hsumv : ∀ g : RegionConfig (fun v ↦ Fin (n v)) D → ℝ, (∀ i, ∀ j ∈ cl i, g j = g i) →
      ∑ j, g j * v j = g k - g i := fun g hg ↦ by
    have h1 : ∀ i, ∑ j, g j * (if j ∈ cl i then ((cl i).card : ℝ)⁻¹ else 0) = g i := fun i ↦ by
      have h2 : ((cl i).card : ℝ) ≠ 0 := by linarith [hc i]
      simp only [mul_ite, mul_zero]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_congr rfl fun j hj ↦ by rw [hg i j hj], Finset.sum_const, nsmul_eq_mul]
      field_simp
    simp only [hv, mul_sub, Finset.sum_sub_distrib, h1]
  have hder := sum_mul_div_nonpos_of_ray hW (v := v) (δ := x i - f) ha (by linarith) hxpos C w σ₀
    (fun t ht ↦ by
      refine hmax _ ⟨W, fun j ↦ x j + t * v j, hW, fun j ↦ ?_, ?_, rfl⟩ ?_
      · have h1 : 0 ≤ t := ht.1.le
        by_cases hj : j ∈ cl k
        · have : 0 ≤ t * ((cl k).card : ℝ)⁻¹ := by positivity
          simp only [hv, hj, hdis j hj, ite_true, ite_false, sub_zero]
          linarith [hx j]
        · by_cases hj' : j ∈ cl i
          · have h2 : t * ((cl i).card : ℝ)⁻¹ ≤ t :=
              mul_le_of_le_one_right h1 (inv_le_one_of_one_le₀ (hc i))
            simp only [hv, hj, hj', ite_true, ite_false, zero_sub, mul_neg]
            rw [((hmem i j).1 hj').1]
            linarith [ht.2]
          · simp [hv, hj, hj', hx j]
      · have h1 := hsumv (fun _ ↦ 1) fun _ _ _ ↦ rfl
        simp only [one_mul, sub_self] at h1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, hxs, mul_zero, add_zero]
      · refine isInvariant_conj_diagonal hW hKG (hρW ▸ hρG) fun j j' h1 h2 ↦ ?_
        have h3 := hinj _ _ h1
        have h4 : ∀ i, j ∈ cl i ↔ j' ∈ cl i := fun i ↦ by rw [hmem, hmem, h3, h2]
        simp only [hv, h3, h4]) hρW hchain hsub
  have h1 := hsumv (fun j ↦ q j / x j) fun i j hj ↦ by
    obtain ⟨h1, h2⟩ := (hmem i j).1 hj
    simp only [h1, h2]
  rw [Finset.sum_congr rfl fun j _ ↦ show q j * (v j / x j) = q j / x j * v j by ring, h1] at hder
  linarith

/-! ### Nested products -/

variable {m : ℕ}

/-- Nested products of invariant filters preserve invariant vectors. -/
theorem isInvariantVector_liftProd {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : G.IsInvariantVector Ω) : ∀ {l : List (RegionFilter (fun v ↦ Fin (n v)))}, (∀ p ∈ l, G.IsInvariant p.1 p.2) →
      G.IsInvariantVector (toEuclideanLin (liftProd l) Ω)
  | [], _ => by simpa [toLpLin_one] using hΩ
  | p :: l, h => by
    rw [liftProd_cons, toEuclideanLin_mul_apply]
    exact (h p List.mem_cons_self).place_apply
      (isInvariantVector_liftProd hΩ fun q hq ↦ h q (List.mem_cons_of_mem p hq))

theorem isInvariantVector_chainList {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : G.IsInvariantVector Ω) (D : ℕ → Finset V)
    {K : (i : Fin m) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
        (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ} (hK : ∀ j : Fin m, G.IsInvariant (D j) (K j))
    (P : Fin m → Prop) [DecidablePred P] :
    G.IsInvariantVector (toEuclideanLin (liftProd (chainList D K P)) Ω) :=
  isInvariantVector_liftProd hΩ fun p hp ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    exact hK i

/-- **All filters of a maximizing invariant product are clipped.** Let the invariant feasible
filters `K_j` on nested regions `D_j` maximize `‖K_{m-1} ⋯ K_0 Ω‖` among the invariant feasible
filters, with `Ω ≠ 0` invariant and `card · f_j < 1`. Then every `K_j` commutes with the state on
`D_j` of the result, and is clipped relative to it. This is `Entropy.forall_clipped_of_max` for
invariant filters. -/
theorem forall_clipped_of_max_invariant (D : ℕ → Finset V)
    (hD : ∀ i j : Fin m, i ≤ j → D i ⊆ D j) (f a : Fin m → ℝ) (hf : ∀ j, 0 < f j)
    (ha : ∀ j, 0 < a j)
    (hcard : ∀ j : Fin m, Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j < 1)
    (K : (i : Fin m) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
        (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ)
    (hK : ∀ j, IsFeasibleFilter (f j) (a j) (K j)) (hKG : ∀ j : Fin m, G.IsInvariant (D j) (K j))
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : Ω ≠ 0) (hΩG : G.IsInvariantVector Ω)
    (σ₀ : ∀ v, Fin (n v))
    (hmax : ∀ K' : (i : Fin m) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
        (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j, IsFeasibleFilter (f j) (a j) (K' j)) → (∀ j : Fin m, G.IsInvariant (D j) (K' j)) →
      ‖toEuclideanLin (liftProd (chainList D K' fun _ ↦ True)) Ω‖ ≤
        ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖) (j : Fin m) :
    K j * regionState (toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω) (D j) =
        regionState (toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω) (D j) * K j ∧
      ∃ (W : Matrix (RegionConfig (fun v ↦ Fin (n v)) (D j))
          (RegionConfig (fun v ↦ Fin (n v)) (D j)) ℂ)
        (l q : RegionConfig (fun v ↦ Fin (n v)) (D j) → ℝ),
        Wᴴ * W = 1 ∧ (∀ i, 0 < l i) ∧ K j = W * diagonal (fun i ↦ (l i : ℂ)) * Wᴴ ∧
        regionState (toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω) (D j) =
          W * diagonal (fun i ↦ (q i : ℂ)) * Wᴴ ∧
        ∀ i k, 0 < q i → 0 < q k →
          |Real.log (l i) - Real.log (l k)| ≤ a j / 2 * |Real.log (q i) - Real.log (q k)| := by
  set ψ := toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω
  have hψ : ψ ≠ 0 := toEuclideanLin_liftProd_chainList_ne_zero D hf hK _ hΩ
  have hψG : G.IsInvariantVector ψ := isInvariantVector_chainList hΩG D hKG _
  have hunit : ∀ i, IsUnit (K i).det := fun i ↦
    (Matrix.isUnit_iff_isUnit_det _).mp ((hK i).posDef (hf i)).isUnit
  -- one step: stationarity at `j` given stationarity of the outer filters
  have step := fun (j : Fin m) (hout : ∀ i : Fin m, j < i →
      K i * regionState ψ (D i) = regionState ψ (D i) * K i) ↦ by
    have hsplit := liftProd_chainList_split D K j
    have hψeq : ψ = toEuclideanLin (liftProd (chainList D K (j < ·)) * place (D j) (K j) *
        liftProd (chainList D K (· < j))) Ω := by simp only [ψ, hsplit]
    have hchain : IsDescendingChain ψ (chainList D K (j < ·)) := by
      refine isDescendingChain_map D hD K hunit (pairwise_gt_reverse_filter_finRange _) ?_
      intro i hi
      simp only [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hi
      exact hout i hi.2
    have hsub : ∀ p ∈ chainList D K (j < ·), D j ⊆ p.1 := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      simp only [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hi
      exact hD j i hi.2.le
    have hmax' : ∀ K', IsFeasibleFilter (f j) (a j) K' → G.IsInvariant (D j) K' →
        ‖toEuclideanLin (liftProd (chainList D K (j < ·)) * place (D j) K' *
          liftProd (chainList D K (· < j))) Ω‖ ≤
        ‖toEuclideanLin (liftProd (chainList D K (j < ·)) * place (D j) (K j) *
          liftProd (chainList D K (· < j))) Ω‖ := by
      intro K' hK' hKG'
      have h := hmax (Function.update K j K') (fun i ↦ by
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; exact hK'
        · rw [Function.update_of_ne hij]; exact hK i) fun i ↦ by
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; exact hKG'
        · rw [Function.update_of_ne hij]; exact hKG i
      rw [liftProd_chainList_split D (Function.update K j K') j,
        chainList_update_of_ne D K j K' (j < ·) (lt_irrefl j),
        chainList_update_of_ne D K j K' (· < j) (lt_irrefl j), Function.update_self] at h
      rw [hψeq] at h
      exact h
    have hψG' := hψG
    have hψ' := hψ
    rw [hψeq] at hchain hψG' hψ'
    have h := exists_clipped_of_max_invariant (hf j) (ha j) (hcard j) (hK j) (hKG j) _ Ω σ₀ hmax'
      hψG' hchain hsub hψ'
    rwa [← hψeq] at h
  -- stationarity of every filter, by downward induction on the index
  have hcomm : ∀ j : Fin m, K j * regionState ψ (D j) = regionState ψ (D j) * K j := by
    intro j
    induction h : m - j.val using Nat.strong_induction_on generalizing j with
    | _ d ih =>
      refine (step j fun i hij ↦ ih (m - i.val) ?_ i rfl).1
      have := i.isLt
      omega
  exact step j fun i _ ↦ hcomm i

end Entropy

end
