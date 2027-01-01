/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.Stationarity
import QICLean.ManyBody.Entropy.Filter.ChainEnergy
import QICLean.ManyBody.Entropy.Filter.ZeroFloor

/-!
# The norm of nested invariant filters, from a gap on the invariant vectors

Let `Ω` be a unit vector that is invariant under an on-site symmetry, and let `H` have the gap `Δ`
above `Ω` **on the invariant vectors** (`Entropy.HasInvariantGap`). Nested invariant filters `K_j`
on regions `D_0 ⊆ D_1 ⊆ ⋯` are applied to `Ω`. If the energy of the normalized result is at most
`E₀ + E` for those filters that maximize the norm, and `‖K_j Ω‖ ≤ x_j` for every single filter,
then `‖K_{m-1} ⋯ K_0 Ω‖ ≤ ∏ x_j / √(1 - E/Δ)^m` (`Entropy.pow_sqrt_mul_norm_le_of_invariantGap`).

*Proof.* That of QICLean (`QICLean/ManyBody/Entropy/Filter/Prefix.lean` and `ZeroFloor.lean`), with
the maximum taken over the invariant filters. The result is an invariant vector, so the gap applies
to it and bounds its overlap with `Ω` from below.

The statements mention no gauge theory and belong in QICLean.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemma 3.2, as
  formalized in QICLean. The manuscript was not consulted for this file; the number is that recorded
  in QICLean. The invariant filters are the library's own.
-/

open Complex Matrix ManyBody Filter Topology
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Entropy

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}
  {G : OnsiteSymmetry fun v ↦ Fin (n v)} {H : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ}
  {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} {E₀ Δ : ℝ}

/-- **A gap on the invariant vectors**: `⟨φ, H φ⟩ ≥ E₀ ‖φ‖² + Δ (‖φ‖² - |⟨Ω, φ⟩|²)` for the vectors
`φ` that are invariant under `G`. Nothing is assumed about the energy of the other vectors. -/
def HasInvariantGap (G : OnsiteSymmetry fun v ↦ Fin (n v))
    (H : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) (Ω : EuclideanSpace ℂ (∀ v, Fin (n v)))
    (E₀ Δ : ℝ) : Prop :=
  ∀ φ, G.IsInvariantVector φ →
    Δ * (‖φ‖ ^ 2 - ‖⟪Ω, φ⟫_ℂ‖ ^ 2) ≤ (⟪φ, toEuclideanLin H φ⟫_ℂ).re - E₀ * ‖φ‖ ^ 2

/-- A gap on all vectors is a gap on the invariant vectors. -/
theorem HasInvariantGap.of_posSemidef (hgap : (H - (E₀ : ℂ) • 1 -
    (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef) :
    HasInvariantGap G H Ω E₀ Δ := fun φ _ ↦ hgap.gap_le φ

/-- **Overlap from the gap.** An invariant unit vector of energy at most `E₀ + E` has
`|⟨Ω, φ⟩|² ≥ 1 - E/Δ`. -/
theorem HasInvariantGap.sq_norm_inner_ge (hgap : HasInvariantGap G H Ω E₀ Δ) (hΔ : 0 < Δ)
    {φ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hφG : G.IsInvariantVector φ) (hφ : ‖φ‖ = 1) {E : ℝ}
    (hE : (⟪φ, toEuclideanLin H φ⟫_ℂ).re - E₀ ≤ E) : 1 - E / Δ ≤ ‖⟪Ω, φ⟫_ℂ‖ ^ 2 := by
  have h := hgap φ hφG
  rw [hφ, one_pow, mul_one] at h
  have h2 : 1 - ‖⟪Ω, φ⟫_ℂ‖ ^ 2 ≤ E / Δ := by
    rw [le_div_iff₀ hΔ]; nlinarith
  linarith

/-- **The gap on the invariant vectors as an operator inequality**, for a projection `P` with
invariant range. -/
theorem HasInvariantGap.posSemidef (hgap : HasInvariantGap G H Ω E₀ Δ) (hH : H.IsHermitian)
    {P : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} (hP : P.IsHermitian)
    (hPG : ∀ ψ, G.IsInvariantVector (toEuclideanLin P ψ)) :
    (P * (H - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))) * P).PosSemidef := by
  set M := H - (E₀ : ℂ) • 1 - (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))
    with hM
  have hMh : M.IsHermitian := hH.gap E₀ Δ Ω
  rw [← isPositive_toEuclideanLin_iff]
  refine ⟨isSymmetric_toEuclideanLin_iff.mpr ?_, fun ψ ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hP.eq, hMh.eq, Matrix.mul_assoc]
  · have h1 : ⟪toEuclideanLin (P * M * P) ψ, ψ⟫_ℂ =
        ⟪toEuclideanLin M (toEuclideanLin P ψ), toEuclideanLin P ψ⟫_ℂ := by
      rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hP.eq]
    rw [h1, inner_re_symm, RCLike.re_to_complex, hM, re_inner_toEuclideanLin_gap]
    linarith [hgap _ (hPG ψ)]

variable {k m : ℕ}

/-- **An optimal nested product of invariant filters exists.** -/
theorem exists_max_invariant_chain (D : ℕ → Finset V) (f a : Fin k → ℝ) (hf : ∀ j, 0 ≤ f j)
    (ha : ∀ j, 0 ≤ a j) (hne : ∀ j : Fin k, Nonempty (RegionConfig (fun v ↦ Fin (n v)) (D j)))
    (hcard : ∀ j : Fin k, Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j ≤ 1)
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    ∃ K : (i : Fin k) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
        (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j, IsFeasibleFilter (f j) (a j) (K j)) ∧ (∀ j : Fin k, G.IsInvariant (D j) (K j)) ∧
      ∀ K' : (i : Fin k) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
          (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
        (∀ j, IsFeasibleFilter (f j) (a j) (K' j)) → (∀ j : Fin k, G.IsInvariant (D j) (K' j)) →
        ‖toEuclideanLin (liftProd (chainList D K' fun _ ↦ True)) Ω‖ ≤
          ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ := by
  set T := Set.pi Set.univ fun j : Fin k ↦
    {K : Matrix (RegionConfig (fun v ↦ Fin (n v)) (D j))
        (RegionConfig (fun v ↦ Fin (n v)) (D j)) ℂ |
          IsFeasibleFilter (f j) (a j) K} ∩ {K | G.IsInvariant (D j) K}
  have hT : IsCompact T := isCompact_univ_pi fun j ↦
    (isCompact_setOf_isFeasibleFilter (hf j) (ha j)).inter_right OnsiteSymmetry.IsInvariant.isClosed
  have hTne : T.Nonempty := by
    refine ⟨fun j ↦ haveI := hne j; _, fun j _ ↦
      ⟨isFeasibleFilter_uniform (a := a j) (hcard j), ?_⟩⟩
    change G.IsInvariant (D j) _
    beta_reduce
    rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, ← smul_one_eq_diagonal]
    exact OnsiteSymmetry.IsInvariant.one.smul _
  obtain ⟨K, hK, hmax⟩ := hT.exists_isMaxOn hTne
    (continuous_norm_liftProd_chainList D (fun _ ↦ True) Ω).continuousOn
  exact ⟨K, fun j ↦ (hK j (Set.mem_univ j)).1, fun j ↦ (hK j (Set.mem_univ j)).2,
    fun K' hK' hKG' ↦ hmax fun j _ ↦ ⟨hK' j, hKG' j⟩⟩

/-- **The norm of nested invariant filters with positive floors.** -/
theorem pow_sqrt_mul_norm_le_of_floor (D : ℕ → Finset V) (f a : ℕ → ℝ) (hf : ∀ j, 0 < f j)
    (ha : ∀ j, 0 ≤ a j)
    (hcard : ∀ j, Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j < 1)
    (hΩ : ‖Ω‖ = 1) (hΩG : G.IsInvariantVector Ω) (hΔ : 0 < Δ)
    (hgap : HasInvariantGap G H Ω E₀ Δ) {E : ℝ} (hEΔ : E < Δ) {x : ℕ → ℝ} (hx0 : ∀ k, 0 ≤ x k) :
    ∀ {m : ℕ},
    (∀ k < m, ∀ K : (i : Fin (k + 1)) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
        (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j : Fin (k + 1), IsFeasibleFilter (f j) (a j) (K j)) →
      (∀ j : Fin (k + 1), G.IsInvariant (D j) (K j)) →
      (∀ K' : (i : Fin (k + 1)) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
          (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
        (∀ j : Fin (k + 1), IsFeasibleFilter (f j) (a j) (K' j)) →
        (∀ j : Fin (k + 1), G.IsInvariant (D j) (K' j)) →
        ‖toEuclideanLin (liftProd (chainList D K' fun _ ↦ True)) Ω‖ ≤
          ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖) →
      let ψ := toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω
      let φ := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
      (⟪φ, toEuclideanLin H φ⟫_ℂ).re - E₀ ≤ E) →
    (∀ k < m, ∀ L, IsFeasibleFilter (f k) (a k) L → G.IsInvariant (D k) L →
      ‖toEuclideanLin (place (D k) L) Ω‖ ≤ x k) →
    ∀ K : (i : Fin m) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
        (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j : Fin m, IsFeasibleFilter (f j) (a j) (K j)) →
      (∀ j : Fin m, G.IsInvariant (D j) (K j)) →
      √(1 - E / Δ) ^ m * ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤
        ∏ k ∈ Finset.range m, x k
  | 0, _, _, K, _, _ => by simp [chainList, toLpLin_one, hΩ]
  | m + 1, henergy, hx, K', hK', hKG' => by
    have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
    obtain ⟨σ₀, _⟩ := Function.ne_iff.mp fun h0 : WithLp.ofLp Ω = 0 ↦
      hΩ0 ((WithLp.ofLp_eq_zero 2).mp h0)
    have hs : 0 < √(1 - E / Δ) := Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hΔ]; exact hEΔ)
    have ih := pow_sqrt_mul_norm_le_of_floor D f a hf ha hcard hΩ hΩG hΔ hgap hEΔ hx0 (m := m)
      (fun k hk ↦ henergy k (hk.trans m.lt_succ_self)) fun k hk ↦ hx k (hk.trans m.lt_succ_self)
    obtain ⟨K, hK, hKG, hmax⟩ := exists_max_invariant_chain (G := G) (k := m + 1) D
      (fun j ↦ f j) (fun j ↦ a j) (fun j ↦ (hf j).le) (fun j ↦ ha j)
      (fun j ↦ ⟨fun v ↦ σ₀ v⟩) (fun j ↦ (hcard j).le) Ω
    refine (mul_le_mul_of_nonneg_left (hmax K' hK' hKG') (pow_nonneg hs.le _)).trans ?_
    have hen := henergy m m.lt_succ_self K hK hKG hmax
    set ψ := toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω
    have hψ : ψ ≠ 0 := toEuclideanLin_liftProd_chainList_ne_zero D
      (f := fun j : Fin (m + 1) ↦ f j) (fun j ↦ hf j) hK _ hΩ0
    have hφ : ‖(((‖ψ‖⁻¹ : ℝ)) : ℂ) • ψ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ)]
    have hov2 := hgap.sq_norm_inner_ge hΔ ((isInvariantVector_chainList hΩG D hKG _).smul _) hφ hen
    have hov : √(1 - E / Δ) ≤ ‖⟪Ω, (((‖ψ‖⁻¹ : ℝ)) : ℂ) • ψ⟫_ℂ‖ :=
      (Real.sqrt_le_sqrt hov2).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hN := (le_div_iff₀' (pow_pos hs m)).2
      (ih (fun i ↦ K i.castSucc) (fun j ↦ hK j.castSucc) fun j ↦ hKG j.castSucc)
    have hstep := mul_norm_le_of_overlap D K ((hK (Fin.last m)).posDef (hf m)).1 Ω hov hN
    have hx' := hx m m.lt_succ_self _ (hK (Fin.last m)) (hKG (Fin.last m))
    have hp : 0 ≤ ∏ k ∈ Finset.range m, x k := Finset.prod_nonneg fun k _ ↦ hx0 k
    calc √(1 - E / Δ) ^ (m + 1) * ‖ψ‖ = √(1 - E / Δ) ^ m * (√(1 - E / Δ) * ‖ψ‖) := by ring
      _ ≤ √(1 - E / Δ) ^ m * (x m * ((∏ k ∈ Finset.range m, x k) / √(1 - E / Δ) ^ m)) := by
          refine mul_le_mul_of_nonneg_left (hstep.trans ?_) (pow_nonneg hs.le m)
          exact mul_le_mul_of_nonneg_right hx' (div_nonneg hp (pow_nonneg hs.le m))
      _ = _ := by
          rw [Finset.prod_range_succ]
          field_simp

/-- **Passage to floor zero.** A bound of the norm for all invariant filters with the floors
`δ / d_j`, `0 < δ < 1`, holds for the invariant filters with floor zero. -/
theorem norm_le_of_forall_floor_invariant (D : ℕ → Finset V) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hne : ∀ j : Fin k, Nonempty (RegionConfig (fun v ↦ Fin (n v)) (D j)))
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) {B : ℝ}
    (hB : ∀ δ, 0 < δ → δ < 1 →
      ∀ K : (i : Fin k) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
          (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
        (∀ j : Fin k, IsFeasibleFilter
          (δ / Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j))) (a j) (K j)) →
        (∀ j : Fin k, G.IsInvariant (D j) (K j)) →
        ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤ B)
    {K : (i : Fin k) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
        (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ}
    (hK : ∀ j : Fin k, IsFeasibleFilter 0 (a j) (K j))
    (hKG : ∀ j : Fin k, G.IsInvariant (D j) (K j)) :
    ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤ B := by
  choose U y hU hy hs hKeq using hK
  set R : ℝ → (i : Fin k) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
      (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ :=
    fun δ j ↦ U j * diagonal (fun i ↦ ((((1 - δ) * y j i +
      δ / Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j))) ^ (a j / 2) : ℝ) : ℂ)) * (U j)ᴴ
  have hR0 : R 0 = K := by
    funext j
    simp only [R, sub_zero, one_mul, zero_div, add_zero]
    exact (hKeq j).symm
  have hRc : Continuous R := by
    refine continuous_pi fun j ↦ ?_
    refine (continuous_const.matrix_mul (continuous_id.matrix_diagonal.comp
      (continuous_pi fun i ↦ ?_))).matrix_mul continuous_const
    exact Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const (by linarith [ha j])).comp (by fun_prop))
  have hlim : Tendsto (fun δ ↦ ‖toEuclideanLin (liftProd (chainList D (R δ) fun _ ↦ True)) Ω‖)
      (𝓝[>] 0) (𝓝 ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖) := by
    rw [← hR0]
    exact (((continuous_norm_liftProd_chainList D (fun _ ↦ True) Ω).comp hRc).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
  refine hB δ hδ.1 hδ.2 (R δ) (fun j ↦ ?_) fun j ↦ ?_
  · have := hne j
    exact isFeasibleFilter_floorRaise hδ.2.le (hU j) (hy j) (hs j)
  · have h1 : G.IsInvariant (D j) (U j * diagonal (fun i ↦ ((y j i ^ (a j / 2) : ℝ) : ℂ)) *
        (U j)ᴴ) := hKeq j ▸ hKG j
    refine isInvariant_conj_diagonal (hU j) h1 h1 fun i i' h2 _ ↦ ?_
    rw [(Real.rpow_left_inj (hy j i) (hy j i') (by linarith [ha j])).1 h2]

/-- **The norm of nested invariant filters.** Let `Ω` be an invariant unit vector, and let `H` have
the gap `Δ` above `Ω` on the invariant vectors. Let the energy of the normalized vector
`K_k ⋯ K_0 Ω`, `k < m`, be at most `E₀ + E`, `E < Δ`, whenever the `K_j` maximize its norm among the
invariant filters with some positive floors, and let `‖L Ω‖ ≤ x_k` for every invariant filter `L` on
`D_k`. Then `√(1 - E/Δ)^m ‖K_{m-1} ⋯ K_0 Ω‖ ≤ ∏ x_k` for all invariant filters with floor zero. -/
theorem pow_sqrt_mul_norm_le_of_invariantGap (D : ℕ → Finset V) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hΩ : ‖Ω‖ = 1) (hΩG : G.IsInvariantVector Ω) (hΔ : 0 < Δ)
    (hgap : HasInvariantGap G H Ω E₀ Δ) {E : ℝ} (hEΔ : E < Δ)
    (henergy : ∀ f : ℕ → ℝ, (∀ j, 0 < f j) →
      (∀ j, Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j < 1) → ∀ k < m,
      ∀ K : (i : Fin (k + 1)) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
        (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j : Fin (k + 1), IsFeasibleFilter (f j) (a j) (K j)) →
      (∀ j : Fin (k + 1), G.IsInvariant (D j) (K j)) →
      (∀ K' : (i : Fin (k + 1)) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
          (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
        (∀ j : Fin (k + 1), IsFeasibleFilter (f j) (a j) (K' j)) →
        (∀ j : Fin (k + 1), G.IsInvariant (D j) (K' j)) →
        ‖toEuclideanLin (liftProd (chainList D K' fun _ ↦ True)) Ω‖ ≤
          ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖) →
      let ψ := toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω
      let φ := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
      (⟪φ, toEuclideanLin H φ⟫_ℂ).re - E₀ ≤ E)
    {x : ℕ → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (hx : ∀ k < m, ∀ f, 0 < f → ∀ L, IsFeasibleFilter f (a k) L → G.IsInvariant (D k) L →
      ‖toEuclideanLin (place (D k) L) Ω‖ ≤ x k)
    {K : (i : Fin m) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
        (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ}
    (hK : ∀ j : Fin m, IsFeasibleFilter 0 (a j) (K j))
    (hKG : ∀ j : Fin m, G.IsInvariant (D j) (K j)) :
    √(1 - E / Δ) ^ m * ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤
      ∏ k ∈ Finset.range m, x k := by
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp fun h0 : WithLp.ofLp Ω = 0 ↦
    hΩ0 ((WithLp.ofLp_eq_zero 2).mp h0)
  have hne : ∀ j : ℕ, Nonempty (RegionConfig (fun v ↦ Fin (n v)) (D j)) := fun j ↦ ⟨fun v ↦ σ₀ v⟩
  have hcardpos : ∀ j, (0 : ℝ) < Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j)) := fun j ↦ by
    have := hne j
    exact_mod_cast Fintype.card_pos
  have hs : 0 < √(1 - E / Δ) := Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hΔ]; exact hEΔ)
  rw [mul_comm, ← le_div_iff₀ (pow_pos hs m)]
  refine norm_le_of_forall_floor_invariant D a ha (fun j ↦ hne j) Ω
    (fun δ hδ0 hδ1 K' hK' hKG' ↦ ?_) hK hKG
  have hf : ∀ j, 0 < δ / Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j)) := fun j ↦
    div_pos hδ0 (hcardpos j)
  have hcard : ∀ j, (Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j)) : ℝ) *
      (δ / Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (D j))) < 1 := fun j ↦ by
    rwa [mul_div_cancel₀ _ (hcardpos j).ne']
  rw [le_div_iff₀ (pow_pos hs m), mul_comm]
  exact pow_sqrt_mul_norm_le_of_floor D _ a hf (fun j ↦ (ha j).le) hcard hΩ hΩG hΔ hgap hEΔ hx0
    (henergy _ hf hcard) (fun k hk ↦ hx k hk _ (hf k)) K' hK' hKG'

end Entropy

end
