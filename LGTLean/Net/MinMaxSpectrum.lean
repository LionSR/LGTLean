/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CompactResolvent

/-!
# The min–max values are the eigenvalues of the self-adjoint operator

Let an operator `T` on a space `M`, embedded by `J` with dense range in a Hilbert space, have a
compact resolvent (`ManyBody.IsCompactResolvent`), and let `H` be the self-adjoint closure of
`J x ↦ J T x`. The `k`-th min–max value of `T`,

  `m_k = inf_W sup_{x ∈ W} Re ⟨J x, J T x⟩ / ‖J x‖²`,  `W ≤ M`, `dim W = k + 1`

(`ManyBody.ritzValue`), uses only vectors of `M`, on which `T` is defined algebraically. The
main theorem (`ManyBody.IsCompactResolvent.exists_hilbertBasis_ritzValue`) says that these
numbers are the eigenvalues of `H`: there is an orthonormal basis `v_0, v_1, …` of the Hilbert
space, finite or infinite, with `H v_k = m_k v_k`, and finitely many `m_k` lie below every level.

It follows that the lowest min–max value is the least point of the spectrum
(`ManyBody.IsGroundEnergy`, `ManyBody.IsCompactResolvent.isGroundEnergy`), and that a lower bound
on the second min–max value is a gap in the spectrum of `H` above a simple lowest eigenvalue
(`ManyBody.IsGappedOperator`, `ManyBody.IsCompactResolvent.isGappedOperator`).

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

/-- **Enumeration in increasing order**: a family of real numbers with finitely many members below
every level is enumerated in increasing order by the natural numbers smaller than its size. -/
theorem exists_equiv_monotone {η : Type*} (f : η → ℝ) (hf : ∀ e, {j | f j ≤ e}.Finite) :
    ∃ (S : Set ℕ) (σ : S ≃ η), IsLowerSet S ∧ Monotone (f ∘ σ) := by
  classical
  let ι : η → ℝ ×ₗ Cardinal := fun j ↦ toLex (f j, embeddingToCardinal j)
  have hι : Function.Injective ι := fun i j hij ↦
    embeddingToCardinal.injective (congrArg (fun p ↦ (ofLex p).2) hij)
  let _ : LinearOrder η := LinearOrder.lift' ι hι
  have hle : ∀ {i j : η}, i ≤ j → f i ≤ f j := fun {i j} hij ↦ by
    have h : ι i ≤ ι j := hij
    rcases (Prod.Lex.le_iff.1 h) with h1 | h1
    · exact h1.le
    · exact h1.1.le
  have hfin : ∀ j : η, (Set.Iio j).Finite := fun j ↦ (hf (f j)).subset fun i hi ↦ hle (le_of_lt hi)
  let ρ : η → ℕ := fun j ↦ (Set.Iio j).ncard
  have hρ : StrictMono ρ := fun i j hij ↦
    Set.ncard_lt_ncard (Set.Iio_ssubset_Iio hij) (hfin j)
  have hlow : IsLowerSet (Set.range ρ) := by
    rintro _ k hk ⟨j, rfl⟩
    rcases hk.eq_or_lt with rfl | hk
    · exact ⟨j, rfl⟩
    have hcard : (hfin j).toFinset.card = ρ j := (Set.ncard_eq_toFinset_card _ (hfin j)).symm
    let e := (hfin j).toFinset.orderIsoOfFin hcard
    refine ⟨e ⟨k, hk⟩, ?_⟩
    have h1 : Set.Iio ((e ⟨k, hk⟩ : (hfin j).toFinset) : η) =
        (fun i : Fin (ρ j) ↦ ((e i : (hfin j).toFinset) : η)) '' Set.Iio ⟨k, hk⟩ := by
      ext i
      constructor
      · intro hi
        have hij : i ∈ (hfin j).toFinset := (hfin j).mem_toFinset.2
          (lt_trans (Set.mem_Iio.1 hi) ((hfin j).mem_toFinset.1 (e ⟨k, hk⟩).property))
        refine ⟨e.symm ⟨i, hij⟩, ?_, by simp⟩
        rw [Set.mem_Iio, OrderIso.symm_apply_lt]
        exact hi
      · rintro ⟨l, hl, rfl⟩
        exact (e.lt_iff_lt.2 hl : e l < e ⟨k, hk⟩)
    change (Set.Iio _).ncard = k
    rw [h1, Set.ncard_image_of_injective _ fun a b hab ↦ e.injective (Subtype.ext hab),
      Set.ncard_eq_toFinset_card']
    simp
  refine ⟨Set.range ρ, (Equiv.ofInjective ρ hρ.injective).symm, hlow, fun a b hab ↦ ?_⟩
  refine hle (hρ.le_iff_le.1 ?_)
  have h1 : ∀ a : Set.range ρ, ρ ((Equiv.ofInjective ρ hρ.injective).symm a) = a := fun a ↦
    congrArg Subtype.val ((Equiv.ofInjective ρ hρ.injective).apply_symm_apply a)
  rw [h1, h1]
  exact hab

/-- In an increasing enumeration, the member with the number `k` exists and is at most `e` exactly
when more than `k` members are at most `e`. -/
theorem lt_ncard_iff_of_monotone {η : Type*} {f : η → ℝ} (hf : ∀ e, {j | f j ≤ e}.Finite)
    {S : Set ℕ} {σ : S ≃ η} (hS : IsLowerSet S) (hσ : Monotone (f ∘ σ)) (k : ℕ) (e : ℝ) :
    k < {j | f j ≤ e}.ncard ↔ ∃ hk : k ∈ S, f (σ ⟨k, hk⟩) ≤ e := by
  classical
  constructor
  · intro h
    by_contra! hk
    refine absurd h (not_lt.2 ?_)
    have h1 := Set.ncard_le_ncard_of_injOn (s := {j | f j ≤ e}) (t := Set.Iio k)
      (fun j ↦ (σ.symm j : ℕ)) (fun j hj ↦ ?_)
      (fun i _ j _ hij ↦ σ.symm.injective (Subtype.ext hij)) (Set.finite_Iio k)
    · rwa [Set.ncard_eq_toFinset_card' (Set.Iio k), Set.toFinset_Iio, Nat.card_Iio] at h1
    by_contra h2
    have h3 : k ≤ (σ.symm j : ℕ) := by simpa using h2
    have h4 := hk (hS h3 (σ.symm j).property)
    have h5 : f (σ ⟨k, hS h3 (σ.symm j).property⟩) ≤ f (σ (σ.symm j)) :=
      hσ (show (⟨k, hS h3 (σ.symm j).property⟩ : S) ≤ σ.symm j from h3)
    rw [σ.apply_symm_apply] at h5
    exact absurd (h5.trans hj) (not_le.2 h4)
  · rintro ⟨hk, he⟩
    have h1 : (fun i : Fin (k + 1) ↦ σ ⟨i, hS (Nat.lt_succ_iff.1 i.isLt) hk⟩) '' Set.univ ⊆
        {j | f j ≤ e} := by
      rintro _ ⟨i, -, rfl⟩
      exact (hσ (show (⟨i, _⟩ : S) ≤ ⟨k, hk⟩ from Nat.lt_succ_iff.1 i.isLt)).trans he
    have h2 := Set.ncard_le_ncard h1 (hf e)
    rw [Set.ncard_image_of_injective _ fun a b hab ↦ Fin.ext
      (congrArg Subtype.val (σ.injective hab)), Set.ncard_univ, Nat.card_fin] at h2
    exact h2

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {M : Type*} [AddCommGroup M]
  [Module ℂ M]

/-- **The Rayleigh bounds at level `k`** of an operator `T` on a space embedded in a Hilbert space:
the reals `e` for which some `(k + 1)`-dimensional subspace carries
`Re ⟨J x, J T x⟩ ≤ e ‖J x‖²`. -/
def ritzBounds (J : M →ₗ[ℂ] 𝓗) (T : Module.End ℂ M) (k : ℕ) : Set ℝ :=
  {e | ∃ W : Submodule ℂ M, Module.finrank ℂ W = k + 1 ∧
    ∀ x ∈ W, (⟪J x, J (T x)⟫_ℂ).re ≤ e * ‖J x‖ ^ 2}

/-- **The `k`-th min–max value** of an operator on a space embedded in a Hilbert space. -/
def ritzValue (J : M →ₗ[ℂ] 𝓗) (T : Module.End ℂ M) (k : ℕ) : ℝ :=
  sInf (ritzBounds J T k)

/-- A Rayleigh bound at a level is one at every lower level. -/
theorem ritzBounds_anti {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {k l : ℕ} (hkl : k ≤ l) :
    ritzBounds J T l ⊆ ritzBounds J T k := by
  rintro e ⟨W, hW, hWe⟩
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := W) (n := k + 1) (by omega)
  have hu' := hu.map' W.subtype W.ker_subtype
  refine ⟨Submodule.span ℂ (Set.range (W.subtype ∘ u)), ?_, fun x hx ↦ hWe x ?_⟩
  · rw [finrank_span_eq_card hu', Fintype.card_fin]
  · refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨i, rfl⟩
    exact (u i).property

/-- **`E` is the ground-state energy of the self-adjoint operator `A`**: the least point of its
spectrum, which is real. -/
structure IsGroundEnergy [CompleteSpace 𝓗] (A : 𝓗 →ₗ.[ℂ] 𝓗) (E : ℝ) : Prop where
  isSelfAdjoint : IsSelfAdjoint A
  mem_spectrumSet : (E : ℂ) ∈ spectrumSet A
  exists_le : ∀ z ∈ spectrumSet A, ∃ t : ℝ, z = t ∧ E ≤ t

/-- **A self-adjoint operator with a simple lowest eigenvalue `E` and a gap `Δ > 0`**: `E` is in
the spectrum, its eigenvectors are the multiples of one unit vector, and every other point of the
spectrum is a real number at least `E + Δ`. -/
structure IsGappedOperator [CompleteSpace 𝓗] (A : 𝓗 →ₗ.[ℂ] 𝓗) (E Δ : ℝ) : Prop where
  isSelfAdjoint : IsSelfAdjoint A
  mem_spectrumSet : (E : ℂ) ∈ spectrumSet A
  exists_ground : ∃ Ω : 𝓗, ‖Ω‖ = 1 ∧ ∀ x, (x, (E : ℂ) • x) ∈ A.graph ↔ x ∈ Submodule.span ℂ {Ω}
  gap_pos : 0 < Δ
  exists_le : ∀ z ∈ spectrumSet A, z ≠ E → ∃ t : ℝ, z = t ∧ E + Δ ≤ t

namespace IsCompactResolvent

variable {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {s : ℝ} {R : 𝓗 →L[ℂ] 𝓗}
  (h : IsCompactResolvent J T s R) {η : Type*} (v : HilbertBasis η ℂ 𝓗) {r : η → ℝ}
  (hr : ∀ j, 0 < r j) (hv : ∀ j, R (v j) = (r j : ℂ) • v j)

include h

theorem inner_eq (x : M) :
    (⟪J x, J (T x)⟫_ℂ).re =
      (⟪R (J (T x) + (s : ℂ) • J x), J (T x) + (s : ℂ) • J x⟫_ℂ).re - s * ‖J x‖ ^ 2 := by
  rw [h.apply_add, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have : (⟪J x, J x⟫_ℂ).re = ‖J x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (J x)
  rw [this, add_sub_cancel_right]

include hr hv

/-- **A Rayleigh bound at level `k` bounds `k + 1` eigenvalues.** -/
theorem lt_ncard_of_mem_ritzBounds (hJ : Function.Injective J)
    (hfin : ∀ e, {j | (r j)⁻¹ - s ≤ e}.Finite) {k : ℕ} {e : ℝ}
    (he : e ∈ ritzBounds J T k) : k < {j | (r j)⁻¹ - s ≤ e}.ncard := by
  classical
  obtain ⟨W, hW, hWe⟩ := he
  by_contra! hk
  set F := (hfin e).toFinset with hF
  have hFk : F.card ≤ k := by rwa [Set.ncard_eq_toFinset_card _ (hfin e)] at hk
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  let φ : W →ₗ[ℂ] F → ℂ := LinearMap.pi fun j ↦ (innerₛₗ ℂ (v j)) ∘ₗ J ∘ₗ W.subtype
  have hφ : LinearMap.ker φ ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hW]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hφ
  have hxF : ∀ j ∈ F, ⟪v j, J x⟫_ℂ = 0 := fun j hj ↦ congrFun hx ⟨j, hj⟩
  set y := J (T x) + (s : ℂ) • J (x : M) with hy
  have hRy : R y = J x := h.apply_add x
  have hcoef : ∀ j, ⟪v j, R y⟫_ℂ = (r j : ℂ) * ⟪v j, y⟫_ℂ := fun j ↦ by
    rw [← h.inner_apply, hv, inner_smul_left, Complex.conj_ofReal]
  -- the coefficients of `⟨R y, y⟩` and of `‖R y‖²`
  have h1 : HasSum (fun j ↦ r j * ‖⟪v j, y⟫_ℂ‖ ^ 2) (⟪R y, y⟫_ℂ).re := by
    refine (Complex.hasSum_re (v.hasSum_inner_mul_inner (R y) y)).congr_fun fun j ↦ ?_
    rw [← inner_conj_symm (R y), hcoef, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : HasSum (fun j ↦ r j ^ 2 * ‖⟪v j, y⟫_ℂ‖ ^ 2) (‖R y‖ ^ 2) := by
    have h3 := Complex.hasSum_re (v.hasSum_inner_mul_inner (R y) (R y))
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h3
    refine h3.congr_fun fun j ↦ ?_
    rw [← inner_conj_symm (R y), hcoef, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  have h3 := h1.sub (h2.mul_left (e + s))
  have h4 : (⟪R y, y⟫_ℂ).re - (e + s) * ‖R y‖ ^ 2 ≤ 0 := by
    have h5 := hWe x x.property
    rw [h.inner_eq, ← hy, hRy] at h5
    rw [hRy]
    linarith
  have hterm : ∀ j, 0 ≤ r j * ‖⟪v j, y⟫_ℂ‖ ^ 2 - (e + s) * (r j ^ 2 * ‖⟪v j, y⟫_ℂ‖ ^ 2) ∧
      (r j * ‖⟪v j, y⟫_ℂ‖ ^ 2 - (e + s) * (r j ^ 2 * ‖⟪v j, y⟫_ℂ‖ ^ 2) = 0 →
        ⟪v j, y⟫_ℂ = 0) := fun j ↦ by
    by_cases hj : j ∈ F
    · have h5 := hxF j hj
      rw [← hRy, hcoef, mul_eq_zero, Complex.ofReal_eq_zero] at h5
      have h6 := h5.resolve_left (hr j).ne'
      simp [h6]
    · have h5 : e < (r j)⁻¹ - s := by
        by_contra! h6
        exact hj ((hfin e).mem_toFinset.2 h6)
      have h6 : 0 < r j * (1 - (e + s) * r j) := by
        refine mul_pos (hr j) (sub_pos.2 ?_)
        calc (e + s) * r j < (r j)⁻¹ * r j := mul_lt_mul_of_pos_right (by linarith) (hr j)
          _ = 1 := inv_mul_cancel₀ (hr j).ne'
      have h7 : r j * ‖⟪v j, y⟫_ℂ‖ ^ 2 - (e + s) * (r j ^ 2 * ‖⟪v j, y⟫_ℂ‖ ^ 2) =
          r j * (1 - (e + s) * r j) * ‖⟪v j, y⟫_ℂ‖ ^ 2 := by ring
      rw [h7]
      refine ⟨by positivity, fun h8 ↦ ?_⟩
      simpa using (mul_eq_zero.1 h8).resolve_left h6.ne'
  have h5 := (hasSum_zero_iff_of_nonneg fun j ↦ (hterm j).1).1
    (le_antisymm h4 (h3.nonneg fun j ↦ (hterm j).1) ▸ h3)
  have h6 : y = 0 := by
    refine v.repr.injective (lp.ext (funext fun j ↦ ?_))
    rw [v.repr_apply_apply, map_zero, (hterm j).2 (congrFun h5 j)]
    rfl
  refine hx0 (Subtype.ext (hJ ?_))
  rw [← hRy, h6, map_zero, Submodule.coe_zero, map_zero]

/-- **`k + 1` eigenvalues at most `e` give Rayleigh bounds at level `k` arbitrarily close to
`e`**: the eigenvectors are approximated in the graph norm by vectors of the range of `J`. -/
theorem mem_ritzBounds_of_lt_ncard {k : ℕ} {e e' : ℝ} (hk : k < {j | (r j)⁻¹ - s ≤ e}.ncard)
    (he : e < e') : e' ∈ ritzBounds J T k := by
  classical
  obtain ⟨F, hF, hFk⟩ := Set.exists_subset_card_eq (Nat.succ_le_of_lt hk)
  have hfin : F.Finite := Set.finite_of_ncard_pos (by omega)
  have := hfin.fintype
  let q : 𝓗 → ℝ := fun y ↦ (⟪R y, y⟫_ℂ).re - (e' + s) * ‖R y‖ ^ 2
  have hq : Continuous q := by
    have := R.continuous
    fun_prop
  let y₀ : F → 𝓗 := fun j ↦ (((r j)⁻¹ : ℝ) : ℂ) • v j
  have hR₀ : ∀ c : F → ℂ, R (∑ j, c j • y₀ j) = ∑ j, c j • v j := fun c ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [y₀]
    rw [map_smul, map_smul, hv, smul_smul (((r j)⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul,
      inv_mul_cancel₀ (hr j).ne', Complex.ofReal_one, one_smul]
  have hon : Orthonormal ℂ fun j : F ↦ v j := v.orthonormal.comp _ Subtype.val_injective
  have hneg : ∀ c : F → ℂ, c ≠ 0 → q (∑ j, c j • y₀ j) < 0 := fun c hc ↦ by
    have h1 : ⟪∑ j, c j • (v j : 𝓗), ∑ j, c j • y₀ j⟫_ℂ =
        ((∑ j : F, (r j)⁻¹ * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : ∑ j, c j • y₀ j = ∑ j : F, (c j * ((r j)⁻¹ : ℝ)) • (v j : 𝓗) :=
        Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
      rw [h2, hon.inner_sum]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.conj_mul']
      ring
    have h2 : ‖∑ j, c j • (v j : 𝓗)‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
      have h3 := hon.inner_sum c c Finset.univ
      rw [inner_self_eq_norm_sq_to_K] at h3
      have h4 : ((‖∑ j, c j • (v j : 𝓗)‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine h3.trans (Finset.sum_congr rfl fun j _ ↦ Complex.conj_mul' _)
      exact_mod_cast h4
    simp only [q, hR₀, h1, h2, Complex.ofReal_re]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    refine Finset.sum_neg' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · have : (r i)⁻¹ - s ≤ e := hF i.property
      nlinarith [sq_nonneg ‖c i‖]
    · have h3 : (r j)⁻¹ - s ≤ e := hF j.property
      have h4 : 0 < ‖c j‖ ^ 2 := by
        have := norm_pos_iff.2 hj
        positivity
      nlinarith
  -- the form is negative on the combinations of nearby vectors as well
  let Φ : (F → 𝓗) → (F → ℂ) → ℝ := fun y c ↦ q (∑ j, c j • y j)
  have hΦ : Continuous (Function.uncurry Φ) := hq.comp (continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp continuous_snd).smul ((continuous_apply j).comp continuous_fst))
  have hK : IsCompact (Metric.sphere (0 : F → ℂ) 1) := isCompact_sphere _ _
  have hnear := hK.eventually_forall_of_forall_eventually (x₀ := y₀) (P := fun y c ↦ Φ y c < 0)
    fun c hc ↦ (hΦ.tendsto (y₀, c)).eventually_lt_const (hneg c fun h0 ↦ by simp [h0] at hc)
  obtain ⟨_, ⟨x, rfl⟩, hy⟩ := (DenseRange.piMap fun _ : F ↦ h.denseRange_add).inter_nhds_nonempty
    hnear
  have hneg' : ∀ c : F → ℂ, c ≠ 0 →
      (⟪J (∑ j, c j • x j), J (T (∑ j, c j • x j))⟫_ℂ).re <
        e' * ‖J (∑ j, c j • x j)‖ ^ 2 := fun c hc ↦ by
    have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
    have h1 := hy (((‖c‖⁻¹ : ℝ) : ℂ) • c) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne'])
    set z := ∑ j, c j • x j with hz
    have h2 : ∑ j, (((‖c‖⁻¹ : ℝ) : ℂ) • c) j • (J (T (x j)) + (s : ℂ) • J (x j)) =
        ((‖c‖⁻¹ : ℝ) : ℂ) • (J (T z) + (s : ℂ) • J z) := by
      simp only [hz, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      module
    change q (∑ j, (((‖c‖⁻¹ : ℝ) : ℂ) • c) j • (J (T (x j)) + (s : ℂ) • J (x j))) < 0 at h1
    have h3 : ∀ (t : ℝ) (y : 𝓗), q ((t : ℂ) • y) = t ^ 2 * q y := fun t y ↦ by
      simp only [q, map_smul, inner_smul_left, inner_smul_right, norm_smul, Complex.conj_ofReal,
        Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      ring
    rw [h2, h3] at h1
    have h4 : q (J (T z) + (s : ℂ) • J z) < 0 := by
      by_contra! h5
      exact absurd h1 (not_lt.2 (by positivity))
    simp only [q, h.apply_add] at h4
    rw [h.inner_eq, h.apply_add]
    linarith
  have hli : LinearIndependent ℂ x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! h0
    have h1 := hneg' c fun h2 ↦ by simp [h2] at h0
    simp [hc] at h1
  refine ⟨Submodule.span ℂ (Set.range x), ?_, fun z hz ↦ ?_⟩
  · rw [finrank_span_eq_card hli, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hFk]
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hz
    by_cases hc : c = 0
    · simp [hc]
    · exact (hneg' c hc).le

omit hr hv v

/-- **The min–max values are the eigenvalues.** Let `T` have a compact resolvent and `J` be
injective, and let `H` be the self-adjoint closure of `J x ↦ J T x`. The Hilbert space has an
orthonormal basis `v_k` with `H v_k = m_k v_k`, for `m_k` the `k`-th min–max value of `T`; the index
`k` runs over the levels for which `M` has a `(k + 1)`-dimensional subspace with a Rayleigh bound,
and finitely many `m_k` lie below every level. -/
theorem exists_hilbertBasis_ritzValue [CompleteSpace 𝓗] (hJ : Function.Injective J) :
    ∃ v : HilbertBasis {k | (ritzBounds J T k).Nonempty} ℂ 𝓗,
      (∀ k, (v k, (ritzValue J T k : ℂ) • v k) ∈ (operatorOn J T).closure.graph) ∧
      ∀ e, {k : {k | (ritzBounds J T k).Nonempty} | ritzValue J T k ≤ e}.Finite := by
  classical
  obtain ⟨η, v, r, hr, hv, hfin⟩ := h.exists_hilbertBasis_resolvent
  have hf : ∀ e, {j | (r j)⁻¹ - s ≤ e}.Finite := fun e ↦ by
    by_cases he : 0 < e + s
    · refine (hfin (e + s)⁻¹ (inv_pos.2 he)).subset fun j hj ↦ ?_
      exact inv_le_of_inv_le₀ (hr j) (by linarith [show (r j)⁻¹ - s ≤ e from hj])
    · refine Set.finite_empty.subset fun j hj ↦ ?_
      have h1 := inv_pos.2 (hr j)
      have h2 : (r j)⁻¹ - s ≤ e := hj
      linarith
  obtain ⟨S, σ, hS, hσ⟩ := exists_equiv_monotone _ hf
  have hcount := lt_ncard_iff_of_monotone hf hS hσ
  have hup : ∀ (k : S) (e : ℝ), (r (σ k))⁻¹ - s < e → e ∈ ritzBounds J T k := fun k e he ↦
    h.mem_ritzBounds_of_lt_ncard v hr hv ((hcount k _).2 ⟨k.property, le_rfl⟩) he
  have hlow : ∀ k e, e ∈ ritzBounds J T k → ∃ hk : k ∈ S, (r (σ ⟨k, hk⟩))⁻¹ - s ≤ e :=
    fun k e he ↦ (hcount k e).1 (h.lt_ncard_of_mem_ritzBounds v hr hv hJ hf he)
  have hSeq : S = {k | (ritzBounds J T k).Nonempty} := by
    ext k
    exact ⟨fun hk ↦ ⟨_, hup ⟨k, hk⟩ _ (lt_add_one _)⟩, fun ⟨e, he⟩ ↦ (hlow k e he).1⟩
  have hval : ∀ k : S, ritzValue J T k = (r (σ k))⁻¹ - s := fun k ↦ by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun e he ↦ ?_) ?_
    · exact csInf_le ⟨(r (σ k))⁻¹ - s, fun e' he' ↦ (hlow k e' he').2⟩ (hup k e he)
    · exact le_csInf ⟨_, hup k _ (lt_add_one _)⟩ fun e' he' ↦ (hlow k e' he').2
  subst hSeq
  refine ⟨HilbertBasis.mk (v.orthonormal.comp σ σ.injective)
    (by rw [σ.surjective.range_comp, v.dense_span]), fun k ↦ ?_, fun e ↦ ?_⟩
  · rw [hval, HilbertBasis.coe_mk]
    exact h.mem_graph_of_apply_eq (hr _).ne' (hv _)
  · simp only [hval]
    exact (hf e).preimage σ.injective.injOn

/-- **The spectrum is the set of the min–max values.** -/
theorem spectrumSet_eq [CompleteSpace 𝓗] (hJ : Function.Injective J) :
    spectrumSet (operatorOn J T).closure =
      (fun k ↦ (ritzValue J T k : ℂ)) '' {k | (ritzBounds J T k).Nonempty} := by
  obtain ⟨v, hv, -⟩ := h.exists_hilbertBasis_ritzValue hJ
  ext z
  rw [h.mem_spectrumSet_iff]
  constructor
  · rintro ⟨x, hx0, hx⟩
    obtain ⟨k, hk⟩ : ∃ k, ⟪v k, x⟫_ℂ ≠ 0 := by
      by_contra! h1
      refine hx0 (v.repr.injective (lp.ext (funext fun k ↦ ?_)))
      rw [v.repr_apply_apply, h1, map_zero]
      rfl
    refine ⟨k, k.property, ?_⟩
    have h1 := h.inner_symm_of_mem_graph (hv k) hx
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    exact mul_right_cancel₀ hk h1
  · rintro ⟨k, hk, rfl⟩
    exact ⟨v ⟨k, hk⟩, v.orthonormal.ne_zero _, hv ⟨k, hk⟩⟩

/-- **The lowest min–max value is the least point of the spectrum.** -/
theorem isGroundEnergy [CompleteSpace 𝓗] (hJ : Function.Injective J)
    (h0 : (ritzBounds J T 0).Nonempty) :
    IsGroundEnergy (operatorOn J T).closure (ritzValue J T 0) := by
  have hbdd : BddBelow (ritzBounds J T 0) := by
    refine ⟨-s, ?_⟩
    rintro e ⟨W, hW, hWe⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 (by
      rintro rfl
      simp at hW)
    have h1 := hWe x hx
    have h2 := h.re_inner_nonneg (J (T x) + (s : ℂ) • J x)
    rw [← h.inner_apply] at h2
    rw [h.inner_eq] at h1
    have h3 : 0 < ‖J x‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 fun h4 ↦ hx0 (hJ (h4.trans (map_zero J).symm))) 2
    by_contra! h4
    nlinarith
  refine ⟨h.isSelfAdjoint_closure, h.spectrumSet_eq hJ ▸ ⟨0, h0, rfl⟩, fun z hz ↦ ?_⟩
  rw [h.spectrumSet_eq hJ] at hz
  obtain ⟨k, hk, rfl⟩ := hz
  exact ⟨_, rfl, csInf_le_csInf hbdd hk (ritzBounds_anti k.zero_le)⟩

/-- **A spectral gap above a simple lowest eigenvalue.** If every Rayleigh bound at level `1` is at
least `m_0 + Δ`, `Δ > 0`, the lowest min–max value `m_0` is a simple eigenvalue of the self-adjoint
operator `H`, and the rest of the spectrum lies in `[m_0 + Δ, ∞)`. -/
theorem isGappedOperator [CompleteSpace 𝓗] (hJ : Function.Injective J)
    (h0 : (ritzBounds J T 0).Nonempty) {Δ : ℝ} (hΔ : 0 < Δ)
    (h1 : ∀ e ∈ ritzBounds J T 1, ritzValue J T 0 + Δ ≤ e) :
    IsGappedOperator (operatorOn J T).closure (ritzValue J T 0) Δ := by
  have hge : ∀ k, k ≠ 0 → (ritzBounds J T k).Nonempty →
      ritzValue J T 0 + Δ ≤ ritzValue J T k := fun k hk hne ↦
    le_csInf hne fun e he ↦ h1 e (ritzBounds_anti (Nat.one_le_iff_ne_zero.2 hk) he)
  obtain ⟨v, hv, -⟩ := h.exists_hilbertBasis_ritzValue hJ
  refine ⟨h.isSelfAdjoint_closure, h.spectrumSet_eq hJ ▸ ⟨0, h0, rfl⟩, ⟨v ⟨0, h0⟩,
    v.orthonormal.1 _, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩, hΔ, fun z hz hz0 ↦ ?_⟩
  · refine Submodule.mem_span_singleton.2 ⟨⟪v ⟨0, h0⟩, x⟫_ℂ, ?_⟩
    refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [v.repr_apply_apply, v.repr_apply_apply, inner_smul_right]
    by_cases hk : k = ⟨0, h0⟩
    · rw [hk, inner_self_eq_norm_sq_to_K, v.orthonormal.1]
      simp
    · rw [v.orthonormal.2 hk, mul_zero]
      have h2 := h.inner_symm_of_mem_graph (hv k) hx
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h2
      by_contra h3
      have h4 := Complex.ofReal_injective (mul_right_cancel₀ (Ne.symm h3) h2)
      exact absurd (h4 ▸ hge k (fun h5 ↦ hk (Subtype.ext h5)) k.property)
        (not_le.2 (lt_add_of_pos_right _ hΔ))
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h2 := (operatorOn J T).closure.graph.smul_mem c (hv ⟨0, h0⟩)
    rwa [Prod.smul_mk, smul_comm] at h2
  · rw [h.spectrumSet_eq hJ] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    exact ⟨_, rfl, hge k (fun h2 ↦ hz0 (by rw [h2])) hk⟩

end IsCompactResolvent

end ManyBody

end
