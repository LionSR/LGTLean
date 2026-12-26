/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.VacuumPairStep

/-!
# A vacuum with a gap next to a false vacuum of small energy

Let `H₀ = ∑_b h_b ≥ 0` be a sum of energies of the configurations of finitely many sites. It
vanishes on a configuration `a`, the vacuum, and is `θ μ |X|` at least inside every set `X` on a
second configuration `q`, the false vacuum, with a number `μ > 0` that can be arbitrarily small
compared with the energy `J` of the other configurations (`LGT.PatternGap.IsVacuumPair`). Let `V` be
a sum of small local operators that do not connect `a` and `q`, and that are invariant under a
symmetry exchanging `a` and `q` up to terms with a factor `μ / J`
(`LGT.PatternGap.IsExchange`).

`LGT.PatternGap.exists_vacuum_transform`: **there are a unitary operator `U` and a number `E` such
that `H₀ + V` is `E` on `U* 1_a` up to an error `η`, and `⟨ψ, (H₀ + V) ψ⟩` differs from
`E ‖ψ‖² + ⟨U ψ, H₀ U ψ⟩` by at most `C α ⟨U ψ, H₀ U ψ⟩ + η ‖ψ‖²`,** where `α` is the size of `V`.
The constants do not depend on `μ`, on `J` or on the number of the sites. The error `η` is
exponentially small in the least number `n₀` of sites on which an operator can connect `a` and `q`.
If the energy of `q` is not small inside sets with at least `n₀` sites, `η` can be chosen as small
as one likes.

In a large volume the false vacuum need not be close to an eigenvector, and nothing is claimed about
it.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {a q : 𝔼 → κ} {J θ μ : ℝ} {n₀ : ℕ} {𝒮 : Set (Finset 𝔼)} {Sm : Finset 𝔼 → Prop}
  {Λ : Finset 𝔼 → Set (B → ℝ)}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ω : B → ℝ}
  {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {d v r k : Finset 𝔼 → ℝ} {c A u : ℝ}

/-- The norm of the sum of the creators. -/
theorem IsPairStage.norm_creators_le (hs : IsPairStage h I J μ Sm Λ 𝒞 C c A u V K d v r k)
    (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 ≤ J) (hI : ∀ b, (I b).Nonempty)
    (hc : 0 ≤ c) : ‖∑ X, (K X + star (K X))‖ ≤ 3 * J * (Fintype.card 𝔼 * u) := by
  have hk0 := hs.creator_nonneg
  have h0 : K ∅ = 0 := by
    have h1 := hs.mul_creator ∅
    rwa [hp.lowCut_of_or hI (.inl rfl), one_mul] at h1
  have hn : ∀ X, ‖K X + star (K X)‖ ≤ 3 * (k X * J) := fun X ↦ by
    have ho : 0 ≤ k X * J := mul_nonneg (hk0 X) hJ
    have h1 := HasColumn.add (hs.creator_column X) (hp.hasColumn_star
      (fun h2 ↦ by
        have h3 := hs.mul_creator X
        rwa [hp.lowCut_of_or hI h2, one_mul] at h3) (hs.creator_mul X) ho (hs.creator_column X))
      fun _ ↦ zero_le_one
    refine norm_le_of_abs_re_inner_le (IsSelfAdjoint.add_star_self _) (by positivity) fun ψ ↦ ?_
    refine (abs_inner_le_of_column (ℓ := energyLabel h I X) (w := fun _ ↦ 3 * (k X * J))
      (IsSelfAdjoint.add_star_self _) (fun x F ↦ ?_)
        ((summable_norm_sq ψ).mul_left _)).trans (le_of_eq ?_)
    · have h2 := h1 (energyLabel h I X x) F
      simp only [Pi.one_apply, one_mul] at h2
      exact h2.trans (le_of_eq (by ring))
    · rw [tsum_mul_left, tsum_norm_sq]
  have h1 : ∀ X, ‖K X + star (K X)‖ ≤ ∑ e ∈ X, 3 * J * (Real.exp (c * X.card) * k X) := fun X ↦ by
    have hterm0 : ∀ e ∈ X, 0 ≤ 3 * J * (Real.exp (c * X.card) * k X) := fun _ _ ↦
      mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hk0 X))
    rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · rw [h0, star_zero, add_zero, norm_zero, Finset.sum_empty]
    · refine le_trans ?_ (Finset.single_le_sum hterm0 he)
      have h3 : k X ≤ Real.exp (c * X.card) * k X :=
        le_mul_of_one_le_left (hk0 X) (Real.one_le_exp (by positivity))
      calc _ ≤ 3 * (k X * J) := hn X
        _ = 3 * J * k X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ h1 X).trans ?_)
  have h3 : ∑ X, ∑ e ∈ X, 3 * J * (Real.exp (c * X.card) * k X) =
      3 * J * ∑ e, ∑ X with e ∈ X, Real.exp (c * X.card) * k X := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e ↦ Finset.univ.filter fun X ↦ e ∈ X)
      fun X e ↦ by simp]
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hs.creator_weight e).trans (le_of_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]

omit [Fintype 𝔼] in
theorem weightedEnergy_energyLabel (hω : ∀ b, 1 ≤ ω b) (hpos : ∀ b x, 0 ≤ h b x) (X : Finset 𝔼)
    (x : 𝔼 → κ) : weightedEnergy ω (energyLabel h I X x) =
      ∑ b, if I b ⊆ X then ω b * h b x else 0 :=
  Finset.sum_congr rfl fun b _ ↦ by
    rw [energyLabel, abs_of_nonneg (zero_le_one.trans (hω b))]
    split_ifs
    exacts [by rw [abs_of_nonneg (hpos b x)], by rw [abs_zero, mul_zero]]

/-- **The quadratic form of the interaction of a stage** is bounded by the whole energy. -/
theorem IsPairStage.abs_inner_le (hs : IsPairStage h I J μ Sm Λ 𝒞 C c A u V K d v r k)
    (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀) (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ)
    (hJ : 0 < J) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hμ : 0 ≤ μ)
    (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c) {χ : ConfigL2 𝔼 κ}
    (hχ : Summable fun x ↦ (∑ b, ω b * h b x) * ‖χ x‖ ^ 2) :
    |(⟪χ, (∑ X, withShift h I q V d X) χ⟫_ℂ).re| ≤
      2 * A / θ * ∑' x, (∑ b, ω b * h b x) * ‖χ x‖ ^ 2 := by
  classical
  have hpos : ∀ b x, 0 ≤ ω b * h b x := fun b x ↦
    mul_nonneg (zero_le_one.trans (hp.one_le b)) (hp.nonneg b x)
  have hv0 := hs.bounded.nonneg
  have hr0 := hs.shift_nonneg
  let y : Finset 𝔼 → ℝ := fun X ↦ v X / θ + r X / θ
  have hy0 : ∀ X, 0 ≤ y X := fun X ↦ add_nonneg (div_nonneg (hv0 X) hθ.le)
    (div_nonneg (hr0 X) hθ.le)
  have hyw : HasWeight c y (2 * A / θ) := fun e ↦ by
    have h1 : HasWeight c v A := hs.weight.of_le fun X ↦ by
      nlinarith [hv0 X, mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card) (hv0 X)]
    have h2 : HasWeight c r A := hs.shift_weight.of_le fun X ↦ by
      nlinarith [hr0 X, mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card) (hr0 X)]
    have hA0 : 0 ≤ A := le_trans (Finset.sum_nonneg fun X _ ↦
      mul_nonneg (Real.exp_pos _).le (hv0 X)) (h1 e)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((h1.add h2).const_mul (r := θ⁻¹) (by positivity)) e).trans (le_of_eq (by ring)))
    simp only [y]; ring
  have hsum : ∀ b, Summable fun x ↦ ω b * h b x * ‖χ x‖ ^ 2 := fun b ↦
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hpos b x) (sq_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun b _ ↦ hpos b x)
        (Finset.mem_univ b)) (sq_nonneg _)) hχ
  have hE : ∀ X, HasSum (fun x ↦ weightedEnergy ω (energyLabel h I X x) * ‖χ x‖ ^ 2)
      (∑ b, if I b ⊆ X then ∑' x, ω b * h b x * ‖χ x‖ ^ 2 else 0) := fun X ↦ by
    have h1 : HasSum (fun x ↦ ∑ b, if I b ⊆ X then ω b * h b x * ‖χ x‖ ^ 2 else 0)
        (∑ b, if I b ⊆ X then ∑' x, ω b * h b x * ‖χ x‖ ^ 2 else 0) := hasSum_sum fun b _ ↦ by
      split_ifs
      exacts [(hsum b).hasSum, hasSum_zero]
    refine h1.congr_fun fun x ↦ ?_
    rw [weightedEnergy_energyLabel hp.one_le hp.nonneg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  have hb0 : ∀ b, 0 ≤ ∑' x, ω b * h b x * ‖χ x‖ ^ 2 := fun b ↦
    tsum_nonneg fun x ↦ mul_nonneg (hpos b x) (sq_nonneg _)
  have hX : ∀ X, |(⟪χ, withShift h I q V d X χ⟫_ℂ).re| ≤
      y X * ∑ b, (if I b ⊆ X then ∑' x, ω b * h b x * ‖χ x‖ ^ 2 else 0) := fun X ↦ by
    by_cases hX0 : X = ∅ ∨ X ∉ 𝒮
    · have h1 : withShift h I q V d X = 0 := by
        have h2 := hs.mul_low X
        have h3 : d X = 0 := by
          rcases hX0 with rfl | h3
          exacts [hs.shift_empty, h𝒞.eq_zero_of_notMem h3 (hs.shift_mem X)]
        rw [hp.lowCut_of_or hI hX0, mul_one] at h2
        rw [withShift, h2, h3, Complex.ofReal_zero, zero_smul, add_zero]
      rw [h1]
      simp only [_root_.zero_apply, inner_zero_right, Complex.zero_re, abs_zero]
      exact mul_nonneg (hy0 _) (Finset.sum_nonneg fun b _ ↦ by
        split_ifs
        exacts [hb0 b, le_rfl])
    · push Not at hX0
      have h1 := hasColumn_withShift hp hJ hθ hθ1 hX0.2 hX0.1 (hv0 X) (hr0 X) (hs.bounded.column X)
        (hs.mul_low X) (hs.shift_le X) hμ (hs.shift_large X)
      have h2 : IsSelfAdjoint (withShift h I q V d X) := (hs.isSelfAdjoint X).add
        (IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_cut _))
      have h3 := abs_inner_le_of_column (ℓ := energyLabel h I X)
        (w := fun l ↦ y X * weightedEnergy ω l) h2 (fun x F ↦ by
          have h4 := h1 (energyLabel h I X x) F
          simp only [Pi.one_apply, one_mul, add_zero] at h4
          exact h4) (ψ := χ) (by simpa only [mul_assoc] using (hE X).summable.mul_left (y X))
      simp only [mul_assoc, tsum_mul_left, (hE X).tsum_eq] at h3 ⊢
      exact h3
  calc |(⟪χ, (∑ X, withShift h I q V d X) χ⟫_ℂ).re|
      = |∑ X, (⟪χ, withShift h I q V d X χ⟫_ℂ).re| := by
        rw [_root_.sum_apply, inner_sum, Complex.re_sum]
    _ ≤ ∑ X, y X * ∑ b, (if I b ⊆ X then ∑' x, ω b * h b x * ‖χ x‖ ^ 2 else 0) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ ↦ hX X)
    _ = ∑ b, (∑ X, if I b ⊆ X then y X else 0) * ∑' x, ω b * h b x * ‖χ x‖ ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun X _ ↦ by split_ifs <;> simp
    _ ≤ ∑ b, 2 * A / θ * ∑' x, ω b * h b x * ‖χ x‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_ (hb0 b)
        obtain ⟨e, he⟩ := hI b
        refine le_trans ?_ (hyw e)
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun X _ ↦ ?_
        have h1 : y X ≤ Real.exp (c * X.card) * y X :=
          le_mul_of_one_le_left (hy0 X) (Real.one_le_exp (by positivity))
        by_cases hb : I b ⊆ X
        · rw [ite_eq_left hb, ite_eq_left (hb he)]; exact h1
        · rw [ite_eq_right hb]
          split_ifs
          exacts [(hy0 X).trans h1, le_rfl]
    _ = 2 * A / θ * ∑' x, (∑ b, ω b * h b x) * ‖χ x‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun b _ ↦ hsum b]
        simp only [Finset.sum_mul]

variable {f : Finset 𝔼 → (B → ℝ) → B → ℝ}

/-- **The final stage**: the interaction is transformed to a constant, a small remainder and an
interaction that vanishes on the vacuum. The transformation is quasi-local, and its inverse is
quasi-local in the norm. -/
theorem exists_final_stage {κ₀ δ α η : ℝ} (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀)
    (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hC : IsExchange ω h I μ a q Sm 𝒞 C f) (hJ : 0 < J)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hμ : 0 < μ) (hI : ∀ b, (I b).Nonempty) (hn₀ : 0 < n₀)
    (hκ : 0 < κ₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδκ : 16 * δ ≤ κ₀ / 2)
    (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X)) (hVe : V ∅ = 0)
    (hVg : ∀ X, Sm X → HasEnergyColumn h I J X (V X - conj C (V X)) (μ / J * v X))
    (hw : HasWeight κ₀ v α) (hα0 : 0 ≤ α) (hα : 12000000000 * α ≤ θ ^ 2 * δ ^ 4)
    (hA : 4 * α / δ + 36000 * (α / (θ * δ ^ 3)) ≤ θ / 32) (hη : 0 < η)
    (hη' : 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) ≤ η ∨
      ∀ X : Finset 𝔼, n₀ ≤ X.card → ¬Sm X) :
    ∃ (U W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E c : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (d' v' r' k' : Finset 𝔼 → ℝ) (u' : ℝ),
      0 ≤ c ∧ IsPairStage h I J μ Sm Λ 𝒞 C c (4 * α / δ + 36000 * (α / (θ * δ ^ 3))) u'
        V' K' d' v' r' k' ∧ ‖W‖ ≤ η ∧
      IsEquivalent (fun x ↦ ∑ b, ω b * h b x) U (∑ X, V X)
        ((E : ℂ) • 1 + W + ∑ X, withShift h I q V' d' X) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (4000 * (α / (θ * δ ^ 2))) U ∧
      (∀ ρ, κ₀ / 4 ≤ ρ → ρ ≤ κ₀ / 2 →
        IsNormLocal 𝒞 ρ (ρ - κ₀ / 4) (4000 * (α / (θ * δ ^ 2))) (star U)) ∧ κ₀ / 2 ≤ c := by
  have hv0 := hV.nonneg
  -- the first stage
  have hwδ := hw.one_add_card_mul hv0 hδ hδ1 hα0
  have hzero : ∀ X, withShift h I q (fun _ ↦ (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
      (fun _ ↦ 0) X = 0 := fun X ↦ by simp [withShift]
  obtain ⟨E₀, R₀, V₀, K₀, d₀, hst, hsum, hR₀, hR₀0⟩ := exists_stage
    (V := fun _ ↦ (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (d := fun _ ↦ 0) (v := fun _ ↦ 0)
    (r := fun _ ↦ 0) (T := V) (τ := v) (c := κ₀ - δ) (A := 4 * α / δ) (u := α) h𝒞 hp hC hJ hμ.le
    hn₀ (by linarith) (isBoundedFamily_zero hJ) (fun _ ↦ .zero _) (fun _ ↦ zero_mul _)
    (fun X _ ↦ by
      rw [conj_zero, sub_zero, mul_zero]
      exact HasColumn.zero fun l ↦ by simp)
    (fun _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ _ ↦ rfl) rfl
    (fun X ↦ by rw [Complex.ofReal_zero, zero_smul]; exact Submodule.zero_mem _) hV hVs hVe hVg
    (fun e ↦ by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
        (((hwδ.const_mul (r := 2) zero_le_two) e).trans (le_of_eq (by ring)))
      ring)
    (fun e ↦ by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) ((hwδ e).trans ?_)
      · ring
      · have h1 : 0 ≤ α / δ := by positivity
        have h2 : 2 / δ * α = 2 * (α / δ) := by ring
        have h3 : 4 * α / δ = 4 * (α / δ) := by ring
        rw [h2, h3]; linarith)
    (hw.mono hv0 (by linarith) le_rfl)
  simp only [hzero, Finset.sum_const_zero, zero_add] at hsum
  set P : ℝ := J * (Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) with hP
  have hP0 : 0 ≤ P := by positivity
  have hα1 : α ≤ 1 / 4 := by
    have h4 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
    have h5 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le hδ1
    have h6 : θ ^ 2 * δ ^ 4 ≤ 1 := by
      calc _ ≤ 1 * δ ^ 4 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ 1 := by rwa [one_mul]
    linarith
  -- the number of steps
  have hlim : Tendsto (fun n : ℕ ↦ 3 * J * (Fintype.card 𝔼 * (α * (1 / 32 : ℝ) ^ n))) atTop
      (𝓝 (3 * J * (Fintype.card 𝔼 * (α * 0)))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul α).const_mul
      _).const_mul _
  rw [mul_zero, mul_zero, mul_zero] at hlim
  -- the size of the creators that remain: `η`, or `P` if it is not zero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 3 * J * (Fintype.card 𝔼 * (α * (1 / 32 : ℝ) ^ n)) ≤ η ∧
      (3 * J * (Fintype.card 𝔼 * (α * (1 / 32 : ℝ) ^ n)) ≤ P) := by
    rcases (Nat.eq_zero_or_pos (Fintype.card 𝔼)) with h0 | h0
    · refine ⟨0, ?_, ?_⟩ <;> rw [h0, Nat.cast_zero, zero_mul, mul_zero]
      exacts [hη.le, hP0]
    · have hP1 : 0 < P := by
        have : (0 : ℝ) < Fintype.card 𝔼 := by exact_mod_cast h0
        positivity
      exact ((hlim.eventually_le_const hη).and (hlim.eventually_le_const hP1)).exists
  obtain ⟨U, R, E, V', K', d', v', r', k', hs', hR, hR0, hU, hF, hQ, hN⟩ :=
    hst.exists_iterate h𝒞 hp hC hJ hθ hθ1 hμ hI hn₀ hδ hδ1 (c' := κ₀ / 2) (by positivity)
      (by linarith) (by positivity) hα0 hα hA n
  have hcn : 0 ≤ κ₀ / 2 + 8 * δ * (1 / 2) ^ n := by positivity
  have hK := hs'.norm_creators_le hp hJ.le hI hcn
  have hUV : IsEquivalent (fun x ↦ ∑ b, ω b * h b x) U (∑ X, V X)
      (((E₀ + E : ℝ) : ℂ) • 1 + (U * R₀ * star U + R + ∑ X, (K' X + star (K' X))) +
        ∑ X, withShift h I q V' d' X) := by
    have h1 := hU.add ((E₀ : ℂ) • 1 + R₀)
    rw [← hsum] at h1
    refine cast (congrArg _ ?_) h1
    have h2 : U * ((E₀ : ℂ) • 1 + R₀) * star U = (E₀ : ℂ) • 1 + U * R₀ * star U := by
      rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc,
        (Unitary.mem_iff.1 hU.mem_unitary).2]
    rw [h2]
    push_cast
    rw [add_smul]
    abel
  have hAle : 4 * α / δ + 36000 * (α / (θ * δ ^ 3)) * (1 - (1 / 2) ^ (2 * n)) ≤
      4 * α / δ + 36000 * (α / (θ * δ ^ 3)) :=
    add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
      (by linarith [show (0 : ℝ) ≤ (1 / 2) ^ (2 * n) by positivity]))
  refine ⟨U, _, _, _, V', K', d', v', r', k', _, hcn,
    { hs' with
      weight := hs'.weight.mono (fun X ↦ mul_nonneg (by positivity) (hs'.bounded.nonneg X)) le_rfl
        hAle
      shift_weight := hs'.shift_weight.mono
        (fun X ↦ mul_nonneg (by positivity) (hs'.shift_nonneg X)) le_rfl hAle }, ?_, hUV, hF, ?_,
    ?_, by linarith [show (0 : ℝ) ≤ 8 * δ * (1 / 2) ^ n by positivity]⟩
  · rcases hη' with h0 | h0
    · -- the remainder on large sets
      have h1 : ‖R₀‖ ≤ P := by
        refine hR₀.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
          (Nat.cast_nonneg _)) hJ.le)
        have h2 : Real.exp (-((κ₀ - δ) * n₀)) ≤ Real.exp (-(κ₀ / 2 * n₀)) :=
          Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith)
            (Nat.cast_nonneg _)))
        calc _ ≤ Real.exp (-(κ₀ / 2 * n₀)) * 1 :=
              mul_le_mul h2 (by linarith) (by positivity) (Real.exp_pos _).le
          _ = _ := mul_one _
      have h2 : ‖R‖ ≤ P := hR.trans (mul_le_of_le_one_right hP0
        (by linarith [show (0 : ℝ) ≤ (1 / 2) ^ n by positivity]))
      have h3 : 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) = 3 * P := by rw [hP]; ring
      rw [h3] at h0
      refine (norm_add₃_le).trans ?_
      linarith [(norm_unitary_conj_le hU.mem_unitary R₀).trans h1, hK.trans hn.2]
    · rw [hR₀0 h0, hR0 h0, mul_zero, zero_mul, zero_add, zero_add]
      exact hK.trans hn.1
  · refine (hQ.mono_left (by linarith)).mono
      (by linarith [show (0 : ℝ) ≤ 8 * δ * (1 / 2) ^ n by positivity]) ?_
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [show (0 : ℝ) ≤ (1 / 2) ^ n by positivity])
  · have h1 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    have h2 : 0 ≤ δ * (1 / 2) ^ n := by positivity
    refine fun ρ hρ hρc ↦ (hN ρ (by linarith) (by linarith)).mono (by linarith) ?_
    exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- **A vacuum with a gap next to a false vacuum.** For all `κ₀ > 0` and `0 < θ ≤ 1` there are
`a₀ > 0` and `C₀ ≥ 0` with `C₀ a₀ ≤ 1 / 4` and the following property. Let `h_b ≥ 0` be energies
with a vacuum `a` and a false vacuum `q` whose energy is at least `θ μ |X|` inside `X`
for the sets `X` of a class `𝒮`, for example connected sets
(`LGT.PatternGap.IsVacuumPair`), `μ > 0`. Let `𝒞_X` be spaces of local operators that are constants
on `a` and on `q` and do not connect them on fewer than `n₀` sites
(`LGT.PatternGap.IsVacuumSpace`), and let `C` exchange `a` and `q`
(`LGT.PatternGap.IsExchange`). Let `V_X ∈ 𝒞_X` be self-adjoint with the bounds `v_X` relative to the
energy, let `V_X - C V_X C*` have the bounds `(μ / J) v_X` on small sets, and
`∑_{X ∋ e} e^{κ₀ |X|} v_X ≤ α ≤ a₀` for every site `e`. Let `η > 0`, and let
`η ≥ 3 J |𝔼| e^{-κ₀ n₀ / 2}`, or let the sets with at least `n₀` sites not be small. With
`H₀ = ∑_b ω_b h_b` and `H = H₀ + ∑_X V_X` there are a unitary operator `U` and a number `E` such
that

* `U` preserves the closed spaces that all `𝒞_X` preserve, and `U*` the domain of `H₀`;
* if `U ψ` vanishes outside the configurations of energy zero, then `‖H ψ - E ψ‖ ≤ η ‖ψ‖`;
* `|⟨ψ, H ψ⟩ - E ‖ψ‖² - ⟨U ψ, H₀ U ψ⟩| ≤ C₀ α ⟨U ψ, H₀ U ψ⟩ + η ‖ψ‖²` for `ψ` in the domain of
  `H`;
* `U` is quasi-local with the size `C₀ α`.

The constants depend on `κ₀` and `θ` only, and not on `μ`. -/
theorem exists_vacuum_transform {κ₀ : ℝ} (hκ : 0 < κ₀) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ a₀ C₀ : ℝ, 0 < a₀ ∧ 0 ≤ C₀ ∧ C₀ * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {ω : B → ℝ} {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {a q : 𝔼 → κ} {J μ : ℝ}
      {n₀ : ℕ} {𝒮 : Set (Finset 𝔼)} {Sm : Finset 𝔼 → Prop} {Λ : Finset 𝔼 → Set (B → ℝ)}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : Finset 𝔼 → (B → ℝ) → B → ℝ}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {α η : ℝ},
      0 < J → 0 < μ → 0 < n₀ → (∀ b, (I b).Nonempty) → IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀ →
      IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ → IsExchange ω h I μ a q Sm 𝒞 C f →
      IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) → V ∅ = 0 →
      (∀ X, Sm X → HasEnergyColumn h I J X (V X - conj C (V X)) (μ / J * v X)) →
      HasWeight κ₀ v α → 0 ≤ α → α ≤ a₀ → 0 < η →
      (3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) ≤ η ∨
        ∀ X : Finset 𝔼, n₀ ≤ X.card → ¬Sm X) →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
        (∀ χ ξ : ConfigL2 𝔼 κ, (∀ x, ξ x = (∑ b, ω b * h b x : ℝ) * χ x) →
          ∃ φ : ConfigL2 𝔼 κ, ∀ x, φ x = (∑ b, ω b * h b x : ℝ) * star U χ x) ∧
        (∀ ψ, (∀ x, (∃ b, h b x ≠ 0) → U ψ x = 0) → ∃ φ : ConfigL2 𝔼 κ, ‖φ‖ ≤ η * ‖ψ‖ ∧
          ∀ x, (∑ b, ω b * h b x : ℝ) * ψ x + (∑ X, V X) ψ x = E * ψ x + φ x) ∧
        (∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, ω b * h b x : ℝ) * ψ x) →
          Summable (fun x ↦ (∑ b, ω b * h b x) * ‖U ψ x‖ ^ 2) ∧
          |(⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 - ∑' x, (∑ b, ω b * h b x) * ‖U ψ x‖ ^ 2| ≤
            C₀ * α * ∑' x, (∑ b, ω b * h b x) * ‖U ψ x‖ ^ 2 + η * ‖ψ‖ ^ 2) ∧
        IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (C₀ * α) U := by
  -- the constants
  set m : ℝ := min κ₀ 1 with hm
  have hm0 : 0 < m := lt_min hκ one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmκ : m ≤ κ₀ := min_le_left _ _
  set δ : ℝ := m / 32 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  set b₀ : ℝ := 4 / δ + 36000 / (θ * δ ^ 3) with hb₀
  have hb0 : 0 < b₀ := by positivity
  set C₀ : ℝ := 2 * b₀ / θ + 4000 / (θ * δ ^ 2) with hC₀
  have hC0 : 0 < C₀ := by positivity
  refine ⟨min (min (θ ^ 2 * δ ^ 4 / 12000000000) (θ / (32 * b₀))) (1 / (4 * C₀)), C₀,
    lt_min (lt_min (by positivity) (by positivity)) (by positivity), hC0.le, ?_, ?_⟩
  · calc _ ≤ C₀ * (1 / (4 * C₀)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
      _ = 1 / 4 := by field_simp
  intro 𝔼 κ B _ _ _ ω h I a q J μ n₀ 𝒮 Sm Λ 𝒞 C f V v α η hJ hμ hn₀ hI h𝒞 hp hC hV hVs hVe hVg hw
    hα0 hα hη hη'
  have hα1 : 12000000000 * α ≤ θ ^ 2 * δ ^ 4 := by
    have h1 := hα.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by norm_num)] at h1
    linarith
  have hαb : 4 * α / δ + 36000 * (α / (θ * δ ^ 3)) = b₀ * α := by rw [hb₀]; ring
  have hα2 : 4 * α / δ + 36000 * (α / (θ * δ ^ 3)) ≤ θ / 32 := by
    have h1 := hα.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [hαb]; linarith
  obtain ⟨U, W, E, c, V', K', d', v', r', k', u', hc0, hs', hW, hU, hF, hQ, -, -⟩ :=
    exists_final_stage h𝒞 hp hC hJ hθ hθ1 hμ hI hn₀ hκ hδ0 hδ1 (by rw [hδ]; linarith) hV hVs hVe
      hVg hw hα0 hα1 hα2 hη hη'
  rw [hαb] at hs'
  have hC1 : 2 * (b₀ * α) / θ ≤ C₀ * α := by
    have h1 : C₀ * α = 2 * (b₀ * α) / θ + 4000 * (α / (θ * δ ^ 2)) := by rw [hC₀]; ring
    rw [h1]
    linarith [show 0 ≤ 4000 * (α / (θ * δ ^ 2)) by positivity]
  have hC2 : 4000 * (α / (θ * δ ^ 2)) ≤ C₀ * α := by
    have h1 : C₀ * α = 2 * (b₀ * α) / θ + 4000 * (α / (θ * δ ^ 2)) := by rw [hC₀]; ring
    rw [h1]
    linarith [show 0 ≤ 2 * (b₀ * α) / θ by positivity]
  have hpos : ∀ b x, 0 ≤ ω b * h b x := fun b x ↦
    mul_nonneg (zero_le_one.trans (hp.one_le b)) (hp.nonneg b x)
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU.mem_unitary).1
  have hUin : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (hU2 φ)
  have hUnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hUin]
  have hUn := norm_le_one_of_mem_unitary hU.mem_unitary
  refine ⟨U, E, hU.mem_unitary, hF, hU.exists_star, fun ψ hψ ↦ ?_, fun ψ φ hφ ↦ ?_,
    hQ.mono le_rfl hC2⟩
  · -- the vacuum
    have hV0 : (∑ X, withShift h I q V' d' X) (U ψ) = 0 := by
      rw [_root_.sum_apply]
      refine Finset.sum_eq_zero fun X _ ↦ ?_
      have h1 : vacCut h I a X (U ψ) = U ψ := lp.ext (funext fun x ↦ by
        rw [vacCut, labelCut_apply]
        split_ifs with hx
        · rfl
        · refine (hψ x ?_).symm
          by_contra h0
          push Not at h0
          refine hx (funext fun b ↦ ?_)
          rw [energyLabel, energyLabel, h0 b, hp.zero b])
      have h2 : withShift h I q V' d' X * vacCut h I a X = 0 := by
        have h3 : V' X * vacCut h I a X = 0 := by
          rw [← hp.lowCut_mul_vacCut, ← mul_assoc, hs'.mul_low, zero_mul]
        rw [withShift, add_mul, h3, zero_add, smul_mul_assoc]
        rcases X.eq_empty_or_nonempty with rfl | hX
        · rw [hs'.shift_empty, Complex.ofReal_zero, zero_smul]
        · by_cases hXS : X ∈ 𝒮
          · rw [hp.vacCut_mul_vacCut_ne' hXS hX, smul_zero]
          · rw [h𝒞.eq_zero_of_notMem hXS (hs'.shift_mem X), Complex.ofReal_zero, zero_smul]
      rw [← h1]
      exact DFunLike.congr_fun h2 (U ψ)
    have h1 := hU.star_apply (χ := U ψ) (ξ := 0) fun x ↦ by
      by_cases hx : ∃ b, h b x ≠ 0
      · rw [hψ x hx, mul_zero]; rfl
      · push Not at hx
        simp [hx]
    refine ⟨star U (W (U ψ)), ?_, fun x ↦ ?_⟩
    · have h2 : ‖star U‖ ≤ 1 := by rwa [norm_star]
      calc ‖star U (W (U ψ))‖ ≤ ‖star U‖ * ‖W (U ψ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖W (U ψ)‖ := mul_le_of_le_one_left (norm_nonneg _) h2
        _ ≤ ‖W‖ * ‖U ψ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * ‖ψ‖ := by rw [hUnorm]; exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
    · have h2 := h1 x
      rw [hU2, zero_add] at h2
      rw [h2]
      have h3 : ((E : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + W +
          ∑ X, withShift h I q V' d' X) (U ψ) = (E : ℂ) • U ψ + W (U ψ) := by
        change (E : ℂ) • U ψ + W (U ψ) + (∑ X, withShift h I q V' d' X) (U ψ) = _
        rw [hV0, add_zero]
      rw [h3, map_add, map_smul, hU2]
      rfl
  · -- the energy
    set χ := U ψ with hχ
    set A' := ∑ X, withShift h I q V' d' X with hA'
    set ξ := U φ + U ((∑ X, V X) ψ) -
      ((E : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + W + A') χ with hξ
    have hξd : ∀ x, ξ x = (∑ b, ω b * h b x : ℝ) * χ x := fun x ↦ by
      have h1 := hU.isConjugate ψ φ hφ x
      rw [hξ, lp.coeFn_sub, Pi.sub_apply, h1]
      ring
    have hχsum : HasSum (fun x ↦ (∑ b, ω b * h b x) * ‖χ x‖ ^ 2) (⟪χ, ξ⟫_ℂ).re := by
      have h1 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) χ ξ)
      refine h1.congr_fun fun x ↦ ?_
      rw [hξd x, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 := hs'.abs_inner_le h𝒞 hp hJ hθ hθ1 hμ.le hI hc0 hχsum.summable
    have hn2 : ‖χ‖ = ‖ψ‖ := hUnorm ψ
    set D := ∑' x, (∑ b, ω b * h b x) * ‖χ x‖ ^ 2 with hD
    have hD0 : 0 ≤ D := tsum_nonneg fun x ↦
      mul_nonneg (Finset.sum_nonneg fun b _ ↦ hpos b x) (sq_nonneg _)
    have h3 : (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re = D + E * ‖χ‖ ^ 2 + (⟪χ, W χ⟫_ℂ).re +
        (⟪χ, A' χ⟫_ℂ).re := by
      have h4 : U (φ + (∑ X, V X) ψ) = ξ + ((E : ℂ) • χ + W χ + A' χ) := by
        rw [map_add, hξ]
        change _ = _ - ((E : ℂ) • χ + W χ + A' χ) + _
        rw [sub_add_cancel]
      rw [← hUin, h4, inner_add_right, inner_add_right, inner_add_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.add_re, Complex.add_re,
        ← hχsum.tsum_eq]
      have h5 : ((E : ℂ) * ((‖χ‖ : ℝ) : ℂ) ^ 2).re = E * ‖χ‖ ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      change _ + (((E : ℂ) * ((‖χ‖ : ℝ) : ℂ) ^ 2).re + _ + _) = _
      rw [h5]
      ring
    have h6 : |(⟪χ, W χ⟫_ℂ).re| ≤ η * ‖χ‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      calc ‖χ‖ * ‖W χ‖ ≤ ‖χ‖ * (η * ‖χ‖) := mul_le_mul_of_nonneg_left
            ((W.le_opNorm χ).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _)))
              (norm_nonneg _)
        _ = _ := by ring
    have h7 : |(⟪χ, A' χ⟫_ℂ).re| ≤ C₀ * α * D := h2.trans (mul_le_mul_of_nonneg_right hC1 hD0)
    refine ⟨hχsum.summable, ?_⟩
    rw [h3, ← hn2]
    refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_add_le _ _).trans (add_le_add h7 h6))
    ring

end PatternGap

end LGT

end
