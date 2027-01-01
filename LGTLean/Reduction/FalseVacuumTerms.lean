/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.VacuumPairGap

/-!
# The false vacuum is an eigenvector up to terms on large sets

A stage of the block-diagonalization above a vacuum `a` and a false vacuum `q`
(`LGT.PatternGap.IsPairStage`) treats `q` as a low configuration inside small sets only. So the
interaction of the stage acts on `q` as a number on every small set, and

`LGT.PatternGap.IsPairStage.exists_falseVacuum_terms`: **there are self-adjoint local operators
`G_X`, which vanish on the small sets `X`, such that the interaction minus `∑_X G_X` has the
configuration `q` as an eigenvector.** The norm of `G_X` is at most `3 v_X` times the energy of `q`
inside `X`, or `J` if this is larger, where `v_X` are the bounds of the stage. They are summable
with an exponential weight in the number of the sites, and so the operators on the sets that are not
small are exponentially small in the least number of sites of such a set
(`LGT.PatternGap.sum_norm_le_of_large`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-- A column bound gives a bound of the norm on the states with one label. -/
theorem HasColumn.norm_mul_labelCut_le {X L : Type*} {ℓ : X → L} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {w : L → ℝ} (hT : HasColumn ℓ 1 T w) (l : L) : ‖T * labelCut ℓ l‖ ≤ w l := by
  classical
  have hw : 0 ≤ w l := by simpa using hT l ∅
  refine ContinuousLinearMap.opNorm_le_bound _ hw fun ψ ↦ ?_
  set φ := (T * labelCut ℓ l) ψ with hφ
  refine le_of_sq_le_sq ?_ (mul_nonneg hw (norm_nonneg _))
  rw [← tsum_norm_sq φ]
  refine Real.tsum_le_of_sum_le (fun x ↦ sq_nonneg _) fun s ↦ ?_
  set y := ∑ l' ∈ s.image ℓ, labelCut ℓ l' φ with hy
  have h1 : ∀ x ∈ s, y x = φ x := fun x hx ↦ by
    rw [hy, lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_single (ℓ x) (fun l' _ hl ↦ by rw [labelCut_apply, ite_eq_right hl.symm])
        fun h ↦ absurd (Finset.mem_image_of_mem ℓ hx) h, labelCut_apply, ite_eq_left rfl]
  have h2 : ‖y‖ ≤ w l * ‖ψ‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l' ∈ s.image ℓ, ‖labelCut ℓ l' φ‖
        ≤ ∑ l' ∈ s.image ℓ, ‖labelCut ℓ l' * T * labelCut ℓ l‖ * ‖ψ‖ :=
          Finset.sum_le_sum fun l' _ ↦ (labelCut ℓ l' * T * labelCut ℓ l).le_opNorm ψ
      _ = (∑ l' ∈ s.image ℓ, ‖labelCut ℓ l' * T * labelCut ℓ l‖) * ‖ψ‖ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using hT l (s.image ℓ)) (norm_nonneg _)
  calc ∑ x ∈ s, ‖φ x‖ ^ 2 = ∑ x ∈ s, ‖y x‖ ^ 2 :=
        Finset.sum_congr rfl fun x hx ↦ by rw [h1 x hx]
    _ ≤ ∑' x, ‖y x‖ ^ 2 := (FluxTail.summable_norm_sq y).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    _ = ‖y‖ ^ 2 := tsum_norm_sq y
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) h2 2

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {a q : 𝔼 → κ} {J θ μ : ℝ} {n₀ : ℕ} {𝒮 : Set (Finset 𝔼)} {Sm : Finset 𝔼 → Prop}
  {Λ : Finset 𝔼 → Set (B → ℝ)}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ω : B → ℝ}
  {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {d v r k : Finset 𝔼 → ℝ} {c A u : ℝ}

omit [Fintype 𝔼] [Fintype B] in
theorem vacCut_ketL2 (p : 𝔼 → κ) (X : Finset 𝔼) : vacCut h I p X (ketL2 p) = ketL2 p := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  rw [vacCut, labelCut_apply, ketL2_apply]
  by_cases hx : x = p
  · rw [hx, ite_eq_left rfl]
  · rw [ite_eq_right hx, ite_self]

/-- **The terms on large sets.** There are self-adjoint operators `G_X ∈ 𝒞_X`, which vanish on the
small sets, such that `q` is an eigenvector of the interaction of the stage minus `∑_X G_X`. -/
theorem IsPairStage.exists_falseVacuum_terms (hs : IsPairStage h I J μ Sm Λ 𝒞 C c A u V K d v r k)
    (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀) (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) :
    ∃ G : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      (∀ X, G X ∈ 𝒞 X) ∧ (∀ X, IsSelfAdjoint (G X)) ∧ (∀ X, Sm X → G X = 0) ∧
      (∀ X, ‖G X‖ ≤ 3 * (v X * max (labelEnergy (energyLabel h I X q)) J)) ∧
      (∑ X, withShift h I q V d X - ∑ X, G X) (ketL2 q) = ((∑ X, d X : ℝ) : ℂ) • ketL2 q := by
  classical
  let P : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := vacCut h I q
  have hPs : ∀ X, star (P X) = P X := fun X ↦ star_vacCut
  have hPq : ∀ X, P X (ketL2 q) = ketL2 q := vacCut_ketL2 q
  have hP1 : ∀ X, ‖P X‖ ≤ 1 := fun X ↦ norm_labelCut_le _
  let G : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦
    if Sm X then 0 else V X * P X + P X * V X - P X * V X * P X
  have hw : ∀ X, 0 ≤ v X * max (labelEnergy (energyLabel h I X q)) J := fun X ↦
    mul_nonneg (hs.bounded.nonneg X) (le_max_of_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  refine ⟨G, fun X ↦ ?_, fun X ↦ ?_, fun X hX ↦ ite_eq_left hX, fun X ↦ ?_, ?_⟩
  · by_cases hX : Sm X
    · rw [show G X = 0 from ite_eq_left hX]; exact Submodule.zero_mem _
    · rw [show G X = _ from ite_eq_right hX]
      have h1 := hs.bounded.mem X
      exact Submodule.sub_mem _ (Submodule.add_mem _ (h𝒞.mul_vacCut_mem q h1)
        (h𝒞.vacCut_mul_mem q h1)) (h𝒞.mul_vacCut_mem q (h𝒞.vacCut_mul_mem q h1))
  · by_cases hX : Sm X
    · rw [show G X = 0 from ite_eq_left hX]; exact .zero _
    · rw [show G X = _ from ite_eq_right hX, IsSelfAdjoint]
      simp only [star_sub, star_add, star_mul, hPs, (hs.isSelfAdjoint X).star_eq, mul_assoc]
      abel
  · by_cases hX : Sm X
    · rw [show G X = 0 from ite_eq_left hX, norm_zero]
      exact mul_nonneg (by norm_num) (hw X)
    · rw [show G X = _ from ite_eq_right hX]
      have h1 : ‖V X * P X‖ ≤ v X * max (labelEnergy (energyLabel h I X q)) J :=
        HasColumn.norm_mul_labelCut_le (hs.bounded.column X) _
      have h2 : ‖P X * V X‖ = ‖V X * P X‖ := by
        rw [← norm_star, star_mul, hPs, (hs.isSelfAdjoint X).star_eq]
      have h3 : ‖P X * V X * P X‖ ≤ ‖V X * P X‖ := by
        rw [mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hP1 X))
      refine (norm_sub_le _ _).trans ?_
      have h4 := norm_add_le (V X * P X) (P X * V X)
      linarith
  · rw [← Finset.sum_sub_distrib, _root_.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    change V X (ketL2 q) + (d X : ℂ) • P X (ketL2 q) - G X (ketL2 q) = _
    rw [hPq]
    by_cases hX : Sm X
    · have h1 : V X (ketL2 q) = 0 := by
        have h2 : V X * P X = 0 := by
          change V X * vacCut h I q X = 0
          rw [← hp.lowCut_mul_vacCut_small hX, ← mul_assoc, hs.mul_low, zero_mul]
        have h3 := DFunLike.congr_fun h2 (ketL2 q)
        change V X (P X (ketL2 q)) = 0 at h3
        rwa [hPq] at h3
      rw [h1, show G X = 0 from ite_eq_left hX, zero_add]
      exact sub_zero _
    · have h1 : G X (ketL2 q) = V X (ketL2 q) := by
        rw [show G X = _ from ite_eq_right hX]
        change V X (P X (ketL2 q)) + P X (V X (ketL2 q)) - P X (V X (P X (ketL2 q))) = _
        rw [hPq, add_sub_cancel_right]
      rw [h1, hs.shift_large X hX, add_sub_cancel_left]

omit [Fintype B] in
/-- **The operators on large sets are exponentially small.** If the operators vanish on the sets
with fewer than `n` sites and `‖G_X‖ ≤ g_X`, where `∑_{X ∋ e} e^{c |X|} g_X ≤ α`, then
`∑_{X ∋ e} e^{c' |X|} ‖G_X‖ ≤ e^{-(c - c') n} α` for `c' ≤ c`. -/
theorem sum_norm_le_of_large {G : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {g : Finset 𝔼 → ℝ}
    {c c' α : ℝ} {n : ℕ} (hc : c' ≤ c) (hG : ∀ X, X.card < n → G X = 0) (hg : ∀ X, ‖G X‖ ≤ g X)
    (hw : HasWeight c g α) :
    HasWeight c' (fun X ↦ ‖G X‖) (Real.exp (-((c - c') * n)) * α) := fun e ↦ by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw e) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  have hg0 : 0 ≤ g X := (norm_nonneg _).trans (hg X)
  change Real.exp (c' * X.card) * ‖G X‖ ≤ _
  by_cases hX : X.card < n
  · rw [hG X hX, norm_zero, mul_zero]
    positivity
  · push Not at hX
    have h1 : (n : ℝ) ≤ X.card := by exact_mod_cast hX
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hg X) (norm_nonneg _) (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hc)]

/-- **A false vacuum that is an eigenvector up to exponentially small local terms.** For all
`κ₀ > 0` and `0 < θ ≤ 1` there are `a₀ > 0` and `C₀ ≥ 0` with the following property. Let `h`, `𝒞`,
`V`, `μ > 0`, `α ≤ a₀` and `η` be as in `LGT.PatternGap.exists_vacuum_transform`. Let `∑ h_b` on
the false vacuum `q` inside `X` be at most `J |X|`, and let all sets with fewer than `n` sites be
small. Then for `H = ∑_b ω_b h_b + ∑_X V_X` there are a unitary operator `U`, a number `E`,
self-adjoint operators `G_X ∈ 𝒞_X` and an operator `W` with `‖W‖ ≤ η` such that `Φ = U* 1_q`
satisfies `H Φ = E Φ + U* (∑_X G_X + W) U Φ`, and

`∑_{X ∋ e} e^{3 κ₀ |X| / 8} ‖G_X‖ ≤ C₀ α J e^{-κ₀ n / 8}`

for every site `e`. `U` is quasi-local relative to the energies, and `U*` is quasi-local in the
norm at the rates between `κ₀ / 4` and `κ₀ / 2`. -/
theorem exists_falseVacuum {κ₀ : ℝ} (hκ : 0 < κ₀) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ a₀ C₀ : ℝ, 0 < a₀ ∧ 0 ≤ C₀ ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {ω : B → ℝ} {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {a q : 𝔼 → κ} {J μ : ℝ}
      {n₀ n : ℕ} {𝒮 : Set (Finset 𝔼)} {Sm : Finset 𝔼 → Prop} {Λ : Finset 𝔼 → Set (B → ℝ)}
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
      (∀ X, labelEnergy (energyLabel h I X q) ≤ J * X.card) →
      (∀ X : Finset 𝔼, X.card < n → Sm X) →
      ∃ (U W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
        (G : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
        (∀ X, G X ∈ 𝒞 X) ∧ (∀ X, IsSelfAdjoint (G X)) ∧
        HasWeight (3 * κ₀ / 8) (fun X ↦ ‖G X‖) (C₀ * α * J * Real.exp (-(κ₀ / 8 * n))) ∧ ‖W‖ ≤ η ∧
        (∀ x, (∑ b, ω b * h b x : ℝ) * star U (ketL2 q) x + (∑ X, V X) (star U (ketL2 q)) x =
          E * star U (ketL2 q) x +
            (star U * (∑ X, G X + W) * U) (star U (ketL2 q)) x) ∧
        IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (C₀ * α) U ∧
        ∀ ρ, κ₀ / 4 ≤ ρ → ρ ≤ κ₀ / 2 → IsNormLocal 𝒞 ρ (ρ - κ₀ / 4) (C₀ * α) (star U) := by
  -- the constants, as in `exists_vacuum_transform`
  set m : ℝ := min κ₀ 1 with hm
  have hm0 : 0 < m := lt_min hκ one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmκ : m ≤ κ₀ := min_le_left _ _
  set δ : ℝ := m / 32 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  set b₀ : ℝ := 4 / δ + 36000 / (θ * δ ^ 3) with hb₀
  have hb0 : 0 < b₀ := by positivity
  set C₀ : ℝ := 3 * b₀ + 4000 / (θ * δ ^ 2) with hC₀
  refine ⟨min (θ ^ 2 * δ ^ 4 / 12000000000) (θ / (32 * b₀)), C₀,
    lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro 𝔼 κ B _ _ _ ω h I a q J μ n₀ n 𝒮 Sm Λ 𝒞 C f V v α η hJ hμ hn₀ hI h𝒞 hp hC hV hVs hVe hVg
    hw hα0 hα hη hη' hqJ hn
  classical
  have hα1 : 12000000000 * α ≤ θ ^ 2 * δ ^ 4 := by
    have h1 := hα.trans (min_le_left _ _)
    rw [le_div_iff₀ (by norm_num)] at h1
    linarith
  have hαb : 4 * α / δ + 36000 * (α / (θ * δ ^ 3)) = b₀ * α := by rw [hb₀]; ring
  have hα2 : 4 * α / δ + 36000 * (α / (θ * δ ^ 3)) ≤ θ / 32 := by
    have h1 := hα.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [hαb]; linarith
  obtain ⟨U, W, E, c, V', K', d', v', r', k', u', hc0, hs', hW, hU, hF, hQ, hN, hc⟩ :=
    exists_final_stage h𝒞 hp hC hJ hθ hθ1 hμ hI hn₀ hκ hδ0 hδ1 (by rw [hδ]; linarith) hV hVs hVe
      hVg hw hα0 hα1 hα2 hη hη'
  rw [hαb] at hs'
  have hC1 : 4000 * (α / (θ * δ ^ 2)) ≤ C₀ * α := by
    have h1 : C₀ * α = 3 * b₀ * α + 4000 * (α / (θ * δ ^ 2)) := by rw [hC₀]; ring
    rw [h1]
    linarith [show 0 ≤ 3 * b₀ * α by positivity]
  obtain ⟨G, hG, hGs, hG0, hGn, hGq⟩ := hs'.exists_falseVacuum_terms h𝒞 hp
  have hv0 := hs'.bounded.nonneg
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU.mem_unitary).2
  refine ⟨U, W, E + ∑ b, ω b * h b q + ∑ X, d' X, G, hU.mem_unitary, hF, hG, hGs, ?_, hW,
    fun x ↦ ?_,
    hQ.mono le_rfl hC1, fun ρ hρ hρc ↦ (hN ρ hρ hρc).mono le_rfl hC1⟩
  · -- the weight
    have h1 : HasWeight (κ₀ / 2) (fun X ↦ 3 * J * ((1 + X.card) * v' X)) (3 * J * (b₀ * α)) :=
      (hs'.weight.mono (fun X ↦ mul_nonneg (by positivity) (hv0 X)) hc le_rfl).const_mul
        (by positivity)
    have h2 := sum_norm_le_of_large (c' := 3 * κ₀ / 8) (by linarith) (fun X hX ↦ hG0 X (hn X hX))
      (fun X ↦ (hGn X).trans (by
        have h3 : max (labelEnergy (energyLabel h I X q)) J ≤ J * (1 + X.card) :=
          max_le ((hqJ X).trans (by nlinarith)) (by
            have : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
            nlinarith)
        have h4 := mul_le_mul_of_nonneg_left h3 (hv0 X)
        calc _ ≤ 3 * (v' X * (J * (1 + X.card))) := by linarith
          _ = 3 * J * ((1 + X.card) * v' X) := by ring)) h1
    refine h2.mono (fun X ↦ norm_nonneg _) le_rfl ?_
    rw [show κ₀ / 2 - 3 * κ₀ / 8 = κ₀ / 8 by ring, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h5 : 0 ≤ 4000 / (θ * δ ^ 2) * (α * J) := by positivity
    calc 3 * J * (b₀ * α) = 3 * b₀ * (α * J) := by ring
      _ ≤ 3 * b₀ * (α * J) + 4000 / (θ * δ ^ 2) * (α * J) := by linarith
      _ = C₀ * α * J := by rw [hC₀]; ring
  · -- the eigenvalue equation
    have h1 := hU.star_apply (χ := ketL2 q) (ξ := ((∑ b, ω b * h b q : ℝ) : ℂ) • ketL2 q)
      (fun y ↦ by
      change ((∑ b, ω b * h b q : ℝ) : ℂ) * ketL2 q y = _
      by_cases hy : y = q
      · rw [hy]
      · rw [ketL2_apply, ite_eq_right hy, mul_zero, mul_zero]) x
    rw [h1]
    have h2 : ((E : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + W +
        ∑ X, withShift h I q V' d' X) (ketL2 q) =
        (E : ℂ) • ketL2 q + ((∑ X, d' X : ℝ) : ℂ) • ketL2 q + (∑ X, G X + W) (ketL2 q) := by
      have h3 : (∑ X, withShift h I q V' d' X) (ketL2 q) =
          ((∑ X, d' X : ℝ) : ℂ) • ketL2 q + (∑ X, G X) (ketL2 q) := by
        rw [← hGq]
        exact (sub_add_cancel _ _).symm
      change (E : ℂ) • ketL2 q + W (ketL2 q) + (∑ X, withShift h I q V' d' X) (ketL2 q) =
        _ + ((∑ X, G X) (ketL2 q) + W (ketL2 q))
      rw [h3]; abel
    have h4 : (star U * (∑ X, G X + W) * U) (star U (ketL2 q)) =
        star U ((∑ X, G X + W) (ketL2 q)) := by
      change star U ((∑ X, G X + W) (U (star U (ketL2 q)))) = _
      rw [hU1]
    rw [h2, h4]
    simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    ring

end PatternGap

end LGT

end
