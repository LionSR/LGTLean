/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.LocalObservables
import LGTLean.Reduction.GappedReference

/-!
# A gapped reference state is locally almost an eigenvector

Let `Ω` be a reference vector with a gap `g` for the changes on small sets
(`LGT.IsGappedReference`), and let `H = d + ∑_Z H_Z` with bounded local terms,
`∑_{Z ∋ x} e^{κ₀ |Z|} ‖H_Z‖ ≤ J`. The energy `d` is not bounded.

`LGT.IsGappedReference.exists_state`: **if `J ≤ κ₀ g / 2400`, there is a unitary operator `U`, close
to the identity on local observables, such that `Φ = U* Ω` satisfies `H Φ = E Φ + D Φ`**, and the
commutator of `D` with an operator `B` on a set `Z` is at most
`54 J e^{-κ₀ min(m, g / J) / 4800} |Z| ‖B‖`, where all sets with fewer than `m` sites are small.
There is no condition on the number of the sites, and no logarithm in the exponent. By
`LGT.PatternGap.norm_inner_localDynamics_sub_le` the means of local observables in `Φ` change
slowly.

The recursion and its bounds are those of `ManyBody.LocalSplitting`. After `n` steps, `n` of the
order of `κ₀ g / J`, the parts of the terms that change `Ω` have the size `2^{-n} J`, and the terms
on sets that are not small are bounded by the decay in the number of the sites.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody ManyBody.Potential NormedSpace Finset
open scoped lp

noncomputable section

namespace LGT

section Potentials

variable {V : Type*} [DecidableEq V] [Fintype V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {𝔄 : LocalNet ℂ V A}

/-- **The commutator of a sum of local operators with an operator on `Z`** is at most
`2 p |Z| ‖B‖`. -/
theorem norm_lie_total_le {Θ : Finset V → A} (hΘ : IsLocal 𝔄 Θ) {κ p : ℝ} (hκ : 0 ≤ κ)
    (hp : NormLE κ Θ p) {Z : Finset V} {B : A}
    (hB : ∀ X, ¬(X ∩ Z).Nonempty → ∀ T ∈ 𝔄.region X, Commute T B) :
    ‖total Θ * B - B * total Θ‖ ≤ 2 * p * #Z * ‖B‖ := by
  have h0 := hp.mono_rate .one hκ
  rw [total, sum_mul, mul_sum, ← sum_sub_distrib]
  have h1 : ∀ X, ‖Θ X * B - B * Θ X‖ ≤ ∑ y ∈ Z, if y ∈ X then 2 * ‖B‖ * ‖Θ X‖ else 0 := fun X ↦ by
    have h2 : ∀ y ∈ Z, 0 ≤ if y ∈ X then 2 * ‖B‖ * ‖Θ X‖ else 0 := fun y _ ↦ by
      split_ifs <;> positivity
    by_cases hX : (X ∩ Z).Nonempty
    · obtain ⟨y, hy⟩ := hX
      refine le_trans ?_ (single_le_sum h2 (mem_inter.1 hy).2)
      rw [ite_eq_left (mem_inter.1 hy).1]
      calc _ ≤ ‖Θ X‖ * ‖B‖ + ‖B‖ * ‖Θ X‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ = _ := by ring
    · rw [(hB X hX _ (hΘ X)).eq, sub_self, norm_zero]
      exact sum_nonneg h2
  refine (norm_sum_le _ _).trans ((sum_le_sum fun X _ ↦ h1 X).trans ?_)
  rw [sum_comm]
  calc ∑ y ∈ Z, ∑ X, (if y ∈ X then 2 * ‖B‖ * ‖Θ X‖ else 0) ≤ ∑ _y ∈ Z, 2 * ‖B‖ * p :=
        sum_le_sum fun y _ ↦ by
          rw [← sum_filter, ← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa using h0.sum_norm_le y univ
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

variable [CompleteSpace A] [StarRing A] [ContinuousStar A] [StarModule ℂ A] {c M : ℝ}
  {C : LocalSplitting 𝔄 c M} {lam : ℝ} {H : Finset V → A}

/-- **The transformation in the other direction**: `Y_n* G Y_n` is a sum of local operators of the
size of `G`, if the generators decrease like `2^{-j}`. -/
theorem exists_star_conj_rotation (hC : C.IsStar) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
    (hH : IsLocal 𝔄 H) (hHs : star H = H) {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (n : ℕ)
    (hQ : ∀ j < n, NormLE (κ + n * δ) (C.genPot lam H j) (δ / 16 * (1 / 2) ^ j))
    {G : Finset V → A} (hG : IsLocal 𝔄 G) {p : ℝ} (hp0 : 0 ≤ p) (hp : NormLE (κ + n * δ) G p) :
    ∃ Θ : Finset V → A, IsLocal 𝔄 Θ ∧ NormLE κ Θ (3 * p) ∧
      total Θ = star (C.rotation lam H n) * total G * C.rotation lam H n := by
  have key : ∀ m ≤ n, ∀ (G : Finset V → A) (p : ℝ), IsLocal 𝔄 G → 0 ≤ p →
      NormLE (κ + m * δ) G p → ∃ Θ : Finset V → A, IsLocal 𝔄 Θ ∧
        NormLE κ Θ (Real.exp (∑ j ∈ range m, 1 / 2 * (1 / 2 : ℝ) ^ j) * p) ∧
        total Θ = star (C.rotation lam H m) * total G * C.rotation lam H m := by
    intro m
    induction m with
    | zero =>
      intro _ G p hG _ hp
      refine ⟨G, hG, ?_, ?_⟩
      · simpa using hp
      · have h1 : C.rotation lam H 0 = 1 := rfl
        rw [h1, star_one, one_mul, mul_one]
    | succ m ih =>
      intro hm G p hG hp0 hp
      set r : ℝ := 1 / 4 * (1 / 2) ^ m with hr
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r ≤ 1 / 4 := by
        have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [hr]; linarith
      have hm0 : κ + ((m + 1 : ℕ) : ℝ) * δ ≤ κ + n * δ := by
        have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
        gcongr
      have hQm := ((hQ m hm).mono_rate .one hm0).neg
      have hQl : IsLocal 𝔄 (-C.genPot lam H m) := fun Z ↦
        neg_mem (C.isLocal_genPot (lam := lam) hcl hH m Z)
      have hκm : 0 ≤ κ + m * δ := by positivity
      have hrate : 4 * Real.exp (-(κ + m * δ)) * (δ / 16 * (1 / 2) ^ m) /
          (κ + ((m + 1 : ℕ) : ℝ) * δ - (κ + m * δ)) ≤ r := by
        have h1 : κ + ((m + 1 : ℕ) : ℝ) * δ - (κ + m * δ) = δ := by push_cast; ring
        have h2 : Real.exp (-(κ + m * δ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        rw [h1, div_le_iff₀ hδ]
        calc _ ≤ 4 * 1 * (δ / 16 * (1 / 2) ^ m) := by gcongr
          _ = _ := by rw [hr]; ring
      have h3 := (hQm.conjPot_sub hp .one hκm (by push_cast; linarith) hrate (by linarith)).add
        (hp.mono_rate .one (by push_cast; linarith : κ + m * δ ≤ κ + ((m + 1 : ℕ) : ℝ) * δ)) .one
      rw [sub_add_cancel] at h3
      obtain ⟨Θ, h4, h5, h6⟩ := ih (Nat.le_of_succ_le hm) _ _ (IsLocal.conjPot hcl hQl hG)
        (by have := div_nonneg hr0 (by linarith : 0 ≤ 1 - r); positivity) h3
      refine ⟨Θ, h4, h5.mono ?_, ?_⟩
      · have h7 : r / (1 - r) * p + p ≤ Real.exp (1 / 2 * (1 / 2) ^ m) * p := by
          have h8 : r / (1 - r) ≤ 2 * r := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have h9 := Real.add_one_le_exp (1 / 2 * (1 / 2 : ℝ) ^ m)
          have h10 : 2 * r = 1 / 2 * (1 / 2) ^ m := by rw [hr]; ring
          nlinarith
        rw [sum_range_succ, Real.exp_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
      · have h7 : total (conjPot (-C.genPot lam H m) G) =
            star (exp (total (C.genPot lam H m))) * total G * exp (total (C.genPot lam H m)) := by
          have h8 := totalOn_conjPot hQl hG univ
          let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
          rw [totalOn_neg, neg_neg, totalOn_univ, totalOn_univ, totalOn_univ] at h8
          rw [h8, star_exp, hC.star_total_genPot hHs]
        have h9 : C.rotation lam H (m + 1) =
            exp (total (C.genPot lam H m)) * C.rotation lam H m := by
          rw [LocalSplitting.rotation, LocalSplitting.rotationOn, totalOn_univ]
        rw [h6, h7, h9, star_mul]
        noncomm_ring
  obtain ⟨Θ, h1, h2, h3⟩ := key n le_rfl G p hG hp0 hp
  refine ⟨Θ, h1, h2.mono (mul_le_mul_of_nonneg_right ?_ hp0), h3⟩
  have h4 : ∑ j ∈ range n, 1 / 2 * (1 / 2 : ℝ) ^ j ≤ 1 := by
    rw [← mul_sum]
    have h5 := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).sum_le_tsum (range n) fun _ _ ↦ by positivity
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h5
    linarith
  exact (Real.exp_le_exp.2 h4).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

end Potentials

/-- The size `2^{-n}` for the number `n` of the steps. -/
theorem half_pow_floor_le (a : ℝ) :
    (1 / 2 : ℝ) ^ ⌊a⌋₊ ≤ 2 * Real.exp (-(a / 2)) := by
  have h1 := Nat.lt_floor_add_one a
  have h2 : (1 / 2 : ℝ) ^ ⌊a⌋₊ = Real.exp (-(⌊a⌋₊ * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
  have h3 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [h2]
  nth_rw 2 [h3]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

namespace IsGappedReference

variable {X V : Type*} [DecidableEq V] [Fintype V]
  {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {d : X → ℝ} {Sm : Finset V → Prop} {g : ℝ}
  {e : Finset V → X → ℝ} {E : Finset V → ℝ} {P : Finset V → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {E₀ : ℝ}
  {Ω : ℓ²(X, ℂ)} (hR : IsGappedReference 𝔄 d Sm g e E P E₀ Ω)
  {H : Finset V → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
include hR

omit [DecidableEq V] [Fintype V] in
/-- The size of the parts that change `Ω`. -/
theorem norm_sub_diag_le (Z : Finset V) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖T - hR.splitting.diag Z T‖ ≤ 2 * ‖T‖ := by
  by_cases hZ : Sm Z
  · rw [hR.splitting_diag hZ]
    have h1 := norm_add_le ((1 - P Z) * T * P Z) (P Z * T * (1 - P Z))
    have h2 := hR.norm_up_le hZ T
    have h3 := hR.norm_down_le hZ T
    rw [show T - (T - (1 - P Z) * T * P Z - P Z * T * (1 - P Z)) =
      (1 - P Z) * T * P Z + P Z * T * (1 - P Z) by abel]
    linarith
  · rw [hR.splitting_diag_of_not hZ, sub_self, norm_zero]
    positivity

/-- **A gapped reference state is locally almost an eigenvector.** Let
`∑_{Z ∋ x} e^{κ₀ |Z|} ‖H_Z‖ ≤ J` with `0 < J ≤ κ₀ g / 2400`, and let the terms be on sets of a
family that contains the union of two of its sets if they meet, for example the connected sets. Let
all sets of this family with fewer than `m` sites be small. Then there are a unitary operator
`U`, a self-adjoint operator `D` and a number `E'`
such that `Φ = U* Ω` satisfies `(d + ∑_Z H_Z) Φ = E' Φ + D Φ`. For an operator `B` that commutes
with the local operators outside `Z`, `‖[D, B]‖ ≤ 54 J e^{-κ₀ min(m, g / J) / 4800} |Z| ‖B‖`, and
for an operator `B` on `Y`, `‖U B U* - B‖ ≤ 16 (J / g) |Y| ‖B‖`. -/
theorem exists_state (hH : IsLocal 𝔄 H) (hHs : star H = H) {κ₀ J : ℝ} (hκ : 0 < κ₀) (hJ : 0 < J)
    (hJg : 2400 * J ≤ κ₀ * g) (hHJ : NormLE κ₀ H J) {Cn : Finset V → Prop} (hHC : SupportedOn Cn H)
    (hCn : ∀ Z₁ Z₂, Cn Z₁ → Cn Z₂ → ¬Disjoint Z₁ Z₂ → Cn (Z₁ ∪ Z₂)) {m : ℕ}
    (hm : ∀ Z : Finset V, #Z < m → Cn Z → Sm Z) :
    ∃ (U D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (E' : ℝ),
      U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∧ IsSelfAdjoint D ∧
      (∀ W : Submodule ℂ ℓ²(X, ℂ), IsClosed (W : Set ℓ²(X, ℂ)) →
        (∀ Z, ∀ T ∈ 𝔄.region Z, ∀ ψ ∈ W, T ψ ∈ W) → ∀ ψ ∈ W, star U ψ ∈ W) ∧
      (∀ x, d x * star U Ω x + (∑ Z, H Z) (star U Ω) x = E' * star U Ω x + D (star U Ω) x) ∧
      (∀ (Z : Finset V) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)),
        (∀ Y, ¬(Y ∩ Z).Nonempty → ∀ T ∈ 𝔄.region Y, Commute T B) →
          ‖D * B - B * D‖ ≤
            54 * J * Real.exp (-(κ₀ / 4800 * min (m : ℝ) (g / J))) * #Z * ‖B‖) ∧
      ∀ (Y : Finset V), ∀ B ∈ 𝔄.region Y, ‖U * B * star U - B‖ ≤ 16 * (J / g) * #Y * ‖B‖ := by
  classical
  have hg := hR.gap_pos
  have hC := hR.isStar_splitting
  have hcl := hR.isClosed
  set C := hR.splitting with hCdef
  -- the sizes at the start
  have hHf : HasFiniteNorm κ₀ H := hHJ.hasFiniteNorm
  set d₀ := localNorm κ₀ fun Z ↦ C.diag Z (H Z) with hd₀
  set v₀ := localNorm κ₀ fun Z ↦ H Z - C.diag Z (H Z) with hv₀
  have hd₀0 : 0 ≤ d₀ := localNorm_nonneg _ _
  have hv₀0 : 0 ≤ v₀ := localNorm_nonneg _ _
  have hd₀J : d₀ ≤ 3 * J := (hHJ.of_norm_le_mul (by norm_num) .one
    fun Z ↦ C.norm_diag_le Z _).localNorm_le (by positivity)
  have hv₀J : v₀ ≤ 2 * J := (hHJ.of_norm_le_mul (by norm_num) .one
    fun Z ↦ hR.norm_sub_diag_le Z _).localNorm_le (by positivity)
  -- the number of the steps
  set a : ℝ := κ₀ * g / (2400 * J) with ha
  have ha1 : 1 ≤ a := by rw [ha, one_le_div (by positivity)]; exact hJg
  set n : ℕ := ⌊a⌋₊ with hn
  have hn0 : 0 < n := Nat.floor_pos.2 ha1
  have hna : (n : ℝ) ≤ a := Nat.floor_le (by linarith)
  have hκ' : (0 : ℝ) ≤ κ₀ / 2 := by positivity
  have hκ'' : κ₀ / 2 < κ₀ := by linarith
  have hscale : n * C.scale H κ₀ (κ₀ / 2) ≤ 1 := by
    have h1 : C.scale H κ₀ (κ₀ / 2) ≤ 2400 * J / (κ₀ * g) := by
      have h2 : Real.exp (-(κ₀ / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc C.scale H κ₀ (κ₀ / 2) = 40 * (3 * (2 / g)) * Real.exp (-(κ₀ / 2)) * (d₀ + v₀) /
            (κ₀ - κ₀ / 2) := rfl
        _ ≤ 40 * (3 * (2 / g)) * 1 * (3 * J + 2 * J) / (κ₀ - κ₀ / 2) := by
            have : 0 < κ₀ - κ₀ / 2 := by linarith
            gcongr
        _ = _ := by field_simp; ring
    calc _ ≤ a * (2400 * J / (κ₀ * g)) :=
          mul_le_mul hna h1 (C.scale_nonneg hκ'') (by linarith)
      _ = 1 := by rw [ha]; field_simp
  have hS := C.schedule_half one_pos hκ' hκ'' hn0 hscale .one hHf
  set U := C.rotation 1 H n with hU
  have hUu : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := hC.rotation_mem_unitary hHs n
  have hUU : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hUu).2
  -- the remaining terms
  set Dn := C.diagPot 1 H n with hDn
  set Vn := C.offDiagPot 1 H n with hVn
  have hDl : IsLocal 𝔄 Dn := C.isLocal_diagPot hcl hH n
  have hVl : IsLocal 𝔄 Vn := C.isLocal_offDiagPot hcl hH n
  have hDs : star Dn = Dn := hC.star_diagPot hHs n
  have hVs : star Vn = Vn := hC.star_offDiagPot hHs n
  let L : Finset V → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := fun Z ↦ if Sm Z then 0 else Dn Z
  have hLl : IsLocal 𝔄 L := fun Z ↦ by
    change (if Sm Z then 0 else Dn Z) ∈ _
    split_ifs
    exacts [zero_mem _, hDl Z]
  have hLs : star L = L := funext fun Z ↦ by
    change star (if Sm Z then 0 else Dn Z) = if Sm Z then 0 else Dn Z
    split_ifs
    exacts [star_zero _, congrFun hDs Z]
  set G := Vn + L with hG
  have hGl : IsLocal 𝔄 G := hVl.add hLl
  have hGs : star G = G := by rw [hG, star_add, hVs, hLs]
  -- their size
  set ε := Real.exp (-(κ₀ / 4800 * min (m : ℝ) (g / J))) with hε
  have hVb : NormLE (3 * κ₀ / 8) Vn (4 * J * ε) := by
    refine ((C.normLE_offDiagPot_half_pow one_pos hκ' hκ'' hn0 hscale .one hHf).mono_rate .one
      (by linarith)).mono ?_
    have h1 := half_pow_floor_le a
    have h2 : Real.exp (-(a / 2)) ≤ ε := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc _ ≤ κ₀ / 4800 * (g / J) := by gcongr; exact min_le_right _ _
        _ = a / 2 := by rw [ha]; field_simp; norm_num
    calc _ ≤ 2 * ε * (2 * J) := by
          refine mul_le_mul (h1.trans (by linarith)) hv₀J hv₀0 (by positivity)
      _ = _ := by ring
  have hLb : NormLE (3 * κ₀ / 8) L (5 * J * ε) := by
    have h1 := ((C.normLE_diagPot_scale one_pos hκ' hκ'' hn0 hscale .one hHf).of_norm_le (Ψ := L)
      .one fun Z ↦ by
        change ‖if Sm Z then 0 else Dn Z‖ ≤ _
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl).exp_mul .one (by linarith : 3 * κ₀ / 8 ≤ κ₀ / 2) (m := m)
      fun Z hZ ↦ by
        change (if Sm Z then 0 else Dn Z) = 0
        split_ifs with hSm
        · rfl
        · exact (C.supportedOn_pairPot hHC hCn n).1 Z fun h ↦ hSm (hm Z hZ h)
    refine h1.mono ?_
    have h2 : Real.exp (-((κ₀ / 2 - 3 * κ₀ / 8) * m)) ≤ ε := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc _ ≤ κ₀ / 4800 * (m : ℝ) := by gcongr; exact min_le_left _ _
        _ ≤ _ := by
          rw [show κ₀ / 2 - 3 * κ₀ / 8 = κ₀ / 8 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
    calc _ ≤ ε * (3 * J + 2 * J) := mul_le_mul h2 (add_le_add hd₀J hv₀J) (add_nonneg hd₀0 hv₀0)
          (Real.exp_pos _).le
      _ = _ := by ring
  have hGb : NormLE (3 * κ₀ / 8) G (9 * J * ε) := (hVb.add hLb .one).mono (by linarith)
  -- the transformation back
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  set δ : ℝ := κ₀ / (8 * n) with hδ
  have hδ0 : 0 < δ := by positivity
  have hnδ : κ₀ / 4 + n * δ = 3 * κ₀ / 8 := by rw [hδ]; field_simp; ring
  have hQ : ∀ j < n, NormLE (κ₀ / 4 + n * δ) (C.genPot 1 H j) (δ / 16 * (1 / 2) ^ j) := by
    intro j hj
    have h1 := ((hS.finite_offDiagPot hj.le).normLE.mono (hS.localNorm_offDiagPot_le hj.le))
    have h2 : 3 * κ₀ / 8 ≤ LocalSplitting.decayRate κ₀ (κ₀ / 2) n j := by
      have h3 := LocalSplitting.rate_le_decayRate hκ'' hn0
      have h4 := hS.rate_anti hj.le
      linarith
    have h3 := C.normLE_gen one_pos (h1.mono_rate .one h2) .one
    rw [hnδ]
    refine h3.mono ?_
    have h4 : 64 * (J / g) ≤ δ := by
      rw [hδ, le_div_iff₀ (by positivity)]
      calc 64 * (J / g) * (8 * n) ≤ 64 * (J / g) * (8 * a) := by gcongr
        _ = 512 / 2400 * κ₀ := by rw [ha]; field_simp; norm_num
        _ ≤ κ₀ := by linarith
    calc _ ≤ (1 : ℝ)⁻¹ * (2 / g) * ((1 / 2) ^ j * (2 * J)) := by gcongr; exact hv₀J
      _ = 64 * (J / g) / 16 * (1 / 2) ^ j := by ring
      _ ≤ _ := by gcongr
  obtain ⟨Θ, hΘl, hΘb, hΘ⟩ := exists_star_conj_rotation (lam := 1) hC hcl hH hHs
    (κ := κ₀ / 4) (by positivity) hδ0 n hQ hGl (p := 9 * J * ε) (by positivity) (by rwa [hnδ])
  -- the numbers
  have hnum : ∀ Z, ∃ c : ℝ, Dn Z Ω = (c : ℂ) • Ω + L Z Ω := fun Z ↦ by
    by_cases hZ : Sm Z
    · obtain ⟨c, hc⟩ := hR.exists_diag_state hZ (hDl Z) (congrFun hDs Z) (C.diag_diagPot n Z)
      exact ⟨c, by rw [hc, show L Z = 0 from ite_eq_left hZ]; simp⟩
    · exact ⟨0, by rw [show L Z = Dn Z from ite_eq_right hZ]; simp⟩
  choose c hc using hnum
  refine ⟨U, star U * total G * U, E₀ + ∑ Z, c Z, hUu, ?_, fun W hW hWT ψ hψ ↦
    (rotation_apply_mem hC hcl hH hHs hW hWT n).2 ψ hψ, fun x ↦ ?_, fun Z B hB ↦ ?_,
    fun Y B hB ↦ ?_⟩
  · have h1 : star (total G) = total G := isSelfAdjoint_total hGs
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, h1, mul_assoc]
  · have h1 := (isEquivalent_rotation hC hcl (fun Z T hT h0 ↦ hR.hasEnergyCommutator_prim hT h0)
      hH hHs n).star_apply (χ := Ω) (ξ := (E₀ : ℂ) • Ω) (fun y ↦ by
        change (E₀ : ℂ) * Ω y = _
        by_cases hy : Ω y = 0
        · rw [hy, mul_zero, mul_zero]
        · rw [hR.energy_state y hy]) x
    have h2 : (total Dn + total Vn) Ω = ((∑ Z, c Z : ℝ) : ℂ) • Ω + total G Ω := by
      have h3 : total Dn Ω = ((∑ Z, c Z : ℝ) : ℂ) • Ω + total L Ω := by
        rw [total, total, _root_.sum_apply, _root_.sum_apply, sum_congr rfl fun Z _ ↦ hc Z,
          sum_add_distrib, ← sum_smul]
        push_cast
        rfl
      change total Dn Ω + total Vn Ω = _
      rw [h3, hG, total_add]
      change _ = _ + (total Vn Ω + total L Ω)
      abel
    have h4 : (star U * total G * U) (star U Ω) = star U (total G Ω) := by
      change star U (total G (U (star U Ω))) = _
      rw [hUU]
    refine h1.trans ?_
    rw [h2, h4]
    simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  · rw [← hΘ]
    refine (norm_lie_total_le hΘl (by positivity) hΘb hB).trans (le_of_eq (by ring))
  · have h1 := LocalSplitting.norm_conj_rotation_sub_le_card hC hcl hH hHs one_pos hκ' hκ'' hn0
      hscale hHf (Λ := univ) hB
    refine h1.trans ?_
    calc 4 * (2 / g) / 1 * #Y * ‖B‖ * v₀ ≤ 4 * (2 / g) / 1 * #Y * ‖B‖ * (2 * J) := by gcongr
      _ = _ := by ring

end IsGappedReference

end LGT

end
