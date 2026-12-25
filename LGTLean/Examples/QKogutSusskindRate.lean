/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MinMaxRate
import LGTLean.Examples.QKogutSusskindLimit
import LGTLean.Realization.QSixJRate

/-!
# The low spectrum of `SU(2)_k` gauge theories converges like `1/k²`

`LGTLean/Examples/QKogutSusskindLimit.lean` proves that the low eigenvalues of the `SU(2)_k`
Kogut–Susskind Hamiltonian of T. V. Zache, D. González-Cuadra and P. Zoller, arXiv:2304.02527, tend
to those of `SU(2)`. Here the rate is determined: on a fixed finite trivalent lattice with fixed
couplings, for every `n` there is a constant `C` with

`|μ_n(k) - μ_n| ≤ C / (k + 2)²` for all `k`

(`SpinNetworkLattice.exists_abs_minMaxValue_sub_le`). The constant depends on the lattice, the
couplings and `n`.

*Proof.* The matrix elements of the plaquette operators of `SU(2)_k` and `SU(2)` between the
labellings `j` and `j'` differ by at most a constant times `m² / (k + 2)²`, `m` the largest label
(`abs_qF_half_sub_le`), and `m²` is at most a constant times `1 + ω`, `ω` the electric energy of
`j`. A labelling that is admissible for `SU(2)` but not at the level `k` has an electric energy of
the order `k²`. So `IsConfiningLimit.exists_abs_minMaxValue_sub_le` applies with
`δ_k = K / (k + 2)²`.
-/

open Finset Filter Topology TauCeti.SU2
open scoped InnerProductSpace

namespace LGT

namespace Compression

variable {X : Type*} [DecidableEq X]

/-- **Schur's test with a weight**: matrix elements between `c` and `c'` of absolute value at most
`B ((1 + ω c) + (1 + ω c'))`, nonzero only between neighbours, of which there are at most `M`, give
a form bounded by `2 B M ‖(1 + ω) x‖²`. -/
theorem norm_inner_le_energyNormSq {A : Module.End ℂ (X →₀ ℂ)} {N : X → Finset X} {ω : X → ℝ}
    {B : ℝ} {M : ℕ} (hω : ∀ c, 0 ≤ ω c) (hB : 0 ≤ B) {s : Finset X}
    (hle : ∀ c ∈ s, ∀ c' ∈ s, ‖A (Finsupp.single c 1) c'‖ ≤ B * ((1 + ω c) + (1 + ω c')))
    (hzero : ∀ c c', c' ∉ N c → A (Finsupp.single c 1) c' = 0)
    (hsymm : ∀ c c', c' ∈ N c ↔ c ∈ N c') (hM : ∀ c, (N c).card ≤ M) (x : EuclideanSpace ℂ s) :
    ‖⟪x, compress s A x⟫_ℂ‖ ≤ 2 * B * M * energyNormSq ω x := by
  let χ : s → s → ℝ := fun c c' ↦ if (c' : X) ∈ N c then 1 else 0
  let w : s → ℝ := fun c ↦ (1 + ω c) ^ 2 * ‖x c‖ ^ 2
  have hw (c) : 0 ≤ w c := by positivity
  have hrow (c : s) : ∑ c', χ c c' ≤ M := by
    simp only [χ, sum_boole]
    refine Nat.cast_le.mpr (le_trans ?_ (hM c))
    rw [← card_map (Function.Embedding.subtype _)]
    refine card_le_card fun d hd ↦ ?_
    obtain ⟨c', hc', rfl⟩ := mem_map.mp hd
    exact (mem_filter.mp hc').2
  have hχs (c c') : χ c c' = χ c' c := by simp only [χ, hsymm (c : X) c']
  have h1 : ‖⟪x, compress s A x⟫_ℂ‖ ≤ B * ∑ c : s, ∑ c' : s, χ c c' * (w c + w c') := by
    rw [inner_compress_eq_sum, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c' _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_star]
    by_cases h : (c' : X) ∈ N c
    · have h2 := hle c' c'.2 c c.2
      have h3 : χ c c' = 1 := ite_eq_left h
      rw [h3, one_mul]
      calc ‖A (Finsupp.single (c' : X) 1) c‖ * ‖x c'‖ * ‖x c‖
          ≤ B * ((1 + ω c') + (1 + ω c)) * ‖x c'‖ * ‖x c‖ := by gcongr
        _ = B * (((1 + ω c') + (1 + ω c)) * ‖x c'‖ * ‖x c‖) := by ring
        _ ≤ B * (w c + w c') := by
            refine mul_le_mul_of_nonneg_left ?_ hB
            have a1 : ‖x c‖ ^ 2 ≤ w c :=
              le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [hω c]))
            have a2 : ‖x c'‖ ^ 2 ≤ w c' :=
              le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [hω c']))
            have a3 := sq_nonneg ((1 + ω c') * ‖x c'‖ - ‖x c‖)
            have a4 := sq_nonneg ((1 + ω c) * ‖x c‖ - ‖x c'‖)
            simp only [w] at a1 a2 ⊢
            linarith
    · rw [hzero c' c (mt (hsymm _ _).mpr h)]
      simp [χ, h]
  have h4 : ∑ c : s, ∑ c' : s, χ c c' * w c ≤ M * energyNormSq ω x := by
    rw [energyNormSq, mul_sum]
    refine sum_le_sum fun c _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow c) (hw c)
  have h5 : ∑ c : s, ∑ c' : s, χ c c' * w c' ≤ M * energyNormSq ω x := by
    rw [sum_comm]
    simpa only [hχs] using h4
  calc _ ≤ B * ∑ c : s, ∑ c' : s, χ c c' * (w c + w c') := h1
    _ ≤ B * (M * energyNormSq ω x + M * energyNormSq ω x) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        simp only [mul_add, sum_add_distrib]
        exact add_le_add h4 h5
    _ = _ := by ring

/-- The difference of two products of numbers of absolute value at most one. -/
theorem abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ i, |g i| ≤ 1) : |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have h1 : f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
        (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
    have h2 : |∏ j ∈ s, f j| ≤ 1 := by
      rw [abs_prod]
      exact (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hf j).trans (by simp)
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih

end Compression

namespace QDeformed.SpinNetworkLattice

open Compression

variable {V E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] (Λ : SpinNetworkLattice V E P)

omit [Fintype E] [DecidableEq E] [Fintype P] in
/-- The square of a label is at most a constant times the electric energy. -/
theorem sq_label_le {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) {j : E → ℕ} (hj : j ∈ Λ.admissible)
    (e : E) : (j e : ℝ) ^ 2 ≤ 16 / (g ^ 2 / (2 * a)) * Λ.electricEnergy g a j := by
  set γ := g ^ 2 / (2 * a) with hγ
  have hγ0 : 0 < γ := by positivity
  have hel (e : E) (he : e ∈ Λ.electric) :
      (j e : ℝ) ^ 2 ≤ 4 / γ * Λ.electricEnergy g a j := by
    have h1 : ((j e : ℝ) / 2) * ((j e : ℝ) / 2 + 1) ≤
        ∑ e ∈ Λ.electric, ((j e : ℝ) / 2) * ((j e : ℝ) / 2 + 1) :=
      single_le_sum (f := fun e ↦ ((j e : ℝ) / 2) * ((j e : ℝ) / 2 + 1))
        (fun _ _ ↦ by positivity) he
    have h2 : 4 / γ * Λ.electricEnergy g a j =
        4 * ∑ e ∈ Λ.electric, ((j e : ℝ) / 2) * ((j e : ℝ) / 2 + 1) := by
      rw [electricEnergy, ← hγ]; field_simp
    rw [h2]
    nlinarith [(Nat.cast_nonneg (j e) : (0 : ℝ) ≤ j e)]
  have hω := Λ.electricEnergy_nonneg ha g j
  have h16 : 16 / γ * Λ.electricEnergy g a j = 4 * (4 / γ * Λ.electricEnergy g a j) := by ring
  rw [h16]
  by_cases he : e ∈ Λ.electric
  · have := hel e he
    have : 0 ≤ 4 / γ * Λ.electricEnergy g a j := by positivity
    linarith
  · obtain ⟨e₁, h1, e₂, h2, hle⟩ := Λ.exists_le_add hj he
    have hle' : (j e : ℝ) ≤ j e₁ + j e₂ := by exact_mod_cast hle
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg (j e)) hle' 2
    nlinarith [hel e₁ h1, hel e₂ h2, sq_nonneg ((j e₁ : ℝ) - j e₂)]

omit [Fintype P] in
/-- **The difference of the matrix elements of the plaquette operators of `SU(2)_k` and `SU(2)`** is
of the order `(1 + ω(j)) / (k + 2)²`. -/
theorem abs_qPlaquetteAmp_sub_le {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (k : ℕ) (p : P)
    {j : E → ℕ} (hj : j ∈ Λ.admissible) (j' : E → ℕ) :
    |Λ.qPlaquetteAmp k p j' j - Λ.plaquetteAmp p j' j| ≤
      Λ.length p * (2 * Real.pi ^ 2 * (72 / (g ^ 2 / (2 * a)) + 8)) / ((k : ℝ) + 2) ^ 2 *
        (1 + Λ.electricEnergy g a j) := by
  set γ := g ^ 2 / (2 * a) with hγ
  have hγ0 : 0 < γ := by positivity
  set w := Λ.electricEnergy g a j with hw
  have hw0 : 0 ≤ w := Λ.electricEnergy_nonneg ha g j
  have hrhs : 0 ≤ Λ.length p * (2 * Real.pi ^ 2 * (72 / γ + 8)) / ((k : ℝ) + 2) ^ 2 * (1 + w) := by
    positivity
  unfold qPlaquetteAmp plaquetteAmp
  split_ifs
  swap
  · simpa using hrhs
  refine (abs_prod_sub_prod_le_sum _ (fun _ ↦ abs_qF_half_le_one _ _ _ _ _ _)
    fun _ ↦ abs_suF_half_le_one _ _ _ _ _).trans ?_
  have hterm (n₁ n₂ n₃ : ℕ) (h₁ : (n₁ : ℝ) ^ 2 ≤ 16 / γ * w) (h₂ : (n₂ : ℝ) ^ 2 ≤ 16 / γ * w)
      (h₃ : (n₃ : ℝ) ^ 2 ≤ 16 / γ * w) :
      2 * (Real.pi / (k + 2) * (((n₁ + n₂ + n₃) / 2 + 2 : ℕ) : ℝ)) ^ 2 ≤
        2 * Real.pi ^ 2 * (72 / γ + 8) / ((k : ℝ) + 2) ^ 2 * (1 + w) := by
    have h4 : (((n₁ + n₂ + n₃) / 2 + 2 : ℕ) : ℝ) ≤ ((n₁ : ℝ) + n₂ + n₃) / 2 + 2 := by
      push_cast
      have := @Nat.cast_div_le ℝ _ _ _ (n₁ + n₂ + n₃) 2
      push_cast at this
      linarith
    have h5 : (((n₁ + n₂ + n₃) / 2 + 2 : ℕ) : ℝ) ^ 2 ≤ (72 / γ + 8) * (1 + w) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2).trans ?_
      have h6 : 0 ≤ 72 / γ := by positivity
      have h7 : 72 / γ * w = 9 / 2 * (16 / γ * w) := by ring
      nlinarith [sq_nonneg ((n₁ : ℝ) - n₂), sq_nonneg ((n₂ : ℝ) - n₃), sq_nonneg ((n₁ : ℝ) - n₃),
        sq_nonneg (((n₁ : ℝ) + n₂ + n₃) / 2 - 2)]
    calc 2 * (Real.pi / (k + 2) * (((n₁ + n₂ + n₃) / 2 + 2 : ℕ) : ℝ)) ^ 2
        = 2 * Real.pi ^ 2 / ((k : ℝ) + 2) ^ 2 * (((n₁ + n₂ + n₃) / 2 + 2 : ℕ) : ℝ) ^ 2 := by
          rw [mul_pow, div_pow]; ring
      _ ≤ 2 * Real.pi ^ 2 / ((k : ℝ) + 2) ^ 2 * ((72 / γ + 8) * (1 + w)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have hlab (e : E) := Λ.sq_label_le hg ha hj e
  refine (sum_le_sum fun i _ ↦ (abs_qF_half_sub_le _ _ _ _ _ _).trans
    (hterm _ _ _ (hlab _) (hlab _) (hlab _))).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [DecidableEq E] [Fintype P] in
/-- A labelling that is admissible for `SU(2)` but not at the level `k` has an electric energy of
the order `k²`. -/
theorem le_electricEnergy_of_notMem {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) {k : ℕ} {j : E → ℕ}
    (hj : j ∈ Λ.admissible) (hk : j ∉ Λ.levelAdmissible k) :
    1 ≤ 576 / (g ^ 2 / (2 * a)) / ((k : ℝ) + 2) ^ 2 * Λ.electricEnergy g a j := by
  set γ := g ^ 2 / (2 * a) with hγ
  have hγ0 : 0 < γ := by positivity
  obtain ⟨v, hv⟩ : ∃ v, 2 * k < j (Λ.vertex v 0) + j (Λ.vertex v 1) + j (Λ.vertex v 2) := by
    by_contra hcon
    push Not at hcon
    exact hk fun v ↦ ⟨hj v, hcon v⟩
  obtain ⟨e, he⟩ : ∃ e, 2 * k + 1 ≤ 3 * j e := by
    by_contra hcon
    push Not at hcon
    have := hcon (Λ.vertex v 0)
    have := hcon (Λ.vertex v 1)
    have := hcon (Λ.vertex v 2)
    omega
  have h1 : 2 * (k : ℝ) + 1 ≤ 3 * j e := by exact_mod_cast he
  have h2 : (k : ℝ) + 2 ≤ 6 * j e := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h3 := Λ.sq_label_le hg ha hj e
  rw [← hγ] at h3
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  calc ((k : ℝ) + 2) ^ 2 ≤ 36 * (j e : ℝ) ^ 2 := by linarith
    _ ≤ 36 * (16 / γ * Λ.electricEnergy g a j) := by linarith
    _ = _ := by ring

/-- The constant in the comparison of the Hamiltonians of `SU(2)_k` and `SU(2)`. -/
noncomputable def rateConst (g a : ℝ) : ℝ :=
  576 / (g ^ 2 / (2 * a)) + 1 / (2 * a * g ^ 2) * ∑ p,
    2 * (Λ.length p * (2 * Real.pi ^ 2 * (72 / (g ^ 2 / (2 * a)) + 8))) * ((3 ^ Λ.length p : ℕ) : ℝ)

/-- **The quadratic forms of the Hamiltonians of `SU(2)_k` and `SU(2)`** differ by
`O(‖(1 + ω) x‖² / k²)`. -/
theorem abs_re_inner_magneticOf_sub_le {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (k : ℕ)
    {s : Finset (E → ℕ)} (hs : ↑s ⊆ Λ.admissible) (x : EuclideanSpace ℂ s) :
    |RCLike.re ⟪x, compress s (Λ.magneticOf g a (Λ.qPlaquetteAmp k)) x⟫_ℂ -
      RCLike.re ⟪x, compress s (Λ.magneticOf g a Λ.plaquetteAmp) x⟫_ℂ| ≤
      Λ.rateConst g a / ((k : ℝ) + 2) ^ 2 * energyNormSq (Λ.electricEnergy g a) x := by
  set ω := Λ.electricEnergy g a with hω
  set c₀ := 2 * Real.pi ^ 2 * (72 / (g ^ 2 / (2 * a)) + 8) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hen : 0 ≤ energyNormSq ω x := sum_nonneg fun _ _ ↦ by positivity
  let D : P → Module.End ℂ ((E → ℕ) →₀ ℂ) := fun p ↦
    Λ.addAdjoint p (Λ.qPlaquetteAmp k p) - Λ.addAdjoint p (Λ.plaquetteAmp p)
  have hD (p : P) (j j' : E → ℕ) : D p (Finsupp.single j 1) j' =
      (((Λ.qPlaquetteAmp k p j' j - Λ.plaquetteAmp p j' j) +
        (Λ.qPlaquetteAmp k p j j' - Λ.plaquetteAmp p j j') : ℝ) : ℂ) := by
    simp only [D, LinearMap.sub_apply, Finsupp.sub_apply,
      Λ.addAdjoint_single p fun _ _ ↦ Λ.qPlaquetteAmp_eq_zero,
      Λ.addAdjoint_single p fun _ _ ↦ Λ.plaquetteAmp_eq_zero]
    push_cast; ring
  have hp (p : P) : ‖⟪x, compress s (D p) x⟫_ℂ‖ ≤
      2 * (Λ.length p * c₀ / ((k : ℝ) + 2) ^ 2) * (3 ^ Λ.length p : ℕ) * energyNormSq ω x := by
    refine norm_inner_le_energyNormSq (N := Λ.neighbours p) (Λ.electricEnergy_nonneg ha g)
      (by positivity) (fun j hj j' hj' ↦ ?_) (fun j j' h ↦ ?_)
      (fun _ _ ↦ Λ.mem_neighbours_comm) (Λ.card_neighbours_le p) x
    · rw [hD, Complex.norm_real, Real.norm_eq_abs, mul_add]
      exact (abs_add_le _ _).trans (add_le_add (Λ.abs_qPlaquetteAmp_sub_le hg ha k p (hs hj) j')
        (Λ.abs_qPlaquetteAmp_sub_le hg ha k p (hs hj') j))
    · rw [hD, Λ.qPlaquetteAmp_eq_zero h, Λ.plaquetteAmp_eq_zero h,
        Λ.qPlaquetteAmp_eq_zero (mt Λ.mem_neighbours_comm.mpr h),
        Λ.plaquetteAmp_eq_zero (mt Λ.mem_neighbours_comm.mpr h)]
      simp
  have hdiff : ⟪x, compress s (Λ.magneticOf g a (Λ.qPlaquetteAmp k)) x⟫_ℂ -
      ⟪x, compress s (Λ.magneticOf g a Λ.plaquetteAmp) x⟫_ℂ =
      ((-(1 / (2 * a * g ^ 2)) : ℝ) : ℂ) * ∑ p, ⟪x, compress s (D p) x⟫_ℂ := by
    rw [← inner_sub_right, ← LinearMap.sub_apply, ← inner_sum, ← inner_smul_right]
    congr 1
    have hsub (A A' : Module.End ℂ ((E → ℕ) →₀ ℂ)) : compressAlong id s (A - A') x =
        compressAlong id s A x - compressAlong id s A' x := by
      ext c
      simp only [compressAlong_apply, LinearMap.sub_apply, Finsupp.sub_apply, PiLp.sub_apply,
        sub_mul, sum_sub_distrib]
    simp only [compress_eq_compressAlong, magneticOf, D, hsub, map_smul, map_sum,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [sum_sub_distrib, smul_sub]
  rw [← map_sub, hdiff]
  refine (RCLike.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hsum : ‖∑ p, ⟪x, compress s (D p) x⟫_ℂ‖ ≤
      (∑ p, 2 * (Λ.length p * c₀) * ((3 ^ Λ.length p : ℕ) : ℝ)) / ((k : ℝ) + 2) ^ 2 *
        energyNormSq ω x := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ ↦ hp p).trans (le_of_eq ?_))
    rw [← sum_mul, sum_div]
    congr 1
    exact sum_congr rfl fun p _ ↦ by ring
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hen
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [rateConst, ← hc₀]
  have : 0 ≤ 576 / (g ^ 2 / (2 * a)) := by positivity
  linarith

/-- **The rate of convergence of the low spectrum as `k → ∞`** (arXiv:2304.02527 states the
convergence without a rate): on a finite trivalent lattice, for fixed couplings and every `n`, the
`n`-th min–max values of the `SU(2)_k` and the `SU(2)` Hamiltonians on the admissible labellings in
`B` differ by at most `C / (k + 2)²` for all `k`. For `SU(2)_k` the min–max values are the
eigenvalues of a finite matrix. -/
theorem exists_abs_minMaxValue_sub_le {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (B : Set (E → ℕ))
    (n : ℕ) : ∃ C : ℝ, ∀ k : ℕ,
      |minMaxValue (Λ.qHamiltonian g a k) (B ∩ Λ.levelAdmissible k) n -
        minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) n| ≤ C / ((k : ℝ) + 2) ^ 2 := by
  set K := Λ.rateConst g a with hK
  have hγ0 : 0 < g ^ 2 / (2 * a) := by positivity
  have hK0 : 0 ≤ K := by rw [hK, rateConst]; positivity
  have hKout : 576 / (g ^ 2 / (2 * a)) ≤ K := by
    rw [hK, rateConst]
    exact le_add_of_nonneg_right (by positivity)
  have hδ : Tendsto (fun k : ℕ ↦ K / ((k : ℝ) + 2) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨A, hA0, hA⟩ := (Λ.isConfiningLimit hg ha B).exists_abs_minMaxValue_sub_le
    (V' := Λ.magneticOf g a Λ.plaquetteAmp) rfl
    (fun s _ ↦ Λ.norm_inner_magneticOf_le g ha (fun _ _ _ ↦ Λ.plaquetteAmp_eq_zero)
      (fun p j j' ↦ Λ.abs_plaquetteAmp_le_one p j j') s)
    (Λ.isHermitianKernel_qHamiltonian g a) (Λ.isHermitianKernel_hamiltonian g a)
    (Λ.finite_levelAdmissible B) (δ := fun k : ℕ ↦ K / ((k : ℝ) + 2) ^ 2) (fun k ↦ by positivity)
    hδ (fun k s hs x ↦ Λ.abs_re_inner_magneticOf_sub_le hg ha k (fun _ h ↦ (hs h).2) x)
    (fun k j hj hjk ↦ (Λ.le_electricEnergy_of_notMem hg ha hj.2 fun h ↦ hjk ⟨hj.1, h⟩).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKout (by positivity))
        (Λ.electricEnergy_nonneg ha g j))) n
  obtain ⟨N, hN⟩ := eventually_atTop.mp hA
  set d : ℕ → ℝ := fun k ↦ |minMaxValue (Λ.qHamiltonian g a k) (B ∩ Λ.levelAdmissible k) n -
    minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) n| with hd
  have hterm (k : ℕ) : 0 ≤ d k * ((k : ℝ) + 2) ^ 2 := by positivity
  refine ⟨A * K + ∑ k ∈ range N, d k * ((k : ℝ) + 2) ^ 2, fun k ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hAK : 0 ≤ A * K := mul_nonneg hA0 hK0
  by_cases hk : k < N
  · have := single_le_sum (f := fun k : ℕ ↦ d k * ((k : ℝ) + 2) ^ 2) (fun k _ ↦ hterm k)
      (mem_range.mpr hk)
    change d k * ((k : ℝ) + 2) ^ 2 ≤ _
    linarith
  · have h1 := hN k (not_lt.mp hk)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ ∑ k ∈ range N, d k * ((k : ℝ) + 2) ^ 2 := sum_nonneg fun k _ ↦ hterm k
    linarith

end QDeformed.SpinNetworkLattice

end LGT
