/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.OperatorEntropy
import LGTLean.Reduction.ProductVacuum.FermionNet

/-!
# The entropy of a set of sites after a local operator of fermions

For the net of the even operators of fermions with their Jordan–Wigner strings
(`LGT.ProductVacuum.fermionNet`) the entropy of a set `B` of sites is that of the vector multiplied
by the sign of the exchange of `B` with the other sites (`LGT.ProductVacuum.signedEntropy`).

* `LGT.ProductVacuum.signedEntropy_apply_le`: an even operator on sites outside of `B` multiplies
  the entropy of `B` by at most the square of its norm.
* `LGT.ProductVacuum.signedEntropy_apply_le_of_energy`: an even operator `D` on `S`, `‖D‖ ≤ d`,
  changes the entropy of any set `B` by at most the factor `d²` and the mean energies of the sites
  of `S` before and after `D`.
* `LGT.ProductVacuum.signedEntropy_sum_apply_le`: **the entropy after a nearly local operator**
  `∑_r D_r`, with any number of states of a site. If `|S_r| ‖D_r‖` decays, the norms of the `D_r`
  and the mean energies of the sites of `S_r` in `D_r χ` are at most `d_r` and `b₁ d_r`, and the
  mean energies of the sites in `χ` are at most `b₀`, then the entropy of every set of sites in
  `∑_r D_r χ` is at most a constant times that in `χ`, plus a constant.

The moments of `D_r χ` are needed because the number of states of a site is not bounded.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.BoxEntropy
open scoped lp ENNReal

noncomputable section

namespace LGT

namespace ProductVacuum

/-- Two vectors whose coefficients have the same absolute values have the same norm. -/
theorem norm_eq_of_norm_apply_eq {X : Type*} {x y : ℓ²(X, ℂ)} (h : ∀ k, ‖x k‖ = ‖y k‖) :
    ‖x‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← FluxTail.tsum_norm_sq, ← FluxTail.tsum_norm_sq]
  exact tsum_congr fun k ↦ by rw [h]

theorem norm_signOp_apply {X : Type*} (a : X → ZMod 2) (x : ℓ²(X, ℂ)) : ‖signOp a x‖ = ‖x‖ :=
  norm_eq_of_norm_apply_eq fun k ↦ by rw [signOp_apply, norm_mul, norm_paritySign, one_mul]

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop}
  [DecidableRel r]

variable (p r) in
/-- **The entropy of the set `B` of sites with fermions**: that of the vector multiplied by the sign
of the exchange of `B` with the other sites. -/
def signedEntropy (y : (𝔼 → κ) → ℂ) (B : Finset 𝔼) : ℝ≥0∞ :=
  configEntropy (fun k ↦ paritySign (cutExponent p r B k) * y k) B

theorem signedEntropy_eq (y : ConfigL2 𝔼 κ) (B : Finset 𝔼) :
    signedEntropy p r y B = configEntropy (signOp (cutExponent p r B) y : ConfigL2 𝔼 κ) B :=
  congrArg (configEntropy · B) (funext fun _ ↦ (signOp_apply _ _ _).symm)

/-- **An even operator outside of `B`, with the sign of the exchange of `B`, has no strings.** -/
theorem signOp_conj_mem_compl (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) {S B : Finset 𝔼}
    (h : Disjoint S B) {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hD : D ∈ fermionRegion p r S) :
    signOp (cutExponent p r B) * D * signOp (cutExponent p r B) ∈ (configNet 𝔼 κ).region Bᶜ := by
  have hS : S ⊆ Bᶜ := fun x hx ↦ Finset.mem_compl.2 (Finset.disjoint_left.1 h hx)
  have hD' := fermionRegion_mono (p := p) (r := r) hS hD
  have h1 := (mem_fermionRegion.1 hD').1
  have h2 := (mem_fermionRegion_iff.1 hD').2
  have h0 := (mem_fermionRegion_iff.1 hD').1.1
  convert h1 using 1
  refine ext_ketL2_apply fun x y ↦ ?_
  rw [signOp_mul_mul_apply, signOp_mul_mul_apply]
  by_cases hxy : D (ketL2 y) x = 0
  · rw [hxy, mul_zero, mul_zero]
  congr 2
  have hB : ∀ e ∈ B, x e = y e := fun e he ↦ by
    by_contra hne
    exact hxy (h0 x y ⟨e, fun h ↦ Finset.mem_compl.1 h he, hne⟩)
  have h3 : ∑ e ∈ B, p e (x e) = ∑ e ∈ B, p e (y e) :=
    Finset.sum_congr rfl fun e he ↦ by rw [hB e he]
  have h4 : ∑ e ∈ Bᶜ, p e (x e) = ∑ e ∈ Bᶜ, p e (y e) := by
    have h5 := h2 x y hxy
    change ∑ e, p e (x e) = ∑ e, p e (y e) at h5
    rw [← Finset.sum_add_sum_compl B, ← Finset.sum_add_sum_compl B fun e ↦ p e (y e), h3] at h5
    exact add_left_cancel h5
  have h6 := fun x : 𝔼 → κ ↦ pairExponent_add_pairExponent hr
    (disjoint_compl_right (a := B)) x
  have h7 : ∀ x, cutExponent p r B x + cutExponent p r Bᶜ x =
      (∑ e ∈ Bᶜ, p e (x e)) * ∑ e ∈ B, p e (x e) := fun x ↦ by
    rw [← h6 x, cutExponent, cutExponent, compl_compl]
  have h8 := h7 x
  have h9 := h7 y
  rw [h3, h4, ← h9] at h8
  linear_combination h8 + CharTwo.add_self_eq_zero (cutExponent p r B y) -
    CharTwo.add_self_eq_zero (cutExponent p r Bᶜ x)

/-- **An even operator outside of `B`** multiplies the entropy of `B` by at most the square of its
norm. -/
theorem signedEntropy_apply_le (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) {S B : Finset 𝔼}
    (h : Disjoint S B) {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hD : D ∈ fermionRegion p r S) {d : ℝ}
    (hd : 0 < d) (hDd : ‖D‖ ≤ d) (y : ConfigL2 𝔼 κ) :
    signedEntropy p r (D y) B ≤ ENNReal.ofReal (d ^ 2) * signedEntropy p r y B := by
  set σ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := signOp (cutExponent p r B) with hσ
  have hσσ : σ * σ = 1 := signOp_mul_self _
  have hσ1 : ‖σ‖ ≤ 1 := σ.opNorm_le_bound zero_le_one fun x ↦ by rw [norm_signOp_apply, one_mul]
  have h1 : σ (D y) = (σ * D * σ) (σ y) := by
    change _ = (σ * D * σ * σ) y
    rw [mul_assoc, hσσ, mul_one]
    rfl
  rw [signedEntropy_eq, signedEntropy_eq, ← hσ, h1]
  refine configEntropy_apply_le disjoint_compl_left (signOp_conj_mem_compl hr h hD) hd ?_ _
  calc ‖σ * D * σ‖ ≤ ‖σ‖ * ‖D‖ * ‖σ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * d * 1 := by gcongr
    _ = d := by ring

/-- One vector has the entropies of `B` and of `B ∪ Q`. -/
theorem exists_common_vector (y : ConfigL2 𝔼 κ) {B Q : Finset 𝔼} (h : Disjoint B Q) :
    ∃ ψ : ConfigL2 𝔼 κ, (∀ k, ‖ψ k‖ = ‖y k‖) ∧ signedEntropy p r y B = configEntropy ψ B ∧
      signedEntropy p r y (B ∪ Q) = configEntropy ψ (B ∪ Q) := by
  set U := (B ∪ Q)ᶜ with hU
  have hUQ : Disjoint U Q := by
    rw [hU, disjoint_compl_left_iff]
    exact Finset.subset_union_right
  have hBc : Bᶜ = U ∪ Q := by
    ext e
    have he : e ∈ B → e ∉ Q := fun he ↦ Finset.disjoint_left.1 h he
    simp only [hU, Finset.mem_compl, Finset.mem_union, not_or]
    tauto
  let a : (𝔼 → κ) → ZMod 2 := fun k ↦
    pairExponent p r U B k + pairExponent p r Q B k + pairExponent p r U Q k
  have hB : ∀ k, cutExponent p r B k = pairExponent p r U B k + pairExponent p r Q B k := fun k ↦ by
    rw [cutExponent, hBc, pairExponent_union_left p r hUQ]
  have hBQ : ∀ k, cutExponent p r (B ∪ Q) k = pairExponent p r U B k + pairExponent p r U Q k :=
    fun k ↦ pairExponent_union_right p r _ h k
  have hz : ∀ t : ZMod 2, paritySign t * paritySign t = 1 := fun t ↦ by
    rw [← paritySign_add, CharTwo.add_self_eq_zero, paritySign_zero]
  refine ⟨signOp a y, fun k ↦ by rw [signOp_apply, norm_mul, norm_paritySign, one_mul], ?_, ?_⟩
  · refine configEntropy_eq_of_phases (u := fun _ ↦ 1) (w := fun k ↦
      paritySign (pairExponent p r U Q k))
      (fun _ ↦ norm_one) (fun _ ↦ norm_paritySign _) (fun _ _ _ ↦ rfl) (fun k k' hk ↦ ?_) fun k ↦ ?_
    · refine congrArg paritySign (pairExponent_congr (fun e he ↦ hk e ?_) fun e he ↦ hk e ?_)
      · exact Finset.mem_compl.1 (hBc ▸ Finset.mem_union_left _ he)
      · exact Finset.mem_compl.1 (hBc ▸ Finset.mem_union_right _ he)
    · rw [signOp_apply, hB, one_mul, ← mul_assoc, ← paritySign_add]
      congr 2
      linear_combination -CharTwo.add_self_eq_zero (pairExponent p r U Q k)
  · refine configEntropy_eq_of_phases (w := fun _ ↦ 1) (u := fun k ↦
      paritySign (pairExponent p r Q B k))
      (fun _ ↦ norm_paritySign _) (fun _ ↦ norm_one) (fun k k' hk ↦ ?_) (fun _ _ _ ↦ rfl) fun k ↦ ?_
    · exact congrArg paritySign (pairExponent_congr (fun e he ↦ hk e (Finset.mem_union_right _ he))
        fun e he ↦ hk e (Finset.mem_union_left _ he))
    · rw [signOp_apply, hBQ, mul_one, ← mul_assoc, ← paritySign_add]
      congr 2
      linear_combination -CharTwo.add_self_eq_zero (pairExponent p r Q B k)

/-- The bound of the entropy of the sites of `Q` by their mean energies. -/
def energyCost (w : 𝔼 → κ → ℝ) (z : ℝ) (y : ConfigL2 𝔼 κ) (Q : Finset 𝔼) : ℝ≥0∞ :=
  ∑ i ∈ Q, potentialEnergy (fun x : 𝔼 → κ ↦ w i (x i)) y +
    ENNReal.ofReal (‖y‖ ^ 2 * (Q.card * Real.log z))

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem energyCost_mono (w : 𝔼 → κ → ℝ) {z : ℝ} (hz : 1 ≤ z) (y : ConfigL2 𝔼 κ) {Q Q' : Finset 𝔼}
    (h : Q ⊆ Q') : energyCost w z y Q ≤ energyCost w z y Q' := by
  have := Real.log_nonneg hz
  have h1 : (Q.card : ℝ) ≤ Q'.card := by exact_mod_cast Finset.card_le_card h
  refine add_le_add (Finset.sum_le_sum_of_subset h) (ENNReal.ofReal_le_ofReal ?_)
  gcongr

section Energy

variable {w : 𝔼 → κ → ℝ} (hw : ∀ i x, 0 ≤ w i x) {z : ℝ} (hz : 1 ≤ z)
  (hs : ∀ i, Summable fun x ↦ Real.exp (-(w i x)))
  (hwz : ∀ i, ∑' x, Real.exp (-(w i x)) ≤ z)

include hw hz hs hwz

/-- Adding or removing the sites of `Q` changes the entropy by at most their mean energies. -/
theorem signedEntropy_union (y : ConfigL2 𝔼 κ) {B Q : Finset 𝔼} (h : Disjoint B Q) :
    signedEntropy p r y (B ∪ Q) ≤ signedEntropy p r y B + energyCost w z y Q ∧
      signedEntropy p r y B ≤ signedEntropy p r y (B ∪ Q) + energyCost w z y Q := by
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_common_vector (p := p) (r := r) y h
  have hn : ‖ψ‖ = ‖y‖ := norm_eq_of_norm_apply_eq hψ
  have h3 : configEntropy ψ Q ≤ energyCost w z y Q := by
    refine (configEntropy_le_of_energy ψ hw hz Q (fun i _ ↦ hs i) fun i _ ↦ hwz i).trans
      (le_of_eq ?_)
    simp only [energyCost, hn, potentialEnergy, hψ]
  rw [h1, h2]
  exact ⟨(configEntropy_union_le ψ h).trans (add_le_add le_rfl h3),
    (configEntropy_le_union_add ψ h).trans (add_le_add le_rfl h3)⟩

/-- **An even operator on `S`** changes the entropy of any set of sites by at most the square of its
norm and the mean energies of the sites of `S`. -/
theorem signedEntropy_apply_le_of_energy (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    {S : Finset 𝔼} (B : Finset 𝔼) {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hD : D ∈ fermionRegion p r S) {d : ℝ} (hd : 0 < d) (hDd : ‖D‖ ≤ d) (y : ConfigL2 𝔼 κ) :
    signedEntropy p r (D y) B ≤ ENNReal.ofReal (d ^ 2) *
      (signedEntropy p r y B + energyCost w z y S) + energyCost w z (D y) S := by
  have hsplit : B \ S ∪ B ∩ S = B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj : Disjoint (B \ S) (B ∩ S) := Finset.disjoint_left.2 fun x hx hx' ↦
    (Finset.mem_sdiff.1 hx).2 (Finset.mem_inter.1 hx').2
  have h1 := (signedEntropy_union (p := p) (r := r) hw hz hs hwz (D y) hdisj).1
  have h2 := (signedEntropy_union (p := p) (r := r) hw hz hs hwz y hdisj).2
  rw [hsplit] at h1 h2
  have h3 := signedEntropy_apply_le hr (Finset.disjoint_sdiff (s := S) (t := B)) hD hd hDd y
  refine h1.trans (add_le_add (h3.trans (mul_le_mul_right (h2.trans (add_le_add le_rfl ?_)) _)) ?_)
  · exact energyCost_mono w hz y Finset.inter_subset_right
  · exact energyCost_mono w hz (D y) Finset.inter_subset_right

/-- One summand of a nearly local operator. -/
theorem mul_signedEntropy_apply_le (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) {S : Finset 𝔼}
    (B : Finset 𝔼) {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hD : D ∈ fermionRegion p r S) {d : ℝ}
    (hd : 0 < d) (hDd : ‖D‖ ≤ d) {b b₀ b₁ : ℝ} (hb : d ≤ b) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    {χ : ConfigL2 𝔼 κ} (hχ : ‖χ‖ = 1)
    (hχe : ∀ i, potentialEnergy (fun x : 𝔼 → κ ↦ w i (x i)) χ ≤ ENNReal.ofReal b₀)
    (hDe : ∀ i ∈ S, potentialEnergy (fun x : 𝔼 → κ ↦ w i (x i)) (D χ) ≤ ENNReal.ofReal (b₁ * d))
    {v m : ℝ} (hv : 0 ≤ v) (hvm : v ≤ m ^ 2) :
    ENNReal.ofReal v * signedEntropy p r (D χ) B ≤
      ENNReal.ofReal (b * (m ^ 2 * ((S.card + 1) * d))) * signedEntropy p r χ B +
        ENNReal.ofReal (m ^ 2 * ((S.card + 1) * d) * (b * (b₀ + 2 * Real.log z) + b₁)) := by
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have hb0 : 0 < b := hd.trans_le hb
  have hDχ : ‖D χ‖ ≤ d := by simpa [hχ] using D.le_of_opNorm_le hDd χ
  have hc : ∀ (y : ConfigL2 𝔼 κ) {m l : ℝ}, 0 ≤ m → ‖y‖ ^ 2 ≤ l →
      (∀ i ∈ S, potentialEnergy (fun x : 𝔼 → κ ↦ w i (x i)) y ≤ ENNReal.ofReal m) →
      energyCost w z y S ≤ ENNReal.ofReal (S.card * (m + l * Real.log z)) := by
    intro y m l hm hl hy
    have h2 := Finset.sum_le_sum hy
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h2
    refine (add_le_add h2 le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (S.card : ℝ) * Real.log z)
    linarith
  have h2 := signedEntropy_apply_le_of_energy hw hz hs hwz hr B hD hd hDd χ
  have h3 := hc χ hb₀ (l := 1) (by rw [hχ, one_pow]) fun i _ ↦ hχe i
  have h4 := hc (D χ) (mul_nonneg hb₁ hd.le) (l := d ^ 2) (pow_le_pow_left₀ (norm_nonneg _) hDχ 2)
    hDe
  refine (mul_le_mul_right (h2.trans (add_le_add (mul_le_mul_right (add_le_add le_rfl h3) _)
    h4)) _).trans ?_
  have hdb : d ^ 2 ≤ b * d := by rw [sq]; exact mul_le_mul_of_nonneg_right hb hd.le
  have hcard : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hv, add_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul hv,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    (ENNReal.ofReal_le_ofReal ?_)
  · calc v * d ^ 2 ≤ m ^ 2 * (b * d) := mul_le_mul hvm hdb (sq_nonneg _) (sq_nonneg _)
      _ = m ^ 2 * (b * d) * 1 := (mul_one _).symm
      _ ≤ m ^ 2 * (b * d) * (S.card + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · rw [← mul_add]
    calc _ ≤ m ^ 2 * (b * d * (S.card * (b₀ + 1 * Real.log z)) +
            S.card * (b₁ * d + b * d * Real.log z)) := by
          refine mul_le_mul hvm (add_le_add (mul_le_mul_of_nonneg_right hdb
            (by positivity)) (mul_le_mul_of_nonneg_left (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hdb hlog)) hcard)) (by positivity) (sq_nonneg _)
      _ = m ^ 2 * (S.card * d) * (b * (b₀ + 2 * Real.log z) + b₁) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          gcongr
          linarith

/-- **The entropy after a nearly local operator, with any number of states of a site.** Let `χ` be a
unit vector in which the mean energy of every site is at most `b₀`, and let `D_r`, `r < N`, be even
operators on `S_r` with `‖D_r‖ ≤ d_r ≤ b`, such that the mean energy of the sites of `S_r` in
`D_r χ` is at most `b₁ d_r` each. If `∑_r (r + 2)² (|S_r| + 1) d_r ≤ T`, then for every set `B` of
sites

`S(B; ∑_r D_r χ) ≤ b T S(B; χ) + b T (b₀ + 2 log z) + T b₁ + 2 T + (b T)²`. -/
theorem signedEntropy_sum_apply_le (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) (B : Finset 𝔼)
    {N : ℕ} {S : ℕ → Finset 𝔼} {D : ℕ → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hD : ∀ n, D n ∈ fermionRegion p r (S n)) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hDd : ∀ n, ‖D n‖ ≤ d n) {b b₀ b₁ T : ℝ} (hb : ∀ n, d n ≤ b) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (hT : ∑ n ∈ Finset.range N, ((n : ℝ) + 2) ^ 2 * (((S n).card + 1) * d n) ≤ T)
    {χ : ConfigL2 𝔼 κ} (hχ : ‖χ‖ = 1)
    (hχe : ∀ i, potentialEnergy (fun x : 𝔼 → κ ↦ w i (x i)) χ ≤ ENNReal.ofReal b₀)
    (hDe : ∀ n < N, ∀ i ∈ S n,
      potentialEnergy (fun x : 𝔼 → κ ↦ w i (x i)) (D n χ) ≤ ENNReal.ofReal (b₁ * d n)) :
    signedEntropy p r (∑ n ∈ Finset.range N, D n χ : ConfigL2 𝔼 κ) B ≤
      ENNReal.ofReal (b * T) * signedEntropy p r χ B +
        ENNReal.ofReal (b * T * (b₀ + 2 * Real.log z) + T * b₁ + 2 * T + (b * T) ^ 2) := by
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have hb0 : 0 < b := (hd 0).trans_le (hb 0)
  have hT0 : 0 ≤ T := le_trans (Finset.sum_nonneg fun n _ ↦ by have := hd n; positivity) hT
  set v : Fin N → ℝ := fun n ↦ (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ with hv
  have hv0 : ∀ n, 0 < v n := fun n ↦ by positivity
  have hvle : ∀ n : Fin N, (v n)⁻¹ ≤ ((n : ℝ) + 2) ^ 2 := fun n ↦ by
    rw [hv, inv_inv]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  set σ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := signOp (cutExponent p r B) with hσ
  have hσ1 : ∀ y, ‖σ y‖ ≤ ‖y‖ := fun y ↦ (norm_signOp_apply _ y).le
  have hDχ : ∀ n, ‖D n χ‖ ≤ d n := fun n ↦ by
    simpa [hχ] using (D n).le_of_opNorm_le (hDd n) χ
  have h1 := configEntropy_sum_le (J := Fin N) hv0 (LocalOperatorEntropy.sum_inv_mul_le_one N)
    (n := fun n ↦ d n) (fun n : Fin N ↦ σ (D n χ)) (fun n ↦ (hσ1 _).trans (hDχ n)) B
  rw [signedEntropy_eq, ← hσ, map_sum, ← Fin.sum_univ_eq_sum_range fun n ↦ σ (D n χ)]
  refine h1.trans ?_
  set t : Fin N → ℝ := fun n ↦ ((n : ℝ) + 2) ^ 2 * (((S n).card + 1) * d n) with ht
  have hT' : ∑ n, t n ≤ T := by
    rwa [ht, Fin.sum_univ_eq_sum_range fun n : ℕ ↦ ((n : ℝ) + 2) ^ 2 * (((S n).card + 1) * d n)]
  have ht0 : ∀ n, 0 ≤ t n := fun n ↦ by have := hd n; positivity
  have hone : ∀ n : Fin N, ENNReal.ofReal (v n)⁻¹ * configEntropy (σ (D n χ) : ConfigL2 𝔼 κ) B ≤
      ENNReal.ofReal (b * t n) * signedEntropy p r χ B +
        ENNReal.ofReal (t n * (b * (b₀ + 2 * Real.log z) + b₁)) := fun n ↦ by
    rw [← signedEntropy_eq]
    exact mul_signedEntropy_apply_le hw hz hs hwz hr B (hD n) (hd n) (hDd n) (hb n) hb₀ hb₁ hχ hχe
      (hDe n n.isLt) (inv_pos.2 (hv0 n)).le (hvle n)
  refine (add_le_add (Finset.sum_le_sum fun n _ ↦ hone n) le_rfl).trans ?_
  have hc0 : 0 ≤ b * (b₀ + 2 * Real.log z) + b₁ := by positivity
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg hb0.le (ht0 n),
    ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (ht0 n) hc0, ← Finset.mul_sum,
    ← Finset.sum_mul, add_assoc, ← ENNReal.ofReal_add (mul_nonneg (Finset.sum_nonneg fun n _ ↦
      ht0 n) hc0) (by positivity)]
  refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hT' hb0.le)) _) (ENNReal.ofReal_le_ofReal ?_)
  -- the rest
  have h5 : ∀ n : Fin N, √((v n)⁻¹ * d n ^ 2) ≤ t n := fun n ↦ by
    have hdn := hd n
    have h6 : (v n)⁻¹ * d n ^ 2 ≤ (((n : ℝ) + 2) * d n) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hvle n) (sq_nonneg _)
    refine (Real.sqrt_le_sqrt h6).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    have hn0 : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
    have h7 : ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    calc ((n : ℝ) + 2) * d n ≤ ((n : ℝ) + 2) ^ 2 * (1 * d n) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right h7 hdn.le
      _ ≤ t n := by
          simp only [ht]
          gcongr
          linarith [(Nat.cast_nonneg (S n).card : (0 : ℝ) ≤ (S n).card)]
  have h8 : ∀ n : Fin N, (v n)⁻¹ * d n ^ 2 ≤ b * t n := fun n ↦ by
    have hdn := hd n
    calc (v n)⁻¹ * d n ^ 2 ≤ ((n : ℝ) + 2) ^ 2 * (b * (1 * d n)) := by
          refine mul_le_mul (hvle n) ?_ (sq_nonneg _) (sq_nonneg _)
          rw [sq, one_mul]
          exact mul_le_mul_of_nonneg_right (hb n) hdn.le
      _ ≤ ((n : ℝ) + 2) ^ 2 * (b * (((S n).card + 1) * d n)) := by
          gcongr
          linarith [(Nat.cast_nonneg (S n).card : (0 : ℝ) ≤ (S n).card)]
      _ = b * t n := by simp only [ht]; ring
  have h9 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ h5 n
  have h10 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ h8 n
  rw [← Finset.mul_sum] at h10
  have h11 : (∑ n, (v n)⁻¹ * d n ^ 2) ^ 2 ≤ (b * T) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun n _ ↦ by have := hv0 n; positivity)
      (h10.trans (mul_le_mul_of_nonneg_left hT' hb0.le)) 2
  have h12 := mul_le_mul_of_nonneg_right hT' hc0
  linarith

end Energy

end ProductVacuum

end LGT

end
