/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolymerSums
import LGTLean.Reduction.ProductVacuum.CutAreaLaw
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The orders of the dressing in the coupling

Let `H(z) = Σ_e ε_e + z Σ_i c_i V_i` with weak terms `V_i`
(`LGT.ProductVacuum.IsWeakPerturbationIn`), local for an exchange factor `σ`, and `|c_i| ≤ 1`. The
terms preserve a charge whose neutral configurations are central
(`LGT.ProductVacuum.IsCentralCharge`); for `σ = 1` every charge will do, and for fermions it is the
parity. The dressing `T(z)` is analytic for
`|z| < 1`, so `T(z) = Σ_n z^n T⁽ⁿ⁾`. This file bounds the coefficients `T⁽ⁿ⁾`
(`LGT.ProductVacuum.dressingCoeff`) and determines on which configurations they do not vanish.

* *The norm.* In every norm in which the terms are bounded, the part of `T⁽ⁿ⁾` excited at a site is
  at most `1/(2k)`, for every `n`, by Cauchy's estimate
  (`LGT.ProductVacuum.IsWeakPerturbationIn.excSiteNorm_dressingCoeff_le`).
* *The support.* If `T⁽ⁿ⁾(x) ≠ 0`, the excited sites of `x` lie in the union of the supports of a
  connected set of at most `n` terms
  (`LGT.ProductVacuum.IsWeakPerturbationIn.exists_cover_of_dressingCoeff_ne_zero`).

The support is a case of a general statement. A function `ℓ` of the configurations *bounds the
order* (`LGT.ProductVacuum.IsOrder`) if it is compatible with the steps of the cluster equation: a
term raises it by at most one, and it is subadditive for excitations created near the same term.
Then `T⁽ⁿ⁾(x) = 0` for `n < ℓ x`
(`LGT.ProductVacuum.IsWeakPerturbationIn.dressingCoeff_eq_zero`). In a gauge theory the total height
of the links, divided by the number of links of a plaquette, is another example.

*Proof of the general statement.* The iterates satisfy `|T_m(z)(x)| ≤ C_m |z|^{ℓ x}`. In the cluster
equation of a term `V_i` conjugate all operators with the multiplication by `|z|^{m_i}`, `m_i` the
version of `ℓ` near `i`: the creation operators stay bounded as `z → 0`, and `z V_i` does.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Metric Filter Topology
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {σ : ExchangeFactor o} {ε : ∀ e, X e → ℝ} {A : ι → Matrix (Config X) (Config X) ℂ}
  {Δ v : ℝ} {k d : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Seminorm ℂ (L1 (Config X))}
  {Q : Type*} [AddCommGroup Q] {q : Config X → Q}

/-! ### Conjugation with a multiplication operator -/

/-- The norm of an operator on `ℓ¹` is bounded by its values on the basis functions. -/
theorem opNorm_le_of_ket {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {B : L1 Ω →L[ℂ] L1 Ω} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x, ‖B (ket x)‖ ≤ M) : ‖B‖ ≤ M := by
  refine B.opNorm_le_bound hM fun f ↦ ?_
  rw [apply_eq_sum, PiLp.norm_eq_of_L1 f, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem norm_ket {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x : Ω) : ‖(ket x : L1 Ω)‖ = 1 := by
  rw [ket, PiLp.norm_single, norm_one]

/-- The multiplication by `t^{m x}` as an invertible operator. -/
def powDiag {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (m : Ω → ℕ) (t : ℝ) (ht : 0 < t) :
    (L1 Ω →L[ℂ] L1 Ω)ˣ where
  val := diag fun x ↦ ((t : ℂ) ^ m x)⁻¹
  inv := diag fun x ↦ (t : ℂ) ^ m x
  val_inv := ext_ket fun x ↦ by
    have : (t : ℂ) ^ m x ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht.ne')
    rw [mul_apply_eq_comp, diag_ket, map_smul, diag_ket, smul_smul,
      mul_inv_cancel₀ this, one_smul]
    rfl
  inv_val := ext_ket fun x ↦ by
    have : (t : ℂ) ^ m x ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht.ne')
    rw [mul_apply_eq_comp, diag_ket, map_smul, diag_ket, smul_smul,
      inv_mul_cancel₀ this, one_smul]
    rfl

theorem conjExp_units_conj {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (U : Aˣ) (a V : A) : (U : A) * conjExp a V * (↑U⁻¹ : A) =
      conjExp ((U : A) * a * (↑U⁻¹ : A)) ((U : A) * V * (↑U⁻¹ : A)) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : -((U : A) * a * (↑U⁻¹ : A)) = (U : A) * (-a) * (↑U⁻¹ : A) := by noncomm_ring
  rw [conjExp, conjExp, h1, NormedSpace.exp_units_conj, NormedSpace.exp_units_conj]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-! ### Functions that bound the order -/

variable (o S A) in
/-- **A function `ℓ` that bounds the order** of the expansion in the terms. Near every term `i`
there is a version `m i` of `ℓ`. -/
structure IsOrder (ℓ : Config X → ℕ) (m : ι → Config X → ℕ) (a b : ℕ) : Prop where
  /-- The version near a term vanishes at the vacuum. -/
  vacuum : ∀ i, m i o = 0
  /-- Excitations that meet the support of the term `i` add at most their `ℓ`. -/
  join_le : ∀ i w y, Apart o w y → (∃ e ∈ S i, w e ≠ o e) → m i (join o w y) ≤ ℓ w + m i y
  /-- The term `i` raises its version by at most `a`. -/
  term_le : ∀ i x y, A i x y ≠ 0 → m i x ≤ m i y + a
  /-- `ℓ` is at most the version near `i` plus `b`. -/
  le : ∀ i x, ℓ x ≤ m i x + b
  /-- One term raises `ℓ` by at most one. -/
  add_le : a + b ≤ 1

variable {ℓ : Config X → ℕ} {m : ι → Config X → ℕ} {a b : ℕ}

omit [Fintype ι] in
/-- One term of the cluster equation, for a function `T` bounded by `C t^{ℓ x}`. -/
theorem IsOrder.norm_conjExp_apply_le (hO : IsOrder o S A ℓ m a b) {i : ι}
    (hA : IsLocal σ (S i) (A i)) {T : Config X → ℂ} (hTc : σ.IsCentralFun T)
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1) (hT : ∀ x, ‖T x‖ ≤ C * t ^ ℓ x)
    (x : Config X) :
    t * ‖conjExp (creation σ T) (ofMatrix (A i)) (ket o) x‖ ≤
      (∑ x, ∑ y, ‖A i x y‖) * Real.exp (2 * (Fintype.card (Config X) * C)) * t ^ ℓ x := by
  set K : ℝ := ∑ x, ∑ y, ‖A i x y‖ with hK
  have hK0 : 0 ≤ K := by positivity
  set U := powDiag (m i) t ht with hU
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hinv : ∀ y, (↑U⁻¹ : L1 (Config X) →L[ℂ] L1 (Config X)) (ket y) =
      (t : ℂ) ^ m i y • ket y := fun y ↦ diag_ket _ y
  have hval : ∀ y, (U : L1 (Config X) →L[ℂ] L1 (Config X)) (ket y) =
      ((t : ℂ) ^ m i y)⁻¹ • ket y := fun y ↦ diag_ket _ y
  rw [conjExp_creation_eq hA hTc]
  set T' := near o (S i) T with hT'
  -- The creation operator after the conjugation.
  have h1 : ‖(U : L1 (Config X) →L[ℂ] L1 (Config X)) * creation σ T' * ↑U⁻¹‖ ≤
      Fintype.card (Config X) * C := by
    refine opNorm_le_of_ket (by positivity) fun y ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hinv,
      map_smul, map_smul, creation_ket, map_sum, Finset.smul_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [create_ket, hT', near_apply]
    split_ifs with hw hwy
    · rw [map_smul, map_smul, hval, norm_smul, norm_smul, norm_smul, norm_smul, norm_ket, mul_one,
        norm_inv, norm_pow, norm_pow, hnt, σ.norm_factor, one_mul]
      have h2 := hO.join_le i w y hwy hw
      have h3 : t ^ (ℓ w + m i y) ≤ t ^ m i (join o w y) := pow_le_pow_of_le_one ht.le ht1 h2
      have h4 : (0 : ℝ) < t ^ m i (join o w y) := by positivity
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ h4]
      calc _ ≤ t ^ m i y * (C * t ^ ℓ w) := by gcongr; exact hT w
        _ = C * t ^ (ℓ w + m i y) := by rw [pow_add]; ring
        _ ≤ _ := by gcongr
    all_goals simpa using hC
  -- The term after the conjugation.
  have h2 : ‖(U : L1 (Config X) →L[ℂ] L1 (Config X)) * ofMatrix (A i) * ↑U⁻¹‖ ≤
      (t ^ a)⁻¹ * K := by
    refine opNorm_le_of_ket (by positivity) fun y ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hinv,
      map_smul, map_smul, PiLp.norm_eq_of_L1, hK, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have h3 : ((U : L1 (Config X) →L[ℂ] L1 (Config X)) (ofMatrix (A i) (ket y))) w =
        ((t : ℂ) ^ m i w)⁻¹ * A i w y := by
      change diag _ _ w = _
      rw [diag_apply, ofMatrix_ket_apply]
    rw [PiLp.smul_apply, h3, norm_smul, norm_mul, norm_inv, norm_pow, norm_pow, hnt]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun y ↦ ‖A i w y‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ y))
        (by positivity))
    by_cases h0 : A i w y = 0
    · simp [h0]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one ht.le ht1 (hO.term_le i w y h0)
  -- The vector after the conjugation.
  set B := conjExp (creation σ T') (ofMatrix (A i)) with hB
  have h3 : (U : L1 (Config X) →L[ℂ] L1 (Config X)) (B (ket o)) =
      ((U : L1 (Config X) →L[ℂ] L1 (Config X)) * B * ↑U⁻¹) (ket o) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hinv,
      hO.vacuum, pow_zero, one_smul]
  have h4 : ‖(U : L1 (Config X) →L[ℂ] L1 (Config X)) (B (ket o))‖ ≤
      (t ^ a)⁻¹ * K * Real.exp (2 * (Fintype.card (Config X) * C)) := by
    rw [h3, hB, conjExp_units_conj]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [norm_ket, mul_one]
    refine (norm_conjExp_le ContinuousLinearMap.norm_id_le _ _).trans ?_
    gcongr
  have h5 : ((U : L1 (Config X) →L[ℂ] L1 (Config X)) (B (ket o))) x =
      ((t : ℂ) ^ m i x)⁻¹ * B (ket o) x := diag_apply _ _ x
  have h6 := (PiLp.norm_apply_le ((U : L1 (Config X) →L[ℂ] L1 (Config X)) (B (ket o))) x).trans h4
  rw [h5, norm_mul, norm_inv, norm_pow, hnt, inv_mul_le_iff₀ (by positivity)] at h6
  have h7 : t * (t ^ m i x * (t ^ a)⁻¹) ≤ t ^ ℓ x := by
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_succ', ← pow_add]
    refine pow_le_pow_of_le_one ht.le ht1 ?_
    have h8 := hO.le i x
    have h9 := hO.add_le
    omega
  calc _ ≤ t * (t ^ m i x * ((t ^ a)⁻¹ * K * Real.exp (2 * (Fintype.card (Config X) * C)))) := by
        gcongr
    _ = t * (t ^ m i x * (t ^ a)⁻¹) * (K * Real.exp (2 * (Fintype.card (Config X) * C))) := by ring
    _ ≤ t ^ ℓ x * (K * Real.exp (2 * (Fintype.card (Config X) * C))) := by gcongr
    _ = _ := by ring

/-- **The iterates vanish at `x` to the order `ℓ x`.** -/
theorem IsOrder.norm_clusterIterateWith_le (hO : IsOrder o S A ℓ m a b)
    (hA : ∀ i, IsLocal σ (S i) (A i)) (hq : IsCentralCharge σ A q) (c : ι → ℂ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ∀ x,
      ‖clusterIterateWith σ ε A n (z • c) x‖ ≤ C * ‖z‖ ^ ℓ x := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun z _ _ x ↦ by simp⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    set K : ι → ℝ := fun i ↦ (∑ x, ∑ y, ‖A i x y‖) *
      Real.exp (2 * (Fintype.card (Config X) * C))
    have hK : ∀ i, 0 ≤ K i := fun i ↦ by positivity
    refine ⟨∑ x, (∑ i, ‖c i‖ * K i) * ‖(energy ε x : ℂ)‖⁻¹, by positivity,
      fun z hz hz1 x ↦ ?_⟩
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [clusterIterateWith_succ, clusterStep_smul, norm_div, norm_neg, div_eq_mul_inv]
    have h1 : ‖∑ i, (z • c) i * conjExp (creation σ (clusterIterateWith σ ε A n (z • c)))
        (ofMatrix (A i)) (ket o) x‖ ≤ (∑ i, ‖c i‖ * K i) * ‖z‖ ^ ℓ x := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, mul_comm ‖z‖, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hO.norm_conjExp_apply_le (hA i)
          (hq.isCentralFun (hq.clusterIterateWith_eq_zero (z • c) n)) hC hz0 hz1 (h z hz hz1) x)
        (norm_nonneg _)
    calc _ ≤ (∑ i, ‖c i‖ * K i) * ‖z‖ ^ ℓ x * ‖(energy ε x : ℂ)‖⁻¹ := by gcongr
      _ = (∑ i, ‖c i‖ * K i) * ‖(energy ε x : ℂ)‖⁻¹ * ‖z‖ ^ ℓ x := by ring
      _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun x ↦ (∑ i, ‖c i‖ * K i) * ‖(energy ε x : ℂ)‖⁻¹)
          (fun _ _ ↦ by positivity) (Finset.mem_univ x)

/-! ### The coefficients of the dressing -/

variable (σ ε A) in
/-- **The coefficient `T⁽ⁿ⁾`** of `z^n` in the dressing at the couplings `z c`. -/
def dressingCoeff (c : ι → ℂ) (n : ℕ) : Config X → ℂ :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n (fun z : ℂ ↦ dressingWith σ ε A (z • c)) 0

namespace IsWeakPerturbationIn

theorem norm_smul_lt_one {c : ι → ℂ} (hc : ‖c‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) : ‖z • c‖ < 1 := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg z) hc).trans_lt hz

variable {c : ι → ℂ}

theorem differentiableOn_dressing_smul
    (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) (hc : ‖c‖ ≤ 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ dressingWith σ ε A (z • c)) (ball 0 1) :=
  h.differentiableOn_dressingWith hq isOpen_ball (by fun_prop) fun _ hz ↦
    norm_smul_lt_one hc (mem_ball_zero_iff.1 hz)

/-- **The expansion of the dressing in the coupling.** -/
theorem hasSum_dressingCoeff (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q)
    (hc : ‖c‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ z ^ n • dressingCoeff σ ε A c n) (dressingWith σ ε A (z • c)) := by
  refine (Complex.hasSum_taylorSeries_on_ball (h.differentiableOn_dressing_smul hq hc)
    (mem_ball_zero_iff.2 hz)).congr_fun fun n ↦ ?_
  rw [sub_zero, dressingCoeff, smul_comm]

/-- Cauchy's estimate for a linear functional of the coefficients. -/
theorem norm_apply_dressingCoeff_le (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q)
    (hc : ‖c‖ ≤ 1) (φ : (Config X → ℂ) →L[ℂ] ℂ) {M r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖φ (dressingWith σ ε A (z • c))‖ ≤ M) (n : ℕ) :
    ‖φ (dressingCoeff σ ε A c n)‖ ≤ M / r ^ n := by
  have hd := h.differentiableOn_dressing_smul hq hc
  have hcd : ContDiffAt ℂ n (fun z : ℂ ↦ dressingWith σ ε A (z • c)) 0 :=
    (hd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h1 : φ (iteratedDeriv n (fun z : ℂ ↦ dressingWith σ ε A (z • c)) 0) =
      iteratedDeriv n (fun z : ℂ ↦ φ (dressingWith σ ε A (z • c))) 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
    exact congrArg (fun F ↦ F fun _ ↦ 1) (φ.iteratedFDeriv_comp_left hcd le_rfl).symm
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (((φ.differentiable.comp_differentiableOn hd).mono
      (closedBall_subset_ball hr1)).diffContOnCl_ball subset_rfl)
    fun z hz ↦ hM z (mem_sphere_zero_iff_norm.1 hz)
  rw [dressingCoeff, map_smul, h1, norm_smul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity), ← mul_div_assoc]
  exact h2

/-- **The coefficients are small**, in every norm of the blocks in which the terms are. -/
theorem excSiteNorm_dressingCoeff_le (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q)
    (hν : IsExcitationNorm σ ν)
    (hΦ : ∀ i f, excNorm ν o (A i *ᵥ f) ≤ v * excNorm ν o f) (hc : ‖c‖ ≤ 1) (n : ℕ) (e : E) :
    excSiteNorm o ν (dressingCoeff σ ε A c n) e ≤ 1 / (2 * k) := by
  set w : Finset E → ℝ := fun I ↦ if e ∈ I then (I.card : ℝ) else 0
  obtain ⟨φ, hφ, hφ1⟩ := (excSeminorm ν o).exists_dual_eq
    (WithLp.toLp 1 (weigh o w (dressingCoeff σ ε A c n)))
  let ψ : (Config X → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun T := φ (WithLp.toLp 1 (weigh o w T))
      map_add' T T' := by rw [weigh_add, WithLp.toLp_add, map_add]
      map_smul' z T := by rw [weigh_smul, WithLp.toLp_smul, map_smul]; rfl }
  have hψ : ∀ T, ψ T = φ (WithLp.toLp 1 (weigh o w T)) := fun _ ↦ rfl
  have h1 : ∀ r : ℝ, 0 < r → r < 1 →
      excSiteNorm o ν (dressingCoeff σ ε A c n) e ≤ 1 / (2 * k) / r ^ n := fun r hr hr1 ↦ by
    have h2 := h.norm_apply_dressingCoeff_le hq hc ψ hr hr1 (M := 1 / (2 * k)) (fun z hz ↦
      (hφ _).trans (h.excSiteNorm_dressingWith_le hq hν hΦ (norm_smul_lt_one hc (hz ▸ hr1)) e)) n
    rwa [hψ, hφ1, Complex.norm_real, Real.norm_of_nonneg (apply_nonneg _ _)] at h2
  have h2 : Tendsto (fun r : ℝ ↦ 1 / (2 * (k : ℝ)) / r ^ n) (𝓝[<] 1) (𝓝 (1 / (2 * k))) := by
    have h3 : ContinuousAt (fun r : ℝ ↦ 1 / (2 * (k : ℝ)) / r ^ n) 1 :=
      continuousAt_const.div (continuousAt_id.pow n) (by change (1 : ℝ) ^ n ≠ 0; simp)
    have h4 := h3.tendsto
    simp only [one_pow, div_one] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact h1 r hr.1 hr.2

/-- The coefficients have no vacuum component. -/
theorem dressingCoeff_vacuum (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q)
    (hc : ‖c‖ ≤ 1) (n : ℕ) : dressingCoeff σ ε A c n o = 0 := by
  have h1 := h.norm_apply_dressingCoeff_le hq hc
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Config X ↦ ℂ) o) (r := 1 / 2) (M := 0)
    (by norm_num) (by norm_num) (fun z hz ↦ by
      rw [ContinuousLinearMap.proj_apply, (h.dressingWith_mem hq (norm_smul_lt_one hc
        (by rw [hz]; norm_num))).1, norm_zero]) n
  rw [zero_div] at h1
  exact norm_le_zero_iff.1 h1

/-- **The coefficients are neutral.** -/
theorem dressingCoeff_eq_zero_of_charge (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) (hc : ‖c‖ ≤ 1) (n : ℕ) {x : Config X} (hx : q x ≠ 0) :
    dressingCoeff σ ε A c n x = 0 := by
  have h1 := h.norm_apply_dressingCoeff_le hq hc
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Config X ↦ ℂ) x) (r := 1 / 2) (M := 0)
    (by norm_num) (by norm_num) (fun z hz ↦ by
      rw [ContinuousLinearMap.proj_apply, h.dressingWith_eq_zero hq (norm_smul_lt_one hc
        (by rw [hz]; norm_num)) x hx, norm_zero]) n
  rw [zero_div] at h1
  exact norm_le_zero_iff.1 h1

/-- **The dressing vanishes at `x` to the order `ℓ x`**: `T⁽ⁿ⁾(x) = 0` for `n < ℓ x`. -/
theorem dressingCoeff_eq_zero (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q)
    (hO : IsOrder o S A ℓ m a b) (hc : ‖c‖ ≤ 1) {n : ℕ} {x : Config X} (hn : n < ℓ x) :
    dressingCoeff σ ε A c n x = 0 := by
  obtain ⟨C, hC, h1⟩ := hO.norm_clusterIterateWith_le (ε := ε) h.isLocal hq c (ℓ x)
  -- The dressing is near the iterate.
  have h2 : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 2 →
      ‖dressingWith σ ε A (z • c) x‖ ≤ (C + 2 / k) * ‖z‖ ^ ℓ x := fun z hz hz1 ↦ by
    have hzc : ‖z • c‖ ≤ ‖z‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg z) hc
    have hzc1 : ‖z • c‖ < 1 := by linarith
    have h3 := dist_le_of_le_geometric_of_tendsto (r := ‖z‖) (C := 1 / k) (by linarith)
      (fun j ↦ by
        rw [dist_comm, dist_eq_norm]
        refine (h.norm_clusterIterateWith_succ_sub_le hq hzc1 j).trans ?_
        gcongr
        refine (pow_le_pow_left₀ (norm_nonneg _) hzc _).trans ?_
        exact pow_le_pow_of_le_one (norm_nonneg z) (by linarith) (Nat.le_succ j))
      (h.tendsto_clusterIterateWith hq hzc1) (ℓ x)
    have h4 : 1 / (k : ℝ) * ‖z‖ ^ ℓ x / (1 - ‖z‖) ≤ 2 / k * ‖z‖ ^ ℓ x := by
      rw [div_le_iff₀ (by linarith)]
      have h5 : 0 ≤ 1 / (k : ℝ) * ‖z‖ ^ ℓ x := by positivity
      calc _ ≤ 1 / (k : ℝ) * ‖z‖ ^ ℓ x * (2 * (1 - ‖z‖)) :=
            le_mul_of_one_le_right h5 (by linarith)
        _ = _ := by ring
    have h6 := (dist_le_pi_dist _ _ x).trans (h3.trans h4)
    rw [dist_eq_norm, norm_sub_rev] at h6
    calc _ = ‖clusterIterateWith σ ε A (ℓ x) (z • c) x +
          (dressingWith σ ε A (z • c) x - clusterIterateWith σ ε A (ℓ x) (z • c) x)‖ := by
          rw [add_sub_cancel]
      _ ≤ C * ‖z‖ ^ ℓ x + 2 / k * ‖z‖ ^ ℓ x :=
          (norm_add_le _ _).trans (add_le_add (h1 z hz (by linarith) x) h6)
      _ = _ := by ring
  set M := C + 2 / (k : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have h3 : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ‖dressingCoeff σ ε A c n x‖ ≤ M * r := fun r hr hr1 ↦ by
    have h4 := h.norm_apply_dressingCoeff_le hq hc
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Config X ↦ ℂ) x) hr (by linarith)
      (M := M * r ^ ℓ x) (fun z hz ↦ by
        have h5 := h2 z (norm_pos_iff.1 (hz ▸ hr)) (hz ▸ hr1)
        rwa [hz] at h5) n
    refine h4.trans ?_
    rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le (by linarith) hn) hM0
  have h4 : Tendsto (fun r : ℝ ↦ M * r) (𝓝[>] 0) (𝓝 0) := by
    have h5 : ContinuousAt (fun r : ℝ ↦ M * r) 0 := by fun_prop
    have h6 := h5.tendsto
    rw [mul_zero] at h6
    exact h6.mono_left nhdsWithin_le_nhds
  refine norm_le_zero_iff.1 (ge_of_tendsto h4 ?_)
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
  exact h3 r hr.1 hr.2

end IsWeakPerturbationIn

/-! ### Heights -/

/-- **A total height bounds the order**: if every term raises the total height `Σ_e ht e (x e)` by
at most `r`, the total height divided by `r`, rounded up, bounds the order. -/
theorem isOrder_height {ht : ∀ e, X e → ℕ} (h0 : ∀ e, ht e (o e) = 0) {r : ℕ} (hr : 1 ≤ r)
    (hA : ∀ i x y, A i x y ≠ 0 → ∑ e, ht e (x e) ≤ ∑ e, ht e (y e) + r) :
    IsOrder o S A (fun x ↦ (∑ e, ht e (x e) + (r - 1)) / r)
      (fun _ x ↦ (∑ e, ht e (x e) + (r - 1)) / r) 1 0 where
  vacuum _ := by
    simp only [h0, Finset.sum_const_zero, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  join_le _ w y _ _ := by
    have h1 : ∑ e, ht e (join o w y e) ≤ ∑ e, ht e (w e) + ∑ e, ht e (y e) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [join]
      split_ifs
      · exact Nat.le_add_left _ _
      · exact Nat.le_add_right _ _
    have h2 := Nat.div_add_mod (∑ e, ht e (y e) + (r - 1)) r
    have h3 := Nat.mod_lt (∑ e, ht e (y e) + (r - 1)) hr
    rw [← Nat.add_mul_div_left _ _ hr]
    refine Nat.div_le_div_right ?_
    omega
  term_le i x y hxy := by
    rw [← Nat.add_div_right _ hr]
    exact Nat.div_le_div_right (by have := hA i x y hxy; omega)
  le _ _ := le_rfl
  add_le := le_rfl

/-- **In the order `n` of the dressing the total height is at most `r n`.** -/
theorem IsWeakPerturbationIn.sum_height_le_of_dressingCoeff_ne_zero
    (h : IsWeakPerturbationIn σ p ε S A Δ v k d) (hq : IsCentralCharge σ A q)
    {ht : ∀ e, X e → ℕ} (h0 : ∀ e, ht e (o e) = 0) {r : ℕ} (hr : 1 ≤ r)
    (hA : ∀ i x y, A i x y ≠ 0 → ∑ e, ht e (x e) ≤ ∑ e, ht e (y e) + r) {c : ι → ℂ}
    (hc : ‖c‖ ≤ 1) {n : ℕ} {x : Config X} (hx : dressingCoeff σ ε A c n x ≠ 0) :
    ∑ e, ht e (x e) ≤ r * n := by
  by_contra h1
  refine hx (h.dressingCoeff_eq_zero hq (isOrder_height h0 hr hA) hc ?_)
  refine (Nat.lt_div_iff_mul_lt hr).2 ?_
  rw [Nat.add_sub_cancel]
  rw [mul_comm]
  exact not_le.1 h1

/-! ### The support -/

section Cover

variable [DecidableEq ι]

variable (o S) in
/-- The configuration `x` is **covered by at most `n` terms**: its excited sites lie in the union of
the supports of a connected set of at most `n` terms. -/
def IsCovered (n : ℕ) (x : Config X) : Prop :=
  ∃ Q : Finset ι, Q.card ≤ n ∧ IsConnectedFamily S Q ∧ excited o x ⊆ Q.biUnion S

variable (o S) in
/-- The version near the term `i`: the term `i` is not counted. -/
def IsCoveredNear (i : ι) (n : ℕ) (x : Config X) : Prop :=
  ∃ Q : Finset ι, Q.card ≤ n ∧ IsConnectedFamily S (insert i Q) ∧
    excited o x ⊆ (insert i Q).biUnion S

open Classical in
variable (o S) in
/-- The number of terms that cover `x`, or `B` if this is smaller. -/
def coverOrder (B : ℕ) (x : Config X) : ℕ :=
  Nat.find (p := fun n ↦ IsCovered o S n x ∨ n = B) ⟨B, Or.inr rfl⟩

open Classical in
variable (o S) in
/-- The version of `LGT.ProductVacuum.coverOrder` near the term `i`. -/
def coverOrderNear (B : ℕ) (i : ι) (x : Config X) : ℕ :=
  Nat.find (p := fun n ↦ IsCoveredNear o S i n x ∨ n = B) ⟨B, Or.inr rfl⟩

omit [Fintype ι] in
/-- **The number of terms that cover a configuration bounds the order.** -/
theorem isOrder_coverOrder (hA : ∀ i, IsLocal σ (S i) (A i)) (B : ℕ) :
    IsOrder o S A (coverOrder o S B) (coverOrderNear o S B) 0 1 where
  vacuum i := by
    classical
    refine Nat.le_zero.1 (Nat.find_min' _ (Or.inl ⟨∅, by simp, ?_, ?_⟩))
    · rw [insert_empty_eq]
      exact isConnectedFamily_singleton S i
    · rw [(excited_eq_empty_iff o).2 rfl]
      exact Finset.empty_subset _
  join_le i w y _ hw := by
    classical
    have hB : ∀ x, coverOrderNear o S B i x ≤ B := fun x ↦ Nat.find_min' _ (Or.inr rfl)
    obtain h1 | h1 := Nat.find_spec (p := fun n ↦ IsCovered o S n w ∨ n = B) ⟨B, Or.inr rfl⟩
    swap
    · exact (hB _).trans (h1.symm.le.trans (Nat.le_add_right _ _))
    obtain h2 | h2 := Nat.find_spec (p := fun n ↦ IsCoveredNear o S i n y ∨ n = B) ⟨B, Or.inr rfl⟩
    swap
    · exact (hB _).trans (h2.symm.le.trans (Nat.le_add_left _ _))
    obtain ⟨Q, hQ, hQ1, hQ2⟩ := h1
    obtain ⟨R, hR, hR1, hR2⟩ := h2
    obtain ⟨e, he, hwe⟩ := hw
    have hQR : insert i (Q ∪ R) = Q ∪ insert i R := by rw [Finset.union_insert]
    refine Nat.find_min' _ (Or.inl ⟨Q ∪ R, (Finset.card_union_le _ _).trans (add_le_add hQ hR),
      ?_, ?_⟩)
    · rw [hQR]
      refine hQ1.union hR1 (Finset.not_disjoint_iff.2 ⟨e, hQ2 ((mem_excited o).2 hwe),
        Finset.mem_biUnion.2 ⟨i, Finset.mem_insert_self _ _, he⟩⟩)
    · rw [hQR, Finset.union_biUnion]
      intro e' he'
      rw [mem_excited, join] at he'
      split_ifs at he' with h3
      · exact Finset.mem_union_right _ (hR2 ((mem_excited o).2 he'))
      · exact Finset.mem_union_left _ (hQ2 ((mem_excited o).2 h3))
  term_le i x y hxy := by
    classical
    rw [add_zero]
    refine Nat.find_mono fun n hn ↦ hn.imp (fun ⟨Q, h1, h2, h3⟩ ↦ ⟨Q, h1, h2, fun e he ↦ ?_⟩) id
    by_cases heS : e ∈ S i
    · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_insert_self _ _, heS⟩
    · exact h3 ((mem_excited o).2 fun h4 ↦
        (mem_excited o).1 he (((hA i).excited_iff x y hxy e heS).2 h4))
  le i x := by
    classical
    obtain ⟨Q, h1, h2, h3⟩ | h1 := Nat.find_spec
      (p := fun n ↦ IsCoveredNear o S i n x ∨ n = B) ⟨B, Or.inr rfl⟩
    · exact Nat.find_min' _ (Or.inl ⟨insert i Q, (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right h1 1), h2, h3⟩)
    · exact (Nat.find_min' _ (Or.inr rfl)).trans (h1.symm.le.trans (Nat.le_succ _))
  add_le := le_rfl

/-- **The support of the coefficients**: if `T⁽ⁿ⁾(x) ≠ 0`, the excited sites of `x` lie in the union
of the supports of a connected set of at most `n` terms. -/
theorem IsWeakPerturbationIn.exists_cover_of_dressingCoeff_ne_zero
    (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {c : ι → ℂ} (hc : ‖c‖ ≤ 1) {n : ℕ}
    {x : Config X} (hx : dressingCoeff σ ε A c n x ≠ 0) : IsCovered o S n x := by
  classical
  have h1 : coverOrder o S (n + 1) x ≤ n := by
    by_contra h2
    exact hx (h.dressingCoeff_eq_zero hq (isOrder_coverOrder h.isLocal (n + 1)) hc (not_le.1 h2))
  obtain ⟨Q, h2, h3⟩ | h2 := Nat.find_spec (p := fun j ↦ IsCovered o S j x ∨ j = n + 1)
    ⟨n + 1, Or.inr rfl⟩
  · exact ⟨Q, h2.trans h1, h3⟩
  · have h3 : coverOrder o S (n + 1) x = n + 1 := h2
    omega

end Cover

end ProductVacuum

end LGT

end
