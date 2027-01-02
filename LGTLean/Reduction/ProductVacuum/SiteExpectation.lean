/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.GroundVector
import LGTLean.Reduction.ProductVacuum.SiteHamiltonian
import LGTLean.Reduction.ProductVacuum.Subsystem
import Mathlib.Analysis.Complex.Schwarz
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Ground state expectations depend smoothly on the couplings, uniformly in the volume

Let `H(g) = Σ_e h_e + Σ_i g_i Φ_i`, where every one-site matrix `h_e ≥ 0` has the simple lowest
eigenvalue zero and a gap `Δ`, and the local terms have `‖Φ_i‖ ≤ 1`, supports of at most `k` sites,
and at most `d` of them act at a site. Let `v > 0` with `2 e 2^{k/2} v d (k + 1) ≤ Δ`, so that
`H(g)` has one ground state for `|g_i| < v`
(`LGTLean/Reduction/ProductVacuum/SiteHamiltonian.lean`). Let `O` be an operator on `n` sites.

* `LGT.ProductVacuum.IsSiteBasis.norm_ground_sub_le`: **if `|g_i| ≤ v/2` for all `i`, and `χ`, `χ'`
  are normalized lowest states of `H(g)` and `H(g')`, then**
  `|⟨χ', O χ'⟩ - ⟨χ, O χ⟩| ≤ 8 · 2^{n/2} e^{n/k} ‖O‖ · max_i |g'_i - g_i| / v`.
* `LGT.ProductVacuum.norm_ground_sub_ground_le`: **two systems that agree near `O` have
  nearly the same expectation of `O`.** If the systems contain the same part, all terms up to the
  distance `n'` from `O` belong to it, and `|g_i| ≤ ρ v` with `ρ < 1`, the expectations differ by at
  most `8 · 2^{n/2} e^{n/k} ‖O‖ ρ^{n'}`.

The constants do not depend on the number of sites or terms, or on the dimensions of the sites.

*Proof.* The expectation is an analytic function of the couplings for `|g_i| < v`, bounded by
`2 · 2^{n/2} e^{n/k} ‖O‖`, uniformly in the volume
(`LGTLean/Reduction/ProductVacuum/Expectation.lean`). The first statement is the Schwarz lemma on
the line through `g` and `g'`. The second one is
`LGT.ProductVacuum.IsWeakPerturbationIn.norm_vacuumExpectation_sub_subsystem_le`, used twice.
-/

open ManyBody Metric
open scoped ENNReal Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {ι : Type*} [Fintype ι] {S : ι → Finset E}

/-! ### The dependence on the couplings -/

/-- **The expectation values depend on the couplings with a Lipschitz constant that does not depend
on the volume.** -/
theorem IsWeakPerturbationIn.norm_vacuumExpectation_sub_le {o : Config X} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ}
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c c' : ι → ℂ}
    (hc : ‖c‖ ≤ 1 / 2) (hc' : ‖c'‖ < 1) {O : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hO : O ∈ supportedOperators X s) {w : ℝ} (hw : blockOpNorm p o (ofMatrix O) ≤ w) :
    ‖vacuumExpectation o ε Φ c' O - vacuumExpectation o ε Φ c O‖ ≤
      8 * (w * Real.exp (s.card / k)) * ‖c' - c‖ := by
  set M := w * Real.exp (s.card / k) with hM
  have hM0 : 0 ≤ M := mul_nonneg ((blockOpNorm_nonneg p o _).trans hw) (Real.exp_pos _).le
  have hb : ∀ c : ι → ℂ, ‖c‖ < 1 → ‖vacuumExpectation o ε Φ c O‖ ≤ 2 * M := fun c hc ↦
    h.norm_vacuumExpectation_le hc hO hw
  have hc1 : ‖c‖ < 1 := by linarith
  have hdiff : ∀ c₁ : ι → ℂ, ‖c₁‖ < 1 →
      ‖vacuumExpectation o ε Φ c₁ O - vacuumExpectation o ε Φ c O‖ ≤ 4 * M := fun c₁ h1 ↦ by
    linarith [norm_sub_le (vacuumExpectation o ε Φ c₁ O) (vacuumExpectation o ε Φ c O), hb _ h1,
      hb _ hc1]
  rcases le_or_gt (1 / 2) ‖c' - c‖ with ht | ht
  · refine (hdiff _ hc').trans ?_
    nlinarith
  rcases (norm_nonneg (c' - c)).eq_or_lt with h0 | h0
  · rw [← h0, sub_eq_zero.1 (norm_eq_zero.1 h0.symm), sub_self, norm_zero, mul_zero]
  set R := 1 / (2 * ‖c' - c‖) with hR
  have hR1 : 1 < R := by rw [hR, lt_div_iff₀ (by linarith)]; linarith
  have hγ : ∀ z ∈ ball (0 : ℂ) R, ‖c + z • (c' - c)‖ < 1 := fun z hz ↦ by
    have h1 : ‖z‖ * ‖c' - c‖ < 1 / 2 := by
      have h2 := mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hz) h0
      rwa [hR, show 1 / (2 * ‖c' - c‖) * ‖c' - c‖ = 1 / 2 by field_simp] at h2
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]
    linarith
  have hdO : DifferentiableOn ℂ (fun z : ℂ ↦ vacuumExpectation o ε Φ (c + z • (c' - c)) O)
      (ball 0 R) :=
    h.differentiableOn_expectation isOpen_ball (by fun_prop) hγ O
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 4 * M) (z := 1) hdO
    (fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm, zero_smul, add_zero]
      exact hdiff _ (hγ z hz)) (by simpa using hR1)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, dist_eq_norm, sub_zero, norm_one,
    mul_one] at h1
  refine h1.trans_eq ?_
  rw [hR]
  field_simp
  ring

/-- The block norm of a local operator. -/
theorem blockOpNorm_two_ofMatrix_le (o : Config X) {O : Matrix (Config X) (Config X) ℂ}
    {s : Finset E} (hO : O ∈ supportedOperators X s) :
    blockOpNorm 2 o (ofMatrix O) ≤ √2 ^ s.card * ‖O‖ := by
  refine blockOpNorm_le 2 _ (by positivity) fun f ↦ ?_
  have h1 := blockNorm_two_mulVec_le o (isLocal_of_mem_supportedOperators hO).excited_iff le_rfl
    le_rfl (WithLp.ofLp f)
  have h2 : WithLp.ofLp (ofMatrix O f) = O *ᵥ WithLp.ofLp f :=
    funext fun x ↦ ofMatrix_apply _ f x
  rwa [h2]

/-! ### Lowest states -/

/-- **A normalized lowest state** of a matrix. -/
structure IsLowestVector {n : Type*} [Fintype n] (H : Matrix n n ℂ) (χ : n → ℂ) : Prop where
  /-- The state is normalized. -/
  norm_eq : ‖WithLp.toLp 2 χ‖ = 1
  /-- The mean energy of every state is at least that of `χ`. -/
  eigen : ∃ x : ℝ, H *ᵥ χ = (x : ℂ) • χ ∧
    ∀ φ : n → ℂ, x * ‖WithLp.toLp 2 φ‖ ^ 2 ≤ (star φ ⬝ᵥ (H *ᵥ φ)).re

theorem star_dotProduct_self_eq {n : Type*} [Fintype n] (χ : n → ℂ) :
    star χ ⬝ᵥ χ = ((‖WithLp.toLp 2 χ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 χ)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
  rw [Complex.ofReal_pow]
  exact h1

/-- The mean of a matrix in a normalized state is at most its norm. -/
theorem norm_star_dotProduct_mulVec_le {n : Type*} [Fintype n] [DecidableEq n] (O : Matrix n n ℂ)
    {χ : n → ℂ} (hχ : ‖WithLp.toLp 2 χ‖ = 1) : ‖star χ ⬝ᵥ (O *ᵥ χ)‖ ≤ ‖O‖ := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 χ) (WithLp.toLp 2 (O *ᵥ χ))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hχ, one_mul] at h1
  refine h1.trans ((O.l2_opNorm_mulVec (WithLp.toLp 2 χ)).trans_eq ?_)
  rw [hχ, mul_one]

/-- **The mean in a lowest state is the value of the expansion.** -/
theorem IsWeakPerturbationIn.dotProduct_mulVec_eq {o : Config X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ}
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ} (hc : ‖c‖ < 1)
    (hH : (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian).IsHermitian)
    {χ : Config X → ℂ} (hχ : IsLowestVector
      (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian) χ)
    (O : Matrix (Config X) (Config X) ℂ) :
    star χ ⬝ᵥ (O *ᵥ χ) = vacuumExpectation o ε Φ c O := by
  obtain ⟨E₀, χ₀, h1, h2, h3, h4⟩ := h.exists_unit_groundVector hc hH
  obtain ⟨h5, x, h6, h7⟩ := hχ
  have hg := h.toIsWeakCoupling.gapConstant_pos
  set z := star χ₀ ⬝ᵥ χ with hz
  have hself : ∀ φ : Config X → ℂ, ‖WithLp.toLp 2 φ‖ = 1 → star φ ⬝ᵥ φ = 1 := fun φ hφ ↦ by
    rw [star_dotProduct_self_eq, hφ]
    norm_num
  have h8 := h7 χ₀
  rw [h2, h1, dotProduct_smul, hself _ h1] at h8
  have h9 := h4 χ
  rw [h6, h5, dotProduct_smul, hself _ h5] at h9
  simp only [smul_eq_mul, mul_one, one_pow, Complex.ofReal_re] at h8 h9
  have h10 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have hz' : star χ ⬝ᵥ χ₀ = star z := by rw [hz, ← Matrix.star_dotProduct]
  have h11 : star (χ - z • χ₀) ⬝ᵥ (χ - z • χ₀) = 1 - ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have h12 : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, hself _ h1, hself _ h5, hz', ← hz]
    simp only [smul_eq_mul, mul_one]
    rw [← h12]
    ring
  rw [star_dotProduct_self_eq] at h11
  have h12 : ‖WithLp.toLp 2 (χ - z • χ₀)‖ ^ 2 = 1 - ‖z‖ ^ 2 := by exact_mod_cast h11
  have h13 : ‖WithLp.toLp 2 (χ - z • χ₀)‖ ^ 2 = 0 :=
    le_antisymm (by rw [h12]; linarith) (sq_nonneg _)
  have h14 : χ = z • χ₀ := by
    have h15 := norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h13)
    exact sub_eq_zero.1 (congrArg WithLp.ofLp h15)
  have h16 : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      show ‖z‖ ^ 2 = 1 by linarith, Complex.ofReal_one]
  rw [h14, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, h3, smul_smul,
    smul_eq_mul, h16, one_mul]

/-- A lowest state in another basis. -/
theorem IsLowestVector.conj {n : Type*} [Fintype n] [DecidableEq n] {H W : Matrix n n ℂ}
    (hW : W ∈ Matrix.unitaryGroup n ℂ) {χ : n → ℂ} (h : IsLowestVector H χ) :
    IsLowestVector (Wᴴ * H * W) (Wᴴ *ᵥ χ) := by
  have hWW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have h0 : ∀ φ : n → ℂ, star (W *ᵥ φ) ⬝ᵥ (W *ᵥ φ) = star φ ⬝ᵥ φ := fun φ ↦ by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hWW,
      Matrix.one_mulVec]
  have h1 : ∀ φ : n → ℂ, ‖WithLp.toLp 2 (W *ᵥ φ)‖ ^ 2 = ‖WithLp.toLp 2 φ‖ ^ 2 := fun φ ↦ by
    have h2 := h0 φ
    rw [star_dotProduct_self_eq, star_dotProduct_self_eq] at h2
    exact_mod_cast h2
  have hback : ∀ φ : n → ℂ, W *ᵥ (Wᴴ *ᵥ φ) = φ := fun φ ↦ by
    rw [Matrix.mulVec_mulVec, hWW', Matrix.one_mulVec]
  obtain ⟨h2, x, h3, h4⟩ := h
  refine ⟨?_, x, ?_, fun φ ↦ ?_⟩
  · have h5 := h1 (Wᴴ *ᵥ χ)
    rw [hback, h2, one_pow] at h5
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5.symm
  · rw [← Matrix.mulVec_mulVec, hback, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul]
  · have h5 := h4 (W *ᵥ φ)
    rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec] at h5
    exact h5

omit [Fintype ι] in
theorem siteConj_coupled {U : ∀ e, Matrix (X e) (X e) ℂ}
    (hU : ∀ e, U e ∈ Matrix.unitaryGroup (X e) ℂ) (Φ : Interaction X S) (c : ι → ℂ) :
    siteConj hU (coupled Φ c) = coupled (siteConj hU Φ) c := by
  refine Interaction.ext (funext fun i ↦ ?_)
  change _ * (c i • Φ.term i) * _ = c i • (_ * Φ.term i * _)
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-! ### One-site Hamiltonians and terms of norm one -/

/-- The Hamiltonian `Σ_e h_e + Σ_i g_i Φ_i`. -/
def couplingMatrix (h : ∀ e, Matrix (X e) (X e) ℂ) (Φ : Interaction X S) (g : ι → ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  ∑ e, Matrix.piKronecker (Pi.mulSingle e (h e)) + (coupled Φ g).hamiltonian

/-- **Bounded local terms** whose couplings may have any values up to `v`. -/
structure IsWeakUpTo (Φ : Interaction X S) (Δ v : ℝ) (k d : ℕ) : Prop where
  /-- The gap is positive. -/
  gap_pos : 0 < Δ
  /-- The bound of the couplings is positive. -/
  pos : 0 < v
  /-- The number `k` is positive. -/
  one_le : 1 ≤ k
  /-- The terms act on at most `k` sites. -/
  card_support_le : ∀ i, (S i).card ≤ k
  /-- At most `d` terms act at a site. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun i ↦ e ∈ S i).card ≤ d
  /-- The terms have norm at most one. -/
  norm_le : ∀ i, ‖Φ.term i‖ ≤ 1
  /-- The smallness condition. -/
  weak : 2 * Real.exp 1 * (√2 ^ k * v) * d * (k + 1) ≤ Δ

/-- The bound for an operator `O` on `n` sites, `2^{n/2} e^{n/k} ‖O‖`. -/
def localBound (k n : ℕ) (x : ℝ) : ℝ := √2 ^ n * x * Real.exp (n / k)

theorem le_localBound (k n : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ≤ localBound k n x := by
  have h1 : 1 ≤ √2 ^ n := one_le_pow₀ (Real.one_le_sqrt.2 one_le_two)
  have h2 : 1 ≤ Real.exp ((n : ℝ) / k) := Real.one_le_exp (by positivity)
  calc x = 1 * x * 1 := by ring
    _ ≤ _ := by rw [localBound]; gcongr

theorem localBound_mono (k : ℕ) {m n : ℕ} (hmn : m ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    localBound k m x ≤ localBound k n y := by
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h2 : 0 ≤ y := hx.trans hxy
  have h3 := pow_le_pow_right₀ h1 hmn
  rw [localBound, localBound]
  gcongr

namespace IsSiteBasis

variable {h U : ∀ e, Matrix (X e) (X e) ℂ} {Δ v : ℝ} {o : Config X} {ε : ∀ e, X e → ℝ}
  {Φ : Interaction X S} {k d : ℕ} (hb : IsSiteBasis h U Δ o ε)

include hb

/-- The terms with the couplings `v` are a weak perturbation. -/
theorem isWeak (hΦ : IsWeakUpTo Φ Δ v k d) :
    IsWeakPerturbationIn (.trivial o) 2 ε S (siteConj hb.unitary (coupled Φ fun _ ↦ (v : ℂ))).term
      Δ (√2 ^ k * v) k d :=
  (hb.isWeakPerturbationL2 hΦ.gap_pos _ hΦ.one_le hΦ.card_support_le hΦ.card_terms_le hΦ.pos.le
    (fun i ↦ by
      rw [coupled_term, norm_smul, Complex.norm_real, Real.norm_of_nonneg hΦ.pos.le]
      exact mul_le_of_le_one_right hΦ.pos.le (hΦ.norm_le i)) hΦ.weak).isWeakPerturbationIn

/-- **The mean of an operator in a lowest state**, as a value of the expansion. -/
theorem ground_eq (hΦ : IsWeakUpTo Φ Δ v k d) {g : ι → ℂ} (hg : ‖g‖ < v)
    (hH : (couplingMatrix h Φ g).IsHermitian) {χ : Config X → ℂ}
    (hχ : IsLowestVector (couplingMatrix h Φ g) χ) (O : Matrix (Config X) (Config X) ℂ) :
    star χ ⬝ᵥ (O *ᵥ χ) = vacuumExpectation o ε (siteConj hb.unitary (coupled Φ fun _ ↦ (v : ℂ)))
      ((v : ℂ)⁻¹ • g) ((Matrix.piKronecker U)ᴴ * O * Matrix.piKronecker U) := by
  have hv : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΦ.pos.ne'
  have hWm : Matrix.piKronecker U ∈ Matrix.unitaryGroup (Config X) ℂ :=
    Matrix.piKronecker_mem_unitaryGroup hb.unitary
  have hWW' : Matrix.piKronecker U * (Matrix.piKronecker U)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hWm
  have h1 : coupled Φ g = coupled (coupled Φ fun _ ↦ (v : ℂ)) ((v : ℂ)⁻¹ • g) :=
    Interaction.ext (funext fun i ↦ by
      simp only [coupled_term, Pi.smul_apply, smul_eq_mul, smul_smul]
      rw [mul_right_comm, inv_mul_cancel₀ hv, one_mul])
  have h2 : (Matrix.piKronecker U)ᴴ * couplingMatrix h Φ g * Matrix.piKronecker U =
      Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) +
        (coupled (siteConj hb.unitary (coupled Φ fun _ ↦ (v : ℂ)))
          ((v : ℂ)⁻¹ • g)).hamiltonian := by
    rw [couplingMatrix, hb.conj_hamiltonian, h1, siteConj_coupled]
  have h3 := hχ.conj hWm
  have h4 := Matrix.isHermitian_conjTranspose_mul_mul (Matrix.piKronecker U) hH
  rw [h2] at h3 h4
  rw [← (hb.isWeak hΦ).dotProduct_mulVec_eq ?_ h4 h3]
  · rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 2
    rw [Matrix.mul_assoc _ _ (Matrix.piKronecker U)ᴴ, Matrix.mul_assoc _ _ (Matrix.piKronecker U)ᴴ,
      hWW', Matrix.mul_one, ← Matrix.mul_assoc, hWW', Matrix.one_mul]
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΦ.pos.le,
      inv_mul_lt_iff₀ hΦ.pos, mul_one]
    exact hg

/-- The block norm of an operator in the product of the eigenbases. -/
theorem blockOpNorm_conj_le {O : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hO : O ∈ supportedOperators X s) :
    blockOpNorm 2 o (ofMatrix ((Matrix.piKronecker U)ᴴ * O * Matrix.piKronecker U)) ≤
      √2 ^ s.card * ‖O‖ := by
  rw [← norm_conjTranspose_piKronecker_mul_mul hb.unitary O]
  exact blockOpNorm_two_ofMatrix_le o (conjTranspose_piKronecker_mul_mul_mem hb.unitary hO)

/-- **The expectations in the ground state are Lipschitz continuous in the couplings**, with a
constant that does not depend on the volume. Nothing is assumed of `g'` but that the Hamiltonian is
Hermitian. -/
theorem norm_ground_sub_le (hΦ : IsWeakUpTo Φ Δ v k d) {g g' : ι → ℂ} (hg : ‖g‖ ≤ v / 2)
    (hH : (couplingMatrix h Φ g).IsHermitian) (hH' : (couplingMatrix h Φ g').IsHermitian)
    {χ χ' : Config X → ℂ} (hχ : IsLowestVector (couplingMatrix h Φ g) χ)
    (hχ' : IsLowestVector (couplingMatrix h Φ g') χ') {O : Matrix (Config X) (Config X) ℂ}
    {s : Finset E} (hO : O ∈ supportedOperators X s) :
    ‖star χ' ⬝ᵥ (O *ᵥ χ') - star χ ⬝ᵥ (O *ᵥ χ)‖ ≤
      8 * localBound k s.card ‖O‖ * (‖g' - g‖ / v) := by
  have hv := hΦ.pos
  have hB := le_localBound k s.card (norm_nonneg O)
  have hB0 := (norm_nonneg O).trans hB
  rcases le_or_gt (v / 2) ‖g' - g‖ with ht | ht
  · have h1 : 1 / 2 ≤ ‖g' - g‖ / v := by rw [le_div_iff₀ hv]; linarith
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_star_dotProduct_mulVec_le O hχ.norm_eq
    have h3 := norm_star_dotProduct_mulVec_le O hχ'.norm_eq
    nlinarith
  · have hg' : ‖g'‖ < v := by
      have := norm_add_le (g' - g) g
      rw [sub_add_cancel] at this
      linarith
    have hn : ∀ x : ι → ℂ, ‖(v : ℂ)⁻¹ • x‖ = ‖x‖ / v := fun x ↦ by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv.le, inv_mul_eq_div]
    rw [hb.ground_eq hΦ (by linarith) hH hχ, hb.ground_eq hΦ hg' hH' hχ']
    refine ((hb.isWeak hΦ).norm_vacuumExpectation_sub_le ?_ ?_
      (conjTranspose_piKronecker_mul_mul_mem hb.unitary hO) (hb.blockOpNorm_conj_le hO)).trans_eq ?_
    · rw [hn, div_le_iff₀ hv]
      linarith
    · rw [hn, div_lt_one hv]
      exact hg'
    · rw [← smul_sub, hn, localBound]

end IsSiteBasis

/-! ### Two systems with a common part -/

section Part

variable {F : Type*} [Fintype F] [DecidableEq F] {ι' : Type*} [Fintype ι'] {S' : ι' → Finset F}

omit [∀ e, Fintype (X e)] [DecidableEq F] in
/-- A placed operator, restricted to the part with the vacuum elsewhere, is the operator. -/
theorem placeAlong_submatrix_extend (o : Config X) (σ : F ↪ E)
    (K : Matrix (Config fun f ↦ X (σ f)) (Config fun f ↦ X (σ f)) ℂ) :
    (placeAlong σ K).submatrix (extend o σ) (extend o σ) = K := by
  ext y z
  rw [Matrix.submatrix_apply, placeAlong_apply, ite_eq_left fun e he ↦ by
    rw [extend_of_notMem o σ _ he, extend_of_notMem o σ _ he]]
  simp only [extend_apply]

/-- A product unitary acts on a placed operator through its factors at the part. -/
theorem conj_placeAlong {U : ∀ e, Matrix (X e) (X e) ℂ}
    (hU : ∀ e, U e ∈ Matrix.unitaryGroup (X e) ℂ) (σ : F ↪ E)
    (K : Matrix (Config fun f ↦ X (σ f)) (Config fun f ↦ X (σ f)) ℂ) :
    (Matrix.piKronecker U)ᴴ * placeAlong σ K * Matrix.piKronecker U =
      placeAlong σ ((Matrix.piKronecker fun f ↦ U (σ f))ᴴ * K *
        Matrix.piKronecker fun f ↦ U (σ f)) := by
  classical
  have hK : K ∈ supportedOperators (fun f ↦ X (σ f)) Finset.univ := by
    rw [supportedOperators_univ]
    trivial
  induction hK using supportedOperators_induction with
  | prod m _ =>
    set m' : ∀ e, Matrix (X e) (X e) ℂ := fun e ↦
      if h : ∃ f, σ f = e then h.choose_spec ▸ m h.choose else 1 with hm'
    have h1 : ∀ f, m' (σ f) = m f := fun f ↦ by
      have key : ∀ (f' : F) (h : σ f' = σ f), (h ▸ m f' : Matrix (X (σ f)) (X (σ f)) ℂ) = m f := by
        intro f' h
        obtain rfl := σ.injective h
        rfl
      have h : ∃ f', σ f' = σ f := ⟨f, rfl⟩
      rw [hm']
      beta_reduce
      rw [dite_eq_left h]
      exact key _ h.choose_spec
    have h2 : ∀ e, (∀ f, σ f ≠ e) → m' e = 1 := fun e he ↦ by
      rw [hm']
      exact dite_eq_right (by simpa using he)
    rw [placeAlong_piKronecker σ m m' h1 h2, Matrix.conjTranspose_piKronecker,
      Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, Matrix.piKronecker_mul,
      Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    refine (placeAlong_piKronecker σ _ _ (fun f ↦ by rw [h1]) fun e he ↦ ?_).symm
    rw [h2 e he, Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff'.mp (hU e)
  | add A B _ _ hA hB =>
    rw [placeAlong_add, Matrix.mul_add, Matrix.add_mul, hA, hB, Matrix.mul_add, Matrix.add_mul,
      placeAlong_add]
  | smul c A _ hA =>
    rw [placeAlong_smul, Matrix.mul_smul, Matrix.smul_mul, hA, Matrix.mul_smul, Matrix.smul_mul,
      placeAlong_smul]

/-- **A part of a system**: the sites `σ f`, and the terms `τ j`, which act on them as the terms of
the part. -/
structure IsPart (σ : F ↪ E) (τ : ι' ↪ ι) (Φ : Interaction X S)
    (Φ' : Interaction (fun f ↦ X (σ f)) S') : Prop where
  /-- The supports are those of the terms of the part. -/
  support : ∀ j, S (τ j) = (S' j).map σ
  /-- The terms are those of the part. -/
  term : ∀ j, Φ.term (τ j) = placeAlong σ (Φ'.term j)

variable {σ : F ↪ E} {τ : ι' ↪ ι} {Φ : Interaction X S} {Φ' : Interaction (fun f ↦ X (σ f)) S'}
  {Δ v : ℝ} {k d : ℕ}

/-- The part of a system with bounded local terms has bounded local terms. -/
theorem IsWeakUpTo.part [∀ e, Nonempty (X e)] (h : IsWeakUpTo Φ Δ v k d) (hp : IsPart σ τ Φ Φ') :
    IsWeakUpTo Φ' Δ v k d where
  gap_pos := h.gap_pos
  pos := h.pos
  one_le := h.one_le
  card_support_le j := by
    rw [← Finset.card_map σ, ← hp.support]
    exact h.card_support_le _
  card_terms_le f := by
    rw [← Finset.card_map τ]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans (h.card_terms_le (σ f))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hp.support]
    exact Finset.mem_map_of_mem σ (Finset.mem_filter.1 hj).2
  norm_le j := by
    rw [← norm_placeAlong σ, ← hp.term]
    exact h.norm_le _
  weak := h.weak

variable {h U : ∀ e, Matrix (X e) (X e) ℂ} {o : Config X} {ε : ∀ e, X e → ℝ}

omit [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
/-- The eigenbases of the part. -/
theorem IsSiteBasis.part (hb : IsSiteBasis h U Δ o ε) (σ : F ↪ E) :
    IsSiteBasis (fun f ↦ h (σ f)) (fun f ↦ U (σ f)) Δ (restrictVacuum o σ) fun f ↦ ε (σ f) :=
  ⟨fun _ ↦ hb.unitary _, fun _ ↦ hb.diag _, fun _ ↦ hb.vacuum _, fun _ ↦ hb.le _⟩

/-- **The expectation in the ground state of a system and the expansion in a part of it.** -/
theorem IsSiteBasis.norm_ground_sub_part_le [∀ e, Nonempty (X e)] (hb : IsSiteBasis h U Δ o ε)
    (hΦ : IsWeakUpTo Φ Δ v k d) (hp : IsPart σ τ Φ Φ') {lev : E → ℕ} {n : ℕ}
    (hlev : IsLevel S lev) (hn : ∀ i, (∀ e ∈ S i, lev e < n) → ∃ j, τ j = i) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < 1) {g : ι → ℂ} (hg : ‖g‖ ≤ ρ * v)
    (hH : (couplingMatrix h Φ g).IsHermitian) {χ : Config X → ℂ}
    (hχ : IsLowestVector (couplingMatrix h Φ g) χ)
    {K : Matrix (Config fun f ↦ X (σ f)) (Config fun f ↦ X (σ f)) ℂ} {s : Finset F}
    (hK : K ∈ supportedOperators (fun f ↦ X (σ f)) s) (hs : ∀ f ∈ s, lev (σ f) = 0) :
    ‖star χ ⬝ᵥ (placeAlong σ K *ᵥ χ) - vacuumExpectation (restrictVacuum o σ) (fun f ↦ ε (σ f))
        (siteConj (hb.part σ).unitary (coupled Φ' fun _ ↦ (v : ℂ))) (fun j ↦ (v : ℂ)⁻¹ * g (τ j))
        ((Matrix.piKronecker fun f ↦ U (σ f))ᴴ * K * Matrix.piKronecker fun f ↦ U (σ f))‖ ≤
      4 * localBound k s.card ‖K‖ * ρ ^ n := by
  have hv := hΦ.pos
  have hKσ : placeAlong σ K ∈ supportedOperators X (s.map σ) :=
    placeAlong_mem_supportedOperators_map σ hK
  have hgv : ‖g‖ < v := hg.trans_lt (by nlinarith)
  have h1 := (hb.isWeak hΦ).norm_vacuumExpectation_sub_subsystem_le (σ := σ) (τ := τ)
    (c := (v : ℂ)⁻¹ • g) ((hb.part σ).isWeak (hΦ.part hp)) hlev hρ0 hρ ?_ (fun j ↦ ?_) (fun j ↦ ?_)
    (fun _ ↦ rfl) hn (conjTranspose_piKronecker_mul_mul_mem hb.unitary hKσ)
    (Finset.map_subset_map.2 (Finset.subset_univ s))
    (fun e he ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 he
      exact hs f hf) (hb.blockOpNorm_conj_le hKσ)
  · rw [hb.ground_eq hΦ hgv hH hχ]
    rw [conj_placeAlong hb.unitary, placeAlong_submatrix_extend, norm_placeAlong,
      Finset.card_map] at h1
    rw [conj_placeAlong hb.unitary]
    exact h1
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv.le, inv_mul_le_iff₀ hv,
      mul_comm]
    exact hg
  · rw [hp.support]
    exact Finset.map_subset_map.2 (Finset.subset_univ _)
  · change _ * ((v : ℂ) • Φ'.term j) * _ = (_ * ((v : ℂ) • Φ.term (τ j)) * _).submatrix _ _
    rw [hp.term, ← placeAlong_smul, conj_placeAlong hb.unitary, placeAlong_submatrix_extend]

end Part

omit [Fintype E] [DecidableEq E] in
/-- **Eigenbases exist** for one-site Hamiltonians `h_e ≥ Δ (1 - |Ω_e⟩⟨Ω_e|)`, `h_e Ω_e = 0`. -/
theorem exists_isSiteBasis {h : ∀ e, Matrix (X e) (X e) ℂ} {Ω : ∀ e, X e → ℂ}
    (hΩ : ∀ e, star (Ω e) ⬝ᵥ Ω e = 1) (h0 : ∀ e, h e *ᵥ Ω e = 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (hpos : ∀ e, (h e - (Δ : ℂ) • (1 - Matrix.vecMulVec (Ω e) (star (Ω e)))).PosSemidef) :
    ∃ U o ε, IsSiteBasis h U Δ o ε := by
  choose U hU o ε hdiag hεo hε _ using fun e ↦ exists_unitary_diagonal (hΩ e) (h0 e) hΔ (hpos e)
  exact ⟨U, o, ε, hU, hdiag, hεo, hε⟩

/-- The same basis at every site. -/
theorem IsSiteBasis.const {Y : Type*} [Fintype Y] [DecidableEq Y] {h U : Matrix Y Y ℂ} {Δ : ℝ}
    {o : Y} {ε : Y → ℝ} (hb : IsSiteBasis (E := Unit) (X := fun _ ↦ Y) (fun _ ↦ h) (fun _ ↦ U) Δ
      (fun _ ↦ o) fun _ ↦ ε) (E : Type*) :
    IsSiteBasis (E := E) (X := fun _ ↦ Y) (fun _ ↦ h) (fun _ ↦ U) Δ (fun _ ↦ o) fun _ ↦ ε :=
  ⟨fun _ ↦ hb.unitary (), fun _ ↦ hb.diag (), fun _ ↦ hb.vacuum (), fun _ ↦ hb.le ()⟩

/-- **Two systems that agree near an operator**, with the same one-site Hamiltonian `h` at every
site: they contain the same part, with the same couplings, and all terms on the levels less than `n`
belong to it. The expectations of an operator of the part, on sites of level zero, differ by a bound
that decreases exponentially in `n`. -/
theorem norm_ground_sub_ground_le {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {h : Matrix Y Y ℂ} {Ω : Y → ℂ} (hΩ : star Ω ⬝ᵥ Ω = 1) (h0 : h *ᵥ Ω = 0) {Δ v : ℝ}
    (hpos : (h - (Δ : ℂ) • (1 - Matrix.vecMulVec Ω (star Ω))).PosSemidef) {k d : ℕ}
    {F ι' : Type*} [Fintype F] [DecidableEq F] [Finite ι'] {S' : ι' → Finset F}
    {Φ' : Interaction (fun _ : F ↦ Y) S'} {g' : ι' → ℂ}
    {E₁ ι₁ : Type*} [Fintype E₁] [DecidableEq E₁] [Fintype ι₁] {S₁ : ι₁ → Finset E₁}
    {Φ₁ : Interaction (fun _ : E₁ ↦ Y) S₁} (hΦ₁ : IsWeakUpTo Φ₁ Δ v k d) {σ₁ : F ↪ E₁}
    {τ₁ : ι' ↪ ι₁} (hp₁ : IsPart σ₁ τ₁ Φ₁ Φ') {lev₁ : E₁ → ℕ} (hlev₁ : IsLevel S₁ lev₁)
    {E₂ ι₂ : Type*} [Fintype E₂] [DecidableEq E₂] [Fintype ι₂] {S₂ : ι₂ → Finset E₂}
    {Φ₂ : Interaction (fun _ : E₂ ↦ Y) S₂} (hΦ₂ : IsWeakUpTo Φ₂ Δ v k d) {σ₂ : F ↪ E₂}
    {τ₂ : ι' ↪ ι₂} (hp₂ : IsPart σ₂ τ₂ Φ₂ Φ') {lev₂ : E₂ → ℕ} (hlev₂ : IsLevel S₂ lev₂) {n : ℕ}
    (hn₁ : ∀ i, (∀ e ∈ S₁ i, lev₁ e < n) → ∃ j, τ₁ j = i)
    (hn₂ : ∀ i, (∀ e ∈ S₂ i, lev₂ e < n) → ∃ j, τ₂ j = i) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {g₁ : ι₁ → ℂ} (hg₁ : ‖g₁‖ ≤ ρ * v) (hgg₁ : ∀ j, g₁ (τ₁ j) = g' j)
    {g₂ : ι₂ → ℂ} (hg₂ : ‖g₂‖ ≤ ρ * v) (hgg₂ : ∀ j, g₂ (τ₂ j) = g' j)
    (hH₁ : (couplingMatrix (fun _ ↦ h) Φ₁ g₁).IsHermitian)
    (hH₂ : (couplingMatrix (fun _ ↦ h) Φ₂ g₂).IsHermitian) {χ₁ : (E₁ → Y) → ℂ} {χ₂ : (E₂ → Y) → ℂ}
    (hχ₁ : IsLowestVector (couplingMatrix (fun _ ↦ h) Φ₁ g₁) χ₁)
    (hχ₂ : IsLowestVector (couplingMatrix (fun _ ↦ h) Φ₂ g₂) χ₂)
    {K : Matrix (F → Y) (F → Y) ℂ} {s : Finset F}
    (hK : K ∈ supportedOperators (fun _ : F ↦ Y) s) (hs₁ : ∀ f ∈ s, lev₁ (σ₁ f) = 0)
    (hs₂ : ∀ f ∈ s, lev₂ (σ₂ f) = 0) :
    ‖star χ₁ ⬝ᵥ (placeAlong (X := fun _ ↦ Y) σ₁ K *ᵥ χ₁) -
        star χ₂ ⬝ᵥ (placeAlong (X := fun _ ↦ Y) σ₂ K *ᵥ χ₂)‖ ≤
      8 * localBound k s.card ‖K‖ * ρ ^ n := by
  have := Fintype.ofFinite ι'
  obtain ⟨U, hU, o, ε, hdiag, hεo, hε, -⟩ := exists_unitary_diagonal hΩ h0 hΦ₁.gap_pos hpos
  have hb : IsSiteBasis (E := Unit) (X := fun _ ↦ Y) (fun _ ↦ h) (fun _ ↦ U) Δ (fun _ ↦ o)
      fun _ ↦ ε := ⟨fun _ ↦ hU, fun _ ↦ hdiag, fun _ ↦ hεo, fun _ ↦ hε⟩
  have h1 := (hb.const E₁).norm_ground_sub_part_le hΦ₁ hp₁ hlev₁ hn₁ hρ0 hρ hg₁ hH₁ hχ₁ hK hs₁
  have h2 := (hb.const E₂).norm_ground_sub_part_le hΦ₂ hp₂ hlev₂ hn₂ hρ0 hρ hg₂ hH₂ hχ₂ hK hs₂
  simp only [hgg₁] at h1
  simp only [hgg₂] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1
    ((norm_sub_rev _ _).trans_le h2)).trans_eq ?_)
  ring

end ProductVacuum

end LGT

end
