/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CutoffSpectrumU1
import LGTLean.Examples.ZNLimitGauss

/-!
# The rate of convergence of the `ℤ_N` gauge theory to compact QED

`LGTLean/Examples/ZNLimitGauss.lean` proves that every eigenvalue of the untruncated `ℤ_N` gauge
theory on a finite lattice, on the gauge-invariant states with static charges, converges to that of
the Kogut–Susskind Hamiltonian of compact QED. This file proves that the error is `O(1/N²)`
(`LGT.ZNLimit.isBigO_minMaxValue_hamiltonianZN_gauss_sub`), in the scaling
`λ = g² / δ²`, `δ = 2π / N`, of the electric term. For a fixed flux window this rate is
`LGT.ZNLimit.abs_eigenvalues_compressAlong_sub_le`; its constant grows with the window.

*From above.* `1 - cos x ≤ x² / 2`, so on a window `|l_e| ≤ M` the `ℤ_N` Hamiltonian is at most the
Hamiltonian of compact QED, whose eigenvalues with the cutoff `M` have an error `O(1/M²)`
(`LGT.StrongCoupling.minMaxValue_window_le`); the window may grow like `N`.

*From below.* On the span of the first `k + 1` eigenvectors of the `ℤ_N` Hamiltonian the electric
term `D` satisfies `‖D x‖ ≤ (|λ_k| + 2 |P| / g²) ‖x‖`, uniformly in `N`. Since
`D ≥ (2 g² / π²) ∑_e l_e²`, this bounds the sum of `l_e⁴ |x_l|²`, hence the error of the electric
term on the window by `O(1/N²)`, and the norm of the part of `x` outside the window by `O(1/M²)`.

Source of the Hamiltonians: arXiv:1503.02312v2, lines 856–866 and `eq:abKS`. The source states no
rate.
-/

open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace Compression

open Submodule

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {T : F →ₗ[ℂ] F} {n : ℕ}

/-- **On the span of the eigenvectors of the lowest eigenvalues** a symmetric operator with
`T ≥ -b` has norm at most `|λ| + b`, with `λ` the largest of these eigenvalues. -/
theorem norm_apply_le_of_mem_span_Ici (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ x, -(b * ‖x‖ ^ 2) ≤ RCLike.re ⟪x, T x⟫_ℂ) (i : Fin n) {x : F}
    (hx : x ∈ span ℂ (hT.eigenvectorBasis hn '' Set.Ici i)) :
    ‖T x‖ ≤ (|hT.eigenvalues hn i| + b) * ‖x‖ := by
  set B := hT.eigenvectorBasis hn
  set μ := hT.eigenvalues hn
  have hzero : ∀ j, j < i → ⟪B j, x⟫_ℂ = 0 := fun j hj ↦ by
    induction hx using span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      exact B.orthonormal.inner_eq_zero (ne_of_lt (lt_of_lt_of_le hj hm))
    | zero => simp
    | add y z _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul a y _ h1 => rw [inner_smul_right, h1, mul_zero]
  have hin : ∀ j, ⟪B j, T x⟫_ℂ = (μ j : ℂ) * ⟪B j, x⟫_ℂ := fun j ↦ by
    rw [← hT, hT.apply_eigenvectorBasis hn j, inner_smul_left]
    simp [μ, B]
  have hlow : ∀ j, -b ≤ μ j := fun j ↦ by
    have h := hb (B j)
    rw [hT.apply_eigenvectorBasis hn j, inner_smul_right, inner_self_eq_norm_sq_to_K,
      B.orthonormal.norm_eq_one j] at h
    simpa [μ] using h
  have hsq : ‖T x‖ ^ 2 ≤ ((|μ i| + b) * ‖x‖) ^ 2 := by
    rw [mul_pow, ← B.sum_sq_norm_inner_right (T x), ← B.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hin, norm_mul, mul_pow]
    rcases lt_or_ge j i with hj | hj
    · rw [hzero j hj]; simp
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
      have h1 : μ j ≤ μ i := hT.eigenvalues_antitone hn hj
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · linarith [hlow j, abs_nonneg (μ i)]
      · linarith [le_abs_self (μ i)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **A trial space of eigenvectors**: for a finite set `t` with more than `k` basis states, the
`k`-th min–max value `λ` of `T` on `t` is realized by a `(k + 1)`-dimensional space on which
`‖T x‖ ≤ (|λ| + b) ‖x‖`. -/
theorem exists_trial_subspace {X : Type*} [DecidableEq X] {T : Module.End ℂ (X →₀ ℂ)}
    {t : Finset X} (hT : (compress t T).IsSymmetric) {k : ℕ} (hk : k < t.card) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ x, -(b * ‖x‖ ^ 2) ≤ RCLike.re ⟪x, compress t T x⟫_ℂ) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ t), Module.finrank ℂ W = k + 1 ∧ ∀ x ∈ W,
      RCLike.re ⟪x, compress t T x⟫_ℂ ≤ minMaxValue T t k * ‖x‖ ^ 2 ∧
        ‖compress t T x‖ ≤ (|minMaxValue T t k| + b) * ‖x‖ := by
  have hn : Module.finrank ℂ (EuclideanSpace ℂ t) = t.card := by
    rw [finrank_euclideanSpace, Fintype.card_coe]
  have hv := minMaxValue_eq_eigenvalues (T := T) hT hn hk
  rw [hv]
  refine ⟨span ℂ (hT.eigenvectorBasis hn '' Set.Ici ⟨t.card - 1 - k, by omega⟩), ?_,
    fun x hx ↦ ⟨Feshbach.re_inner_apply_le_of_mem_span_Ici hT hn _ hx,
      norm_apply_le_of_mem_span_Ici hT hn hb0 hb _ hx⟩⟩
  rw [Feshbach.finrank_span_eigenvectorBasis_Ici]
  simp only
  omega

end Compression

namespace ZNLimit

open AbelianFlux Compression Real Filter Topology Asymptotics

variable {E : Type*} [Fintype E] [DecidableEq E] {V : Type*} [Fintype V] [DecidableEq V]
  (Λ : Lattice V E) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)

/-! ### The Hamiltonian on a set of fluxes -/

omit [DecidableEq E] in
/-- The electric energy of a flux in the `ℤ_N` theory with the constant `λ |E|` added. -/
def electricZN (N : ℕ) (g : ℝ) (l : E → ZMod N) : ℝ :=
  coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val))

/-- The magnetic term of the `ℤ_N` theory with the plaquette coupling `1 / g²`. -/
def magneticZN (N : ℕ) (g : ℝ) : Module.End ℂ ((E → ZMod N) →₀ ℂ) :=
  ∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
    (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))

/-- The `ℤ_N` Hamiltonian with `λ = g² / δ²`, plaquette coupling `1 / g²` and the constant `λ |E|`
added. -/
abbrev shiftedHamiltonianZN (N : ℕ) (g : ℝ) : Module.End ℂ ((E → ZMod N) →₀ ℂ) :=
  hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ + ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1

variable {N : ℕ} {g : ℝ}

theorem shiftedHamiltonianZN_eq :
    shiftedHamiltonianZN Λ plaq N g =
      diagEnd (fun l ↦ (electricZN N g l : ℂ)) + magneticZN Λ plaq N g := by
  rw [shiftedHamiltonianZN, hamiltonianZN_eq, add_right_comm, electricZN_add_smul_one]
  rfl

theorem compress_shiftedHamiltonianZN (t : Finset (E → ZMod N)) :
    compress t (shiftedHamiltonianZN Λ plaq N g) =
      compress t (diagEnd fun l ↦ (electricZN N g l : ℂ)) + compress t (magneticZN Λ plaq N g) := by
  rw [shiftedHamiltonianZN_eq, compress_eq_compressAlong, compress_eq_compressAlong,
    compress_eq_compressAlong, map_add]

theorem isSymmetric_compress_shiftedHamiltonianZN (t : Finset (E → ZMod N)) :
    (compress t (shiftedHamiltonianZN Λ plaq N g)).IsSymmetric :=
  isSymmetric_compressAlong id
    (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
      (coupling N g * Fintype.card E))

omit [Fintype V] [DecidableEq V] in
/-- The magnetic term has norm at most `|P| / g²` on every set of fluxes. -/
theorem norm_compress_magneticZN_le (t : Finset (E → ZMod N)) (x : EuclideanSpace ℂ t) :
    ‖compress t (magneticZN Λ plaq N g) x‖ ≤ Fintype.card P * (g ^ 2)⁻¹ * ‖x‖ := by
  rw [magneticZN, compress_eq_compressAlong, map_sum, LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ p, ‖compressAlong id t (((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
      (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))) x‖ ≤
      (g ^ 2)⁻¹ * ‖x‖ := fun p ↦ by
    set w := reduce E N (plaq p).2.flow
    have hr : ‖compress t (raise w) x‖ ≤ 1 * ‖x‖ :=
      norm_compress_le_of_single (σ := (· + w)) (w := fun _ ↦ 1) (fun c _ ↦ raise_single _ _ _)
        (fun _ _ _ _ _ _ h ↦ add_right_cancel h) zero_le_one fun _ _ ↦ by simp
    have hl : ‖compress t (lower w) x‖ ≤ 1 * ‖x‖ :=
      norm_compress_le_of_single (σ := (· - w)) (w := fun _ ↦ 1) (fun c _ ↦ lower_single _ _ _)
        (fun _ _ _ _ _ _ h ↦ sub_left_injective h) zero_le_one fun _ _ ↦ by simp
    rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc (g ^ 2)⁻¹ / 2 * ‖compressAlong id t (raise w) x + compressAlong id t (lower w) x‖
        ≤ (g ^ 2)⁻¹ / 2 * (1 * ‖x‖ + 1 * ‖x‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            (by positivity)
          · simpa only [compress_eq_compressAlong] using hr
          · simpa only [compress_eq_compressAlong] using hl
      _ = (g ^ 2)⁻¹ * ‖x‖ := by ring
  refine (Finset.sum_le_sum fun p _ ↦ h p).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

omit [DecidableEq E] in
theorem electricZN_nonneg (l : E → ZMod N) : 0 ≤ electricZN N g l := electric_nonneg N g l

theorem neg_le_re_inner_compress (t : Finset (E → ZMod N)) (x : EuclideanSpace ℂ t) :
    -(Fintype.card P * (g ^ 2)⁻¹ * ‖x‖ ^ 2) ≤
      RCLike.re ⟪x, compress t (shiftedHamiltonianZN Λ plaq N g) x⟫_ℂ := by
  rw [compress_shiftedHamiltonianZN, LinearMap.add_apply, inner_add_right, map_add,
    re_inner_compress_diagEnd_ofReal]
  have hL : 0 ≤ ∑ c : t, electricZN N g (c : E → ZMod N) * ‖x c‖ ^ 2 :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (electricZN_nonneg _) (sq_nonneg _)
  have h1 := (abs_le.1 (RCLike.abs_re_le_norm (⟪x, compress t (magneticZN Λ plaq N g) x⟫_ℂ))).1
  have h2 := norm_inner_le_norm (𝕜 := ℂ) x (compress t (magneticZN Λ plaq N g) x)
  have h3 := mul_le_mul_of_nonneg_left (norm_compress_magneticZN_le (g := g) Λ plaq t x)
    (norm_nonneg x)
  nlinarith

/-! ### The upper bound -/

/-- **On a flux window the `ℤ_N` Hamiltonian is at most that of compact QED**: every Rayleigh bound
of compact QED with the cutoff `|l_e| ≤ M` is one of the `ℤ_N` theory, for `2 M + K < N`. -/
theorem mem_minMaxBounds_of_window {M K : ℕ} (hN : 2 * M + K < N)
    (hw : ∀ p e, |(plaq p).2.flow e| ≤ K) {S : Set (E → ℤ)} {S' : Set (E → ZMod N)}
    (hSS : ∀ l ∈ S, reduce E N l ∈ S') {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds (hamiltonianKS Λ plaq g) (S ∩ window E M) k) :
    e ∈ minMaxBounds (shiftedHamiltonianZN Λ plaq N g) S' k := by
  obtain ⟨s, W, hsS, hW, hb⟩ := he
  have hs : ∀ l ∈ s, ∀ e, |l e| ≤ M := fun l hl ↦ mem_window.1 (Finset.mem_coe.1 (hsS hl).2)
  have hinj := injOn_reduce (s := s) (by omega : 2 * M < N) hs
  have hst : ∀ c ∈ s, reduce E N c ∈ s.image (reduce E N) :=
    fun c hc ↦ Finset.mem_image_of_mem _ hc
  refine ⟨s.image (reduce E N), W.map (embedAlong (reduce E N) s (s.image (reduce E N))),
    fun c hc ↦ ?_, ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    exact hSS l (hsS hl).1
  · rw [← hW]
    exact (Submodule.equivMapOfInjective _ (embedAlong_injective hst hinj) W).finrank_eq.symm
  rintro _ ⟨x, hx, rfl⟩
  rw [inner_embedAlong_compress hst, norm_embedAlong hst hinj, shiftedHamiltonianZN,
    compressAlong_hamiltonianZN Λ plaq hN hw g (coupling N g) hs, LinearMap.sub_apply,
    inner_sub_right, map_sub, re_inner_compress_diagEnd_ofReal]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have herr : 0 ≤ ∑ c : s, electricError N g (coupling N g) (c : E → ℤ) * ‖x c‖ ^ 2 := by
    refine Finset.sum_nonneg fun c _ ↦ mul_nonneg (Finset.sum_nonneg fun e _ ↦ ?_) (sq_nonneg _)
    have h1 := one_sub_sq_div_two_le_cos (x := 2 * π / N * (c : E → ℤ) e)
    have h2 : 0 ≤ coupling N g := by unfold coupling; positivity
    have h3 : coupling N g * ((2 * π / N * (c : E → ℤ) e) ^ 2 / 2) =
        g ^ 2 / 2 * (((c : E → ℤ) e : ℤ) : ℝ) ^ 2 := by
      unfold coupling; field_simp
    rw [← h3, ← mul_sub]
    exact mul_nonneg h2 (by linarith)
  linarith [hb x hx]

/-! ### The lower bound -/

omit [DecidableEq E] in
/-- The electric energy of a flux of the window bounds the squares of the fluxes. -/
theorem sum_sq_le_electricZN {M : ℕ} (hN : 2 * M < N) {l : E → ℤ} (hl : ∀ e, |l e| ≤ M) :
    2 * g ^ 2 / π ^ 2 * ∑ e, ((l e : ℤ) : ℝ) ^ 2 ≤ electricZN N g (reduce E N l) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have : NeZero N := ⟨by omega⟩
  rw [electricZN, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h1 : |2 * π / N * ((l e : ℤ) : ℝ)| ≤ π := by
    have h2 : |((l e : ℤ) : ℝ)| ≤ M := by exact_mod_cast hl e
    have h3 : 2 * (M : ℝ) ≤ N := by exact_mod_cast hN.le
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / N)]
    calc 2 * π / N * |((l e : ℤ) : ℝ)| ≤ 2 * π / N * M := by gcongr
      _ = π * (2 * M) / N := by ring
      _ ≤ π := by rw [div_le_iff₀ hN0]; exact mul_le_mul_of_nonneg_left h3 pi_pos.le
  have h4 := two_div_pi_sq_mul_sq_le_one_sub_cos h1
  have hc : 0 ≤ coupling N g := by unfold coupling; positivity
  rw [reduce_apply, cos_val_intCast]
  calc 2 * g ^ 2 / π ^ 2 * ((l e : ℤ) : ℝ) ^ 2 =
        coupling N g * (2 / π ^ 2 * (2 * π / N * ((l e : ℤ) : ℝ)) ^ 2) := by
          unfold coupling; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hc

omit [DecidableEq E] in
/-- **The electric error is bounded by the square of the electric energy** on the window. -/
theorem electricError_le_sq {M : ℕ} (hN : 2 * M < N) (hg : g ≠ 0) {l : E → ℤ}
    (hl : ∀ e, |l e| ≤ M) :
    electricError N g (coupling N g) l ≤
      g ^ 2 * (2 * π / N) ^ 2 / 24 * (electricZN N g (reduce E N l) / (2 * g ^ 2 / π ^ 2)) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 < 2 * g ^ 2 / π ^ 2 := by positivity
  have h1 : electricError N g (coupling N g) l ≤
      ∑ e, g ^ 2 * (2 * π / N) ^ 2 * ((l e : ℤ) : ℝ) ^ 4 / 24 :=
    Finset.sum_le_sum fun e _ ↦ (le_abs_self _).trans
      (abs_electric_link_le g (by positivity : 2 * π / N ≠ 0) (l e))
  have h2 : ∑ e, ((l e : ℤ) : ℝ) ^ 4 ≤ (∑ e, ((l e : ℤ) : ℝ) ^ 2) ^ 2 := by
    rw [sq (∑ e, _), Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    calc ((l e : ℤ) : ℝ) ^ 4 = ((l e : ℤ) : ℝ) ^ 2 * ((l e : ℤ) : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun e ↦ ((l e : ℤ) : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e))
          (sq_nonneg _)
  have h3 : ∑ e, ((l e : ℤ) : ℝ) ^ 2 ≤ electricZN N g (reduce E N l) / (2 * g ^ 2 / π ^ 2) := by
    rw [le_div_iff₀ ha, mul_comm]
    exact sum_sq_le_electricZN hN hl
  have h4 := h2.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h3 2)
  refine h1.trans ?_
  calc ∑ e, g ^ 2 * (2 * π / N) ^ 2 * ((l e : ℤ) : ℝ) ^ 4 / 24 =
        g ^ 2 * (2 * π / N) ^ 2 / 24 * ∑ e, ((l e : ℤ) : ℝ) ^ 4 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The numerical part of the lower bound: `X = ‖x‖`, `Y = ‖y‖`, with the diagonal parts `dx`, `dy`,
the magnetic parts `bx`, `by'` and the electric error `r`. -/
private theorem energy_le {X Y dx dy bx by' r lam b τ η : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hb : 0 ≤ b)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hη : 0 ≤ η) (hYX : Y ≤ X) (hXY : X - Y ≤ τ * X)
    (hd : dy ≤ dx) (hB : by' ≤ bx + 2 * b * τ * X ^ 2) (hx : dx + bx ≤ lam * X ^ 2)
    (hr : r ≤ η * X ^ 2) :
    dy + by' + r ≤ (lam + 8 * (|lam| + b) * τ + 4 * η) * Y ^ 2 := by
  have h2 : X ≤ 2 * Y := by nlinarith
  have h3 : X ^ 2 ≤ 4 * Y ^ 2 := by nlinarith
  have h4 : X ^ 2 - Y ^ 2 ≤ 2 * τ * X ^ 2 := by nlinarith
  have h5 : lam * X ^ 2 ≤ lam * Y ^ 2 + |lam| * (2 * τ * X ^ 2) := by
    have h6 : lam * (X ^ 2 - Y ^ 2) ≤ |lam| * (X ^ 2 - Y ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by nlinarith)
    have h7 := mul_le_mul_of_nonneg_left h4 (abs_nonneg lam)
    linarith
  have h8 : (2 * (|lam| + b) * τ + η) * X ^ 2 ≤ (2 * (|lam| + b) * τ + η) * (4 * Y ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-- **A Rayleigh bound of compact QED from an eigenvalue of the `ℤ_N` theory.** Let `t` be a set of
fluxes modulo `N` and let every flux of the window `|l_e| ≤ M` whose reduction lies in `t` lie in
`S`. Let `λ` be the `k`-th eigenvalue of the `ℤ_N` theory on `t`, `b = |P| / g²`, `a = 2 g² / π²`,
`C = |λ| + 2 b` and `τ = C / (a (M + 1)²) ≤ 1/2`. Then
`λ + 8 (|λ| + b) τ + 4 (g² (2π/N)² / 24) (C / a)²` is a Rayleigh bound of compact QED on `S`. -/
theorem mem_minMaxBounds_hamiltonianKS_of_eigenvalue {M K : ℕ} (hN : 2 * M + K < N)
    (hw : ∀ p e, |(plaq p).2.flow e| ≤ K) (hg : g ≠ 0) {S : Set (E → ℤ)}
    {t : Finset (E → ZMod N)} (hS : ∀ l ∈ window E M, reduce E N l ∈ t → l ∈ S) {k : ℕ}
    (hk : k < t.card) {lam b C τ : ℝ}
    (hlam : lam = minMaxValue (shiftedHamiltonianZN Λ plaq N g) t k)
    (hb : b = Fintype.card P * (g ^ 2)⁻¹) (hC : C = |lam| + 2 * b)
    (hτ : τ = C / (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2)) (hτ2 : τ ≤ 1 / 2) :
    lam + 8 * (|lam| + b) * τ +
        4 * (g ^ 2 * (2 * π / N) ^ 2 / 24 * (C / (2 * g ^ 2 / π ^ 2)) ^ 2) ∈
      minMaxBounds (hamiltonianKS Λ plaq g) S k := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hM : 2 * M < N := by omega
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have ha : 0 < 2 * g ^ 2 / π ^ 2 := by positivity
  set a := 2 * g ^ 2 / π ^ 2 with hadef
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  obtain ⟨W, hW, hWx⟩ := exists_trial_subspace
    (isSymmetric_compress_shiftedHamiltonianZN Λ plaq (N := N) (g := g) t) hk hb0 fun x ↦ by
      rw [hb]; exact neg_le_re_inner_compress Λ plaq t x
  rw [← hlam] at hWx
  set s := (window E M).filter fun l ↦ reduce E N l ∈ t with hs_def
  have hsw : ∀ l ∈ s, l ∈ window E M := fun l hl ↦ (Finset.mem_filter.mp hl).1
  have hs : ∀ l ∈ s, ∀ e, |l e| ≤ M := fun l hl ↦ mem_window.mp (hsw l hl)
  have hinj := injOn_reduce (s := s) hM hs
  have hst : ∀ c ∈ s, reduce E N c ∈ t := fun l hl ↦ (Finset.mem_filter.mp hl).2
  set Φ := restrictAlong (reduce E N) s t with hΦ
  set J := embedAlong (reduce E N) s t with hJ
  have hJΦ : ∀ x c, J (Φ x) c = if (c : E → ZMod N) ∈ s.image (reduce E N) then x c else 0 :=
    embedAlong_restrictAlong_apply hst hinj
  -- the electric energy outside the window
  have hout : ∀ c : t, (c : E → ZMod N) ∉ s.image (reduce E N) →
      a * ((M : ℝ) + 1) ^ 2 ≤ electricZN N g (c : E → ZMod N) := fun c hc ↦ by
    refine le_electric_of_notMem_zmodWindow g fun h ↦ hc ?_
    rw [← image_reduce_window (E := E) hM] at h
    obtain ⟨l, hl, hlc⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨hl, hlc ▸ c.property⟩, hlc⟩
  -- the norm of the electric term on the trial space
  have hD : ∀ x ∈ W, ∑ c : t, electricZN N g (c : E → ZMod N) ^ 2 * ‖x c‖ ^ 2 ≤
      (C * ‖x‖) ^ 2 := fun x hx ↦ by
    have h1 : compress t (diagEnd fun l ↦ (electricZN N g l : ℂ)) x =
        compress t (shiftedHamiltonianZN Λ plaq N g) x - compress t (magneticZN Λ plaq N g) x := by
      rw [compress_shiftedHamiltonianZN, LinearMap.add_apply, add_sub_cancel_right]
    have h2 : ‖compress t (diagEnd fun l ↦ (electricZN N g l : ℂ)) x‖ ≤ C * ‖x‖ := by
      have h3 := norm_compress_magneticZN_le (g := g) Λ plaq t x
      rw [← hb] at h3
      rw [h1, hC]
      linarith [norm_sub_le (compress t (shiftedHamiltonianZN Λ plaq N g) x)
        (compress t (magneticZN Λ plaq N g) x), (hWx x hx).2]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [EuclideanSpace.norm_sq_eq] at h4
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ ↦ ?_)) h4
    rw [compress_diagEnd_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- the part outside the window
  have htail : ∀ x ∈ W, ‖x - J (Φ x)‖ ≤ τ * ‖x‖ := fun x hx ↦ by
    have hT : 0 < a * ((M : ℝ) + 1) ^ 2 := by positivity
    have h1 : (a * ((M : ℝ) + 1) ^ 2 * ‖x - J (Φ x)‖) ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun c _ ↦ ?_) (hD x hx)
      rw [PiLp.sub_apply, hJΦ]
      split_ifs with hc
      · rw [sub_self, norm_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        positivity
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le (hout c hc) 2) (sq_nonneg _)
    have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    rw [hτ, div_mul_eq_mul_div, le_div_iff₀ hT, mul_comm]
    exact h2
  have hle : ∀ x, ‖J (Φ x)‖ ≤ ‖x‖ := fun x ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [hJΦ]
    split_ifs
    · exact le_rfl
    · simp
  have hnorm : ∀ x, ‖Φ x‖ = ‖J (Φ x)‖ := fun x ↦ (norm_embedAlong hst hinj _).symm
  refine ⟨s, W.map Φ, fun l hl ↦ ?_, ?_, ?_⟩
  · have hl' := Finset.mem_coe.1 hl
    exact hS l (hsw l hl') (hst l hl')
  · have hinjW : Function.Injective (Φ.domRestrict W) := by
      refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
      have h0 : Φ (x : EuclideanSpace ℂ t) = 0 := hx
      have h1 := htail x x.property
      rw [h0, map_zero, sub_zero] at h1
      have h2 : ‖(x : EuclideanSpace ℂ t)‖ = 0 := by
        nlinarith [norm_nonneg (x : EuclideanSpace ℂ t)]
      exact Subtype.ext (norm_eq_zero.1 h2)
    rw [← hW, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinjW
  rintro _ ⟨x, hx, rfl⟩
  have hform := inner_embedAlong_compress hst (shiftedHamiltonianZN Λ plaq N g) (Φ x)
  rw [shiftedHamiltonianZN, compressAlong_hamiltonianZN Λ plaq hN hw g (coupling N g) hs,
    LinearMap.sub_apply, inner_sub_right] at hform
  have hre := congrArg RCLike.re hform
  rw [map_sub, re_inner_compress_diagEnd_ofReal, ← shiftedHamiltonianZN,
    compress_shiftedHamiltonianZN, LinearMap.add_apply, inner_add_right, map_add,
    re_inner_compress_diagEnd_ofReal] at hre
  have hxe := (hWx x hx).1
  rw [compress_shiftedHamiltonianZN, LinearMap.add_apply, inner_add_right, map_add,
    re_inner_compress_diagEnd_ofReal] at hxe
  rw [hnorm]
  have key := energy_le (lam := lam) (norm_nonneg x) (norm_nonneg (J (Φ x))) hb0 hτ0 hτ2
    (η := g ^ 2 * (2 * π / N) ^ 2 / 24 * (C / a) ^ 2) (by positivity) (hle x)
    ((norm_sub_norm_le _ _).trans (htail x hx))
    (dx := ∑ c : t, electricZN N g (c : E → ZMod N) * ‖x c‖ ^ 2)
    (dy := ∑ c : t, electricZN N g (c : E → ZMod N) * ‖J (Φ x) c‖ ^ 2)
    (bx := RCLike.re ⟪x, compress t (magneticZN Λ plaq N g) x⟫_ℂ)
    (by' := RCLike.re ⟪J (Φ x), compress t (magneticZN Λ plaq N g) (J (Φ x))⟫_ℂ)
    (r := ∑ c : s, electricError N g (coupling N g) (c : E → ℤ) * ‖Φ x c‖ ^ 2) ?_ ?_ hxe ?_
  · refine le_trans (le_of_eq ?_) key
    linarith
  · refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (electricZN_nonneg _)
    rw [hJΦ]
    split_ifs
    · exact le_rfl
    · simp
  · -- the magnetic term
    set B := compress t (magneticZN Λ plaq N g)
    set y := J (Φ x)
    have hBn : ∀ z, ‖B z‖ ≤ b * ‖z‖ := fun z ↦ by
      rw [hb]; exact norm_compress_magneticZN_le Λ plaq t z
    have hcross : ⟪y, B y⟫_ℂ - ⟪x, B x⟫_ℂ = -(⟪x - y, B x⟫_ℂ + ⟪y, B (x - y)⟫_ℂ) := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have hc1 : ‖⟪x - y, B x⟫_ℂ‖ ≤ b * τ * ‖x‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖x - y‖ * ‖B x‖ ≤ (τ * ‖x‖) * (b * ‖x‖) :=
            mul_le_mul (htail x hx) (hBn x) (norm_nonneg _) (by positivity)
        _ = b * τ * ‖x‖ ^ 2 := by ring
    have hc2 : ‖⟪y, B (x - y)⟫_ℂ‖ ≤ b * τ * ‖x‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖y‖ * ‖B (x - y)‖ ≤ ‖x‖ * (b * (τ * ‖x‖)) :=
            mul_le_mul (hle x) ((hBn _).trans (mul_le_mul_of_nonneg_left (htail x hx) hb0))
              (norm_nonneg _) (norm_nonneg _)
        _ = b * τ * ‖x‖ ^ 2 := by ring
    have h := (RCLike.re_le_norm (⟪y, B y⟫_ℂ - ⟪x, B x⟫_ℂ))
    rw [hcross, norm_neg, ← hcross, map_sub] at h
    linarith [norm_add_le (⟪x - y, B x⟫_ℂ) (⟪y, B (x - y)⟫_ℂ)]
  · -- the electric error
    set q := g ^ 2 * (2 * π / N) ^ 2 / 24 with hq
    let F : (E → ZMod N) → ℝ := fun c ↦
      if h : c ∈ t then electricZN N g c ^ 2 * ‖x ⟨c, h⟩‖ ^ 2 else 0
    have hF0 : ∀ c, 0 ≤ F c := fun c ↦ by simp only [F]; split_ifs <;> positivity
    have h1 : ∀ c : s, electricError N g (coupling N g) (c : E → ℤ) * ‖Φ x c‖ ^ 2 ≤
        q / a ^ 2 * F (reduce E N (c : E → ℤ)) := fun c ↦ by
      have h2 := electricError_le_sq hM hg (hs c c.property)
      have h3 : F (reduce E N (c : E → ℤ)) = electricZN N g (reduce E N (c : E → ℤ)) ^ 2 *
          ‖x ⟨reduce E N (c : E → ℤ), hst c c.property⟩‖ ^ 2 := dite_eq_left (hst c c.property)
      rw [h3, hΦ, restrictAlong_apply hst]
      refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (le_of_eq ?_)
      rw [div_pow]
      ring
    have h4 : ∑ c : s, F (reduce E N (c : E → ℤ)) ≤ (C * ‖x‖) ^ 2 := by
      rw [Finset.sum_coe_sort s fun c ↦ F (reduce E N c), ← Finset.sum_image hinj]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hst)
        fun c _ _ ↦ hF0 c).trans ?_
      rw [← Finset.sum_coe_sort t F]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ ↦ ?_)) (hD x hx)
      exact dite_eq_left c.property
    refine (Finset.sum_le_sum fun c _ ↦ h1 c).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    rw [div_pow]
    ring

/-! ### The rate -/

/-- **The rate on compatible sets of fluxes**: let the reduction modulo `N` map `S` into `S' N`, and
let the fluxes of the window `|l_e| ≤ N / m` whose reduction lies in `S' N` lie in `S`, for large
`N`. If compact QED has more than `k` states on `S`, then the `k`-th eigenvalue of the `ℤ_N` theory
on `S' N` differs from that of compact QED on `S` by at most a constant over `N²`. -/
theorem exists_abs_sub_le_of_compatible (hg : g ≠ 0) {k K m : ℕ} (hm : 0 < m)
    (hw : ∀ p e, |(plaq p).2.flow e| ≤ K) {S : Set (E → ℤ)} {S' : ∀ N : ℕ, Set (E → ZMod N)}
    (hSS : ∀ N, ∀ l ∈ S, reduce E N l ∈ S' N) (hmK : ∀ᶠ N : ℕ in atTop, 2 * (N / m) + K < N)
    (hS : ∀ᶠ N : ℕ in atTop, ∀ l ∈ window E (N / m), reduce E N l ∈ S' N → l ∈ S)
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty) :
    ∃ A : ℝ, ∀ᶠ N : ℕ in atTop,
      |minMaxValue (shiftedHamiltonianZN Λ plaq N g) (S' N) k -
        minMaxValue (hamiltonianKS Λ plaq g) S k| ≤ A / (N : ℝ) ^ 2 := by
  classical
  set μ := minMaxValue (hamiltonianKS Λ plaq g) S k with hμ
  set b : ℝ := Fintype.card P * (g ^ 2)⁻¹ with hb
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hbv : (Fintype.card P : ℝ) / g ^ 2 = b := by rw [hb, div_eq_mul_inv]
  set a : ℝ := 2 * g ^ 2 / π ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hg2 : 0 < g ^ 2 := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set R : ℝ := |μ| + b + 1 with hR
  have hR0 : 0 < R := by positivity
  set Q : ℝ := R + 2 * b with hQ
  have hQ0 : 0 < Q := by positivity
  set A₁ : ℝ := 4 * b ^ 2 * m ^ 2 / g ^ 2 with hA₁
  set A₂ : ℝ := 8 * (R + b) * (Q * m ^ 2 / a) +
    4 * (g ^ 2 * (2 * π) ^ 2 / 24 * (Q / a) ^ 2) with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hsq : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun N : ℕ ↦ N / m) atTop atTop :=
    Nat.tendsto_div_const_atTop hm.ne'
  -- a trial space of compact QED lies in the window
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨s₀, hs₀S, hs₀⟩ := exists_card_of_mem_minMaxBounds he₀
  set M₀ := s₀.sup StrongCoupling.maxFlux
  have hs₀M : ∀ l ∈ s₀, l ∈ window E M₀ := fun l hl ↦
    StrongCoupling.maxFlux_le_iff.1 (Finset.le_sup hl)
  refine ⟨A₁ + A₂, ?_⟩
  filter_upwards [hmK, hS, eventually_gt_atTop 0, hdiv.eventually_ge_atTop M₀,
    hsq.eventually_ge_atTop (4 * m ^ 2 * (b + |μ|) / g ^ 2), hsq.eventually_ge_atTop A₁,
    hsq.eventually_ge_atTop (2 * (Q * m ^ 2 / a))] with N h1 h2 h3 h4 h5 h6 h7
  have : NeZero N := ⟨h3.ne'⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast h3
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  set M := N / m with hM
  set lam := minMaxValue (shiftedHamiltonianZN Λ plaq N g) (S' N) k with hlam
  -- the window grows like `N`
  have hMN : (N : ℝ) ^ 2 / m ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by
    have h : (N : ℝ) ≤ m * ((M : ℝ) + 1) := by
      have := (Nat.lt_mul_div_succ N hm).le
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity), ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ hN0.le h 2
  have hneW : (minMaxBounds (hamiltonianKS Λ plaq g) (S ∩ window E M) k).Nonempty := by
    refine minMaxBounds_nonempty _ (s := s₀) (fun l hl ↦ ⟨hs₀S hl, ?_⟩) hs₀
    exact Finset.mem_coe.2 (mem_window.2 fun e ↦ (mem_window.1 (hs₀M l hl) e).trans
      (by exact_mod_cast h4))
  have hsub := fun e he ↦ mem_minMaxBounds_of_window Λ plaq (g := g) h1 hw (hSS N) (k := k)
    (e := e) he
  have hbdd : BddBelow (minMaxBounds (shiftedHamiltonianZN Λ plaq N g) (S' N) k) :=
    ⟨_, fun _ he ↦ neg_le_of_mem_minMaxBounds Λ plaq g he⟩
  -- from above
  have hup : lam ≤ μ + A₁ / (N : ℝ) ^ 2 := by
    have h8 : lam ≤ minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) k :=
      csInf_le_csInf hbdd hneW hsub
    have h9 : g ^ 2 / 4 * ((N : ℝ) ^ 2 / m ^ 2) ≤ g ^ 2 / 2 * ((M : ℝ) + 1) ^ 2 - b - μ := by
      have h10 : b + |μ| ≤ g ^ 2 / 4 * ((N : ℝ) ^ 2 / m ^ 2) := by
        rw [div_le_iff₀ hg2] at h5
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith
      have h11 := mul_le_mul_of_nonneg_left hMN (by positivity : 0 ≤ g ^ 2 / 2)
      linarith [le_abs_self μ]
    have hpos : 0 < g ^ 2 / 4 * ((N : ℝ) ^ 2 / m ^ 2) := by positivity
    have h12 := StrongCoupling.minMaxValue_window_le (Λ := Λ) (plaq := plaq) (g := g) (S := S)
      (M := M) (k := k) ⟨e₀, he₀⟩ (by rw [hbv]; linarith)
    rw [hbv] at h12
    refine h8.trans (h12.trans (add_le_add le_rfl ?_))
    refine (div_le_div_of_nonneg_left (sq_nonneg b) hpos h9).trans (le_of_eq ?_)
    rw [hA₁]; field_simp
  have hlow : -b ≤ lam := le_csInf (hneW.mono hsub) fun _ he ↦
    neg_le_of_mem_minMaxBounds Λ plaq g he
  have hlamR : |lam| ≤ R := by
    have h8 : A₁ / (N : ℝ) ^ 2 ≤ 1 := by rw [div_le_one hNsq]; exact h6
    rw [abs_le, hR]
    constructor
    · linarith [abs_nonneg μ]
    · linarith [le_abs_self μ]
  -- from below
  have hdown : μ ≤ lam + A₂ / (N : ℝ) ^ 2 := by
    set t : Finset (E → ZMod N) := Finset.univ.filter (· ∈ S' N) with ht
    have htS : (t : Set (E → ZMod N)) = S' N := by ext; simp [ht]
    have hkt : k < t.card := by
      obtain ⟨e, he⟩ := hneW.mono hsub
      obtain ⟨s, hs, hsk⟩ := exists_card_of_mem_minMaxBounds he
      exact lt_of_lt_of_le hsk (Finset.card_le_card (Finset.coe_subset.1 (htS ▸ hs)))
    set C := |lam| + 2 * b with hC
    have hCQ : C ≤ Q := by linarith
    have hC0 : 0 ≤ C := by positivity
    have hτ : C / (a * ((M : ℝ) + 1) ^ 2) ≤ Q * m ^ 2 / a / (N : ℝ) ^ 2 := by
      have h8 : a * ((N : ℝ) ^ 2 / m ^ 2) ≤ a * ((M : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hMN ha0.le
      refine (div_le_div₀ hQ0.le hCQ (by positivity) h8).trans (le_of_eq ?_)
      field_simp
    have hτ2 : C / (a * ((M : ℝ) + 1) ^ 2) ≤ 1 / 2 := by
      refine hτ.trans ?_
      rw [div_le_iff₀ hNsq]
      linarith
    have hmem := mem_minMaxBounds_hamiltonianKS_of_eigenvalue Λ plaq h1 hw hg (S := S) (t := t)
      (fun l hl h ↦ h2 l hl (Finset.mem_filter.1 h).2) hkt (lam := lam) (b := b) (C := C)
      (by rw [htS]) hb hC rfl hτ2
    rw [← ha] at hmem
    have h9 := csInf_le (StrongCoupling.bddBelow_minMaxBounds_hamiltonianKS S k) hmem
    refine h9.trans ?_
    have h10 : 8 * (|lam| + b) * (C / (a * ((M : ℝ) + 1) ^ 2)) ≤
        8 * (R + b) * (Q * m ^ 2 / a / (N : ℝ) ^ 2) :=
      mul_le_mul (by linarith) hτ (by positivity) (by positivity)
    have h11 : g ^ 2 * (2 * π / N) ^ 2 / 24 * (C / a) ^ 2 ≤
        g ^ 2 * (2 * π / N) ^ 2 / 24 * (Q / a) ^ 2 := by gcongr
    have h12 : A₂ / (N : ℝ) ^ 2 = 8 * (R + b) * (Q * m ^ 2 / a / (N : ℝ) ^ 2) +
        4 * (g ^ 2 * (2 * π / N) ^ 2 / 24 * (Q / a) ^ 2) := by
      rw [hA₂]; field_simp
    rw [h12]
    linarith
  rw [add_div, abs_le]
  have h13 : 0 ≤ A₁ / (N : ℝ) ^ 2 := by positivity
  have h14 : 0 ≤ A₂ / (N : ℝ) ^ 2 := by positivity
  constructor <;> linarith

/-- A window that grows like `N` and on which the two Gauss laws agree. -/
private theorem eventually_window (n K c : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 * (N / (4 * n + 4)) + K < N ∧ 2 * n * (N / (4 * n + 4)) + c < N := by
  filter_upwards [eventually_gt_atTop (2 * K + 2 * c)] with N hN
  have h1 := Nat.div_mul_le_self N (4 * n + 4)
  set M := N / (4 * n + 4)
  have h2 : M * (4 * n + 4) = 4 * (n * M) + 4 * M := by ring
  have h3 : 2 * n * M = 2 * (n * M) := by ring
  omega

/-- **The rate of convergence of the `ℤ_N` gauge theory to compact QED**: on a finite lattice, on
the gauge-invariant states with static charges `q`, in the scaling `λ = g² / δ²`, `δ = 2π / N`, with
plaquette coupling `1 / g²`, every eigenvalue of the untruncated `ℤ_N` theory differs from that of
the Kogut–Susskind Hamiltonian of compact QED by `O(1/N²)`, at every coupling `g ≠ 0`. -/
theorem isBigO_minMaxValue_hamiltonianZN_gauss_sub (hg : g ≠ 0) (q : V → ℤ) (k : ℕ) :
    (fun N : ℕ ↦ minMaxValue (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1)
          {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)} k -
      minMaxValue (hamiltonianKS Λ plaq g) {l : E → ℤ | ∀ v, Λ.divergence l v = q v} k)
      =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) ^ 2 := by
  classical
  obtain ⟨K, hw⟩ : ∃ K : ℕ, ∀ p e, |(plaq p).2.flow e| ≤ K :=
    ⟨∑ p, ∑ e, ((plaq p).2.flow e).natAbs, fun p e ↦ by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Finset.single_le_sum (f := fun e ↦ ((plaq p).2.flow e).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)).trans
        (Finset.single_le_sum (f := fun p ↦ ∑ e, ((plaq p).2.flow e).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p))⟩
  rcases (minMaxBounds (hamiltonianKS Λ plaq g)
    {l : E → ℤ | ∀ v, Λ.divergence l v = q v} k).eq_empty_or_nonempty with hS | hne
  · -- at most `k` states in both theories
    have hk : {l : E → ℤ | ∀ v, Λ.divergence l v = q v}.encard ≤ k := not_lt.mp fun hk ↦ by
      obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hk)
      obtain ⟨s, rfl⟩ := (Set.finite_of_encard_eq_coe (k := k + 1)
        (by rw [htc, Nat.cast_succ])).exists_finset_coe
      rw [Set.encard_coe_eq_coe_finsetCard] at htc
      have hcard : s.card = k + 1 := by exact_mod_cast htc
      have hne := minMaxBounds_nonempty (hamiltonianKS Λ plaq g) hts hcard.ge
      rw [hS] at hne
      exact Set.not_nonempty_empty hne
    refine (EventuallyEq.trans_isBigO (f₂ := fun _ ↦ (0 : ℝ)) ?_ (isBigO_zero _ _))
    filter_upwards [eventually_encard_le Λ q (Set.finite_of_encard_le_coe hk)] with N hN
    have h0 : minMaxBounds (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1)
          {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)} k = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
      obtain ⟨s, hsS, hs⟩ := exists_card_of_mem_minMaxBounds he
      have h := (Set.encard_le_encard hsS).trans (hN.trans hk)
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h
      omega
    rw [minMaxValue, minMaxValue, h0, hS, sub_self]
  · have hev := eventually_window (Fintype.card E) K (∑ v, (q v).natAbs)
    have hcompat : ∀ᶠ N : ℕ in atTop, ∀ l ∈ window E (N / (4 * Fintype.card E + 4)),
        reduce E N l ∈ {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)} →
          l ∈ {l : E → ℤ | ∀ v, Λ.divergence l v = q v} := by
      filter_upwards [hev] with N h l hl hr v
      refine divergence_eq_of_reduce Λ (mem_window.1 hl) ?_ (hr v)
      have h1 : (q v).natAbs ≤ ∑ v, (q v).natAbs :=
        Finset.single_le_sum (f := fun v ↦ (q v).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ v)
      have h2 : 2 * Fintype.card E * (N / (4 * Fintype.card E + 4)) + (q v).natAbs < N := by
        have := h.2; omega
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h2
    obtain ⟨A, hA⟩ := exists_abs_sub_le_of_compatible Λ plaq hg (k := k)
      (m := 4 * Fintype.card E + 4) (by omega) hw
      (S' := fun N ↦ {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)})
      (fun N l hl ↦ Set.mem_ofPred.mpr fun v ↦ by rw [divergence_reduce, Set.mem_ofPred.mp hl v])
      (hev.mono fun _ h ↦ h.1) hcompat hne
    refine IsBigO.of_bound A (hA.mono fun N h ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ) ^ 2),
      mul_one_div]
    exact h

/-- **The rate for the gap** above the lowest energy of a sector with static charges. -/
theorem isBigO_gap_hamiltonianZN_gauss_sub (hg : g ≠ 0) (q : V → ℤ) :
    (fun N : ℕ ↦
      (minMaxValue (shiftedHamiltonianZN Λ plaq N g)
          {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)} 1 -
        minMaxValue (shiftedHamiltonianZN Λ plaq N g)
          {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)} 0) -
      (minMaxValue (hamiltonianKS Λ plaq g) {l : E → ℤ | ∀ v, Λ.divergence l v = q v} 1 -
        minMaxValue (hamiltonianKS Λ plaq g) {l : E → ℤ | ∀ v, Λ.divergence l v = q v} 0))
      =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) ^ 2 :=
  ((isBigO_minMaxValue_hamiltonianZN_gauss_sub Λ plaq hg q 1).sub
    (isBigO_minMaxValue_hamiltonianZN_gauss_sub Λ plaq hg q 0)).congr_left fun N ↦ by ring

end ZNLimit

end LGT
