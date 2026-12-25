/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.UniformTrotter.EnergyBound

/-!
# A product state with energy bounded uniformly in the coupling

Notation of `LGTLean/Reduction/UniformTrotter/FluxShift.lean`: `A = (g²/2) Σ_e x_e²` and
`B = (1/(2g²)) Σ_p (2 - T_p - T_p†)`. The product `Y(x) = Π_e φ(x_e)` of the triangular profile
`φ(j) = max(0, M - |j|)` with `M = ⌈1/|g|⌉` has

`⟨Y, A Y⟩ ≤ (|E|/2) ‖Y‖²` and `⟨Y, B Y⟩ ≤ (3/2) q |P| ‖Y‖²`

(`LGT.UniformTrotter.exists_trialState`), `q` a bound of the number of links of a loop: the fluxes
are at most `1/|g|`, and a translation by one unit changes the profile by a relative amount of
order `1/M² ≤ g²`. So the least energy of `A + B` is at most `|E|/2 + (3/2) q |P|` for every
coupling, although the norm of `B` is of order `|P|/g²`. The same holds for every Hamiltonian that
restricts to `A + B` on the configurations with one fixed state of further degrees of freedom, such
as the empty state of a matter field (`LGT.UniformTrotter.lowerBound_add_le_of_embedding`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open scoped ComplexConjugate

noncomputable section

namespace LGT

namespace UniformTrotter

/-! ### The triangular profile -/

/-- **The triangular profile** `φ(j) = max(0, M - |j|)`. -/
def tent (M : ℕ) (j : ℤ) : ℝ :=
  max 0 ((M : ℝ) - |(j : ℝ)|)

theorem tent_neg (M : ℕ) (j : ℤ) : tent M (-j) = tent M j := by
  simp [tent]

theorem tent_nonneg (M : ℕ) (j : ℤ) : 0 ≤ tent M j :=
  le_max_left _ _

theorem tent_eq_zero {M : ℕ} {j : ℤ} (h : (M : ℤ) ≤ |j|) : tent M j = 0 := by
  have : (M : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast h
  exact max_eq_left (by linarith)

theorem tent_of_nonneg {M : ℕ} {j : ℤ} (h0 : 0 ≤ j) (h : j ≤ M) : tent M j = M - j := by
  have h0' : (0 : ℝ) ≤ j := by exact_mod_cast h0
  have h' : (j : ℝ) ≤ M := by exact_mod_cast h
  rw [tent, abs_of_nonneg h0']
  exact max_eq_right (by linarith)

theorem tent_of_nonpos {M : ℕ} {j : ℤ} (h0 : j ≤ 0) (h : -(M : ℤ) ≤ j) : tent M j = M + j := by
  rw [← tent_neg, tent_of_nonneg (by omega) (by omega)]
  push_cast
  ring

/-- The sum over `[-M, M]` in two halves. -/
private theorem sum_Icc_eq (M : ℕ) (F : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, F j =
      ∑ i ∈ Finset.range M, F ((i : ℤ) - M) + ∑ i ∈ Finset.range M, F ((M : ℤ) - 1 - i) +
        F M := by
  have h1 : ∑ j ∈ Finset.Icc (-(M : ℤ)) M, F j =
      ∑ i ∈ Finset.range (M + M + 1), F ((i : ℤ) - M) := by
    refine Finset.sum_nbij' (fun j ↦ (j + M).toNat) (fun i ↦ (i : ℤ) - M) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro i _
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      congr 1
      omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun i ↦ F (((M + i : ℕ) : ℤ) - M))]
  congr 1
  · refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    congr 1
    omega
  · congr 1
    push_cast
    ring

/-- `Σ_j φ(j)² = M (2 M² + 1) / 3`. -/
theorem sum_tent_sq (M : ℕ) :
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tent M j ^ 2 = M * (2 * (M : ℝ) ^ 2 + 1) / 3 := by
  rw [sum_Icc_eq, tent_eq_zero (by simp), ← Finset.sum_add_distrib]
  have h : ∀ i ∈ Finset.range M, tent M ((i : ℤ) - M) ^ 2 + tent M ((M : ℤ) - 1 - i) ^ 2 =
      (i : ℝ) ^ 2 + ((i : ℝ) + 1) ^ 2 := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    rw [tent_of_nonpos (j := (i : ℤ) - M) (by omega) (by omega),
      tent_of_nonneg (j := (M : ℤ) - 1 - i) (by omega) (by omega)]
    push_cast
    ring
  have hs : ∀ K : ℕ, ∑ i ∈ Finset.range K, ((i : ℝ) ^ 2 + ((i : ℝ) + 1) ^ 2) =
      K * (2 * (K : ℝ) ^ 2 + 1) / 3 := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [Finset.sum_congr rfl h, hs]
  ring

/-- `Σ_j φ(j) φ(j + 1) = Σ_j φ(j)² - M`. -/
theorem sum_tent_mul_succ (M : ℕ) : ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tent M j * tent M (j + 1) =
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tent M j ^ 2 - M := by
  have h : ∀ i ∈ Finset.range M,
      (tent M ((i : ℤ) - M) ^ 2 - tent M ((i : ℤ) - M) * tent M ((i : ℤ) - M + 1)) +
        (tent M ((M : ℤ) - 1 - i) ^ 2 - tent M ((M : ℤ) - 1 - i) * tent M ((M : ℤ) - 1 - i + 1)) =
      1 := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    rw [tent_of_nonpos (j := (i : ℤ) - M) (by omega) (by omega),
      tent_of_nonpos (j := (i : ℤ) - M + 1) (by omega) (by omega),
      tent_of_nonneg (j := (M : ℤ) - 1 - i) (by omega) (by omega),
      tent_of_nonneg (j := (M : ℤ) - 1 - i + 1) (by omega) (by omega)]
    push_cast
    ring
  have hsum : ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      (tent M j ^ 2 - tent M j * tent M (j + 1)) = M := by
    rw [sum_Icc_eq, tent_eq_zero (M := M) (j := M) (by simp), ← Finset.sum_add_distrib,
      Finset.sum_congr rfl h]
    simp
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- The overlap of the profile with its translation by `0`, `1` or `-1`. -/
theorem sum_tent_mul_add (M : ℕ) {k : ℤ} (hk : |k| ≤ 1) :
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tent M j * tent M (j + k) =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tent M j ^ 2 - |(k : ℝ)| * M := by
  have hcases : k = 0 ∨ k = 1 ∨ k = -1 := by rw [abs_le] at hk; omega
  rcases hcases with rfl | rfl | rfl
  · simp [sq]
  · simpa using sum_tent_mul_succ M
  · have h := sum_tent_mul_succ M
    have hrefl : ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tent M j * tent M (j + -1) =
        ∑ j ∈ Finset.Icc (-(M : ℤ)) M, tent M j * tent M (j + 1) := by
      refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j _
        exact neg_neg j
      · intro j _
        exact neg_neg j
      · intro j _
        rw [tent_neg, show -j + 1 = -(j + -1) by ring, tent_neg]
    rw [hrefl, h]
    simp

/-- `1 - Σ a_i ≤ Π (1 - a_i)` for `0 ≤ a_i ≤ 1`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) {a : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hi0 := h0 i (Finset.mem_insert_self _ _)
    have hi1 := h1 i (Finset.mem_insert_self _ _)
    have hs := Finset.sum_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj)
    have h := mul_le_mul_of_nonneg_left (ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ h1 j (Finset.mem_insert_of_mem hj)) (sub_nonneg.2 hi1)
    refine le_trans ?_ h
    nlinarith [mul_nonneg hi0 hs]

/-! ### The product state -/

variable {E P : Type*} [Fintype E] [Fintype P] {w : P → E → ℤ} {g : ℝ} {n q : ℕ}

/-- **A trial state with energy bounded uniformly in the coupling.** There is a finitely supported
`Y ≠ 0` on `E → ℤ` with `⟨Y, A Y⟩ ≤ (|E|/2) ‖Y‖²` and
`⟨Y, (1 - (T_p + T_p†)/2) Y⟩ ≤ (3/2) q g² ‖Y‖²` for every loop. -/
theorem exists_trialState (hg : g ≠ 0) (hw : IsSparse w n q) :
    ∃ (Y : (E → ℤ) → ℝ) (S : Finset (E → ℤ)), (∀ x ∉ S, Y x = 0) ∧ 0 < ∑ x ∈ S, Y x ^ 2 ∧
      ∑ x ∈ S, electricEnergy g x * Y x ^ 2 ≤ Fintype.card E / 2 * ∑ x ∈ S, Y x ^ 2 ∧
      ∀ p, ∑ x ∈ S, Y x ^ 2 - ∑ x ∈ S, Y x * Y (x + w p) ≤
        3 / 2 * q * g ^ 2 * ∑ x ∈ S, Y x ^ 2 := by
  classical
  have hg0 : 0 < |g| := abs_pos.2 hg
  set M : ℕ := ⌈1 / |g|⌉₊ with hM
  have hM1 : 1 / |g| ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < 1 / |g| + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM1
  set t : Finset ℤ := Finset.Icc (-(M : ℤ)) M with ht
  set s : ℝ := ∑ j ∈ t, tent M j ^ 2 with hs
  have hs' : s = M * (2 * (M : ℝ) ^ 2 + 1) / 3 := sum_tent_sq M
  have hs0 : 0 < s := by rw [hs']; positivity
  set Y : (E → ℤ) → ℝ := fun x ↦ ∏ e, tent M (x e) with hY
  set S : Finset (E → ℤ) := Fintype.piFinset fun _ ↦ t with hS
  have hnorm : ∑ x ∈ S, Y x ^ 2 = s ^ Fintype.card E := by
    simp only [hY, ← Finset.prod_pow]
    rw [hS, ← Finset.prod_univ_sum (t := fun _ ↦ t) (f := fun _ j ↦ tent M j ^ 2),
      Finset.prod_const, Finset.card_univ]
  refine ⟨Y, S, fun x hx ↦ ?_, by rw [hnorm]; positivity, ?_, fun p ↦ ?_⟩
  · -- the support
    rw [hS, Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨e, he⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ e) (tent_eq_zero ?_)
    rw [ht, Finset.mem_Icc] at he
    rcases le_or_gt 0 (x e) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  · -- the electric energy: the fluxes are at most `M - 1 < 1/|g|`
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rcases eq_or_ne (Y x) 0 with h0 | h0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hx : ∀ e, (x e : ℝ) ^ 2 ≤ (1 / |g|) ^ 2 := fun e ↦ by
      have h1 : tent M (x e) ≠ 0 := Finset.prod_ne_zero_iff.1 h0 e (Finset.mem_univ e)
      have h2 : |x e| < M := lt_of_not_ge fun h ↦ h1 (tent_eq_zero h)
      have h3 : |(x e : ℝ)| + 1 ≤ M := by exact_mod_cast h2
      rw [← sq_abs (x e : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    calc electricEnergy g x ≤ g ^ 2 / 2 * ∑ _e : E, (1 / |g|) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ hx e) (by positivity)
      _ = Fintype.card E / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, sq_abs]
          field_simp
  · -- the overlap with the translation
    have h1 : ∑ x ∈ S, Y x * Y (x + w p) = ∏ e, (s - |(w p e : ℝ)| * M) := by
      simp only [hY, ← Finset.prod_mul_distrib, Pi.add_apply]
      rw [hS, ← Finset.prod_univ_sum (t := fun _ ↦ t)
        (f := fun e j ↦ tent M j * tent M (j + w p e))]
      exact Finset.prod_congr rfl fun e _ ↦ sum_tent_mul_add M (hw.abs_le_one p e)
    set δ : ℝ := M / s with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 3 / 2 * g ^ 2 := by
      have h2 : 1 ≤ M * |g| := by rwa [div_le_iff₀ hg0] at hM1
      have h3 : 1 ≤ (M : ℝ) ^ 2 * g ^ 2 := by
        rw [← sq_abs g, ← mul_pow]
        exact one_le_pow₀ h2
      rw [hδ, div_le_iff₀ hs0, hs']
      nlinarith [mul_nonneg hM0.le (sq_nonneg g)]
    have hδ2 : δ ≤ 1 := by
      have h2 : (1 : ℝ) ≤ M := by
        have : 0 < M := by exact_mod_cast hM0
        exact_mod_cast this
      rw [hδ, div_le_one hs0, hs']
      nlinarith [mul_nonneg hM0.le (sub_nonneg.2 h2)]
    have h2 : ∏ e, (s - |(w p e : ℝ)| * M) =
        s ^ Fintype.card E * ∏ e, (1 - |(w p e : ℝ)| * δ) := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [hδ]
      field_simp
    have h3 : 1 - q * δ ≤ ∏ e, (1 - |(w p e : ℝ)| * δ) := by
      refine le_trans ?_ (one_sub_sum_le_prod Finset.univ (fun e _ ↦ by positivity)
        fun e _ ↦ ?_)
      · rw [← Finset.sum_mul]
        have := mul_le_mul_of_nonneg_right (hw.sum_abs_le p) hδ0
        linarith
      · exact (mul_le_of_le_one_left hδ0 (hw.abs_le_one' p e)).trans hδ2
    rw [h1, h2, hnorm]
    have h4 : 0 ≤ s ^ Fintype.card E := by positivity
    have h5 : (q : ℝ) * δ ≤ 3 / 2 * q * g ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg (α := ℝ) q)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 h4, mul_le_mul_of_nonneg_right h5 h4]

/-! ### The energy of the ground state -/

open FluxTail in
/-- **The energy of the ground state is bounded uniformly in the coupling.** Let a Hamiltonian on
the functions of a set `X`, a diagonal operator plus weighted permutations, contain the energies of
the fluxes on a subset `ι(ℤ^E)` of the configurations: there its diagonal part is at most
`(g²/2) Σ_e l_e²`, a permutation for every loop `p` translates the fluxes by `w_p`, with amplitude
`-1/(2g²)`, and all other amplitudes vanish. Then a lower bound `E₀` of its energy satisfies
`E₀ + |P|/g² ≤ |E|/2 + (3/2) q |P|`. -/
theorem lowerBound_add_le_of_embedding (hg : g ≠ 0) (hw : IsSparse w n q) {X K : Type*} [Fintype K]
    {𝓗 : HopData X K} {E₀ : ℝ} (hE : 𝓗.IsLowerBound E₀) (ι : (E → ℤ) ↪ X) (k : P ↪ K)
    (hdiag : ∀ l, 𝓗.diag (ι l) ≤ electricEnergy g l)
    (hperm : ∀ p l, 𝓗.perm (k p) (ι l) = ι (l + w p))
    (hcoeff : ∀ p l, 𝓗.coeff (k p) (ι l) = ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ))
    (hzero : ∀ j ∉ Set.range k, ∀ l, 𝓗.coeff j (ι l) = 0) :
    E₀ + Fintype.card P / g ^ 2 ≤ Fintype.card E / 2 + 3 / 2 * q * Fintype.card P := by
  classical
  obtain ⟨Y, S, hS, hpos, hA, hB⟩ := exists_trialState hg hw
  set y : (E → ℤ) →₀ ℂ := Finsupp.onFinset S (fun x ↦ (Y x : ℂ)) fun x hx ↦ by
    by_contra h
    exact hx (by rw [hS x h, Complex.ofReal_zero]) with hy
  have hyx : ∀ x, y x = (Y x : ℂ) := fun x ↦ rfl
  have hn : ∀ x, ‖y x‖ ^ 2 = Y x ^ 2 := fun x ↦ by
    rw [hyx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- the sums over the configurations are sums over the support of the trial state
  have hsum : ∀ {M : Type} [AddCommMonoid M] [TopologicalSpace M] [T2Space M] (F : X → M),
      (∀ x, y.embDomain ι x = 0 → F x = 0) → ∑' x, F x = ∑ l ∈ S, F (ι l) := fun F hF ↦ by
    rw [← ι.injective.tsum_eq (f := F) fun x hx ↦ by
      by_contra h
      exact hx (hF x (Finsupp.embDomain_of_notMem_range _ _ _ h))]
    exact tsum_eq_sum fun l hl ↦ hF _ (by rw [Finsupp.embDomain_apply_self, hyx, hS l hl,
      Complex.ofReal_zero])
  have h := hE (y.embDomain ι)
  rw [HopData.form, hsum _ (fun x hx ↦ by simp [hx]), hsum _ (fun x hx ↦ by simp [hx])] at h
  have hhop : ∀ p, (∑' x, conj (y.embDomain ι x) * (𝓗.coeff (k p) x *
      y.embDomain ι (𝓗.perm (k p) x))).re =
        -((g ^ 2)⁻¹ / 2) * ∑ x ∈ S, Y x * Y (x + w p) := fun p ↦ by
    rw [hsum _ (fun x hx ↦ by simp [hx]), Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hperm, hcoeff, Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self, hyx, hyx,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hhop' : ∑ j, (∑' x, conj (y.embDomain ι x) * (𝓗.coeff j x *
      y.embDomain ι (𝓗.perm j x))).re =
        ∑ p, -((g ^ 2)⁻¹ / 2) * ∑ x ∈ S, Y x * Y (x + w p) := by
    rw [← Finset.sum_congr rfl fun p _ ↦ hhop p, ← Finset.sum_map Finset.univ k (fun j ↦
      (∑' x, conj (y.embDomain ι x) * (𝓗.coeff j x * y.embDomain ι (𝓗.perm j x))).re)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    rw [hsum _ (fun x hx ↦ by simp [hx]), Finset.sum_eq_zero, Complex.zero_re]
    intro l _
    rw [hzero j (by simpa using hj), zero_mul, mul_zero]
  simp only [hhop', hn, Finsupp.embDomain_apply_self] at h
  set s := ∑ x ∈ S, Y x ^ 2 with hs
  have hBsum : ∑ p, (s - ∑ x ∈ S, Y x * Y (x + w p)) ≤
      Fintype.card P * (3 / 2 * q * g ^ 2 * s) := by
    refine (Finset.sum_le_sum fun p _ ↦ hB p).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hBsum
  have hg2 : 0 < g ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have h2 := mul_le_mul_of_nonneg_left hBsum (inv_nonneg.2 hg2.le)
  rw [← Finset.mul_sum] at h
  have h3 : (g ^ 2)⁻¹ * (Fintype.card P * (3 / 2 * q * g ^ 2 * s)) =
      3 / 2 * q * Fintype.card P * s := by field_simp
  have h4 : ∑ x ∈ S, 𝓗.diag (ι x) * Y x ^ 2 ≤ Fintype.card E / 2 * s :=
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hdiag x) (sq_nonneg _)).trans hA
  rw [h3] at h2
  rw [add_mul, div_eq_mul_inv]
  linarith

end UniformTrotter

end LGT
