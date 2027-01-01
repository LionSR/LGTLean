/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MinMaxGroundState
import LGTLean.Models.QKogutSusskind.Defs

/-!
# `SU(2)_k` gauge theories converge to the `SU(2)` Kogut–Susskind model as `k → ∞`

T. V. Zache, D. González-Cuadra and P. Zoller, arXiv:2304.02527, state that the `SU(2)_k` gauge
theories "converge to the standard SU(2) Kogut-Susskind model as `k → ∞`" and support it by exact
diagonalization of one plaquette and by tensor network computations.

`SpinNetworkLattice.tendsto_minMaxValue_qHamiltonian` proves it for the low spectrum on every finite
trivalent lattice, for all couplings `g ≠ 0` and `a > 0`: for every `n`, the `n`-th min–max value of
the `SU(2)_k` Hamiltonian on the admissible labellings tends to that of the `SU(2)` Hamiltonian. The
former is the `n`-th smallest eigenvalue of a finite Hermitian matrix
(`SpinNetworkLattice.eventually_abs_eigenvalues_sub_lt`). The statement holds on every set `B` of
labellings, for example for a fixed electric flux through the boundary. If the two lowest min–max
values of the limit differ, the ground states converge as well
(`SpinNetworkLattice.exists_groundState_limit`). The rate `1/k²` is in
`LGTLean/Examples/QKogutSusskindRate.lean`, and the condition is proved at strong coupling in
`LGTLean/Examples/QKogutSusskindGap.lean`.

*Proof.* The matrix elements of the plaquette operators converge (`tendsto_qF`) and are at most one
in absolute value for every `k` (`abs_qF_half_le_one`), and each row has a bounded number of them,
so the plaquette terms are bounded uniformly in `k` (Schur's test,
`Compression.norm_inner_le_of_kernel`). The electric energy is the same for all `k`, and finitely
many admissible labellings lie below every level. For links without electric energy this uses the
triangle inequality at a vertex where the two other links carry it. Then
`Compression.IsConfiningLimit.tendsto_minMaxValue` applies.

**Scope restriction (low spectrum as min–max values, finite lattice):** as in
`LGTLean/Examples/ZNLimitSpectrum.lean`, the low spectrum of the unbounded Hamiltonian of `SU(2)` is
given by its min–max values on the finitely supported wave functions. See
`docs/paper-gaps/zgz23_su2k_limit.tex`.
-/

open Finset Filter Topology TauCeti.SU2
open scoped InnerProductSpace

namespace LGT

namespace Compression

variable {X : Type*} [DecidableEq X]

/-- **Schur's test for a kernel of finite range**: matrix elements of absolute value at most `B`,
nonzero only between `c` and the at most `M` elements of `N c`, with `N` symmetric, give an operator
of norm at most `B M`. -/
theorem norm_inner_le_of_kernel {A : Module.End ℂ (X →₀ ℂ)} {N : X → Finset X} {B : ℝ} {M : ℕ}
    (hB : 0 ≤ B) (hle : ∀ c c', ‖A (Finsupp.single c 1) c'‖ ≤ B)
    (hzero : ∀ c c', c' ∉ N c → A (Finsupp.single c 1) c' = 0)
    (hsymm : ∀ c c', c' ∈ N c ↔ c ∈ N c') (hM : ∀ c, (N c).card ≤ M) (s : Finset X)
    (x y : EuclideanSpace ℂ s) : ‖⟪x, compress s A y⟫_ℂ‖ ≤ B * M * ‖x‖ * ‖y‖ := by
  classical
  let χ : s → s → ℝ := fun c c' ↦ if (c' : X) ∈ N c then 1 else 0
  have hχ2 (c c') : χ c c' ^ 2 = χ c c' := by simp only [χ]; split_ifs <;> norm_num
  have hrow (c : s) : ∑ c', χ c c' ≤ M := by
    simp only [χ, sum_boole]
    refine Nat.cast_le.mpr (le_trans ?_ (hM c))
    rw [← card_map (Function.Embedding.subtype _)]
    refine card_le_card fun d hd ↦ ?_
    obtain ⟨c', hc', rfl⟩ := mem_map.mp hd
    exact (mem_filter.mp hc').2
  have hχs (c c') : χ c c' = χ c' c := by simp only [χ, hsymm (c : X) c']
  have h1 : ‖⟪x, compress s A y⟫_ℂ‖ ≤ B * ∑ q : s × s, (χ q.1 q.2 * ‖x q.1‖) *
      (χ q.1 q.2 * ‖y q.2‖) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
    rw [RCLike.inner_apply, compress_apply, sum_mul, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c' _ ↦ ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have h2 : ‖A (Finsupp.single (c' : X) 1) c‖ ≤ B * χ c c' := by
      by_cases h : (c' : X) ∈ N c
      · simpa [χ, h] using hle c' c
      · rw [hzero c' c (mt (hsymm _ _).mpr h)]; simp [χ, h]
    calc ‖A (Finsupp.single (c' : X) 1) c‖ * ‖y c'‖ * ‖x c‖
        ≤ B * χ c c' * ‖y c'‖ * ‖x c‖ := by gcongr
      _ = B * (χ c c' * ‖x c‖ * (χ c c' * ‖y c'‖)) := by
          linear_combination (-(B * ‖y c'‖ * ‖x c‖)) * hχ2 c c'
  have h3 := sum_mul_sq_le_sq_mul_sq (univ : Finset (s × s)) (fun q ↦ χ q.1 q.2 * ‖x q.1‖)
    fun q ↦ χ q.1 q.2 * ‖y q.2‖
  have h4 : ∑ q : s × s, (χ q.1 q.2 * ‖x q.1‖) ^ 2 ≤ M * ‖x‖ ^ 2 := by
    rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun c _ ↦ ?_
    simp only [mul_pow, hχ2, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow c) (sq_nonneg _)
  have h5 : ∑ q : s × s, (χ q.1 q.2 * ‖y q.2‖) ^ 2 ≤ M * ‖y‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right, EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun c _ ↦ ?_
    simp only [mul_pow, hχ2, ← sum_mul, hχs _ c]
    exact mul_le_mul_of_nonneg_right (hrow c) (sq_nonneg _)
  have h6 : ∑ q : s × s, (χ q.1 q.2 * ‖x q.1‖) * (χ q.1 q.2 * ‖y q.2‖) ≤ M * ‖x‖ * ‖y‖ := by
    refine le_of_sq_le_sq (h3.trans ?_) (by positivity)
    calc _ ≤ (M * ‖x‖ ^ 2) * (M * ‖y‖ ^ 2) :=
          mul_le_mul h4 h5 (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (M * ‖x‖ * ‖y‖) ^ 2 := by ring
  calc _ ≤ B * (M * ‖x‖ * ‖y‖) := h1.trans (mul_le_mul_of_nonneg_left h6 hB)
    _ = _ := by ring

end Compression

namespace QDeformed.SpinNetworkLattice

open Compression

variable {V E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] (Λ : SpinNetworkLattice V E P)

omit [Fintype E] [DecidableEq E] [Fintype P] in
theorem electricEnergy_nonneg {a : ℝ} (ha : 0 < a) (g : ℝ) (j : E → ℕ) :
    0 ≤ Λ.electricEnergy g a j := by
  unfold electricEnergy; positivity

omit [Fintype E] [DecidableEq E] [Fintype P] in
/-- For an admissible labelling, a link without electric energy has at most the sum of the labels of
two links with electric energy. -/
theorem exists_le_add {j : E → ℕ} (hj : j ∈ Λ.admissible) {e : E} (he : e ∉ Λ.electric) :
    ∃ e₁ ∈ Λ.electric, ∃ e₂ ∈ Λ.electric, j e ≤ j e₁ + j e₂ := by
  obtain ⟨v, σ, rfl, h1, h2⟩ := Λ.exists_electric e he
  refine ⟨_, h1, _, h2, ?_⟩
  have h3 := isTriad_iff.mp (hj v)
  have key : ∀ i i₁ i₂ : Fin 3, i ≠ i₁ → i ≠ i₂ → i₁ ≠ i₂ →
      j (Λ.vertex v i) ≤ j (Λ.vertex v i₁) + j (Λ.vertex v i₂) := by
    intro i i₁ i₂ h h' h''
    fin_cases i <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at * <;>
      omega
  exact key (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide))

omit [Fintype P] in
/-- **Finitely many admissible labellings lie below every electric energy.** -/
theorem finite_electricEnergy_le {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (R : ℝ) :
    {j ∈ Λ.admissible | Λ.electricEnergy g a j ≤ R}.Finite := by
  set γ := g ^ 2 / (2 * a) with hγ
  have hγ0 : 0 < γ := by positivity
  set M := ⌈2 * (R / γ)⌉₊ with hM
  refine (Fintype.piFinset fun _ : E ↦ range (2 * M + 1)).finite_toSet.subset ?_
  rintro j ⟨hj, hR⟩
  have hel (e : E) (he : e ∈ Λ.electric) : j e ≤ M := by
    have h1 : γ * ((j e : ℝ) / 2) ≤ R := by
      refine le_trans ?_ hR
      refine mul_le_mul_of_nonneg_left ?_ hγ0.le
      refine le_trans ?_ (single_le_sum (f := fun e ↦ ((j e : ℝ) / 2) * ((j e : ℝ) / 2 + 1))
        (fun _ _ ↦ by positivity) he)
      nlinarith [(Nat.cast_nonneg (j e) : (0 : ℝ) ≤ j e)]
    have h2 : (j e : ℝ) ≤ 2 * (R / γ) := by
      have := (le_div_iff₀' hγ0).mpr h1
      linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun e ↦ mem_range.mpr ?_)
  by_cases he : e ∈ Λ.electric
  · have := hel e he; omega
  · obtain ⟨e₁, h1, e₂, h2, hle⟩ := Λ.exists_le_add hj he
    have h1 := hel _ h1
    have h2 := hel _ h2
    omega

/-- The magnetic terms `-1/(2a g²) ∑_□ (U_□ + U_□†)` for given matrix elements of the `U_□`. -/
noncomputable def magneticOf (g a : ℝ) (A : P → (E → ℕ) → (E → ℕ) → ℝ) :
    Module.End ℂ ((E → ℕ) →₀ ℂ) :=
  ((-(1 / (2 * a * g ^ 2)) : ℝ) : ℂ) • ∑ p, Λ.addAdjoint p (A p)

/-- The bound `1/(a g²) ∑_□ 3^{n(□)}` of the magnetic terms, `n(□)` the number of links of `□`. -/
noncomputable def magneticBound (g a : ℝ) : ℝ :=
  1 / (2 * a * g ^ 2) * ∑ p, 2 * ((3 ^ Λ.length p : ℕ) : ℝ)

theorem magneticBound_nonneg (g : ℝ) {a : ℝ} (ha : 0 < a) : 0 ≤ Λ.magneticBound g a := by
  unfold magneticBound; positivity

/-- **The magnetic terms are bounded**, if the matrix elements of the `U_□` are at most one in
absolute value and vanish unless the spins on the plaquette change by at most `1/2`. -/
theorem norm_inner_magneticOf_le (g : ℝ) {a : ℝ} (ha : 0 < a) {A : P → (E → ℕ) → (E → ℕ) → ℝ}
    (hA : ∀ p j j', j' ∉ Λ.neighbours p j → A p j' j = 0) (hA1 : ∀ p j j', |A p j' j| ≤ 1)
    (s : Finset (E → ℕ)) (x y : EuclideanSpace ℂ s) :
    ‖⟪x, compress s (Λ.magneticOf g a A) y⟫_ℂ‖ ≤ Λ.magneticBound g a * ‖x‖ * ‖y‖ := by
  have h1 : compress s (Λ.magneticOf g a A) y = ((-(1 / (2 * a * g ^ 2)) : ℝ) : ℂ) •
      ∑ p, compress s (Λ.addAdjoint p (A p)) y := by
    ext c
    simp only [magneticOf, compress_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have h2 (p : P) := norm_inner_le_of_kernel (A := Λ.addAdjoint p (A p))
    (N := Λ.neighbours p) (B := 2) (M := 3 ^ Λ.length p) (by norm_num) (fun c c' ↦ by
      rw [Λ.addAdjoint_single p (hA p), Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      linarith [hA1 p c c', hA1 p c' c])
    (fun c c' h ↦ by
      rw [Λ.addAdjoint_single p (hA p), hA p _ _ h, hA p _ _ (mt Λ.mem_neighbours_comm.mpr h)]
      simp) (fun _ _ ↦ Λ.mem_neighbours_comm) (Λ.card_neighbours_le p) s x y
  have hc : (0 : ℝ) ≤ 1 / (2 * a * g ^ 2) := by positivity
  rw [h1, inner_smul_right, inner_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hc]
  have h3 : ‖∑ p, ⟪x, compress s (Λ.addAdjoint p (A p)) y⟫_ℂ‖ ≤
      (∑ p, 2 * ((3 ^ Λ.length p : ℕ) : ℝ)) * (‖x‖ * ‖y‖) := by
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
    rw [← mul_assoc]
    exact h2 p
  calc _ ≤ 1 / (2 * a * g ^ 2) * ((∑ p, 2 * ((3 ^ Λ.length p : ℕ) : ℝ)) * (‖x‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left h3 hc
    _ = _ := by rw [magneticBound]; ring

/-- The Hamiltonians of `SU(2)_k` on the admissible labellings in `B` satisfy the hypotheses of the
convergence theorem. -/
theorem isConfiningLimit {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (B : Set (E → ℕ)) :
    IsConfiningLimit (Λ.qHamiltonian g a) (Λ.hamiltonian g a) (fun k ↦ B ∩ Λ.levelAdmissible k)
      (B ∩ Λ.admissible) (fun _ ↦ Λ.electricEnergy g a)
      (fun k ↦ Λ.magneticOf g a (Λ.qPlaquetteAmp k)) (Λ.electricEnergy g a)
      (Λ.magneticBound g a) where
  eq_add _ := rfl
  tendsto_apply j _ j' _ := by
    simp only [qHamiltonian, hamiltonian, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    refine tendsto_const_nhds.add (Tendsto.const_smul (tendsto_finsetSum _ fun p _ ↦ ?_) _)
    simp only [Λ.addAdjoint_single p fun _ _ ↦ Λ.qPlaquetteAmp_eq_zero,
      Λ.addAdjoint_single p fun _ _ ↦ Λ.plaquetteAmp_eq_zero]
    exact (Complex.continuous_ofReal.tendsto _).comp
      ((Λ.tendsto_qPlaquetteAmp p j j').add (Λ.tendsto_qPlaquetteAmp p j' j))
  nonneg := Λ.electricEnergy_nonneg ha g
  le_diag _ _ _ := le_rfl
  finite R := (Λ.finite_electricEnergy_le hg ha R).subset fun _ h ↦ ⟨h.1.2, h.2⟩
  bound_nonneg := Λ.magneticBound_nonneg g ha
  bound k s _ := Λ.norm_inner_magneticOf_le g ha (fun _ _ _ ↦ Λ.qPlaquetteAmp_eq_zero)
    (fun p j j' ↦ Λ.abs_qPlaquetteAmp_le_one k p j j') s
  subset k := Set.inter_subset_inter_right _ (Λ.levelAdmissible_subset k)
  eventually_mem j hj := by
    filter_upwards [eventually_ge_atTop (∑ e, 3 * j e)] with k hk
    refine ⟨hj.1, fun v ↦ ⟨hj.2 v, ?_⟩⟩
    have h (e : E) : 3 * j e ≤ k :=
      (single_le_sum (f := fun e ↦ 3 * j e) (fun _ _ ↦ Nat.zero_le _) (mem_univ e)).trans hk
    have := h (Λ.vertex v 0)
    have := h (Λ.vertex v 1)
    have := h (Λ.vertex v 2)
    omega

/-- **The low spectrum of the `SU(2)_k` gauge theory converges to that of the `SU(2)`
Kogut–Susskind model as `k → ∞`** (arXiv:2304.02527), on every finite trivalent lattice: for every
`n` the `n`-th min–max values of the Hamiltonians on the admissible labellings converge. `B` is any
set of labellings; `Set.univ` gives the whole gauge-invariant space. -/
theorem tendsto_minMaxValue_qHamiltonian {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (B : Set (E → ℕ))
    (n : ℕ) :
    Tendsto (fun k ↦ minMaxValue (Λ.qHamiltonian g a k) (B ∩ Λ.levelAdmissible k) n) atTop
      (𝓝 (minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) n)) :=
  (Λ.isConfiningLimit hg ha B).tendsto_minMaxValue n

/-- An operator with the electric energy on the diagonal and real symmetrized plaquette terms has a
Hermitian matrix. -/
theorem isHermitianKernel_of_amp (g a c : ℝ) {A : P → (E → ℕ) → (E → ℕ) → ℝ}
    (hA : ∀ p j j', j' ∉ Λ.neighbours p j → A p j' j = 0) :
    IsHermitianKernel (diagEnd (fun j ↦ (Λ.electricEnergy g a j : ℂ)) +
      (c : ℂ) • ∑ p, Λ.addAdjoint p (A p)) := by
  intro j j'
  have h1 (j j' : E → ℕ) : (diagEnd (fun j ↦ (Λ.electricEnergy g a j : ℂ)) +
      (c : ℂ) • ∑ p, Λ.addAdjoint p (A p)) (Finsupp.single j 1) j' =
      (((if j = j' then Λ.electricEnergy g a j else 0) +
        c * ∑ p, (A p j' j + A p j j') : ℝ) : ℂ) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, diagEnd_single,
      Finsupp.single_apply, Λ.addAdjoint_single _ (hA _), smul_eq_mul]
    push_cast
    by_cases he : j = j'
    · simp [he]
    · simp [he, Ne.symm he]
  rw [h1, h1, Complex.conj_ofReal]
  congr 2
  · by_cases h : j = j'
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · simp only [add_comm]

/-- The matrix of the Hamiltonian of `SU(2)_k` is real and symmetric. -/
theorem isHermitianKernel_qHamiltonian (g a : ℝ) (k : ℕ) :
    IsHermitianKernel (Λ.qHamiltonian g a k) :=
  Λ.isHermitianKernel_of_amp g a _ fun _ _ _ ↦ Λ.qPlaquetteAmp_eq_zero

/-- The matrix of the Hamiltonian of `SU(2)` is real and symmetric. -/
theorem isHermitianKernel_hamiltonian (g a : ℝ) : IsHermitianKernel (Λ.hamiltonian g a) :=
  Λ.isHermitianKernel_of_amp g a _ fun _ _ _ ↦ Λ.plaquetteAmp_eq_zero

omit [Fintype P] in
theorem finite_levelAdmissible (B : Set (E → ℕ)) (k : ℕ) : (B ∩ Λ.levelAdmissible k).Finite :=
  (Fintype.piFinset fun _ : E ↦ range (k + 1)).finite_toSet.subset fun _ hj ↦
    mem_coe.mpr (Fintype.mem_piFinset.mpr fun e ↦
      mem_range.mpr (Nat.lt_succ_of_le (Λ.le_level hj.2 e)))

/-- The Hamiltonian of `SU(2)_k` as a finite Hermitian matrix on the admissible labellings
in `B`. -/
theorem isSymmetric_qHamiltonian (g a : ℝ) (k : ℕ) (B : Set (E → ℕ)) :
    (compressAlong id (Λ.finite_levelAdmissible B k).toFinset
      (Λ.qHamiltonian g a k)).IsSymmetric :=
  isSymmetric_compressAlong id (Λ.isHermitianKernel_qHamiltonian g a k)

/-- **Convergence of the eigenvalues**: if there are more than `n` admissible labellings of `SU(2)`
in `B`, then for large `k` the `n`-th smallest eigenvalue, counted from `n = 0`, of the Hamiltonian
of `SU(2)_k` on the admissible labellings in `B` exists and is as close as desired to the `n`-th
min–max value of the Hamiltonian of `SU(2)`. The eigenvalues are indexed in decreasing order. -/
theorem eventually_abs_eigenvalues_sub_lt {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (B : Set (E → ℕ))
    (n : ℕ) (hn : ∃ s : Finset (E → ℕ), ↑s ⊆ B ∩ Λ.admissible ∧ n < s.card) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ h : n < (Λ.finite_levelAdmissible B k).toFinset.card,
      |(Λ.isSymmetric_qHamiltonian g a k B).eigenvalues
          (by rw [finrank_euclideanSpace, Fintype.card_coe])
          ⟨(Λ.finite_levelAdmissible B k).toFinset.card - 1 - n, by omega⟩ -
        minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) n| < ε := by
  obtain ⟨s, hs, hns⟩ := hn
  have hlim := Λ.isConfiningLimit hg ha B
  filter_upwards [(Finset.eventually_all s).mpr fun j hj ↦ hlim.eventually_mem j (hs hj),
    (Metric.tendsto_nhds.mp (Λ.tendsto_minMaxValue_qHamiltonian hg ha B n)) ε hε] with k hk1 hk2
  have hcard : n < (Λ.finite_levelAdmissible B k).toFinset.card :=
    hns.trans_le (card_le_card fun j hj ↦ (Set.Finite.mem_toFinset _).mpr (hk1 j hj))
  refine ⟨hcard, ?_⟩
  rw [← minMaxValue_eq_eigenvalues (Λ.isSymmetric_qHamiltonian g a k B) _ hcard,
    Set.Finite.coe_toFinset]
  rwa [Real.dist_eq] at hk2

/-- **The ground states converge**, if the limit is nondegenerate (`μ₀ < μ₁` for the two lowest
min–max values of the Hamiltonian of `SU(2)` on the admissible labellings in `B`): there is a unit
vector `ψ` in `ℓ²` of the labellings, the unique ground state of the `SU(2)` Hamiltonian, that
vanishes outside the admissible labellings in `B` and satisfies the eigenvalue equation with the
eigenvalue `μ₀` there, such that all sequences `φ k` of normalized eigenvectors of the `SU(2)_k`
Hamiltonians for their lowest eigenvalue converge to `ψ` after multiplication by phases. -/
theorem exists_groundState_limit {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (B : Set (E → ℕ))
    (hgap : minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) 0 <
      minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) 1) :
    ∃ ψ : lp (fun _ : E → ℕ ↦ ℂ) 2, IsUniqueGroundState (Λ.hamiltonian g a) (B ∩ Λ.admissible) ψ ∧
      (∀ j ∉ B ∩ Λ.admissible, ψ j = 0) ∧
      (∀ j ∈ B ∩ Λ.admissible, ∀ F : Finset (E → ℕ), ↑F ⊆ B ∩ Λ.admissible →
        (∀ j' ∈ B ∩ Λ.admissible, Λ.hamiltonian g a (Finsupp.single j 1) j' ≠ 0 → j' ∈ F) →
        ∑ j' ∈ F, star (ψ j') * Λ.hamiltonian g a (Finsupp.single j 1) j' =
          minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) 0 * star (ψ j)) ∧
      ∀ φ : ∀ k, EuclideanSpace ℂ (Λ.finite_levelAdmissible B k).toFinset,
        (∀ᶠ k in atTop, ‖φ k‖ = 1) →
        (∀ᶠ k in atTop, compress _ (Λ.qHamiltonian g a k) (φ k) =
          (minMaxValue (Λ.qHamiltonian g a k) (B ∩ Λ.levelAdmissible k) 0 : ℂ) • φ k) →
        ∃ θ : ℕ → ℂ, (∀ k, ‖θ k‖ = 1) ∧
          Tendsto (fun k ↦ θ k • toL2 _ (φ k)) atTop (𝓝 ψ) := by
  have hlim := Λ.isConfiningLimit hg ha B
  have hb (n : ℕ) : BddBelow (minMaxBounds (Λ.hamiltonian g a) (B ∩ Λ.admissible) n) :=
    ⟨_, fun _ he ↦ hlim.neg_le_of_mem_limit he⟩
  have hne := minMaxBounds_zero_nonempty_of_lt hgap
  obtain ⟨ψ, hψ⟩ := exists_isUniqueGroundState (hb 0) (hb 1) hgap
  refine ⟨ψ, hψ, fun j hj ↦ hψ.apply_eq_zero hne hj, fun j hj F hF hcF ↦
    hψ.sum_eq (hb 0) hne (Λ.isHermitianKernel_hamiltonian g a) hj hF hcF, fun φ h1 h2 ↦ ?_⟩
  refine hlim.exists_phase_tendsto hψ hne (fun k ↦ (Set.Finite.coe_toFinset _).subset) h1 ?_
  filter_upwards [h1, h2] with k hk1 hk2
  rw [hk2, inner_smul_right, inner_self_eq_norm_sq_to_K, hk1]
  simp

end QDeformed.SpinNetworkLattice

end LGT
