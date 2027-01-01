/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.QuasiAdiabatic.BallRegion
import LGTLean.Reduction.QuasiAdiabatic.Filter

/-!
# The locality of the quasi-adiabatic generator

Let `H(s) = Σ_v D_v + s Σ_k h_k`, where `D_v` acts on the site `v` and **has any norm**, and `h_k`
acts on the support `S(k)` and has a norm of at most `J`. The generator of the quasi-adiabatic flow
is the sum of the generators `K_k(s)` of the terms `h_k`
(`ManyBody.LocalNet.Interaction.termGenerator`).

* `ManyBody.LocalNet.Interaction.norm_conjEvolution_sub_ball_le` — the evolution of a local element
  depends only weakly on the terms far away. The on-site terms do not enter the bound.
* `ManyBody.LocalNet.Interaction.norm_termGenerator_sub_localGenerator_le` — `K_k(s)` is close to
  the generator with the terms that are reached from `S(k)` in fewer than `R` steps, which is
  localized in the region of these terms (`ManyBody.LocalNet.Interaction.localGenerator_mem`).
* `ManyBody.LocalNet.Interaction.commute_localGenerator` — what commutes with every `D_v` and `h_k`,
  for instance a gauge transformation, commutes with the local generators.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

/-! ### The generator in a closed subalgebra -/

theorem isSelfAdjoint_ofReal_smul {A : 𝒜} (hA : IsSelfAdjoint A) (s : ℝ) :
    IsSelfAdjoint ((s : ℂ) • A) := by
  rw [IsSelfAdjoint, star_smul, hA.star_eq, Complex.star_def, Complex.conj_ofReal]

theorem quasiAdiabaticGenerator_mem {T : Subalgebra ℂ 𝒜} (hT : IsClosed (T : Set 𝒜)) {H V : 𝒜}
    (hHs : IsSelfAdjoint H) (hH : H ∈ T) (hV : V ∈ T) (σ : ℝ≥0) :
    quasiAdiabaticGenerator σ H V ∈ T := by
  have hc : Convex ℝ (T : Set 𝒜) := (T.toSubmodule.restrictScalars ℝ).convex
  have h1 : ∀ x, evolutionIntegral H V x ∈ T := fun x ↦ by
    have h2 : ∫ t in Set.Ioc (0 : ℝ) 1, conjEvolution H (x * t) V ∈ (T : Set 𝒜) := by
      have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
      refine hc.integral_mem hT (.of_forall fun t ↦ conjEvolution_mem hT hH hV _) ?_
      exact ((continuous_conjEvolution H V).comp (continuous_const_mul x)).integrableOn_Ioc
    rw [← intervalIntegral.integral_of_le zero_le_one] at h2
    have h3 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun t ↦ conjEvolution H t V) x
    rw [mul_zero, mul_one] at h3
    rw [evolutionIntegral, ← h3]
    exact (T.toSubmodule.restrictScalars ℝ).smul_mem x h2
  exact hc.integral_mem hT (.of_forall h1) (integrable_evolutionIntegral hHs V _)

namespace LocalNet

variable {V K : Type*} [DecidableEq V] [DecidableEq K] {S : K → Finset V}

/-! ### The evolution under the terms close to a region -/

variable [Fintype V] [Fintype K] {𝔄 : LocalNet ℂ V 𝒜} {D : V → 𝒜} {Y : Finset V} {B : 𝒜}

namespace Interaction

/-- **The terms far away do not matter.** Let `H = Σ_v D_v + Σ_k h_k` with self-adjoint terms, `D_v`
localized at `v` and `h_k` in `S(k)`, and let `v` be at least the sum of `‖h_k‖` over the terms that
meet a given one. For `B` localized in `Y` the evolution under `H` differs from the evolution under
the `h_k` reached from `Y` in fewer than `R` steps and the `D_v` of the sites of these terms and of
`Y` by at most `2 ‖B‖ N (2 v)^R |t|^(R+1) / (R+1)!`, `N` the sum of the norms of the terms reached
in `R` steps. The norms of the `D_v` do not enter. -/
theorem norm_conjEvolution_sub_ball_le (Φ : 𝔄.Interaction S) (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hD : ∀ v, D v ∈ 𝔄.region {v}) (hDs : ∀ v, IsSelfAdjoint (D v)) {v : ℝ}
    (hv : ∀ j, ∑ k ∈ near S j, ‖Φ.term k‖ ≤ v) (hv0 : 0 ≤ v) (hB : B ∈ 𝔄.region Y) (R : ℕ) (t : ℝ) :
    ‖conjEvolution (∑ v, D v + Φ.hamiltonian) t B -
        conjEvolution (∑ v ∈ ballRegion S Y R, D v + Φ.hamiltonianOn (ball S Y R)) t B‖ ≤
      2 * ‖B‖ * (∑ k ∈ reach S Y R, ‖Φ.term k‖) *
        ((2 * v) ^ R * |t| ^ (R + 1) / (R + 1).factorial) := by
  set Z := ballRegion S Y R with hZ
  set F' := univ.filter fun k ↦ depth S Y (R + 1) k ≠ R with hF'
  have hDa : ∀ F : Finset V, IsSelfAdjoint (∑ v ∈ F, D v) := fun F ↦
    isSelfAdjoint_sum _ fun v _ ↦ hDs v
  have hball : ∀ {k}, k ∈ ball S Y R → depth S Y (R + 1) k < R := fun hk ↦
    (mem_ball.1 hk).elim fun r h ↦ (depth_le_of_mem h.2).trans_lt h.1
  -- the terms at the distance `R` are removed first
  have h1 := norm_conjEvolution_sub_conjEvolution_le (H := ∑ v, D v + Φ.hamiltonianOn F')
    ((hDa _).add (isSelfAdjoint_hamiltonianOn hΦ F')) (∑ v, D v + Φ.hamiltonian) B
    (c := (∑ k ∈ reach S Y R, ‖Φ.term k‖) * (2 * ‖B‖ * ((2 * v) ^ R / R.factorial))) (n := R)
    (fun s ↦ by
      have h2 : ∑ v, D v + Φ.hamiltonian - (∑ v, D v + Φ.hamiltonianOn F') =
          ∑ k with depth S Y (R + 1) k = R, Φ.term k := by
        rw [add_sub_add_left_eq_sub, sub_eq_iff_eq_add]
        exact (sum_filter_add_sum_filter_not univ _ _).symm
      rw [h2, lie_sum_left]
      calc _ ≤ ∑ k with depth S Y (R + 1) k = R,
            ‖Φ.term k‖ * (2 * ‖B‖ * ((2 * v * |s|) ^ R / R.factorial)) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
            have h3 := Φ.norm_lie_conjEvolution_le hΦ hD hDs hv (Φ.mem k) hB (R + 1) s
            rw [(mem_filter.1 hk).2] at h3
            exact h3.trans (le_of_eq (by ring))
        _ ≤ ∑ k ∈ reach S Y R, ‖Φ.term k‖ * (2 * ‖B‖ * ((2 * v * |s|) ^ R / R.factorial)) := by
            refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ by positivity
            have h3 := (mem_filter.1 hk).2
            have h4 := mem_reach_depth (S := S) (Y := Y) (R := R + 1) (k := k) (by omega)
            rwa [h3] at h4
        _ = _ := by
            rw [← sum_mul, mul_pow]
            ring) t
  -- the terms further away and the on-site terms outside the ball do not act
  have h2 : conjEvolution (∑ v, D v + Φ.hamiltonianOn F') t B =
      conjEvolution (∑ v ∈ Z, D v + Φ.hamiltonianOn (ball S Y R)) t B := by
    have hsub : ball S Y R ⊆ F' := fun k hk ↦ mem_filter.2 ⟨mem_univ k, (hball hk).ne⟩
    have h3 : ∑ v, D v + Φ.hamiltonianOn F' = ∑ v ∈ Z, D v + Φ.hamiltonianOn (ball S Y R) +
        (∑ v ∈ Zᶜ, D v + ∑ k ∈ F' \ ball S Y R, Φ.term k) := by
      rw [hamiltonianOn, hamiltonianOn, ← sum_sdiff hsub, ← sum_add_sum_compl Z]
      abel
    have hZc : Disjoint Zᶜ Z := disjoint_compl_left
    have h4 : ∀ {A : 𝒜}, A ∈ 𝔄.region Z →
        Commute (∑ v ∈ Zᶜ, D v + ∑ k ∈ F' \ ball S Y R, Φ.term k) A := fun hA ↦ by
      refine Commute.add_left (𝔄.commute_of_disjoint hZc (sum_mem fun v hv ↦
        𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (hD v)) hA)
          (Commute.sum_left _ _ _ fun k hk ↦ ?_)
      obtain ⟨hk1, hk2⟩ := mem_sdiff.1 hk
      refine 𝔄.commute_of_disjoint (disjoint_ballRegion ?_) (Φ.mem k) hA
      have h5 := (mem_filter.1 hk1).2
      by_contra h6
      have h7 := mem_reach_depth (S := S) (Y := Y) (R := R + 1) (k := k) (by omega)
      exact hk2 (mem_ball.2 ⟨_, by omega, h7⟩)
    rw [h3]
    refine conjEvolution_add_eq (fun s ↦ commute_conjEvolution_of_commute (h4 (add_mem
      (sum_mem fun v hv ↦ 𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (hD v))
      (sum_mem fun k hk ↦ 𝔄.mem_region_of_subset (support_subset_ballRegion hk) (Φ.mem k))))
        (h4 (𝔄.mem_region_of_subset (subset_ballRegion Y R) hB)) s) t
  rw [← h2]
  refine h1.trans (le_of_eq ?_)
  rw [Nat.factorial_succ]
  have h3 : ((R : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (R.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-! ### A path in the strength of the interaction -/

variable (D) in
/-- **The path of Hamiltonians** `H(s) = Σ_v D_v + s Σ_k h_k`. -/
def pathHamiltonian (Φ : 𝔄.Interaction S) (s : ℝ) : 𝒜 :=
  ∑ v, D v + (s : ℂ) • Φ.hamiltonian

variable (D) in
/-- **The path of Hamiltonians of a ball**: the terms of `H(s)` that are reached from `Y` in fewer
than `R` steps, and the on-site terms of their sites and of `Y`. -/
def ballHamiltonian (Φ : 𝔄.Interaction S) (Y : Finset V) (R : ℕ) (s : ℝ) : 𝒜 :=
  ∑ v ∈ ballRegion S Y R, D v + (s : ℂ) • Φ.hamiltonianOn (ball S Y R)

variable (D) in
/-- **The generator of the term `h_k`**, `K_k(s) = ∫ dγ(x) ∫_0^x dt e^{itH(s)} h_k e^{-itH(s)}`. The
sum over `k` is the generator of the quasi-adiabatic flow along `H(s)`. -/
def termGenerator (Φ : 𝔄.Interaction S) (σ : ℝ≥0) (k : K) (s : ℝ) : 𝒜 :=
  quasiAdiabaticGenerator σ (Φ.pathHamiltonian D s) (Φ.term k)

variable (D) in
/-- **The local generator of the term `h_k`**: the generator with the terms of `H(s)` that are
reached from the support of `h_k` in fewer than `R` steps. -/
def localGenerator (Φ : 𝔄.Interaction S) (σ : ℝ≥0) (R : ℕ) (k : K) (s : ℝ) : 𝒜 :=
  quasiAdiabaticGenerator σ (Φ.ballHamiltonian D (S k) R s) (Φ.term k)

variable {Φ : 𝔄.Interaction S} {n q : ℕ} {J : ℝ} {σ : ℝ≥0}

omit [DecidableEq V] [DecidableEq K] in
theorem isSelfAdjoint_pathHamiltonian (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hDs : ∀ v, IsSelfAdjoint (D v)) (s : ℝ) : IsSelfAdjoint (Φ.pathHamiltonian D s) := by
  exact (isSelfAdjoint_sum _ fun v _ ↦ hDs v).add
    (isSelfAdjoint_ofReal_smul (isSelfAdjoint_sum _ fun k _ ↦ hΦ k) s)

omit [Fintype V] in
theorem isSelfAdjoint_ballHamiltonian (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hDs : ∀ v, IsSelfAdjoint (D v)) (Y : Finset V) (R : ℕ) (s : ℝ) :
    IsSelfAdjoint (Φ.ballHamiltonian D Y R s) := by
  exact (isSelfAdjoint_sum _ fun v _ ↦ hDs v).add
    (isSelfAdjoint_ofReal_smul (isSelfAdjoint_hamiltonianOn hΦ _) s)

omit [Fintype V] in
theorem ballHamiltonian_mem (hD : ∀ v, D v ∈ 𝔄.region {v}) (Y : Finset V) (R : ℕ) (s : ℝ) :
    Φ.ballHamiltonian D Y R s ∈ 𝔄.region (ballRegion S Y R) :=
  add_mem (sum_mem fun v hv ↦ 𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (hD v))
    (Subalgebra.smul_mem _ (sum_mem fun k hk ↦
      𝔄.mem_region_of_subset (support_subset_ballRegion hk) (Φ.mem k)) _)

omit [Fintype V] in
/-- **The local generator is localized** in the region reached from the support of `h_k` in fewer
than `R` steps. -/
theorem localGenerator_mem (hΦ : ∀ k, IsSelfAdjoint (Φ.term k)) (hD : ∀ v, D v ∈ 𝔄.region {v})
    (hDs : ∀ v, IsSelfAdjoint (D v)) (hcl : ∀ Y, IsClosed (𝔄.region Y : Set 𝒜)) (σ : ℝ≥0) (R : ℕ)
    (k : K) (s : ℝ) : Φ.localGenerator D σ R k s ∈ 𝔄.region (ballRegion S (S k) R) :=
  quasiAdiabaticGenerator_mem (hcl _) (isSelfAdjoint_ballHamiltonian hΦ hDs _ R s)
    (ballHamiltonian_mem hD _ R s) (𝔄.mem_region_of_subset (subset_ballRegion _ R) (Φ.mem k)) σ

omit [Fintype V] in
theorem isSelfAdjoint_localGenerator (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hDs : ∀ v, IsSelfAdjoint (D v)) (σ : ℝ≥0) (R : ℕ) (k : K) (s : ℝ) :
    IsSelfAdjoint (Φ.localGenerator D σ R k s) :=
  isSelfAdjoint_quasiAdiabaticGenerator σ (isSelfAdjoint_ballHamiltonian hΦ hDs _ R s) (hΦ k)

omit [DecidableEq V] [DecidableEq K] in
theorem isSelfAdjoint_termGenerator (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hDs : ∀ v, IsSelfAdjoint (D v)) (σ : ℝ≥0) (k : K) (s : ℝ) :
    IsSelfAdjoint (Φ.termGenerator D σ k s) :=
  isSelfAdjoint_quasiAdiabaticGenerator σ (isSelfAdjoint_pathHamiltonian hΦ hDs s) (hΦ k)

omit [Fintype V] in
theorem norm_localGenerator_le (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hDs : ∀ v, IsSelfAdjoint (D v)) (σ : ℝ≥0) (R : ℕ) (k : K) (s : ℝ) :
    ‖Φ.localGenerator D σ R k s‖ ≤ σ * ‖Φ.term k‖ :=
  norm_quasiAdiabaticGenerator_le σ (isSelfAdjoint_ballHamiltonian hΦ hDs _ R s) _

omit [DecidableEq V] [DecidableEq K] in
theorem norm_termGenerator_le (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hDs : ∀ v, IsSelfAdjoint (D v)) (σ : ℝ≥0) (k : K) (s : ℝ) :
    ‖Φ.termGenerator D σ k s‖ ≤ σ * ‖Φ.term k‖ :=
  norm_quasiAdiabaticGenerator_le σ (isSelfAdjoint_pathHamiltonian hΦ hDs s) _

omit [Fintype V] in
/-- **The symmetries of the local generators**: an element that commutes with every term of the
Hamiltonian commutes with them. -/
theorem commute_localGenerator (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hDs : ∀ v, IsSelfAdjoint (D v)) (hBD : ∀ v, Commute B (D v)) (hBΦ : ∀ k, Commute B (Φ.term k))
    (σ : ℝ≥0) (R : ℕ) (k : K) (s : ℝ) : Commute B (Φ.localGenerator D σ R k s) :=
  commute_quasiAdiabaticGenerator σ (isSelfAdjoint_ballHamiltonian hΦ hDs _ R s)
    ((Commute.sum_right _ _ _ fun v _ ↦ hBD v).add_right
      ((Commute.sum_right _ _ _ fun k _ ↦ hBΦ k).smul_right _)) (hBΦ k)

omit [DecidableEq V] [DecidableEq K] in
theorem commute_termGenerator (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hDs : ∀ v, IsSelfAdjoint (D v)) (hBD : ∀ v, Commute B (D v)) (hBΦ : ∀ k, Commute B (Φ.term k))
    (σ : ℝ≥0) (k : K) (s : ℝ) : Commute B (Φ.termGenerator D σ k s) :=
  commute_quasiAdiabaticGenerator σ (isSelfAdjoint_pathHamiltonian hΦ hDs s)
    ((Commute.sum_right _ _ _ fun v _ ↦ hBD v).add_right
      ((Commute.sum_right _ _ _ fun k _ ↦ hBΦ k).smul_right _)) (hBΦ k)

/-- The interaction with the terms `s h_k`. -/
private def scaled (Φ : 𝔄.Interaction S) (s : ℝ) : 𝔄.Interaction S where
  term k := (s : ℂ) • Φ.term k
  mem k := Subalgebra.smul_mem _ (Φ.mem k) _

/-- **The generator of a term is quasi-local.** Let `‖h_k‖ ≤ J`, let every support have at most `q`
sites and every site belong to at most `n` supports, and let `b = q n`. For `0 ≤ s ≤ 1` and every
`y > 0` the generator `K_k(s)` differs from the local generator, an element of the region reached
from the support of `h_k` in fewer than `R` steps, by at most

`4 b J² / y² (2 b² J / y)^R e^{y² σ² / 2}`.

The norms of the `D_v` and the number of sites do not enter. With `y ∼ √R / σ` the bound decays
faster than any exponential of `R`. -/
theorem norm_termGenerator_sub_localGenerator_le (hΦ : Φ.IsUniform n q J)
    (hD : ∀ v, D v ∈ 𝔄.region {v}) (hDs : ∀ v, IsSelfAdjoint (D v)) (σ : ℝ≥0) (R : ℕ) (k : K)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    ‖Φ.termGenerator D σ k s - Φ.localGenerator D σ R k s‖ ≤
      4 * (q * n) * J ^ 2 / y ^ 2 * (2 * (q * n) ^ 2 * J / y) ^ R *
        Real.exp ((y * σ) ^ 2 / 2) := by
  have hJ := hΦ.bound_nonneg
  have hΦs := hΦ.isSelfAdjoint_term
  have hterm : ∀ k, ‖(scaled Φ s).term k‖ ≤ ‖Φ.term k‖ := fun k ↦ by
    change ‖(s : ℂ) • Φ.term k‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  set v : ℝ := q * n * J with hv
  have hv0 : 0 ≤ v := by positivity
  have h1 := norm_quasiAdiabaticGenerator_sub_le_moment (σ := σ)
    (isSelfAdjoint_ballHamiltonian hΦs hDs (S k) R s) (isSelfAdjoint_pathHamiltonian hΦs hDs s)
    (Φ.term k) (c := 2 * J * (q * n * (q * n) ^ R * J) * ((2 * v) ^ R / (R + 1).factorial))
    (n := R + 1) (fun t ↦ by
      have h2 := (scaled Φ s).norm_conjEvolution_sub_ball_le (D := D) (Y := S k) (B := Φ.term k)
        (v := v) (fun k ↦ isSelfAdjoint_ofReal_smul (hΦs k) s) hD hDs
        (fun j ↦ (sum_le_sum fun k _ ↦ hterm k).trans (hΦ.sum_near_le j)) hv0 (Φ.mem k) R t
      have h3 : (scaled Φ s).hamiltonian = (s : ℂ) • Φ.hamiltonian := (smul_sum ..).symm
      have h4 : (scaled Φ s).hamiltonianOn (ball S (S k) R) =
          (s : ℂ) • Φ.hamiltonianOn (ball S (S k) R) := (smul_sum ..).symm
      rw [h3, h4] at h2
      have h5 : ∑ j ∈ reach S (S k) R, ‖(scaled Φ s).term j‖ ≤ q * n * (q * n) ^ R * J := by
        refine (sum_le_sum fun j _ ↦ hterm j).trans ((hΦ.sum_reach_le (S k) R).trans ?_)
        have : ((S k).card : ℝ) ≤ q := by exact_mod_cast hΦ.card_le k
        gcongr
      refine h2.trans ?_
      calc _ ≤ 2 * J * (q * n * (q * n) ^ R * J) *
            ((2 * v) ^ R * |t| ^ (R + 1) / (R + 1).factorial) := by
            have := hΦ.norm_term_le k
            gcongr
        _ = _ := by ring)
  refine h1.trans ?_
  have h6 := integral_pow_abs_gaussianReal_le σ hy.le (one_pos) (R + 2)
  set M := ∫ x, |x| ^ (R + 2) ∂gaussianReal 0 (σ ^ 2)
  rw [one_pow, mul_one, div_one] at h6
  have h7 : 2 * J * (q * n * (q * n) ^ R * J) * ((2 * v) ^ R / (R + 1).factorial) *
      (M / ((R + 1 : ℕ) + 1)) =
      2 * J ^ 2 * (q * n) / y ^ 2 * (2 * (q * n) ^ 2 * J / y) ^ R *
        (y ^ (R + 2) * M / (R + 2).factorial) := by
    rw [Nat.factorial_succ (R + 1), div_pow, hv]
    have h8 : ((R : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h9 : ((R + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [h7]
  calc _ ≤ 2 * J ^ 2 * (q * n) / y ^ 2 * (2 * (q * n) ^ 2 * J / y) ^ R *
        (2 * Real.exp ((y * σ) ^ 2 / 2)) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

end Interaction

end LocalNet

end ManyBody
