/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.LocalGenerator
import LGTLean.Net.SpectralFlow.Shells
import LGTLean.Net.SpectralFlow.TailTransport
import LGTLean.Net.SpectralFlow.Truncation

/-!
# Locality of spectral flow on finite systems of polynomial growth

Write a finite-range Hamiltonian and its perturbation as one bounded term per site. For each
site truncate the Hamiltonian to concentric balls. The successive differences of the filtered
generators form a telescoping sum. Its weighted strength is bounded independently of volume,
so the exact transport has a stretched-exponential commutator bound for arbitrary initial
regions. The prefactor counts the sites of the *test*, with no dependence on the size of the
initial region, the dimension of the Hilbert space, or the number of levels in the band.

This belongs with the propagation estimates in QICLean once the interface with local nets
is settled.
-/

open Finset SpectralFilter LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {p m : ℕ} {s D M : ℝ}

/-- Decay rate before division by the filter index. -/
def rateBase (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ := spatialRate s (speed D m M) (1 / 2)

theorem rateBase_pos (hs : 0 < s) (D : ℝ) (m : ℕ) (hM : 0 ≤ M) : 0 < rateBase s D m M :=
  spatialRate_pos hs (speed_pos D m hM) (by norm_num)

/-- Decay rate of the spectral flow. -/
def rate (p : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ := rateBase s D m M / p

theorem rate_pos (hp : 1 ≤ p) (hs : 0 < s) (D : ℝ) (m : ℕ) (hM : 0 ≤ M) :
    0 < rate p s D m M :=
  div_pos (rateBase_pos hs D m hM) (by positivity)

theorem rate_le_rateBase (hp : 1 ≤ p) (hs : 0 < s) (D : ℝ) (m : ℕ) (hM : 0 ≤ M) :
    rate p s D m M ≤ rateBase s D m M :=
  div_le_self (rateBase_pos hs D m hM).le (by exact_mod_cast hp)

/-- A uniform bound for the coefficient of each shell. -/
def prefactor (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  M * timeScale s * (2 + shellConst D m M * Real.exp (1 / 2 / 2))

theorem prefactor_nonneg (hs : 0 < s) (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    0 ≤ prefactor s D m M := by
  have := timeScale_nonneg hs
  have := shellConst_nonneg hD m hM
  unfold prefactor
  positivity

/-- Strength of the spectral flow generator, independent of the index `p`. -/
def generatorStrength (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  totalStrength D m (prefactor s D m M) (rateBase s D m M) (kernelExponent 1)

variable {V A : Type*} [Fintype V] [CStarAlgebra A]
  {𝔄 : LocalNet ℂ V A} {g : Geometry V D m} {T B : V → A} {ρ : V → ℕ}

/-- The contribution of centre `x` and radius `r` to the generator. -/
def shell (p : ℕ) (s : ℝ) (g : Geometry V D m) (T B : V → A) : ℕ → V → A
  | 0, x => generator p s (cutoff g T x 0) (B x)
  | r + 1, x => generator p s (cutoff g T x (r + 1)) (B x) -
      generator p s (cutoff g T x r) (B x)

theorem sum_shell (p : ℕ) (s : ℝ) (g : Geometry V D m) (T B : V → A) (N : ℕ) (x : V) :
    ∑ r ∈ range (N + 1), shell p s g T B r x = generator p s (cutoff g T x N) (B x) := by
  induction N with
  | zero => simp [shell]
  | succ n ih => rw [sum_range_succ, ih, shell, add_sub_cancel]

theorem Geometry.exists_radius (g : Geometry V D m) : ∃ N, ∀ x, g.ball x N = univ := by
  refine ⟨univ.sup (fun x ↦ univ.sup (g.dist x)), fun x ↦ eq_univ_of_forall fun y ↦ ?_⟩
  exact g.mem_ball.2 ((le_sup (f := g.dist x) (mem_univ y)).trans (le_sup
    (f := fun u ↦ univ.sup (g.dist u)) (mem_univ x)))

namespace IsLocal

theorem generator_eq (h : IsLocal 𝔄 g M T) (hp : 1 ≤ p) (hs : 0 < s) (B : V → A)
    {N : ℕ} (hN : ∀ x, g.ball x N = univ) :
    generator p s (∑ x, T x) (∑ x, B x) =
      ∑ i : Fin (N + 1) × V, shell p s g T B i.1.val i.2 := by
  rw [generator_sum hp hs h.sum_selfAdjoint, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ shell p s g T B r x), sum_shell, cutoff, hN]

theorem shell_selfAdjoint (h : IsLocal 𝔄 g M T) (hB : IsLocal 𝔄 g M B)
    (p : ℕ) (s : ℝ) (r : ℕ) (x : V) : IsSelfAdjoint (shell p s g T B r x) := by
  have h1 (k) := generator_selfAdjoint p s (h.cutoff_selfAdjoint x k) (hB.selfAdjoint x)
  cases r with
  | zero => exact h1 0
  | succ r => exact (h1 _).sub (h1 _)

theorem norm_shell_le (h : IsLocal 𝔄 g M T) (hB : IsLocal 𝔄 g M B) (hp : 1 ≤ p)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (r : ℕ) (x : V) :
    ‖shell p s g T B r x‖ ≤ prefactor s D m M *
      shellBound (rate p s D m M) (kernelExponent p) (rateBase s D m M) (kernelExponent 1) r := by
  have ht := timeScale_nonneg hs
  have hc := shellConst_nonneg hD m hM
  cases r with
  | zero =>
    simp only [shellBound, Nat.cast_zero, Real.zero_rpow (kernelExponent_pos hp).ne',
      Real.zero_rpow (kernelExponent_pos le_rfl).ne', mul_zero, sub_zero,
      neg_zero, Real.exp_zero, mul_one, shell]
    refine (generator_norm_le hp hs (h.cutoff_selfAdjoint ..) _).trans ?_
    refine (mul_le_mul (moment_one_le hp hs) (hB.norm_le x) (norm_nonneg _)
      (by positivity)).trans ?_
    have h1 : 1 ≤ 2 + shellConst D m M * Real.exp (1 / 2 / 2) :=
      one_le_two.trans (le_add_of_nonneg_right (by positivity))
    unfold prefactor
    rw [mul_comm _ M]
    exact le_mul_of_one_le_right (by positivity) h1
  | succ r =>
    rw [shell, rate, rateBase, shellBound]
    refine (generator_sub_le hp hs (h.cutoff_selfAdjoint ..) (h.cutoff_selfAdjoint ..)
      (norm_nonneg _) hc (speed_pos D m hM) (by norm_num)
      (Nat.cast_nonneg (r + 1)) (h.flow_cutoff_sub_le hD hM (hB.mem x) r)).trans ?_
    unfold prefactor
    have := hB.norm_le x
    gcongr

variable [FiniteDimensional ℂ A]

theorem shell_mem (h : IsLocal 𝔄 g M T) (hB : IsLocal 𝔄 g M B)
    (hp : 1 ≤ p) (hs : 0 < s) (r : ℕ) (x : V) :
    shell p s g T B r x ∈ 𝔄.region (g.ball x (r + 1)) := by
  have h1 (k) : generator p s (cutoff g T x k) (B x) ∈ 𝔄.region (g.ball x (k + 1)) :=
    generator_mem hp hs (h.cutoff_selfAdjoint ..)
      (𝔄.region _).toSubmodule.isClosed_of_finiteDimensional (h.cutoff_mem ..)
      (𝔄.mem_region_of_subset (g.ball_mono x (Nat.succ_le_succ (Nat.zero_le k))) (hB.mem x))
  cases r with
  | zero => exact h1 _
  | succ r =>
    exact sub_mem (h1 _) (𝔄.mem_region_of_subset (g.ball_mono _ (Nat.le_succ _)) (h1 _))

/-- **Propagation by a single generator** with constants independent of system size. -/
theorem generator_hasTail (h : IsLocal 𝔄 g M T) (hB : IsLocal 𝔄 g M B)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (hρ : g.IsDistance ρ)
    {C : ℝ} {O : A} (hC : 0 ≤ C) (hO : HasTail 𝔄 (weight ρ (rate p s D m M) (kernelExponent p)) C O)
    (t : ℝ) :
    HasTail 𝔄 (weight ρ (rate p s D m M) (kernelExponent p))
      (Real.exp (2 * generatorStrength s D m M * |t|) * C)
      (flow (generator p s (∑ x, T x) (∑ x, B x)) t O) := by
  classical
  obtain ⟨N, hN⟩ := g.exists_radius
  rw [h.generator_eq hp hs B hN]
  exact hO.flow hC (weight_nonneg _ _ _) (hρ.hasStrength_shells hD (prefactor_nonneg hs hD m hM)
    (rate_pos hp hs D m hM) (kernelExponent_pos hp) (kernelExponent_le_one p)
    (rate_le_rateBase hp hs D m hM) (kernelExponent_pos le_rfl) (N + 1)
    (h.norm_shell_le hB hp hs hD hM)) (fun _ ↦ h.shell_selfAdjoint hB ..)
    (fun _ ↦ h.shell_mem hB hp hs ..) t

end IsLocal

/-- A local decomposition with the given uniform bound. -/
def HasTerms (𝔄 : LocalNet ℂ V A) (g : Geometry V D m) (M : ℝ) (H : A) : Prop :=
  ∃ T, IsLocal 𝔄 g M T ∧ H = ∑ x, T x

theorem HasTerms.selfAdjoint {H : A} (h : HasTerms 𝔄 g M H) : IsSelfAdjoint H := by
  obtain ⟨T, hT, rfl⟩ := h
  exact hT.sum_selfAdjoint

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {ℬ : LocalNet ℂ V (Matrix n n ℂ)} {H : ℝ → Matrix n n ℂ} {F U O X : Matrix n n ℂ}

theorem IsTransport.hasTail_of_local (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian) (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms ℬ g M (H t))
    (hF : HasTerms ℬ g M F) (hρ : g.IsDistance ρ) {R : Finset V} (hρR : ∀ x ∈ R, ρ x = 0)
    (hO : O ∈ ℬ.region R) :
    HasTail ℬ (weight ρ (rate p s D m M) (kernelExponent p))
      (Real.exp (2 * generatorStrength s D m M) * (2 * ‖O‖)) (star U * O * U) := by
  refine hU.hasTail hH hF.selfAdjoint ?_ (by positivity)
    (hasTail_of_mem (weight_nonneg _ _ _) (fun x hx ↦ ?_) hO)
  · intro t ht C Y hC hY u
    obtain ⟨T, hT', he⟩ := hT t ht
    obtain ⟨B, hB, he'⟩ := hF
    dsimp only
    rw [he, he']
    exact hT'.generator_hasTail hB hp hs hD hM hρ hC hY u
  · simp [weight, hρR x hx, Real.zero_rpow (kernelExponent_pos hp).ne']

/-- **Locality of spectral flow** on finite systems of polynomial growth. The observable may have
arbitrarily large support. Only the number of test sites `Z.card` appears, and no dimension
factor is paid for the algebra on either region. The spectral hypotheses needed to transport
a band are separate, in `IsTransport.mapsTo`. -/
theorem IsTransport.norm_lie_le (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian) (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms ℬ g M (H t))
    (hF : HasTerms ℬ g M F) (hρ : g.IsDistance ρ) {R Z : Finset V}
    (hρR : ∀ x ∈ R, ρ x = 0) {d : ℝ} (hd : 0 ≤ d) (hρZ : ∀ x ∈ Z, d ≤ ρ x)
    (hO : O ∈ ℬ.region R) (hX : X ∈ ℬ.region Z) :
    ‖⁅X, star U * O * U⁆‖ ≤ 2 * Real.exp (2 * generatorStrength s D m M) *
      Z.card * Real.exp (-(rate p s D m M * d ^ kernelExponent p)) * ‖O‖ * ‖X‖ := by
  have h1 := hU.hasTail_of_local hp hs hD hM hH hT hF hρ hρR hO Z X hX
  have h2 : ∑ x ∈ Z, weight ρ (rate p s D m M) (kernelExponent p) x ≤
      Z.card * Real.exp (-(rate p s D m M * d ^ kernelExponent p)) := by
    refine sum_le_of_card_le le_rfl (Real.exp_pos _).le fun x hx ↦ ?_
    rw [weight, neg_mul, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd (hρZ x hx)
      (kernelExponent_pos hp).le) (rate_pos hp hs D m hM).le
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

end Matrix

end ManyBody.SpectralFlow

end
