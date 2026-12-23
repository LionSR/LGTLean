/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SignFourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QICLean.Analysis.FixedPoint.CompactConvexFixedPoint

/-!
# The gap of independent spins in a transverse field with a small diagonal term

On the functions of finitely many signs `g : E → {±1}` consider the Hamiltonian
`H = κ Σ_e (1 - X_e) - V`, where `X_e` flips the sign `e` and `V` is a function of the signs. At
`V = 0` the spins are independent, the ground state is the constant function and the monomial
`χ_X = Π_{e ∈ X} g_e` has energy `2κ |X|`. This file proves that the ground state stays unique and
the gap stays open when `V` is small in the sum of its Fourier coefficients through one spin,
`Σ_{X ∋ a} |V̂(X)| ≤ B` for every `a`. The bound does not involve the number of spins.

The Hamiltonian may be restricted to the functions invariant under a set `K` of translations of
the signs, such as gauge transformations. If every nonempty `X` with `χ_X = 1` on `K` has at least
`m` elements, the unperturbed gap in this subspace is `2κ m`. For `0 ≤ t < 1` with
`B (2 + t) ≤ 2 m κ t (1 - t)` the gap of `H` in the subspace is at least `2 m κ (1 - t)`
(`ManyBody.exists_ground_fieldHamiltonian`).

## The proof

The proof is that of Kirkwood and Thomas, *Expansions and phase transitions for the ground state
of quantum Ising lattice systems*, Comm. Math. Phys. 88 (1983) 569, in the form of Datta and
Kennedy, *Expansions for one quasiparticle states in spin 1/2 systems*, J. Stat. Phys. 108 (2002)
373, arXiv:cond-mat/0104199. Write the ground state as `e^φ` with `φ = Σ_X J(X) χ_X`, and let
`δ_e φ` be the change of `φ` under the flip of `e`, which has the coefficients `-2 J(X)` on the
sets `X ∋ e`. Then `e^φ` is an eigenfunction exactly when, for `X ≠ ∅`,
`2κ |X| J(X) = V̂(X) + κ Σ_e (e^{δ_e φ} - 1 - δ_e φ)^(X)`.
The right side maps the set `Σ_{X ∋ a} |X| |J(X)| ≤ N` into itself for `e^{2N/m} = 1 + t`: the
factor `|X|` on the left pays for the sum over `e`, by
`Σ_e Σ_{X ∋ a, e} 2 |J(X)| = 2 Σ_{X ∋ a} |X| |J(X)|`. Brouwer's theorem gives a solution; its
uniqueness is not needed. If now `H f = μ f`, the function `h = f e^{-φ}` satisfies
`(μ - E₀) h = -κ Σ_e e^{δ_e φ} δ_e h`, and `‖e^{δ_e φ} - 1‖ ≤ t` in the sum of the Fourier
coefficients makes the difference from `-κ Σ_e δ_e h`, whose coefficients are `2κ |X| ĥ(X)`, a
relatively bounded perturbation with relative bound `t`.

The general theorem on relatively bounded perturbations of gapped classical systems is that of
D. A. Yarotsky, *Ground states in relatively bounded quantum perturbations of classical lattice
systems*, arXiv:math-ph/0412040. The theorem here is not a formalization of it: the unperturbed
system is the one of independent spins and the perturbation is diagonal in the basis of the signs,
which allows the short proof above and explicit constants.

The file mentions no gauge theory and belongs in QICLean, with
`LGTLean/Reduction/SignFourier.lean`; it is stated here while its interface is unsettled.

## Main definitions

* `ManyBody.HasGroundStateGap` — a unique ground state in a subspace, with a lower bound on the
  gap.
* `ManyBody.fieldHamiltonian` — `κ Σ_e (1 - X_e) - V` on the functions of the signs.

## Main results

* `ManyBody.exists_log_ground` — the logarithm of the ground state, with its bound.
* `ManyBody.exists_ground_fieldHamiltonian` — the unique ground state and the gap, uniformly in the
  number of spins.
* `ManyBody.exists_real_ground_fieldHamiltonian` — for real `V` all energies are real.
-/

open Finset

noncomputable section

namespace ManyBody

/-- **A unique ground state in an invariant subspace, with a gap at least `δ`**: the operator `H`
has a nonzero eigenvector `Ω` in the subspace `W`, with a real eigenvalue `E₀`, and every nonzero
eigenvector of `H` in `W` is a multiple of `Ω`, with the eigenvalue `E₀`, or has a real eigenvalue
at least `E₀ + δ`. For `δ > 0` and `H` diagonalizable on `W`, as for a Hermitian Hamiltonian, this
is the statement that the lowest level of `H` on `W` is simple and is separated from the others by
at least `δ`. -/
def HasGroundStateGap {M : Type*} [AddCommGroup M] [Module ℂ M] (H : Module.End ℂ M)
    (W : Submodule ℂ M) (δ : ℝ) : Prop :=
  ∃ E₀ : ℝ, ∃ Ω ∈ W, Ω ≠ 0 ∧ H Ω = (E₀ : ℂ) • Ω ∧
    ∀ ψ ∈ W, ψ ≠ 0 → ∀ μ : ℂ, H ψ = μ • ψ →
      ((∃ c : ℂ, ψ = c • Ω) ∧ μ = E₀) ∨ ∃ r : ℝ, μ = r ∧ E₀ + δ ≤ r

variable {E : Type*} [DecidableEq E]

/-- The change of `F` when the sign `e` is flipped. -/
def flipSub (e : E) (F : (E → ℤˣ) → ℂ) (g : E → ℤˣ) : ℂ :=
  F (g * Pi.mulSingle e (-1)) - F g

variable [Fintype E]

/-- **The Hamiltonian** `κ Σ_e (1 - X_e) - V` on the functions of the signs. -/
def fieldHamiltonian (κ : ℝ) (V : (E → ℤˣ) → ℂ) : Module.End ℂ ((E → ℤˣ) → ℂ) where
  toFun f g := κ * ∑ e, (f g - f (g * Pi.mulSingle e (-1))) - V g * f g
  map_add' f f' := by
    funext g
    simp only [Pi.add_apply, add_sub_add_comm, sum_add_distrib]
    ring
  map_smul' c f := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sub, ← mul_sum]
    ring

theorem fieldHamiltonian_apply (κ : ℝ) (V f : (E → ℤˣ) → ℂ) (g : E → ℤˣ) :
    fieldHamiltonian κ V f g = κ * ∑ e, (f g - f (g * Pi.mulSingle e (-1))) - V g * f g :=
  rfl

theorem signCoeff_flipSub (e : E) (F : (E → ℤˣ) → ℂ) (X : Finset E) :
    signCoeff (flipSub e F) X = if e ∈ X then -2 * signCoeff F X else 0 :=
  signCoeff_flip_sub F e X

theorem signNorm_univ_flipSub (e : E) (F : (E → ℤˣ) → ℂ) :
    signNorm univ (flipSub e F) = 2 * signNorm {X | e ∈ X} F := by
  rw [signNorm, signNorm, sum_filter, mul_sum]
  refine sum_congr rfl fun X _ ↦ ?_
  rw [signCoeff_flipSub]
  split_ifs <;> simp

/-- **The sum over the flipped sign**: `Σ_e Σ_{X ∋ a, e} 2 |F̂(X)| = 2 Σ_{X ∋ a} |X| |F̂(X)|`, for
any family of subsets. -/
theorem sum_signNorm_flipSub (S : Finset (Finset E)) (F : (E → ℤˣ) → ℂ) :
    ∑ e, signNorm S (flipSub e F) = 2 * ∑ X ∈ S, #X * ‖signCoeff F X‖ := by
  simp only [signNorm]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun X _ ↦ ?_
  simp_rw [signCoeff_flipSub, apply_ite norm, norm_zero, norm_mul]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  simp
  ring

/-- `Σ_e δ_e F` has the coefficients `-2 |X| F̂(X)`. -/
theorem signCoeff_sum_flipSub (F : (E → ℤˣ) → ℂ) (X : Finset E) :
    ∑ e, signCoeff (flipSub e F) X = -2 * #X * signCoeff F X := by
  simp_rw [signCoeff_flipSub]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

section Log

variable (κ : ℝ) (V : (E → ℤˣ) → ℂ)

/-- The function `Σ_X J(X) χ_X`. -/
def signSum (J : Finset E → ℂ) (g : E → ℤˣ) : ℂ :=
  ∑ X, J X * signMonomial X g

theorem signCoeff_signSum (J : Finset E → ℂ) : signCoeff (signSum J) = J :=
  signCoeff_sum J

/-- The nonlinear part `e^{δ_e φ} - 1 - δ_e φ` of the equation for the logarithm `φ` of the ground
state. -/
def expRemainder (φ : (E → ℤˣ) → ℂ) (e : E) (g : E → ℤˣ) : ℂ :=
  Complex.exp (flipSub e φ g) - 1 - flipSub e φ g

/-- The map whose fixed points are the coefficients of the logarithm of a ground state. -/
def logMap (J : Finset E → ℂ) (X : Finset E) : ℂ :=
  if X = ∅ then 0 else
    (2 * κ * #X : ℂ)⁻¹ * (signCoeff V X + κ * ∑ e, signCoeff (expRemainder (signSum J) e) X)

theorem continuous_logMap : Continuous (logMap κ V) := by
  refine continuous_pi fun X ↦ ?_
  unfold logMap
  split_ifs
  · exact continuous_const
  have h : ∀ e, Continuous fun J : Finset E → ℂ ↦ expRemainder (signSum J) e := fun e ↦ by
    refine continuous_pi fun g ↦ ?_
    unfold expRemainder flipSub signSum
    fun_prop
  have h' := fun e ↦ (continuous_signCoeff_apply (E := E) X).comp (h e)
  simp only [Function.comp_def] at h'
  fun_prop

variable {κ V} {m : ℕ} {B t : ℝ} {K : Set (E → ℤˣ)}

omit [Fintype E] in
theorem flipSub_translate {φ : (E → ℤˣ) → ℂ} {h : E → ℤˣ} (hφ : ∀ g, φ (g * h) = φ g) (e : E)
    (g : E → ℤˣ) : flipSub e φ (g * h) = flipSub e φ g := by
  rw [flipSub, flipSub, hφ, mul_right_comm, hφ]

/-- **The logarithm of the ground state** (Kirkwood and Thomas). Let `V` be invariant under the
translations `K`, let every nonempty `X` with `χ_X = 1` on `K` have at least `m` elements, let
`Σ_{X ∋ a} |V̂(X)| ≤ B` for every `a`, and let `B ≤ m κ log(1 + t) (1 - t)`. There is a function
`φ`, invariant under `K`, with `κ Σ_e (e^{δ_e φ} - 1) + V` constant and with
`‖δ_e φ‖ ≤ log (1 + t)` for every `e` in the sum of the Fourier coefficients. -/
theorem exists_log_ground (hκ : 0 < κ) (hm : 0 < m)
    (hK : ∀ X : Finset E, X ≠ ∅ → (∀ h ∈ K, signMonomial X h = 1) → m ≤ #X)
    (hV : ∀ h ∈ K, ∀ g, V (g * h) = V g) (hB : ∀ a, signNorm {X | a ∈ X} V ≤ B)
    (ht : 0 ≤ t) (hBt : B ≤ m * κ * Real.log (1 + t) * (1 - t)) :
    ∃ φ : (E → ℤˣ) → ℂ, (∀ h ∈ K, ∀ g, φ (g * h) = φ g) ∧
      (∃ c : ℂ, ∀ g, κ * ∑ e, (Complex.exp (flipSub e φ g) - 1) + V g = c) ∧
      ∀ e, signNorm univ (flipSub e φ) ≤ Real.log (1 + t) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  set N : ℝ := m / 2 * Real.log (1 + t) with hN
  have hN0 : 0 ≤ N := by positivity
  let S : Set (Finset E → ℂ) := {J | (∀ X, (X = ∅ ∨ ∃ h ∈ K, signMonomial X h ≠ 1) → J X = 0) ∧
    ∀ a, ∑ X with a ∈ X, (#X : ℝ) * ‖J X‖ ≤ N}
  -- the bound on the changes of the logarithm
  have hflip : ∀ J ∈ S, ∀ e, signNorm univ (flipSub e (signSum J)) ≤ Real.log (1 + t) := by
    intro J hJ e
    rw [signNorm_univ_flipSub, signNorm, signCoeff_signSum]
    have h1 : ∑ X with e ∈ X, (m : ℝ) * ‖J X‖ ≤ ∑ X with e ∈ X, (#X : ℝ) * ‖J X‖ := by
      refine sum_le_sum fun X hX ↦ ?_
      by_cases h0 : ∃ h ∈ K, signMonomial X h ≠ 1
      · rw [hJ.1 X (Or.inr h0)]; simp
      · push Not at h0
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast hK X (ne_empty_of_mem (mem_filter.mp hX).2) h0) (norm_nonneg _)
    rw [← mul_sum] at h1
    have h2 := h1.trans (hJ.2 e)
    rw [hN] at h2
    have h3 : (m : ℝ) * (2 * ∑ X with e ∈ X, ‖J X‖) ≤ m * Real.log (1 + t) := by linarith
    exact le_of_mul_le_mul_left h3 hm'
  have hinv : ∀ J ∈ S, ∀ h ∈ K, ∀ g, signSum J (g * h) = signSum J g := by
    intro J hJ h hh g
    refine sum_congr rfl fun X _ ↦ ?_
    by_cases h0 : signMonomial X h = 1
    · rw [signMonomial_mul_config, h0, mul_one]
    · rw [hJ.1 X (Or.inr ⟨h, hh, h0⟩), zero_mul, zero_mul]
  -- the self-map
  have hmaps : Set.MapsTo (logMap κ V) S S := by
    intro J hJ
    refine ⟨fun X hX ↦ ?_, fun a ↦ ?_⟩
    · rw [logMap]
      split_ifs with h0
      · rfl
      obtain ⟨h, hh, h1⟩ := hX.resolve_left h0
      have h2 : ∀ F : (E → ℤˣ) → ℂ, (∀ g, F (g * h) = F g) → signCoeff F X = 0 := fun F hF ↦ by
        by_contra h3
        exact h1 (signMonomial_eq_one_of_signCoeff_ne_zero hF h3)
      rw [h2 V (hV h hh), sum_eq_zero fun e _ ↦ h2 _ fun g ↦ by
        rw [expRemainder, expRemainder, flipSub_translate (hinv J hJ h hh)]]
      simp
    · have h1 : ∀ X ∈ ({X | a ∈ X} : Finset (Finset E)), (#X : ℝ) * ‖logMap κ V J X‖ ≤
          (2 * κ)⁻¹ * (‖signCoeff V X‖ +
            κ * ∑ e, ‖signCoeff (expRemainder (signSum J) e) X‖) := by
        intro X hX
        have hX0 := ne_empty_of_mem (mem_filter.mp hX).2
        have hc : (0 : ℝ) < #X := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hX0)
        rw [logMap, ite_eq_right hX0, norm_mul, norm_inv]
        have h2 : ‖(2 * κ * #X : ℂ)‖ = 2 * κ * #X := by
          simp [abs_of_pos hκ]
        rw [h2]
        have h3 : ‖signCoeff V X + κ * ∑ e, signCoeff (expRemainder (signSum J) e) X‖ ≤
            ‖signCoeff V X‖ + κ * ∑ e, ‖signCoeff (expRemainder (signSum J) e) X‖ := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hκ.le
        calc (#X : ℝ) * ((2 * κ * #X)⁻¹ *
              ‖signCoeff V X + κ * ∑ e, signCoeff (expRemainder (signSum J) e) X‖)
            = (2 * κ)⁻¹ * ‖signCoeff V X + κ * ∑ e, signCoeff (expRemainder (signSum J) e) X‖ := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      refine (sum_le_sum h1).trans ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm]
      have h4 : ∑ e, signNorm {X | a ∈ X} (expRemainder (signSum J) e) ≤ 2 * N * t := by
        have h5 : ∀ e, signNorm {X | a ∈ X} (expRemainder (signSum J) e) ≤
            signNorm {X | a ∈ X} (flipSub e (signSum J)) * t := fun e ↦ by
          refine (signNorm_mem_exp_sub_le a _).trans
            (mul_le_mul_of_nonneg_left ?_ (signNorm_nonneg _ _))
          have h6 := Real.exp_le_exp.mpr (hflip J hJ e)
          rw [Real.exp_log (by linarith)] at h6
          linarith
        refine (sum_le_sum fun e _ ↦ h5 e).trans ?_
        rw [← sum_mul, sum_signNorm_flipSub, signCoeff_signSum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hJ.2 a) two_pos.le) ht
      have h7 : (2 * κ)⁻¹ * (B + κ * (2 * N * t)) ≤ N := by
        rw [inv_mul_le_iff₀ (by positivity)]
        have : (m : ℝ) * κ * Real.log (1 + t) * (1 - t) = 2 * κ * N * (1 - t) := by
          rw [hN]; ring
        linarith
      exact (mul_le_mul_of_nonneg_left (add_le_add (hB a) (mul_le_mul_of_nonneg_left h4 hκ.le))
        (by positivity)).trans h7
  -- the domain
  have hclosed : IsClosed S := by
    rw [show S = {J | ∀ X, (X = ∅ ∨ ∃ h ∈ K, signMonomial X h ≠ 1) → J X = 0} ∩
      {J | ∀ a, ∑ X with a ∈ X, (#X : ℝ) * ‖J X‖ ≤ N} from rfl]
    refine IsClosed.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun X ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply X) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a ↦ isClosed_le
        (by fun_prop : Continuous fun J : Finset E → ℂ ↦ ∑ X with a ∈ X, (#X : ℝ) * ‖J X‖)
        continuous_const
  have hbdd : S ⊆ Metric.closedBall 0 N := by
    intro J hJ
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hN0]
    intro X
    by_cases h0 : X = ∅
    · rw [hJ.1 X (Or.inl h0), norm_zero]; exact hN0
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr h0
    have h1 : (1 : ℝ) ≤ #X := by exact_mod_cast card_pos.mpr ⟨a, ha⟩
    refine le_trans ?_ (hJ.2 a)
    refine le_trans ?_ (single_le_sum (f := fun X : Finset E ↦ (#X : ℝ) * ‖J X‖)
      (fun X _ ↦ by positivity) (mem_filter.mpr ⟨mem_univ X, ha⟩))
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hcomp : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hclosed hbdd
  have hconv : Convex ℝ S := by
    intro J hJ J' hJ' p q hp hq hpq
    refine ⟨fun X hX ↦ by simp [hJ.1 X hX, hJ'.1 X hX], fun a ↦ ?_⟩
    calc ∑ X with a ∈ X, (#X : ℝ) * ‖(p • J + q • J') X‖
        ≤ ∑ X with a ∈ X, (p * (#X * ‖J X‖) + q * (#X * ‖J' X‖)) := by
          refine sum_le_sum fun X _ ↦ ?_
          have h1 : ‖(p • J + q • J') X‖ ≤ p * ‖J X‖ + q * ‖J' X‖ := by
            refine (norm_add_le _ _).trans ?_
            simp [abs_of_nonneg hp, abs_of_nonneg hq]
          calc (#X : ℝ) * ‖(p • J + q • J') X‖ ≤ #X * (p * ‖J X‖ + q * ‖J' X‖) :=
                mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
            _ = _ := by ring
      _ ≤ p * N + q * N := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left (hJ.2 a) hp)
            (mul_le_mul_of_nonneg_left (hJ'.2 a) hq)
      _ = N := by rw [← add_mul, hpq, one_mul]
  have hne : S.Nonempty := ⟨0, fun _ _ ↦ rfl, fun a ↦ by simpa using hN0⟩
  obtain ⟨J, hJ, hfix⟩ := brouwer_fixedPoint_compactConvex_of_finiteDimensional hne hcomp hconv
    (continuous_logMap κ V).continuousOn hmaps
  refine ⟨signSum J, hinv J hJ, ?_, hflip J hJ⟩
  -- the fixed point solves the equation
  let R : (E → ℤˣ) → ℂ := (κ : ℂ) • ∑ e, (flipSub e (signSum J) + expRemainder (signSum J) e) + V
  have hR : ∀ X, X ≠ ∅ → signCoeff R X = 0 := by
    intro X hX
    have h1 := congrFun hfix X
    have hc : (#X : ℂ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hX)).ne'
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    rw [logMap, ite_eq_right hX, inv_mul_eq_iff_eq_mul₀ (by simp [hκ', hc])] at h1
    simp only [R, map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, sum_add_distrib, signCoeff_sum_flipSub, signCoeff_signSum]
    linear_combination h1
  refine ⟨signCoeff R ∅, fun g ↦ ?_⟩
  rw [← eq_const_of_signCoeff_eq_zero hR g]
  simp only [R, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, expRemainder,
    add_sub_cancel]

end Log

section Gap

variable {κ : ℝ} {V : (E → ℤˣ) → ℂ} {m : ℕ} {B t : ℝ} {K : Set (E → ℤˣ)}

/-- **The unique ground state and the gap, uniformly in the number of spins.** Let `V` be
invariant under the translations `K` of the signs, let every nonempty `X` with `χ_X = 1` on `K`
have at least `m` elements, and let `Σ_{X ∋ a} |V̂(X)| ≤ B` for every spin `a`. If
`B (2 + t) ≤ 2 m κ t (1 - t)` with `0 ≤ t`, the Hamiltonian `κ Σ_e (1 - X_e) - V` has a nowhere
vanishing eigenfunction `Ω`, invariant under `K`, with an eigenvalue `E₀`, such that every
invariant eigenfunction is a multiple of `Ω` or has an eigenvalue `μ` with
`Re μ ≥ Re E₀ + 2 m κ (1 - t)`. No constant depends on the number of spins. -/
theorem exists_ground_fieldHamiltonian (hκ : 0 < κ) (hm : 0 < m)
    (hK : ∀ X : Finset E, X ≠ ∅ → (∀ h ∈ K, signMonomial X h = 1) → m ≤ #X)
    (hV : ∀ h ∈ K, ∀ g, V (g * h) = V g) (hB : ∀ a, signNorm {X | a ∈ X} V ≤ B)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hBt : B * (2 + t) ≤ 2 * m * κ * t * (1 - t)) :
    ∃ (E₀ : ℂ) (Ω : (E → ℤˣ) → ℂ), (∀ g, Ω g ≠ 0) ∧ (∀ h ∈ K, ∀ g, Ω (g * h) = Ω g) ∧
      fieldHamiltonian κ V Ω = E₀ • Ω ∧
      ∀ (f : (E → ℤˣ) → ℂ) (μ : ℂ), (∀ h ∈ K, ∀ g, f (g * h) = f g) →
        fieldHamiltonian κ V f = μ • f →
          (∃ c : ℂ, f = c • Ω) ∨ E₀.re + 2 * m * κ * (1 - t) ≤ μ.re := by
  classical
  have hBt' : B ≤ m * κ * Real.log (1 + t) * (1 - t) := by
    have h1 := Real.le_log_one_add_of_nonneg ht
    have h2 : 0 ≤ m * κ * (1 - t) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hκ.le) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h4 : B ≤ m * κ * (1 - t) * (2 * t / (t + 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      linarith
    linarith
  obtain ⟨φ, hφ, ⟨c, hc⟩, hδ⟩ := exists_log_ground hκ hm hK hV hB ht hBt'
  have hexp : ∀ e g, Complex.exp (φ (g * Pi.mulSingle e (-1))) =
      Complex.exp (flipSub e φ g) * Complex.exp (φ g) := fun e g ↦ by
    rw [flipSub, ← Complex.exp_add, sub_add_cancel]
  refine ⟨-c, fun g ↦ Complex.exp (φ g), fun g ↦ Complex.exp_ne_zero _,
    fun h hh g ↦ congrArg Complex.exp (hφ h hh g), ?_, fun f μ hf hfμ ↦ ?_⟩
  · funext g
    rw [fieldHamiltonian_apply, Pi.smul_apply, smul_eq_mul, ← hc g]
    simp_rw [hexp, ← one_sub_mul, ← sum_mul]
    rw [show ∑ e, (1 - Complex.exp (flipSub e φ g)) = -∑ e, (Complex.exp (flipSub e φ g) - 1) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
    ring
  -- the function `h = f e^{-φ}`
  set h : (E → ℤˣ) → ℂ := fun g ↦ f g * Complex.exp (-φ g) with hh
  have hfh : ∀ g, f g = h g * Complex.exp (φ g) := fun g ↦ by
    rw [hh, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hinv : ∀ k ∈ K, ∀ g, h (g * k) = h g := fun k hk g ↦ by
    simp only [hh]; rw [hf k hk, hφ k hk]
  have heq : ∀ g, (μ + c) * h g = -κ * ∑ e, Complex.exp (flipSub e φ g) * flipSub e h g := by
    intro g
    have h1 := congrFun hfμ g
    rw [fieldHamiltonian_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp_rw [hfh, hexp] at h1
    refine mul_right_cancel₀ (Complex.exp_ne_zero (φ g)) ?_
    have h2 : ∑ e, (h g * Complex.exp (φ g) - h (g * Pi.mulSingle e (-1)) *
        (Complex.exp (flipSub e φ g) * Complex.exp (φ g))) =
        -(∑ e, Complex.exp (flipSub e φ g) * flipSub e h g) * Complex.exp (φ g) -
          (∑ e, (Complex.exp (flipSub e φ g) - 1)) * (h g * Complex.exp (φ g)) := by
      rw [← sum_neg_distrib, sum_mul, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [show flipSub e h g = h (g * Pi.mulSingle e (-1)) - h g from rfl]
      ring
    rw [h2] at h1
    linear_combination -h1 - h g * Complex.exp (φ g) * hc g
  -- the coefficients of the perturbation
  let D : E → (E → ℤˣ) → ℂ := fun e ↦ (fun g ↦ Complex.exp (flipSub e φ g) - 1) * flipSub e h
  have hcoeff : ∀ X, (2 * κ * #X - (μ + c)) * signCoeff h X = κ * ∑ e, signCoeff (D e) X := by
    intro X
    have h1 : (μ + c) • h = (-κ : ℂ) • ∑ e, (D e + flipSub e h) := by
      funext g
      rw [Pi.smul_apply, smul_eq_mul, heq g, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      congr 1
      exact sum_congr rfl fun e _ ↦ by simp only [D, Pi.add_apply, Pi.mul_apply]; ring
    have h2 := congrFun (congrArg signCoeff h1) X
    simp only [map_smul, map_sum, map_add, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
      smul_eq_mul, sum_add_distrib, signCoeff_sum_flipSub] at h2
    linear_combination -h2
  have hD : ∑ e, signNorm univ (D e) ≤ 2 * t * ∑ X : Finset E, #X * ‖signCoeff h X‖ := by
    have h1 : ∀ e, signNorm univ (D e) ≤ t * signNorm univ (flipSub e h) := fun e ↦ by
      refine (signNorm_univ_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (signNorm_nonneg _ _))
      refine (signNorm_univ_exp_sub_one_le _).trans ?_
      have h2 := Real.exp_le_exp.mpr (hδ e)
      rw [Real.exp_log (by linarith)] at h2
      linarith
    refine (sum_le_sum fun e _ ↦ h1 e).trans (le_of_eq ?_)
    rw [← mul_sum, sum_signNorm_flipSub]
    ring
  have hmain : ∑ X ∈ univ.erase (∅ : Finset E),
      (2 * κ * #X * (1 - t) - (μ + c).re) * ‖signCoeff h X‖ ≤ 0 := by
    have h1 : ∀ X, (2 * κ * #X - (μ + c).re) * ‖signCoeff h X‖ ≤
        κ * ∑ e, ‖signCoeff (D e) X‖ := fun X ↦ by
      have h2 : 2 * κ * #X - (μ + c).re ≤ ‖(2 * κ * #X - (μ + c) : ℂ)‖ := by
        refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
        simp
      refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
      rw [← norm_mul, hcoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hκ.le
    have h3 : ∑ X ∈ univ.erase (∅ : Finset E), (2 * κ * #X - (μ + c).re) * ‖signCoeff h X‖ ≤
        κ * ∑ e, signNorm univ (D e) := by
      refine (sum_le_sum fun X _ ↦ h1 X).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      simp only [signNorm]
      rw [sum_comm (s := univ) (t := univ)]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun X _ _ ↦
        sum_nonneg fun _ _ ↦ norm_nonneg _
    have h4 := h3.trans (mul_le_mul_of_nonneg_left hD hκ.le)
    have h5 : ∑ X : Finset E, #X * ‖signCoeff h X‖ =
        ∑ X ∈ univ.erase (∅ : Finset E), #X * ‖signCoeff h X‖ := by
      rw [← add_sum_erase univ _ (mem_univ (∅ : Finset E))]
      simp
    rw [h5] at h4
    have h6 : ∑ X ∈ univ.erase (∅ : Finset E),
          (2 * κ * #X * (1 - t) - (μ + c).re) * ‖signCoeff h X‖ =
        ∑ X ∈ univ.erase (∅ : Finset E), (2 * κ * #X - (μ + c).re) * ‖signCoeff h X‖ -
          κ * (2 * t * ∑ X ∈ univ.erase (∅ : Finset E), #X * ‖signCoeff h X‖) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    linarith
  -- a nonconstant `h` has a nonzero coefficient on a nonempty subset
  by_contra! hcon
  obtain ⟨hcon1, hcon2⟩ := hcon
  have hpos : ∀ X ∈ univ.erase (∅ : Finset E), signCoeff h X ≠ 0 →
      0 < 2 * κ * #X * (1 - t) - (μ + c).re := fun X hX h0 ↦ by
    have h1 : (m : ℝ) ≤ #X := by
      exact_mod_cast hK X (ne_of_mem_erase hX) fun k hk ↦
        signMonomial_eq_one_of_signCoeff_ne_zero (hinv k hk) h0
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ.le (sub_nonneg.mpr ht1))
    rw [Complex.neg_re] at hcon2
    rw [Complex.add_re]
    linarith
  obtain ⟨X, hX, h0⟩ : ∃ X, X ≠ ∅ ∧ signCoeff h X ≠ 0 := by
    by_contra hz
    push Not at hz
    refine hcon1 (signCoeff h ∅) (funext fun g ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul,
      ← eq_const_of_signCoeff_eq_zero (fun X hX ↦ hz X (nonempty_iff_ne_empty.mpr hX)) g, ← hfh g]
  refine absurd hmain (not_le.mpr (sum_pos' (fun Y hY ↦ ?_)
    ⟨X, mem_erase.mpr ⟨hX, mem_univ X⟩, mul_pos (hpos X (mem_erase.mpr ⟨hX, mem_univ X⟩) h0)
      (norm_pos_iff.mpr h0)⟩))
  by_cases hY0 : signCoeff h Y = 0
  · rw [hY0, norm_zero, mul_zero]
  · exact mul_nonneg (hpos Y hY hY0).le (norm_nonneg _)

/-- For a real function `V` the Hamiltonian is symmetric for the inner product
`Σ_g conj(f(g)) f'(g)`. -/
theorem sum_star_mul_fieldHamiltonian (hr : ∀ g, (starRingEnd ℂ) (V g) = V g)
    (f f' : (E → ℤˣ) → ℂ) :
    ∑ g, (starRingEnd ℂ) (f g) * fieldHamiltonian κ V f' g =
      ∑ g, (starRingEnd ℂ) (fieldHamiltonian κ V f g) * f' g := by
  have hflip : ∀ e, ∑ g, (starRingEnd ℂ) (f g) * f' (g * Pi.mulSingle e (-1)) =
      ∑ g, (starRingEnd ℂ) (f (g * Pi.mulSingle e (-1))) * f' g := fun e ↦ by
    rw [← Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle e (-1) : E → ℤˣ))]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [Equiv.coe_mulRight, mul_assoc g, ← Pi.mulSingle_mul, Int.units_mul_self, Pi.mulSingle_one,
      mul_one]
  simp only [fieldHamiltonian_apply, map_sub, map_mul, map_sum, hr, Complex.conj_ofReal, mul_sub,
    sub_mul, sum_sub_distrib, mul_sum, sum_mul]
  congr 1
  · congr 1
    · exact sum_congr rfl fun g _ ↦ sum_congr rfl fun e _ ↦ by ring
    · rw [sum_comm, sum_comm (s := univ (α := E → ℤˣ))]
      refine sum_congr rfl fun e _ ↦ ?_
      have h := congrArg ((κ : ℂ) * ·) (hflip e)
      simp only [mul_sum] at h
      calc _ = _ := sum_congr rfl fun g _ ↦ by ring
        _ = _ := h
        _ = _ := sum_congr rfl fun g _ ↦ by ring
  · exact sum_congr rfl fun g _ ↦ by ring

/-- For a real function `V` every eigenvalue is real. -/
theorem conj_eq_of_fieldHamiltonian_eq_smul (hr : ∀ g, (starRingEnd ℂ) (V g) = V g)
    {f : (E → ℤˣ) → ℂ} {μ : ℂ} (hf0 : f ≠ 0) (hf : fieldHamiltonian κ V f = μ • f) :
    (starRingEnd ℂ) μ = μ := by
  have h := sum_star_mul_fieldHamiltonian (κ := κ) hr f f
  simp only [hf, Pi.smul_apply, smul_eq_mul, map_mul] at h
  have h1 : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z ↦
    (Complex.normSq_eq_conj_mul_self).symm
  have h2 : ∑ g, (starRingEnd ℂ) (f g) * f g ≠ 0 := by
    simp_rw [h1]
    rw [← Complex.ofReal_sum]
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hf0
    exact_mod_cast (sum_pos' (fun g _ ↦ Complex.normSq_nonneg _)
      ⟨g, mem_univ g, Complex.normSq_pos.mpr hg⟩).ne'
  refine mul_right_cancel₀ h2 ?_
  rw [mul_sum, mul_sum]
  refine Eq.trans ?_ (h.symm.trans ?_) <;> exact sum_congr rfl fun g _ ↦ by ring

/-- **The gap for a real perturbation**: in the setting of
`ManyBody.exists_ground_fieldHamiltonian`, with `V` real, the ground state energy `E₀` is real,
and every nonzero invariant eigenfunction is a multiple of the ground state `Ω`, with
energy `E₀`, or has a real energy at least `E₀ + 2 m κ (1 - t)`. -/
theorem exists_real_ground_fieldHamiltonian (hκ : 0 < κ) (hm : 0 < m)
    (hK : ∀ X : Finset E, X ≠ ∅ → (∀ h ∈ K, signMonomial X h = 1) → m ≤ #X)
    (hr : ∀ g, (starRingEnd ℂ) (V g) = V g)
    (hV : ∀ h ∈ K, ∀ g, V (g * h) = V g) (hB : ∀ a, signNorm {X | a ∈ X} V ≤ B)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hBt : B * (2 + t) ≤ 2 * m * κ * t * (1 - t)) :
    ∃ (E₀ : ℝ) (Ω : (E → ℤˣ) → ℂ), (∀ g, Ω g ≠ 0) ∧ (∀ h ∈ K, ∀ g, Ω (g * h) = Ω g) ∧
      fieldHamiltonian κ V Ω = (E₀ : ℂ) • Ω ∧
      ∀ (f : (E → ℤˣ) → ℂ) (μ : ℂ), f ≠ 0 → (∀ h ∈ K, ∀ g, f (g * h) = f g) →
        fieldHamiltonian κ V f = μ • f →
          ((∃ c : ℂ, f = c • Ω) ∧ μ = E₀) ∨
            ∃ r : ℝ, μ = r ∧ E₀ + 2 * m * κ * (1 - t) ≤ r := by
  obtain ⟨E₀, Ω, hΩ, hΩK, hE, hgap⟩ :=
    exists_ground_fieldHamiltonian hκ hm hK hV hB ht ht1 hBt
  have hΩ0 : Ω ≠ 0 := fun h ↦ hΩ 1 (by rw [h, Pi.zero_apply])
  have hE₀ := (Complex.conj_eq_iff_re.mp (conj_eq_of_fieldHamiltonian_eq_smul hr hΩ0 hE))
  refine ⟨E₀.re, Ω, hΩ, hΩK, by rw [hE₀, hE], fun f μ hf0 hf hμ ↦ ?_⟩
  have hμr := (Complex.conj_eq_iff_re.mp (conj_eq_of_fieldHamiltonian_eq_smul hr hf0 hμ))
  rcases hgap f μ hf hμ with ⟨c, rfl⟩ | h
  · refine Or.inl ⟨⟨c, rfl⟩, ?_⟩
    rw [map_smul, hE, smul_comm] at hμ
    rw [hE₀]
    exact (smul_left_injective ℂ hf0 hμ).symm
  · exact Or.inr ⟨μ.re, hμr.symm, h⟩

end Gap

end ManyBody

end
