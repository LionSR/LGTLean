/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltySpin
import LGTLean.Reduction.GaussPenaltyPlaquetteBound

/-!
# The gauge theory of spins on the links and matter, from a Gauss-law penalty

On a finite lattice with spins `l_e = N_e/2` on the links and any matter with a finite basis of
charge states, take

`H = λ Σ_v G_v² + D + Ω Σ_p Σ_i (L_x L_x' + L_y L_y')_{p,i} + Σ_e (2 β L_x,e + Y_e + Y_e†)`,

with the sum over the corners `i` of the plaquettes `p`, a diagonal energy `0 ≤ D ≤ d`, such as
`Σ_e μ_e L_z,e²` plus a mass term, and hops `Y_e` of the matter that change the charges at both
ends of `e` as `L₊e` changes the flux. This file proves that the effective Hamiltonian of second
order on the gauge-invariant subspace is

`T = D - Ω²/(2λ) Σ_p (L₊L₋L₊L₋ + h.c.)_p
  - Ω²/(8λ) Σ_p Σ_i (L₊L₋ ⊗ L₋L₊ + L₋L₊ ⊗ L₊L₋)_{p,i}
  - Σ_e (β²/(2λ) {L₊e, L₋e} + β/λ (L₊e Y_e† + L₋e Y_e) + (2λ)⁻¹ {Y_e, Y_e†})`,

and that the low eigenvalues of `H`, with multiplicity, are those of `T` up to
`2 v³/λ² + 2 v²/λ² (μ_j + v²/λ) + d v²/(4 λ²)`, where
`v = |Ω| Σ_p Σ_i (N + 1)(N' + 1)/4 + Σ_e (|β| (N_e + 1) + 2 ‖Y_e‖)`. For an integer or
half-integer spin of any size, on every finite lattice without loops and parallel links whose
plaquettes are determined by their ordered pairs of opposite corners.

**Local fix (coefficients of the exchange and of the transverse field):** arXiv:1204.6574 (line
178) replaces `Ω (L_x L_x' + L_y L_y')` by `2 Ω (c† d' + h.c.)` with `c = L₋/√2` and `d = L₋/√2`;
the two sides differ by the factor two (`LGT.PenaltySpin.exchange_eq_smul_iff`), so that the
coefficients of its effective Hamiltonian are four times those of `Ω (L_x L_x' + L_y L_y')`, and
its diagonal term has one of the two orders at every corner
(`LGT.PenaltySpin.cornerDiagonal_eq`). arXiv:1208.4299 (line 394) has `4 β²` where the square of
`2 β L_x` gives `β²` (`LGT.PenaltySpin.starProjection_transverse_sq`). Documented in
`docs/paper-gaps/zcr12_spin_penalty_coefficients.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1204.6574, lines 160–202, and arXiv:1208.4299, lines
85–146 and 380–398.

## Main definitions

* `LGT.PenaltySpin.energy` — a diagonal energy; `LGT.PenaltySpin.perturbation` — the exchange, the
  transverse field and the hops; `LGT.PenaltySpin.effective` — the effective Hamiltonian;
  `LGT.PenaltySpin.strength` — the bound `v`.

## Main results

* `LGT.PenaltySpin.coe_effective_apply` — **the effective Hamiltonian**.
* `LGT.PenaltySpin.abs_eigenvalues_sub_le` — **its error**, with multiplicity.
* `LGT.PenaltySpin.energy_electric` — `Σ_e μ_e L_z,e²` as a diagonal energy.
* `LGT.PenaltySpin.exchange_eq_smul_iff`, `LGT.PenaltySpin.cornerDiagonal_eq`,
  `LGT.PenaltySpin.starProjection_transverse_sq`,
  `LGT.PenaltySpin.starProjection_transverse_sq_eq_smul_iff` — the coefficients.
-/

namespace LGT

namespace PenaltySpin

open GaussPenalty GaussPenaltyBound Compression PenaltyLinks

open scoped InnerProductSpace

variable {V E S : Type*} [Fintype E] [DecidableEq E] (N : E → ℕ) {K : Type*} [Fintype K]
  [DecidableEq K]

/-! ### The Hamiltonian -/

/-- The diagonal energy `f(n, k)` of the links and of the matter. -/
noncomputable def energy (f : (E → ℕ) × K → ℝ) : Module.End ℂ (Space N K) :=
  compress (configs N K) (diagEnd fun c ↦ (f c : ℂ))

theorem isSymmetric_energy (f : (E → ℕ) × K → ℝ) : (energy N f).IsSymmetric :=
  isSymmetric_compress_diagEnd fun _ _ ↦ Complex.conj_ofReal _

theorem commute_gaussSpin_energy [DecidableEq V] (Λ : Lattice V E) (Q : K → V → ℤ)
    (f : (E → ℕ) × K → ℝ) (v : V) : Commute (gaussSpin N Λ Q v) (energy N f) :=
  commute_compress (preserves_diagEnd _) (preserves_diagEnd _) (by
    rw [Commute, SemiconjBy, diagEnd_mul, diagEnd_mul, mul_comm])

theorem re_inner_energy (f : (E → ℕ) × K → ℝ) (x : Space N K) :
    RCLike.re ⟪x, energy N f x⟫_ℂ = ∑ c : configs N K, f c * ‖x c‖ ^ 2 := by
  rw [PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [energy, compress_diagEnd_apply, RCLike.inner_apply, mul_assoc, RCLike.mul_conj]
  change ((f c : ℂ) * ((‖x c‖ : ℝ) : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The electric energy** `Σ_e μ_e L_z,e²`. Source: arXiv:1204.6574, line 178, `H_E`. -/
theorem energy_electric (μ : E → ℝ) :
    energy N (fun c : (E → ℕ) × K ↦ ∑ e, μ e * ((c.1 e : ℝ) - N e / 2) ^ 2) =
      ∑ e, (μ e : ℂ) • Lz N e ^ 2 := by
  ext1 x
  ext c
  rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, energy, compress_diagEnd_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [LinearMap.smul_apply, PiLp.smul_apply, pow_two (Lz N e), mul_apply_eq_comp, Lz,
    compress_diagEnd_apply, compress_diagEnd_apply, smul_eq_mul]
  ring

omit [Fintype K] [DecidableEq K] [DecidableEq E] in
/-- The electric energy is at most `Σ_e μ_e l_e²`. -/
theorem electric_le {μ : E → ℝ} (hμ : ∀ e, 0 ≤ μ e) {n : E → ℕ} (hn : ∀ e, n e ≤ N e) :
    ∑ e, μ e * ((n e : ℝ) - N e / 2) ^ 2 ≤ ∑ e, μ e * (N e / 2 : ℝ) ^ 2 := by
  refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ e)
  have h1 : (n e : ℝ) ≤ N e := by exact_mod_cast hn e
  have h2 : (0 : ℝ) ≤ n e := Nat.cast_nonneg _
  exact sq_le_sq' (by linarith) (by linarith)

variable [Fintype S] (link : S → Fin 4 → E)

/-- **The perturbation**: the exchange `Ω (L_x L_x' + L_y L_y')` at the corners of the plaquettes,
the transverse field `2 β L_x` and the hops `Y_e + Y_e†` of the matter, with matrices `Y_e`.
Source: arXiv:1204.6574, line 168; arXiv:1208.4299, equations `Hpb1` and `Hpf1`. -/
noncomputable def perturbation (Ω β : ℝ) (Y : E → Matrix K K ℂ) : Module.End ℂ (Space N K) :=
  (Ω : ℂ) • ∑ p, ∑ i, (Lx N (link p i) * Lx N (link p (i + 1)) +
    Ly N (link p i) * Ly N (link p (i + 1))) +
    ∑ e, ((2 * β : ℂ) • Lx N e + (matter N (Y e) + matter N (Y e).conjTranspose))

/-- The perturbation is the sum of the terms of `LGT.PenaltyLinks`. -/
theorem perturbation_eq (Ω β : ℝ) (Y : E → Matrix K K ℂ) :
    perturbation N link Ω β Y =
      ∑ k, terms (Lp N) (Lm N) link (Ω : ℂ) (fun e ↦ (β : ℂ) • Lp N e + matter N (Y e))
        (fun e ↦ (β : ℂ) • Lm N e + matter N (Y e).conjTranspose) k := by
  rw [sum_terms, perturbation, exchange]
  simp only [Lx_mul_Lx_add_Ly_mul_Ly]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Lx]
  module

theorem inner_linkTerm (β : ℝ) (Y : E → Matrix K K ℂ) (e : E) (x y : Space N K) :
    ⟪((β : ℂ) • Lp N e + matter N (Y e) : Module.End ℂ (Space N K)) x, y⟫_ℂ =
      ⟪x, ((β : ℂ) • Lm N e + matter N (Y e).conjTranspose : Module.End ℂ (Space N K)) y⟫_ℂ := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_Lp, inner_matter]

theorem isSymmetric_perturbation {link : S → Fin 4 → E}
    (hlink : ∀ p, Function.Injective (link p)) (Ω β : ℝ) (Y : E → Matrix K K ℂ) :
    (perturbation N link Ω β Y).IsSymmetric := by
  rw [perturbation_eq]
  exact isSymmetric_sum_terms (isLadder N) hlink (inner_Lp N) Ω (inner_linkTerm N β Y)

omit [Fintype K] [DecidableEq K] [DecidableEq E] in
/-- **The bound on the perturbation**,
`v = |Ω| Σ_p Σ_i (l + ½)(l' + ½) + 2 Σ_e (|β| (l_e + ½) + y_e)` with `‖Y_e‖ ≤ y_e`. -/
noncomputable def strength (Ω β : ℝ) (y : E → ℝ) : ℝ :=
  |Ω| * ∑ p, ∑ i, (N (link p i) + 1 : ℝ) / 2 * ((N (link p (i + 1)) + 1 : ℝ) / 2) +
    2 * ∑ e, (|β| * ((N e + 1 : ℝ) / 2) + y e)

variable {link}

theorem norm_linkTerm_le (β : ℝ) {T : Matrix K K ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ y : EuclideanSpace ℂ K, ‖Matrix.toEuclideanLin T y‖ ≤ r * ‖y‖) {e : E}
    {L : Module.End ℂ (Space N K)} (hL : ∀ x, ‖L x‖ ≤ (N e + 1 : ℝ) / 2 * ‖x‖) (x : Space N K) :
    ‖((β : ℂ) • L + matter N T) x‖ ≤ (|β| * ((N e + 1 : ℝ) / 2) + r) * ‖x‖ := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, add_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_matter_le N hr hT x))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hL x) (abs_nonneg β)

omit [DecidableEq E] in
/-- The adjoint matrix has the same norm. -/
theorem norm_conjTranspose_le {T : Matrix K K ℂ} {r : ℝ}
    (hT : ∀ y : EuclideanSpace ℂ K, ‖Matrix.toEuclideanLin T y‖ ≤ r * ‖y‖)
    (y : EuclideanSpace ℂ K) : ‖Matrix.toEuclideanLin T.conjTranspose y‖ ≤ r * ‖y‖ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  set z := LinearMap.adjoint (Matrix.toEuclideanLin T) y with hz
  by_cases h0 : ‖z‖ = 0
  · rw [h0]
    by_cases hy : ‖y‖ = 0
    · rw [hy, mul_zero]
    · exact (norm_nonneg _).trans (hT y)
  · have h1 : ‖z‖ * ‖z‖ ≤ ‖z‖ * (r * ‖y‖) := by
      calc ‖z‖ * ‖z‖ = ‖⟪z, z⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast; simp [pow_two]
        _ = ‖⟪y, Matrix.toEuclideanLin T z⟫_ℂ‖ := by
          rw [hz, LinearMap.adjoint_inner_left]
        _ ≤ ‖y‖ * (r * ‖z‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hT z) (norm_nonneg _))
        _ = ‖z‖ * (r * ‖y‖) := by ring
    exact le_of_mul_le_mul_left h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

theorem norm_perturbation_le (Ω β : ℝ) {Y : E → Matrix K K ℂ} {y : E → ℝ} (hy : ∀ e, 0 ≤ y e)
    (hY : ∀ e, ∀ z : EuclideanSpace ℂ K, ‖Matrix.toEuclideanLin (Y e) z‖ ≤ y e * ‖z‖)
    (x : Space N K) : ‖perturbation N link Ω β Y x‖ ≤ strength N link Ω β y * ‖x‖ := by
  rw [perturbation_eq]
  exact norm_sum_terms_le (a := fun e ↦ (N e + 1 : ℝ) / 2)
    (b := fun e ↦ |β| * ((N e + 1 : ℝ) / 2) + y e) (fun e ↦ by positivity) (norm_Lp_le N)
    (norm_Lm_le N) Ω (fun e ↦ norm_linkTerm_le N β (hy e) (hY e) (norm_Lp_le N e))
    (fun e ↦ norm_linkTerm_le N β (hy e) (norm_conjTranspose_le (hY e)) (norm_Lm_le N e)) x

omit [Fintype K] [DecidableEq K] [DecidableEq E] in
theorem strength_nonneg (Ω β : ℝ) {y : E → ℝ} (hy : ∀ e, 0 ≤ y e) :
    0 ≤ strength N link Ω β y := by
  have : ∀ e, 0 ≤ |β| * ((N e + 1 : ℝ) / 2) + y e := fun e ↦ add_nonneg (by positivity) (hy e)
  have h2 := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ this e
  unfold strength
  positivity

/-! ### The effective Hamiltonian -/

variable [DecidableEq V] {Λ : Lattice V E} {vert : S → Fin 4 → V} {Q : K → V → ℤ}
  {Y : E → Matrix K K ℂ}

/-- **The hops of the matter change the charges as the links change the flux**: `Y_e` maps a state
with charges `Q_k` to states with charges `Q_k - 1_{src e} - 1_{dst e}`. For the fermions of
arXiv:1208.4299 the charge of the Gauss law is `(-1)^v Q_v`, so that a hop between neighbours
changes it by the same amount at both ends. -/
def IsHop (Λ : Lattice V E) (Q : K → V → ℤ) (Y : E → Matrix K K ℂ) : Prop :=
  ∀ e k k', Y e k' k ≠ 0 → ∀ v, (Q k v : ℂ) = Q k' v + ends Λ e v

omit [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K] in
theorem isHop_zero : IsHop Λ Q (0 : E → Matrix K K ℂ) :=
  fun _ _ _ h ↦ absurd rfl h

theorem shifts_raise (hY : IsHop Λ Q Y) (β : ℝ) (e : E) :
    Shifts (gaussSpin N Λ Q) ((β : ℂ) • Lp N e + matter N (Y e)) (ends Λ e) := fun v ↦ by
  rw [mul_add, mul_smul_comm, shifts_Lp N Λ Q e v, shifts_matter N Λ Q (hY e) v, add_mul,
    smul_mul_assoc]

theorem shifts_lower (hY : IsHop Λ Q Y) (β : ℝ) (e : E) :
    Shifts (gaussSpin N Λ Q) ((β : ℂ) • Lm N e + matter N (Y e).conjTranspose) (-ends Λ e) :=
  fun v ↦ by
  have h : Shifts (gaussSpin N Λ Q) (matter N (Y e).conjTranspose) (-ends Λ e) :=
    shifts_matter N Λ Q fun k k' hk v ↦ by
      rw [Matrix.conjTranspose_apply] at hk
      rw [hY e k' k (fun h0 ↦ hk (by rw [h0, star_zero])) v, Pi.neg_apply, add_neg_cancel_right]
  rw [mul_add, mul_smul_comm, shifts_Lm N Λ Q e v, h v, add_mul, smul_mul_assoc]

/-- **The effective Hamiltonian of second order** `D - (2λ)⁻¹ P V² P` on the gauge-invariant
subspace. -/
noncomputable def effective (Λ : Lattice V E) (link : S → Fin 4 → E) (Q : K → V → ℤ)
    (f : (E → ℕ) × K → ℝ) (Ω β : ℝ) (Y : E → Matrix K K ℂ) (l : ℝ) :
    Module.End ℂ (gaugeInvariant (gaussSpin N Λ Q)) :=
  effectiveWith (energy N f) (commute_gaussSpin_energy N Λ Q f) (perturbation N link Ω β Y) l 2

theorem isSymmetric_effective (hlink : ∀ p, Function.Injective (link p)) (f : (E → ℕ) × K → ℝ)
    (Ω β : ℝ) (Y : E → Matrix K K ℂ) (l : ℝ) : (effective N Λ link Q f Ω β Y l).IsSymmetric :=
  isSymmetric_effectiveWith (isSymmetric_energy N f) _ (isSymmetric_perturbation N hlink Ω β Y) l 2

/-- **The effective gauge theory of spins and matter**:

`T φ = D φ - Ω²/(2λ) Σ_p (L₊L₋L₊L₋ + h.c.)_p φ
  - Ω²/(8λ) Σ_p Σ_i (L₊L₋ ⊗ L₋L₊ + L₋L₊ ⊗ L₊L₋)_{p,i} φ
  - Σ_e (β²/(2λ) (L₊L₋ + L₋L₊) + β/λ (L₊ Y† + L₋ Y) + (2λ)⁻¹ (Y Y† + Y† Y))_e φ`.

Source: arXiv:1204.6574, lines 180–184 (`H_B` and `H_B'`); arXiv:1208.4299, lines 139–142 (`H_B`
and the minimal coupling `H_D`) and 385–395. -/
theorem coe_effective_apply [Finite V] (h : IsPlaquettes Λ link vert)
    (hinj : Function.Injective (ends Λ)) (hY : IsHop Λ Q Y) (f : (E → ℕ) × K → ℝ) (Ω β l : ℝ)
    (φ : gaugeInvariant (gaussSpin N Λ Q)) :
    (effective N Λ link Q f Ω β Y l φ : Space N K) =
      energy N f φ - (Ω ^ 2 / (2 * l) : ℂ) • ∑ p, plaquette (Lp N) (Lm N) link p φ -
        (Ω ^ 2 / (8 * l) : ℂ) • ∑ p, ∑ i, cornerDiagonal (Lp N) (Lm N) link p i φ -
        (∑ e, ((β ^ 2 / (2 * l) : ℂ) • (Lp N e * Lm N e + Lm N e * Lp N e) +
          (β / l : ℂ) • (Lp N e * matter N (Y e).conjTranspose + Lm N e * matter N (Y e)) +
          (1 / (2 * l) : ℂ) • (matter N (Y e) * matter N (Y e).conjTranspose +
            matter N (Y e).conjTranspose * matter N (Y e))) : Module.End ℂ (Space N K)) φ := by
  have h1 : ∀ W, W = perturbation N link Ω β Y →
      (effectiveWith (energy N f) (commute_gaussSpin_energy N Λ Q f) W l 2 φ : Space N K) =
        effective N Λ link Q f Ω β Y l φ := by
    rintro W rfl
    rfl
  refine (h1 _ (perturbation_eq N link Ω β Y).symm).symm.trans
    ((coe_effectiveWith_terms_apply h hinj (isSymmetric_gaussSpin N Λ Q) (isLadder N)
      (shifts_Lp N Λ Q) (shifts_Lm N Λ Q) (Ω : ℂ) (shifts_raise N hY β) (shifts_lower N hY β)
      (energy N f) (commute_gaussSpin_energy N Λ Q f) l φ).trans (congrArg _ ?_))
  rw [Finset.smul_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [linkTerm_mul_add (β : ℂ) (commute_Lp_matter N e _) (commute_Lm_matter N e _),
    ← LinearMap.smul_apply, smul_add, smul_add, smul_smul, smul_smul,
    show (1 / (2 * l) : ℂ) * β ^ 2 = β ^ 2 / (2 * l) by ring,
    show (1 / (2 * l) : ℂ) * (2 * β) = β / l by ring,
    add_comm (matter N (Y e).conjTranspose * matter N (Y e))]

/-- **The error of the effective gauge theory, with multiplicity.** On a finite lattice without
loops, whose plaquettes are determined by opposite corners, let `0 ≤ D ≤ d`, `‖Y_e‖ ≤ y_e` and
`4 v ≤ λ` for `v = LGT.PenaltySpin.strength`. Sorting decreasingly, if the `j`-th eigenvalue `μ_j`
of the effective Hamiltonian satisfies `2 (μ_j + v) ≤ λ`, the `(n - m + j)`-th eigenvalue of `H`
is within `2 v³/λ² + 2 v²/λ² (μ_j + v²/λ) + d v²/(4 λ²)` of it, where `n` and `m` are the
dimensions of all states and of the gauge-invariant ones. Source: arXiv:1204.6574, lines 176–202;
arXiv:1208.4299, lines 118–146. -/
theorem abs_eigenvalues_sub_le [Fintype V] (h : IsPlaquettes Λ link vert)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (hY : IsHop Λ Q Y) {f : (E → ℕ) × K → ℝ} {Ω β l d : ℝ}
    {y : E → ℝ} (hl : 0 < l) (hy : ∀ e, 0 ≤ y e)
    (hYy : ∀ e, ∀ z : EuclideanSpace ℂ K, ‖Matrix.toEuclideanLin (Y e) z‖ ≤ y e * ‖z‖)
    (hv : 4 * strength N link Ω β y ≤ l) (hd0 : 0 ≤ d)
    (hf : ∀ c ∈ configs N K, 0 ≤ f c ∧ f c ≤ d) {n m : ℕ}
    (hn : Module.finrank ℂ (Space N K) = n)
    (hm : Module.finrank ℂ (gaugeInvariant (gaussSpin N Λ Q)) = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j)
    (hμ : 2 * ((isSymmetric_effective N (Λ := Λ) (Q := Q) h.link_injective f Ω β Y
      l).eigenvalues hm j + strength N link Ω β y) ≤ l) :
    |(((isSymmetric_penalty (isSymmetric_gaussSpin N Λ Q) l).add (isSymmetric_energy N f)).add
          (isSymmetric_perturbation N h.link_injective Ω β Y)).eigenvalues hn i -
        (isSymmetric_effective N h.link_injective f Ω β Y l).eigenvalues hm j| ≤
      2 * strength N link Ω β y ^ 3 / l ^ 2 + 2 * strength N link Ω β y ^ 2 / l ^ 2 *
        ((isSymmetric_effective N h.link_injective f Ω β Y l).eigenvalues hm j +
          strength N link Ω β y ^ 2 / l) +
        d * strength N link Ω β y ^ 2 / (4 * l ^ 2) := by
  have hD0 : ∀ x : Space N K, 0 ≤ RCLike.re ⟪x, energy N f x⟫_ℂ := fun x ↦ by
    rw [re_inner_energy]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hf c c.property).1 (by positivity)
  have hd : ∀ x : Space N K, RCLike.re ⟪x, energy N f x⟫_ℂ ≤ d * ‖x‖ ^ 2 := fun x ↦ by
    rw [re_inner_energy, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hf c c.property).2 (by positivity)
  have key : ∀ (W : Module.End ℂ (Space N K)) (hW : W = perturbation N link Ω β Y)
      (hWs : W.IsSymmetric) (hμ' : 2 * ((isSymmetric_effectiveWith (isSymmetric_energy N f)
        (commute_gaussSpin_energy N Λ Q f) hWs l 2).eigenvalues hm j +
          strength N link Ω β y) ≤ l * 1),
      |(((isSymmetric_penalty (isSymmetric_gaussSpin N Λ Q) l).add (isSymmetric_energy N f)).add
          hWs).eigenvalues hn i - (isSymmetric_effectiveWith (isSymmetric_energy N f)
            (commute_gaussSpin_energy N Λ Q f) hWs l 2).eigenvalues hm j| ≤
        2 * strength N link Ω β y ^ 3 / (l * 1) ^ 2 +
          2 * strength N link Ω β y ^ 2 / (l * 1) ^ 2 *
          ((isSymmetric_effectiveWith (isSymmetric_energy N f) (commute_gaussSpin_energy N Λ Q f)
            hWs l 2).eigenvalues hm j + strength N link Ω β y ^ 2 / (l * 1)) +
          d * strength N link Ω β y ^ 2 / (l * 2) ^ 2 := by
    intro W hW hWs hμ'
    have hW' := hW.trans (perturbation_eq N link Ω β Y)
    subst hW'
    refine abs_eigenvalues_penalty_add_sub_le (isSymmetric_gaussSpin N Λ Q) hl one_pos
      (gap_gaussSpin N Λ Q) two_ne_zero
      (shifts_terms h (shifts_Lp N Λ Q) (shifts_Lm N Λ Q) (Ω : ℂ) (shifts_raise N hY β)
        (shifts_lower N hY β)) (sum_sq_termShift h hΛ) hWs (strength_nonneg N Ω β hy) (fun x ↦ ?_)
      (by rwa [mul_one]) (isSymmetric_energy N f) (commute_gaussSpin_energy N Λ Q f) hD0 hd hd0
      hn hm hij hμ'
    rw [hW]
    exact norm_perturbation_le N Ω β hy hYy x
  have h1 := key _ rfl (isSymmetric_perturbation N h.link_injective Ω β Y) (by rwa [mul_one])
  have h2 : (l * 2) ^ 2 = 4 * l ^ 2 := by ring
  rw [mul_one, h2] at h1
  exact h1

/-! ### The coefficients -/

section Coefficients

omit [Fintype S] [DecidableEq V] in
/-- **The diagonal term of a corner**: on `|n, n'⟩`,
`n (N + 1 - n) (N' - n') (n' + 1) + (N - n) (n + 1) n' (N' + 1 - n')`. The two summands are the two
orders `L₊L₋ ⊗ L₋L₊` and `L₋L₊ ⊗ L₊L₋`, and both occur; they are exchanged by reversing both
spins. Source: arXiv:1204.6574, line 182, where `H_B'` has the first one. -/
theorem cornerDiagonal_eq (p : S) (i : Fin 4) :
    cornerDiagonal (Lp (K := K) N) (Lm N) link p i =
      compress (configs N K) (diagEnd fun c ↦
        ((c.1 (link p i) * (N (link p i) + 1 - c.1 (link p i)) *
            ((N (link p (i + 1)) - c.1 (link p (i + 1))) * (c.1 (link p (i + 1)) + 1)) +
          (N (link p i) - c.1 (link p i)) * (c.1 (link p i) + 1) *
            (c.1 (link p (i + 1)) *
              (N (link p (i + 1)) + 1 - c.1 (link p (i + 1)))) : ℕ) : ℂ)) := by
  rw [cornerDiagonal, Lp_mul_Lm, Lm_mul_Lp, Lp_mul_Lm, Lm_mul_Lp]
  ext1 x
  ext c
  simp only [LinearMap.add_apply, PiLp.add_apply, mul_apply_eq_comp, compress_diagEnd_apply]
  push_cast
  ring

/-- The exchange of two different links does not vanish when both spins are nonzero. -/
theorem exchange_ne_zero [Nonempty K] {e e' : E} (he : e ≠ e') (hN : N e ≠ 0) (hN' : N e' ≠ 0) :
    Lx (K := K) N e * Lx N e' + Ly N e * Ly N e' ≠ 0 := by
  obtain ⟨k⟩ := ‹Nonempty K›
  intro h
  let n : E → ℕ := Function.update 0 e' 1
  have hne' : n e' = 1 := Function.update_self ..
  have hne : n e = 0 := by rw [show n e = (0 : E → ℕ) e from Function.update_of_ne he ..]; rfl
  have hn : (n, k) ∈ configs N K := (mem_configs N).mpr fun g ↦ by
    by_cases hg : g = e'
    · subst hg
      dsimp only
      omega
    · dsimp only
      rw [show n g = (0 : E → ℕ) g from Function.update_of_ne hg ..]
      exact Nat.zero_le _
  have h1 := congrArg (fun W : Module.End ℂ (Space N K) ↦
    embed (configs N K) (W (EuclideanSpace.single ⟨(n, k), hn⟩ 1))) h
  rw [Lx_mul_Lx_add_Ly_mul_Ly] at h1
  simp only [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, map_smul, map_add,
    Lp, Lm, embed_compress (preserves_up N _), embed_compress (preserves_down N _), embed_single,
    LinearMap.zero_apply, map_zero, down_single, up_single,
    Function.update_of_ne he, hne, Boson.sq_zero,
    zero_mul, Finsupp.single_zero, add_zero] at h1
  rw [smul_eq_zero, or_iff_right (by norm_num), Finsupp.single_eq_zero, mul_eq_zero, mul_eq_zero,
    hne'] at h1
  rcases h1 with h1 | h1 | h1
  · exact Boson.sq_ne_zero (by simpa using hN) h1
  · exact Boson.sq_ne_zero (by simpa using hN') h1
  · exact one_ne_zero h1

omit [DecidableEq V] [Fintype S] in
/-- **The coefficient of the exchange**: with `c = L₋/√2` on one link and `d = L₋/√2` on another
link, `L_x L_x' + L_y L_y' = z (c† d + c d†)` holds for `z = 1` only. Source: arXiv:1204.6574,
lines 168 and 178, which have `Ω (L_x L_x' + L_y L_y')` and `2 Ω (c† d + h.c.)`. -/
theorem exchange_eq_smul_iff [Nonempty K] {e e' : E} (he : e ≠ e') (hN : N e ≠ 0)
    (hN' : N e' ≠ 0) {s : ℂ} (hs : s ^ 2 = 1 / 2) (z : ℂ) :
    Lx (K := K) N e * Lx N e' + Ly N e * Ly N e' =
        z • ((s • Lp N e) * (s • Lm N e') + (s • Lm N e) * (s • Lp N e')) ↔ z = 1 := by
  have h1 : (s • Lp (K := K) N e) * (s • Lm N e') + (s • Lm N e) * (s • Lp N e') =
      Lx N e * Lx N e' + Ly N e * Ly N e' := by
    rw [Lx_mul_Lx_add_Ly_mul_Ly, smul_mul_smul_comm, smul_mul_smul_comm, ← pow_two, hs, smul_add]
  rw [h1]
  refine ⟨fun h2 ↦ ?_, fun h2 ↦ by rw [h2, one_smul]⟩
  have h3 : (1 - z) • (Lx (K := K) N e * Lx N e' + Ly N e * Ly N e') = 0 := by
    rw [sub_smul, one_smul, ← h2, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right (exchange_ne_zero N he hN hN'))).symm

/-- `{L₊, L₋}` has no kernel for a nonzero spin: its values are `2 (l(l+1) - m²) ≥ 2l`. -/
theorem anticommutator_apply_ne_zero {e : E} (hN : N e ≠ 0) {x : Space N K} (hx : x ≠ 0) :
    (Lp N e * Lm N e + Lm N e * Lp N e : Module.End ℂ (Space N K)) x ≠ 0 := by
  intro h
  refine hx (PiLp.ext fun c ↦ ?_)
  have hc := (mem_configs N).mp c.property e
  have h1 := congrFun (congrArg WithLp.ofLp h) c
  rw [Lp_mul_Lm, Lm_mul_Lp, LinearMap.add_apply, PiLp.add_apply, compress_diagEnd_apply,
    compress_diagEnd_apply, ← add_mul, ← Nat.cast_add] at h1
  refine (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr ?_)
  rcases Nat.eq_zero_or_pos ((c : (E → ℕ) × K).1 e) with h0 | h0
  · rw [h0]
    simpa using hN
  · exact (Nat.add_pos_left (Nat.mul_pos h0 (by omega)) _).ne'

omit [Fintype S] in
/-- **The square of the transverse field on the gauge-invariant subspace**:
`P (2 β L_x)² φ = β² (L₊L₋ + L₋L₊) φ`. Source: arXiv:1208.4299, lines 392–395. -/
theorem starProjection_transverse_sq [Finite V] (β : ℝ) (e : E) {φ : Space N K}
    (hφ : φ ∈ gaugeInvariant (gaussSpin N Λ Q)) :
    (gaugeInvariant (gaussSpin N Λ Q)).starProjection
        ((((2 * β : ℂ) • Lx N e) ^ 2 : Module.End ℂ (Space N K)) φ) =
      (β ^ 2 : ℂ) • (Lp N e * Lm N e + Lm N e * Lp N e : Module.End ℂ (Space N K)) φ := by
  cases nonempty_fintype V
  have hG := isSymmetric_gaussSpin N Λ Q
  have h1 : ((2 * β : ℂ) • Lx (K := K) N e) ^ 2 = (β ^ 2 : ℂ) • (Lp N e * Lp N e +
      Lm N e * Lm N e + Lp N e * Lm N e + Lm N e * Lp N e) := by
    rw [Lx, pow_two]
    simp only [smul_mul_smul_comm, mul_add, add_mul, smul_smul]
    module
  have h2 : ends Λ e + ends Λ e ≠ 0 := by
    intro h0
    have h3 := congrArg (fun g : V → ℂ ↦ ∑ v, g v) h0
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ends, Pi.zero_apply,
      Finset.sum_const_zero] at h3
    norm_num at h3
  have h3 : -ends Λ e + -ends Λ e ≠ 0 := by
    rwa [← neg_add, neg_ne_zero]
  have hp := shifts_Lp N Λ Q e
  have hm := shifts_Lm N Λ Q e
  have hpm := hp.mul hm
  have hmp := hm.mul hp
  rw [add_neg_cancel] at hpm
  rw [neg_add_cancel] at hmp
  rw [h1]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add]
  rw [starProjection_apply_eq_zero hG (hp.mul hp) h2 hφ,
    starProjection_apply_eq_zero hG (hm.mul hm) h3 hφ, starProjection_apply_eq_self hpm hφ,
    starProjection_apply_eq_self hmp hφ, add_zero, zero_add]

omit [Fintype S] in
/-- **The coefficient of the square of the transverse field is `β²`**, and no other: for a nonzero
spin and a gauge-invariant `φ ≠ 0`. Source: arXiv:1208.4299, line 394, has `4 β²`. -/
theorem starProjection_transverse_sq_eq_smul_iff [Finite V] (β : ℝ) {e : E} (hN : N e ≠ 0)
    {φ : Space N K} (hφ : φ ∈ gaugeInvariant (gaussSpin N Λ Q)) (hφ0 : φ ≠ 0) (z : ℂ) :
    (gaugeInvariant (gaussSpin N Λ Q)).starProjection
        ((((2 * β : ℂ) • Lx N e) ^ 2 : Module.End ℂ (Space N K)) φ) =
        z • (Lp N e * Lm N e + Lm N e * Lp N e : Module.End ℂ (Space N K)) φ ↔ z = β ^ 2 := by
  rw [starProjection_transverse_sq N β e hφ]
  exact ⟨fun h ↦ (smul_left_injective ℂ (anticommutator_apply_ne_zero N hN hφ0) h).symm,
    fun h ↦ by rw [h]⟩

end Coefficients

end PenaltySpin

end LGT
