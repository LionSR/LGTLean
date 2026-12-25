/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalProductFormula
import LGTLean.Reduction.LocalTruncation

/-!
# Local observables of a circuit on finite registers

Let `H = Σ_e φ_e(m_e) + Σ_k h_k` be a local Hamiltonian as in
`LGTLean/Reduction/LocalTruncation.lean`: the `m_e` are integer-valued functions of the
configuration, the `φ_e` arbitrary functions, unbounded in general, and the `h_k` bounded hopping
terms that change the `m_e` with `e ∈ S(k)` by at most one. A digital simulation of `H` keeps the
levels `|m_e| < M` of every `e` and applies `r` times the circuit

`C = e^{-iτ h̃_{k_m}} ⋯ e^{-iτ h̃_{k_1}} Π_e e^{-iτ φ_e(m_e) 1{|m_e| < M}}`, `h̃_k = P_k h_k P_k`,

with one gate for every term, in any order (`LGT.FluxTail.circuit`). For a solution `u` of
`u' = -i H u` that starts in the configurations with `|m_e| < a`, for `M = a + D + 1` and `t = r τ`,
and for an observable `O` localized in `Y`,

`|⟨u(t), O u(t)⟩ - ⟨C^r u(0), O C^r u(0)⟩| ≤ ‖O‖ ‖u(0)‖² (2 √(2|Y|) e^{w - D}
  + 8 t |Y| n J √q e^{2 (qn)³ J t + (w - D)/2}
  + t τ |Y| n (4 q n J² + J q ω) e^{2 (qn)² J (t + τ)})`,

`w = sinh(1) q n J t`, where `‖h_k‖ ≤ J`, every `e` belongs to at most `n` supports, every support
has at most `q` elements, and `ω` bounds the change of `φ_e` between neighbouring levels
(`LGT.FluxTail.norm_local_observable_sub_circuit_le`). **The number of sites, links and terms does
not enter.** So for a fixed time and accuracy both the number of levels of a register and the number
of steps are fixed, whatever the size of the lattice
(`LGT.FluxTail.norm_local_observable_sub_circuit_le_of_register`), and the depth of the circuit is
fixed as well, since the gates of a step can be ordered in a number of layers that depends on `q`
and `n` only.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.circuit` — one step of the circuit on the registers.

## Main results

* `LGT.FluxTail.norm_lie_siteOp_le` — the commutator of the on-site energy with a truncated hopping
  term.
* `LGT.FluxTail.commute_cut_circuit` — the circuit preserves the register.
* `LGT.FluxTail.norm_local_observable_sub_circuit_le` — **the error is independent of the volume**.
* `LGT.FluxTail.norm_local_observable_sub_circuit_le_of_register` — **the number of levels and the
  number of steps for a given accuracy are independent of the volume**.
-/

open Finset ManyBody
open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

variable {X E K : Type*}

/-! ### The commutator with the on-site energy -/

/-- The commutator of a bounded function `G` with `1_B (A + A†) 1_B`, `(A ψ)(x) = c(x) ψ(σ x)`, sees
only the change of `G` in a hop that stays in `B`. -/
theorem norm_lie_mulOp_cut_hop_le {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C) {B : Set X} {c : X → ℂ}
    {β : ℝ} (hc : ∀ x, ‖c x‖ ≤ β) (σ : Equiv.Perm X) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ x ∈ B, σ x ∈ B → |G x - G (σ x)| ≤ w) :
    ‖⁅mulOp G C hG, cut B * (hopOp c hc σ + ContinuousLinearMap.adjoint (hopOp c hc σ)) * cut B⁆‖ ≤
      2 * |β| * w := by
  classical
  set A := hopOp c hc σ with hA
  set c' : X → ℂ := fun x ↦
    if x ∈ B ∧ σ x ∈ B then ((G x - G (σ x) : ℝ) : ℂ) * c x else 0 with hc'
  have hc'n : ∀ x, ‖c' x‖ ≤ w * |β| := fun x ↦ by
    simp only [hc']
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hw x h.1 h.2) ((hc x).trans (le_abs_self β)) (norm_nonneg _) hw0
    · rw [norm_zero]
      positivity
  have h1 : ⁅mulOp G C hG, cut B * A * cut B⁆ = hopOp c' hc'n σ := by
    rw [Ring.lie_def]
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
    change (G x : ℂ) * cut B (A (cut B ψ)) x - cut B (A (cut B (mulOp G C hG ψ))) x =
      c' x * ψ (σ x)
    by_cases hx : x ∈ B
    · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, hA, hopOp_apply, hopOp_apply]
      by_cases hx' : σ x ∈ B
      · rw [cut_apply_of_mem hx', cut_apply_of_mem hx', mulOp_apply]
        simp only [hc', ite_eq_left (And.intro hx hx')]
        push_cast
        ring
      · rw [cut_apply_of_notMem hx', cut_apply_of_notMem hx']
        simp [hc', hx']
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
      simp [hc', hx]
  have hsG : star (mulOp G C hG) = mulOp G C hG := isSelfAdjoint_mulOp G C hG
  have hsB : star (cut B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) = cut B := isSelfAdjoint_mulOp _ _ _
  have h2 : ⁅mulOp G C hG, cut B * star A * cut B⁆ = -star ⁅mulOp G C hG, cut B * A * cut B⁆ := by
    simp only [Ring.lie_def, star_sub, star_mul, hsG, hsB, neg_sub, mul_assoc]
  have h3 : ⁅mulOp G C hG, cut B * (A + star A) * cut B⁆ =
      ⁅mulOp G C hG, cut B * A * cut B⁆ + ⁅mulOp G C hG, cut B * star A * cut B⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  have h4 : ‖⁅mulOp G C hG, cut B * A * cut B⁆‖ ≤ |β| * w := by
    rw [h1]
    refine (norm_hopOp_le _ _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity), mul_comm]
  change ‖⁅mulOp G C hG, cut B * (A + star A) * cut B⁆‖ ≤ _
  rw [h3, h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_star]
  linarith

variable [Fintype E]

/-- The total on-site energy of the registers. -/
theorem abs_sum_siteEnergy_le (m : E → X → ℤ) (φ : E → ℤ → ℝ) (M : ℕ) (x : X) :
    |∑ e, siteEnergy m φ M e x| ≤ ∑ e, ∑ z ∈ Icc (-(M : ℤ)) M, |φ e z| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ abs_siteEnergy_le m φ M e x)

theorem sum_siteOp_eq (m : E → X → ℤ) (φ : E → ℤ → ℝ) (M : ℕ) :
    ∑ e, siteOp m φ M e = mulOp (fun x ↦ ∑ e, siteEnergy m φ M e x) _
      (abs_sum_siteEnergy_le m φ M) := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, mulOp_apply, Complex.ofReal_sum, sum_mul]
  rfl

variable [DecidableEq E] [Fintype K]
  {𝔄 : LocalNet ℂ E (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {𝓗 : HopData X K} {m : E → X → ℤ}
  {φ : E → ℤ → ℝ} {S : K → Finset E} {M : ℕ}

omit [DecidableEq E] [Fintype K] in
/-- **The commutator of the on-site energy with a truncated hopping term**: it is bounded by the
change of the `φ_e`, `e ∈ S(k)`, between neighbouring levels, whatever the size of the `φ_e` and the
number of sites. -/
theorem norm_lie_siteOp_le (h : IsLocalHop 𝔄 𝓗 m φ S) {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ∀ e z z', |z| < (M : ℤ) → |z'| < (M : ℤ) → |z - z'| ≤ 1 → |φ e z - φ e z'| ≤ ω) {q : ℕ}
    (hq : ∀ k, (S k).card ≤ q) (k : K) :
    ‖⁅∑ e, siteOp m φ M e, cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M)⁆‖ ≤
      2 * |𝓗.bound k| * (q * ω) := by
  classical
  rw [sum_siteOp_eq]
  refine norm_lie_mulOp_cut_hop_le _ _ _ (by positivity) fun x hx hx' ↦ ?_
  have h1 : ∑ e, siteEnergy m φ M e x - ∑ e, siteEnergy m φ M e (𝓗.perm k x) =
      ∑ e ∈ S k, (φ e (m e x) - φ e (m e (𝓗.perm k x))) := by
    rw [← sum_sub_distrib]
    symm
    refine (sum_congr rfl fun e he ↦ ?_).trans (sum_subset (subset_univ (S k)) fun e _ he ↦ ?_)
    · rw [siteEnergy, siteEnergy, ite_eq_left (hx e he), ite_eq_left (hx' e he)]
    · rw [siteEnergy, siteEnergy, h.eq_of_notMem k e he, sub_self]
  rw [h1]
  calc _ ≤ ∑ e ∈ S k, |φ e (m e x) - φ e (m e (𝓗.perm k x))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ S k, ω := sum_le_sum fun e he ↦ hω e _ _ (hx e he) (hx' e he) (by
        rw [abs_sub_comm]
        exact h.abs_sub_le k e x)
    _ = (S k).card * ω := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hq k) hω0

/-- The change of `(g²/2) z²` between neighbouring levels of a register. -/
theorem abs_sq_sub_sq_le (g : ℝ) {M : ℕ} {z z' : ℤ} (hz : |z| < (M : ℤ)) (hz' : |z'| < (M : ℤ))
    (h : |z - z'| ≤ 1) : |g ^ 2 / 2 * (z : ℝ) ^ 2 - g ^ 2 / 2 * (z' : ℝ) ^ 2| ≤ g ^ 2 * M := by
  have h1 : |(z : ℝ) + z'| ≤ 2 * M := by
    have h2 : |z + z'| ≤ 2 * M := (abs_add_le z z').trans (by omega)
    exact_mod_cast h2
  have h2 : |(z : ℝ) - z'| ≤ 1 := by exact_mod_cast h
  calc _ = g ^ 2 / 2 * (|(z : ℝ) + z'| * |(z : ℝ) - z'|) := by
        rw [← abs_mul, ← abs_of_nonneg (by positivity : 0 ≤ g ^ 2 / 2), ← abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ g ^ 2 / 2)]
        congr 1
        ring
    _ ≤ g ^ 2 / 2 * (2 * M * 1) := by gcongr
    _ = _ := by ring

/-! ### The circuit -/

/-- **One step of the circuit** on the registers `|m_e| < M`: the phases of the on-site energies,
and then one gate `e^{-iτ P_k h_k P_k}` for every term, in the order of the list `l`. -/
def circuit (𝓗 : HopData X K) (m : E → X → ℤ) (φ : E → ℤ → ℝ) (S : K → Finset E) (M : ℕ)
    (l : List K) (τ : ℝ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  circuitStep (∑ e, siteOp m φ M e)
    (fun k ↦ cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M)) l τ

omit [DecidableEq E] [Fintype K] [Fintype E] in
theorem isSelfAdjoint_cut_hop (𝓗 : HopData X K) (m : E → X → ℤ) (S : K → Finset E) (M : ℕ)
    (k : K) : IsSelfAdjoint (cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M)) := by
  have h1 := (isSelfAdjoint_hop 𝓗 k).conjugate (cut (localBox m (S k) M))
  have hs : star (cut (localBox m (S k) M)) = cut (localBox m (S k) M) := isSelfAdjoint_mulOp _ _ _
  rwa [hs] at h1

omit [Fintype E] [DecidableEq E] [Fintype K] in
theorem isSelfAdjoint_siteOp (m : E → X → ℤ) (φ : E → ℤ → ℝ) (M : ℕ) (e : E) :
    IsSelfAdjoint (siteOp m φ M e) :=
  isSelfAdjoint_mulOp _ _ _

omit [DecidableEq E] in
theorem simulator_zero_eq (h : IsLocalHop 𝔄 𝓗 m φ S) (M : ℕ) :
    simulator h (N := fun _ ↦ 0) (fun _ ↦ zero_mem _) M = ∑ e, siteOp m φ M e +
      ∑ k, cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M) := by
  rw [simulator, LocalNet.Interaction.hamiltonian]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  change cut _ * (hop 𝓗 k + 0) * cut _ = _
  rw [add_zero]

omit [DecidableEq E] [Fintype K] in
/-- **The circuit preserves the register** `|m_e| < M` for all `e`. -/
theorem commute_cut_circuit (h : IsLocalHop 𝔄 𝓗 m φ S) (M : ℕ) (l : List K) (τ : ℝ) :
    Commute (cut (localBox m univ M)) (circuit 𝓗 m φ S M l τ) :=
  commute_circuitStep (Commute.sum_right _ _ _ fun _ _ ↦ commute_mulOp _ _ _ _)
    (fun k ↦ h.commute_cut_conj M (h.hop_mem k)) l τ

/-! ### Local observables -/

omit [DecidableEq E] [Fintype K] in
/-- The expectation value of an observable after `r` steps of the circuit. -/
theorem inner_circuit_pow_eq (𝓗 : HopData X K) (m : E → X → ℤ) (φ : E → ℤ → ℝ)
    (S : K → Finset E) (M : ℕ) (l : List K) (τ : ℝ) (r : ℕ) (Z : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (ψ : ℓ²(X, ℂ)) :
    inner ℂ ψ ((productStep (∑ e, siteOp m φ M e)
      (fun k ↦ cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M)) l τ)^[r] Z ψ) =
      inner ℂ ((circuit 𝓗 m φ S M l τ ^ r) ψ) (Z ((circuit 𝓗 m φ S M l τ ^ r) ψ)) := by
  have h1 := iterate_productStep_eq (D := ∑ e, siteOp m φ M e)
    (isSelfAdjoint_sum _ fun e _ ↦ isSelfAdjoint_siteOp m φ M e) (isSelfAdjoint_cut_hop 𝓗 m S M)
    l τ r Z
  rw [h1]
  change inner ℂ ψ ((star (circuit 𝓗 m φ S M l τ ^ r) * Z * circuit 𝓗 m φ S M l τ ^ r) ψ) = _
  generalize circuit 𝓗 m φ S M l τ ^ r = C
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_inner_right C ψ (Z (C ψ))

/-- The error of the product formula for the simulator on a local observable. -/
theorem norm_iterate_productStep_sub_simulator_le (h : IsLocalHop 𝔄 𝓗 m φ S)
    {J : ℝ} (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J) (hJ0 : 0 ≤ J) {n q : ℕ}
    (hn : ∀ e, (univ.filter fun k ↦ e ∈ S k).card ≤ n) (hq : ∀ k, (S k).card ≤ q) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hω : ∀ e z z', |z| < (M : ℤ) → |z'| < (M : ℤ) → |z - z'| ≤ 1 →
      |φ e z - φ e z'| ≤ ω)
    {Y : Finset E} {Z : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hZ : Z ∈ 𝔄.region Y) {l : List K}
    (hl : l.Nodup) (hl' : ∀ k, k ∈ l) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) :
    ‖(productStep (∑ e, siteOp m φ M e) (fun k ↦ cut (localBox m (S k) M) * hop 𝓗 k *
        cut (localBox m (S k) M)) l τ)^[r] Z -
        conjEvolution (simulator h (N := fun _ ↦ 0) (fun _ ↦ zero_mem _) M) (r * τ) Z‖ ≤
      ‖Z‖ * (r * τ * τ * (Y.card * n) * (4 * (q * n) * J ^ 2 + J * (q * ω)) *
        Real.exp (2 * (q * n) ^ 2 * J * (r * τ + τ))) := by
  classical
  have hP : ∀ k, cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M) ∈ 𝔄.region (S k) :=
    fun k ↦ mul_mem (mul_mem (h.cut_mem _ _) (h.hop_mem k)) (h.cut_mem _ _)
  have hPn : ∀ k, ‖cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M)‖ ≤ J := fun k ↦
    (norm_conj_cut_le _ _).trans ((norm_hop_le 𝓗 k).trans (hJ k))
  have h2 := LocalNet.norm_iterate_productStep_sub_le (𝔄 := 𝔄) (γ := J * (q * ω))
    (fun e ↦ h.siteOp_mem M e) (isSelfAdjoint_siteOp m φ M) hP
    (isSelfAdjoint_cut_hop 𝓗 m S M) hJ0 hPn (by positivity)
    (fun k ↦ (norm_lie_siteOp_le h hω0 hω hq k).trans
      (mul_le_mul_of_nonneg_right (hJ k) (by positivity)))
    (card_near_le hn hq) hl hl' hZ hτ r
  rw [simulator_zero_eq]
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h4 : ((reach S Y 0).card : ℝ) ≤ Y.card * n := by exact_mod_cast card_reach_zero_le hn Y
  push_cast
  gcongr

/-- The comparison of the expectation values in the simulator and after the circuit. -/
theorem norm_inner_simulator_sub_circuit_le (h : IsLocalHop 𝔄 𝓗 m φ S)
    {J : ℝ} (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J) (hJ0 : 0 ≤ J) {n q : ℕ}
    (hn : ∀ e, (univ.filter fun k ↦ e ∈ S k).card ≤ n) (hq : ∀ k, (S k).card ≤ q) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hω : ∀ e z z', |z| < (M : ℤ) → |z'| < (M : ℤ) → |z - z'| ≤ 1 →
      |φ e z - φ e z'| ≤ ω)
    {Y : Finset E} {Z : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hZ : Z ∈ 𝔄.region Y) {l : List K}
    (hl : l.Nodup) (hl' : ∀ k, k ∈ l) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) (ψ : ℓ²(X, ℂ)) :
    ‖inner ℂ ψ (conjEvolution (simulator h (N := fun _ ↦ 0) (fun _ ↦ zero_mem _) M) (r * τ) Z ψ) -
      inner ℂ ((circuit 𝓗 m φ S M l τ ^ r) ψ) (Z ((circuit 𝓗 m φ S M l τ ^ r) ψ))‖ ≤
      ‖Z‖ * ‖ψ‖ ^ 2 * (r * τ * τ * (Y.card * n) * (4 * (q * n) * J ^ 2 + J * (q * ω)) *
        Real.exp (2 * (q * n) ^ 2 * J * (r * τ + τ))) := by
  have h2 := norm_iterate_productStep_sub_simulator_le h hJ hJ0 hn hq hω0 hω hZ hl hl' hτ r
  rw [← inner_circuit_pow_eq, ← inner_sub_right, ← sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans ?_
  rw [norm_sub_rev]
  generalize r * τ * τ * (Y.card * n) * (4 * (q * n) * J ^ 2 + J * (q * ω)) *
    Real.exp (2 * (q * n) ^ 2 * J * (r * τ + τ)) = c at h2 ⊢
  calc _ ≤ ‖ψ‖ * (‖Z‖ * c * ‖ψ‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

omit [Fintype E] [DecidableEq E] [Fintype K] in
/-- Rearrangement of the bound of the truncation without errors of the terms. -/
private theorem bound_eq (y D J s t b N p : ℝ) :
    2 * √(2 * y) * Real.exp (s * b * J * t - D) + t * N * (8 * J * p *
        Real.exp (2 * b ^ 3 * (J + 0) * t + (s * b * J * t - D) / 2) +
        2 * 0 * Real.exp (2 * b ^ 2 * (J + 0) * t)) =
      2 * √(2 * y) * Real.exp (s * b * (J * t) - D) +
        8 * N * p * (J * t) * Real.exp (2 * b ^ 3 * (J * t) + (s * b * (J * t) - D) / 2) := by
  rw [show s * b * J * t = s * b * (J * t) by ring,
    show 2 * b ^ 3 * (J + 0) * t = 2 * b ^ 3 * (J * t) by ring]
  ring

/-- **The error of a digital simulation of a local observable does not depend on the volume.** Let
`u' = -i H u` in `ℓ²(X)` with `u(0)` supported on `|m_e| < a`, let `‖h_k‖ ≤ J`, let every `e` belong
to at most `n` supports and every support have at most `q` elements, let `M = a + D + 1`, and let
`|φ_e(z) - φ_e(z')| ≤ ω` for `|z|, |z'| < M`, `|z - z'| ≤ 1`. Then `r` steps of length `τ` of the
circuit on the registers `|m_e| < M` reproduce the expectation value of `O`, localized in `Y`, at
the time `t = r τ` up to

`‖O‖ ‖u(0)‖² (2 √(2|Y|) e^{w - D} + 8 t |Y| n J √q e^{2 (qn)³ J t + (w - D)/2}
  + t τ |Y| n (4 q n J² + J q ω) e^{2 (qn)² J (t + τ)})`, `w = sinh(1) q n J t`. -/
theorem norm_local_observable_sub_circuit_le (h : IsLocalHop 𝔄 𝓗 m φ S) {J : ℝ}
    (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J) (hJ0 : 0 ≤ J) {n q : ℕ}
    (hn : ∀ e, (univ.filter fun k ↦ e ∈ S k).card ≤ n) (hq : ∀ k, (S k).card ≤ q)
    {u g : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t) (hg : ∀ t x, g t x = 𝓗.act (u t) x) {a : ℕ}
    (h0 : ∀ e x, (a : ℤ) ≤ |m e x| → u 0 x = 0) (D : ℕ) {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ∀ e z z', |z| < ((a + D + 1 : ℕ) : ℤ) → |z'| < ((a + D + 1 : ℕ) : ℤ) → |z - z'| ≤ 1 →
      |φ e z - φ e z'| ≤ ω)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y) {l : List K}
    (hl : l.Nodup) (hl' : ∀ k, k ∈ l) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) :
    ‖inner ℂ (u (r * τ)) (O (u (r * τ))) -
        inner ℂ ((circuit 𝓗 m φ S (a + D + 1) l τ ^ r) (u 0))
          ((cut (localBox m Y (a + D + 1)) * O * cut (localBox m Y (a + D + 1)))
            ((circuit 𝓗 m φ S (a + D + 1) l τ ^ r) (u 0)))‖ ≤
      ‖O‖ * ‖u 0‖ ^ 2 *
        (2 * √(2 * Y.card) * Real.exp (Real.sinh 1 * (q * n) * (J * (r * τ)) - D) +
          8 * (Y.card * n) * √q * (J * (r * τ)) * Real.exp (2 * (q * n) ^ 3 * (J * (r * τ)) +
            (Real.sinh 1 * (q * n) * (J * (r * τ)) - D) / 2) +
          r * τ * τ * (Y.card * n) * (4 * (q * n) * J ^ 2 + J * (q * ω)) *
            Real.exp (2 * (q * n) ^ 2 * J * (r * τ + τ))) := by
  classical
  have h1 := norm_local_observable_sub_le_of_sparse h (N := fun _ ↦ 0) (fun _ ↦ zero_mem _)
    (fun _ ↦ IsSelfAdjoint.zero _) hJ le_rfl hJ0 (fun _ ↦ norm_zero.le) hn hq hu hg h0 D hO (r * τ)
  rw [abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) * τ), bound_eq] at h1
  have h3 := norm_inner_simulator_sub_circuit_le h hJ hJ0 hn hq hω0 hω
    (mul_mem (mul_mem (h.cut_mem Y (a + D + 1)) hO) (h.cut_mem Y (a + D + 1))) hl hl' hτ r (u 0)
  have h4 := h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (norm_conj_cut_le (localBox m Y (a + D + 1)) O) (by positivity)) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h4).trans (le_of_eq ?_))
  rw [← mul_add]

/-- **The number of levels and the number of steps for a given accuracy do not depend on the
volume.** In the situation of `LGT.FluxTail.norm_local_observable_sub_circuit_le`, let `t ≥ 0`,
`ε > 0`,

`D ≥ (4 (qn)³ + 2 qn) J t + 2 log(1 + κ/ε)`, `κ = 2 √(2|Y|) + 8 n |Y| √q J t`, and
`r ≥ t² |Y| n (4 q n J² + J q ω) e^{4 (qn)² J t} / ε`, `r ≥ 1`.

Then `r` steps of the circuit on the registers `|m_e| < a + D + 1` reproduce the expectation value
of `O` at the time `t` up to `2 ε ‖O‖ ‖u(0)‖²`. -/
theorem norm_local_observable_sub_circuit_le_of_register (h : IsLocalHop 𝔄 𝓗 m φ S) {J : ℝ}
    (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J) (hJ0 : 0 ≤ J) {n q : ℕ}
    (hn : ∀ e, (univ.filter fun k ↦ e ∈ S k).card ≤ n) (hq : ∀ k, (S k).card ≤ q)
    {u g : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t) (hg : ∀ t x, g t x = 𝓗.act (u t) x) {a : ℕ}
    (h0 : ∀ e x, (a : ℤ) ≤ |m e x| → u 0 x = 0) {D : ℕ} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ∀ e z z', |z| < ((a + D + 1 : ℕ) : ℤ) → |z'| < ((a + D + 1 : ℕ) : ℤ) → |z - z'| ≤ 1 →
      |φ e z - φ e z'| ≤ ω)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y) {l : List K}
    (hl : l.Nodup) (hl' : ∀ k, k ∈ l) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (hD : (4 * (q * n) ^ 3 + 2 * (q * n)) * (J * t) + 2 * Real.log
      (1 + (2 * √(2 * Y.card) + 8 * (Y.card * n) * √q * (J * t)) / ε) ≤ D)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : t ^ 2 * (Y.card * n) * (4 * (q * n) * J ^ 2 + J * (q * ω)) *
      Real.exp (4 * (q * n) ^ 2 * J * t) / ε ≤ r) :
    ‖inner ℂ (u t) (O (u t)) -
        inner ℂ ((circuit 𝓗 m φ S (a + D + 1) l (t / r) ^ r) (u 0))
          ((cut (localBox m Y (a + D + 1)) * O * cut (localBox m Y (a + D + 1)))
            ((circuit 𝓗 m φ S (a + D + 1) l (t / r) ^ r) (u 0)))‖ ≤
      2 * ε * (‖O‖ * ‖u 0‖ ^ 2) := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrt : (r : ℝ) * (t / r) = t := by field_simp
  have hτt : t / r ≤ t := div_le_self ht (by exact_mod_cast hr1)
  have hτ0 : 0 ≤ t / r := by positivity
  have h1 := norm_local_observable_sub_circuit_le h hJ hJ0 hn hq hu hg h0 D hω0 hω hO hl hl' hτ0 r
  rw [hrt] at h1
  refine h1.trans ?_
  rw [mul_comm (2 * ε)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs0 : 0 ≤ J * t := by positivity
  have hP := register_bound (b := q * n) (N := Y.card * n) (by positivity) (by positivity)
    (Real.sqrt_nonneg q) hs0 hε hD
  have hS : t * (t / r) * (Y.card * n) * (4 * (q * n) * J ^ 2 + J * (q * ω)) *
      Real.exp (2 * (q * n) ^ 2 * J * (t + t / r)) ≤ ε := by
    calc _ ≤ t * (t / r) * (Y.card * n) * (4 * (q * n) * J ^ 2 + J * (q * ω)) *
          Real.exp (4 * (q * n) ^ 2 * J * t) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have h2 : 0 ≤ 2 * ((q : ℝ) * n) ^ 2 * J := by positivity
          nlinarith
      _ = (t ^ 2 * (Y.card * n) * (4 * (q * n) * J ^ 2 + J * (q * ω)) *
          Real.exp (4 * (q * n) ^ 2 * J * t) / ε) * ε / r := by
          field_simp
      _ ≤ r * ε / r := by gcongr
      _ = ε := by field_simp
  linarith

end FluxTail

end LGT
