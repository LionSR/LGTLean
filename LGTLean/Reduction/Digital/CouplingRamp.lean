/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.DrivenGauge

/-!
# The number of steps for a ramp of the gauge coupling

The gauge coupling moves linearly from a strong coupling `g₀` to a weaker one `g₁`, in the time `T`:
`g(s) = g₀ + (g₁ - g₀) s / T`, `0 < g₁ ≤ g₀` (`LGT.couplingRamp`). In the Kogut–Susskind Hamiltonian
the electric energy has the factor `g(s)²`, the magnetic energy the factor `1 / g(s)²`, and the
masses and hopping amplitudes are constant. With the electric energies at the coupling `g₀` and the
magnetic amplitudes at `g₁` the coefficients are `(g(s)/g₀)²` and `(g₁/g(s))²`
(`LGT.electricRamp`, `LGT.magneticRamp`), with values in `(0, 1]` and the Lipschitz constant
`2 (g₀ - g₁) / (g₁ T)`.

For the symmetric formula of order two over any number of parts, let `A` be the size of a commutator
as in `LGTLean/Reduction/Digital/DrivenGauge.lean`. The error of the state is at most `ε` if
(`LGT.GaugeSystem.IsUnitary.norm_sub_drivenFormula_ramp_le`)

`N² ≥ 2 e ∑_a c_a T² (2 A² T / 3 + (g₀ - g₁) A / (6 g₁)) / ε`,

and the error of the expectation value of a local observable `O` is at most `ε ‖O‖` if
(`LGT.GaugeSystem.IsUnitary.norm_inner_drivenFormula_sub_ramp_le`)

`N² ≥ 4 e c₀ |S₀| (s q + 1)² V_μ(ρ/μ) T² (2 A² T / 3 + (g₀ - g₁) A / (6 g₁)) / ε`,

a number that does not depend on the size of the lattice. The first summand is the error of the
formula, the second one that of the means of the coefficients. The theorems are not taken from a
source.
-/

open Matrix MeasureTheory ManyBody ProductFormula
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-! ### The ramp -/

/-- **The linear ramp of the coupling** from `g₀` to `g₁` in the time `T`, constant before and
after it. -/
def couplingRamp (g₀ g₁ T s : ℝ) : ℝ := g₀ + (g₁ - g₀) * max 0 (min 1 (s / T))

/-- The coefficients of the electric and mass energies: `(g(s)/g₀)²` and `1`. -/
def electricRamp (V E : Type*) (g₀ g₁ T : ℝ) : E ⊕ V → ℝ → ℝ :=
  Sum.elim (fun _ s ↦ (couplingRamp g₀ g₁ T s / g₀) ^ 2) fun _ _ ↦ 1

/-- The coefficients of the loops and the hopping terms: `(g₁/g(s))²` and `1`. -/
def magneticRamp (P H : Type*) (g₀ g₁ T : ℝ) : P ⊕ H → ℝ → ℝ :=
  Sum.elim (fun _ s ↦ (g₁ / couplingRamp g₀ g₁ T s) ^ 2) fun _ _ ↦ 1

/-- The electric energy at the coupling `g(s)` from the one at `g₀`. -/
theorem electricRamp_mul {V E : Type*} {g₀ : ℝ} (hg : g₀ ≠ 0) (g₁ T s c : ℝ) (e : E) :
    electricRamp V E g₀ g₁ T (.inl e) s * (g₀ ^ 2 * c) = couplingRamp g₀ g₁ T s ^ 2 * c := by
  simp only [electricRamp, Sum.elim_inl]
  field_simp

/-- The magnetic amplitude at the coupling `g(s)` from the one at `g₁`. -/
theorem magneticRamp_mul {P H : Type*} {g₁ : ℝ} (hg : g₁ ≠ 0) (g₀ T s c : ℝ) (p : P) :
    magneticRamp P H g₀ g₁ T (.inl p) s * (c / g₁ ^ 2) = c / couplingRamp g₀ g₁ T s ^ 2 := by
  simp only [magneticRamp, Sum.elim_inl, div_pow]
  field_simp

section Ramp

variable {g₀ g₁ T : ℝ} (hg1 : 0 < g₁) (hg : g₁ ≤ g₀) (hT : 0 < T)

include hg in
theorem couplingRamp_mem (s : ℝ) : couplingRamp g₀ g₁ T s ∈ Set.Icc g₁ g₀ := by
  have h0 : 0 ≤ max 0 (min 1 (s / T)) := le_max_left _ _
  have h1 : max 0 (min 1 (s / T)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  constructor <;> unfold couplingRamp <;> nlinarith

include hg hT in
theorem abs_couplingRamp_sub_le (s s' : ℝ) :
    |couplingRamp g₀ g₁ T s - couplingRamp g₀ g₁ T s'| ≤ (g₀ - g₁) / T * |s - s'| := by
  have h1 : |max 0 (min 1 (s / T)) - max 0 (min 1 (s' / T))| ≤ |s / T - s' / T| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  calc _ = (g₀ - g₁) * |max 0 (min 1 (s / T)) - max 0 (min 1 (s' / T))| := by
        rw [couplingRamp, couplingRamp, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
          abs_sub_comm g₁, abs_of_nonneg (sub_nonneg.2 hg)]
    _ ≤ (g₀ - g₁) * |s / T - s' / T| := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hg)
    _ = _ := by rw [← sub_div, abs_div, abs_of_pos hT]; ring

/-- Functions with values in `[-1, 1]` and a Lipschitz constant are slow coefficients. -/
theorem slowCoefficients_of_lipschitz {Y : Type*} {f : Y → ℝ → ℝ} {L : ℝ}
    (h1 : ∀ y s, |f y s| ≤ 1) (hL : ∀ y s s', |f y s - f y s'| ≤ L * |s - s'|) (τ : ℝ) (N : ℕ) :
    SlowCoefficients f τ 0 L N where
  measurable y := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun s s' ↦
    (hL y s s').trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L)
      (abs_nonneg _))).continuous.aestronglyMeasurable
  abs_le := h1
  modulus n _ y s _ s' _ := by
    simpa only [zero_add, add_sub_add_left_eq_sub] using hL y (n * τ + s) (n * τ + s')

/-- The squares of functions with values in `[0, 1]` have twice the Lipschitz constant. -/
private theorem abs_sq_sub_sq_le {a b δ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : |a - b| ≤ δ) : |a ^ 2 - b ^ 2| ≤ 2 * δ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha.1 hb.1)]
  exact mul_le_mul (by linarith [ha.2, hb.2]) h (abs_nonneg _) zero_le_two

include hg1 hg hT

theorem slowCoefficients_electricRamp (V E : Type*) (τ : ℝ) (N : ℕ) :
    SlowCoefficients (electricRamp V E g₀ g₁ T) τ 0 (2 * (g₀ - g₁) / (g₁ * T)) N := by
  have h0 : 0 < g₀ := hg1.trans_le hg
  have hr : ∀ s, couplingRamp g₀ g₁ T s / g₀ ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
    ⟨div_nonneg (hg1.le.trans (couplingRamp_mem hg s).1) h0.le,
      (div_le_one h0).2 (couplingRamp_mem hg s).2⟩
  have hL : 0 ≤ 2 * (g₀ - g₁) / (g₁ * T) := by have := sub_nonneg.2 hg; positivity
  refine slowCoefficients_of_lipschitz ?_ ?_ τ N
  · rintro (e | v) s
    · exact (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_one₀ (hr s).1 (hr s).2)
    · exact abs_one.le
  · rintro (e | v) s s'
    · refine (abs_sq_sub_sq_le (hr s) (hr s') (δ := (g₀ - g₁) / T * |s - s'| / g₁) ?_).trans_eq
        (by field_simp)
      rw [← sub_div, abs_div, abs_of_pos h0]
      exact div_le_div₀ (mul_nonneg (div_nonneg (sub_nonneg.2 hg) hT.le) (abs_nonneg _))
        (abs_couplingRamp_sub_le hg hT s s') hg1 hg
    · simpa [electricRamp] using mul_nonneg hL (abs_nonneg (s - s'))

theorem slowCoefficients_magneticRamp (P H : Type*) (τ : ℝ) (N : ℕ) :
    SlowCoefficients (magneticRamp P H g₀ g₁ T) τ 0 (2 * (g₀ - g₁) / (g₁ * T)) N := by
  have hr0 : ∀ s, 0 < couplingRamp g₀ g₁ T s := fun s ↦ hg1.trans_le (couplingRamp_mem hg s).1
  have hr : ∀ s, g₁ / couplingRamp g₀ g₁ T s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
    ⟨div_nonneg hg1.le (hr0 s).le, (div_le_one (hr0 s)).2 (couplingRamp_mem hg s).1⟩
  have hL : 0 ≤ 2 * (g₀ - g₁) / (g₁ * T) := by have := sub_nonneg.2 hg; positivity
  refine slowCoefficients_of_lipschitz ?_ ?_ τ N
  · rintro (e | v) s
    · exact (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_one₀ (hr s).1 (hr s).2)
    · exact abs_one.le
  · rintro (e | v) s s'
    · refine (abs_sq_sub_sq_le (hr s) (hr s') (δ := (g₀ - g₁) / T * |s - s'| / g₁) ?_).trans_eq
        (by field_simp)
      have e1 : g₁ / couplingRamp g₀ g₁ T s - g₁ / couplingRamp g₀ g₁ T s' =
          (g₁ / couplingRamp g₀ g₁ T s) *
            ((couplingRamp g₀ g₁ T s' - couplingRamp g₀ g₁ T s) / couplingRamp g₀ g₁ T s') := by
        field_simp [(hr0 s).ne', (hr0 s').ne']
      rw [e1, abs_mul, abs_of_nonneg (hr s).1, abs_div, abs_of_pos (hr0 s'), abs_sub_comm]
      exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (hr0 s').le) (hr s).2).trans
        (div_le_div₀ (mul_nonneg (div_nonneg (sub_nonneg.2 hg) hT.le) (abs_nonneg _))
          (abs_couplingRamp_sub_le hg hT s s') hg1 (couplingRamp_mem hg s').1)
    · simpa [magneticRamp] using mul_nonneg hL (abs_nonneg (s - s'))

omit hg in
/-- The error function of the formula of order two for the ramp. -/
private theorem drivenTrotterError_ramp {N : ℕ} (hN : 0 < N) (A : ℝ) :
    drivenTrotterError 1 2 0 (2 * (g₀ - g₁) / (g₁ * T)) T N A =
      T ^ 2 * (2 * A ^ 2 * T / 3 + (g₀ - g₁) * A / (6 * g₁)) / N ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [drivenTrotterError, Nat.factorial]
  push_cast
  field_simp
  ring

end Ramp

/-! ### The number of steps -/

namespace GaugeSystem

namespace IsUnitary

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {S : GaugeSystem Λ D AL AM (Module.End ℂ M)} {τ : ∀ v, AM v}
  [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {P H : Type*} [Fintype P] [Fintype H]
  (h : S.IsUnitary τ b) {qE : E → κ → ℤ}
  (hqE : ∀ c : ℤ, S.IsFluxHeight b fun e k ↦ (qE e k - c).natAbs) {qV : V → κ → ℤ}
  (hqV : ∀ c : ℤ, S.IsSiteHeight τ b fun v k ↦ (qV v k - c).natAbs)
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
  (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) {D₀ : E ⊕ V → Module.End ℂ M} {F : E ⊕ V → ℤ → ℝ}
  (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k)
  {σ : ℝ} (hσ : ∀ i l, |halfSecondDiff (F i) l| ≤ σ) (hσ0 : 0 ≤ σ) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ)
  {s : ℕ} (hs : ∀ a, (termSites plaq hop a).card ≤ s)
  {K : Type*} [DecidableEq K] [Fintype K] (grpD : E ⊕ V → K) (grp : P ⊕ H → K)
  {g₀ g₁ T : ℝ} (hg1 : 0 < g₁) (hg : g₁ ≤ g₀) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
  {W : ℕ → K → UnitaryFlow ℓ²(κ, ℂ)} (hW : IsMeanFlow b D₀ (fluxTerms S τ plaq β hop t) grpD grp
    (electricRamp V E g₀ g₁ T) (magneticRamp P H g₀ g₁ T) (T / N) W)
  {x : ℓ²(κ, ℂ)} {ψ : ℝ → ℓ²(κ, ℂ)} (hψ : IsCoefficientSolution b
    (fun i k ↦ F i (Sum.elim qE qV i k)) (fluxTerms S τ plaq β hop t) (electricRamp V E g₀ g₁ T)
    (magneticRamp P H g₀ g₁ T) x ψ)
  {order : List K} (horder : order.Perm Finset.univ.toList) {m : ℝ} (hm : 0 ≤ m)
  (hx : ∀ i, MulNormLE (fun k ↦ |centralDiff (F i) (Sum.elim qE qV i k)| ^ 2) (m ^ 2 * ‖x‖) x)
  {A : ℝ} (hA : 2 * s * (2 * χ + 3 * (m + 8 * (1 + χ * T) * σ)) = A)
include h hqE hqV hplaq hhop hne hD hσ hσ0 hχ0 hχ hs hg1 hg hT hN hW hψ horder hm hx hA

/-- **The number of steps for a ramp of the coupling, for the state.** Let `σ` bound half the second
differences of the energies `F_i` at the coupling `g₀`, let the terms at every link and vertex have
total norm at most `χ` at the coupling `g₁`, and let every term act on at most `s` links and
vertices. Let `‖|F_i'(q_i)|² x‖ ≤ m² ‖x‖` for the initial state and
`A = 2 s (2 χ + 3 (m + 8 (1 + χ T) σ))`. If
`2 e ∑_a c_a T² (2 A² T / 3 + (g₀ - g₁) A / (6 g₁)) ≤ N² ε`, then `N` steps of the symmetric
formula of order two change the final state by at most `ε ‖x‖`. -/
theorem norm_sub_drivenFormula_ramp_le {ε : ℝ} (hε : 2 * Real.exp 1 * (∑ a, fluxTermBound n β t a) *
      (T ^ 2 * (2 * A ^ 2 * T / 3 + (g₀ - g₁) * A / (6 * g₁))) ≤ N ^ 2 * ε) :
    ‖ψ T - UnitaryFlow.drivenFormula W (suzukiList order 0) (T / N) N x‖ ≤ ε * ‖x‖ := by
  have hcount : ∀ k, order.count k = 1 := fun k ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ k))]
  refine (h.norm_sub_drivenFormula_untruncated_le hqE hqV plaq β hop t hplaq hhop hne hD hσ grpD grp
    hσ0 hχ0 hχ hs (slowCoefficients_electricRamp hg1 hg hT V E _ _)
    (slowCoefficients_magneticRamp hg1 hg hT P H _ _) hT.le hN hW hψ (γ := 1) le_rfl
    (fun i ↦ by simpa [hcount i] using weight_suzukiList_le order 0 i) (p := 2) one_le_two
    (fun A ↦ by simpa only [gen_eq_sum A horder] using isOrder_suzukiList A order 0) hm hx).trans ?_
  have e1 : 2 * s * (2 * χ + 3 * (m + 4 * (2 : ℕ) * (1 + 1 * χ * T) * σ)) = A := by
    rw [← hA]; push_cast; ring
  rw [e1, drivenTrotterError_ramp hg1 hT hN]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  have hN2 : (0 : ℝ) < N ^ 2 := pow_pos (Nat.cast_pos.2 hN) 2
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hN2]
  linarith

variable {q : ℕ} (hq : ∀ i, ({a | i ∈ termSites plaq hop a} : Finset (P ⊕ H)).card ≤ q)
  {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hc₀ : ∀ a, fluxTermBound n β t a ≤ c₀)
  {S₀ : Finset (P ⊕ H)} {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ
    (influenceSet b (fluxTerms S τ plaq β hop t) (fun i k ↦ F i (Sum.elim qE qV i k))
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) a))
  {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {d : ℕ}
  (hball : ∀ a ∈ S₀, ∀ R : ℕ,
    ((graphBall (termGraph plaq hop) a R).card : ℝ) ≤ C * (1 + R) ^ d)
include hq hc0 hc₀ hO hμ hball

/-- **The number of steps for a ramp of the coupling, for a local observable.** In the setting of
`LGT.GaugeSystem.IsUnitary.norm_sub_drivenFormula_ramp_le` with `k` parts let the bounded observable
`O` commute with the terms outside `S₀` and with the energies that they change, let the terms at
every link and vertex be at most `q`, of norm at most `c₀`, and let the balls of radius `r` around
the terms of `S₀` have at most `C (1 + r)^d` elements. With `ρ = 2 e^μ s χ (1 + k) T` and
`V_μ(u) = C d! (2 + u)^d / (1 - e^{-μ})^{d+1}` let
`4 e c₀ |S₀| (s q + 1)² V_μ(ρ/μ) T² (2 A² T / 3 + (g₀ - g₁) A / (6 g₁)) ≤ N² ε`. Then `N` steps of
the symmetric formula change the final expectation value of `O` by at most `ε ‖O‖ ‖x‖²`. The number
of steps does not depend on the size of the lattice. -/
theorem norm_inner_drivenFormula_sub_ramp_le {ε : ℝ} (hε : 4 * Real.exp 1 * c₀ * S₀.card *
      ((s * q + 1) ^ 2 * coneVolume C μ d
        (2 * (Real.exp μ * (s * χ)) * ((1 + Fintype.card K) * T) / μ)) *
      (T ^ 2 * (2 * A ^ 2 * T / 3 + (g₀ - g₁) * A / (6 * g₁))) ≤ N ^ 2 * ε) :
    ‖⟪UnitaryFlow.drivenFormula W (suzukiList order 0) (T / N) N x,
        O (UnitaryFlow.drivenFormula W (suzukiList order 0) (T / N) N x)⟫_ℂ -
      ⟪ψ T, O (ψ T)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  have hcount : ∀ k, order.count k = 1 := fun k ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ k))]
  refine (h.norm_inner_drivenFormula_sub_untruncated_le_of_forall hqE hqV plaq β hop t hplaq hhop
    hne hD hσ grpD grp hσ0 hχ0 hχ hs (slowCoefficients_electricRamp hg1 hg hT V E _ _)
    (slowCoefficients_magneticRamp hg1 hg hT P H _ _) hT.le hN hW hψ (γ := 1) le_rfl
    (fun i ↦ by simpa [hcount i] using weight_suzukiList_le order 0 i) (p := 2) one_le_two
    (fun A ↦ by simpa only [gen_eq_sum A horder] using isOrder_suzukiList A order 0) hm hq hc0 hc₀
    hO hμ hball le_rfl (by have := sub_nonneg.2 hg; positivity) hx).trans ?_
  have e1 : 2 * s * (2 * χ + 3 * (m + 4 * (2 : ℕ) * (1 + 1 * χ * T) * σ)) = A := by
    rw [← hA]; push_cast; ring
  rw [e1, drivenTrotterError_ramp hg1 hT hN, mul_one]
  have hN2 : (0 : ℝ) < N ^ 2 := pow_pos (Nat.cast_pos.2 hN) 2
  have h1 := (div_le_iff₀ hN2).2 (hε.trans_eq (mul_comm _ _))
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
    (norm_nonneg O)) (sq_nonneg ‖x‖))
  ring

end IsUnitary

end GaugeSystem

end LGT

end
