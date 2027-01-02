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

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points. A
`LocalNet ℂ V A` assigns to every finite region of sites a subalgebra of `A`, increasing with the
region, such that the algebras of disjoint regions commute; let `𝔄` be such a net.
`HasTerms 𝔄 g M H` means `H = ∑ x, T x`, where each `T x` is self-adjoint, lies in the algebra of
the ball of radius one about `x`, and has norm at most `M`.

For Hermitian matrices `H t`, a direction `F`, a filter index `p` and a bandwidth `s`,
`IsTransport p s H F U` says that the unitary `U` is a limit, along uniform subdivisions of `[0, 1]`
with mesh tending to zero, of the ordered products of the exponentials `exp (i δ K_t)`. Here
`K_t = generator p s (H t) F` is the filtered generator of the spectral flow. Suppose that `F` and
all `H t`, `0 ≤ t < 1`, satisfy `HasTerms 𝔄 g M`. Let `p ≥ 1`, `s > 0`, and let `O` and `X` be
operators in the algebras of regions `R` and `Z` such that `Z` has distance at least `d` from `R`.
Then

    ‖[X, U* O U]‖ ≤ 2 e^{2 J} |Z| exp (-(κ / p) d ^ (p / (p + 1))) ‖O‖ ‖X‖,

where `J = generatorStrength s D m M` and `κ = rateBase s D m M > 0` depend only on `s`, `D`, `m`
and `M`. The bound does not depend on the size of `R`, on the total number of sites or on the
dimension of the Hilbert space. No spectral gap is assumed. The gap is only needed for `U` to carry
low-energy subspaces into each other (`IsTransport.mapsTo`).

For the proof write the generator of the flow as a sum over the sites `x` and the radii `r` of the
differences of the generators for the Hamiltonian cut off to balls of the radii `r` and `r - 1`
about `x` (`shell`). By the Lieb–Robinson bound these decay in `r`, so that the sum is an
interaction of bounded strength, which propagates tails.

## Main definitions

* `ManyBody.SpectralFlow.rateBase`, `ManyBody.SpectralFlow.rate`: the numbers `κ` and `κ / p`.
* `ManyBody.SpectralFlow.generatorStrength`: the number `J`.
* `ManyBody.SpectralFlow.shell`: the term of the generator at a centre and a radius.
* `ManyBody.SpectralFlow.HasTerms`: a sum of terms of range one.

## Main results

* `ManyBody.SpectralFlow.IsLocal.generator_hasTail`: propagation of tails by one generator.
* `ManyBody.SpectralFlow.IsTransport.hasTail_of_local`: the tail of a transported observable.
* `ManyBody.SpectralFlow.IsTransport.norm_lie_le`: the commutator bound above.
-/

open Finset SpectralFilter LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {p m : ℕ} {s D M : ℝ}

/-- The decay rate `κ` of the spectral flow before division by the filter index `p`. It depends only
on the bandwidth `s`, the growth constants `D`, `m` and the bound `M` on the terms. -/
def rateBase (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ := spatialRate s (speed D m M) (1 / 2)

theorem rateBase_pos (hs : 0 < s) (D : ℝ) (m : ℕ) (hM : 0 ≤ M) : 0 < rateBase s D m M :=
  spatialRate_pos hs (speed_pos D m hM) (by norm_num)

/-- The decay rate `rateBase s D m M / p` of the spectral flow with the filter index `p`. -/
def rate (p : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ := rateBase s D m M / p

theorem rate_pos (hp : 1 ≤ p) (hs : 0 < s) (D : ℝ) (m : ℕ) (hM : 0 ≤ M) :
    0 < rate p s D m M :=
  div_pos (rateBase_pos hs D m hM) (by positivity)

theorem rate_le_rateBase (hp : 1 ≤ p) (hs : 0 < s) (D : ℝ) (m : ℕ) (hM : 0 ≤ M) :
    rate p s D m M ≤ rateBase s D m M :=
  div_le_self (rateBase_pos hs D m hM).le (by exact_mod_cast hp)

/-- The amplitude in the bound of the terms `shell` of the generator, independent of the radius, of
the filter index and of the number of sites. -/
def prefactor (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  M * timeScale s * (2 + shellConst D m M * Real.exp (1 / 2 / 2))

theorem prefactor_nonneg (hs : 0 < s) (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    0 ≤ prefactor s D m M := by
  have := timeScale_nonneg hs
  have := shellConst_nonneg hD m hM
  unfold prefactor
  positivity

/-- A bound of the strength of the generator as an interaction, for the weights
`exp (-rate · ρ ^ (p / (p + 1)))`. It does not depend on the filter index `p`. -/
def generatorStrength (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  totalStrength D m (prefactor s D m M) (rateBase s D m M) (kernelExponent 1)

variable {V A : Type*} [Fintype V] [CStarAlgebra A]
  {𝔄 : LocalNet ℂ V A} {g : Geometry V D m} {T B : V → A} {ρ : V → ℕ}

/-- The term of the generator at the centre `x` and the radius `r`. With `K_r` the generator at the
Hamiltonian `∑ T` cut off to the ball of radius `r` about `x`, in the direction `B x`, it is `K_0`
for `r = 0` and `K_r - K_{r-1}` for `r ≥ 1`. -/
def shell (p : ℕ) (s : ℝ) (g : Geometry V D m) (T B : V → A) : ℕ → V → A
  | 0, x => generator p s (cutoff g T x 0) (B x)
  | r + 1, x => generator p s (cutoff g T x (r + 1)) (B x) -
      generator p s (cutoff g T x r) (B x)

/-- The terms with centre `x` and radius at most `N` add up to the generator at the Hamiltonian cut
off at radius `N`. -/
theorem sum_shell (p : ℕ) (s : ℝ) (g : Geometry V D m) (T B : V → A) (N : ℕ) (x : V) :
    ∑ r ∈ range (N + 1), shell p s g T B r x = generator p s (cutoff g T x N) (B x) := by
  induction N with
  | zero => simp [shell]
  | succ n ih => rw [sum_range_succ, ih, shell, add_sub_cancel]

/-- There is a radius `N` at which every ball is the whole finite space. -/
theorem Geometry.exists_radius (g : Geometry V D m) : ∃ N, ∀ x, g.ball x N = univ := by
  refine ⟨univ.sup (fun x ↦ univ.sup (g.dist x)), fun x ↦ eq_univ_of_forall fun y ↦ ?_⟩
  exact g.mem_ball.2 ((le_sup (f := g.dist x) (mem_univ y)).trans (le_sup
    (f := fun u ↦ univ.sup (g.dist u)) (mem_univ x)))

namespace IsLocal

/-- If all balls of radius `N` are the whole space, the generator at `∑ T` in the direction `∑ B` is
the sum of the terms `shell` over all centres and all radii at most `N`. -/
theorem generator_eq (h : IsLocal 𝔄 g M T) (hp : 1 ≤ p) (hs : 0 < s) (B : V → A)
    {N : ℕ} (hN : ∀ x, g.ball x N = univ) :
    generator p s (∑ x, T x) (∑ x, B x) =
      ∑ i : Fin (N + 1) × V, shell p s g T B i.1.val i.2 := by
  rw [generator_sum hp hs h.sum_selfAdjoint, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ shell p s g T B r x), sum_shell, cutoff, hN]

/-- The terms of the generator are self-adjoint. -/
theorem shell_selfAdjoint (h : IsLocal 𝔄 g M T) (hB : IsLocal 𝔄 g M B)
    (p : ℕ) (s : ℝ) (r : ℕ) (x : V) : IsSelfAdjoint (shell p s g T B r x) := by
  have h1 (k) := generator_selfAdjoint p s (h.cutoff_selfAdjoint x k) (hB.selfAdjoint x)
  cases r with
  | zero => exact h1 0
  | succ r => exact (h1 _).sub (h1 _)

/-- The term with radius `r` has norm at most `prefactor · exp (-2 (κ / p) r ^ α_p - 2 κ r ^ α_1)`,
where `κ = rateBase s D m M` and `α_p = p / (p + 1)`. -/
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

/-- The term with centre `x` and radius `r` lies in the algebra of the ball of radius `r + 1` about
`x`, if the ambient algebra is finite-dimensional. -/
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

/-- **Propagation of tails by the generator.** Let `T` and `B` be families of terms of range one and
norm at most `M` in a finite-dimensional algebra, `p ≥ 1`, `s > 0`, and let `ρ` be a distance
coordinate. Evolution for the time `t` by the generator at `∑ T` in the direction `∑ B` multiplies
the constant of a tail for the weight `exp (-(κ / p) ρ ^ (p / (p + 1)))` by at most
`exp (2 · generatorStrength s D m M · |t|)`. -/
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

/-- `H` is a sum of terms `T x`, one for each site, where `T x` is self-adjoint, lies in the algebra
of the ball of radius one about `x`, and has norm at most `M`. -/
def HasTerms (𝔄 : LocalNet ℂ V A) (g : Geometry V D m) (M : ℝ) (H : A) : Prop :=
  ∃ T, IsLocal 𝔄 g M T ∧ H = ∑ x, T x

theorem HasTerms.selfAdjoint {H : A} (h : HasTerms 𝔄 g M H) : IsSelfAdjoint H := by
  obtain ⟨T, hT, rfl⟩ := h
  exact hT.sum_selfAdjoint

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {ℬ : LocalNet ℂ V (Matrix n n ℂ)} {H : ℝ → Matrix n n ℂ} {F U O X : Matrix n n ℂ}

/-- Let `U` be a transport along `H t` in the direction `F`, where `F` and the `H t`, `0 ≤ t < 1`,
are sums of terms of range one and norm at most `M`. If `O` lies in the algebra of `R` and the
distance coordinate `ρ` vanishes on `R`, then `U* O U` has the tail
`2 ‖O‖ exp (2 · generatorStrength s D m M)` for the weight `exp (-(κ / p) ρ ^ (p / (p + 1)))`. -/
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

/-- **Locality of spectral flow.** Let `U` be a transport along `H t` in the direction `F`, where
`F` and the `H t`, `0 ≤ t < 1`, are sums of terms of range one and norm at most `M`. Let the
distance coordinate `ρ` vanish on `R` and be at least `d ≥ 0` on `Z`. For `O` in the algebra of `R`
and `X` in the algebra of `Z`,
`‖[X, U* O U]‖ ≤ 2 e^{2 J} |Z| exp (-(κ / p) d ^ (p / (p + 1))) ‖O‖ ‖X‖`, with
`J = generatorStrength s D m M` and `κ = rateBase s D m M`. The size of `R` does not enter. -/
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
