/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteSector
import LGTLean.Realization.AbelianFlux

/-!
# Plaquettes from a Gauss-law penalty: large condensates and the quantum rotor

In the bosonic proposal of `LGT.PenaltyPlaquette` every link carries a condensate with a mean
number `N₀` of atoms; the number is `N = N₀ + δ` with the excess `δ` representing the electric
field, and "in a limit where the expectation value, as well as the uncertainty of `δ` are much
smaller than `N₀`, a quantum-rotor approximation may be introduced", `a ≈ √N₀ e^{iθ}`
(arXiv:1503.02312, lines 1773–1793). This file supplies the two parts of that regime left open
by `LGTLean.Examples.PenaltyPlaquetteSector`.

*Uniformity in the atom number.* With hop amplitudes `κ₀ / N₀`, so that `a†_p a_q / N₀` is of
order one near the condensate, the hops on the sector of `N` atoms with `N + 1 ≤ C N₀` have norm
at most `v = |κ₀| |κ| C / 2`, independent of `N₀`. The Feshbach–Schur bounds then hold with
errors `8 v³ / λ²` and `2 v³ / λ²` uniform in `N₀`, in both directions.

*The rotor limit.* The excess `δ_e = n_e - N₀` identifies the occupations with integer fluxes
`E → ℤ`, those of at least `-N₀`; an operator of the flux basis of `LGT.AbelianFlux` is read on
the atoms by acting on the excesses and restricting to that range (`fluxPullback`). The link
operator `U = raise` raises the flux, so `a ≈ √N₀ U†` and the hop `a†_p a_q` is approximately
`N₀ U_p U_q†` (`rotorHop`); the source's `e^{iθ}` is `U†` in the library's convention. On a
number state the two differ only by the weight `√n_q √(n_p + 1) / N₀`, and
`|√x √y / N₀ - 1| ≤ (a + b) / N₀ + a b / N₀²` for `|x - N₀| ≤ a`, `|y - N₀| ≤ b`. On vectors
supported on occupations within `δ` of `N₀` at every link this gives
`‖(a†_p a_q / N₀ - U_p U_q†) x‖ ≤ ε ‖x‖` with `ε = (2δ + 1) / N₀ + δ (δ + 1) / N₀²`, and for
the second-order term `‖(V² - V_rot²) x‖ ≤ κ₀² |κ|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1)) ‖x‖`. The
products of two rotor hops are the pullbacks of the four link operators, `U₁ U₂† U₃ U₄†` around
a plaquette, and the back-and-forth products are the identity: the effective Hamiltonian
`-(2λ)⁻¹ P V_rot² P` is the compact-QED plaquette term in the variables of the atoms (the
"right signs" of compact QED follow from the canonical transformation `eq:cantrans`, the
relabelling of `LGTLean.Examples.PenaltyPlaquetteCQED`). Combining the two parts, an
approximate eigenvalue `μ` of the rotor effective Hamiltonian with an approximate eigenvector
supported near `N₀` lies within `r + O(κ₀² |κ|² δ / (λ N₀)) + 2 v³ / λ²` of an eigenvalue of
the atomic Hamiltonian `H_G + V`.

The section `LGT.Compression` (weighted shifts) and `abs_sqrt_mul_sqrt_div_sub_one_le` state no
gauge theory; they belong next to `LGT.FinsuppOperator`, or in QICLean, once the compression
interface is settled.

**Scope restriction (rotor limit on states supported near `N₀`, no electric term):** the rotor
approximation is proved for vectors supported on occupations within `δ` of `N₀` at every link,
a sharp version of the source's small expectation and uncertainty of `δ`; it is an estimate on
such vectors, not an operator-norm bound on the sector, so the spectral comparison runs only
from approximate eigenvectors of the rotor model supported near `N₀` to the atomic spectrum.
The comparison of the effective theories in both directions, with the electric energy, is in
`LGTLean.Examples.PenaltyPlaquetteRotorWindow`.
The constant `C` with `N + 1 ≤ C N₀` grows with the number of links, so the bound is uniform in
`N₀` but not in the size of the lattice. The electric energy of the proposal (scattering terms)
is not part of the Hamiltonian here; the canonical transformation `eq:cantrans` is the exact
relabelling of `LGTLean.Examples.PenaltyPlaquetteCQED`. See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 1773–1793 (condensates of `N₀` atoms,
`N = N₀ + δ`, `a ≈ √N₀ e^{iθ}`), `eq:HG` (lines 1749–1760), `fig:Generation-of-plaquette`
(lines 1815–1834) and `eq:modgauss` (lines 1842–1844); for the second-order effective
Hamiltonian, Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main definitions

* `LGT.PenaltyPlaquette.excess` — the excess `δ = n - N₀` as an integer flux.
* `LGT.PenaltyPlaquette.fluxPullback` — an operator of the flux basis read on the atoms.
* `LGT.PenaltyPlaquette.rotorHop`, `LGT.PenaltyPlaquette.rotorHopSector` — the rotor hop
  `U_p U_q†`, on the Fock space and on the sector of `N` atoms.
* `LGT.PenaltyPlaquette.IsNear`, `LGT.PenaltyPlaquette.nearSubspace` — occupations within `δ`
  of `N₀`, and the vectors supported on them.
* `LGT.PenaltyPlaquette.rotorError` — `(2δ + 1) / N₀ + δ (δ + 1) / N₀²`.

## Main results

* `LGT.PenaltyPlaquette.exists_hasEigenvalue_secondOrder_sector_uniform`,
  `LGT.PenaltyPlaquette.exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector_uniform` — the
  Feshbach–Schur bounds for hops of amplitude `κ₀ / N₀`, uniform in `N₀`.
* `LGT.PenaltyPlaquette.rotorHop_single`, `LGT.PenaltyPlaquette.rotorHop_rotorHop_single`,
  `LGT.PenaltyPlaquette.rotorHop_mul_rotorHop_single` — rotor hops on number states, the
  constant term and the plaquette.
* `LGT.PenaltyPlaquette.norm_hopSector_sub_rotorHopSector_le` — the quantum-rotor
  approximation of one hop near the condensate.
* `LGT.PenaltyPlaquette.norm_sq_sum_hopSector_sub_sq_rotor_le`,
  `LGT.PenaltyPlaquette.norm_effectiveOn_sub_rotor_le` — the second-order term and the effective
  Hamiltonian in the rotor limit.
* `LGT.PenaltyPlaquette.exists_hasEigenvalue_of_rotor` — the spectrum of the rotor plaquette
  Hamiltonian near the condensate is seen in the atomic spectrum.
-/

namespace LGT

namespace GaussPenalty

variable {𝕜 : Type*} [Field 𝕜] {M : Type*} [AddCommGroup M] [Module 𝕜 M] {ι : Type*}
  {G : ι → Module.End 𝕜 M}

/-- A scalar multiple of an operator shifting the Gauss generators by `δ` shifts them by `δ`. -/
theorem Shifts.smul {V : Module.End 𝕜 M} {δ : ι → 𝕜} (hV : Shifts G V δ) (a : 𝕜) :
    Shifts G (a • V) δ := fun n ↦ by
  rw [mul_smul_comm, hV n, smul_mul_assoc]

end GaussPenalty

namespace Compression

open scoped InnerProductSpace

variable {X : Type*} [DecidableEq X] {s : Finset X}

/-- The compression is additive in the operator. -/
theorem compress_sub (Y Z : Module.End ℂ (X →₀ ℂ)) :
    compress s (Y - Z) = compress s Y - compress s Z := by
  ext1 x
  ext c'
  simp [compress_apply, sub_mul, Finset.sum_sub_distrib]

/-- The compression commutes with scalars. -/
theorem compress_smul (a : ℂ) (Y : Module.End ℂ (X →₀ ℂ)) :
    compress s (a • Y) = a • compress s Y := by
  ext1 x
  ext c'
  simp [compress_apply, Finset.mul_sum, mul_assoc]

/-- The square of the norm of a sum with at most one nonzero term is the sum of the squares of
the norms. -/
theorem norm_sum_sq_of_subsingleton {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ t, ∀ j ∈ t, f i ≠ 0 → f j ≠ 0 → i = j) :
    ‖∑ i ∈ t, f i‖ ^ 2 = ∑ i ∈ t, ‖f i‖ ^ 2 := by
  by_cases h : ∃ i ∈ t, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    have hz : ∀ j ∈ t, j ≠ i → f j = 0 := fun j hj hji ↦
      by_contra fun hfj ↦ hji (hf j hj i hi hfj hfi)
    rw [Finset.sum_eq_single_of_mem i hi hz,
      Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ by simp [hz j hj hji]]
  · push Not at h
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero fun i hi ↦ by simp [h i hi]]
    simp

variable {Y : Module.End ℂ (X →₀ ℂ)} {σ : X → X} {w : X → ℂ}

/-- **The compression of a weighted shift** `Y |c⟩ = w c |σ c⟩` on `s`. -/
theorem compress_apply_of_single
    (hY : ∀ c ∈ s, Y (Finsupp.single c 1) = Finsupp.single (σ c) (w c))
    (x : EuclideanSpace ℂ s) (c' : s) :
    compress s Y x c' = ∑ c : s, if σ c = c' then w c * x c else 0 := by
  rw [compress_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hY c c.property, Finsupp.single_apply]
  split_ifs <;> simp

/-- **A weighted shift moves the support of a vector along `σ`**: if `P (σ c)` holds whenever
`x c ≠ 0` and `w c ≠ 0`, the compression of `Y` applied to `x` vanishes off `P`. -/
theorem compress_apply_eq_zero_of_single
    (hY : ∀ c ∈ s, Y (Finsupp.single c 1) = Finsupp.single (σ c) (w c)) {P : X → Prop}
    {x : EuclideanSpace ℂ s} (hx : ∀ c : s, x c ≠ 0 → w c ≠ 0 → P (σ c)) {c' : s}
    (hc' : ¬ P c') : compress s Y x c' = 0 := by
  rw [compress_apply_of_single hY]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  split_ifs with h
  · by_contra hne
    exact hc' (h ▸ hx c (right_ne_zero_of_mul hne) (left_ne_zero_of_mul hne))
  · rfl

/-- **The norm of a weighted shift**: if `σ` is injective where the weight does not vanish and
`‖w c‖ ≤ r` wherever `x c ≠ 0`, the compression of `Y` applied to `x` has norm at most
`r ‖x‖`. -/
theorem norm_compress_le_of_single
    (hY : ∀ c ∈ s, Y (Finsupp.single c 1) = Finsupp.single (σ c) (w c))
    (hσ : ∀ c ∈ s, ∀ c' ∈ s, w c ≠ 0 → w c' ≠ 0 → σ c = σ c' → c = c')
    {x : EuclideanSpace ℂ s} {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ c : s, x c ≠ 0 → ‖w c‖ ≤ r) :
    ‖compress s Y x‖ ≤ r * ‖x‖ := by
  have hsq : ‖compress s Y x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp_rw [compress_apply_of_single hY]
    calc ∑ c' : s, ‖∑ c : s, (if σ c = c' then w c * x c else 0)‖ ^ 2
        = ∑ c' : s, ∑ c : s, ‖if σ c = (c' : X) then w c * x c else 0‖ ^ 2 := by
          refine Finset.sum_congr rfl fun c' _ ↦ norm_sum_sq_of_subsingleton _ _ ?_
          intro c _ d _ hc hd
          rw [ne_eq, ite_eq_right_iff, not_forall] at hc hd
          obtain ⟨hcσ, hc⟩ := hc
          obtain ⟨hdσ, hd⟩ := hd
          exact Subtype.ext (hσ c c.property d d.property (left_ne_zero_of_mul hc)
            (left_ne_zero_of_mul hd) (hcσ.trans hdσ.symm))
      _ = ∑ c : s, ∑ c' : s, ‖if σ c = (c' : X) then w c * x c else 0‖ ^ 2 :=
          Finset.sum_comm
      _ ≤ ∑ c : s, r ^ 2 * ‖x c‖ ^ 2 := Finset.sum_le_sum fun c _ ↦ ?_
    have h1 : ∀ c' : s, ‖if σ c = (c' : X) then w c * x c else 0‖ ^ 2 =
        if σ c = (c' : X) then ‖w c * x c‖ ^ 2 else 0 := fun c' ↦ by
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_coe_sort s (fun y ↦ if σ c = y then ‖w c * x c‖ ^ 2 else 0),
      Finset.sum_ite_eq]
    by_cases hxc : x c = 0
    · simp [hxc]
    have hw := hr c hxc
    calc (if σ c ∈ s then ‖w c * x c‖ ^ 2 else 0) ≤ ‖w c * x c‖ ^ 2 := by
          split_ifs
          · exact le_rfl
          · positivity
      _ ≤ r ^ 2 * ‖x c‖ ^ 2 := by
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2)
            (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end Compression

namespace PenaltyPlaquette

open Boson GaussPenalty GaussPenaltyBound Compression Module.End

open scoped InnerProductSpace

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section Uniform

variable {Λ : Lattice V E}

omit [Fintype V] [DecidableEq V] in
/-- The hops with a real amplitude `t`, closed under reversal, form a symmetric operator. -/
theorem isSymmetric_smul_sum_hopSector {κ : Type*} [Fintype κ] (N : ℕ) (t : ℝ) {p q : κ → E}
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) :
    (∑ k, (t : ℂ) • hopSector N (p k) (q k)).IsSymmetric := by
  rw [← Finset.smul_sum]
  exact (isSymmetric_sum_hopSector N σ hσ).smul (Complex.conj_ofReal t)

omit [Fintype V] [DecidableEq V] in
/-- **The hops with amplitude `t` on the sector of `N` atoms have norm at most
`|t| |κ| (N + 1) / 2`.** -/
theorem norm_smul_sum_hopSector_le {κ : Type*} [Fintype κ] (N : ℕ) (t : ℝ) {p q : κ → E}
    (hpq : ∀ k, p k ≠ q k) (x : EuclideanSpace ℂ (sector E N)) :
    ‖(∑ k, (t : ℂ) • hopSector N (p k) (q k)) x‖ ≤
      |t| * Fintype.card κ * (N + 1) / 2 * ‖x‖ := by
  rw [← Finset.smul_sum, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |t| * ‖(∑ k, hopSector N (p k) (q k)) x‖
      ≤ |t| * (Fintype.card κ * (N + 1) / 2 * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_hopSector_le N hpq x) (abs_nonneg t)
    _ = |t| * Fintype.card κ * (N + 1) / 2 * ‖x‖ := by ring

/-- The hypotheses of the Feshbach–Schur bounds for the hops with amplitude `t`. -/
private theorem smul_sector_spec {κ : Type*} (d : V → ℤ) (N : ℕ) (t : ℝ) {p q : κ → E}
    {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0)) :
    (∀ k, Shifts (gaussSector Λ d N) ((t : ℂ) • hopSector N (p k) (q k))
      fun v ↦ inc Λ v (p k) - inc Λ v (q k)) ∧
    ∀ k, ∑ v, (inc Λ v (p k) - inc Λ v (q k)) ^ 2 = ((2 : ℝ) : ℂ) :=
  ⟨fun k ↦ (shifts_hopSector Λ d N (hpq k)).smul _, fun k ↦ by
    rw [sum_sq_shift Λ (hac k) (hp k) (hq k)]
    norm_num⟩

/-- **The second-order effective Hamiltonian for hops of amplitude `t`**: under the hypotheses
of `LGT.PenaltyPlaquette.exists_hasEigenvalue_secondOrder_sector`, with the hops multiplied by
a real amplitude `t` and any `v ≥ |t| |κ| (N + 1) / 2` with `4 v ≤ λ`, every eigenvalue `e` of
`H_G + t V` with `2 |e| ≤ λ` lies within `8 v³ / λ²` of an eigenvalue of `-(2λ)⁻¹ t² P V² P`
on the gauge-invariant subspace. Source: arXiv:1503.02312, `eq:HG` (lines 1749–1760) and
`fig:Generation-of-plaquette` (lines 1815–1834); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_secondOrder_sector_smul {κ : Type*} [Fintype κ] (d : V → ℤ)
    (N : ℕ) {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) (t : ℝ) {l v : ℝ} (hl : 0 < l)
    (hv : |t| * Fintype.card κ * (N + 1) / 2 ≤ v) (hv4 : 4 * v ≤ l) {e : ℝ}
    (he : 2 * |e| ≤ l) {ψ : EuclideanSpace ℂ (sector E N)} (hψ0 : ψ ≠ 0)
    (hψ : (penalty (gaussSector Λ d N) (l : ℂ) + ∑ k, (t : ℂ) • hopSector N (p k) (q k)) ψ =
      (e : ℂ) • ψ) :
    ∃ μ : ℝ, HasEigenvalue (Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
        (∑ k, (t : ℂ) • hopSector N (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1)) μ ∧
      |e - μ| ≤ 8 * v ^ 3 / l ^ 2 := by
  obtain ⟨hV, hc⟩ := smul_sector_spec d N t hpq hac hp hq
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have h := exists_hasEigenvalue_secondOrder (isSymmetric_gaussSector Λ d N) hl one_pos
    (gap_gaussSector Λ d N) two_ne_zero hV hc (isSymmetric_smul_sum_hopSector N t σ hσ) hv0
    (fun x ↦ (norm_smul_sum_hopSector_le N t hpq x).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg x))) (by rwa [mul_one])
    (by rwa [mul_one]) hψ0 hψ
  rwa [mul_one] at h

/-- **The converse for hops of amplitude `t`**: under the hypotheses of
`LGT.PenaltyPlaquette.exists_hasEigenvalue_secondOrder_sector_smul`, every eigenvalue `μ` of
`-(2λ)⁻¹ t² P V² P` on the gauge-invariant subspace lies within `2 v³ / λ²` of an eigenvalue `e`
of `H_G + t V` with `2 |e| ≤ λ`. Source: arXiv:1503.02312, lines 1749–1760 and 1815–1834;
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector_smul {κ : Type*} [Fintype κ]
    (d : V → ℤ) (N : ℕ) {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k)
    (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) (t : ℝ) {l v : ℝ} (hl : 0 < l)
    (hv : |t| * Fintype.card κ * (N + 1) / 2 ≤ v) (hv4 : 4 * v ≤ l) {μ : ℝ}
    (hμ : HasEigenvalue (Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
        (∑ k, (t : ℂ) • hopSector N (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1)) μ) :
    ∃ e : ℝ, HasEigenvalue
        (penalty (gaussSector Λ d N) (l : ℂ) + ∑ k, (t : ℂ) • hopSector N (p k) (q k)) e ∧
      2 * |e| ≤ l ∧ |e - μ| ≤ 2 * v ^ 3 / l ^ 2 := by
  obtain ⟨hV, hc⟩ := smul_sector_spec d N t hpq hac hp hq
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have hG := isSymmetric_gaussSector Λ d N
  have hK : ∀ x ∈ gaugeInvariant (gaussSector Λ d N), penalty (gaussSector Λ d N) (l : ℂ) x = 0 :=
    fun x hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)
  have h := Feshbach.exists_hasEigenvalue_of_hasEigenvalue_effectiveOn
    (isSymmetric_penalty hG l) hK (mul_pos hl one_pos)
    (gap_penalty hG hl.le (gap_gaussSector Λ d N)) (isSymmetric_smul_sum_hopSector N t σ hσ)
    hv0 (fun x ↦ (norm_smul_sum_hopSector_le N t hpq x).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg x))) (by rwa [mul_one])
    (resolvent_spec hG (mul_ne_zero hl.ne' two_ne_zero) hV hc) hμ
  simp only [mul_one] at h
  exact h

/-- On the sector of `N ≤ C N₀ - 1` atoms, hops of amplitude `κ₀ / N₀` have norm at most
`|κ₀| |κ| C / 2`, uniformly in `N₀`. -/
private theorem abs_div_mul_le {κ₀ C : ℝ} {N N₀ : ℕ} (hN₀ : 0 < N₀) (hN : (N + 1 : ℝ) ≤ C * N₀)
    (n : ℕ) : |κ₀ / N₀| * n * (N + 1) / 2 ≤ |κ₀| * n * C / 2 := by
  have hN₀' : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  rw [abs_div, Nat.abs_cast, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div,
    div_le_div_iff₀ (by positivity) two_pos]
  have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ |κ₀| * n)
  nlinarith

/-- **A bound uniform in the atom number**: with hop amplitudes `κ₀ / N₀` (so that
`a†_p a_q / N₀` is of order one near the condensate occupation `N₀`), on the sector of `N`
atoms with `N + 1 ≤ C N₀` and `2 |κ₀| |κ| C ≤ λ`, every eigenvalue `e` of `H_G + (κ₀ / N₀) V`
with `2 |e| ≤ λ` lies within `8 v³ / λ²` of an eigenvalue of the second-order effective
Hamiltonian on the gauge-invariant subspace, with `v = |κ₀| |κ| C / 2` independent of `N₀`.
Source: arXiv:1503.02312, lines 1773–1793 (condensates of `N₀` atoms on the links), `eq:HG`
(lines 1749–1760) and `fig:Generation-of-plaquette` (lines 1815–1834). -/
theorem exists_hasEigenvalue_secondOrder_sector_uniform {κ : Type*} [Fintype κ] (d : V → ℤ)
    (N : ℕ) {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {κ₀ C : ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hN : (N + 1 : ℝ) ≤ C * N₀) {l : ℝ} (hl : 0 < l) (hl4 : 2 * |κ₀| * Fintype.card κ * C ≤ l)
    {e : ℝ} (he : 2 * |e| ≤ l) {ψ : EuclideanSpace ℂ (sector E N)} (hψ0 : ψ ≠ 0)
    (hψ : (penalty (gaussSector Λ d N) (l : ℂ) +
      ∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) ψ = (e : ℂ) • ψ) :
    ∃ μ : ℝ, HasEigenvalue (Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
        (∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1)) μ ∧
      |e - μ| ≤ 8 * (|κ₀| * Fintype.card κ * C / 2) ^ 3 / l ^ 2 :=
  exists_hasEigenvalue_secondOrder_sector_smul d N hpq hac hp hq σ hσ (κ₀ / N₀) hl
    (abs_div_mul_le hN₀ hN _) (by linarith) he hψ0 hψ

/-- **The converse, uniformly in the atom number**: under the hypotheses of
`LGT.PenaltyPlaquette.exists_hasEigenvalue_secondOrder_sector_uniform`, every eigenvalue `μ` of
the second-order effective Hamiltonian on the gauge-invariant subspace lies within `2 v³ / λ²`
of an eigenvalue `e` of `H_G + (κ₀ / N₀) V` with `2 |e| ≤ λ`, with `v = |κ₀| |κ| C / 2`.
Source: arXiv:1503.02312, lines 1773–1793, 1749–1760 and 1815–1834. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector_uniform {κ : Type*}
    [Fintype κ] (d : V → ℤ) (N : ℕ) {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k)
    (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {κ₀ C : ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hN : (N + 1 : ℝ) ≤ C * N₀) {l : ℝ} (hl : 0 < l) (hl4 : 2 * |κ₀| * Fintype.card κ * C ≤ l)
    {μ : ℝ} (hμ : HasEigenvalue (Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
        (∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1)) μ) :
    ∃ e : ℝ, HasEigenvalue (penalty (gaussSector Λ d N) (l : ℂ) +
        ∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) e ∧
      2 * |e| ≤ l ∧ |e - μ| ≤ 2 * (|κ₀| * Fintype.card κ * C / 2) ^ 3 / l ^ 2 :=
  exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector_smul d N hpq hac hp hq σ hσ
    (κ₀ / N₀) hl (abs_div_mul_le hN₀ hN _) (by linarith) hμ

end Uniform

section Rotor

/-! ### The quantum-rotor variables -/

/-- **The excess of the atom number over the condensate occupation**, `δ_e = n_e - N₀`, an
integer flux on every link. Source: arXiv:1503.02312, lines 1776–1784 (`N = N₀ + δ`, the excess
`δ` represents the electric field). -/
def excess (N₀ : ℕ) (n : E → ℕ) : E → ℤ :=
  fun e ↦ (n e : ℤ) - N₀

omit [Fintype E] [DecidableEq E] in
/-- Distinct occupations have distinct excesses. -/
theorem excess_injective (N₀ : ℕ) : Function.Injective (excess (E := E) N₀) := by
  intro n m h
  funext x
  have := congrFun h x
  simp only [excess, sub_left_inj, Nat.cast_inj] at this
  exact this

omit [Fintype E] [DecidableEq E] in
/-- The excesses are the fluxes at least `-N₀` on every link. -/
theorem mem_range_excess {N₀ : ℕ} {l : E → ℤ} :
    l ∈ Set.range (excess N₀) ↔ ∀ x, -(N₀ : ℤ) ≤ l x := by
  constructor
  · rintro ⟨n, rfl⟩ x
    simp only [excess]
    omega
  · intro h
    refine ⟨fun x ↦ (l x + N₀).toNat, funext fun x ↦ ?_⟩
    simp only [excess]
    have := h x
    omega

omit [Fintype E] in
/-- A hop `q → p` with `n_q ≠ 0` changes the excess by `e_p - e_q`. -/
theorem excess_hop (N₀ : ℕ) {p q : E} (hpq : p ≠ q) {n : E → ℕ} (hn : n q ≠ 0) :
    excess N₀ (n - Boson.e q + Boson.e p) = excess N₀ n - Pi.single q 1 + Pi.single p 1 := by
  funext x
  simp only [excess, Pi.add_apply, Pi.sub_apply]
  by_cases hxq : x = q
  · subst hxq
    simp only [Boson.e_self, Boson.e_of_ne hpq.symm, Pi.single_eq_same,
      Pi.single_eq_of_ne hpq.symm]
    omega
  · by_cases hxp : x = p
    · subst hxp
      simp only [Boson.e_self, Boson.e_of_ne hxq, Pi.single_eq_same, Pi.single_eq_of_ne hxq]
      omega
    · simp only [Boson.e_of_ne hxq, Boson.e_of_ne hxp, Pi.single_eq_of_ne hxq,
        Pi.single_eq_of_ne hxp]
      omega

/-- **An operator of the flux basis read on the atoms**: `Y` acting on the excesses
`δ = n - N₀`, followed by the restriction to excesses of at least `-N₀` (nonnegative atom
numbers), as an operator on the Fock space of the links. For `Y` the link operators of the flux
basis of `LGT.AbelianFlux` on `E → ℤ`, these are the quantum-rotor variables `e^{∓iθ}` of
arXiv:1503.02312, lines 1786–1793. -/
noncomputable def fluxPullback (N₀ : ℕ) (Y : Module.End ℂ ((E → ℤ) →₀ ℂ)) :
    Module.End ℂ (Fock E) :=
  Finsupp.lcomapDomain (excess N₀) (excess_injective N₀) ∘ₗ Y ∘ₗ
    Finsupp.lmapDomain ℂ ℂ (excess N₀)

omit [Fintype E] [DecidableEq E] in
/-- `fluxPullback` unfolds to `comapDomain` and `mapDomain`. -/
theorem fluxPullback_apply (N₀ : ℕ) (Y : Module.End ℂ ((E → ℤ) →₀ ℂ)) (ψ : Fock E) :
    fluxPullback N₀ Y ψ = Finsupp.comapDomain (excess N₀) (Y (Finsupp.mapDomain (excess N₀) ψ))
      (excess_injective N₀).injOn :=
  rfl

omit [Fintype E] [DecidableEq E] in
/-- **Products of flux operators read on the atoms**: the product of the pulled-back operators
is the pullback of the product, on vectors that `Z` keeps among the excesses of at least `-N₀`
(where no truncation at zero atoms occurs). -/
theorem fluxPullback_mul_apply (N₀ : ℕ) (Y Z : Module.End ℂ ((E → ℤ) →₀ ℂ)) {ψ : Fock E}
    (h : ((Z (Finsupp.mapDomain (excess N₀) ψ)).support : Set (E → ℤ)) ⊆
      Set.range (excess N₀)) :
    fluxPullback N₀ Y (fluxPullback N₀ Z ψ) = fluxPullback N₀ (Y * Z) ψ := by
  rw [fluxPullback_apply, fluxPullback_apply, fluxPullback_apply, Module.End.mul_apply,
    Finsupp.mapDomain_comapDomain _ (excess_injective N₀) _ h]

/-- **The hop of the quantum rotor** `U_p U_q†`: the link operator of the flux basis raising
the excess of `p` and lowering that of `q`, read on the atoms. Under `a ≈ √N₀ e^{iθ}`
(arXiv:1503.02312, line 1792), the hop `a†_p a_q` is approximately `N₀ U_p U_q†`, where
`U = e^{-iθ}` raises the flux (`LGT.AbelianFlux.raise`, the link operator of the flux basis). -/
noncomputable def rotorHop (N₀ : ℕ) (p q : E) : Module.End ℂ (Fock E) :=
  fluxPullback N₀
    (AbelianFlux.raise (𝕜 := ℂ) (Pi.single p 1) * AbelianFlux.lower (Pi.single q 1))

omit [Fintype E] in
/-- **The rotor hop on a number state**: `U_p U_q† |n⟩ = |n - e_q + e_p⟩` if `n_q ≠ 0`, and `0`
if `n_q = 0` (no atom to remove). -/
theorem rotorHop_single (N₀ : ℕ) {p q : E} (hpq : p ≠ q) (n : E → ℕ) (z : ℂ) :
    rotorHop N₀ p q (Finsupp.single n z) =
      Finsupp.single (n - Boson.e q + Boson.e p) (if n q = 0 then 0 else z) := by
  classical
  ext m
  rw [rotorHop, fluxPullback_apply, Finsupp.comapDomain_apply, Finsupp.mapDomain_single,
    Module.End.mul_apply, AbelianFlux.lower_single, AbelianFlux.raise_single,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases hq : n q = 0
  · simp only [hq, ↓reduceIte, ite_self]
    rw [ite_eq_right_iff]
    intro h
    have := congrFun h q
    simp only [excess, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hpq.symm, hq] at this
    omega
  · rw [← excess_hop N₀ hpq hq, (excess_injective N₀).eq_iff]
    by_cases h : n - Boson.e q + Boson.e p = m <;> simp only [h, hq, ↓reduceIte]

omit [Fintype E] in
/-- **The back-and-forth rotor hop is the identity** where an atom can hop: the constant term of
arXiv:1503.02312, `fig:Generation-of-plaquette` (lines 1815–1834). -/
theorem rotorHop_rotorHop_single (N₀ : ℕ) {p q : E} (hpq : p ≠ q) {n : E → ℕ} (hn : n q ≠ 0)
    (z : ℂ) : rotorHop N₀ q p (rotorHop N₀ p q (Finsupp.single n z)) = Finsupp.single n z := by
  have : (n - Boson.e q + Boson.e p) p ≠ 0 := by
    rw [Pi.add_apply, Boson.e_self]
    omega
  rw [rotorHop_single N₀ hpq, rotorHop_single N₀ hpq.symm, add_e_sub_e, sub_e_add_e hn]
  simp only [hn, this, ↓reduceIte]

omit [Fintype E] in
/-- **Two rotor hops are the pullback of the four link operators** where the first hop finds an
atom: `(U_p U_q†)(U_{p'} U_{q'}†) |n⟩` read in the flux basis, with no truncation at zero atoms
in between. For a plaquette with links `e₁, e₂, e₃, e₄` this is `U₁ U₂† U₃ U₄†` in the variables
of the atoms, the plaquette of compact QED after the sign change `eq:cantrans` of
arXiv:1503.02312 (lines 1849–1851). -/
theorem rotorHop_mul_rotorHop_single (N₀ : ℕ) {p q p' q' : E} (hpq' : p' ≠ q')
    {n : E → ℕ} (hn : n q' ≠ 0) (z : ℂ) :
    rotorHop N₀ p q (rotorHop N₀ p' q' (Finsupp.single n z)) =
      fluxPullback N₀
        (AbelianFlux.raise (𝕜 := ℂ) (Pi.single p 1) * AbelianFlux.lower (Pi.single q 1) *
          (AbelianFlux.raise (Pi.single p' 1) * AbelianFlux.lower (Pi.single q' 1)))
        (Finsupp.single n z) := by
  refine fluxPullback_mul_apply N₀ _ _ ?_
  rw [Finsupp.mapDomain_single, Module.End.mul_apply, AbelianFlux.lower_single,
    AbelianFlux.raise_single, ← excess_hop N₀ hpq' hn]
  intro l hl
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finset.mem_coe.mp hl))]
  exact ⟨_, rfl⟩


/-! ### Comparison of the hops with the rotor hops near the condensate occupation -/

/-- An exact form of `√x √y ≈ N` for `x, y` near `N`:
`|√x √y / N - 1| ≤ (a + b) / N + a b / N²` for `|x - N| ≤ a` and `|y - N| ≤ b`. -/
theorem abs_sqrt_mul_sqrt_div_sub_one_le {x y N a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hN : 0 < N)
    (ha : |x - N| ≤ a) (hb : |y - N| ≤ b) :
    |√x * √y / N - 1| ≤ (a + b) / N + a * b / N ^ 2 := by
  set r := √x * √y with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = x * y := by rw [hr, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have h1 : |r - N| * N ≤ |x * y - N ^ 2| := by
    rw [← hr2, show r ^ 2 - N ^ 2 = (r - N) * (r + N) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ r + N)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  have h2 : |x * y - N ^ 2| ≤ N * a + N * b + a * b := by
    have : x * y - N ^ 2 = N * (x - N) + N * (y - N) + (x - N) * (y - N) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_pos hN]
      exact mul_le_mul_of_nonneg_left ha hN.le
    · rw [abs_mul, abs_of_pos hN]
      exact mul_le_mul_of_nonneg_left hb hN.le
    · rw [abs_mul]
      exact mul_le_mul ha hb (abs_nonneg _) ha0
  have h3 : r / N - 1 = (r - N) / N := by field_simp
  have h4 : (a + b) / N + a * b / N ^ 2 = (N * a + N * b + a * b) / N / N := by
    field_simp
  rw [h3, abs_div, abs_of_pos hN, h4]
  gcongr
  rw [le_div_iff₀ hN]
  linarith

/-- The relative error of the rotor approximation of a hop between links whose occupations are
within `δ` of `N₀`: `(2δ + 1) / N₀ + δ (δ + 1) / N₀²`. It is of order `δ / N₀` for `δ ≤ N₀`. -/
noncomputable def rotorError (N₀ : ℕ) (δ : ℝ) : ℝ :=
  (2 * δ + 1) / N₀ + δ * (δ + 1) / N₀ ^ 2

/-- The rotor error is nonnegative. -/
theorem rotorError_nonneg (N₀ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ rotorError N₀ δ := by
  unfold rotorError
  positivity

/-- The rotor error grows with the window. -/
theorem rotorError_mono (N₀ : ℕ) {δ δ' : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ δ') :
    rotorError N₀ δ ≤ rotorError N₀ δ' := by
  unfold rotorError
  gcongr
  linarith

/-- **The occupation of every link is within `δ` of the condensate occupation `N₀`**, the
regime of the quantum-rotor approximation: "the expectation value, as well as the uncertainty
of `δ` are much smaller than `N₀`", arXiv:1503.02312, lines 1786–1789. -/
def IsNear (N₀ : ℕ) (δ : ℝ) (n : E → ℕ) : Prop :=
  ∀ x, |(n x : ℝ) - N₀| ≤ δ

omit [Fintype E] in
/-- A hop moves an occupation within `δ` of `N₀` to one within `δ + 1`. -/
theorem isNear_hop {N₀ : ℕ} {δ : ℝ} {p q : E} (hpq : p ≠ q) {n : E → ℕ} (hn : IsNear N₀ δ n) :
    IsNear N₀ (δ + 1) (n - Boson.e q + Boson.e p) := by
  intro x
  have hz : |(((n - Boson.e q + Boson.e p) x : ℕ) : ℤ) - n x| ≤ 1 := by
    rw [abs_le]
    simp only [Pi.add_apply, Pi.sub_apply]
    by_cases hxq : x = q
    · subst hxq
      simp only [Boson.e_self, Boson.e_of_ne hpq.symm]
      omega
    · by_cases hxp : x = p
      · subst hxp
        simp only [Boson.e_self, Boson.e_of_ne hxq]
        omega
      · simp only [Boson.e_of_ne hxq, Boson.e_of_ne hxp]
        omega
  have hr : |(((n - Boson.e q + Boson.e p) x : ℕ) : ℝ) - n x| ≤ 1 := by
    exact_mod_cast hz
  calc |(((n - Boson.e q + Boson.e p) x : ℕ) : ℝ) - N₀|
      = |((((n - Boson.e q + Boson.e p) x : ℕ) : ℝ) - n x) + ((n x : ℝ) - N₀)| := by ring_nf
    _ ≤ 1 + δ := (abs_add_le _ _).trans (add_le_add hr (hn x))
    _ = δ + 1 := add_comm _ _

omit [Fintype E] [DecidableEq E] in
/-- **The weight of a hop near the condensate**: `|√n_q √(n_p + 1) / N₀ - 1|` is at most the
rotor error when every occupation is within `δ` of `N₀`. -/
theorem norm_hopWeight_sub_one_le {N₀ : ℕ} (hN₀ : 0 < N₀) {δ : ℝ} {n : E → ℕ}
    (hn : IsNear N₀ δ n) (p q : E) :
    ‖(N₀ : ℂ)⁻¹ * (Boson.sq (n q) * Boson.sq (n p + 1)) - 1‖ ≤ rotorError N₀ δ := by
  have hc : (N₀ : ℂ)⁻¹ * (Boson.sq (n q) * Boson.sq (n p + 1)) - 1 =
      ((√(n q : ℝ) * √((n p : ℝ) + 1) / N₀ - 1 : ℝ) : ℂ) := by
    simp only [Boson.sq]
    push_cast
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  have hb : |((n p : ℝ) + 1) - N₀| ≤ δ + 1 := by
    have := hn p
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have h := abs_sqrt_mul_sqrt_div_sub_one_le (Nat.cast_nonneg (n q)) (by positivity)
    (by exact_mod_cast hN₀ : (0 : ℝ) < N₀) (hn q) hb
  unfold rotorError
  convert h using 2
  ring

omit [Fintype E] in
/-- The hop on a number state, with the weight `√n_q √(n_p + 1)`. -/
theorem hop_single_one {p q : E} (hpq : p ≠ q) (n : E → ℕ) :
    (cr p * an q) (Finsupp.single n 1) =
      Finsupp.single (n - Boson.e q + Boson.e p) (Boson.sq (n q) * Boson.sq (n p + 1)) := by
  rw [Module.End.mul_apply, an_single, cr_single, sub_e_apply_of_ne hpq, mul_one, mul_comm]

omit [Fintype E] in
/-- A hop is injective on the occupations with `n_q ≠ 0`. -/
theorem hop_target_injective {p q : E} {n m : E → ℕ} (hn : n q ≠ 0) (hm : m q ≠ 0)
    (h : n - Boson.e q + Boson.e p = m - Boson.e q + Boson.e p) : n = m := by
  have h' := congrArg (· - Boson.e p) h
  simp only [add_e_sub_e] at h'
  rw [← sub_e_add_e hn, h', sub_e_add_e hm]

variable (E) in
/-- **The vectors of the sector of `N` atoms supported on occupations within `δ` of `N₀`.** -/
def nearSubspace (N N₀ : ℕ) (δ : ℝ) : Submodule ℂ (EuclideanSpace ℂ (sector E N)) where
  carrier := {x | ∀ c : sector E N, ¬ IsNear N₀ δ (c : E → ℕ) → x c = 0}
  add_mem' {x y} hx hy c hc := by simp [hx c hc, hy c hc]
  zero_mem' c _ := rfl
  smul_mem' a x hx c hc := by simp [hx c hc]

/-- Membership in `LGT.PenaltyPlaquette.nearSubspace`. -/
theorem mem_nearSubspace {N N₀ : ℕ} {δ : ℝ} {x : EuclideanSpace ℂ (sector E N)} :
    x ∈ nearSubspace E N N₀ δ ↔ ∀ c : sector E N, ¬ IsNear N₀ δ (c : E → ℕ) → x c = 0 :=
  Iff.rfl

/-- The rotor hop `U_p U_q†` on the sector of `N` atoms: the compression of
`LGT.PenaltyPlaquette.rotorHop`, which preserves the number of atoms. -/
noncomputable def rotorHopSector (N N₀ : ℕ) (p q : E) :
    Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  compress (sector E N) (rotorHop N₀ p q)

omit [Fintype E] in
/-- Weighted shifts along a hop whose weight vanishes at `n_q = 0` are injective where the weight
does not vanish. -/
private theorem hop_inj_of {p q : E} {s : Finset (E → ℕ)} {w : (E → ℕ) → ℂ}
    (hw : ∀ c, w c ≠ 0 → c q ≠ 0) :
    ∀ c ∈ s, ∀ c' ∈ s, w c ≠ 0 → w c' ≠ 0 →
      c - Boson.e q + Boson.e p = c' - Boson.e q + Boson.e p → c = c' :=
  fun c _ c' _ hc hc' h ↦ hop_target_injective (hw c hc) (hw c' hc') h

/-- **A hop moves the window `δ` into the window `δ + 1`.** -/
theorem hopSector_mem_nearSubspace {N N₀ : ℕ} {δ : ℝ} {p q : E} (hpq : p ≠ q)
    {x : EuclideanSpace ℂ (sector E N)} (hx : x ∈ nearSubspace E N N₀ δ) :
    hopSector N p q x ∈ nearSubspace E N N₀ (δ + 1) := fun _ hc ↦
  compress_apply_eq_zero_of_single (fun c _ ↦ hop_single_one hpq c)
    (P := IsNear N₀ (δ + 1)) (fun c hxc _ ↦ isNear_hop hpq (by_contra fun h ↦ hxc (hx c h))) hc

/-- **A rotor hop moves the window `δ` into the window `δ + 1`.** -/
theorem rotorHopSector_mem_nearSubspace {N N₀ : ℕ} {δ : ℝ} {p q : E} (hpq : p ≠ q)
    {x : EuclideanSpace ℂ (sector E N)} (hx : x ∈ nearSubspace E N N₀ δ) :
    rotorHopSector N N₀ p q x ∈ nearSubspace E N N₀ (δ + 1) := fun _ hc ↦
  compress_apply_eq_zero_of_single (fun c _ ↦ rotorHop_single N₀ hpq c 1)
    (P := IsNear N₀ (δ + 1)) (fun c hxc _ ↦ isNear_hop hpq (by_contra fun h ↦ hxc (hx c h))) hc

/-- **A rotor hop is a contraction** on the sector of `N` atoms. -/
theorem norm_rotorHopSector_le (N N₀ : ℕ) {p q : E} (hpq : p ≠ q)
    (x : EuclideanSpace ℂ (sector E N)) : ‖rotorHopSector N N₀ p q x‖ ≤ ‖x‖ := by
  have h := norm_compress_le_of_single (s := sector E N) (Y := rotorHop N₀ p q)
    (fun c _ ↦ rotorHop_single N₀ hpq c 1)
    (hop_inj_of fun c hc h ↦ hc (by simp [h])) zero_le_one (x := x) fun c _ ↦ by
      split_ifs <;> simp
  rwa [one_mul] at h

/-- **A hop near the condensate has norm at most `N₀ (1 + ε)`**, with `ε` the rotor error. -/
theorem norm_hopSector_le_of_mem_nearSubspace {N N₀ : ℕ} (hN₀ : 0 < N₀) {δ : ℝ} (hδ : 0 ≤ δ)
    {p q : E} (hpq : p ≠ q) {x : EuclideanSpace ℂ (sector E N)}
    (hx : x ∈ nearSubspace E N N₀ δ) :
    ‖hopSector N p q x‖ ≤ N₀ * (1 + rotorError N₀ δ) * ‖x‖ := by
  have hN₀' : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  refine norm_compress_le_of_single (fun c _ ↦ hop_single_one hpq c)
    (hop_inj_of fun c hc h ↦ hc (by simp [h])) (by have := rotorError_nonneg N₀ hδ; positivity)
    fun c hxc ↦ ?_
  have hn : IsNear N₀ δ (c : E → ℕ) := by_contra fun h ↦ hxc (hx c h)
  have h := norm_hopWeight_sub_one_le hN₀ hn p q
  have h' : ‖(N₀ : ℂ)⁻¹ * (Boson.sq ((c : E → ℕ) q) * Boson.sq ((c : E → ℕ) p + 1))‖ ≤
      1 + rotorError N₀ δ := by
    calc _ ≤ ‖(N₀ : ℂ)⁻¹ * (Boson.sq ((c : E → ℕ) q) * Boson.sq ((c : E → ℕ) p + 1)) - 1‖ +
          ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by rw [norm_one, add_comm]; linarith
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN₀'] at h'
  exact h'

/-- **The hop divided by `N₀` is the rotor hop up to the rotor error** on vectors supported near
the condensate: `‖(a†_p a_q / N₀ - U_p U_q†) x‖ ≤ ε ‖x‖`, the quantum-rotor approximation
`a ≈ √N₀ e^{iθ}` of arXiv:1503.02312, lines 1786–1793. -/
theorem norm_hopSector_sub_rotorHopSector_le {N N₀ : ℕ} (hN₀ : 0 < N₀) {δ : ℝ} (hδ : 0 ≤ δ)
    {p q : E} (hpq : p ≠ q) {x : EuclideanSpace ℂ (sector E N)}
    (hx : x ∈ nearSubspace E N N₀ δ) :
    ‖(N₀ : ℂ)⁻¹ • hopSector N p q x - rotorHopSector N N₀ p q x‖ ≤ rotorError N₀ δ * ‖x‖ := by
  have heq : (N₀ : ℂ)⁻¹ • hopSector N p q x - rotorHopSector N N₀ p q x =
      compress (sector E N) ((N₀ : ℂ)⁻¹ • (cr p * an q) - rotorHop N₀ p q) x := by
    rw [compress_sub, compress_smul]
    rfl
  rw [heq]
  have hY : ∀ c ∈ sector E N, ((N₀ : ℂ)⁻¹ • (cr p * an q) - rotorHop N₀ p q)
      (Finsupp.single c 1) = Finsupp.single (c - Boson.e q + Boson.e p)
        ((N₀ : ℂ)⁻¹ * (Boson.sq (c q) * Boson.sq (c p + 1)) - if c q = 0 then 0 else 1) := by
    intro c _
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hop_single_one hpq, rotorHop_single N₀ hpq,
      Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_sub]
  refine norm_compress_le_of_single hY (hop_inj_of fun c hc h ↦ hc (by simp [h]))
    (rotorError_nonneg N₀ hδ) fun c hxc ↦ ?_
  have hn : IsNear N₀ δ (c : E → ℕ) := by_contra fun h ↦ hxc (hx c h)
  by_cases hq : (c : E → ℕ) q = 0
  · simp only [hq, Boson.sq_zero, zero_mul, mul_zero, ↓reduceIte, sub_zero, norm_zero]
    exact rotorError_nonneg N₀ hδ
  · simp only [hq, ↓reduceIte]
    exact norm_hopWeight_sub_one_le hN₀ hn p q

/-! ### The second-order term in the rotor limit -/

section Sum

variable {κ : Type*} [Fintype κ] {N N₀ : ℕ} {p q : κ → E}

omit [DecidableEq E] in
/-- A sum of `|κ|` vectors of norm at most `B` has norm at most `|κ| B`. -/
private theorem norm_sum_le_card_mul {F : Type*} [SeminormedAddCommGroup F] {f : κ → F} {B : ℝ}
    (h : ∀ k, ‖f k‖ ≤ B) : ‖∑ k, f k‖ ≤ Fintype.card κ * B := by
  refine (norm_sum_le_of_le _ fun k _ ↦ h k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The scaled hops are the rotor hops up to the rotor error**: with amplitude `κ₀ / N₀`,
`‖(V - V_rot) x‖ ≤ |κ₀| |κ| ε ‖x‖` on vectors supported within `δ` of `N₀`, where
`V_rot = κ₀ Σ_k U_{p k} U_{q k}†`. Source: arXiv:1503.02312, lines 1786–1793. -/
theorem norm_sum_hopSector_sub_rotor_le (hN₀ : 0 < N₀) (κ₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpq : ∀ k, p k ≠ q k) {x : EuclideanSpace ℂ (sector E N)}
    (hx : x ∈ nearSubspace E N N₀ δ) :
    ‖(∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) x -
        (∑ k, (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k)) x‖ ≤
      |κ₀| * Fintype.card κ * rotorError N₀ δ * ‖x‖ := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_sub_distrib]
  have hk : ∀ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k) x -
      (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k) x = (κ₀ : ℂ) •
        ((N₀ : ℂ)⁻¹ • hopSector N (p k) (q k) x - rotorHopSector N N₀ (p k) (q k) x) := by
    intro k
    rw [smul_sub, smul_smul]
    congr 2
    push_cast
    ring
  simp only [hk]
  refine (norm_sum_le_card_mul (B := |κ₀| * (rotorError N₀ δ * ‖x‖)) fun k ↦ ?_).trans_eq
    (by ring)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_hopSector_sub_rotorHopSector_le hN₀ hδ (hpq k) hx)
    (abs_nonneg _)

/-- The scaled hops near the condensate have norm at most `|κ₀| |κ| (1 + ε)`. -/
theorem norm_sum_hopSector_le_of_mem_nearSubspace (hN₀ : 0 < N₀) (κ₀ : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hpq : ∀ k, p k ≠ q k) {x : EuclideanSpace ℂ (sector E N)}
    (hx : x ∈ nearSubspace E N N₀ δ) :
    ‖(∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) x‖ ≤
      |κ₀| * Fintype.card κ * (1 + rotorError N₀ δ) * ‖x‖ := by
  have hN₀' : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  rw [LinearMap.sum_apply]
  refine (norm_sum_le_card_mul (B := |κ₀| * (1 + rotorError N₀ δ) * ‖x‖) fun k ↦ ?_).trans_eq
    (by ring)
  rw [LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    Nat.abs_cast]
  calc |κ₀| / N₀ * ‖hopSector N (p k) (q k) x‖
      ≤ |κ₀| / N₀ * (N₀ * (1 + rotorError N₀ δ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (norm_hopSector_le_of_mem_nearSubspace hN₀ hδ (hpq k) hx) (by positivity)
    _ = |κ₀| * (1 + rotorError N₀ δ) * ‖x‖ := by field_simp

/-- The rotor hops have norm at most `|κ₀| |κ|`. -/
theorem norm_sum_rotorHopSector_le (κ₀ : ℝ) (hpq : ∀ k, p k ≠ q k)
    (x : EuclideanSpace ℂ (sector E N)) :
    ‖(∑ k, (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k)) x‖ ≤ |κ₀| * Fintype.card κ * ‖x‖ := by
  rw [LinearMap.sum_apply]
  refine (norm_sum_le_card_mul (B := |κ₀| * ‖x‖) fun k ↦ ?_).trans_eq (by ring)
  rw [LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_rotorHopSector_le N N₀ (hpq k) x) (abs_nonneg _)

/-- **The second-order term of the hops is that of the rotor hops up to `O(δ / N₀)`**: for
`x` supported within `δ` of `N₀`,
`‖V² x - V_rot² x‖ ≤ κ₀² |κ|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1)) ‖x‖`. The products in `V_rot²`
are the rotor plaquettes `U_{p} U_{q}† U_{p'} U_{q'}†` and the back-and-forth hops
(`LGT.PenaltyPlaquette.rotorHop_mul_rotorHop_single`,
`LGT.PenaltyPlaquette.rotorHop_rotorHop_single`). Source: arXiv:1503.02312, lines 1786–1793
and 1815–1834. -/
theorem norm_sq_sum_hopSector_sub_sq_rotor_le (hN₀ : 0 < N₀) (κ₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpq : ∀ k, p k ≠ q k) {x : EuclideanSpace ℂ (sector E N)}
    (hx : x ∈ nearSubspace E N N₀ δ) :
    ‖(∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k))
          ((∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) x) -
        (∑ k, (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k))
          ((∑ k, (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k)) x)‖ ≤
      κ₀ ^ 2 * Fintype.card κ ^ 2 *
        (rotorError N₀ δ * (1 + rotorError N₀ (δ + 1)) + rotorError N₀ (δ + 1)) * ‖x‖ := by
  set A := ∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k) with hA
  set B := ∑ k, (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k) with hB
  have hδ1 : 0 ≤ δ + 1 := by linarith
  have hAm : ∀ {y}, y ∈ nearSubspace E N N₀ δ → A y ∈ nearSubspace E N N₀ (δ + 1) := by
    intro y hy
    rw [hA, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (hopSector_mem_nearSubspace (hpq k) hy)
  have hBm : ∀ {y}, y ∈ nearSubspace E N N₀ δ → B y ∈ nearSubspace E N N₀ (δ + 1) := by
    intro y hy
    rw [hB, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (rotorHopSector_mem_nearSubspace (hpq k) hy)
  have hsplit : A (A x) - B (B x) = A (A x - B x) + (A (B x) - B (B x)) := by
    rw [map_sub]
    abel
  set ε₀ := rotorError N₀ δ
  set ε₁ := rotorError N₀ (δ + 1)
  have hε₀ : 0 ≤ ε₀ := rotorError_nonneg N₀ hδ
  have hε₁ : 0 ≤ ε₁ := rotorError_nonneg N₀ hδ1
  set c := (Fintype.card κ : ℝ)
  have h1 : ‖A (A x - B x)‖ ≤ |κ₀| * c * (1 + ε₁) * (|κ₀| * c * ε₀ * ‖x‖) :=
    (norm_sum_hopSector_le_of_mem_nearSubspace hN₀ κ₀ hδ1 hpq
      (Submodule.sub_mem _ (hAm hx) (hBm hx))).trans
      (mul_le_mul_of_nonneg_left (norm_sum_hopSector_sub_rotor_le hN₀ κ₀ hδ hpq hx)
        (by positivity))
  have h2 : ‖A (B x) - B (B x)‖ ≤ |κ₀| * c * ε₁ * (|κ₀| * c * ‖x‖) :=
    (norm_sum_hopSector_sub_rotor_le hN₀ κ₀ hδ1 hpq (hBm hx)).trans
      (mul_le_mul_of_nonneg_left (norm_sum_rotorHopSector_le κ₀ hpq x) (by positivity))
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← sq_abs κ₀]
  ring

end Sum

/-! ### The effective Hamiltonian in the rotor limit -/

section Effective

variable {Λ : Lattice V E} {κ : Type*} [Fintype κ]

omit [Fintype V] in
/-- **The second-order effective Hamiltonian approaches that of the quantum rotor**: on a
gauge-invariant vector `φ` of the sector of `N` atoms supported within `δ` of `N₀`, the
effective Hamiltonian `-(2λ)⁻¹ P V² P` of the hops with amplitude `κ₀ / N₀` differs from the
effective Hamiltonian `-(2λ)⁻¹ P V_rot² P` of the rotor hops `κ₀ U_{p k} U_{q k}†` by at most
`κ₀² |κ|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1)) / (2λ) ‖φ‖`, which is of order
`κ₀² |κ|² δ / (λ N₀)`. Source: arXiv:1503.02312, lines 1786–1793 and 1815–1834. -/
theorem norm_effectiveOn_sub_rotor_le (d : V → ℤ) {N N₀ : ℕ} (hN₀ : 0 < N₀) {p q : κ → E}
    (hpq : ∀ k, p k ≠ q k) (κ₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {l : ℝ} (hl : 0 < l)
    {φ : gaugeInvariant (gaussSector Λ d N)} (hφ : (φ : EuclideanSpace ℂ (sector E N)) ∈
      nearSubspace E N N₀ δ) :
    ‖Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
          (∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1) φ -
        Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
          (∑ k, (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1) φ‖ ≤
      κ₀ ^ 2 * Fintype.card κ ^ 2 *
        (rotorError N₀ δ * (1 + rotorError N₀ (δ + 1)) + rotorError N₀ (δ + 1)) / (2 * l) *
          ‖φ‖ := by
  set A := ∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)
  set B := ∑ k, (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k)
  set a : ℂ := ((l * 2 : ℝ) : ℂ)⁻¹
  have hP : (gaugeInvariant (gaussSector Λ d N)).starProjection
      (φ : EuclideanSpace ℂ (sector E N)) = φ :=
    Submodule.starProjection_eq_self_iff.mpr φ.2
  have heq : ((Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N)) A (a • 1) φ -
      Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N)) B (a • 1) φ :
        gaugeInvariant (gaussSector Λ d N)) : EuclideanSpace ℂ (sector E N)) =
      -(a • (gaugeInvariant (gaussSector Λ d N)).starProjection (A (A φ) - B (B φ))) := by
    rw [Submodule.coe_sub, Feshbach.coe_effectiveOn_apply, Feshbach.coe_effectiveOn_apply,
      Feshbach.effective_smul_one_apply, Feshbach.effective_smul_one_apply, hP, map_sub,
      smul_sub]
    abel
  rw [← Submodule.norm_coe, heq, norm_neg, norm_smul, ← Submodule.norm_coe φ]
  have ha : ‖a‖ = 1 / (2 * l) := by
    simp only [a, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    ring
  rw [ha]
  have h := ((gaugeInvariant (gaussSector Λ d N)).norm_starProjection_apply_le
    (A (A φ) - B (B φ))).trans
    (norm_sq_sum_hopSector_sub_sq_rotor_le hN₀ κ₀ hδ hpq hφ)
  calc 1 / (2 * l) *
        ‖(gaugeInvariant (gaussSector Λ d N)).starProjection (A (A φ) - B (B φ))‖
      ≤ 1 / (2 * l) * (κ₀ ^ 2 * Fintype.card κ ^ 2 *
        (rotorError N₀ δ * (1 + rotorError N₀ (δ + 1)) + rotorError N₀ (δ + 1)) *
          ‖(φ : EuclideanSpace ℂ (sector E N))‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- **The rotor-limit plaquette spectrum is seen in the atomic spectrum.** Let the hops have
amplitude `κ₀ / N₀`, the sector of `N` atoms satisfy `N + 1 ≤ C N₀`, and
`2 |κ₀| |κ| C ≤ λ`. If a gauge-invariant `φ ≠ 0` supported within `δ` of `N₀` is an approximate
eigenvector of the rotor effective Hamiltonian `-(2λ)⁻¹ P V_rot² P`,
`‖H_rot φ - μ φ‖ ≤ r ‖φ‖`, then `H_G + V` has an eigenvalue `e` with `2 |e| ≤ λ` and
`|e - μ| ≤ r + κ₀² |κ|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1)) / (2λ) + 2 v³ / λ²`,
`v = |κ₀| |κ| C / 2`. The middle term is of order `κ₀² |κ|² δ / (λ N₀)` and vanishes in the
limit `N₀ → ∞` at fixed `δ`; the last is uniform in `N₀`. The rotor effective Hamiltonian is
the compact-QED plaquette term of arXiv:1503.02312 in the variables of the atoms: its products
of rotor hops are the plaquettes `U₁ U₂† U₃ U₄†` and constants
(`LGT.PenaltyPlaquette.rotorHop_mul_rotorHop_single`,
`LGT.PenaltyPlaquette.rotorHop_rotorHop_single`). Source: arXiv:1503.02312, lines 1773–1793
(condensates and the quantum-rotor approximation), `eq:HG` (lines 1749–1760) and
`fig:Generation-of-plaquette` (lines 1815–1834). -/
theorem exists_hasEigenvalue_of_rotor (d : V → ℤ) (N : ℕ) {p q : κ → E} {a b c : κ → V}
    (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {κ₀ C : ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hN : (N + 1 : ℝ) ≤ C * N₀) {l : ℝ} (hl : 0 < l) (hl4 : 2 * |κ₀| * Fintype.card κ * C ≤ l)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : gaugeInvariant (gaussSector Λ d N)} (hφ0 : φ ≠ 0)
    (hφ : (φ : EuclideanSpace ℂ (sector E N)) ∈ nearSubspace E N N₀ δ) {μ r : ℝ}
    (hr : ‖Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
          (∑ k, (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1) φ -
        (μ : ℂ) • φ‖ ≤ r * ‖φ‖) :
    ∃ e : ℝ, HasEigenvalue (penalty (gaussSector Λ d N) (l : ℂ) +
        ∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) e ∧ 2 * |e| ≤ l ∧
      |e - μ| ≤ r + κ₀ ^ 2 * Fintype.card κ ^ 2 *
        (rotorError N₀ δ * (1 + rotorError N₀ (δ + 1)) + rotorError N₀ (δ + 1)) / (2 * l) +
          2 * (|κ₀| * Fintype.card κ * C / 2) ^ 3 / l ^ 2 := by
  set η := κ₀ ^ 2 * Fintype.card κ ^ 2 *
    (rotorError N₀ δ * (1 + rotorError N₀ (δ + 1)) + rotorError N₀ (δ + 1)) / (2 * l)
  obtain ⟨hV, hc⟩ := smul_sector_spec d N (κ₀ / N₀) hpq hac hp hq
  have hG := isSymmetric_gaussSector Λ d N
  have hT := Feshbach.isSymmetric_effectiveOn (K := gaugeInvariant (gaussSector Λ d N))
    (isSymmetric_penalty hG l)
    (isSymmetric_smul_sum_hopSector N (κ₀ / N₀) σ hσ)
    fun x hx ↦ (resolvent_spec hG (mul_ne_zero hl.ne' two_ne_zero) hV hc x hx).2
  have hcmp := norm_effectiveOn_sub_rotor_le d hN₀ hpq κ₀ hδ hl hφ
  have happrox : ‖Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
      (∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1) φ -
        (μ : ℂ) • φ‖ ≤ (r + η) * ‖φ‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
        (∑ k, (κ₀ : ℂ) • rotorHopSector N N₀ (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1) φ)
        _).trans ?_
    rw [add_mul, add_comm (r * ‖φ‖)]
    exact add_le_add hcmp hr
  obtain ⟨μ', hμ', hμμ'⟩ := Feshbach.exists_hasEigenvalue_abs_sub_le hT hφ0 happrox
  obtain ⟨e, he, he2, hee⟩ := exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector_uniform
    d N hpq hac hp hq σ hσ hN₀ hN hl hl4 hμ'
  refine ⟨e, he, he2, ?_⟩
  calc |e - μ| ≤ |e - μ'| + |μ - μ'| := by
        rw [abs_sub_comm μ μ']
        exact abs_sub_le _ _ _
    _ ≤ _ := by linarith

end Effective

end Rotor

end PenaltyPlaquette

end LGT
