/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteRotorWindow
import LGTLean.Net.Feshbach.SecondOrderEigenvalues

/-!
# Plaquettes from a Gauss-law penalty: the atomic Hamiltonian with the electric energy

In the bosonic proposal of `LGT.PenaltyPlaquette`, "local scattering processes are responsible
to the electric Hamiltonian, as well as, along with neighboring links scattering, Gauss's law
constraint" (arXiv:1503.02312, lines 1809–1811): the atomic Hamiltonian contains, besides the
penalty `H_G = λ Σ_n G_n²` (`eq:HG`, lines 1749–1760) and the hops `V`, the electric energy
`g Σ_e δ_e²`, `δ_e = n_e - N₀`. On the sector of `N` atoms this file treats

  `H = H_G + g Σ_e δ_e² + V`, `V = N₀⁻¹ Σ_k t_k a†_{p k} a_{q k}`,

with the Feshbach–Schur bound with a block-diagonal term
(`LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_add_le`). The electric
energy is not small, but it is diagonal in the number basis, so it commutes with the Gauss
generators and maps the gauge-invariant subspace `K` into itself, and it is positive. The
effective Hamiltonian on `K` is the atomic one of `LGTLean.Examples.PenaltyPlaquetteRotorWindow`,

  `H_at = -(2λ)⁻¹ P V² P + g Σ_e δ_e²` (`LGT.PenaltyPlaquette.atomicEffective`).

The error of replacing the resolvent of `H_G + g Σ_e δ_e²` by that of `H_G` is controlled by a
relative bound of the electric energy of the excitations: writing `‖δ‖ = (Σ_e δ_e²)^{1/2}`, a hop
changes the vector `δ` by `e_p - e_q`, hence `‖δ‖` by at most `√2`, so
`‖ ‖δ‖ a†_p a_q x‖ ≤ (N + 1) / 2 (‖ ‖δ‖ x‖ + √2 ‖x‖)` on the sector and
`⟨V x, Σ_e δ_e² V x⟩ ≤ 2 v² (⟨x, Σ_e δ_e² x⟩ + 2 ‖x‖²)` for `‖V‖ ≤ v`. With
`v = |t| C / 2`, `|t| = Σ_k |t_k|`, (on the sector of `N + 1 ≤ C N₀` atoms, uniformly in `N₀`) and
`4 v ≤ λ`, sorting eigenvalues decreasingly, `λ_i` for `H` on the sector (of dimension `n`) and
`μ_j` for `H_at` on `K` (of dimension `m`):

* `|λ_{n-m+j} - μ_j| ≤ ε(μ_j)` whenever `2 (μ_j + v) ≤ λ`, with
  `ε(μ) = 2 v³ / λ² + 5 v² / (2 λ²) (μ + v² / λ) + g v² / λ²`;
* `λ_i ≥ λ - v` for `i < n - m`;
* every eigenvalue `e < λ / 2 - v - v² / λ` of `H` is within `ε(μ)` of an eigenvalue `μ` of
  `H_at`.

The electric energy enters the error only through `g v² / λ²` and through the energy `μ_j`,
never through `‖g Σ_e δ_e²‖`, which grows with `N₀`. Chaining with
`LGT.PenaltyPlaquette.abs_eigenvalues_atomicEffective_sub_rotorEffective_le` closes the chain
from the atomic Hamiltonian to the compact-QED rotor Hamiltonian
`H_rot = -(2λ)⁻¹ P V_rot² P + g Σ_e δ_e²`: for `g > 0`, `δ > 0` and `2 (μ_j + v) ≤ λ`,

  `|λ_{n-m+j}(H) - λ_j(H_rot)| ≤ ε(μ_j) + η(δ) / (2λ)
    + 4 s √((max (μ_j, λ_j(H_rot)) + s) / (g δ²))`,

with `η(δ)` the rotor error on the window `|δ_e| ≤ δ` and `s = |t|² (C² + 4) / (8λ)`. For
eigenvalues at most `E`, `δ ~ √N₀` and fixed `λ`, `g`, `E` and lattice, the error is
`O(v³ / λ² + v² (E + g) / λ² + N₀^{-1/2})`.

**Scope restriction (sector of fixed atom number, energy window, fixed lattice):** the bound is
proved on the sector of `N` atoms with `N + 1 ≤ C N₀`, for eigenvalues of the effective
Hamiltonian with `2 (μ_j + v) ≤ λ` (energies small compared with the penalty, as in the source's
"`λ` is the largest energy scale in the system"); the comparison with the rotor theory needs
`g > 0` and is useful only for eigenvalues small compared with `g δ²`. The constants grow with
the number of links (`|t|` and `C ≳ |E|`), so nothing is uniform in the size of the lattice. See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760), lines 1773–1793
(condensates of `N₀` atoms and the rotor approximation), lines 1809–1811 (the electric energy from
local scattering) and `fig:Generation-of-plaquette` (lines 1815–1834), where no error bound is
given.

## Main definitions

* `LGT.PenaltyPlaquette.excessVec` — the excesses `(n_e - N₀)_e` as a Euclidean vector.
* `LGT.PenaltyPlaquette.electricRoot` — the square root `‖δ‖` of the electric energy on the
  sector of `N` atoms.
* `LGT.PenaltyPlaquette.electricHamiltonian` — `H`.

## Main results

* `LGT.PenaltyPlaquette.diagEnd_mul_hop_comp` — a diagonal operator moves through a hop.
* `LGT.PenaltyPlaquette.re_inner_electricSector_eq` — `⟨x, Σ_e δ_e² x⟩ = ‖ ‖δ‖ x‖²`.
* `LGT.PenaltyPlaquette.norm_electricRoot_hops_le` — the relative bound of the
  electric energy of the excitations.
* `LGT.PenaltyPlaquette.abs_eigenvalues_electric_sub_atomicEffective_le`,
  `LGT.PenaltyPlaquette.sub_le_eigenvalues_electric`,
  `LGT.PenaltyPlaquette.exists_hasEigenvalue_atomicEffective_of_hasEigenvalue_electric` — the
  low spectrum of `H_G + g Σ_e δ_e² + V` is that of `H_at`, with multiplicity.
* `LGT.PenaltyPlaquette.abs_eigenvalues_electric_sub_rotorEffective_le` — the chain from the
  atomic Hamiltonian to the compact-QED rotor Hamiltonian.
-/

namespace LGT

namespace PenaltyPlaquette

open Boson GaussPenalty GaussPenaltyBound Compression Module.End Submodule

open scoped InnerProductSpace

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### The square root of the electric energy -/

section Root

omit [Fintype E] in
/-- **A diagonal operator moves through a hop**: `f · a†_p a_q = a†_p a_q · f(· - e_q + e_p)`. -/
theorem diagEnd_mul_hop_comp (f : (E → ℕ) → ℂ) (p q : E) :
    diagEnd f * (cr p * an q) = cr p * an q * diagEnd fun n ↦ f (n - Boson.e q + Boson.e p) :=
  Finsupp.lhom_ext fun n z ↦ by
    simp only [mul_apply_eq_comp, an_single, cr_single, diagEnd_single]
    congr 1
    ring

/-- **The excesses `δ_e = n_e - N₀` of an occupation**, as a vector of Euclidean space; its norm
`‖δ‖` is the square root of the electric energy `Σ_e δ_e²`. Source: arXiv:1503.02312,
lines 1776–1784 (`δ` represents the electric field). -/
noncomputable def excessVec (N₀ : ℕ) (n : E → ℕ) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 fun e ↦ (n e : ℝ) - N₀

omit [DecidableEq E] in
/-- `‖δ‖² = Σ_e δ_e²`. -/
theorem norm_excessVec_sq (N₀ : ℕ) (n : E → ℕ) :
    ‖excessVec N₀ n‖ ^ 2 = ∑ e, ((n e : ℝ) - N₀) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

omit [Fintype E] in
/-- A hop `n ↦ n - e_q + e_p` changes each occupation by at most one, and only at `p` and `q`. -/
theorem sq_hop_sub_le {p q : E} (hpq : p ≠ q) (n : E → ℕ) (e : E) :
    (((n - Boson.e q + Boson.e p) e : ℕ) - (n e : ℝ)) ^ 2 ≤
      (if e = p then 1 else 0) + (if e = q then 1 else 0) := by
  by_cases hp : e = p
  · subst hp
    rw [Pi.add_apply, Pi.sub_apply, e_self, e_of_ne hpq]
    simp [hpq]
  by_cases hq : e = q
  · subst hq
    rw [Pi.add_apply, Pi.sub_apply, e_self, e_of_ne hp]
    rcases Nat.eq_zero_or_pos (n e) with h | h
    · simp [h, hp]
    · simp [Nat.cast_sub h, hp]
  · rw [Pi.add_apply, Pi.sub_apply, e_of_ne hp, e_of_ne hq]
    simp [hp, hq]

/-- **A hop changes `‖δ‖` by at most `√2`**: the vector `δ` changes by at most `e_p - e_q`. -/
theorem abs_norm_excessVec_hop_sub_le (N₀ : ℕ) {p q : E} (hpq : p ≠ q) (n : E → ℕ) :
    |‖excessVec N₀ (n - Boson.e q + Boson.e p)‖ - ‖excessVec N₀ n‖| ≤ √2 := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ e, ((excessVec N₀ (n - Boson.e q + Boson.e p) - excessVec N₀ n) e) ^ 2
      ≤ ∑ e, ((if e = p then (1 : ℝ) else 0) + (if e = q then 1 else 0)) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have h := sq_hop_sub_le hpq n e
        simp only [excessVec, PiLp.sub_apply]
        convert h using 2
        ring
    _ = 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        norm_num

variable (E) in
/-- **The square root `‖δ‖ = (Σ_e δ_e²)^{1/2}` of the electric energy** on the sector of `N`
atoms, the compression of a diagonal operator. -/
noncomputable def electricRoot (N N₀ : ℕ) : Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  compress (sector E N) (diagEnd fun n ↦ ((‖excessVec N₀ n‖ : ℝ) : ℂ))

/-- **The electric energy is the square of its root**: `⟨x, Σ_e δ_e² x⟩ = ‖ ‖δ‖ x‖²`. -/
theorem re_inner_electricSector_eq (N N₀ : ℕ) (x : EuclideanSpace ℂ (sector E N)) :
    RCLike.re ⟪x, electricSector E N N₀ x⟫_ℂ = ‖electricRoot E N N₀ x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [electricRoot, compress_diagEnd_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_excessVec_sq, electricSector_apply, RCLike.inner_apply, mul_assoc,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.re_to_complex,
    Complex.ofReal_re]

/-- **The root of the electric energy moves through a hop**:
`‖δ‖ a†_p a_q = a†_p a_q ‖δ(· - e_q + e_p)‖` on the sector of `N` atoms. -/
theorem electricRoot_hopSector (N N₀ : ℕ) (p q : E) (x : EuclideanSpace ℂ (sector E N)) :
    electricRoot E N N₀ (hopSector N p q x) = hopSector N p q (compress (sector E N)
      (diagEnd fun n ↦ ((‖excessVec N₀ (n - Boson.e q + Boson.e p)‖ : ℝ) : ℂ)) x) := by
  have h1 := compress_mul (s := sector E N)
    (preserves_diagEnd fun n ↦ ((‖excessVec N₀ n‖ : ℝ) : ℂ)) (preserves_hop N p q)
  have h2 := compress_mul (s := sector E N) (preserves_hop N p q)
    (preserves_diagEnd fun n ↦ ((‖excessVec N₀ (n - Boson.e q + Boson.e p)‖ : ℝ) : ℂ))
  rw [diagEnd_mul_hop_comp] at h1
  have h := LinearMap.congr_fun (h1.symm.trans h2) x
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at h
  exact h

/-- The shifted root differs from the root by at most `√2` in norm. -/
theorem norm_compress_root_hop_le (N N₀ : ℕ) {p q : E} (hpq : p ≠ q)
    (x : EuclideanSpace ℂ (sector E N)) :
    ‖compress (sector E N)
        (diagEnd fun n ↦ ((‖excessVec N₀ (n - Boson.e q + Boson.e p)‖ : ℝ) : ℂ)) x‖ ≤
      ‖electricRoot E N N₀ x‖ + √2 * ‖x‖ := by
  have hdiff : compress (sector E N)
      (diagEnd fun n ↦ ((‖excessVec N₀ (n - Boson.e q + Boson.e p)‖ : ℝ) : ℂ)) x =
      electricRoot E N N₀ x + compress (sector E N) (diagEnd fun n ↦
        ((‖excessVec N₀ (n - Boson.e q + Boson.e p)‖ - ‖excessVec N₀ n‖ : ℝ) : ℂ)) x := by
    ext c
    simp only [electricRoot, compress_diagEnd_apply, PiLp.add_apply, Complex.ofReal_sub]
    ring
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (norm_compress_diagEnd_le
    (Real.sqrt_nonneg 2) (fun c _ ↦ ?_) x))
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_norm_excessVec_hop_sub_le N₀ hpq c

/-- **The root of the electric energy after a hop**:
`‖ ‖δ‖ a†_p a_q x‖ ≤ (N + 1) / 2 (‖ ‖δ‖ x‖ + √2 ‖x‖)` on the sector of `N` atoms. -/
theorem norm_electricRoot_hopSector_le (N N₀ : ℕ) {p q : E} (hpq : p ≠ q)
    (x : EuclideanSpace ℂ (sector E N)) :
    ‖electricRoot E N N₀ (hopSector N p q x)‖ ≤
      (N + 1) / 2 * (‖electricRoot E N N₀ x‖ + √2 * ‖x‖) := by
  rw [electricRoot_hopSector]
  exact (norm_hopSector_le N hpq _).trans
    (mul_le_mul_of_nonneg_left (norm_compress_root_hop_le N N₀ hpq x) (by positivity))

/-- **The relative bound of the electric energy of the excitations**: for the hops
`V = Σ_k t_k a†_{p k} a_{q k}`, `‖ ‖δ‖ V x‖ ≤ Σ_k |t_k| (N + 1) / 2 (‖ ‖δ‖ x‖ + √2 ‖x‖)` on the
sector of `N` atoms. -/
theorem norm_electricRoot_hops_le {Λ : Lattice V E} {κ : Type*} [Fintype κ] (h : HopFamily Λ κ)
    (N N₀ : ℕ) (x : EuclideanSpace ℂ (sector E N)) :
    ‖electricRoot E N N₀ (h.hops N x)‖ ≤
      h.weight * (N + 1) / 2 * (‖electricRoot E N N₀ x‖ + √2 * ‖x‖) := by
  rw [HopFamily.hops_apply, map_sum]
  simp only [map_smul]
  exact (h.norm_sum_smul_le fun k ↦ norm_electricRoot_hopSector_le N N₀ (h.ne k) x).trans_eq
    (by ring)

end Root

/-! ### The Feshbach–Schur bound with the electric energy -/

section Electric

/-- `⟨x, g Σ_e δ_e² x⟩ = g ‖ ‖δ‖ x‖²`. -/
theorem re_inner_smul_electricSector (N N₀ : ℕ) (g : ℝ) (x : EuclideanSpace ℂ (sector E N)) :
    RCLike.re ⟪x, ((g : ℂ) • electricSector E N N₀) x⟫_ℂ = g * ‖electricRoot E N N₀ x‖ ^ 2 := by
  rw [LinearMap.smul_apply, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, re_inner_electricSector_eq]

/-- The electric energy `g Σ_e δ_e²` with `g ≥ 0` is positive semidefinite. -/
theorem re_inner_smul_electricSector_nonneg (N N₀ : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (x : EuclideanSpace ℂ (sector E N)) :
    0 ≤ RCLike.re ⟪x, ((g : ℂ) • electricSector E N N₀) x⟫_ℂ := by
  rw [re_inner_smul_electricSector]
  positivity

variable {Λ : Lattice V E} {κ : Type*} [Fintype κ] (h : HopFamily Λ κ) (d : V → ℤ) {N N₀ : ℕ}

/-- **The relative bound of the electric energy for the scalar resolvent**: with
`R = (2λ)⁻¹`, `v ≥ Σ_k |t_k| (N + 1) / 2` and `g ≥ 0`,
`⟨R V φ, g Σ_e δ_e² R V φ⟩ ≤ v² / (2 λ²) ⟨φ, g Σ_e δ_e² φ⟩ + g v² / λ² ‖φ‖²`. -/
theorem re_inner_resolvent_electric_le {l v g : ℝ} (hl : 0 < l) (hg : 0 ≤ g)
    (hv : h.weight * (N + 1) / 2 ≤ v) (φ : EuclideanSpace ℂ (sector E N)) :
    RCLike.re ⟪(((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _) (h.hops N φ),
      ((g : ℂ) • electricSector E N N₀) ((((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _)
        (h.hops N φ))⟫_ℂ ≤
      v ^ 2 / (2 * l ^ 2) * RCLike.re ⟪φ, ((g : ℂ) • electricSector E N N₀) φ⟫_ℂ +
        g * v ^ 2 / l ^ 2 * ‖φ‖ ^ 2 := by
  rw [LinearMap.smul_apply, one_apply_eq_self, re_inner_smul_electricSector,
    re_inner_smul_electricSector, map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow]
  have hy := (norm_electricRoot_hops_le h N N₀ φ).trans
    (mul_le_mul_of_nonneg_right hv (by positivity))
  set A := ‖electricRoot E N N₀ φ‖
  set Y := ‖electricRoot E N N₀ (h.hops N φ)‖
  -- `Y² ≤ 2 v² (A² + 2 ‖φ‖²)`
  have hY2 : Y ^ 2 ≤ v ^ 2 * (2 * (A ^ 2 + 2 * ‖φ‖ ^ 2)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg v)
    refine add_sq_le.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  calc g * ((l * 2)⁻¹ ^ 2 * Y ^ 2)
      ≤ g * ((l * 2)⁻¹ ^ 2 * (v ^ 2 * (2 * (A ^ 2 + 2 * ‖φ‖ ^ 2)))) := by gcongr
    _ = v ^ 2 / (2 * l ^ 2) * (g * A ^ 2) + g * v ^ 2 / l ^ 2 * ‖φ‖ ^ 2 := by
        field_simp

/-- **The atomic Hamiltonian with the electric energy**, `H = λ Σ_n G_n² + g Σ_e δ_e² + V`, on the
sector of `N` atoms, with hops of amplitudes `t_k / N₀`. Source: arXiv:1503.02312, `eq:HG`
(lines 1749–1760) and lines 1809–1811. -/
noncomputable def electricHamiltonian (N N₀ : ℕ) (l g : ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  penalty (gaussSector Λ d N) (l : ℂ) + (g : ℂ) • electricSector E N N₀ +
    (h.scale (N₀ : ℝ)⁻¹).hops N

/-- The atomic Hamiltonian with the electric energy is symmetric. -/
theorem isSymmetric_electricHamiltonian (N N₀ : ℕ) (l g : ℝ) :
    (electricHamiltonian h d N N₀ l g).IsSymmetric :=
  ((isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l).add
    ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g))).add
    ((h.scale (N₀ : ℝ)⁻¹).isSymmetric_hops N)

variable {l v g C : ℝ} (hl : 0 < l) (hg : 0 ≤ g) (hN : (N + 1 : ℝ) ≤ C * N₀)
  (hv : h.weight * C / 2 ≤ v)
include hl hg hN hv

/-- **The low spectrum of the atomic Hamiltonian with the electric energy is that of the atomic
effective Hamiltonian, with multiplicity.** On the sector of `N` atoms with `N + 1 ≤ C N₀`, let
`H = λ Σ_n G_n² + g Σ_e δ_e² + N₀⁻¹ Σ_k t_k a†_{p k} a_{q k}` (sum Gauss law with integer charges,
`g ≥ 0`), and `H_at = -(2λ)⁻¹ P V² P + g Σ_e δ_e²` on the gauge-invariant subspace `K`. Let
`v ≥ Σ_k |t_k| C / 2` with `4 v ≤ λ`. Sorting decreasingly, if the `j`-th eigenvalue `μ_j` of
`H_at` satisfies `2 (μ_j + v) ≤ λ`, the `(n - m + j)`-th eigenvalue of `H` (`n`, `m` the
dimensions of the sector and of `K`) is within
`2 v³ / λ² + 5 v² / (2 λ²) (μ_j + v² / λ) + g v² / λ²` of `μ_j`. Source: arXiv:1503.02312,
`eq:HG` (lines 1749–1760), lines 1809–1811 and 1815–1834. -/
theorem abs_eigenvalues_electric_sub_atomicEffective_le (hv4 : 4 * v ≤ l) {n m : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (sector E N)) = n)
    (hm : Module.finrank ℂ (gaugeSector Λ d N) = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j)
    (hμ : 2 * ((isSymmetric_atomicEffective h d N N₀ l g).eigenvalues hm j + v) ≤ l) :
    |(isSymmetric_electricHamiltonian h d N N₀ l g).eigenvalues hn i -
        (isSymmetric_atomicEffective h d N N₀ l g).eigenvalues hm j| ≤
      2 * v ^ 3 / l ^ 2 + 5 * v ^ 2 / (2 * l ^ 2) *
          ((isSymmetric_atomicEffective h d N N₀ l g).eigenvalues hm j + v ^ 2 / l) +
        g * v ^ 2 / l ^ 2 := by
  have hv' := (h.weight_scale_inv_le N hN).trans hv
  refine (Feshbach.abs_eigenvalues_sub_eigenvalues_add_le
    (isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l)
    (penalty_apply_of_mem_gaugeSector Λ d N _) hl (gap_penalty_gaussSector Λ d N hl.le)
    ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g))
    (fun _ hx ↦ smul_mem _ _ (compress_diagEnd_mem_gaugeInvariant Λ d N _ hx))
    (re_inner_smul_electricSector_nonneg N N₀ hg) ((h.scale _).isSymmetric_hops N)
    (((h.scale _).bound_nonneg N).trans hv')
    ((h.scale _).norm_hops_le_of_le N hv') hv4 ((h.scale _).resolvent_apply d N hl)
    (by positivity) (by positivity) (fun φ _ ↦ re_inner_resolvent_electric_le _ hl hg hv' φ)
    (isSymmetric_atomicEffective h d N N₀ l g) (fun _ ↦ rfl) hn hm hij hμ).trans_eq ?_
  ring

/-- **Every low eigenvalue of the atomic Hamiltonian with the electric energy is close to one of
the atomic effective Hamiltonian**: under the hypotheses of
`LGT.PenaltyPlaquette.abs_eigenvalues_electric_sub_atomicEffective_le`, every eigenvalue `e` of
`H` with `e < λ / 2 - v - v² / λ` lies within
`2 v³ / λ² + 5 v² / (2 λ²) (μ + v² / λ) + g v² / λ²` of an eigenvalue `μ` of `H_at` with
`2 (μ + v) ≤ λ`. Source: arXiv:1503.02312, lines 1749–1760, 1809–1811 and 1815–1834. -/
theorem exists_hasEigenvalue_atomicEffective_of_hasEigenvalue_electric (hv4 : 4 * v ≤ l) {e : ℝ}
    (he : HasEigenvalue (electricHamiltonian h d N N₀ l g) e) (hel : e < l / 2 - v - v ^ 2 / l) :
    ∃ μ : ℝ, HasEigenvalue (atomicEffective h d N N₀ l g) μ ∧ 2 * (μ + v) ≤ l ∧
      |e - μ| ≤ 2 * v ^ 3 / l ^ 2 + 5 * v ^ 2 / (2 * l ^ 2) * (μ + v ^ 2 / l) +
        g * v ^ 2 / l ^ 2 := by
  have hv' := (h.weight_scale_inv_le N hN).trans hv
  obtain ⟨μ, hμ, hμl, h1⟩ := Feshbach.exists_hasEigenvalue_add_of_hasEigenvalue
    (isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l)
    (penalty_apply_of_mem_gaugeSector Λ d N _) hl (gap_penalty_gaussSector Λ d N hl.le)
    ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g))
    (fun _ hx ↦ smul_mem _ _ (compress_diagEnd_mem_gaugeInvariant Λ d N _ hx))
    (re_inner_smul_electricSector_nonneg N N₀ hg) ((h.scale _).isSymmetric_hops N)
    (((h.scale _).bound_nonneg N).trans hv')
    ((h.scale _).norm_hops_le_of_le N hv') hv4 ((h.scale _).resolvent_apply d N hl)
    (by positivity) (by positivity) (fun φ _ ↦ re_inner_resolvent_electric_le _ hl hg hv' φ)
    (isSymmetric_atomicEffective h d N N₀ l g) (fun _ ↦ rfl) he hel
  exact ⟨μ, hμ, hμl, h1.trans_eq (by ring)⟩

/-- **The eigenvalues above the low block**: the `i`-th eigenvalue of `H_G + g Σ_e δ_e² + V`
(sorted decreasingly) is at least `λ - v` for `i < n - m`. Source: arXiv:1503.02312,
lines 1749–1760. -/
theorem sub_le_eigenvalues_electric {n m : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (sector E N)) = n)
    (hm : Module.finrank ℂ (gaugeSector Λ d N) = m) {i : Fin n} (hi : (i : ℕ) < n - m) :
    l - v ≤ (isSymmetric_electricHamiltonian h d N N₀ l g).eigenvalues hn i :=
  Feshbach.sub_le_eigenvalues_add (isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l)
    (gap_penalty_gaussSector Λ d N hl.le) ((h.scale _).isSymmetric_hops N)
    ((h.scale _).norm_hops_le_of_le N ((h.weight_scale_inv_le N hN).trans hv))
    ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g))
    (re_inner_smul_electricSector_nonneg N N₀ hg) hn hm hi

omit hg

/-- **From the atomic Hamiltonian to compact QED**: the chain from
`H = λ Σ_n G_n² + g Σ_e δ_e² + N₀⁻¹ Σ_k t_k a†_{p k} a_{q k}` on the sector of `N` atoms to the
compact-QED rotor Hamiltonian `H_rot = -(2λ)⁻¹ P V_rot² P + g Σ_e δ_e²` on the gauge-invariant
subspace (plaquette and electric terms, in the variables of the atoms). Under the hypotheses of
`LGT.PenaltyPlaquette.abs_eigenvalues_electric_sub_atomicEffective_le` with `g > 0`, for every
`δ > 0`, sorting decreasingly, with `μ_j` the `j`-th eigenvalue of
`H_at = -(2λ)⁻¹ P V² P + g Σ_e δ_e²` and `ρ_j` that of `H_rot`, if `2 (μ_j + v) ≤ λ` then
`|λ_{n-m+j}(H) - ρ_j| ≤ 2 v³ / λ² + 5 v² / (2 λ²) (μ_j + v² / λ) + g v² / λ² + η(δ) / (2λ)
+ 4 s √((max (μ_j, ρ_j) + s) / (g δ²))`, with
`η(δ) = |t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1))`, `|t| = Σ_k |t_k|`, `ε` the rotor error, and
`s = |t|² (C² + 4) / (8λ)`. The first three terms are the Feshbach–Schur error with the electric
energy, the fourth the rotor approximation on the window `|δ_e| ≤ δ`, the last the weight that the
electric energy leaves outside it. Source: arXiv:1503.02312, `eq:HG` (lines 1749–1760),
lines 1773–1793 (the rotor approximation), 1809–1811 (the electric energy) and 1815–1834 (the
plaquettes). -/
theorem abs_eigenvalues_electric_sub_rotorEffective_le (hN₀ : 0 < N₀) (hg : 0 < g)
    (hv4 : 4 * v ≤ l) {δ : ℝ} (hδ : 0 < δ) {n m : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (sector E N)) = n)
    (hm : Module.finrank ℂ (gaugeSector Λ d N) = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j)
    (hμ : 2 * ((isSymmetric_atomicEffective h d N N₀ l g).eigenvalues hm j + v) ≤ l) :
    |(isSymmetric_electricHamiltonian h d N N₀ l g).eigenvalues hn i -
        (isSymmetric_rotorEffective h d N N₀ l g).eigenvalues hm j| ≤
      2 * v ^ 3 / l ^ 2 + 5 * v ^ 2 / (2 * l ^ 2) *
          ((isSymmetric_atomicEffective h d N N₀ l g).eigenvalues hm j + v ^ 2 / l) +
        g * v ^ 2 / l ^ 2 +
      (h.rotorDefect N₀ δ / (2 * l) + 4 * (h.weight ^ 2 * (C ^ 2 + 4) / (8 * l)) *
          √((max ((isSymmetric_atomicEffective h d N N₀ l g).eigenvalues hm j)
              ((isSymmetric_rotorEffective h d N N₀ l g).eigenvalues hm j) +
            h.weight ^ 2 * (C ^ 2 + 4) / (8 * l)) / (g * δ ^ 2))) :=
  (abs_sub_le _ _ _).trans (add_le_add
    (abs_eigenvalues_electric_sub_atomicEffective_le h d hl hg.le hN hv hv4 hn hm hij hμ)
    (abs_eigenvalues_atomicEffective_sub_rotorEffective_le h d hl g hN₀ hN hg hδ hm j))

end Electric

end PenaltyPlaquette

end LGT
