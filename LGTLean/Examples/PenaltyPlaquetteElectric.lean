/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteRotorWindow
import LGTLean.Reduction.FeshbachDiagonal

/-!
# Plaquettes from a Gauss-law penalty: the atomic Hamiltonian with the electric energy

In the bosonic proposal of `LGT.PenaltyPlaquette`, "local scattering processes are responsible
to the electric Hamiltonian, as well as, along with neighboring links scattering, Gauss's law
constraint" (arXiv:1503.02312, lines 1809–1811): the atomic Hamiltonian contains, besides the
penalty `H_G = λ Σ_n G_n²` (`eq:HG`, lines 1749–1760) and the hops `V`, the electric energy
`g Σ_e δ_e²`, `δ_e = n_e - N₀`. On the sector of `N` atoms this file treats

  `H = H_G + g Σ_e δ_e² + V`, `V = (κ₀ / N₀) Σ_k a†_{p k} a_{q k}`,

with the Feshbach–Schur bound with a block-diagonal term of `LGT.FeshbachDiagonal`. The electric
energy is not small, but it is diagonal in the number basis, so it commutes with the Gauss
generators and maps the gauge-invariant subspace `K` into itself, and it is positive. The
effective Hamiltonian on `K` is the atomic one of `LGTLean.Examples.PenaltyPlaquetteRotorWindow`,

  `H_at = -(2λ)⁻¹ P V² P + g Σ_e δ_e²` (`LGT.PenaltyPlaquette.atomicEffective`).

The error of replacing the resolvent of `H_G + g Σ_e δ_e²` by that of `H_G` is controlled by a
relative bound of the electric energy of the excitations: writing `‖δ‖ = (Σ_e δ_e²)^{1/2}`, a hop
changes the vector `δ` by `e_p - e_q`, hence `‖δ‖` by at most `√2`, so
`‖ ‖δ‖ a†_p a_q x‖ ≤ (N + 1) / 2 (‖ ‖δ‖ x‖ + √2 ‖x‖)` on the sector and
`⟨V x, Σ_e δ_e² V x⟩ ≤ 2 v² (⟨x, Σ_e δ_e² x⟩ + 2 ‖x‖²)` for `‖V‖ ≤ v`. With
`v = |κ₀| |κ| C / 2` (on the sector of `N + 1 ≤ C N₀` atoms, uniformly in `N₀`) and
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

with `η(δ)` the rotor error on the window `|δ_e| ≤ δ` and `s = κ₀² |κ|² (C² + 4) / (8λ)`. For
eigenvalues at most `E`, `δ ~ √N₀` and fixed `λ`, `g`, `E` and lattice, the error is
`O(v³ / λ² + v² (E + g) / λ² + N₀^{-1/2})`.

**Scope restriction (sector of fixed atom number, energy window, fixed lattice):** the bound is
proved on the sector of `N` atoms with `N + 1 ≤ C N₀`, for eigenvalues of the effective
Hamiltonian with `2 (μ_j + v) ≤ λ` (energies small compared with the penalty, as in the source's
"`λ` is the largest energy scale in the system"); the comparison with the rotor theory needs
`g > 0` and is useful only for eigenvalues small compared with `g δ²`. The constants grow with
the number of links (`|κ|` and `C ≳ |E|`), so nothing is uniform in the size of the lattice. See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760), lines 1773–1793
(condensates of `N₀` atoms and the rotor approximation), lines 1809–1811 (the electric energy from
local scattering) and `fig:Generation-of-plaquette` (lines 1815–1834); for the second-order
effective Hamiltonian, Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main definitions

* `LGT.PenaltyPlaquette.excessVec` — the excesses `(n_e - N₀)_e` as a Euclidean vector.
* `LGT.PenaltyPlaquette.electricRoot` — the square root `‖δ‖` of the electric energy on the
  sector of `N` atoms.

## Main results

* `LGT.PenaltyPlaquette.diagEnd_mul_hop_comp` — a diagonal operator moves through a hop.
* `LGT.PenaltyPlaquette.re_inner_electricSector_eq` — `⟨x, Σ_e δ_e² x⟩ = ‖ ‖δ‖ x‖²`.
* `LGT.PenaltyPlaquette.norm_electricRoot_smul_sum_hopSector_le` — the relative bound of the
  electric energy of the excitations.
* `LGT.PenaltyPlaquette.abs_eigenvalues_electric_sub_atomicEffective_le`,
  `LGT.PenaltyPlaquette.sub_le_eigenvalues_electric`,
  `LGT.PenaltyPlaquette.exists_hasEigenvalue_atomicEffective_of_hasEigenvalue_electric` — the
  low spectrum of `H_G + g Σ_e δ_e² + V` is that of `H_at`, with multiplicity.
* `LGT.PenaltyPlaquette.abs_eigenvalues_electric_sub_rotorEffective_le` — the chain from the
  atomic Hamiltonian to the compact-QED rotor Hamiltonian.
-/

namespace LGT

namespace Compression

variable {X : Type*} [DecidableEq X] {s : Finset X}

/-- **A diagonal operator with entries bounded by `B` on `s`** has norm at most `B` on `ℓ²(s)`. -/
theorem norm_compress_diagEnd_le {f : X → ℂ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ c ∈ s, ‖f c‖ ≤ B)
    (x : EuclideanSpace ℂ s) : ‖compress s (diagEnd f) x‖ ≤ B * ‖x‖ := by
  have hle : ‖compress s (diagEnd f) x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [compress_diagEnd_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf c c.2) 2)
      (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle

/-- The compression of a diagonal operator is additive in the diagonal. -/
theorem compress_diagEnd_add_apply (f g : X → ℂ) (x : EuclideanSpace ℂ s) :
    compress s (diagEnd (f + g)) x = compress s (diagEnd f) x + compress s (diagEnd g) x := by
  ext c
  simp only [compress_diagEnd_apply, PiLp.add_apply, Pi.add_apply, add_mul]

end Compression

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
    simp only [Module.End.mul_apply, an_single, cr_single, diagEnd_single]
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
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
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
  exact (norm_compress_hop_le N hpq _).trans
    (mul_le_mul_of_nonneg_left (norm_compress_root_hop_le N N₀ hpq x) (by positivity))

/-- **The relative bound of the electric energy of the excitations**: for hops of amplitude
`t`, `‖ ‖δ‖ V x‖ ≤ |t| |κ| (N + 1) / 2 (‖ ‖δ‖ x‖ + √2 ‖x‖)` on the sector of `N` atoms. -/
theorem norm_electricRoot_smul_sum_hopSector_le {κ : Type*} [Fintype κ] (N N₀ : ℕ) (t : ℝ)
    {p q : κ → E} (hpq : ∀ k, p k ≠ q k) (x : EuclideanSpace ℂ (sector E N)) :
    ‖electricRoot E N N₀ ((∑ k, (t : ℂ) • hopSector N (p k) (q k)) x)‖ ≤
      |t| * Fintype.card κ * (N + 1) / 2 * (‖electricRoot E N N₀ x‖ + √2 * ‖x‖) := by
  rw [LinearMap.sum_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖electricRoot E N N₀ (((t : ℂ) • hopSector N (p k) (q k)) x)‖
      = ∑ k, |t| * ‖electricRoot E N N₀ (hopSector N (p k) (q k) x)‖ := by
        simp only [LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_real,
          Real.norm_eq_abs]
    _ ≤ ∑ _k : κ, |t| * ((N + 1) / 2 * (‖electricRoot E N N₀ x‖ + √2 * ‖x‖)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (norm_electricRoot_hopSector_le N N₀ (hpq k) x) (abs_nonneg t)
    _ = |t| * Fintype.card κ * (N + 1) / 2 * (‖electricRoot E N N₀ x‖ + √2 * ‖x‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Root

/-! ### The Feshbach–Schur bound with the electric energy -/

section Electric

variable {Λ : Lattice V E} {κ : Type*} [Fintype κ]

/-- On the sector of `N ≤ C N₀ - 1` atoms, hops of amplitude `κ₀ / N₀` have norm at most
`|κ₀| |κ| C / 2`, uniformly in `N₀`. -/
private theorem abs_div_mul_le' {κ₀ C : ℝ} {N N₀ : ℕ} (hN₀ : 0 < N₀)
    (hN : (N + 1 : ℝ) ≤ C * N₀) (n : ℕ) : |κ₀ / N₀| * n * (N + 1) / 2 ≤ |κ₀| * n * C / 2 := by
  have hN₀' : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  rw [abs_div, Nat.abs_cast, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div,
    div_le_div_iff₀ (by positivity) two_pos]
  have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ |κ₀| * n)
  nlinarith

omit [Fintype V] in
/-- The electric energy `g Σ_e δ_e²` with `g ≥ 0` is positive semidefinite. -/
theorem re_inner_smul_electricSector_nonneg (N N₀ : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (x : EuclideanSpace ℂ (sector E N)) :
    0 ≤ RCLike.re ⟪x, ((g : ℂ) • electricSector E N N₀) x⟫_ℂ := by
  rw [LinearMap.smul_apply, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, re_inner_electricSector_eq]
  positivity

omit [Fintype V] in
/-- **The relative bound of the electric energy for the scalar resolvent**: with
`R = (2λ)⁻¹`, `‖V‖ ≤ v` for the hops `V` of amplitude `κ₀ / N₀` and `g ≥ 0`,
`⟨R V φ, g Σ_e δ_e² R V φ⟩ ≤ v² / (2 λ²) ⟨φ, g Σ_e δ_e² φ⟩ + g v² / λ² ‖φ‖²`. -/
theorem re_inner_resolvent_electric_le (N N₀ : ℕ) {p q : κ → E} (hpq : ∀ k, p k ≠ q k)
    (κ₀ : ℝ) {l v g : ℝ} (hl : 0 < l) (hg : 0 ≤ g)
    (hv : |κ₀ / N₀| * Fintype.card κ * (N + 1) / 2 ≤ v) (φ : EuclideanSpace ℂ (sector E N)) :
    RCLike.re ⟪((((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _)
        ((∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) φ)),
      ((g : ℂ) • electricSector E N N₀) ((((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _)
        ((∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) φ))⟫_ℂ ≤
      v ^ 2 / (2 * l ^ 2) * RCLike.re ⟪φ, ((g : ℂ) • electricSector E N N₀) φ⟫_ℂ +
        g * v ^ 2 / l ^ 2 * ‖φ‖ ^ 2 := by
  set y := (∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) φ
  have hre : ∀ z : EuclideanSpace ℂ (sector E N), RCLike.re ⟪z, ((g : ℂ) •
      electricSector E N N₀) z⟫_ℂ = g * ‖electricRoot E N N₀ z‖ ^ 2 := fun z ↦ by
    rw [LinearMap.smul_apply, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, re_inner_electricSector_eq]
  have hR : ((((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _) y) = (((l * 2)⁻¹ : ℝ) : ℂ) • y := by
    rw [LinearMap.smul_apply, Module.End.one_apply, Complex.ofReal_inv]
  rw [hR, hre, hre, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hy := (norm_electricRoot_smul_sum_hopSector_le N N₀ (κ₀ / N₀) hpq φ).trans
    (mul_le_mul_of_nonneg_right hv (by positivity))
  set A := ‖electricRoot E N N₀ φ‖
  set B := ‖φ‖
  set Y := ‖electricRoot E N N₀ y‖
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  -- `Y² ≤ 2 v² (A² + 2 B²)`
  have hY2 : Y ^ 2 ≤ 2 * v ^ 2 * (A ^ 2 + 2 * B ^ 2) := by
    have h3 : Y ^ 2 ≤ (v * (A + √2 * B)) ^ 2 := pow_le_pow_left₀ hY hy 2
    have h4 : 2 * (A ^ 2 + 2 * B ^ 2) - (A + √2 * B) ^ 2 = (A - √2 * B) ^ 2 := by
      linear_combination (-2 * B ^ 2) * h2
    have h5 : (A + √2 * B) ^ 2 ≤ 2 * (A ^ 2 + 2 * B ^ 2) := by
      linarith [sq_nonneg (A - √2 * B)]
    calc Y ^ 2 ≤ (v * (A + √2 * B)) ^ 2 := h3
      _ = v ^ 2 * (A + √2 * B) ^ 2 := by ring
      _ ≤ v ^ 2 * (2 * (A ^ 2 + 2 * B ^ 2)) := mul_le_mul_of_nonneg_left h5 (sq_nonneg v)
      _ = 2 * v ^ 2 * (A ^ 2 + 2 * B ^ 2) := by ring
  have hl2 : (l * 2)⁻¹ ^ 2 = 1 / (4 * l ^ 2) := by
    field_simp
    ring
  rw [mul_pow, hl2]
  have hgY := mul_le_mul_of_nonneg_left hY2 hg
  have : g * (1 / (4 * l ^ 2) * Y ^ 2) = g * Y ^ 2 / (4 * l ^ 2) := by ring
  rw [this, div_le_iff₀ (by positivity)]
  have e1 : (v ^ 2 / (2 * l ^ 2) * (g * A ^ 2) + g * v ^ 2 / l ^ 2 * B ^ 2) * (4 * l ^ 2) =
      2 * g * v ^ 2 * (A ^ 2 + 2 * B ^ 2) := by
    field_simp
    ring
  rw [e1]
  linarith

omit [Fintype κ] in
/-- The hypotheses of the Feshbach–Schur bounds for the hops with amplitude `t`. -/
private theorem electric_shifts (d : V → ℤ) (N : ℕ) (t : ℝ) {p q : κ → E} {a b c : κ → V}
    (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0)) :
    (∀ k, Shifts (gaussSector Λ d N) ((t : ℂ) • hopSector N (p k) (q k))
      fun v ↦ inc Λ v (p k) - inc Λ v (q k)) ∧
    ∀ k, ∑ v, (inc Λ v (p k) - inc Λ v (q k)) ^ 2 = ((2 : ℝ) : ℂ) :=
  ⟨fun k ↦ (shifts_hopSector Λ d N (hpq k)).smul _, fun k ↦ by
    rw [sum_sq_shift Λ (hac k) (hp k) (hq k)]
    norm_num⟩

/-- All hypotheses of the Feshbach–Schur bound with the electric energy, on the sector. -/
private theorem electric_spec (d : V → ℤ) {N N₀ : ℕ} (hN₀ : 0 < N₀) {p q : κ → E}
    {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    {κ₀ C : ℝ} (hN : (N + 1 : ℝ) ≤ C * N₀) {l v g : ℝ} (hl : 0 < l) (hg : 0 ≤ g)
    (hv : |κ₀| * Fintype.card κ * C / 2 ≤ v) :
    (∀ x ∈ gaugeInvariant (gaussSector Λ d N), penalty (gaussSector Λ d N) (l : ℂ) x = 0) ∧
    (∀ x ∈ (gaugeInvariant (gaussSector Λ d N))ᗮ,
      l * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, penalty (gaussSector Λ d N) (l : ℂ) x⟫_ℂ) ∧
    (∀ x ∈ gaugeInvariant (gaussSector Λ d N),
      ((g : ℂ) • electricSector E N N₀) x ∈ gaugeInvariant (gaussSector Λ d N)) ∧
    (∀ x, 0 ≤ RCLike.re ⟪x, ((g : ℂ) • electricSector E N N₀) x⟫_ℂ) ∧
    (0 ≤ v) ∧
    (∀ x, ‖(∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) x‖ ≤ v * ‖x‖) ∧
    (∀ x ∈ gaugeInvariant (gaussSector Λ d N),
      ((((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _)
          ((∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) x)) ∈
            (gaugeInvariant (gaussSector Λ d N))ᗮ ∧
        penalty (gaussSector Λ d N) (l : ℂ) ((((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _)
          ((∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) x)) =
          (∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) x) ∧
    (∀ φ ∈ gaugeInvariant (gaussSector Λ d N),
      RCLike.re ⟪((((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _)
          ((∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) φ)),
        ((g : ℂ) • electricSector E N N₀) ((((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _)
          ((∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) φ))⟫_ℂ ≤
      v ^ 2 / (2 * l ^ 2) * RCLike.re ⟪φ, ((g : ℂ) • electricSector E N N₀) φ⟫_ℂ +
        g * v ^ 2 / l ^ 2 * ‖φ‖ ^ 2) := by
  obtain ⟨hV, hc⟩ := electric_shifts d N (κ₀ / N₀) hpq hac hp hq
  have hG := isSymmetric_gaussSector Λ d N
  have hv' : |κ₀ / N₀| * Fintype.card κ * (N + 1) / 2 ≤ v :=
    (abs_div_mul_le' hN₀ hN _).trans hv
  refine ⟨fun x hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx),
    fun x hx ↦ ?_, fun x hx ↦ smul_mem _ _ (compress_diagEnd_mem_gaugeInvariant Λ d N _ hx),
    re_inner_smul_electricSector_nonneg N N₀ hg, le_trans (by positivity) hv',
    fun x ↦ (norm_smul_sum_hopSector_le N (κ₀ / N₀) hpq x).trans
      (mul_le_mul_of_nonneg_right hv' (norm_nonneg x)),
    resolvent_spec hG (mul_ne_zero hl.ne' two_ne_zero) hV hc,
    fun φ _ ↦ re_inner_resolvent_electric_le N N₀ hpq κ₀ hl hg hv' φ⟩
  have := gap_penalty hG hl.le (gap_gaussSector Λ d N) x hx
  rwa [mul_one] at this

omit [Fintype V] in
/-- The effective Hamiltonian of the atoms acts as `H_eff + g Σ_e δ_e²` on the gauge-invariant
subspace. -/
theorem coe_atomicEffective_apply (d : V → ℤ) (N N₀ : ℕ) (p q : κ → E) (κ₀ l g : ℝ)
    (φ : gaugeInvariant (gaussSector Λ d N)) :
    (atomicEffective Λ d N N₀ p q κ₀ l g φ : EuclideanSpace ℂ (sector E N)) =
      Feshbach.effective (gaugeInvariant (gaussSector Λ d N))
          (∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1) φ +
        ((g : ℂ) • electricSector E N N₀) φ :=
  rfl

/-- **The low spectrum of the atomic Hamiltonian with the electric energy is that of the atomic
effective Hamiltonian, with multiplicity.** On the sector of `N` atoms with `N + 1 ≤ C N₀`, let
`H = λ Σ_n G_n² + g Σ_e δ_e² + (κ₀ / N₀) Σ_k a†_{p k} a_{q k}` (sum Gauss law with integer
charges, hops between links meeting `a k, b k` and `b k, c k`, closed under reversal, `g ≥ 0`),
and `H_at = -(2λ)⁻¹ P V² P + g Σ_e δ_e²` on the gauge-invariant subspace `K`. Let
`v ≥ |κ₀| |κ| C / 2` with `4 v ≤ λ`. Sorting decreasingly, if the `j`-th eigenvalue `μ_j` of
`H_at` satisfies `2 (μ_j + v) ≤ λ`, the `(n - m + j)`-th eigenvalue of `H` (`n`, `m` the
dimensions of the sector and of `K`) is within
`2 v³ / λ² + 5 v² / (2 λ²) (μ_j + v² / λ) + g v² / λ²` of `μ_j`. Source: arXiv:1503.02312,
`eq:HG` (lines 1749–1760), lines 1809–1811 and 1815–1834; Bravyi–DiVincenzo–Loss,
arXiv:1105.0675. -/
theorem abs_eigenvalues_electric_sub_atomicEffective_le (d : V → ℤ) {N N₀ : ℕ} (hN₀ : 0 < N₀)
    {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {κ₀ C : ℝ}
    (hN : (N + 1 : ℝ) ≤ C * N₀) {l v g : ℝ} (hl : 0 < l) (hg : 0 ≤ g)
    (hv : |κ₀| * Fintype.card κ * C / 2 ≤ v) (hv4 : 4 * v ≤ l) {n m : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (sector E N)) = n)
    (hm : Module.finrank ℂ (gaugeInvariant (gaussSector Λ d N)) = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j)
    (hμ : 2 * ((isSymmetric_atomicEffective Λ d N N₀ σ hσ κ₀ l g).eigenvalues hm j + v) ≤ l) :
    |(((isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l).add
          ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g))).add
          (isSymmetric_smul_sum_hopSector N (κ₀ / N₀) σ hσ)).eigenvalues hn i -
        (isSymmetric_atomicEffective Λ d N N₀ σ hσ κ₀ l g).eigenvalues hm j| ≤
      2 * v ^ 3 / l ^ 2 + 5 * v ^ 2 / (2 * l ^ 2) *
          ((isSymmetric_atomicEffective Λ d N N₀ σ hσ κ₀ l g).eigenvalues hm j + v ^ 2 / l) +
        g * v ^ 2 / l ^ 2 := by
  obtain ⟨hK, hgap, hDK, hD0, hv0, hV, hR, hDR⟩ :=
    electric_spec d hN₀ hpq hac hp hq hN hl hg hv
  have h := Feshbach.abs_eigenvalues_sub_eigenvalues_add_le
    (isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l) hK hl hgap
    ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g)) hDK hD0
    (isSymmetric_smul_sum_hopSector N (κ₀ / N₀) σ hσ) hv0 hV hv4 hR (by positivity)
    (by positivity) hDR (isSymmetric_atomicEffective Λ d N N₀ σ hσ κ₀ l g)
    (coe_atomicEffective_apply d N N₀ p q κ₀ l g) hn hm hij hμ
  refine h.trans_eq ?_
  ring

/-- **The eigenvalues above the low block**: under the hypotheses of
`LGT.PenaltyPlaquette.abs_eigenvalues_electric_sub_atomicEffective_le`, the `i`-th eigenvalue of
`H_G + g Σ_e δ_e² + V` (sorted decreasingly) is at least `λ - v` for `i < n - m`. Source:
arXiv:1503.02312, lines 1749–1760. -/
theorem sub_le_eigenvalues_electric (d : V → ℤ) {N N₀ : ℕ} (hN₀ : 0 < N₀) {p q : κ → E}
    {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {κ₀ C : ℝ}
    (hN : (N + 1 : ℝ) ≤ C * N₀) {l v g : ℝ} (hl : 0 < l) (hg : 0 ≤ g)
    (hv : |κ₀| * Fintype.card κ * C / 2 ≤ v) {n m : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (sector E N)) = n)
    (hm : Module.finrank ℂ (gaugeInvariant (gaussSector Λ d N)) = m) {i : Fin n}
    (hi : (i : ℕ) < n - m) :
    l - v ≤ (((isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l).add
          ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g))).add
          (isSymmetric_smul_sum_hopSector N (κ₀ / N₀) σ hσ)).eigenvalues hn i := by
  obtain ⟨-, hgap, -, hD0, -, hV, -, -⟩ := electric_spec d hN₀ hpq hac hp hq hN hl hg hv
  exact Feshbach.sub_le_eigenvalues_add (isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l)
    hgap ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g)) hD0
    (isSymmetric_smul_sum_hopSector N (κ₀ / N₀) σ hσ) hV hn hm hi

/-- **Every low eigenvalue of the atomic Hamiltonian with the electric energy is close to one of
the atomic effective Hamiltonian**: under the hypotheses of
`LGT.PenaltyPlaquette.abs_eigenvalues_electric_sub_atomicEffective_le`, every eigenvalue `e` of
`H_G + g Σ_e δ_e² + V` with `e < λ / 2 - v - v² / λ` lies within
`2 v³ / λ² + 5 v² / (2 λ²) (μ + v² / λ) + g v² / λ²` of an eigenvalue `μ` of `H_at` with
`2 (μ + v) ≤ λ`. Source: arXiv:1503.02312, lines 1749–1760, 1809–1811 and 1815–1834. -/
theorem exists_hasEigenvalue_atomicEffective_of_hasEigenvalue_electric (d : V → ℤ) {N N₀ : ℕ}
    (hN₀ : 0 < N₀) {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k)
    (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {κ₀ C : ℝ}
    (hN : (N + 1 : ℝ) ≤ C * N₀) {l v g : ℝ} (hl : 0 < l) (hg : 0 ≤ g)
    (hv : |κ₀| * Fintype.card κ * C / 2 ≤ v) (hv4 : 4 * v ≤ l) {e : ℝ}
    (he : HasEigenvalue (penalty (gaussSector Λ d N) (l : ℂ) + (g : ℂ) • electricSector E N N₀ +
      ∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopSector N (p k) (q k)) e)
    (hel : e < l / 2 - v - v ^ 2 / l) :
    ∃ μ : ℝ, HasEigenvalue (atomicEffective Λ d N N₀ p q κ₀ l g) μ ∧ 2 * (μ + v) ≤ l ∧
      |e - μ| ≤ 2 * v ^ 3 / l ^ 2 + 5 * v ^ 2 / (2 * l ^ 2) * (μ + v ^ 2 / l) +
        g * v ^ 2 / l ^ 2 := by
  obtain ⟨hK, hgap, hDK, hD0, hv0, hV, hR, hDR⟩ :=
    electric_spec d hN₀ hpq hac hp hq hN hl hg hv
  obtain ⟨μ, hμ, hμl, h⟩ := Feshbach.exists_hasEigenvalue_add_of_hasEigenvalue
    (isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l) hK hl hgap
    ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g)) hDK hD0
    (isSymmetric_smul_sum_hopSector N (κ₀ / N₀) σ hσ) hv0 hV hv4 hR (by positivity)
    (by positivity) hDR (isSymmetric_atomicEffective Λ d N N₀ σ hσ κ₀ l g)
    (coe_atomicEffective_apply d N N₀ p q κ₀ l g) he hel
  exact ⟨μ, hμ, hμl, h.trans_eq (by ring)⟩

/-- **From the atomic Hamiltonian to compact QED**: the chain from
`H = λ Σ_n G_n² + g Σ_e δ_e² + (κ₀ / N₀) Σ_k a†_{p k} a_{q k}` on the sector of `N` atoms to the
compact-QED rotor Hamiltonian `H_rot = -(2λ)⁻¹ P V_rot² P + g Σ_e δ_e²` on the gauge-invariant
subspace (plaquette and electric terms, in the variables of the atoms). Under the hypotheses of
`LGT.PenaltyPlaquette.abs_eigenvalues_electric_sub_atomicEffective_le` with `g > 0`, for every
`δ > 0`, sorting decreasingly, with `μ_j` the `j`-th eigenvalue of
`H_at = -(2λ)⁻¹ P V² P + g Σ_e δ_e²` and `ρ_j` that of `H_rot`, if `2 (μ_j + v) ≤ λ` then
`|λ_{n-m+j}(H) - ρ_j| ≤ 2 v³ / λ² + 5 v² / (2 λ²) (μ_j + v² / λ) + g v² / λ² + η(δ) / (2λ)
+ 4 s √((max (μ_j, ρ_j) + s) / (g δ²))`, with
`η(δ) = κ₀² |κ|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1))`, `ε` the rotor error, and
`s = κ₀² |κ|² (C² + 4) / (8λ)`. The first three terms are the Feshbach–Schur error with the
electric energy, the fourth the rotor approximation on the window `|δ_e| ≤ δ`, the last the
weight that the electric energy leaves outside it. Source: arXiv:1503.02312, `eq:HG`
(lines 1749–1760), lines 1773–1793 (the rotor approximation), 1809–1811 (the electric energy)
and 1815–1834 (the plaquettes); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_eigenvalues_electric_sub_rotorEffective_le (d : V → ℤ) {N N₀ : ℕ} (hN₀ : 0 < N₀)
    {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {κ₀ C : ℝ}
    (hN : (N + 1 : ℝ) ≤ C * N₀) {l v g : ℝ} (hl : 0 < l) (hg : 0 < g)
    (hv : |κ₀| * Fintype.card κ * C / 2 ≤ v) (hv4 : 4 * v ≤ l) {δ : ℝ} (hδ : 0 < δ) {n m : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (sector E N)) = n)
    (hm : Module.finrank ℂ (gaugeInvariant (gaussSector Λ d N)) = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j)
    (hμ : 2 * ((isSymmetric_atomicEffective Λ d N N₀ σ hσ κ₀ l g).eigenvalues hm j + v) ≤ l) :
    |(((isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l).add
          ((isSymmetric_electricSector N N₀).smul (Complex.conj_ofReal g))).add
          (isSymmetric_smul_sum_hopSector N (κ₀ / N₀) σ hσ)).eigenvalues hn i -
        (isSymmetric_rotorEffective Λ d N N₀ hpq σ hσ κ₀ l g).eigenvalues hm j| ≤
      2 * v ^ 3 / l ^ 2 + 5 * v ^ 2 / (2 * l ^ 2) *
          ((isSymmetric_atomicEffective Λ d N N₀ σ hσ κ₀ l g).eigenvalues hm j + v ^ 2 / l) +
        g * v ^ 2 / l ^ 2 +
      (κ₀ ^ 2 * Fintype.card κ ^ 2 *
          (rotorError N₀ δ * (1 + rotorError N₀ (δ + 1)) + rotorError N₀ (δ + 1)) / (2 * l) +
        4 * (κ₀ ^ 2 * Fintype.card κ ^ 2 * (C ^ 2 + 4) / (8 * l)) *
          √((max ((isSymmetric_atomicEffective Λ d N N₀ σ hσ κ₀ l g).eigenvalues hm j)
              ((isSymmetric_rotorEffective Λ d N N₀ hpq σ hσ κ₀ l g).eigenvalues hm j) +
            κ₀ ^ 2 * Fintype.card κ ^ 2 * (C ^ 2 + 4) / (8 * l)) / (g * δ ^ 2))) := by
  have h1 := abs_eigenvalues_electric_sub_atomicEffective_le d hN₀ hpq hac hp hq σ hσ hN hl
    hg.le hv hv4 hn hm hij hμ
  have h2 := abs_eigenvalues_atomicEffective_sub_rotorEffective_le Λ d hN₀ hpq σ hσ
    (κ₀ := κ₀) hN hl hg hδ hm j
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end Electric

end PenaltyPlaquette

end LGT
