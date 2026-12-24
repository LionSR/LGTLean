/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.Defs
import LGTLean.Models.SU2Lattice.FluxEnergy
import LGTLean.Reduction.FluxTailGauge

/-!
# Exponential flux tails in untruncated `SU(2)` lattice gauge theory with fermions

Let `H` be the Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on an arbitrary finite
lattice, every link carrying all representations `j ∈ ½ℕ`,

`H = (g²/2) Σ_e j_e(j_e + 1) + Σ_v m_v n_v + Σ_p (β_p tr W_p + h.c.) + Σ_e (t_e ψ† U_e ψ + h.c.)`

(`LGT.SU2Lattice.Untruncated.hermitianHamiltonian`), and let `E₀` be a lower bound of the energy.
Let `W` be a low-energy window: a subspace of the square-summable states on which `H - E₀` acts
with norm at most `ω`, for example the span of eigenvectors of energy in `[E₀, E₀ + ω]`. If no plaquette
follows a link twice and `ω ≤ g² Λ₀² / 16`, then for every link `l` and every `ψ ∈ W`

`Σ_{|2 L_z| ≥ 2Λ₀} |ψ|² ≤ 8 exp(-4 Λ₀ arsinh(g Λ₀ / (16 √v))) ‖ψ‖²`,

`L_z` the third component of the electric field on `l`, and `v = 4 (Σ_{p ∋ l} |β_p| + |t_l|)`
(`LGT.SU2Lattice.Untruncated.tsum_flux_tail_le`). The bound sees the terms at the link only: it does
not depend on the size of the lattice, on the dimension, or on the couplings elsewhere. For
`β_p = -1/(2g²)` the exponent is of order `g² Λ₀²` for `g² Λ₀ ≲ 1` and of order `Λ₀ log Λ₀` beyond,
so that a cutoff `Λ₀ = O(g⁻¹ √log(1/ε) + log(1/ε))` leaves a weight `ε`.

The proof combines two statements about the link variable. The dressing by an auxiliary static
charge gives the energy of a region of large flux
(`LGT.SU2Lattice.Untruncated.add_mul_le_of_flux`); the entries of the link variable shift `2 L_z` by
one, which gives the locality of the magnetic and hopping terms in the flux
(`LGT.GaugeSystem.exists_hasCharge_decomposition`).

Source of the question: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, outlook. Source of the
model: Zohar and Burrello, arXiv:1409.3085v2, lines 460–573.

## Main definitions

* `LGT.SU2Lattice.Untruncated.hermitianHamiltonian` — the Hamiltonian with both orientations of
  every plaquette and every hopping term.

## Main results

* `LGT.SU2Lattice.Untruncated.hasCharge_U` — the link variable shifts `2 L_z` by one.
* `LGT.SU2Lattice.Untruncated.tsum_flux_tail_le` — **the exponential flux tail**.
-/

open scoped lp TensorProduct
open ManyBody Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

open FluxTail

/-! ### The adjoints of the fermion operators -/

/-- **`c†_a` is the adjoint of `c_a`** in the occupation basis. -/
theorem isAdjoint_cdag (a : Fin 2) : IsAdjoint siteBasis (SU2Fermion.cdag a) (SU2Fermion.c a) := by
  rw [isAdjoint_iff_repr]
  rintro (_ | i | _) (_ | j | _) <;> fin_cases a <;> (try fin_cases i) <;> (try fin_cases j) <;>
    simp [siteBasis, SU2Half.ε, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The parity of a site is self-adjoint. -/
theorem isAdjoint_parity : IsAdjoint siteBasis SU2Fermion.parity SU2Fermion.parity := by
  rw [isAdjoint_iff_repr]
  rintro (_ | i | _) (_ | j | _) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    simp [siteBasis]

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

/-! ### The charge of the link variable -/

/-- The operator `n = 2 L_z` of a link. -/
abbrev fluxOp : Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  (2 : ℂ) • leftGen ⊤ 2

/-- The charge of the row `a` of the link variable: `-1` for `a = 0`, `1` for `a = 1`. -/
def rowCharge (a : Fin 2) : ℤ :=
  if a = 0 then -1 else 1

theorem abs_rowCharge (a : Fin 2) : |rowCharge a| ≤ 1 := by
  fin_cases a <;> simp [rowCharge]

/-- **The link variable shifts `2 L_z` by one**: `[2 L_z, U_{ab}] = ∓ U_{ab}`, by the row `a`.
Source: arXiv:1409.3085v2, `generators`, lines 123–129. -/
theorem hasCharge_U (e : E) (a a' : Fin 2) :
    HasCharge ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp) (rowCharge a : ℂ)
      ((RepBasis.system D (normCoupling D hD) Λ).U e a a') := by
  have h : HasCharge fluxOp (rowCharge a : ℂ) ((normCoupling D hD).U a a') := by
    have h1 := leftGen_comm_U hD 2 a a'
    rw [sub_eq_iff_eq_add] at h1
    rw [HasCharge, smul_mul_assoc, h1, mul_smul_comm, smul_add, add_comm]
    congr 1
    simp only [spinGen_one, rowCharge]
    fin_cases a <;> simp [smul_smul]
  exact h.map ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e)

section Basis

variable [Finite V] [Finite E]

/-- `2 L_z` is diagonal in the orthonormal basis, with integer eigenvalues. -/
theorem linkEmb_fluxOp_orthoBasis (e : E)
    (x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    (RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp (orthoBasis V E x) =
      ((fluxNumber (x.2 e) : ℤ) : ℂ) • orthoBasis V E x := by
  rw [fluxOp, map_smul, LinearMap.smul_apply, linkEmb_leftGen_orthoBasis, smul_smul]
  congr 1
  push_cast
  ring

theorem isAdjoint_fluxOp (e : E) :
    IsAdjoint (orthoBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp)
      ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp) := by
  rw [isAdjoint_iff_repr]
  intro i j
  rw [linkEmb_fluxOp_orthoBasis, linkEmb_fluxOp_orthoBasis, map_smul, map_smul,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.smul_apply]
  classical
  rw [Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem hasCharge_Urev (e : E) (a a' : Fin 2) :
    HasCharge ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp) (-rowCharge a' : ℂ)
      ((RepBasis.system D (normCoupling D hD) Λ).Urev e a a') :=
  (hasCharge_U e a' a).adjoint (by simp) (isAdjoint_fluxOp e) (isAdjoint_Urev e a a').symm

end Basis

/-! ### The Hamiltonian -/

variable [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]

variable (D hD Λ) in
/-- **The Hermitian Kogut–Susskind Hamiltonian of `SU(2)` with fermions**: both orientations of
every plaquette and every hopping term, with conjugate amplitudes, and real masses. -/
abbrev hermitianHamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) (m : V → ℝ)
    (t : E → ℂ) : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  hamiltonian D hD Λ (PureFlux.withReverse Λ plaq) (Sum.elim β (star β)) g2 (fun v ↦ (m v : ℂ)) t
    (star t)

/-- The energy of the electric and mass terms of a basis state:
`(g²/2) Σ_e j_e(j_e + 1) + Σ_v m_v n_v`. -/
def diagEnergy (g2 : ℝ) (m : V → ℝ)
    (x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) : ℝ :=
  ∑ e, g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)) +
    ∑ v, m v * siteOccupation (x.1 v)

/-- The Hamiltonian is the diagonal operator of the electric and mass energies plus the magnetic
and hopping terms. -/
theorem hermitianHamiltonian_orthoBasis {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {g2 : ℝ}
    {m : V → ℝ} {t : E → ℂ}
    (x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    hermitianHamiltonian D hD Λ plaq β g2 m t (orthoBasis V E x) =
      (diagEnergy g2 m x : ℂ) • orthoBasis V E x +
        (∑ p, (β p • (RepBasis.system D (normCoupling D hD) Λ).wilsonLoop (plaq p).2 +
            star (β p) • (RepBasis.system D (normCoupling D hD) Λ).wilsonLoop
              (plaq p).2.reverse) +
          (∑ e, t e • (RepBasis.system D (normCoupling D hD) Λ).fermionHopping
              (fun _ ↦ SU2Fermion.parity)
              (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
            ∑ e, star (t e) • (RepBasis.system D (normCoupling D hD) Λ).fermionHopping
              (fun _ ↦ SU2Fermion.parity)
              (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))
          (orthoBasis V E x) := by
  have hel : ∀ e, (RepBasis.system D (normCoupling D hD) Λ).linkEmb e
      (LGT.RepBasis.electric (casimir g2)) (orthoBasis V E x) =
        ((g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)) : ℝ) : ℂ) •
          orthoBasis V E x := fun e ↦ by
    rw [orthoBasis_apply]
    refine GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
      (fun _ ↦ SU2Fermion.matter D) e _ _ _ ?_
    obtain ⟨K, i, j⟩ := x.2 e
    rw [linkBasis_apply, LGT.RepBasis.electric_single, DFinsupp.single_smul, casimir]
    push_cast
    rfl
  have hma : ∀ v, (RepBasis.system D (normCoupling D hD) Λ).matterEmb v
      ((m v : ℂ) • siteNumber) (orthoBasis V E x) =
        ((m v * siteOccupation (x.1 v) : ℝ) : ℂ) • orthoBasis V E x := fun v ↦ by
    rw [orthoBasis_apply]
    refine GaugeSystem.tensor_matterEmb_tprod_of_eq_smul Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
      (fun _ ↦ SU2Fermion.matter D) v _ _ _ ?_
    rw [LinearMap.smul_apply, siteNumber_siteBasis, smul_smul]
    push_cast
    rfl
  rw [hermitianHamiltonian, hamiltonian, RepBasis.hamiltonian_eq, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl fun e _ ↦ hel e, Finset.sum_congr rfl fun v _ ↦ hma v,
    ← Finset.sum_smul, ← Finset.sum_smul, ← add_assoc, ← add_smul, diagEnergy]
  congr 1
  · push_cast
    rfl
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl

/-! ### The tail -/

/-- **Exponential flux tails in untruncated `SU(2)` lattice gauge theory with fermions.** Let `W` be
a low-energy window of width `ω ≤ g² Λ₀² / 16` above a lower bound `E₀` of the energy, on an
arbitrary finite lattice on which no plaquette follows a link twice. For every link `l`, with
`v ≥ 4 (Σ_{p ∋ l} |β_p| + |t_l|)`, and every `ψ ∈ W`,
`Σ_{|2 L_z| ≥ 2Λ₀} |ψ|² ≤ 8 exp(-4 Λ₀ arsinh(√(g²/(4v)) Λ₀ / 8)) ‖ψ‖²`. -/
theorem tsum_flux_tail_le {plaq : P → Σ x : V, Λ.Path x x}
    (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) {β : P → ℂ} {g2 : ℝ} (hg : 0 < g2)
    {m : V → ℝ} {t : E → ℂ} {E₀ ω : ℝ}
    (hE : IsEnergyBound (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t) E₀)
    {W : Submodule ℂ ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    (hW : IsWindow (actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)) W E₀ ω)
    (l : E) {v : ℝ} (hv : 0 < v)
    (hlv : 4 * (∑ p, (if l ∈ (plaq p).2.links then ‖β p‖ else 0) + ‖t l‖) ≤ v) {Λ₀ : ℕ}
    (hΛ₀ : 0 < Λ₀) (hω : ω ≤ g2 * Λ₀ ^ 2 / 16)
    {ψ : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    (hψ : ψ ∈ W) :
    ∑' x, {x | 2 * (Λ₀ : ℤ) ≤ |fluxNumber (x.2 l)|}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
      8 * Real.exp (-(4 * Λ₀ * Real.arsinh (√(g2 / 4 / v) * Λ₀ / 8))) * ‖ψ‖ ^ 2 := by
  obtain ⟨A, A', κ, hsum, hadj, hb, hc, hκ, hκp, hκe⟩ :=
    (RepBasis.system D (normCoupling D hD) Λ).exists_hasCharge_decomposition
      (τ := fun _ ↦ SU2Fermion.parity) (fun e i j ↦ isAdjoint_Urev e i j)
      (fun _ ↦ normCoupling_isInvertible hD) (fun v ↦ isAdjoint_matterEmb isAdjoint_parity v)
      (fun v a ↦ isAdjoint_matterEmb (isAdjoint_cdag a) v)
      (fun _ ↦ SU2Fermion.isJWString_parity D) (fun _ ↦ SU2Fermion.isCAR D) (hasCharge_U l)
      (hasCharge_Urev l) abs_rowCharge plaq hp β t
  refine tsum_abs_tail_le_of_hasCharge (b := orthoBasis V E) (d := diagEnergy g2 m)
    (fun k ↦ by rcases k with k | k <;> simp) hb hadj (fun x ↦ ?_)
    (linkEmb_fluxOp_orthoBasis (D := D) (hD := hD) (Λ := Λ) l) hκ hc
    (by positivity : 0 < g2 / 4) hv ?_ hΛ₀ (fun σ hσ y hy ↦ ?_) hW (by linarith) hψ
  · rw [hermitianHamiltonian_orthoBasis, ← hsum, LinearMap.sum_apply]
    rfl
  · refine le_trans (le_of_eq_of_le (Fintype.sum_sum_type _) ?_) hlv
    rw [mul_add, Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine add_le_add (Finset.sum_le_sum fun p _ ↦ ?_) ?_
    · by_cases hlp : l ∈ (plaq p).2.links
      · refine (Finset.sum_le_sum (g := fun _ ↦ ‖β p‖) fun k _ ↦ ?_).trans ?_
        · split_ifs <;> simp
        · simp [hlp]
      · simp [hlp, hκp p _ hlp]
    · rw [Finset.sum_eq_single l]
      · refine (Finset.sum_le_sum (g := fun _ ↦ ‖t l‖) fun k _ ↦ ?_).trans ?_
        · split_ifs <;> simp
        · simp
      · intro e _ he
        simp [hκe e _ he]
      · simp
  · have h := add_mul_le_of_flux hg.le hE l hσ (Λ₀ := Λ₀ + 1) (by omega) (y := y)
      fun x hx ↦ by
        have := hy x hx
        push_cast
        omega
    push_cast at h
    rw [show E₀ + g2 / 4 * (Λ₀ : ℝ) ^ 2 / 2 = E₀ + g2 / 8 * ((Λ₀ : ℝ) + 1 - 1) ^ 2 by ring]
    exact h

end Untruncated

end SU2Lattice

end LGT
