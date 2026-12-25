/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.SpinTail
import LGTLean.Reduction.EnergyDensityGauge

/-!
# `SU(2)` lattice gauge theory with fermions: the energy density of the truncated theory

For the Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on an arbitrary finite
lattice (`LGT.SU2Lattice.Untruncated.hermitianHamiltonian`),

`H = (g²/2) Σ_e j_e(j_e + 1) + Σ_v m_v n_v + Σ_p (β_p tr W_p + h.c.) + Σ_e (t_e ψ† U_e ψ + h.c.)`,

let no plaquette follow a link twice and let `4 Σ_{p ∋ e} |β_p| + 8 |t_e| ≤ v` for every link `e`.
Let `E₀` be the ground state energy and `E₀(M)` that of the theory with the spins `2 j_e ≤ M` on
every link, which is finite-dimensional. For `32 v ≤ g² (L + 1)(L + 3)`

`E₀ ≤ E₀(L + w) ≤ E₀ + |E| 4 v (32 v / (g² (L + 1)(L + 3)))^w`

(`LGT.SU2Lattice.Untruncated.groundEnergy_sub_le`), so that `E₀(M) ≤ E₀ + |E| ε` as soon as

`M ≥ √(32 e v / g²) + log(1 + 4 v / ε)`

(`LGT.SU2Lattice.Untruncated.groundEnergy_le_of_register`). **The number of representations needed
on a link for a given accuracy of the energy density depends neither on the size of the lattice nor
on the masses.** For `|β_p| = O(1/g²)` and bounded `t_e` the cutoff grows as `1/g²` at weak
coupling.

*The argument* is that of `LGTLean/Reduction/EnergyDensity.lean`: a link of large spin is reset to
the state `j = 0` by the operators `|0⟩⟨j, m, m'|`, which lowers the electric energy by at least
`(g²/2) j(j + 1)`, `2 j = L + 1`, and changes only the terms that contain the link. An entry of the
link variable changes `2 j` by at most one, by the selection rule of the Clebsch–Gordan
coefficients. The fermions are not truncated and their Jordan–Wigner strings play no role.

The energies are the infima of `Re ⟨y, H y⟩` over all normalized states of finite support, with no
Gauss law imposed: the least energies over all static charges, because resetting a link creates
charges at its ends. The theorem does not compare the energies of the gauge-invariant sector.

Source of the model: Zohar and Burrello, arXiv:1409.3085v2, lines 460–573. The bound is the
library's own.

## Main definitions

* `LGT.SU2Lattice.Untruncated.groundEnergy` — the ground state energy with the labels of the links
  in a given set.

## Main results

* `LGT.SU2Lattice.Untruncated.isBanded_U` — the link variable changes `2 j` by at most one.
* `LGT.SU2Lattice.Untruncated.isEnergyBound_groundEnergy` — the ground state energy without
  truncation bounds the energies of all states of finite support.
* `LGT.SU2Lattice.Untruncated.groundEnergy_sub_le`,
  `LGT.SU2Lattice.Untruncated.groundEnergy_le_of_register` — **the number of representations for a
  given energy density does not depend on the volume**.
-/

open scoped lp TensorProduct
open ManyBody Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

/-! ### The operators of one link in the representation basis -/

section Link

variable [Finite V] [Finite E]

/-- **The matrix units** `|j m m'⟩⟨j₁ m₁ m₁'|` of a link are operators of the link. -/
theorem exists_linkEmb_eq_indexUnit (e : E) (z z' : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    ∃ a, (RepBasis.system D (normCoupling D hD) Λ).linkEmb e a =
      indexUnit (orthoBasis V E) e z z' := by
  refine ⟨(linkBasis.coord z').smulRight (linkBasis z), (orthoBasis V E).ext fun x ↦ ?_⟩
  have h := GaugeSystem.tensor_linkEmb_tprod Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun _ ↦ SU2Fermion.matter D) e ((linkBasis.coord z').smulRight (linkBasis z))
    (fun v ↦ siteBasis (x.1 v)) fun e ↦ linkBasis (x.2 e)
  rw [indexUnit_basis, orthoBasis_apply]
  refine h.trans ?_
  rw [LinearMap.smulRight_apply, Module.Basis.coord_apply, linkBasis.repr_self,
    Finsupp.single_apply]
  split_ifs with h1
  · rw [one_smul, orthoBasis_apply]
    congr 2
    exact (Function.comp_update (fun s ↦ linkBasis s) x.2 e z).symm
  · rw [zero_smul, MultilinearMap.map_update_zero, TensorProduct.tmul_zero]

/-- The matrix elements of an operator of a link vanish if those of the operator on the link do. -/
theorem repr_linkEmb_orthoBasis_ne_zero (e : E)
    {A : Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    {x x' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (h : (orthoBasis V E).repr ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e A
      (orthoBasis V E x')) x ≠ 0) :
    linkBasis.repr (A (linkBasis (x'.2 e))) (x.2 e) ≠ 0 := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  have h1 := GaugeSystem.tensor_linkEmb_tprod Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun _ ↦ SU2Fermion.matter D) e A (fun v ↦ siteBasis (x'.1 v)) fun e ↦ linkBasis (x'.2 e)
  rw [orthoBasis_apply] at h
  have h2 := left_ne_zero_of_smul (((congrArg (fun y ↦ (orthoBasis V E).repr y x) h1).trans
    (Module.Basis.tensorProduct_repr_tmul_apply (Basis.piTensorProduct fun _ : V ↦ siteBasis)
      (Basis.piTensorProduct fun _ : E ↦ linkBasis) _ _ _ _)).symm.trans_ne h)
  rw [Basis.piTensorProduct_repr_tprod_apply] at h2
  simpa using Finset.prod_ne_zero_iff.1 h2 e (Finset.mem_univ e)

/-- **The link variable changes `2 j` by at most one**, by the selection rule of the Clebsch–Gordan
coefficients. -/
theorem isBanded_U (e : E) (i j : Fin 2) :
    IsBanded (orthoBasis V E) (fun x ↦ (x.2 e).1) 1
      ((RepBasis.system D (normCoupling D hD) Λ).U e i j) := fun x x' hx ↦ by
  have h : linkBasis.repr ((normCoupling D hD).U i j (linkBasis (x'.2 e))) (x.2 e) ≠ 0 :=
    repr_linkEmb_orthoBasis_ne_zero (D := D) (hD := hD) (Λ := Λ) e hx
  have h1 : (normCoupling D hD).U i j (linkBasis (x'.2 e)) (x.2 e).1 ≠ 0 := fun h1 ↦ h (by
    change (blockBasis (x.2 e).1).repr ((normCoupling D hD).U i j (linkBasis (x'.2 e)) (x.2 e).1)
      (x.2 e).2 = 0
    rw [h1, map_zero, Finsupp.zero_apply])
  rw [linkBasis_apply, RepBasis.Coupling.U, RepBasis.blockOp_single_apply, normCoupling_nbr] at h1
  have h2 : (x.2 e).1 ∈ ({(x'.2 e).1 - 1, (x'.2 e).1 + 1} : Finset ℕ) := by
    by_contra h2
    exact h1 (ite_eq_right h2)
  rw [Finset.mem_insert, Finset.mem_singleton] at h2
  change (x.2 e).1 ≤ (x'.2 e).1 + 1 ∧ (x'.2 e).1 ≤ (x.2 e).1 + 1
  omega

end Link

/-! ### The ground state energy -/

variable [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {g2 : ℝ} {m : V → ℝ} {t : E → ℂ}

variable (D hD Λ plaq β g2 m t) in
/-- **The ground state energy** of the Hermitian Kogut–Susskind Hamiltonian of `SU(2)` with
fermions on the states with the labels `(j, m, m')` of the links and the occupations of the vertices
in a set `T`: the infimum of `Re ⟨y, H y⟩` over the normalized states `y` of finite support in `T`,
over all static charges. -/
def groundEnergy
    (T : Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)))) : ℝ :=
  groundEnergyOn (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t) T

omit [DecidableEq V] [DecidableEq E] [LinearOrder V] in
/-- The electric and mass energies are bounded below. -/
theorem neg_le_diagEnergy (hg : 0 ≤ g2)
    (x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    -(2 * ∑ v, |m v|) ≤ diagEnergy g2 m x := by
  have h1 := (abs_le.1 (abs_massTerm_le m x.1)).1
  have h2 : 0 ≤ ∑ e, g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)) :=
    Finset.sum_nonneg fun e _ ↦ by positivity
  rw [diagEnergy]
  linarith

/-- **The ground state energy without truncation is a lower bound of the energy**, so that the
exponential tail of the spin `LGT.SU2Lattice.Untruncated.tsum_spin_tail_le` holds with it. -/
theorem isEnergyBound_groundEnergy (hg : 0 ≤ g2) :
    IsEnergyBound (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)
      (groundEnergy D hD Λ plaq β g2 m t Set.univ) := fun y ↦ by
  have hb := isBoundedBy_interactionTerm (D := D) (hD := hD) plaq β t
  rw [groundEnergy, hermitianHamiltonian_eq_add, groundEnergyOn_eq hb, ← norm_sq_toL2,
    ← energy_toL2 hb]
  exact groundEnergy_mul_le (neg_le_diagEnergy hg) _
    (mem_trialStates_iff.2 ⟨y, fun x hx ↦ (hx (Set.mem_univ x)).elim, rfl⟩)

omit [DecidableEq V] [LinearOrder V] in
/-- Resetting a link of spin `2 j > L` to `j = 0` lowers the electric energy by at least
`(g²/8) (L + 1)(L + 3)`. -/
theorem diagEnergy_reset_add_le (hg : 0 ≤ g2) {e : E} {L : ℕ}
    {x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (hx : L < (x.2 e).1) :
    diagEnergy g2 m (x.1, Function.update x.2 e ⟨0, 0, 0⟩) + g2 / 8 * ((L + 1) * (L + 3)) ≤
      diagEnergy g2 m x := by
  have hL : (L : ℝ) + 1 ≤ (x.2 e).1 := by exact_mod_cast hx
  rw [diagEnergy, diagEnergy, ← Finset.add_sum_erase _ _ (Finset.mem_univ e),
    ← Finset.add_sum_erase _ (fun e ↦ g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)))
      (Finset.mem_univ e)]
  have h0 : ∑ e' ∈ Finset.univ.erase e, g2 / 2 * (((Function.update x.2 e ⟨0, 0, 0⟩ e').1 : ℝ) / 2 *
      (((Function.update x.2 e ⟨0, 0, 0⟩ e').1 : ℝ) / 2 + 1)) =
        ∑ e' ∈ Finset.univ.erase e, g2 / 2 * (((x.2 e').1 : ℝ) / 2 * (((x.2 e').1 : ℝ) / 2 + 1)) :=
    Finset.sum_congr rfl fun e' he' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  rw [h0]
  simp only [Function.update_self, Nat.cast_zero, zero_div, zero_mul, mul_zero, zero_add]
  have h1 : ((L : ℝ) + 1) * (L + 3) ≤ (x.2 e).1 * ((x.2 e).1 + 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hg]

/-- **The truncation error of the energy density of `SU(2)` lattice gauge theory with fermions does
not depend on the volume.** Let no plaquette follow a link twice, let
`4 Σ_{p ∋ e} |β_p| + 8 |t_e| ≤ v` for every link and `32 v ≤ g² (L + 1)(L + 3)`. The ground state
energy with the spins `2 j_e ≤ L + w` exceeds that without truncation by at most
`|E| 4 v (32 v / (g² (L + 1)(L + 3)))^w`. -/
theorem groundEnergy_sub_le (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hg : 0 < g2)
    {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ e, 4 * ∑ p with e ∈ (plaq p).2.links, ‖β p‖ + 8 * ‖t e‖ ≤ v) {L w : ℕ}
    (hL : 32 * v ≤ g2 * ((L + 1) * (L + 3))) :
    groundEnergy D hD Λ plaq β g2 m t Set.univ ≤
        groundEnergy D hD Λ plaq β g2 m t {x | ∀ e, (x.2 e).1 ≤ L + w} ∧
      groundEnergy D hD Λ plaq β g2 m t {x | ∀ e, (x.2 e).1 ≤ L + w} ≤
        groundEnergy D hD Λ plaq β g2 m t Set.univ +
          Fintype.card E * (4 * v * (32 * v / (g2 * ((L + 1) * (L + 3)))) ^ w) := by
  have h := GaugeSystem.groundEnergy_interactionOp_sub_le (b := orthoBasis V E)
    (S := RepBasis.system D (normCoupling D hD) Λ) (τ := fun _ ↦ SU2Fermion.parity)
    (plaq := plaq) (β := β) (t := t) (isAdjoint_Urev (hD := hD) (Λ := Λ))
    (fun v ↦ isAdjoint_matterEmb isAdjoint_parity v)
    (fun v a ↦ isAdjoint_matterEmb (isAdjoint_cdag a) v)
    (fun _ ↦ normCoupling_isInvertible hD) (fun _ ↦ SU2Fermion.isJWString_parity D)
    (fun _ ↦ SU2Fermion.isCAR D) (lev := fun s ↦ s.1) (z₀ := ⟨0, 0, 0⟩)
    exists_linkEmb_eq_indexUnit isBanded_U rfl hp (d := diagEnergy g2 m)
    (neg_le_diagEnergy hg.le) (L := L) (w := w)
    (γ := g2 / 8 * ((L + 1) * (L + 3))) hv0 (fun e x hx ↦ diagEnergy_reset_add_le hg.le hx)
    (fun e ↦ ?_) (by linarith)
  · rwa [GaugeSystem.sum_interactionOp, show 4 * v / (g2 / 8 * (((L : ℝ) + 1) * (L + 3))) =
      32 * v / (g2 * ((L + 1) * (L + 3))) by field_simp; ring, ← interactionTerm,
      ← hermitianHamiltonian_eq_add] at h
  · refine le_trans (le_of_eq ?_) (hv e)
    rw [Fintype.card_fin]
    norm_num

/-- **The number of representations for a given accuracy of the energy density depends neither on
the volume nor on the masses**: `E₀(M) ≤ E₀ + |E| ε`, `E₀(M)` with the spins `2 j_e ≤ M`, as soon as
`M ≥ √(32 e v / g²) + log(1 + 4 v / ε)`. -/
theorem groundEnergy_le_of_register (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length)
    (hg : 0 < g2) {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ e, 4 * ∑ p with e ∈ (plaq p).2.links, ‖β p‖ + 8 * ‖t e‖ ≤ v) {ε : ℝ} (hε : 0 < ε)
    {M : ℕ} (hM : √(32 * Real.exp 1 * v / g2) + Real.log (1 + 4 * v / ε) ≤ M) :
    groundEnergy D hD Λ plaq β g2 m t {x | ∀ e, (x.2 e).1 ≤ M} ≤
      groundEnergy D hD Λ plaq β g2 m t Set.univ + Fintype.card E * ε := by
  obtain ⟨L, w, rfl, hL, hw⟩ := exists_split (Real.sqrt_nonneg _)
    (by positivity : (0 : ℝ) ≤ 4 * v) hε hM
  have h1 : 32 * Real.exp 1 * v ≤ g2 * ((L + 1) * (L + 3)) := by
    have h2 : 32 * Real.exp 1 * v / g2 ≤ (L + 1) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 32 * Real.exp 1 * v / g2)]
      gcongr
    rw [div_le_iff₀ hg] at h2
    nlinarith
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine (groundEnergy_sub_le hp hg hv0 hv (by nlinarith)).2.trans ?_
  gcongr
  refine hw _ (by positivity) ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith

end Untruncated

end SU2Lattice

end LGT
