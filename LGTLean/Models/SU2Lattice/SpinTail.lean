/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Rotation

/-!
# The representation cutoff of untruncated `SU(2)` lattice gauge theory with fermions

Let `H` be the Hermitian Kogut–Susskind Hamiltonian of `SU(2)` with fermions on an arbitrary finite
lattice with untruncated links (`LGT.SU2Lattice.Untruncated.hermitianHamiltonian`), and `W` a
low-energy window of width `ω ≤ g² Λ₀² / 16` above a lower bound of the energy. If no plaquette
follows a link twice, then for every link `l` and every `ψ ∈ W`

`Σ_{j_l ≥ 2Λ₀} |ψ|² ≤ 96 exp(-4 Λ₀ arsinh(g Λ₀ / (16 √v))) ‖ψ‖²`,

`j_l` the spin of the representation on `l` and `v = 4 (Σ_{p ∋ l} |β_p| + |t_l|)`
(`LGT.SU2Lattice.Untruncated.tsum_spin_tail_le`). The tail bound of
`LGT.SU2Lattice.Untruncated.tsum_flux_tail_le` is a statement about one component of the electric
field in every window. The global gauge transformations rotate the axes and map windows to windows,
so that it holds for the three components, and a long vector has a long component.

The truncated theory keeps the basis states with `j_e < 2Λ₀` on every link, a finite set
(`LGT.SU2Lattice.Untruncated.finite_spinBox`). The evolution of a combination of eigenvectors of the
untruncated Hamiltonian with energies in `[E₀, E₀ + ω]` differs from the evolution under the
truncated Hamiltonian by an amount linear in time and exponentially small in the cutoff
(`LGT.SU2Lattice.Untruncated.norm_evolution_sub_cutoff_le`).

Source of the question: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, outlook. Source of the
model: Zohar and Burrello, arXiv:1409.3085v2, lines 460–573.

## Main definitions

* `LGT.SU2Lattice.Untruncated.interactionTerm` — the magnetic and hopping terms.
* `LGT.SU2Lattice.Untruncated.spinBox` — the basis states with `j_e < 2Λ₀` on every link.
* `LGT.SU2Lattice.Untruncated.cutoffHamiltonian` — the Hamiltonian truncated to the box.

## Main results

* `LGT.SU2Lattice.Untruncated.tsum_spin_tail_le` — **the exponential tail of the spin**.
* `LGT.SU2Lattice.Untruncated.isEnergyBound_neg` — the energy is bounded below.
* `LGT.SU2Lattice.Untruncated.norm_cut_compl_spinBox_le` — the weight beyond the cutoff.
* `LGT.SU2Lattice.Untruncated.finite_spinBox` — the truncated theory is finite-dimensional.
* `LGT.SU2Lattice.Untruncated.norm_evolution_sub_cutoff_le` — **the error of the cutoff in the
  dynamics of low-energy states**.
-/

open scoped lp TensorProduct
open ManyBody Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail

/-- The inclusion of `SU(2)`, the gauge group in its defining representation. -/
abbrev inclusion : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype

theorem det_inclusion (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) : (inclusion g).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.1 g.2).2

theorem conjTranspose_inclusion_mul (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (inclusion g)ᴴ * inclusion g = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} [LinearOrder V] [Fintype V]
  [Fintype E] {P : Type*} [Fintype P]

omit [LinearOrder V] [Fintype V] [Fintype E] in
theorem wilsonLine_eq_inclusion : ∀ {x y : V} (p : Λ.Path x y),
    (RepBasis.system D (normCoupling D hD) Λ).wilsonLine p =
      (RepBasis.system inclusion (normCoupling inclusion det_inclusion) Λ).wilsonLine p
  | _, _, .nil _ => rfl
  | _, _, .forward _ p => congrArg _ (wilsonLine_eq_inclusion p)
  | _, _, .backward _ p => congrArg _ (wilsonLine_eq_inclusion p)

/-- **The Hamiltonian depends on the link variable only**, not on the group that acts by gauge
transformations. -/
theorem hermitianHamiltonian_eq_inclusion (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ)
    (m : V → ℝ) (t : E → ℂ) :
    hermitianHamiltonian D hD Λ plaq β g2 m t =
      hermitianHamiltonian inclusion det_inclusion Λ plaq β g2 m t := by
  refine (orthoBasis V E).ext fun x ↦ ?_
  rw [hermitianHamiltonian_orthoBasis, hermitianHamiltonian_orthoBasis]
  simp only [GaugeSystem.wilsonLoop, GaugeSystem.fermionHopping, wilsonLine_eq_inclusion]
  rfl

/-! ### The tail of the spin -/

/-- **Exponential tails of the spin in untruncated `SU(2)` lattice gauge theory with fermions.**
Let `W` be a low-energy window of width `ω ≤ g² Λ₀² / 16` above a lower bound `E₀` of the energy, on
an arbitrary finite lattice on which no plaquette follows a link twice. For every link `l`, with
`v ≥ 4 (Σ_{p ∋ l} |β_p| + |t_l|)`, and every `ψ ∈ W`,
`Σ_{j_l ≥ 2Λ₀} |ψ|² ≤ 96 exp(-4 Λ₀ arsinh(√(g²/(4v)) Λ₀ / 8)) ‖ψ‖²`; a basis state carries
`(x.2 l).1 = 2 j_l`. -/
theorem tsum_spin_tail_le {plaq : P → Σ x : V, Λ.Path x x}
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
    ∑' x, {x | 4 * Λ₀ ≤ (x.2 l).1}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
      96 * Real.exp (-(4 * Λ₀ * Real.arsinh (√(g2 / 4 / v) * Λ₀ / 8))) * ‖ψ‖ ^ 2 := by
  rw [hermitianHamiltonian_eq_inclusion] at hE hW
  choose M hM hM' using exists_rotation
  -- the global gauge transformations that rotate the axes
  let g : Fin 3 → Matrix.specialUnitaryGroup (Fin 2) ℂ := fun a ↦ ⟨M a, hM a⟩⁻¹
  have hg' : ∀ a, inclusion (g a)⁻¹ * SpinCover.pauli 2 =
      SpinCover.pauli a * inclusion (g a)⁻¹ := fun a ↦ by
    rw [inv_inv]
    exact hM' a
  have hΛr : (0 : ℝ) < Λ₀ := by exact_mod_cast hΛ₀
  have hsets : ({x | 4 * Λ₀ ≤ (x.2 l).1} :
      Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)))) =
        {x | (16 * Λ₀ ^ 2 : ℝ) ≤ casimirNumber (x.2 l)} := by
    ext x
    simp only [Set.mem_ofPred_eq, casimirNumber]
    constructor
    · intro h
      have : (4 * Λ₀ : ℝ) ≤ (x.2 l).1 := by exact_mod_cast h
      nlinarith
    · intro h
      by_contra h'
      have : ((x.2 l).1 : ℝ) + 1 ≤ 4 * Λ₀ := by exact_mod_cast (not_le.1 h')
      nlinarith [(Nat.cast_nonneg (x.2 l).1 : (0 : ℝ) ≤ ((x.2 l).1 : ℝ))]
  rw [hsets, ← norm_cut_sq]
  refine (norm_sq_cut_le_of_symmetry (b := orthoBasis V E)
    (n := fun x ↦ (fluxNumber (x.2 l) : ℝ)) (c := fun x ↦ casimirNumber (x.2 l))
    (Θ := fun a ↦ ((RepBasis.system inclusion (normCoupling inclusion det_inclusion) Λ).gauge
      (fun _ ↦ g a) : Module.End ℂ _))
    (Θ' := fun a ↦ ((RepBasis.system inclusion (normCoupling inclusion det_inclusion) Λ).gauge
      (fun _ ↦ g a)⁻¹ : (Module.End ℂ _)ˣ))
    (fun a ↦ isAdjoint_gauge conjTranspose_inclusion_mul _) (fun a ↦ ?_) (fun a ↦ ?_) ?_
    (fun a ↦ ?_) (fun x ↦ fluxNumber_sq_le (x.2 l)) (by positivity)
    (fun a ↦ commute_gauge_hamiltonian _ _ _ _ _ _ _ _ _ _)
    (τ := 8 * Real.exp (-(4 * Λ₀ * Real.arsinh (√(g2 / 4 / v) * Λ₀ / 8))))
    (fun W' hW' χ hχ ↦ ?_) hW hψ).trans (le_of_eq (by ring))
  · rw [map_inv, Units.inv_mul]
  · rw [map_inv, Units.mul_inv]
  · rw [← linkEmb_fluxOp_eq_diagOp (D := inclusion) (hD := det_inclusion) (Λ := Λ),
      ← linkEmb_electric_eq_diagOp (D := inclusion) (hD := det_inclusion) (Λ := Λ)]
    exact sum_rotated_fluxOp_sq hg' l
  · rw [← linkEmb_electric_eq_diagOp (D := inclusion) (hD := det_inclusion) (Λ := Λ)]
    exact linkEmb_electric_mul_gauge _ _ l
  · have h := tsum_flux_tail_le hp hg hE hW' l hv hlv hΛ₀ hω hχ
    rw [norm_cut_sq]
    refine (le_of_eq ?_).trans h
    congr 1
    funext x
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    have h2 : (2 * (Λ₀ : ℤ) ≤ |fluxNumber (x.2 l)|) ↔
        (2 * Λ₀ : ℝ) ≤ |(fluxNumber (x.2 l) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Iff.rfl
    have h3 : (2 * Λ₀ : ℝ) ≤ |(fluxNumber (x.2 l) : ℝ)| ↔
        (2 * Λ₀ : ℝ) ^ 2 ≤ (fluxNumber (x.2 l) : ℝ) ^ 2 := by
      rw [← sq_abs (fluxNumber (x.2 l) : ℝ), sq_le_sq₀ (by positivity) (abs_nonneg _)]
    rw [h2, h3]
    constructor <;> intro h4 <;> linarith

/-! ### The truncated theory -/

variable (D hD Λ) in
/-- **The magnetic and hopping terms**
`Σ_p (β_p tr W_p + h.c.) + Σ_e (t_e ψ† U_e ψ + h.c.)` of the Hamiltonian. -/
def interactionTerm (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) :
    Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  ∑ p, (β p • (RepBasis.system D (normCoupling D hD) Λ).wilsonLoop (plaq p).2 +
      star (β p) • (RepBasis.system D (normCoupling D hD) Λ).wilsonLoop (plaq p).2.reverse) +
    (∑ e, t e • (RepBasis.system D (normCoupling D hD) Λ).fermionHopping
        (fun _ ↦ SU2Fermion.parity)
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
      ∑ e, star (t e) • (RepBasis.system D (normCoupling D hD) Λ).fermionHopping
        (fun _ ↦ SU2Fermion.parity)
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)))

/-- The bound `4 Σ_p |β_p| + 8 Σ_e |t_e|` of the magnetic and hopping terms. -/
def interactionBound (β : P → ℂ) (t : E → ℂ) : ℝ :=
  4 * ∑ p, ‖β p‖ + 8 * ∑ e, ‖t e‖

omit [DecidableEq E] in
theorem interactionBound_nonneg (β : P → ℂ) (t : E → ℂ) : 0 ≤ interactionBound β t := by
  rw [interactionBound]
  positivity

/-- **The magnetic and hopping terms are symmetric.** -/
theorem isAdjoint_interactionTerm (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) :
    IsAdjoint (orthoBasis V E) (interactionTerm D hD Λ plaq β t)
      (interactionTerm D hD Λ plaq β t) := by
  have hU : ∀ e i j, IsAdjoint (orthoBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).Urev e i j)
      ((RepBasis.system D (normCoupling D hD) Λ).U e j i) := isAdjoint_Urev
  have h1 : ∀ e, IsAdjoint (orthoBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping (fun _ ↦ SU2Fermion.parity)
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)))
      ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping (fun _ ↦ SU2Fermion.parity)
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))) := fun e ↦
    GaugeSystem.isAdjoint_fermionHopping _ (fun v ↦ isAdjoint_matterEmb isAdjoint_parity v)
      (fun v a ↦ isAdjoint_matterEmb (isAdjoint_cdag a) v) hU _
  refine IsAdjoint.add (IsAdjoint.sum _ fun p _ ↦ ?_) ?_
  · have h := GaugeSystem.isAdjoint_wilsonLoop _ hU (plaq p).2
    have h2 := (h.smul (β p)).add (h.symm.smul (star (β p)))
    rw [star_star] at h2
    rwa [add_comm (star (β p) • _)] at h2
  · have h2 := (IsAdjoint.sum Finset.univ fun e _ ↦ (h1 e).smul (t e)).add
      (IsAdjoint.sum Finset.univ fun e _ ↦ (h1 e).symm.smul (star (t e)))
    simp only [star_star] at h2
    rwa [add_comm (∑ e, star (t e) • _)] at h2

/-- **A hopping term is bounded by four**, along any path. -/
theorem isBoundedBy_fermionHopping {x y : V} (p : Λ.Path x y) : IsBoundedBy (orthoBasis V E)
    ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping (fun _ ↦ SU2Fermion.parity) p) 4 := by
  have h := GaugeSystem.isBoundedBy_fermionHopping _
    (τ := fun _ ↦ SU2Fermion.parity) (fun v ↦ isAdjoint_matterEmb isAdjoint_parity v)
    (fun v a ↦ isAdjoint_matterEmb (isAdjoint_cdag a) v)
    (fun _ ↦ SU2Fermion.isJWString_parity D) (fun _ ↦ SU2Fermion.isCAR D)
    (isAdjoint_Urev (hD := hD) (Λ := Λ)) (fun _ ↦ normCoupling_isInvertible hD) p
  rw [Fintype.card_fin] at h
  convert h using 1
  norm_num

/-- **The magnetic and hopping terms are bounded**, by `4 Σ_p |β_p| + 8 Σ_e |t_e|`. -/
theorem isBoundedBy_interactionTerm (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) :
    IsBoundedBy (orthoBasis V E) (interactionTerm D hD Λ plaq β t) (interactionBound β t) := by
  have hU : ∀ e i j, IsAdjoint (orthoBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).Urev e i j)
      ((RepBasis.system D (normCoupling D hD) Λ).U e j i) := isAdjoint_Urev
  have hl : ∀ {x : V} (p : Λ.Path x x), IsBoundedBy (orthoBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).wilsonLoop p) 2 := fun p ↦ by
    simpa using GaugeSystem.isBoundedBy_wilsonLoop _ hU (fun _ ↦ normCoupling_isInvertible hD) p
  have h := ((IsBoundedBy.sum Finset.univ fun p _ ↦ ((hl (plaq p).2).smul (β p)).add
      ((hl (plaq p).2.reverse).smul (star (β p)))).add
    ((IsBoundedBy.sum Finset.univ fun e _ ↦
        (isBoundedBy_fermionHopping (D := D) (hD := hD)
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))).smul (t e)).add
      (IsBoundedBy.sum Finset.univ fun e _ ↦
        (isBoundedBy_fermionHopping (D := D) (hD := hD)
          (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))).smul (star (t e)))))
  have hc : interactionBound β t = ∑ p, (‖β p‖ * 2 + ‖star (β p)‖ * 2) +
      (∑ e, ‖t e‖ * 4 + ∑ e, ‖star (t e)‖ * 4) := by
    simp only [interactionBound, norm_star, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [hc]
  exact h

/-- The Hamiltonian is the diagonal operator of the electric and mass energies plus the magnetic and
hopping terms. -/
theorem hermitianHamiltonian_eq_add {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {g2 : ℝ}
    {m : V → ℝ} {t : E → ℂ} : hermitianHamiltonian D hD Λ plaq β g2 m t =
      diagOp (orthoBasis V E) (diagEnergy g2 m) + interactionTerm D hD Λ plaq β t :=
  (orthoBasis V E).ext fun x ↦ by
    rw [hermitianHamiltonian_orthoBasis, LinearMap.add_apply (diagOp _ _), diagOp_basis]
    rfl

/-- **The energy is bounded below**, by `-(2 Σ_v |m_v| + 4 Σ_p |β_p| + 8 Σ_e |t_e|)`. -/
theorem isEnergyBound_neg {g2 : ℝ} (hg : 0 ≤ g2) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    (m : V → ℝ) (t : E → ℂ) :
    IsEnergyBound (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)
      (-(2 * ∑ v, |m v| + interactionBound β t)) := by
  intro y
  have hd : ∀ x, -(2 * ∑ v, |m v|) ≤ diagEnergy (E := E) g2 m x := fun x ↦ by
    have h1 : -(2 * ∑ v, |m v|) ≤ ∑ v, m v * siteOccupation (x.1 v) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have h : ((siteOccupation (x.1 v) : ℕ) : ℝ) ≤ 2 := by
        rcases x.1 v with _ | _ | _ <;> simp [siteOccupation]
      have h' : (0 : ℝ) ≤ (siteOccupation (x.1 v) : ℕ) := Nat.cast_nonneg _
      nlinarith [neg_abs_le (m v), abs_nonneg (m v)]
    have h2 : 0 ≤ ∑ e, g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)) :=
      Finset.sum_nonneg fun e _ ↦ by positivity
    rw [diagEnergy]
    linarith
  have h1 := weightSum_mono (b := orthoBasis V E) hd y
  have hone : weightSum (orthoBasis V E) (fun _ ↦ -(2 * ∑ v, |m v|)) y =
      -(2 * ∑ v, |m v|) * (basisInner (orthoBasis V E) y y).re := by
    rw [weightSum, re_basisInner_self, ← Finset.mul_sum]
  have h2 : -(interactionBound β t * (basisInner (orthoBasis V E) y y).re) ≤
      (basisInner (orthoBasis V E) y (interactionTerm D hD Λ plaq β t y)).re := by
    rw [← norm_sq_toL2, ← inner_toL2]
    refine (neg_le_neg ?_).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (isBoundedBy_interactionTerm plaq β t y)
      (norm_nonneg _)).trans_eq ?_
    ring
  rw [hermitianHamiltonian_eq_add, LinearMap.add_apply, map_add, Complex.add_re,
    re_basisInner_diagOp]
  linarith

variable (V E) in
/-- **The basis states below the cutoff**: `j_e < 2Λ₀` on every link. -/
def spinBox (Λ₀ : ℕ) :
    Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :=
  {x | ∀ e, (x.2 e).1 < 4 * Λ₀}

omit [DecidableEq V] [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- **The truncated theory is finite-dimensional**: finitely many basis states are below the
cutoff. -/
theorem finite_spinBox [Finite V] [Finite E] (Λ₀ : ℕ) : (spinBox V E Λ₀).Finite := by
  have h1 : {s : Σ K : ℕ, Fin (K + 1) × Fin (K + 1) | s.1 < 4 * Λ₀}.Finite := by
    refine (Set.finite_range fun s : Σ K : Fin (4 * Λ₀), Fin ((K : ℕ) + 1) × Fin ((K : ℕ) + 1) ↦
      (⟨s.1, s.2⟩ : Σ K : ℕ, Fin (K + 1) × Fin (K + 1))).subset ?_
    rintro ⟨K, ij⟩ hK
    exact ⟨⟨⟨K, hK⟩, ij⟩, rfl⟩
  refine ((Set.finite_univ (α := V → Unit ⊕ Fin 2 ⊕ Unit)).prod
    (Set.Finite.pi' fun _ : E ↦ h1)).subset fun x hx ↦ ⟨Set.mem_univ _, hx⟩

/-- The bound `|E| (g²/2) 2Λ₀ (2Λ₀ + 1) + 2 Σ_v |m_v|` of the electric and mass energies below the
cutoff. -/
def boxEnergy (g2 : ℝ) (m : V → ℝ) (Λ₀ : ℕ) : ℝ :=
  Fintype.card E * (|g2| / 2 * (2 * Λ₀ * (2 * Λ₀ + 1))) + 2 * ∑ v, |m v|

omit [DecidableEq V] [DecidableEq E] [LinearOrder V] in
theorem boxEnergy_nonneg (g2 : ℝ) (m : V → ℝ) (Λ₀ : ℕ) : 0 ≤ boxEnergy (E := E) g2 m Λ₀ := by
  rw [boxEnergy]
  positivity

omit [DecidableEq V] [LinearOrder V] in
/-- The mass term is bounded. -/
theorem abs_massTerm_le (m : V → ℝ) (y : V → Unit ⊕ Fin 2 ⊕ Unit) :
    |∑ v, m v * siteOccupation (y v)| ≤ 2 * ∑ v, |m v| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have h : ((siteOccupation (y v) : ℕ) : ℝ) ≤ 2 := by
    rcases y v with _ | _ | _ <;> simp [siteOccupation]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (siteOccupation (y v) : ℝ)),
    mul_comm]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

omit [DecidableEq V] [DecidableEq E] [LinearOrder V] in
theorem abs_diagEnergy_le (g2 : ℝ) (m : V → ℝ) {Λ₀ : ℕ} :
    ∀ x ∈ spinBox V E Λ₀, |diagEnergy g2 m x| ≤ boxEnergy (E := E) g2 m Λ₀ := fun x hx ↦ by
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_massTerm_le m _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ ?_).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul]))
  have h : (((x.2 e).1 : ℕ) : ℝ) ≤ 4 * Λ₀ := by exact_mod_cast (hx e).le
  have h0 : (0 : ℝ) ≤ ((x.2 e).1 : ℕ) := Nat.cast_nonneg _
  rw [abs_mul, abs_div, abs_two, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ ((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by positivity)
    (by positivity)) (by positivity)

/-- **The weight of a low-energy state beyond the cutoff.** In the setting of
`LGT.SU2Lattice.Untruncated.tsum_spin_tail_le`, with `v ≥ 4 (Σ_{p ∋ l} |β_p| + |t_l|)` for every
link `l`, the part of `ψ ∈ W` on the basis states with `j_e ≥ 2Λ₀` for some link has the norm at
most `√(96 |E|) exp(-2Λ₀ arsinh(√(g²/(4v)) Λ₀ / 8)) ‖ψ‖`. -/
theorem norm_cut_compl_spinBox_le {plaq : P → Σ x : V, Λ.Path x x}
    (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) {β : P → ℂ} {g2 : ℝ} (hg : 0 < g2)
    {m : V → ℝ} {t : E → ℂ} {E₀ ω : ℝ}
    (hE : IsEnergyBound (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t) E₀)
    {W : Submodule ℂ ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    (hW : IsWindow (actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)) W E₀ ω)
    {v : ℝ} (hv : 0 < v)
    (hlv : ∀ l, 4 * (∑ p, (if l ∈ (plaq p).2.links then ‖β p‖ else 0) + ‖t l‖) ≤ v) {Λ₀ : ℕ}
    (hΛ₀ : 0 < Λ₀) (hω : ω ≤ g2 * Λ₀ ^ 2 / 16)
    {ψ : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    (hψ : ψ ∈ W) :
    ‖cut (spinBox V E Λ₀)ᶜ ψ‖ ≤ √(96 * Fintype.card E) *
      Real.exp (-(2 * Λ₀ * Real.arsinh (√(g2 / 4 / v) * Λ₀ / 8))) * ‖ψ‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (norm_sq_cut_le_sum (S := fun e ↦ {x | 4 * Λ₀ ≤ (x.2 e).1}) (fun x hx ↦ ?_) ψ).trans ?_
  · simpa [spinBox, not_forall, not_lt] using hx
  · refine (Finset.sum_le_card_nsmul Finset.univ _
      (96 * Real.exp (-(4 * Λ₀ * Real.arsinh (√(g2 / 4 / v) * Λ₀ / 8))) * ‖ψ‖ ^ 2)
      fun e _ ↦ ?_).trans_eq ?_
    · rw [norm_cut_sq]
      exact tsum_spin_tail_le hp hg hE hW e hv (hlv e) hΛ₀ hω hψ
    · rw [Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.exp_nat_mul]
      push_cast
      rw [show (2 : ℝ) * -(2 * Λ₀ * Real.arsinh (√(g2 / 4 / v) * Λ₀ / 8)) =
        -(4 * Λ₀ * Real.arsinh (√(g2 / 4 / v) * Λ₀ / 8)) by ring]
      ring

variable (D hD Λ) in
/-- **The Hamiltonian with cutoff**: the Kogut–Susskind Hamiltonian `1_B H 1_B` of `SU(2)` with
fermions, truncated to the finitely many basis states with `j_e < 2Λ₀` on every link. -/
def cutoffHamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) (m : V → ℝ)
    (t : E → ℂ) (Λ₀ : ℕ) :
    ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ) →L[ℂ]
      ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ) :=
  truncatedOp (diagEnergy g2 m) (extend (orthoBasis V E) (interactionTerm D hD Λ plaq β t))
    (spinBox V E Λ₀) (boxEnergy_nonneg (E := E) g2 m Λ₀) (abs_diagEnergy_le g2 m)

/-- **The error of the representation cutoff in the dynamics.** Let `ψ_j` be orthonormal
eigenvectors in `ℓ²` of the untruncated Hamiltonian of `SU(2)` with fermions, on an arbitrary finite
lattice on which no plaquette follows a link twice, with energies in `[E₀, E₀ + ω]`, `E₀` a lower
bound of the energy and `ω ≤ g² Λ₀² / 16`; let `u(s) = Σ_j c_j e^{-i ε_j s} ψ_j`, and let
`v ≥ 4 (Σ_{p ∋ l} |β_p| + |t_l|)` for every link `l`. With `H_Λ` the Hamiltonian truncated to
`j_e < 2Λ₀` on every link, for all times

`‖u(s) - e^{-i s H_Λ} 1_Λ u(0)‖ ≤ (1 + (4 Σ_p |β_p| + 8 Σ_e |t_e|) |s|) ·
  √(96 |E|) exp(-2Λ₀ arsinh(√(g²/(4v)) Λ₀ / 8)) ‖u(0)‖`. -/
theorem norm_evolution_sub_cutoff_le {plaq : P → Σ x : V, Λ.Path x x}
    (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) {β : P → ℂ} {g2 : ℝ} (hg : 0 < g2)
    {m : V → ℝ} {t : E → ℂ} {E₀ ω : ℝ}
    (hE : IsEnergyBound (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t) E₀)
    {v : ℝ} (hv : 0 < v)
    (hlv : ∀ l, 4 * (∑ p, (if l ∈ (plaq p).2.links then ‖β p‖ else 0) + ‖t l‖) ≤ v) {Λ₀ : ℕ}
    (hΛ₀ : 0 < Λ₀) (hω0 : 0 ≤ ω) (hω : ω ≤ g2 * Λ₀ ^ 2 / 16) {ι : Type*} [Fintype ι]
    {ψ : ι → ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    (ho : Orthonormal ℂ ψ) {ε : ι → ℝ}
    (hε : ∀ i x, actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t) (ψ i) x =
      ε i * ψ i x) (h0 : ∀ i, E₀ ≤ ε i) (h1 : ∀ i, ε i ≤ E₀ + ω) (c : ι → ℂ) (s : ℝ) :
    ‖evolution ψ ε c s -
        NormedSpace.exp ((-s : ℂ) • (Complex.I • cutoffHamiltonian D hD Λ plaq β g2 m t Λ₀))
          (cut (spinBox V E Λ₀) (evolution ψ ε c 0))‖ ≤
      (1 + interactionBound β t * |s|) * (√(96 * Fintype.card E) *
        Real.exp (-(2 * Λ₀ * Real.arsinh (√(g2 / 4 / v) * Λ₀ / 8))) * ‖evolution ψ ε c 0‖) := by
  have hb := isBoundedBy_interactionTerm (D := D) (hD := hD) plaq β t
  have hs := isAdjoint_interactionTerm (D := D) (hD := hD) plaq β t
  have hn := interactionBound_nonneg β t
  have hW := isWindow_span_of_linear (A := actL2 (orthoBasis V E)
    (hermitianHamiltonian D hD Λ plaq β g2 m t)) (fun c x ↦ actL2_sum _ _ c ψ x) ho hε h0 h1 hω0
  refine norm_evolution_sub_truncatedOp_le (isSelfAdjoint_extend hn hb hs) (norm_extend_le hn hb)
    (actL2_eq_of_isAdjoint hn hb hs hermitianHamiltonian_orthoBasis) _ _ ho hε (fun χ hχ ↦ ?_) c s
  exact norm_cut_compl_spinBox_le hp hg hE hW hv hlv hΛ₀ hω hχ

end Untruncated

end SU2Lattice

end LGT
