/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltySpinAtoms
import LGTLean.Reduction.GaussPenaltyCorners

/-!
# From atoms of spin one to the penalized spin links

Atoms of spin one, one on every link of a square lattice, tunnel between the links that share a
vertex and interact on the links. With the printed rates and energies, the effective Hamiltonian of
second order in the tunneling and of first order in the local energies is computed. On the states
with one atom on every link, identified with the states of spins one, it is

`λ Σ_v G_v² + (μ - Ω²/λ) Σ_e L_z,e² + Ω Σ_diag (L_x L_x' + L_y L_y') + const + O(ε)`,

with the Gauss-law generators `G_v = Σ_{e ∋ v} L_z,e - q_v`, and with an explicit bound on the last
term (`LGT.PenaltySpin.atoms_firstEffective`, `LGT.PenaltySpin.norm_atomError_le`). The first three
terms are the Hamiltonian of `LGT.PenaltySpin.abs_eigenvalues_sub_le`.

**Local fix (the electric energy):** the source has the coefficient `μ` in the place of
`μ - Ω²/λ`, with a remainder `O(ε)`. The rates `t₀` of the component `m = 0` give the additional
term, which has the order of the plaquette term and is not `O(ε)` under the assumptions of the
source (`LGT.PenaltySpin.printed_remainder_unbounded`). See
`docs/paper-gaps/zcr12_atomic_exchange.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1204.6574, lines 121–178.

## Main definitions

* `LGT.PenaltySpin.atomRate`, `LGT.PenaltySpin.atomLocal` — the rates and the local energies.
* `LGT.PenaltySpin.virtualState` — the first order of the states in the tunneling.
* `LGT.PenaltySpin.firstEffective`, `LGT.PenaltySpin.atomError`.

## Main results

* `LGT.PenaltySpin.interaction_virtualState`, `LGT.PenaltySpin.atoms_firstEffective`,
  `LGT.PenaltySpin.norm_atomError_le`.
-/

namespace LGT

namespace PenaltySpin

open Compression SpinOneBoson PenaltyLinks

open scoped Kronecker

open scoped Classical in
/-- **The rates of the tunneling**: `t_±`, `t₀` between the links at a corner of a plaquette and
`t_±`, `0` between the other links that share a vertex. Source: arXiv:1204.6574, lines 128–137 and
157–161. -/
noncomputable def atomRate {V E S : Type*} [DecidableEq V] (Λ : Lattice V E) (link : S → Fin 4 → E)
    (U₀ l ε Ω : ℝ) (e f : E) : Fin 3 → ℝ :=
  if Touch Λ e f then rates U₀ l ε (if Corner link e f then Ω else 0) else 0

/-- **The local energies** `Δ_±= δ/2 + 2λ + μ ∓ 2λ (q_v + q_w)` with `δ = -12λ - ε`, and
`Δ₀ = 0`, in the order `m = -1, 0, 1`. Source: arXiv:1204.6574, line 148. -/
noncomputable def localEnergy {V E : Type*} (Λ : Lattice V E) (q : V → ℤ) (l ε μ : ℝ) (e : E) :
    Fin 3 → ℝ :=
  ![(-12 * l - ε) / 2 + 2 * l + μ + 2 * l * (q (Λ.src e) + q (Λ.dst e)), 0,
    (-12 * l - ε) / 2 + 2 * l + μ - 2 * l * (q (Λ.src e) + q (Λ.dst e))]

variable {V E S : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The local term `Σ_{e,α} Δ_{e,α} N_{e,α}`. -/
noncomputable def atomLocal (Λ : Lattice V E) (q : V → ℤ) (l ε μ : ℝ) :
    Module.End ℂ (Boson.Fock (E × Fin 3)) :=
  ∑ e, ∑ α, (localEnergy Λ q l ε μ e α : ℂ) • (Boson.cr (e, α) * Boson.an (e, α))

/-- The states of first order in the tunneling, on all states. -/
noncomputable def virtualState (t : E → E → Fin 3 → ℝ) (U₀ U₂ : ℂ) :
    SpinOne E →ₗ[ℂ] Boson.Fock (E × Fin 3) :=
  (Finsupp.linearCombination ℂ fun c : (E → ℕ) × Unit ↦ virtual t U₀ U₂ (comp c.1)) ∘ₗ
    embed (configs (fun _ : E ↦ 2) Unit)

theorem virtualState_ket (t : E → E → Fin 3 → ℝ) (U₀ U₂ : ℂ)
    (c : configs (fun _ : E ↦ 2) Unit) :
    virtualState t U₀ U₂ (ket c) = virtual t U₀ U₂ (comp c.val.1) := by
  rw [virtualState, LinearMap.comp_apply, embed_single, Finsupp.linearCombination_single, one_smul]

/-- Linear maps from the states of the spins are equal when they agree on the configurations. -/
theorem ext_ket {M : Type*} [AddCommGroup M] [Module ℂ M] {F G : SpinOne E →ₗ[ℂ] M}
    (h : ∀ c, F (ket c) = G (ket c)) : F = G :=
  (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun c ↦ by simpa using h c

omit [Fintype E] [DecidableEq E] in
theorem atomRate_self (Λ : Lattice V E) (link : S → Fin 4 → E) (U₀ l ε Ω : ℝ) (e : E)
    (α : Fin 3) : atomRate Λ link U₀ l ε Ω e e α = 0 := by
  rw [atomRate, ite_eq_right fun h ↦ h.1 rfl, Pi.zero_apply]

omit [Fintype E] [DecidableEq E] in
theorem atomRate_symm (Λ : Lattice V E) (link : S → Fin 4 → E) (U₀ l ε Ω : ℝ) (e f : E)
    (α : Fin 3) : atomRate Λ link U₀ l ε Ω e f α = atomRate Λ link U₀ l ε Ω f e α := by
  have h1 : Touch Λ e f = Touch Λ f e := propext touch_comm
  have h2 : Corner link e f = Corner link f e := propext corner_comm
  unfold atomRate
  by_cases ht : Touch Λ e f <;> by_cases hc : Corner link e f <;>
    simp only [ht, hc, ← h1, ← h2, ite_true, ite_false]

/-- **The states of first order solve the equation of perturbation theory.** -/
theorem interaction_virtualState (Λ : Lattice V E) (link : S → Fin 4 → E) {U₀ l ε : ℝ} (Ω : ℝ)
    (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) (x : SpinOne E) :
    interaction U₀ (spinEnergy U₀ l ε)
        (virtualState (atomRate Λ link U₀ l ε Ω) U₀ (spinEnergy U₀ l ε) x) =
      tunneling (atomRate Λ link U₀ l ε Ω) (atoms x) := by
  have h : interaction U₀ (spinEnergy U₀ l ε) ∘ₗ
      virtualState (atomRate Λ link U₀ l ε Ω) U₀ (spinEnergy U₀ l ε) =
        tunneling (atomRate Λ link U₀ l ε Ω) ∘ₗ atoms := ext_ket fun c ↦ ?_
  · exact LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, virtualState_ket, atoms_ket]
  refine interaction_virtual (atomRate_self Λ link U₀ l ε Ω) ?_ ?_ _
  · exact_mod_cast (quintetEnergy_neg hU hε hl).ne
  · exact_mod_cast (singletEnergy_pos hU hε hl).ne'

/-- The states of first order have no component with one atom on every link. -/
theorem oneAtomProj_virtualState (Λ : Lattice V E) (link : S → Fin 4 → E) (U₀ l ε Ω : ℝ)
    (x : SpinOne E) :
    oneAtomProj (virtualState (atomRate Λ link U₀ l ε Ω) U₀ (spinEnergy U₀ l ε) x) = 0 := by
  have h : oneAtomProj ∘ₗ
      virtualState (atomRate Λ link U₀ l ε Ω) U₀ (spinEnergy U₀ l ε) = 0 := ext_ket fun c ↦ by
    rw [LinearMap.comp_apply, virtualState_ket,
      oneAtomProj_virtual (atomRate_self Λ link U₀ l ε Ω), LinearMap.zero_apply]
  exact LinearMap.congr_fun h x

omit [DecidableEq V] in
theorem atomLocal_oneAtom (Λ : Lattice V E) (q : V → ℤ) (l ε μ : ℝ) (σ : E → Fin 3) :
    atomLocal Λ q l ε μ (oneAtom σ) =
      (∑ e, (localEnergy Λ q l ε μ e (σ e) : ℂ)) • oneAtom σ := by
  simp only [atomLocal, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, an_oneAtom,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single (σ e) (fun α _ h ↦ by rw [ite_eq_right h, map_zero, smul_zero])
    fun h ↦ absurd (Finset.mem_univ _) h, ite_eq_left rfl, cr_filled (by simp), oneAtom]
  congr 2
  ext f
  by_cases hf : f = e <;> simp [hf]

omit [DecidableEq V] in
theorem atomLocal_atoms (Λ : Lattice V E) (q : V → ℤ) (l ε μ : ℝ)
    (c : configs (fun _ : E ↦ 2) Unit) :
    atomLocal Λ q l ε μ (atoms (ket c)) =
      atoms ((∑ e, (((-12 * l - ε) / 2 + 2 * l + μ : ℂ) • Lz _ e ^ 2 -
        (2 * l * (q (Λ.src e) + q (Λ.dst e)) : ℂ) • Lz _ e) : Module.End ℂ (SpinOne E))
          (ket c)) := by
  rw [atoms_ket, atomLocal_oneAtom, LinearMap.sum_apply, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, pow_two, mul_apply_eq_comp, Lz_ket,
    map_smul, atoms_ket, smul_smul, ← sub_smul]
  congr 1
  generalize comp c.val.1 e = α
  fin_cases α <;> simp [localEnergy, spinZ]

/-- The part of the order `ε` of the remainder of a pair of links. -/
noncomputable def errorMatrix (l ε Ω : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  remainder l ε Ω - (Ω ^ 2 / (8 * l) : ℂ) • ((2 : ℂ) • 1 - squares)

/-- One half of the effective interaction of a pair of links. -/
noncomputable def halfPair (l ε Ω : ℝ) (e f : E) : Module.End ℂ (SpinOne E) :=
  (l : ℂ) • (Lz _ e * Lz _ f) + (Ω / 2 : ℂ) • (Lx _ e * Lx _ f + Ly _ e * Ly _ f) +
    (Ω ^ 2 / (8 * l) : ℂ) • ((2 : ℂ) • 1 - (Lz _ e ^ 2 + Lz _ f ^ 2)) +
    ((12 * l + ε) / 24 : ℂ) • (Lz _ e ^ 2 + Lz _ f ^ 2) + pairOp e f (errorMatrix l ε Ω)

theorem atoms_halfPair {U₀ l ε : ℝ} (Ω : ℝ) (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l)
    {e f : E} (h : e ≠ f) (c : configs (fun _ : E ↦ 2) Unit) :
    pairAct e f (symmetrized (exchangeMatrix (rates U₀ l ε Ω)
        ((U₀ : ℂ) + (spinEnergy U₀ l ε : ℂ))⁻¹ ((U₀ : ℂ) - 2 * (spinEnergy U₀ l ε : ℂ))⁻¹))
        (comp c.val.1) = atoms (halfPair l ε Ω e f (ket c)) := by
  have h1 := halfPair_eq Ω hU hε hl
  have h2 : symmetrized (exchangeMatrix (rates U₀ l ε Ω)
        ((U₀ : ℂ) + (spinEnergy U₀ l ε : ℂ))⁻¹ ((U₀ : ℂ) - 2 * (spinEnergy U₀ l ε : ℂ))⁻¹) =
      (l : ℂ) • (spinZ ⊗ₖ spinZ) + (Ω / 2 : ℂ) • planar +
        (Ω ^ 2 / (8 * l) : ℂ) • ((2 : ℂ) • 1 + (-1 : ℂ) • squares) +
        ((12 * l + ε) / 24 : ℂ) • squares + errorMatrix l ε Ω := by
    rw [eq_sub_of_add_eq h1, errorMatrix]
    module
  rw [h2]
  simp only [halfPair, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_add,
    map_smul, map_sub, pairAct_add, pairAct_smul]
  rw [atoms_pairOp, ← atoms_Lz_mul_Lz, ← atoms_planar h, ← atoms_squares, pairAct_one, ← atoms_ket]
  simp only [LinearMap.add_apply, map_add, one_apply_eq_self]
  module

open scoped Classical in
/-- The second order in the tunneling, as a sum over the ordered pairs of links. -/
theorem secondOrder_atoms (Λ : Lattice V E) (link : S → Fin 4 → E) {U₀ l ε : ℝ} (Ω : ℝ)
    (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) (c : configs (fun _ : E ↦ 2) Unit) :
    -oneAtomProj (tunneling (atomRate Λ link U₀ l ε Ω)
        (virtualState (atomRate Λ link U₀ l ε Ω) U₀ (spinEnergy U₀ l ε) (ket c))) =
      atoms ((∑ e, ∑ f, if Touch Λ e f then
        halfPair l ε (if Corner link e f then Ω else 0) e f else 0 :
          Module.End ℂ (SpinOne E)) (ket c)) := by
  rw [virtualState_ket, secondOrder_eq (atomRate_self Λ link U₀ l ε Ω)
    (atomRate_symm Λ link U₀ l ε Ω)]
  set r₂ := ((U₀ : ℂ) + (spinEnergy U₀ l ε : ℂ))⁻¹
  set r₀ := ((U₀ : ℂ) - 2 * (spinEnergy U₀ l ε : ℂ))⁻¹
  set F : E → E → Boson.Fock (E × Fin 3) := fun e f ↦ if e = f then 0 else
    pairAct e f (exchangeMatrix (atomRate Λ link U₀ l ε Ω e f) r₂ r₀) (comp c.val.1) with hF
  have h1 : ∑ e, ∑ f, F e f = ∑ e, ∑ f, (1 / 2 : ℂ) • (F e f + F f e) := by
    simp only [smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun e f ↦ (1 / 2 : ℂ) • F f e)]
    simp only [← Finset.smul_sum]
    module
  refine h1.trans ?_
  simp only [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h : e = f
  · subst h
    simp [hF, show ¬Touch Λ e e from fun h ↦ h.1 rfl]
  · have h2 : atomRate Λ link U₀ l ε Ω f e = atomRate Λ link U₀ l ε Ω e f :=
      funext fun α ↦ atomRate_symm Λ link U₀ l ε Ω f e α
    simp only [hF, h, Ne.symm h, ite_false]
    rw [h2, pairAct_swap h, ← pairAct_add, ← pairAct_smul]
    change pairAct e f (symmetrized _) _ = _
    by_cases ht : Touch Λ e f
    · rw [ite_eq_left ht, ← atoms_halfPair _ hU hε hl h, atomRate, ite_eq_left ht]
    · rw [ite_eq_right ht, LinearMap.zero_apply, map_zero, atomRate, ite_eq_right ht]
      simp [pairAct, symmetrized, exchangeMatrix]

/-! ### The sum over the pairs of links -/

open scoped Classical in
/-- **The part of the order `ε`** of the effective Hamiltonian. -/
noncomputable def atomError (Λ : Lattice V E) (link : S → Fin 4 → E) (l ε Ω : ℝ) :
    Module.End ℂ (SpinOne E) :=
  ∑ e, ∑ f, if Touch Λ e f then
    pairOp e f (errorMatrix l ε (if Corner link e f then Ω else 0)) else 0

/-- **The remainder is of the order `ε`**, with a bound proportional to the number of links. -/
theorem norm_atomError_le [Finite V] [Fintype S] {Λ : Lattice V E} {link : S → Fin 4 → E}
    (hs : IsSquareLattice Λ link) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hinj : Function.Injective (ends Λ)) {l ε Ω : ℝ} (hε : 0 < ε) (hl : ε ≤ l) (hΩ : |Ω| ≤ l)
    (x : SpinOne E) : ‖atomError Λ link l ε Ω x‖ ≤ 486 * Fintype.card E * ε * ‖x‖ := by
  classical
  have h1 : ∀ e f, ‖(if Touch Λ e f then
      pairOp e f (errorMatrix l ε (if Corner link e f then Ω else 0)) else 0 :
        Module.End ℂ (SpinOne E)) x‖ ≤ (if Touch Λ e f then 1 else 0) * (81 * ε * ‖x‖) := by
    intro e f
    by_cases h : Touch Λ e f
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
      refine norm_pairOp_le e f (fun i j ↦ norm_remainder_sub_le _ hε hl ?_ i j) x
      split_ifs
      · exact hΩ
      · rw [abs_zero]
        exact hε.le.trans hl
    · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_apply, norm_zero, zero_mul]
  have h2 : ∀ e, ∑ f, (if Touch Λ e f then 1 else 0 : ℝ) = 6 := fun e ↦ by
    have := sum_touch hs hΛ hinj e
    exact_mod_cast this
  rw [atomError]
  simp only [LinearMap.sum_apply]
  refine (norm_sum_le_of_le _ fun e _ ↦ norm_sum_le_of_le _ fun f _ ↦ h1 e f).trans_eq ?_
  simp only [← Finset.sum_mul, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The generators of the Gauss law for static charges `q`. The numbers `n_e = L_z,e + 1` of the
four links of a vertex add up to `G_v + q_v + 4`. -/
noncomputable def atomGauss (Λ : Lattice V E) (q : V → ℤ) (v : V) : Module.End ℂ (SpinOne E) :=
  gaussSpin (fun _ ↦ 2) Λ (fun _ v ↦ q v + 4) v

/-- `G_v = Σ_{e ∋ v} L_z,e - q_v`. Source: arXiv:1204.6574, line 175. -/
theorem atomGauss_eq [Fintype S] {Λ : Lattice V E} {link : S → Fin 4 → E}
    (hs : IsSquareLattice Λ link) (q : V → ℤ) (v : V) :
    atomGauss Λ q v = ∑ e, ends Λ e v • Lz _ e - (q v : ℂ) • 1 := by
  rw [atomGauss, gaussSpin_eq]
  congr 1
  ext x c
  rw [compress_diagEnd_apply, LinearMap.smul_apply, one_apply_eq_self, PiLp.smul_apply,
    smul_eq_mul]
  congr 1
  have h := hs.sum_ends v
  push_cast
  norm_num
  rw [h, add_sub_cancel_right]

open scoped Classical in
theorem sum_halfPair [Fintype V] [Fintype S] {Λ : Lattice V E} {link : S → Fin 4 → E}
    {vert : S → Fin 4 → V} (h : IsPlaquettes Λ link vert) (hs : IsSquareLattice Λ link)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (hinj : Function.Injective (ends Λ)) (l ε Ω : ℝ) :
    (∑ e, ∑ f, if Touch Λ e f then halfPair l ε (if Corner link e f then Ω else 0) e f else 0 :
        Module.End ℂ (SpinOne E)) =
      (l : ℂ) • ∑ v, (∑ e, ends Λ e v • Lz _ e) * (∑ e, ends Λ e v • Lz _ e) +
        (Ω : ℂ) • ∑ p, ∑ i, (Lx _ (link p i) * Lx _ (link p (i + 1)) +
          Ly _ (link p i) * Ly _ (link p (i + 1))) +
        (4 * l + ε / 2 - Ω ^ 2 / l : ℂ) • ∑ e, Lz _ e ^ 2 +
        (2 * Fintype.card S * Ω ^ 2 / l : ℂ) • 1 + atomError Λ link l ε Ω := by
  set Z : E → Module.End ℂ (SpinOne E) := fun e ↦ Lz _ e with hZ
  set XY : E → E → Module.End ℂ (SpinOne E) := fun e f ↦ Lx _ e * Lx _ f + Ly _ e * Ly _ f with hXY
  have h1 : ∀ e f, (if Touch Λ e f then halfPair l ε (if Corner link e f then Ω else 0) e f
      else 0 : Module.End ℂ (SpinOne E)) =
      (l : ℂ) • (if Touch Λ e f then Z e * Z f else 0) +
      (if Corner link e f then (Ω / 2 : ℂ) • XY e f +
        (Ω ^ 2 / (8 * l) : ℂ) • ((2 : ℂ) • 1 - (Z e ^ 2 + Z f ^ 2)) else 0) +
      ((12 * l + ε) / 24 : ℂ) • ((if Touch Λ e f then 1 else 0 : ℂ) • Z e ^ 2 +
        (if Touch Λ f e then 1 else 0 : ℂ) • Z f ^ 2) +
      (if Touch Λ e f then
        pairOp e f (errorMatrix l ε (if Corner link e f then Ω else 0)) else 0) := by
    intro e f
    have hT : Touch Λ f e = Touch Λ e f := propext touch_comm
    rw [hT]
    by_cases ht : Touch Λ e f
    · by_cases hc : Corner link e f
      · simp only [ht, hc, ite_true, halfPair, hZ, hXY]
        module
      · simp only [ht, hc, ite_true, ite_false, halfPair, hZ, Complex.ofReal_zero]
        module
    · have hc : ¬Corner link e f := fun hc ↦ ht (hc.touch h)
      simp only [ht, hc, ite_false]
      module
  have hsq : ∑ p, ∑ i, Z (link p i) ^ 2 = (2 : ℂ) • ∑ e, Z e ^ 2 := by
    rw [hs.sum_link_eq fun e ↦ Z e ^ 2, two_nsmul, two_smul]
  have hsq' : ∑ p, ∑ i, Z (link p (i + 1)) ^ 2 = (2 : ℂ) • ∑ e, Z e ^ 2 := by
    rw [← hsq]
    exact Finset.sum_congr rfl fun p _ ↦
      Fintype.sum_equiv (Equiv.addRight 1) _ (fun i ↦ Z (link p i) ^ 2) fun _ ↦ rfl
  have h2 : ∑ e, ∑ f, (if Touch Λ e f then Z e * Z f else 0) =
      ∑ v, (∑ e, ends Λ e v • Z e) * (∑ e, ends Λ e v • Z e) - (2 : ℂ) • ∑ e, Z e ^ 2 := by
    have h3 : ∑ v, (∑ e, ends Λ e v • Z e) * (∑ e, ends Λ e v • Z e) =
        ∑ e, ∑ f, (∑ v, ends Λ e v * ends Λ f v) • (Z e * Z f) := by
      simp only [Finset.sum_mul_sum, smul_mul_smul_comm, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm
    rw [h3]
    simp only [sum_ends_mul_ends hΛ hinj, add_smul, ite_smul, zero_smul, one_smul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.smul_sum,
      pow_two]
    abel
  have h4 : ∀ e f, e ≠ f → XY f e = XY e f := by
    intro e f hef
    have h5 : (Lm _ e * Lp _ f : Module.End ℂ (SpinOne E)) = Lp _ f * Lm _ e :=
      ((isLadder _).up_down hef.symm).eq.symm
    have h6 : (Lm _ f * Lp _ e : Module.End ℂ (SpinOne E)) = Lp _ e * Lm _ f :=
      ((isLadder _).up_down hef).eq.symm
    simp only [hXY, Lx_mul_Lx_add_Ly_mul_Ly, h5, h6]
    rw [add_comm]
  have h5 : ∑ e, ∑ f, (if Corner link e f then (Ω / 2 : ℂ) • XY e f +
        (Ω ^ 2 / (8 * l) : ℂ) • ((2 : ℂ) • 1 - (Z e ^ 2 + Z f ^ 2)) else 0) =
      (Ω : ℂ) • ∑ p, ∑ i, XY (link p i) (link p (i + 1)) - (Ω ^ 2 / l : ℂ) • ∑ e, Z e ^ 2 +
        (2 * Fintype.card S * Ω ^ 2 / l : ℂ) • 1 := by
    rw [sum_corner h hΛ hinj]
    have h6 : ∀ p i, (Ω / 2 : ℂ) • XY (link p i) (link p (i + 1)) +
        (Ω ^ 2 / (8 * l) : ℂ) • ((2 : ℂ) • 1 -
          (Z (link p i) ^ 2 + Z (link p (i + 1)) ^ 2)) +
        ((Ω / 2 : ℂ) • XY (link p (i + 1)) (link p i) +
        (Ω ^ 2 / (8 * l) : ℂ) • ((2 : ℂ) • 1 -
          (Z (link p (i + 1)) ^ 2 + Z (link p i) ^ 2))) =
        (Ω : ℂ) • XY (link p i) (link p (i + 1)) + (Ω ^ 2 / (2 * l) : ℂ) • 1 -
          (Ω ^ 2 / (4 * l) : ℂ) • Z (link p i) ^ 2 -
          (Ω ^ 2 / (4 * l) : ℂ) • Z (link p (i + 1)) ^ 2 := fun p i ↦ by
      rw [h4 (link p i) (link p (i + 1)) (corner_ne h ⟨p, i, Or.inl ⟨rfl, rfl⟩⟩)]
      module
    simp only [h6, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hsq, hsq']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have h7 : ∑ e, ∑ f, ((if Touch Λ e f then 1 else 0 : ℂ) • Z e ^ 2 +
      (if Touch Λ f e then 1 else 0 : ℂ) • Z f ^ 2) = (12 : ℂ) • ∑ e, Z e ^ 2 := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun e f ↦ (if Touch Λ f e then 1 else 0 : ℂ) • Z f ^ 2)]
    simp only [← Finset.sum_smul, sum_touch hs hΛ hinj, ← Finset.smul_sum]
    module
  change _ = _ + (Ω : ℂ) • ∑ p, ∑ i, XY (link p i) (link p (i + 1)) + _ + _ + ∑ e, ∑ f, _
  have h8 : ∀ F₁ F₂ F₃ F₄ : E → E → Module.End ℂ (SpinOne E),
      ∑ e, ∑ f, (F₁ e f + F₂ e f + F₃ e f + F₄ e f) =
        ∑ e, ∑ f, F₁ e f + ∑ e, ∑ f, F₂ e f + ∑ e, ∑ f, F₃ e f + ∑ e, ∑ f, F₄ e f := by
    intros
    simp only [Finset.sum_add_distrib]
  simp only [h1, h8, ← Finset.smul_sum]
  rw [h2, h5, h7]
  module

/-! ### The effective Hamiltonian -/

/-- **The first effective Hamiltonian**, without the part of the order `ε`: the penalty for the
Gauss law, the electric energy and the exchange at the corners, and a constant. -/
noncomputable def firstEffective [Fintype V] [Fintype S] (Λ : Lattice V E) (link : S → Fin 4 → E)
    (q : V → ℤ) (l Ω μ : ℝ) : Module.End ℂ (SpinOne E) :=
  GaussPenalty.penalty (atomGauss Λ q) (l : ℂ) +
    energy (fun _ ↦ 2) (fun c ↦ ∑ e, (μ - Ω ^ 2 / l) * ((c.1 e : ℝ) - (2 : ℕ) / 2) ^ 2) +
    perturbation (fun _ ↦ 2) link Ω 0 0 +
    (2 * Fintype.card S * Ω ^ 2 / l - l * ∑ v, (q v : ℂ) ^ 2 : ℂ) • 1

/-- **From the atoms to the penalized spin links.** On a square lattice without loops and
parallel links, let `0 < U₀`, `0 < ε`, `5ε < 24λ` and let the rates and the energies of the atoms
be the printed ones. The effective Hamiltonian of second order in the tunneling and of first order
in the local energies, on the states with one atom on every link, is
`λ Σ_v (G_v² - q_v²) + (μ - Ω²/λ) Σ_e L_z,e² + Ω Σ_diag (L_x L_x' + L_y L_y') + 2 |P| Ω²/λ` with
`|P|` the number of plaquettes, and the part `LGT.PenaltySpin.atomError` of the order `ε`.
Source: arXiv:1204.6574, lines 148–178, where the coefficient `μ - Ω²/λ` is printed as `μ`. -/
theorem atoms_firstEffective [Fintype V] [Fintype S] {Λ : Lattice V E} {link : S → Fin 4 → E}
    {vert : S → Fin 4 → V} (h : IsPlaquettes Λ link vert) (hs : IsSquareLattice Λ link)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (hinj : Function.Injective (ends Λ)) (q : V → ℤ)
    {U₀ l ε : ℝ} (Ω μ : ℝ) (hU : 0 < U₀) (hε : 0 < ε) (hl : 5 * ε < 24 * l) (x : SpinOne E) :
    atomLocal Λ q l ε μ (atoms x) -
        oneAtomProj (tunneling (atomRate Λ link U₀ l ε Ω)
          (virtualState (atomRate Λ link U₀ l ε Ω) U₀ (spinEnergy U₀ l ε) x)) =
      atoms (firstEffective Λ link q l Ω μ x + atomError Λ link l ε Ω x) := by
  classical
  have hq : ∑ e, (q (Λ.src e) + q (Λ.dst e) : ℂ) • (Lz _ e : Module.End ℂ (SpinOne E)) =
      ∑ v, (q v : ℂ) • ∑ e, ends Λ e v • Lz _ e := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_smul, ← sum_ends_mul e fun v ↦ (q v : ℂ)]
    simp only [mul_comm]
  have hG : GaussPenalty.penalty (atomGauss Λ q) (l : ℂ) =
      (l : ℂ) • ∑ v, (∑ e, ends Λ e v • Lz _ e) * (∑ e, ends Λ e v • Lz _ e) -
        (2 * l : ℂ) • ∑ e, (q (Λ.src e) + q (Λ.dst e) : ℂ) • Lz _ e +
        (l * ∑ v, (q v : ℂ) ^ 2 : ℂ) • 1 := by
    have h1 : ∀ v, atomGauss Λ q v * atomGauss Λ q v =
        (∑ e, ends Λ e v • Lz _ e) * (∑ e, ends Λ e v • Lz _ e) -
          (2 : ℂ) • (q v : ℂ) • ∑ e, ends Λ e v • Lz _ e + (q v : ℂ) ^ 2 • 1 := fun v ↦ by
      rw [atomGauss_eq hs]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [GaussPenalty.penalty, hq]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ← Finset.sum_smul]
    module
  have hp : perturbation (K := Unit) (fun _ : E ↦ 2) link Ω 0 0 =
      (Ω : ℂ) • ∑ p, ∑ i, (Lx _ (link p i) * Lx _ (link p (i + 1)) +
        Ly _ (link p i) * Ly _ (link p (i + 1))) := by
    have h0 : matter (K := Unit) (fun _ : E ↦ 2) 0 = 0 := by
      ext x c
      rw [matter, compress_apply]
      simp [onMatter]
    rw [perturbation]
    simp only [Pi.zero_apply, Matrix.conjTranspose_zero, h0, Complex.ofReal_zero, mul_zero,
      zero_smul, add_zero, Finset.sum_const_zero]
  have key : atomLocal Λ q l ε μ ∘ₗ atoms -
      oneAtomProj ∘ₗ tunneling (atomRate Λ link U₀ l ε Ω) ∘ₗ
        virtualState (atomRate Λ link U₀ l ε Ω) U₀ (spinEnergy U₀ l ε) =
      atoms ∘ₗ (firstEffective Λ link q l Ω μ + atomError Λ link l ε Ω) := ext_ket fun c ↦ by
    have h2 := secondOrder_atoms Λ link Ω hU hε hl c
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, sub_eq_add_neg, h2, atomLocal_atoms, ← map_add, ← LinearMap.add_apply,
      sum_halfPair h hs hΛ hinj]
    congr 2
    rw [firstEffective, hG, hp, energy_electric]
    simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, mul_smul]
    push_cast
    module
  exact LinearMap.congr_fun key x

/-! ### The printed coefficient of the electric energy -/

/-- The printed effective Hamiltonian, up to a constant: the electric energy has the coefficient
`μ`. Source: arXiv:1204.6574, lines 166–178. -/
noncomputable def printedEffective [Fintype V] (Λ : Lattice V E) {S : Type*} [Fintype S]
    (link : S → Fin 4 → E) (q : V → ℤ) (l Ω μ : ℝ) : Module.End ℂ (SpinOne E) :=
  GaussPenalty.penalty (atomGauss Λ q) (l : ℂ) +
    energy (fun _ ↦ 2) (fun c ↦ ∑ e, μ * ((c.1 e : ℝ) - (2 : ℕ) / 2) ^ 2) +
    perturbation (fun _ ↦ 2) link Ω 0 0

/-- The hierarchy of the source for `λ = 1`, `Ω = s`, `ε = s³` and `U₀ = s⁻⁴`: each of the ratios
`(λ²/U₀)/ε`, `(Ω²/U₀)/ε`, `ε/Ω`, `Ω/λ` and `t₀/t_±` is at most `s`. Source: arXiv:1204.6574,
lines 160–162. -/
theorem scaling_hierarchy {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    1 ^ 2 / (s ^ 4)⁻¹ ≤ s * s ^ 3 ∧ s ^ 2 / (s ^ 4)⁻¹ ≤ s * s ^ 3 ∧ s ^ 3 ≤ s * s ∧ s ≤ s * 1 ∧
      rateZero (s ^ 4)⁻¹ 1 (s ^ 3) s ≤ s * ratePM (s ^ 4)⁻¹ 1 (s ^ 3) := by
  have h2 : s ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have h3 : s ^ 3 ≤ 1 := pow_le_one₀ h0.le h1
  have hU : 0 < (s ^ 4)⁻¹ := by positivity
  have hε : 0 < s ^ 3 := by positivity
  have hl : 5 * s ^ 3 < 24 * 1 := by linarith
  refine ⟨?_, ?_, by nlinarith, by linarith, ?_⟩
  · rw [div_inv_eq_mul]
    exact le_of_eq (by ring)
  · rw [div_inv_eq_mul]
    nlinarith [mul_pos (mul_pos h0 h0) (mul_pos h0 h0)]
  · refine le_of_sq_le_sq ?_ (mul_nonneg h0.le (by unfold ratePM; positivity))
    rw [mul_pow, pow_two (rateZero _ _ _ _), pow_two (ratePM _ _ _), rateZero_mul_self s hU hε hl,
      ratePM_mul_self hU hε hl]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h5 : 0 < 24 * 1 - 5 * s ^ 3 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : 3 * 96 * 1 ≤ 2 * (s ^ 3 + 24 * 1) * (s ^ 3 + 24 * 1) := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6
      (by positivity : 0 ≤ (s ^ 4)⁻¹ * (24 * 1 - 5 * s ^ 3) * s ^ 3)
    linarith

/-- The value of `Σ_e L_z,e²` on a configuration. -/
theorem sum_Lz_sq_ket (c : configs (fun _ : E ↦ 2) Unit) {m : ℂ}
    (hm : ∀ e, spinZ (comp c.val.1 e) (comp c.val.1 e) ^ 2 = m) :
    (∑ e, Lz _ e ^ 2 : Module.End ℂ (SpinOne E)) (ket c) = (Fintype.card E * m) • ket c := by
  simp only [LinearMap.sum_apply, pow_two, mul_apply_eq_comp, Lz_ket, map_smul, smul_smul]
  simp only [← pow_two, hm, Finset.sum_const, Finset.card_univ]
  module

/-- **The printed remainder is not `O(ε)`.** On every square lattice, along the scaling of
`LGT.PenaltySpin.scaling_hierarchy`, the effective Hamiltonian is not within `C ε` of the printed
one, whatever the constant `C` and the shift `κ` of the energy. Source: arXiv:1204.6574,
lines 166–172, the term `O(ε)`. -/
theorem printed_remainder_unbounded [Nonempty E] [Fintype V] [Fintype S] {Λ : Lattice V E}
    {link : S → Fin 4 → E} (hs : IsSquareLattice Λ link) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hinj : Function.Injective (ends Λ)) (q : V → ℤ) (μ : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ → ∀ κ : ℂ, ∃ x : SpinOne E,
      C * s ^ 3 * ‖x‖ < ‖(firstEffective Λ link q 1 s μ + atomError Λ link 1 (s ^ 3) s -
        printedEffective Λ link q 1 s μ) x - κ • x‖ := by
  have hE : (1 : ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos
  set B : ℝ := C + 486 * Fintype.card E with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min 1 (2 * B)⁻¹, by positivity, fun s h0 h1 κ ↦ ?_⟩
  have h2 : s < 1 := h1.trans_le (min_le_left _ _)
  have h3 : s * (2 * B) < 1 := by
    rw [← lt_div_iff₀ (by positivity), one_div]
    exact h1.trans_le (min_le_right _ _)
  by_contra hcon
  push Not at hcon
  -- the difference is `-(Ω²/λ) Σ L_z² + const + O(ε)`
  set κ' : ℂ := (2 * Fintype.card S * (s : ℂ) ^ 2 / ((1 : ℝ) : ℂ) -
    ((1 : ℝ) : ℂ) * ∑ v, (q v : ℂ) ^ 2) - κ with hκ'
  have hdiff : ∀ x : SpinOne E, (firstEffective Λ link q 1 s μ + atomError Λ link 1 (s ^ 3) s -
      printedEffective Λ link q 1 s μ) x - κ • x =
      κ' • x - (s : ℂ) ^ 2 • (∑ e, Lz _ e ^ 2 : Module.End ℂ (SpinOne E)) x +
        atomError Λ link 1 (s ^ 3) s x := by
    intro x
    rw [firstEffective, printedEffective, energy_electric, energy_electric]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, ← Finset.smul_sum, LinearMap.smul_apply,
      one_apply_eq_self, hκ']
    push_cast
    module
  have hval : ∀ (c : configs (fun _ : E ↦ 2) Unit) (m : ℂ),
      (∀ e, spinZ (comp c.val.1 e) (comp c.val.1 e) ^ 2 = m) →
        ‖κ' - (s : ℂ) ^ 2 * (Fintype.card E * m)‖ ≤ B * s ^ 3 := by
    intro c m hm
    have h4 := hcon (ket c)
    rw [hdiff, sum_Lz_sq_ket c hm, smul_smul, ← sub_smul] at h4
    have h5 := norm_atomError_le hs hΛ hinj (l := 1) (ε := s ^ 3) (Ω := s) (by positivity)
      (pow_le_one₀ h0.le h2.le) (by rw [abs_of_pos h0]; exact h2.le) (ket c)
    have h6 : ‖ket c‖ = 1 := by simp
    have h7 := norm_sub_le ((κ' - (s : ℂ) ^ 2 * (Fintype.card E * m)) • ket c +
      atomError Λ link 1 (s ^ 3) s (ket c)) (atomError Λ link 1 (s ^ 3) s (ket c))
    rw [add_sub_cancel_right, norm_smul, h6, mul_one] at h7
    rw [h6, mul_one] at h4 h5
    calc _ ≤ _ := h7
      _ ≤ C * s ^ 3 + 486 * Fintype.card E * s ^ 3 := add_le_add h4 h5
      _ = B * s ^ 3 := by rw [hB]; ring
  have h8 := hval ⟨(fun _ ↦ 1, ()), (mem_configs _).mpr fun _ ↦ one_le_two⟩ 0
    fun e ↦ by simp [comp, spinZ, Fin.ofNat]
  have h9 := hval ⟨(fun _ ↦ 2, ()), (mem_configs _).mpr fun _ ↦ le_rfl⟩ 1
    fun e ↦ by simp [comp, spinZ, Fin.ofNat]
  have h10 := norm_sub_le (κ' - (s : ℂ) ^ 2 * (Fintype.card E * 0))
    (κ' - (s : ℂ) ^ 2 * (Fintype.card E * 1))
  have h11 : ‖κ' - (s : ℂ) ^ 2 * (Fintype.card E * 0) -
      (κ' - (s : ℂ) ^ 2 * (Fintype.card E * 1))‖ = s ^ 2 * Fintype.card E := by
    rw [show κ' - (s : ℂ) ^ 2 * (Fintype.card E * 0) -
      (κ' - (s : ℂ) ^ 2 * (Fintype.card E * 1)) = ((s ^ 2 * Fintype.card E : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h11] at h10
  have h12 : s ^ 2 * 1 ≤ s ^ 2 * Fintype.card E := mul_le_mul_of_nonneg_left hE (by positivity)
  have h13 : s ^ 2 * (s * (2 * B)) < s ^ 2 * 1 := mul_lt_mul_of_pos_left h3 (by positivity)
  nlinarith

/-- **The torus**: for sides at least three the effective Hamiltonian of the atoms is the
penalized Hamiltonian of the spins up to `O(ε)`, with an error proportional to the number of
links. Source: arXiv:1204.6574, lines 148–178. -/
theorem norm_atoms_squareTorus_le {L : ℕ} [NeZero L] (hL : 3 ≤ L) (q : ZMod L × ZMod L → ℤ)
    {U₀ l ε Ω : ℝ} (μ : ℝ) (hU : 0 < U₀) (hε : 0 < ε) (hl : ε ≤ l) (hΩ : |Ω| ≤ l)
    (x : SpinOne ((ZMod L × ZMod L) × Bool)) :
    ∃ y, ‖y‖ ≤ 486 * (2 * L ^ 2) * ε * ‖x‖ ∧
      atomLocal (squareTorus L) q l ε μ (atoms x) -
        oneAtomProj (tunneling (atomRate (squareTorus L) squareLink U₀ l ε Ω)
          (virtualState (atomRate (squareTorus L) squareLink U₀ l ε Ω) U₀
            (spinEnergy U₀ l ε) x)) =
      atoms (firstEffective (squareTorus L) squareLink q l Ω μ x + y) := by
  have h1 := norm_atomError_le isSquareLattice_squareTorus (src_ne_dst_squareTorus hL)
    (ends_squareTorus_injective hL) hε hl hΩ x
  have h2 : Fintype.card ((ZMod L × ZMod L) × Bool) = 2 * L ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    ring
  rw [h2] at h1
  push_cast at h1
  exact ⟨_, h1, atoms_firstEffective (isPlaquettes_squareTorus hL) isSquareLattice_squareTorus
    (src_ne_dst_squareTorus hL) (ends_squareTorus_injective hL) q Ω μ hU hε (by linarith) x⟩

end PenaltySpin

end LGT
