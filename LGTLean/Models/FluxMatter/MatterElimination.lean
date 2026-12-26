/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Defs
import LGTLean.Models.FluxMatter.GaussCharge
import LGTLean.Rep.Intertwiner

/-!
# Elimination of hard-core matter in a `U(1)` lattice gauge theory

On any lattice, the Gauss law determines the occupation of every vertex from the fluxes on the
links: the occupation of `v` is its Gauss charge. A configuration of fluxes is admissible when
every Gauss charge is `0` or `1`. The states of the gauge theory that satisfy the Gauss law are
labelled by the admissible configurations of fluxes alone, the Hamiltonian maps them to one
another, and restricted to them it is a Hamiltonian of the gauge field alone.

Precisely, let `W'` send an admissible configuration `l` to the product basis state
`|occ(l)⟩ ⊗ |l⟩`, with `occ(l) v = 1` exactly when the Gauss charge of `v` is `1`. Then
`H ∘ W' = W' ∘ H'`, where `H` is the Hamiltonian of the theory with integer flux and hard-core
matter and

`H' = Σ_e f_e(l_e) + Σ_v m_v [G(v) = 1] + Σ_p β_p S_p + Σ_e (t_e R_e [G(dst e) = 1,
  G(src e) = 0] + t'_e R_e⁻¹ [G(src e) = 1, G(dst e) = 0])`,

with `R_e` raising the flux on `e` by one and `S_p` shifting the fluxes along the closed path of
the plaquette `p`, which leaves every Gauss charge unchanged. The lattice has no loops (no link
from a vertex to itself); plaquettes are arbitrary closed paths.

Source: Zohar and Cirac, arXiv:1905.00652v2, Section "hard-core bosons", lines 299–400: the
Gauss law `G |ψ⟩ = n |ψ⟩` (`GaussG`), the mass term `M Σ (-1)^s G` on physical states (`HMM`),
and the hopping term between projectors `P_1(x) … P_0(x + e_i)` (`Hspinphys`). There the matter
is removed by the unitary `Π_x σ_x(x)^{G(x)}`, after which it is in a fixed product state; the
statement here is the same reduction written as an intertwining relation. The unitary itself is
`LGT.FluxMatter.matterRemoval` in `LGTLean.Models.FluxMatter.MatterRemoval`.

**Local fix (order of the projectors in `Hspinphys`):** the source prints the physical hopping
term as `P_1(x) σ₊(x) U(x, i) σ₋(x + e_i) P_0(x + e_i)` and the final one as
`P_1(x) U(x, i) P_0(x + e_i)`. With the projector `P_0(x + e_i)` on the right the term vanishes
on the states that satisfy the Gauss law; the hop requires Gauss charge `1` at `x + e_i` and `0`
at `x` before it acts. The Hamiltonian `H'` here has this order. See
`docs/paper-gaps/zc19_hardcore_projector_order.tex`.

## Main definitions

* `LGT.FluxMatter.Admissible` — configurations of fluxes whose Gauss charges are `0` or `1`.
* `LGT.FluxMatter.occOf` — the occupations that the Gauss law determines.
* `LGT.FluxMatter.embedFlux` — the map `W'`.
* `LGT.FluxMatter.fluxHamiltonian` — the Hamiltonian `H'` of the gauge field alone.

## Main results

* `LGT.FluxMatter.hamiltonian_comp_embedFlux` — **elimination of the matter**:
  `H ∘ W' = W' ∘ H'`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) {V E : Type*}
  [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)

/-- A configuration of fluxes is admissible when the Gauss charge of every vertex is `0` or
`1`, so that an occupation satisfying the Gauss law exists. -/
def Admissible (l : E → ℤ) : Prop :=
  ∀ v, gaussCharge Λ s l v = 0 ∨ gaussCharge Λ s l v = 1

/-- The occupations that the Gauss law determines from the fluxes: a vertex is occupied exactly
when its Gauss charge is `1`. -/
def occOf (l : E → ℤ) (v : V) : Bool :=
  decide (gaussCharge Λ s l v = 1)

variable {Λ s}

theorem occOf_update_add {l : E → ℤ} {e : E} (hloop : Λ.src e ≠ Λ.dst e)
    (h1 : gaussCharge Λ s l (Λ.dst e) = 1) (h0 : gaussCharge Λ s l (Λ.src e) = 0) :
    occOf Λ s (Function.update l e (l e + 1)) = hopCfg (Λ.src e) (Λ.dst e) (occOf Λ s l) := by
  funext v
  by_cases hx : v = Λ.src e
  · subst hx
    simp [occOf, hopCfg, gaussCharge_update, h0, hloop.symm]
  · by_cases hy : v = Λ.dst e
    · subst hy
      simp [occOf, hopCfg, gaussCharge_update, h1, hloop, Function.update_of_ne hloop.symm]
    · simp [occOf, hopCfg, gaussCharge_update, Function.update_of_ne hx,
        Function.update_of_ne hy, Ne.symm hx, Ne.symm hy]

theorem occOf_update_sub {l : E → ℤ} {e : E} (hloop : Λ.src e ≠ Λ.dst e)
    (h1 : gaussCharge Λ s l (Λ.src e) = 1) (h0 : gaussCharge Λ s l (Λ.dst e) = 0) :
    occOf Λ s (Function.update l e (l e - 1)) = hopCfg (Λ.dst e) (Λ.src e) (occOf Λ s l) := by
  funext v
  rw [sub_eq_add_neg]
  by_cases hy : v = Λ.dst e
  · subst hy
    simp [occOf, hopCfg, gaussCharge_update, h0, hloop]
  · by_cases hx : v = Λ.src e
    · subst hx
      simp [occOf, hopCfg, gaussCharge_update, h1, hloop.symm, Function.update_of_ne hloop]
    · simp [occOf, hopCfg, gaussCharge_update, Function.update_of_ne hx,
        Function.update_of_ne hy, Ne.symm hx, Ne.symm hy]

theorem admissible_update_add {l : E → ℤ} (hl : Admissible Λ s l) {e : E}
    (hloop : Λ.src e ≠ Λ.dst e) (h1 : gaussCharge Λ s l (Λ.dst e) = 1)
    (h0 : gaussCharge Λ s l (Λ.src e) = 0) :
    Admissible Λ s (Function.update l e (l e + 1)) := by
  intro v
  rw [gaussCharge_update]
  by_cases hx : v = Λ.src e
  · subst hx
    simp [h0, hloop.symm]
  · by_cases hy : v = Λ.dst e
    · subst hy
      simp [h1, hloop]
    · simpa [Ne.symm hx, Ne.symm hy] using hl v

theorem admissible_update_sub {l : E → ℤ} (hl : Admissible Λ s l) {e : E}
    (hloop : Λ.src e ≠ Λ.dst e) (h1 : gaussCharge Λ s l (Λ.src e) = 1)
    (h0 : gaussCharge Λ s l (Λ.dst e) = 0) :
    Admissible Λ s (Function.update l e (l e - 1)) := by
  intro v
  rw [sub_eq_add_neg, gaussCharge_update]
  by_cases hy : v = Λ.dst e
  · subst hy
    simp [h0, hloop]
  · by_cases hx : v = Λ.src e
    · subst hx
      simp [h1, hloop.symm]
    · simpa [Ne.symm hx, Ne.symm hy] using hl v

variable (Λ s)

/-- The admissible configurations of fluxes. -/
abbrev AdmissibleFlux : Type _ :=
  {l : E → ℤ // Admissible Λ s l}

variable {Λ s} (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

/-- Shifting an admissible configuration of fluxes along a closed path: the action of its
Wilson loop. The Gauss charges do not change. -/
def plaqFlux {x : V} (p : Λ.Path x x) (l : AdmissibleFlux Λ s) : AdmissibleFlux Λ s :=
  ⟨fun e ↦ l.val e + p.flow e • (1 : ℤ), fun v ↦ by rw [gaussCharge_add_flow]; exact l.property v⟩

/-- Shifting the fluxes along a closed path leaves the occupations of the Gauss law unchanged. -/
@[simp]
theorem occOf_add_flow {x : V} (p : Λ.Path x x) (l : E → ℤ) :
    occOf Λ s (fun e ↦ l e + p.flow e • (1 : ℤ)) = occOf Λ s l := by
  funext v
  simp only [occOf, gaussCharge_add_flow]

@[simp]
theorem coe_plaqFlux {x : V} (p : Λ.Path x x) (l : AdmissibleFlux Λ s) :
    (plaqFlux p l).val = fun e ↦ l.val e + p.flow e • (1 : ℤ) :=
  rfl

/-- Raising the flux on `e` by one, when the Gauss charge is `1` at the target of `e` and `0` at
its source; otherwise the configuration is unchanged. -/
def raiseFlux (e : E) (l : AdmissibleFlux Λ s) : AdmissibleFlux Λ s :=
  if h : gaussCharge Λ s l.val (Λ.dst e) = 1 ∧ gaussCharge Λ s l.val (Λ.src e) = 0 then
    ⟨Function.update l.val e (l.val e + 1), admissible_update_add l.property (hloop e) h.1 h.2⟩
  else l

/-- Lowering the flux on `e` by one, when the Gauss charge is `1` at the source of `e` and `0` at
its target; otherwise the configuration is unchanged. -/
def lowerFlux (e : E) (l : AdmissibleFlux Λ s) : AdmissibleFlux Λ s :=
  if h : gaussCharge Λ s l.val (Λ.src e) = 1 ∧ gaussCharge Λ s l.val (Λ.dst e) = 0 then
    ⟨Function.update l.val e (l.val e - 1), admissible_update_sub l.property (hloop e) h.1 h.2⟩
  else l

/-- The amplitude of raising the flux on `e`. -/
def raiseAmp (𝕜 : Type*) [CommRing 𝕜] (e : E) (l : AdmissibleFlux Λ s) : 𝕜 :=
  if gaussCharge Λ s l.val (Λ.dst e) = 1 ∧ gaussCharge Λ s l.val (Λ.src e) = 0 then 1 else 0

/-- The amplitude of lowering the flux on `e`. -/
def lowerAmp (𝕜 : Type*) [CommRing 𝕜] (e : E) (l : AdmissibleFlux Λ s) : 𝕜 :=
  if gaussCharge Λ s l.val (Λ.src e) = 1 ∧ gaussCharge Λ s l.val (Λ.dst e) = 0 then 1 else 0

/-- A forward hop on a Gauss-law state is the raising of the flux, with the occupations again
those that the Gauss law determines. -/
theorem hopAmp_smul_forward (e : E) (l : AdmissibleFlux Λ s) :
    hopAmp 𝕜 (Λ.src e) (Λ.dst e) (occOf Λ s l.val) •
        tensorBasis 𝕜 (hopCfg (Λ.src e) (Λ.dst e) (occOf Λ s l.val))
          (Function.update l.val e (l.val e + 1)) =
      raiseAmp 𝕜 e l •
        tensorBasis 𝕜 (occOf Λ s (raiseFlux hloop e l).val) (raiseFlux hloop e l).val := by
  by_cases h : gaussCharge Λ s l.val (Λ.dst e) = 1 ∧ gaussCharge Λ s l.val (Λ.src e) = 0
  · have hc : (raiseFlux hloop e l).val = Function.update l.val e (l.val e + 1) := by
      simp [raiseFlux, h]
    rw [hc, occOf_update_add (hloop e) h.1 h.2]
    simp [hopAmp, raiseAmp, occOf, h.1, h.2]
  · have hz : hopAmp 𝕜 (Λ.src e) (Λ.dst e) (occOf Λ s l.val) = 0 := by
      simp only [hopAmp, occOf, decide_eq_true_eq]
      by_cases h1 : gaussCharge Λ s l.val (Λ.dst e) = 1
      · rcases l.property (Λ.src e) with h0 | h0
        · exact absurd ⟨h1, h0⟩ h
        · simp [h0]
      · simp [h1]
    rw [hz, zero_smul]
    simp [raiseAmp, h]

/-- A backward hop on a Gauss-law state is the lowering of the flux. -/
theorem hopAmp_smul_backward (e : E) (l : AdmissibleFlux Λ s) :
    hopAmp 𝕜 (Λ.dst e) (Λ.src e) (occOf Λ s l.val) •
        tensorBasis 𝕜 (hopCfg (Λ.dst e) (Λ.src e) (occOf Λ s l.val))
          (Function.update l.val e (l.val e - 1)) =
      lowerAmp 𝕜 e l •
        tensorBasis 𝕜 (occOf Λ s (lowerFlux hloop e l).val) (lowerFlux hloop e l).val := by
  by_cases h : gaussCharge Λ s l.val (Λ.src e) = 1 ∧ gaussCharge Λ s l.val (Λ.dst e) = 0
  · have hc : (lowerFlux hloop e l).val = Function.update l.val e (l.val e - 1) := by
      simp [lowerFlux, h]
    rw [hc, occOf_update_sub (hloop e) h.1 h.2]
    simp [hopAmp, lowerAmp, occOf, h.1, h.2]
  · have hz : hopAmp 𝕜 (Λ.dst e) (Λ.src e) (occOf Λ s l.val) = 0 := by
      simp only [hopAmp, occOf, decide_eq_true_eq]
      by_cases h1 : gaussCharge Λ s l.val (Λ.src e) = 1
      · rcases l.property (Λ.dst e) with h0 | h0
        · exact absurd ⟨h1, h0⟩ h
        · simp [h0]
      · simp [h1]
    rw [hz, zero_smul]
    simp [lowerAmp, h]

/-- The map `W'` from the gauge field alone to the gauge theory: an admissible configuration of
fluxes goes to the product basis state with these fluxes and the occupations that the Gauss law
determines. -/
def embedFlux (𝕜 : Type*) [CommRing 𝕜] (Λ : Lattice V E) (s : V → ℤ) :
    (AdmissibleFlux Λ s →₀ 𝕜) →ₗ[𝕜] StateSpace 𝕜 ℤ V E :=
  Finsupp.linearCombination 𝕜 fun l ↦ tensorBasis 𝕜 (occOf Λ s l.val) l.val

omit [DecidableEq E] in
@[simp]
theorem embedFlux_single (l : AdmissibleFlux Λ s) (a : 𝕜) :
    embedFlux 𝕜 Λ s (Finsupp.single l a) = a • tensorBasis 𝕜 (occOf Λ s l.val) l.val := by
  simp [embedFlux, Finsupp.linearCombination_single]

omit [DecidableEq E] in
/-- **The map `W'` is injective**: distinct admissible configurations of fluxes go to linearly
independent states of the gauge theory. -/
theorem embedFlux_injective [Finite V] : Function.Injective (embedFlux 𝕜 Λ s) :=
  (linearIndependent_tensorBasis (𝕜 := 𝕜) (XM := fun _ : V ↦ Bool) (XL := fun _ : E ↦ ℤ)).comp
    (fun l : AdmissibleFlux Λ s ↦ (occOf Λ s l.val, l.val))
    (fun _ _ h ↦ Subtype.ext (congrArg Prod.snd h))

variable [Fintype V] {P : Type*} [Fintype P]

/-- **The Hamiltonian of the gauge field alone**: the electric term, the mass term as a function
of the Gauss charges, the plaquette terms shifting the fluxes along their loops, and the raising
and lowering of the flux on every link between the
configurations in which the Gauss charges allow it.
Source: arXiv:1905.00652v2, lines 336–400 (`Hspinphys`, `HMM`). -/
def fluxHamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → ℤ → 𝕜)
    (m : V → 𝕜) (t t' : E → 𝕜) : Module.End 𝕜 (AdmissibleFlux Λ s →₀ 𝕜) :=
  diagEnd (fun l ↦ ∑ e, f e (l.val e)) +
    (diagEnd (fun l ↦ ∑ v, m v * if gaussCharge Λ s l.val v = 1 then 1 else 0) +
      (∑ p, β p • shiftEnd 𝕜 (plaqFlux (plaq p).2) +
        (∑ e, t e • (shiftEnd 𝕜 (raiseFlux hloop e) * diagEnd (raiseAmp 𝕜 e)) +
          ∑ e, t' e • (shiftEnd 𝕜 (lowerFlux hloop e) * diagEnd (lowerAmp 𝕜 e)))))

/-- **Elimination of hard-core matter.** In the `U(1)` lattice gauge theory with integer flux and
hard-core matter on a lattice without loops, the Hamiltonian maps the states in which the
occupations are those determined by the Gauss law to one another, and acts on them as a
Hamiltonian of the gauge field alone: `H ∘ W' = W' ∘ H'`.
Source: arXiv:1905.00652v2, lines 299–400. -/
theorem hamiltonian_comp_embedFlux (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜)
    (f : E → ℤ → 𝕜) (m : V → 𝕜) (t t' : E → 𝕜) :
    hamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t t' ∘ₗ
        embedFlux 𝕜 Λ s =
      embedFlux 𝕜 Λ s ∘ₗ fluxHamiltonian hloop plaq β f m t t' := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  have hF := fun (e : E) (occ : V → Bool) (l : E → ℤ) ↦
    hopping_forward_tensorBasis (𝕜 := 𝕜) (integerPairing c) 1 (integerPairing_one c) Λ s e
      (hloop e) occ l
  have hB := fun (e : E) (occ : V → Bool) (l : E → ℤ) ↦
    hopping_backward_tensorBasis (𝕜 := 𝕜) (integerPairing c) 1 (integerPairing_one c) Λ s e
      (hloop e) occ l
  have key : hamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t t'
        (tensorBasis 𝕜 (occOf Λ s l.val) l.val) =
      embedFlux 𝕜 Λ s (fluxHamiltonian hloop plaq β f m t t' (Finsupp.single l 1)) := by
    simp only [hamiltonian_eq, fluxHamiltonian, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, fluxOperator_tensorBasis, number_tensorBasis,
      hF, hB, diagEnd_single, shiftEnd_single, mul_one, map_add, map_sum, map_smul,
      embedFlux_single, Finset.sum_smul, smul_smul, hopAmp_smul_forward hloop,
      hopAmp_smul_backward hloop, wilsonLoop_tensorBasis, coe_plaqFlux, occOf_add_flow]
    simp only [occOf, decide_eq_true_eq]
  have ha : (Finsupp.single l a : AdmissibleFlux Λ s →₀ 𝕜) = a • Finsupp.single l 1 := by
    simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, embedFlux_single, map_smul, key, ha, map_smul,
    map_smul]

/-- The eigenspace of the Hamiltonian of the gauge field alone for `μ` is the preimage under
`W'` of the eigenspace of the Hamiltonian of the gauge theory with matter. -/
theorem eigenspace_fluxHamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜)
    (f : E → ℤ → 𝕜) (m : V → 𝕜) (t t' : E → 𝕜) (μ : 𝕜) :
    Module.End.eigenspace (fluxHamiltonian hloop plaq β f m t t') μ =
      (Module.End.eigenspace
        (hamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t t') μ).comap
        (embedFlux 𝕜 Λ s) :=
  LinearMap.eigenspace_eq_comap_of_comp_eq (hamiltonian_comp_embedFlux c hloop plaq β f m t t')
    embedFlux_injective μ

end FluxMatter

end LGT

end
