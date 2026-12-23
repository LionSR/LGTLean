/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.LinkPhase
import LGTLean.Models.FluxMatter.Fermionic
import LGTLean.Models.PureFlux.Defs
import LGTLean.Realization.HypercubicWindings
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The phases of staggered fermions in `d` space dimensions

The simulation proposals write the hopping terms of staggered fermions without phases,
`ε Σ_{x,μ} (ψ†_x U_{x,μ} ψ_{x+μ̂} + h.c.)` (arXiv:1303.5040, `abhint`; arXiv:1503.02312v2,
lines 775–777). arXiv:1303.5040, lines 1614–1616, adds that the Dirac equation in the continuum
limit needs phases, which "can be achieved using canonical transformations (which are not
required to be implemented experimentally) on the fermions", and refers for `3 + 1` dimensions to
Susskind (Phys. Rev. D 16 (1977) 3031). This file determines what is true on the hypercubic torus
`(ℤ_L)^d`, `L` even, with the phases `η_μ(x) = (-1)^{Σ_{ν<μ} x_ν}`.

* *What the phases do.* With them the one-particle Hamiltonian satisfies
  `H² = m² + 4 ε² Σ_μ cos² k_μ`, the dispersion relation of the lattice Dirac equation; without
  them `H² = m² + 4 ε² (Σ_μ cos k_μ)²`, whose zeros for `m = 0` form a surface.
* *Transformations of the fermions.* For `d ≥ 2` the two hopping operators are not similar under
  any invertible linear map of the one-particle space
  (`LGT.StaggeredPhases.not_exists_conj_plainHopping`). For phases `ψ_x ↦ e^{iα_x} ψ_x` the
  obstruction is that the product of the `η` around every plaquette is `-1`
  (`LGT.StaggeredPhases.holonomy_phase`). For `d = 1` all `η` are `1`, and nothing is needed.
* *Transformations of the gauge field.* With a dynamical gauge field the phases can be absorbed
  into the link variables, `U_{x,μ} ↦ η_μ(x) U_{x,μ}`, when `-1` is in the gauge group. This changes
  the sign of the plaquette terms: the theory with phases and magnetic coupling `β` is unitarily
  equivalent to the theory without phases and magnetic coupling `-β`
  (`LGT.StaggeredPhases.conj_fermionicHamiltonian`, `LGT.StaggeredPhases.conj_compactQED`).

So a simulator may omit the phases in two and three dimensions if it implements the plaquette terms
with the opposite sign.

**Corrected (false-source, phases of staggered fermions):** the quoted statement of
arXiv:1303.5040 holds for `d = 1` and is false for `d ≥ 2`; it is replaced by the equivalence
under translations of the gauge field with the sign of the plaquette terms reversed. See
`docs/paper-gaps/zcr13_staggered_phases.tex`.

## Main definitions

* `LGT.StaggeredPhases.phase` — the phases `η_μ(x)`.
* `LGT.StaggeredPhases.staggeredHamiltonian`, `LGT.StaggeredPhases.plainHamiltonian` — the
  Hamiltonians of one particle with and without phases.

## Main results

* `LGT.StaggeredPhases.staggeredHopping_sq` — the hopping operator with phases squares to a sum
  over the directions.
* `LGT.StaggeredPhases.staggeredHamiltonian_sq_planeWave`,
  `LGT.StaggeredPhases.plainHamiltonian_sq_planeWave` — the dispersion relations.
* `LGT.StaggeredPhases.not_exists_conj_plainHopping` — no transformation of the fermions produces
  the phases for `d ≥ 2`.
* `LGT.StaggeredPhases.conj_fermionicHamiltonian`, `LGT.StaggeredPhases.conj_compactQED` — the
  phases are equivalent to the opposite sign of the plaquette terms.
-/

open Finset Matrix

noncomputable section

namespace LGT

namespace StaggeredPhases

variable {L d : ℕ}

/-! ### The phases -/

/-- The sign `(-1)^a`. -/
def sgn (a : ZMod 2) : ℤˣ :=
  if a = 0 then 1 else -1

theorem sgn_add : ∀ a b, sgn (a + b) = sgn a * sgn b := by decide

theorem sgn_mul_self : ∀ a, sgn a * sgn a = 1 := by decide

/-- **The phases of staggered fermions** on the hypercubic torus of even side:
`η_μ(x) = (-1)^{Σ_{ν < μ} x_ν}` for the link `(x, μ)`. -/
def phase (hL : 2 ∣ L) (e : (Fin d → ZMod L) × Fin d) : ℤˣ :=
  sgn (∑ ν ∈ univ.filter (· < e.2), ZMod.castHom hL (ZMod 2) (e.1 ν))

theorem phase_add_single (hL : 2 ∣ L) (x : Fin d → ZMod L) (μ ν : Fin d) (a : ZMod L) :
    phase hL (x + Pi.single μ a, ν) =
      (if μ < ν then sgn (ZMod.castHom hL (ZMod 2) a) else 1) * phase hL (x, ν) := by
  have h : ∑ κ ∈ univ.filter (· < ν), ZMod.castHom hL (ZMod 2) ((Pi.single μ a : _ → ZMod L) κ) =
      if μ < ν then ZMod.castHom hL (ZMod 2) a else 0 := by
    split_ifs with hμ
    · rw [Finset.sum_eq_single μ (fun κ _ hκ ↦ by simp [hκ]) (fun h ↦ (h (by simp [hμ])).elim)]
      simp
    · exact Finset.sum_eq_zero fun κ hκ ↦ by
        have : κ ≠ μ := fun h ↦ hμ (h ▸ (Finset.mem_filter.mp hκ).2)
        simp [this]
  simp only [phase, Pi.add_apply, map_add, Finset.sum_add_distrib, h, sgn_add]
  rw [mul_comm]
  congr 1
  split_ifs <;> rfl

/-- **The product of the phases around every plaquette is `-1`.** -/
theorem holonomy_phase (hL : 2 ∣ L) (x : Fin d → ZMod L) {μ ν : Fin d} (h : μ ≠ ν) :
    (hypercubicPlaquette x μ ν).holonomy (phase hL) = -1 := by
  have h₁ : sgn (ZMod.castHom hL (ZMod 2) 1) = -1 := by rw [map_one]; rfl
  rw [holonomy_hypercubicPlaquette, phase_add_single, phase_add_single, h₁]
  generalize phase hL (x, μ) = a
  generalize phase hL (x, ν) = b
  rcases lt_or_gt_of_ne h with h | h <;> simp only [h, h.not_gt, ite_true, ite_false] <;>
    revert a b <;> decide

/-! ### One particle -/

section OneParticle

variable (L d) in
/-- The wave functions of one particle on the hypercubic torus. -/
abbrev Wave : Type := (Fin d → ZMod L) → ℂ

/-- The sum of the two translations in the direction `μ`:
`(S_μ ψ)(x) = ψ(x + μ̂) + ψ(x - μ̂)`. -/
def shift (μ : Fin d) : Module.End ℂ (Wave L d) where
  toFun ψ x := ψ (x + Pi.single μ 1) + ψ (x - Pi.single μ 1)
  map_add' ψ φ := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c ψ := by ext x; simp [mul_add]

theorem shift_apply (μ : Fin d) (ψ : Wave L d) (x : Fin d → ZMod L) :
    shift μ ψ x = ψ (x + Pi.single μ 1) + ψ (x - Pi.single μ 1) :=
  rfl

/-- Multiplication by a sign that depends on the vertex. -/
def mulSign (σ : (Fin d → ZMod L) → ℤˣ) : Module.End ℂ (Wave L d) where
  toFun ψ x := ((σ x : ℤ) : ℂ) * ψ x
  map_add' ψ φ := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c ψ := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem mulSign_apply (σ : (Fin d → ZMod L) → ℤˣ) (ψ : Wave L d) (x : Fin d → ZMod L) :
    mulSign σ ψ x = ((σ x : ℤ) : ℂ) * ψ x :=
  rfl

/-- **The hopping operator of one particle without phases**, the kernel of
`Σ_{x,μ} (ψ†_x ψ_{x+μ̂} + h.c.)`. -/
def plainHopping (L d : ℕ) : Module.End ℂ (Wave L d) :=
  ∑ μ, shift μ

/-- **The hopping operator of one particle with the staggered phases**, the kernel of
`Σ_{x,μ} η_μ(x) (ψ†_x ψ_{x+μ̂} + h.c.)`; `η_μ(x - μ̂) = η_μ(x)`. -/
def staggeredHopping (hL : 2 ∣ L) : Module.End ℂ (Wave L d) :=
  ∑ μ, mulSign (fun x ↦ phase hL (x, μ)) * shift μ

/-- The staggered mass `(-1)^{Σ_μ x_μ}`. -/
def massSign (hL : 2 ∣ L) : Module.End ℂ (Wave L d) :=
  mulSign fun x ↦ sgn (hypercubicParity hL x)

/-- **The Hamiltonian of one staggered fermion**, `H = ε Σ_{x,μ} η_μ(x) (|x⟩⟨x+μ̂| + h.c.) +
m Σ_x (-1)^x |x⟩⟨x|`. -/
def staggeredHamiltonian (hL : 2 ∣ L) (ε m : ℂ) : Module.End ℂ (Wave L d) :=
  ε • staggeredHopping hL + m • massSign hL

/-- **The Hamiltonian of one fermion with a staggered mass and no phases**, the one-particle
Hamiltonian of `H_int + H_M` of arXiv:1303.5040 (`abhint`) and of arXiv:1503.02312v2, lines
775–777, for the trivial gauge field. -/
def plainHamiltonian (hL : 2 ∣ L) (ε m : ℂ) : Module.End ℂ (Wave L d) :=
  ε • plainHopping L d + m • massSign hL

theorem staggeredHopping_apply (hL : 2 ∣ L) (ψ : Wave L d) (x : Fin d → ZMod L) :
    staggeredHopping hL ψ x = ∑ μ, (((phase hL (x, μ) : ℤ) : ℂ) * ψ (x + Pi.single μ 1) +
      ((phase hL (x - Pi.single μ 1, μ) : ℤ) : ℂ) * ψ (x - Pi.single μ 1)) := by
  have h : ∀ μ, phase hL (x - Pi.single μ 1, μ) = phase hL (x, μ) := fun μ ↦ by
    rw [sub_eq_add_neg, ← Pi.single_neg, phase_add_single]
    simp
  simp only [staggeredHopping, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    mulSign_apply, shift_apply, h, mul_add]

theorem shift_mul_shift (μ ν : Fin d) :
    (shift μ * shift ν : Module.End ℂ (Wave L d)) = shift ν * shift μ := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp only [Module.End.mul_apply, shift_apply]
  rw [add_right_comm x, sub_right_comm x, sub_add_eq_add_sub, sub_add_eq_add_sub]
  ring

theorem mulSign_mul_mulSign (σ τ : (Fin d → ZMod L) → ℤˣ) :
    mulSign σ * mulSign τ = mulSign fun x ↦ σ x * τ x := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp only [Module.End.mul_apply, mulSign_apply, Units.val_mul, Int.cast_mul, mul_assoc]

/-- A sign that changes by the factor `ε` under the translations in the direction `μ` passes
through `S_μ` with the factor `ε`. -/
theorem shift_mul_mulSign (μ : Fin d) {σ : (Fin d → ZMod L) → ℤˣ} {ε : ℤˣ}
    (h : ∀ x, σ (x + Pi.single μ 1) = ε * σ x) :
    shift μ * mulSign σ = ((ε : ℤ) : ℂ) • (mulSign σ * shift μ) := by
  have h' : ∀ x, σ (x - Pi.single μ 1) = ε * σ x := fun x ↦ by
    have := h (x - Pi.single μ 1)
    rw [sub_add_cancel] at this
    rw [this, ← mul_assoc, Int.units_mul_self, one_mul]
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply, shift_apply,
    mulSign_apply, h, h', Units.val_mul, Int.cast_mul]
  ring

theorem shift_mul_phase (hL : 2 ∣ L) (μ ν : Fin d) :
    shift μ * mulSign (fun x ↦ phase hL (x, ν)) =
      (if μ < ν then -1 else 1 : ℂ) • (mulSign (fun x ↦ phase hL (x, ν)) * shift μ) := by
  rw [shift_mul_mulSign μ (ε := if μ < ν then -1 else 1) fun x ↦ ?_]
  · split_ifs <;> simp
  · rw [phase_add_single, map_one]
    rfl

/-- The terms of the staggered hopping in different directions anticommute. -/
theorem staggered_term_anticomm (hL : 2 ∣ L) {μ ν : Fin d} (h : μ ≠ ν) :
    mulSign (fun x ↦ phase hL (x, μ)) * shift μ * (mulSign (fun x ↦ phase hL (x, ν)) * shift ν) +
      mulSign (fun x ↦ phase hL (x, ν)) * shift ν *
        (mulSign (fun x ↦ phase hL (x, μ)) * shift μ) = 0 := by
  have key : ∀ μ ν : Fin d,
      mulSign (fun x ↦ phase hL (x, μ)) * shift μ *
          (mulSign (fun x ↦ phase hL (x, ν)) * shift ν) =
        (if μ < ν then -1 else 1 : ℂ) •
          (mulSign (fun x ↦ phase hL (x, μ) * phase hL (x, ν)) * (shift μ * shift ν)) :=
    fun μ ν ↦ by
      rw [mul_assoc, ← mul_assoc (shift μ), shift_mul_phase, smul_mul_assoc, mul_smul_comm,
        mul_assoc, ← mul_assoc (mulSign _), mulSign_mul_mulSign]
  rw [key μ ν, key ν μ, shift_mul_shift ν μ]
  simp only [mul_comm (phase hL (_, ν))]
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, h.not_gt]

theorem staggered_term_sq (hL : 2 ∣ L) (μ : Fin d) :
    mulSign (fun x ↦ phase hL (x, μ)) * shift μ * (mulSign (fun x ↦ phase hL (x, μ)) * shift μ) =
      shift μ * shift μ := by
  rw [mul_assoc, ← mul_assoc (shift μ), shift_mul_phase, ite_eq_right (lt_irrefl μ), one_smul,
    mul_assoc, ← mul_assoc (mulSign _), mulSign_mul_mulSign]
  have h : (mulSign fun x : Fin d → ZMod L ↦ phase hL (x, μ) * phase hL (x, μ)) = 1 := by
    refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
    simp [mulSign_apply, Int.units_mul_self]
  rw [h, one_mul]

/-- **The square of the staggered hopping is a sum over the directions**, with no mixed terms:
`K² = Σ_μ S_μ²`. This is the lattice form of the Dirac operator squaring to the Laplacian, and it
rests on the phases. -/
theorem staggeredHopping_sq (hL : 2 ∣ L) :
    staggeredHopping (d := d) hL * staggeredHopping hL = ∑ μ, shift μ * shift μ := by
  have h₂ : (2 : ℂ) • (staggeredHopping (d := d) hL * staggeredHopping hL) =
      (2 : ℂ) • ∑ μ, shift μ * shift μ := by
    simp only [staggeredHopping, Finset.sum_mul_sum]
    rw [two_smul]
    nth_rewrite 2 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_eq_single μ (fun ν _ hν ↦ staggered_term_anticomm hL hν.symm) (by simp),
      staggered_term_sq, two_smul]
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h₂

theorem massSign_sq (hL : 2 ∣ L) : massSign (d := d) hL * massSign hL = 1 := by
  rw [massSign, mulSign_mul_mulSign]
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp [mulSign_apply, Int.units_mul_self]

theorem shift_mul_massSign (hL : 2 ∣ L) (μ : Fin d) :
    shift μ * massSign hL = -(massSign hL * shift μ) := by
  rw [massSign, shift_mul_mulSign μ (ε := -1) fun x ↦ ?_]
  · simp
  · rw [hypercubicParity_add, hypercubicParity_single, sgn_add, mul_comm]
    rfl

theorem staggeredHopping_mul_massSign (hL : 2 ∣ L) :
    staggeredHopping (d := d) hL * massSign hL = -(massSign hL * staggeredHopping hL) := by
  simp only [staggeredHopping, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [mul_assoc, shift_mul_massSign, mul_neg, ← mul_assoc, ← mul_assoc, massSign,
    mulSign_mul_mulSign, mulSign_mul_mulSign]
  simp only [mul_comm]

theorem plainHopping_mul_massSign (hL : 2 ∣ L) :
    plainHopping L d * massSign hL = -(massSign hL * plainHopping L d) := by
  simp only [plainHopping, Finset.sum_mul, Finset.mul_sum, shift_mul_massSign,
    Finset.sum_neg_distrib]

/-- A hopping operator anticommuting with the mass sign: `(ε K + m σ)² = ε² K² + m²`. -/
theorem add_mass_sq (hL : 2 ∣ L) (ε m : ℂ) {K : Module.End ℂ (Wave L d)}
    (h : K * massSign hL = -(massSign hL * K)) :
    (ε • K + m • massSign hL) * (ε • K + m • massSign hL) = ε ^ 2 • (K * K) + m ^ 2 • 1 := by
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_smul_comm, massSign_sq, h]
  rw [mul_comm m ε, pow_two, pow_two, smul_neg]
  abel

/-- **The square of the staggered Hamiltonian** of one particle: `H² = ε² Σ_μ S_μ² + m²`. -/
theorem staggeredHamiltonian_sq (hL : 2 ∣ L) (ε m : ℂ) :
    staggeredHamiltonian (d := d) hL ε m * staggeredHamiltonian hL ε m =
      ε ^ 2 • ∑ μ, shift μ * shift μ + m ^ 2 • 1 := by
  rw [staggeredHamiltonian, add_mass_sq hL ε m (staggeredHopping_mul_massSign hL),
    staggeredHopping_sq]

variable [NeZero L]

/-- The plane wave of momentum `2πk/L`. -/
def planeWave (k : Fin d → ZMod L) : Wave L d :=
  fun x ↦ ZMod.stdAddChar (k ⬝ᵥ x)

theorem shift_planeWave (k : Fin d → ZMod L) (μ : Fin d) :
    shift μ (planeWave k) = ((2 * Real.cos (2 * Real.pi * (k μ).val / L) : ℝ) : ℂ) •
      planeWave k := by
  funext x
  have h : (ZMod.stdAddChar (k μ) : ℂ) + ZMod.stdAddChar (-k μ) =
      ((2 * Real.cos (2 * Real.pi * (k μ).val / L) : ℝ) : ℂ) := by
    rw [AddChar.map_neg_eq_conj, Complex.add_conj, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
      ← Complex.exp_ofReal_mul_I_re]
    congr 4
    push_cast
    ring
  rw [Pi.smul_apply, ← h, shift_apply]
  simp only [planeWave, sub_eq_add_neg, dotProduct_add, dotProduct_neg, dotProduct_single, mul_one,
    AddChar.map_add_eq_mul, smul_eq_mul]
  ring

/-- **The dispersion relation of staggered fermions**: on the plane waves of momentum `k`,
`H² = m² + 4 ε² Σ_μ cos² k_μ`, so without mass the energies vanish only at the momenta with
`k_μ = ± π/2` in every direction, and are linear near them: the Dirac equation. -/
theorem staggeredHamiltonian_sq_planeWave (hL : 2 ∣ L) (ε m : ℂ) (k : Fin d → ZMod L) :
    staggeredHamiltonian hL ε m (staggeredHamiltonian hL ε m (planeWave k)) =
      (m ^ 2 + 4 * ε ^ 2 * ∑ μ, (Real.cos (2 * Real.pi * (k μ).val / L) : ℂ) ^ 2) •
        planeWave k := by
  rw [← Module.End.mul_apply, staggeredHamiltonian_sq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
    shift_planeWave, map_smul, smul_smul, Module.End.one_apply, ← Finset.sum_smul, ← add_smul]
  congr 1
  rw [add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  push_cast
  ring

/-- **The dispersion relation without phases**: on the plane waves of momentum `k`,
`H² = m² + 4 ε² (Σ_μ cos k_μ)²`, so that without mass the energies vanish on a surface in momentum
space. -/
theorem plainHamiltonian_sq_planeWave (hL : 2 ∣ L) (ε m : ℂ) (k : Fin d → ZMod L) :
    plainHamiltonian hL ε m (plainHamiltonian hL ε m (planeWave k)) =
      (m ^ 2 + 4 * ε ^ 2 * (∑ μ, (Real.cos (2 * Real.pi * (k μ).val / L) : ℂ)) ^ 2) •
        planeWave k := by
  have hk : plainHopping L d (planeWave k) =
      (2 * ∑ μ, (Real.cos (2 * Real.pi * (k μ).val / L) : ℂ)) • planeWave k := by
    simp only [plainHopping, LinearMap.sum_apply, shift_planeWave, ← Finset.sum_smul]
    push_cast
    rw [Finset.mul_sum]
  rw [← Module.End.mul_apply, plainHamiltonian, add_mass_sq hL ε m (plainHopping_mul_massSign hL)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, hk, map_smul,
    smul_smul, Module.End.one_apply, ← add_smul]
  congr 1
  ring

/-- **In two or more dimensions no transformation of the fermions produces the phases**: the
hopping operators with and without phases are not similar, by any invertible linear map of the
one-particle space, so in particular not by phases of the fermions `ψ_x ↦ e^{iα_x} ψ_x`. Without
phases the constant wave function has the eigenvalue `2d`; with them every eigenvalue satisfies
`|λ|² ≤ 4d`. Against arXiv:1303.5040, lines 1614–1616. -/
theorem not_exists_conj_plainHopping (hL : 2 ∣ L) (hd : 2 ≤ d) :
    ¬ ∃ T : Wave L d ≃ₗ[ℂ] Wave L d,
      ∀ ψ, T (plainHopping L d ψ) = staggeredHopping hL (T ψ) := by
  rintro ⟨T, hT⟩
  set φ : Wave L d := T fun _ ↦ 1 with hφ
  have h₁ : staggeredHopping hL φ = (2 * d : ℂ) • φ := by
    rw [hφ, ← hT, ← map_smul]
    congr 1
    funext x
    simp [plainHopping, LinearMap.sum_apply, Finset.sum_apply, shift_apply]
    ring
  have h₂ : (∑ μ, shift μ * shift μ : Module.End ℂ (Wave L d)) φ = (4 * d ^ 2 : ℂ) • φ := by
    rw [← staggeredHopping_sq hL, Module.End.mul_apply, h₁, map_smul, h₁, smul_smul]
    congr 1
    ring
  obtain ⟨x, hx⟩ := Finite.exists_max fun x ↦ ‖φ x‖
  have hs : ∀ μ, ‖(shift μ * shift μ : Module.End ℂ (Wave L d)) φ x‖ ≤ 4 * ‖φ x‖ := fun μ ↦ by
    rw [Module.End.mul_apply]
    simp only [shift_apply]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    linarith [hx (x + Pi.single μ 1 + Pi.single μ 1), hx (x + Pi.single μ 1 - Pi.single μ 1),
      hx (x - Pi.single μ 1 + Pi.single μ 1), hx (x - Pi.single μ 1 - Pi.single μ 1)]
  have h₃ : 4 * (d : ℝ) ^ 2 * ‖φ x‖ ≤ 4 * d * ‖φ x‖ := by
    have h := congrArg (fun ψ ↦ ‖ψ x‖) h₂
    simp only [Pi.smul_apply, norm_smul, LinearMap.sum_apply, Finset.sum_apply] at h
    have hn : ‖(4 * d ^ 2 : ℂ)‖ = 4 * (d : ℝ) ^ 2 := by simp
    rw [hn] at h
    rw [← h]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ ↦ hs μ).trans ?_)
    simp
    linarith
  have hpos : 0 < ‖φ x‖ := by
    refine (norm_nonneg _).lt_of_ne fun h ↦ ?_
    have h₀ : φ = 0 := funext fun y ↦ norm_le_zero_iff.mp ((hx y).trans h.symm.le)
    have := congrFun ((LinearEquiv.map_eq_zero_iff T).mp h₀) 0
    simp at this
  have h₄ := le_of_mul_le_mul_right h₃ hpos
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

end OneParticle

/-! ### The gauge theory -/

section GaugeTheory

open AbelianFlux GaugeSystem

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F] (χ : Multiplicative F →* G →* ℂˣ)
  (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c) (s : (Fin d → ZMod L) → ℤ)

/-- The phases of the staggered fermions as complex numbers. -/
def complexPhase (hL : 2 ∣ L) (e : (Fin d → ZMod L) × Fin d) : ℂˣ :=
  Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (phase hL e)

theorem coe_complexPhase (hL : 2 ∣ L) (e : (Fin d → ZMod L) × Fin d) :
    (complexPhase hL e : ℂ) = ((phase hL e : ℤ) : ℂ) :=
  rfl

theorem complexPhase_inv (hL : 2 ∣ L) (e : (Fin d → ZMod L) × Fin d) :
    (complexPhase hL e)⁻¹ = complexPhase hL e := by
  rw [complexPhase, ← map_inv, Int.units_inv_eq_self]

/-- The product of the phases around every plaquette, in either orientation, is `-1`. -/
theorem holonomy_complexPhase (hL : 2 ∣ L)
    (p : ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) ⊕
      ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2})) :
    (PureFlux.withReverse (hypercubicTorus L d) (QuantumDouble.hypercubicPlaquettes L d)
      p).2.holonomy (complexPhase hL) = -1 := by
  have h : ∀ p, (QuantumDouble.hypercubicPlaquettes L d p).2.holonomy (complexPhase hL) = -1 :=
    fun p ↦ by
      rw [show complexPhase hL = Units.map (Int.castRingHom ℂ : ℤ →* ℂ) ∘ phase hL from rfl,
        Lattice.Path.holonomy_map]
      change Units.map _ ((hypercubicPlaquette _ _ _).holonomy _) = _
      rw [holonomy_phase hL _ p.2.2.ne]
      ext
      simp
  rcases p with p | p
  · exact h p
  · change (QuantumDouble.hypercubicPlaquettes L d p).2.reverse.holonomy _ = _
    rw [Lattice.Path.holonomy_reverse, h, inv_neg, inv_one]

variable [NeZero L] [LinearOrder (Fin d → ZMod L)]

/-- **The phases of staggered fermions are equivalent to the opposite sign of the plaquette
terms**: in an abelian gauge theory on the hypercubic torus of even side whose gauge group has an
element `z₀` with `c(z₀) = -1` (`-1 ∈ U(1)`, or `ℤ_N` with `N` even), translations of the links
by `z₀` conjugate the Hamiltonian with the hopping amplitudes `t`, `t'` and the magnetic couplings
`β` to the Hamiltonian with the amplitudes `η t`, `η t'` and the couplings `-β`. The phases need
not be implemented if the sign of the plaquette terms is reversed. -/
theorem conj_fermionicHamiltonian (hL : 2 ∣ L) {z₀ : G} (hz₀ : c z₀ = -1)
    (β : ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) ⊕
      ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) → ℂ)
    (f : (Fin d → ZMod L) × Fin d → F → ℂ) (m : (Fin d → ZMod L) → ℂ)
    (t t' : (Fin d → ZMod L) × Fin d → ℂ) :
    conjAlgEquiv ℂ ((FluxMatter.system χ u hc (hypercubicTorus L d) s).linkTranslation
        fun e ↦ if phase hL e = 1 then 1 else z₀)
      (FluxMatter.fermionicHamiltonian χ u hc (hypercubicTorus L d) s
        (PureFlux.withReverse _ (QuantumDouble.hypercubicPlaquettes L d)) β f m t t') =
    FluxMatter.fermionicHamiltonian χ u hc (hypercubicTorus L d) s
      (PureFlux.withReverse _ (QuantumDouble.hypercubicPlaquettes L d)) (fun p ↦ -β p) f m
      (fun e ↦ ((phase hL e : ℤ) : ℂ) * t e) (fun e ↦ ((phase hL e : ℤ) : ℂ) * t' e) := by
  have hz : ∀ e : (Fin d → ZMod L) × Fin d, charRep c (if phase hL e = 1 then 1 else z₀)⁻¹ =
      (complexPhase hL e : ℂ) • (1 : Matrix Unit Unit ℂ) := fun e ↦ by
    ext i j
    rw [coe_complexPhase]
    rcases Int.units_eq_one_or (phase hL e) with h | h <;> simp [h, charRep, hz₀]
  rw [FluxMatter.fermionicHamiltonian, FluxMatter.fermionicHamiltonian,
    KogutSusskind.conj_linkTranslation_fermionicHamiltonian _ hz]
  congr 1
  simp only [KogutSusskind.withPhases, FluxMatter.couplings]
  congr 1
  · funext p
    rw [holonomy_complexPhase]
    simp
  · funext e
    rcases e with e | e
    · simp [Lattice.Path.holonomy, coe_complexPhase]
    · simp only [Sum.elim_inr, Lattice.Path.holonomy, complexPhase_inv, mul_one, coe_complexPhase]

/-- **Compact QED with staggered fermions**: with electric energies `(g²/2) l²`, the
Hamiltonian with the phases `η_μ(x)` in the hopping terms and the plaquette terms
`-(1/2g²)(U_p + U_p†)` is unitarily equivalent to the Hamiltonian without phases and with the
plaquette terms `+(1/2g²)(U_p + U_p†)`. -/
theorem conj_compactQED (hL : 2 ∣ L) (g ε : ℝ) (m : (Fin d → ZMod L) → ℂ) :
    conjAlgEquiv ℂ ((FluxMatter.system (integerPairing Circle.toUnits) 1
        (integerPairing_one Circle.toUnits) (hypercubicTorus L d) s).linkTranslation
          fun e ↦ if phase hL e = 1 then 1 else Circle.exp Real.pi)
      (FluxMatter.fermionicHamiltonian (integerPairing Circle.toUnits) 1
        (integerPairing_one Circle.toUnits) (hypercubicTorus L d) s
        (PureFlux.withReverse _ (QuantumDouble.hypercubicPlaquettes L d))
        (fun _ ↦ ((1 / (2 * g ^ 2) : ℝ) : ℂ)) (fun _ l ↦ ((g ^ 2 / 2 : ℝ) : ℂ) * (l : ℂ) ^ 2) m
        (fun _ ↦ (ε : ℂ)) fun _ ↦ (ε : ℂ)) =
    FluxMatter.fermionicHamiltonian (integerPairing Circle.toUnits) 1
      (integerPairing_one Circle.toUnits) (hypercubicTorus L d) s
      (PureFlux.withReverse _ (QuantumDouble.hypercubicPlaquettes L d))
      (fun _ ↦ -((1 / (2 * g ^ 2) : ℝ) : ℂ)) (fun _ l ↦ ((g ^ 2 / 2 : ℝ) : ℂ) * (l : ℂ) ^ 2) m
      (fun e ↦ ((phase hL e : ℤ) : ℂ) * ε) fun e ↦ ((phase hL e : ℤ) : ℂ) * ε :=
  conj_fermionicHamiltonian _ _ _ s hL (Units.ext (by
    change ((Circle.exp Real.pi : Circle) : ℂ) = _
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp)) _ _ _ _ _

end GaugeTheory

end StaggeredPhases

end LGT
