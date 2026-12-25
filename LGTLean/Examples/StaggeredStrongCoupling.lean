/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredPhases
import LGTLean.Models.YangMills.Screening

/-!
# Example: `SU(N)` with staggered fermions, the gap and the screening of static quarks

The Kogut–Susskind Hamiltonian of `SU(N)` with one staggered fermion in the defining representation
on the hypercubic torus `(ℤ_L)^d` of even side,

  `H = (g²/2) Σ_e E_e² + m₀ Σ_x (-1)^x ψ†_x ψ_x - (1/(2g²)) Σ_p (Tr U_p + h.c.)
    + t Σ_{x,μ} η_μ(x) (ψ†_x U_{x,μ} ψ_{x+μ̂} + h.c.)`,

with `(-1)^x = (-1)^{Σ_μ x_μ}` and the phases `η_μ(x) = (-1)^{Σ_{ν<μ} x_ν}` of
`LGTLean/Examples/StaggeredPhases.lean` (`LGT.StaggeredSU.hamiltonian_eq`). The links are not
truncated.

* `LGT.StaggeredSU.hasGappedVacuum` — for `160 e N d max(1/(2g²), t) ≤ min((g²/2) C_F, m₀)`, with
  `C_F = (N² - 1)/(2N)`, a unique gauge-invariant ground state and a gap of at least
  `(4/5) min((g²/2) C_F, m₀)`, for every `L`: an instance of
  `LGT.YangMills.massGap_staggered_specialUnitary`.
* `LGT.StaggeredSU.staticEnergy_le` — for every `g² ≥ 0`, `m₀ ≥ 0` and `t ≥ 0`, the energy of a
  static quark and a static antiquark is at most `E₀ + 2 N (m₀ + 8 d t)`, at every distance and for
  every `L`: an instance of `LGT.YangMills.staticEnergy_specialUnitary_pair_le`.

Both can hold at once: the theory with a gap at strong coupling has no linear static potential.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

namespace LGT

namespace StaggeredSU

open RepFunctions YangMills GaugeSystem FermionFock StaggeredPhases

variable {L d : ℕ} [NeZero L] [LinearOrder (Fin d → ZMod L)] {n : Type*} [Fintype n]
  [LinearOrder n] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- The staggered mass `(-1)^x m₀`. -/
def mass (hL : 2 ∣ L) (m₀ : ℝ) (x : Fin d → ZMod L) : ℝ :=
  ((sgn (hypercubicParity hL x) : ℤ) : ℝ) * m₀

/-- The hopping amplitude `t η_μ(x)`. -/
def amplitude (hL : 2 ∣ L) (t : ℝ) (e : (Fin d → ZMod L) × Fin d) : ℂ :=
  ((phase hL e : ℤ) : ℂ) * t

omit [NeZero L] [LinearOrder (Fin d → ZMod L)] in
theorem abs_mass (hL : 2 ∣ L) {m₀ : ℝ} (hm : 0 ≤ m₀) (x : Fin d → ZMod L) :
    |mass hL m₀ x| = m₀ := by
  rw [mass, abs_mul, abs_of_nonneg hm]
  rcases Int.units_eq_one_or (sgn (hypercubicParity hL x)) with h | h <;> simp [h]

omit [NeZero L] [LinearOrder (Fin d → ZMod L)] in
theorem norm_amplitude (hL : 2 ∣ L) {t : ℝ} (ht : 0 ≤ t) (e : (Fin d → ZMod L) × Fin d) :
    ‖amplitude hL t e‖ = t := by
  rw [amplitude, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  rcases Int.units_eq_one_or (phase hL e) with h | h <;> simp [h]

/-- **The Hamiltonian of `SU(N)` with staggered fermions**, on the algebraic states. -/
abbrev hamiltonian (hT : IsColourBasis T) (hL : 2 ∣ L) (g2 m₀ t : ℝ) :
    Module.End ℂ ((⨂[ℂ] _ : Fin d → ZMod L, Fock n) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, Space (specialUnitaryHom n))) :=
  massiveHamiltonian (Λ := hypercubicTorus L d) hT (fun _ ↦ -((1 / (2 * g2) : ℝ) : ℂ))
    (hypercubicSquares L d) (amplitude hL t) (fun _ ↦ g2 / 2) (mass hL m₀)

/-- The gauge system: at every vertex the fermions `ψ_x` and at every link the functions on
`SU(N)`. -/
abbrev sites (n : Type*) [Fintype n] [LinearOrder n] (hL : 2 ∣ L) (m₀ : ℝ) :=
  system (hypercubicTorus L d) fun x ↦ massiveMatter (specialUnitaryHom n) (mass hL m₀ x)

/-- **The Hamiltonian written out.** -/
theorem hamiltonian_eq (hT : IsColourBasis T) (hL : 2 ∣ L) (g2 m₀ t : ℝ) :
    hamiltonian (d := d) hT hL g2 m₀ t =
      ∑ e, (sites n hL m₀).linkEmb e (((g2 / 2 : ℝ) : ℂ) • casimir T) +
      ∑ x, (sites n hL m₀).matterEmb x ((mass hL m₀ x : ℂ) • oneBody 1) +
      ∑ p, -((1 / (2 * g2) : ℝ) : ℂ) • ((sites n hL m₀).wilsonLoop (hypercubicSquares L d p).2 +
        (sites n hL m₀).wilsonLoop (hypercubicSquares L d p).2.reverse) +
      ∑ e, (((phase hL e : ℤ) : ℂ) * t) •
        ((sites n hL m₀).fermionHopping (fun _ ↦ parity) ((hypercubicTorus L d).linkPath e).2.2 +
          (sites n hL m₀).fermionHopping (fun _ ↦ parity)
            ((hypercubicTorus L d).linkPath e).2.2.reverse) := by
  have h1 : ∀ p, -((1 / (2 * g2) : ℝ) : ℂ) • ((sites n hL m₀).wilsonLoop
        (hypercubicSquares L d p).2 +
          (sites n hL m₀).wilsonLoop (hypercubicSquares L d p).2.reverse) =
      -((1 / (2 * g2) : ℝ) : ℂ) • (sites n hL m₀).wilsonLoop (hypercubicSquares L d p).2 +
        star (-((1 / (2 * g2) : ℝ) : ℂ)) •
          (sites n hL m₀).wilsonLoop (hypercubicSquares L d p).2.reverse := fun p ↦ by
    rw [star_neg, Complex.star_def, Complex.conj_ofReal, smul_add]
  have h2 : ∀ e, (((phase hL e : ℤ) : ℂ) * t) •
      ((sites n hL m₀).fermionHopping (fun _ ↦ parity) ((hypercubicTorus L d).linkPath e).2.2 +
        (sites n hL m₀).fermionHopping (fun _ ↦ parity)
          ((hypercubicTorus L d).linkPath e).2.2.reverse) =
      amplitude hL t e • (sites n hL m₀).fermionHopping (fun _ ↦ parity)
        ((hypercubicTorus L d).linkPath e).2.2 +
      star (amplitude hL t e) • (sites n hL m₀).fermionHopping (fun _ ↦ parity)
        ((hypercubicTorus L d).linkPath e).2.2.reverse := fun e ↦ by
    rw [smul_add, amplitude, star_mul', Complex.star_def, Complex.conj_ofReal, map_intCast]
  rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_congr rfl fun e _ ↦ h2 e,
    Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc, add_assoc]
  refine (Fintype.sum_sum_type _).trans (congrArg _ ((Fintype.sum_sum_type _).trans
    (congrArg _ ((Fintype.sum_sum_type _).trans ?_))))
  exact congr_arg₂ _ (Fintype.sum_sum_type _) (Fintype.sum_sum_type _)

variable (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]

/-- **The mass gap of `SU(N)` with staggered fermions at strong coupling**, `N ≥ 2`, `d ≥ 1`, on the
torus of every even side `L`. -/
theorem hasGappedVacuum [Fact (1 < L)] [Nontrivial n] (hT : IsColourBasis T) (hL : 2 ∣ L)
    (hd : 1 ≤ d) {g2 m₀ t : ℝ} (hg : 0 < g2) (hm₀ : 0 < m₀) (ht : 0 ≤ t)
    (hstrong : 160 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t ≤
      min (g2 / 2 * fundamentalCasimir n) m₀) :
    4 / 5 * min (g2 / 2 * fundamentalCasimir n) m₀ ≤ min (g2 / 2 * fundamentalCasimir n) m₀ -
        32 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t ∧
      HasGappedVacuum (H := hamiltonian (d := d) hT hL g2 m₀ t) (fun _ ↦ basis n) μ
        continuous_specialUnitaryHom (massiveHamiltonian_mem_physical hT _ _ _ _ _)
        (min (g2 / 2 * fundamentalCasimir n) m₀ -
          32 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t) :=
  massGap_staggered_specialUnitary hT hd μ hg hm₀ (fun x ↦ (abs_mass hL hm₀.le x).ge)
    (fun e ↦ (norm_amplitude hL ht e).le) hstrong

/-- **Static quarks are screened**: with staggered fermions of mass `m₀` and hopping amplitude `t`
the energy of a static quark at `x` and a static antiquark at `y` is at most
`E₀ + 2 N (m₀ + 8 d t)`, for all `x` and `y`, every even `L` and every `g²`. -/
theorem staticEnergy_le [Nonempty n] (hT : IsColourBasis T) (hL : 2 ∣ L) {g2 m₀ t : ℝ}
    (hg : 0 ≤ g2) (hm₀ : 0 ≤ m₀) (ht : 0 ≤ t) (x y : Fin d → ZMod L) :
    staticEnergy (Λ := hypercubicTorus L d) μ hT (fun _ ↦ g2 / 2)
        (fun _ ↦ -((1 / (2 * g2) : ℝ) : ℂ)) (hypercubicSquares L d) (mass hL m₀)
        (amplitude hL t) (pairColour x y) ≤
      minMaxValue (fun _ ↦ basis n) μ (hamiltonian (d := d) hT hL g2 m₀ t)
          (sites n hL m₀).physical 0 +
        2 * (Fintype.card n * (m₀ + 8 * d * t)) :=
  staticEnergy_specialUnitary_pair_le hT μ hg (fun x ↦ (abs_mass hL hm₀ x).le)
    (fun e ↦ (norm_amplitude hL ht e).le) x y

end StaggeredSU

end LGT

end
