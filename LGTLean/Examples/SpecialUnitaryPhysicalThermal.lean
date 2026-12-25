/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupPhysicalThermal
import LGTLean.Examples.TorusUnitCell

/-!
# The thermal area law for `SU(N)` with fermions on the torus, on the gauge-invariant states

Let `H = (g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.) +
Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 2`, on the torus
`(ℤ_L)^d` of any dimension `d`, with canonical fermions, without a cutoff of the electric field. The
masses and the hopping amplitudes have a period `ℓ` that divides `L`, as for staggered fermions with
`ℓ = 2`.

**The theorem** (`LGT.YangMills.exists_physicalThermalState_specialUnitary`). For every `g ≠ 0`,
every temperature and masses of either sign, zero included, the Gibbs state of `H` on the
gauge-invariant states exists and has finite entropy, and the mutual information between the region
of any set `A` of vertices and its complement is at most `C` times the number of plaquettes, hopping
terms and links across the cut. `C` depends on `N`, `d`, `ℓ`, `g`, the temperature and the bounds of
the masses and of the hopping amplitudes, **and not on `L` or `A`**. No property of the state and no
gap is assumed.

`C` grows as the temperature goes to zero, so this says nothing about ground states or confinement.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice

/-! ### The translations by the multiples of a period -/

/-- **The translations of the torus `(ℤ_L)^d` by the multiples of `ℓ`**, one for every unit cell. -/
def hypercubicCellVector {L d : ℕ} (ℓ : ℕ) (w : Fin d → Fin (L / ℓ)) : Fin d → ZMod L :=
  ℓ • fun i ↦ ((w i).val : ZMod L)

theorem injective_hypercubicCellVector {L d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Function.Injective (hypercubicCellVector (L := L) (d := d) ℓ) := fun w w' h ↦ by
  funext i
  refine injective_mul_cast (L := L) hℓ ?_
  have h1 := congrFun h i
  simpa [hypercubicCellVector, nsmul_eq_mul] using h1

/-- There are `ℓ^d` vertices in a unit cell. -/
theorem card_hypercubicTorus_eq_mul_card_cells {L d ℓ : ℕ} [NeZero L] (hℓ : ℓ ∣ L) :
    (Fintype.card (Fin d → ZMod L) : ℝ) =
      (ℓ : ℝ) ^ d * Fintype.card (Fin d → Fin (L / ℓ)) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  have h1 : (L : ℝ) = ℓ * (L / ℓ : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hℓ).symm
  push_cast
  conv_lhs => rw [h1]
  exact mul_pow _ _ _

/-- There are at most `d²` plaquettes and links for every vertex of the torus. -/
theorem card_hypercubicTorus_loops_le {L d : ℕ} [NeZero L] :
    (Fintype.card ((Fin d → ZMod L) × LatticePlane d ⊕ (Fin d → ZMod L) × Fin d) : ℝ) ≤
      (d : ℝ) ^ 2 * Fintype.card (Fin d → ZMod L) := by
  have h1 := Nat.mul_le_mul_left (Fintype.card (Fin d → ZMod L)) (card_latticePlane_add_le d)
  rw [Fintype.card_sum, Fintype.card_prod (Fin d → ZMod L) (LatticePlane d),
    Fintype.card_prod (Fin d → ZMod L) (Fin d), Fintype.card_fin, ← mul_add, mul_comm ((d : ℝ) ^ 2)]
  exact_mod_cast h1

/-! ### The theorem -/

variable {n : Type} [Fintype n] [LinearOrder n] [Nontrivial n]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **The thermal area law for `SU(N)` with fermions on the torus `(ℤ_L)^d`, on the gauge-invariant
states**, for every `N ≥ 2`, at every coupling, mass and temperature and without a cutoff. There is
an orthonormal basis of eigenvectors of the electric energy of a link with the following property.
For every `g ≠ 0`, `β₀ > 0`, all bounds `m₀` of the masses and `t₀` of the hopping amplitudes, every
dimension `d` and every period `ℓ` there is `C ≥ 0` such that, for every `L` that is a multiple of
`ℓ`, every order `r` of the vertices, and all masses `|m_v| ≤ m₀` and amplitudes `|t_e| ≤ t₀` with
the period `ℓ`, the Gibbs state of `H` on the gauge-invariant states exists, has finite entropy, and
satisfies `S(ρ_A) + S(ρ_{Aᶜ}) - S(ρ) ≤ C (|∂A| + |F_A|)` for every set `A` of vertices
(`LGT.YangMills.IsPhysicalThermalState`), `∂A` the plaquettes and hopping terms and `F_A` the links
across the cut. -/
theorem exists_physicalThermalState_specialUnitary (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {g β₀ m₀ t₀ : ℝ}, g ≠ 0 → 0 < β₀ → 0 ≤ m₀ → ∀ d ℓ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {L : ℕ} [NeZero L] {m : (Fin d → ZMod L) → ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ},
          ℓ ∣ L → (∀ v, |m v| ≤ m₀) → (∀ e, ‖t e‖ ≤ t₀) → (∀ w v, m (v + ℓ • w) = m v) →
          (∀ w v i, t (v + ℓ • w, i) = t (v, i)) → ∀ r : (Fin d → ZMod L) ↪ ℕ,
          ∃ (η : Type) (ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L))
            (κ × Finset n)) (lam p : η → ℝ) (z : ℝ),
            IsPhysicalThermalState b (FermionFock.basis n) ev o ∅ (hypercubicTorus L d)
              (fun v ↦ holeMatter (specialUnitaryHom n) (m v)) (fun v ↦ holeParity n (m v)) r
              (hypercubicPlaquettes L d) (fun _ ↦ g ^ 2 / 2) (fun v s ↦ |m v| * s.card)
              (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t β₀ C ψ lam p z := by
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT
    (hasLinkGap_specialUnitary hT)
  refine ⟨κ, b, ev, o, hb, fun {g β₀ m₀ t₀} hg hβ₀ hm₀ d ℓ ↦ ?_⟩
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  obtain ⟨C, hC, H⟩ := hb.exists_physicalThermalState (B := max (1 / (2 * g ^ 2)) t₀)
    (M₁ := m₀ * Fintype.card n) hT fundamentalCasimir_pos hf.unitary (FermionFock.basis n) ∅ hg2
    (le_max_of_le_left (by positivity)) hβ₀ ((ℓ : ℝ) ^ d) ((d : ℝ) ^ 2)
  refine ⟨C, hC, fun {L _ m t} hℓ hm ht hmp htp r ↦ ?_⟩
  have hℓ1 : 1 ≤ ℓ := Nat.pos_of_dvd_of_pos hℓ (NeZero.pos L)
  have hms : ∀ (w : Fin d → Fin (L / ℓ)) v, m (Equiv.addRight (hypercubicCellVector ℓ w) v) = m v :=
    fun w v ↦ hmp _ v
  exact H (W := Fin d → Fin (L / ℓ)) (a₁ := g ^ 2 / 2) (χ := fun _ ↦ FermionFock.basis n ∅)
    (isFermionMatter_hole specialUnitaryHom_mem_unitaryGroup m)
    { le_electric := fun _ ↦ le_rfl
      electric_le := fun _ ↦ le_rfl
      plaquette_le := fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _)
      hopping_le := fun e ↦ (ht e).trans (le_max_right _ _)
      mass_le := fun v s ↦ by
        rw [abs_mul, abs_abs, Nat.abs_cast]
        exact mul_le_mul (hm v) (by exact_mod_cast Finset.card_le_univ s) (Nat.cast_nonneg _) hm₀
      unitary := fun v ↦ isUnitaryMatter_hole specialUnitaryHom_mem_unitaryGroup (m v)
      mass_invariant := fun v g ↦ commute_mass_hole (m v) g }
    (fun v s ↦ by positivity) (fun _ ↦ (FermionFock.basis n).ne_zero ∅)
    (fun v g ↦ charge_vacuum_hole (m v) g)
    (fun w ↦ isLatticeSymmetry_hypercubicTorus (hypercubicCellVector ℓ w))
    (fun w v ↦ by rw [hms]) (fun w v ↦ by rw [hms]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun w e ↦ htp _ e.1 e.2) (fun w v ↦ by rw [hms])
    (fun e w w' h0 ↦ injective_hypercubicCellVector hℓ1 (add_left_cancel (congrArg Prod.fst h0)))
    (card_hypercubicTorus_eq_mul_card_cells hℓ).le card_hypercubicTorus_loops_le r

end YangMills

end LGT

end
