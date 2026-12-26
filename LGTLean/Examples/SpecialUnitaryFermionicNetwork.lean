/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GraphFermionNetwork
import LGTLean.Examples.StaggeredFlavours

/-!
# Fermionic tensor networks for `SU(N)` with staggered quarks at any temperature

Let `H` be the Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 2`, on the torus `(ℤ_L)^d` of any
dimension `d ≥ 1`, without a cutoff of the electric field, with the flavours `f ∈ F` of canonical
fermions in the fundamental representation:

`H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_v Σ_f m_{vf} ψ†_{vf} ψ_{vf} + Σ_e Σ_f (t_e ψ†_{xf} U_e ψ_{yf} + h.c.)`.

* `LGT.YangMills.exists_fermionic_thermal_network_flavours`: for all bounded masses `m_{vf}` of any
  sign and all bounded amplitudes `t_e`, at every coupling `g ≠ 0` and every temperature, the Gibbs
  state on the gauge-invariant states exists, and it is within `ε` in trace norm of a
  gauge-invariant fermionic tensor network with quasi-polynomial bond dimension. No period of the
  masses and amplitudes is needed, so that the signs of antiperiodic boundary conditions are
  allowed. * `LGT.YangMills.exists_fermionic_thermal_network_staggered`: staggered masses with
  chemical potentials, `m_{vf} = (-1)^v M_f - μ_f`, for even `L`. For `N = 3`, `d = 3` this is QCD
  on a spatial lattice with staggered quarks of any masses, zero included.

The flavours enter as in `LGTLean/Examples/StaggeredFlavours.lean`: the group acts by `D ⊗ 1`, and
the couplings in the statements are `N_f g²/2` and `-1/(2 g² N_f)`, `N_f = |F|`, because the
electric energy `ev` and the trace are taken in this representation.

The bound grows with the inverse temperature, and nothing is said about ground states. That the
network can be contracted efficiently is not claimed.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.LocalCutoff LGT.PositionParity
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice GaugeSystem

/-- **The torus of any dimension is connected.** -/
theorem nonempty_path_hypercubicTorus {L d : ℕ} [NeZero L] (x y : Fin d → ZMod L) :
    Nonempty ((hypercubicTorus L d).Path x y) := by
  have key : ∀ z : Fin d → ZMod L, ∀ x, Nonempty ((hypercubicTorus L d).Path x (x + z)) := by
    have hadd : ∀ z z' : Fin d → ZMod L, (∀ x, Nonempty ((hypercubicTorus L d).Path x (x + z))) →
        (∀ x, Nonempty ((hypercubicTorus L d).Path x (x + z'))) →
          ∀ x, Nonempty ((hypercubicTorus L d).Path x (x + (z + z'))) := fun z z' h h' x ↦ by
      obtain ⟨p⟩ := h x
      obtain ⟨p'⟩ := h' (x + z)
      rw [← add_assoc]
      exact ⟨p.append p'⟩
    have h0 : ∀ x, Nonempty ((hypercubicTorus L d).Path x (x + 0)) := fun x ↦ by
      rw [add_zero]; exact ⟨.nil x⟩
    have h1 : ∀ (i : Fin d) (k : ℕ),
        ∀ x, Nonempty ((hypercubicTorus L d).Path x (x + k • Pi.single i 1)) := fun i k ↦ by
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        rw [succ_nsmul]
        exact hadd _ _ ih fun x ↦ ⟨.forward (x, i) (.nil _)⟩
    intro z
    have h2 : z = ∑ i, (z i).val • (Pi.single i 1 : Fin d → ZMod L) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_apply, Ne.symm hi]
      · simp
    rw [h2]
    exact Finset.sum_induction _
      (fun z ↦ ∀ x, Nonempty ((hypercubicTorus L d).Path x (x + z))) hadd h0 fun i _ ↦ h1 i _
  have h3 := key (y - x) x
  rwa [add_sub_cancel] at h3

variable {n F : Type} [Fintype n] [LinearOrder n] [Nontrivial n] [Fintype F] [LinearOrder F]
  [Nonempty F] (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **Fermionic tensor networks for the thermal states of `SU(N)` with flavours of fermions** on the
torus `(ℤ_L)^d` of any dimension `d ≥ 1`, at every coupling and temperature and without a cutoff of
the electric field. Let `n` be the set of colours, `N = |n| ≥ 2`, and `F` the set of flavours. There
is an orthonormal basis `b` of the states of a link, of eigenvectors of the electric energy, with
the following property. For every `g ≠ 0`, all bounds `t₀` and `m₁ ≥ 0` and every dimension `d`
there is `C` such that for every `L ≥ 2`, all amplitudes `|t_e| ≤ t₀` and masses `|m_{vf}| ≤ m₁`,
every order `r` of the vertices in the Jordan–Wigner transformation and every `β₀ > 0`:

* the Gibbs state of `H` on the gauge-invariant states exists;
* for every `0 < ε ≤ 1` there is a gauge-invariant density matrix within `ε` of it in trace norm
  that is a fermionic tensor network (`LGT.YangMills.HasFermionicNetwork`) with bond dimensions at
  most `exp (C (1 + β₀) log² (K (1 + β₀ + 1/β₀)/ε))`, `K` the number of the vertices and plaquettes
  and twice that of the links.

`x₀` is the last vertex in the order `r`. -/
theorem exists_fermionic_thermal_network_flavours (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (flavourHom F (specialUnitaryHom n)))) (ev : κ → ℝ)
      (o : κ) (_ : IsLinkBasis μ (continuous_flavourHom continuous_specialUnitaryHom)
        (flavourHom_mem_unitaryGroup specialUnitaryHom_mem_unitaryGroup) (flavourColour F T) b ev o
        (fundamentalCasimir n / Fintype.card F)),
      ∀ {g : ℝ}, g ≠ 0 → ∀ (t₀ : ℝ) {m₁ : ℝ}, 0 ≤ m₁ → ∀ {d : ℕ}, 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
        ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {t : (Fin d → ZMod L) × Fin d → ℂ}
          {m : (Fin d → ZMod L) → F → ℝ}, (∀ e, ‖t e‖ ≤ t₀) → (∀ v f, |m v f| ≤ m₁) →
        ∀ (r : (Fin d → ZMod L) ↪ ℕ) {β₀ : ℝ}, 0 < β₀ → ∃ (η : Type)
          (ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L))
            (κ × Finset (n ×ₗ F))) (lam p : η → ℝ) (z : ℝ),
          IsFermionGibbsState b (FermionFock.basis (n ×ₗ F)) ev o ∅ (hypercubicTorus L d)
            (fun _ ↦ FermionFock.matter (flavourHom F (specialUnitaryHom n)))
            (fun _ ↦ FermionFock.parity) r (hypercubicPlaquettes L d)
            (fun _ ↦ Fintype.card F * (g ^ 2 / 2)) (fun v s ↦ FermionFock.flavourMass (m v) s)
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))) t β₀ ψ lam p z ∧
          ∀ x₀, (∀ x, r x ≤ r x₀) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            letI := rankOrder r
            HasFermionicApproximation (hypercubicTorus L d)
              (fun _ (s : Finset (n ×ₗ F)) ↦ (-1) ^ s.card) x₀
              (physicalSymmetries b (FermionFock.basis (n ×ₗ F)) (hypercubicTorus L d)
                (fun _ ↦ FermionFock.matter (flavourHom F (specialUnitaryHom n))) o ∅) ψ p ε
              (Real.exp (C * (1 + β₀) * Real.log ((Fintype.card (Fin d → ZMod L) +
                2 * Fintype.card ((Fin d → ZMod L) × Fin d) +
                Fintype.card ((Fin d → ZMod L) × LatticePlane d)) *
                  (1 + β₀ + 1 / β₀) / ε) ^ 2)) := by
  have hU := flavourHom_mem_unitaryGroup (F := F) (specialUnitaryHom_mem_unitaryGroup (n := n))
  have hT' := hT.flavourColour (F := F)
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    (continuous_flavourHom (F := F) continuous_specialUnitaryHom) hU hT'
    (hasLinkGap_specialUnitary hT).flavourColour
  refine ⟨κ, b, ev, o, hb, fun {g} hg t₀ {m₁} hm₁ {d} hd ↦ ?_⟩
  have hg2 : 0 < Fintype.card F * (g ^ 2 / 2) :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (by positivity)
  have hc : 0 < fundamentalCasimir n / Fintype.card F :=
    div_pos fundamentalCasimir_pos (Nat.cast_pos.2 Fintype.card_pos)
  obtain ⟨C, hC, H⟩ := hb.exists_fermionic_thermal_network (B := max (1 / (2 * g ^ 2)) t₀)
    (M₁ := m₁ * Fintype.card (n ×ₗ F) + |0|) hT' hc (FermionFock.basis (n ×ₗ F)) ∅ (4 * d ^ 2) hg2
    (le_max_of_le_left (by positivity))
  refine ⟨C, hC, fun {L _} hL {t m} ht hm r {β₀} hβ₀ ↦ ?_⟩
  have hbd := isBoundedLatticeMatter_flavours (F := F) (V := Fin d → ZMod L)
    (D := specialUnitaryHom n) specialUnitaryHom_mem_unitaryGroup
    (a := fun _ : (Fin d → ZMod L) × Fin d ↦ Fintype.card F * (g ^ 2 / 2))
    (β := fun _ : (Fin d → ZMod L) × LatticePlane d ↦
      -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))) (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ (norm_magnetic_coupling_flavours F g).trans (le_max_left _ t₀))
    (fun e ↦ (ht e).trans (le_max_right _ _)) hm₁ hm 0
  simp only [add_zero] at hbd
  have hF := isFermionMatter_fock_lattice (V := Fin d → ZMod L) hU
  have hχ : ∀ (_ : Fin d → ZMod L) (g : specialUnitaryGroup n ℂ),
      ((FermionFock.matter (flavourHom F (specialUnitaryHom n))).charge g).val
        (FermionFock.basis (n ×ₗ F) ∅) = FermionFock.basis (n ×ₗ F) ∅ := fun _ g ↦ by
    rw [FermionFock.basis_empty]
    exact FermionFock.secondQ_vacuum _
  obtain ⟨η, ψ, lam, p, z, hψ⟩ := hb.exists_isFermionGibbsState
    (pl := hypercubicPlaquettes L d) (Λ := hypercubicTorus L d) (μ₀ := ∅) hT' hc hf.unitary hg2 hbd
    hF (χ := fun _ ↦ FermionFock.basis (n ×ₗ F) ∅) (fun _ ↦ (FermionFock.basis _).ne_zero _) hχ r
    hβ₀
  exact ⟨η, ψ, lam, p, z, hψ, fun x₀ hx₀ ε hε hε1 ↦ H nonempty_path_hypercubicTorus
    (fun x ↦ ⟨(x, ⟨0, hd⟩), .inl rfl⟩) (MatterLattice.isSquareLattice_hypercubicTorus hL) hbd hF
    (χ := fun _ ↦ FermionFock.basis (n ×ₗ F) ∅) (fun _ ↦ (FermionFock.basis _).ne_zero _) hχ
    card_termRegion_hypercubicTorus_le hx₀ hβ₀ hψ ε hε hε1⟩

/-- **Fermionic tensor networks for the thermal states of `SU(N)` with staggered quarks and chemical
potentials**, on the torus `(ℤ_L)^d` of any dimension `d ≥ 1`, `L` even. This is
`LGT.YangMills.exists_fermionic_thermal_network_flavours` for the masses `(-1)^v M_f - μ_f`,
`(-1)^v = (-1)^{v_1 + … + v_d}`, with the staggered masses `|M_f| ≤ m₀` and the chemical potentials
`|μ_f| ≤ μ₁`, `μ_f` being `ν f` below. The Gibbs state is the grand canonical one. The bound of the
bond dimension does not depend on the masses and the chemical potentials within these bounds;
`M_f = 0` is allowed. -/
theorem exists_fermionic_thermal_network_staggered (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (flavourHom F (specialUnitaryHom n)))) (ev : κ → ℝ)
      (o : κ) (_ : IsLinkBasis μ (continuous_flavourHom continuous_specialUnitaryHom)
        (flavourHom_mem_unitaryGroup specialUnitaryHom_mem_unitaryGroup) (flavourColour F T) b ev o
        (fundamentalCasimir n / Fintype.card F)),
      ∀ {g : ℝ}, g ≠ 0 → ∀ (t₀ : ℝ) {m₀ μ₁ : ℝ}, 0 ≤ m₀ → 0 ≤ μ₁ → ∀ {d : ℕ}, 1 ≤ d →
        ∃ C : ℝ, 0 ≤ C ∧
        ∀ {L : ℕ} [NeZero L] (hL : 2 ∣ L), ∀ {t : (Fin d → ZMod L) × Fin d → ℂ}
          {M ν : F → ℝ}, (∀ e, ‖t e‖ ≤ t₀) → (∀ f, |M f| ≤ m₀) → (∀ f, |ν f| ≤ μ₁) →
        ∀ (r : (Fin d → ZMod L) ↪ ℕ) {β₀ : ℝ}, 0 < β₀ → ∃ (η : Type)
          (ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L))
            (κ × Finset (n ×ₗ F))) (lam p : η → ℝ) (z : ℝ),
          IsFermionGibbsState b (FermionFock.basis (n ×ₗ F)) ev o ∅ (hypercubicTorus L d)
            (fun _ ↦ FermionFock.matter (flavourHom F (specialUnitaryHom n)))
            (fun _ ↦ FermionFock.parity) r (hypercubicPlaquettes L d)
            (fun _ ↦ Fintype.card F * (g ^ 2 / 2))
            (fun v s ↦ FermionFock.flavourMass (staggeredMass M ν (hypercubicParity hL v)) s)
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))) t β₀ ψ lam p z ∧
          ∀ x₀, (∀ x, r x ≤ r x₀) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            letI := rankOrder r
            HasFermionicApproximation (hypercubicTorus L d)
              (fun _ (s : Finset (n ×ₗ F)) ↦ (-1) ^ s.card) x₀
              (physicalSymmetries b (FermionFock.basis (n ×ₗ F)) (hypercubicTorus L d)
                (fun _ ↦ FermionFock.matter (flavourHom F (specialUnitaryHom n))) o ∅) ψ p ε
              (Real.exp (C * (1 + β₀) * Real.log ((Fintype.card (Fin d → ZMod L) +
                2 * Fintype.card ((Fin d → ZMod L) × Fin d) +
                Fintype.card ((Fin d → ZMod L) × LatticePlane d)) *
                  (1 + β₀ + 1 / β₀) / ε) ^ 2)) := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_fermionic_thermal_network_flavours (F := F) μ hT
  refine ⟨κ, b, ev, o, hb, fun {g} hg t₀ {m₀ μ₁} hm₀ hμ₁ {d} hd ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := H hg t₀ (add_nonneg hm₀ hμ₁) hd
  exact ⟨C, hC, fun {L _} hL {t M ν} ht hM hν r {β₀} hβ₀ ↦
    h (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL) ht
      (fun v f ↦ abs_staggeredMass_le hM hν _ f) r hβ₀⟩

end YangMills

end LGT

end
