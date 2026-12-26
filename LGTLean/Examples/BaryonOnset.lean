/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkStringBreaking
import LGTLean.Models.YangMills.BaryonOnset

/-!
# The onset of quark matter in `SU(N)` at strong coupling

Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 2`, with quarks in the defining representation and a
staggered mass `± M` on the hypercubic torus with the vertices `V`, `|V| = L^d`, `d ≥ 1`, without
truncation of the links; `σ = a C_F`, and the couplings of the plaquettes and of the hopping terms
are at most `θ`. Let `δ = 160 e N d θ`, with `0 < δ < M` and `δ ≤ σ`. Let `E(N₀)` be the lowest
energy of the gauge-invariant states with `N₀` quarks, and `E₀` that of all of them. The half filled
lattice has `N |V|/2` quarks.

* `E(N₀) ≥ E₀ + (M - δ) |N₀ - N |V|/2|` (`LGT.YangMills.add_mul_abs_le_quarkEnergy`): a chemical
  potential `|μ| < M - δ` does not change the ground state.
* `E(N |V|) ≤ E₀ + (M + δ) N |V|/2` (`LGT.YangMills.quarkEnergy_filled_le`), for the completely
  filled lattice.
* For `|μ| ≤ M - δ` the Hamiltonian `H - μ 𝒩` has a unique ground state, which is gauge invariant,
  and a gap of at least `(4/5) min(σ, M - |μ|)` (`LGT.YangMills.hasGappedVacuum_chemicalPotential`);
  for `μ ≥ M + δ` the same with `min(σ, μ - M)`
  (`LGT.YangMills.hasGappedVacuum_chemicalPotential_filled`).

So the least energy per additional quark lies between `M - δ` and `M + δ`. The constants do not
depend on `L`. What happens for `|μ - M| < δ` is not decided here: whether the density jumps, or
passes through intermediate values. The lattice spacing is fixed; nothing is claimed about the
continuum theory.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

universe u

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem StaticColour FermionFock

/-! ### The numbers of quarks of the product states -/

section Count

variable {L d : ℕ} [NeZero L] {n : Type u} [Fintype n] [LinearOrder n] {M : ℝ}
  {m : (Fin d → ZMod L) → ℝ}

theorem vacuumNumber_eq_mul {V : Type*} [Fintype V] (m : V → ℝ) :
    vacuumNumber n m = Fintype.card n * #{v | m v < 0} := by
  classical
  rw [vacuumNumber, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [massiveVacuum]
  split_ifs <;> simp

/-- **Half filling**: the ground state for a staggered mass has `N |V|/2` quarks. -/
theorem IsStaggeredMass.two_mul_vacuumNumber (h : IsStaggeredMass L d M m) (hM : 0 < M)
    (hd : 1 ≤ d) : 2 * vacuumNumber n m = Fintype.card n * Fintype.card (Fin d → ZMod L) := by
  classical
  have hne : ∀ x, m x ≠ 0 := fun x h0 ↦ by
    have := h.abs_eq x
    rw [h0, abs_zero] at this
    exact hM.ne this
  have hneg : ∀ x, m (x + Pi.single ⟨0, hd⟩ 1) = -m x := fun x ↦ h.neg (x, ⟨0, hd⟩)
  have h1 : #{x | m x < 0} = #{x | ¬m x < 0} := by
    refine Finset.card_bij (fun x _ ↦ x + Pi.single ⟨0, hd⟩ 1) (fun x hx ↦ ?_)
      (fun x _ y _ hxy ↦ add_right_cancel hxy) fun y hy ↦ ⟨y - Pi.single ⟨0, hd⟩ 1, ?_, by simp⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hneg]
      linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have h2 := hneg (y - Pi.single ⟨0, hd⟩ 1)
      rw [sub_add_cancel] at h2
      have h3 := lt_of_le_of_ne (not_lt.1 hy) (hne y).symm
      linarith
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d → ZMod L)))
    fun x ↦ m x < 0
  rw [vacuumNumber_eq_mul, ← Finset.card_univ (α := Fin d → ZMod L), ← h2, ← h1]
  ring

end Count

/-! ### `SU(N)` on the torus -/

section SpecialUnitary

variable {L d : ℕ} [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)] {n : Type u} [Fintype n]
  [LinearOrder n] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial n]
  {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {a₀ M θ s : ℝ} {m : (Fin d → ZMod L) → ℝ}
  {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
  {t : (Fin d → ZMod L) × Fin d → ℂ}

variable (a₀ m β t) in
/-- **The lowest energy with `N₀` quarks**, on the gauge-invariant states. -/
def quarkEnergy (N₀ : ℕ) : ℝ :=
  minMaxValue (fun _ ↦ basis n) μ
    (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t (fun _ ↦ a₀) m)
    (numberSector (specialUnitaryHom n) (hypercubicTorus L d) m N₀) 0

/-- The couplings are weak for all masses that are large compared with them. -/
theorem isWeaklyCoupled_torus (hd : 1 ≤ d) (hθ : 0 < θ)
    (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
    (hσ : 160 * Real.exp 1 * Fintype.card n * d * θ ≤ a₀ * fundamentalCasimir n)
    (hm : ∀ x, 160 * Real.exp 1 * Fintype.card n * d * θ ≤ |m x|) :
    IsWeaklyCoupled (massiveCouplings (hypercubicTorus L d) hT (fun _ ↦ a₀) β
      (hypercubicSquares L d) m t) T (fun _ ↦ basis n) (fun _ ↦ parity)
      (fun x ↦ massiveVacuum n (m x)) (fun _ s ↦ (-1) ^ s.card) (fun x s ↦ m x * s.card)
      (fun _ ↦ a₀) (fundamentalCasimir n) (160 * Real.exp 1 * Fintype.card n * d * θ)
      (Fintype.card n * θ) 4 (2 * (2 * d)) := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine isWeaklyCoupled_massive (q := 2 * (d - 1)) (hasLinkGap_specialUnitary hT) (by positivity)
    (fun _ ↦ hσ) hm (by positivity) (fun p ↦ mul_le_mul_of_nonneg_left (hβ p) hN.le)
    (fun e ↦ mul_le_mul_of_nonneg_left (ht e) hN.le) (fun p ↦ ?_) (fun e ↦ ?_) (fun x ↦ ?_)
    (by omega) (le_of_eq ?_)
  · simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  · convert card_filter_mem_links_hypercubicSquares_le e
  · convert card_filter_incident_hypercubicTorus_le x
  · push_cast
    ring

variable (hd : 1 ≤ d) (hθ : 0 < θ) (hm : IsStaggeredMass L d M m)
  (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
  (hσ : 160 * Real.exp 1 * Fintype.card n * d * θ ≤ a₀ * fundamentalCasimir n)
  (hM : 160 * Real.exp 1 * Fintype.card n * d * θ < M)

include hd hθ hm hβ ht hσ hM

/-- **The energy of additional quarks or holes**: at least `M - δ` for each, `δ = 160 e N d θ`. -/
theorem add_mul_abs_le_quarkEnergy {N₀ : ℕ}
    (hne : numberSector (specialUnitaryHom n) (hypercubicTorus L d) m N₀ ≠ ⊥) :
    minMaxValue (fun _ ↦ basis n) μ
          (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
            (fun _ ↦ a₀) m)
          (system (hypercubicTorus L d) fun x ↦ massiveMatter (specialUnitaryHom n) (m x)).physical
            0 +
        (M - 160 * Real.exp 1 * Fintype.card n * d * θ) *
          |(N₀ : ℝ) - Fintype.card n * Fintype.card (Fin d → ZMod L) / 2| ≤
      quarkEnergy hT μ a₀ m β t N₀ := by
  set δ := 160 * Real.exp 1 * Fintype.card n * d * θ with hδ
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ0 : 0 < δ := by positivity
  have hdet : ∀ g, (specialUnitaryHom n g).det = 1 := fun g ↦
    (mem_specialUnitaryGroup_iff.1 g.property).2
  have hK := isWeaklyCoupled_torus hT hd hθ hβ ht hσ fun x ↦ (hm.abs_eq x).symm ▸ hM.le
  obtain ⟨κ, b, ev, o, h1, h2, h3, h4, h5⟩ := exists_vacuum_eigenbasis.{u} μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup (hasLinkGap_specialUnitary hT)
    hT
  have hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n) := ⟨h1, h2, h4, h3, h5,
    finite_setOf_casimir_le continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT h2⟩
  have hhalf : (vacuumNumber n m : ℝ) = Fintype.card n * Fintype.card (Fin d → ZMod L) / 2 := by
    have h6 : (2 * vacuumNumber n m : ℝ) = Fintype.card n * Fintype.card (Fin d → ZMod L) := by
      exact_mod_cast hm.two_mul_vacuumNumber (n := n) (hδ0.trans hM) hd
    linarith
  -- a chemical potential below the threshold
  have key : ∀ s : ℝ, |s| = M - δ → ∀ Ψ ∈
      numberSector (specialUnitaryHom n) (hypercubicTorus L d) m N₀, _ := fun s hs Ψ hΨ ↦ by
    have hsign : ∀ x, m x - s < 0 ↔ m x < 0 := fun x ↦ by
      have h6 := hm.abs_eq x
      rcases abs_cases (m x) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
        rcases abs_cases s with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;> constructor <;> intro <;> linarith
    have hms : ∀ x, δ ≤ |m x - s| := fun x ↦ by
      have h6 := abs_sub_abs_le_abs_sub (m x) s
      rw [hm.abs_eq, hs] at h6
      linarith
    have hK' := isWeaklyCoupled_torus hT hd hθ hβ ht hσ hms
    exact add_mul_le_re_of_mem_numberSector (N₀ := N₀) hdet hb hK hK' hb (by
      simp only [vacuumNumber, massiveVacuum, hsign]) hΨ
  rw [quarkEnergy, (hK.minMaxValue_gap μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT).1, minMaxValue, minMaxValue,
    rayleighBounds_eq _ μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup h1,
    rayleighBounds_eq _ μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup h1]
  obtain ⟨Φ₀, hΦ₀, hΦ₀0⟩ := (Submodule.ne_bot_iff _).1 hne
  refine le_csInf (minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 hΦ₀)
    (finrank_span_singleton hΦ₀0)) fun e he ↦ le_of_mem_minMaxBoundsOn (fun Φ hΦ ↦ ?_) he
  rw [← hhalf]
  rcases abs_cases ((N₀ : ℝ) - vacuumNumber n m) with ⟨h6, -⟩ | ⟨h6, -⟩
  · rw [h6]
    exact key (M - δ) (abs_of_pos (by linarith)) Φ hΦ
  · rw [h6, mul_neg, ← neg_mul]
    exact key (-(M - δ)) (by rw [abs_neg, abs_of_pos (by linarith)]) Φ hΦ

/-- **The energy of the completely filled lattice**: at most `M + δ` for each additional quark. -/
theorem quarkEnergy_filled_le :
    numberSector (specialUnitaryHom n) (hypercubicTorus L d) m
        (Fintype.card n * Fintype.card (Fin d → ZMod L)) ≠ ⊥ ∧
    quarkEnergy hT μ a₀ m β t (Fintype.card n * Fintype.card (Fin d → ZMod L)) ≤
      minMaxValue (fun _ ↦ basis n) μ
          (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
            (fun _ ↦ a₀) m)
          (system (hypercubicTorus L d) fun x ↦ massiveMatter (specialUnitaryHom n) (m x)).physical
            0 +
        (M + 160 * Real.exp 1 * Fintype.card n * d * θ) *
          (Fintype.card n * Fintype.card (Fin d → ZMod L) / 2) := by
  set δ := 160 * Real.exp 1 * Fintype.card n * d * θ with hδ
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ0 : 0 < δ := by positivity
  have hdet : ∀ g, (specialUnitaryHom n g).det = 1 := fun g ↦
    (mem_specialUnitaryGroup_iff.1 g.property).2
  have hK := isWeaklyCoupled_torus hT hd hθ hβ ht hσ fun x ↦ (hm.abs_eq x).symm ▸ hM.le
  have hle : ∀ x, m x - (M + δ) ≤ -δ := fun x ↦ by
    have := le_abs_self (m x)
    rw [hm.abs_eq] at this
    linarith
  have hK' := isWeaklyCoupled_torus (m := fun x ↦ m x - (M + δ)) hT hd hθ hβ ht hσ fun x ↦ by
    have := neg_le_abs (m x - (M + δ))
    linarith [hle x]
  obtain ⟨κ, b, ev, o, h1, h2, h3, h4, h5⟩ := exists_vacuum_eigenbasis.{u} μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup (hasLinkGap_specialUnitary hT)
    hT
  have hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n) := ⟨h1, h2, h4, h3, h5,
    finite_setOf_casimir_le continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT h2⟩
  have hhalf : (2 * vacuumNumber n m : ℝ) = Fintype.card n * Fintype.card (Fin d → ZMod L) := by
    exact_mod_cast hm.two_mul_vacuumNumber (n := n) (hδ0.trans hM) hd
  have hfull : (vacuumNumber n fun x ↦ m x - (M + δ)) =
      Fintype.card n * Fintype.card (Fin d → ZMod L) := by
    rw [vacuumNumber_eq_mul, Finset.filter_true_of_mem fun x _ ↦ by linarith [hle x],
      Finset.card_univ]
  obtain ⟨h6, h7⟩ := minMaxValueOn_numberSector_le hdet hb hK hK' hb
  rw [hfull] at h6 h7
  refine ⟨h6, ?_⟩
  rw [quarkEnergy, (hK.minMaxValue_gap μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT).1, minMaxValue, minMaxValue,
    rayleighBounds_eq _ μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup h1,
    rayleighBounds_eq _ μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup h1]
  refine h7.trans (le_of_eq (congrArg₂ (· + ·) rfl ?_))
  push_cast
  rw [← hhalf, mul_div_cancel_left₀ _ two_ne_zero]
  ring

omit hm hM in
/-- The gap for masses `m - s` that are at least `δ` in absolute value. -/
theorem hasGappedVacuum_sub {Δ : ℝ} (hΔσ : Δ ≤ a₀ * fundamentalCasimir n)
    (hΔ : 160 * Real.exp 1 * Fintype.card n * d * θ ≤ Δ) (hs : ∀ x, Δ ≤ |m x - s|) :
    4 / 5 * Δ ≤ Δ - 32 * Real.exp 1 * Fintype.card n * d * θ ∧
    HasGappedVacuum (fun _ : Fin d → ZMod L ↦ basis n) μ continuous_specialUnitaryHom
      (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
        (fun _ ↦ a₀) fun x ↦ m x - s) (Δ - 32 * Real.exp 1 * Fintype.card n * d * θ) := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ0 : 0 < 160 * Real.exp 1 * Fintype.card n * d * θ := by positivity
  have h := massGap_massiveFermions (Λ := hypercubicTorus L d) (q := 2 * (d - 1)) (z := 2 * d) hT β
    (hypercubicSquares L d) t μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
    (hasLinkGap_specialUnitary hT) (hδ0.trans_le hΔ) (a := fun _ ↦ a₀) (fun _ ↦ hΔσ)
    (m := fun x ↦ m x - s) hs (by positivity : 0 ≤ Fintype.card n * θ)
    (fun p ↦ mul_le_mul_of_nonneg_left (hβ p) hN.le)
    (fun e ↦ mul_le_mul_of_nonneg_left (ht e) hN.le)
    (fun p ↦ by simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length])
    (fun e ↦ by convert card_filter_mem_links_hypercubicSquares_le e)
    (fun x ↦ by convert card_filter_incident_hypercubicTorus_le x) (by omega) (by
      push_cast
      linarith)
  have h1 : Δ - 16 * Real.exp 1 * ((2 * d : ℕ) : ℝ) * (Fintype.card n * θ) =
      Δ - 32 * Real.exp 1 * Fintype.card n * d * θ := by
    push_cast
    ring
  rwa [h1] at h

omit hM in
/-- **The vacuum at a small chemical potential** `|s| ≤ M - δ`: `H - s 𝒩`, the Hamiltonian with the
masses `m - s`, has a unique ground state, which is gauge invariant, and a gap of at least
`(4/5) min(σ, M - |s|)`. -/
theorem hasGappedVacuum_chemicalPotential
    (hs : |s| ≤ M - 160 * Real.exp 1 * Fintype.card n * d * θ) :
    4 / 5 * min (a₀ * fundamentalCasimir n) (M - |s|) ≤
      min (a₀ * fundamentalCasimir n) (M - |s|) - 32 * Real.exp 1 * Fintype.card n * d * θ ∧
    HasGappedVacuum (fun _ : Fin d → ZMod L ↦ basis n) μ continuous_specialUnitaryHom
      (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
        (fun _ ↦ a₀) fun x ↦ m x - s)
      (min (a₀ * fundamentalCasimir n) (M - |s|) -
        32 * Real.exp 1 * Fintype.card n * d * θ) :=
  hasGappedVacuum_sub hT μ hd hθ hβ ht hσ (min_le_left _ _) (le_min hσ (by linarith)) fun x ↦
    (min_le_right _ _).trans (by
      have h := abs_sub_abs_le_abs_sub (m x) s
      rwa [hm.abs_eq] at h)

omit hM in
/-- **The filled lattice at a large chemical potential** `s ≥ M + δ`: a unique ground state and a
gap of at least `(4/5) min(σ, s - M)`. -/
theorem hasGappedVacuum_chemicalPotential_filled
    (hs : M + 160 * Real.exp 1 * Fintype.card n * d * θ ≤ s) :
    4 / 5 * min (a₀ * fundamentalCasimir n) (s - M) ≤
      min (a₀ * fundamentalCasimir n) (s - M) - 32 * Real.exp 1 * Fintype.card n * d * θ ∧
    HasGappedVacuum (fun _ : Fin d → ZMod L ↦ basis n) μ continuous_specialUnitaryHom
      (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
        (fun _ ↦ a₀) fun x ↦ m x - s)
      (min (a₀ * fundamentalCasimir n) (s - M) -
        32 * Real.exp 1 * Fintype.card n * d * θ) :=
  hasGappedVacuum_sub hT μ hd hθ hβ ht hσ (min_le_left _ _) (le_min hσ (by linarith)) fun x ↦
    (min_le_right _ _).trans (by
      have h1 := le_abs_self (m x)
      have h2 := neg_le_abs (m x - s)
      rw [hm.abs_eq] at h1
      linarith)

end SpecialUnitary

end YangMills

end LGT

end
