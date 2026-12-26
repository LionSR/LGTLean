/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternTorus
import LGTLean.Examples.QuarkMatterDensity
import LGTLean.Models.YangMills.SecondOrderVacuum

/-!
# The onset of quark matter to second order in the hopping

The model is that of `LGTLean/Examples/BaryonOnset.lean` for `SU(N)`, `N ≥ 3`: staggered quarks of
mass `M` on the torus with the vertices `V`, `|V| = L^d`, without truncation of the links, the
energy `σ = a C_F` of one flux quantum, and all couplings at most `θ`, with
`160 e N d θ ≤ σ` and `160 e N d θ < M`. Let `E(N₀)` be the lowest energy of the gauge-invariant
states with `N₀` quarks. Then for the filled lattice and the half filled one

`|E(N |V|) - E(N |V|/2) - (N |V|/2) M - Σ_e N |t_e|² / (2 M + σ)| ≤ 8192 d⁴ N³ θ³ |V| / min(σ, M)²`

(`LGT.YangMills.abs_quarkEnergy_filled_sub_le`). If all `|t_e|` are equal to `τ`, the energy per
added quark is `M + 2 d τ² / (2 M + σ)` up to an error of third order that does not depend on `L`
(`LGT.YangMills.abs_quarkEnergy_filled_sub_le_of_norm_eq`).

The reason is that in the half filled lattice each link gains the energy `N |t_e|² / (2 M + σ)` by
the hop of a quark from the filled vertex to the empty one, and that no quark can hop in the filled
lattice. The plaquettes contribute the same to second order in both cases.

**What is not shown.** This is the mean over all quarks from half filling to the filled lattice. It
gives an upper bound of the least energy per added quark over all numbers, not a lower bound for a
small number of baryons; see `docs/conjectures/quark_matter_onset.md`. For `N = 2` two quarks can
hop together, and the moments of the link variable that are used here differ.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq
attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem StaticColour FermionFock

variable {L d N : ℕ} [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
  (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {a₀ M θ : ℝ} {m : (Fin d → ZMod L) → ℝ}
  {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
  {t : (Fin d → ZMod L) × Fin d → ℂ}

/-- The ground state energy on the torus to second order, for all masses of absolute value at least
`Δ`. -/
theorem abs_minMaxValue_torus_sub_le (hN : 3 ≤ N) [Nontrivial (Fin N)] {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin N))) (hd : 1 ≤ d) (hθ : 0 < θ) (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ e, ‖t e‖ ≤ θ) {Δ : ℝ} (hΔ : 160 * Real.exp 1 * N * d * θ ≤ Δ)
    (hσ : Δ ≤ a₀ * fundamentalCasimir (Fin N)) (hm : ∀ x, Δ ≤ |m x|) :
    |minMaxValue (fun _ ↦ basis (Fin N)) μ (massiveHamiltonian (Λ := hypercubicTorus L d) hT β
          (hypercubicSquares L d) t (fun _ ↦ a₀) m) ⊤ 0 -
        (∑ x, m x * (massiveVacuum (Fin N) (m x)).card -
          ∑ p, loopNormSq (specialUnitaryHom (Fin N)) (hypercubicTorus L d) b
            (hypercubicSquares L d) β o p /
              (a₀ * fundamentalCasimir (Fin N) * (hypercubicSquares L d p).2.length) -
            ∑ e, hopGain (Fin N) (hypercubicTorus L d) m t (a₀ * fundamentalCasimir (Fin N)) e)| ≤
      4096 * d ^ 4 * N ^ 3 * θ ^ 3 / Δ ^ 2 * Fintype.card (Fin d → ZMod L) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have ha : 0 ≤ a₀ := (pos_of_mul_pos_left (hΔ0.trans_le hσ) hC.le).le
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hq := card_filter_mem_links_hypercubicSquares_le (L := L) (d := d)
  have hz := card_filter_incident_hypercubicTorus_le (L := L) (d := d)
  have hv : ∀ z : ℂ, ‖z‖ ≤ θ → Fintype.card (Fin N) * ‖z‖ ≤ N * θ := fun z hz ↦ by
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hz hN'.le
  have hK := isWeaklyCoupled_massive (Λ := hypercubicTorus L d) (hT := hT) (β := β) (ε := t)
    (plaq := hypercubicSquares L d) (a := fun _ ↦ a₀) (m := m) (v := N * θ) (q := 2 * (d - 1))
    (z := 2 * d) (hasLinkGap_specialUnitary hT) hΔ0 (fun _ ↦ hσ) hm (by positivity)
    (fun p ↦ hv _ (hβ p)) (fun e ↦ hv _ (ht e)) length_hypercubicSquares_le
    (fun e ↦ by convert hq e) (fun x ↦ by convert hz x) (by omega) (by push_cast; linarith)
  have hlen : ∀ p, (hypercubicSquares L d p).2.length = 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  have key := abs_minMaxValueOn_add_le (m := m) (hT := hT) (q := 2 * (d - 1)) (z := 2 * d) hb
    (isFluxFree_constProj μ hN) hT.sum_mul_self_eq_fundamentalCasimir ha hK hσ hσ hm
    (fun p ↦ by rw [hlen]; convert card_links_hypercubicSquares p)
    (fun p ↦ by rw [hlen]; norm_num)
    length_hypercubicSquares_le
    (fun p p' h ↦ MatterSites.links_hypercubicSquares_injective (by convert h))
    hypercubic_src_ne_dst (fun p ↦ hv _ (hβ p)) (fun e ↦ hv _ (ht e)) (fun e ↦ by convert hq e)
    (fun x ↦ by convert hz x) (by omega) (by
      push_cast
      nlinarith [mul_nonneg (mul_nonneg hN'.le hd'.le) hθ.le])
  have hval : ∀ H, minMaxValue (fun _ : Fin d → ZMod L ↦ basis (Fin N)) μ H ⊤ 0 =
      minMaxValueOn (productBasis (fun _ ↦ basis (Fin N)) fun _ : (Fin d → ZMod L) × Fin d ↦ b)
        H ⊤ 0 := fun H ↦ by
    rw [minMaxValue, rayleighBounds_eq _ μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hb.haarInner_eq]
    rfl
  rw [hval]
  refine key.trans ?_
  have hcard : (Fintype.card ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) +
      Fintype.card ((Fin d → ZMod L) × Fin d) : ℝ) ≤ d ^ 2 * Fintype.card (Fin d → ZMod L) := by
    have h1 : Fintype.card {μν : Fin d × Fin d // μν.1 < μν.2} + d ≤ d * d := by
      have h2 := Fintype.card_subtype_or_disjoint (fun μν : Fin d × Fin d ↦ μν.1 < μν.2)
        (fun μν ↦ μν.1 = μν.2) (by
          rw [disjoint_iff_inf_le]
          rintro ⟨i, j⟩ ⟨h, h'⟩
          exact h.ne h')
      have h3 : Fintype.card {μν : Fin d × Fin d // μν.1 = μν.2} = d := by
        rw [Fintype.card_congr (⟨fun x ↦ x.val.1, fun i ↦ ⟨(i, i), rfl⟩, fun ⟨⟨i, j⟩, h⟩ ↦ by
          simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]; exact h, fun i ↦ rfl⟩ :
            {μν : Fin d × Fin d // μν.1 = μν.2} ≃ Fin d), Fintype.card_fin]
      have h4 := Fintype.card_subtype_le fun μν : Fin d × Fin d ↦ μν.1 < μν.2 ∨ μν.1 = μν.2
      rw [Fintype.card_prod, Fintype.card_fin] at h4
      omega
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    have h2 : (Fintype.card {μν : Fin d × Fin d // μν.1 < μν.2} + d : ℝ) ≤ d * d := by
      exact_mod_cast h1
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin d → ZMod L))]
  refine (mul_le_mul_of_nonneg_left hcard (by positivity)).trans (le_of_eq ?_)
  push_cast
  field_simp
  ring

variable (hN : 3 ≤ N) [Nontrivial (Fin N)] (hd : 1 ≤ d) (hθ : 0 < θ) (hm : IsStaggeredMass L d M m)
  (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
  (hσ : 160 * Real.exp 1 * N * d * θ ≤ a₀ * fundamentalCasimir (Fin N))
  (hM : 160 * Real.exp 1 * N * d * θ < M)

include hN hd hθ hm hβ ht hσ hM

/-- **The energy of the filled lattice above half filling to second order**, with an error of third
order for each vertex. -/
theorem abs_quarkEnergy_filled_sub_le {N₀ : ℕ} (hN₀ : 2 * N₀ = N * Fintype.card (Fin d → ZMod L)) :
    |quarkEnergy hT μ a₀ m β t (N * Fintype.card (Fin d → ZMod L)) -
        quarkEnergy hT μ a₀ m β t N₀ - (N * Fintype.card (Fin d → ZMod L) / 2 * M +
          ∑ e, N * ‖t e‖ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
      8192 * d ^ 4 * N ^ 3 * θ ^ 3 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 2 *
        Fintype.card (Fin d → ZMod L) := by
  set σ := a₀ * fundamentalCasimir (Fin N) with hσdef
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ0 : 0 < 160 * Real.exp 1 * N * d * θ := by positivity
  have hM0 : 0 < M := hδ0.trans hM
  have hσ0 : 0 < σ := hδ0.trans_le hσ
  have hΔ := le_min hσ hM.le
  have hle : ∀ x, m x - (M + σ) ≤ -σ := fun x ↦ by
    have := le_abs_self (m x)
    rw [hm.abs_eq] at this
    linarith
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis_specialUnitary hT μ
  have h1 := abs_minMaxValue_torus_sub_le hT μ (m := m) hN hb hd hθ hβ ht hΔ (min_le_left _ _)
    fun x ↦ (hm.abs_eq x).symm ▸ min_le_right _ _
  have h2 := abs_minMaxValue_torus_sub_le hT μ (m := fun x ↦ m x - (M + σ)) hN hb hd hθ hβ ht hΔ
    (min_le_left _ _) fun x ↦ (min_le_left _ _).trans (by
      have := neg_le_abs (m x - (M + σ))
      linarith [hle x])
  have hK := isWeaklyCoupled_torus hT hd hθ hβ ht (by rwa [Fintype.card_fin])
    (m := m) fun x ↦ by rw [Fintype.card_fin, hm.abs_eq]; exact hM.le
  have h3 := (quarkEnergy_half hT μ (N₀ := N₀) hd hθ hm hβ ht (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])).2
  rw [(hK.minMaxValue_gap μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT).1] at h3
  change _ = minMaxValue _ _ (massiveHamiltonian (Λ := hypercubicTorus L d) hT β
    (hypercubicSquares L d) t (fun _ ↦ a₀) m) ⊤ 0 at h3
  have h4 := (quarkEnergy_filled_eq hT μ (m := m) (s := M + σ) hd hθ hβ ht
    (by rwa [Fintype.card_fin]) fun x ↦ (hle x).trans (by
      rw [Fintype.card_fin]
      linarith)).2.1
  rw [Fintype.card_fin] at h4
  -- the masses
  have h5 : ∑ x, m x = 0 := by
    have h := Equiv.sum_comp (Equiv.addRight (Pi.single ⟨0, hd⟩ 1 : Fin d → ZMod L)) m
    have h6 : ∑ x, m (Equiv.addRight (Pi.single ⟨0, hd⟩ 1 : Fin d → ZMod L) x) = -∑ x, m x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ hm.neg (x, ⟨0, hd⟩)
    rw [h6] at h
    linarith
  have h6 : ∑ x, m x * (massiveVacuum (Fin N) (m x)).card =
      -(N * Fintype.card (Fin d → ZMod L) / 2 * M) := by
    have h7 : ∀ x, m x * (massiveVacuum (Fin N) (m x)).card = N / 2 * (m x - M) := fun x ↦ by
      have h8 := hm.abs_eq x
      rw [massiveVacuum]
      split_ifs with h9
      · rw [abs_of_neg h9] at h8
        rw [card_univ, Fintype.card_fin, ← h8]
        ring
      · rw [abs_of_nonneg (not_lt.1 h9)] at h8
        rw [h8]
        simp
    rw [Finset.sum_congr rfl fun x _ ↦ h7 x, ← Finset.mul_sum, Finset.sum_sub_distrib, h5]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  have h7 : ∑ x, (m x - (M + σ)) * (massiveVacuum (Fin N) (m x - (M + σ))).card =
      -((M + σ) * (N * Fintype.card (Fin d → ZMod L))) := by
    have h8 : ∀ x, (m x - (M + σ)) * (massiveVacuum (Fin N) (m x - (M + σ))).card =
        N * (m x - (M + σ)) := fun x ↦ by
      rw [massiveVacuum, ite_eq_left (by linarith [hle x]), card_univ, Fintype.card_fin, mul_comm]
    rw [Finset.sum_congr rfl fun x _ ↦ h8 x, ← Finset.mul_sum, Finset.sum_sub_distrib, h5]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  -- the hopping terms
  have h8 : ∀ e, hopGain (Fin N) (hypercubicTorus L d) m t σ e = N * ‖t e‖ ^ 2 / (2 * M + σ) :=
    fun e ↦ by
      have h9 := hm.neg e
      have h10 := hm.abs_eq ((hypercubicTorus L d).src e)
      have h11 : ¬(m ((hypercubicTorus L d).src e) < 0 ↔ m ((hypercubicTorus L d).dst e) < 0) := by
        rw [h9]
        rcases abs_cases (m ((hypercubicTorus L d).src e)) with ⟨h12, h13⟩ | ⟨h12, h13⟩ <;>
          intro h14 <;> have h15 := h14.1 <;> have h16 := h14.2 <;> grind
      rw [hopGain, ite_eq_right h11, hm.abs_eq, hm.abs_eq, Fintype.card_fin, two_mul]
  have h9 : ∀ e, hopGain (Fin N) (hypercubicTorus L d) (fun x ↦ m x - (M + σ)) t σ e = 0 :=
    fun e ↦ ite_eq_left (iff_of_true (by linarith [hle ((hypercubicTorus L d).src e)])
      (by linarith [hle ((hypercubicTorus L d).dst e)]))
  rw [← hσdef] at h1 h2
  simp only [h6, h8] at h1
  simp only [h7, h9, Finset.sum_const_zero] at h2
  set Q := ∑ p, loopNormSq (specialUnitaryHom (Fin N)) (hypercubicTorus L d) b
    (hypercubicSquares L d) β o p / (σ * (hypercubicSquares L d p).2.length)
  rw [h3, h4]
  have h10 : 8192 * d ^ 4 * N ^ 3 * θ ^ 3 / min σ M ^ 2 * Fintype.card (Fin d → ZMod L) =
      4096 * d ^ 4 * N ^ 3 * θ ^ 3 / min σ M ^ 2 * Fintype.card (Fin d → ZMod L) +
        4096 * d ^ 4 * N ^ 3 * θ ^ 3 / min σ M ^ 2 * Fintype.card (Fin d → ZMod L) := by ring
  rw [h10]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans (add_le_add h2 h1))
  ring

/-- **The energy per added quark is `M + 2 d τ² / (2 M + σ)`** up to third order, for hopping
amplitudes of equal absolute value `τ`. -/
theorem abs_quarkEnergy_filled_sub_le_of_norm_eq {τ : ℝ} (hτ : ∀ e, ‖t e‖ = τ) {N₀ : ℕ}
    (hN₀ : 2 * N₀ = N * Fintype.card (Fin d → ZMod L)) :
    |quarkEnergy hT μ a₀ m β t (N * Fintype.card (Fin d → ZMod L)) -
        quarkEnergy hT μ a₀ m β t N₀ - N * Fintype.card (Fin d → ZMod L) / 2 *
          (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
      8192 * d ^ 4 * N ^ 3 * θ ^ 3 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 2 *
        Fintype.card (Fin d → ZMod L) := by
  have h := abs_quarkEnergy_filled_sub_le hT μ hN hd hθ hm hβ ht hσ hM hN₀
  simp only [hτ, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  push_cast
  ring

end YangMills

end LGT

end
