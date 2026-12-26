/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternTorus
import LGTLean.Examples.QuarkMatterDensity
import LGTLean.Models.YangMills.FreeSublattice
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

For every number `N₁` of quarks, with `μ₂ = M + 2 d τ² / (2 M + σ)`,

`E(N₁) - E(N |V|/2) ≥ μ₂ (N₁ - N |V|/2) - 36864 d⁴ N³ θ³ |V| / min(σ, M)²`

(`LGT.YangMills.mul_sub_le_quarkEnergy_sub`). At this chemical potential the energy to second order
is the same for all fillings of the empty sublattice, because the gain `τ² (N - n) / (2 M + σ)` of
a link is linear in the number `n` of quarks at its end. So the ground state at the chemical
potential `s < μ₂` has at most `O(θ³ / (μ₂ - s))` added quarks for each vertex
(`LGT.YangMills.sub_le_of_isMin`), and for `s > μ₂` at most `O(θ³ / (s - μ₂))` quarks are missing in
the filled lattice (`LGT.YangMills.sub_le_of_isMin_filled`): the density changes from nearly `N/2`
to nearly `N` in a window of the size `θ³` around `μ₂`, up to any fixed error of the density.

**What is not shown.** The error is proportional to the volume and not to the number of baryons, so
nothing follows for the energy of a few baryons in a large volume beyond
`LGT.YangMills.mul_le_baryonEnergy_sub`. How the density changes in the window is a question of the
fourth order; see `docs/conjectures/quark_matter_onset.md`. For `N = 2` two quarks can hop
together, and the moments of the link variable that are used here differ.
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

/-- The torus has at most `d² |V|` plaquettes and links. -/
theorem card_plaquettes_add_card_links_le {L d : ℕ} [NeZero L] :
    (Fintype.card ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) +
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

/-- Exactly `2 d` links meet at a vertex of the torus. -/
theorem card_filter_incident_hypercubicTorus {L d : ℕ} [Fact (1 < L)] [NeZero L]
    (x : Fin d → ZMod L) :
    #{e | x = (hypercubicTorus L d).src e ∨ x = (hypercubicTorus L d).dst e} = 2 * d := by
  classical
  have h1 : (Finset.univ.filter fun e ↦ x = (hypercubicTorus L d).src e) =
      Finset.univ.image fun i : Fin d ↦ (x, i) := by
    ext ⟨y, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, exists_eq_right]
  have h2 : (Finset.univ.filter fun e ↦ x = (hypercubicTorus L d).dst e) =
      Finset.univ.image fun i : Fin d ↦ (x - Pi.single i 1, i) := by
    ext ⟨y, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨i, sub_eq_iff_eq_add.2 h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact sub_eq_iff_eq_add.1 h
  rw [Finset.filter_or, Finset.card_union_of_disjoint, h1, h2,
    Finset.card_image_of_injective _ fun i j h ↦ congrArg Prod.snd h,
    Finset.card_image_of_injective _ fun i j h ↦ congrArg Prod.snd h, card_univ, Fintype.card_fin,
    two_mul]
  rw [Finset.disjoint_filter]
  exact fun e _ h h' ↦ hypercubic_src_ne_dst e (h.symm.trans h')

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
  have hcard := card_plaquettes_add_card_links_le (L := L) (d := d)
  refine (mul_le_mul_of_nonneg_left hcard (by positivity)).trans (le_of_eq ?_)
  push_cast
  field_simp
  ring

omit [LinearOrder (Fin d → ZMod L)] in
/-- The staggered masses add up to zero. -/
theorem IsStaggeredMass.sum_eq_zero (hm : IsStaggeredMass L d M m) (hd : 1 ≤ d) :
    ∑ x, m x = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single ⟨0, hd⟩ 1 : Fin d → ZMod L)) m
  have h6 : ∑ x, m (Equiv.addRight (Pi.single ⟨0, hd⟩ 1 : Fin d → ZMod L) x) = -∑ x, m x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ hm.neg (x, ⟨0, hd⟩)
  rw [h6] at h
  linarith

omit [LinearOrder (Fin d → ZMod L)] in
/-- The mass energy of the half filled lattice. -/
theorem IsStaggeredMass.sum_mul_card (hm : IsStaggeredMass L d M m) (hd : 1 ≤ d) :
    ∑ x, m x * (massiveVacuum (Fin N) (m x)).card =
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
  rw [Finset.sum_congr rfl fun x _ ↦ h7 x, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hm.sum_eq_zero hd]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

variable (hN : 3 ≤ N) [Nontrivial (Fin N)] (hd : 1 ≤ d) (hθ : 0 < θ) (hm : IsStaggeredMass L d M m)
  (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
  (hσ : 160 * Real.exp 1 * N * d * θ ≤ a₀ * fundamentalCasimir (Fin N))
  (hM : 160 * Real.exp 1 * N * d * θ < M)

include hN hd hθ hm hβ ht hσ hM

/-- The energy of the half filled lattice to second order. -/
theorem abs_quarkEnergy_half_sub_le {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin N))) {N₀ : ℕ} (hN₀ : 2 * N₀ = N * Fintype.card (Fin d → ZMod L)) :
    |quarkEnergy hT μ a₀ m β t N₀ - (-(N * Fintype.card (Fin d → ZMod L) / 2 * M) -
        ∑ p, loopNormSq (specialUnitaryHom (Fin N)) (hypercubicTorus L d) b
          (hypercubicSquares L d) β o p /
            (a₀ * fundamentalCasimir (Fin N) * (hypercubicSquares L d p).2.length) -
          ∑ e, N * ‖t e‖ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
      4096 * d ^ 4 * N ^ 3 * θ ^ 3 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 2 *
        Fintype.card (Fin d → ZMod L) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have h1 := abs_minMaxValue_torus_sub_le hT μ (m := m) hN hb hd hθ hβ ht (le_min hσ hM.le)
    (min_le_left _ _) fun x ↦ (hm.abs_eq x).symm ▸ min_le_right _ _
  have hK := isWeaklyCoupled_torus hT hd hθ hβ ht (by rwa [Fintype.card_fin])
    (m := m) fun x ↦ by rw [Fintype.card_fin, hm.abs_eq]; exact hM.le
  have h3 := (quarkEnergy_half hT μ (N₀ := N₀) hd hθ hm hβ ht (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])).2
  rw [(hK.minMaxValue_gap μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT).1] at h3
  change _ = minMaxValue _ _ (massiveHamiltonian (Λ := hypercubicTorus L d) hT β
    (hypercubicSquares L d) t (fun _ ↦ a₀) m) ⊤ 0 at h3
  have h8 : ∀ e, hopGain (Fin N) (hypercubicTorus L d) m t (a₀ * fundamentalCasimir (Fin N)) e =
      N * ‖t e‖ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)) := fun e ↦ by
    have h9 := hm.neg e
    have h10 := hm.abs_eq ((hypercubicTorus L d).src e)
    have h11 : ¬(m ((hypercubicTorus L d).src e) < 0 ↔ m ((hypercubicTorus L d).dst e) < 0) := by
      rw [h9]
      rcases abs_cases (m ((hypercubicTorus L d).src e)) with ⟨h12, h13⟩ | ⟨h12, h13⟩ <;>
        intro h14 <;> have h15 := h14.1 <;> have h16 := h14.2 <;> grind
    rw [hopGain, ite_eq_right h11, hm.abs_eq, hm.abs_eq, Fintype.card_fin, two_mul]
  simp only [hm.sum_mul_card hd, h8] at h1
  rwa [h3]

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
  have h1 := abs_quarkEnergy_half_sub_le hT μ hN hd hθ hm hβ ht hσ hM hb hN₀
  have h2 := abs_minMaxValue_torus_sub_le hT μ (m := fun x ↦ m x - (M + σ)) hN hb hd hθ hβ ht hΔ
    (min_le_left _ _) fun x ↦ (min_le_left _ _).trans (by
      have := neg_le_abs (m x - (M + σ))
      linarith [hle x])
  have h4 := (quarkEnergy_filled_eq hT μ (m := m) (s := M + σ) hd hθ hβ ht
    (by rwa [Fintype.card_fin]) fun x ↦ (hle x).trans (by
      rw [Fintype.card_fin]
      linarith)).2.1
  rw [Fintype.card_fin] at h4
  have h5 := hm.sum_eq_zero hd
  have h7 : ∑ x, (m x - (M + σ)) * (massiveVacuum (Fin N) (m x - (M + σ))).card =
      -((M + σ) * (N * Fintype.card (Fin d → ZMod L))) := by
    have h8 : ∀ x, (m x - (M + σ)) * (massiveVacuum (Fin N) (m x - (M + σ))).card =
        N * (m x - (M + σ)) := fun x ↦ by
      rw [massiveVacuum, ite_eq_left (by linarith [hle x]), card_univ, Fintype.card_fin, mul_comm]
    rw [Finset.sum_congr rfl fun x _ ↦ h8 x, ← Finset.mul_sum, Finset.sum_sub_distrib, h5]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  have h9 : ∀ e, hopGain (Fin N) (hypercubicTorus L d) (fun x ↦ m x - (M + σ)) t σ e = 0 :=
    fun e ↦ ite_eq_left (iff_of_true (by linarith [hle ((hypercubicTorus L d).src e)])
      (by linarith [hle ((hypercubicTorus L d).dst e)]))
  rw [← hσdef] at h1 h2
  simp only [h7, h9, Finset.sum_const_zero] at h2
  set Q := ∑ p, loopNormSq (specialUnitaryHom (Fin N)) (hypercubicTorus L d) b
    (hypercubicSquares L d) β o p / (σ * (hypercubicSquares L d p).2.length)
  rw [h4]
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

/-- **The energy of every number of quarks to second order**: on a lattice with hopping amplitudes
of equal absolute value `τ`,
`E(N₁) ≥ E(N |V|/2) + (M + 2 d τ² / (2 M + σ)) (N₁ - N |V|/2)` up to an error of third order for
each vertex. -/
theorem mul_sub_le_quarkEnergy_sub {τ : ℝ} (hτ : ∀ e, ‖t e‖ = τ) {N₀ N₁ : ℕ}
    (hN₀ : 2 * N₀ = N * Fintype.card (Fin d → ZMod L))
    (hne : numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥) :
    (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N))) * (N₁ - N₀) -
        36864 * d ^ 4 * N ^ 3 * θ ^ 3 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 2 *
          Fintype.card (Fin d → ZMod L) ≤
      quarkEnergy hT μ a₀ m β t N₁ - quarkEnergy hT μ a₀ m β t N₀ := by
  set σ := a₀ * fundamentalCasimir (Fin N) with hσdef
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ0 : 0 < 160 * Real.exp 1 * N * d * θ := by positivity
  have hM0 : 0 < M := hδ0.trans hM
  have hσ0 : 0 < σ := hδ0.trans_le hσ
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have ha : 0 ≤ a₀ := (pos_of_mul_pos_left hσ0 hC.le).le
  have hΔ := le_min hσ hM.le
  have hΔ0 : 0 < min σ M := hδ0.trans_le hΔ
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hdet : ∀ g, (specialUnitaryHom (Fin N) g).det = 1 := fun g ↦
    (mem_specialUnitaryGroup_iff.1 g.property).2
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis_specialUnitary hT μ
  have h1 := (abs_le.1 (abs_quarkEnergy_half_sub_le hT μ hN hd hθ hm hβ ht hσ hM hb hN₀)).2
  rw [← hσdef] at h1
  -- the masses `m - M` leave one sublattice free
  have hf : IsFreeSublattice (hypercubicTorus L d) (fun x ↦ m x - M) (2 * M) := by
    have h2 : ∀ x, m x = M ∨ m x = -M := fun x ↦ (abs_eq hM0.le).1 (hm.abs_eq x)
    refine ⟨by linarith, fun x ↦ ?_, fun e ↦ ?_⟩
    · rcases h2 x with h3 | h3
      · exact .inl (by rw [h3, sub_self])
      · exact .inr (by rw [h3]; ring)
    · rw [hm.neg e]
      rcases h2 ((hypercubicTorus L d).src e) with h3 | h3
      · exact .inl ⟨by rw [h3, sub_self], by rw [h3]; ring⟩
      · exact .inr ⟨by rw [h3]; ring, by rw [h3]; ring⟩
  have hK := isWeaklyCoupled_torus hT hd hθ hβ ht (by rwa [Fintype.card_fin])
    (m := m) fun x ↦ by rw [Fintype.card_fin, hm.abs_eq]; exact hM.le
  have hq := card_filter_mem_links_hypercubicSquares_le (L := L) (d := d)
  have hz := card_filter_incident_hypercubicTorus (L := L) (d := d)
  have hv : ∀ z : ℂ, ‖z‖ ≤ θ → Fintype.card (Fin N) * ‖z‖ ≤ N * θ := fun z hz ↦ by
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hz hN'.le
  have hlen : ∀ p, (hypercubicSquares L d p).2.length = 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  have hsec := numberSector_congr (Λ := hypercubicTorus L d) (N₀ := N₁) hdet (fun x ↦ m x - M) m
  -- the lower bound on the states with `N₁` quarks
  have key := fun x
      (hx : x ∈ numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁) ↦
    mul_le_re_massiveHamiltonian (hT := hT) (β := β) (q := 2 * (d - 1)) (z := 2 * d)
      (z₀ := 2 * d) (v := N * θ) hb (isFluxFree_constProj μ hN)
      hT.sum_mul_self_eq_fundamentalCasimir hf ha hΔ0
      (min_le_left _ _) (min_le_left _ _) ((min_le_right _ _).trans (by linarith))
      (fun p ↦ by rw [hlen]; convert card_links_hypercubicSquares p)
      (fun p ↦ by rw [hlen]; norm_num) length_hypercubicSquares_le
      (fun p p' h ↦ MatterSites.links_hypercubicSquares_injective (by convert h))
      hypercubic_src_ne_dst (by positivity) (fun p ↦ hv _ (hβ p)) hτ (fun e ↦ hv _ (ht e))
      (fun e ↦ by convert hq e) (fun x ↦ le_of_eq (by convert hz x)) (fun x ↦ by convert hz x)
      (by omega) (by
        push_cast
        nlinarith [mul_nonneg (mul_nonneg hN'.le hd'.le) hθ.le]) (hsec ▸ hx)
  have hE : quarkEnergy hT μ a₀ m β t N₁ = minMaxValueOn (productBasis (fun _ ↦ basis (Fin N))
      fun _ : (Fin d → ZMod L) × Fin d ↦ b) (massiveHamiltonian (Λ := hypercubicTorus L d) hT β
        (hypercubicSquares L d) t (fun _ ↦ a₀) fun x ↦ m x - M)
          (numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁) 0 + M * N₁ := by
    rw [quarkEnergy, minMaxValue, rayleighBounds_eq _ μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hb.haarInner_eq]
    exact minMaxValueOn_numberSector_sub M hne
      (bddBelow_minMaxBoundsOn_massiveHamiltonian hb hK (fun x ↦ m x - M) _ 0)
  obtain ⟨Φ₀, hΦ₀, hΦ₀0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hlow := le_csInf (minMaxBoundsOn_nonempty
    ((Submodule.span_singleton_le_iff_mem _ _).2 hΦ₀) (finrank_span_singleton hΦ₀0))
      fun e he ↦ le_of_mem_minMaxBoundsOn key he
  change _ ≤ minMaxValueOn _ _ _ 0 at hlow
  have h5 : (2 * N₀ : ℝ) = N * Fintype.card (Fin d → ZMod L) := by exact_mod_cast hN₀
  have h6 : ∑ x, (m x - M) * (massiveVacuum (Fin N) (m x - M)).card = -(2 * M * N₀) := by
    have h7 : ∀ x, (m x - M) * (massiveVacuum (Fin N) (m x - M)).card = N * (m x - M) := fun x ↦ by
      rw [massiveVacuum]
      split_ifs with h8
      · rw [card_univ, Fintype.card_fin, mul_comm]
      · rcases hf.eq_or x with h9 | h9
        · rw [h9]
          simp
        · exact absurd (by rw [h9]; linarith) h8
    rw [Finset.sum_congr rfl fun x _ ↦ h7 x, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hm.sum_eq_zero hd]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    linear_combination M * h5
  have h7 : 8192 * (((2 * d : ℕ) : ℝ) * (N * θ) / min σ M) ^ 2 * (N * θ) *
      (Fintype.card ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) +
        Fintype.card ((Fin d → ZMod L) × Fin d)) ≤
      32768 * d ^ 4 * N ^ 3 * θ ^ 3 / min σ M ^ 2 * Fintype.card (Fin d → ZMod L) := by
    refine (mul_le_mul_of_nonneg_left card_plaquettes_add_card_links_le (by positivity)).trans
      (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have h8 : (Fintype.card ((Fin d → ZMod L) × Fin d) : ℝ) =
      Fintype.card (Fin d → ZMod L) * d := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    rfl
  have h9 : ∑ e, N * ‖t e‖ ^ 2 / (2 * M + σ) =
      Fintype.card (Fin d → ZMod L) * d * (τ ^ 2 * N / (σ + 2 * M)) := by
    simp only [hτ, sum_const, card_univ, nsmul_eq_mul, h8]
    rw [add_comm σ]
    ring
  have h10 : τ ^ 2 / (σ + 2 * M) * ((2 * d : ℕ) * N₁ - N * (Fintype.card (Fin d → ZMod L) * d)) =
      2 * d * τ ^ 2 / (2 * M + σ) * (N₁ - N₀) := by
    rw [add_comm σ]
    push_cast
    linear_combination (-(τ ^ 2 / (2 * M + σ) * d)) * h5.symm
  rw [h9] at h1
  simp only [← hσdef, h6, Fintype.card_fin] at hlow
  rw [h8] at hlow h7
  rw [h10] at hlow
  have h11 : N * Fintype.card (Fin d → ZMod L) / 2 * M = N₀ * M := by rw [← h5]; ring
  rw [h11] at h1
  rw [hE, add_mul]
  set K₂ := 2 * d * τ ^ 2 / (2 * M + σ) * (N₁ - N₀)
  set W := (Fintype.card (Fin d → ZMod L) : ℝ) * d * (τ ^ 2 * N / (σ + 2 * M))
  have h12 : 36864 * d ^ 4 * N ^ 3 * θ ^ 3 / min σ M ^ 2 * Fintype.card (Fin d → ZMod L) =
      4096 * d ^ 4 * N ^ 3 * θ ^ 3 / min σ M ^ 2 * Fintype.card (Fin d → ZMod L) +
        32768 * d ^ 4 * N ^ 3 * θ ^ 3 / min σ M ^ 2 * Fintype.card (Fin d → ZMod L) := by ring
  rw [h12]
  linarith [mul_comm M (N₁ : ℝ), mul_comm M (N₀ : ℝ)]

/-- **The density below the onset.** Let `μ₂ = M + 2 d τ² / (2 M + σ)`. If `N₁` quarks have the
lowest energy at the chemical potential `s < μ₂`, the number of quarks added to half filling is at
most `36864 d⁴ N³ θ³ / (min(σ, M)² (μ₂ - s))` for each vertex. -/
theorem sub_le_of_isMin {τ s : ℝ} (hτ : ∀ e, ‖t e‖ = τ) {N₀ N₁ : ℕ}
    (hN₀ : 2 * N₀ = N * Fintype.card (Fin d → ZMod L))
    (hne : numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥)
    (hs : s < M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))
    (hmin : quarkEnergy hT μ a₀ m β t N₁ - s * N₁ ≤ quarkEnergy hT μ a₀ m β t N₀ - s * N₀) :
    (N₁ : ℝ) - N₀ ≤ 36864 * d ^ 4 * N ^ 3 * θ ^ 3 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 2 *
      Fintype.card (Fin d → ZMod L) /
        (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)) - s) := by
  have h := mul_sub_le_quarkEnergy_sub hT μ hN hd hθ hm hβ ht hσ hM hτ hN₀ hne
  rw [le_div_iff₀ (sub_pos.2 hs)]
  linarith

/-- **The density above the onset.** If `N₁` quarks have the lowest energy at the chemical potential
`s > μ₂`, the number of quarks that are missing in the filled lattice is at most
`45056 d⁴ N³ θ³ / (min(σ, M)² (s - μ₂))` for each vertex. -/
theorem sub_le_of_isMin_filled {τ s : ℝ} (hτ : ∀ e, ‖t e‖ = τ) {N₀ N₁ : ℕ}
    (hN₀ : 2 * N₀ = N * Fintype.card (Fin d → ZMod L))
    (hne : numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥)
    (hs : M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)) < s)
    (hmin : quarkEnergy hT μ a₀ m β t N₁ - s * N₁ ≤
      quarkEnergy hT μ a₀ m β t (N * Fintype.card (Fin d → ZMod L)) -
        s * (N * Fintype.card (Fin d → ZMod L))) :
    (N * Fintype.card (Fin d → ZMod L) : ℝ) - N₁ ≤
      45056 * d ^ 4 * N ^ 3 * θ ^ 3 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 2 *
        Fintype.card (Fin d → ZMod L) /
          (s - (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))) := by
  have h1 := mul_sub_le_quarkEnergy_sub hT μ hN hd hθ hm hβ ht hσ hM hτ hN₀ hne
  have h2 := (abs_le.1 (abs_quarkEnergy_filled_sub_le_of_norm_eq hT μ hN hd hθ hm hβ ht hσ hM hτ
    hN₀)).2
  have h3 : (N₀ : ℝ) = N * Fintype.card (Fin d → ZMod L) / 2 := by
    have : (2 * N₀ : ℝ) = N * Fintype.card (Fin d → ZMod L) := by exact_mod_cast hN₀
    linarith
  rw [h3] at h1
  rw [le_div_iff₀ (sub_pos.2 hs)]
  set μ₂ := M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N))
  have h4 : 45056 * d ^ 4 * N ^ 3 * θ ^ 3 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 2 *
      Fintype.card (Fin d → ZMod L) =
      36864 * d ^ 4 * N ^ 3 * θ ^ 3 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 2 *
          Fintype.card (Fin d → ZMod L) +
        8192 * d ^ 4 * N ^ 3 * θ ^ 3 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 2 *
          Fintype.card (Fin d → ZMod L) := by ring
  rw [h4]
  linarith

end YangMills

end LGT

end
