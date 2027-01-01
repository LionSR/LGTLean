/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteVariance
import LGTLean.Models.YangMills.PureGaugeLevels
import LGTLean.Models.YangMills.StrongCouplingGroundVector
import LGTLean.Net.ProductFormula.DrivenSymmetry
import LGTLean.Reduction.AdiabaticRamp
import LGTLean.Reduction.GroundStateSymmetry

/-!
# The adiabatic theorem for a ramp of the coupling at strong coupling

We consider the pure gauge theory of a compact group of `N × N` matrices on a finite lattice,
without a cutoff of the links,

  `K = Σ_e a_e E_e²`, `M = Σ_p (β_p tr W_p + h.c.)`, `m = Σ_p 2 N |β_p| ≥ ‖M‖`,

and the solutions of the Schrödinger equation for a time-dependent coupling. On the whole ramp the
coupling is strong in the sense of `LGT.YangMills.IsStrongCoupling`, so that the Hamiltonian has a
unique ground state, which is gauge invariant, with the gap `δ` of an excited link, independent of
the size of the lattice.

* **The magnetic energy is switched on**, `H(t) = K + (t / τ) M`, `0 ≤ t ≤ τ`, from the state
  without flux. The part of the normalized state `ψ(t)` orthogonal to the ground state `Ω(t / τ)` of
  `H(t)` has norm at most `ε = (2 m / δ² + 7 m² / δ³) / τ`, and `|⟨Ω(t / τ), ψ(t)⟩|² ≥ 1 - ε²`. The
  state `ψ(t)` is gauge invariant (`LGT.YangMills.IsLinkBasis.exists_adiabatic_switch`).
* **The gauge coupling decreases linearly** from `g₀` to `g₁`, `H(g) = g² K + M / g²`. The part of
  `ψ(t)` orthogonal to the ground state of `H(g(t))` grows at most by
  `(8 (g₀ - g₁) m / (g₁⁷ δ²) + (g₀ - g₁)² (28 m / (g₁⁸ δ²) + 112 m² / (g₁¹² δ³))) / τ`
  for a normalized initial state. It vanishes at the beginning if `ψ(0)` is the ground state at
  `g₀`, and is at most `2 m / (g₀⁴ δ)` if `ψ(0)` is the state without flux
  (`LGT.YangMills.IsLinkBasis.exists_adiabatic_couplingRamp`). Here `δ` is the gap of
  `K + M / g⁴ = H(g) / g²` for `g₁ ≤ g ≤ g₀`.

Solutions exist for every initial state (`LGT.FluxTail.exists_isDrivenSolution_scaled`).

**The bounds grow with the volume.** The number `m` is proportional to the number of plaquettes
`|P|` at fixed couplings, so a given error requires, by these bounds, a time `τ` of the order
`|P|²`. The gap `δ` does not depend on the volume, but the estimate is one for the vector in the
Hilbert space of the whole lattice. Nothing is proved here about local observables uniformly in the
volume, or about ramps that leave the region of strong coupling. The electric couplings of the links
change by a common factor only.

*Proof.* `LGT.FluxTail.norm_sub_groundState_switch_le` and
`LGT.FluxTail.norm_sub_groundState_couplingRamp_le` with the gap of
`LGT.YangMills.IsLinkBasis.exists_groundVector_of_isStrongCoupling`. The results are not taken from
a source; for the adiabatic theorem itself see `LGTLean/Net/Adiabatic/Evolution.lean`.
-/

open Matrix ManyBody MeasureTheory Set LGT.FluxTail LGT.LocalCutoff
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {μ : Measure G} [IsProbabilityMeasure μ]

/-! ### Scaling the magnetic couplings -/

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- **Smaller magnetic couplings stay in the region of strong coupling**, with the same numbers. -/
theorem IsStrongCoupling.of_norm_le {N : ℕ} {β' : P → ℂ} {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ N a plaq β c Δ v k d) (h : ∀ p, ‖β' p‖ ≤ ‖β p‖) :
    IsStrongCoupling Λ N a plaq β' c Δ v k d :=
  { hs with plaquette_le := fun p ↦ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h p) zero_le_two) (Nat.cast_nonneg N)).trans (hs.plaquette_le p) }

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] in
/-- The magnetic energy is linear in real factors of the coupling. -/
theorem IsLinkBasis.magneticOperator_real_mul (hb : IsLinkBasis μ hD hU T b ev o c) (r : ℝ) (z : ℂ)
    (l : List (E × Bool)) :
    hb.magneticOperator (r * z) l = (r : ℂ) • hb.magneticOperator z l := by
  rw [magneticOperator, magneticOperator, smul_add, smul_smul, smul_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The magnetic energy is self-adjoint. -/
theorem IsLinkBasis.isSelfAdjoint_sum_magneticOperator (hb : IsLinkBasis μ hD hU T b ev o c)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) :
    IsSelfAdjoint (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) :=
  isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **The norm of the magnetic energy** is at most `Σ_p 2 N |β_p|`. -/
theorem IsLinkBasis.norm_sum_magneticOperator_le (hb : IsLinkBasis μ hD hU T b ev o c) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) :
    ‖∑ p, hb.magneticOperator (β p) (plaq p).2.steps‖ ≤
      ∑ p, 2 * Fintype.card n * ‖β p‖ := by
  refine norm_sum_le_of_le _ fun p _ ↦ (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_star]
  have h1 := mul_le_mul_of_nonneg_left (hb.norm_loopOperator_le (plaq p).2.steps)
    (norm_nonneg (β p))
  have h2 := mul_le_mul_of_nonneg_left (hb.norm_loopOperator_le (reverseSteps (plaq p).2.steps))
    (norm_nonneg (β p))
  linarith

variable [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι]

/-- **The ground states on a ramp of the magnetic couplings.** If the couplings `β` are strong, then
for every `0 ≤ s ≤ 1` the Hamiltonian `Σ_e a_e E_e² + s M` has a gauge-invariant ground state with
the gap `δ`. -/
theorem IsLinkBasis.exists_groundStates_scaled (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d) :
    ∃ (Ω : ℝ → ConfigL2 E κ) (E₀ : ℝ → ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ v g, vertexGaugeL2 b Λ v g (Ω s) = Ω s) ∧
      IsGappedGroundState (fun k : E → κ ↦ ∑ e, a e * ev (k e))
        ((s : ℂ) • ∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (Ω s) (E₀ s)
        (linkGap Δ v k d) := by
  have hae : ∀ e, 0 < a e := fun e ↦ pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e)) hc.le
  have key : ∀ s : ℝ, ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), s ∈ Icc (0 : ℝ) 1 →
      (∀ v g, vertexGaugeL2 b Λ v g Ω = Ω) ∧
      IsGappedGroundState (fun k : E → κ ↦ ∑ e, a e * ev (k e))
        ((s : ℂ) • ∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω E₀ (linkGap Δ v k d) := by
    intro s
    by_cases hs1 : s ∈ Icc (0 : ℝ) 1
    · have hs2 : IsStrongCoupling Λ (Fintype.card n) a plaq
          (fun p ↦ (ρ : ℂ)⁻¹ * ((s : ℂ) * β p)) c Δ v k d := hs.of_norm_le fun p ↦ by
        rw [mul_left_comm, norm_mul (s : ℂ), Complex.norm_real, Real.norm_of_nonneg hs1.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs1.2
      obtain ⟨Ω, E₀, h1, h2, h3, h4⟩ :=
        hb.exists_groundVector_of_isStrongCoupling hT hc hρ0 hρ hae hs2
      have h5 : ∑ p, hb.magneticOperator ((s : ℂ) * β p) (plaq p).2.steps =
          (s : ℂ) • ∑ p, hb.magneticOperator (β p) (plaq p).2.steps := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ hb.magneticOperator_real_mul s _ _
      rw [h5] at h3 h4
      refine ⟨Ω, E₀, fun _ ↦ ⟨h2, h1, h3, fun y hy hy0 ↦ ?_⟩⟩
      obtain ⟨x, rfl⟩ := exists_toL2_eq (J := configBasis b V E) hy
      have h6 := h4 x
      rw [hy0, norm_zero, energyForm] at h6
      linarith
    · exact ⟨0, 0, fun h ↦ absurd h hs1⟩
  choose Ω E₀ h using key
  exact ⟨Ω, E₀, h⟩

/-! ### Gauge invariance -/

/-- **A gauge-invariant initial state stays gauge invariant** for time-dependent couplings with a
common factor `α(t)` of the electric energies. -/
theorem IsLinkBasis.vertexGaugeL2_isDrivenSolution (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) {α l : ℝ → ℝ} (hα : Continuous α) {A : ℝ} (hαA : ∀ t, |α t| ≤ A)
    (hl : Continuous l) {L : ℝ} (hlL : ∀ t, |l t| ≤ L) {x : ConfigL2 E κ} {ψ : ℝ → ConfigL2 E κ}
    (hψ : IsDrivenSolution (fun t (k : E → κ) ↦ α t * ∑ e, a e * ev (k e))
      (fun t ↦ (l t : ℂ) • ∑ p, hb.magneticOperator (β p) (plaq p).2.steps) x ψ) {v : V} {g : G}
    (hx : vertexGaugeL2 b Λ v g x = x) (t : ℝ) : vertexGaugeL2 b Λ v g (ψ t) = ψ t := by
  have hSs := hb.isSelfAdjoint_sum_magneticOperator β plaq
  have hvl : vertexGaugeL2 b Λ v g = linksGaugeL2 b Λ (Pi.mulSingle v g) := rfl
  have hC : Commute (vertexGaugeL2 b Λ v g)
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) := by
    rw [hvl]
    exact Commute.sum_right _ _ _ fun p _ ↦ commute_linksGaugeL2_magneticOperator hb _ _ _
  generalize ∑ p, hb.magneticOperator (β p) (plaq p).2.steps = S at hSs hC hψ
  have hlS : Continuous fun t ↦ (l t : ℂ) • S :=
    (Complex.continuous_ofReal.comp hl).smul continuous_const
  have hW : ∀ s (k : E → κ), |α s * ∑ e, a e * ev (k e)| ≤ A * |∑ e, a e * ev (k e)| :=
    fun s k ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hαA s) (abs_nonneg _)
  have key := IsDrivenSolution.map_eq_zero (b := configBasis b V E) (C := vertexGaugeL2 b Λ v g - 1)
    (W := fun k ↦ A * |∑ e, a e * ev (k e)|) (β := L * ‖S‖)
    (fun k ↦ (hα.mul continuous_const).aestronglyMeasurable) hW
    (fun z hz ↦ (hlS.clm_apply hz).aestronglyMeasurable) (fun s ↦ by
      rw [norm_smul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hlL s) (norm_nonneg _)) (fun s k j hkj ↦ ?_) (fun s ↦ by
      rw [isSelfAdjoint_iff, star_smul, hSs.star_eq, Complex.star_def, Complex.conj_ofReal]) hψ
    (fun s ↦ ((hC.sub_left (Commute.one_left S)).smul_right _)) (sub_eq_zero.2 hx) t
  · exact sub_eq_zero.1 key
  · by_cases hj : k = j
    · rw [hj]
    · have h1 : (configBasis b V E).repr (vertexGauge D Λ v g (configBasis b V E k)) j ≠ 0 := by
        intro h0
        refine hkj ?_
        have h2 : vertexGaugeL2 b Λ v g (toL2 (configBasis b V E) (configBasis b V E k)) =
            toL2 (configBasis b V E) (vertexGauge D Λ v g (configBasis b V E k)) :=
          extendL2_toL2 (hb.isL2Bounded_vertexGauge Λ v g) _
        change vertexGaugeL2 b Λ v g (toL2 (configBasis b V E) (configBasis b V E k)) j -
          toL2 (configBasis b V E) (configBasis b V E k) j = 0
        rw [h2, toL2_apply, toL2_apply, h0, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hj), sub_zero]
      simp only [hb.ev_eq_of_repr_vertexGauge_ne_zero Λ hT v g h1]

/-! ### The ramps -/

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype P] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] [DecidableEq ι] in
/-- **The state without flux** is the ground state of the electric energy, with the gap `δ`. -/
theorem IsLinkBasis.isGappedGroundState_zeroFlux (hb : IsLinkBasis μ hD hU T b ev o c)
    (hc : 0 < c) {δ : ℝ} (ha : ∀ e, δ ≤ a e * c) (ha0 : ∀ e, 0 ≤ a e) :
    IsGappedGroundState (fun k : E → κ ↦ ∑ e, a e * ev (k e)) 0 (ketL2 fun _ ↦ o) 0 δ := by
  have h0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.le.trans (hb.le_ev k hk)
  refine isGappedGroundState_ketL2 (by simp [hb.ev_vacuum]) fun k hk ↦ ?_
  obtain ⟨e, he⟩ := Function.ne_iff.1 hk
  exact ((ha e).trans (mul_le_mul_of_nonneg_left (hb.le_ev _ he) (ha0 e))).trans
    (Finset.single_le_sum (f := fun e ↦ a e * ev (k e))
      (fun e _ ↦ mul_nonneg (ha0 e) (h0 _)) (Finset.mem_univ e))

/-- **Switching on the magnetic energy from the state without flux.** See the header of the file.
The bound grows with the volume through `m = Σ_p 2 N |β_p|`. -/
theorem IsLinkBasis.exists_adiabatic_switch (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d)
    {m δ : ℝ} (hm : m = ∑ p, 2 * Fintype.card n * ‖β p‖) (hδ : δ = linkGap Δ v k d) :
    0 < δ ∧ ∃ (Ω : ℝ → ConfigL2 E κ) (E₀ : ℝ → ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1, (∀ v g, vertexGaugeL2 b Λ v g (Ω s) = Ω s) ∧
        IsGappedGroundState (fun k : E → κ ↦ ∑ e, a e * ev (k e))
          ((s : ℂ) • ∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (Ω s) (E₀ s) δ) ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ {ψ : ℝ → ConfigL2 E κ},
        IsDrivenSolution (fun _ (k : E → κ) ↦ ∑ e, a e * ev (k e))
          (fun t ↦ ((max 0 (min 1 (t / τ)) : ℝ) : ℂ) •
            ∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (ketL2 fun _ ↦ o) ψ →
        (∀ v g t, vertexGaugeL2 b Λ v g (ψ t) = ψ t) ∧
        ∀ t ∈ Icc 0 τ,
          ‖ψ t - ⟪Ω (t / τ), ψ t⟫_ℂ • Ω (t / τ)‖ ≤ (2 * m / δ ^ 2 + 7 * m ^ 2 / δ ^ 3) / τ ∧
          1 - ((2 * m / δ ^ 2 + 7 * m ^ 2 / δ ^ 3) / τ) ^ 2 ≤ ‖⟪Ω (t / τ), ψ t⟫_ℂ‖ ^ 2 := by
  have hδ0 : 0 < δ := by
    rw [hδ]
    refine lt_of_lt_of_le (mul_pos hs.pos (div_pos ?_ (by positivity))) hs.le_linkGap
    exact_mod_cast hs.one_le
  obtain ⟨Ω, E₀, h⟩ := hb.exists_groundStates_scaled hT hc hρ0 hρ hs
  rw [← hδ] at h
  refine ⟨hδ0, Ω, E₀, h, fun {τ} hτ {ψ} hψ ↦ ?_⟩
  have hSs := hb.isSelfAdjoint_sum_magneticOperator β plaq
  have hSm := (hb.norm_sum_magneticOperator_le β plaq).trans_eq hm.symm
  have hl : Continuous fun t ↦ max 0 (min 1 (t / τ)) := by fun_prop
  have hl1 : ∀ t, |max 0 (min 1 (t / τ))| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hinv : ∀ v g, vertexGaugeL2 b Λ v g (ketL2 fun _ ↦ o) = ketL2 (fun _ ↦ o) →
      ∀ t, vertexGaugeL2 b Λ v g (ψ t) = ψ t := fun v g hx ↦
    hb.vertexGaugeL2_isDrivenSolution hT (α := fun _ ↦ 1) continuous_const (A := 1)
      (by simp) hl hl1 (x := ketL2 fun _ ↦ o) (by simpa only [one_mul] using hψ) hx
  generalize ∑ p, hb.magneticOperator (β p) (plaq p).2.steps = S at hSs hSm h hψ
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have hv := hb.isGappedGroundState_zeroFlux hc (fun e ↦ hs.le_link e) fun e ↦
    (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e)) hc.le).le
  have hS0 : ((0 : ℝ) : ℂ) • S = 0 := by
    rw [Complex.ofReal_zero]
    exact zero_smul ℂ S
  have hs0 : IsSelfAdjoint (((0 : ℝ) : ℂ) • S) := by
    rw [hS0]
    exact .zero _
  have hx : ‖ketL2 (fun _ ↦ o) - ⟪Ω 0, ketL2 fun _ ↦ o⟫_ℂ • Ω 0‖ ≤ 0 := by
    have h1 := h0.2.mul_norm_sub_le hs0 hδ0.le hv (.zero _) hs.pos.le
    rw [hS0, sub_self, norm_zero, mul_zero] at h1
    exact nonpos_of_mul_nonpos_right h1 hδ0
  have hx0 := sub_eq_zero.1 (norm_le_zero_iff.1 hx)
  have hlS : Continuous fun t ↦ ((max 0 (min 1 (t / τ)) : ℝ) : ℂ) • S :=
    (Complex.continuous_ofReal.comp hl).smul continuous_const
  have hψn : ∀ t, ‖ψ t‖ = 1 := fun t ↦ (hψ.norm_eq
    (ω := fun _ (k : E → κ) ↦ ∑ e, a e * ev (k e)) (W := fun k ↦ |∑ e, a e * ev (k e)|)
    (β := ‖S‖) (fun _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ le_rfl)
    (fun z hz ↦ (hlS.clm_apply hz).aestronglyMeasurable) (fun t ↦ by
      rw [norm_smul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hl1 t)) (fun t ↦ by
      rw [isSelfAdjoint_iff, star_smul, hSs.star_eq, Complex.star_def, Complex.conj_ofReal])
    t).trans hv.norm_eq_one
  refine ⟨fun v g t ↦ ?_, fun t ht ↦ ?_⟩
  · refine hinv v g ?_ t
    rw [hx0, map_smul, h0.1]
  · have h1 := norm_sub_groundState_switch_le hSs hSm hδ0 (fun s hs ↦ (h s hs).2) hτ hψ ht
    rw [hv.norm_eq_one, mul_one] at h1
    have h2 := h1.trans (add_le_add hx le_rfl)
    rw [zero_add] at h2
    exact ⟨h2, one_sub_sq_le_norm_inner_sq (h (t / τ) ⟨div_nonneg ht.1 hτ.le,
      (div_le_one hτ).2 ht.2⟩).2.norm_eq_one (hψn t) h2⟩

/-- **A linear ramp of the gauge coupling at strong coupling**, `H(g) = g² K + M / g²` with `g`
from `g₀` to `g₁ ≤ g₀`. See the header of the file. The couplings are strong at `g₁`, hence on the
whole ramp. The bound grows with the volume through `m = Σ_p 2 N |β_p|`. -/
theorem IsLinkBasis.exists_adiabatic_couplingRamp (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {g₀ g₁ : ℝ}
    (hg₁ : 0 < g₁) (hg : g₁ ≤ g₀) {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq
      (fun p ↦ (ρ : ℂ)⁻¹ * (((1 / g₁ ^ 4 : ℝ) : ℂ) * β p)) c Δ v k d)
    {m δ : ℝ} (hm : m = ∑ p, 2 * Fintype.card n * ‖β p‖) (hδ : δ = linkGap Δ v k d) :
    0 < δ ∧ ∃ (Ω : ℝ → ConfigL2 E κ) (E₀ : ℝ → ℝ),
      (∀ g ∈ Icc g₁ g₀, (∀ v u, vertexGaugeL2 b Λ v u (Ω g) = Ω g) ∧
        IsGappedGroundState (fun k : E → κ ↦ ∑ e, a e * ev (k e))
          (((1 / g ^ 4 : ℝ) : ℂ) • ∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (Ω g) (E₀ g)
          δ) ∧
      ‖ketL2 (fun _ ↦ o) - ⟪Ω g₀, ketL2 fun _ ↦ o⟫_ℂ • Ω g₀‖ ≤ 2 * m / (g₀ ^ 4 * δ) ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ {x : ConfigL2 E κ} {ψ : ℝ → ConfigL2 E κ},
        IsDrivenSolution
          (fun t (k : E → κ) ↦ couplingRamp g₀ g₁ τ t ^ 2 * ∑ e, a e * ev (k e))
          (fun t ↦ ((1 / couplingRamp g₀ g₁ τ t ^ 2 : ℝ) : ℂ) •
            ∑ p, hb.magneticOperator (β p) (plaq p).2.steps) x ψ →
        (∀ v u, vertexGaugeL2 b Λ v u x = x → ∀ t, vertexGaugeL2 b Λ v u (ψ t) = ψ t) ∧
        ∀ t ∈ Icc 0 τ,
          ‖ψ t - ⟪Ω (couplingRamp g₀ g₁ τ t), ψ t⟫_ℂ • Ω (couplingRamp g₀ g₁ τ t)‖ ≤
            ‖x - ⟪Ω g₀, x⟫_ℂ • Ω g₀‖ + (8 * (g₀ - g₁) * m / (g₁ ^ 7 * δ ^ 2) + (g₀ - g₁) ^ 2 *
              (28 * m / (g₁ ^ 8 * δ ^ 2) + 112 * m ^ 2 / (g₁ ^ 12 * δ ^ 3))) / τ * ‖x‖ := by
  have hδ0 : 0 < δ := by
    rw [hδ]
    refine lt_of_lt_of_le (mul_pos hs.pos (div_pos ?_ (by positivity))) hs.le_linkGap
    exact_mod_cast hs.one_le
  obtain ⟨Ω, E₀, h⟩ := hb.exists_groundStates_scaled hT hc hρ0 hρ hs
  rw [← hδ] at h
  have hg₀ : 0 < g₀ := hg₁.trans_le hg
  have hSs := hb.isSelfAdjoint_sum_magneticOperator β plaq
  have hSm := (hb.norm_sum_magneticOperator_le β plaq).trans_eq hm.symm
  have hS' : ∑ p, hb.magneticOperator (((1 / g₁ ^ 4 : ℝ) : ℂ) * β p) (plaq p).2.steps =
      ((1 / g₁ ^ 4 : ℝ) : ℂ) • ∑ p, hb.magneticOperator (β p) (plaq p).2.steps := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ hb.magneticOperator_real_mul _ _ _
  rw [hS'] at h
  clear hS'
  have hinv : ∀ {α l : ℝ → ℝ}, Continuous α → ∀ {A : ℝ}, (∀ t, |α t| ≤ A) → Continuous l →
      ∀ {L : ℝ}, (∀ t, |l t| ≤ L) → ∀ {x : ConfigL2 E κ} {ψ : ℝ → ConfigL2 E κ},
      IsDrivenSolution (fun t (k : E → κ) ↦ α t * ∑ e, a e * ev (k e))
        (fun t ↦ (l t : ℂ) • ∑ p, hb.magneticOperator (β p) (plaq p).2.steps) x ψ →
      ∀ v u, vertexGaugeL2 b Λ v u x = x → ∀ t, vertexGaugeL2 b Λ v u (ψ t) = ψ t :=
    fun hα _ hαA hl _ hlL _ _ hψ _ _ hx ↦ hb.vertexGaugeL2_isDrivenSolution hT hα hαA hl hlL hψ hx
  generalize ∑ p, hb.magneticOperator (β p) (plaq p).2.steps = S at hSs hSm h hinv ⊢
  have hSs' : IsSelfAdjoint (((1 / g₁ ^ 4 : ℝ) : ℂ) • S) := by
    rw [isSelfAdjoint_iff, star_smul, hSs.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hSm' : ‖((1 / g₁ ^ 4 : ℝ) : ℂ) • S‖ ≤ m / g₁ ^ 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hSm (by positivity)
  have hmem : ∀ g ∈ Icc g₁ g₀, (g₁ / g) ^ 4 ∈ Icc (0 : ℝ) 1 := fun g hg' ↦ by
    have h1 := hg₁.trans_le hg'.1
    exact ⟨by positivity, pow_le_one₀ (by positivity) ((div_le_one h1).2 hg'.1)⟩
  have hsm : ∀ g ∈ Icc g₁ g₀, (((g₁ / g) ^ 4 : ℝ) : ℂ) • ((1 / g₁ ^ 4 : ℝ) : ℂ) • S =
      ((1 / g ^ 4 : ℝ) : ℂ) • S := fun g hg' ↦ by
    have h1 := (hg₁.trans_le hg'.1).ne'
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    field_simp
  have hgs : ∀ g ∈ Icc g₁ g₀, (∀ v u, vertexGaugeL2 b Λ v u (Ω ((g₁ / g) ^ 4)) =
      Ω ((g₁ / g) ^ 4)) ∧ IsGappedGroundState (fun k : E → κ ↦ ∑ e, a e * ev (k e))
        (((1 / g ^ 4 : ℝ) : ℂ) • S) (Ω ((g₁ / g) ^ 4)) (E₀ ((g₁ / g) ^ 4)) δ := fun g hg' ↦ by
    have h1 := h _ (hmem g hg')
    rw [hsm g hg'] at h1
    exact h1
  have hv := hb.isGappedGroundState_zeroFlux hc (fun e ↦ hs.le_link e) fun e ↦
    (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e)) hc.le).le
  refine ⟨hδ0, fun g ↦ Ω ((g₁ / g) ^ 4), fun g ↦ E₀ ((g₁ / g) ^ 4), hgs, ?_,
    fun {τ} hτ {x ψ} hψ ↦ ⟨fun v u hx t ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have h1 := (hgs g₀ ⟨hg, le_rfl⟩).2.mul_norm_sub_le (by
      rw [isSelfAdjoint_iff, star_smul, hSs.star_eq, Complex.star_def, Complex.conj_ofReal]) hδ0.le
      hv (.zero _) hs.pos.le
    rw [sub_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    have h2 : 1 / g₀ ^ 4 * ‖S‖ ≤ 1 / g₀ ^ 4 * m := mul_le_mul_of_nonneg_left hSm (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc _ = g₀ ^ 4 * (δ * ‖ketL2 (fun _ ↦ o) -
          ⟪Ω ((g₁ / g₀) ^ 4), ketL2 fun _ ↦ o⟫_ℂ • Ω ((g₁ / g₀) ^ 4)‖) := by ring
      _ ≤ g₀ ^ 4 * (2 * (1 / g₀ ^ 4 * m)) :=
          mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
      _ = 2 * m := by field_simp
  · have hgc : Continuous (couplingRamp g₀ g₁ τ) := by
      change Continuous fun s ↦ g₀ + (g₁ - g₀) * max 0 (min 1 (s / τ))
      fun_prop
    have hgm : ∀ s, 0 < couplingRamp g₀ g₁ τ s := fun s ↦ hg₁.trans_le (couplingRamp_mem hg s).1
    refine hinv (hgc.pow 2) (A := g₀ ^ 2) (fun s ↦ ?_)
      (continuous_const.div (hgc.pow 2) fun s ↦ (pow_pos (hgm s) 2).ne') (L := 1 / g₁ ^ 2)
      (fun s ↦ ?_) hψ v u hx t
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hgm s).le (couplingRamp_mem hg s).2 2
    · rw [abs_of_nonneg (one_div_nonneg.2 (sq_nonneg _))]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hg₁.le (couplingRamp_mem hg s).1 2)
  · have hψ' : IsDrivenSolution
        (fun t (k : E → κ) ↦ couplingRamp g₀ g₁ τ t ^ 2 * ∑ e, a e * ev (k e))
        (fun t ↦ ((g₁ ^ 4 / couplingRamp g₀ g₁ τ t ^ 2 : ℝ) : ℂ) •
          ((1 / g₁ ^ 4 : ℝ) : ℂ) • S) x ψ := by
      have h1 : ∀ r : ℝ, ((g₁ ^ 4 / r : ℝ) : ℂ) • ((1 / g₁ ^ 4 : ℝ) : ℂ) • S =
          ((1 / r : ℝ) : ℂ) • S := fun r ↦ by
        rw [smul_smul, ← Complex.ofReal_mul]
        congr 2
        field_simp
      simpa only [h1] using hψ
    refine (norm_sub_groundState_couplingRamp_le hSs' hSm' hδ0 (fun s hs ↦ (h s hs).2) hg₁ hg hτ
      hψ' ht).trans_eq ?_
    congr 2
    field_simp

end YangMills

end LGT

end
