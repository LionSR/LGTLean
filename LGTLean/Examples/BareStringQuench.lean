/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.StringQuench
import LGTLean.Models.Schwinger.Defs

/-!
# A bare string on a chain does not break after a quench

An open chain with a finite gauge group and heavy quarks starts in the **bare string**: no quarks,
and electric flux on every link between two static charges at the ends. This is the start of the
experiments with quantum simulators. A quark and an antiquark can be created in the string and
break it.

* `LGT.FiniteGroupFermion.sum_noFlux_chain_le`: **the mean fraction of the links without flux is at
  most of the order `t₀² / (a M)`** for times that are exponentially long in `M / J`, uniformly in
  the length. Here `a` is the electric energy of a link with flux, `t₀` the hopping amplitude, `M`
  the mass and `J` the sum of the strengths of the other terms at a vertex. All constants are
  explicit.
* `LGT.FiniteGroupFermion.IsQuenchCoupling.sum_noFlux_le`: the same on every finite lattice without
  magnetic terms.

**The proof.** The number of quarks stays of the order `(t₀ / M)²` at each vertex
(`LGT.FiniteGroupFermion.IsQuenchCoupling.sum_excitationNumber_le`). So the mass energy and the
hopping energy stay of the order `t₀² / M`, and by the conservation of the energy the electric
energy changes by as little. The string has the largest possible electric energy, so no loss at one
link can be balanced at another one.

**The electric energy is the same for every flux.** The energy of a link is `a` for
every state with flux. This is so for `ℤ₂` and `ℤ₃`. For other groups, links without flux could be
balanced by links with a higher flux; the conservation of the energy does not exclude this, and the
theorem says nothing there. What holds for every finite group is the conservation of the sum of the
electric and the magnetic energy,
`LGT.FiniteGroupFermion.IsQuenchCoupling.norm_gaugeEnergy_sub_le`.

That strings break slowly at a large mass is argued with an effective Hamiltonian, without a bound
of the number of broken links, in arXiv:1911.07877. No statement of that source is formalized here.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open ManyBody PeriodicAverage GaugeSystem Digital FermionFock Colour Schwinger

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

/-! ### The links without flux -/

section Flux

variable (G : Type*) [Group G] [Fintype G]

theorem noFlux_apply (φ : G →₀ ℂ) (g : G) :
    GroupElement.zeroFlux G φ g = (Fintype.card G : ℂ)⁻¹ * ∑ h, φ h := by
  rw [GroupElement.zeroFlux, GroupElement.electric, LinearMap.sum_apply,
      Finsupp.finsetSum_apply, mul_sum]
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight g)) _ _ fun h ↦ ?_
  rw [LinearMap.smul_apply, Finsupp.smul_apply, GroupElement.leftHom_apply, smul_eq_mul]
  rfl

theorem noFlux_mul_self :
    GroupElement.zeroFlux G * GroupElement.zeroFlux G = GroupElement.zeroFlux G := by
  refine LinearMap.ext fun φ ↦ Finsupp.ext fun g ↦ ?_
  have h1 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mul_apply_eq_comp, noFlux_apply, noFlux_apply]
  simp only [noFlux_apply, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem noFlux_mem_invariants {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} :
    GroupElement.zeroFlux G ∈ (GroupElement.gaugeLink D).invariants :=
  GroupElement.electric_mem_invariants D _ fun _ _ ↦ rfl

variable [DecidableEq G] {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {n : Type*} [Fintype n] [LinearOrder n] {Λ : Lattice V E} {D : G →* Matrix n n ℂ}
  (χ : V → G →* ℂˣ)

theorem isStarProjection_noFlux (e : E) :
    IsStarProjection ((latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G)) where
  isIdempotentElem := by rw [IsIdempotentElem, ← map_mul, noFlux_mul_self]
  isSelfAdjoint := by
    refine GroupElement.conjTranspose_matrixSystem_linkEmb _ _ e fun g g' ↦ ?_
    rw [noFlux_apply, noFlux_apply]
    simp

/-- The electric energy `a (1 - Π_e)` of a link is self-adjoint. -/
theorem isSelfAdjoint_fluxEnergy (a : ℝ) (e : E) :
    IsSelfAdjoint ((latticeColourSystem Λ D χ).linkEmb e ((a : ℂ) • (1 - GroupElement.zeroFlux G)))
        := by
  have h1 : (latticeColourSystem Λ D χ).linkEmb e ((a : ℂ) • (1 - GroupElement.zeroFlux G)) =
      a • (1 - (latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G)) := by
    rw [map_smul, map_sub, map_one, Complex.coe_smul]
  rw [h1]
  exact (IsSelfAdjoint.all a).smul (isStarProjection_noFlux G χ e).one_sub.isSelfAdjoint

end Flux

/-! ### The mean number of links without flux -/

section Lattice

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [Fintype V]
  [LinearOrder V] [Fintype E] [DecidableEq E] {n : Type*} [Fintype n] [LinearOrder n]
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {χ : V → G →* ℂˣ} (σ : V → ℤˣ)

variable (D) in
/-- The electric energy `a (1 - Π)` of a link: `a` for every state with flux. -/
theorem fluxEnergy_mem_invariants (a : ℝ) :
    (a : ℂ) • (1 - GroupElement.zeroFlux G) ∈ (GroupElement.gaugeLink D).invariants :=
  Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (one_mem _) (noFlux_mem_invariants G)) _

/-- **A bare state with flux on every link keeps its flux after a quench**, on any finite lattice
without magnetic terms: if every link has the energy `a (1 - Π_e)`, and `ψ` has no quarks and no
link without flux, then the mean number of links without flux at the time `t` is at most

`(|V| / a) ((4 π + 192 π² d_U) θ² / M + 32 J (1 + 3 J |t|) e^{-(ln 2) M / λ₁})`. -/
theorem IsQuenchCoupling.sum_noFlux_le [Invertible (Fintype.card G : ℂ)]
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {P : Type*} [Fintype P] [IsEmpty P]
    {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ρ : P → P} {g p s : ℕ}
    {ε β₀ t₀ : ℝ≥0} {κ₀ κ' M J a : ℝ} (ha : 0 < a)
    (hQ : IsQuenchCoupling Λ D χ (fun _ ↦ (a : ℂ) • (1 - GroupElement.zeroFlux G)) plaq β t ρ g p s
        ε β₀ t₀
      κ₀ κ' M J) (hθ : 4 * Real.pi * hopStrength n g t₀ κ₀ ≤ M)
    {ψ : (E → G) × (V → Finset n) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (h0 : ∀ q, (∃ v, fillingDefect σ v (q.2 v) ≠ 0) → ψ q = 0)
    (hflux : ∀ e, (latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G) *ᵥ ψ = 0) (x : ℝ)
        :
    ∑ e, (star ψ ⬝ᵥ flow (quenchHamiltonian χ σ (fun _ ↦ (a : ℂ) • (1 - GroupElement.zeroFlux G))
        (fun _ ↦ fluxEnergy_mem_invariants D a) plaq β t M) x
          ((latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G)) *ᵥ ψ).re ≤
      Fintype.card V * ((4 * Real.pi + 192 * Real.pi ^ 2 * Fintype.card n) *
          (hopStrength n g t₀ κ₀ ^ 2 / M) +
        32 * J * (1 + 3 * J * |x|) * Real.exp (-(Real.log 2 * (M / energyScale J κ₀ κ')))) / a := by
  have h1 := hQ.norm_gaugeEnergy_sub_le χ σ hD (fun _ ↦ fluxEnergy_mem_invariants D a) hψ h0 hθ x
  obtain ⟨ω, hω, hωX⟩ := exists_isState_vector hψ
  have hG : IsSelfAdjoint (quenchHamiltonian χ σ (fun _ ↦ (a : ℂ) • (1 - GroupElement.zeroFlux G))
      (fun _ ↦ fluxEnergy_mem_invariants D a) plaq β t M) := by
    classical
    rw [quenchHamiltonian_eq]
    exact (hQ.isHeavySystem χ σ hD fun _ ↦ fluxEnergy_mem_invariants D a).isSelfAdjoint_hamiltonian
  obtain ⟨ρ', hρ, hρX⟩ := hω.flow hG x
  have h2 : ∀ e, (latticeColourSystem Λ D χ).linkEmb e ((a : ℂ) • (1 - GroupElement.zeroFlux G)) =
      (a : ℂ) • (1 - (latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G)) := fun e ↦ by
    rw [map_smul, map_sub, map_one]
  have h3 : ∀ e, ω ((latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G)) = 0 := fun e ↦
      by
    rw [hωX, hflux e, dotProduct_zero]
  simp only [univ_eq_empty (α := P), sum_empty, add_zero, ← hωX, ← hρX, h2, map_sum, map_smul,
    map_sub, hω.map_one, hρ.map_one, h3, ← sum_sub_distrib] at h1 ⊢
  rw [le_div_iff₀ ha]
  refine le_trans (le_of_eq ?_) h1
  have h4 : ∀ e, ρ' ((latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G)) =
      ((ρ' ((latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G))).re : ℂ) ∧
        0 ≤ (ρ' ((latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G))).re := fun e ↦ by
    have hp := isStarProjection_noFlux G χ (Λ := Λ) (D := D) e
    have h5 := hρ.nonneg ((latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G))
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h5
    exact ⟨Complex.ext rfl (Complex.nonneg_iff.1 h5).2.symm, (Complex.nonneg_iff.1 h5).1⟩
  have h6 : ∑ e, ((a : ℂ) • (1 - ρ' ((latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux
      G))) -
      (a : ℂ) • (1 - 0)) =
        -(((∑ e, (ρ' ((latticeColourSystem Λ D χ).linkEmb e (GroupElement.zeroFlux G))).re) * a : ℝ)
            : ℂ) := by
    push_cast
    rw [sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← (h4 e).1, smul_eq_mul, smul_eq_mul]
    ring
  rw [h6, norm_neg, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (sum_nonneg fun e _ ↦ (h4 e).2) ha.le)]

end Lattice

/-! ### The chain -/

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {L : ℕ}

variable (D) in
/-- **The Hamiltonian of the chain**

`H = a Σ_e (1 - Π_e) + M Σ_v n_v + Σ_e (t_e ψ†_e U_e ψ_{e+1} + h.c.)`

for a finite gauge group: every link with an electric flux has the energy `a`, `Π_e` is the
projection on the state of the link without flux, and `n_v` is the number of quarks at the vertex
`v`, the deviation from the filling `σ`. For `ℤ₂` and `ℤ₃` this is the electric energy of
Kogut and Susskind. -/
def chainQuenchHamiltonian (χ : Fin (L + 1) → G →* ℂˣ) (σ : Fin (L + 1) → ℤˣ) (a M : ℝ)
    (t : Fin L → ℂ) : Matrix ((Fin L → G) × (Fin (L + 1) → Finset n))
      ((Fin L → G) × (Fin (L + 1) → Finset n)) ℂ :=
  quenchHamiltonian (Λ := chain L) (D := D) χ σ (fun _ ↦ (a : ℂ) • (1 - GroupElement.zeroFlux G))
    (fun _ ↦ fluxEnergy_mem_invariants D a) (P := Empty) (fun q ↦ q.elim) (fun q ↦ q.elim) t M

/-- **A bare string of electric flux does not break after a quench.** Let `G` be a finite gauge
group with fermions of `N` colours in a unitary representation on the open chain with `L + 1`
vertices, with the Hamiltonian `LGT.FiniteGroupFermion.chainQuenchHamiltonian`, `|t_e| ≤ t₀`. Put

`J = 2 e² (a + 2 t₀ N)`,   `θ = 4 e² t₀ N`,   and let   `M ≥ 240 J`.

Let `ψ` be **any** unit vector without quarks and with flux on every link, for example the bare
string between static charges at the two ends of a `ℤ₂` chain. Then at every time `t` the mean
number of links without flux is at most

`(L + 1) / a · ((4 π + 192 π² N) θ² / M + 32 J (1 + 3 J |t|) e^{-M / (400 J)})`.

So the mean fraction of broken links is at most of the order `t₀² / (a M)`, up to times that are
exponentially long in `M / J`, for every length of the string. The initial state is the bare string,
and no transformation is applied to it.

The bound is one for the average over the links. A bound for every single link is not claimed, and
the constants are far from optimal. -/
theorem sum_noFlux_chain_le (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (χ : Fin (L + 1) → G →* ℂˣ)
    (σ : Fin (L + 1) → ℤˣ) {a M : ℝ} (ha : 0 < a) {t₀ : ℝ≥0} {t : Fin L → ℂ}
    (ht : ∀ e, ‖t e‖ ≤ t₀) {J θ : ℝ}
    (hJ : J = 2 * Real.exp 2 * (a + 2 * t₀ * Fintype.card n))
    (hθ : θ = 4 * Real.exp 2 * t₀ * Fintype.card n) (hM : 240 * J ≤ M)
    {ψ : (Fin L → G) × (Fin (L + 1) → Finset n) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (h0 : ∀ q, (∃ v, fillingDefect σ v (q.2 v) ≠ 0) → ψ q = 0)
    (hflux : ∀ e, (latticeColourSystem (chain L) D χ).linkEmb e (GroupElement.zeroFlux G) *ᵥ ψ = 0)
        (x : ℝ) :
    ∑ e, (star ψ ⬝ᵥ flow (chainQuenchHamiltonian D χ σ a M t) x
        ((latticeColourSystem (chain L) D χ).linkEmb e (GroupElement.zeroFlux G)) *ᵥ ψ).re ≤
      (L + 1) / a * ((4 * Real.pi + 192 * Real.pi ^ 2 * Fintype.card n) * (θ ^ 2 / M) +
        32 * J * (1 + 3 * J * |x|) * Real.exp (-(M / (400 * J)))) := by
  let _ : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d2
  have hJ0 : 0 < J := by rw [hJ]; positivity
  have hM0 : 0 < M := by linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθJ : θ ≤ J := by
    rw [hθ, hJ]
    have := mul_pos (Real.exp_pos 2) ha
    linarith
  -- the energy scale
  have hE : energyScale J 1 (1 / 2) ≤ 240 * J := by
    have h1 : Real.exp (-(1 / 2)) ≤ 1 / (1 + 1 / 2 + (1 / 2) ^ 2 / 2) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (Real.quadratic_le_exp_of_nonneg (by norm_num))
    rw [energyScale]
    calc _ = 120 * Real.pi * Real.exp (-(1 / 2)) * J := by ring
      _ ≤ 120 * 3.15 * (1 / (1 + 1 / 2 + (1 / 2) ^ 2 / 2)) * J := by gcongr
      _ ≤ _ := by nlinarith
  have hE0 : 0 < energyScale J 1 (1 / 2) := by
    rw [energyScale]
    norm_num [hJ0]
    try positivity
  have hhop : hopStrength n 2 t₀ 1 = θ := by
    rw [hopStrength, hθ]
    norm_num
  let ε : ℝ≥0 := ⟨a, ha.le⟩
  have hQ : IsQuenchCoupling (chain L) D χ (fun _ ↦ (a : ℂ) • (1 - GroupElement.zeroFlux G))
      (P := Empty)
      (fun q ↦ q.elim) (fun q ↦ q.elim) t id 2 0 0 ε 0 t₀ 1 (1 / 2) M J :=
    { isSelfAdjoint_electric := isSelfAdjoint_fluxEnergy G χ a
      isOrientationReversal := ⟨fun q ↦ q.elim, fun q ↦ q.elim, fun _ q ↦ q.elim⟩
      vertices_reverse := fun q ↦ q.elim
      src_ne_dst := chain_src_ne_dst
      card_links_le := fun v ↦ ?_
      card_plaquettes_le := fun v ↦ by simp
      card_plaquette_le := fun q ↦ q.elim
      norm_electric_le := fun e ↦ by
        rw [map_smul, map_sub, map_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
        exact mul_le_of_le_one_right ha.le (isStarProjection_noFlux G χ e).one_sub.norm_le
      norm_plaquette_le := fun q ↦ q.elim
      norm_hopping_le := ht
      rate_nonneg := by norm_num
      rate_lt := by norm_num
      strength_eq := by
        rw [hJ, couplingStrength]
        rw [show (ε : ℝ) = a from rfl]
        push_cast
        ring
      strength_pos := hJ0
      scale_le := hE.trans hM }
  · have h1 := hQ.sum_noFlux_le σ hD ha (by rw [hhop]; nlinarith) hψ h0 hflux x
    rw [hhop] at h1
    refine h1.trans ?_
    have h2 : Real.exp (-(Real.log 2 * (M / energyScale J 1 (1 / 2)))) ≤
        Real.exp (-(M / (400 * J))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h3 := Real.log_two_gt_d9
      calc M / (400 * J) = 0.6 * (M / (240 * J)) := by field_simp; norm_num
        _ ≤ Real.log 2 * (M / energyScale J 1 (1 / 2)) := by
          gcongr
          linarith
    have h4 : (Fintype.card (Fin (L + 1)) : ℝ) = L + 1 := by simp
    rw [h4, mul_div_right_comm]
    gcongr
  · -- a vertex is an end of at most two links
    have h1 : (univ.filter fun e ↦ v ∈ (chain L).linkEnds e) ⊆
        (univ.filter fun e : Fin L ↦ e.castSucc = v) ∪ univ.filter fun e : Fin L ↦ e.succ = v :=
      fun e he ↦ by
        rw [mem_filter, Lattice.mem_linkEnds] at he
        rw [mem_union, mem_filter, mem_filter]
        exact he.2.imp (fun h ↦ ⟨mem_univ _, h.symm⟩) fun h ↦ ⟨mem_univ _, h.symm⟩
    refine (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add
      (card_le_one.2 fun e he e' he' ↦ ?_) (card_le_one.2 fun e he e' he' ↦ ?_)))
    · exact Fin.castSucc_injective _ ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm)
    · exact Fin.succ_injective _ ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm)

end FiniteGroupFermion

end LGT
