/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PairTrial
import LGTLean.Models.YangMills.StringTensionUpper

/-!
# The energy of a flux string in the presence of dynamical matter

Kogut–Susskind Hamiltonians of a compact group with fermions at the vertices, with the electric
energy `a E_e²` on every link, traceless generators with `Σ_a T_a T_a = C`, and arbitrary masses,
plaquettes and hopping terms. For a static quark at `x`, a static antiquark at `y ≠ x` and a path
`p` from `x` to `y` that follows no link twice,

`E(x, y) ≤ E₀ + a C |p|`

on every finite lattice, at every coupling, without truncation of the links
(`LGT.YangMills.minMaxValue_pair_le_string`). For the theory without dynamical matter this is
`LGTLean/Models/YangMills/StringTensionUpper.lean`.

*Proof.* The trial state is `Σ_{ij} |i⟩_x |j⟩_y W(p)_{ij} Ψ`, `Ψ` a gauge-invariant state. The
masses, the plaquettes and the hopping terms commute with the Wilson line, and the electric energy
increases by `a C |p|`; the cross term contains the traces of the generators.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem StaticColour

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*} [∀ v, Fintype (κM v)]
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {Λ : Lattice V E} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P H : Type*} [Fintype P]
  [Fintype H] {K : (system Λ matter).KogutSusskind P H} {τ : ∀ v, Module.End ℂ (MM v)}
  {w : ∀ v, κM v → ℝ} {a : E → ℝ} {x y : V}

/-! ### The variational principle for a static pair -/

variable (bM K τ x y) in
/-- **The least energy with a static quark at `x` and a static antiquark at `y`**, in the presence
of dynamical matter. -/
def pairEnergy : ℝ :=
  minMaxValue (fun v ↦ (bM v).tensorProduct (Pi.basisFun ℂ ((pairColour x y v).Index n))) μ
    ((K.withStatic (pairRep D x y)).fermionicHamiltonian fun v ↦ (τ v).rTensor _)
    (system Λ fun v ↦ (matter v).withStatic (pairRep D x y v)).physical 0

/-- **The variational principle**: the energy of a covariant family is an upper bound. -/
theorem pairEnergy_mul_le (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hT : IsColourBasis T) (hE : ∀ e, K.electric e = (a e : ℂ) • casimir T) (ha : ∀ e, 0 ≤ a e)
    (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (K.mass v) (w v)) (hxy : x ≠ y)
    {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    {Φ : n × n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΦ : (system Λ matter).IsCovariant (fun g ↦ (D (g x)⁻¹)ᵀ ⊗ₖ D (g y)) Φ) :
    pairEnergy bM μ K τ x y * ∑ q, (basisInner (productBasis bM fun _ : E ↦ b) (Φ q) (Φ q)).re ≤
      ∑ q, (basisInner (productBasis bM fun _ : E ↦ b) (Φ q)
        (K.fermionicHamiltonian τ (Φ q))).re := by
  obtain ⟨κ', b', ev, hb', hev, hev0, -⟩ := exists_haar_eigenbasis_finite μ hD hU hT
  obtain ⟨c, hc⟩ := exists_mul_le_fermionicHamiltonian (Λ := Λ)
    (K := K.withStatic (pairRep D x y)) μ hb' hev hev0 hE ha
    fun v ↦ (hm v).withStatic (Pi.basisFun ℂ ((pairColour x y v).Index n)) (pairRep D x y v)
  have h1 := minMaxValueOn_zero_mul_le (fun Ψ _ ↦ hc Ψ)
    (pairTrial_mem_physical (matter := matter) hxy hΦ)
  have h3 := fermionicHamiltonian_pairTrial (x := x) (y := y) K (fun v ↦ (hm v).string) Φ
  replace h1 := h1.trans_eq (congrArg (fun z ↦ (basisInner (productBasis (fun v ↦
    (bM v).tensorProduct (Pi.basisFun ℂ ((pairColour x y v).Index n))) fun _ : E ↦ b')
      (pairTrial x y Φ) z).re) h3)
  rw [basisInner_pairTrial hxy, basisInner_pairTrial hxy, Complex.re_sum, Complex.re_sum] at h1
  have h2 : ∀ Ψ Ψ', basisInner (productBasis bM fun _ : E ↦ b) Ψ Ψ' =
      basisInner (productBasis bM fun _ : E ↦ b') Ψ Ψ' := fun Ψ Ψ' ↦ by
    rw [← latticeInner_eq_basisInner bM μ hD hU hb, latticeInner_eq_basisInner bM μ hD hU hb']
  rw [pairEnergy, minMaxValue, rayleighBounds_eq _ μ hD hU hb']
  simp only [h2]
  exact h1

include μ in
/-- **There are gauge-invariant states with a static pair** whose vertices are joined by a path. -/
theorem physical_pair_ne_bot [Nonempty n] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hT : IsColourBasis T) (hxy : x ≠ y) (hne : (system Λ matter).physical ≠ ⊥) (p : Λ.Path x y)
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) :
    (system Λ fun v ↦ (matter v).withStatic (pairRep D x y v)).physical ≠ ⊥ := by
  obtain ⟨κ, b, ev, hb, hev, hev0, -⟩ := exists_haar_eigenbasis_finite μ hD hU hT
  obtain ⟨Ψ, hΨ, hΨ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine (Submodule.ne_bot_iff _).2 ⟨_, pairTrial_mem_physical (matter := matter) hxy
    (IsCovariant.wilsonLine (fun g ↦ ((system Λ matter).mem_physical_iff Ψ).1 hΨ g) p), fun h0 ↦ ?_⟩
  have h1 := basisInner_pairTrial (bM := bM) (b := b) hxy
    (fun q : n × n ↦ (system Λ matter).wilsonLine p q.1 q.2 Ψ)
    (fun q : n × n ↦ (system Λ matter).wilsonLine p q.1 q.2 Ψ)
  rw [h0, map_zero, Fintype.sum_prod_type, Finset.sum_comm] at h1
  simp only [sum_basisInner_wilsonLine Λ μ hD hU matter bM hb] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, eq_comm, mul_eq_zero] at h1
  exact h1.elim (fun h ↦ Fintype.card_ne_zero (by exact_mod_cast h)) fun h ↦
    hΨ0 ((basisInner_self_eq_zero_iff _).1 h)

/-! ### The string -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [DecidableEq ι] in
/-- The terms other than the electric energies commute with the Wilson lines. -/
theorem commute_fermionicTerm_wilsonLine (i : V ⊕ P ⊕ H) (p : Λ.Path x y) (j k : n) :
    Commute (K.fermionicTerm τ (.inr i)) ((system Λ matter).wilsonLine p j k) := by
  rcases i with v | q | h
  · exact (system Λ matter).commute_matterEmb_wilsonLine v _ p j k
  · exact (Commute.sum_left _ _ _ fun i _ ↦ commute_wilsonLine_wilsonLine Λ matter _ _ _ _ _ _
      ).smul_left _
  · refine Commute.smul_left (Commute.sum_left _ _ _ fun i _ ↦ Commute.mul_left
      ((system Λ matter).commute_wilsonLine_jwCreation τ p j k _ i).symm
      (Commute.sum_left _ _ _ fun l _ ↦ (commute_wilsonLine_wilsonLine Λ matter _ _ _ _ _ _
        ).mul_left ((system Λ matter).commute_wilsonLine_jwAnnihilation τ p j k _ l).symm)) _

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [DecidableEq ι] in
/-- **The Hamiltonian conjugated by a string**: `Σ_{ij} W(p̄)_{ji} H W(p)_{ij} = N (H + a C |p|)`
  for
traceless generators, whatever the matter and its couplings. -/
theorem sum_reverse_mul_fermionicHamiltonian_mul {a₀ C : ℂ}
    (hE : ∀ e, K.electric e = a₀ • casimir T) (hC : ∑ i, (T i).val * (T i).val = C • 1)
    (htr : ∀ i, (T i).val.trace = 0) (p : Λ.Path x y) (hp : p.links.card = p.length) :
    ∑ q : n × n, (system Λ matter).wilsonLine p.reverse q.2 q.1 * K.fermionicHamiltonian τ *
      (system Λ matter).wilsonLine p q.1 q.2 =
        Fintype.card n • (K.fermionicHamiltonian τ + (a₀ * C * p.length) • 1) := by
  have hH : K.fermionicHamiltonian τ = (system Λ matter).electric (fun _ ↦ a₀ • casimir T) +
      ∑ i, K.fermionicTerm τ (.inr i) := by
    rw [KogutSusskind.fermionicHamiltonian, Fintype.sum_sum_type]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ congrArg ((system Λ matter).linkEmb e) (hE e)
  have h1 : ∀ X : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
      ∑ q : n × n, (system Λ matter).wilsonLine p.reverse q.2 q.1 * X * (system Λ matter).wilsonLine
        p q.1 q.2 =
        ((system Λ matter).wilsonLine p.reverse * (Matrix.diagonal fun _ ↦ X) * (system Λ
        matter).wilsonLine p).trace := fun X ↦ by
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_diagonal]
  have h2 : ∑ q : n × n, (system Λ matter).wilsonLine p.reverse q.2 q.1 * (∑ i, K.fermionicTerm τ
    (.inr i)) *
      (system Λ matter).wilsonLine p q.1 q.2 = Fintype.card n • ∑ i, K.fermionicTerm τ (.inr i) :=
      by
    have h3 : ∀ j, ∑ i, (system Λ matter).wilsonLine p.reverse j i * (system Λ matter).wilsonLine p
      i j = 1 := fun j ↦ by
      have h4 := congrFun (congrFun ((system Λ matter).wilsonLine_reverse_mul
        (fun _ ↦ gaugeLink_isInvertible D) p) j) j
      rwa [Matrix.mul_apply, Matrix.one_apply_eq] at h4
    have h5 : ∀ j k, Commute (∑ i, K.fermionicTerm τ (.inr i)) ((system Λ matter).wilsonLine p j k)
      := fun j k ↦
      Commute.sum_left _ _ _ fun i _ ↦ commute_fermionicTerm_wilsonLine i p j k
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [mul_assoc, (h5 _ _).eq]
    simp only [← mul_assoc, ← Finset.sum_mul, h3, one_mul]
    rw [Finset.sum_const, Finset.card_univ]
  obtain ⟨s, hs⟩ := exists_trace_reverse_mul_electric_mul Λ matter hC p hp
  have h6 := hs a₀
  rw [Finset.sum_eq_zero fun e _ ↦ by rw [traceField_eq_zero htr, map_zero, smul_zero],
    add_zero, ← h1] at h6
  rw [hH]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [h2]
  refine (congrArg (· + _) h6).trans ?_
  rw [← nsmul_add]
  congr 1
  abel

/-- **The energy of a flux string in the presence of dynamical matter, at every coupling**: see the
module docstring. -/
theorem minMaxValue_pair_le_string [Nonempty n] (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT : IsColourBasis T) {a₀ C : ℝ} (ha₀ : 0 ≤ a₀)
    (hE : ∀ e, K.electric e = (a₀ : ℂ) • casimir T)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (htr : ∀ i, (T i).val.trace = 0)
    (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (K.mass v) (w v)) (hxy : x ≠ y)
    (hne : (system Λ matter).physical ≠ ⊥) (p : Λ.Path x y) (hp : p.links.card = p.length) :
    pairEnergy bM μ K τ x y ≤
      minMaxValue bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0 +
        a₀ * C * p.length := by
  obtain ⟨κ, b, ev, hb, hev, hev0, -⟩ := exists_haar_eigenbasis_finite μ hD hU hT
  obtain ⟨Ψ₀, hΨ₀, hΨ₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [← sub_le_iff_le_add]
  refine le_csInf (rayleighBounds_nonempty _ μ hD hU _
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hΨ₀) (finrank_span_singleton hΨ₀0)) fun e he ↦ ?_
  rw [rayleighBounds_eq _ μ hD hU hb] at he
  refine le_of_mem_minMaxBoundsOn (fun Ψ hΨ ↦ ?_) he
  have h1 := pairEnergy_mul_le μ hD hU hT hE (fun _ ↦ ha₀) hm hxy hb
    (IsCovariant.wilsonLine (fun g ↦ ((system Λ matter).mem_physical_iff Ψ).1 hΨ g) p)
  have h2 : ∑ q : n × n, (basisInner (productBasis bM fun _ : E ↦ b)
      ((system Λ matter).wilsonLine p q.1 q.2 Ψ) ((system Λ matter).wilsonLine p q.1 q.2 Ψ)).re =
        Fintype.card n * (basisInner (productBasis bM fun _ : E ↦ b) Ψ Ψ).re := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Complex.re_sum, sum_basisInner_wilsonLine Λ μ hD hU matter bM hb]
    rw [Complex.re_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : ∑ q : n × n, (basisInner (productBasis bM fun _ : E ↦ b)
      ((system Λ matter).wilsonLine p q.1 q.2 Ψ) (K.fermionicHamiltonian τ
        ((system Λ matter).wilsonLine p q.1 q.2 Ψ))).re =
        Fintype.card n * ((basisInner (productBasis bM fun _ : E ↦ b) Ψ
          (K.fermionicHamiltonian τ Ψ)).re +
            a₀ * C * p.length * (basisInner (productBasis bM fun _ : E ↦ b) Ψ Ψ).re) := by
    have h4 := LinearMap.congr_fun (sum_reverse_mul_fermionicHamiltonian_mul (K := K) (τ := τ)
      hE hC htr p hp) Ψ
    rw [Finset.sum_congr rfl fun q _ ↦ congrArg Complex.re
      (isAdjoint_wilsonLine bM μ hD hU Λ matter hb p q.1 q.2 Ψ _), ← Complex.re_sum, ← map_sum]
    rw [LinearMap.sum_apply] at h4
    refine (congrArg (fun z ↦ (basisInner (productBasis bM fun _ : E ↦ b) Ψ z).re) h4).trans ?_
    have h5 : (Fintype.card n : ℂ) = ((Fintype.card n : ℝ) : ℂ) := by push_cast; rfl
    have h6 : (a₀ * C * p.length : ℂ) = ((a₀ * C * p.length : ℝ) : ℂ) := by push_cast; rfl
    rw [← Nat.cast_smul_eq_nsmul ℂ, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, one_apply_eq_self, map_smul, map_add, map_smul, smul_eq_mul,
      smul_eq_mul, h5, h6, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul]
  rw [h2, h3] at h1
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h5 : Fintype.card n * ((pairEnergy bM μ K τ x y - a₀ * C * p.length) *
      (basisInner (productBasis bM fun _ : E ↦ b) Ψ Ψ).re) ≤ Fintype.card n *
        (basisInner (productBasis bM fun _ : E ↦ b) Ψ (K.fermionicHamiltonian τ Ψ)).re := by
    linarith
  exact le_of_mul_le_mul_left h5 hN

end YangMills

end LGT

end
