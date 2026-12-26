/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeInvariantVectors
import LGTLean.Net.ThermalFamily
import LGTLean.Realization.CasimirCounting
import LGTLean.Reduction.ThermalState

/-!
# The weight of the Polyakov loops in the pure gauge theory

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)` be the Hamiltonian without matter on a finite
lattice, for a compact matrix group and **without a truncation of the links**. A *pure Gibbs family*
(`LGT.YangMills.IsPureGibbs`) is an orthonormal basis `ψ_k` of eigenvectors of `H` on **all** square
summable states, without the Gauss law, with eigenvalues `λ_k` and weights
`p_k = e^{-b₀ λ_k} / z`, `Σ_k p_k = 1`.

The partition function on the states with the gauge transformation `Γ(g)`, `g : V → G`, is

`Z(g) = tr (e^{-b₀ H} Γ(g)) = Σ_k e^{-b₀ λ_k} ⟨ψ_k, Γ(g) ψ_k⟩` (`LGT.YangMills.loopWeight`).

In the path integral `g_v` is the holonomy around the Euclidean time at the vertex `v`, the Polyakov
loop, and `Z(g) dg` is the unnormalized law of the Polyakov loops. The series converges absolutely
(`LGT.YangMills.IsPureGibbs.summable_loopWeight`), `Z(1) = z` is the partition function without the
Gauss law, and `|Z(g)| ≤ z` (`LGT.YangMills.IsPureGibbs.norm_loopWeight_le`). That `Z(g) ≥ 0` is not
proved in this file.
-/

open ManyBody MeasureTheory
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

section Def

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) {V E P η : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] (Λ : Lattice V E) (a : E → ℝ)
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)

/-- **The electric energy of a basis state** of the links. -/
def pureEnergy (x : (V → Unit) × (E → κ)) : ℝ := ∑ e, a e * ev (x.2 e)

/-- **The magnetic energy** `Σ_p (β_p tr U_p + h.c.)` as a bounded operator. -/
def pureMagnetic : ℓ²((V → Unit) × (E → κ), ℂ) →L[ℂ] ℓ²((V → Unit) × (E → κ), ℂ) :=
  extendL2 (pureBasis b V E) (∑ p, loopTerm (noMatter V D) β plaq p)

/-- **The Gibbs state of the pure gauge theory without the Gauss law**: an orthonormal basis `ψ_k`
of eigenvectors of `H` with the eigenvalues `λ_k`, and `p_k = e^{-b₀ λ_k} / z`. -/
structure IsPureGibbs (b₀ : ℝ) (ψ : η → ℓ²((V → Unit) × (E → κ), ℂ)) (lam p : η → ℝ) (z : ℝ) :
    Prop where
  /-- The eigenvectors and their weights. -/
  thermal : IsThermalFamily (pureEnergy ev a) (pureMagnetic b Λ plaq β) b₀ ψ lam p z
  /-- They are a basis of all square-summable states. -/
  complete : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)

/-- **The weight of the Polyakov loops** `g`, `Z(g) = tr (e^{-b₀ H} Γ(g))`, in an orthonormal basis
`ψ_k` of eigenvectors of `H` with the eigenvalues `λ_k`. -/
def loopWeight (b₀ : ℝ) (ψ : η → ℓ²((V → Unit) × (E → κ), ℂ)) (lam : η → ℝ) (g : V → G) : ℂ :=
  ∑' k, (Real.exp (-(b₀ * lam k)) : ℂ) * ⟪ψ k, gaugeL2 b Λ g (ψ k)⟫_ℂ

end Def

section Bounds

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  {V E P η : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {b₀ z : ℝ} {ψ : η → ℓ²((V → Unit) × (E → κ), ℂ)} {lam p : η → ℝ}

namespace IsPureGibbs

variable (h : IsPureGibbs b ev Λ a plaq β b₀ ψ lam p z) (hb : IsLinkBasis μ hD hU T b ev o c₀)

include h

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
theorem exp_eq (k : η) : Real.exp (-(b₀ * lam k)) = z * p k := by
  rw [h.thermal.weight_eq, mul_div_cancel₀ _ h.thermal.pos.ne']

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The partition function without the Gauss law. -/
theorem hasSum_exp : HasSum (fun k ↦ Real.exp (-(b₀ * lam k))) z := by
  simpa only [h.exp_eq, mul_one] using h.thermal.hasSum.mul_left z

include hb

/-- The terms of the weight are bounded by those of the partition function. -/
theorem norm_term_le (g : V → G) (k : η) :
    ‖(Real.exp (-(b₀ * lam k)) : ℂ) * ⟪ψ k, gaugeL2 b Λ g (ψ k)⟫_ℂ‖ ≤
      Real.exp (-(b₀ * lam k)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ((norm_inner_le_norm _ _).trans ?_)
  rw [hb.norm_gaugeL2, h.thermal.orthonormal.1, one_mul]

/-- The series of the weight converges absolutely. -/
theorem summable_loopWeight (g : V → G) :
    Summable fun k ↦ (Real.exp (-(b₀ * lam k)) : ℂ) * ⟪ψ k, gaugeL2 b Λ g (ψ k)⟫_ℂ :=
  Summable.of_norm_bounded h.hasSum_exp.summable (h.norm_term_le hb g)

/-- **The weight of the Polyakov loops is at most the partition function.** -/
theorem norm_loopWeight_le (g : V → G) : ‖loopWeight b Λ b₀ ψ lam g‖ ≤ z :=
  tsum_of_norm_bounded h.hasSum_exp (h.norm_term_le hb g)

/-- The weight at the identity is the partition function. -/
theorem loopWeight_one : loopWeight b Λ b₀ ψ lam (1 : V → G) = z := by
  have h1 : ∀ f, gaugeL2 b Λ (1 : V → G) f = f := fun f ↦ by
    refine (denseRange_toL2 (pureBasis b V E)).induction_on
      (p := fun f ↦ gaugeL2 b Λ (1 : V → G) f = f) f
      (isClosed_eq (gaugeL2 b Λ _).continuous continuous_id) fun x ↦ ?_
    rw [hb.gaugeL2_toL2, map_one, Units.val_one, one_apply_eq_self]
  rw [loopWeight, ← (Complex.hasSum_ofReal.2 h.hasSum_exp).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [h1, inner_self_eq_norm_sq_to_K, h.thermal.orthonormal.1]
  simp

end IsPureGibbs

end Bounds

section Existence

universe uκ uV uE

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type uκ}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  {V : Type uV} {E : Type uE} {P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

omit [DecidableEq ι] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [Fintype V] [DecidableEq V]
  [DecidableEq E] in
theorem IsLinkBasis.pureEnergy_nonneg (hb : IsLinkBasis μ hD hU T b ev o c₀) (hc₀ : 0 ≤ c₀)
    (ha : ∀ e, 0 ≤ a e) (x : (V → Unit) × (E → κ)) : 0 ≤ pureEnergy ev a x :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (by
    by_cases hk : x.2 e = o
    · rw [hk, hb.ev_vacuum]
    · exact hc₀.trans (hb.le_ev _ hk))

omit [DecidableEq ι] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- The magnetic energy is self-adjoint. -/
theorem IsLinkBasis.isSelfAdjoint_pureMagnetic (hb : IsLinkBasis μ hD hU T b ev o c₀) :
    IsSelfAdjoint (pureMagnetic b Λ plaq β) := by
  classical
  have h := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) β plaq hb.haarInner_eq hb.casimir_eq fun _ ↦ 0
  refine isSelfAdjoint_extendL2 (h.isL2Bounded_sum Finset.univ) fun x y ↦ ?_
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ ↦ h.symm p x y

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The partition function of the electric energy is finite. -/
theorem IsLinkBasis.summable_exp_pureEnergy (hb : IsLinkBasis μ hD hU T b ev o c₀)
    (hT : IsColourBasis T) (ha : ∀ e, 0 < a e) {b₀ : ℝ} (hb₀ : 0 < b₀) :
    Summable fun x : (V → Unit) × (E → κ) ↦ Real.exp (-(b₀ * pureEnergy ev a x)) := by
  have h1 : ∀ e, Summable fun k ↦ Real.exp (-(b₀ * (a e * ev k))) := fun e ↦ by
    obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT (mul_pos hb₀ (ha e))
    exact (summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le)
      (hZ hb.haarInner_eq hb.casimir_eq)).congr fun k ↦ by rw [mul_assoc]
  have h2 := summable_exp_neg_sum (β := b₀) (u := fun e k ↦ a e * ev k) h1
  exact h2.comp_injective (i := Prod.snd) fun x y h ↦ Prod.ext (Subsingleton.elim _ _) h

/-- **The Gibbs state without the Gauss law exists** on every finite lattice, at every temperature
and for all couplings `a_e > 0` and `β_p`. -/
theorem IsLinkBasis.exists_isPureGibbs (hb : IsLinkBasis μ hD hU T b ev o c₀) (hc₀ : 0 ≤ c₀)
    (hT : IsColourBasis T) (ha : ∀ e, 0 < a e) {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ (η : Type (max uV uE uκ)) (ψ : η → ℓ²((V → Unit) × (E → κ), ℂ)) (lam p : η → ℝ) (z : ℝ),
      IsPureGibbs b ev Λ a plaq β b₀ ψ lam p z := by
  have hs := hb.summable_exp_pureEnergy (V := V) hT ha hb₀
  obtain ⟨η, ψ, lam, p, z, h1, -, h2, -⟩ := exists_isThermalFamily
    (hb.pureEnergy_nonneg (V := V) hc₀ fun e ↦ (ha e).le) hb₀ hs
    (hb.isSelfAdjoint_pureMagnetic (Λ := Λ) (plaq := plaq) (β := β)) ⊤
    (by simp) (fun h0 ↦ by
      classical
      have h3 : ketL2 ((fun _ ↦ (), fun _ ↦ o) : (V → Unit) × (E → κ)) ∈
        (⊤ : Submodule ℂ ℓ²((V → Unit) × (E → κ), ℂ)) := Submodule.mem_top
      rw [h0, Submodule.mem_bot] at h3
      have h4 := congrArg (fun f : ℓ²((V → Unit) × (E → κ), ℂ) ↦ f (fun _ ↦ (), fun _ ↦ o)) h3
      simp [ketL2_apply] at h4)
    (fun _ _ ↦ Submodule.mem_top) fun _ _ _ _ _ ↦ Submodule.mem_top
  exact ⟨η, ψ, lam, p, z, h1, fun x ↦ h2 x Submodule.mem_top⟩

end Existence

end YangMills

end LGT

end
