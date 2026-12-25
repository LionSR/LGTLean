/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VacuumGaugeInvariance
import LGTLean.Models.YangMills.VertexGauge
import LGTLean.Net.PenaltyProjection
import LGTLean.Realization.CompactLieAlgebra

/-!
# A penalty for static charges with few products of link operators

Let `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`, `a_e > 0`, be the Hamiltonian of the pure
theory with a compact gauge group `G` on a finite lattice, without a cutoff. Suppose that on the
gauge-invariant states the second min–max value of `H` is at least `E₀ + Δ`, with `E₀` the first
one. **This gap is a hypothesis**, and nothing is assumed about the states with static charges. For
a finite set `s ⊆ G` let

`H + λ Σ_v Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h)†)/2)`

(`LGT.YangMills.penalizedHamiltonian`), where `Θ_v(h)` is the gauge transformation by `h` at the
vertex `v`. The added term is bounded, nonnegative and local, and vanishes on the gauge-invariant
states. Each `Θ_v(h)` is one product of unitary operators of the links at `v`, so the number of
products at a vertex is at most `2 |s| + 1` and does not grow with a cutoff of the electric field.

**The penalty extends the gap to all states** (`LGT.YangMills.exists_finset_penalized_gap`): the
first min–max value of this operator on all states is `E₀`, and the second one is at least
`E₀ + Δ`, if `λ ≥ 32 Δ`. The set `s` depends on the group, its representation, `Δ` and bounds for
the number `d_v` of the link ends at a vertex and for the sums `w_v` of `1/a_e` over them. It does
not depend on the lattice or on the magnetic coefficients.

*Proof.* A state `y` that is orthogonal to the states invariant at `v` is split into parts with
`Σ_c 𝒢_v(T_c)² = q`. For large `q` the electric energy alone gives `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²`
(`LGT.YangMills.charge_cost`, and `E₀` is also the least energy of all states by
`LGT.YangMills.minMaxValue_physical_zero_eq_leastEnergy`). For the other `q` the penalty is at least
`λ/32` (`LGT.YangMills.exists_finset_vertexGauge`). The projections at different vertices commute.

For the group `U(1)`, one element `h = e^{2πi/K}` is enough
(`LGTLean/Examples/CompactQEDChargePenalty.lean`).

The statement is about min–max values on the algebraic states. That a ground state exists is not
part of it.

## Main definitions

* `LGT.YangMills.vertexPenalty`, `LGT.YangMills.penalizedHamiltonian`.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct ComplexOrder MatrixOrder

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

open scoped Matrix.Norms.L2Operator in
/-- A number above the Casimir matrix of Hermitian generators. -/
theorem exists_posSemidef_sub_sum {ι : Type*} [Fintype ι] {t : ι → Matrix n n ℂ}
    (ht : ∀ c, (t c).IsHermitian) :
    ∃ K : ℝ, 0 < K ∧ ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, t c * t c).PosSemidef := by
  set A := ∑ c, t c * t c with hA
  have hsa : IsSelfAdjoint A := by
    rw [hA, isSelfAdjoint_iff, star_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [star_mul, Matrix.star_eq_conjTranspose, (ht c).eq]
  refine ⟨‖A‖ + 1, by positivity, ?_⟩
  have h1 : A ≤ algebraMap ℝ (Matrix n n ℂ) ‖A‖ := hsa.le_algebraMap_norm_self
  have h2 := (Matrix.le_iff.1 h1).add (Matrix.PosSemidef.one (n := n) (R := ℂ))
  convert h2 using 1
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (D) in
/-- **The penalty at the vertex `v`**, `Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h⁻¹))/2)`. -/
def vertexPenalty (Λ : Lattice V E) (s : Finset G) (v : V) :
    Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  ∑ h ∈ s, (1 - (1 / 2 : ℂ) • (vertexGauge D Λ v h + vertexGauge D Λ v h⁻¹))

/-- **The Hamiltonian with the penalty** `λ Σ_v Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h⁻¹))/2)`. -/
def penalizedHamiltonian (Λ : Lattice V E) {ι P : Type*} [Fintype ι] [Fintype P]
    (T : ι → lieAlgebra D) (a : E → ℝ) (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)
    (s : Finset G) (r : ℝ) : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  couplingHamiltonian Λ (noMatter V D) T a β plaq + (r : ℂ) • ∑ v, vertexPenalty D Λ s v

/-- Gauge transformations at different vertices commute. -/
theorem commute_vertexGauge_of_ne (Λ : Lattice V E) {v w : V} (h : v ≠ w) (g g' : G) :
    Commute (vertexGauge D Λ v g) (vertexGauge D Λ w g') := by
  have h1 : (Pi.mulSingle v g : V → G) * Pi.mulSingle w g' = Pi.mulSingle w g' * Pi.mulSingle v g :=
    (Pi.mulSingle_commute (f := fun _ : V ↦ G) h g g').eq
  rw [Commute, SemiconjBy, vertexGauge_apply, vertexGauge_apply, ← Units.val_mul, ← map_mul, h1,
    map_mul, Units.val_mul]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The right electric field transforms in the adjoint representation. -/
theorem rightGen_Ad (g : G) (X : lieAlgebra D) :
    rightGen D (Ad D g X) * rightHom D g = rightHom D g * rightGen D X :=
  LinearMap.ext fun f ↦ by
    have h1 : ∀ f, rightHom D g f = inversion D (leftHom D g (inversion D f)) := fun f ↦ by
      rw [leftHom_apply, inversion_leftTranslate, inversion_inversion, rightHom_apply]
    have h := LinearMap.congr_fun (leftGen_Ad g X) (inversion D f)
    simp only [mul_apply_eq_comp] at h
    simp only [mul_apply_eq_comp, rightGen_apply, h1, inversion_inversion, h]

/-- **The divergence of the electric field transforms in the adjoint representation** under the
gauge transformations at its vertex. -/
theorem conj_vertexGauge_gauss (Λ : Lattice V E) (v : V) (g : G) (X : lieAlgebra D) :
    conjAlgEquiv ℂ ((system Λ (noMatter V D)).gauge (Pi.mulSingle v g))
      (gauss Λ (noMatter V D) 0 v X) = gauss Λ (noMatter V D) 0 v (Ad D g X) := by
  have hg : ∀ X, gauss Λ (noMatter V D) 0 v X =
      ∑ e with Λ.src e = v, (system Λ (noMatter V D)).linkEmb e (leftGen D X) +
        ∑ e with Λ.dst e = v, (system Λ (noMatter V D)).linkEmb e (rightGen D X) := fun X ↦ by
    rw [gauss_apply, GaugeSystem.gauss]
    simp
  rw [hg, hg, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [GaugeSystem.conj_gauge_linkEmb]
    congr 1
    refine conjAlgEquiv_eq_of_mul_eq ?_
    change vertexLink Λ v e g * leftGen D X = leftGen D (Ad D g X) * vertexLink Λ v e g
    symm
    rw [vertexLink, (Finset.mem_filter.1 he).2, Pi.mulSingle_eq_same, ← mul_assoc, leftGen_Ad,
      mul_assoc, (commute_leftGen_rightHom X _).eq, mul_assoc]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [GaugeSystem.conj_gauge_linkEmb]
    congr 1
    refine conjAlgEquiv_eq_of_mul_eq ?_
    change vertexLink Λ v e g * rightGen D X = rightGen D (Ad D g X) * vertexLink Λ v e g
    symm
    rw [vertexLink, (Finset.mem_filter.1 he).2, Pi.mulSingle_eq_same, ← mul_assoc,
      (commute_rightGen_leftHom _ _).eq, mul_assoc, rightGen_Ad, mul_assoc]

/-- **The size of the charge at `v` is invariant under the gauge transformations at `v`.** -/
theorem commute_sum_gauss_vertexGauge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) (Λ : Lattice V E) (v : V) (g : G) :
    Commute (∑ c, gauss Λ (noMatter V D) 0 v (T c) * gauss Λ (noMatter V D) 0 v (T c))
      (vertexGauge D Λ v g) := by
  refine (commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
    (u := (system Λ (noMatter V D)).gauge (Pi.mulSingle v g)) ?_).symm
  simp only [map_sum, map_mul, conj_vertexGauge_gauss]
  exact hT.sum_bilin_eq (hT.Ad g) ((LinearMap.mul ℂ (Module.End ℂ
    ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))).compl₁₂ (gauss Λ (noMatter V D) 0 v)
      (gauss Λ (noMatter V D) 0 v))

/-- The gauge-invariant states are those that are invariant at every vertex. -/
theorem mem_physical_iff_vertexGauge (Λ : Lattice V E)
    (y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    y ∈ (system Λ (noMatter V D)).physical ↔ ∀ v g, vertexGauge D Λ v g y = y := by
  rw [GaugeSystem.mem_physical_iff]
  refine ⟨fun h v g ↦ h _, fun h g ↦ ?_⟩
  let N : Subgroup (V → G) :=
    { carrier := {g | ((system Λ (noMatter V D)).gauge g).val y = y}
      one_mem' := by simp
      mul_mem' := fun {g g'} hg hg' ↦ by
        simp only [Set.mem_ofPred_eq] at hg hg' ⊢
        rw [map_mul, Units.val_mul, mul_apply_eq_comp, hg', hg]
      inv_mem' := fun {g} hg ↦ by
        simp only [Set.mem_ofPred_eq] at hg ⊢
        conv_lhs => rw [← hg]
        rw [← mul_apply_eq_comp, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
        rfl }
  exact Subgroup.pi_mem_of_mulSingle_mem (H := N) g fun v ↦ h v (g v)

/-- The penalty vanishes on the states that are invariant at the vertex. -/
theorem vertexPenalty_apply_eq_zero (Λ : Lattice V E) (s : Finset G) {v : V}
    {y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (h : ∀ g, vertexGauge D Λ v g y = y) :
    vertexPenalty D Λ s v y = 0 := by
  rw [vertexPenalty, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, h, h, one_apply_eq_self,
    ← two_smul ℂ y, smul_smul]
  norm_num

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

section Basis

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')

include hb in
/-- The form of the penalty. -/
theorem re_basisInner_vertexPenalty (Λ : Lattice V E) (s : Finset G) (v : V)
    (y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y (vertexPenalty D Λ s v y)).re =
      ∑ h ∈ s, ((basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y y).re -
        (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y
          (vertexGauge D Λ v h y)).re) := by
  rw [vertexPenalty, LinearMap.sum_apply, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have h1 : (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y
      (vertexGauge D Λ v h⁻¹ y)).re = (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y
        (vertexGauge D Λ v h y)).re := by
    rw [← isAdjoint_vertexGauge Λ v μ hD hU hb h, ← star_basisInner, Complex.star_def,
      Complex.conj_re]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, map_sub,
    map_smul, map_add, Complex.sub_re, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re, h1]
  ring

include hb in
theorem re_basisInner_vertexPenalty_nonneg (Λ : Lattice V E) (s : Finset G) (v : V)
    (y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    0 ≤ (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y
      (vertexPenalty D Λ s v y)).re := by
  set B := productBasis (noMatterBasis V) fun _ : E ↦ b with hB
  rw [re_basisInner_vertexPenalty μ hD hU hb]
  refine Finset.sum_nonneg fun h _ ↦ ?_
  have h1 := re_basisInner_self_nonneg (b := B) (vertexGauge D Λ v h y - y)
  have h2 : basisInner B (vertexGauge D Λ v h y) (vertexGauge D Λ v h y) = basisInner B y y := by
    rw [isAdjoint_vertexGauge Λ v μ hD hU hb h, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
      map_one, one_apply_eq_self]
  have h3 : (basisInner B (vertexGauge D Λ v h y) y).re =
      (basisInner B y (vertexGauge D Λ v h y)).re := by
    rw [← star_basisInner, Complex.star_def, Complex.conj_re]
  simp only [map_sub, LinearMap.sub_apply, Complex.sub_re, h2, h3] at h1
  linarith

end Basis

omit [MeasurableSpace G] [BorelSpace G] in
include hU in
/-- The divergence of the electric field preserves the span of an orbit of the gauge
transformations at the vertex. -/
theorem exists_finiteDimensional_gauss (hD : Continuous D) {ι : Type*} [Fintype ι]
    {T : ι → lieAlgebra D} (hTh : ∀ c, (T c).val.IsHermitian) (Λ : Lattice V E) (v : V)
    (y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ∃ W : Submodule ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
      FiniteDimensional ℂ W ∧ y ∈ W ∧ ∀ x ∈ W,
        (∑ c, gauss Λ (noMatter V D) 0 v (T c) * gauss Λ (noMatter V D) 0 v (T c)) x ∈ W := by
  set W := Submodule.span ℂ (Set.range fun g ↦ vertexGauge D Λ v g y) with hW
  have hmem : ∀ g, ∀ x ∈ W, vertexGauge D Λ v g x ∈ W := fun g x hx ↦ by
    have h1 : W ≤ W.comap (vertexGauge D Λ v g) := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨g', rfl⟩
      refine Submodule.subset_span ⟨g * g', ?_⟩
      simp only [map_mul, mul_apply_eq_comp]
    exact h1 hx
  have hgauss : ∀ c, ∀ x ∈ W, gauss Λ (noMatter V D) 0 v (T c) x ∈ W := fun c x hx ↦ by
    obtain ⟨γ, hγ⟩ := exists_isOneParameter hD hU (T c).property (hTh c)
    by_contra hne
    obtain ⟨φ, hφ, hφW⟩ := Submodule.exists_le_ker_of_notMem hne
    have h1 := (isFlowGenerator_vertexGauge Λ v hγ (T c).property x).map φ
    have h2 : (fun t ↦ φ (vertexGauge D Λ v (γ t) x)) = fun _ ↦ 0 := funext fun t ↦
      hφW (hmem _ x hx)
    rw [h2] at h1
    have h3 := congrFun (h1.unique (HasCurveDeriv.const (0 : ℂ))) 0
    simp only [hγ.map_zero, map_one, one_apply_eq_self, LinearMap.smul_apply, map_smul,
      smul_eq_mul, mul_eq_zero, Complex.I_ne_zero, false_or] at h3
    exact hφ h3
  refine ⟨W, ?_, Submodule.subset_span ⟨1, by simp⟩, fun x hx ↦ ?_⟩
  · obtain ⟨κ, _, c, z, h⟩ := hasContinuousOrbits_vertexGauge Λ v hD y
    have : W ≤ Submodule.span ℂ (Set.range z) := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      dsimp only
      rw [h]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range z)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range z)
    exact Submodule.finiteDimensional_of_le ‹_›
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun c _ ↦ hgauss c _ (hgauss c _ hx)

/-! ### The gap with the penalty -/

/-- The charge above which the electric energy exceeds `Δ`. -/
private theorem exists_charge_threshold {K : ℝ} (hK : 0 < K) (N d w Δ : ℝ) (hN : 0 ≤ N) :
    ∃ Q : ℝ, ∀ q, Q ≤ q → 0 ≤ q → 1 ≤ 2 * √(K * q) / (1 + 2 * N * K) - K * d - w * Δ := by
  have hc : 0 < 1 + 2 * N * K := by positivity
  set A := (1 + 2 * N * K) * (1 + K * d + w * Δ) / 2 with hA
  refine ⟨A ^ 2 / K, fun q hq hq0 ↦ ?_⟩
  have h1 : A ≤ √(K * q) := by
    refine Real.le_sqrt_of_sq_le ?_
    rwa [div_le_iff₀ hK, mul_comm] at hq
  have h2 : 1 + K * d + w * Δ ≤ 2 * √(K * q) / (1 + 2 * N * K) := by
    rw [le_div_iff₀ hc]
    linarith
  linarith

section Bounds

variable {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P] {T : ι → lieAlgebra D}
  (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (Λ : Lattice V E) {a : E → ℝ}
  (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (s : Finset G) (r : ℝ)

/-- The size of the charge at a vertex. -/
private def chargeSize (T : ι → lieAlgebra D) (Λ : Lattice V E) (v : V) :
    Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  ∑ c, gauss Λ (noMatter V D) 0 v (T c) * gauss Λ (noMatter V D) 0 v (T c)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
include hT in
private theorem commute_coupling_vertexGauge (v : V) (g : G) :
    Commute (couplingHamiltonian Λ (noMatter V D) T a β plaq) (vertexGauge D Λ v g) :=
  (commute_gauge_couplingHamiltonian (noMatter V D) hT a β plaq (Pi.mulSingle v g)).symm

private theorem commute_vertexGauge_proj (hD : Continuous D) (v w : V) (g : G) :
    Commute (vertexGauge D Λ v g) (vertexProj Λ w μ hD) := by
  by_cases h : v = w
  · subst h
    exact commute_vertexGauge_vertexProj Λ v μ hD g
  · exact commute_vertexProj Λ w μ hD fun g' ↦ commute_vertexGauge_of_ne Λ h g g'

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- What commutes with the gauge transformations at a vertex commutes with the penalty there. -/
private theorem commute_vertexPenalty (v : V)
    {Y : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (h : ∀ g, Commute Y (vertexGauge D Λ v g)) : Commute Y (vertexPenalty D Λ s v) :=
  .sum_right _ _ _ fun g _ ↦ (Commute.one_right _).sub_right
    (((h g).add_right (h g⁻¹)).smul_right _)

include hT in
/-- The projections commute with the Hamiltonian with the penalty. -/
private theorem commute_proj_penalized (hD : Continuous D) (v : V) :
    Commute (vertexProj Λ v μ hD) (penalizedHamiltonian Λ T a β plaq s r) :=
  (commute_vertexProj Λ v μ hD (commute_coupling_vertexGauge hT Λ β plaq v)).symm.add_right
    ((Commute.sum_right _ _ _ fun w _ ↦ commute_vertexPenalty Λ s w fun g ↦
      (commute_vertexGauge_proj μ Λ hD w v g).symm).smul_right _)

omit [MeasurableSpace G] [BorelSpace G] [DecidableEq ι] in
include hU hTh in
/-- What commutes with the gauge transformations at `v` commutes with the size of the charge. -/
private theorem commute_chargeSize (hD : Continuous D) (v : V)
    {Y : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (h : ∀ g, Commute Y (vertexGauge D Λ v g)) : Commute (chargeSize T Λ v) Y := by
  refine .sum_left _ _ _ fun c _ ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_isOneParameter hD hU (T c).property (hTh c)
  have h1 : Commute (gauss Λ (noMatter V D) 0 v (T c)) Y :=
    (isFlowGenerator_vertexGauge Λ v hγ (T c).property).commute_of_commute Complex.I_ne_zero
      (by rw [hγ.map_zero, map_one]) fun t ↦ h (γ t)
  exact h1.mul_left h1

omit [MeasurableSpace G] [BorelSpace G] in
include hU hTh hT in
private theorem commute_chargeSize_penalized (hD : Continuous D) (v : V) :
    Commute (chargeSize T Λ v) (penalizedHamiltonian Λ T a β plaq s r) := by
  refine (commute_chargeSize hU hTh Λ hD v
    (commute_coupling_vertexGauge hT Λ β plaq v)).add_right
      ((Commute.sum_right _ _ _ fun w _ ↦ ?_).smul_right _)
  by_cases h : w = v
  · subst h
    exact commute_vertexPenalty Λ s w fun g ↦ commute_sum_gauss_vertexGauge hT Λ w g
  · exact commute_chargeSize hU hTh Λ hD v fun g ↦
      (commute_vertexPenalty Λ s w fun g' ↦ commute_vertexGauge_of_ne Λ (Ne.symm h) g g').symm

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [DecidableEq ι] in
/-- The form of the Hamiltonian with the penalty. -/
private theorem re_basisInner_penalized
    (y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y
        (penalizedHamiltonian Λ T a β plaq s r y)).re =
      (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y
        (couplingHamiltonian Λ (noMatter V D) T a β plaq y)).re +
      r * ∑ v, (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y
        (vertexPenalty D Λ s v y)).re := by
  rw [penalizedHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_add, map_smul, map_sum, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]

include hb hT hTh in
/-- **The bound at one vertex**: on the states that are orthogonal to those invariant at `v` the
Hamiltonian with the penalty is at least `E₀ + Δ`. -/
private theorem mul_le_penalized_of_vertexProj_eq_zero (ha : ∀ e, 0 < a e) {r Δ E₀ Q K w : ℝ}
    {d : ℕ} (hr : 32 * Δ ≤ r) (hr0 : 0 ≤ r) (hΔ : 0 ≤ Δ) (hK0 : 0 < K)
    (hK : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, (T c).val * (T c).val).PosSemidef)
    (hQ : ∀ q, Q ≤ q → 0 ≤ q → 1 ≤ 2 * √(K * q) / (1 + 2 * Fintype.card n * K) - K * d - w * Δ)
    (hE₀ : E₀ ≤ leastEnergy (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq))
    (hE : ∀ x, E₀ * (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) x x).re ≤
      (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) x
        (couplingHamiltonian Λ (noMatter V D) T a β plaq x)).re)
    (v : V) (hd : Λ.linkDegree Finset.univ v ≤ d) (hw : endWeight Λ a v ≤ w)
    (hs : ∀ {q : ℝ} {y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}, q ≤ Q →
      vertexProj Λ v μ hD y = 0 → chargeSize T Λ v y = (q : ℂ) • y →
      (latticeInner (noMatterBasis V) μ y y).re ≤ 32 * ∑ h ∈ s,
        ((latticeInner (noMatterBasis V) μ y y).re -
          (latticeInner (noMatterBasis V) μ y (vertexGauge D Λ v h y)).re))
    {y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hy : vertexProj Λ v μ hD y = 0) :
    (E₀ + Δ) * (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y y).re ≤
      (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y
        (penalizedHamiltonian Λ T a β plaq s r y)).re := by
  set B := productBasis (noMatterBasis V) fun _ : E ↦ b with hB
  have hlat : ∀ x y, latticeInner (noMatterBasis V) μ x y = basisInner B x y :=
    latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb
  have hpen0 : ∀ v y, 0 ≤ (basisInner B y (vertexPenalty D Λ s v y)).re :=
    re_basisInner_vertexPenalty_nonneg μ hD hU hb Λ s
  have hadj : ∀ c, IsAdjoint B (gauss Λ (noMatter V D) 0 v (T c))
      (gauss Λ (noMatter V D) 0 v (T c)) := fun c ↦
    isAdjoint_gauss_zero (noMatterBasis V) μ hD hU (noMatter V D) hb v (hTh c)
  have hSadj : IsAdjoint B (chargeSize T Λ v) (chargeSize T Λ v) :=
    .sum _ fun c _ ↦ (hadj c).mul (hadj c)
  refine mul_le_of_eigenvectors hSadj (exists_finiteDimensional_gauss hU hD hTh Λ v)
    (commute_chargeSize_penalized hU hT hTh Λ β plaq s r hD v) (vertexProj_mul_self Λ v μ hD)
    (commute_chargeSize hU hTh Λ hD v fun g ↦ (commute_vertexGauge_proj μ Λ hD v v g).symm)
    (fun q z hz hRz ↦ ?_) hy
  by_cases hz0 : z = 0
  · simp [hz0]
  have hN := re_basisInner_self_pos (b := B) hz0
  have hq0 : 0 ≤ q := by
    have h1 : q * (basisInner B z z).re = ∑ c, (basisInner B (gauss Λ (noMatter V D) 0 v (T c) z)
        (gauss Λ (noMatter V D) 0 v (T c) z)).re := by
      rw [← Complex.re_ofReal_mul, ← smul_eq_mul, ← map_smul, ← hz, chargeSize,
        LinearMap.sum_apply, map_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [mul_apply_eq_comp, ← hadj c]
    have h2 : 0 ≤ q * (basisInner B z z).re := by
      rw [h1]
      exact Finset.sum_nonneg fun c _ ↦ re_basisInner_self_nonneg _
    exact nonneg_of_mul_nonneg_left h2 hN
  rw [re_basisInner_penalized]
  rcases le_total q Q with hqQ | hqQ
  · -- a small charge: the penalty
    have h1 := hs hqQ hRz hz
    simp only [hlat] at h1
    rw [← re_basisInner_vertexPenalty μ hD hU hb] at h1
    have h2 := Finset.single_le_sum (f := fun v ↦ (basisInner B z (vertexPenalty D Λ s v z)).re)
      (fun v _ ↦ hpen0 v z) (Finset.mem_univ v)
    have h3 := mul_le_mul_of_nonneg_left h2 hr0
    have h4 := mul_le_mul_of_nonneg_left h1 (div_nonneg hr0 (by norm_num : (0 : ℝ) ≤ 32))
    have h5 := mul_le_mul_of_nonneg_right hr hN.le
    have h6 := hE z
    linarith
  · -- a large charge: the electric energy
    have h1 := charge_cost (noMatterBasis V) μ hD hU (noMatter V D) β plaq hT hTh ha hK0 hK v hq0 hz
    rw [hlat, hlat] at h1
    have h0 := mul_le_mul_of_nonneg_right hE₀ hN.le
    have h2 := hQ q hqQ hq0
    have h3 : (Λ.linkDegree Finset.univ v : ℝ) ≤ d := by exact_mod_cast hd
    have hw0 : 0 ≤ endWeight Λ a v := add_nonneg
      (Finset.sum_nonneg fun e _ ↦ (inv_pos.2 (ha e)).le)
      (Finset.sum_nonneg fun e _ ↦ (inv_pos.2 (ha e)).le)
    have h4 : 1 + endWeight Λ a v * Δ ≤
        2 * √(K * q) / (1 + 2 * Fintype.card n * K) - K * Λ.linkDegree Finset.univ v := by
      have h5 := mul_le_mul_of_nonneg_left h3 hK0.le
      have h6 := mul_le_mul_of_nonneg_right hw hΔ
      linarith
    have h5 := (mul_le_mul_of_nonneg_right h4 hN.le).trans (h1.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left h0 _) hw0))
    have h6 : 0 ≤ r * ∑ v, (basisInner B z (vertexPenalty D Λ s v z)).re :=
      mul_nonneg hr0 (Finset.sum_nonneg fun v _ ↦ hpen0 v z)
    have h7 : Δ * (basisInner B z z).re ≤
        (basisInner B z (couplingHamiltonian Λ (noMatter V D) T a β plaq z)).re -
          E₀ * (basisInner B z z).re := by
      by_contra! hlt
      have h8 := mul_le_mul_of_nonneg_left hlt.le hw0
      linarith
    linarith

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- There is a gauge-invariant state, the state without flux. -/
theorem minMaxBoundsOn_physical_nonempty {κ : Type*} (b : Module.Basis κ ℂ (Space D))
    (H : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) :
    (minMaxBoundsOn (productBasis (noMatterBasis V) fun _ : E ↦ b) H
      (system Λ (noMatter V D)).physical 0).Nonempty := by
  have h0 : pureVacuum D V E ≠ 0 := pureVacuum_ne_zero
  have hW : Submodule.span ℂ {pureVacuum D V E} ≤ (system Λ (noMatter V D)).physical :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (pureVacuum_mem_physical Λ)
  have h1 : Module.finrank ℂ (Submodule.span ℂ {pureVacuum D V E}) = 0 + 1 :=
    finrank_span_singleton h0
  exact minMaxBoundsOn_nonempty hW h1

end Bounds

/-- **The penalty separates the gauge-invariant states**, for every compact gauge group and without
a cutoff. For all `d`, `w` and `Δ ≥ 0` there is a finite set `s ⊆ G` such that on every finite
lattice with at most `d` link ends at a vertex and sums of `1/a_e` over them of at most `w`, for all
magnetic coefficients, every lower bound `E₀` of the least energy, and `λ ≥ 32 Δ`, the
orthogonal projection `R` onto the gauge-invariant states commutes with the Hamiltonian with the
penalty, and the energies on its kernel are at least `E₀ + Δ`. Every linear functional that is
invariant under the gauge transformations has the same value at `y` and at `R y`. -/
theorem exists_finset_penalized_projection.{uV, uE, uP} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (d : ℕ) (w : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    ∃ s : Finset G, ∀ {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] (Λ : Lattice V E) {a : E → ℝ}, (∀ e, 0 < a e) →
      (∀ v, Λ.linkDegree Finset.univ v ≤ d) → (∀ v, endWeight Λ a v ≤ w) →
      ∀ {P : Type uP} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) {r : ℝ},
      32 * Δ ≤ r → ∀ {E₀ : ℝ},
      E₀ ≤ leastEnergy (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq) →
      ∃ R : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
        IsAdjoint (productBasis (noMatterBasis V) fun _ : E ↦ b) R R ∧ R * R = R ∧
        Commute R (penalizedHamiltonian Λ T a β plaq s r) ∧
        (∀ y, R y = y ↔ y ∈ (system Λ (noMatter V D)).physical) ∧
        (∀ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) →ₗ[ℂ] ℂ,
          (∀ v g y, φ (vertexGauge D Λ v g y) = φ y) → ∀ y, φ (R y) = φ y) ∧
        ∀ y, R y = 0 →
          (E₀ + Δ) * (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y y).re ≤
            (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y
              (penalizedHamiltonian Λ T a β plaq s r y)).re := by
  obtain ⟨K, hK0, hK⟩ := exists_posSemidef_sub_sum hTh
  obtain ⟨Q, hQ⟩ := exists_charge_threshold hK0 (Fintype.card n) d w Δ (Nat.cast_nonneg _)
  obtain ⟨s, hs⟩ := exists_finset_vertexGauge.{_, _, uV, uE} μ hD hU hT hTh Q
  refine ⟨s, ?_⟩
  intro V E _ _ _ _ Λ a ha hd hw P _ β plaq r hr E₀ hE₀
  have hE := mul_le_re_basisInner_of_le_leastEnergy (noMatterBasis V) μ hD hU (noMatter V D) β plaq
    hT ha hb hE₀
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  obtain ⟨R₀, hR₀1, hR₀2, hR₀c, hR₀f, hR₀φ, hR₀b⟩ := exists_projection_of_commuting
    (fun v ↦ isAdjoint_vertexProj Λ v μ hD hU hb) (fun v ↦ vertexProj_mul_self Λ v μ hD)
    (fun v w ↦ commute_vertexProj Λ w μ hD fun g ↦ (commute_vertexGauge_proj μ Λ hD w v g).symm)
    (commute_proj_penalized μ hT Λ β plaq s r hD)
    (fun v y hy ↦ mul_le_penalized_of_vertexProj_eq_zero μ hD hU hT hTh Λ β plaq s hb ha hr hr0 hΔ
      hK0 hK hQ hE₀ hE v (hd v) (hw v) (hs Λ v) hy) Finset.univ
  refine ⟨R₀, hR₀1, hR₀2, hR₀c _ fun v _ ↦ commute_proj_penalized μ hT Λ β plaq s r hD v,
    fun y ↦ ?_, fun φ hφ ↦ hR₀φ φ fun v _ y ↦ ?_, hR₀b⟩
  · rw [hR₀f, mem_physical_iff_vertexGauge]
    simp only [Finset.mem_univ, true_imp_iff]
    exact forall_congr' fun v ↦ vertexProj_eq_self_iff Λ v μ hD
  · rw [vertexProj, HasContinuousOrbits.dual_average]
    simp [hφ]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The penalty vanishes on the gauge-invariant states. -/
theorem penalizedHamiltonian_apply_of_mem {ι P : Type*} [Fintype ι] [Fintype P]
    {T : ι → lieAlgebra D} (Λ : Lattice V E) {a : E → ℝ} (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (s : Finset G) (r : ℝ)
    {y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hy : y ∈ (system Λ (noMatter V D)).physical) :
    penalizedHamiltonian Λ T a β plaq s r y =
      couplingHamiltonian Λ (noMatter V D) T a β plaq y := by
  rw [penalizedHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_eq_zero fun v _ ↦ vertexPenalty_apply_eq_zero Λ s
      ((mem_physical_iff_vertexGauge Λ y).1 hy v), smul_zero, add_zero]

/-- **The ground state energy and the gap with the penalty for static charges**, for every compact
gauge group and without a cutoff. For all numbers `d`, `w`, `Δ` there is a finite set `s ⊆ G` such
that on every finite lattice with at most `d` link ends at a vertex and with sums of `1/a_e` over
them of at most `w`, for all magnetic coefficients: if the second min–max value of `H` on the
gauge-invariant states is at least `E₀ + Δ`, with the first one `E₀`, then for `λ ≥ 32 Δ`

* the lowest min–max value of `H + λ Σ_v Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h)†)/2)` on **all** states is
  `E₀`;
* the second one is at least `E₀ + Δ`.

The gap on the gauge-invariant states is a hypothesis. -/
theorem exists_finset_penalized_gap.{uV, uE, uP} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian)
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (d : ℕ) (w : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ s : Finset G, ∀ {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] (Λ : Lattice V E) {a : E → ℝ}, (∀ e, 0 < a e) →
      (∀ v, Λ.linkDegree Finset.univ v ≤ d) → (∀ v, endWeight Λ a v ≤ w) →
      ∀ {P : Type uP} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) {r : ℝ}, 32 * Δ ≤ r →
      let H := couplingHamiltonian Λ (noMatter V D) T a β plaq
      let H' := penalizedHamiltonian Λ T a β plaq s r
      let E₀ := minMaxValue (noMatterBasis V) μ H (system Λ (noMatter V D)).physical 0
      (∀ e ∈ rayleighBounds (noMatterBasis V) μ H (system Λ (noMatter V D)).physical 1,
        E₀ + Δ ≤ e) →
      minMaxValue (noMatterBasis V) μ H' ⊤ 0 = E₀ ∧
        ∀ e ∈ rayleighBounds (noMatterBasis V) μ H' ⊤ 1, E₀ + Δ ≤ e := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU hTh
  obtain ⟨s, hs⟩ := exists_finset_penalized_projection.{_, _, uV, uE, uP} μ hD hU hT hTh hb d w hΔ
  refine ⟨s, ?_⟩
  intro V E _ _ _ _ Λ a ha hd hw P _ β plaq r hr H H' E₀ hgap
  have hE₀ : E₀ = leastEnergy (noMatterBasis V) μ H :=
    minMaxValue_physical_zero_eq_leastEnergy μ hD hU hT ha β plaq
  obtain ⟨R₀, hR₀1, hR₀2, hR₀c, hphys, -, hR₀b⟩ := hs Λ ha hd hw β plaq hr hE₀.le
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hray : ∀ (A : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) L k,
      rayleighBounds (noMatterBasis V) μ A L k =
        minMaxBoundsOn (productBasis (noMatterBasis V) fun _ : E ↦ b) A L k :=
    rayleighBounds_eq (noMatterBasis V) μ hD hU hb
  have hval : ∀ (A : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) L k,
      minMaxValue (noMatterBasis V) μ A L k =
        minMaxValueOn (productBasis (noMatterBasis V) fun _ : E ↦ b) A L k := fun A L k ↦
    congrArg sInf (hray A L k)
  have hE : ∀ x, E₀ * (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) x x).re ≤
      (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) x (H x)).re := fun x ↦ by
    have h1 := bddBelow_rayleighBounds_of_nonneg (bM := noMatterBasis V) (μ := μ)
      (matter := noMatter V D) (β := β) (plaq := plaq) hD hU hT (fun e ↦ (ha e).le) ⊤ 0
    rw [hray] at h1
    rw [hE₀, leastEnergy, hval, re_basisInner_self]
    exact minMaxValueOn_top_mul_le h1 x
  have hagree : ∀ y ∈ (system Λ (noMatter V D)).physical, H' y = H y := fun y hy ↦
    penalizedHamiltonian_apply_of_mem Λ β plaq s r hy
  refine ⟨?_, fun e he ↦ ?_⟩
  · have hne : (minMaxBoundsOn (productBasis (noMatterBasis V) fun _ : E ↦ b) H
        (system Λ (noMatter V D)).physical 0).Nonempty :=
      minMaxBoundsOn_physical_nonempty Λ b H
    have hE₀' : E₀ = minMaxValueOn (productBasis (noMatterBasis V) fun _ : E ↦ b) H
        (system Λ (noMatter V D)).physical 0 := hval _ _ _
    rw [hval, hE₀']
    refine minMaxValueOn_zero_eq_of_projection hagree hne fun y ↦ ?_
    rw [← hE₀', re_basisInner_penalized]
    exact (hE y).trans (le_add_of_nonneg_right (mul_nonneg hr0 (Finset.sum_nonneg fun v _ ↦
      re_basisInner_vertexPenalty_nonneg μ hD hU hb Λ s v y)))
  · rw [hray] at he
    exact le_of_mem_minMaxBoundsOn_one hR₀1 hR₀2 hphys
      hR₀c hagree hR₀b
      (fun e he ↦ hgap e (by rwa [hray])) he

end YangMills

end LGT
