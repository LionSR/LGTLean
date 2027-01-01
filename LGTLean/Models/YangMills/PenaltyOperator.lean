/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ChargePenalty
import LGTLean.Models.YangMills.LoopOperator
import LGTLean.Net.BasisL2
import LGTLean.Reduction.GroundStateBox
import LGTLean.Reduction.LocalTail

/-!
# A gap on all states from a gap on the gauge-invariant states

Let `b` be an orthonormal eigenbasis of the electric energy of a link of a compact gauge group, with
the labels `κ`, and let the pure theory on a finite lattice with the links `E` act on `ℓ²(E → κ)`:

`H = d + T`, `d(k) = Σ_e a_e ev(k_e)`, `T = Σ_p (β_p tr W_p + β̄_p tr W_p†)`.

The gauge transformations are isometries of this space, and the penalty

`R = λ Σ_v Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h)†)/2)`

is a bounded self-adjoint operator (`LGT.YangMills.penaltyOperator`) that commutes with every cutoff
of the electric energies of the links (`LGT.YangMills.IsLinkBasis.cut_penaltyOperator`).

**Main result** (`LGT.YangMills.IsLinkBasis.exists_finset_isGappedGroundState`). Let `Ω` be a
normalized gauge-invariant eigenvector, `H Ω = E₀ Ω`, with a gap `Δ` on the gauge-invariant states:

`E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩`

for the gauge-invariant finite combinations `y` of products of representative functions. **This gap
is a hypothesis.** Then `E₀` is a lower bound of `H` on all states, and `Ω` is a ground state of
`H + R` with the gap `Δ` on **all** states, if `λ ≥ 32 Δ`. The finite set `s ⊆ G` is that of
`LGT.YangMills.exists_finset_penalized_projection`; it does not depend on the lattice. This is the
analogue of `LGT.CompactQED.isGappedGroundState_penalized` for every compact gauge group.

## Main definitions

* `LGT.YangMills.configBasis` — the product basis of the states, indexed by `E → κ`.
* `LGT.YangMills.penaltyOperator` — the penalty on `ℓ²(E → κ)`.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

/-! ### Algebraic vectors and operators on `ℓ²` -/

section Algebraic

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {J : Module.Basis X ℂ M}

/-- A finitely supported function is an algebraic vector. -/
theorem exists_toL2_eq {y : ℓ²(X, ℂ)} (hy : (Function.support y).Finite) : ∃ x, toL2 J x = y := by
  refine ⟨J.repr.symm (Finsupp.ofSupportFinite y hy), lp.ext (funext fun k ↦ ?_)⟩
  rw [toL2_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- **An operator without matrix elements between `B` and its complement commutes with the cutoff to
`B`.** -/
theorem cut_extendL2 {A : Module.End ℂ M} {C : ℝ} (hA : IsL2Bounded J A C) {B : Set X}
    (h : ∀ k k', J.repr (A (J k)) k' ≠ 0 → (k ∈ B ↔ k' ∈ B)) (ψ : ℓ²(X, ℂ)) :
    cut B (extendL2 J A ψ) = extendL2 J A (cut B ψ) := by
  classical
  refine (denseRange_toL2 J).induction_on
    (p := fun ψ ↦ cut B (extendL2 J A ψ) = extendL2 J A (cut B ψ)) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  have key : (cut B ∘L extendL2 J A).toLinearMap ∘ₗ toL2 J =
      (extendL2 J A ∘L cut B).toLinearMap ∘ₗ toL2 J := by
    refine J.ext fun k ↦ lp.ext (funext fun k' ↦ ?_)
    change cut B (extendL2 J A (toL2 J (J k))) k' = extendL2 J A (cut B (toL2 J (J k))) k'
    have h1 : cut B (toL2 J (J k)) = if k ∈ B then toL2 J (J k) else 0 := by
      refine lp.ext (funext fun j ↦ ?_)
      by_cases hj : j ∈ B
      · rw [cut_apply_of_mem hj]
        split_ifs with hk
        · rfl
        · have : j ≠ k := fun h ↦ hk (h ▸ hj)
          simp [toL2_apply, this.symm]
      · rw [cut_apply_of_notMem hj]
        split_ifs with hk
        · have : j ≠ k := fun h ↦ hj (h ▸ hk)
          simp [toL2_apply, this.symm]
        · rfl
    rw [h1]
    by_cases hk' : k' ∈ B
    · rw [cut_apply_of_mem hk']
      split_ifs with hk
      · rfl
      · rw [map_zero, extendL2_toL2 hA, toL2_apply]
        by_contra hne
        exact hk ((h k k' hne).2 hk')
    · rw [cut_apply_of_notMem hk']
      split_ifs with hk
      · rw [extendL2_toL2 hA, toL2_apply]
        by_contra hne
        exact hk' ((h k k' (Ne.symm hne)).1 hk)
      · rw [map_zero]
        rfl
  exact LinearMap.congr_fun key x

/-- The energy of an algebraic vector. -/
theorem energyForm_toL2 {H : Module.End ℂ M} {d : X → ℝ} {S : Module.End ℂ M}
    (hH : ∀ k, H (J k) = (d k : ℂ) • J k + S (J k)) {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hT : ∀ x, T (toL2 J x) = toL2 J (S x)) (x : M) :
    energyForm d T (toL2 J x) = (basisInner J x (H x)).re := by
  classical
  have h1 : ∀ x, H x = J.constr ℂ (fun k ↦ (d k : ℂ) • J k) x + S x := fun x ↦ by
    refine LinearMap.congr_fun (J.ext (f₁ := H)
      (f₂ := J.constr ℂ (fun k ↦ (d k : ℂ) • J k) + S) fun k ↦ ?_) x
    rw [LinearMap.add_apply, Module.Basis.constr_basis, hH]
  have h2 : ∀ k, J.repr (J.constr ℂ (fun k ↦ (d k : ℂ) • J k) x) k = d k * J.repr x k := fun k ↦ by
    have h3 : FunLike.evalLinearMap ℂ (X →₀ ℂ) k ∘ₗ J.repr.toLinearMap ∘ₗ J.constr ℂ (fun k ↦ (d k : ℂ) • J k) =
        (d k : ℂ) • (FunLike.evalLinearMap ℂ (X →₀ ℂ) k ∘ₗ J.repr.toLinearMap) := by
      refine J.ext fun j ↦ ?_
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, LinearEquiv.coe_toLinearMap,
        map_smul, Module.Basis.repr_self, FunLike.evalLinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with h
      · rw [h]
      · simp
    simpa using LinearMap.congr_fun h3 x
  rw [h1, map_add, Complex.add_re, energyForm, hT, inner_toL2]
  congr 1
  rw [basisInner_eq_sum J subset_rfl, Complex.re_sum,
    tsum_eq_sum (s := (J.repr x).support) fun k hk ↦ by
      rw [toL2_apply, Finsupp.notMem_support_iff.1 hk]
      simp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h2, toL2_apply, mul_left_comm, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul']
  norm_cast

end Algebraic

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} (b : Module.Basis κ ℂ (Space D)) {V E : Type*} [Fintype V] [Fintype E]

variable (V E) in
/-- **The product basis of the states of the pure theory**, indexed by the configurations of the
links. -/
def configBasis : Module.Basis (E → κ) ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (pureBasis b V E).reindex (Equiv.uniqueProd (E → κ) (V → Unit))

theorem basisInner_configBasis :
    basisInner (configBasis b V E) = basisInner (pureBasis b V E) :=
  basisInner_reindex _ _

theorem configBasis_apply (k : E → κ) : configBasis b V E k = pureBasis b V E (default, k) := by
  rw [configBasis, Module.Basis.reindex_apply]
  rfl

theorem isAdjoint_configBasis_iff
    {A A' : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} :
    IsAdjoint (configBasis b V E) A A' ↔ IsAdjoint (pureBasis b V E) A A' := by
  rw [IsAdjoint, IsAdjoint, basisInner_configBasis]

variable [DecidableEq V] [DecidableEq E]

/-- **The penalty** `λ Σ_v Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h⁻¹))/2)` as a bounded operator on the
square-summable functions of the configurations. -/
def penaltyOperator (Λ : Lattice V E) (s : Finset G) (r : ℝ) :
    ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  extendL2 (configBasis b V E) ((r : ℂ) • ∑ v, vertexPenalty D Λ s v)

/-- The gauge transformation `h` at the vertex `v` on the square-summable functions of the
configurations. -/
def vertexGaugeL2 (Λ : Lattice V E) (v : V) (h : G) : ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  extendL2 (configBasis b V E) (vertexGauge D Λ v h)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (Λ : Lattice V E)

include hb

/-- The gauge transformations at a vertex are contractions. -/
theorem IsLinkBasis.isL2Bounded_vertexGauge (v : V) (g : G) :
    IsL2Bounded (configBasis b V E) (vertexGauge D Λ v g) 1 := fun x ↦ by
  refine le_of_eq ?_
  rw [one_mul, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toL2, norm_sq_toL2,
    (isAdjoint_configBasis_iff b).2 (isAdjoint_vertexGauge Λ v μ hD hU hb.haarInner_eq g),
    ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem IsLinkBasis.exists_isL2Bounded_penalty (s : Finset G) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ IsL2Bounded (configBasis b V E) ((r : ℂ) • ∑ v, vertexPenalty D Λ s v) C := by
  have h1 : IsL2Bounded (configBasis b V E) (1 : Module.End ℂ _) 1 := fun x ↦ by simp
  have h2 : ∀ v, IsL2Bounded (configBasis b V E) (vertexPenalty D Λ s v)
      (∑ _h ∈ s, (1 + ‖(-(1 / 2) : ℂ)‖ * (1 + 1))) := fun v ↦ by
    refine .sum _ fun h _ ↦ ?_
    rw [sub_eq_add_neg, ← neg_smul]
    exact h1.add (((hb.isL2Bounded_vertexGauge Λ v h).add
      (hb.isL2Bounded_vertexGauge Λ v h⁻¹)).smul _)
  exact ⟨_, by positivity, (IsL2Bounded.sum Finset.univ fun v _ ↦ h2 v).smul (r : ℂ)⟩

theorem IsLinkBasis.penaltyOperator_toL2 (s : Finset G) (r : ℝ)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    penaltyOperator b Λ s r (toL2 (configBasis b V E) x) =
      toL2 (configBasis b V E) (((r : ℂ) • ∑ v, vertexPenalty D Λ s v) x) := by
  obtain ⟨C, -, hC⟩ := hb.exists_isL2Bounded_penalty Λ s r
  exact extendL2_toL2 hC x

/-- The penalty is self-adjoint. -/
theorem IsLinkBasis.isSelfAdjoint_penaltyOperator (s : Finset G) (r : ℝ) :
    IsSelfAdjoint (penaltyOperator b Λ s r) := by
  obtain ⟨C, hC0, hC⟩ := hb.exists_isL2Bounded_penalty Λ s r
  have h1 : ∀ v g, IsAdjoint (configBasis b V E) (vertexGauge D Λ v g) (vertexGauge D Λ v g⁻¹) :=
    fun v g ↦ (isAdjoint_configBasis_iff b).2
      (isAdjoint_vertexGauge Λ v μ hD hU hb.haarInner_eq g)
  have h2 : ∀ (z : ℝ) {A : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))},
      IsAdjoint (configBasis b V E) A A →
        IsAdjoint (configBasis b V E) ((z : ℂ) • A) ((z : ℂ) • A) := fun z A hA ↦ by
    have := hA.smul (z : ℂ)
    rwa [Complex.star_def, Complex.conj_ofReal] at this
  have h3 : ∀ v, IsAdjoint (configBasis b V E) (vertexPenalty D Λ s v) (vertexPenalty D Λ s v) :=
    fun v ↦ .sum _ fun g _ ↦ by
      have h4 := (h1 v g).add (h1 v g⁻¹)
      rw [inv_inv, add_comm (vertexGauge D Λ v g⁻¹)] at h4
      have h5 := (IsAdjoint.one (b := configBasis b V E)).add (h2 (-(1 / 2)) h4)
      convert h5 using 1 <;> · push_cast; rw [neg_smul, ← sub_eq_add_neg]
  exact adjoint_extendL2 hC0 hC (h2 r (.sum _ fun v _ ↦ h3 v))

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- **The gauge transformations do not change the electric energies of the links.** -/
theorem IsLinkBasis.ev_eq_of_repr_vertexGauge_ne_zero [DecidableEq ι] (hT : IsColourBasis T)
    (v : V) (g : G) {k k' : E → κ}
    (h : (configBasis b V E).repr (vertexGauge D Λ v g (configBasis b V E k)) k' ≠ 0) (e : E) :
    ev (k e) = ev (k' e) := by
  have h1 : (configBasis b V E).repr (vertexGauge D Λ v g (configBasis b V E k)) k' =
      (pureBasis b V E).repr ((system Λ (noMatter V D)).gauge (Pi.mulSingle v g) |>.val
        (pureBasis b V E (default, k))) (default, k') := by
    rw [configBasis_apply, configBasis, Module.Basis.repr_reindex_apply]
    rfl
  rw [h1, repr_gauge_pureBasis] at h
  have h2 := Finset.prod_ne_zero_iff.1 h e (Finset.mem_univ e)
  dsimp only at h2
  set A : Module.End ℂ (Space D) := ((gaugeLink D).leftRight
    ((Pi.mulSingle v g : V → G) (Λ.src e), (Pi.mulSingle v g : V → G) (Λ.dst e))).val with hA
  have h3 : Commute (casimir T) A := by
    change Commute (casimir T) (leftHom D _ * rightHom D _)
    exact (commute_casimir_leftHom hT _).mul_right (commute_casimir_rightHom T _)
  have h4 : casimir T (A (b (k e))) = (ev (k e) : ℂ) • A (b (k e)) := by
    rw [← mul_apply_eq_comp, h3.eq, mul_apply_eq_comp, hb.casimir_eq, map_smul]
  have h5 := repr_apply_of_eigenbasis b hb.casimir_eq (A (b (k e))) (k' e)
  rw [h4, map_smul, Finsupp.smul_apply, smul_eq_mul] at h5
  exact Complex.ofReal_injective (mul_right_cancel₀ h2 h5)

/-- **The penalty commutes with every cutoff of the electric energies of the links.** -/
theorem IsLinkBasis.cut_penaltyOperator [DecidableEq ι] (hT : IsColourBasis T) (s : Finset G)
    (r : ℝ) {B : Set (E → κ)}
    (hB : ∀ k k' : E → κ, (∀ e, ev (k e) = ev (k' e)) → (k ∈ B ↔ k' ∈ B)) (ψ : ConfigL2 E κ) :
    cut B (penaltyOperator b Λ s r ψ) = penaltyOperator b Λ s r (cut B ψ) := by
  obtain ⟨C, -, hC⟩ := hb.exists_isL2Bounded_penalty Λ s r
  refine cut_extendL2 hC (fun k k' h ↦ ?_) ψ
  by_contra hne
  have h1 : ∀ v g, (configBasis b V E).repr (vertexGauge D Λ v g (configBasis b V E k)) k' = 0 :=
    fun v g ↦ by
      by_contra h2
      exact hne (hB k k' (hb.ev_eq_of_repr_vertexGauge_ne_zero Λ hT v g h2))
  have h2 : (configBasis b V E).repr (configBasis b V E k) k' = 0 := by
    have := h1 (Classical.choice (by
      by_contra hV
      rw [not_nonempty_iff] at hV
      simp at h)) 1
    simpa using this
  refine h ?_
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, vertexPenalty, LinearMap.sub_apply,
    LinearMap.add_apply, one_apply_eq_self, map_smul, map_sum, map_sub, map_add,
    Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.sub_apply, Finsupp.add_apply, h1, h2]
  simp

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- The magnetic energy of the lattice on the algebraic states. -/
theorem IsLinkBasis.sum_magneticOperator_toL2 {P : Type*} [Fintype P]
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) x) =
      toL2 (configBasis b V E) ((∑ p, loopTerm (noMatter V D) β plaq p) x) := by
  have h1 : ∀ x, toL2 (configBasis b V E) x = stateEmb b o V (Function.Embedding.refl E) x :=
    fun x ↦ by
      refine LinearMap.congr_fun ((pureBasis b V E).ext (f₁ := toL2 (configBasis b V E))
        (f₂ := stateEmb b o V (Function.Embedding.refl E)) fun q ↦ ?_) x
      have h2 : pureBasis b V E q = configBasis b V E q.2 := by
        rw [configBasis_apply]
        congr 1
      rw [stateEmb_pureBasis, h2, toL2_basis_eq_ketL2]
      congr 1
      funext e
      exact (ProductVacuum.extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) (Function.Embedding.refl E) q.2
        e).symm
  rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h2 := hb.magneticOperator_stateEmb (η := Function.Embedding.refl E) plaq β p x
  have h3 : (plaq p).2.steps.map (Prod.map (Function.Embedding.refl E) id) = (plaq p).2.steps := by
    conv_rhs => rw [← List.map_id (plaq p).2.steps]
    rfl
  rw [h1, h1, ← h2, h3]

/-! ### Gauge-invariant vectors -/

/-- The inner product with a gauge-invariant vector is invariant. -/
theorem IsLinkBasis.inner_toL2_vertexGauge {Ω : ConfigL2 E κ}
    (hΩ : ∀ v h, vertexGaugeL2 b Λ v h Ω = Ω) (v : V) (g : G)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ⟪Ω, toL2 (configBasis b V E) (vertexGauge D Λ v g x)⟫_ℂ =
      ⟪Ω, toL2 (configBasis b V E) x⟫_ℂ := by
  have h1 := adjoint_extendL2 zero_le_one (hb.isL2Bounded_vertexGauge Λ v g)
    ((isAdjoint_configBasis_iff b).2 (isAdjoint_vertexGauge Λ v μ hD hU hb.haarInner_eq g))
  rw [← extendL2_toL2 (hb.isL2Bounded_vertexGauge Λ v g), ← ContinuousLinearMap.adjoint_inner_left,
    h1]
  exact congrArg (fun z ↦ ⟪z, toL2 (configBasis b V E) x⟫_ℂ) (hΩ v g⁻¹)

/-- **The penalty vanishes on the gauge-invariant vectors.** -/
theorem IsLinkBasis.penaltyOperator_apply_eq_zero {Ω : ConfigL2 E κ}
    (hΩ : ∀ v h, vertexGaugeL2 b Λ v h Ω = Ω) (s : Finset G) (r : ℝ) :
    penaltyOperator b Λ s r Ω = 0 := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [← inner_ketL2, ← toL2_basis_eq_ketL2 (b := configBasis b V E) k,
    ← ContinuousLinearMap.adjoint_inner_left,
    (hb.isSelfAdjoint_penaltyOperator Λ s r).adjoint_eq, hb.penaltyOperator_toL2,
    ← inner_conj_symm]
  have h1 := hb.inner_toL2_vertexGauge Λ hΩ
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, vertexPenalty, LinearMap.sub_apply,
    LinearMap.add_apply, one_apply_eq_self, map_smul, map_sum, map_sub, map_add, inner_smul_right,
    inner_sum, inner_sub_right, inner_add_right, h1]
  ring_nf
  simp

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- The Hamiltonian on the product basis. -/
theorem IsLinkBasis.couplingHamiltonian_configBasis {P : Type*} [Fintype P] (a : E → ℝ)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (k : E → κ) :
    couplingHamiltonian Λ (noMatter V D) T a β plaq (configBasis b V E k) =
      ((∑ e, a e * ev (k e) : ℝ) : ℂ) • configBasis b V E k +
        (∑ p, loopTerm (noMatter V D) β plaq p) (configBasis b V E k) := by
  classical
  rw [LinearMap.sum_apply, configBasis_apply]
  exact (isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) β plaq hb.haarInner_eq hb.casimir_eq a).apply_basis (default, k)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- The coefficients of `H x`. -/
theorem IsLinkBasis.repr_couplingHamiltonian {P : Type*} [Fintype P] (a : E → ℝ)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (k : E → κ) :
    (configBasis b V E).repr (couplingHamiltonian Λ (noMatter V D) T a β plaq x) k =
      ((∑ e, a e * ev (k e) : ℝ) : ℂ) * (configBasis b V E).repr x k +
        (configBasis b V E).repr ((∑ p, loopTerm (noMatter V D) β plaq p) x) k := by
  classical
  refine LinearMap.congr_fun ((configBasis b V E).ext
    (f₁ := Finsupp.lapply k ∘ₗ (configBasis b V E).repr.toLinearMap ∘ₗ
      couplingHamiltonian Λ (noMatter V D) T a β plaq)
    (f₂ := ((∑ e, a e * ev (k e) : ℝ) : ℂ) • (Finsupp.lapply k ∘ₗ
      (configBasis b V E).repr.toLinearMap) + Finsupp.lapply k ∘ₗ
        (configBasis b V E).repr.toLinearMap ∘ₗ ∑ p, loopTerm (noMatter V D) β plaq p)
    fun j ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply, hb.couplingHamiltonian_configBasis,
    map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
  congr 1
  by_cases h : j = k
  · rw [h]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), mul_zero, mul_zero]

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- The energy of an algebraic state. -/
theorem IsLinkBasis.energyForm_toL2_coupling {P : Type*} [Fintype P] (a : E → ℝ)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    energyForm (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) x) =
        (basisInner (pureBasis b V E) x
          (couplingHamiltonian Λ (noMatter V D) T a β plaq x)).re := by
  rw [energyForm_toL2 (hb.couplingHamiltonian_configBasis Λ a β plaq)
    (hb.sum_magneticOperator_toL2 Λ plaq β), basisInner_configBasis]

/-- The energy of an algebraic state with the penalty. -/
theorem IsLinkBasis.energyForm_toL2_penalized {P : Type*} [Fintype P] (a : E → ℝ)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (s : Finset G) (r : ℝ)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    energyForm (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps + penaltyOperator b Λ s r)
        (toL2 (configBasis b V E) x) =
      (basisInner (pureBasis b V E) x (penalizedHamiltonian Λ T a β plaq s r x)).re := by
  rw [energyForm_toL2 (H := penalizedHamiltonian Λ T a β plaq s r)
    (S := ∑ p, loopTerm (noMatter V D) β plaq p + (r : ℂ) • ∑ v, vertexPenalty D Λ s v)
    (fun k ↦ ?_) fun x ↦ ?_, basisInner_configBasis]
  · rw [penalizedHamiltonian, LinearMap.add_apply, hb.couplingHamiltonian_configBasis,
      LinearMap.add_apply, add_assoc]
  · rw [_root_.add_apply, hb.sum_magneticOperator_toL2, hb.penaltyOperator_toL2,
      LinearMap.add_apply, map_add]

/-- A lower bound of the energies of the gauge-invariant states is one of the least energy. -/
theorem IsLinkBasis.le_leastEnergy_of_physical {P : Type*} [Fintype P] [DecidableEq ι]
    (hT : IsColourBasis T) {a : E → ℝ} (ha : ∀ e, 0 < a e) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) {E₀ : ℝ}
    (h : ∀ y ∈ (system Λ (noMatter V D)).physical, E₀ * (basisInner (pureBasis b V E) y y).re ≤
      (basisInner (pureBasis b V E) y
        (couplingHamiltonian Λ (noMatter V D) T a β plaq y)).re) :
    E₀ ≤ leastEnergy (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq) := by
  have h1 := minMaxValue_physical_zero_eq_leastEnergy μ hD hU hT ha β plaq
  rw [minMaxValue, rayleighBounds_eq (noMatterBasis V) μ hD hU hb.haarInner_eq] at h1
  rw [← h1]
  exact le_csInf (minMaxBoundsOn_physical_nonempty Λ b _) fun e he ↦
    le_of_mem_minMaxBoundsOn h he

/-- **A gap on all states from a gap on the gauge-invariant states**, for every compact gauge group,
without a cutoff. For all `d`, `a₀ > 0` and `Δ ≥ 0` there is a finite set `s ⊆ G` with the following
property. On a finite lattice with at most `d` link ends at a vertex let
`H = Σ_e a_e E_e² + Σ_p (β_p tr W_p + β̄_p tr W_p†)`, `a_e ≥ a₀`, and let `Ω` be a normalized
gauge-invariant vector with `H Ω = E₀ Ω`. **Hypothesis:** `Ω` has the gap `Δ` on the gauge-invariant
states, `E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩`. Then, for `λ ≥ 32 Δ`,

* `E₀` is a lower bound of `H` on all states;
* `Ω` is a ground state with the gap `Δ` on all states of `H + R`, where `R` is the penalty
  `λ Σ_v Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h)†)/2)`.

The set `s` does not depend on the lattice or on the coefficients `β_p`. -/
theorem IsLinkBasis.exists_finset_isGappedGroundState.{uV, uE, uP} [DecidableEq ι]
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (d : ℕ) {a₀ : ℝ}
    (ha₀ : 0 < a₀) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ s : Finset G, ∀ {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] (Λ : Lattice V E) {a : E → ℝ}, (∀ e, a₀ ≤ a e) →
      (∀ v, Λ.linkDegree Finset.univ v ≤ d) →
      ∀ {P : Type uP} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) {r : ℝ}, 32 * Δ ≤ r →
      ∀ {Ω : ConfigL2 E κ} {E₀ : ℝ}, ‖Ω‖ = 1 → (∀ v h, vertexGaugeL2 b Λ v h Ω = Ω) →
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω k = E₀ * Ω k) →
      (∀ y ∈ (system Λ (noMatter V D)).physical,
        E₀ * ‖toL2 (configBasis b V E) y‖ ^ 2 + Δ * (‖toL2 (configBasis b V E) y‖ ^ 2 -
          ‖⟪Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2) ≤
            energyForm (fun k ↦ ∑ e, a e * ev (k e))
              (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) y)) →
      (∀ y : ConfigL2 E κ, (Function.support y).Finite → E₀ * ‖y‖ ^ 2 ≤
        energyForm (fun k ↦ ∑ e, a e * ev (k e))
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) y) ∧
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, a e * ev (k e))
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps + penaltyOperator b Λ s r) Ω E₀ Δ := by
  obtain ⟨s, hs⟩ := exists_finset_penalized_projection.{_, _, uV, uE, uP} μ hD hU hT hTh
    hb.haarInner_eq d (d / a₀) hΔ
  refine ⟨s, ?_⟩
  intro V E _ _ _ _ Λ a ha hd P _ β plaq r hr Ω E₀ hΩ1 hΩg hΩe hgap
  have ha' : ∀ e, 0 < a e := fun e ↦ ha₀.trans_le (ha e)
  have hw : ∀ v, endWeight Λ a v ≤ d / a₀ := fun v ↦ by
    have h1 : ∀ e, (a e)⁻¹ ≤ a₀⁻¹ := fun e ↦ inv_anti₀ ha₀ (ha e)
    have h2 : endWeight Λ a v ≤ Λ.linkDegree Finset.univ v * a₀⁻¹ := by
      rw [endWeight, Lattice.linkDegree]
      push_cast
      rw [add_mul, ← nsmul_eq_mul, ← nsmul_eq_mul]
      exact add_le_add (Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ h1 e)
        (Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ h1 e)
    refine h2.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd v) (inv_pos.2 ha₀).le
  set J := configBasis b V E with hJ
  set H := couplingHamiltonian Λ (noMatter V D) T a β plaq with hH
  have hN : ∀ x, ‖toL2 J x‖ ^ 2 = (basisInner (pureBasis b V E) x x).re := fun x ↦ by
    rw [norm_sq_toL2, hJ, basisInner_configBasis]
  have hform : ∀ x, energyForm (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 J x) =
        (basisInner (pureBasis b V E) x (H x)).re := hb.energyForm_toL2_coupling Λ a β plaq
  have hform' : ∀ x, energyForm (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps + penaltyOperator b Λ s r) (toL2 J x) =
        (basisInner (pureBasis b V E) x (penalizedHamiltonian Λ T a β plaq s r x)).re :=
    hb.energyForm_toL2_penalized Λ a β plaq s r
  have hphys : ∀ y ∈ (system Λ (noMatter V D)).physical,
      E₀ * (basisInner (pureBasis b V E) y y).re ≤ (basisInner (pureBasis b V E) y (H y)).re :=
    fun y hy ↦ by
      have h1 := hgap y hy
      rw [hform, hN] at h1
      have h2 := norm_inner_le_norm (𝕜 := ℂ) Ω (toL2 J y)
      rw [hΩ1, one_mul] at h2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [hN] at h3
      have h4 := mul_nonneg hΔ (sub_nonneg.2 h3)
      linarith
  have hE₀ : E₀ ≤ leastEnergy (noMatterBasis V) μ H :=
    hb.le_leastEnergy_of_physical Λ hT ha' β plaq hphys
  obtain ⟨R, hR1, hR2, hRc, hRp, hRφ, hRb⟩ := hs Λ ha' hd hw β plaq hr hE₀
  refine ⟨fun y hy ↦ ?_, hΩ1, fun k ↦ ?_, fun y hy hy0 ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := exists_toL2_eq (J := J) hy
    rw [hform, hN]
    exact mul_le_re_basisInner_of_le_leastEnergy (noMatterBasis V) μ hD hU (noMatter V D) β plaq hT
      ha' hb.haarInner_eq hE₀ x
  · rw [_root_.add_apply, hb.penaltyOperator_apply_eq_zero Λ hΩg, add_zero]
    exact hΩe k
  · obtain ⟨x, rfl⟩ := exists_toL2_eq (J := J) hy
    change _ ≤ energyForm _ _ _
    rw [hform', hN]
    refine mul_le_of_projection_of_functional (φ := (innerₛₗ ℂ Ω) ∘ₗ toL2 J) hR1 hR2 hRc
      (hRφ _ (hb.inner_toL2_vertexGauge Λ hΩg)) (fun z hz hz0 ↦ ?_) hRb hy0
    have h6 := hgap z ((hRp _).1 hz)
    rw [hform, hN, show ⟪Ω, toL2 J z⟫_ℂ = 0 from hz0, norm_zero] at h6
    rw [penalizedHamiltonian_apply_of_mem Λ β plaq s r ((hRp _).1 hz)]
    linarith

end YangMills

end LGT
