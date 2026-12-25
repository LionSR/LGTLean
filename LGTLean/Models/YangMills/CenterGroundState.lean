/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CenterLines
import LGTLean.Models.YangMills.PlaquettePotential
import LGTLean.Reduction.CommutingSymmetry

/-!
# The centre symmetry of the ground state

Let `γ_e` be central elements of the gauge group on the links `e` of a finite lattice, which the
representation maps to numbers, `D(γ_e) = θ_e 1`, and let `W = ∏_e L_e(γ_e)` be the product of the
left translations on the square-summable functions (`LGT.YangMills.translationL2`).

* A Wilson loop changes by its phase, `W W(l) = φ(l) W(l) W`
  (`LGT.YangMills.IsLinkBasis.translationL2_loopOperator`). So `W` commutes with the magnetic energy
  of the plaquettes `p` with `φ(∂p) = 1`.
* `W` commutes with the gauge transformations and with the penalty for static charges.
* If `φ(∂p) = 1` for all plaquettes, a ground state `Ω` with a gap satisfies `W Ω = c Ω`
  (`LGT.YangMills.IsLinkBasis.exists_translationL2_eq_smul`), and **the expectation value of every
  Wilson loop with `φ(l) ≠ 1` in `Ω` is zero**
  (`LGT.YangMills.IsLinkBasis.inner_loopOperator_eq_zero`).

For the links between two neighbouring columns of a torus, `φ(∂p) = 1` for all plaquettes, and
`φ(l) ≠ 1` for a loop that winds once around the torus. There is no cutoff, and the couplings are
arbitrary. The gap contains the uniqueness of the ground state, which is the hypothesis that fails
if the centre symmetry is broken.
-/

open ManyBody MeasureTheory LGT.FluxTail
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- Left translations by central elements commute with the gauge transformations. -/
theorem commute_fullTranslation_vertexGauge {γ : E → G} (hγ : ∀ e, γ e ∈ Subgroup.center G)
    (Λ : Lattice V E) (v : V) (g : G) :
    Commute (fullTranslation D V γ) (vertexGauge D Λ v g) := by
  rw [vertexGauge_eq]
  refine Finset.noncommProd_commute _ _ _ _ fun e _ ↦ ?_
  have h1 : Commute (leftHom D (γ e)) (vertexLink (D := D) Λ v e g) := by
    refine Commute.mul_right ?_ (commute_leftHom_rightHom _ _)
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 (hγ e)]
  change Commute ((linkTranslation D γ).lTensor _) (LinearMap.lTensor _ (siteEnd e _))
  rw [Commute, SemiconjBy, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul]
  congr 1
  change PiTensorProduct.map _ * PiTensorProduct.map _ =
    PiTensorProduct.map _ * PiTensorProduct.map _
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext e'
  rcases eq_or_ne e' e with rfl | he
  · rw [Pi.mulSingle_eq_same]
    exact h1.eq
  · rw [Pi.mulSingle_eq_of_ne he, mul_one, one_mul]

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {Λ : Lattice V E}

include hb

omit [DecidableEq V] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- A Wilson loop on the algebraic states. -/
theorem IsLinkBasis.loopOperator_toL2 {x : V} (p : Λ.Path x x)
    (f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    hb.loopOperator p.steps (toL2 (configBasis b V E) f) =
      toL2 (configBasis b V E) (lineTrace D V p.steps f) := by
  classical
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
  have h2 := hb.loopOperator_stateEmb (η := Function.Embedding.refl E) p f
  have h3 : p.steps.map (Prod.map (Function.Embedding.refl E) id) = p.steps := by
    conv_rhs => rw [← List.map_id p.steps]
    rfl
  rw [h1, h1, ← wilsonLoop_eq_lineTrace, ← h2, h3]

variable {γ : E → G} {θ : E → ℂˣ}

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
/-- **A Wilson loop changes by its phase** under the translations by `γ_e`, `D(γ_e) = θ_e 1`. -/
theorem IsLinkBasis.translationL2_loopOperator (hθ : ∀ e, D (γ e) = (θ e : ℂ) • 1) {x : V}
    (p : Λ.Path x x) (ψ : ConfigL2 E κ) :
    translationL2 b V γ (hb.loopOperator p.steps ψ) =
      (linePhase θ p.steps : ℂ) • hb.loopOperator p.steps (translationL2 b V γ ψ) := by
  classical
  refine (denseRange_toL2 (configBasis b V E)).induction_on
    (p := fun ψ ↦ translationL2 b V γ (hb.loopOperator p.steps ψ) =
      (linePhase θ p.steps : ℂ) • hb.loopOperator p.steps (translationL2 b V γ ψ)) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
  have h1 (f) : translationL2 b V γ (toL2 (configBasis b V E) f) =
      toL2 (configBasis b V E) (fullTranslation D V γ f) :=
    extendL2_toL2 (hb.isL2Bounded_fullTranslation γ) f
  rw [hb.loopOperator_toL2, h1, h1, hb.loopOperator_toL2, ← map_smul]
  exact congrArg _ (LinearMap.congr_fun (fullTranslation_mul_lineTrace hθ p.steps) f)

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
/-- The translations commute with the magnetic energy of a neutral plaquette. -/
theorem IsLinkBasis.translationL2_magneticOperator (hθ : ∀ e, D (γ e) = (θ e : ℂ) • 1) {x : V}
    {p : Λ.Path x x} (hp : linePhase θ p.steps = 1) (β : ℂ) (ψ : ConfigL2 E κ) :
    translationL2 b V γ (hb.magneticOperator β p.steps ψ) =
      hb.magneticOperator β p.steps (translationL2 b V γ ψ) := by
  have h1 : reverseSteps p.steps = p.reverse.steps := by
    rw [reverseSteps, Lattice.Path.steps_reverse]
  have h2 : linePhase θ p.reverse.steps = 1 := by
    rw [← h1, reverseSteps, linePhase_reverse, hp, inv_one]
  rw [IsLinkBasis.magneticOperator, h1, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, map_add, map_smul, map_smul,
    hb.translationL2_loopOperator hθ, hb.translationL2_loopOperator hθ, hp, h2, Units.val_one,
    one_smul, one_smul]

/-- The translations by central elements commute with the penalty for static charges. -/
theorem IsLinkBasis.translationL2_penaltyOperator (hγ : ∀ e, γ e ∈ Subgroup.center G)
    (s : Finset G) (r : ℝ) (ψ : ConfigL2 E κ) :
    translationL2 b V γ (penaltyOperator b Λ s r ψ) =
      penaltyOperator b Λ s r (translationL2 b V γ ψ) := by
  refine (denseRange_toL2 (configBasis b V E)).induction_on
    (p := fun ψ ↦ translationL2 b V γ (penaltyOperator b Λ s r ψ) =
      penaltyOperator b Λ s r (translationL2 b V γ ψ)) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
  have h1 (f) : translationL2 b V γ (toL2 (configBasis b V E) f) =
      toL2 (configBasis b V E) (fullTranslation D V γ f) :=
    extendL2_toL2 (hb.isL2Bounded_fullTranslation γ) f
  have h2 : Commute (fullTranslation D V γ) ((r : ℂ) • ∑ v, vertexPenalty D Λ s v) := by
    refine (Commute.sum_right _ _ _ fun v _ ↦ Commute.sum_right _ _ _ fun g _ ↦ ?_).smul_right _
    exact (Commute.one_right _).sub_right (((commute_fullTranslation_vertexGauge hγ Λ v g).add_right
      (commute_fullTranslation_vertexGauge hγ Λ v g⁻¹)).smul_right _)
  rw [hb.penaltyOperator_toL2, h1, h1, hb.penaltyOperator_toL2]
  exact congrArg _ (LinearMap.congr_fun h2.eq f)

omit [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure] in
/-- The translations have matrix elements only between configurations with the same electric
energies of the links. -/
theorem IsLinkBasis.ev_eq_of_translationL2_ne_zero [DecidableEq ι] (hT : IsColourBasis T)
    {x y : E → κ} (h : translationL2 b V γ (ketL2 y) x ≠ 0) (e : E) : ev (y e) = ev (x e) := by
  have h1 : translationL2 b V γ (ketL2 y) =
      toL2 (configBasis b V E) (fullTranslation D V γ (configBasis b V E y)) := by
    rw [← toL2_basis_eq_ketL2 (b := configBasis b V E) y]
    exact extendL2_toL2 (hb.isL2Bounded_fullTranslation γ) _
  rw [h1, toL2_apply, configBasis_apply, configBasis, Module.Basis.repr_reindex_apply] at h
  exact hb.ev_eq_of_repr_fullTranslation_ne_zero (V := V) (q := (default, y)) (p := (default, x)) hT
    h e

/-- **A ground state with a gap is an eigenvector of the centre translations** that change no
plaquette: `W Ω = c Ω`, `|c| = 1`. The gap is on all states, for the Hamiltonian with a penalty for
static charges, which follows from a gap on the gauge-invariant states
(`LGT.YangMills.IsLinkBasis.exists_finset_isGappedGroundState`). -/
theorem IsLinkBasis.exists_translationL2_eq_smul [DecidableEq ι] (hT : IsColourBasis T)
    (hγ : ∀ e, γ e ∈ Subgroup.center G) (hθ : ∀ e, D (γ e) = (θ e : ℂ) • 1) {P : Type*} [Fintype P]
    {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
    (hp : ∀ p, linePhase θ (plaq p).2.steps = 1) {s : Finset G} {r : ℝ} {Ω : ConfigL2 E κ}
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (hΩ : IsGappedGroundState (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps + penaltyOperator b Λ s r) Ω E₀ Δ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ translationL2 b V γ Ω = z • Ω := by
  have hfin (M : ℝ) : {k : E → κ | ∀ e, ev (k e) ≤ M}.Finite := by
    refine (Set.Finite.pi fun _ : E ↦ hb.finite M).subset fun k hk e _ ↦ hk e
  refine hΩ.exists_map_eq_smul_of_commute hΔ ?_ (B := fun M ↦ {k | ∀ e, ev (k e) ≤ M})
    (fun M ↦ hfin M) (fun M N h k hk e ↦ (hk e).trans (by exact_mod_cast h)) (fun k ↦ ?_)
    (hb.norm_translationL2_apply V γ) (fun ψ ↦ ?_) (fun x y h ↦ ?_) fun y ↦ ?_
  · exact (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _).add
      (hb.isSelfAdjoint_penaltyOperator Λ s r)
  · obtain ⟨M, hM⟩ := exists_nat_ge (∑ e, |ev (k e)|)
    exact ⟨M, fun e ↦ (le_abs_self _).trans ((Finset.single_le_sum (f := fun e ↦ |ev (k e)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e)).trans hM)⟩
  · rw [_root_.add_apply, _root_.add_apply, map_add, hb.translationL2_penaltyOperator hγ,
      _root_.sum_apply, _root_.sum_apply, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ hb.translationL2_magneticOperator hθ (hp p) _ _
  · exact Finset.sum_congr rfl fun e _ ↦ by rw [hb.ev_eq_of_translationL2_ne_zero hT h e]
  · obtain ⟨M, hM⟩ := exists_nat_ge (∑ e, |ev (y e)|)
    refine (hfin M).subset fun x hx e ↦ ?_
    rw [← hb.ev_eq_of_translationL2_ne_zero hT hx e]
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun e ↦ |ev (y e)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e)).trans hM)

/-- **The expectation value of a Wilson loop with a nontrivial phase is zero** in a ground state
with a gap, if the translations change no plaquette. -/
theorem IsLinkBasis.inner_loopOperator_eq_zero [DecidableEq ι] (hT : IsColourBasis T)
    (hγ : ∀ e, γ e ∈ Subgroup.center G) (hθ : ∀ e, D (γ e) = (θ e : ℂ) • 1) {P : Type*} [Fintype P]
    {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
    (hp : ∀ p, linePhase θ (plaq p).2.steps = 1) {s : Finset G} {r : ℝ} {Ω : ConfigL2 E κ}
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (hΩ : IsGappedGroundState (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps + penaltyOperator b Λ s r) Ω E₀ Δ) {x : V}
    {l : Λ.Path x x} (hl : linePhase θ l.steps ≠ 1) : ⟪Ω, hb.loopOperator l.steps Ω⟫_ℂ = 0 := by
  obtain ⟨z, hz, h1⟩ := hb.exists_translationL2_eq_smul hT hγ hθ hp hΔ hΩ
  exact inner_apply_eq_zero_of_twisted (hb.norm_translationL2_apply V γ) hz h1
    (fun h ↦ hl (Units.ext h)) (hb.translationL2_loopOperator hθ l)

end YangMills

end LGT
