/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ElectricEnergy
import LGTLean.States.PEPS.Fermionic.ElectricInsertion

/-!
# The electric energy in a gauged fermionic projected entangled pair state

The electric energy `H_E = Σ_e Σ_J f_e(J) Π_J(e)` of a compact gauge group is an unbounded operator
(`LGT.CompactGroup.electricEnergy`). In the gauged state the field of the link `e` enters through
the action `V(e)` of the group on the virtual fermions at the source of `e`. Their Fock space has
finite dimension, so only the finitely many representations `J` that occur in it
(`LGT.FermionicPEPS.sourceLabels`) occur on the link. Therefore, for all real functions `f_e`,

* the gauged state is in the domain of `H_E`, and `H_E` acts as the insertion of
  `Σ_e Σ_J f_e(J) P_J(e)` between the gauging operators and the operators of the vertices, with
  `P_J(e)` the projection of the Fock space onto the part on which `V(e)` is a multiple of `D^J`
  (`LGT.FermionicPEPS.gaugedStateL2_mem_graph_electricEnergy`);
* its expectation value is an average over the probability density `p(𝒢)` of the gauge field, in the
  form of the source (`LGT.FermionicPEPS.expect_electricEnergy`) and, without an integral over the
  translations of the link, in terms of the insertion
  (`LGT.FermionicPEPS.expect_electricEnergy_insertion`).

The representations at the sources of the links are continuous and unitary, as in the source; the
lattice, the group, the numbers of modes and the operators at the vertices are arbitrary.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appe`, lines 552–587. The domain of
the operator is not discussed there (`docs/paper-gaps/zc17_gauged_fermionic_peps.tex`), and the
insertion is not in the source.

## Main definitions

* `LGT.FermionicPEPS.sourceLabels` — the representations at the source of a link.
* `LGT.FermionicPEPS.sourceEnergy` — the insertion `Σ_e Σ_J f_e(J) P_J(e)`.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock GroupElement
open scoped FermionFock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (T : FermionicPEPS Λ Dm Dout Din) (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] (hDout : ∀ e, Continuous (Dout e))
  (hU : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ)
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : CompactGroup.IrrepFamily G d)

variable (n s) in
/-- The projection `P_J(e)` of the Fock space onto the part on which the group acts at the source
of the link `e` by a multiple of `D^J`. -/
def sourceProj (e : E) (J : ι) : Fock (Mode n r s) →L[ℂ] Fock (Mode n r s) :=
  CompactGroup.isotypicProj μ (isUnitaryRep_sourceRep n s hDout hU e) R J

variable (n s) in
/-- **The representations that occur at the source of the link `e`**: finitely many, since the Fock
space has finite dimension. -/
def sourceLabels (e : E) : Finset ι :=
  (CompactGroup.isProjectionFamily_isotypicProj μ
    (isUnitaryRep_sourceRep n s hDout hU e) R).finite_setOf_ne_zero.toFinset

theorem sourceProj_eq_zero {e : E} {J : ι} (h : J ∉ sourceLabels n s μ hDout hU R e) :
    sourceProj n s μ hDout hU R e J = 0 := by
  rw [sourceLabels, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
  exact h

variable (n s) in
/-- **The electric energy on the virtual level**, `Σ_e Σ_J f_e(J) P_J(e)`, a finite sum. -/
def sourceEnergy (f : E → ι → ℝ) : Fock (Mode n r s) →L[ℂ] Fock (Mode n r s) :=
  ∑ e, ∑ J ∈ sourceLabels n s μ hDout hU R e, (f e J : ℂ) • sourceProj n s μ hDout hU R e J

variable {R} in
/-- **Vectors that transform like a basis of `D^{J'}`** under the group at the source of `e` are
fixed by `P_J(e)` for `J = J'` and annihilated for `J ≠ J'`. -/
theorem sourceProj_apply_of_transform [DecidableEq ι] {e : E} {J' : ι}
    {w : d J' → Fock (Mode n r s)}
    (hw : ∀ h m, sourceAct n s Dout e h (w m) = ∑ k, R.rep J' h k m • w k) (J : ι) (m : d J') :
    sourceProj n s μ hDout hU R e J (w m) = if J = J' then w m else 0 :=
  CompactGroup.isotypicProj_apply_of_transform μ _ R hw J m

/-- On a state in the representation `J` at the source of the link `e` the electric energy of this
link is the number `f(J)`. -/
theorem sum_sourceProj_apply_of_forall [DecidableEq ι] (f : ι → ℝ) {e : E} {J : ι}
    {v : Fock (Mode n r s)}
    (h : ∀ J', sourceProj n s μ hDout hU R e J' v = if J' = J then v else 0) :
    ∑ J' ∈ sourceLabels n s μ hDout hU R e, (f J' : ℂ) • sourceProj n s μ hDout hU R e J' v =
      (f J : ℂ) • v := by
  simp only [h, smul_ite, smul_zero, Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · have h2 := h J
    rw [sourceProj_eq_zero μ hDout hU R h1, _root_.zero_apply, ite_eq_left rfl] at h2
    rw [← h2, smul_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The group at the source of `e` acts on a virtual fermion at the source of `e`. -/
theorem sourceAct_cdag_self (e : E) (h : G) (a : r e) (x : Fock (Mode n r s)) :
    sourceAct n s Dout e h (cdag (.inr (.inl ⟨e, a⟩)) x) =
      ∑ b, Dout e h b a • cdag (.inr (.inl ⟨e, b⟩)) (sourceAct n s Dout e h x) := by
  change secondQ (localMatrix (1, Pi.mulSingle e (Dout e h), 1)) _ = _
  have h1 : ∀ b, localMatrix (n := n) (s := s) (1, Pi.mulSingle e (Dout e h), 1) b
      (.inr (.inl ⟨e, a⟩)) = Sum.elim (fun _ ↦ 0) (Sum.elim
        (fun b ↦ blockDiagonal' (Pi.mulSingle e (Dout e h)) b ⟨e, a⟩) fun _ ↦ 0) b := by
    rintro (b | b | b) <;> rfl
  simp only [secondQ_cdag_apply, h1, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul,
    Finset.sum_const_zero, zero_add, add_zero]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single e fun e' he ↦ Finset.sum_eq_zero fun b _ ↦ by
    rw [blockDiagonal'_apply_ne _ _ _ he, zero_smul]]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [blockDiagonal'_apply_eq, Pi.mulSingle_eq_same]; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The group at the source of `e` does not act on the other fermions. -/
theorem sourceAct_cdag_of_ne (e : E) (h : G) {i : Mode n r s}
    (hi : ∀ a, i ≠ .inr (.inl ⟨e, a⟩)) (x : Fock (Mode n r s)) :
    sourceAct n s Dout e h (cdag i x) = cdag i (sourceAct n s Dout e h x) := by
  change secondQ (localMatrix (1, Pi.mulSingle e (Dout e h), 1)) _ = _
  have h1 : ∀ b, localMatrix (n := n) (s := s) (1, Pi.mulSingle e (Dout e h), 1) b i =
      if b = i then 1 else 0 := by
    intro b
    rw [← Matrix.one_apply, ← map_one localMatrix]
    rcases b with b | ⟨e', b⟩ | b <;> rcases i with i | ⟨e'', i⟩ | i <;> try rfl
    change blockDiagonal' (Pi.mulSingle e (Dout e h)) ⟨e', b⟩ ⟨e'', i⟩ =
      blockDiagonal' (1 : ∀ e, Matrix (r e) (r e) ℂ) ⟨e', b⟩ ⟨e'', i⟩
    have he : e'' ≠ e := by
      rintro rfl
      exact hi i rfl
    rcases eq_or_ne e' e'' with rfl | he'
    · rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, Pi.mulSingle_eq_of_ne he, Pi.one_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ he', blockDiagonal'_apply_ne _ _ _ he']
  simp only [secondQ_cdag_apply, h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

theorem sourceEnergy_apply (f : E → ι → ℝ) (v : Fock (Mode n r s)) :
    sourceEnergy n s μ hDout hU R f v = ∑ e, ∑ J ∈ sourceLabels n s μ hDout hU R e,
      (f e J : ℂ) • sourceProj n s μ hDout hU R e J v := by
  simp only [sourceEnergy, _root_.sum_apply, _root_.smul_apply]

variable [SecondCountableTopology G]

/-- **The projection `Π_J(e)` of a link acts on the state of the vertices as `P_J(e)`.** -/
theorem linkRepProj_linkedStateL2 (e : E) (J : ι) (v : Fock (Mode n r s)) :
    (CompactGroup.linkRepProj μ (Fock (Mode n r s)) R e J).val (T.linkedStateL2 μ hDout v) =
      T.linkedStateL2 μ hDout (sourceProj n s μ hDout hU R e J v) := by
  rw [sourceProj, ← sourceAverage_isotypicCoeff μ hDout R hU e J v]
  exact T.electricOp_linkedStateL2 μ hDout e _ v

/-- **The gauged state built on any state of the vertices is in the domain of the electric energy**,
for all real functions `f_e` of the representation. -/
theorem linkedStateL2_mem_graph_electricEnergy (f : E → ι → ℝ) (v : Fock (Mode n r s)) :
    (T.linkedStateL2 μ hDout v, T.linkedStateL2 μ hDout (sourceEnergy n s μ hDout hU R f v)) ∈
      (CompactGroup.electricEnergy μ (Fock (Mode n r s)) R f).graph := by
  convert CompactGroup.sum_mem_graph_electricEnergy μ (Fock (Mode n r s)) R (f := f)
    (s := sourceLabels n s μ hDout hU R) (Ψ := T.linkedStateL2 μ hDout v) (fun e J hJ ↦ ?_) using 2
  · simp only [sourceEnergy, sum_apply, smul_apply, map_sum, map_smul,
      T.linkRepProj_linkedStateL2 μ hDout hU R]
  · rw [T.linkRepProj_linkedStateL2 μ hDout hU R, sourceProj_eq_zero μ hDout hU R hJ, zero_apply,
      map_zero]

/-- **The gauged state is in the domain of the electric energy**, which acts on it as an insertion
on the virtual level. -/
theorem gaugedStateL2_mem_graph_electricEnergy (f : E → ι → ℝ) :
    (T.gaugedStateL2 μ hDout,
        T.linkedStateL2 μ hDout (sourceEnergy n s μ hDout hU R f (T.vertexProduct 1))) ∈
      (CompactGroup.electricEnergy μ (Fock (Mode n r s)) R f).graph :=
  T.linkedStateL2_mem_graph_electricEnergy μ hDout hU R f _

include hU in
/-- **The expectation value of the electric energy in the gauged state**, for any compact group and
any real `f_e`: with `c_e = Σ_J f_e(J) d_J conj χ_J`, `J` in the finite set of the representations
at the source of `e`, `⟨H_E⟩` is
`Σ_e ∫ D𝒢 ∫ c_e(h) ⟨ψ(𝒢[e ↦ h 𝒢(e)])|ψ(𝒢)⟩ dμ(h) / ⟨ψ(𝒢)|ψ(𝒢)⟩ p(𝒢)`. Source: arXiv:1710.11013,
appendix `appe`, lines 552–587. -/
theorem expect_electricEnergy (f : E → ι → ℝ)
    {Φ : Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ)}
    (hΦ : (T.gaugedStateL2 μ hDout, Φ) ∈
      (CompactGroup.electricEnergy μ (Fock (Mode n r s)) R f).graph) :
    ⟪T.gaugedStateL2 μ hDout, Φ⟫_ℂ / ⟪T.gaugedStateL2 μ hDout, T.gaugedStateL2 μ hDout⟫_ℂ =
      ∑ e, ∫ g, (∫ h, CompactGroup.energyCoeff R (f e) (sourceLabels n s μ hDout hU R e) h *
            fockInner _ (T.backgroundState (Function.update g e (h * g e)))
              (T.backgroundState g) ∂μ) /
          fockInner _ (T.backgroundState g) (T.backgroundState g) *
            (density (Measure.pi fun _ : E ↦ μ) T.backgroundState g : ℂ)
              ∂Measure.pi fun _ : E ↦ μ :=
  CompactGroup.inner_electricEnergy μ _ R (T.memLp_backgroundState μ hDout 2) (fun e J hJ ↦ by
    have h1 := T.linkRepProj_linkedStateL2 μ hDout hU R e J (T.vertexProduct 1)
    rw [sourceProj_eq_zero μ hDout hU R hJ, zero_apply, map_zero] at h1
    exact h1) hΦ

/-- **The expectation value of the electric energy as an average of one matrix element on the
virtual level**: `⟨H_E⟩` is the average over `p` of
`⟨ψ(𝒢)|∏_e ω(e) 𝒰_𝒢 (Σ_e Σ_J f_e(J) P_J(e)) ∏_x A(x)|Ω⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`. -/
theorem expect_electricEnergy_insertion (f : E → ι → ℝ)
    {Φ : Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ)}
    (hΦ : (T.gaugedStateL2 μ hDout, Φ) ∈
      (CompactGroup.electricEnergy μ (Fock (Mode n r s)) R f).graph) :
    ⟪T.gaugedStateL2 μ hDout, Φ⟫_ℂ / ⟪T.gaugedStateL2 μ hDout, T.gaugedStateL2 μ hDout⟫_ℂ =
      ∫ g, fockInner _ (T.backgroundState g) (T.linkProduct (gaugingOps Dout g
            (sourceEnergy n s μ hDout hU R f (T.vertexProduct 1)))) /
          fockInner _ (T.backgroundState g) (T.backgroundState g) *
            (density (Measure.pi fun _ : E ↦ μ) T.backgroundState g : ℂ)
              ∂Measure.pi fun _ : E ↦ μ := by
  have hψ := T.memLp_backgroundState μ hDout 2
  have h1 := (CompactGroup.electricEnergy μ (Fock (Mode n r s)) R f).mem_graph_snd_inj hΦ
    (T.gaugedStateL2_mem_graph_electricEnergy μ hDout hU R f) rfl
  -- the finite sum of the projections is a bounded operator with the value `Φ`
  let A : Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ]
      Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) :=
    ∑ e, ∑ J ∈ sourceLabels n s μ hDout hU R e,
      (f e J : ℂ) • (CompactGroup.linkRepProj μ (Fock (Mode n r s)) R e J).val
  have h2 : A (T.gaugedStateL2 μ hDout) =
      T.linkedStateL2 μ hDout (sourceEnergy n s μ hDout hU R f (T.vertexProduct 1)) := by
    simp only [A, sourceEnergy, sum_apply, smul_apply, map_sum, map_smul,
      ← T.linkRepProj_linkedStateL2 μ hDout hU R, linkedStateL2_vertexProduct]
  rw [h1, ← h2]
  refine expect_eq_integral_div hψ (A := A.toLinearMap) ?_ fun g h ↦ by
    rw [h, ← inner_eq_fockInner, inner_zero_left]
  change ⟪T.gaugedStateL2 μ hDout, A (T.gaugedStateL2 μ hDout)⟫_ℂ = _
  rw [h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp, T.coeFn_linkedStateL2 μ hDout
    (sourceEnergy n s μ hDout hU R f (T.vertexProduct 1))] with g h3 h4
  rw [h4, gaugedStateL2, h3, inner_eq_fockInner]

end FermionicPEPS

end LGT

end
