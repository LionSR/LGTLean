/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxCutoff
import LGTLean.Models.FluxMatter.Cutoff
import LGTLean.Models.FluxMatter.Leakage

/-!
# The error of truncated links in Abelian lattice gauge theory

The truncated links of the library (`LGT.AbelianFlux.cutoffLink`) with `K` the fluxes `l` with
`η l ≤ N` are the compressions of the untruncated links to these fluxes, for every function
`η : F → ℕ` that changes by at most one when the flux changes by `±u`: the absolute value for
`U(1)`, the distance to zero for `ℤ_N`. Hence the Hamiltonians with truncated links,
`LGT.FluxMatter.cutoffFermionicHamiltonian` with staggered fermions and
`LGT.FluxMatter.cutoffHamiltonian` with hard-core bosons, approximate the untruncated evolution on
any finite lattice: with `|t_e| + 2 ∑_{p ∋ e} |β_p| ≤ χ₀` for every link, a state of flux at most
`k` and the cutoff `N = k + r`, the error at time `T` is at most
`(√|E| (χ₀|T|)^{r+1}/(r+1)! + |E| (χ₀|T|)^{r+2}/(r+2)!) ‖x‖`
(`LGT.FluxMatter.evolution_cutoffFermionicHamiltonian`,
`LGT.FluxMatter.evolution_cutoffHamiltonian`).

*Source.* Zohar and Burrello, arXiv:1409.3085v2, lines 569–573, for the truncated link; Tong,
Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, `thm:truncate_ham`, lines
954–971, with the link variables truncated in place of the Hamiltonian.

## Main results

* `LGT.FluxMatter.isUnitary`, `LGT.FluxMatter.isFluxHeight`, `LGT.FluxMatter.isCutoffOf` — the
  hypotheses of `LGT.GaugeSystem.IsUnitary.truncation_links`.
* `LGT.FluxMatter.evolution_cutoffFermionicHamiltonian`,
  `LGT.FluxMatter.evolution_cutoffHamiltonian` — the error of the truncation.
-/

open Matrix ManyBody
open scoped TensorProduct lp Nat

noncomputable section

namespace LGT

namespace Lattice.Path

variable {V E : Type*} {Λ : Lattice V E} [DecidableEq E]

/-- A path that uses no link twice has flow `±1` through its links and `0` through the others. -/
theorem abs_flow_of_nodup : ∀ {x y : V} (p : Λ.Path x y), p.linkList.Nodup → ∀ e,
    |p.flow e| = if e ∈ p.linkList then 1 else 0
  | _, _, .nil _, _, e => by simp [flow, linkList]
  | _, _, .forward e' p, h, e => by
    rw [linkList_forward, List.nodup_cons] at h
    have ih := abs_flow_of_nodup p h.2 e
    by_cases he : e = e'
    · subst he
      rw [ite_eq_right h.1, abs_eq_zero] at ih
      simp [flow, ih]
    · simp [flow, he, ih]
  | _, _, .backward e' p, h, e => by
    rw [linkList_backward, List.nodup_cons] at h
    have ih := abs_flow_of_nodup p h.2 e
    by_cases he : e = e'
    · subst he
      rw [ite_eq_right h.1, abs_eq_zero] at ih
      simp [flow, ih]
    · simp [flow, he, ih]

theorem flow_ne_zero_iff_of_nodup {x y : V} (p : Λ.Path x y) (h : p.linkList.Nodup) (e : E) :
    p.flow e ≠ 0 ↔ e ∈ p.linkList := by
  rw [← abs_ne_zero, abs_flow_of_nodup p h]
  split_ifs with he <;> simp [he]

theorem abs_flow_le_one_of_nodup {x y : V} (p : Λ.Path x y) (h : p.linkList.Nodup) (e : E) :
    |p.flow e| ≤ 1 := by
  rw [abs_flow_of_nodup p h]
  split_ifs <;> simp

end Lattice.Path

namespace FluxMatter

open AbelianFlux HardCoreBoson

/-! ### One link and one site -/

section Site

variable {F : Type*} [AddCommGroup F] (u : F)

theorem isAdjoint_raise :
    IsAdjoint Finsupp.basisSingleOne (raise (𝕜 := ℂ) u) (lower u) := by
  classical
  refine basisInner_apply_of_basis fun k j ↦ ?_
  rw [← star_basisInner, basisInner_basis_left, basisInner_basis_left,
    Finsupp.coe_basisSingleOne, raise_single, lower_single]
  change star (Finsupp.single (k + u) (1 : ℂ) j) = Finsupp.single (j - u) (1 : ℂ) k
  rw [Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : k + u = j
  · rw [ite_eq_left h.symm, ite_eq_left (by rw [← h, add_sub_cancel_right]), star_one]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right (fun h' ↦ h (by rw [h', sub_add_cancel])), star_zero]

theorem raisesBy_raise {η : F → ℕ} (hη : ∀ l, η (l + u) ≤ η l + 1) :
    RaisesBy Finsupp.basisSingleOne η 1 (raise (𝕜 := ℂ) u) := fun k j hj ↦ by
  rw [Finsupp.coe_basisSingleOne, raise_single] at hj
  have h : k + u = j := by
    by_contra h; exact hj (Finsupp.single_eq_of_ne (Ne.symm h))
  exact h ▸ hη k

theorem raisesBy_lower {η : F → ℕ} (hη' : ∀ l, η (l - u) ≤ η l + 1) :
    RaisesBy Finsupp.basisSingleOne η 1 (lower (𝕜 := ℂ) u) := fun k j hj ↦ by
  rw [Finsupp.coe_basisSingleOne, lower_single] at hj
  have h : k - u = j := by
    by_contra h; exact hj (Finsupp.single_eq_of_ne (Ne.symm h))
  exact h ▸ hη' k

variable (η : F → ℕ) (N : ℕ)

/-- **The truncated raising operator is the compression of the raising operator.** -/
theorem raiseIn_eq : raiseIn (𝕜 := ℂ) u {l | η l ≤ N} =
    cutoffEnd Finsupp.basisSingleOne (fun l ↦ η l ≤ N) * raise u *
      cutoffEnd Finsupp.basisSingleOne fun l ↦ η l ≤ N :=
  Finsupp.basisSingleOne.ext fun l ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, cutoffEnd_basis, Finsupp.coe_basisSingleOne,
      raiseIn_single]
    by_cases h : η l ≤ N
    · rw [ite_eq_left h, raise_single, show Finsupp.single (l + u) (1 : ℂ) =
        Finsupp.basisSingleOne (l + u) by simp, cutoffEnd_basis]
      simp [h]
    · simp [h]

/-- The truncated lowering operator is the compression of the lowering operator. -/
theorem lowerIn_eq : lowerIn (𝕜 := ℂ) u {l | η l ≤ N} =
    cutoffEnd Finsupp.basisSingleOne (fun l ↦ η l ≤ N) * lower u *
      cutoffEnd Finsupp.basisSingleOne fun l ↦ η l ≤ N :=
  Finsupp.basisSingleOne.ext fun l ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, cutoffEnd_basis, Finsupp.coe_basisSingleOne,
      lowerIn_single]
    by_cases h : η l ≤ N
    · rw [ite_eq_left h, lower_single, show Finsupp.single (l - u) (1 : ℂ) =
        Finsupp.basisSingleOne (l - u) by simp, cutoffEnd_basis]
      simp [h]
    · simp [h]

theorem isAdjoint_annihilate :
    IsAdjoint Finsupp.basisSingleOne (annihilate ℂ) (create ℂ) := by
  refine basisInner_apply_of_basis fun k j ↦ ?_
  rw [← star_basisInner, basisInner_basis_left, basisInner_basis_left]
  cases k <;> cases j <;> simp

theorem isAdjoint_parity : IsAdjoint Finsupp.basisSingleOne (parity ℂ) (parity ℂ) := by
  refine basisInner_apply_of_basis fun k j ↦ ?_
  rw [← star_basisInner, basisInner_basis_left, basisInner_basis_left]
  cases k <;> cases j <;> simp [parity_single]

end Site

/-! ### The lattice -/

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

section Finite

variable [Finite V] [Finite E]

/-- **Abelian gauge theory with unbounded flux has unitary links and canonical fermions.** -/
theorem isUnitary : (system χ u hc Λ s).IsUnitary (τ (𝕜 := ℂ)) (configBasis F V E) :=
  GaugeSystem.isUnitary_tensor Λ (fun _ ↦ gaugeLink χ u hc) (fun v ↦ HardCoreBoson.matter c (s v))
    (fun _ ↦ Finsupp.basisSingleOne) (fun _ ↦ Finsupp.basisSingleOne)
    (fun _ _ _ ↦ isAdjoint_raise u) (fun _ ↦ GaugeLink.isInvertible_ofInverse _ _ _ _ _ _ _ _ _)
    (fun _ ↦ ⟨Matrix.ext fun _ _ ↦ by
        simp [Matrix.mul_apply, gaugeLink, GaugeLink.ofInverse, raise_mul_lower],
      Matrix.ext fun _ _ ↦ by
        simp [Matrix.mul_apply, gaugeLink, GaugeLink.ofInverse, lower_mul_raise]⟩)
    (fun _ _ ↦ isAdjoint_annihilate) (fun _ ↦ isAdjoint_parity)
    (fun v ↦ isJWString_parity c (s v)) fun v ↦ isCAR c (s v)

variable {η : F → ℕ} (hη : ∀ l, η (l + u) ≤ η l + 1) (hη' : ∀ l, η (l - u) ≤ η l + 1)

include hη hη' in
/-- **The function `η` of the flux of a link is a height of the links.** -/
theorem isFluxHeight :
    (system χ u hc Λ s).IsFluxHeight (configBasis F V E) fun e q ↦ η (q.2 e) :=
  GaugeSystem.isFluxHeight_tensor Λ (fun _ ↦ gaugeLink χ u hc)
    (fun v ↦ HardCoreBoson.matter c (s v)) (fun _ ↦ Finsupp.basisSingleOne)
    (fun _ ↦ Finsupp.basisSingleOne) (f := fun _ ↦ η) (fun _ _ _ ↦ raisesBy_raise u hη)
    fun _ _ _ ↦ raisesBy_lower u hη'

/-- **The truncated links of the library are truncations of the untruncated ones** to the fluxes
with `η l ≤ N` before and after. -/
theorem isCutoffOf (η : F → ℕ) (N : ℕ) :
    (cutoffSystem χ u hc {l | η l ≤ N} Λ s).IsCutoffOf (system χ u hc Λ s) (configBasis F V E)
      (fun e q ↦ η (q.2 e)) N :=
  GaugeSystem.isCutoffOf_tensor Λ (fun _ ↦ cutoffLink χ u {l | η l ≤ N} hc)
    (fun _ ↦ gaugeLink χ u hc) (fun v ↦ HardCoreBoson.matter c (s v))
    (fun _ ↦ Finsupp.basisSingleOne) (fun _ ↦ Finsupp.basisSingleOne) (f := fun _ ↦ η)
    (fun _ _ _ ↦ raiseIn_eq u η N) fun _ _ _ ↦ lowerIn_eq u η N

end Finite

/-! ### The electric and mass terms -/

/-- The electric energy `f_e` of a link or the mass energy `m_v` of a vertex. -/
def diagTerms (f : E → F → ℝ) (m : V → ℝ) : E ⊕ V → Module.End ℂ (StateSpace ℂ F V E) :=
  Sum.elim (fun e ↦ (system χ u hc Λ s).linkEmb e (fluxOperator fun l ↦ (f e l : ℂ)))
    fun v ↦ (system χ u hc Λ s).matterEmb v ((m v : ℂ) • number ℂ)

theorem sum_diagTerms_configBasis [Fintype V] [Fintype E] (f : E → F → ℝ) (m : V → ℝ)
    (q : Config F V E) :
    (∑ i, diagTerms χ u hc Λ s f m i) (configBasis F V E q) =
      (diagEnergy f m q : ℂ) • configBasis F V E q := by
  rw [configBasis_apply, Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sum_apply]
  simp only [diagTerms, Sum.elim_inl, Sum.elim_inr, fluxOperator_tensorBasis, map_smul,
    LinearMap.smul_apply, number_tensorBasis, smul_smul]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, diagEnergy]
  push_cast
  congr 2
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

/-! ### The theory with staggered fermions -/

section Fermions

variable [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ) (m : V → ℝ) (t : E → ℂ)

/-- **The Hamiltonian with staggered fermions is the electric and mass energy plus the loop and
hopping terms with their adjoints.** -/
theorem hermitianFermionicHamiltonian_eq :
    hermitianFermionicHamiltonian χ u hc Λ s plaq β f m t =
      ∑ i, diagTerms χ u hc Λ s f m i +
        ∑ a, GaugeSystem.fluxTerms (system χ u hc Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath t a := by
  rw [hermitianFermionicHamiltonian, fermionicHamiltonian_eq]
  simp only [Fintype.sum_sum_type, PureFlux.withReverse, Sum.elim_inl, Sum.elim_inr,
    GaugeSystem.fluxTerms, Finset.sum_add_distrib, diagTerms]
  simp only [add_assoc]
  rfl

variable (K : Set F) [DecidablePred (· ∈ K)]

/-- **The Hermitian Hamiltonian with truncated links and staggered fermions**, with the couplings of
`LGT.FluxMatter.hermitianFermionicHamiltonian`. -/
abbrev hermitianCutoffFermionicHamiltonian : Module.End ℂ (StateSpace ℂ F V E) :=
  cutoffFermionicHamiltonian χ u hc K Λ s (PureFlux.withReverse Λ plaq)
    (Sum.elim β fun p ↦ star (β p)) (fun e l ↦ (f e l : ℂ)) (fun v ↦ (m v : ℂ)) t
    fun e ↦ star (t e)

theorem hermitianCutoffFermionicHamiltonian_eq :
    hermitianCutoffFermionicHamiltonian χ u hc Λ s plaq β f m t K =
      ∑ i, diagTerms χ u hc Λ s f m i +
        ∑ a, GaugeSystem.fluxTerms (cutoffSystem χ u hc K Λ s) (τ (𝕜 := ℂ)) plaq β Λ.linkPath
          t a := by
  rw [hermitianCutoffFermionicHamiltonian, cutoffFermionicHamiltonian_eq]
  simp only [Fintype.sum_sum_type, PureFlux.withReverse, Sum.elim_inl, Sum.elim_inr,
    GaugeSystem.fluxTerms, Finset.sum_add_distrib, diagTerms]
  simp only [add_assoc]
  rfl

variable {η : F → ℕ} (hη : ∀ l, η (l + u) ≤ η l + 1) (hη' : ∀ l, η (l - u) ≤ η l + 1)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup)

include hη hη' hplaq

/-- **The theory with truncated links generates exactly one unitary group.** -/
theorem existsUnique_isGeneratedBy_cutoffFermionicHamiltonian (N : ℕ) :
    ∃! U, IsGeneratedBy (configBasis F V E) U
      (hermitianCutoffFermionicHamiltonian χ u hc Λ s plaq β f m t {l | η l ≤ N}) := by
  rw [hermitianCutoffFermionicHamiltonian_eq]
  exact (isCutoffOf χ u hc Λ s η N).existsUnique_isGeneratedBy (isUnitary χ u hc Λ s)
    (isFluxHeight χ u hc Λ s hη hη') plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _)
    (sum_diagTerms_configBasis χ u hc Λ s f m)

/-- **Abelian lattice gauge theory with truncated links and staggered fermions approximates the
theory with unbounded flux.** Let `U` be the unitary group of the Hamiltonian with all fluxes and
`U'` that of the Hamiltonian with the links truncated to `η l ≤ k + r`. If
`|t_e| + 2 ∑_{p ∋ e} |β_p| ≤ χ₀` for every link and `x` has flux at most `k` on every link, then for
all times `T`
`‖U(T) x - U'(T) x‖ ≤ (√|E| (χ₀|T|)^{r+1}/(r+1)! + |E| (χ₀|T|)^{r+2}/(r+2)!) ‖x‖`. -/
theorem evolution_cutoffFermionicHamiltonian (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ₀ : ℝ}
    (hχ0 : 0 ≤ χ₀) (hχ : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ₀)
    {k r : ℕ} {U U' : UnitaryFlow ℓ²(Config F V E, ℂ)}
    (hU : IsGeneratedBy (configBasis F V E) U
      (hermitianFermionicHamiltonian χ u hc Λ s plaq β f m t))
    (hU' : IsGeneratedBy (configBasis F V E) U'
      (hermitianCutoffFermionicHamiltonian χ u hc Λ s plaq β f m t {l | η l ≤ k + r}))
    {x : ℓ²(Config F V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ η (q.2 e) ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤ (√(Fintype.card E) * ((χ₀ * |T|) ^ (r + 1) / (r + 1)!) +
      Fintype.card E * ((χ₀ * |T|) ^ (r + 2) / (r + 2)!)) * ‖x‖ := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  rw [hermitianCutoffFermionicHamiltonian_eq] at hU'
  exact (isUnitary χ u hc Λ s).truncation_links (isFluxHeight χ u hc Λ s hη hη')
    (isCutoffOf χ u hc Λ s η (k + r)) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (sum_diagTerms_configBasis χ u hc Λ s f m) hU hU' hχ0
    (fun e ↦ (GaugeSystem.fluxConstant_linkPath plaq β t e).trans_le
      ((le_of_eq (by simp [add_comm])).trans (hχ e))) hx T

end Fermions

/-! ### The theory with hard-core bosons -/

section Bosons

/-- A hopping term of hard-core bosons with the link truncated is the compression of the hopping
term. -/
theorem hopping_cutoffSystem [Finite V] [Finite E] {η : F → ℕ}
    (hη : ∀ l, η (l + u) ≤ η l + 1) (hη' : ∀ l, η (l - u) ≤ η l + 1) (N : ℕ) {x y : V}
    (p : Λ.Path x y) (hp : p.linkList.Nodup) :
    (cutoffSystem χ u hc {l | η l ≤ N} Λ s).hopping p =
      cutoffEnd (configBasis F V E) (fun q ↦ ∀ e ∈ p.linkList, η (q.2 e) ≤ N) *
        (system χ u hc Λ s).hopping p *
          cutoffEnd (configBasis F V E) fun q ↦ ∀ e ∈ p.linkList, η (q.2 e) ≤ N := by
  have hf := isFluxHeight χ u hc Λ s hη hη'
  have hS := isUnitary χ u hc Λ s
  have hC := isCutoffOf χ u hc Λ s η N
  have h1 := fun v a ↦ commute_cutoffEnd_of_raisesBy (hS.matter_adjoint v a).symm
    (l := p.linkList) (fun e _ ↦ hf.matter e v _) (fun e _ ↦ hf.matter e v _) N
  have h2 := fun v a ↦ commute_cutoffEnd_of_raisesBy (hS.matter_adjoint v a)
    (l := p.linkList) (fun e _ ↦ hf.matter e v _) (fun e _ ↦ hf.matter e v _) N
  have hcr : ∀ v a, (cutoffSystem χ u hc {l | η l ≤ N} Λ s).creation v a =
      (system χ u hc Λ s).creation v a := fun v a ↦ rfl
  have han : ∀ v a, (cutoffSystem χ u hc {l | η l ≤ N} Λ s).annihilation v a =
      (system χ u hc Λ s).annihilation v a := fun v a ↦ rfl
  simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
    Finset.sum_singleton, hcr, han, hC.wilsonLine_eq hS hf p hp]
  have e1 := (h1 x default).eq
  have e2 := (h2 y default).eq
  generalize cutoffEnd (configBasis F V E) (fun q ↦ ∀ e ∈ p.linkList, η (q.2 e) ≤ N) = C at *
  calc _ = ((system χ u hc Λ s).creation x default * C) *
        (system χ u hc Λ s).wilsonLine p default default *
          (C * (system χ u hc Λ s).annihilation y default) := by noncomm_ring
    _ = _ := by rw [← e1, e2]; noncomm_ring

/-- A hopping term of hard-core bosons along or against one link. -/
theorem hopping_cutoffSystem_link [Finite V] [Finite E] {η : F → ℕ}
    (hη : ∀ l, η (l + u) ≤ η l + 1) (hη' : ∀ l, η (l - u) ≤ η l + 1) (N : ℕ) {x y : V}
    (p : Λ.Path x y) {e : E} (hp : p.linkList = [e]) :
    (cutoffSystem χ u hc {l | η l ≤ N} Λ s).hopping p =
      cutoffEnd (configBasis F V E) (fun q ↦ η (q.2 e) ≤ N) * (system χ u hc Λ s).hopping p *
        cutoffEnd (configBasis F V E) fun q ↦ η (q.2 e) ≤ N :=
  (hopping_cutoffSystem χ u hc Λ s hη hη' N p (by rw [hp]; exact List.nodup_singleton e)).trans
    (congrArg (fun C ↦ C * _ * C) (cutoffEnd_congr fun q ↦ by simp [hp]))

/-- The reversed Wilson loop with the links truncated, with the truncation of the loop. -/
theorem wilsonLoop_reverse_cutoffSystem [Finite V] [Finite E] {η : F → ℕ}
    (hη : ∀ l, η (l + u) ≤ η l + 1) (hη' : ∀ l, η (l - u) ≤ η l + 1) (N : ℕ) {x : V}
    (p : Λ.Path x x) (hp : p.linkList.Nodup) :
    (cutoffSystem χ u hc {l | η l ≤ N} Λ s).wilsonLoop p.reverse =
      cutoffEnd (configBasis F V E) (fun q ↦ ∀ e ∈ p.linkList, η (q.2 e) ≤ N) *
        (system χ u hc Λ s).wilsonLoop p.reverse *
        cutoffEnd (configBasis F V E) fun q ↦ ∀ e ∈ p.linkList, η (q.2 e) ≤ N :=
  ((isCutoffOf χ u hc Λ s η N).wilsonLoop_eq (isUnitary χ u hc Λ s)
    (isFluxHeight χ u hc Λ s hη hη') p.reverse
    (by rw [Lattice.Path.linkList_reverse]; exact List.nodup_reverse.2 hp)).trans
    (congrArg (fun C ↦ C * _ * C) (cutoffEnd_congr fun q ↦ by
      simp [Lattice.Path.linkList_reverse]))

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ) (m : V → ℝ) (t : E → ℂ)

/-- **The Hermitian Hamiltonian with truncated links and hard-core bosons**, with the couplings of
`LGT.FluxMatter.hermitianHamiltonian`. -/
abbrev hermitianCutoffHamiltonian (K : Set F) [DecidablePred (· ∈ K)] :
    Module.End ℂ (StateSpace ℂ F V E) :=
  cutoffHamiltonian χ u hc K Λ s (PureFlux.withReverse Λ plaq) (Sum.elim β fun p ↦ star (β p))
    (fun e l ↦ (f e l : ℂ)) (fun v ↦ (m v : ℂ)) t fun e ↦ star (t e)

variable {η : F → ℕ} (hη : ∀ l, η (l + u) ≤ η l + 1) (hη' : ∀ l, η (l - u) ≤ η l + 1)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup)

include hη hη' hplaq

/-- The Hamiltonian with truncated links and hard-core bosons: every term is truncated to the
fluxes at most `N` on the links that it changes. -/
theorem hermitianCutoffHamiltonian_eq [DecidableEq P] (N : ℕ)
    [hd : ∀ a, DecidablePred fun q : Config F V E ↦ ∀ e, a ∈ termsAt Λ plaq e → η (q.2 e) ≤ N] :
    hermitianCutoffHamiltonian χ u hc Λ s plaq β f m t {l | η l ≤ N} =
      ∑ i, diagTerms χ u hc Λ s f m i +
        ∑ a, cutoffEnd (configBasis F V E) (fun q ↦ ∀ e, a ∈ termsAt Λ plaq e → η (q.2 e) ≤ N) *
          flowTerms χ u hc Λ s plaq β t (hardCoreHops χ u hc Λ s).1 (hardCoreHops χ u hc Λ s).2 a *
            cutoffEnd (configBasis F V E) fun q ↦ ∀ e, a ∈ termsAt Λ plaq e → η (q.2 e) ≤ N := by
  have hf := isFluxHeight χ u hc Λ s hη hη'
  have hS := isUnitary χ u hc Λ s
  have hC := isCutoffOf χ u hc Λ s η N
  have hE : ∀ e, cutoffEnd (configBasis F V E)
      (fun q ↦ ∀ e', (Sum.inl e : E ⊕ P) ∈ termsAt Λ plaq e' → η (q.2 e') ≤ N) =
      cutoffEnd (configBasis F V E) fun q ↦ η (q.2 e) ≤ N := fun e ↦
    cutoffEnd_congr fun q ↦ by simp [termsAt, eq_comm]
  have hP : ∀ p (q : Config F V E), (∀ e ∈ (plaq p).2.linkList, η (q.2 e) ≤ N) ↔
      ∀ e, (Sum.inr p : E ⊕ P) ∈ termsAt Λ plaq e → η (q.2 e) ≤ N := fun p q ↦
    forall_congr' fun e' ↦ by
      rw [← Lattice.Path.flow_ne_zero_iff_of_nodup _ (hplaq p)]
      simp [termsAt]
  have hL := fun p ↦ (hC.wilsonLoop_eq hS hf _ (hplaq p)).trans
    (congrArg (fun C ↦ C * _ * C) (cutoffEnd_congr (hP p) (hq := hd (.inr p))))
  have hL' := fun p ↦ (wilsonLoop_reverse_cutoffSystem χ u hc Λ s hη hη' N _ (hplaq p)).trans
    (congrArg (fun C ↦ C * _ * C) (cutoffEnd_congr (hP p) (hq := hd (.inr p))))
  have hF := fun e ↦ hopping_cutoffSystem_link χ u hc Λ s hη hη' N
    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) rfl
  have hF' := fun e ↦ hopping_cutoffSystem_link χ u hc Λ s hη hη' N
    (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) rfl
  rw [hermitianCutoffHamiltonian, cutoffHamiltonian_eq]
  simp only [Fintype.sum_sum_type, PureFlux.withReverse, Sum.elim_inl, Sum.elim_inr, flowTerms,
    hE, diagTerms]
  simp only [hL, hL', hF, hF', mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    Finset.sum_add_distrib]
  abel

/-- **The theory with truncated links and hard-core bosons generates exactly one unitary group.** -/
theorem existsUnique_isGeneratedBy_cutoffHamiltonian (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (N : ℕ) :
    ∃! U, IsGeneratedBy (configBasis F V E) U
      (hermitianCutoffHamiltonian χ u hc Λ s plaq β f m t {l | η l ≤ N}) := by
  classical
  have hD := isDiagonalAddTerms_flowTerms χ u hc Λ s plaq β f m t (ε := fun _ _ ↦ 1)
    (ε' := fun _ _ ↦ 1) (fun e ↦ isAdjointPair_hopping_hardCore χ u hc Λ s e (hloop e))
    fun _ _ ↦ by simp
  rw [hermitianCutoffHamiltonian_eq χ u hc Λ s plaq β f m t hη hη' hplaq N]
  exact (hD.cutoffTerms (sum_diagTerms_configBasis χ u hc Λ s f m) _).existsUnique_isGeneratedBy

/-- **Abelian lattice gauge theory with truncated links and hard-core bosons approximates the
theory with unbounded flux**, with the error of
`LGT.FluxMatter.evolution_cutoffFermionicHamiltonian`. -/
theorem evolution_cutoffHamiltonian (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ₀ : ℝ} (hχ0 : 0 ≤ χ₀)
    (hχ : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ₀)
    {k r : ℕ} {U U' : UnitaryFlow ℓ²(Config F V E, ℂ)}
    (hU : IsGeneratedBy (configBasis F V E) U
      (hermitianHamiltonian χ u hc Λ s plaq β f m t))
    (hU' : IsGeneratedBy (configBasis F V E) U'
      (hermitianCutoffHamiltonian χ u hc Λ s plaq β f m t {l | η l ≤ k + r}))
    {x : ℓ²(Config F V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ η (q.2 e) ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤ (√(Fintype.card E) * ((χ₀ * |T|) ^ (r + 1) / (r + 1)!) +
      Fintype.card E * ((χ₀ * |T|) ^ (r + 2) / (r + 2)!)) * ‖x‖ := by
  classical
  have hD := isDiagonalAddTerms_hamiltonian χ u hc Λ s plaq β f m t hloop
  have hH : hermitianHamiltonian χ u hc Λ s plaq β f m t =
      ∑ i, diagTerms χ u hc Λ s f m i + ∑ a, flowTerms χ u hc Λ s plaq β t
        (hardCoreHops χ u hc Λ s).1 (hardCoreHops χ u hc Λ s).2 a :=
    (configBasis F V E).ext fun q ↦ by
      rw [hD.apply_basis, LinearMap.add_apply, sum_diagTerms_configBasis, LinearMap.sum_apply]
  rw [hermitianCutoffHamiltonian_eq χ u hc Λ s plaq β f m t hη hη' hplaq] at hU'
  rw [hH] at hU hD
  refine hU.truncation_terms (sum_diagTerms_configBasis χ u hc Λ s f m) hD
    (f := fun e q ↦ η (q.2 e)) (fun e ↦ isHeight_flux χ u hc Λ s plaq β t
      (ε := fun _ _ ↦ 1) (ε' := fun _ _ ↦ 1)
      (fun e ↦ isAdjointPair_hopping_hardCore χ u hc Λ s e (hloop e)) hη hη'
      (fun p e ↦ Lattice.Path.abs_flow_le_one_of_nodup _ (hplaq p) e) e) hχ0
    (fun e ↦ (sum_termsAt Λ plaq β t e).trans_le ((le_of_eq ?_).trans (hχ e))) ?_ hx T
  · simp only [Lattice.Path.flow_ne_zero_iff_of_nodup _ (hplaq _)]
  · convert hU'

end Bosons

end FluxMatter

end LGT

end
