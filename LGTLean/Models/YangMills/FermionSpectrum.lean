/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.HermitianCouplings
import LGTLean.Models.YangMills.HilbertSpace

/-!
# The self-adjoint Hamiltonian of a compact gauge theory with fermions

For a compact gauge group with a continuous unitary matrix representation `D`, fermions at the
vertices with a Jordan–Wigner ordering, and any finite lattice, let

  `H = Σ_e a_e E_e² + Σ_v B_v + Σ_p β_p Tr U_p + Σ_h t_h ψ†_{x_h} W(p_h) ψ_{y_h}`

with `a_e > 0`, symmetric on-site energies `B_v` and Hermitian couplings
(`LGT.GaugeSystem.KogutSusskind.IsHermitian`). The links carry all representative functions; there
is no truncation. On the closure in `L²(G^E)` of the algebraic states, and on that of the
gauge-invariant ones, `H` has a compact resolvent, so that its closure is self-adjoint with
discrete spectrum (`LGT.YangMills.exists_isCompactResolvent_fermionicHamiltonian`). There is no
restriction on the size of the couplings. The electric term has a compact resolvent, and the
other terms are bounded.

The states of a vertex are given in an orthonormal basis of eigenstates of `B_v`
(`LGT.Matter.IsFermionSite`); every symmetric `B_v` on a finite-dimensional space has one.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

/-- **A site with canonical fermions** in the inner product in which the basis `b` of its states is
orthonormal: the creation operators are the adjoints of the annihilation operators, the string `τ`
is self-adjoint, and the on-site energy `A` is diagonal in `b` with the real eigenvalues `w`. -/
structure Matter.IsFermionSite {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (m : Matter D (Module.End ℂ M)) {κ : Type*} (b : Module.Basis κ ℂ M) (τ A : Module.End ℂ M)
    (w : κ → ℝ) : Prop where
  /-- The creation operators are the adjoints of the annihilation operators. -/
  isAdjoint : ∀ a, IsAdjoint b (m.ψ a) (m.ψdag a)
  /-- The string is self-adjoint. -/
  isAdjoint_string : IsAdjoint b τ τ
  /-- The string of the site. -/
  string : m.IsJWString τ
  /-- The canonical anticommutation relations. -/
  car : m.IsCAR
  /-- The on-site energy is diagonal. -/
  energy_apply : ∀ k, A (b k) = (w k : ℂ) • b k

namespace YangMills

open RepFunctions GaugeSystem

/-! ### The Hamiltonian on the gauge-invariant states -/

section Physical

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {Λ : Lattice V E}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}

/-- An operator that commutes with the gauge transformations preserves the gauge-invariant
states. -/
theorem mem_physical_of_commute_gauge [DecidableEq V]
    {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hA : ∀ g, Commute ((system Λ matter).gauge g : Module.End ℂ _) A)
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hψ : ψ ∈ (system Λ matter).physical) :
    A ψ ∈ (system Λ matter).physical := by
  rw [GaugeSystem.mem_physical_iff] at hψ ⊢
  intro g
  have h := LinearMap.congr_fun (hA g).eq ψ
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, hψ] at h

variable [LinearOrder V] {P H : Type*} (K : (system Λ matter).KogutSusskind P H)
  {τ : ∀ v, Module.End ℂ (MM v)}

/-- The gauge transformations commute with the terms of the Hamiltonian. -/
theorem commute_gauge_fermionicTerm (hτ : ∀ v, τ v ∈ (matter v).invariants) (g : V → G)
    (i : E ⊕ V ⊕ P ⊕ H) :
    Commute ((system Λ matter).gauge g : Module.End ℂ _) (K.fermionicTerm τ i) :=
  commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) (K.conj_gauge_fermionicTerm τ hτ g i)

/-- The gauge transformations commute with the electric and mass terms. -/
theorem commute_gauge_electric_add_mass (hτ : ∀ v, τ v ∈ (matter v).invariants) (g : V → G) :
    Commute ((system Λ matter).gauge g : Module.End ℂ _)
      (∑ e, (system Λ matter).linkEmb e (K.electric e) +
        ∑ v, (system Λ matter).matterEmb v (K.mass v)) :=
  (Commute.sum_right _ _ _ fun e _ ↦ commute_gauge_fermionicTerm K hτ g (.inl e)).add_right
    (Commute.sum_right _ _ _ fun v _ ↦ commute_gauge_fermionicTerm K hτ g (.inr (.inl v)))

/-- The gauge transformations commute with the sum of the loops and hopping terms. -/
theorem commute_gauge_couplings [Fintype P] [Fintype H] (hτ : ∀ v, τ v ∈ (matter v).invariants)
    (g : V → G) : Commute ((system Λ matter).gauge g : Module.End ℂ _)
      (∑ i : P ⊕ H, K.fermionicTerm τ (.inr (.inr i))) :=
  Commute.sum_right _ _ _ fun _ _ ↦ commute_gauge_fermionicTerm K hτ g _

/-- The Kogut–Susskind Hamiltonian with fermions preserves the gauge-invariant states. -/
theorem fermionicHamiltonian_mem_physical [Fintype P] [Fintype H]
    (hτ : ∀ v, τ v ∈ (matter v).invariants) :
    ∀ ψ ∈ (system Λ matter).physical, K.fermionicHamiltonian τ ψ ∈ (system Λ matter).physical :=
  fun _ hψ ↦ mem_physical_of_commute_gauge (K.commute_gauge_fermionicHamiltonian τ hτ) hψ

end Physical

/-- The transposed link variables are inverse to each other, since the matrix entries of a group
element commute. -/
theorem transpose_linkU_mul {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (D : G →* Matrix n n ℂ) :
    (linkU D)ᵀ * (linkUrev D)ᵀ = 1 ∧ (linkUrev D)ᵀ * (linkU D)ᵀ = 1 := by
  constructor
  · have h := congrArg Matrix.transpose (linkUrev_mul_linkU D)
    rw [Matrix.transpose_one] at h
    rw [← h]
    refine Matrix.ext fun i j ↦ LinearMap.ext fun f ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.sum_apply, mul_apply_eq_comp,
      linkU_apply, linkUrev_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _
  · have h := congrArg Matrix.transpose (linkU_mul_linkUrev D)
    rw [Matrix.transpose_one] at h
    rw [← h]
    refine Matrix.ext fun i j ↦ LinearMap.ext fun f ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.sum_apply, mul_apply_eq_comp,
      linkU_apply, linkUrev_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _

section Spectrum

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*} [∀ v, Fintype (κM v)]
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  {Λ : Lattice V E} {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {hD : Continuous D}
  {hU : ∀ g, D g ∈ unitaryGroup n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {P H : Type*} [Fintype P] [Fintype H]
  {K : (system Λ matter).KogutSusskind P H} {τ : ∀ v, Module.End ℂ (MM v)}
  {w : ∀ v, κM v → ℝ} {a : E → ℝ}

omit [Fintype V] [Fintype E] [∀ v, Fintype (κM v)] in
/-- The links are unitary and the fermions canonical in the inner product of `L²(G^E)`. -/
theorem isUnitary_of_isFermionSite [Finite V] [Finite E] {κ : Type*}
    {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') {A : ∀ v, Module.End ℂ (MM v)}
    (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (A v) (w v)) :
    (system Λ matter).IsUnitary τ (productBasis bM fun _ : E ↦ b) := by
  have h1 : ∀ i j, IsAdjoint b (linkU D i j) (linkUrev D j i) := fun i j f f' ↦ by
    rw [← hb, ← hb, haarInner_linkU]
  exact isUnitary_tensor Λ (fun _ ↦ gaugeLink D) matter bM (fun _ ↦ b) (fun _ ↦ h1)
    (fun _ ↦ gaugeLink_isInvertible D) (fun _ ↦ transpose_linkU_mul D)
    (fun v ↦ (hm v).isAdjoint) (fun v ↦ (hm v).isAdjoint_string) (fun v ↦ (hm v).string)
    fun v ↦ (hm v).car


/-! ### The compact resolvent -/

omit [DecidableEq E] [LinearOrder V] in
/-- The norm of an algebraic state in an orthonormal basis of the links. -/
theorem norm_toStateSpace_eq [DecidableEq V] {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} (x : L) :
    ‖toStateSpace bM μ hD L x‖ = ‖toL2 (productBasis bM fun _ : E ↦ b) (x : _)‖ := by
  have h2 : ((‖toStateSpace bM μ hD L x‖ ^ 2 : ℝ) : ℂ) =
      ((‖toL2 (productBasis bM fun _ : E ↦ b) (x : _)‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_norm_toL2_sq, ← latticeInner_eq_basisInner bM μ hD hU hb, ← inner_toStateSpace,
      inner_self_eq_norm_sq_to_K]
    · push_cast; rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h2)

/-- Finitely many states of the vertices and links have an energy below a given level. -/
theorem finite_energies_le {V E κ : Type*} [Fintype V] [Fintype E] {κM : V → Type*}
    [∀ v, Finite (κM v)] (w : ∀ v, κM v → ℝ) {a : E → ℝ} (ha : ∀ e, 0 < a e) {ev : κ → ℝ}
    (hev0 : ∀ k, 0 ≤ ev k) (hevfin : ∀ r, {k | ev k ≤ r}.Finite) (r : ℝ) :
    {p : (∀ v, κM v) × (E → κ) | ∑ e, a e * ev (p.2 e) + ∑ v, w v (p.1 v) ≤ r}.Finite := by
  classical
  obtain ⟨C, hC⟩ := (Set.finite_range fun m : ∀ v, κM v ↦ -∑ v, w v (m v)).bddAbove
  refine (Set.finite_univ.prod
    (Set.Finite.pi' fun e ↦ hevfin ((r + C) / a e))).subset fun p hp ↦ ?_
  refine ⟨Set.mem_univ _, fun e ↦ ?_⟩
  have h1 : a e * ev (p.2 e) ≤ ∑ e, a e * ev (p.2 e) :=
    Finset.single_le_sum (f := fun e ↦ a e * ev (p.2 e))
      (fun e _ ↦ mul_nonneg (ha e).le (hev0 _)) (Finset.mem_univ e)
  have h2 := hC ⟨p.1, rfl⟩
  have h3 : ∑ e, a e * ev (p.2 e) + ∑ v, w v (p.1 v) ≤ r := hp
  change ev (p.2 e) ≤ (r + C) / a e
  rw [le_div_iff₀ (ha e), mul_comm]
  dsimp only at h2
  linarith

variable [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

omit [Fintype V] [LinearOrder V] [DecidableEq E] [Fintype E] in
/-- An orthonormal basis of eigenfunctions of the Casimir operator, with finitely many eigenvalues
below every level. -/
theorem exists_haar_eigenbasis_finite (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hT : IsColourBasis T) : ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ),
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') ∧
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) ∧ (∀ k, 0 ≤ ev k) ∧
      ∀ r, {k | ev k ≤ r}.Finite := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    have h1 := haarInner_casimir_nonneg μ hD hU hTh (b k)
    rw [hb, hev, map_smul, basisInner_basis] at h1
    simpa using h1
  rw [casimir_eq_casimir hT hT'] at hev
  refine ⟨κ, b, ev, hb, hev, hev0, fun r ↦ ?_⟩
  obtain ⟨W, hW, hWr⟩ := exists_finiteDimensional_casimir_le hD hU hT r
  have hli : LinearIndependent ℂ fun k : {k | ev k ≤ r} ↦
      (⟨b k, hWr _ _ k.property (hev k)⟩ : W) :=
    LinearIndependent.of_comp W.subtype (b.linearIndependent.comp _ Subtype.val_injective)
  exact Set.finite_coe_iff.1 hli.finite

omit [DecidableEq E] [LinearOrder V] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- An operator diagonal in the product of the orthonormal bases, with finitely many eigenvalues
below every level, plus a symmetric bounded one has a compact resolvent on every space `L` of
algebraic states that both preserve. -/
theorem exists_isCompactResolvent_of_eq_add [DecidableEq V] {κ : Type*}
    {b : Module.Basis κ ℂ (Space D)} (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    {A B H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    {ε : (∀ v, κM v) × (E → κ) → ℝ} {C : ℝ}
    (hA : ∀ p, A (productBasis bM (fun _ ↦ b) p) = (ε p : ℂ) • productBasis bM (fun _ ↦ b) p)
    (hfin : ∀ r, {p | ε p ≤ r}.Finite) (hB : IsAdjoint (productBasis bM fun _ : E ↦ b) B B)
    (hC : IsL2Bounded (productBasis bM fun _ : E ↦ b) B C) (hH : H = A + B)
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} (h0 : ∀ x ∈ L, A x ∈ L)
    (h1 : ∀ x ∈ L, B x ∈ L) (hL : ∀ x ∈ L, H x ∈ L) :
    ∃ s R, IsCompactResolvent (toStateSpace bM μ hD L) (H.restrict hL) s R := by
  subst hH
  refine exists_isCompactResolvent_restrict (b := productBasis bM fun _ : E ↦ b)
    (fun x y ↦ by rw [inner_toStateSpace, latticeInner_eq_basisInner bM μ hD hU hb])
    (denseRange_toStateSpace bM μ hD L) hA hfin hB h0 h1 (C := C) fun x ↦ ?_
  rw [norm_toStateSpace_eq μ hb x]
  exact (norm_toStateSpace_eq μ hb ⟨_, h1 x x.property⟩).trans_le (hC x)

include hU in
/-- **The Hamiltonian of a compact gauge theory with fermions has a compact resolvent** on the
Hilbert space of every space `L` of algebraic states preserved by its electric and mass terms and
by its loops and hopping terms, for example of all states or of the gauge-invariant states. The
couplings are arbitrary, with `a_e > 0`. -/
theorem exists_isCompactResolvent_fermionicHamiltonian (hT : IsColourBasis T)
    (hE : ∀ e, K.electric e = (a e : ℂ) • casimir T) (ha : ∀ e, 0 < a e)
    (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (K.mass v) (w v)) (hK : K.IsHermitian)
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (h0 : ∀ x ∈ L, (∑ e, (system Λ matter).linkEmb e (K.electric e) +
      ∑ v, (system Λ matter).matterEmb v (K.mass v)) x ∈ L)
    (h1 : ∀ x ∈ L, (∑ i : P ⊕ H, K.fermionicTerm τ (.inr (.inr i))) x ∈ L)
    (hL : ∀ x ∈ L, K.fermionicHamiltonian τ x ∈ L) :
    ∃ s R, IsCompactResolvent (toStateSpace bM μ hD L) ((K.fermionicHamiltonian τ).restrict hL) s
      R := by
  classical
  obtain ⟨κ, b, ev, hb, hev, hev0, hevfin⟩ := exists_haar_eigenbasis_finite μ hD hU hT
  have hfin := finite_energies_le w ha hev0 hevfin
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb hm
  have hbdd : IsL2Bounded (productBasis bM fun _ : E ↦ b)
      (∑ i : P ⊕ H, K.fermionicTerm τ (.inr (.inr i)))
      (∑ i, Sum.elim (fun p ↦ ‖K.plaquetteCoupling p‖ * Fintype.card n)
        (fun h ↦ ‖K.hopCoupling h‖ * Fintype.card n) i) := IsL2Bounded.sum _ fun i _ ↦ by
    rcases i with p | h
    · exact (hS.isL2Bounded_wilsonLoop _).smul _
    · exact (hS.isL2Bounded_fermionHopping _).smul _
  refine exists_isCompactResolvent_of_eq_add μ hb (fun p ↦ sum_linkEmb_add_sum_matterEmb_apply Λ
      (fun _ ↦ gaugeLink D) matter bM (fun _ ↦ b) (a := fun e k ↦ a e * ev k)
      (fun e k ↦ by rw [hE, LinearMap.smul_apply, hev, smul_smul, Complex.ofReal_mul])
      (fun v ↦ (hm v).energy_apply) p) hfin (hS.isAdjoint_sum_couplings hK) hbdd ?_ h0 h1 hL
  rw [KogutSusskind.fermionicHamiltonian, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

omit [DecidableEq E] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- The states of the gauge-invariant Hilbert space among all states: if `L ≤ L'` are preserved by
`A`, the closed operator on `L'` extends the one on `L`. -/
theorem inclusion_mem_graph_closedOperator
    {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    {L L' : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} (hLL : L ≤ L')
    (hL : ∀ x ∈ L, A x ∈ L) (hL' : ∀ x ∈ L', A x ∈ L') {s s' : ℝ}
    {R : StateSpace bM μ hD L →L[ℂ] StateSpace bM μ hD L}
    {R' : StateSpace bM μ hD L' →L[ℂ] StateSpace bM μ hD L'}
    (h : IsCompactResolvent (toStateSpace bM μ hD L) (A.restrict hL) s R)
    (h' : IsCompactResolvent (toStateSpace bM μ hD L') (A.restrict hL') s' R')
    {x y : StateSpace bM μ hD L} (hxy : (x, y) ∈ (closedOperator bM μ hD A hL).graph) :
    let incl := Submodule.inclusion (Submodule.topologicalClosure_mono
      (Submodule.map_mono (f := stateL2 (E := E) bM μ hD) hLL))
    (incl x, incl y) ∈ (closedOperator bM μ hD A hL').graph := by
  intro incl
  have hcont : Continuous incl := continuous_inclusion (Submodule.topologicalClosure_mono
      (Submodule.map_mono (f := stateL2 (E := E) bM μ hD) hLL))
  rw [closedOperator, ← h.isClosable.graph_closure_eq_closure_graph, h.graph_operatorOn] at hxy
  rw [closedOperator, ← h'.isClosable.graph_closure_eq_closure_graph, h'.graph_operatorOn]
  refine map_mem_closure (f := fun p : StateSpace bM μ hD L × StateSpace bM μ hD L ↦
    (incl p.1, incl p.2)) (by fun_prop) hxy ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨⟨z, hLL z.property⟩, rfl⟩

end Spectrum

end YangMills

end LGT

end
