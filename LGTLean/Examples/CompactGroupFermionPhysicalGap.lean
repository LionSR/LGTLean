/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionAreaLaw
import LGTLean.Examples.CompactGroupMatterPhysicalGap

/-!
# The area law for fermions coupled to a compact gauge group, from a gap on the physical states

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact matrix group with **fermions** on the square lattice, on the untruncated
link spaces, as in `LGTLean/Examples/CompactGroupFermionAreaLaw.lean`: canonical fermions with
finitely many modes at a vertex, and a central element `z` of the group with `z² = 1` and
`D(z) = -1` that acts on them as their parity, up to a constant sign at every vertex
(`LGT.YangMills.MatterSites.IsFermionic`). Such an element exists for `U(N)` and `SU(2N)` in the
defining representation, and **not for `SU(3)`**. The mass is diagonal and gauge invariant.
**There is no condition on the size of the couplings or of the mass**: only `0 < a₀ ≤ a_e ≤ a₁`, and
bounds `B` and `M₁` of the others. In particular the fermions may be light, and the mass may be
zero or staggered.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_physical_gap`). Let `Ψ` be a
gauge-invariant ground state with a gap `Δ > 0` **on the gauge-invariant states**, and let the
electric energy of every link be larger than `ε` with probability at most `1/4`. Then the entropy of
the fermions at the vertices of a set `A` and of the links that begin there
(`LGT.YangMills.MatterSites.fermionEntropy`) is at most `C |∂A|`, with `C` a function of the bounds,
of `Δ` and of `ε`, not of the size of the lattice, `Ψ`, `A` or the order of the vertices.

**There are two hypotheses on the ground state**, as for commuting matter
(`LGTLean/Examples/CompactGroupMatterPhysicalGap.lean`). Neither is proved here: the gap on the
gauge-invariant states, and the bound of the electric energy of the links, which is not a part of
the gap.

*Proof.* On the gauge-invariant states a sign `W` of the links maps the Hamiltonian to one with
commuting matter whose terms act on at most twelve sites, are gauge invariant and do not act on the
idle factors (`LGT.YangMills.MatterSites.isGaugeCloseTerms_dress`). `W` commutes with the gauge
transformations, so that it preserves the physical states and the gap on them
(`LGT.YangMills.MatterSites.isGappedGroundStateOn_dress`), and it does not change the probabilities
of the states of the links. So the area law for gauge-invariant close terms applies to `W Ψ`. This
is done for the order of the vertices in which `A` comes first, where `W` changes the entropy of `A`
by at most `log 2` for every link between `A` and its complement.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions CompactQED GaugeSystem

section Transform

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {matter : Vertex L → Matter D (Module.End ℂ Mm)} {τ : Vertex L → Module.End ℂ Mm}
  {z : G} {c : Vertex L → ℂ} {f : κ → ℕ} {s : κ → ℂ} {q : Vertex L → m → ℂ} {o : κ} {μ₀ : m}
  (h : IsFermionic bm matter τ z c)
  (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (hP : RaisesBy b f 0 (leftHom D z))
  (hs : ∀ k, leftHom D z (b k) = s k • b k) (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν)
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r r' : Vertex L ↪ ℕ)

include h hU hP hl hr hM in
/-- **The dressed plaquettes and hopping terms are gauge-invariant close terms.** -/
theorem isGaugeCloseTerms_dress (o : κ) (μ₀ : m) :
    IsGaugeCloseTerms b bm matter o μ₀ f dressedSites
      (dress b bm matter r z (fermionEnd b bm matter τ r))
      (dress b bm matter r z (fermionEndAdjoint b bm matter τ r)) (Fintype.card n)
      (termProducts (Fintype.card n)) 12 13 6 where
  toIsCloseTerms := isCloseTerms_dress h hU hP hl hr hM r
  gauge g p := ⟨conj_gauge_dress h r g (fun p ↦ (conj_gauge_fermionEnd h r g p).1) p,
    conj_gauge_dress h r g (fun p ↦ (conj_gauge_fermionEnd h r g p).2) p⟩
  idle := commute_idleSign_dress h r o μ₀

include h hs hl hr hM in
/-- The sign `W` preserves the physical states. -/
theorem orderSignL2_mem_physicalSubspace {ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm (squareLinks L) matter o μ₀) :
    orderSignL2 b bm matter z r ψ ∈ physicalSubspace b bm (squareLinks L) matter o μ₀ := by
  refine ⟨orderSignL2_mem_gaugeInvariantL2 h hl hr hM r hψ.1, fun k t hk ↦ ?_⟩
  let _ := rankOrder r
  change signL2 b bm (squareLinks L) matter z ψ k = 0
  rw [signL2_apply h.mul_self hs hl, hψ.2 k t hk, mul_zero]

include h hq hl hr hM in
/-- The change of the order preserves the physical states. -/
theorem reorderL2_mem_physicalSubspace {ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm (squareLinks L) matter o μ₀) :
    reorderL2 b bm (squareLinks L) matter τ r r' ψ ∈
      physicalSubspace b bm (squareLinks L) matter o μ₀ := by
  refine ⟨reorderL2_mem_gaugeInvariantL2 h r r' hl hr hM hψ.1, fun k t hk ↦ ?_⟩
  rw [reorderL2_apply hq (fun v ↦ (h.string v).mul_self) h.isAdjoint_string, hψ.2 k t hk, mul_zero]

include h hs hl in
/-- The sign `W` does not change the probability of a set of configurations. -/
theorem norm_cut_orderSignL2 (S : Set (Link L ⊕ Vertex L → κ × m))
    (ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) :
    ‖cut S (orderSignL2 b bm matter z r ψ)‖ = ‖cut S ψ‖ := by
  let _ := rankOrder r
  change ‖cut S (signL2 b bm (squareLinks L) matter z ψ)‖ = _
  rw [cut_signL2 h.mul_self hs hl, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    signL2_isometry h.mul_self hs hl]

include h hq in
/-- The change of the order does not change the probability of a set of configurations. -/
theorem norm_cut_reorderL2 (S : Set (Link L ⊕ Vertex L → κ × m))
    (ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) :
    ‖cut S (reorderL2 b bm (squareLinks L) matter τ r r' ψ)‖ = ‖cut S ψ‖ := by
  have hτ : ∀ v, τ v * τ v = 1 := fun v ↦ (h.string v).mul_self
  rw [cut_reorderL2 hq hτ h.isAdjoint_string, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    reorderL2_isometry hq hτ h.isAdjoint_string]

variable {β : Corner L → ℂ} {t : Link L → ℂ} {d : (Link L ⊕ Vertex L → κ × m) → ℝ}
  {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ Δ : ℝ}

include h hU hP hs hl hr hM in
/-- **The ground state of the dressed Hamiltonian.** If `Ψ` is a ground state of the Hamiltonian
with fermions, with a gap `Δ` on the physical states, then `W Ψ` is one of the Hamiltonian with the
dressed terms, with the same gap. -/
theorem isGappedGroundStateOn_dress
    (hΨ : IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀) d
      (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
      Ψ E₀ Δ) :
    IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀) d
      (∑ p, couplingTerm (dress b bm matter r z (fermionEnd b bm matter τ r))
        (dress b bm matter r z (fermionEndAdjoint b bm matter τ r)) β t p)
      (orderSignL2 b bm matter z r Ψ) E₀ Δ := by
  let _ := rankOrder r
  have h2 : ∀ ψ, orderSignL2 b bm matter z r (orderSignL2 b bm matter z r ψ) = ψ :=
    signL2_signL2 h.mul_self hs hl
  have hK := fun {ψ} ↦ orderSignL2_mem_physicalSubspace (o := o) (μ₀ := μ₀) h hs hl hr hM r (ψ := ψ)
  refine hΨ.transform (signL2_isometry h.mul_self hs hl) h2
    (fun y ψ ↦ cut_signL2 h.mul_self hs hl _ ψ)
    (fun y hy ↦ finite_support_signL2 h.mul_self hs hl hy) (fun _ ↦ hK) (hK hΨ.mem) fun ψ hψ ↦ ?_
  have h3 := sum_fermionTerm_eq h hU hP hl hr hM r β t (hK hψ).1
  refine Eq.trans ?_ (congrArg (orderSignL2 b bm matter z r) h3).symm
  exact ((h2 _).trans (congrArg _ (h2 ψ))).symm

include h hU hq hl hr hM in
/-- **The ground state in another order of the vertices.** -/
theorem isGappedGroundStateOn_reorder
    (hΨ : IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀) d
      (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
      Ψ E₀ Δ) :
    IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀) d
      (∑ p, couplingTerm (fermionEnd b bm matter τ r') (fermionEndAdjoint b bm matter τ r') β t p)
      (reorderL2 b bm (squareLinks L) matter τ r r' Ψ) E₀ Δ := by
  have hτ : ∀ v, τ v * τ v = 1 := fun v ↦ (h.string v).mul_self
  have hτa := h.isAdjoint_string
  have h2 := reorderL2_reorderL2 (b := b) (Λ := squareLinks L) (matter := matter) hq hτ hτa r r'
  have hK := fun {ψ} ↦
    reorderL2_mem_physicalSubspace (o := o) (μ₀ := μ₀) h hq hl hr hM r r' (ψ := ψ)
  refine hΨ.transform (reorderL2_isometry hq hτ hτa r r') h2
    (fun y ψ ↦ cut_reorderL2 hq hτ hτa r r' _ ψ) (fun y hy ↦ hy.subset fun k hk h0 ↦ hk ?_)
    (fun _ ↦ hK) (hK hΨ.mem) fun ψ _ ↦ ?_
  · rw [reorderL2_apply hq hτ hτa, h0, mul_zero]
  · have h3 := DFunLike.congr_fun (sum_couplingTerm_reorderL2 h hU r r' β t)
      (reorderL2 b bm (squareLinks L) matter τ r r' ψ)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h2] at h3
    exact h3

end Transform

/-- **The area law for fermions coupled to a compact gauge group, from a gap on the gauge-invariant
states.** Let `b` be an orthonormal basis of eigenvectors of the electric energy of a link and of
the translation by `z`. For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every `ε`
there is `C ≥ 0` with the following property. Let `L` be any size, let the couplings and the matter
satisfy the bounds (`LGT.YangMills.MatterSites.IsBoundedMatter`), let the matter be canonical
fermions with the parity element `z` (`LGT.YangMills.MatterSites.IsFermionic`), whose parity is
diagonal in the basis `bm` with the eigenvalues `q`, and let `r` be any order of the vertices. Let
`Ψ` be a normalized eigenvector, in the space of the physical states, of the Hamiltonian with the
strings of the order `r`, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then the entropy of the fermions at the vertices in `A` and of the links that begin there is at
most `C |∂A|`, for every set `A` of vertices.

The couplings and the mass are arbitrary within the bounds. **Both properties of `Ψ` are
hypotheses**, and the second is not a part of the first. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_physical_gap {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) {z : G} {s : κ → ℂ}
    (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {cτ : Vertex L → ℂ} {q : Vertex L → m → ℂ} {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
      {E₀ : ℝ},
      IsBoundedMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionic bm matter τ z cτ →
      (∀ v ν, τ v (bm ν) = q v ν • bm ν) → ∀ r : Vertex L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (physicalEnergy ev a M)
        (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        Ψ E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
        fermionEntropy (squareLinks L) q r Ψ (vertexSet A) ≤ ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  classical
  obtain ⟨C₁, hC₁, hf, H⟩ := hb.exists_configEntropy_le_closeTerms_of_physical_gap hT hTh bm μ₀
  obtain ⟨C, hC, H⟩ := H (termProducts (Fintype.card n)) 12 13 6 (by norm_num) (by norm_num)
    (M₁ := M₁) ha₀ ha₁ hB hΔ ε
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hP : RaisesBy b (fun k ↦ casimirHeight C₁ (ev k)) 0 (leftHom D z) :=
    raisesBy_zero_of_eigen hs
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + Real.log 2, by positivity,
    fun {L matter a β t M τ cτ q Ψ E₀} h hF hq r hΨ hε A ↦ ?_⟩
  -- the order in which `A` comes first
  set r' := firstRank r (vertexSet A) with hr'
  have h1 := isGappedGroundStateOn_reorder hF hf hq hl hr h.unitary r r' hΨ
  set Ψ' := reorderL2 b bm (squareLinks L) matter τ r r' Ψ with hΨ'
  have h2 := isGappedGroundStateOn_dress hF hf hP hs hl hr h.unitary r' h1
  have hA := H h (isGaugeCloseTerms_dress hF hf hP hl hr h.unitary r' o μ₀) h2 (fun e ↦ by
    rw [norm_cut_orderSignL2 hF hs hl, hΨ', norm_cut_reorderL2 hF hq]
    exact hε e) A
  -- the sign of the strings costs `log 2` for every link of the boundary
  let _ := rankOrder r'
  have h3 : signL2 b bm (squareLinks L) matter z (orderSignL2 b bm matter z r' Ψ') = Ψ' :=
    signL2_signL2 hF.mul_self hs hl Ψ'
  have hA1 := configEntropy_signL2_le (bm := bm) (Λ := squareLinks L) (matter := matter)
    hF.mul_self hs hl (firstRank_lt r (vertexSet A)) (S := sitesOver sitePos A)
    (fun e ↦ by rw [mem_sitesOver, mem_vertexSet]; rfl) h2.norm_eq_one
  rw [h3] at hA1
  have hA2 : fermionEntropy (squareLinks L) q r Ψ (vertexSet A) =
      configEntropy Ψ' (sitesOver sitePos A) := by
    rw [fermionEntropy, regionSites_vertexSet]
    congr 1
    exact funext fun k ↦ (reorderL2_apply hq (fun v ↦ (hF.string v).mul_self)
      hF.isAdjoint_string r r' Ψ k).symm
  rw [hA2]
  refine hA1.trans ((add_le_add_left hA _).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_crossing_le A) hlog

end MatterSites

end YangMills

end LGT

end
