/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionEntropy
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Models.YangMills.MatterLattice
import LGTLean.Net.EntropyZeroRows
import LGTLean.Net.StateRelabelling
import LGTLean.Reduction.GroundStateTransform

/-!
# A relabelling of the states of the vertices

Let `σ_v` be a permutation of the states of the matter at the vertex `v`, one for every vertex, for
example the exchange of particles and holes at some vertices. With the matter `P_v A P_v⁻¹`,
`P_v b_μ = b_{σ_v μ}`, in place of `A` at every vertex one obtains the same theory in other
coordinates. The unitary operator is `(U ψ)(k) = ψ(σ⁻¹ k)`, `LGT.YangMills.MatterSites.vertexL2`,
without signs.

* `LGT.YangMills.MatterSites.vertexL2_fermionCoupling`: it carries the plaquettes and the hopping
  terms with fermions to those of the other matter, with the same Jordan–Wigner order;
* `LGT.YangMills.MatterSites.vertexL2_gaugeL2`: it carries the gauge transformations to those of
  the other matter;
* `LGT.YangMills.MatterSites.exists_isGappedGroundStateOn_of_relabelled`: the gap on the physical
  states is the same in the two forms;
* `LGT.YangMills.MatterSites.fermionEntropy_vertexL2`: the entropy of the fermions and the links of
  a region does not change.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped Matrix TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*}

variable (κ E) in
/-- The permutations of the states of all sites: `σ_v` at the vertex `v`, and nothing at a link. -/
def vertexPerm (σ : V → Equiv.Perm m) : E ⊕ V → Equiv.Perm (κ × m) :=
  Sum.elim (fun _ ↦ Equiv.refl _) fun v ↦ (Equiv.refl κ).prodCongr (σ v)

variable (κ E) in
/-- **The unitary operator of a relabelling of the states of the vertices.** -/
abbrev vertexL2 (σ : V → Equiv.Perm m) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  relabelStatesL2 (vertexPerm κ E σ)

/-- The matter with the relabelled states. -/
def relabelledMatter (bm : Module.Basis m ℂ Mm) (σ : V → Equiv.Perm m)
    (matter : V → Matter D (Module.End ℂ Mm)) (v : V) : Matter D (Module.End ℂ Mm) :=
  (matter v).map ((bm.equiv bm (σ v)).conjAlgEquiv ℂ).toAlgHom

/-- The parities with the relabelled states. -/
def relabelledParity (bm : Module.Basis m ℂ Mm) (σ : V → Equiv.Perm m)
    (τ : V → Module.End ℂ Mm) (v : V) : Module.End ℂ Mm :=
  (bm.equiv bm (σ v)).conjAlgEquiv ℂ (τ v)

variable [DecidableEq V] [DecidableEq E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {σ : V → Equiv.Perm m}

local notation "Φ" => LinearEquiv.conjAlgEquiv ℂ (relabelStatesEquiv (vertexPerm κ E σ))
local notation "𝐒" => siteSystem b bm Λ matter
local notation "𝐒'" => siteSystem b bm Λ (relabelledMatter bm σ matter)

/-- An operator on a link does not change. -/
theorem conj_vertexPerm_linkAlg (e : E) (A : Module.End ℂ (Space D)) :
    Φ (linkAlg V b bm e A) = linkAlg V b bm e A := by
  have h1 : (b.tensorProduct bm).equiv (b.tensorProduct bm) (vertexPerm κ E σ (.inl e)) =
      LinearEquiv.refl ℂ _ := (b.tensorProduct bm).ext' fun k ↦ by
    rw [Module.Basis.equiv_apply]
    rfl
  rw [linkAlg, AlgHom.comp_apply, conj_relabelStatesEquiv_siteAction, h1]
  rfl

omit [DecidableEq V] [DecidableEq E] in
/-- The relabelling of the site of a vertex acts on the matter only. -/
private theorem equiv_vertexPerm (v : V) :
    (b.tensorProduct bm).equiv (b.tensorProduct bm) (vertexPerm κ E σ (.inr v)) =
      (bm.equiv bm (σ v)).lTensor (Space D) :=
  (b.tensorProduct bm).ext' fun p ↦ by
    have h1 : b.tensorProduct bm (vertexPerm κ E σ (.inr v) p) = b p.1 ⊗ₜ bm (σ v p.2) :=
      Module.Basis.tensorProduct_apply _ _ _ _
    rw [Module.Basis.equiv_apply, h1, Module.Basis.tensorProduct_apply', LinearEquiv.lTensor_tmul,
      Module.Basis.equiv_apply]

/-- An operator of the matter goes to its conjugate. -/
theorem conj_vertexPerm_matterAlg (v : V) (A : Module.End ℂ Mm) :
    Φ (matterAlg E b bm v A) =
      matterAlg E b bm v ((bm.equiv bm (σ v)).conjAlgEquiv ℂ A) := by
  rw [matterAlg, AlgHom.comp_apply, AlgHom.comp_apply, conj_relabelStatesEquiv_siteAction,
    equiv_vertexPerm]
  refine congrArg _ (TensorProduct.ext' fun x y ↦ ?_)
  rfl

private theorem U_relabelled (e : E) (i j : n) : (𝐒').U e i j = Φ ((𝐒).U e i j) :=
  (conj_vertexPerm_linkAlg e _).symm

private theorem Urev_relabelled (e : E) (i j : n) : (𝐒').Urev e i j = Φ ((𝐒).Urev e i j) :=
  (conj_vertexPerm_linkAlg e _).symm

/-- The Wilson lines do not change. -/
theorem conj_vertexPerm_wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    Φ ((𝐒).wilsonLine p i j) = (𝐒').wilsonLine p i j
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil, wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [map_one _, map_zero _]
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, wilsonLine_forward, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, conj_vertexPerm_wilsonLine p, U_relabelled]
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, wilsonLine_backward, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, conj_vertexPerm_wilsonLine p, Urev_relabelled]

/-- The hopping terms go to those of the relabelled matter. -/
theorem conj_vertexPerm_fermionHopping [Fintype V] [LinearOrder V] {x y : V} (p : Λ.Path x y) :
    Φ ((𝐒).fermionHopping τ p) = (𝐒').fermionHopping (relabelledParity bm σ τ) p := by
  have h1 (x : V) : Φ ((𝐒).jwString τ x) = (𝐒').jwString (relabelledParity bm σ τ) x := by
    refine (Finset.map_noncommProd _ (fun v ↦ (𝐒).matterEmb v (τ v))
      (fun _ _ _ _ h ↦ (𝐒).matter_commute h _ _) Φ).trans ?_
    exact Finset.noncommProd_congr rfl (fun v _ ↦ conj_vertexPerm_matterAlg v _) _
  have h2 (x : V) (a : n) : Φ ((𝐒).jwCreation τ x a) =
      (𝐒').jwCreation (relabelledParity bm σ τ) x a := by
    rw [jwCreation, jwCreation, map_mul, h1]
    exact congrArg _ (conj_vertexPerm_matterAlg x _)
  have h3 (x : V) (a : n) : Φ ((𝐒).jwAnnihilation τ x a) =
      (𝐒').jwAnnihilation (relabelledParity bm σ τ) x a := by
    rw [jwAnnihilation, jwAnnihilation, map_mul, h1]
    exact congrArg _ (conj_vertexPerm_matterAlg x _)
  simp only [fermionHopping, dotProduct, Matrix.mulVec, map_sum, map_mul, h2, h3,
    conj_vertexPerm_wilsonLine]

variable [Fintype V] {P : Type*} {plaq : P → Σ x : V, Λ.Path x x}

/-- The plaquettes and the hopping terms go to those of the relabelled matter. -/
theorem conj_vertexPerm_fermionTerm (r : V ↪ ℕ) (p : P ⊕ E) :
    Φ (fermionTerm b bm Λ matter τ r plaq p) = fermionTerm b bm Λ (relabelledMatter bm σ matter)
      (relabelledParity bm σ τ) r plaq p ∧
    Φ (fermionTermAdjoint b bm Λ matter τ r plaq p) = fermionTermAdjoint b bm Λ
      (relabelledMatter bm σ matter) (relabelledParity bm σ τ) r plaq p := by
  let _ := rankOrder r
  rcases p with p | e
  · simp only [fermionTerm, fermionTermAdjoint, Sum.elim_inl, GaugeSystem.wilsonLoop,
      Matrix.trace, Matrix.diag_apply, map_sum, conj_vertexPerm_wilsonLine, and_self]
  · exact ⟨conj_vertexPerm_fermionHopping _, conj_vertexPerm_fermionHopping _⟩

/-- **The unitary operator and the plaquettes and the hopping terms.** -/
theorem vertexL2_fermionCoupling [Fintype E] {q q' : V → m → ℂ}
    (hF : IsFermionMatter bm matter τ q)
    (hF' : IsFermionMatter bm (relabelledMatter bm σ matter) (relabelledParity bm σ τ) q')
    {f : κ → ℕ} (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) (β : P → ℂ)
    (t : E → ℂ) (p : P ⊕ E) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    vertexL2 κ E σ (fermionCoupling b bm Λ matter τ r plaq β t p ψ) =
      fermionCoupling b bm Λ (relabelledMatter bm σ matter) (relabelledParity bm σ τ) r plaq β t p
        (vertexL2 κ E σ ψ) := by
  obtain ⟨h2, h3⟩ := conj_vertexPerm_fermionTerm (b := b) (bm := bm) (matter := matter) (τ := τ)
    (σ := σ) (plaq := plaq) r p
  have h4 : Φ (Sum.elim β t p • fermionTerm b bm Λ matter τ r plaq p +
      star (Sum.elim β t p) • fermionTermAdjoint b bm Λ matter τ r plaq p) =
        Sum.elim β t p • fermionTerm b bm Λ (relabelledMatter bm σ matter)
          (relabelledParity bm σ τ) r plaq p +
        star (Sum.elim β t p) • fermionTermAdjoint b bm Λ (relabelledMatter bm σ matter)
          (relabelledParity bm σ τ) r plaq p := by
    rw [map_add, map_smul, map_smul, h2, h3]
  have h5 := hF'.isL2Bounded_smul_add (Λ := Λ) (plaq := plaq) hU r (Sum.elim β t p) p
  rw [← h4] at h5
  rw [fermionCoupling, fermionCoupling, hermitianTerm, hermitianTerm,
    relabelStatesL2_extendL2 _ (hF.isL2Bounded_smul_add hU r _ p) h5, h4]

/-! ### The gauge transformations and the physical states -/

variable [Fintype E]

/-- The gauge transformations go to those of the relabelled matter. -/
theorem conj_vertexPerm_gauge (g : V → G) : Φ ((𝐒).gauge g).val = ((𝐒').gauge g).val := by
  rw [coe_gauge, coe_gauge, map_mul]
  congr 1
  · refine (Finset.map_noncommProd Finset.univ (fun e ↦ (𝐒).linkUnitHom e ((𝐒).linkAct e g))
      (fun _ _ _ _ h ↦ (𝐒).linkUnitHom_pairwise h _ _) Φ).trans ?_
    exact Finset.noncommProd_congr rfl (fun e _ ↦ conj_vertexPerm_linkAlg e _) _
  · refine (Finset.map_noncommProd Finset.univ
      (fun v ↦ (𝐒).matterUnitHom v ((𝐒).matterAct v g))
      (fun _ _ _ _ h ↦ (𝐒).matterUnitHom_pairwise h _ _) Φ).trans ?_
    exact Finset.noncommProd_congr rfl (fun v _ ↦ conj_vertexPerm_matterAlg v _) _

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  (hM' : ∀ v, IsUnitaryMatter bm (relabelledMatter bm σ matter v))

include hl hr hM hM'

/-- **The unitary operator and the gauge transformations.** -/
theorem vertexL2_gaugeL2 (g : V → G) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    vertexL2 κ E σ (gaugeL2 b bm Λ matter g ψ) =
      gaugeL2 b bm Λ (relabelledMatter bm σ matter) g (vertexL2 κ E σ ψ) := by
  have h1 := conj_vertexPerm_gauge (b := b) (bm := bm) (Λ := Λ) (matter := matter) (σ := σ) g
  have h6 := isL2Bounded_gauge (Λ := Λ) hl hr hM' g
  rw [← h1] at h6
  rw [gaugeL2, relabelStatesL2_extendL2 _ (isL2Bounded_gauge hl hr hM _) h6, h1, gaugeL2]

/-- **The unitary operator carries the physical states to the physical states.** -/
theorem vertexL2_mem_physicalSubspace {o : κ} {μ₀ : m} {ψ : ConfigL2 (E ⊕ V) (κ × m)} :
    vertexL2 κ E σ ψ ∈ physicalSubspace b bm Λ (relabelledMatter bm σ matter) o μ₀ ↔
      ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  have hidle (s : E ⊕ V) (k : E ⊕ V → κ × m) :
      idleValue o μ₀ s (Equiv.piCongrRight (vertexPerm κ E σ) k) = idleValue o μ₀ s k := by
    rcases s with e | v <;> rfl
  refine and_congr (forall_congr' fun g ↦ ?_) ⟨fun h k s hk ↦ ?_, fun h k s hk ↦ ?_⟩
  · rw [← vertexL2_gaugeL2 hl hr hM hM']
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    ext k
    have h1 := congrArg (fun φ : ConfigL2 (E ⊕ V) (κ × m) ↦
      φ (Equiv.piCongrRight (vertexPerm κ E σ) k)) h
    simpa only [relabelStatesL2_apply_perm] using h1
  · rw [← relabelStatesL2_apply_perm (vertexPerm κ E σ) ψ k]
    exact h _ s (by rwa [hidle])
  · obtain ⟨k, rfl⟩ := (Equiv.piCongrRight (vertexPerm κ E σ)).surjective k
    rw [relabelStatesL2_apply_perm]
    exact h k s (by rwa [← hidle])

omit hl hr hM hM' [DecidableEq V] [DecidableEq E]

/-- The energy of a configuration. -/
theorem latticeEnergy_vertexPerm (ev : κ → ℝ) (a : E → ℝ) (M : V → m → ℝ)
    (k : E ⊕ V → κ × m) :
    MatterLattice.latticeEnergy ev a M (Equiv.piCongrRight (vertexPerm κ E σ) k) =
      MatterLattice.latticeEnergy ev a (fun v μ ↦ M v (σ v μ)) k :=
  rfl

omit [Fintype E] in
/-- **The entropy of the fermions and the links of a region does not change.** -/
theorem fermionEntropy_vertexL2 [DecidableEq V] [DecidableEq E] [Fintype E] (q : V → m → ℂ)
    (r : V ↪ ℕ) (Ψ : ConfigL2 (E ⊕ V) (κ × m)) (A : Finset V) :
    fermionEntropy Λ q r (vertexL2 κ E σ Ψ) A =
      fermionEntropy Λ (fun v μ ↦ q v (σ v μ)) r Ψ A := by
  let i := Equiv.piCongrRight fun s : {s // s ∈ regionSites Λ A} ↦ vertexPerm κ E σ s
  let j := Equiv.piCongrRight fun s : {s // s ∉ regionSites Λ A} ↦ vertexPerm κ E σ s
  rw [fermionEntropy, fermionEntropy, BoxEntropy.configEntropy,
    BoxEntropy.configEntropy, ← SiteEntropy.entanglementEntropy_comp _ i.injective j.injective
      (fun x hx ↦ (hx (i.surjective x)).elim) fun y hy ↦ (hy (j.surjective y)).elim]
  congr 1
  funext x y
  have h1 : (fun s ↦ if h : s ∈ regionSites Λ A then i x ⟨s, h⟩ else j y ⟨s, h⟩) =
      Equiv.piCongrRight (vertexPerm κ E σ)
        (fun s ↦ if h : s ∈ regionSites Λ A then x ⟨s, h⟩ else y ⟨s, h⟩) := by
    funext s
    by_cases h : s ∈ regionSites Λ A
    · simp only [h, dite_true, i, Equiv.piCongrRight_apply, Pi.map_apply]
    · simp only [h, dite_false, j, Equiv.piCongrRight_apply, Pi.map_apply]
  simp only [BoxEntropy.splitMatrix]
  rw [h1, relabelStatesL2_apply_perm]
  rfl

/-- **The gap on the physical states in the two forms.** A ground state of the theory with the
relabelled matter, with a gap on the physical states, gives one of the original theory with the same
energy and the same gap. -/
theorem exists_isGappedGroundStateOn_of_relabelled [DecidableEq V] [DecidableEq E]
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) [Fintype P] {q q' : V → m → ℂ}
    (hF : IsFermionMatter bm matter τ q)
    (hF' : IsFermionMatter bm (relabelledMatter bm σ matter) (relabelledParity bm σ τ) q')
    {f : κ → ℕ} (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) {β : P → ℂ}
    {t : E → ℂ} {ev : κ → ℝ} {a : E → ℝ} {M : V → m → ℝ} {o : κ} {μ₀ : m}
    {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (h : IsGappedGroundStateOn (physicalSubspace b bm Λ (relabelledMatter bm σ matter) o μ₀)
      (MatterLattice.latticeEnergy ev a M)
      (∑ p, fermionCoupling b bm Λ (relabelledMatter bm σ matter) (relabelledParity bm σ τ) r plaq
        β t p) Ψ E₀ Δ) :
    ∃ Ψ₀ : ConfigL2 (E ⊕ V) (κ × m), vertexL2 κ E σ Ψ₀ = Ψ ∧
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀)
        (MatterLattice.latticeEnergy ev a fun v μ ↦ M v (σ v μ))
        (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) Ψ₀ E₀ Δ := by
  have hT (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
      vertexL2 κ E σ ((∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) ψ) =
        (∑ p, fermionCoupling b bm Λ (relabelledMatter bm σ matter) (relabelledParity bm σ τ) r
          plaq β t p) (vertexL2 κ E σ ψ) := by
    rw [_root_.sum_apply, _root_.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ vertexL2_fermionCoupling hF hF' hU r β t p ψ
  obtain ⟨Ψ₀, rfl⟩ : ∃ Ψ₀, vertexL2 κ E σ Ψ₀ = Ψ :=
    ⟨_, relabelStatesL2_symm_apply (vertexPerm κ E σ) Ψ⟩
  refine ⟨Ψ₀, rfl, (vertexL2_mem_physicalSubspace hl hr hF.unitary hF'.unitary).1 h.mem,
    (norm_relabelStatesL2 _ _).symm.trans h.norm_eq_one, fun x ↦ ?_, fun y hy hfin hyΨ ↦ ?_⟩
  · have h1 := h.eigen (Equiv.piCongrRight (vertexPerm κ E σ) x)
    rwa [← hT, relabelStatesL2_apply_perm, relabelStatesL2_apply_perm,
      latticeEnergy_vertexPerm] at h1
  · have h1 := h.gap (vertexL2 κ E σ y)
      ((vertexL2_mem_physicalSubspace hl hr hF.unitary hF'.unitary).2 hy)
      (finite_support_relabelStatesL2 _ hfin) ((inner_relabelStatesL2 _ _ _).trans hyΨ)
    rwa [← hT, inner_relabelStatesL2, norm_relabelStatesL2, tsum_mul_norm_sq_relabelStatesL2] at h1

end MatterSites

end YangMills

end LGT

end
