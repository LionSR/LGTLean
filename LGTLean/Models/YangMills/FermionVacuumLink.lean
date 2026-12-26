/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Models.YangMills.PlaquetteVariance

/-!
# The hopping terms and the plaquettes excite the links without flux

Let `D` be a continuous unitary representation of a compact group without invariant vectors, such as
the defining representation of `SU(N)`, `N ≥ 2`. The hopping term `t ψ†_x U_e ψ_y + h.c.` of a link
has no matrix element between two states in which the link `e` has no flux, because
`∫ D(U) dU = 0`: a hop from a link without flux always leaves flux. The same holds for the Wilson
loop of a plaquette with different links
(`LGT.YangMills.MatterSites.fermionCoupling_apply_eq_zero`). For the Wilson loops of a theory
without fermions see `LGT.YangMills.IsLinkBasis.loopOperator_apply_eq_zero_of_vacuum`.

This is used for light quarks in `LGTLean/Examples/LightQuarks.lean`: a hopping term may be much
larger than the mass, if it is small compared with the energy of a unit of flux.
-/

open ManyBody MeasureTheory LGT.LocalCutoff
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

open Classical in
variable (b) in
/-- The projection onto the state `b o` of a link. -/
def vacuumEnd (o : κ) : Module.End ℂ (Space D) := diagonalEnd b fun k ↦ if k = o then 1 else 0

variable (V bm) in
/-- The projection onto the states in which the link `e` is in the state `o` fixes these states. -/
theorem linkAlg_vacuumEnd_basis {o : κ} {e : E} {y : E ⊕ V → κ × m} (hy : (y (.inl e)).1 = o) :
    linkAlg V b bm e (vacuumEnd b o) (𝐁 y) = 𝐁 y := by
  have h1 : linkAlg V b bm e (vacuumEnd b o) =
      siteAction (b.tensorProduct bm) (.inl e) ((vacuumEnd b o).rTensor Mm) := rfl
  have h2 : (vacuumEnd b o).rTensor Mm (b.tensorProduct bm (y (.inl e))) =
      b.tensorProduct bm (y (.inl e)) := by
    rw [Module.Basis.tensorProduct_apply', LinearMap.rTensor_tmul, vacuumEnd, diagonalEnd_basis,
      ite_eq_left hy, one_smul]
  rw [h1, siteAction_basis, h2, placeSite_basis, Function.update_eq_self]

/-- The projection is self-adjoint. -/
theorem isAdjoint_linkAlg_vacuumEnd (o : κ) (e : E) :
    IsAdjoint 𝐁 (linkAlg V b bm e (vacuumEnd b o)) (linkAlg V b bm e (vacuumEnd b o)) := by
  classical
  refine isAdjoint_linkAlg e (isAdjoint_iff.2 fun y z ↦ ?_)
  rw [vacuumEnd, diagonalEnd_basis, diagonalEnd_basis, map_smul, map_smul, b.repr_self,
    b.repr_self, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hzy : y = z
  · subst hzy
    split_ifs <;> simp
  · simp [hzy, Ne.symm hzy]

/-- An operator that vanishes between the projections has no matrix element between states in which
the link is in the state `o`. -/
theorem repr_eq_zero_of_mul_eq_zero {o : κ} {e : E} {X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (hX : linkAlg V b bm e (vacuumEnd b o) * X * linkAlg V b bm e (vacuumEnd b o) = 0)
    {x y : E ⊕ V → κ × m} (hx : (x (.inl e)).1 = o) (hy : (y (.inl e)).1 = o) :
    (𝐁).repr (X (𝐁 y)) x = 0 := by
  have h1 := isAdjoint_linkAlg_vacuumEnd (V := V) (b := b) (bm := bm) o e (𝐁 x) (X (𝐁 y))
  have h2 := LinearMap.congr_fun hX (𝐁 y)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, linkAlg_vacuumEnd_basis V bm hy] at h2
  rw [linkAlg_vacuumEnd_basis V bm hx, h2, LinearMap.zero_apply, map_zero] at h1
  rw [basisInner_apply, (𝐁).repr_self, Finsupp.sum_single_index (by simp), star_one, one_mul] at h1
  exact h1

/-- An operator of the link `e` commutes with a Wilson line that does not use `e`. -/
theorem commute_linkAlg_wilsonLine {e : E} (A : Module.End ℂ (Space D)) :
    ∀ {x y : V} (p : Λ.Path x y), e ∉ p.linkList → ∀ i j,
      Commute (linkAlg V b bm e A) ((𝐒).wilsonLine p i j)
  | _, _, .nil _, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [Commute.one_right _, Commute.zero_right _]
  | _, _, .forward e' p, h, i, j => by
    rw [Lattice.Path.linkList_forward, List.mem_cons, not_or] at h
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (commute_linkAlg b bm h.1 _ _).mul_right (commute_linkAlg_wilsonLine A p h.2 k j)
  | _, _, .backward e' p, h, i, j => by
    rw [Lattice.Path.linkList_backward, List.mem_cons, not_or] at h
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (commute_linkAlg b bm h.1 _ _).mul_right (commute_linkAlg_wilsonLine A p h.2 k j)

/-- A product with an operator of the link `e` that vanishes between the projections. -/
private theorem proj_mul_eq_zero {o : κ} {e : E} {A : Module.End ℂ (Space D)}
    (hA : vacuumEnd b o * A * vacuumEnd b o = 0) {X Y : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (hX : Commute (linkAlg V b bm e (vacuumEnd b o)) X)
    (hY : Commute (linkAlg V b bm e (vacuumEnd b o)) Y) :
    linkAlg V b bm e (vacuumEnd b o) * (X * (linkAlg V b bm e A * Y)) *
      linkAlg V b bm e (vacuumEnd b o) = 0 := by
  set Q := linkAlg V b bm e (vacuumEnd b o)
  have h1 : Q * linkAlg V b bm e A * Q = 0 := by
    rw [← map_mul, ← map_mul, hA, map_zero]
  calc _ = X * (Q * linkAlg V b bm e A * Q) * Y := by
        rw [← mul_assoc Q X, hX.eq, mul_assoc, mul_assoc, mul_assoc, ← hY.eq]
        simp only [mul_assoc]
    _ = 0 := by rw [h1, mul_zero, zero_mul]

section Gap

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c)
  (hinv : ∀ v : n → ℂ, (∀ g, Matrix.mulVec (D g) v = v) → v = 0)

include hb hinv

/-- The link variables have no matrix element between states without flux. -/
theorem vacuumEnd_mul_stepMatrix (s : Bool) (i j : n) :
    vacuumEnd b o * stepMatrix D s i j * vacuumEnd b o = 0 := by
  classical
  refine b.ext fun y ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, vacuumEnd, diagonalEnd_basis]
  split_ifs with hy
  · subst hy
    rw [one_smul]
    refine b.repr.injective (Finsupp.ext fun x ↦ ?_)
    rw [repr_diagonalEnd, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    split_ifs with hx
    · subst hx
      have h2 := hb.basisInner_stepMatrix_vacuum hinv s i j
      rw [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp), star_one,
        one_mul] at h2
      rw [h2, mul_zero]
    · rw [zero_mul]
  · rw [zero_smul, map_zero, map_zero, LinearMap.zero_apply]

/-- **A Wilson loop excites its first link**, if it uses it once. -/
private theorem exists_wilsonLoop_eq_zero {x : V} (p : Λ.Path x x) (hp : p.linkList.Nodup)
    (h0 : p.linkList ≠ []) : ∃ e ∈ p.linkList, linkAlg V b bm e (vacuumEnd b o) *
      (𝐒).wilsonLoop p * linkAlg V b bm e (vacuumEnd b o) = 0 := by
  have key (e : E) (s : Bool) {W : Matrix n n (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))}
      (hW : ∀ i j, Commute (linkAlg V b bm e (vacuumEnd b o)) (W i j)) :
      linkAlg V b bm e (vacuumEnd b o) *
        ((linkAlg V b bm e).mapMatrix (stepMatrix D s) * W).trace *
          linkAlg V b bm e (vacuumEnd b o) = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 := proj_mul_eq_zero (V := V) (bm := bm) (e := e)
      (vacuumEnd_mul_stepMatrix hb hinv s i j) (Commute.one_right _) (hW j i)
    rwa [one_mul] at h1
  cases p with
  | nil v => exact absurd rfl h0
  | forward e p =>
    rw [Lattice.Path.linkList_forward, List.nodup_cons] at hp
    exact ⟨e, List.mem_cons_self, key e false (commute_linkAlg_wilsonLine _ p hp.1)⟩
  | backward e p =>
    rw [Lattice.Path.linkList_backward, List.nodup_cons] at hp
    exact ⟨e, List.mem_cons_self, key e true (commute_linkAlg_wilsonLine _ p hp.1)⟩

variable [Fintype V] {τ : V → Module.End ℂ Mm}

/-- **A hop along a link excites the link.** -/
private theorem hopping_eq_zero [LinearOrder V] (e : E) (s : Bool) (x y : V)
    {X : Matrix n n (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))}
    (hX : X = (linkAlg V b bm e).mapMatrix (stepMatrix D s)) :
    linkAlg V b bm e (vacuumEnd b o) *
      dotProduct ((𝐒).jwCreation τ x) (Matrix.mulVec X ((𝐒).jwAnnihilation τ y)) *
        linkAlg V b bm e (vacuumEnd b o) = 0 := by
  subst hX
  have hm (v : V) (B : Module.End ℂ Mm) :
      Commute (linkAlg V b bm e (vacuumEnd b o)) (matterAlg E b bm v B) :=
    commute_linkAlg_matterAlg b bm e v _ B
  have hs (I : Finset V) : Commute (linkAlg V b bm e (vacuumEnd b o)) ((𝐒).jwStringOn τ I) :=
    Finset.noncommProd_commute _ _ _ _ fun v _ ↦ hm v _
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    proj_mul_eq_zero (vacuumEnd_mul_stepMatrix hb hinv s i j) ((hs _).mul_right (hm _ _))
      ((hs _).mul_right (hm _ _))

variable [Fintype E] {plaq : P → Σ x : V, Λ.Path x x} {q : V → m → ℂ}

/-- **The hopping terms and the plaquettes excite the links without flux**: a term of the
Hamiltonian has no matrix element between two states in which all its links are in the state `o`
without flux. The representation has no invariant vectors, and the links of a plaquette are
different. -/
theorem fermionCoupling_apply_eq_zero (h : IsFermionMatter bm matter τ q) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)
    (hp : ∀ p, (plaq p).2.linkList.Nodup) (h0 : ∀ p, (plaq p).2.linkList ≠ []) (β : P → ℂ)
    (t : E → ℂ) (p : P ⊕ E) {x y : E ⊕ V → κ × m}
    (hx : ∀ e, .inl e ∈ fermionSites plaq p → (x (.inl e)).1 = o)
    (hy : ∀ e, .inl e ∈ fermionSites plaq p → (y (.inl e)).1 = o) :
    fermionCoupling b bm Λ matter τ r plaq β t p (ketL2 y) x = 0 := by
  classical
  let _ := rankOrder r
  have key : (𝐁).repr (fermionTerm b bm Λ matter τ r plaq p (𝐁 y)) x = 0 ∧
      (𝐁).repr (fermionTermAdjoint b bm Λ matter τ r plaq p (𝐁 y)) x = 0 := by
    rcases p with p | e
    · have hmem (e : E) (he : e ∈ (plaq p).2.linkList) :
          (.inl e : E ⊕ V) ∈ fermionSites plaq (.inl p : P ⊕ E) :=
        Finset.mem_map_of_mem Function.Embedding.inl (by
          rw [Lattice.Path.links_eq_toFinset_linkList]
          exact List.mem_toFinset.2 he)
      obtain ⟨e, he, h1⟩ := exists_wilsonLoop_eq_zero (V := V) (bm := bm) (matter := matter) hb hinv
        (plaq p).2 (hp p) (h0 p)
      obtain ⟨e', he', h1'⟩ := exists_wilsonLoop_eq_zero (V := V) (bm := bm) (matter := matter) hb
        hinv (plaq p).2.reverse
        (by rw [Lattice.Path.linkList_reverse]; exact List.nodup_reverse.2 (hp p))
        (by rw [Lattice.Path.linkList_reverse]; exact fun h ↦ h0 p (List.reverse_eq_nil_iff.1 h))
      rw [Lattice.Path.linkList_reverse, List.mem_reverse] at he'
      exact ⟨repr_eq_zero_of_mul_eq_zero h1 (hx e (hmem e he)) (hy e (hmem e he)),
        repr_eq_zero_of_mul_eq_zero h1' (hx e' (hmem e' he')) (hy e' (hmem e' he'))⟩
    · have he : (.inl e : E ⊕ V) ∈ fermionSites plaq (.inr e : P ⊕ E) := by
        change _ ∈ hopSites Λ e
        simp [hopSites]
      refine ⟨repr_eq_zero_of_mul_eq_zero (hopping_eq_zero hb hinv e false _ _ ?_) (hx e he)
        (hy e he), repr_eq_zero_of_mul_eq_zero (hopping_eq_zero hb hinv e true _ _ ?_) (hx e he)
          (hy e he)⟩
      · exact (wilsonLine_forward _ _ _).trans (by rw [wilsonLine_nil, Matrix.mul_one]; rfl)
      · exact (wilsonLine_backward _ _ _).trans (by rw [wilsonLine_nil, Matrix.mul_one]; rfl)
  rw [fermionCoupling, hermitianTerm, extendL2_ketL2_apply (h.isL2Bounded_smul_add hUl r _ p),
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, key.1, key.2, smul_zero, smul_zero,
    add_zero]

end Gap

end MatterSites

end YangMills

end LGT

end
