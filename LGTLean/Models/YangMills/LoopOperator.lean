/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VacuumState
import LGTLean.Net.GroundVectorCommutator
import LGTLean.Reduction.ProductVacuum.SiteOperator

/-!
# Wilson loops as bounded operators in infinite volume

Let `𝔼` be a set of links, finite or infinite, and let `b` be a link basis of the representative
functions on the compact group `G`. The multiplication by the matrix element `D(U_e)_{ij}` of a link
`e` is a bounded operator on `ℓ²(𝔼 → κ)` (`LGT.YangMills.IsLinkBasis.linkOperator`), and so is the
Wilson loop `tr D(U_{e₁}^{±1} ⋯ U_{e_k}^{±1})` of a list of links with orientations
(`LGT.YangMills.IsLinkBasis.loopOperator`), an operator on the links of the list.

On a finite lattice with links in `𝔼` these are the Wilson loops of the gauge system
(`LGT.YangMills.IsLinkBasis.loopOperator_stateEmb`).
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsFiniteMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

variable (D) in
/-- The link variable of a step: `U`, or `U†` against the orientation. -/
def stepMatrix (r : Bool) : Matrix n n (Module.End ℂ (Space D)) :=
  if r then (gaugeLink D).Urev else (gaugeLink D).U

/-- **The link variables are unitary**: their columns are orthonormal in `L²(G)`. -/
theorem IsLinkBasis.isIsometricMatrix (hb : IsLinkBasis μ hD hU T b ev o c) (r : Bool) :
    IsIsometricMatrix b (stepMatrix D r) := by
  intro j j' f f'
  have h1 : ∀ i j f f', haarInner μ hD hU (linkUrev D i j f) f' =
      haarInner μ hD hU f (linkU D j i f') := fun i j f f' ↦ by
    rw [← star_haarInner, ← haarInner_linkU, star_haarInner]
  simp only [← hb.haarInner_eq]
  cases r
  · change ∑ i, haarInner μ hD hU (linkU D i j f) (linkU D i j' f') = _
    simp only [haarInner_linkU]
    rw [← haarInner_sum_right]
    have h2 := congrArg (fun A ↦ A j j' f') (linkUrev_mul_linkU D)
    simp only [Matrix.mul_apply, LinearMap.sum_apply, mul_apply_eq_comp, Matrix.one_apply] at h2
    rw [h2]
    split_ifs <;> simp [haarInner]
  · change ∑ i, haarInner μ hD hU (linkUrev D i j f) (linkUrev D i j' f') = _
    simp only [h1]
    rw [← haarInner_sum_right]
    have h2 := congrArg (fun A ↦ A j j' f') (linkU_mul_linkUrev D)
    simp only [Matrix.mul_apply, LinearMap.sum_apply, mul_apply_eq_comp, Matrix.one_apply] at h2
    rw [h2]
    split_ifs <;> simp [haarInner]

variable (hb : IsLinkBasis μ hD hU T b ev o c) {𝔼 : Type*}

/-- **The link variable of a step** as a matrix of bounded operators. -/
def IsLinkBasis.linkOperator (t : 𝔼 × Bool) :
    Matrix n n (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  .of (siteOperator (hb.isIsometricMatrix t.2) t.1)

/-- The product of the link variables of a list of steps. -/
def IsLinkBasis.lineOperator (l : List (𝔼 × Bool)) :
    Matrix n n (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  (l.map hb.linkOperator).prod

/-- **The Wilson loop of a list of steps** as a bounded operator. -/
def IsLinkBasis.loopOperator (l : List (𝔼 × Bool)) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (hb.lineOperator l).trace

/-- The steps in the opposite direction. -/
def reverseSteps (l : List (𝔼 × Bool)) : List (𝔼 × Bool) :=
  (l.map (Prod.map id not)).reverse

/-- **The magnetic energy of a plaquette**, `β tr W + β̄ tr W†`, as a bounded operator. -/
def IsLinkBasis.magneticOperator (β : ℂ) (l : List (𝔼 × Bool)) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  β • hb.loopOperator l + star β • hb.loopOperator (reverseSteps l)

theorem IsLinkBasis.lineOperator_mem {l : List (𝔼 × Bool)} {B : Finset 𝔼} (hl : ∀ t ∈ l, t.1 ∈ B)
    (i j : n) : hb.lineOperator l i j ∈ (configNet 𝔼 κ).region B := by
  induction l generalizing i j with
  | nil =>
    rw [lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  | cons t l ih =>
    rw [lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine Subalgebra.sum_mem _ fun m _ ↦ Subalgebra.mul_mem _ ?_
      (ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)) m j)
    exact (configNet 𝔼 κ).mono (Finset.singleton_subset_iff.2 (hl t List.mem_cons_self))
      (siteOperator_mem (hb.isIsometricMatrix t.2) t.1 i m)

/-- **The Wilson loop is an operator on its links.** -/
theorem IsLinkBasis.loopOperator_mem {l : List (𝔼 × Bool)} {B : Finset 𝔼} (hl : ∀ t ∈ l, t.1 ∈ B) :
    hb.loopOperator l ∈ (configNet 𝔼 κ).region B :=
  Subalgebra.sum_mem _ fun i _ ↦ hb.lineOperator_mem hl i i

theorem IsLinkBasis.magneticOperator_mem {l : List (𝔼 × Bool)} {B : Finset 𝔼}
    (hl : ∀ t ∈ l, t.1 ∈ B) (β : ℂ) : hb.magneticOperator β l ∈ (configNet 𝔼 κ).region B := by
  refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (hb.loopOperator_mem hl) _)
    (Subalgebra.smul_mem _ (hb.loopOperator_mem fun t ht ↦ ?_) _)
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ht)
  exact hl t' ht'

/-! ### The Wilson loops of a finite lattice -/

section Lattice

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {η : E ↪ 𝔼}

variable (b o V η) in
/-- The states of the lattice, with the links of `𝔼` outside the lattice without flux. -/
def stateEmb : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) →ₗ[ℂ] ConfigL2 𝔼 κ :=
  (embedL2 (placeLinks o V η)).toLinearMap ∘ₗ toL2 (pureBasis b V E)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [DecidableEq V] [DecidableEq E] in
theorem stateEmb_pureBasis (q : (V → Unit) × (E → κ)) :
    stateEmb b o V η (pureBasis b V E q) = ketL2 (placeLinks o V η q) := by
  change embedL2 _ (toL2 (pureBasis b V E) (pureBasis b V E q)) = _
  rw [toL2_basis_eq_ketL2, embedL2_ketL2]

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem placeLinks_update (q : (V → Unit) × (E → κ)) (e : E) (m : κ) [DecidableEq 𝔼] :
    placeLinks o V η (q.1, Function.update q.2 e m) =
      Function.update (placeLinks o V η q) (η e) m :=
  extend_update η o q.2 e m

private theorem lTensor_sum_end {M N I : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (s : Finset I) (A : I → Module.End ℂ N) :
    (∑ i ∈ s, A i).lTensor M = ∑ i ∈ s, (A i).lTensor M :=
  map_sum (Module.End.lTensorAlgHom ℂ N M) A s

omit [DecidableEq V] in
/-- The link operators of the lattice. -/
theorem IsLinkBasis.linkOperator_stateEmb (t : E × Bool) (i j : n)
    (x : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    hb.linkOperator (Prod.map η id t) i j (stateEmb b o V η x) =
      stateEmb b o V η ((stepLine (gaugeLink D) t i j).lTensor _ x) := by
  classical
  have key : (hb.linkOperator (Prod.map η id t) i j).toLinearMap ∘ₗ stateEmb b o V η =
      stateEmb b o V η ∘ₗ (stepLine (gaugeLink D) t i j).lTensor _ := by
    refine (pureBasis b V E).ext fun q ↦ ?_
    rw [LinearMap.comp_apply, stateEmb_pureBasis, LinearMap.comp_apply]
    refine (siteOperator_ketL2_eq_sum (hb.isIsometricMatrix t.2) (η t.1) i j
      (placeLinks o V η q)).trans ?_
    have h1 : placeLinks o V η q (η t.1) = q.2 t.1 :=
      extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) η q.2 t.1
    have h2 : (stepLine (gaugeLink D) t i j).lTensor (⨂[ℂ] _ : V, ℂ) (pureBasis b V E q) =
        (b.repr (stepMatrix D t.2 i j (b (q.2 t.1)))).sum fun m z ↦
          z • pureBasis b V E (q.1, Function.update q.2 t.1 m) := by
      rw [pureBasis, productBasis_apply, LinearMap.lTensor_tmul]
      change _ ⊗ₜ[ℂ] siteEnd t.1 (stepMatrix D t.2 i j) (⨂ₜ[ℂ] e, b (q.2 e)) = _
      rw [GaugeSystem.siteEnd_tprod_basis (fun _ : E ↦ b), Finsupp.sum, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [TensorProduct.tmul_smul]
        dsimp only
        rw [productBasis_apply]
    rw [h1, h2, map_finsuppSum]
    exact Finsupp.sum_congr fun m _ ↦ by
      rw [map_smul, stateEmb_pureBasis, placeLinks_update]
  exact LinearMap.congr_fun key x

omit [DecidableEq V] in
/-- The Wilson lines of the lattice. -/
theorem IsLinkBasis.lineOperator_stateEmb {x y : V} (p : Λ.Path x y) (i j : n)
    (f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    hb.lineOperator (p.steps.map (Prod.map η id)) i j (stateEmb b o V η f) =
      stateEmb b o V η ((linkLine (fun _ ↦ gaugeLink D) p i j).lTensor _ f) := by
  rw [linkLine_eq_prod_steps]
  generalize p.steps = l
  induction l generalizing i j f with
  | nil =>
    simp only [lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    · rw [Module.End.one_eq_id, LinearMap.lTensor_id]
      rfl
    · rw [LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]
      rfl
  | cons t l ih =>
    simp only [lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply, _root_.sum_apply,
      lTensor_sum_end, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [LinearMap.lTensor_mul, mul_apply_eq_comp, ← hb.linkOperator_stateEmb, ← ih]
    rfl

/-- **The Wilson loops of the lattice.** -/
theorem IsLinkBasis.loopOperator_stateEmb {x : V} (p : Λ.Path x x)
    (f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    hb.loopOperator (p.steps.map (Prod.map η id)) (stateEmb b o V η f) =
      stateEmb b o V η ((system Λ (noMatter V D)).wilsonLoop p f) := by
  rw [system, GaugeSystem.tensor_wilsonLoop, loopOperator, Matrix.trace, Matrix.trace,
    _root_.sum_apply, lTensor_sum_end, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hb.lineOperator_stateEmb p i i f

/-- **The magnetic energy of a plaquette of the lattice.** -/
theorem IsLinkBasis.magneticOperator_stateEmb {P : Type*} (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (p : P) (f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    hb.magneticOperator (β p) ((plaq p).2.steps.map (Prod.map η id)) (stateEmb b o V η f) =
      stateEmb b o V η (loopTerm (noMatter V D) β plaq p f) := by
  have h : reverseSteps ((plaq p).2.steps.map (Prod.map η id)) =
      (plaq p).2.reverse.steps.map (Prod.map η id) := by
    rw [reverseSteps, Lattice.Path.steps_reverse, List.map_reverse, List.map_map, List.map_map]
    rfl
  rw [magneticOperator, h, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    hb.loopOperator_stateEmb, hb.loopOperator_stateEmb, loopTerm, LinearMap.add_apply,
    map_add, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul]

end Lattice

end YangMills

end LGT

end
