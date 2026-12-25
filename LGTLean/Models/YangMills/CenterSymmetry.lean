/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LatticeComparison
import LGTLean.Models.YangMills.VacuumState
import LGTLean.Models.YangMills.LoopOperator
import LGTLean.Reduction.ProductVacuum.SelectionRule

/-!
# Translations of the links by scalar group elements

Let `γ_e` be elements of the gauge group on the links `e` of a finite lattice that the
representation maps to scalars, `D(γ_e) = θ_e 1`; for `SU(N)` they are central. The operator
`W = ∏_e L_e(γ_e)`, the product of the left translations, commutes with the electric energies and
fixes the state without flux. A Wilson line changes by a phase, the product over its steps of
`θ_e⁻¹` for a link in its direction and `θ_e` against it (`LGT.YangMills.linePhase`):

`W W(l) = φ(l) W(l) W`.

So `W` commutes with the magnetic energy of the plaquettes `p` with `φ(∂p) = 1`. If the couplings of
the other plaquettes vanish and `φ(l) ≠ 1`, the expectation value of `W(l)` in the vacuum is zero,
at strong coupling and for complex couplings (`vacuumExpectation_loopOperator_eq_zero`). This is
proved for the Hamiltonian with a cutoff of the electric energy, which `W` preserves.

With matter in the defining representation the hopping terms on the links with `θ_e ≠ 1` would not
commute with `W`.
-/

open ManyBody Matrix LGT.ProductVacuum
open scoped TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

/-! ### Matrices between basis vectors -/

section ReprMatrix

variable {M K I : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] (B : Module.Basis K ℂ M)
  (j : I ↪ K)

/-- The matrix of an operator between the basis vectors `B (j x)`. -/
def reprMatrix (A : Module.End ℂ M) : Matrix I I ℂ := .of fun x y ↦ B.repr (A (B (j y))) (j x)

private theorem apply_eq_sum (A : Module.End ℂ M) (u : M) (k : K) :
    B.repr (A u) k = (B.repr u).sum fun l z ↦ z * B.repr (A (B l)) k := by
  conv_lhs => rw [← B.linearCombination_repr u, Finsupp.linearCombination_apply]
  rw [Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem sum_eq_sum_embedding (u : K →₀ ℂ) (f : K → ℂ)
    (h : ∀ k, k ∉ Set.range j → u k * f k = 0) :
    (u.sum fun l z ↦ z * f l) = ∑ i, u (j i) * f (j i) := by
  classical
  have h1 : (u.sum fun l z ↦ z * f l) = ∑ l ∈ u.support ∪ Finset.univ.map j, u l * f l :=
    Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ ↦ zero_mul _
  rw [h1, ← Finset.sum_map Finset.univ j fun k ↦ u k * f k]
  refine (Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ h k ?_).symm
  rintro ⟨i, rfl⟩
  exact hk (Finset.mem_map_of_mem _ (Finset.mem_univ i))

/-- The matrices multiply if the right factor preserves the span of the basis vectors. -/
theorem reprMatrix_mul_of_right (A : Module.End ℂ M) {X : Module.End ℂ M}
    (hX : ∀ y k, k ∉ Set.range j → B.repr (X (B (j y))) k = 0) :
    reprMatrix B j (A * X) = reprMatrix B j A * reprMatrix B j X := by
  ext x y
  rw [Matrix.mul_apply]
  change B.repr (A (X (B (j y)))) (j x) = ∑ i, B.repr (A (B (j i))) (j x) *
    B.repr (X (B (j y))) (j i)
  rw [apply_eq_sum, sum_eq_sum_embedding j _ (fun k ↦ B.repr (A (B k)) (j x))
    fun k hk ↦ by rw [hX y k hk, zero_mul]]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The matrices multiply if the left factor maps the other basis vectors to vectors without a
component on these. -/
theorem reprMatrix_mul_of_left (A : Module.End ℂ M) {X : Module.End ℂ M}
    (hX : ∀ x k, k ∉ Set.range j → B.repr (X (B k)) (j x) = 0) :
    reprMatrix B j (X * A) = reprMatrix B j X * reprMatrix B j A := by
  ext x y
  rw [Matrix.mul_apply]
  change B.repr (X (A (B (j y)))) (j x) = ∑ i, B.repr (X (B (j i))) (j x) *
    B.repr (A (B (j y))) (j i)
  rw [apply_eq_sum, sum_eq_sum_embedding j _ (fun k ↦ B.repr (X (B k)) (j x))
    fun k hk ↦ by rw [hX x k hk, mul_zero]]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end ReprMatrix

/-! ### The phase of a line -/

section Phase

variable {E : Type*}

/-- The phase of a step: `θ_e⁻¹` along the link `e` and `θ_e` against it. -/
def stepPhase (θ : E → ℂˣ) (t : E × Bool) : ℂˣ := if t.2 then θ t.1 else (θ t.1)⁻¹

/-- **The phase of a line**: the product of the phases of its steps. -/
def linePhase (θ : E → ℂˣ) (l : List (E × Bool)) : ℂˣ := (l.map (stepPhase θ)).prod

theorem linePhase_cons (θ : E → ℂˣ) (t : E × Bool) (l : List (E × Bool)) :
    linePhase θ (t :: l) = stepPhase θ t * linePhase θ l := by
  rw [linePhase, List.map_cons, List.prod_cons, linePhase]

theorem linePhase_reverse (θ : E → ℂˣ) (l : List (E × Bool)) :
    linePhase θ (l.map (Prod.map id not)).reverse = (linePhase θ l)⁻¹ := by
  rw [linePhase, List.map_reverse, List.prod_reverse, List.map_map, linePhase, List.prod_inv,
    List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  obtain ⟨e, r⟩ := t
  cases r <;> simp [stepPhase]

end Phase

/-! ### The operator on the algebraic states -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A left translation by an element with `D(g) = θ 1` and a link variable. -/
theorem leftHom_mul_stepMatrix {g : G} {θ : ℂˣ} (hg : D g = (θ : ℂ) • 1) (r : Bool) (i j : n) :
    leftHom D g * stepMatrix D r i j =
      ((if r then θ else θ⁻¹ : ℂˣ) : ℂ) • (stepMatrix D r i j * leftHom D g) := by
  have hg' : D g⁻¹ = ((θ⁻¹ : ℂˣ) : ℂ) • 1 := by
    refine left_inv_eq_right_inv (a := D g) (by rw [← map_mul, inv_mul_cancel, map_one]) ?_
    rw [hg, smul_mul_smul_comm, one_mul, Units.mul_inv, one_smul]
  cases r
  · change (leftTranslate g).toLinearMap * Algebra.lmul ℂ (Space D) (coeff D i j) =
      ((θ⁻¹ : ℂˣ) : ℂ) • (Algebra.lmul ℂ (Space D) (coeff D i j) * (leftTranslate g).toLinearMap)
    rw [toLinearMap_mul_lmul, leftTranslate_coeff, hg',
      Finset.sum_eq_single i (fun k _ hk ↦ by simp [Matrix.one_apply_ne hk.symm])
        fun h ↦ (h (Finset.mem_univ _)).elim, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, map_smul, smul_mul_assoc]
  · change (leftTranslate g).toLinearMap * Algebra.lmul ℂ (Space D) (coeffInv D i j) =
      (θ : ℂ) • (Algebra.lmul ℂ (Space D) (coeffInv D i j) * (leftTranslate g).toLinearMap)
    rw [toLinearMap_mul_lmul, leftTranslate_coeffInv, hg,
      Finset.sum_eq_single j (fun k _ hk ↦ by simp [Matrix.one_apply_ne hk])
        fun h ↦ (h (Finset.mem_univ _)).elim, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, map_smul, smul_mul_assoc]

variable (D) in
/-- The product of the left translations of the links by `γ_e`. -/
def linkTranslation (γ : E → G) : Module.End ℂ (⨂[ℂ] _ : E, Space D) :=
  PiTensorProduct.map fun e ↦ leftHom D (γ e)

variable {γ : E → G} {θ : E → ℂˣ} (hθ : ∀ e, D (γ e) = (θ e : ℂ) • 1)

omit [Fintype E] in
include hθ in
theorem linkTranslation_mul_stepLine (t : E × Bool) (i j : n) :
    linkTranslation D γ * stepLine (gaugeLink D) t i j =
      (stepPhase θ t : ℂ) • (stepLine (gaugeLink D) t i j * linkTranslation D γ) := by
  have h1 : stepLine (gaugeLink D) t i j =
      PiTensorProduct.map (Pi.mulSingle t.1 (stepMatrix D t.2 i j)) := rfl
  set A := stepMatrix D t.2 i j
  have h2 : (fun e ↦ leftHom D (γ e) * (Pi.mulSingle t.1 A : E → Module.End ℂ (Space D)) e) =
      Function.update (fun e ↦ leftHom D (γ e)) t.1 ((stepPhase θ t : ℂ) • (A * leftHom D (γ t.1)))
      := by
    funext e
    rcases eq_or_ne e t.1 with rfl | he
    · rw [Pi.mulSingle_eq_same, Function.update_self]
      exact leftHom_mul_stepMatrix (hθ _) t.2 i j
    · rw [Pi.mulSingle_eq_of_ne he, Function.update_of_ne he, mul_one]
  have h3 : (fun e ↦ (Pi.mulSingle t.1 A : E → Module.End ℂ (Space D)) e * leftHom D (γ e)) =
      Function.update (fun e ↦ leftHom D (γ e)) t.1 (A * leftHom D (γ t.1)) := by
    funext e
    rcases eq_or_ne e t.1 with rfl | he
    · rw [Pi.mulSingle_eq_same, Function.update_self]
    · rw [Pi.mulSingle_eq_of_ne he, Function.update_of_ne he, one_mul]
  rw [h1, linkTranslation, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul, h2, h3,
    PiTensorProduct.map_update_smul]

omit [Fintype E] in
include hθ in
/-- **A line changes by its phase.** -/
theorem linkTranslation_mul_prod (l : List (E × Bool)) (i j : n) :
    linkTranslation D γ * (l.map (stepLine (gaugeLink D))).prod i j =
      (linePhase θ l : ℂ) • ((l.map (stepLine (gaugeLink D))).prod i j * linkTranslation D γ) := by
  induction l generalizing i j with
  | nil =>
    simp only [List.map_nil, List.prod_nil, linePhase, Units.val_one, one_smul, Matrix.one_apply]
    split_ifs <;> simp
  | cons t l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, linkTranslation_mul_stepLine hθ, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, mul_assoc, linePhase_cons, Units.val_mul]

variable (D V) in
/-- The trace of a line, on the states without matter. -/
def lineTrace (l : List (E × Bool)) : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  ((l.map (stepLine (gaugeLink D))).prod).trace.lTensor _

variable (D V) in
/-- The product of the left translations on the states without matter. -/
def fullTranslation (γ : E → G) :
    Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (linkTranslation D γ).lTensor _

omit [Fintype V] [DecidableEq V] [Fintype E] in
include hθ in
theorem fullTranslation_mul_lineTrace (l : List (E × Bool)) :
    fullTranslation D V γ * lineTrace D V l =
      (linePhase θ l : ℂ) • (lineTrace D V l * fullTranslation D V γ) := by
  rw [fullTranslation, lineTrace, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul,
    ← LinearMap.lTensor_smul]
  congr 1
  rw [Matrix.trace, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ linkTranslation_mul_prod hθ l i i

omit [Fintype V] [Fintype E] in
theorem wilsonLoop_eq_lineTrace {Λ : Lattice V E} {x : V} (p : Λ.Path x x) :
    (system Λ (noMatter V D)).wilsonLoop p = lineTrace D V p.steps := by
  rw [system, GaugeSystem.tensor_wilsonLoop, linkLine_eq_prod_steps]
  rfl

omit [DecidableEq V] [DecidableEq E] in
/-- The matrix elements of the product of the translations. -/
theorem repr_fullTranslation {κ : Type*} (b : Module.Basis κ ℂ (Space D))
    (q p : (V → Unit) × (E → κ)) :
    (pureBasis b V E).repr (fullTranslation D V γ (pureBasis b V E q)) p =
      ∏ e, b.repr (leftHom D (γ e) (b (q.2 e))) (p.2 e) := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨p1, p2⟩ := p
  obtain rfl : q1 = fun _ ↦ () := rfl
  obtain rfl : p1 = fun _ ↦ () := rfl
  rw [fullTranslation, pureBasis, productBasis_apply, LinearMap.lTensor_tmul,
    ← Basis.piTensorProduct_apply (noMatterBasis V), linkTranslation,
    PiTensorProduct.map_tprod, productBasis, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
    Finsupp.single_eq_same, mul_one]

/-! ### The Hamiltonian and the Wilson loops at a cutoff -/

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : MeasureTheory.Measure G}
  [MeasureTheory.IsFiniteMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

omit [DecidableEq V] [DecidableEq E] [DecidableEq κ] in
include hb in
/-- The translations preserve the electric energy of every link. -/
theorem IsLinkBasis.ev_eq_of_repr_fullTranslation_ne_zero (hT : IsColourBasis T)
    {q p : (V → Unit) × (E → κ)}
    (h : (pureBasis b V E).repr (fullTranslation D V γ (pureBasis b V E q)) p ≠ 0) (e : E) :
    ev (q.2 e) = ev (p.2 e) := by
  rw [repr_fullTranslation] at h
  have h2 := Finset.prod_ne_zero_iff.1 h e (Finset.mem_univ e)
  have h4 : casimir T (leftHom D (γ e) (b (q.2 e))) =
      (ev (q.2 e) : ℂ) • leftHom D (γ e) (b (q.2 e)) := by
    rw [← mul_apply_eq_comp, (commute_casimir_leftHom hT _).eq, mul_apply_eq_comp, hb.casimir_eq,
      map_smul]
  have h5 := repr_apply_of_eigenbasis b hb.casimir_eq (leftHom D (γ e) (b (q.2 e))) (p.2 e)
  rw [h4, map_smul, Finsupp.smul_apply, smul_eq_mul] at h5
  exact Complex.ofReal_injective (mul_right_cancel₀ h2 h5)

variable {s : Finset κ}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq κ] in
theorem mem_range_cutoffIndex_iff {q : (V → Unit) × (E → κ)} :
    q ∈ Set.range (cutoffIndex V s) ↔ ∀ e, q.2 e ∈ s := by
  refine ⟨?_, fun h ↦ ⟨fun e ↦ ⟨q.2 e, h e⟩, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  rintro ⟨y, rfl⟩ e
  exact (y e).property

variable (V b s) in
/-- The matrix of the product of the translations at a cutoff. -/
def translationMatrix (γ : E → G) : CutoffMatrix E s :=
  reprMatrix (pureBasis b V E) (cutoffIndex V s) (fullTranslation D V γ)

omit [DecidableEq V] [DecidableEq κ] in
include hb hθ in
/-- The phase of the trace of a line at a cutoff that contains with a state all states of the same
electric energy. -/
theorem IsLinkBasis.translationMatrix_mul_reprMatrix (hT : IsColourBasis T)
    (hs : ∀ k k', ev k = ev k' → k ∈ s → k' ∈ s) (l : List (E × Bool)) :
    translationMatrix V b s γ * reprMatrix (pureBasis b V E) (cutoffIndex V s) (lineTrace D V l) =
      (linePhase θ l : ℂ) • (reprMatrix (pureBasis b V E) (cutoffIndex V s) (lineTrace D V l) *
        translationMatrix V b s γ) := by
  rw [translationMatrix, ← reprMatrix_mul_of_left _ _ _ fun x k hk ↦ ?_,
    ← reprMatrix_mul_of_right _ _ _ fun y k hk ↦ ?_, fullTranslation_mul_lineTrace hθ]
  · ext x y
    simp [reprMatrix]
  · by_contra h
    exact hk (mem_range_cutoffIndex_iff.2 fun e ↦
      hs _ _ (hb.ev_eq_of_repr_fullTranslation_ne_zero hT h e) (y e).property)
  · by_contra h
    exact hk (mem_range_cutoffIndex_iff.2 fun e ↦
      hs _ _ (hb.ev_eq_of_repr_fullTranslation_ne_zero hT h e).symm (x e).property)

variable {𝔼 : Type*} {η : E ↪ 𝔼}

omit [DecidableEq V] [DecidableEq ι] [DecidableEq κ] in
/-- The Wilson loop of a list of steps on the states of the lattice. -/
theorem IsLinkBasis.loopOperator_stateEmb_list (l : List (E × Bool))
    (f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    hb.loopOperator (l.map (Prod.map η id)) (stateEmb b o V η f) =
      stateEmb b o V η (lineTrace D V l f) := by
  have key : ∀ (i j : n) (f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
      hb.lineOperator (l.map (Prod.map η id)) i j (stateEmb b o V η f) =
        stateEmb b o V η (((l.map (stepLine (gaugeLink D))).prod i j).lTensor _ f) := by
    induction l with
    | nil =>
      intro i j f
      simp only [lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs
      · rw [Module.End.one_eq_id, LinearMap.lTensor_id]
        rfl
      · rw [LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]
        rfl
    | cons t l ih =>
      intro i j f
      simp only [lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply, _root_.sum_apply,
        mul_apply_eq_comp]
      have h1 : (∑ m, stepLine (gaugeLink D) t i m *
          (l.map (stepLine (gaugeLink D))).prod m j).lTensor (⨂[ℂ] _ : V, ℂ) =
          ∑ m, (stepLine (gaugeLink D) t i m *
            (l.map (stepLine (gaugeLink D))).prod m j).lTensor (⨂[ℂ] _ : V, ℂ) :=
        map_sum (Module.End.lTensorAlgHom ℂ (⨂[ℂ] _ : E, Space D) (⨂[ℂ] _ : V, ℂ)) _ _
      rw [h1, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [LinearMap.lTensor_mul, mul_apply_eq_comp, ← hb.linkOperator_stateEmb, ← ih]
      rfl
  have h1 : lineTrace D V l = ∑ i, ((l.map (stepLine (gaugeLink D))).prod i i).lTensor _ :=
    map_sum (Module.End.lTensorAlgHom ℂ (⨂[ℂ] _ : E, Space D) (⨂[ℂ] _ : V, ℂ)) _ _
  rw [h1, LinearMap.sum_apply, map_sum, loopOperator, Matrix.trace, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ key i i f

omit [DecidableEq ι] [DecidableEq κ] in
/-- The matrix of a Wilson loop at a cutoff. -/
theorem IsLinkBasis.compressMatrix_loopOperator (V : Type*) [Fintype V] (ho : o ∈ s)
    (l : List (E × Bool)) :
    compressMatrix (cutConfig η s ⟨o, ho⟩) (hb.loopOperator (l.map (Prod.map η id))) =
      reprMatrix (pureBasis b V E) (cutoffIndex V s) (lineTrace D V l) := by
  ext x y
  have h1 : ketL2 (cutConfig η s ⟨o, ho⟩ y) =
      stateEmb b o V η (pureBasis b V E (cutoffIndex V s y)) := by
    rw [stateEmb_pureBasis]
    rfl
  rw [compressMatrix_apply, h1, hb.loopOperator_stateEmb_list]
  exact embedL2_apply_map (placeLinks o V η) _ (cutoffIndex V s x)

omit [Fintype V] [DecidableEq V] in
include hb hθ in
/-- **The selection rule for a Wilson loop.** Let the group elements `γ_e` be represented by scalars
`θ_e`. If the couplings `c_p` vanish for all plaquettes with a phase different from one, and the
phase of the line `l` is different from one, then the expectation value of its Wilson loop is zero,
at a cutoff that contains with a state all states of the same electric energy. The couplings may be
complex. -/
theorem IsLinkBasis.vacuumExpectation_loopOperator_eq_zero [Finite V] (hT : IsColourBasis T)
    (hc : 0 < c) {P : Type*} [Fintype P] {Λ : Lattice V E} {a : E → ℝ}
    {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {Δ v : ℝ} {k d : ℕ}
    (hsc : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d)
    (hs : ∀ k k', ev k = ev k' → k ∈ s → k' ∈ s) (ho : o ∈ s) {c' : P → ℂ} (hc' : ‖c'‖ < 1)
    (hplaq : ∀ p, c' p ≠ 0 → linePhase θ (plaq p).2.steps = 1) {l : List (E × Bool)}
    (hl : linePhase θ l ≠ 1) :
    vacuumExpectation (fun _ : E ↦ (⟨o, ho⟩ : s)) (cutoffEnergy s ev a)
      (cutoffInteraction Λ b s plaq β) c'
      (compressMatrix (cutConfig η s ⟨o, ho⟩) (hb.loopOperator (l.map (Prod.map η id)))) = 0 := by
  classical
  cases nonempty_fintype V
  refine (hb.isWeakPerturbationL2 hsc hc s ho).isWeakPerturbationIn
    |>.vacuumExpectation_eq_zero_of_symmetry hc' (W := translationMatrix V b s γ)
      (ζ := (((linePhase θ l)⁻¹ : ℂˣ) : ℂ)) ?_ ?_ ?_ ?_
  · -- the symmetry commutes with the Hamiltonian
    have hloop {x : V} (p : Λ.Path x x) (hp : linePhase θ p.steps = 1) :
        Commute (translationMatrix V b s γ) (cutoffLoop Λ b s p) := by
      have h1 : cutoffLoop Λ b s p =
          reprMatrix (pureBasis b V E) (cutoffIndex V s) (lineTrace D V p.steps) := by
        ext z y
        rw [cutoffLoop_apply Λ b s (noMatter V D) (noMatterBasis V) p (fun _ ↦ ()) z y,
          wilsonLoop_eq_lineTrace]
        rfl
      rw [h1, commute_iff_eq, hb.translationMatrix_mul_reprMatrix hθ hT hs, hp, Units.val_one,
        one_smul]
    refine Commute.add_right (Matrix.ext fun z y ↦ ?_) (Commute.sum_right _ _ _ fun p _ ↦ ?_)
    · rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      by_cases h0 : translationMatrix V b s γ z y = 0
      · rw [h0, mul_zero, mul_zero]
      · have h1 := hb.ev_eq_of_repr_fullTranslation_ne_zero hT h0
        congr 2
        exact Finset.sum_congr rfl fun e _ ↦ congrArg (a e * ·) (h1 e)
    · rw [coupled_term]
      by_cases hp : c' p = 0
      · rw [hp, zero_smul]
        exact Commute.zero_right _
      · refine Commute.smul_right (Commute.add_right ((hloop _ (hplaq p hp)).smul_right _)
          ((hloop _ ?_).smul_right _)) _
        rw [Lattice.Path.steps_reverse, linePhase_reverse, hplaq p hp, inv_one]
  · -- the symmetry fixes the state without flux
    intro y
    change (pureBasis b V E).repr (fullTranslation D V γ (pureBasis b V E (cutoffIndex V s y)))
      (cutoffIndex V s fun _ ↦ ⟨o, ho⟩) = _
    split_ifs with hy
    · rw [hy, repr_fullTranslation]
      refine Finset.prod_eq_one fun e _ ↦ ?_
      obtain ⟨r, hr⟩ := hb.vacuum
      have h1 : leftHom D (γ e) (b o) = b o := by
        rw [hr]
        exact RepFunctions.ext fun _ ↦ rfl
      change b.repr (leftHom D (γ e) (b o)) o = 1
      rw [h1, Module.Basis.repr_self, Finsupp.single_eq_same]
    · by_contra h
      refine hy (funext fun e ↦ Subtype.ext ?_)
      have h1 : ev (y e) = ev o := hb.ev_eq_of_repr_fullTranslation_ne_zero hT h e
      by_contra h2
      have h3 := hb.le_ev _ h2
      rw [h1, hb.ev_vacuum] at h3
      exact h3.not_gt hc
  · intro h
    exact hl (inv_eq_one.1 (Units.ext h))
  · rw [hb.compressMatrix_loopOperator V ho, hb.translationMatrix_mul_reprMatrix hθ hT hs,
      smul_smul, Units.inv_mul, one_smul]

end YangMills

end LGT

end
