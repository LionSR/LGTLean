/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MatrixNet
import LGTLean.Net.SiteProducts
import LGTLean.Realization.MultilinearIntegral
import LGTLean.Reduction.ProductVacuum.ThermalDecay
import QICLean.Analysis.Exponential.KroneckerExponential
import QICLean.Analysis.Norm.ContractionChain

/-!
# Traces with two charges at high temperature

Let every link `e : v → w` of a finite graph have finitely many states, with two commuting families
of contractions `L_g` and `R_g`, `g ∈ G`, that fix a state `o`, the vacuum. For the Hamiltonian
`H = Σ_e u_e + Σ_k h_k` with local terms `h_k` let

`Z(g) = Tr (e^{-βH} ⊗_{e : v → w} L_{g_v} R_{g_w})`, `g ∈ G^V` (`ManyBody.linkTrace`).

Let every vertex have a finite-dimensional space of matter with contractions `M_v(g)` such that
`∫ tr M_v(g) dg = 1`. The theorem (`ManyBody.IsChargedLinks.norm_covariance_le`): if the terms and
the Gibbs weights of the excited states of the links are small, then for

`I(B) = ∫ Z(g) Π_v tr (M_v(g_v) B_v) dg`

and matrices `B₀`, `B₁` at the vertices `x ≠ y`

`|I(B₀, B₁) I(1) - I(B₀) I(B₁)| ≤ C e^{-ℓ} |I(1)|²`, `ℓ` the distance of `x` and `y`.

In a gauge theory `M_x` is the sum of the trivial and of a charged representation, so that integrals
of `Z(g)` with characters are correlations of the occupation numbers of static matter.

*Proof.* `I(B)` is a trace over the states of the links and of the matter with the operators
`P_v = ∫ (⊗_e L R) M_v(g) dg` of the vertices (`ManyBody.IsChargedLinks.gaussTrace_eq`). These
satisfy the assumptions `ManyBody.IsGaussSystem` of the expansion in
`LGTLean/Net/ThermalPolymers.lean` (`ManyBody.IsChargedLinks.isGaussSystem`). The matter has no
energy and no terms, and `P_v` need not be a projection.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

universe u

namespace ManyBody

/-! ### Integrals of matrices -/

section Integrals

variable {G A : Type*} [MeasurableSpace G] {μ : Measure G} [Fintype A] [DecidableEq A]

theorem integral_matrix_apply {f : G → Matrix A A ℂ} (hf : Integrable f μ) (i j : A) :
    (∫ g, f g ∂μ) i j = ∫ g, f g i j ∂μ :=
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).integral_comp_comm hf).symm

theorem integral_matrix_mul {f : G → Matrix A A ℂ} (hf : Integrable f μ) (B : Matrix A A ℂ) :
    (∫ g, f g ∂μ) * B = ∫ g, f g * B ∂μ :=
  ((LinearMap.toContinuousLinearMap (LinearMap.mulRight ℂ B)).integral_comp_comm hf).symm

theorem mul_integral_matrix {f : G → Matrix A A ℂ} (hf : Integrable f μ) (B : Matrix A A ℂ) :
    B * (∫ g, f g ∂μ) = ∫ g, B * f g ∂μ :=
  ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ B)).integral_comp_comm hf).symm

theorem trace_integral_matrix {f : G → Matrix A A ℂ} (hf : Integrable f μ) :
    (∫ g, f g ∂μ).trace = ∫ g, (f g).trace ∂μ :=
  ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap A ℂ ℂ)).integral_comp_comm hf).symm

theorem commute_integral_matrix {f f' : G → Matrix A A ℂ} (hf : Integrable f μ)
    (hf' : Integrable f' μ) (h : ∀ g g', Commute (f g) (f' g')) :
    Commute (∫ g, f g ∂μ) (∫ g, f' g ∂μ) := by
  have h1 : ∀ g', Commute (∫ g, f g ∂μ) (f' g') := fun g' ↦ by
    rw [Commute, SemiconjBy, integral_matrix_mul hf, mul_integral_matrix hf]
    exact integral_congr_ae (.of_forall fun g ↦ h g g')
  rw [Commute, SemiconjBy, mul_integral_matrix hf', integral_matrix_mul hf']
  exact integral_congr_ae (.of_forall fun g ↦ h1 g)

end Integrals

/-- A product of commuting elements all but one of which are one. -/
theorem noncommProd_ite {W A : Type*} [Fintype W] [DecidableEq W] [Monoid A] (w₀ : W) (a : W → A)
    (h : ((univ : Finset W) : Set W).Pairwise
      (Function.onFun Commute fun w ↦ if w = w₀ then a w else 1)) :
    univ.noncommProd (fun w ↦ if w = w₀ then a w else 1) h = a w₀ := by
  have h1 : insert w₀ (univ.erase w₀) = (univ : Finset W) := insert_erase (mem_univ _)
  have h2 : (((insert w₀ (univ.erase w₀) : Finset W)) : Set W).Pairwise
      (Function.onFun Commute fun w ↦ if w = w₀ then a w else 1) := by rwa [h1]
  rw [← noncommProd_congr h1 (fun _ _ ↦ rfl) h2, noncommProd_insert_of_notMem _ _ _ _
    (notMem_erase _ _), ite_eq_left rfl, noncommProd_eq_pow_card _ _ _ 1 fun w hw ↦
      ite_eq_right (ne_of_mem_erase hw), one_pow, mul_one]

/-! ### Links and matter -/

/-- The states of a site: `F` for a link, `m` for the matter at a vertex. -/
abbrev ChargeSite (E V : Type*) (F m : Type u) : E ⊕ V → Type u := Sum.elim (fun _ ↦ F) fun _ ↦ m

section Sites

variable {E V : Type*} {F m : Type u}

instance [Fintype F] [Fintype m] : ∀ s, Fintype (ChargeSite E V F m s)
  | .inl _ => inferInstanceAs (Fintype F)
  | .inr _ => inferInstanceAs (Fintype m)

instance [DecidableEq F] [DecidableEq m] : ∀ s, DecidableEq (ChargeSite E V F m s)
  | .inl _ => inferInstanceAs (DecidableEq F)
  | .inr _ => inferInstanceAs (DecidableEq m)

variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
  [Fintype m] [DecidableEq m]

/-- The states of the links and those of the matter. -/
def siteSplit : (∀ s, ChargeSite E V F m s) ≃ (E → F) × (V → m) := Equiv.sumPiEquivProdPi _

/-- The matrix `A ⊗ B` of an operator of the links and one of the matter. -/
def linkMatter (A : Matrix (E → F) (E → F) ℂ) (B : Matrix (V → m) (V → m) ℂ) :
    Matrix (∀ s, ChargeSite E V F m s) (∀ s, ChargeSite E V F m s) ℂ :=
  (A ⊗ₖ B).submatrix siteSplit siteSplit

/-- The states of the links. -/
def linkState (x : ∀ s, ChargeSite E V F m s) : E → F := (siteSplit x).1

/-- The states of the matter. -/
def matterState (x : ∀ s, ChargeSite E V F m s) : V → m := (siteSplit x).2

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
  [Fintype m] [DecidableEq m] in
theorem linkMatter_apply (A : Matrix (E → F) (E → F) ℂ) (B : Matrix (V → m) (V → m) ℂ)
    (x y : ∀ s, ChargeSite E V F m s) :
    linkMatter A B x y = A (linkState x) (linkState y) * B (matterState x) (matterState y) :=
  rfl

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
  [Fintype m] [DecidableEq m] in
theorem state_ext {x y : ∀ s, ChargeSite E V F m s} (h : linkState x = linkState y)
    (h' : matterState x = matterState y) : x = y := siteSplit.injective (Prod.ext h h')

omit [DecidableEq F] [DecidableEq m] in
theorem linkMatter_mul (A A' : Matrix (E → F) (E → F) ℂ) (B B' : Matrix (V → m) (V → m) ℂ) :
    linkMatter A B * linkMatter A' B' = linkMatter (A * A') (B * B') := by
  rw [linkMatter, linkMatter, submatrix_mul_equiv, ← mul_kronecker_mul]
  rfl

omit [DecidableEq E] [DecidableEq V] [Fintype F] [Fintype m] in
theorem linkMatter_one : linkMatter (E := E) (V := V) (F := F) (m := m) 1 1 = 1 := by
  rw [linkMatter, one_kronecker_one, submatrix_one_equiv]

omit [DecidableEq F] [DecidableEq m] in
theorem trace_linkMatter (A : Matrix (E → F) (E → F) ℂ) (B : Matrix (V → m) (V → m) ℂ) :
    (linkMatter A B).trace = A.trace * B.trace := by
  rw [← trace_kronecker]
  exact Fintype.sum_equiv siteSplit _ _ fun x ↦ rfl

theorem piKronecker_chargeSite (K : ∀ s, Matrix (ChargeSite E V F m s) (ChargeSite E V F m s) ℂ) :
    piKronecker K =
      linkMatter (piKronecker fun e ↦ K (.inl e)) (piKronecker fun v ↦ K (.inr v)) := by
  ext x y
  rw [linkMatter_apply, piKronecker_apply, Fintype.prod_sum_type]
  rfl

/-- An operator of the links as an algebra homomorphism. -/
def linkHom : Matrix (E → F) (E → F) ℂ →ₐ[ℂ]
    Matrix (∀ s, ChargeSite E V F m s) (∀ s, ChargeSite E V F m s) ℂ where
  toFun A := linkMatter A 1
  map_one' := linkMatter_one
  map_mul' A B := by rw [linkMatter_mul, one_mul]
  map_zero' := by ext; rw [linkMatter_apply, Matrix.zero_apply, zero_mul]; rfl
  map_add' A B := by
    ext
    rw [Matrix.add_apply, linkMatter_apply, linkMatter_apply, linkMatter_apply, Matrix.add_apply,
      add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← linkMatter_one]
    ext
    rw [Matrix.smul_apply, linkMatter_apply, linkMatter_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc]

theorem linkHom_apply (A : Matrix (E → F) (E → F) ℂ) :
    linkHom (V := V) (m := m) A = linkMatter A 1 := rfl

theorem linkHom_exp (A : Matrix (E → F) (E → F) ℂ) :
    linkHom (V := V) (m := m) (exp A) = exp (linkHom A) := by
  let _ : NormedAlgebra ℚ (Matrix (E → F) (E → F) ℂ) := .restrictScalars ℚ ℂ _
  exact map_exp (linkHom (V := V) (m := m) (E := E) (F := F))
    (LinearMap.continuous_of_finiteDimensional (linkHom (V := V) (m := m)).toLinearMap) A

theorem conjTranspose_linkHom (A : Matrix (E → F) (E → F) ℂ) :
    (linkHom (V := V) (m := m) A)ᴴ = linkHom Aᴴ := by
  ext x y
  rw [conjTranspose_apply, linkHom_apply, linkHom_apply, linkMatter_apply, linkMatter_apply,
    star_mul', conjTranspose_apply, ← conjTranspose_apply (1 : Matrix (V → m) (V → m) ℂ),
    conjTranspose_one]

theorem norm_linkHom_le (A : Matrix (E → F) (E → F) ℂ) :
    ‖linkHom (V := V) (m := m) A‖ ≤ ‖A‖ := by
  let φ : Matrix (E → F) (E → F) ℂ →⋆ₐ[ℂ]
      Matrix (∀ s, ChargeSite E V F m s) (∀ s, ChargeSite E V F m s) ℂ :=
    { linkHom (V := V) (m := m) with map_star' := fun A ↦ (conjTranspose_linkHom A).symm }
  exact NonUnitalStarAlgHom.norm_apply_le φ A

theorem linkHom_mem {A : Matrix (E → F) (E → F) ℂ} {S : Finset E}
    (hA : A ∈ supportedOperators (fun _ : E ↦ F) S) : linkHom (V := V) (m := m) A ∈
      supportedOperators (ChargeSite E V F m) (S.map Function.Embedding.inl) := by
  rw [mem_supportedOperators_iff] at hA ⊢
  have hn : ∀ v : V, (Sum.inr v : E ⊕ V) ∉ S.map Function.Embedding.inl := fun v ↦ by simp
  have hm : ∀ e : E, e ∉ S → (Sum.inl e : E ⊕ V) ∉ S.map Function.Embedding.inl :=
    fun e he ↦ by simpa using he
  refine ⟨fun x y ⟨s, hs, hne⟩ ↦ ?_, fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
  · rw [linkHom_apply, linkMatter_apply]
    rcases s with e | v
    · rw [hA.1 (linkState x) (linkState y) ⟨e, fun h ↦ hs (mem_map_of_mem _ h), hne⟩, zero_mul]
    · have h1 : matterState x ≠ matterState y := fun h ↦ hne (congrFun h v)
      rw [Matrix.one_apply_ne h1, mul_zero]
  · rw [linkHom_apply, linkMatter_apply, linkMatter_apply]
    have h5 : matterState x = matterState y := funext fun v ↦ h3 _ (hn v)
    have h6 : matterState x' = matterState y' := funext fun v ↦ h4 _ (hn v)
    rw [h5, h6, Matrix.one_apply_eq, Matrix.one_apply_eq]
    exact congrArg (· * 1) (hA.2 _ _ _ _ (fun e he ↦ h1 _ (mem_map_of_mem _ he))
      (fun e he ↦ h2 _ (mem_map_of_mem _ he)) (fun e he ↦ h3 _ (hm e he))
      fun e he ↦ h4 _ (hm e he))

end Sites

theorem isTraceNet_matrixNet {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] : IsTraceNet (matrixNet X) where
  apply_eq_zero hO _ _ h := (mem_supportedOperators_iff.1 hO).1 _ _ h
  diag_congr hO _ _ h := (mem_supportedOperators_iff.1 hO).2 _ _ _ _ h h (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl

/-! ### The charges -/

section Charges

variable {E V K G : Type*} {F m : Type u} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype F] [DecidableEq F] [Fintype m] [DecidableEq m] [DecidableEq K] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]

/-- The ends of a link, and the vertex of the matter. -/
def chargeEnds (src dst : E → V) : E ⊕ V → Finset V :=
  Sum.elim (fun e ↦ {src e, dst e}) fun v ↦ {v}

/-- **Links with translations from both sides and matter with an average charge.** `L g` and `R g`
are commuting contractions of the states of a link that fix the vacuum `o`; `M v g` are contractions
of the states of the matter at `v` with `∫ tr M_v(g) dg = 1`. -/
structure IsChargedLinks (μ : Measure G) (L R : G → Matrix F F ℂ) (o : F)
    (M : V → G → Matrix m m ℂ) (u : E → F → ℝ) (h : K → Matrix (E → F) (E → F) ℂ)
    (T : K → Finset E) (β ε : ℝ) : Prop where
  continuous_left : Continuous L
  continuous_right : Continuous R
  continuous_matter : ∀ v, Continuous (M v)
  commute : ∀ g g', Commute (L g) (R g')
  norm_left : ∀ g, ‖L g‖ ≤ 1
  norm_right : ∀ g, ‖R g‖ ≤ 1
  norm_matter : ∀ v g, ‖M v g‖ ≤ 1
  left_vacuum : ∀ g, L g * diagonal (fun x ↦ if x = o then 1 else 0) =
    diagonal fun x ↦ if x = o then 1 else 0
  right_vacuum : ∀ g, R g * diagonal (fun x ↦ if x = o then 1 else 0) =
    diagonal fun x ↦ if x = o then 1 else 0
  integral_matter : ∀ v, ∫ g, (M v g).trace ∂μ = 1
  term_mem : ∀ k, h k ∈ supportedOperators (fun _ : E ↦ F) (T k)
  isHermitian_term : ∀ k, (h k).IsHermitian
  nonempty_term : ∀ k, (T k).Nonempty
  beta_nonneg : 0 ≤ β
  vacuum_energy : ∀ e, u e o = 0
  excited_le : ∀ e, ∑ x ∈ univ.erase o, Real.exp (-(β * u e x)) ≤ ε
  excited_le_one : ε ≤ 1

variable (src dst : E → V) (L R : G → Matrix F F ℂ) (M : V → G → Matrix m m ℂ)

/-- The factor of a link in the operator of the vertex `w`. -/
def linkFactor (w : V) (e : E) (g : G) : Matrix F F ℂ :=
  (if w = src e then L g else 1) * (if w = dst e then R g else 1)

/-- The factors of the operator of the vertex `w`, with the links in `S`. -/
def chargeFactor (w : V) (S : Finset (E ⊕ V)) (g : G) :
    ∀ s, Matrix (ChargeSite E V F m s) (ChargeSite E V F m s) ℂ
  | .inl e => if .inl e ∈ S then linkFactor src dst L R w e g else (1 : Matrix F F ℂ)
  | .inr v => if w = v then M w g else (1 : Matrix m m ℂ)

section Factors

variable {src dst L R M} {w v : V} {S : Finset (E ⊕ V)} {g : G} {e : E}

omit [Fintype E] [Fintype V] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
theorem chargeFactor_link (h : .inl e ∈ S) :
    chargeFactor src dst L R M w S g (.inl e) = linkFactor src dst L R w e g := ite_eq_left h

omit [Fintype E] [Fintype V] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
theorem chargeFactor_link_notMem (h : .inl e ∉ S) :
    chargeFactor src dst L R M w S g (.inl e) = (1 : Matrix F F ℂ) := ite_eq_right h

omit [Fintype E] [Fintype V] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
theorem chargeFactor_self : chargeFactor src dst L R M w S g (.inr w) = M w g := ite_eq_left rfl

omit [Fintype E] [Fintype V] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
theorem chargeFactor_matter_ne (h : w ≠ v) :
    chargeFactor src dst L R M w S g (.inr v) = (1 : Matrix m m ℂ) := ite_eq_right h

theorem piKronecker_chargeFactor : piKronecker (chargeFactor src dst L R M w univ g) =
    linkMatter (piKronecker fun e ↦ linkFactor src dst L R w e g)
      (piKronecker fun v ↦ if w = v then M w g else 1) := by
  rw [piKronecker_chargeSite]
  exact congrArg₂ _ (congrArg piKronecker (funext fun e ↦ chargeFactor_link (mem_univ _))) rfl

omit [Fintype E] [DecidableEq E] [Fintype V] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem linkFactor_eq_one (h : w ≠ src e) (h' : w ≠ dst e) : linkFactor src dst L R w e g = 1 := by
  rw [linkFactor, ite_eq_right h, ite_eq_right h', mul_one]

end Factors

/-- **The operator of the vertex `w`**: the mean over the group. -/
def chargeOp (μ : Measure G) (w : V) (S : Finset (E ⊕ V)) :
    Matrix (∀ s, ChargeSite E V F m s) (∀ s, ChargeSite E V F m s) ℂ :=
  ∫ g, piKronecker (chargeFactor src dst L R M w S g) ∂μ

/-- The factors of an operator of the matter. -/
def matterFactor (B : V → Matrix m m ℂ) :
    ∀ s, Matrix (ChargeSite E V F m s) (ChargeSite E V F m s) ℂ
  | .inl _ => (1 : Matrix F F ℂ)
  | .inr v => B v

/-- The energies of the links; the matter has no energy. -/
def chargeEnergy (u : E → F → ℝ) : ∀ s, ChargeSite E V F m s → ℝ
  | .inl e => u e
  | .inr _ => fun _ ↦ 0

/-- The vacuum of the links, and an arbitrary state of the matter. -/
def chargeVacuum (o : F) (m₁ : m) : ∀ s, ChargeSite E V F m s
  | .inl _ => o
  | .inr _ => m₁

variable {src dst L R M} {μ : Measure G} [IsProbabilityMeasure μ] {o : F} {u : E → F → ℝ}
  {h : K → Matrix (E → F) (E → F) ℂ} {T : K → Finset E} {β ε : ℝ}
  (H : IsChargedLinks μ L R o M u h T β ε)

include H

namespace IsChargedLinks

omit [Fintype V] [DecidableEq K] [CompactSpace G] [OpensMeasurableSpace G]
  [IsProbabilityMeasure μ] in
theorem continuous_linkFactor (w : V) (e : E) : Continuous (linkFactor src dst L R w e) := by
  refine Continuous.mul ?_ ?_
  · exact continuous_if_const _ (fun _ ↦ H.continuous_left) fun _ ↦ continuous_const
  · exact continuous_if_const _ (fun _ ↦ H.continuous_right) fun _ ↦ continuous_const

omit [Fintype V] [DecidableEq K] [CompactSpace G] [OpensMeasurableSpace G]
  [IsProbabilityMeasure μ] in
theorem norm_linkFactor_le (w : V) (e : E) (g : G) : ‖linkFactor src dst L R w e g‖ ≤ 1 := by
  have h1 : ‖if w = src e then L g else 1‖ ≤ 1 := by
    split_ifs
    exacts [H.norm_left g, (IsStarProjection.one _).norm_le]
  have h2 : ‖if w = dst e then R g else 1‖ ≤ 1 := by
    split_ifs
    exacts [H.norm_right g, (IsStarProjection.one _).norm_le]
  exact (norm_mul_le _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1))

omit [Fintype V] [DecidableEq K] [CompactSpace G] [OpensMeasurableSpace G]
  [IsProbabilityMeasure μ] in
theorem linkFactor_vacuum (w : V) (e : E) (g : G) :
    linkFactor src dst L R w e g * diagonal (fun x ↦ if x = o then 1 else 0) =
      diagonal fun x ↦ if x = o then 1 else 0 := by
  have h1 : (if w = dst e then R g else 1) * diagonal (fun x ↦ if x = o then 1 else 0) =
      diagonal fun x ↦ if x = o then 1 else 0 := by
    split_ifs
    exacts [H.right_vacuum g, one_mul _]
  have h2 : (if w = src e then L g else 1) * diagonal (fun x ↦ if x = o then 1 else 0) =
      diagonal fun x ↦ if x = o then 1 else 0 := by
    split_ifs
    exacts [H.left_vacuum g, one_mul _]
  rw [linkFactor, Matrix.mul_assoc, h1, h2]

theorem continuous_chargeFactor (w : V) (S : Finset (E ⊕ V)) (s : E ⊕ V) :
    Continuous fun g ↦ chargeFactor src dst L R M w S g s := by
  rcases s with e | v
  · change Continuous fun g ↦ if .inl e ∈ S then linkFactor src dst L R w e g else 1
    exact continuous_if_const _ (fun _ ↦ H.continuous_linkFactor w e) fun _ ↦ continuous_const
  · change Continuous fun g ↦ if w = v then M w g else 1
    exact continuous_if_const _ (fun _ ↦ H.continuous_matter w) fun _ ↦ continuous_const

omit [Fintype V] [DecidableEq K] [CompactSpace G] [OpensMeasurableSpace G]
  [IsProbabilityMeasure μ] in
theorem norm_chargeFactor_le (w : V) (S : Finset (E ⊕ V)) (g : G) (s : E ⊕ V) :
    ‖chargeFactor src dst L R M w S g s‖ ≤ 1 := by
  rcases s with e | v
  · change ‖if .inl e ∈ S then linkFactor src dst L R w e g else 1‖ ≤ 1
    split_ifs
    exacts [H.norm_linkFactor_le w e g, (IsStarProjection.one _).norm_le]
  · change ‖if w = v then M w g else 1‖ ≤ 1
    split_ifs
    exacts [H.norm_matter w g, (IsStarProjection.one _).norm_le]

theorem continuous_piKronecker (w : V) (S : Finset (E ⊕ V)) :
    Continuous fun g ↦ piKronecker (chargeFactor src dst L R M w S g) := by
  refine continuous_matrix fun x y ↦ ?_
  simp only [piKronecker_apply]
  exact continuous_finsetProd _ fun s _ ↦
    (H.continuous_chargeFactor w S s).matrix_elem (x s) (y s)

theorem integrable (w : V) (S : Finset (E ⊕ V)) :
    Integrable (fun g ↦ piKronecker (chargeFactor src dst L R M w S g)) μ :=
  (H.continuous_piKronecker w S).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [Fintype V] [DecidableEq K] [CompactSpace G] [OpensMeasurableSpace G]
  [IsProbabilityMeasure μ] in
theorem commute_linkFactor {w w' : V} (hw : w ≠ w') (e : E) (g g' : G) :
    Commute (linkFactor src dst L R w e g) (linkFactor src dst L R w' e g') := by
  have h1 : ∀ (p : Prop) [Decidable p] (q : Prop) [Decidable q] (g g' : G),
      Commute (if p then L g else 1) (if q then R g' else 1) := fun p _ q _ g g' ↦ by
    split_ifs
    exacts [H.commute g g', .one_right _, .one_left _, .one_left _]
  have h2 : ∀ (f : G → Matrix F F ℂ) (a : V), Commute (if w = a then f g else 1)
      (if w' = a then f g' else 1) := fun f a ↦ by
    split_ifs with h h'
    · exact absurd (h.trans h'.symm) hw
    all_goals first | exact .one_right _ | exact .one_left _
  exact ((h2 L _).mul_right (h1 _ _ _ _)).mul_left
    (((h1 _ _ _ _).symm).mul_right (h2 R _))

/-- The operators of two vertices commute. -/
theorem commute_factor {w w' : V} (hw : w ≠ w') (S : Finset (E ⊕ V)) (g g' : G) :
    Commute (piKronecker (chargeFactor src dst L R M w S g))
      (piKronecker (chargeFactor src dst L R M w' S g')) := by
  rw [Commute, SemiconjBy, piKronecker_mul, piKronecker_mul]
  refine congrArg _ (funext fun s ↦ ?_)
  rcases s with e | v
  · change (if _ then linkFactor src dst L R w e g else 1) *
      (if _ then linkFactor src dst L R w' e g' else 1) =
        (if _ then linkFactor src dst L R w' e g' else 1) *
          (if _ then linkFactor src dst L R w e g else 1)
    split_ifs
    exacts [H.commute_linkFactor hw e g g', rfl]
  · change (if w = v then M w g else 1) * (if w' = v then M w' g' else 1) =
      (if w' = v then M w' g' else 1) * (if w = v then M w g else 1)
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hw
    · rw [mul_one, one_mul]
    · rw [mul_one, one_mul]
    · rfl

omit H in
omit [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G] [IsProbabilityMeasure μ] in
/-- The average of operators of a region is an operator of the region. -/
theorem integral_mem_supportedOperators {S : Type*} [Fintype S] [DecidableEq S] {X : S → Type*}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {A : Finset S}
    {f : G → Matrix (∀ s, X s) (∀ s, X s) ℂ} (hf : Integrable f μ)
    (h : ∀ g, f g ∈ supportedOperators X A) : ∫ g, f g ∂μ ∈ supportedOperators X A := by
  refine mem_supportedOperators_iff.2 ⟨fun x y hxy ↦ ?_, fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
  · rw [integral_matrix_apply hf]
    simp only [fun g ↦ (mem_supportedOperators_iff.1 (h g)).1 x y hxy, integral_zero]
  · rw [integral_matrix_apply hf, integral_matrix_apply hf]
    exact integral_congr_ae (.of_forall fun g ↦
      (mem_supportedOperators_iff.1 (h g)).2 x y x' y' h1 h2 h3 h4)

omit H in
theorem siteDiagonal_eq_piKronecker {S : Type*} [Fintype S] [DecidableEq S] {X : S → Type*}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] (g : ∀ s, X s → ℂ) :
    siteDiagonal g = piKronecker fun s ↦ diagonal (g s) := (piKronecker_diagonal g).symm

/-- **The assumptions of the high temperature expansion.** -/
theorem isGaussSystem (m₁ : m) : IsGaussSystem (matrixNet (ChargeSite E V F m)) (chargeVacuum o m₁)
    (chargeEnergy u) (fun k ↦ linkHom (h k)) (fun k ↦ (T k).map Function.Embedding.inl) β
    (chargeEnds src dst) (univ.map Function.Embedding.inl)
    (chargeOp src dst L R M μ) (fun _ ↦ 1) (Fintype.card m) ε := by
  have hLk : ∀ e : E, (Sum.inl e : E ⊕ V) ∈ (univ : Finset E).map Function.Embedding.inl :=
    fun e ↦ mem_map_of_mem _ (mem_univ e)
  have hLk' : ∀ v : V, (Sum.inr v : E ⊕ V) ∉ (univ : Finset E).map Function.Embedding.inl :=
    fun v ↦ by simp
  have hcell : ∀ w : V, cellSites (chargeEnds src dst) (univ.map Function.Embedding.inl) w =
      {(Sum.inr w : E ⊕ V)} := fun w ↦ by
    ext s
    rcases s with e | v
    · simp [cellSites, chargeEnds]
    · simp [cellSites, chargeEnds, eq_comm]
  exact
  { isTraceNet := isTraceNet_matrixNet
    diagonal_mem := fun s g ↦ by
      refine mem_supportedOperators_iff.2 ⟨fun x y ⟨v, _, hne⟩ ↦
        diagonal_apply_ne _ fun h ↦ hne (congrFun h v), fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
      by_cases hxy : x s = y s
      · have h5 : x = y := funext fun v ↦ if hv : v = s then hv ▸ hxy else h3 v (by simpa using hv)
        have h6 : x' = y' := funext fun v ↦ if hv : v = s then by
          subst hv
          rw [← h1 v (mem_singleton_self v), ← h2 v (mem_singleton_self v), hxy]
          else h4 v (by simpa using hv)
        rw [h5, h6, diagonal_apply_eq, diagonal_apply_eq, h2 s (mem_singleton_self s)]
      · rw [diagonal_apply_ne _ fun h ↦ hxy (congrFun h s), diagonal_apply_ne _ fun h ↦ hxy ?_]
        rw [h1 s (mem_singleton_self s), h2 s (mem_singleton_self s), congrFun h s]
    term_mem := fun k ↦ linkHom_mem (H.term_mem k)
    isHermitian_term := fun k ↦ by
      rw [Matrix.IsHermitian, conjTranspose_linkHom, (H.isHermitian_term k).eq]
    nonempty_term := fun k ↦ (H.nonempty_term k).map
    beta_nonneg := H.beta_nonneg
    nonempty_ends := by
      rintro (e | v)
      exacts [⟨src e, by simp [chargeEnds]⟩, ⟨v, by simp [chargeEnds]⟩]
    ends_matter := by
      rintro (e | v) hs
      exacts [absurd (hLk e) hs, ⟨v, rfl⟩]
    gauss_mem := fun w S ↦ by
      refine integral_mem_supportedOperators (H.integrable w S) fun g ↦
        piKronecker_mem_supportedOperators ?_
      rintro (e | v) hs
      · by_cases h1 : (Sum.inl e : E ⊕ V) ∈ S
        · have h2 : ¬ (w = src e ∨ w = dst e) := fun h2 ↦
            hs (mem_filter.2 ⟨mem_univ _, by simpa [chargeEnds] using h2, fun _ ↦ h1⟩)
          rw [not_or] at h2
          exact (chargeFactor_link h1).trans (linkFactor_eq_one h2.1 h2.2)
        · exact chargeFactor_link_notMem h1
      · refine chargeFactor_matter_ne fun h ↦ hs (mem_filter.2
          ⟨mem_univ _, by simp [chargeEnds, h], fun h1 ↦ absurd h1 (hLk' v)⟩)
    gauss_congr := fun w S S' h1 ↦ by
      refine integral_congr_ae (.of_forall fun g ↦ congrArg _ (funext fun s ↦ ?_))
      rcases s with e | v
      · have h2 := h1 _ (hLk e)
        simp only [chargeEnds, Sum.elim_inl, mem_insert, mem_singleton] at h2
        by_cases h3 : w = src e ∨ w = dst e
        · by_cases h4 : (Sum.inl e : E ⊕ V) ∈ S
          · exact (chargeFactor_link h4).trans (chargeFactor_link ((h2 h3).1 h4)).symm
          · exact (chargeFactor_link_notMem h4).trans
              (chargeFactor_link_notMem fun h ↦ h4 ((h2 h3).2 h)).symm
        · rw [not_or] at h3
          have h4 : ∀ S : Finset (E ⊕ V), chargeFactor src dst L R M w S g (.inl e) =
              (1 : Matrix F F ℂ) := fun S ↦ by
            by_cases h4 : (Sum.inl e : E ⊕ V) ∈ S
            exacts [(chargeFactor_link h4).trans (linkFactor_eq_one h3.1 h3.2),
              chargeFactor_link_notMem h4]
          exact (h4 S).trans (h4 S').symm
      · rfl
    gauss_vacuum := fun w S ↦ by
      rw [chargeOp, chargeOp, integral_matrix_mul (H.integrable w _),
        integral_matrix_mul (H.integrable w _)]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      beta_reduce
      rw [siteDiagonal_eq_piKronecker, piKronecker_mul, piKronecker_mul]
      refine congrArg _ (funext fun s ↦ ?_)
      rcases s with e | v
      · by_cases he : (Sum.inl e : E ⊕ V) ∈ S
        · exact congrArg (· * _)
            ((chargeFactor_link (mem_univ _)).trans (chargeFactor_link he).symm)
        · have h1 : diagonal (vacuumFactor (chargeVacuum (E := E) (V := V) o m₁)
              (univ.map Function.Embedding.inl \ S) (.inl e)) =
                diagonal fun x : F ↦ if x = o then (1 : ℂ) else 0 := by
            refine congrArg _ (funext fun x ↦ ?_)
            rw [vacuumFactor, ite_eq_left (mem_sdiff.2 ⟨hLk e, he⟩)]
            rfl
          rw [h1]
          set P := diagonal fun x : F ↦ if x = o then (1 : ℂ) else 0 with hP
          have h2 := congrArg (fun A : Matrix F F ℂ ↦ A * P)
            (chargeFactor_link (src := src) (dst := dst) (L := L) (R := R) (M := M) (w := w)
              (g := g) (mem_univ (Sum.inl e : E ⊕ V)))
          have h3 := congrArg (fun A : Matrix F F ℂ ↦ A * P)
            (chargeFactor_link_notMem (src := src) (dst := dst) (L := L) (R := R) (M := M) (w := w)
              (g := g) he)
          exact (h2.trans (H.linkFactor_vacuum w e g)).trans (h3.trans (one_mul P)).symm
      · rfl
    gauss_commute := fun w w' S ↦ by
      by_cases hw : w = w'
      · rw [hw]
      · exact commute_integral_matrix (H.integrable w S) (H.integrable w' S)
          (H.commute_factor hw S)
    norm_gauss_le := fun w S ↦ by
      refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun g ↦
        norm_piKronecker_le_one (H.norm_chargeFactor_le w S g))).trans_eq ?_
      simp
    weight_eq := fun w ↦ by
      have h1 : siteDiagonal (gibbsFactor (chargeEnergy (V := V) (m := m) u) β
          (cellSites (chargeEnds src dst) (univ.map Function.Embedding.inl) w)) = 1 := by
        rw [← siteDiagonal_one]
        refine congrArg _ (funext fun s ↦ funext fun x ↦ ?_)
        rw [gibbsFactor, hcell]
        rcases s with e | v
        · simp
        · simp [chargeEnergy]
      rw [h1, mul_one, hcell, ← trace_mul_vacuumFactor, chargeOp,
        integral_matrix_mul (H.integrable w _), trace_integral_matrix
          ((H.integrable w ∅).mul_const _), ← H.integral_matter w]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      beta_reduce
      rw [siteDiagonal_eq_piKronecker, piKronecker_mul, trace_piKronecker,
        Finset.prod_eq_single (Sum.inr w)]
      · have h2 : diagonal (vacuumFactor (chargeVacuum (E := E) (V := V) o m₁)
            ({(Sum.inr w : E ⊕ V)}ᶜ) (.inr w)) = (1 : Matrix m m ℂ) := by
          rw [← diagonal_one]
          refine congrArg _ (funext fun x ↦ ?_)
          rw [vacuumFactor, ite_eq_right (by simp)]
        rw [h2]
        exact congrArg Matrix.trace
          ((congrArg (· * _) chargeFactor_self).trans (mul_one _)).symm
      · rintro (e | v) - hs
        · have h2 : vacuumFactor (chargeVacuum (E := E) (V := V) o m₁)
              ({(Sum.inr w : E ⊕ V)}ᶜ) (.inl e) = fun x : F ↦ if x = o then (1 : ℂ) else 0 := by
            funext x
            rw [vacuumFactor, ite_eq_left (by simp)]
            rfl
          rw [h2]
          refine (congrArg Matrix.trace ((congrArg (· * _) (chargeFactor_link_notMem
            (notMem_empty _))).trans (one_mul _))).trans ((trace_diagonal _).trans ?_)
          exact (Finset.sum_ite_eq' univ o fun _ ↦ (1 : ℂ)).trans (ite_eq_left (mem_univ o))
        · have hv : w ≠ v := fun h ↦ hs (by rw [h])
          have h2 : vacuumFactor (chargeVacuum (E := E) (V := V) o m₁)
              ({(Sum.inr w : E ⊕ V)}ᶜ) (.inr v) = fun x : m ↦ if x = m₁ then (1 : ℂ) else 0 := by
            funext x
            rw [vacuumFactor, ite_eq_left (by simpa using hv.symm)]
            rfl
          rw [h2]
          refine (congrArg Matrix.trace ((congrArg (· * _) (chargeFactor_matter_ne hv)).trans
            (one_mul _))).trans ((trace_diagonal _).trans ?_)
          exact (Finset.sum_ite_eq' univ m₁ fun _ ↦ (1 : ℂ)).trans (ite_eq_left (mem_univ m₁))
      · exact fun h ↦ absurd (mem_univ _) h
    weight_le := fun w ↦ by
      rw [hcell, prod_singleton, norm_one, mul_one]
      change ∑ _ : m, Real.exp (-(β * 0)) ≤ _
      simp
    one_le := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨m₁⟩
    vacuum_energy := by
      rintro (e | v) hs
      exacts [H.vacuum_energy e, absurd hs (hLk' v)]
    excited_le := by
      rintro (e | v) hs
      exacts [H.excited_le e, absurd hs (hLk' v)]
    excited_le_one := H.excited_le_one }

/-- The weight of the links with the translations `g`. -/
def _root_.ManyBody.linkTrace (src dst : E → V) (L R : G → Matrix F F ℂ) (u : E → F → ℝ)
    (h : K → Matrix (E → F) (E → F) ℂ) (β : ℝ) [Fintype K] (g : V → G) : ℂ :=
  (piKronecker (fun e ↦ L (g (src e)) * R (g (dst e))) *
    exp (-(β • (diagonal (fun x : E → F ↦ ((∑ e, u e (x e) : ℝ) : ℂ)) + ∑ k, h k)))).trace

omit [Fintype V] [DecidableEq V] [DecidableEq K] [CompactSpace G] [OpensMeasurableSpace G]
  [IsProbabilityMeasure μ] in
theorem continuous_linkTrace [Fintype K] : Continuous (linkTrace src dst L R u h β) := by
  refine Continuous.matrix_trace (Continuous.mul (continuous_matrix fun x y ↦ ?_) continuous_const)
  simp only [piKronecker_apply]
  exact continuous_finsetProd _ fun e _ ↦
    ((H.continuous_left.comp (continuous_apply (src e))).mul
      (H.continuous_right.comp (continuous_apply (dst e)))).matrix_elem (x e) (y e)

omit [DecidableEq K] [IsProbabilityMeasure μ] in
/-- The product of the operators of the vertices in `Q`, for given group elements. -/
theorem noncommProd_chargeFactor (g : V → G) (Q : Finset V)
    (hc : (Q : Set V).Pairwise (Function.onFun Commute fun w ↦
      piKronecker (chargeFactor src dst L R M w univ (g w)))) :
    Q.noncommProd (fun w ↦ piKronecker (chargeFactor src dst L R M w univ (g w))) hc =
      linkMatter (piKronecker fun e ↦ (if src e ∈ Q then L (g (src e)) else 1) *
        (if dst e ∈ Q then R (g (dst e)) else 1))
          (piKronecker fun v ↦ if v ∈ Q then M v (g v) else 1) := by
  induction Q using Finset.induction_on with
  | empty =>
    rw [noncommProd_empty]
    simp only [notMem_empty, ite_false, mul_one]
    rw [piKronecker_one, piKronecker_one, linkMatter_one]
  | insert w Q hw ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hw, ih, piKronecker_chargeFactor, linkMatter_mul,
      piKronecker_mul, piKronecker_mul]
    congr 1
    · refine congrArg _ (funext fun e ↦ ?_)
      have h1 : ∀ (f : G → Matrix F F ℂ) (a : V), (if w = a then f (g w) else 1) *
          (if a ∈ Q then f (g a) else 1) = if a ∈ insert w Q then f (g a) else 1 := fun f a ↦ by
        by_cases ha : w = a
        · subst ha
          rw [ite_eq_left rfl, ite_eq_right hw, ite_eq_left (mem_insert_self _ _), mul_one]
        · rw [ite_eq_right ha, one_mul]
          simp only [mem_insert, Ne.symm ha, false_or]
      have h2 : Commute (if w = dst e then R (g w) else 1)
          (if src e ∈ Q then L (g (src e)) else 1) := by
        split_ifs
        exacts [(H.commute _ _).symm, .one_right _, .one_left _, .one_left _]
      rw [← h1 L, ← h1 R, linkFactor, mul_assoc, mul_assoc, ← mul_assoc _ (ite (src e ∈ Q) _ _),
        h2.eq, mul_assoc]
    · refine congrArg _ (funext fun v ↦ ?_)
      by_cases hv : w = v
      · subst hv
        rw [ite_eq_left rfl, ite_eq_right hw, ite_eq_left (mem_insert_self _ _), mul_one]
      · rw [ite_eq_right hv, one_mul]
        simp only [mem_insert, Ne.symm hv, false_or]

/-- **The traces with the operators of the vertices are integrals.** -/
theorem gaussTrace_eq [Fintype K] (m₁ : m) (B : V → Matrix m m ℂ) :
    (H.isGaussSystem (src := src) (dst := dst) m₁).gaussTrace (linkMatter 1 (piKronecker B)) =
      ∫ g, linkTrace src dst L R u h β g * ∏ v, (M v (g v) * B v).trace
        ∂Measure.pi fun _ : V ↦ μ := by
  classical
  have hG := H.isGaussSystem (src := src) (dst := dst) m₁
  have hc : ∀ g : V → G, ((univ : Finset V) : Set V).Pairwise fun w w' ↦
      Commute (piKronecker (chargeFactor src dst L R M w univ (g w)))
        (piKronecker (chargeFactor src dst L R M w' univ (g w'))) := fun g w _ w' _ hw ↦
    H.commute_factor hw univ (g w) (g w')
  -- the product of the operators of the vertices, for given group elements
  have hprod : ∀ g : V → G, univ.noncommProd
      (fun w ↦ piKronecker (chargeFactor src dst L R M w univ (g w))) (hc g) =
        linkMatter (piKronecker fun e ↦ L (g (src e)) * R (g (dst e)))
          (piKronecker fun v ↦ M v (g v)) := fun g ↦ by
    rw [H.noncommProd_chargeFactor g univ (hc g)]
    simp only [mem_univ, ite_true]
  -- the Gibbs operator
  have hexp : exp (-(β • (siteEnergyMatrix (chargeEnergy (V := V) (m := m) u) univ +
      ∑ k, linkHom (h k)))) = linkMatter
        (exp (-(β • (diagonal (fun x : E → F ↦ ((∑ e, u e (x e) : ℝ) : ℂ)) + ∑ k, h k)))) 1 := by
    rw [← linkHom_apply, linkHom_exp, map_neg, ← Complex.coe_smul β, ← Complex.coe_smul β, map_smul,
      map_add, map_sum]
    congr 5
    ext x y
    rw [siteEnergyMatrix, linkHom_apply, linkMatter_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [diagonal_apply_eq, diagonal_apply_eq, Matrix.one_apply_eq, mul_one, Fintype.sum_sum_type]
      have h1 : ∑ v : V, chargeEnergy (E := E) (m := m) u (.inr v) (x (.inr v)) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ rfl
      rw [h1, add_zero]
      rfl
    · rw [diagonal_apply_ne _ hxy]
      by_cases h1 : linkState x = linkState y
      · rw [Matrix.one_apply_ne fun h2 ↦ hxy (state_ext h1 h2), mul_zero]
      · rw [diagonal_apply_ne _ h1, zero_mul]
  set X := exp (-(β • (diagonal (fun x : E → F ↦ ((∑ e, u e (x e) : ℝ) : ℂ)) + ∑ k, h k))) with hX
  set φ : Matrix (∀ s, ChargeSite E V F m s) (∀ s, ChargeSite E V F m s) ℂ →ₗ[ℂ] ℂ :=
    Matrix.traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ
      (linkMatter X 1 * linkMatter 1 (piKronecker B)) with hφ
  have key := integral_apply_noncommProd (μ := fun _ : V ↦ μ) φ
    (f := fun w g ↦ piKronecker (chargeFactor src dst L R M w univ g))
    (fun w ↦ H.integrable w univ) hc fun w _ w' _ hw ↦
      commute_integral_matrix (H.integrable w univ) (H.integrable w' univ)
        (H.commute_factor hw univ)
  rw [IsGaussSystem.gaussTrace, hexp]
  refine key.symm.trans (integral_congr_ae (.of_forall fun g ↦ ?_))
  beta_reduce
  rw [hprod, hφ]
  change (linkMatter _ _ * (linkMatter X 1 * linkMatter 1 (piKronecker B))).trace = _
  rw [linkMatter_mul, linkMatter_mul, trace_linkMatter, mul_one, one_mul, piKronecker_mul,
    trace_piKronecker]
  rfl

omit H in
/-- An operator of the matter, as a product over all sites. -/
theorem linkMatter_one_eq (B : V → Matrix m m ℂ) :
    linkMatter (E := E) (F := F) 1 (piKronecker B) = piKronecker (matterFactor B) := by
  rw [piKronecker_chargeSite]
  exact congrArg₂ _ (piKronecker_one (ι := fun _ : E ↦ F)).symm rfl

omit H in
theorem linkMatter_update_mem (x : V) (B : Matrix m m ℂ) :
    linkMatter (E := E) (F := F) 1 (piKronecker (Function.update 1 x B)) ∈
      supportedOperators (ChargeSite E V F m) {.inr x} := by
  rw [linkMatter_one_eq]
  refine piKronecker_mem_supportedOperators ?_
  rintro (e | v) hs
  · rfl
  · exact Function.update_of_ne (fun h ↦ hs (by rw [h]; exact mem_singleton_self _)) _ _

omit H in
theorem norm_linkMatter_update_le (x : V) {B : Matrix m m ℂ} (hB : ‖B‖ ≤ 1) :
    ‖linkMatter (E := E) (F := F) 1 (piKronecker (Function.update 1 x B))‖ ≤ 1 := by
  rw [linkMatter_one_eq]
  refine norm_piKronecker_le_one ?_
  rintro (e | v)
  · exact (IsStarProjection.one (Matrix F F ℂ)).norm_le
  · change ‖Function.update (1 : V → Matrix m m ℂ) x B v‖ ≤ 1
    by_cases hv : v = x
    · rw [hv, Function.update_self]
      exact hB
    · rw [Function.update_of_ne hv]
      exact (IsStarProjection.one _).norm_le

/-- **Decay of the traces with two charges.** Let the terms act on at most four links, with norms at
most `J`, let at most `n₁` of them and at most `n₂` links meet a vertex, and let
`e^{β J} - 1` and `ε` be small. Then, for matrices `B₀`, `B₁` of the matter at `x` and `y`, the
integrals `I(B) = ∫ Z(g) Π_v tr (M_v(g_v) B_v) dg` satisfy

`|I(B₀, B₁) I(1) - I(B₀) I(B₁)| ≤ C e^{-ℓ} |I(1)|²`,

where `ℓ` is a distance of `x` and `y` and `C` depends on the number of states of the matter only.
-/ theorem norm_covariance_le [Fintype K] [Nonempty m] {J : ℝ} {n₁ n₂ : ℕ}
    (hT : ∀ k, #(T k) ≤ 4) (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖h k‖ ≤ J)
    (hn₁ : ∀ w, #{k | w ∈ (T k).biUnion fun e ↦ {src e, dst e}} ≤ n₁)
    (hn₂ : ∀ w, #{e | src e = w ∨ dst e = w} ≤ n₂) (hε : 0 ≤ ε)
    (h₁ : n₁ * ((Real.exp (β * J) - 1) * (2 ^ 4 * ((Fintype.card m : ℝ) ^ 8 * Real.exp 32))) ≤
      1 / 64)
    (h₂ : (n₂ + 1) * (ε * ((Fintype.card m : ℝ) ^ 2 * Real.exp 8)) ≤ 1 / 64)
    {x y : V} (hxy : x ≠ y) {B₀ B₁ : Matrix m m ℂ} (hB₀ : ‖B₀‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) {d : V → ℕ}
    {ℓ : ℕ} (hd : ∀ e, d (src e) ≤ d (dst e) + 1 ∧ d (dst e) ≤ d (src e) + 1)
    (hdT : ∀ k, IsGapless d ((T k).biUnion fun e ↦ {src e, dst e})) (hdy : d y = 0)
    (hdx : ℓ ≤ d x) :
    let I : (V → Matrix m m ℂ) → ℂ := fun B ↦ ∫ g, linkTrace src dst L R u h β g *
      ∏ v, (M v (g v) * B v).trace ∂Measure.pi fun _ : V ↦ μ
    I 1 ≠ 0 ∧ ‖I (Function.update (Function.update 1 x B₀) y B₁) * I 1 -
      I (Function.update 1 x B₀) * I (Function.update 1 y B₁)‖ ≤
        covarianceConst (Fintype.card m) 1 1 1 1 * Real.exp (-ℓ) * ‖I 1‖ ^ 2 := by
  intro I
  obtain ⟨m₁⟩ := ‹Nonempty m›
  have hG := H.isGaussSystem (src := src) (dst := dst) m₁
  have hI : ∀ B, hG.gaussTrace (linkMatter 1 (piKronecker B)) = I B := H.gaussTrace_eq m₁
  set A : Fin 2 → Matrix (∀ s, ChargeSite E V F m s) (∀ s, ChargeSite E V F m s) ℂ :=
    ![linkMatter 1 (piKronecker (Function.update 1 x B₀)),
      linkMatter 1 (piKronecker (Function.update 1 y B₁))] with hA
  set r : Fin 2 → Finset (E ⊕ V) := ![{.inr x}, {.inr y}] with hr
  have hAm : ∀ i, A i ∈ (matrixNet (ChargeSite E V F m)).region (r i) := fun i ↦ by
    fin_cases i
    exacts [linkMatter_update_mem x B₀, linkMatter_update_mem y B₁]
  have hA1 : ∀ i, ‖A i‖ ≤ 1 := fun i ↦ by
    fin_cases i
    exacts [norm_linkMatter_update_le x hB₀, norm_linkMatter_update_le y hB₁]
  have hends : ∀ S : Finset E, (S.map (Function.Embedding.inl (β := V))).biUnion
      (chargeEnds src dst) = S.biUnion fun e ↦ {src e, dst e} := fun S ↦ by
    ext v
    simp [chargeEnds]
  have hends' : ∀ v : V, ({(.inr v : E ⊕ V)} : Finset (E ⊕ V)).biUnion (chargeEnds src dst) = {v} :=
    fun v ↦ singleton_biUnion
  have hcard : ∀ k, #((T k).biUnion fun e ↦ ({src e, dst e} : Finset V)) ≤ 8 := fun k ↦
    (card_biUnion_le_card_mul _ _ 2 fun e _ ↦ card_le_two).trans (by have := hT k; omega)
  have hm : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos_iff.2 ⟨m₁⟩
  have hβ := H.beta_nonneg
  have key := hG.norm_covariance_le (A := A) (R := r) hAm (by simp [hr, hxy])
    (fun i ↦ by fin_cases i <;> exact singleton_nonempty _) hε (fun w ↦ ?_) (fun w ↦ ?_) (d := d)
    (ℓ := ℓ) ?_ ?_ ?_
  · have h3 : A 0 * A 1 = linkMatter 1 (piKronecker
        (Function.update (Function.update 1 x B₀) y B₁)) := by
      change linkMatter 1 _ * linkMatter 1 _ = _
      rw [linkMatter_mul, piKronecker_mul, one_mul]
      refine congrArg _ (congrArg _ (funext fun v ↦ ?_))
      by_cases hv : v = y
      · subst hv
        rw [Function.update_self, Function.update_self, Function.update_of_ne hxy.symm,
          Pi.one_apply, one_mul]
      · rw [Function.update_of_ne hv, Function.update_of_ne hv, Pi.one_apply, mul_one]
    have h4 : (1 : Matrix (∀ s, ChargeSite E V F m s) (∀ s, ChargeSite E V F m s) ℂ) =
        linkMatter 1 (piKronecker 1) := by
      rw [← linkMatter_one]
      exact congrArg _ (piKronecker_one (ι := fun _ : V ↦ m)).symm
    rw [h3, h4, hI, hI] at key
    have h5 : hG.gaussTrace (A 0) = I (Function.update 1 x B₀) := hI _
    have h6 : hG.gaussTrace (A 1) = I (Function.update 1 y B₁) := hI _
    rw [h5, h6] at key
    refine ⟨key.1, key.2.trans ?_⟩
    have h7 : (r 0).biUnion (chargeEnds src dst) = {x} := hends' x
    have h8 : (r 1).biUnion (chargeEnds src dst) = {y} := hends' y
    have h9 : #(r 0) = 1 := card_singleton _
    have h10 : #(r 1) = 1 := card_singleton _
    rw [h7, h8, h9, h10, card_singleton, card_singleton]
    have h11 : 0 ≤ covarianceConst (Fintype.card m) 1 1 1 1 := by
      rw [covarianceConst, sourceCost]
      positivity
    have h12 : ‖A 0‖ * ‖A 1‖ ≤ 1 := by
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (hA1 0) (hA1 1) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc _ = covarianceConst (Fintype.card m) 1 1 1 1 * (‖A 0‖ * ‖A 1‖) * Real.exp (-ℓ) *
          ‖I 1‖ ^ 2 := by ring
      _ ≤ covarianceConst (Fintype.card m) 1 1 1 1 * 1 * Real.exp (-ℓ) * ‖I 1‖ ^ 2 := by gcongr
      _ = _ := by ring
  · -- the terms
    have hJk : ∀ k, (Real.exp (β * ‖linkHom (V := V) (m := m) (h k)‖) - 1) *
        2 ^ #((T k).map (Function.Embedding.inl (β := V))) * (Fintype.card m : ℝ) ^
          #(((T k).map Function.Embedding.inl).biUnion (chargeEnds src dst)) *
            Real.exp (4 * #(((T k).map Function.Embedding.inl).biUnion (chargeEnds src dst))) ≤
        (Real.exp (β * J) - 1) * (2 ^ 4 * ((Fintype.card m : ℝ) ^ 8 * Real.exp 32)) := fun k ↦ by
      rw [hends, card_map, mul_assoc, mul_assoc]
      have h3 : 0 ≤ Real.exp (β * ‖linkHom (V := V) (m := m) (h k)‖) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (by positivity))
      have h4 : (#((T k).biUnion fun e ↦ ({src e, dst e} : Finset V)) : ℝ) ≤ 8 := by
        exact_mod_cast hcard k
      gcongr
      · exact h3.trans (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          ((norm_linkHom_le _).trans (hJ k)) hβ)) 1)
      · exact (norm_linkHom_le _).trans (hJ k)
      · norm_num
      · exact hT k
      · exact hcard k
      · linarith
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ ↦ hJk k).trans ?_
    rw [nsmul_eq_mul]
    refine le_trans ?_ h₁
    simp only [hends]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hn₁ w)) (mul_nonneg (sub_nonneg.2
      (Real.one_le_exp (mul_nonneg hβ hJ0))) (by positivity))
  · -- the links
    have h3 : (univ.filter fun s : E ⊕ V ↦ w ∈ chargeEnds src dst s) ⊆
        insert (.inr w) ((univ.filter fun e ↦ src e = w ∨ dst e = w).map Function.Embedding.inl) :=
      fun s hs ↦ by
        rcases s with e | v
        · refine mem_insert_of_mem (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩))
          have := (mem_filter.1 hs).2
          simpa [chargeEnds, eq_comm] using this
        · rw [mem_singleton.1 (mem_filter.1 hs).2]
          exact mem_insert_self _ _
    have h4 : #(univ.filter fun s : E ⊕ V ↦ w ∈ chargeEnds src dst s) ≤ n₂ + 1 := by
      refine (card_le_card h3).trans ((card_insert_le _ _).trans ?_)
      rw [card_map]
      exact Nat.add_le_add_right (hn₂ w) 1
    refine (Finset.sum_le_card_nsmul _ _ (ε * ((Fintype.card m : ℝ) ^ 2 * Real.exp 8))
      fun s _ ↦ ?_).trans ?_
    · have h5 : #(chargeEnds src dst s) ≤ 2 := by
        rcases s with e | v
        exacts [card_le_two, (card_singleton v).trans_le one_le_two]
      have h6 : (#(chargeEnds src dst s) : ℝ) ≤ 2 := by exact_mod_cast h5
      rw [mul_assoc]
      gcongr
      · linarith
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h4) (by positivity)).trans ?_
      push_cast
      exact h₂
  · -- the polymers have no gaps
    rintro (k | s | i)
    · change IsGapless d (((T k).map Function.Embedding.inl).biUnion (chargeEnds src dst))
      rw [hends]
      exact hdT k
    · rcases s with e | v
      · intro a ha b hb n h3 h4
        have h5 := hd e
        simp only [polymerCells, Sum.elim_inr, Sum.elim_inl, chargeEnds, mem_insert,
          mem_singleton] at ha hb ⊢
        have h6 : n = d a ∨ n = d b := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
        rcases h6 with rfl | rfl
        exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]
      · intro a ha b hb n h3 h4
        rw [show a = v from mem_singleton.1 ha] at h3
        rw [show b = v from mem_singleton.1 hb] at h4
        exact ⟨v, mem_singleton_self v, by omega⟩
    · have h7 : ∀ v : V, IsGapless d {v} := fun v a ha b hb n h3 h4 ↦ by
        rw [mem_singleton.1 ha] at h3
        rw [mem_singleton.1 hb] at h4
        exact ⟨v, mem_singleton_self v, by omega⟩
      fin_cases i
      · have h8 := h7 x
        rw [← hends' x] at h8
        exact h8
      · have h8 := h7 y
        rw [← hends' y] at h8
        exact h8
  · intro w hw
    have h7 : w ∈ ({(.inr y : E ⊕ V)} : Finset (E ⊕ V)).biUnion (chargeEnds src dst) := hw
    rw [hends', mem_singleton] at h7
    rw [h7, hdy]
  · intro w hw
    have h7 : w ∈ ({(.inr x : E ⊕ V)} : Finset (E ⊕ V)).biUnion (chargeEnds src dst) := hw
    rw [hends', mem_singleton] at h7
    rwa [h7]

end IsChargedLinks

end Charges

end ManyBody

end
