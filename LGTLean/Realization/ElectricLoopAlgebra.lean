/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ElectricFieldAlgebra

/-!
# Wilson loops with electric fields generate the gauge-invariant operators
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

open LinkFunction GroupElement

/-! ### Averages tested on linear functionals -/

section Average

variable {K : Type*} [MeasurableSpace K] (μ : Measure K) {𝓐 : Type*} [AddCommGroup 𝓐] [Module ℂ 𝓐]

/-- `Y` is the average of `φ`, tested on linear functionals. -/
def IsAverage (φ : K → 𝓐) (Y : 𝓐) : Prop :=
  ∀ ℓ : 𝓐 →ₗ[ℂ] ℂ, Integrable (fun k ↦ ℓ (φ k)) μ ∧ ∫ k, ℓ (φ k) ∂μ = ℓ Y

variable {μ}

theorem IsAverage.unique {φ : K → 𝓐} {Y Y' : 𝓐} (h : IsAverage μ φ Y) (h' : IsAverage μ φ Y') :
    Y = Y' := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, ← (h ℓ).2, ← (h' ℓ).2, sub_self]

theorem isAverage_const [IsProbabilityMeasure μ] (Y : 𝓐) : IsAverage μ (fun _ ↦ Y) Y :=
  fun ℓ ↦ ⟨integrable_const _, by simp⟩

theorem IsAverage.zero : IsAverage μ (fun _ : K ↦ (0 : 𝓐)) 0 := fun ℓ ↦ by simp

theorem IsAverage.add {φ φ' : K → 𝓐} {Y Y' : 𝓐} (h : IsAverage μ φ Y) (h' : IsAverage μ φ' Y') :
    IsAverage μ (fun k ↦ φ k + φ' k) (Y + Y') := fun ℓ ↦ by
  simp only [map_add]
  exact ⟨(h ℓ).1.add (h' ℓ).1, by rw [integral_add (h ℓ).1 (h' ℓ).1, (h ℓ).2, (h' ℓ).2]⟩

theorem IsAverage.sum {ι : Type*} (s : Finset ι) {φ : ι → K → 𝓐} {Y : ι → 𝓐}
    (h : ∀ i, IsAverage μ (φ i) (Y i)) : IsAverage μ (fun k ↦ ∑ i ∈ s, φ i k) (∑ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsAverage.zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem IsAverage.map {𝓑 : Type*} [AddCommGroup 𝓑] [Module ℂ 𝓑] {φ : K → 𝓐} {Y : 𝓐}
    (h : IsAverage μ φ Y) (f : 𝓐 →ₗ[ℂ] 𝓑) : IsAverage μ (fun k ↦ f (φ k)) (f Y) :=
  fun ℓ ↦ h (ℓ ∘ₗ f)

theorem IsAverage.smul {φ : K → 𝓐} {Y : 𝓐} (h : IsAverage μ φ Y) (c : ℂ) :
    IsAverage μ (fun k ↦ c • φ k) (c • Y) :=
  h.map (LinearMap.lsmul ℂ 𝓐 c)

theorem IsAverage.mul_left [Group K] [MeasurableMul K] [μ.IsMulLeftInvariant] {φ : K → 𝓐}
    {Y : 𝓐} (h : IsAverage μ φ Y) (a : K) : IsAverage μ (fun k ↦ φ (a * k)) Y := fun ℓ ↦
  ⟨(h ℓ).1.comp_mul_left a, by rw [integral_mul_left_eq_self fun k ↦ ℓ (φ k), (h ℓ).2]⟩

/-! ### Finite expansions with continuous coefficients -/

variable [TopologicalSpace K]

variable (K) in
/-- The functions on `K` that are finite combinations of elements of `W` with continuous
coefficients. -/
def expansions (W : Submodule ℂ 𝓐) : Submodule ℂ (K → 𝓐) :=
  Submodule.span ℂ {φ | ∃ (c : C(K, ℂ)) (w : 𝓐), w ∈ W ∧ φ = fun k ↦ c k • w}

omit [MeasurableSpace K] in
theorem const_mem_expansions {W : Submodule ℂ 𝓐} {w : 𝓐} (hw : w ∈ W) :
    (fun _ ↦ w) ∈ expansions K W :=
  Submodule.subset_span ⟨1, w, hw, by simp⟩

omit [MeasurableSpace K] in
theorem smul_mem_expansions {W : Submodule ℂ 𝓐} {w : 𝓐} (hw : w ∈ W) {c : K → ℂ}
    (hc : Continuous c) : (fun k ↦ c k • w) ∈ expansions K W :=
  Submodule.subset_span ⟨⟨c, hc⟩, w, hw, rfl⟩

omit [MeasurableSpace K] in
theorem expansions_comp {K' : Type*} [TopologicalSpace K'] {W : Submodule ℂ 𝓐} {φ : K → 𝓐}
    (hφ : φ ∈ expansions K W) {κ : K' → K} (hκ : Continuous κ) : φ ∘ κ ∈ expansions K' W := by
  induction hφ using Submodule.span_induction with
  | zero => exact zero_mem _
  | add φ φ' _ _ h h' => exact add_mem h h'
  | smul a φ _ h => exact Submodule.smul_mem _ a h
  | mem φ h =>
    obtain ⟨c, w, hw, rfl⟩ := h
    exact smul_mem_expansions hw (c.continuous.comp hκ)

omit [MeasurableSpace K] in
theorem map_mem_expansions {𝓑 : Type*} [AddCommGroup 𝓑] [Module ℂ 𝓑] {W : Submodule ℂ 𝓐}
    {W' : Submodule ℂ 𝓑} (f : 𝓐 →ₗ[ℂ] 𝓑) (hf : ∀ w ∈ W, f w ∈ W') {φ : K → 𝓐}
    (hφ : φ ∈ expansions K W) : (fun k ↦ f (φ k)) ∈ expansions K W' := by
  induction hφ using Submodule.span_induction with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact zero_mem _
  | add φ φ' _ _ h h' =>
    simp only [Pi.add_apply, map_add]
    exact add_mem h h'
  | smul a φ _ h =>
    simp only [Pi.smul_apply, map_smul]
    exact Submodule.smul_mem _ a h
  | mem φ h =>
    obtain ⟨c, w, hw, rfl⟩ := h
    simp only [map_smul]
    exact smul_mem_expansions (hf w hw) c.continuous

omit [MeasurableSpace K] in
theorem mul_mem_expansions {𝓑 : Type*} [Ring 𝓑] [Algebra ℂ 𝓑] {W W' W'' : Submodule ℂ 𝓑}
    (hW : ∀ w ∈ W, ∀ w' ∈ W', w * w' ∈ W'') {φ φ' : K → 𝓑} (hφ : φ ∈ expansions K W)
    (hφ' : φ' ∈ expansions K W') : φ * φ' ∈ expansions K W'' := by
  induction hφ, hφ' using Submodule.span_induction₂ with
  | mem_mem φ φ' h h' =>
    obtain ⟨c, w, hw, rfl⟩ := h
    obtain ⟨c', w', hw', rfl⟩ := h'
    convert smul_mem_expansions (hW w hw w' hw') (c.continuous.mul c'.continuous) using 1
    funext k
    simp only [Pi.mul_apply, smul_mul_smul_comm]
  | zero_left φ _ => rw [zero_mul]; exact zero_mem _
  | zero_right φ _ => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

theorem isAverage_smul [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] {c : K → ℂ}
    (hc : Continuous c) (w : 𝓐) : IsAverage μ (fun k ↦ c k • w) ((∫ k, c k ∂μ) • w) := fun ℓ ↦ by
  simp only [map_smul, smul_eq_mul]
  exact ⟨(hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _,
    integral_mul_const _ _⟩

/-- A finite expansion has an average, in the same space. -/
theorem exists_isAverage [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] {W : Submodule ℂ 𝓐}
    {φ : K → 𝓐} (hφ : φ ∈ expansions K W) : ∃ Y ∈ W, IsAverage μ φ Y := by
  induction hφ using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, .zero⟩
  | add φ φ' _ _ h h' =>
    obtain ⟨Y, hY, h⟩ := h
    obtain ⟨Y', hY', h'⟩ := h'
    exact ⟨_, add_mem hY hY', h.add h'⟩
  | smul a φ _ h =>
    obtain ⟨Y, hY, h⟩ := h
    exact ⟨_, W.smul_mem a hY, h.smul a⟩
  | mem φ h =>
    obtain ⟨c, w, hw, rfl⟩ := h
    exact ⟨_, W.smul_mem _ hw, isAverage_smul c.continuous w⟩

/-- **The averaged product of the matrix elements of two representations is an intertwiner.** -/
theorem average_intertwines [Group K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {I J : Type*} [Fintype I] [Fintype J]
    {Q : K → Matrix I I ℂ} {R : K → Matrix J J ℂ} (hQ : Continuous Q) (hR : Continuous R)
    (hQm : ∀ h k, Q (h * k) = Q h * Q k) (hRm : ∀ h k, R (h * k) = R h * R k) (b : I) (a : J)
    (h : K) :
    Q h * (Matrix.of fun y x ↦ ∫ k, Q k y b * R k⁻¹ a x ∂μ) =
      (Matrix.of fun y x ↦ ∫ k, Q k y b * R k⁻¹ a x ∂μ) * R h := by
  have hint : ∀ y x, Integrable (fun k ↦ Q k y b * R k⁻¹ a x) μ := fun y x ↦
    ((hQ.matrix_elem y b).mul ((hR.matrix_elem a x).comp continuous_inv)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext y x
  have h1 : (Q h * Matrix.of fun y x ↦ ∫ k, Q k y b * R k⁻¹ a x ∂μ) y x =
      ∫ k, Q (h * k) y b * R k⁻¹ a x ∂μ := by
    simp only [Matrix.mul_apply, Matrix.of_apply, ← integral_const_mul]
    rw [← integral_finsetSum _ fun y' _ ↦ (hint y' x).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [hQm, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  have h2 : ((Matrix.of fun y x ↦ ∫ k, Q k y b * R k⁻¹ a x ∂μ) * R h) y x =
      ∫ k, Q k y b * R (k⁻¹ * h) a x ∂μ := by
    simp only [Matrix.mul_apply, Matrix.of_apply, ← integral_mul_const]
    rw [← integral_finsetSum _ fun x' _ ↦ (hint y x').mul_const _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [hRm, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  rw [h1, h2, ← integral_mul_left_eq_self (fun k ↦ Q k y b * R (k⁻¹ * h) a x) h]
  simp [_root_.mul_inv_rev]

end Average

namespace LinkFunction

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} {Λ : Lattice V E}

theorem matching_apply_eq {I J : Type*} [Fintype I] (σ : I ≃ J) (y : I → n) (x : J → n) :
    matching n σ y x = if y = x ∘ σ then 1 else 0 := by
  simp [matching, funext_iff]

/-- **An intertwiner of the gauge group on strands is a combination of permutations of the strands
at each vertex.** The strand `i` ends at the vertex `s i`. -/
theorem mem_span_matching_of_commute (hSU : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U)
    {I W : Type*} [Fintype I] [DecidableEq I] {s : I → W} {T : Matrix (I → n) (I → n) ℂ}
    (hT : ∀ h : W → G, (piKronecker fun i ↦ D (h (s i))) * T =
      T * piKronecker fun i ↦ D (h (s i))) :
    T ∈ Submodule.span ℂ {A | ∃ σ : Equiv.Perm I, (∀ i, s (σ i) = s i) ∧ A = matching n σ} := by
  classical
  -- only the finitely many vertices of the strands matter
  wlog hW : Finite W generalizing W
  · have h := this (W := Set.range s) (s := Set.rangeFactorization s) (fun h ↦ by
      have h' := hT (Function.extend Subtype.val h 1)
      have hi : ∀ i, Function.extend Subtype.val h 1 (s i) = h (Set.rangeFactorization s i) :=
        fun i ↦ Subtype.val_injective.extend_apply h 1 (Set.rangeFactorization s i)
      simpa only [hi] using h') inferInstance
    refine Submodule.span_mono ?_ h
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ, fun i ↦ congrArg Subtype.val (hσ i), rfl⟩
  have := Fintype.ofFinite W
  have hT' : T.submatrix (fiberEquiv n s).symm (fiberEquiv n s).symm ∈
      intertwiningMatrices (piKroneckerHom (strandRep D s)) (piKroneckerHom (strandRep D s)) := by
    intro h
    have h' := congrArg
      (fun A ↦ A.submatrix (fiberEquiv n s).symm (fiberEquiv n s).symm) (hT h)
    simp only [piKronecker_strand] at h'
    rw [← submatrix_mul_equiv _ _ _ (fiberEquiv n s).symm,
      ← submatrix_mul_equiv _ _ _ (fiberEquiv n s).symm] at h'
    simpa using h'
  let L : Matrix (∀ w, {i // s i = w} → n) (∀ w, {i // s i = w} → n) ℂ →ₗ[ℂ]
      Matrix (I → n) (I → n) ℂ :=
    (reindexLinearEquiv ℂ ℂ (fiberEquiv n s).symm (fiberEquiv n s).symm).toLinearMap
  have hL : L (T.submatrix (fiberEquiv n s).symm (fiberEquiv n s).symm) = T := by
    ext
    simp [L]
  rw [← hL]
  rw [intertwiningMatrices_piKroneckerHom_eq_span] at hT'
  change _ ∈ (Submodule.span ℂ _).comap L
  refine Submodule.span_le.mpr ?_ hT'
  rintro _ ⟨Tw, hTw, rfl⟩
  have hmatch : ∀ w, Tw w ∈ Submodule.span ℂ (Set.range (matching n)) := fun w ↦
    mem_span_matching rfl fun U hU ↦ by
      obtain ⟨g, rfl⟩ := hSU U hU
      exact hTw w g
  choose c hc using fun w ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmatch w)
  have hexp : (Matrix.of fun (y : ∀ w, {i // s i = w} → n) (x : ∀ w, {i // s i = w} → n) ↦
      ∏ w, Tw w (y w) (x w)) = ∑ τ : ∀ w, {i // s i = w} ≃ {i // s i = w},
        (∏ w, c w (τ w)) • Matrix.of fun y x ↦ ∏ w, matching n (τ w) (y w) (x w) := by
    ext y x
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.prod_mul_distrib]
    refine Eq.trans ?_ (Fintype.prod_sum fun w σ ↦ c w σ * matching n σ (y w) (x w))
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← hc w]
    simp [Matrix.sum_apply]
  rw [hexp]
  refine Submodule.sum_mem _ fun τ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨(Equiv.sigmaFiberEquiv s).symm.trans
    ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv s)),
    fun i ↦ (τ (s i) ⟨i, rfl⟩).2, ?_⟩
  ext y x
  simp only [L, LinearEquiv.coe_coe, coe_reindexLinearEquiv, reindex_apply, Equiv.symm_symm,
    submatrix_apply, matching, Matrix.of_apply, Finset.prod_ite_zero, Finset.prod_const_one]
  congr 1
  rw [eq_iff_iff]
  constructor
  · exact fun h i ↦ h (s i) (Finset.mem_univ _) ⟨i, rfl⟩
  · rintro h w - ⟨i, rfl⟩
    exact h i

theorem polynomialAlgebra_gaugeAct (k : V → G) {f : (E → G) → ℂ} (hf : f ∈ polynomialAlgebra D E) :
    (fun g ↦ f (gaugeAct (Λ := Λ) k g)) ∈ polynomialAlgebra D E := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨e, a, b, hf⟩ := hf
    have h : ∀ (x y : G) (φ : (E → G) → G), (∀ a b, (fun g ↦ D (φ g) a b) ∈ polynomialAlgebra D E) →
        (fun g ↦ D (x * φ g * y) a b) ∈ polynomialAlgebra D E := fun x y φ hφ ↦ by
      have : (fun g ↦ D (x * φ g * y) a b) =
          ∑ c, ∑ d, (D x a d * D y c b) • fun g ↦ D (φ g) d c := by
        funext g
        simp only [map_mul, Matrix.mul_apply, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this]
      exact sum_mem fun c _ ↦ sum_mem fun d _ ↦ Subalgebra.smul_mem _ (hφ d c) _
    rcases hf with rfl | rfl
    · exact h _ _ (fun g ↦ g e) fun a b ↦ Algebra.subset_adjoin ⟨e, a, b, .inl rfl⟩
    · simp only [gaugeAct, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
      exact h _ _ (fun g ↦ (g e)⁻¹) fun a b ↦ Algebra.subset_adjoin ⟨e, a, b, .inr rfl⟩
  | algebraMap c => exact algebraMap_mem _ c
  | add f f' _ _ h h' => exact add_mem h h'
  | mul f f' _ _ h h' => exact mul_mem h h'

variable (D Λ) in
/-- The gauge transformation of the polynomial functions of the links. -/
def translate (k : V → G) : polynomialAlgebra D E →ₐ[ℂ] polynomialAlgebra D E where
  toFun p := ⟨fun g ↦ p.1 (gaugeAct (Λ := Λ) k⁻¹ g), polynomialAlgebra_gaugeAct _ p.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem translate_mul (h k : V → G) (p : polynomialAlgebra D E) :
    translate D Λ (h * k) p = translate D Λ h (translate D Λ k p) := by
  refine Subtype.ext (funext fun g ↦ ?_)
  exact congrArg p.1 (funext fun e ↦ by simp [gaugeAct, mul_assoc])

/-- The gauge transformations of a polynomial are a finite combination with continuous
coefficients. -/
theorem translate_mem_expansions [TopologicalSpace G] [IsTopologicalGroup G] (hD : Continuous D)
    (p : polynomialAlgebra D E) :
    (fun k ↦ translate D Λ k p) ∈ expansions (V → G) (⊤ : Submodule ℂ (polynomialAlgebra D E)) := by
  obtain ⟨f, hf⟩ := p
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    have h : ∀ (φ : (E → G) → G) (x y : V) (a b : n) (hf : _)
        (hφ : ∀ a b, (fun g ↦ D (φ g) a b) ∈ polynomialAlgebra D E),
        (∀ k g, φ (gaugeAct (Λ := Λ) k⁻¹ g) = (k x)⁻¹ * φ g * k y) →
        (fun k ↦ translate D Λ k ⟨fun g ↦ D (φ g) a b, hf⟩) ∈
          expansions (V → G) (⊤ : Submodule ℂ (polynomialAlgebra D E)) := by
      intro φ x y a b hf hφ hk
      have : (fun k ↦ translate D Λ k ⟨fun g ↦ D (φ g) a b, hf⟩) =
          ∑ c, ∑ d, fun k : V → G ↦ (D (k x)⁻¹ a d * D (k y) c b) •
            (⟨fun g ↦ D (φ g) d c, hφ d c⟩ : polynomialAlgebra D E) := by
        funext k
        refine Subtype.ext (funext fun g ↦ ?_)
        change D (φ _) a b = _
        simp only [hk, map_mul, Matrix.mul_apply, Finset.sum_mul, Finset.sum_apply,
          AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this]
      exact sum_mem fun c _ ↦ sum_mem fun d _ ↦ smul_mem_expansions Submodule.mem_top
        (((hD.comp (continuous_apply x).inv).matrix_elem _ _).mul
          ((hD.comp (continuous_apply y)).matrix_elem _ _))
    obtain ⟨e, a, b, hf⟩ := hf
    rcases hf with rfl | rfl
    · exact h (fun g ↦ g e) (Λ.src e) (Λ.dst e) a b _
        (fun a b ↦ Algebra.subset_adjoin ⟨e, a, b, .inl rfl⟩) fun k g ↦ by simp [gaugeAct]
    · exact h (fun g ↦ (g e)⁻¹) (Λ.dst e) (Λ.src e) a b _
        (fun a b ↦ Algebra.subset_adjoin ⟨e, a, b, .inr rfl⟩) fun k g ↦ by
          simp [gaugeAct, mul_assoc]
  | algebraMap c => exact const_mem_expansions (w := algebraMap ℂ (polynomialAlgebra D E) c) Submodule.mem_top
  | add f f' _ _ h h' => exact add_mem h h'
  | mul f f' _ _ h h' => exact mul_mem_expansions (fun _ _ _ _ ↦ Submodule.mem_top) h h'

/-! ### Paths from the roots -/

variable (Λ) in
theorem root_root (x : V) : root Λ (root Λ x) = root Λ x :=
  congrArg Quotient.out (Quotient.out_eq (Quotient.mk (pathSetoid Λ) x))

variable (Λ) in
/-- Paths from the roots of the components, trivial at the roots. -/
theorem exists_rootPath (G : Type*) [Group G] : ∃ q : ∀ x, Λ.Path (root Λ x) x,
    ∀ (x : V) (g : E → G), root Λ x = x → (q x).holonomy g = 1 := by
  refine ⟨fun x ↦ ((rootPath Λ (root Λ x)).cast (root_root Λ x) rfl).reverse.append
    (rootPath Λ x), fun x g hx ↦ ?_⟩
  have h : ∀ y (_ : y = x) (hy : root Λ y = root Λ x),
      ((rootPath Λ y).cast hy rfl).holonomy g = (rootPath Λ x).holonomy g := by
    rintro y rfl hy
    rw [Lattice.Path.holonomy_cast]
  rw [Lattice.Path.holonomy_append, Lattice.Path.holonomy_reverse, h _ hx, inv_mul_cancel]

/-- A polynomial function of the links transformed by the holonomies from the roots is a polynomial
in the entries of the transporters along closed paths at the roots. -/
theorem comp_rootGauge_mem (q : ∀ x, Λ.Path (root Λ x) x) {f : (E → G) → ℂ}
    (hf : f ∈ polynomialAlgebra D E) :
    (fun g ↦ f (gaugeAct (Λ := Λ) (fun x ↦ (q x).holonomy g) g)) ∈ Algebra.adjoin ℂ
      {f | ∃ (x : V) (p : Λ.Path (root Λ x) (root Λ x)) (a b : n),
        f = fun g ↦ D (p.holonomy g) a b} := by
  have hp : ∀ e : E, ∃ p : Λ.Path (root Λ (Λ.src e)) (root Λ (Λ.src e)),
      ∀ g : E → G, gaugeAct (Λ := Λ) (fun x ↦ (q x).holonomy g) g e = p.holonomy g := fun e ↦
    ⟨((q (Λ.src e)).append (.forward e (.nil _))).append
      ((q (Λ.dst e)).cast (root_dst Λ e) rfl).reverse,
      fun g ↦ by simp [gaugeAct, Lattice.Path.holonomy_append,
        Lattice.Path.holonomy_reverse, Lattice.Path.holonomy, Lattice.Path.holonomy_cast]⟩
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨e, a, b, hf⟩ := hf
    obtain ⟨p, hp⟩ := hp e
    refine Algebra.subset_adjoin ?_
    rcases hf with rfl | rfl
    · exact ⟨_, p, a, b, funext fun g ↦ congrArg (fun h ↦ D h a b) (hp g)⟩
    · exact ⟨_, p.reverse, a, b, funext fun g ↦
        congrArg (fun h ↦ D h a b) (by rw [hp, Lattice.Path.holonomy_reverse])⟩
  | algebraMap c => exact algebraMap_mem _ c
  | add f f' _ _ h h' => exact add_mem h h'
  | mul f f' _ _ h h' => exact mul_mem h h'

end LinkFunction

namespace ElectricFields

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} {Λ : Lattice V E} {F 𝓐 : Type*} [Ring 𝓐] [Algebra ℂ 𝓐]
  (S : ElectricFields D Λ F 𝓐)

/-! ### Gauge transformations of the lines -/

theorem act_link_eq (k : V → G) (p : polynomialAlgebra D E) :
    S.act k (S.link p) = S.link (translate D Λ k p) :=
  S.act_link k p _ fun _ ↦ rfl

theorem act_hol {x y : V} (p : Λ.Path x y) (k : V → G) (a b : n) :
    S.act k (S.hol p a b) = ∑ c, ∑ d, (D (k x)⁻¹ a c * D (k y) d b) • S.hol p c d := by
  simp only [hol, act_link_eq, ← map_smul, ← map_sum]
  congr 1
  refine Subtype.ext (funext fun g ↦ ?_)
  change D (p.holonomy _) a b = _
  simp only [holonomy_gaugeAct, map_mul, Matrix.mul_apply, Finset.sum_mul, Finset.sum_apply,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Pi.inv_apply,
    inv_inv]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrices that transform with `P⁻¹` on the left and `Q` on the right compose. -/
theorem act_mul_apply {k : V → G} {A B : Matrix n n 𝓐} {P P' Q Q' : Matrix n n ℂ}
    (hPQ : Q * P' = 1) (hA : ∀ a b, S.act k (A a b) = ∑ c, ∑ d, (P a c * Q d b) • A c d)
    (hB : ∀ a b, S.act k (B a b) = ∑ c, ∑ d, (P' a c * Q' d b) • B c d) (a b : n) :
    S.act k ((A * B) a b) = ∑ c, ∑ d, (P a c * Q' d b) • (A * B) c d := by
  have hm : ∀ (P Q : Matrix n n ℂ) (A : Matrix n n 𝓐) (a b : n),
      ∑ c, ∑ d, (P a c * Q d b) • A c d =
        (P.map (algebraMap ℂ 𝓐) * A * Q.map (algebraMap ℂ 𝓐)) a b := fun P Q A a b ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.map_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_assoc, ← Algebra.commutes (Q d b), ← mul_assoc, ← map_mul, Algebra.smul_def]
  have hQP : Q.map (algebraMap ℂ 𝓐) * P'.map (algebraMap ℂ 𝓐) = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hm]
  simp only [hm] at hA hB
  rw [Matrix.mul_apply, map_sum]
  simp only [map_mul, hA, hB]
  rw [← Matrix.mul_apply]
  refine congrFun (congrFun (?_ : _ = _) a) b
  calc _ = P.map (algebraMap ℂ 𝓐) * A * (Q.map (algebraMap ℂ 𝓐) * P'.map (algebraMap ℂ 𝓐)) *
        (B * Q'.map (algebraMap ℂ 𝓐)) := by simp only [mul_assoc]
    _ = _ := by simp only [hQP, mul_one, mul_assoc]

variable {S} in
/-- **A line transforms at its ends only.** -/
theorem Line.act_toMatrix (k : V → G) : ∀ {x y : V} (l : S.Line x y) (a b : n),
    S.act k (l.toMatrix a b) = ∑ c, ∑ d, (D (k x)⁻¹ a c * D (k y) d b) • l.toMatrix c d
  | _, _, .path p => S.act_hol p k
  | _, _, .insert f p l => by
    have h : D (k (S.loc f)) * D (k (S.loc f))⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact S.act_mul_apply h (S.act_mul_apply h (S.act_hol p k) (S.act_el k f))
      (Line.act_toMatrix k l)

/-- **The Wilson loops with insertions are gauge invariant.** -/
theorem act_of_mem_insertionAlgebra (k : V → G) {X : 𝓐} (hX : X ∈ S.insertionAlgebra) :
    S.act k X = X := by
  induction hX using Algebra.adjoin_induction with
  | mem X hX =>
    obtain ⟨x, l, rfl⟩ := hX
    have h : ∀ c d, ∑ a, D (k x)⁻¹ a c * D (k x) d a = if d = c then 1 else 0 := fun c d ↦ by
      rw [← Matrix.one_apply, ← map_one D, ← mul_inv_cancel (k x), map_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [Matrix.trace, Matrix.diag, map_sum, l.act_toMatrix k]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  | algebraMap c => exact (S.act k).commutes c
  | add X Y _ _ h h' => rw [map_add, h, h']
  | mul X Y _ _ h h' => rw [map_mul, h, h']

/-- The Wilson loops with insertions are polynomials in the links and the electric fields. -/
theorem insertionAlgebra_le_operatorAlgebra : S.insertionAlgebra ≤ S.operatorAlgebra := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨x, l, rfl⟩
  have h : ∀ {x y : V} (l : S.Line x y) (a b : n), l.toMatrix a b ∈ S.operatorAlgebra := by
    intro x y l
    induction l with
    | path p => exact fun a b ↦ Algebra.subset_adjoin (.inl ⟨_, rfl⟩)
    | insert f p l ih =>
      intro a b
      simp only [Line.toMatrix, Matrix.mul_apply]
      exact sum_mem fun c _ ↦ mul_mem (sum_mem fun d _ ↦ mul_mem
        (Algebra.subset_adjoin (.inl ⟨_, rfl⟩)) (Algebra.subset_adjoin (.inr ⟨(f, d, c), rfl⟩)))
        (ih c b)
  exact sum_mem fun a _ ↦ h l a a

theorem exists_mem_filt {X : 𝓐} (hX : X ∈ S.operatorAlgebra) : ∃ k, X ∈ S.filt k := by
  induction hX using Algebra.adjoin_induction with
  | mem X hX =>
    rcases hX with ⟨p, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨1, S.link_mem_filt p⟩
    · exact ⟨2, S.el_mem_filt _ _ _⟩
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [← S.link.commutes c]
    exact S.link_mem_filt _
  | add X Y _ _ h h' =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    exact ⟨max i j, add_mem (S.filt_mono (le_max_left _ _) hi) (S.filt_mono (le_max_right _ _) hj)⟩
  | mul X Y _ _ h h' =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    exact ⟨i + j, S.mul_mem_filt (by omega) hi hj⟩

/-! ### Electric fields transported to the roots -/

/-- The electric field `f` transported to the root of its component. -/
def rootField (q : ∀ x, Λ.Path (root Λ x) x) (f : F) :
    S.Line (root Λ (S.loc f)) (root Λ (S.loc f)) :=
  .insert f (q (S.loc f)) (.path (q (S.loc f)).reverse)

theorem el_eq_sum (q : ∀ x, Λ.Path (root Λ x) x) (f : F) (a b : n) :
    S.el f a b = ∑ d, ∑ c, S.hol (q (S.loc f)).reverse a c * (S.rootField q f).toMatrix c d *
      S.hol (q (S.loc f)) d b := by
  have h : Matrix.of (S.hol (q (S.loc f)).reverse) * Matrix.of (S.hol (q (S.loc f))) = 1 := by
    rw [← hol_append]
    ext a b
    have : (⟨fun g ↦ D (((q (S.loc f)).reverse.append (q (S.loc f))).holonomy g) a b,
        holonomy_mem_polynomialAlgebra _ a b⟩ : polynomialAlgebra D E) =
        algebraMap ℂ _ ((1 : Matrix n n ℂ) a b) := by
      refine Subtype.ext (funext fun g ↦ ?_)
      simp [Lattice.Path.holonomy_append, Lattice.Path.holonomy_reverse]
    rw [Matrix.of_apply, hol, this, S.link.commutes, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have h' : Matrix.of (S.el f) = Matrix.of (S.hol (q (S.loc f)).reverse) *
      (S.rootField q f).toMatrix * Matrix.of (S.hol (q (S.loc f))) := by
    simp only [rootField, Line.toMatrix, mul_assoc, h, mul_one]
    rw [← mul_assoc, h, one_mul]
  have := congrFun (congrFun h' a) b
  simpa only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul] using this

/-- A product of entries of electric fields at the roots. -/
def rootWord (q : ∀ x, Λ.Path (root Λ x) x) (l : List (F × n × n)) : 𝓐 :=
  (l.map fun t ↦ (S.rootField q t.1).toMatrix t.2.1 t.2.2).prod

theorem rootWord_mem_filt (q : ∀ x, Λ.Path (root Λ x) x) (l : List (F × n × n)) :
    S.rootWord q l ∈ S.filt (l.length + 1) := by
  have := S.list_prod_mem_filt (d := fun _ ↦ 1)
    (v := fun t : F × n × n ↦ (S.rootField q t.1).toMatrix t.2.1 t.2.2)
    (fun t ↦ (S.rootField q t.1).entry_mem_filt t.2.1 t.2.2) l
  simpa [rootWord] using this

/-- The polynomials ordered with the links on the left and electric fields at the roots. -/
def rootSpan (q : ∀ x, Λ.Path (root Λ x) x) (k : ℕ) : Submodule ℂ 𝓐 :=
  Submodule.span ℂ {X | ∃ (p : polynomialAlgebra D E) (l : List (F × n × n)), l.length ≤ k ∧
    X = S.link p * S.rootWord q l}

theorem filt_le_rootSpan (q : ∀ x, Λ.Path (root Λ x) x) (k : ℕ) :
    S.filt (k + 1) ≤ S.rootSpan q k ⊔ S.filt k := by
  have hlink : ∀ (p : polynomialAlgebra D E) {j : ℕ} {X : 𝓐}, X ∈ S.rootSpan q j ⊔ S.filt j →
      S.link p * X ∈ S.rootSpan q j ⊔ S.filt j := by
    intro p j X hX
    obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hX
    rw [mul_add]
    refine Submodule.add_mem_sup ?_ (S.link_mul_mem_filt p hZ)
    clear hX hZ
    induction hY using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem Y hY =>
      obtain ⟨p', l, hl, rfl⟩ := hY
      exact Submodule.subset_span ⟨p * p', l, hl, by rw [map_mul, mul_assoc]⟩
  have hword : ∀ l : List (F × n × n), (l.map fun t ↦ S.el t.1 t.2.1 t.2.2).prod ∈
      S.rootSpan q l.length ⊔ S.filt l.length := by
    intro l
    induction l with
    | nil => exact Submodule.mem_sup_left (Submodule.subset_span ⟨1, [], le_rfl, by simp [rootWord]⟩)
    | cons t l ih =>
      obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp ih
      rw [List.map_cons, List.prod_cons, ← hYZ, mul_add]
      refine add_mem ?_ (Submodule.mem_sup_right (S.el_mul_mem_filt _ _ _ hZ))
      clear hYZ hZ ih
      induction hY using Submodule.span_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
      | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
      | mem Y hY =>
        obtain ⟨p, l', hl', rfl⟩ := hY
        rw [S.el_eq_sum q, Finset.sum_mul]
        refine sum_mem fun d _ ↦ ?_
        rw [Finset.sum_mul]
        refine sum_mem fun c _ ↦ ?_
        rw [mul_assoc, mul_assoc, ← mul_assoc (S.hol _ _ _) (S.link p)]
        refine hlink _ ?_
        rw [hol, ← map_mul, ← mul_assoc]
        set p' : polynomialAlgebra D E := _ * p
        set A := (S.rootField q t.1).toMatrix c d
        have hA : A ∈ S.filt 2 := (S.rootField q t.1).entry_mem_filt c d
        rw [show A * S.link p' * S.rootWord q l' = S.link p' * (A * S.rootWord q l') +
          (A * S.link p' - S.link p' * A) * S.rootWord q l' by noncomm_ring]
        refine Submodule.add_mem_sup (Submodule.subset_span ⟨p', (t.1, c, d) :: l',
          by simpa using hl', by simp [rootWord, A]⟩) ?_
        exact S.mul_mem_filt (i := 1) (j := l'.length + 1)
          (by simp only [List.length_cons]; omega)
          (S.commutator_mem_filt (i := 1) (j := 0) hA (S.link_mem_filt p'))
          (S.rootWord_mem_filt q l')
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, l, hl, rfl⟩
  have hle : S.rootSpan q l.length ⊔ S.filt l.length ≤ S.rootSpan q k ⊔ S.filt k :=
    sup_le_sup (Submodule.span_mono fun _ ⟨p, l', hl', h⟩ ↦ ⟨p, l', by omega, h⟩)
      (S.filt_mono (by omega))
  exact hle (hlink p (hword l))

/-! ### Averages over the gauge group -/

/-- The entries of a closed line at a root. -/
abbrev RootEntry : Type _ :=
  (x : V) × S.Line (root Λ x) (root Λ x) × n × n

/-- The products of entries of closed lines at the roots with at most `k` electric fields. -/
def closedSpan (k : ℕ) : Submodule ℂ 𝓐 :=
  Submodule.span ℂ {X | ∃ L : List S.RootEntry, (L.map fun t ↦ t.2.1.degree).sum ≤ k ∧
    X = (L.map fun t ↦ t.2.1.toMatrix t.2.2.1 t.2.2.2).prod}

/-- The part of a gauge transformation away from the roots. -/
def awayRoots (Λ : Lattice V E) (k : V → G) : V → G :=
  open Classical in fun x ↦ if root Λ x = x then 1 else k x

theorem awayRoots_mul (h k : V → G) :
    awayRoots Λ (h * k) = awayRoots Λ h * awayRoots Λ k := by
  funext x
  by_cases hx : root Λ x = x <;> simp [awayRoots, hx]

theorem awayRoots_root (k : V → G) (x : V) : awayRoots Λ k (root Λ x) = 1 := by
  simp [awayRoots, root_root]

theorem act_awayRoots_rootWord (q : ∀ x, Λ.Path (root Λ x) x) (k : V → G)
    (l : List (F × n × n)) : S.act (awayRoots Λ k) (S.rootWord q l) = S.rootWord q l := by
  rw [rootWord, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  simp [Line.act_toMatrix, awayRoots_root, Matrix.one_apply]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_awayRoots : Continuous (awayRoots (G := G) Λ) :=
  continuous_pi fun x ↦ by
    by_cases hx : root Λ x = x
    · simpa [awayRoots, hx] using continuous_const
    · simpa [awayRoots, hx] using continuous_apply x

/-- The gauge transformations of a polynomial are a finite combination, with continuous
coefficients, of polynomials with no more electric fields. -/
theorem act_mem_expansions (hD : Continuous D) {k : ℕ} {X : 𝓐} (hX : X ∈ S.filt k) :
    (fun h ↦ S.act h X) ∈ expansions (V → G) (S.filt k) := by
  induction hX using Submodule.span_induction with
  | zero =>
    simp only [map_zero]
    exact zero_mem _
  | add X Y _ _ h h' =>
    simp only [map_add]
    exact add_mem h h'
  | smul c X _ h =>
    simp only [map_smul]
    exact Submodule.smul_mem _ c h
  | mem X hX =>
    obtain ⟨p, l, hl, rfl⟩ := hX
    have h1 : (fun h ↦ S.act h (S.link p)) ∈ expansions (V → G) (S.filt 1) := by
      simp only [act_link_eq]
      exact map_mem_expansions S.link.toLinearMap (fun p _ ↦ S.link_mem_filt p)
        (translate_mem_expansions hD p)
    have h2 : ∀ l : List (F × n × n), (fun h ↦ S.act h (l.map fun t ↦ S.el t.1 t.2.1 t.2.2).prod) ∈
        expansions (V → G) (S.filt (l.length + 1)) := by
      intro l
      induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, map_one]
        exact const_mem_expansions (by simpa using S.link_mem_filt 1)
      | cons t l ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        refine mul_mem_expansions (W := S.filt 2)
          (fun w hw w' hw' ↦ S.mul_mem_filt (by simp only [List.length_cons]; omega) hw hw') ?_ ih
        simp only [S.act_el]
        have : (fun h : V → G ↦ ∑ x, ∑ y, (D (h (S.loc t.1))⁻¹ t.2.1 x *
            D (h (S.loc t.1)) y t.2.2) • S.el t.1 x y) = ∑ x, ∑ y, fun h ↦
              (D (h (S.loc t.1))⁻¹ t.2.1 x * D (h (S.loc t.1)) y t.2.2) • S.el t.1 x y := by
          funext h
          simp
        rw [this]
        exact sum_mem fun x _ ↦ sum_mem fun y _ ↦ smul_mem_expansions (S.el_mem_filt _ _ _)
          (((hD.comp (continuous_apply _).inv).matrix_elem _ _).mul
            ((hD.comp (continuous_apply _)).matrix_elem _ _))
    simp only [map_mul]
    exact mul_mem_expansions (fun w hw w' hw' ↦ S.mul_mem_filt (by omega) hw hw') h1 (h2 l)

variable [CompactSpace G] [MeasurableSpace (V → G)] [BorelSpace (V → G)]

/-- **Averaging over the gauge group away from the roots** turns the functions of the links into
polynomials in the entries of the transporters along closed paths at the roots. -/
theorem exists_isAverage_awayRoots (hD : Continuous D) {q : ∀ x, Λ.Path (root Λ x) x}
    (hq : ∀ (x : V) (g : E → G), root Λ x = x → (q x).holonomy g = 1)
    (μ : Measure (V → G)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {k : ℕ} {X : 𝓐}
    (hX : X ∈ S.rootSpan q k) :
    ∃ Y ∈ S.closedSpan k, IsAverage μ (fun h ↦ S.act (awayRoots Λ h) X) Y := by
  induction hX using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simpa only [map_zero] using IsAverage.zero⟩
  | add X X' _ _ h h' =>
    obtain ⟨Y, hY, h⟩ := h
    obtain ⟨Y', hY', h'⟩ := h'
    exact ⟨_, add_mem hY hY', by simpa only [map_add] using h.add h'⟩
  | smul c X _ h =>
    obtain ⟨Y, hY, h⟩ := h
    exact ⟨_, Submodule.smul_mem _ c hY, by
      simpa only [map_smul] using h.smul c⟩
  | mem X hX =>
    obtain ⟨p, l, hl, rfl⟩ := hX
    obtain ⟨P, -, hP⟩ := exists_isAverage (μ := μ)
      (expansions_comp (translate_mem_expansions (Λ := Λ) hD p) continuous_awayRoots)
    -- the average is invariant away from the roots
    have hinv : ∀ h, translate D Λ (awayRoots Λ h) P = P := fun h ↦ by
      refine IsAverage.unique (hP.map (translate D Λ (awayRoots Λ h)).toLinearMap) ?_
      convert hP.mul_left h using 2 with k
      simp only [Function.comp_apply, awayRoots_mul, translate_mul]
      rfl
    have hfix : P.1 = fun g ↦ P.1 (gaugeAct (Λ := Λ) (fun x ↦ (q x).holonomy g) g) := by
      funext g
      have h := congrFun (congrArg Subtype.val (hinv fun x ↦ ((q x).holonomy g)⁻¹)) g
      have hk : (awayRoots Λ fun x ↦ ((q x).holonomy g)⁻¹)⁻¹ = fun x ↦ (q x).holonomy g := by
        funext x
        by_cases hx : root Λ x = x <;> simp [awayRoots, hx, hq]
      rw [← h]
      change P.1 _ = P.1 _
      rw [hk]
    let A₀ : Subalgebra ℂ 𝓐 := Algebra.adjoin ℂ {X | ∃ (x : V)
      (p : Λ.Path (root Λ x) (root Λ x)) (a b : n), X = S.hol p a b}
    have hA₀ : S.link P ∈ A₀ := by
      have h := comp_rootGauge_mem q P.2
      rw [← hfix] at h
      have hle : Algebra.adjoin ℂ {f | ∃ (x : V) (p : Λ.Path (root Λ x) (root Λ x)) (a b : n),
          f = fun g ↦ D (p.holonomy g) a b} ≤
          (A₀.comap S.link).map (polynomialAlgebra D E).val := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨x, p, a, b, rfl⟩
        exact ⟨⟨_, holonomy_mem_polynomialAlgebra p a b⟩,
          Algebra.subset_adjoin ⟨x, p, a, b, rfl⟩, rfl⟩
      obtain ⟨P', hP', h'⟩ := hle h
      rwa [← Subtype.ext (a1 := P') (a2 := P) h']
    refine ⟨S.link P * S.rootWord q l, ?_, ?_⟩
    · rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hA₀
      generalize S.link P = X₀ at hA₀ ⊢
      induction hA₀ using Submodule.span_induction with
      | zero => rw [zero_mul]; exact zero_mem _
      | add _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
      | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
      | mem X hX =>
        obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hX
        clear hX
        have h1 : ∃ L' : List S.RootEntry, (L'.map fun t ↦ t.2.1.degree).sum = 0 ∧
            L.prod = (L'.map fun t ↦ t.2.1.toMatrix t.2.2.1 t.2.2.2).prod := by
          induction L with
          | nil => exact ⟨[], rfl, rfl⟩
          | cons X L ih =>
            obtain ⟨L', h0, h'⟩ := ih fun Y hY ↦ hL Y (List.mem_cons_of_mem _ hY)
            obtain ⟨x, p, a, b, rfl⟩ := hL X List.mem_cons_self
            exact ⟨⟨x, .path p, a, b⟩ :: L', by simpa [Line.degree] using h0, by
              rw [List.prod_cons, h']; rfl⟩
        obtain ⟨L', h0, h'⟩ := h1
        refine Submodule.subset_span ⟨L' ++ l.map fun t ↦
          ⟨S.loc t.1, S.rootField q t.1, t.2.1, t.2.2⟩, ?_, ?_⟩
        · have : (fun t : F × n × n ↦ (S.rootField q t.1).degree) = fun _ ↦ 1 := rfl
          simpa [h0, Function.comp_def, this] using hl
        · rw [h', List.map_append, List.prod_append, List.map_map]
          rfl
    · simp only [map_mul, act_awayRoots_rootWord, act_link_eq]
      exact hP.map ((LinearMap.mulRight ℂ (S.rootWord q l)).comp S.link.toLinearMap)

/-- **The average of a product of closed lines at the roots over the gauge group** is a polynomial
in the Wilson loops with insertions, up to terms with fewer electric fields. -/
theorem exists_isAverage_closedSpan (hD : Continuous D)
    (hSU : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U) (μ : Measure (V → G))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {k : ℕ} {X : 𝓐} (hX : X ∈ S.closedSpan k) :
    ∃ Y ∈ Subalgebra.toSubmodule S.insertionAlgebra ⊔ S.filt k,
      IsAverage μ (fun h ↦ S.act h X) Y := by
  classical
  induction hX using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simpa only [map_zero] using IsAverage.zero⟩
  | add X X' _ _ h h' =>
    obtain ⟨Y, hY, h⟩ := h
    obtain ⟨Y', hY', h'⟩ := h'
    exact ⟨_, add_mem hY hY', by simpa only [map_add] using h.add h'⟩
  | smul c X _ h =>
    obtain ⟨Y, hY, h⟩ := h
    exact ⟨_, Submodule.smul_mem _ c hY, by
      simpa only [map_smul] using h.smul c⟩
  | mem X hX =>
    obtain ⟨L, hL, rfl⟩ := hX
    let I := Fin L.length
    let s : I → V := fun i ↦ root Λ (L.get i).1
    let K : ∀ i : I, S.Line (s i) (s i) := fun i ↦ (L.get i).2.1
    let a : I → n := fun i ↦ (L.get i).2.2.1
    let b : I → n := fun i ↦ (L.get i).2.2.2
    let mono : (I → n) → (I → n) → 𝓐 := fun x y ↦
      (List.ofFn fun i ↦ (K i).toMatrix (x i) (y i)).prod
    let Q : (V → G) → Matrix (I → n) (I → n) ℂ := fun h ↦ piKronecker fun i ↦ D (h (s i))
    have hQ : Continuous Q := continuous_matrix fun x y ↦ by
      simp only [Q, piKronecker_apply]
      exact continuous_finsetProd _ fun i _ ↦
        (hD.comp (continuous_apply (s i))).matrix_elem (x i) (y i)
    have hQm : ∀ h k, Q (h * k) = Q h * Q k := fun h k ↦ by
      simp only [Q, Pi.mul_apply, map_mul]
      exact (piKronecker_mul _ _).symm
    let T : Matrix (I → n) (I → n) ℂ := Matrix.of fun y x ↦ ∫ k, Q k y b * Q k⁻¹ a x ∂μ
    have hact : ∀ h, S.act h (mono a b) = ∑ x, ∑ y, (Q h y b * Q h⁻¹ a x) • mono x y := by
      intro h
      have h1 : S.act h (mono a b) = MultilinearMap.mkPiAlgebraFin ℂ L.length 𝓐 fun i ↦
          ∑ z : n × n, (D (h (s i))⁻¹ (a i) z.1 * D (h (s i)) z.2 (b i)) •
            (K i).toMatrix z.1 z.2 := by
        rw [map_list_prod, List.map_ofFn, MultilinearMap.mkPiAlgebraFin_apply]
        congr 2
        funext i
        rw [Function.comp_apply, (K i).act_toMatrix h, Fintype.sum_prod_type]
      rw [h1, MultilinearMap.map_sum, ← (Equiv.arrowProdEquivProdArrow I (fun _ ↦ n)
        fun _ ↦ n).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply]
      congr 1
      simp only [Q, piKronecker_apply, ← Finset.prod_mul_distrib, Pi.inv_apply]
      exact Finset.prod_congr rfl fun i _ ↦ mul_comm _ _
    have hX : (L.map fun t ↦ t.2.1.toMatrix t.2.2.1 t.2.2.2).prod = mono a b := by
      simp only [mono, K, a, b]
      congr 1
      exact (List.ofFn_getElem_eq_map L fun t ↦ t.2.1.toMatrix t.2.2.1 t.2.2.2).symm
    refine ⟨∑ x, ∑ y, T y x • mono x y, ?_, ?_⟩
    · have hT : T ∈ Submodule.span ℂ
          {A | ∃ σ : Equiv.Perm I, (∀ i, s (σ i) = s i) ∧ A = matching n σ} :=
        mem_span_matching_of_commute hSU fun h ↦ average_intertwines hQ hQ hQm hQm b a h
      let Ψ : Matrix (I → n) (I → n) ℂ →ₗ[ℂ] 𝓐 :=
        { toFun := fun T ↦ ∑ x, ∑ y, T y x • mono x y
          map_add' := fun T T' ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c T ↦ by simp [mul_smul, Finset.smul_sum] }
      change T ∈ (Subalgebra.toSubmodule S.insertionAlgebra ⊔ S.filt k).comap Ψ
      refine Submodule.span_le.mpr ?_ hT
      rintro _ ⟨σ, hσ, rfl⟩
      have hK : ∀ i, ∃ K' : S.Line (s i) (s (σ i)), K'.toMatrix = (K i).toMatrix ∧
          K'.degree = (K i).degree := fun i ↦ by
        rw [hσ i]
        exact ⟨K i, rfl, rfl⟩
      choose K' hK' hd using hK
      have h := S.sum_prod_line_mem σ s K' (List.nodup_finRange _) (List.mem_finRange)
      have hdeg : ∑ i, (K' i).degree ≤ k := by
        refine le_trans (le_of_eq ?_) hL
        rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
        exact Finset.sum_congr rfl fun i _ ↦ hd i
      refine sup_le_sup_left (S.filt_mono hdeg) _ ?_
      convert h using 1
      change ∑ x, ∑ y, matching n σ y x • mono x y = _
      refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun x _ ↦ ?_
      simp only [matching_apply_eq, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        mono, List.ofFn_eq_map, hK', Function.comp_apply]
      rfl
    · rw [hX]
      simp only [hact]
      exact .sum _ fun x ↦ .sum _ fun y ↦ isAverage_smul
        ((hQ.matrix_elem y b).mul ((hQ.matrix_elem a x).comp continuous_inv)) _

omit [MeasurableSpace (V → G)] [BorelSpace (V → G)] in
/-- **The Wilson loops with insertions of electric fields generate the gauge-invariant
operators.** -/
theorem mem_insertionAlgebra_iff (hD : Continuous D)
    (hSU : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U) (X : 𝓐) :
    X ∈ S.insertionAlgebra ↔ X ∈ S.operatorAlgebra ∧ ∀ k, S.act k X = X := by
  refine ⟨fun h ↦ ⟨S.insertionAlgebra_le_operatorAlgebra h,
    fun k ↦ S.act_of_mem_insertionAlgebra k h⟩, fun ⟨hX, hinv⟩ ↦ ?_⟩
  let : MeasurableSpace (V → G) := borel _
  have : BorelSpace (V → G) := ⟨rfl⟩
  let μ : Measure (V → G) := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨by
    have h := Measure.haarMeasure_self (G := V → G) (K₀ := ⊤)
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩
  obtain ⟨q, hq⟩ := exists_rootPath Λ G
  obtain ⟨k, hk⟩ := S.exists_mem_filt hX
  induction k generalizing X with
  | zero =>
    have : S.filt 0 = ⊥ := by simp [filt]
    rw [this, Submodule.mem_bot] at hk
    exact hk ▸ zero_mem _
  | succ k ih =>
    have hfilt : ∀ {Z : 𝓐}, Z ∈ S.filt k → ∀ {κ : (V → G) → V → G}, Continuous κ →
        ∃ Z' ∈ S.filt k, IsAverage μ (fun h ↦ S.act (κ h) Z) Z' := fun hZ κ hκ ↦
      exists_isAverage (expansions_comp (S.act_mem_expansions hD hZ) hκ)
    obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp (S.filt_le_rootSpan q k hk)
    obtain ⟨Y₁, hY₁, hY₁'⟩ := S.exists_isAverage_awayRoots hD hq μ hY
    obtain ⟨Z₁, hZ₁, hZ₁'⟩ := hfilt hZ continuous_awayRoots
    have h₁ : X = Y₁ + Z₁ := by
      refine (isAverage_const (μ := μ) X).unique ?_
      convert hY₁'.add hZ₁' using 1
      funext h
      rw [← map_add, hYZ, hinv]
    obtain ⟨Y₂, hY₂, hY₂'⟩ := S.exists_isAverage_closedSpan hD hSU μ hY₁
    obtain ⟨Z₂, hZ₂, hZ₂'⟩ := hfilt hZ₁ continuous_id
    have h₂ : X = Y₂ + Z₂ := by
      refine (isAverage_const (μ := μ) X).unique ?_
      convert hY₂'.add hZ₂' using 1
      funext h
      rw [id, ← map_add, ← h₁, hinv]
    obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hY₂
    have hXA : X = A + (B + Z₂) := by rw [h₂, ← hAB, add_assoc]
    rw [hXA]
    have hsub : B + Z₂ = X - A := eq_sub_of_add_eq' hXA.symm
    have hop := sub_mem hX (S.insertionAlgebra_le_operatorAlgebra hA)
    have hact : ∀ h, S.act h (B + Z₂) = B + Z₂ := fun h ↦ by
      rw [hsub, map_sub, hinv, S.act_of_mem_insertionAlgebra h hA]
    exact add_mem hA (ih _ ⟨hsub ▸ hop, hact⟩ (hsub ▸ hop) hact (add_mem hB hZ₂))

end ElectricFields

end LGT
