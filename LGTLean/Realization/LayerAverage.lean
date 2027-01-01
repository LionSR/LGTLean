/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.VectorIntegral
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Averages of ordered products over independent layers

Let `g : E × ZMod N → X` be a configuration of `N` layers, with independent variables of the same
distribution, and let `F_j(g_j)` be an operator that depends on the variables of the layer `j`, with
values in a finite-dimensional algebra `A`. The average of the ordered product is the ordered
product of the averages (`ManyBody.integral_layers_prod`):

`∫ L(F_0(g_0) ⋯ F_{N-1}(g_{N-1})) = L(F̄_0 ⋯ F̄_{N-1})`.

**Two lines through the layers.** Let `N = t + 2 + s`, let `u(g_0)` and `v(g_{t+1})` be a row and a
column vector and `k_j(g_j)` matrices over an index set `I`, for the layers `1, …, t` between them.
Then (`ManyBody.integral_layers_lines`)

`∫ (u k_1 ⋯ k_t v) L(F_0 ⋯ F_{N-1}) = Σ_{yz} L(F^u_y (K_1 ⋯ K_t)_{yz} F^v_z F̄_{t+2} ⋯ F̄_{N-1})`,

where `K_j` is the matrix with the entries `∫ k_j(g)_{yz} F_j(g)`: the operators of the layers that
the lines cross act on the space with the index `I` of the lines adjoined.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory

noncomputable section

namespace ManyBody

variable {E X : Type*} [Fintype E] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {N : ℕ}
  [NeZero N]

/-- A configuration of all layers as a family of configurations of the layers. -/
private def layersEquiv : (E × ZMod N → X) ≃ᵐ (ZMod N → E → X) where
  toFun g j e := g (e, j)
  invFun h e := h e.2 e.1
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun j ↦ Measurable.of_eval fun e ↦
    measurable_pi_apply (e, j)
  measurable_invFun := Measurable.of_eval fun e ↦
    (measurable_pi_apply e.1).comp (measurable_pi_apply e.2)

/-- The variables of the layers are independent. -/
private theorem measurePreserving_layersEquiv :
    MeasurePreserving (layersEquiv (E := E) (X := X) (N := N))
      (Measure.pi fun _ : E × ZMod N ↦ μ)
      (Measure.pi fun _ : ZMod N ↦ Measure.pi fun _ : E ↦ μ) := by
  let φ := (layersEquiv (E := E) (X := X) (N := N)).symm
  refine MeasurePreserving.symm φ ⟨φ.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have h : φ ⁻¹' Set.univ.pi s = Set.univ.pi fun j ↦ Set.univ.pi fun e ↦ s (e, j) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h' j e ↦ h' (e, j), fun h' e ↦ h' e.2 e.1⟩
  rw [φ.map_apply, h, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type_right]

private def layerEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := (i : ℕ)
  invFun j := ⟨j.val, j.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv j := ZMod.natCast_zmod_val j

variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]

/-- **The average of an ordered product of operators of independent layers is the ordered product of
the averages.** -/
theorem integral_layers_prod (L : A →ₗ[ℂ] ℂ) {F : ℕ → (E → X) → A}
    (hF : ∀ j, CoordIntegrable (Measure.pi fun _ : E ↦ μ) (F j)) :
    ∫ g : E × ZMod N → X, L ((List.range N).map fun j : ℕ ↦ F j fun e ↦ g (e, (j : ZMod N))).prod
        ∂(Measure.pi fun _ : E × ZMod N ↦ μ) =
      L ((List.range N).map fun j ↦ vectorIntegral (Measure.pi fun _ : E ↦ μ) (F j)).prod := by
  let M : MultilinearMap (.id ℂ) (fun _ : ZMod N ↦ A) ℂ :=
    L.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin ℂ N A).domDomCongr (layerEquiv N))
  have hM : ∀ w : ZMod N → A, M w = L ((List.range N).map fun j : ℕ ↦ w (j : ZMod N)).prod :=
    fun w ↦ by
      change L (MultilinearMap.mkPiAlgebraFin ℂ N A fun i ↦ w ((i : ℕ) : ZMod N)) = _
      rw [MultilinearMap.mkPiAlgebraFin_apply]
      have h : (List.ofFn fun i : Fin N ↦ w ((i : ℕ) : ZMod N)) =
          (List.range N).map fun j : ℕ ↦ w (j : ZMod N) :=
        List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
      rw [h]
  have hval : ∀ j ∈ List.range N, (j : ZMod N).val = j := fun j hj ↦
    ZMod.val_cast_of_lt (List.mem_range.mp hj)
  have h1 := integral_multilinearMap_apply (μ := fun _ : ZMod N ↦ Measure.pi fun _ : E ↦ μ) M
    (F := fun j ↦ F j.val) fun j ↦ hF _
  have h2 := (measurePreserving_layersEquiv (E := E) (N := N) μ).integral_comp'
    fun h ↦ M fun j ↦ F j.val (h j)
  refine Eq.trans (integral_congr_ae (.of_forall fun g ↦ ?_)) (h2.trans (h1.trans ?_))
  · refine Eq.trans (congrArg (fun l ↦ L l.prod) (List.map_congr_left fun j hj ↦ ?_)) (hM _).symm
    rw [hval j hj]
    rfl
  · refine (hM _).trans (congrArg (fun l ↦ L l.prod) (List.map_congr_left fun j hj ↦ ?_))
    rw [hval j hj]

/-! ### Two lines through the layers -/

section Lines

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The operators of the layers with the index of the lines adjoined: a row vector in the layer `0`,
matrices in the layers `1, …, t`, a column vector in the layer `t + 1`, and scalar matrices
above. -/
private def lineWord (t : ℕ) (a : I → A) (K : ℕ → Matrix I I A) (b : I → A) (R : ℕ → A) (j : ℕ) :
    Matrix I I A :=
  if j = 0 then .of fun _ y ↦ a y else
    if j ≤ t then K j else if j = t + 1 then .of fun y _ ↦ b y else Matrix.scalar I (R j)

omit [Algebra ℂ A] [FiniteDimensional ℂ A] in
private theorem lineWord_prod_apply (t s : ℕ) (a : I → A) (K : ℕ → Matrix I I A) (b : I → A)
    (R : ℕ → A) (x x' : I) :
    ((List.range (t + 2 + s)).map (lineWord t a K b R)).prod x x' =
      ∑ y, ∑ z, a y * ((List.range t).map fun i ↦ K (i + 1)).prod y z * b z *
        ((List.range s).map fun i ↦ R (t + 2 + i)).prod := by
  have h1 : ((List.range t).map fun i ↦ lineWord t a K b R (i + 1)) =
      (List.range t).map fun i ↦ K (i + 1) := List.map_congr_left fun i hi ↦ by
    have := List.mem_range.mp hi
    rw [lineWord, ite_eq_right i.succ_ne_zero, ite_eq_left (by omega)]
  have h2 : ((List.range s).map fun i ↦ lineWord t a K b R (t + 2 + i)) =
      ((List.range s).map fun i ↦ R (t + 2 + i)).map (Matrix.scalar I) := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    rw [lineWord, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  have h0 : (List.range (t + 2 + s)).map (lineWord t a K b R) =
      (List.range (t + 2)).map (lineWord t a K b R) ++
        (List.range s).map fun i ↦ lineWord t a K b R (t + 2 + i) := by
    rw [List.range_add, List.map_append, List.map_map]
    rfl
  rw [h0, List.prod_append, h2, ← map_list_prod, List.prod_range_succ, List.prod_range_succ', h1]
  have h3 : lineWord t a K b R 0 = .of fun _ y ↦ a y := by rw [lineWord, ite_eq_left rfl]
  have h4 : lineWord t a K b R (t + 1) = .of fun y _ ↦ b y := by
    rw [lineWord, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  rw [h3, h4, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

omit [FiniteDimensional ℂ A] in
/-- An ordered product of matrices of scalar multiples of operators. -/
theorem list_prod_smul_apply (k : ℕ → Matrix I I ℂ) (F : ℕ → A) (t : ℕ) (y z : I) :
    ((List.range t).map fun i ↦ (Matrix.of fun y z ↦ k i y z • F i : Matrix I I A)).prod y z =
      ((List.range t).map k).prod y z • ((List.range t).map F).prod := by
  induction t generalizing z with
  | zero => by_cases h : y = z <;> simp [h]
  | succ t ih =>
    rw [List.prod_range_succ, List.prod_range_succ, List.prod_range_succ, Matrix.mul_apply,
      Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ih, Matrix.of_apply, smul_mul_smul_comm]

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

/-- **The operator of a layer that is crossed by the lines**, with the index of the lines adjoined:
the matrix `K_{yz} = ∫ k(g)_{yz} F(g) dν(g)`. -/
def lineMatrix (k : Y → Matrix I I ℂ) (F : Y → A) : Matrix I I A :=
  .of fun y z ↦ vectorIntegral ν fun g ↦ k g y z • F g

omit [Fintype I] [DecidableEq I] in
/-- The operator with the lines as the integral of one function with values in the matrices. -/
theorem lineMatrix_eq_vectorIntegral [Finite I] [IsFiniteMeasure ν]
    {k : Y → Matrix I I ℂ} {F : Y → A} (hk : ∀ y z, CoordBounded fun g ↦ k g y z)
    (hF : CoordBounded F) :
    lineMatrix ν k F = vectorIntegral ν fun g ↦ (Matrix.of fun y z ↦ k g y z • F g) :=
  Matrix.ext fun y z ↦ (map_vectorIntegral (coordBounded_matrix
    (F := fun g ↦ (Matrix.of fun y z ↦ k g y z • F g : Matrix I I A))
    fun y z ↦ (hk y z).smul hF).coordIntegrable (Matrix.entryLinearMap ℂ A y z)).symm

variable [IsFiniteMeasure μ] {F : ℕ → (E → X) → A} {u v : (E → X) → I → ℂ}
  {k : ℕ → (E → X) → Matrix I I ℂ}

/-- **Two lines through independent layers.** For `N = t + 2 + s` layers, a row vector `u` in the
layer `0`, matrices `k_j` in the layers `1, …, t` and a column vector `v` in the layer `t + 1`, the
average of `(u k_1 ⋯ k_t v) L(F_0 ⋯ F_{N-1})` is a matrix element of the product of the averaged
operators, in which the operators of the layers `1, …, t` act on the lines as well. -/
theorem integral_layers_lines (L : A →ₗ[ℂ] ℂ) (hF : ∀ j, CoordBounded (F j))
    (hu : ∀ y, CoordBounded fun g ↦ u g y) (hk : ∀ j y z, CoordBounded fun g ↦ k j g y z)
    (hv : ∀ y, CoordBounded fun g ↦ v g y) (t s : ℕ) :
    ∫ g : E × ZMod (t + 2 + s) → X,
        (∑ y, ∑ z, u (fun e ↦ g (e, 0)) y *
          ((List.range t).map fun i : ℕ ↦
            k (i + 1) fun e ↦ g (e, ((i + 1 : ℕ) : ZMod (t + 2 + s)))).prod y z *
          v (fun e ↦ g (e, ((t + 1 : ℕ) : ZMod (t + 2 + s)))) z) *
        L ((List.range (t + 2 + s)).map fun j : ℕ ↦
          F j fun e ↦ g (e, (j : ZMod (t + 2 + s)))).prod
        ∂(Measure.pi fun _ : E × ZMod (t + 2 + s) ↦ μ) =
      ∑ y, ∑ z, L (vectorIntegral (Measure.pi fun _ : E ↦ μ) (fun g ↦ u g y • F 0 g) *
        ((List.range t).map fun i ↦
          lineMatrix (Measure.pi fun _ : E ↦ μ) (k (i + 1)) (F (i + 1))).prod y z *
        vectorIntegral (Measure.pi fun _ : E ↦ μ) (fun g ↦ v g z • F (t + 1) g) *
        ((List.range s).map fun i ↦
          vectorIntegral (Measure.pi fun _ : E ↦ μ) (F (t + 2 + i))).prod) := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨x⟩⟩
  · simp
  let ν : Measure (E → X) := Measure.pi fun _ : E ↦ μ
  let a : (E → X) → I → A := fun g y ↦ u g y • F 0 g
  let K : (E → X) → ℕ → Matrix I I A := fun g j ↦ .of fun y z ↦ k j g y z • F j g
  let b : (E → X) → I → A := fun g y ↦ v g y • F (t + 1) g
  let W : ℕ → (E → X) → Matrix I I A := fun j g ↦
    lineWord t (a g) (K g) (b g) (fun j ↦ F j g) j
  have hW : ∀ j, CoordBounded (W j) := fun j ↦ by
    by_cases h0 : j = 0
    · simp only [W, lineWord, ite_eq_left h0]
      exact coordBounded_matrix fun _ y ↦ (hu y).smul (hF 0)
    by_cases h1 : j ≤ t
    · simp only [W, lineWord, ite_eq_right h0, ite_eq_left h1]
      exact coordBounded_matrix fun y z ↦ (hk j y z).smul (hF j)
    by_cases h2 : j = t + 1
    · simp only [W, lineWord, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
      exact coordBounded_matrix fun y _ ↦ (hv y).smul (hF (t + 1))
    · simp only [W, lineWord, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
      exact (hF j).map (Matrix.scalarAlgHom I ℂ : A →ₐ[ℂ] _).toLinearMap
  have hentry : ∀ {F : (E → X) → Matrix I I A}, CoordBounded F → ∀ y z,
      vectorIntegral ν F y z = vectorIntegral ν fun g ↦ F g y z := fun hF y z ↦
    map_vectorIntegral hF.coordIntegrable (Matrix.entryLinearMap ℂ A y z)
  have hWint : ∀ j, vectorIntegral ν (W j) =
      lineWord t (fun y ↦ vectorIntegral ν fun g ↦ a g y)
        (fun j ↦ lineMatrix ν (k j) (F j)) (fun y ↦ vectorIntegral ν fun g ↦ b g y)
        (fun j ↦ vectorIntegral ν (F j)) j := fun j ↦ by
    refine Matrix.ext fun y z ↦ (hentry (hW j) y z).trans ?_
    by_cases h0 : j = 0
    · simp only [W, lineWord, ite_eq_left h0]
      rfl
    by_cases h1 : j ≤ t
    · simp only [W, lineWord, ite_eq_right h0, ite_eq_left h1]
      rfl
    by_cases h2 : j = t + 1
    · simp only [W, lineWord, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
      rfl
    · simp only [W, lineWord, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
      have h3 := map_vectorIntegral (hF j).coordIntegrable (μ := ν)
        (Matrix.entryLinearMap ℂ A y z ∘ₗ (Matrix.scalarAlgHom I ℂ : A →ₐ[ℂ] _).toLinearMap)
      exact h3.symm
  have h := integral_layers_prod μ (N := t + 2 + s) (L ∘ₗ Matrix.entryLinearMap ℂ A x x)
    fun j ↦ (hW j).coordIntegrable
  refine Eq.trans (integral_congr_ae (.of_forall fun g ↦ ?_)) (h.trans ?_)
  · let γ : ℕ → E → X := fun j e ↦ g (e, (j : ZMod (t + 2 + s)))
    have hγ : (fun e ↦ g (e, 0)) = γ 0 := funext fun e ↦ by simp only [γ, Nat.cast_zero]
    have h4 : ∀ j, W j (γ j) = lineWord t (a (γ 0)) (fun j ↦ K (γ j) j) (b (γ (t + 1)))
        (fun j ↦ F j (γ j)) j := fun j ↦ by
      by_cases h0 : j = 0
      · simp only [W, lineWord, ite_eq_left h0]
        rw [h0]
      by_cases h1 : j ≤ t
      · simp only [W, lineWord, ite_eq_right h0, ite_eq_left h1]
      by_cases h2 : j = t + 1
      · simp only [W, lineWord, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
        rw [h2]
      · simp only [W, lineWord, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
    have h5 : ((List.range (t + 2 + s)).map fun j ↦ F j (γ j)).prod = F 0 (γ 0) *
        ((List.range t).map fun i ↦ F (i + 1) (γ (i + 1))).prod * F (t + 1) (γ (t + 1)) *
          ((List.range s).map fun i ↦ F (t + 2 + i) (γ (t + 2 + i))).prod := by
      rw [List.range_add, List.map_append, List.prod_append, List.prod_range_succ,
        List.prod_range_succ', List.map_map]
      rfl
    have h6 : ((List.range (t + 2 + s)).map fun j ↦ W j (γ j)) = (List.range (t + 2 + s)).map
        (lineWord t (a (γ 0)) (fun j ↦ K (γ j) j) (b (γ (t + 1))) fun j ↦ F j (γ j)) :=
      List.map_congr_left fun j _ ↦ h4 j
    change (∑ y, ∑ z, u (fun e ↦ g (e, 0)) y *
        ((List.range t).map fun i ↦ k (i + 1) (γ (i + 1))).prod y z * v (γ (t + 1)) z) *
      L ((List.range (t + 2 + s)).map fun j ↦ F j (γ j)).prod =
      L (((List.range (t + 2 + s)).map fun j ↦ W j (γ j)).prod x x)
    rw [h6, lineWord_prod_apply, h5, hγ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h7 := list_prod_smul_apply (fun i ↦ k (i + 1) (γ (i + 1)))
      (fun i ↦ F (i + 1) (γ (i + 1))) t y z
    refine Eq.trans ?_ (congrArg (fun w ↦ L (a (γ 0) y * w * b (γ (t + 1)) z *
      ((List.range s).map fun i ↦ F (t + 2 + i) (γ (t + 2 + i))).prod)) h7).symm
    change _ = L (u (γ 0) y • F 0 (γ 0) * _ * (v (γ (t + 1)) z • F (t + 1) (γ (t + 1))) * _)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  · have h4 : (fun j ↦ vectorIntegral (Measure.pi fun _ : E ↦ μ) (W j)) = _ := funext hWint
    rw [h4]
    refine (congrArg L (lineWord_prod_apply t s _ _ _ _ x x)).trans ?_
    simp only [map_sum]
    rfl

end Lines

end ManyBody

end
