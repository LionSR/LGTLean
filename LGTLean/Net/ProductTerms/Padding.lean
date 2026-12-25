/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.BufferDiscount
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.ManyBody.Entropy.RegionEntropy
import QICLean.ManyBody.Hamiltonian.KroneckerSum
import QICLean.ManyBody.Hamiltonian.Models
import QICLean.ManyBody.Hamiltonian.ProductBasisPenalty
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Idle factors that make all sites equal

Theorems on spin systems often ask for the same number `q` of states at every site. Let the site
`v` have `n v` states, and let `n v * m v = q` for all `v`. Give the site `v` an idle factor with
`m v` states and an energy `Δ` for the states other than `0`. Then

* the terms `T ⊗ 1` have the same norm, support and number of products across a cut as `T`
  (`LGT.ProductTerms.hasProductTerms_padInteraction`), and the energy of the idle factors is one of
  single sites, which is not bounded in `LGT.ProductTerms.HasProductTerms`;
* if `Φ` is the unique ground state with a gap `Δ`, so is `Φ ⊗ |0⟩`
  (`LGT.ProductTerms.isGapped_padInteraction`, `LGT.ProductTerms.groundSpace_padInteraction`);
* the entropies of `Φ ⊗ |0⟩` are those of `Φ` (`LGT.ProductTerms.regionEntropy_padVector`).

In a lattice gauge theory on a square the vertices at two sides carry fewer links than the others,
and hence fewer states. The statements mention no gauge theory and belong in QICLean.
-/

open Matrix ManyBody Entropy
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace LGT

namespace ProductTerms

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {n m : V → ℕ} {q : ℕ} (hq : ∀ v, n v * m v = q)

/-- The states of a site and of its idle factor. -/
def padSite (v : V) : Fin (n v) × Fin (m v) ≃ Fin q := finProdFinEquiv.trans (finCongr (hq v))

/-- The configurations of the sites and of the idle factors. -/
def padEquiv : (∀ v, Fin (n v)) × (∀ v, Fin (m v)) ≃ (V → Fin q) :=
  (Equiv.arrowProdEquivProdArrow V (fun v ↦ Fin (n v)) fun v ↦ Fin (m v)).symm.trans
    (Equiv.piCongrRight (padSite hq))

omit [Fintype V] [DecidableEq V] in
theorem padEquiv_symm_fst (x : V → Fin q) (v : V) :
    ((padEquiv hq).symm x).1 v = ((padSite hq v).symm (x v)).1 := rfl

omit [Fintype V] [DecidableEq V] in
theorem padEquiv_symm_snd (x : V → Fin q) (v : V) :
    ((padEquiv hq).symm x).2 v = ((padSite hq v).symm (x v)).2 := rfl

omit [Fintype V] [DecidableEq V] in
theorem eq_iff_padEquiv_symm {x y : V → Fin q} {v : V} : x v = y v ↔
    ((padEquiv hq).symm x).1 v = ((padEquiv hq).symm y).1 v ∧
      ((padEquiv hq).symm x).2 v = ((padEquiv hq).symm y).2 v := by
  rw [padEquiv_symm_fst, padEquiv_symm_fst, padEquiv_symm_snd, padEquiv_symm_snd, ← Prod.ext_iff,
    (padSite hq v).symm.injective.eq_iff]

/-- The operator `T ⊗ 1`. -/
def padOp (T : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) : Matrix (V → Fin q) (V → Fin q) ℂ :=
  reindex (padEquiv hq) (padEquiv hq) (T ⊗ₖ (1 : Matrix (∀ v, Fin (m v)) (∀ v, Fin (m v)) ℂ))

omit [DecidableEq V] in
theorem padOp_apply (T : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) (x y : V → Fin q) :
    padOp hq T x y = T ((padEquiv hq).symm x).1 ((padEquiv hq).symm y).1 *
      if ((padEquiv hq).symm x).2 = ((padEquiv hq).symm y).2 then 1 else 0 := by
  rw [padOp, reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]

theorem padOp_mem {T : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {D : Finset V}
    (hT : T ∈ supportedOperators (fun v ↦ Fin (n v)) D) :
    padOp hq T ∈ supportedOperators (fun _ : V ↦ Fin q) D := by
  rw [mem_supportedOperators_iff] at hT ⊢
  refine ⟨fun x y ⟨v, hv, hne⟩ ↦ ?_, fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
  · rw [padOp_apply]
    by_cases h : ((padEquiv hq).symm x).1 v = ((padEquiv hq).symm y).1 v
    · rw [ite_eq_right fun h' ↦ hne ((eq_iff_padEquiv_symm hq).2 ⟨h, congrFun h' v⟩), mul_zero]
    · rw [hT.1 _ _ ⟨v, hv, h⟩, zero_mul]
  · have e1 := fun v hv ↦ (eq_iff_padEquiv_symm hq).1 (h1 v hv)
    have e2 := fun v hv ↦ (eq_iff_padEquiv_symm hq).1 (h2 v hv)
    have e3 := fun v hv ↦ (eq_iff_padEquiv_symm hq).1 (h3 v hv)
    have e4 := fun v hv ↦ (eq_iff_padEquiv_symm hq).1 (h4 v hv)
    rw [padOp_apply, padOp_apply, hT.2 _ _ _ _ (fun v hv ↦ (e1 v hv).1) (fun v hv ↦ (e2 v hv).1)
      (fun v hv ↦ (e3 v hv).1) fun v hv ↦ (e4 v hv).1]
    congr 1
    refine if_congr ⟨fun h ↦ funext fun v ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩ rfl rfl
    · by_cases hv : v ∈ D
      · rw [← (e1 v hv).2, ← (e2 v hv).2, h]
      · exact (e4 v hv).2
    · by_cases hv : v ∈ D
      · rw [(e1 v hv).2, (e2 v hv).2, h]
      · exact (e3 v hv).2

theorem norm_padOp (hm : ∀ v, 0 < m v) (T : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) :
    ‖padOp hq T‖ = ‖T‖ := by
  have _ : Nonempty (∀ v, Fin (m v)) := ⟨fun v ↦ ⟨0, hm v⟩⟩
  rw [padOp, l2_opNorm_reindex_equiv, l2_opNorm_kronecker_one]

omit [DecidableEq V] in
theorem isHermitian_padOp {T : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} (hT : T.IsHermitian) :
    (padOp hq T).IsHermitian := by
  refine IsHermitian.reindex ?_ _
  rw [IsHermitian, conjTranspose_kronecker, hT.eq, conjTranspose_one]

/-- **The number of products across a cut does not change.** -/
theorem hasProductDecomposition_padOp (hm : ∀ v, 0 < m v)
    {T : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {B : Finset V} {J : ℝ} {N : ℕ}
    (h : Matrix.HasProductDecomposition (cutOperator B T) J N) :
    Matrix.HasProductDecomposition (cutOperator B (padOp hq T)) J N := by
  obtain ⟨M, c, d, hM, hT, hcd⟩ := h
  refine ⟨M, fun i ↦ padOp (fun v : {v // v ∈ B} ↦ hq v) (c i),
    fun i ↦ padOp (fun v : {v // v ∉ B} ↦ hq v) (d i), hM, ?_, fun i ↦ ?_⟩
  · ext ⟨a, b⟩ ⟨a', b'⟩
    have hcut (a : {v // v ∈ B} → Fin q) (b : {v // v ∉ B} → Fin q) :
        (padEquiv hq).symm ((cutEquiv (fun _ : V ↦ Fin q) B).symm (a, b)) =
          ((cutEquiv (fun v ↦ Fin (n v)) B).symm
              (((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a).1,
                ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b).1),
            (cutEquiv (fun v ↦ Fin (m v)) B).symm
              (((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a).2,
                ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b).2)) := by
      refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
      · rw [padEquiv_symm_fst]
        by_cases hv : v ∈ B
        · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
          rfl
        · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
          rfl
      · rw [padEquiv_symm_snd]
        by_cases hv : v ∈ B
        · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
          rfl
        · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
          rfl
    change padOp hq T ((cutEquiv (fun _ : V ↦ Fin q) B).symm (a, b))
      ((cutEquiv (fun _ : V ↦ Fin q) B).symm (a', b')) = _
    rw [padOp_apply, hcut, hcut]
    have h1 := congrFun (congrFun hT (((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a).1,
      ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b).1))
        (((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a').1,
          ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b').1)
    rw [Matrix.sum_apply] at h1 ⊢
    change T ((cutEquiv (fun v ↦ Fin (n v)) B).symm _) ((cutEquiv (fun v ↦ Fin (n v)) B).symm _) =
      _ at h1
    dsimp only
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : ((cutEquiv (fun v ↦ Fin (m v)) B).symm
        (((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a).2,
          ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b).2) =
        (cutEquiv (fun v ↦ Fin (m v)) B).symm
          (((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a').2,
            ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b').2)) ↔
        ((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a).2 =
            ((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a').2 ∧
          ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b).2 =
            ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b').2 := by
      rw [(cutEquiv (fun v ↦ Fin (m v)) B).symm.injective.eq_iff, Prod.ext_iff]
    rw [if_congr h2 rfl rfl, kroneckerMap_apply, kroneckerMap_apply]
    dsimp only
    rw [padOp_apply, padOp_apply]
    by_cases h3 : ((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a).2 =
      ((padEquiv fun v : {v // v ∈ B} ↦ hq v).symm a').2
    · by_cases h4 : ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b).2 =
        ((padEquiv fun v : {v // v ∉ B} ↦ hq v).symm b').2
      · rw [ite_eq_left ⟨h3, h4⟩, ite_eq_left h3, ite_eq_left h4, mul_one, mul_one, mul_one]
      · rw [ite_eq_right fun h ↦ h4 h.2, ite_eq_right h4, mul_zero, mul_zero, mul_zero]
    · rw [ite_eq_right fun h ↦ h3 h.1, ite_eq_right h3, mul_zero, mul_zero, zero_mul]
  · rw [norm_padOp _ fun v : {v // v ∈ B} ↦ hm v, norm_padOp _ fun v : {v // v ∉ B} ↦ hm v]
    exact hcd i

/-! ### The vector -/

variable [∀ v, NeZero (m v)]

/-- The vector `Φ ⊗ |0⟩`. -/
def padVector (Φ : EuclideanSpace ℂ (∀ v, Fin (n v))) : EuclideanSpace ℂ (V → Fin q) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (padEquiv hq)
    (WithLp.toLp 2 fun p ↦ Φ p.1 * (Pi.single (0 : ∀ v, Fin (m v)) (1 : ℂ) : _ → ℂ) p.2)

theorem padVector_apply (Φ : EuclideanSpace ℂ (∀ v, Fin (n v))) (x : V → Fin q) :
    padVector hq Φ x = if ((padEquiv hq).symm x).2 = 0 then Φ ((padEquiv hq).symm x).1 else 0 := by
  change Φ _ * (Pi.single (0 : ∀ v, Fin (m v)) (1 : ℂ) : _ → ℂ) _ = _
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem norm_padVector (Φ : EuclideanSpace ℂ (∀ v, Fin (n v))) : ‖padVector hq Φ‖ = ‖Φ‖ := by
  rw [padVector, LinearIsometryEquiv.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

/-- The configurations with the idle factors in the state `0`. -/
def padConfig (a : ∀ v, Fin (n v)) (v : V) : Fin q := padSite hq v (a v, 0)

omit [Fintype V] [DecidableEq V] in
theorem padConfig_injective : Function.Injective (padConfig hq) := fun _ _ h ↦ funext fun v ↦
  congrArg Prod.fst ((padSite hq v).injective (congrFun h v))

omit [Fintype V] [DecidableEq V] in
theorem padEquiv_symm_padConfig (a : ∀ v, Fin (n v)) :
    (padEquiv hq).symm (padConfig hq a) = (a, 0) := by
  refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
  · rw [padEquiv_symm_fst, padConfig, Equiv.symm_apply_apply]
  · rw [padEquiv_symm_snd, padConfig, Equiv.symm_apply_apply]
    rfl

omit [Fintype V] [DecidableEq V] in
theorem eq_padConfig_of_snd_eq_zero {x : V → Fin q} (hx : ((padEquiv hq).symm x).2 = 0) :
    x = padConfig hq ((padEquiv hq).symm x).1 :=
  (padEquiv hq).symm.injective (by rw [padEquiv_symm_padConfig, ← hx])

/-- The isometry `a ↦ a ⊗ |0⟩` on the configurations. -/
def padIsometry : Matrix (V → Fin q) (∀ v, Fin (n v)) ℂ :=
  of fun x a ↦ if x = padConfig hq a then 1 else 0

theorem padIsometry_conjTranspose_mul : (padIsometry hq)ᴴ * padIsometry hq = 1 := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, padIsometry, of_apply]
  simp [Matrix.one_apply, (padConfig_injective hq).eq_iff, eq_comm]

/-- **The idle factors do not change the entropies.** -/
theorem regionEntropy_padVector (Φ : EuclideanSpace ℂ (∀ v, Fin (n v))) (A : Finset V) :
    regionEntropy (X := fun _ ↦ Fin q) (padVector hq Φ) A = regionEntropy Φ A := by
  let W := padIsometry fun v : {v // v ∈ A} ↦ hq v
  let W' := padIsometry fun v : {v // v ∉ A} ↦ hq v
  have hW : Wᴴ * W = 1 := padIsometry_conjTranspose_mul _
  have hW' : W'ᴴ * W' = 1 := padIsometry_conjTranspose_mul _
  have hcut : cutMatrix (X := fun _ : V ↦ Fin q) A (padVector hq Φ) =
      W * cutMatrix A Φ * W'ᵀ := by
    ext x y
    rw [cutMatrix_apply, padVector_apply]
    have h1 : (W * cutMatrix A Φ * W'ᵀ) x y = ∑ b, ∑ a,
        (if x = padConfig (fun v : {v // v ∈ A} ↦ hq v) a then (1 : ℂ) else 0) *
          cutMatrix A Φ a b * if y = padConfig (fun v : {v // v ∉ A} ↦ hq v) b then 1 else 0 := by
      simp only [W, W', Matrix.mul_apply, transpose_apply, padIsometry, of_apply, Finset.sum_mul]
    rw [h1]
    by_cases hx : ((padEquiv fun v : {v // v ∈ A} ↦ hq v).symm x).2 = 0
    · by_cases hy : ((padEquiv fun v : {v // v ∉ A} ↦ hq v).symm y).2 = 0
      · obtain ⟨a, rfl⟩ : ∃ a, x = padConfig (fun v : {v // v ∈ A} ↦ hq v) a :=
          ⟨_, eq_padConfig_of_snd_eq_zero _ hx⟩
        obtain ⟨b, rfl⟩ : ∃ b, y = padConfig (fun v : {v // v ∉ A} ↦ hq v) b :=
          ⟨_, eq_padConfig_of_snd_eq_zero _ hy⟩
        have h2 : (cutEquiv (fun _ : V ↦ Fin q) A).symm
            (padConfig (fun v : {v // v ∈ A} ↦ hq v) a,
              padConfig (fun v : {v // v ∉ A} ↦ hq v) b) =
            padConfig hq ((cutEquiv (fun v ↦ Fin (n v)) A).symm (a, b)) := by
          funext v
          by_cases hv : v ∈ A
          · simp only [padConfig, Equiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
            rfl
          · simp only [padConfig, Equiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
            rfl
        rw [h2, padEquiv_symm_padConfig, ite_eq_left rfl]
        rw [Finset.sum_eq_single b, Finset.sum_eq_single a, ite_eq_left rfl, ite_eq_left rfl,
          one_mul, mul_one, cutMatrix_apply]
        · exact fun a' _ ha' ↦ by
            rw [ite_eq_right fun h ↦ ha' (padConfig_injective _ h).symm, zero_mul, zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
        · exact fun b' _ hb' ↦ Finset.sum_eq_zero fun a' _ ↦ by
            rw [ite_eq_right fun h ↦ hb' (padConfig_injective _ h).symm, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · have h3 : ∀ b, y ≠ padConfig (fun v : {v // v ∉ A} ↦ hq v) b :=
          fun b h ↦ hy (by rw [h, padEquiv_symm_padConfig])
        rw [ite_eq_right]
        · simp [h3]
        · exact fun h ↦ hy (funext fun v ↦ by
            have h4 := congrFun h v.val
            rw [padEquiv_symm_snd] at h4 ⊢
            simp only [Equiv.piEquivPiSubtypeProd_symm_apply, v.property, ↓reduceDIte] at h4
            exact h4)
    · have h3 : ∀ a, x ≠ padConfig (fun v : {v // v ∈ A} ↦ hq v) a :=
        fun a h ↦ hx (by rw [h, padEquiv_symm_padConfig])
      rw [ite_eq_right]
      · simp [h3]
      · exact fun h ↦ hx (funext fun v ↦ by
          have h4 := congrFun h v.val
          rw [padEquiv_symm_snd] at h4 ⊢
          simp only [Equiv.piEquivPiSubtypeProd_symm_apply, v.property, ↓reduceDIte] at h4
          exact h4)
  have hW'' : W'ᵀ * W'ᵀᴴ = 1 := by
    have h1 := congrArg transpose hW'
    rw [transpose_mul, transpose_one] at h1
    exact h1
  have hρ : regionState (X := fun _ : V ↦ Fin q) (padVector hq Φ) A =
      W * regionState Φ A * Wᴴ := by
    rw [regionState_eq_cutMatrix_mul_conjTranspose, regionState_eq_cutMatrix_mul_conjTranspose,
      hcut, conjTranspose_mul, conjTranspose_mul]
    calc _ = W * cutMatrix A Φ * (W'ᵀ * W'ᵀᴴ) * ((cutMatrix A Φ)ᴴ * Wᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW'', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [regionEntropy, regionEntropy, ← vonNeumannEntropy_singleKraus_isometry W hW _
    (regionState_isHermitian A Φ)]
  exact vonNeumannEntropy_congr hρ _ _

/-! ### The energy of the idle factors -/

/-- An operator on the idle factors. -/
def idleOp (T : Matrix (∀ v, Fin (m v)) (∀ v, Fin (m v)) ℂ) : Matrix (V → Fin q) (V → Fin q) ℂ :=
  reindex (padEquiv hq) (padEquiv hq) ((1 : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) ⊗ₖ T)

omit [DecidableEq V] [∀ v, NeZero (m v)] in
theorem idleOp_apply (T : Matrix (∀ v, Fin (m v)) (∀ v, Fin (m v)) ℂ) (x y : V → Fin q) :
    idleOp hq T x y = (if ((padEquiv hq).symm x).1 = ((padEquiv hq).symm y).1 then 1 else 0) *
      T ((padEquiv hq).symm x).2 ((padEquiv hq).symm y).2 := by
  rw [idleOp, reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]

omit [∀ v, NeZero (m v)] in
theorem idleOp_mem {T : Matrix (∀ v, Fin (m v)) (∀ v, Fin (m v)) ℂ} {D : Finset V}
    (hT : T ∈ supportedOperators (fun v ↦ Fin (m v)) D) :
    idleOp hq T ∈ supportedOperators (fun _ : V ↦ Fin q) D := by
  rw [mem_supportedOperators_iff] at hT ⊢
  refine ⟨fun x y ⟨v, hv, hne⟩ ↦ ?_, fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
  · rw [idleOp_apply]
    by_cases h : ((padEquiv hq).symm x).2 v = ((padEquiv hq).symm y).2 v
    · rw [ite_eq_right fun h' ↦ hne ((eq_iff_padEquiv_symm hq).2 ⟨congrFun h' v, h⟩), zero_mul]
    · rw [hT.1 _ _ ⟨v, hv, h⟩, mul_zero]
  · have e1 := fun v hv ↦ (eq_iff_padEquiv_symm hq).1 (h1 v hv)
    have e2 := fun v hv ↦ (eq_iff_padEquiv_symm hq).1 (h2 v hv)
    have e3 := fun v hv ↦ (eq_iff_padEquiv_symm hq).1 (h3 v hv)
    have e4 := fun v hv ↦ (eq_iff_padEquiv_symm hq).1 (h4 v hv)
    rw [idleOp_apply, idleOp_apply, hT.2 _ _ _ _ (fun v hv ↦ (e1 v hv).2) (fun v hv ↦ (e2 v hv).2)
      (fun v hv ↦ (e3 v hv).2) fun v hv ↦ (e4 v hv).2]
    congr 1
    refine if_congr ⟨fun h ↦ funext fun v ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩ rfl rfl
    · by_cases hv : v ∈ D
      · rw [← (e1 v hv).1, ← (e2 v hv).1, h]
      · exact (e4 v hv).1
    · by_cases hv : v ∈ D
      · rw [(e1 v hv).1, (e2 v hv).1, h]
      · exact (e3 v hv).1

omit [DecidableEq V] [∀ v, NeZero (m v)] in
theorem isHermitian_idleOp {T : Matrix (∀ v, Fin (m v)) (∀ v, Fin (m v)) ℂ} (hT : T.IsHermitian) :
    (idleOp hq T).IsHermitian := by
  refine IsHermitian.reindex ?_ _
  rw [IsHermitian, conjTranspose_kronecker, hT.eq, conjTranspose_one]

end General

/-! ### Interactions of finite range -/

section Plane

variable {Λ : Finset (ℤ × ℤ)} {R : ℕ} {n m : ↥Λ → ℕ} {q : ℕ} (hq : ∀ v, n v * m v = q)
  [∀ v, NeZero (m v)]
  (h : Interaction (fun v ↦ Fin (n v)) fun X : AdmissibleSupport Λ R ↦ X.val) (Δ : ℝ)

/-- The energy `Δ` of the states other than `0` of the idle factor at `v`. -/
def idleEnergy (v : ↥Λ) : Matrix (∀ v, Fin (m v)) (∀ v, Fin (m v)) ℂ :=
  (Δ : ℂ) • placeAt v (siteBasisPenalty (0 : Fin (m v)))

open Classical in
/-- **The interaction with idle factors**: the terms `T ⊗ 1`, and an energy `Δ` of the states other
than `0` of every idle factor. -/
def padInteraction : PlaneInteraction Λ q R where
  term X := padOp hq (h.term X) + ∑ v with {v} = X.val, idleOp hq (idleEnergy Δ v)
  mem X := add_mem (padOp_mem hq (h.mem X)) (sum_mem fun v hv ↦ by
    rw [← (Finset.mem_filter.1 hv).2]
    exact idleOp_mem hq ((supportedOperators _ _).smul_mem (placeAt_mem_supportedOperators _ _) _))

theorem hamiltonian_padInteraction : (padInteraction hq h Δ).hamiltonian =
    reindex (padEquiv hq) (padEquiv hq)
      (h.hamiltonian ⊗ₖ (1 : Matrix (∀ v, Fin (m v)) (∀ v, Fin (m v)) ℂ) +
        (1 : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) ⊗ₖ
          ((Δ : ℂ) • productBasisPenalty (0 : ∀ v, Fin (m v)))) := by
  classical
  have h1 : ∑ X : AdmissibleSupport Λ R, ∑ v with {v} = X.val, idleOp hq (idleEnergy (m := m) Δ v) =
      ∑ v, idleOp hq (idleEnergy Δ v) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun v ↦ (⟨{v}, isAdmissibleSupport_singleton Λ R v⟩ : AdmissibleSupport Λ R))
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
  change ∑ X, (padOp hq (h.term X) + ∑ v with {v} = X.val, idleOp hq (idleEnergy Δ v)) = _
  rw [Finset.sum_add_distrib, h1]
  ext x y
  simp only [Matrix.add_apply, Matrix.sum_apply, reindex_apply, submatrix_apply, padOp_apply,
    idleOp_apply, kroneckerMap_apply, Matrix.one_apply]
  congr 1
  · rw [Interaction.hamiltonian, Matrix.sum_apply, Finset.sum_mul]
  · rw [← Finset.mul_sum, productBasisPenalty, Matrix.smul_apply, Matrix.sum_apply, Finset.smul_sum]
    rfl

theorem isHermitian_idleTotal :
    ((Δ : ℂ) • productBasisPenalty (0 : ∀ v, Fin (m v))).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, (isHermitian_productBasisPenalty _).eq, Complex.star_def,
    Complex.conj_ofReal]

variable {h Δ}

/-- **The gap with idle factors.** -/
theorem isGapped_padInteraction (hh : ∀ X, (h.term X).IsHermitian) (hΔ : 0 < Δ) {E : ℝ}
    (hgap : IsGapped h.hamiltonian E Δ) : IsGapped (padInteraction hq h Δ).hamiltonian E Δ := by
  have h1 : IsGapped ((Δ : ℂ) • productBasisPenalty (0 : ∀ v, Fin (m v))) 0 Δ := by
    simpa using (isGapped_productBasisPenalty (0 : ∀ v, Fin (m v))).smul hΔ
  rw [hamiltonian_padInteraction, isGapped_reindex_iff]
  simpa using hgap.kronecker_add (Interaction.isHermitian_hamiltonian hh)
    (isHermitian_idleTotal Δ) h1 (Or.inl hΔ.le)

/-- **The ground state with idle factors.** -/
theorem groundSpace_padInteraction (hh : ∀ X, (h.term X).IsHermitian) (hΔ : 0 < Δ) {E : ℝ}
    (hgap : IsGapped h.hamiltonian E Δ) {Φ : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hspan : groundSpace h.hamiltonian E = Submodule.span ℂ {Φ}) :
    groundSpace (padInteraction hq h Δ).hamiltonian E = Submodule.span ℂ {padVector hq Φ} := by
  have h1 : IsGapped ((Δ : ℂ) • productBasisPenalty (0 : ∀ v, Fin (m v))) 0 Δ := by
    simpa using (isGapped_productBasisPenalty (0 : ∀ v, Fin (m v))).smul hΔ
  have h2 : groundSpace ((Δ : ℂ) • productBasisPenalty (0 : ∀ v, Fin (m v))) 0 =
      Submodule.span ℂ {WithLp.toLp 2 (Pi.single (0 : ∀ v, Fin (m v)) (1 : ℂ))} := by
    have h3 := groundSpace_smul hΔ.ne' (productBasisPenalty (0 : ∀ v, Fin (m v))) 0
    rw [mul_zero] at h3
    rw [h3, groundSpace_productBasisPenalty]
  have h4 := groundSpace_kronecker_add_eq_span (Interaction.isHermitian_hamiltonian hh)
    (isHermitian_idleTotal Δ) hgap h1 hΔ.le hΔ.le hspan h2
  rw [add_zero] at h4
  rw [hamiltonian_padInteraction]
  exact groundSpace_reindex_eq_span _ h4

/-- **The terms with idle factors have product terms with the same numbers.** -/
theorem hasProductTerms_padInteraction {J : ℝ} {N : ℕ}
    (hh : HasProductTerms h.term (fun X ↦ X.val) J N) :
    HasProductTerms (n := fun _ : ↥Λ ↦ q) (padInteraction hq h Δ).term (fun X ↦ X.val) J N := by
  classical
  have hm : ∀ v, 0 < m v := fun v ↦ NeZero.pos (m v)
  -- a term that crosses a cut acts on two sites, so that it has no energy of an idle factor
  have hcross : ∀ B, ∀ X ∈ crossingTerms (fun X : AdmissibleSupport Λ R ↦ X.val) B,
      (padInteraction hq h Δ).term X = padOp hq (h.term X) := fun B X hX ↦ by
    obtain ⟨⟨y, hy, hyB⟩, z, hz, hzB⟩ := mem_crossingTerms.1 hX
    simp only [padInteraction]
    rw [Finset.sum_eq_zero, add_zero]
    intro v hv
    have h1 := (Finset.mem_filter.1 hv).2
    rw [← h1, Finset.mem_singleton] at hy hz
    exact absurd (hz.trans hy.symm ▸ hyB) hzB
  refine ⟨(padInteraction hq h Δ).mem, fun X ↦ ?_, hh.pos, hh.one_le, fun B X hX ↦ ?_,
    fun B X hX ↦ ?_⟩
  · refine (isHermitian_padOp hq (hh.isHermitian X)).add ?_
    rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun v _ ↦ (isHermitian_idleOp hq ?_).eq
    rw [IsHermitian, idleEnergy, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      ← placeAt_conjTranspose, (siteBasisPenalty_posSemidef _).isHermitian.eq]
  · rw [hcross B X hX, norm_padOp hq hm]
    exact hh.norm_le B X hX
  · rw [hcross B X hX]
    exact hasProductDecomposition_padOp hq hm (hh.decomposition B X hX)

end Plane

end ProductTerms

end LGT

end
