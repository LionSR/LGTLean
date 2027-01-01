/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionLocality
import LGTLean.Models.YangMills.MatterSitesSymmetry
import LGTLean.Reduction.EnergyParts

/-!
# The Gauss law on one link and its two ends

Let `ψ` be a gauge-invariant function on the configurations of a finite lattice with matter, and
consider the configurations that agree with a given one, `ζ`, except for the state `k` of one link
`e = (v, w)` and the states `S`, `S'` of the matter at its ends. If the other links at `v` and `w`
have no flux in `ζ`, then the gauge transformations at `v` and `w` act on these three factors only,
and `ψ` is invariant there (`LGT.YangMills.MatterSites.hasSum_slice`). In terms of the matrix of
functions

`X(U)_{S S'} = Σ_k ψ(k, S, S') b_k(U)`

on the group (`LGT.YangMills.MatterSites.sliceMatrix`) this says
`X(U) = Γ(h) X(h⁻¹ U h') Γ'(h')ᵀ`, with the matrices `Γ`, `Γ'` of the matter at `v` and `w`
(`LGT.YangMills.MatterSites.sliceMatrix_eq`). So `X(U) = Γ(U) X(1)`: the state of the link is
determined by the invariant matrix `X(1)`.
-/

open Matrix ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {o : κ}

variable (Λ) in
/-- The configuration `ζ` with the state `q.1` of the link `e` and the states `q.2` of the matter at
its ends. -/
def sliceConfig (ζ : E ⊕ V → κ × m) (e : E) (q : κ × m × m) : E ⊕ V → κ × m
  | .inl e' => if e' = e then (q.1, (ζ (.inl e')).2) else ζ (.inl e')
  | .inr v => if v = Λ.src e then ((ζ (.inr v)).1, q.2.1) else
      if v = Λ.dst e then ((ζ (.inr v)).1, q.2.2) else ζ (.inr v)

theorem sliceConfig_injective {e : E} (hne : Λ.src e ≠ Λ.dst e) (ζ : E ⊕ V → κ × m) :
    Function.Injective (sliceConfig Λ ζ e) := fun q q' h ↦ by
  have h1 := congrFun h (.inl e)
  have h2 := congrFun h (.inr (Λ.src e))
  have h3 := congrFun h (.inr (Λ.dst e))
  simp only [sliceConfig, ite_true, ite_eq_right hne.symm, Prod.mk.injEq, and_true, true_and]
    at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- A configuration that agrees with `ζ` outside a link and its ends, and in the idle factors. -/
theorem exists_eq_sliceConfig {e : E} (hne : Λ.src e ≠ Λ.dst e) {x ζ : E ⊕ V → κ × m}
    (h1 : ∀ e' ≠ e, x (.inl e') = ζ (.inl e')) (h2 : (x (.inl e)).2 = (ζ (.inl e)).2)
    (h3 : ∀ v, v ≠ Λ.src e → v ≠ Λ.dst e → x (.inr v) = ζ (.inr v))
    (h4 : ∀ v, (x (.inr v)).1 = (ζ (.inr v)).1) :
    x = sliceConfig Λ ζ e ((x (.inl e)).1, (x (.inr (Λ.src e))).2, (x (.inr (Λ.dst e))).2) := by
  funext s
  rcases s with e' | v
  · by_cases h : e' = e
    · subst h
      simp only [sliceConfig, ite_true]
      exact Prod.ext rfl h2
    · simp only [sliceConfig, ite_eq_right h]
      exact h1 e' h
  · by_cases hv : v = Λ.src e
    · subst hv
      simp only [sliceConfig, ite_true]
      exact Prod.ext (h4 _) rfl
    · by_cases hv' : v = Λ.dst e
      · subst hv'
        simp only [sliceConfig, ite_true, ite_eq_right hne.symm]
        exact Prod.ext (h4 _) rfl
      · simp only [sliceConfig, ite_eq_right hv, ite_eq_right hv']
        exact h3 v hv hv'

variable [Fintype V] [Fintype E]

section Slice

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v)) (ho : ∃ c, b o = algebraMap ℂ (Space D) c)

include hl hr ho in
omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The translations do not lead from or to the state without flux. -/
theorem repr_translate_vacuum (g h : G) (k : κ) :
    b.repr (leftHom D g (rightHom D h (b k))) o = b.repr (b k) o := by
  classical
  have h0 : ∀ g h, leftHom D g (rightHom D h (b o)) = b o := fun g h ↦ by
    obtain ⟨c, hc⟩ := ho
    rw [hc]
    exact Subtype.ext (funext fun _ ↦ rfl)
  have h1 : IsAdjoint b (leftHom D g * rightHom D h) (leftHom D g⁻¹ * rightHom D h⁻¹) := by
    have h2 := (hl g).mul (hr h)
    rwa [← (commute_leftHom_rightHom g⁻¹ h⁻¹).eq] at h2
  have h2 := isAdjoint_iff.1 h1 k o
  change star (b.repr (leftHom D g (rightHom D h (b k))) o) =
    b.repr (leftHom D g⁻¹ (rightHom D h⁻¹ (b o))) k at h2
  rw [h0, Module.Basis.repr_self] at h2
  have h3 := congrArg star h2
  rw [star_star] at h3
  rw [h3, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : k = o
  · rw [ite_eq_left h, ite_eq_left h.symm, star_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

include hl hr hM ho

/-- **The Gauss law on one link and its ends.** Let `ψ` be fixed by the gauge transformations, and
let `h` and `h'` be transformations at the two ends of `e`, and let the other links at an end have
no flux in `ζ` unless the transformation there is `1`. Then the values of `ψ` on the
configurations `LGT.YangMills.MatterSites.sliceConfig` are invariant under `h` and `h'`. -/
theorem hasSum_slice {ψ : ConfigL2 (E ⊕ V) (κ × m)} (hψ : ∀ g, gaugeL2 b bm Λ matter g ψ = ψ)
    {e : E} (hne : Λ.src e ≠ Λ.dst e) {ζ : E ⊕ V → κ × m}
    {h h' : G} (hζ : ∀ e' ≠ e, (Λ.src e' = Λ.src e ∨ Λ.dst e' = Λ.src e) →
      h = 1 ∨ (ζ (.inl e')).1 = o)
    (hζ' : ∀ e' ≠ e, (Λ.src e' = Λ.dst e ∨ Λ.dst e' = Λ.dst e) →
      h' = 1 ∨ (ζ (.inl e')).1 = o) (q : κ × m × m) :
    HasSum (fun q' : κ × m × m ↦ ψ (sliceConfig Λ ζ e q') *
      (b.repr (leftHom D h (rightHom D h' (b q'.1))) q.1 *
        (bm.repr (((matter (Λ.src e)).charge h).val (bm q'.2.1)) q.2.1 *
          bm.repr (((matter (Λ.dst e)).charge h').val (bm q'.2.2)) q.2.2)))
      (ψ (sliceConfig Λ ζ e q)) := by
  classical
  let g : V → G := fun v ↦ if v = Λ.src e then h else if v = Λ.dst e then h' else 1
  have hg1 : g (Λ.src e) = h := ite_eq_left rfl
  have hg2 : g (Λ.dst e) = h' := by simp only [g, ite_eq_right hne.symm, ite_true]
  have hg3 : ∀ v, v ≠ Λ.src e → v ≠ Λ.dst e → g v = 1 := fun v h1 h2 ↦ by
    simp only [g, ite_eq_right h1, ite_eq_right h2]
  have h1 := hasSum_apply_ketL2 (gaugeL2 b bm Λ matter g) ψ (sliceConfig Λ ζ e q)
  rw [hψ] at h1
  -- the matrix elements are products over the sites
  have h2 : ∀ x y, gaugeL2 b bm Λ matter g (ketL2 y) x =
      (∏ e', b.repr (leftHom D (g (Λ.src e')) (rightHom D (g (Λ.dst e')) (b (y (.inl e')).1)))
          (x (.inl e')).1 * bm.repr (bm (y (.inl e')).2) (x (.inl e')).2) *
        ∏ v, b.repr (b (y (.inr v)).1) (x (.inr v)).1 *
          bm.repr (((matter v).charge (g v)).val (bm (y (.inr v)).2)) (x (.inr v)).2 :=
    fun x y ↦ by
      rw [gaugeL2, extendL2_ketL2_apply (isL2Bounded_gauge hl hr hM g), isSiteProduct_gauge g x y,
        Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun e' _ ↦ ?_
        rw [Module.Basis.tensorProduct_apply']
        change (b.tensorProduct bm).repr (_ ⊗ₜ[ℂ] _) _ = _
        rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
        rfl
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [Module.Basis.tensorProduct_apply']
        change (b.tensorProduct bm).repr (_ ⊗ₜ[ℂ] _) _ = _
        rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
        rfl
  have hδ : ∀ {k k' : κ}, b.repr (b k) k' = if k = k' then 1 else 0 := fun {k k'} ↦ by
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have hδ' : ∀ {k k' : m}, bm.repr (bm k) k' = if k = k' then 1 else 0 := fun {k k'} ↦ by
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  -- the other links
  have hlink : ∀ e' ≠ e, ∀ y : κ × m,
      b.repr (leftHom D (g (Λ.src e')) (rightHom D (g (Λ.dst e')) (b y.1))) (ζ (.inl e')).1 *
        bm.repr (bm y.2) (ζ (.inl e')).2 = if y = ζ (.inl e') then 1 else 0 := fun e' he' y ↦ by
    have h3 : b.repr (leftHom D (g (Λ.src e')) (rightHom D (g (Λ.dst e')) (b y.1)))
        (ζ (.inl e')).1 = b.repr (b y.1) (ζ (.inl e')).1 := by
      by_cases h4 : (ζ (.inl e')).1 = o
      · rw [h4]
        exact repr_translate_vacuum hl hr ho _ _ _
      · have h5 : ∀ v, Λ.src e' = v ∨ Λ.dst e' = v → g v = 1 := fun v hv ↦ by
          by_cases h6 : v = Λ.src e
          · rw [h6] at hv ⊢
            exact hg1.trans ((hζ e' he' hv).resolve_right h4)
          · by_cases h7 : v = Λ.dst e
            · rw [h7] at hv ⊢
              exact hg2.trans ((hζ' e' he' hv).resolve_right h4)
            · exact hg3 v h6 h7
        rw [h5 _ (.inl rfl), h5 _ (.inr rfl), map_one, map_one]
        rfl
    rw [h3, hδ, hδ']
    by_cases h5 : y = ζ (.inl e')
    · rw [h5]; simp
    · rw [ite_eq_right h5]
      by_cases h6 : y.1 = (ζ (.inl e')).1
      · rw [ite_eq_right fun h7 ↦ h5 (Prod.ext h6 h7), mul_zero]
      · rw [ite_eq_right h6, zero_mul]
  have hvert : ∀ v, v ≠ Λ.src e → v ≠ Λ.dst e → ∀ y : κ × m, b.repr (b y.1) (ζ (.inr v)).1 *
      bm.repr (((matter v).charge (g v)).val (bm y.2)) (ζ (.inr v)).2 =
        if y = ζ (.inr v) then 1 else 0 := fun v hv hv' y ↦ by
    rw [hg3 v hv hv', map_one, Units.val_one, one_apply_eq_self, hδ, hδ']
    by_cases h5 : y = ζ (.inr v)
    · rw [h5]; simp
    · rw [ite_eq_right h5]
      by_cases h6 : y.1 = (ζ (.inr v)).1
      · rw [ite_eq_right fun h7 ↦ h5 (Prod.ext h6 h7), mul_zero]
      · rw [ite_eq_right h6, zero_mul]
  refine ((sliceConfig_injective hne ζ).hasSum_iff (fun y hy ↦ ?_)).2 h1 |>.congr_fun
    fun q' ↦ ?_
  · -- configurations that differ from `ζ` elsewhere
    by_contra h0
    have h3 := right_ne_zero_of_mul h0
    rw [h2] at h3
    have h4 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h3)
    have h5 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h3)
    refine hy ⟨_, (exists_eq_sliceConfig hne (fun e' he' ↦ ?_) ?_ (fun v hv hv' ↦ ?_)
      fun v ↦ ?_).symm⟩
    · have h6 := h4 e' (Finset.mem_univ _)
      simp only [sliceConfig, ite_eq_right he'] at h6
      rw [hlink e' he'] at h6
      exact by_contra fun h7 ↦ h6 (ite_eq_right h7)
    · have h6 := right_ne_zero_of_mul (h4 e (Finset.mem_univ _))
      simp only [sliceConfig, ite_true] at h6
      rw [hδ'] at h6
      exact by_contra fun h7 ↦ h6 (ite_eq_right h7)
    · have h6 := h5 v (Finset.mem_univ _)
      simp only [sliceConfig, ite_eq_right hv, ite_eq_right hv'] at h6
      rw [hvert v hv hv'] at h6
      exact by_contra fun h7 ↦ h6 (ite_eq_right h7)
    · have h6 := left_ne_zero_of_mul (h5 v (Finset.mem_univ _))
      have h7 : (sliceConfig Λ ζ e q (.inr v)).1 = (ζ (.inr v)).1 := by
        simp only [sliceConfig]
        split_ifs <;> rfl
      rw [h7, hδ] at h6
      exact by_contra fun h7 ↦ h6 (ite_eq_right h7)
  · -- the three factors
    change _ = ψ (sliceConfig Λ ζ e q') * _
    rw [h2, Fintype.prod_eq_single e fun e' he' ↦ ?_,
      Fintype.prod_eq_mul (Λ.src e) (Λ.dst e) hne fun v hv ↦ ?_]
    · simp only [sliceConfig, ite_true, ite_eq_right hne.symm, hg1, hg2, hδ, hδ', one_mul, mul_one]
    · simp only [sliceConfig, ite_eq_right hv.1, ite_eq_right hv.2]
      rw [hvert v hv.1 hv.2, ite_eq_left rfl]
    · simp only [sliceConfig, ite_eq_right he']
      rw [hlink e' he', ite_eq_left rfl]

/-! ### The matrix of functions on the link -/

variable (b Λ) in
/-- **The matrix of functions on a link**: `X(U)_{S S'} = Σ_k ψ(k, S, S') b_k(U)`. -/
def sliceMatrix (ψ : ConfigL2 (E ⊕ V) (κ × m)) (ζ : E ⊕ V → κ × m) (e : E) (K : Finset κ) (U : G) :
    Matrix m m ℂ :=
  Matrix.of fun S S' ↦ ∑ k ∈ K, ψ (sliceConfig Λ ζ e (k, S, S')) * (b k).val U

/-- The matrix of the charge of the matter at a vertex. -/
def chargeMatrix (bm : Module.Basis m ℂ Mm) (Q : Matter D (Module.End ℂ Mm)) (h : G) :
    Matrix m m ℂ :=
  Matrix.of fun S S₁ ↦ bm.repr ((Q.charge h).val (bm S₁)) S

omit [Fintype V] [Fintype E] hl hr hM ho in
theorem sliceMatrix_mono {ψ : ConfigL2 (E ⊕ V) (κ × m)} {ζ : E ⊕ V → κ × m} {e : E}
    {K K' : Finset κ} (hK : ∀ k ∉ K, ∀ S S', ψ (sliceConfig Λ ζ e (k, S, S')) = 0) (hKK : K ⊆ K')
    (U : G) : sliceMatrix b Λ ψ ζ e K' U = sliceMatrix b Λ ψ ζ e K U := by
  ext S S'
  exact (Finset.sum_subset hKK fun k _ hk ↦ by rw [hK k hk, zero_mul]).symm

/-- **The Gauss law for the matrix of functions on a link.** The hypotheses are those of
`LGT.YangMills.MatterSites.hasSum_slice`; `K` contains the states of the link that occur. -/
theorem sliceMatrix_eq [Fintype m] {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ∀ g, gaugeL2 b bm Λ matter g ψ = ψ) {e : E} (hne : Λ.src e ≠ Λ.dst e)
    {ζ : E ⊕ V → κ × m} {h h' : G} (hζ : ∀ e' ≠ e, (Λ.src e' = Λ.src e ∨ Λ.dst e' = Λ.src e) →
      h = 1 ∨ (ζ (.inl e')).1 = o)
    (hζ' : ∀ e' ≠ e, (Λ.src e' = Λ.dst e ∨ Λ.dst e' = Λ.dst e) →
      h' = 1 ∨ (ζ (.inl e')).1 = o) {K : Finset κ}
    (hK : ∀ k ∉ K, ∀ S S', ψ (sliceConfig Λ ζ e (k, S, S')) = 0) (U : G) :
    sliceMatrix b Λ ψ ζ e K U = chargeMatrix bm (matter (Λ.src e)) h *
      sliceMatrix b Λ ψ ζ e K (h⁻¹ * U * h') * (chargeMatrix bm (matter (Λ.dst e)) h')ᵀ := by
  classical
  set f : κ → Space D := fun k ↦ leftHom D h (rightHom D h' (b k)) with hf
  set K' := K ∪ K.biUnion fun k ↦ (b.repr (f k)).support with hK'
  have hKK : K ⊆ K' := Finset.subset_union_left
  -- the functions on the link
  have h1 : ∀ k ∈ K, ∑ l ∈ K', b.repr (f k) l * (b l).val U = (b k).val (h⁻¹ * U * h') :=
    fun k hk ↦ by
      have h2 : (b.repr (f k)).support ⊆ K' := (Finset.subset_biUnion_of_mem
        (fun k ↦ (b.repr (f k)).support) hk).trans Finset.subset_union_right
      have h3 := congrArg (fun g : Space D ↦ g.val U) (b.linearCombination_repr (f k))
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h2 (fun l z ↦ z • b l)
        fun _ _ ↦ zero_smul _ _] at h3
      have h4 : (∑ l ∈ K', b.repr (f k) l • b l : Space D).val U =
          ∑ l ∈ K', b.repr (f k) l * (b l).val U := by
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        rfl
      rw [← h4]
      exact h3
  have hsum : ∀ q, ψ (sliceConfig Λ ζ e q) = ∑ q' ∈ K ×ˢ (Finset.univ : Finset (m × m)),
      ψ (sliceConfig Λ ζ e q') * (b.repr (f q'.1) q.1 *
        (chargeMatrix bm (matter (Λ.src e)) h q.2.1 q'.2.1 *
          chargeMatrix bm (matter (Λ.dst e)) h' q.2.2 q'.2.2)) := fun q ↦ by
    refine (hasSum_slice hl hr hM ho hψ hne hζ hζ' q).unique (hasSum_sum_of_ne_finset_zero ?_)
    intro q' hq'
    rw [show q' = (q'.1, q'.2.1, q'.2.2) from rfl, hK q'.1 (fun h ↦ hq' (by simp [h])), zero_mul]
  rw [← sliceMatrix_mono hK hKK]
  ext S S'
  have h5 : (chargeMatrix bm (matter (Λ.src e)) h * sliceMatrix b Λ ψ ζ e K (h⁻¹ * U * h') *
      (chargeMatrix bm (matter (Λ.dst e)) h')ᵀ) S S' =
      ∑ q' ∈ K ×ˢ (Finset.univ : Finset (m × m)), ψ (sliceConfig Λ ζ e q') *
        ((b q'.1).val (h⁻¹ * U * h') * (chargeMatrix bm (matter (Λ.src e)) h S q'.2.1 *
          chargeMatrix bm (matter (Λ.dst e)) h' S' q'.2.2)) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sliceMatrix, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_product]
    simp only [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun S₁ _ ↦
        Finset.sum_congr rfl fun S₂ _ ↦ by ring)))
  rw [h5]
  refine (Finset.sum_congr rfl fun l _ ↦ congrArg (· * (b l).val U) (hsum (l, S, S'))).trans ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' hq' ↦ ?_
  rw [← h1 q'.1 (Finset.mem_product.1 hq').1, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] hl hr hM ho in
theorem chargeMatrix_one [DecidableEq m] (Q : Matter D (Module.End ℂ Mm)) :
    chargeMatrix bm Q 1 = 1 := by
  ext S S₁
  rw [chargeMatrix, Matrix.of_apply, map_one, Units.val_one, one_apply_eq_self,
    Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]

omit [Fintype V] [Fintype E] hl hr hM in
/-- If an element of the matrix does not depend on `U`, there is no flux on the link. -/
theorem eq_zero_of_sliceMatrix_const {ψ : ConfigL2 (E ⊕ V) (κ × m)} {e : E}
    {ζ : E ⊕ V → κ × m} {K : Finset κ}
    (hK : ∀ k ∉ K, ∀ S S', ψ (sliceConfig Λ ζ e (k, S, S')) = 0) {S S' : m} {z : ℂ}
    (hz : ∀ U, sliceMatrix b Λ ψ ζ e K U S S' = z) {k₀ : κ} (hk₀ : k₀ ≠ o) :
    ψ (sliceConfig Λ ζ e (k₀, S, S')) = 0 := by
  classical
  by_cases hk : k₀ ∈ K
  swap
  · exact hK k₀ hk S S'
  obtain ⟨c, hc⟩ := ho
  have hc0 : c ≠ 0 := fun h ↦ b.ne_zero o (by rw [hc, h, map_zero])
  have h1 : (∑ k ∈ K, ψ (sliceConfig Λ ζ e (k, S, S')) • b k : Space D) = (z / c) • b o := by
    refine Subtype.ext (funext fun U ↦ ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, hc]
    refine (hz U).trans ?_
    change z = z / c * c
    field_simp
  have hb : ∀ k, b.coord k₀ (b k) = if k = k₀ then 1 else 0 := fun k ↦ by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have h2 := congrArg (b.coord k₀) h1
  rw [map_sum, map_smul, hb, ite_eq_right (Ne.symm hk₀), smul_zero,
    Finset.sum_eq_single k₀ (fun k _ h ↦ by rw [map_smul, hb, ite_eq_right h, smul_zero])
      fun h ↦ absurd hk h, map_smul, hb, ite_eq_left rfl, smul_eq_mul, mul_one] at h2
  exact h2

/-- **No flux ends at a neutral vertex**, at the beginning of a link: let the matter at the vertex
be in a state that the charge preserves, and let the other links there have no flux. -/
theorem apply_eq_zero_of_neutral_src [Fintype m] [DecidableEq m] {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ∀ g, gaugeL2 b bm Λ matter g ψ = ψ) {e : E} (hne : Λ.src e ≠ Λ.dst e)
    {ζ : E ⊕ V → κ × m} (hζ : ∀ e' ≠ e, (Λ.src e' = Λ.src e ∨ Λ.dst e' = Λ.src e) →
      (ζ (.inl e')).1 = o) {K : Finset κ}
    (hK : ∀ k ∉ K, ∀ S S', ψ (sliceConfig Λ ζ e (k, S, S')) = 0) {S : m}
    (hS : ∀ h S₁, chargeMatrix bm (matter (Λ.src e)) h S S₁ = (1 : Matrix m m ℂ) S S₁) (S' : m)
    {k₀ : κ} (hk₀ : k₀ ≠ o) : ψ (sliceConfig Λ ζ e (k₀, S, S')) = 0 := by
  refine eq_zero_of_sliceMatrix_const ho hK (z := sliceMatrix b Λ ψ ζ e K 1 S S') (fun U ↦ ?_) hk₀
  have h1 := sliceMatrix_eq hl hr hM ho hψ hne (h := U) (h' := 1)
    (fun e' h1 h2 ↦ .inr (hζ e' h1 h2)) (fun _ _ _ ↦ .inl rfl) hK U
  rw [inv_mul_cancel, one_mul, chargeMatrix_one, Matrix.transpose_one, mul_one] at h1
  rw [h1, Matrix.mul_apply]
  simp only [hS]
  rw [Finset.sum_eq_single S (fun S₁ _ h ↦ by rw [Matrix.one_apply_ne h.symm, zero_mul])
    fun h ↦ absurd (Finset.mem_univ _) h, Matrix.one_apply_eq, one_mul]

/-- **No flux ends at a neutral vertex**, at the end of a link. -/
theorem apply_eq_zero_of_neutral_dst [Fintype m] [DecidableEq m] {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ∀ g, gaugeL2 b bm Λ matter g ψ = ψ) {e : E} (hne : Λ.src e ≠ Λ.dst e)
    {ζ : E ⊕ V → κ × m} (hζ : ∀ e' ≠ e, (Λ.src e' = Λ.dst e ∨ Λ.dst e' = Λ.dst e) →
      (ζ (.inl e')).1 = o) {K : Finset κ}
    (hK : ∀ k ∉ K, ∀ S S', ψ (sliceConfig Λ ζ e (k, S, S')) = 0) {S' : m}
    (hS : ∀ h S₁, chargeMatrix bm (matter (Λ.dst e)) h S' S₁ = (1 : Matrix m m ℂ) S' S₁) (S : m)
    {k₀ : κ} (hk₀ : k₀ ≠ o) : ψ (sliceConfig Λ ζ e (k₀, S, S')) = 0 := by
  refine eq_zero_of_sliceMatrix_const ho hK (z := sliceMatrix b Λ ψ ζ e K 1 S S') (fun U ↦ ?_) hk₀
  have h1 := sliceMatrix_eq hl hr hM ho hψ hne (h := 1) (h' := U⁻¹)
    (fun _ _ _ ↦ .inl rfl) (fun e' h1 h2 ↦ .inr (hζ e' h1 h2)) hK U
  rw [inv_one, one_mul, mul_inv_cancel, chargeMatrix_one, one_mul] at h1
  rw [h1, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hS]
  rw [Finset.sum_eq_single S' (fun S₁ _ h ↦ by rw [Matrix.one_apply_ne h.symm, mul_zero])
    fun h ↦ absurd (Finset.mem_univ _) h, Matrix.one_apply_eq, mul_one]

end Slice

end MatterSites

end YangMills

end LGT

end
