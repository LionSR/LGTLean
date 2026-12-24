/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.MPOGauging.Subgroup

/-!
# The residual symmetry after gauging a normal subgroup

Garre-Rubio and Kull gauge a normal subgroup `N` of the group `G` of a non-anomalous symmetry by
matrix product operators `U_g = O_{T_g}` (arXiv:2209.07355v2, lines 1015–1083). The gauged states
keep a global symmetry `G/N`, represented on the matter and the gauge field `⊕_{n ∈ N} ℂ^{χ_n}` by
the operators `Û_g` of `eq:defUhat`: on every edge the leg `g` coming from the site on its left
is fused with the incoming state of the block `n` by `W_{g,n}`, and the result is split by
`W⁻¹_{gng⁻¹,g}` into the outgoing state, in the block `g n g⁻¹`, and the leg `g` of the next site.
This file defines `Û_g` by this formula (`LGT.MPOGauging.residualOp`) and proves

* `Û_g Û_h = Û_{gh}` (`eq:Uhatgrouprop`, `LGT.MPOGauging.residualOp_mul`),
* `Û_g 𝒢_N = 𝒢_N U_g` (`eq:UhatGNprop`, `LGT.MPOGauging.residualOp_mul_gaugingMap`),
* `𝒢_N U_{g'} = Û_g Π_i û^{[i]}_{n_i} 𝒢_N` for `g' ∈ g N` (lines 1080–1083,
  `LGT.MPOGauging.residualOp_mul_localOps_mul_gaugingMap`).

## The proof

The source manipulates the diagrams of `eq:defUhat`. Here the two relations are read off from the
local operators of the whole group. On the edge, `W⁻¹_{x,g} W_{g,y}` is the product
`L_g^b R_g^{b'}` of the edge factors of `û_g`, so on the gauge field of `G` the formula of
`eq:defUhat` is the product `Π_i û^{[i]}_g` (`LGT.MPOGauging.list_prod_placeOp_localOp_apply`).
Because `N` is normal, this product preserves the states whose edges lie in the blocks of `N`, and
`Û_g` is its restriction to them (`LGT.MPOGauging.residualOp_eq_submatrix`). The group law is then
that of the local operators, which commute at different sites. For `eq:UhatGNprop`, `𝒢_N` is the
restriction of the product of the averages of `û^{[i]}_n` over `n ∈ N`; multiplying by
`Π_i û^{[i]}_g` on the left turns the elements `n_i` into `g n_i = (g n_i g⁻¹) g`, and
multiplying by `U_g` on the right turns them into `n_i g`
(`LGT.MPOGauging.weightedProd_mul_coupling_mul_mpo`).

The hypotheses are those of the source: injective tensors (line 452), exact fusion tensors
(`eq:fusiontensors`), the trivial associator (`3cocytriv`), the vector `|v⟩` (`eq:vectore`) and the
matrices `Z_g` (`eq:Zmatrix`). The chain has at least two sites (`LGT.MPOGauging.Chain`).

Source: Garre-Rubio and Kull, arXiv:2209.07355v2, lines 1015–1083 and 1919–2094.
-/

open scoped Matrix Kronecker
open MPOTensor MPOTensor.GroupFamily

namespace LGT

namespace MPOGauging

/-- The product of two ordered products whose factors at different positions commute is the
ordered product of the products of the factors. -/
theorem list_prod_ofFn_mul_list_prod_ofFn {M : Type*} [Monoid M] {n : ℕ} (f h : Fin n → M)
    (hc : ∀ i j, i ≠ j → Commute (f i) (h j)) :
    (List.ofFn f).prod * (List.ofFn h).prod = (List.ofFn fun i ↦ f i * h i).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [← ih _ _ fun i j hij ↦ hc _ _ fun e ↦ hij (Fin.succ_injective _ e)]
    have hcomm : Commute (List.ofFn fun i : Fin n ↦ f i.succ).prod (h 0) := by
      refine Commute.list_prod_left _ _ fun x hx ↦ ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hc _ _ (Fin.succ_ne_zero i)
    simp only [mul_assoc]
    rw [← mul_assoc _ (h 0), hcomm.eq, mul_assoc]

/-! ### Restriction of a matrix to an invariant set of basis vectors -/

section Restriction

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix whose columns in the range of `e` are supported on the range of `e`: the span of the
basis vectors `e i` is invariant. -/
def PreservesRange (e : m → n) (M : Matrix n n ℂ) : Prop :=
  ∀ p q, p ∉ Set.range e → M p (e q) = 0

/-- Restriction to an invariant set of basis vectors is multiplicative. -/
theorem PreservesRange.submatrix_mul {e : m → n} (he : Function.Injective e) {k r : Type*}
    (M : Matrix n n ℂ) {X : Matrix n k ℂ} (f : r → k)
    (hX : ∀ p q, p ∉ Set.range e → X p (f q) = 0) :
    (M * X).submatrix e f = M.submatrix e e * X.submatrix e f := by
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_of_injective e he _ _ (fun x hx ↦ by simp [hX x q hx]) fun _ ↦ rfl).symm

omit [Fintype m] in
theorem PreservesRange.mul {e : m → n} {M X : Matrix n n ℂ} (hM : PreservesRange e M)
    (hX : PreservesRange e X) : PreservesRange e (M * X) := by
  classical
  intro p q hp
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x ∈ Set.range e
  · obtain ⟨y, rfl⟩ := hx
    rw [hM p y hp, zero_mul]
  · rw [hX x q hx, mul_zero]

/-- The restriction of an ordered product of matrices preserving a set of basis vectors. -/
theorem PreservesRange.list_prod [DecidableEq m] [DecidableEq n] {e : m → n}
    (he : Function.Injective e) {L : ℕ} (M : Fin L → Matrix n n ℂ)
    (hM : ∀ i, PreservesRange e (M i)) :
    PreservesRange e (List.ofFn M).prod ∧
      (List.ofFn M).prod.submatrix e e = (List.ofFn fun i ↦ (M i).submatrix e e).prod := by
  induction L with
  | zero =>
    refine ⟨fun p q hp ↦ ?_, by simp [Matrix.submatrix_one _ he]⟩
    simp [show p ≠ e q from fun h ↦ hp ⟨q, h.symm⟩]
  | succ L ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun i ↦ M i.succ) fun i ↦ hM _
    simp only [List.ofFn_succ, List.prod_cons]
    exact ⟨(hM 0).mul h₁, by rw [PreservesRange.submatrix_mul he _ _ h₁, h₂]⟩

end Restriction

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {α : Type*} [Fintype α]
  [DecidableEq α] {F : GroupFamily G α} {L : ℕ} [NeZero L] {fd : F.FusionData}

/-! ### The product of the local operators over the chain -/

/-- The product `Π_i û^{[i]}_g` in the closed form of `eq:defUhat`: the edge `i` carries
`L_g^{b} R_g^{b'}`, with `b'` the right leg of the site `i` and `b` the left leg of the site
`i + 1`. -/
theorem list_prod_placeOp_localOp_apply (hL : 1 < L)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) (g : G) (p q : Fin L → α × EdgeIndex F) :
    (List.ofFn fun i ↦ placeOp L i (localOp fd g)).prod p q =
      ∑ c : Fin L → Fin (F.bondDim g) × Fin (F.bondDim g), ∏ k,
        F.tensor g ((p k).1, (q k).1) (c k).1 (c k).2 *
          (leftEdge fd g (c (k + 1)).1 * rightEdge fd g (c k).2) (p k).2 (q k).2 := by
  have h : localOp fd g = ∑ c : Fin (F.bondDim g) × Fin (F.bondDim g),
      leftEdge fd g c.1 ⊗ₖ (physicalSlice (F.tensor g) c.1 c.2 ⊗ₖ rightEdge fd g c.2) := by
    rw [localOp, Fintype.sum_prod_type]
  rw [h, list_prod_placeOp_eq_sum hL
    (fun c : Fin (F.bondDim g) × Fin (F.bondDim g) ↦ leftEdge fd g c.1)
    (fun c ↦ rightEdge fd g c.2) (fun _ c ↦ physicalSlice (F.tensor g) c.1 c.2)
    fun c c' ↦ rightEdge_mul_leftEdge hZ htriv _ _ _ _,
    Matrix.sum_apply]
  rfl

/-- `Π_i û^{[i]}_g` multiplies the weights: `Π_i û^{[i]}_g · Π_i Σ_x w_i(x) û^{[i]}_x` has the
weights `w_i(g⁻¹ x)`. -/
theorem list_prod_placeOp_localOp_mul_weightedProd (hL : 1 < L) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd) (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (g : G) (w : Fin L → G → ℂ) :
    (List.ofFn fun i ↦ placeOp L i (localOp fd g)).prod * weightedProd fd w =
      weightedProd fd fun i x ↦ w i (g⁻¹ * x) := by
  rw [weightedProd, list_prod_ofFn_mul_list_prod_ofFn _ _ fun i j hij ↦ ?_, weightedProd]
  · congr 2
    funext i
    rw [placeOp_mul hL, Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft g) fun x ↦ w i (g⁻¹ * x) • localOp fd x]
    simp [localOp_mul hfus htriv hinj]
  · simp only [map_sum, map_smul]
    exact Commute.sum_right _ _ _ fun x _ ↦
      (commute_placeOp_localOp hL hZ htriv hij g x).smul_right _

/-! ### The gauge field of a subgroup -/

section Subgroup

variable (F) (N : Subgroup G)

/-- The basis of the gauge field of `N` on an edge as part of the basis of that of `G`. -/
def subgroupEdge (x : EdgeIndex (F.comap N.subtype)) : EdgeIndex F := ⟨x.1, x.2⟩

/-- The configurations of the matter and of the gauge field of `N` as configurations with the
gauge field of `G`. -/
def subgroupConfig (p : Fin L → α × EdgeIndex (F.comap N.subtype)) : Fin L → α × EdgeIndex F :=
  fun i ↦ ((p i).1, subgroupEdge F N (p i).2)

omit [Fintype G] [DecidableEq G] [Fintype α] [DecidableEq α] in
theorem subgroupEdge_injective : Function.Injective (subgroupEdge F N) := by
  rintro ⟨⟨x, hx⟩, a⟩ ⟨⟨y, hy⟩, b⟩ h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : x = y := h₁
  cases eq_of_heq h₂
  rfl

omit [Fintype G] [DecidableEq G] [Fintype α] [DecidableEq α] [NeZero L] in
theorem subgroupConfig_injective :
    Function.Injective (subgroupConfig F N : (Fin L → α × EdgeIndex (F.comap N.subtype)) → _) :=
  fun _ _ h ↦ funext fun i ↦ Prod.ext (congrArg (fun z ↦ (z i).1) h)
    (subgroupEdge_injective F N (congrArg (fun z ↦ (z i).2) h))

variable {F N}

omit [Fintype G] [DecidableEq G] [Fintype α] [DecidableEq α] in
theorem mem_range_subgroupEdge {y : EdgeIndex F} :
    y ∈ Set.range (subgroupEdge F N) ↔ y.1 ∈ N :=
  ⟨by rintro ⟨x, rfl⟩; exact x.1.2, fun h ↦ ⟨⟨⟨y.1, h⟩, y.2⟩, rfl⟩⟩

omit [Fintype G] [DecidableEq G] [Fintype α] [DecidableEq α] [NeZero L] in
theorem mem_range_subgroupConfig {p : Fin L → α × EdgeIndex F} :
    p ∈ Set.range (subgroupConfig F N) ↔ ∀ i, (p i).2.1 ∈ N :=
  ⟨by rintro ⟨x, rfl⟩ i; exact (x i).2.1.2,
    fun h ↦ ⟨fun i ↦ ((p i).1, ⟨⟨(p i).2.1, h i⟩, (p i).2.2⟩), rfl⟩⟩

omit [Fintype G] [DecidableEq α] in
/-- The left edge factor of `û_n` on the gauge field of `N`. -/
theorem leftEdge_comap (n : N) (b : Fin (F.bondDim n)) :
    leftEdge (fd.comap N.subtype) n b =
      (leftEdge fd (n : G) b).submatrix (subgroupEdge F N) (subgroupEdge F N) := by
  ext ⟨x, a⟩ ⟨y, c⟩
  by_cases h : x * n = y
  · subst h
    simp only [leftEdge, Matrix.of_apply, Matrix.submatrix_apply, subgroupEdge, dite_true]
    rw [comap_V_apply]
    simp
    rfl
  · have h' : ¬ (x : G) * n = y := fun e ↦ h (Subtype.ext e)
    simp [leftEdge, subgroupEdge, h, h']

omit [Fintype G] [DecidableEq α] in
/-- The right edge factor of `û_n` on the gauge field of `N`. -/
theorem rightEdge_comap (n : N) (b : Fin (F.bondDim n)) :
    rightEdge (fd.comap N.subtype) n b =
      (rightEdge fd (n : G) b).submatrix (subgroupEdge F N) (subgroupEdge F N) := by
  ext ⟨x, a⟩ ⟨y, c⟩
  by_cases h : n * y = x
  · subst h
    simp only [rightEdge, Matrix.of_apply, Matrix.submatrix_apply, subgroupEdge, dite_true]
    rw [comap_W_apply]
    simp
    rfl
  · have h' : ¬ (n : G) * y = x := fun e ↦ h (Subtype.ext e)
    simp [rightEdge, subgroupEdge, h, h']

omit [Fintype α] [Fintype G] in
/-- An operator on an edge, a site and the next edge placed on the chain with the gauge field of
`N` is the restriction of the operator placed on the chain with the gauge field of `G`. -/
theorem placeOp_submatrix (i : Fin L)
    (M : Matrix (EdgeIndex F × α × EdgeIndex F) (EdgeIndex F × α × EdgeIndex F) ℂ) :
    placeOp (F := F.comap N.subtype) L i
        (M.submatrix (Prod.map (subgroupEdge F N) (Prod.map id (subgroupEdge F N)))
          (Prod.map (subgroupEdge F N) (Prod.map id (subgroupEdge F N)))) =
      (placeOp L i M).submatrix (subgroupConfig F N) (subgroupConfig F N) := by
  ext p q
  simp [placeOp, subgroupConfig, Matrix.one_apply, (subgroupEdge_injective F N).eq_iff]
  rfl

omit [Fintype G] [DecidableEq α] in
/-- The local operators of `N` are the restrictions of those of `G`. -/
theorem localOp_comap (n : N) :
    localOp (fd.comap N.subtype) n = (localOp fd (n : G)).submatrix
      (Prod.map (subgroupEdge F N) (Prod.map id (subgroupEdge F N)))
      (Prod.map (subgroupEdge F N) (Prod.map id (subgroupEdge F N))) := by
  ext ⟨x, s, y⟩ ⟨x', s', y'⟩
  simp only [localOp, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Prod.map_apply, id]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  exact congr($(congrFun₂ (leftEdge_comap n b) x x') *
    (F.tensor n (s, s') b b' * $(congrFun₂ (rightEdge_comap n b') y y')))

omit [Fintype G] [DecidableEq α] in
/-- The local operators of `N` preserve the gauge field of `N`. -/
theorem localOp_apply_eq_zero {n : G} (hn : n ∈ N) {x y : EdgeIndex F} {s s' : α}
    (x' y' : EdgeIndex (F.comap N.subtype)) (h : x.1 ∉ N ∨ y.1 ∉ N) :
    localOp fd n (x, s, y) (subgroupEdge F N x', s', subgroupEdge F N y') = 0 := by
  simp only [localOp, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
  rcases h with h | h
  · have : ¬ x.1 * n = x'.1 := fun e ↦ h (by
      rw [eq_mul_inv_of_mul_eq e]; exact N.mul_mem x'.1.2 (N.inv_mem hn))
    simp [leftEdge, subgroupEdge, this]
  · have : ¬ n * y'.1 = y.1 := fun e ↦ h (by rw [← e]; exact N.mul_mem hn y'.1.2)
    simp [rightEdge, subgroupEdge, this]

omit [Fintype G] in
theorem preservesRange_placeOp_localOp {n : G} (hn : n ∈ N) (i : Fin L) :
    PreservesRange (subgroupConfig F N) (placeOp L i (localOp fd n)) := by
  classical
  intro p q hp
  rw [mem_range_subgroupConfig, not_forall] at hp
  obtain ⟨j, hj⟩ := hp
  change localOp fd n _ (subgroupEdge F N _, _, subgroupEdge F N _) * _ = 0
  by_cases h₁ : j = i - 1
  · subst h₁; rw [localOp_apply_eq_zero hn _ _ (Or.inl hj), zero_mul]
  by_cases h₂ : j = i
  · subst h₂; rw [localOp_apply_eq_zero hn _ _ (Or.inr hj), zero_mul]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  have : (p j).2 ≠ subgroupEdge F N (q j).2 := fun e ↦ hj (by rw [e]; exact (q j).2.1.2)
  simp [h₁, h₂, subgroupConfig, Matrix.one_apply, this]

/-- Weighted products with weights supported on `N` preserve the gauge field of `N`. -/
theorem preservesRange_placeOp_sum_localOp {w : G → ℂ} (hw : ∀ g, g ∉ N → w g = 0) (i : Fin L) :
    PreservesRange (subgroupConfig F N) (placeOp L i (∑ g, w g • localOp fd g)) := by
  intro p q hp
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  by_cases hg : g ∈ N
  · rw [preservesRange_placeOp_localOp hg i p q hp, smul_zero]
  · rw [hw g hg, zero_smul]

omit [NeZero L] [Fintype G] [Fintype α] in
/-- The coupling `ψ ↦ ψ ⊗ |v⟩^{⊗L}` takes values in the gauge field of `N`. -/
theorem coupling_apply_eq_zero (v : Fin (F.bondDim 1) → ℂ) (p : Fin L → α × EdgeIndex F)
    (τ : Fin L → α) (hp : p ∉ Set.range (subgroupConfig F N)) : coupling L v p τ = 0 := by
  rw [mem_range_subgroupConfig, not_forall] at hp
  obtain ⟨j, hj⟩ := hp
  rw [coupling, Matrix.piKronecker_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have : (p j).2.1 ≠ 1 := fun e ↦ hj (e ▸ N.one_mem)
  simp [couplingSite, unitEdge, this]

/-- **The gauging map of a subgroup on the gauge field of `G`**: `𝒢_N` is the restriction of the
weighted gauging map with the weights `|N|⁻¹ 1_N`. -/
theorem gaugingMap_comap_eq_submatrix [Fintype N] [DecidablePred (· ∈ N)]
    (v : Fin (F.bondDim 1) → ℂ) :
    gaugingMap (fd.comap N.subtype) (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one _)) l)) L =
      (weightedProd fd (fun _ g ↦ if g ∈ N then (Fintype.card N : ℂ)⁻¹ else 0) *
        coupling L v : Matrix (Fin L → α × EdgeIndex F) (Fin L → α) ℂ).submatrix
          (subgroupConfig F N) id := by
  set w : Fin L → G → ℂ := fun _ g ↦ if g ∈ N then (Fintype.card N : ℂ)⁻¹ else 0
  have hrange : ∀ i, PreservesRange (subgroupConfig F N)
      (placeOp L i (∑ g, w i g • localOp fd g)) :=
    preservesRange_placeOp_sum_localOp fun g hg ↦ ite_eq_right hg
  refine Eq.trans ?_ (PreservesRange.submatrix_mul (subgroupConfig_injective F N)
    (weightedProd fd w) id fun p τ ↦ coupling_apply_eq_zero v p τ).symm
  rw [weightedProd, (PreservesRange.list_prod (subgroupConfig_injective F N) _ hrange).2,
    gaugingMap, gaugeProj]
  congr 1
  · congr 2
    funext i
    rw [← placeOp_submatrix]
    congr 1
    have hsum : ∑ g, w i g • localOp fd g =
        (Fintype.card N : ℂ)⁻¹ • ∑ n : N, localOp fd (n : G) := by
      simp only [w, ite_smul, zero_smul, ← Finset.sum_filter, Finset.smul_sum]
      exact Finset.sum_subtype _ (by simp) _
    rw [localProj, hsum]
    ext
    simp [localOp_comap, Matrix.sum_apply]
  · ext p τ
    simp only [coupling, Matrix.piKronecker_apply, Matrix.submatrix_apply, couplingSite,
      Matrix.of_apply, subgroupConfig, id]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg _ ?_
    by_cases h : (p i).2.1 = 1
    · simp [unitEdge, subgroupEdge, h]
      rfl
    · have h' : ¬ ((p i).2.1 : G) = 1 := fun e ↦ h (Subtype.ext e)
      simp [unitEdge, subgroupEdge, h, h']

/-! ### The operators `Û_g` -/

/-- **The edge factor of `Û_g`** (arXiv:2209.07355, `eq:defUhat`, lines 1036–1072): with `x` the
incoming and `y` the outgoing state of the edge, in the blocks `n` and `g n g⁻¹` of `N`, the
matrix `(b', b) ↦ Σ_e W_{g,n}((b', x), e) W⁻¹_{gng⁻¹,g}(e, (y, b))` from the right leg of the site
on the left of the edge to the left leg of the site on its right. -/
def residualEdge (fd : F.FusionData) (N : Subgroup G) (g : G)
    (y x : EdgeIndex (F.comap N.subtype)) : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ :=
  Matrix.of fun b' b ↦ if h : g * x.1 = y.1 * g then
    ∑ e, fd.W g x.1 (finProdFinEquiv (b', x.2)) e *
      fd.V y.1 g (Fin.cast (congrArg F.bondDim h) e) (finProdFinEquiv (y.2, b)) else 0

/-- **The residual global symmetry** `Û_g` (arXiv:2209.07355, `eq:defUhat`, lines 1036–1072) on the
matter and the gauge field `⊕_{n ∈ N} ℂ^{χ_n}`: the periodic matrix product operator with the
tensors `T_g` on the sites and the edge factors `W⁻¹_{gng⁻¹,g} W_{g,n}` on the edges. -/
noncomputable def residualOp (fd : F.FusionData) (N : Subgroup G) (L : ℕ) (g : G) :
    Matrix (Fin L → α × EdgeIndex (F.comap N.subtype))
      (Fin L → α × EdgeIndex (F.comap N.subtype)) ℂ :=
  Matrix.of fun p q ↦ (List.ofFn fun k ↦
    F.tensor g ((p k).1, (q k).1) * residualEdge fd N g (p k).2 (q k).2).prod.trace

omit [DecidableEq α] in
theorem residualEdge_apply (g : G) (y x : EdgeIndex (F.comap N.subtype))
    (b' b : Fin (F.bondDim g)) :
    residualEdge fd N g y x b' b =
      (leftEdge fd g b * rightEdge fd g b') (subgroupEdge F N y) (subgroupEdge F N x) := by
  rw [leftEdge_mul_rightEdge_apply, residualEdge, Matrix.of_apply]
  by_cases h : g * (x.1 : G) = y.1 * g
  · refine (dite_eq_left h).trans (Eq.trans ?_ (dite_eq_left h).symm)
    rw [← Equiv.sum_comp (finCongr (congrArg F.bondDim h).symm)]
    exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
  · simp [subgroupEdge, h]

/-- `Û_g` is the restriction of `Π_i û^{[i]}_g` to the gauge field of `N`. -/
theorem residualOp_eq_submatrix (hL : 1 < L)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) (g : G) :
    residualOp fd N L g = (List.ofFn fun i ↦ placeOp L i (localOp fd g)).prod.submatrix
      (subgroupConfig F N) (subgroupConfig F N) := by
  ext p q
  rw [Matrix.submatrix_apply, list_prod_placeOp_localOp_apply hL hZ htriv, residualOp,
    Matrix.of_apply]
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos L)).symm⟩
  have hM : ∀ k, F.tensor g ((p k).1, (q k).1) * residualEdge fd N g (p k).2 (q k).2 =
      Matrix.of fun b b' ↦ ∑ c, F.tensor g ((p k).1, (q k).1) b c *
        (leftEdge fd g b' * rightEdge fd g c) (subgroupEdge F N (p k).2)
          (subgroupEdge F N (q k).2) := fun k ↦ by
    ext b b'
    simp only [Matrix.mul_apply (M := F.tensor g _), residualEdge_apply, Matrix.of_apply]
  simp only [hM]
  rw [Matrix.trace_ofFn_prod_eq_sum_cyclic,
    ← (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ ↦ Fin (F.bondDim g))
      (fun _ ↦ Fin (F.bondDim g))).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Matrix.of_apply, finRotate_apply, Finset.prod_univ_sum]
  rfl

/-- For a normal subgroup `N`, `Π_i û^{[i]}_g` preserves the gauge field of `N`. -/
theorem preservesRange_list_prod_placeOp_localOp [N.Normal] (hL : 1 < L)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) (g : G) :
    PreservesRange (subgroupConfig F N)
      (List.ofFn fun i ↦ placeOp L i (localOp fd g)).prod := by
  intro p q hp
  rw [mem_range_subgroupConfig, not_forall] at hp
  obtain ⟨j, hj⟩ := hp
  rw [list_prod_placeOp_localOp_apply hL hZ htriv]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have : ¬ g * ((q j).2.1 : G) = (p j).2.1 * g := fun e ↦ hj (by
    rw [eq_mul_inv_of_mul_eq e.symm]; exact ‹N.Normal›.conj_mem _ (q j).2.1.2 g)
  rw [leftEdge_mul_rightEdge_apply]
  simp [subgroupConfig, subgroupEdge, this]

omit [Fintype G] [DecidableEq α] in
/-- **The group law of the residual symmetry** (arXiv:2209.07355, `eq:Uhatgrouprop`, lines
1073–1075 and 1919–1967): `Û_g Û_h = Û_{gh}` for a normal subgroup `N`. -/
theorem residualOp_mul [Finite G] [Fintype N] [N.Normal] (hL : 1 < L) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd) (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (g h : G) :
    residualOp fd N L g * residualOp fd N L h = residualOp fd N L (g * h) := by
  classical
  have := Fintype.ofFinite G
  simp only [residualOp_eq_submatrix hL hZ htriv]
  rw [← PreservesRange.submatrix_mul (subgroupConfig_injective F N) _ _
      (preservesRange_list_prod_placeOp_localOp hL hZ htriv h),
    list_prod_ofFn_mul_list_prod_ofFn _ _ fun i j hij ↦
      commute_placeOp_localOp hL hZ htriv hij g h]
  simp only [placeOp_localOp_mul hL hfus htriv hinj]

omit [Fintype G] in
/-- **The gauging map intertwines the symmetry with the residual symmetry** (arXiv:2209.07355,
`eq:UhatGNprop`, lines 1076–1078 and 1968–2094): `Û_g 𝒢_N = 𝒢_N U_g` for every `g ∈ G` and a
normal subgroup `N`. -/
theorem residualOp_mul_gaugingMap [Finite G] [Fintype N] [N.Normal]
    (hL : 1 < L) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd) (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) (g : G) :
    residualOp fd N L g * gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L =
      gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L *
        mpo (F.tensor g) L := by
  classical
  have := Fintype.ofFinite G
  set w : Fin L → G → ℂ := fun _ g ↦ if g ∈ N then (Fintype.card N : ℂ)⁻¹ else 0
  have hX : ∀ (p : Fin L → α × EdgeIndex F) (τ : Fin L → α), p ∉ Set.range (subgroupConfig F N) →
      (weightedProd fd w * coupling L v) p (id τ) = 0 := fun p τ hp ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ Set.range (subgroupConfig F N)
    · obtain ⟨y, rfl⟩ := hx
      rw [weightedProd, (PreservesRange.list_prod (subgroupConfig_injective F N) _ fun i ↦
        preservesRange_placeOp_sum_localOp (w := w i) (fun g hg ↦ ite_eq_right hg) i).1 p y hp,
        zero_mul]
    · rw [coupling_apply_eq_zero v x _ hx, mul_zero]
  rw [gaugingMap_comap_eq_submatrix, residualOp_eq_submatrix hL hZ htriv]
  refine (PreservesRange.submatrix_mul (subgroupConfig_injective F N) _ id hX).symm.trans ?_
  rw [← Matrix.mul_assoc,
    list_prod_placeOp_localOp_mul_weightedProd hL hfus htriv hinj hZ]
  have hw : (fun (i : Fin L) x ↦ w i (g⁻¹ * x)) = fun i x ↦ w i (x * g⁻¹) := by
    funext i x
    simp only [w, ‹N.Normal›.mem_comm_iff (a := g⁻¹)]
  rw [hw, ← weightedProd_mul_coupling_mul_mpo hL hfus htriv hZ hv]
  rfl

omit [Fintype G] in
/-- **The whole symmetry of the gauged states** (arXiv:2209.07355, lines 1079–1083):
`Û_g Π_i û^{[i]}_{n_i} 𝒢_N = 𝒢_N U_{g'}` for every `g'` in the class `g N`, so that the global
symmetry of the gauged states is that of `G/N`. -/
theorem residualOp_mul_localOps_mul_gaugingMap [Finite G] [Fintype N] [N.Normal] (hL : 1 < L)
    (hfus : IsExactFusion fd) (htriv : IsTrivialAssociator fd)
    (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) (g : G) (n : Fin L → N) (n' : N) :
    residualOp fd N L g * ((List.ofFn fun i ↦
        placeOp L i (localOp (fd.comap N.subtype) (n i))).prod * gaugingMap (fd.comap N.subtype)
          (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L) =
      gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L *
        mpo (F.tensor (g * n')) L := by
  classical
  have := Fintype.ofFinite G
  have habs : ∀ l : List (Matrix (Fin L → α × EdgeIndex (F.comap N.subtype))
      (Fin L → α × EdgeIndex (F.comap N.subtype)) ℂ), (∀ M ∈ l, M * gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L =
        gaugingMap (fd.comap N.subtype)
          (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L) →
      l.prod * gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L =
        gaugingMap (fd.comap N.subtype)
          (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L := by
    intro l hl
    induction l with
    | nil => simp
    | cons M l ih =>
      rw [List.prod_cons, Matrix.mul_assoc, ih fun M' h ↦ hl M' (List.mem_cons_of_mem _ h),
        hl M List.mem_cons_self]
  rw [habs _ fun M hM ↦ ?_, ← residualOp_mul_gaugingMap hL hfus htriv hinj hZ hv,
    ← residualOp_mul hL hfus htriv hinj hZ, Matrix.mul_assoc,
    residualOp_mul_gaugingMap hL hfus htriv hinj hZ hv (n' : G),
    gaugingMap_subtype_mul_mpo hL N hfus htriv hZ hv n'.2]
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hM
  exact placeOp_localOp_mul_gaugingMap_subtype hL N hfus htriv hinj hZ _ i (n i)

end Subgroup

end MPOGauging

end LGT
