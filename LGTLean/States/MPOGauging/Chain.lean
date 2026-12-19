/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.MPOGauging.LocalOperator
import QICLean.Algebra.Kronecker.PiKroneckerProducts

/-!
# The local operators of a matrix product operator symmetry on the periodic chain

Garre-Rubio and Kull place the local operators `û_g` of `eq:locsym` on a chain whose sites carry
the matter `ℂ^d` and whose edges carry the gauge field `⊕_x ℂ^{χ_x}` (arXiv:2209.07355v2, lines
686–708 and 844–850). This file does so on the periodic chain of `L` sites and `L` edges: the
edge `i` lies between the sites `i` and `i + 1` (cyclically), it is the edge `[i]_r` to the
right of the site `i` and the edge `[i+1]_l` to the left of the site `i + 1`. A configuration of
the chain is `Fin L → α × EdgeIndex F`, the matter at the site `j` paired with the gauge field
at the edge `j`, and operators on the chain are matrices indexed by configurations; this is the
tensor product `(⊗_i ℂ^d) ⊗ (⊗_i ⊕_x ℂ^{χ_x})` with the factors reordered.

`LGT.MPOGauging.placeOp i M` places an operator `M` on an edge, a site and an edge, as the
operator acting by `M` on the edge `i - 1`, the site `i` and the edge `i`, and by the identity
elsewhere: `û^{[i]}_g = placeOp i (localOp fd g)` and `𝒫^{[i]} = placeOp i (localProj fd)`. A
Kronecker product `A ⊗ B ⊗ C` is placed as the Kronecker product over the chain of `A` at the
edge `i - 1`, `B` at the site `i` and `C` at the edge `i` (`LGT.MPOGauging.placeOp_kronecker`),
and placing is multiplicative (`LGT.MPOGauging.placeOp_mul`).

The local operators `û^{[i]}_g` and `û^{[j]}_{g'}` of different sites commute: their factors on
a shared edge commute by `eq:commUsimp` (`LGT.MPOGauging.rightEdge_mul_leftEdge`, the edge
identity behind `eq:commU`), and all other factors act on different tensor factors. The global
projector `𝒫 = Π_i 𝒫^{[i]}` (line 850) is therefore a projector.

On a chain of one site the edges `[0]_l` and `[0]_r` coincide and `û_g` is not defined; the
statements assume `1 < L`, the source's reading of a chain and not an added hypothesis
(`docs/paper-gaps/gk22_onsite_scope.tex`).

Source: Garre-Rubio and Kull, arXiv:2209.07355v2, lines 682–708 and 774–850.

## Main definitions

* `LGT.MPOGauging.placeOp` — an operator on the edge `i - 1`, the site `i` and the edge `i`.
* `LGT.MPOGauging.gaugeProj` — the projector `𝒫 = Π_i 𝒫^{[i]}`.

## Main results

* `LGT.MPOGauging.placeOp_kronecker`, `LGT.MPOGauging.placeOp_mul` — placing Kronecker products
  and products.
* `LGT.MPOGauging.placeOp_localOp_mul` — `û^{[i]}_{g₁} û^{[i]}_{g₂} = û^{[i]}_{g₁g₂}`.
* `LGT.MPOGauging.commute_placeOp_localOp` — `û^{[i]}_g` and `û^{[j]}_{g'}` commute for `i ≠ j`.
* `LGT.MPOGauging.gaugeProj_mul_self` — `𝒫² = 𝒫`.
* `LGT.MPOGauging.placeOp_localOp_mul_gaugeProj` — `û^{[i]}_g 𝒫 = 𝒫`.
-/

open scoped Matrix Kronecker
open MPOTensor MPOTensor.GroupFamily

namespace LGT

namespace MPOGauging

/-! ### Ordered products with few nontrivial factors -/

section OrderedProduct

variable {M : Type*} [Monoid M]

/-- An ordered product all of whose factors but one are `1` is that factor. -/
theorem list_prod_ofFn_eq_of_eq_one {n : ℕ} (f : Fin n → M) (p : Fin n)
    (hf : ∀ i, i ≠ p → f i = 1) : (List.ofFn f).prod = f p := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases p using Fin.cases with
    | zero =>
      have h : (List.ofFn fun i : Fin n ↦ f i.succ) = List.ofFn fun _ : Fin n ↦ (1 : M) :=
        congrArg List.ofFn (funext fun i ↦ hf _ (Fin.succ_ne_zero i))
      rw [h, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
    | succ p =>
      rw [hf 0 (Fin.succ_ne_zero p).symm, one_mul,
        ih (fun i ↦ f i.succ) p fun i hi ↦ hf _ (fun h ↦ hi (Fin.succ_injective _ h))]

/-- An ordered product all of whose factors but two commuting ones are `1` is the product of
those two. -/
theorem list_prod_ofFn_eq_mul_of_eq_one {n : ℕ} (f : Fin n → M) {p q : Fin n} (hpq : p ≠ q)
    (hf : ∀ i, i ≠ p → i ≠ q → f i = 1) (hc : Commute (f p) (f q)) :
    (List.ofFn f).prod = f p * f q := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases p using Fin.cases with
    | zero =>
      obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.2 (Ne.symm hpq)
      rw [list_prod_ofFn_eq_of_eq_one (fun i ↦ f i.succ) q fun i hi ↦
        hf _ (Fin.succ_ne_zero i) fun h ↦ hi (Fin.succ_injective _ h)]
    | succ p =>
      cases q using Fin.cases with
      | zero =>
        rw [list_prod_ofFn_eq_of_eq_one (fun i ↦ f i.succ) p fun i hi ↦
          hf _ (fun h ↦ hi (Fin.succ_injective _ h)) (Fin.succ_ne_zero i)]
        exact hc.symm.eq
      | succ q =>
        rw [hf 0 (Fin.succ_ne_zero p).symm (Fin.succ_ne_zero q).symm, one_mul,
          ih (fun i ↦ f i.succ) (fun h ↦ hpq (congrArg Fin.succ h))
            (fun i hi hi' ↦ hf _ (fun h ↦ hi (Fin.succ_injective _ h))
              (fun h ↦ hi' (Fin.succ_injective _ h))) hc]

/-- An ordered product of pairwise commuting idempotents is idempotent. -/
theorem isIdempotentElem_list_prod_ofFn {n : ℕ} (f : Fin n → M)
    (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) (hf : ∀ i, IsIdempotentElem (f i)) :
    IsIdempotentElem (List.ofFn f).prod := by
  induction n with
  | zero => simp [IsIdempotentElem]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine IsIdempotentElem.mul_of_commute ?_ (hf 0)
      (ih _ (fun i j hij ↦ hc _ _ fun h ↦ hij (Fin.succ_injective _ h)) fun i ↦ hf _)
    refine Commute.list_prod_right _ _ fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hc _ _ (Fin.succ_ne_zero i).symm

/-- An element that commutes with every factor of an ordered product but one, and is absorbed by
that one, is absorbed by the product. -/
theorem mul_list_prod_ofFn_of_mul_eq {n : ℕ} (f : Fin n → M) (x : M) (p : Fin n)
    (hc : ∀ i, i ≠ p → Commute x (f i)) (hx : x * f p = f p) :
    x * (List.ofFn f).prod = (List.ofFn f).prod := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases p using Fin.cases with
    | zero => rw [← mul_assoc, hx]
    | succ p =>
      rw [← mul_assoc, (hc 0 (Fin.succ_ne_zero p).symm).eq, mul_assoc,
        ih (fun i ↦ f i.succ) p (fun i hi ↦ hc _ fun h ↦ hi (Fin.succ_injective _ h)) hx]

end OrderedProduct

/-- The ordered product of Kronecker products is the Kronecker product of the ordered products. -/
theorem list_prod_ofFn_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {N : ℕ} (A : Fin N → Matrix m m ℂ) (B : Fin N → Matrix n n ℂ) :
    (List.ofFn fun i ↦ A i ⊗ₖ B i).prod = (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.ofFn_succ, ih, Matrix.mul_kronecker_mul]

/-- An ordered product of scalar multiples is the product of the scalars times the ordered
product. -/
theorem list_prod_ofFn_smul {m : Type*} [Fintype m] [DecidableEq m] {N : ℕ} (c : ℂ)
    (A : Fin N → Matrix m m ℂ) :
    (List.ofFn fun i ↦ c • A i).prod = c ^ N • (List.ofFn A).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pow_succ]

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {α : Type*} [Fintype α]
  [DecidableEq α] {F : GroupFamily G α} {L : ℕ} [NeZero L]

/-- On a chain of at least two sites, the edges to the left and to the right of a site differ. -/
theorem sub_one_ne_self (hL : 1 < L) (i : Fin L) : i - 1 ≠ i := by
  intro h
  have h1 : (1 : Fin L) = 0 := by simpa using (sub_eq_self.1 h)
  have := congrArg Fin.val h1
  rw [Fin.val_one', Nat.mod_eq_of_lt hL, Fin.val_zero] at this
  exact one_ne_zero this

/-! ### Placing an operator on the chain -/

variable (L) in
/-- **An operator on the edge `i - 1`, the site `i` and the edge `i`** of the periodic chain
(arXiv:2209.07355, lines 686–708): the operator acting by `M` on the edge `[i]_l = i - 1`, the
site `i` and the edge `[i]_r = i`, and by the identity on the other sites and edges. -/
def placeOp (i : Fin L) :
    Matrix (EdgeIndex F × α × EdgeIndex F) (EdgeIndex F × α × EdgeIndex F) ℂ →ₗ[ℂ]
      Matrix (Fin L → α × EdgeIndex F) (Fin L → α × EdgeIndex F) ℂ where
  toFun M := Matrix.of fun p q ↦
    M ((p (i - 1)).2, (p i).1, (p i).2) ((q (i - 1)).2, (q i).1, (q i).2) *
      ∏ j, ((if j = i then 1 else (1 : Matrix α α ℂ) (p j).1 (q j).1) *
        if j = i - 1 ∨ j = i then 1
        else (1 : Matrix (EdgeIndex F) (EdgeIndex F) ℂ) (p j).2 (q j).2)
  map_add' M N := by
    ext p q
    simp [add_mul]
  map_smul' c M := by
    ext p q
    simp [mul_assoc]

/-- The factor at the position `j` of the Kronecker product placing `A ⊗ B ⊗ C` on the edge
`i - 1`, the site `i` and the edge `i`. -/
def placeFactor (i : Fin L) (A : Matrix (EdgeIndex F) (EdgeIndex F) ℂ) (B : Matrix α α ℂ)
    (C : Matrix (EdgeIndex F) (EdgeIndex F) ℂ) (j : Fin L) :
    Matrix (α × EdgeIndex F) (α × EdgeIndex F) ℂ :=
  (if j = i then B else 1) ⊗ₖ (if j = i - 1 then A else if j = i then C else 1)

omit [Group G] [Fintype G] [Fintype α] in
/-- **A Kronecker product placed on the chain**: `A ⊗ B ⊗ C` on the edge `i - 1`, the site `i`
and the edge `i` is the Kronecker product over the chain of `A`, `B` and `C` at these positions
and the identity elsewhere. -/
theorem placeOp_kronecker (hL : 1 < L) (i : Fin L) (A : Matrix (EdgeIndex F) (EdgeIndex F) ℂ)
    (B : Matrix α α ℂ) (C : Matrix (EdgeIndex F) (EdgeIndex F) ℂ) :
    placeOp L i (A ⊗ₖ (B ⊗ₖ C)) = Matrix.piKronecker (placeFactor i A B C) := by
  have hi := sub_one_ne_self hL i
  have hmem : i - 1 ∈ Finset.univ \ {i} := by simp [hi]
  ext p q
  simp only [placeOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.piKronecker_apply,
    placeFactor, Matrix.kroneckerMap_apply]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hmem,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hmem]
  have hrest : ∀ j ∈ (Finset.univ \ {i}) \ {i - 1},
      ((if j = i then 1 else (1 : Matrix α α ℂ) (p j).1 (q j).1) *
        if j = i - 1 ∨ j = i then 1
        else (1 : Matrix (EdgeIndex F) (EdgeIndex F) ℂ) (p j).2 (q j).2)
        = (if j = i then B else 1) (p j).1 (q j).1 *
          (if j = i - 1 then A else if j = i then C else 1) (p j).2 (q j).2 := by
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hj
    simp [hj.1, hj.2]
  rw [Finset.prod_congr rfl hrest]
  simp [hi, hi.symm]
  ring

omit [Group G] [Fintype G] [Fintype α] in
/-- A matrix unit of the edge, the site and the edge is a Kronecker product of matrix units. -/
theorem single_eq_kronecker (a a' : EdgeIndex F) (s s' : α) (c c' : EdgeIndex F) (x : ℂ) :
    Matrix.single (a, s, c) (a', s', c') x =
      Matrix.single a a' x ⊗ₖ (Matrix.single s s' 1 ⊗ₖ Matrix.single c c' 1) := by
  rw [Matrix.single_kronecker_single, Matrix.single_kronecker_single, mul_one, mul_one]

omit [Group G] in
/-- Placing Kronecker products is multiplicative. -/
theorem placeOp_kronecker_mul (hL : 1 < L) (i : Fin L)
    (A A' : Matrix (EdgeIndex F) (EdgeIndex F) ℂ) (B B' : Matrix α α ℂ)
    (C C' : Matrix (EdgeIndex F) (EdgeIndex F) ℂ) :
    placeOp L i (A ⊗ₖ (B ⊗ₖ C)) * placeOp L i (A' ⊗ₖ (B' ⊗ₖ C')) =
      placeOp L i ((A ⊗ₖ (B ⊗ₖ C)) * (A' ⊗ₖ (B' ⊗ₖ C'))) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, placeOp_kronecker hL,
    placeOp_kronecker hL, placeOp_kronecker hL, Matrix.piKronecker_mul]
  congr 1
  funext j
  simp only [placeFactor, ← Matrix.mul_kronecker_mul]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

omit [Group G] in
/-- **Placing is multiplicative**: `placeOp i (M N) = placeOp i M · placeOp i N`. -/
theorem placeOp_mul (hL : 1 < L) (i : Fin L)
    (M N : Matrix (EdgeIndex F × α × EdgeIndex F) (EdgeIndex F × α × EdgeIndex F) ℂ) :
    placeOp L i M * placeOp L i N = placeOp L i (M * N) := by
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add M₁ M₂ h₁ h₂ => simp [Matrix.add_mul, h₁, h₂]
  | h_std_basis u v x =>
    induction N using Matrix.induction_on' with
    | h_zero => simp
    | h_add N₁ N₂ h₁ h₂ => simp [Matrix.mul_add, h₁, h₂]
    | h_std_basis u' v' y =>
      obtain ⟨a, s, c⟩ := u
      obtain ⟨a', s', c'⟩ := v
      obtain ⟨b, t, e⟩ := u'
      obtain ⟨b', t', e'⟩ := v'
      rw [single_eq_kronecker, single_eq_kronecker, placeOp_kronecker_mul hL]

/-! ### The local operators on the chain -/

variable {fd : F.FusionData}

/-- **The group law on the chain** (arXiv:2209.07355, lines 710–772):
`û^{[i]}_{g₁} û^{[i]}_{g₂} = û^{[i]}_{g₁g₂}`. -/
theorem placeOp_localOp_mul (hL : 1 < L) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd) (hinj : ∀ g, Kraus.IsInjective (F.tensor g)) (i : Fin L)
    (g₁ g₂ : G) :
    placeOp L i (localOp fd g₁) * placeOp L i (localOp fd g₂) =
      placeOp L i (localOp fd (g₁ * g₂)) := by
  rw [placeOp_mul hL, localOp_mul hfus htriv hinj]

omit [Group G] in
/-- Placed Kronecker products commute when their factors on a shared edge commute. -/
theorem commute_placeOp_kronecker (hL : 1 < L) {i j : Fin L} (hij : i ≠ j)
    {A C A' C' : Matrix (EdgeIndex F) (EdgeIndex F) ℂ} (B B' : Matrix α α ℂ)
    (hCA : Commute C A') (hAC : Commute A C') :
    Commute (placeOp L i (A ⊗ₖ (B ⊗ₖ C))) (placeOp L j (A' ⊗ₖ (B' ⊗ₖ C'))) := by
  have hi := sub_one_ne_self hL i
  have hj := sub_one_ne_self hL j
  have hij' : i - 1 ≠ j - 1 := fun h ↦ hij (sub_left_injective h)
  rw [placeOp_kronecker hL, placeOp_kronecker hL, Commute, SemiconjBy, Matrix.piKronecker_mul,
    Matrix.piKronecker_mul]
  congr 1
  funext k
  simp only [placeFactor, ← Matrix.mul_kronecker_mul]
  congr 1
  · by_cases hk : k = i
    · subst hk
      simp [hij]
    · by_cases hk' : k = j <;> simp [hk, hk', Ne.symm hij]
  · by_cases h₁ : k = i - 1
    · subst h₁
      by_cases h₂ : i - 1 = j
      · subst h₂
        simp [hij', hAC.eq]
      · simp [hij', h₂]
    · by_cases h₂ : k = i
      · subst h₂
        by_cases h₃ : k = j - 1
        · subst h₃
          simp [h₁, hCA.eq]
        · simp [h₁, h₃, hij]
      · simp [h₁, h₂]

/-- **The local operators of different sites commute** (arXiv:2209.07355, `eq:commU`, lines
774–842): `û^{[i]}_g` and `û^{[j]}_{g'}` commute for `i ≠ j`, from `eq:commUsimp` on the
shared edges. -/
theorem commute_placeOp_localOp (hL : 1 < L)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) {i j : Fin L} (hij : i ≠ j) (g g' : G) :
    Commute (placeOp L i (localOp fd g)) (placeOp L j (localOp fd g')) := by
  simp only [localOp, map_sum]
  refine Commute.sum_left _ _ _ fun b _ ↦ Commute.sum_left _ _ _ fun b' _ ↦ ?_
  refine Commute.sum_right _ _ _ fun d _ ↦ Commute.sum_right _ _ _ fun d' _ ↦ ?_
  exact commute_placeOp_kronecker hL hij _ _ (rightEdge_mul_leftEdge hZ htriv g g' b' d)
    (rightEdge_mul_leftEdge hZ htriv g' g d' b).symm

/-- The local projectors of different sites commute (arXiv:2209.07355, lines 848–850). -/
theorem commute_placeOp_localProj (hL : 1 < L)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) {i j : Fin L} (hij : i ≠ j) :
    Commute (placeOp L i (localProj fd)) (placeOp L j (localProj fd)) := by
  simp only [localProj, map_smul, map_sum]
  refine (Commute.sum_left _ _ _ fun g _ ↦ ?_).smul_left _ |>.smul_right _
  exact Commute.sum_right _ _ _ fun g' _ ↦ commute_placeOp_localOp hL hZ htriv hij g g'

/-! ### The global projector -/

/-- **The projector onto the gauge-invariant subspace** (arXiv:2209.07355, line 850):
`𝒫 = Π_i 𝒫^{[i]}`, the ordered product of the placed local projectors. -/
noncomputable def gaugeProj (fd : F.FusionData) (L : ℕ) [NeZero L] :
    Matrix (Fin L → α × EdgeIndex F) (Fin L → α × EdgeIndex F) ℂ :=
  (List.ofFn fun i : Fin L ↦ placeOp L i (localProj fd)).prod

/-- **The projector is invariant under the local operators** (arXiv:2209.07355, lines
844–857): `û^{[i]}_g 𝒫 = 𝒫`, since `û^{[i]}_g` commutes with `𝒫^{[j]}` for `j ≠ i` and is
absorbed by `𝒫^{[i]}`. -/
theorem placeOp_localOp_mul_gaugeProj (hL : 1 < L) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd) (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (i : Fin L) (g : G) :
    placeOp L i (localOp fd g) * gaugeProj fd L = gaugeProj fd L := by
  refine mul_list_prod_ofFn_of_mul_eq _ _ i (fun j hj ↦ ?_) ?_
  · simp only [localProj, map_smul, map_sum]
    exact (Commute.sum_right _ _ _ fun g' _ ↦
      commute_placeOp_localOp hL hZ htriv (Ne.symm hj) g g').smul_right _
  · rw [placeOp_mul hL, localOp_mul_localProj hfus htriv hinj]

/-- **`𝒫` is a projector** (arXiv:2209.07355, lines 844–850): `𝒫² = 𝒫`, since the local
projectors are idempotent and commute. -/
theorem gaugeProj_mul_self (hL : 1 < L) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd) (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z) :
    gaugeProj fd L * gaugeProj fd L = gaugeProj fd L :=
  isIdempotentElem_list_prod_ofFn _ (fun _ _ hij ↦ commute_placeOp_localProj hL hZ htriv hij)
    fun i ↦ by
      rw [IsIdempotentElem, placeOp_mul hL, localProj_mul_self hfus htriv hinj]

end MPOGauging

end LGT
