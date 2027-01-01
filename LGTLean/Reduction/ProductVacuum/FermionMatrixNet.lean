/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThermalPolymerSum
import LGTLean.Reduction.SiteNet
import LGTLean.Reduction.ThermalNetworkCutoff

/-!
# The net of the even operators of fermions, as matrices on finitely many states

Let every site have the same finite set of states with parities `p`, and let the sites with odd
states be ordered. The matrices of the even operators of fermions
(`LGTLean/Reduction/ProductVacuum/FermionNet.lean`) form a net of matrix algebras
(`LGT.ProductVacuum.fermionMatrixNet`).

* `LGT.ProductVacuum.mem_fermionMatrixNet_iff`: the regions in terms of matrix elements.
* `LGT.ProductVacuum.isTraceNet_fermionMatrixNet`: **the diagonal elements of an operator depend
  only on the states of the sites in its region**, although the operator has strings that pass
  through the other sites. So the trace of a product of operators of disjoint regions factorizes.
* `LGT.ProductVacuum.compressMatrix_mem_fermionMatrixNet`: the restriction to finitely many states
  of an operator with infinitely many states of a site.
* `LGT.ProductVacuum.vacuumPart`: the part of a matrix with a set `G` of sites in the vacuum. It is
  multiplicative for operators that do not lead out of the vacuum on `G`, and it does not act on `G`
  if the states of `G` are even.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Matrix Finset
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace ProductVacuum

section Hom

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The matrix of an operator of a finite-dimensional `ℓ²` space, as a map of algebras. -/
def matrixHom (Z : Type*) [Fintype Z] [DecidableEq Z] :
    (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) →ₐ[ℂ] Matrix Z Z ℂ where
  toFun O := compressMatrix (Function.Embedding.refl Z) O
  map_one' := by
    ext x y
    refine (ketL2_apply y x).trans ?_
    rw [Matrix.one_apply]
    congr
  map_mul' O O' := compressMatrix_mul_of_conserve _ (fun _ x hx ↦ absurd rfl (hx x)) O'
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    ext x y
    rw [compressMatrix_apply, Matrix.algebraMap_matrix_apply]
    change c * ketL2 y x = _
    rw [ketL2_apply]
    split_ifs <;> simp

theorem matrixHom_apply (O : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (x y : Z) :
    matrixHom Z O x y = O (ketL2 y) x := rfl

/-- Every matrix is the matrix of an operator. -/
theorem matrixHom_surjective : Function.Surjective (matrixHom Z) := fun M ↦ by
  refine ⟨∑ a, ∑ b, M a b • (innerSL ℂ (ketL2 b)).smulRight (ketL2 a), ?_⟩
  ext x y
  rw [matrixHom_apply]
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_ketL2]
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
  simp

end Hom

variable {𝔼 F : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype F] [DecidableEq F]
  {p : 𝔼 → F → ZMod 2} {r : 𝔼 → 𝔼 → Prop} [DecidableRel r]

/-- **The net of the even operators of fermions on finitely many states of every site.** -/
def fermionMatrixNet (hr : IsOddOrder (X := fun _ : 𝔼 ↦ F) p r) :
    LocalNet ℂ 𝔼 (Matrix (𝔼 → F) (𝔼 → F) ℂ) where
  region S := (fermionRegion p r S).map (matrixHom (𝔼 → F))
  mono _ _ h := Subalgebra.map_mono (fermionRegion_mono h)
  commute_of_disjoint S S' h := by
    rintro _ ⟨O, hO, rfl⟩ _ ⟨O', hO', rfl⟩
    exact (commute_of_mem_fermionRegion hr h hO hO').map (matrixHom (𝔼 → F))

variable {hr : IsOddOrder (X := fun _ : 𝔼 ↦ F) p r}

/-- **The regions in terms of matrix elements.** -/
theorem mem_fermionMatrixNet_iff {S : Finset 𝔼} {M : Matrix (𝔼 → F) (𝔼 → F) ℂ} :
    M ∈ (fermionMatrixNet hr).region S ↔
      ((∀ x y : 𝔼 → F, (∃ e ∉ S, x e ≠ y e) → M x y = 0) ∧
      ∀ x y x' y' : 𝔼 → F, (∀ e ∈ S, x e = x' e) → (∀ e ∈ S, y e = y' e) →
        (∀ e ∉ S, x e = y e) → (∀ e ∉ S, x' e = y' e) →
        paritySign (cutExponent p r S x + cutExponent p r S y) * M x y =
          paritySign (cutExponent p r S x' + cutExponent p r S y') * M x' y') ∧
      ∀ x y, M x y ≠ 0 →
        parity (X := fun _ : 𝔼 ↦ F) p x = parity (X := fun _ : 𝔼 ↦ F) p y := by
  constructor
  · rintro ⟨O, hO, rfl⟩
    exact mem_fermionRegion_iff.1 hO
  · intro h
    obtain ⟨O, rfl⟩ := matrixHom_surjective M
    exact ⟨O, mem_fermionRegion_iff.2 h, rfl⟩

/-- **The diagonal elements of an even operator are local.** -/
theorem isTraceNet_fermionMatrixNet : IsTraceNet (fermionMatrixNet hr) where
  apply_eq_zero := fun {_ _} hO {x y} h ↦ (mem_fermionMatrixNet_iff.1 hO).1.1 x y h
  diag_congr := fun {_ _} hO {x y} h ↦ by
    have h1 := (mem_fermionMatrixNet_iff.1 hO).1.2 x x y y h h (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    rwa [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, paritySign_zero, one_mul,
        one_mul] at h1

theorem diagonal_mem_fermionMatrixNet (e : 𝔼) (g : F → ℂ) :
    diagonal (fun x : 𝔼 → F ↦ g (x e)) ∈ (fermionMatrixNet hr).region {e} := by
  refine mem_fermionMatrixNet_iff.2 ⟨⟨fun x y ⟨e', _, he⟩ ↦
    diagonal_apply_ne _ fun h ↦ he (by rw [h]), fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩, fun x y h ↦ ?_⟩
  · have hiff : x = y ↔ x' = y' := by
      constructor <;> intro h <;> funext e' <;> by_cases he : e' ∈ ({e} : Finset 𝔼)
      · rw [← h1 e' he, ← h2 e' he, h]
      · exact h4 e' he
      · rw [h1 e' he, h2 e' he, h]
      · exact h3 e' he
    by_cases hxy : x = y
    · have hxy' := hiff.1 hxy
      subst hxy hxy'
      rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, diagonal_apply_eq, diagonal_apply_eq,
        h1 e (mem_singleton_self e)]
    · rw [diagonal_apply_ne _ hxy, diagonal_apply_ne _ fun h ↦ hxy (hiff.2 h), mul_zero, mul_zero]
  · rw [by_contra fun hne ↦ h (diagonal_apply_ne _ hne)]

/-! ### The restriction to finitely many states -/

/-- The configurations with states in the finite set `F`. -/
def stateBox (𝔼 : Type*) {κ : Type*} (F : Finset κ) : (𝔼 → F) ↪ (𝔼 → κ) where
  toFun x e := x e
  inj' _ _ h := funext fun e ↦ Subtype.ext (congrFun h e)

omit [Fintype F] [DecidableEq F] [Fintype 𝔼] [DecidableEq 𝔼] [DecidableRel r] in
theorem stateBox_apply {κ : Type*} (F : Finset κ) (x : 𝔼 → F) (e : 𝔼) :
    stateBox 𝔼 F x e = x e := rfl

omit [Fintype F] [DecidableEq F] in
/-- **The restriction of an even operator to finitely many states.** -/
theorem compressMatrix_mem_fermionMatrixNet {κ : Type*} [DecidableEq κ] {F : Finset κ}
    {p : 𝔼 → κ → ZMod 2} (hr : IsOddOrder (X := fun _ : 𝔼 ↦ F) (fun e x ↦ p e x) r)
    {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ fermionRegion p r S) :
    compressMatrix (stateBox 𝔼 F) O ∈ (fermionMatrixNet hr).region S := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_fermionRegion_iff.1 hO
  refine mem_fermionMatrixNet_iff.2 ⟨⟨fun x y ⟨e, he, hne⟩ ↦ h1 _ _ ⟨e, he, fun h ↦
    hne (Subtype.ext h)⟩, fun x y x' y' g1 g2 g3 g4 ↦ ?_⟩, fun x y h ↦ h3 _ _ h⟩
  exact h2 _ _ _ _ (fun e he ↦ congrArg Subtype.val (g1 e he))
    (fun e he ↦ congrArg Subtype.val (g2 e he)) (fun e he ↦ congrArg Subtype.val (g3 e he))
    fun e he ↦ congrArg Subtype.val (g4 e he)

/-! ### The part with a vacuum -/

section Vacuum

/-- The configuration `x` with the sites in `G` in the state `v`. -/
def withVacuum (v : 𝔼 → F) (G : Finset 𝔼) (x : 𝔼 → F) : 𝔼 → F := G.piecewise v x

/-- **The part of a matrix with the sites of `G` in the vacuum**, as an operator on the other sites.
-/
def vacuumPart (v : 𝔼 → F) (G : Finset 𝔼) (M : Matrix (𝔼 → F) (𝔼 → F) ℂ) :
    Matrix (𝔼 → F) (𝔼 → F) ℂ :=
  .of fun x y ↦ if ∀ e ∈ G, x e = y e then M (withVacuum v G x) (withVacuum v G y) else 0

omit [Fintype 𝔼] [Fintype F] [DecidableEq F] in
theorem withVacuum_of_mem {v x : 𝔼 → F} {G : Finset 𝔼} {e : 𝔼} (h : e ∈ G) :
    withVacuum v G x e = v e := piecewise_eq_of_mem _ _ _ h

omit [Fintype 𝔼] [Fintype F] [DecidableEq F] in
theorem withVacuum_of_notMem {v x : 𝔼 → F} {G : Finset 𝔼} {e : 𝔼} (h : e ∉ G) :
    withVacuum v G x e = x e := piecewise_eq_of_notMem _ _ _ h

theorem vacuumPart_empty (v : 𝔼 → F) (M : Matrix (𝔼 → F) (𝔼 → F) ℂ) : vacuumPart v ∅ M = M := by
  ext x y
  simp [vacuumPart, withVacuum]

/-- **The part with a vacuum acts on the other sites only**, if the states of `G` are even. -/
theorem vacuumPart_mem (v : 𝔼 → F) {G S : Finset 𝔼} (hG : ∀ e ∈ G, ∀ a, p e a = 0)
    {M : Matrix (𝔼 → F) (𝔼 → F) ℂ} (hM : M ∈ (fermionMatrixNet hr).region S) :
    vacuumPart v G M ∈ (fermionMatrixNet hr).region (S \ G) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_fermionMatrixNet_iff.1 hM
  -- the sites of `G` do not contribute to the signs
  have hcut : ∀ x : 𝔼 → F, cutExponent p r (S \ G) x = cutExponent p r S (withVacuum v G x) :=
    fun x ↦ by
      have hp : ∀ e, p e (withVacuum v G x e) = p e (x e) := fun e ↦ by
        by_cases he : e ∈ G
        · rw [hG e he, hG e he]
        · rw [withVacuum_of_notMem he]
      rw [cutExponent, cutExponent, pairExponent, pairExponent]
      simp only [hp]
      refine (sum_subset (fun e he ↦ mem_compl.2 fun h ↦ mem_compl.1 he (mem_sdiff.1 h).1)
        fun e he he' ↦ sum_eq_zero fun e' _ ↦ ?_).symm.trans (sum_congr rfl fun e _ ↦
          sum_subset sdiff_subset fun e' he' h' ↦ ?_)
      · have h4 : e ∈ G := by
          by_contra h5
          exact mem_compl.1 he (mem_sdiff.2 ⟨not_not.1 fun h6 ↦ he' (mem_compl.2 h6), h5⟩)
        rw [hG e h4, zero_mul, ite_self]
      · have h4 : e' ∈ G := by
          by_contra h5
          exact h' (mem_sdiff.2 ⟨he', h5⟩)
        rw [hG e' h4, mul_zero, ite_self]
  refine mem_fermionMatrixNet_iff.2 ⟨⟨fun x y ⟨e, he, hne⟩ ↦ ?_, fun x y x' y' g1 g2 g3 g4 ↦ ?_⟩,
    fun x y h ↦ ?_⟩
  · rw [vacuumPart, of_apply]
    split_ifs with h4
    · have he' : e ∉ G := fun h5 ↦ hne (h4 e h5)
      refine h1 _ _ ⟨e, fun h5 ↦ he (mem_sdiff.2 ⟨h5, he'⟩), ?_⟩
      rwa [withVacuum_of_notMem he', withVacuum_of_notMem he']
    · rfl
  · have hx : ∀ e ∈ G, x e = y e := fun e he ↦ g3 e fun h ↦ (mem_sdiff.1 h).2 he
    have hx' : ∀ e ∈ G, x' e = y' e := fun e he ↦ g4 e fun h ↦ (mem_sdiff.1 h).2 he
    rw [vacuumPart, of_apply, of_apply, ite_eq_left hx, ite_eq_left hx', hcut, hcut, hcut, hcut]
    have key : ∀ {a b : 𝔼 → F} {A : Finset 𝔼}, (∀ e ∈ A, e ∉ G → a e = b e) → ∀ e ∈ A,
        withVacuum v G a e = withVacuum v G b e := fun h e he ↦ by
      by_cases hG' : e ∈ G
      · rw [withVacuum_of_mem hG', withVacuum_of_mem hG']
      · rw [withVacuum_of_notMem hG', withVacuum_of_notMem hG', h e he hG']
    refine h2 _ _ _ _ (key fun e he h ↦ g1 e (mem_sdiff.2 ⟨he, h⟩))
      (key fun e he h ↦ g2 e (mem_sdiff.2 ⟨he, h⟩)) (fun e he ↦ ?_) fun e he ↦ ?_
    · exact key (A := Sᶜ) (fun e he _ ↦ g3 e fun h ↦ mem_compl.1 he (mem_sdiff.1 h).1) e
        (mem_compl.2 he)
    · exact key (A := Sᶜ) (fun e he _ ↦ g4 e fun h ↦ mem_compl.1 he (mem_sdiff.1 h).1) e
        (mem_compl.2 he)
  · have hpar : ∀ x : 𝔼 → F, parity (X := fun _ : 𝔼 ↦ F) p (withVacuum v G x) =
        parity (X := fun _ : 𝔼 ↦ F) p x := fun x ↦ sum_congr rfl fun e _ ↦ by
      by_cases he : e ∈ G
      · rw [hG e he, hG e he]
      · rw [withVacuum_of_notMem he]
    rw [← hpar x, ← hpar y]
    rw [vacuumPart, of_apply] at h
    exact h3 _ _ fun h0 ↦ h (by rw [h0, ite_self])

/-- Only the sites of the region matter for the part with a vacuum. -/
theorem vacuumPart_inter (v : 𝔼 → F) {G S : Finset 𝔼} (hG : ∀ e ∈ G, ∀ a, p e a = 0)
    {M : Matrix (𝔼 → F) (𝔼 → F) ℂ} (hM : M ∈ (fermionMatrixNet hr).region S) :
    vacuumPart v G M = vacuumPart v (G ∩ S) M := by
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_fermionMatrixNet_iff.1 hM
  have hin : ∀ (x : 𝔼 → F), ∀ e ∈ S, withVacuum v G x e = withVacuum v (G ∩ S) x e :=
      fun x e he ↦ by
    by_cases hG' : e ∈ G
    · rw [withVacuum_of_mem hG', withVacuum_of_mem (mem_inter.2 ⟨hG', he⟩)]
    · rw [withVacuum_of_notMem hG', withVacuum_of_notMem fun h ↦ hG' (mem_inter.1 h).1]
  have hcut : ∀ x : 𝔼 → F, cutExponent p r S (withVacuum v G x) =
      cutExponent p r S (withVacuum v (G ∩ S) x) := fun x ↦ by
    have hp : ∀ G' ⊆ G, ∀ e, p e (withVacuum v G' x e) = p e (x e) := fun G' hG' e ↦ by
      by_cases he : e ∈ G'
      · rw [hG e (hG' he), hG e (hG' he)]
      · rw [withVacuum_of_notMem he]
    rw [cutExponent, pairExponent, pairExponent]
    simp only [hp G subset_rfl, hp (G ∩ S) inter_subset_left]
  ext x y
  rw [vacuumPart, vacuumPart, of_apply, of_apply]
  by_cases hxy : ∀ e ∈ G, x e = y e
  · rw [ite_eq_left hxy, ite_eq_left fun e he ↦ hxy e (mem_inter.1 he).1]
    by_cases hoff : ∀ e ∉ S, x e = y e
    · have h4 := h2 _ _ _ _ (hin x) (hin y) (fun e he ↦ by
        by_cases h : e ∈ G
        · rw [withVacuum_of_mem h, withVacuum_of_mem h]
        · rw [withVacuum_of_notMem h, withVacuum_of_notMem h, hoff e he]) fun e he ↦ by
        have h : e ∉ G ∩ S := fun h ↦ he (mem_inter.1 h).2
        rw [withVacuum_of_notMem h, withVacuum_of_notMem h, hoff e he]
      rw [hcut, hcut] at h4
      exact mul_left_cancel₀ (paritySign_ne_zero _) h4
    · push Not at hoff
      obtain ⟨e, he, hne⟩ := hoff
      have h : e ∉ G := fun h ↦ hne (hxy e h)
      have h' : e ∉ G ∩ S := fun h ↦ he (mem_inter.1 h).2
      rw [h1 _ _ ⟨e, he, by rwa [withVacuum_of_notMem h, withVacuum_of_notMem h]⟩,
        h1 _ _ ⟨e, he, by rwa [withVacuum_of_notMem h', withVacuum_of_notMem h']⟩]
  · rw [ite_eq_right hxy]
    push Not at hxy
    obtain ⟨e, he, hne⟩ := hxy
    split_ifs with h4
    · have heS : e ∉ S := fun h ↦ hne (h4 e (mem_inter.2 ⟨he, h⟩))
      have h' : e ∉ G ∩ S := fun h ↦ heS (mem_inter.1 h).2
      rw [h1 _ _ ⟨e, heS, by rwa [withVacuum_of_notMem h', withVacuum_of_notMem h']⟩]
    · rfl

/-- The matrix does not connect the vacuum of a site of `G` with other states. -/
def KeepsVacuum (v : 𝔼 → F) (G : Finset 𝔼) (M : Matrix (𝔼 → F) (𝔼 → F) ℂ) : Prop :=
  ∀ x y, M x y ≠ 0 → ∀ e ∈ G, (x e = v e ↔ y e = v e)

theorem vacuumPart_mul (v : 𝔼 → F) {G : Finset 𝔼} {M N : Matrix (𝔼 → F) (𝔼 → F) ℂ}
    (hM : KeepsVacuum v G M) : vacuumPart v G (M * N) = vacuumPart v G M * vacuumPart v G N := by
  ext x y
  rw [vacuumPart, of_apply]
  split_ifs with hxy
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (sum_bij_ne_zero (fun z _ _ ↦ G.piecewise x z) (fun _ _ _ ↦ mem_univ _)
      (fun z hz h z' hz' h' heq ↦ ?_) (fun z hz h ↦ ?_) fun z hz h ↦ ?_)
    · have h1 := hM _ _ (left_ne_zero_of_mul h)
      have h1' := hM _ _ (left_ne_zero_of_mul h')
      funext e
      by_cases he : e ∈ G
      · rw [(h1 e he).1 (withVacuum_of_mem he), (h1' e he).1 (withVacuum_of_mem he)]
      · have h2 := congrFun heq e
        rwa [piecewise_eq_of_notMem _ _ _ he, piecewise_eq_of_notMem _ _ _ he] at h2
    · rw [vacuumPart, vacuumPart, of_apply, of_apply] at h
      have h3 : ∀ e ∈ G, x e = z e := by
        by_contra h3
        rw [ite_eq_right h3, zero_mul] at h
        exact h rfl
      have h4 : ∀ e ∈ G, z e = y e := fun e he ↦ (h3 e he).symm.trans (hxy e he)
      rw [ite_eq_left h3, ite_eq_left h4] at h
      refine ⟨withVacuum v G z, mem_univ _, h, funext fun e ↦ ?_⟩
      by_cases he : e ∈ G
      · rw [piecewise_eq_of_mem _ _ _ he, h3 e he]
      · rw [piecewise_eq_of_notMem _ _ _ he, withVacuum_of_notMem he]
    · have h1 := hM _ _ (left_ne_zero_of_mul h)
      have h2 : withVacuum v G (G.piecewise x z) = z := funext fun e ↦ by
        by_cases he : e ∈ G
        · rw [withVacuum_of_mem he, (h1 e he).1 (withVacuum_of_mem he)]
        · rw [withVacuum_of_notMem he, piecewise_eq_of_notMem _ _ _ he]
      have h3 : ∀ e ∈ G, x e = G.piecewise x z e := fun e he ↦
        (piecewise_eq_of_mem _ _ _ he).symm
      rw [vacuumPart, vacuumPart, of_apply, of_apply, h2, ite_eq_left h3,
        ite_eq_left fun e he ↦ (h3 e he).symm.trans (hxy e he)]
  · rw [Matrix.mul_apply]
    refine (sum_eq_zero fun z _ ↦ ?_).symm
    rw [vacuumPart, vacuumPart, of_apply, of_apply]
    by_cases h3 : ∀ e ∈ G, x e = z e
    · rw [ite_eq_right (c := ∀ e ∈ G, z e = y e) fun h4 ↦ hxy fun e he ↦ (h3 e he).trans (h4 e he),
        mul_zero]
    · rw [ite_eq_right h3, zero_mul]

theorem conjTranspose_vacuumPart (v : 𝔼 → F) (G : Finset 𝔼) (M : Matrix (𝔼 → F) (𝔼 → F) ℂ) :
    (vacuumPart v G M)ᴴ = vacuumPart v G Mᴴ := by
  ext x y
  rw [conjTranspose_apply, vacuumPart, vacuumPart, of_apply, of_apply, conjTranspose_apply]
  by_cases h : ∀ e ∈ G, y e = x e
  · rw [ite_eq_left h, ite_eq_left fun e he ↦ (h e he).symm]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h fun e he ↦ (h' e he).symm, star_zero]

/-- If the sites of `G` are in the vacuum, a matrix reduces to its part with this vacuum. -/
theorem mul_siteDiagonal_vacuumFactor (v : 𝔼 → F) {G : Finset 𝔼}
    {M : Matrix (𝔼 → F) (𝔼 → F) ℂ} (hM : KeepsVacuum v G M) :
    M * siteDiagonal (X := fun _ : 𝔼 ↦ F) (vacuumFactor (X := fun _ : 𝔼 ↦ F) v G) =
      vacuumPart v G M *
        siteDiagonal (X := fun _ : 𝔼 ↦ F) (vacuumFactor (X := fun _ : 𝔼 ↦ F) v G) := by
  ext x y
  rw [siteDiagonal, mul_diagonal, mul_diagonal, prod_vacuumFactor (X := fun _ : 𝔼 ↦ F)]
  split_ifs with hy
  · congr 1
    rw [vacuumPart, of_apply]
    have hy' : withVacuum v G y = y := funext fun e ↦ by
      by_cases he : e ∈ G
      · rw [withVacuum_of_mem he, hy e he]
      · rw [withVacuum_of_notMem he]
    split_ifs with h
    · have hx' : withVacuum v G x = x := funext fun e ↦ by
        by_cases he : e ∈ G
        · rw [withVacuum_of_mem he, h e he, hy e he]
        · rw [withVacuum_of_notMem he]
      rw [hx', hy']
    · by_contra h0
      exact h fun e he ↦ ((hM x y h0 e he).2 (hy e he)).trans (hy e he).symm
  · rw [mul_zero, mul_zero]

end Vacuum

end ProductVacuum

end LGT

end
