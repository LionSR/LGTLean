/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.MatrixRepresentation
import Mathlib.RepresentationTheory.Character
import QICLean.Algebra.Kronecker.PiKroneckerRange

/-!
# Invariants of a product of matrix representations

Let `R_v : G →* M_{X_v}(ℂ)` be a finite family of matrix representations of a group `G`. The
product group `Π_v G` acts on the functions on `Π_v X_v` by the Kronecker product
`k ↦ ⊗_v R_v(k_v)` (`Matrix.piKroneckerHom`), each factor acting on its own variable. For any
group `G`, finite or not, the invariant vectors of this action are spanned by the product vectors
`b ↦ Π_v ι_v(b_v)` of invariant vectors `ι_v` of the factors, and their dimension is the product
of the dimensions of the invariants of the factors. In tensor language: the invariants of a
tensor product of representations of a product group acting factorwise are the tensor product of
the invariants.

The proof is algebraic and uses no averaging, so it applies to compact groups such as `SU(2)` as
well as to finite groups. Acting by `R_a(g)` at the vertex `a` alone, an invariant vector `C`
has every slice `z ↦ C(x with x_a replaced by z)` invariant under `R_a`
(`Matrix.slice_mem_invariants`). Hence any matrix `P_a` that fixes the invariants of `R_a` and
has its columns among them fixes every slice of `C`, so `⊗_v P_v` fixes `C`
(`Matrix.piKronecker_mulVec_eq_self_of_slice`, from QICLean), and
expanding `C = (⊗_v P_v) C` in the columns of `⊗_v P_v` writes `C` as a combination of products
of invariant vectors. The dimension follows from the linear independence of products of linearly
independent families (`Matrix.linearIndependent_prod`). For a finite group, the dimension of the
invariants of one representation is also the average of its character
(`Representation.finrank_invariants_mulVecRepresentation`).

The file also names the contragredient `g ↦ D(g⁻¹)ᵀ` of a matrix representation
(`Matrix.dualHom`), the representation on the dual space written in the dual basis, and the
matrices `M` with `S(h) M = M S'(h)` intertwining two matrix representations
(`Matrix.repIntertwiners`), which are the invariants of `S ⊗ S'^∨`
(`Matrix.mem_repIntertwiners_iff`). For representations of a product group that become Kronecker
products after a regrouping `φ` of their indices, the invariants and the intertwiners are thus
spanned by products of invariants of the factors
(`Matrix.invariants_eq_span_of_eq_submatrix`, `Matrix.repIntertwiners_eq_span_of_eq_submatrix`).

The statements mention no gauge theory. They live in this layer only until they move to QICLean
(`QICLean/Representation/`), together with `Matrix.mulVecRepresentation`
(`docs/plan.md`, section 5.3).

## Main definitions

* `Matrix.dualHom` — the contragredient `g ↦ D(g⁻¹)ᵀ` of `D : G →* M_n(R)`.
* `Matrix.piKroneckerHom` — `k ↦ ⊗_v R_v(k_v)`, a representation of `Π_v G`.
* `Matrix.kroneckerHom` — the Kronecker product `h ↦ R(h) ⊗ R'(h)` of two representations.
* `Matrix.repIntertwiners` — the matrices intertwining two matrix representations.
* `LGT.pairEquiv` — the pairing of two regroupings of indices by vertices.

## Main results

* `Matrix.kronecker_dualHom_mulVec` — `S ⊗ D^∨(h)` acts on a matrix `M` as `M ↦ S M D(h⁻¹)`.
* `Matrix.prod_mem_invariants_piKroneckerHom` — a product of invariant vectors is invariant.
* `Matrix.slice_mem_invariants` — the slices of an invariant vector are invariant.
* `Matrix.invariants_piKroneckerHom_eq_span` — the invariants are spanned by such products, for
  any group.
* `Matrix.linearIndependent_prod` — products of linearly independent families are linearly
  independent.
* `Matrix.finrank_invariants_piKroneckerHom` — the dimension of the invariants is the product of
  the dimensions of the invariants of the factors, for any group.
* `Representation.finrank_invariants_mulVecRepresentation` — the dimension of the invariants of a
  matrix representation of a finite group is the average of its trace.
* `Matrix.mem_repIntertwiners_iff` — intertwiners are the invariants of `S ⊗ S'^∨`.
* `Matrix.invariants_eq_span_of_eq_submatrix`, `Matrix.finrank_invariants_of_eq_submatrix`,
  `Matrix.repIntertwiners_eq_span_of_eq_submatrix`,
  `Matrix.finrank_repIntertwiners_of_eq_submatrix` — the invariants and the intertwiners of
  Kronecker products written in regrouped indices, and their dimensions.
-/

open scoped Matrix Kronecker

noncomputable section

namespace Matrix

section Dual

variable {R G n : Type*} [CommRing R] [Group G] [Fintype n] [DecidableEq n]

/-- **The contragredient** `g ↦ D(g⁻¹)ᵀ` of a matrix representation: the representation on the
dual space, written in the dual basis. -/
def dualHom (D : G →* Matrix n n R) : G →* Matrix n n R where
  toFun g := (D g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by
    change (D (g * h)⁻¹)ᵀ = (D g⁻¹)ᵀ * (D h⁻¹)ᵀ
    rw [_root_.mul_inv_rev, map_mul, transpose_mul]

@[simp]
theorem dualHom_apply (D : G →* Matrix n n R) (g : G) : dualHom D g = (D g⁻¹)ᵀ :=
  rfl

/-- **The action of `S ⊗ D^∨` on a matrix written as a vector**:
`(S ⊗ D^∨(h)) vec(M) = vec(S M D(h⁻¹))`, the contragredient acting on the column index. -/
theorem kronecker_dualHom_mulVec {m : Type*} [Fintype m] (S : Matrix m m R)
    (D : G →* Matrix n n R) (h : G) (M : Matrix m n R) :
    (S ⊗ₖ dualHom D h) *ᵥ (fun p : m × n ↦ M p.1 p.2) = fun p ↦ (S * M * D h⁻¹) p.1 p.2 := by
  funext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, dualHom_apply,
    transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end Dual

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- **The Kronecker product of a family of matrix representations**, a representation of the
product group: `k ↦ ⊗_v R_v(k_v)`, with entries `Π_v R_v(k_v)_{x_v y_v}`. -/
def piKroneckerHom (R : ∀ v, G →* Matrix (X v) (X v) ℂ) :
    (V → G) →* Matrix (∀ v, X v) (∀ v, X v) ℂ where
  toFun k := piKronecker fun v ↦ R v (k v)
  map_one' := by simp
  map_mul' k k' := by simp [piKronecker_mul]

@[simp]
theorem piKroneckerHom_apply (R : ∀ v, G →* Matrix (X v) (X v) ℂ) (k : V → G) :
    piKroneckerHom R k = piKronecker fun v ↦ R v (k v) :=
  rfl

/-- **A product of invariant vectors is invariant** under the Kronecker product of the
representations. -/
theorem prod_mem_invariants_piKroneckerHom (R : ∀ v, G →* Matrix (X v) (X v) ℂ)
    {T : ∀ v, X v → ℂ} (hT : ∀ v, T v ∈ (mulVecRepresentation (R v)).invariants) :
    (fun b ↦ ∏ v, T v (b v)) ∈ (mulVecRepresentation (piKroneckerHom R)).invariants := by
  intro k
  rw [mulVecRepresentation_apply, piKroneckerHom_apply, piKronecker_mulVec_prod]
  funext b
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← mulVecRepresentation_apply, hT v (k v)]

/-- The product action of the element equal to `g` at the vertex `a` and to `1` elsewhere is the
Kronecker product of `R_a(g)` at the factor `a` with the identity at the others. -/
theorem piKroneckerHom_mulSingle (R : ∀ v, G →* Matrix (X v) (X v) ℂ) (a : V) (g : G) :
    piKroneckerHom R (Pi.mulSingle a g) =
      piKronecker (Function.update (fun v ↦ (1 : Matrix (X v) (X v) ℂ)) a (R a g)) := by
  rw [piKroneckerHom_apply]
  congr 1
  funext v
  by_cases hv : v = a
  · subst hv
    simp
  · simp [hv]

/-- **The slices of an invariant vector are invariant**: for every `x`, the function
`z ↦ C(x with x_a replaced by z)` is invariant under `R_a`. -/
theorem slice_mem_invariants {R : ∀ v, G →* Matrix (X v) (X v) ℂ} {C : (∀ v, X v) → ℂ}
    (hC : C ∈ (mulVecRepresentation (piKroneckerHom R)).invariants) (a : V) (x : ∀ v, X v) :
    (fun z ↦ C (Function.update x a z)) ∈ (mulVecRepresentation (R a)).invariants := by
  intro g
  funext z
  rw [mulVecRepresentation_apply]
  have h := congrFun (hC (Pi.mulSingle a g)) (Function.update x a z)
  rw [mulVecRepresentation_apply, piKroneckerHom_mulSingle,
    piKronecker_update_one_mulVec_apply] at h
  simpa only [Function.update_idem, Function.update_self, mulVec, dotProduct] using h

/-- A matrix projecting onto a subspace: its columns lie in `W` and it fixes `W`. -/
theorem exists_mulVec_mem_and_fix {n : Type*} [Fintype n] (W : Submodule ℂ (n → ℂ)) :
    ∃ P : Matrix n n ℂ, (∀ u, P *ᵥ u ∈ W) ∧ ∀ w ∈ W, P *ᵥ w = w := by
  classical
  obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  refine ⟨LinearMap.toMatrix' (W.subtype ∘ₗ g), fun u ↦ ?_, fun w hw ↦ ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact (g u).property
  · rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
    exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨w, hw⟩)

/-- **The invariants of a Kronecker product of representations of a product group are spanned by
the products of invariant vectors**, for any group. Each slice of an invariant vector in the
variable `a` is invariant under `R_a` (`Matrix.slice_mem_invariants`), so applying in the
variable `a` a projection `P_a` onto the invariants of `R_a` fixes it; hence the Kronecker
product of the projections fixes it, and expanding it in the columns of `⊗_v P_v` writes it as a
combination of products of invariant vectors. No averaging is needed. -/
theorem invariants_piKroneckerHom_eq_span (R : ∀ v, G →* Matrix (X v) (X v) ℂ) :
    (mulVecRepresentation (piKroneckerHom R)).invariants =
      Submodule.span ℂ {C | ∃ T : ∀ v, X v → ℂ,
        (∀ v, T v ∈ (mulVecRepresentation (R v)).invariants) ∧ C = fun b ↦ ∏ v, T v (b v)} := by
  refine le_antisymm (fun C hC ↦ ?_) (Submodule.span_le.mpr ?_)
  · choose P hPmem hPfix using fun v ↦
      exists_mulVec_mem_and_fix (mulVecRepresentation (R v)).invariants
    have hfix : piKronecker P *ᵥ C = C :=
      piKronecker_mulVec_eq_self_of_slice P C fun v τ ↦
        hPfix v _ (slice_mem_invariants hC v τ)
    have hC' : C = ∑ b, C b • fun x ↦ ∏ v, P v (x v) (b v) := by
      conv_lhs => rw [← hfix]
      funext x
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hC']
    refine Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨fun v y ↦ P v y (b v), fun v ↦ ?_, rfl⟩
    have h := hPmem v (Pi.single (b v) 1)
    rwa [mulVec_single_one] at h
  · rintro C ⟨T, hT, rfl⟩
    exact prod_mem_invariants_piKroneckerHom R hT

end Matrix

namespace Representation

variable {G : Type*} [Group G] [Fintype G] {m : Type*} [Fintype m] [DecidableEq m]

/-- **The dimension of the invariants of a matrix representation of a finite group is the
average of its trace**, `dim Inv = |G|⁻¹ Σ_g tr D(g)`. -/
theorem finrank_invariants_mulVecRepresentation (D : G →* Matrix m m ℂ) :
    (Module.finrank ℂ (Matrix.mulVecRepresentation D).invariants : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g, (D g).trace := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by rw [← Fintype.card_eq_nat_card]; exact_mod_cast Fintype.card_ne_zero)
  rw [← card_inv_mul_sum_char_eq_finrank, Fintype.card_eq_nat_card]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact Matrix.trace_mulVecLin_eq (D g)

end Representation

namespace Matrix

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

omit [DecidableEq V] in
/-- **Products of linearly independent families are linearly independent**: if every `b_v` is a
linearly independent family of functions on `X_v`, the functions `x ↦ Π_v b_v(σ_v)(x_v)`, one for
every choice `σ`, are linearly independent. -/
theorem linearIndependent_prod {Y : V → Type*} [∀ v, Finite (Y v)] {κ : V → Type*}
    {b : ∀ v, κ v → Y v → ℂ} (hb : ∀ v, LinearIndependent ℂ (b v)) :
    LinearIndependent ℂ fun σ : (∀ v, κ v) ↦ fun x : ∀ v, Y v ↦ ∏ v, b v (σ v) (x v) := by
  classical
  have : ∀ v, Fintype (Y v) := fun v ↦ Fintype.ofFinite _
  -- functionals dual to every family
  have hdual : ∀ v, ∃ φ : κ v → (Y v → ℂ) →ₗ[ℂ] ℂ,
      ∀ i i', φ i (b v i') = if i = i' then 1 else 0 := by
    intro v
    obtain ⟨g, hg⟩ := (Submodule.span ℂ (Set.range (b v))).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    refine ⟨fun i ↦ Finsupp.lapply i ∘ₗ (hb v).repr ∘ₗ g, fun i i' ↦ ?_⟩
    have hg' : g (b v i') = ⟨b v i', Submodule.subset_span ⟨i', rfl⟩⟩ :=
      LinearMap.congr_fun hg ⟨b v i', Submodule.subset_span ⟨i', rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg', (hb v).repr_eq_single i' _ rfl,
      Finsupp.lapply_apply, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  choose φ hφ using hdual
  -- the dual vector of a choice `σ`
  set w : (∀ v, κ v) → (∀ v, Y v) → ℂ :=
    fun σ x ↦ ∏ v, φ v (σ v) fun y ↦ if x v = y then 1 else 0
  have hw : ∀ σ τ, (fun x ↦ ∏ v, b v (τ v) (x v)) ⬝ᵥ w σ = if σ = τ then 1 else 0 := by
    intro σ τ
    simp only [dotProduct, w, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun v y ↦ b v (τ v) y * φ v (σ v) fun y' ↦ if y = y' then 1 else 0]
    have h : ∀ v, ∑ y, b v (τ v) y * φ v (σ v) (fun y' ↦ if y = y' then 1 else 0) =
        if σ v = τ v then 1 else 0 := by
      intro v
      rw [← hφ v (σ v) (τ v), LinearMap.pi_apply_eq_sum_univ (φ v (σ v)) (b v (τ v))]
      rfl
    simp only [h, Fintype.prod_boole, ← funext_iff]
  rw [linearIndependent_iff']
  intro s c hs σ hσ
  have h := congrArg (· ⬝ᵥ w σ) hs
  simpa [sum_dotProduct, smul_dotProduct, hw, hσ] using h

/-- **The dimension of the invariants of a Kronecker product of representations of a product
group is the product of the dimensions of the invariants of the factors**, for any group: the
products of basis vectors of the invariants of the factors are linearly independent
(`Matrix.linearIndependent_prod`) and span the invariants
(`Matrix.invariants_piKroneckerHom_eq_span`). -/
theorem finrank_invariants_piKroneckerHom (R : ∀ v, G →* Matrix (X v) (X v) ℂ) :
    Module.finrank ℂ (mulVecRepresentation (piKroneckerHom R)).invariants =
      ∏ v, Module.finrank ℂ (mulVecRepresentation (R v)).invariants := by
  obtain ⟨b⟩ : Nonempty (∀ v, Module.Basis (Fin (Module.finrank ℂ
      (mulVecRepresentation (R v)).invariants)) ℂ (mulVecRepresentation (R v)).invariants) :=
    ⟨fun v ↦ Module.finBasis ℂ _⟩
  have hb : ∀ v, LinearIndependent ℂ fun i ↦ (b v i : X v → ℂ) := fun v ↦
    (b v).linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hli := linearIndependent_prod hb
  have hspan : (mulVecRepresentation (piKroneckerHom R)).invariants =
      Submodule.span ℂ (Set.range fun (σ : ∀ v, Fin _) (x : ∀ v, X v) ↦
        ∏ v, (b v (σ v) : X v → ℂ) (x v)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [invariants_piKroneckerHom_eq_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨T, hT, rfl⟩
      have hT' : ∀ v y, T v y = ∑ i, (b v).repr ⟨T v, hT v⟩ i * (b v i : X v → ℂ) y := by
        intro v y
        have h := congrFun (congrArg Subtype.val ((b v).sum_repr ⟨T v, hT v⟩)) y
        rw [Submodule.coe_sum] at h
        simp only [Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
        exact h.symm
      have hexp : (fun x : ∀ v, X v ↦ ∏ v, T v (x v)) = ∑ σ : ∀ v, Fin _,
          (∏ v, (b v).repr ⟨T v, hT v⟩ (σ v)) •
            fun x : ∀ v, X v ↦ ∏ v, (b v (σ v) : X v → ℂ) (x v) := by
        funext x
        simp only [hT', Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.prod_mul_distrib]
      rw [hexp]
      exact Submodule.sum_mem _ fun σ _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
    · rintro _ ⟨σ, rfl⟩
      exact prod_mem_invariants_piKroneckerHom R fun v ↦ (b v (σ v)).property
  rw [hspan, finrank_span_eq_card hli, Fintype.card_pi]
  simp

end Matrix

namespace LGT

variable {V : Type*} {X Y : V → Type*}

/-- **The pairing of two regroupings of indices by vertices**: from `φ : ι ≃ Π_v X_v` and
`φ' : ι' ≃ Π_v Y_v`, the regrouping `(a, a') ↦ (v ↦ (φ a v, φ' a' v))`. -/
def pairEquiv {ι ι' : Type*} (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v) :
    ι × ι' ≃ ∀ v, X v × Y v :=
  (φ.prodCongr φ').trans (Equiv.arrowProdEquivProdArrow V X Y).symm

theorem pairEquiv_apply {ι ι' : Type*} (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v) (p : ι × ι')
    (v : V) : pairEquiv φ φ' p v = (φ p.1 v, φ' p.2 v) :=
  rfl

end LGT

namespace Matrix

variable {G : Type*} [Group G]

section Intertwiners

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The Kronecker product of two matrix representations**, `h ↦ R(h) ⊗ R'(h)`. -/
def kroneckerHom (R : G →* Matrix X X ℂ) (R' : G →* Matrix Y Y ℂ) :
    G →* Matrix (X × Y) (X × Y) ℂ where
  toFun h := R h ⊗ₖ R' h
  map_one' := by simp
  map_mul' h h' := by rw [map_mul, map_mul, mul_kronecker_mul]

@[simp]
theorem kroneckerHom_apply (R : G →* Matrix X X ℂ) (R' : G →* Matrix Y Y ℂ) (h : G) :
    kroneckerHom R R' h = R h ⊗ₖ R' h :=
  rfl

/-- **The intertwiners of two matrix representations** `S` and `S'` of a group: the matrices `M`
with `S(h) M = M S'(h)` for every `h`. -/
def repIntertwiners (S : G →* Matrix X X ℂ) (S' : G →* Matrix Y Y ℂ) :
    Submodule ℂ (Matrix X Y ℂ) where
  carrier := {M | ∀ h, S h * M = M * S' h}
  add_mem' {M M'} hM hM' h := by rw [Matrix.mul_add, Matrix.add_mul, hM h, hM' h]
  zero_mem' h := by rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' c M hM h := by rw [Matrix.mul_smul, Matrix.smul_mul, hM h]

theorem mem_repIntertwiners {S : G →* Matrix X X ℂ} {S' : G →* Matrix Y Y ℂ}
    (M : Matrix X Y ℂ) : M ∈ repIntertwiners S S' ↔ ∀ h, S h * M = M * S' h :=
  Iff.rfl

/-- **Intertwiners are the invariants of `S ⊗ S'^∨`**: `S(h) M = M S'(h)` for every `h` exactly
when the matrix `M`, read as a vector of its row and column indices, is invariant under
`S ⊗ S'^∨`. -/
theorem mem_repIntertwiners_iff (S : G →* Matrix X X ℂ) (S' : G →* Matrix Y Y ℂ)
    (M : Matrix X Y ℂ) :
    M ∈ repIntertwiners S S' ↔
      (fun p : X × Y ↦ M p.1 p.2) ∈
        (mulVecRepresentation (kroneckerHom S (dualHom S'))).invariants := by
  simp only [Representation.mem_invariants, mulVecRepresentation_apply, kroneckerHom_apply,
    kronecker_dualHom_mulVec, mem_repIntertwiners]
  refine forall_congr' fun h ↦ ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · rw [hM, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · have hM' : S h * M * S' h⁻¹ = M := by
      ext a a'
      exact congrFun hM (a, a')
    calc S h * M = S h * M * S' h⁻¹ * S' h := by
          rw [Matrix.mul_assoc _ (S' h⁻¹), ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
      _ = M * S' h := by rw [hM']

/-- The intertwiners of `S` and `S'` are the matrices of the invariant vectors of `S ⊗ S'^∨`. -/
theorem repIntertwiners_eq_map (S : G →* Matrix X X ℂ) (S' : G →* Matrix Y Y ℂ) :
    repIntertwiners S S' =
      (mulVecRepresentation (kroneckerHom S (dualHom S'))).invariants.map
        ((LinearEquiv.curry ℂ ℂ X Y).trans (Matrix.ofLinearEquiv ℂ) : _ →ₗ[ℂ] _) := by
  ext M
  rw [Submodule.mem_map_equiv, mem_repIntertwiners_iff]
  rfl

/-- **The invariants of a representation written in relabelled indices**: if `S(h)` is `S'(h)` with
its indices relabelled by `φ`, the invariants of `S` are those of `S'` read through `φ`. -/
theorem invariants_eq_comap_of_eq_submatrix {S : G →* Matrix X X ℂ} {S' : G →* Matrix Y Y ℂ}
    (φ : X ≃ Y) (hS : ∀ h, S h = (S' h).submatrix φ φ) :
    (mulVecRepresentation S).invariants =
      (mulVecRepresentation S').invariants.comap
        (LinearEquiv.funCongrLeft ℂ ℂ φ.symm : _ →ₗ[ℂ] _) := by
  ext c
  simp only [Submodule.mem_comap, Representation.mem_invariants, mulVecRepresentation_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply, hS, submatrix_mulVec_equiv]
  exact forall_congr' fun h ↦ (Equiv.eq_comp_symm _ _ _).symm

end Intertwiners

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)] {ι ι' : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {S : (V → G) →* Matrix ι ι ℂ} {S' : (V → G) →* Matrix ι' ι' ℂ}
  {R : ∀ v, G →* Matrix (X v) (X v) ℂ} {R' : ∀ v, G →* Matrix (Y v) (Y v) ℂ}

/-- **The invariants of a representation of the product group that is a Kronecker product after
regrouping are spanned by products of invariants of the factors**, `a ↦ Π_v T_v(φ a v)`. -/
theorem invariants_eq_span_of_eq_submatrix (φ : ι ≃ ∀ v, X v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ) :
    (mulVecRepresentation S).invariants =
      Submodule.span ℂ {c | ∃ T : ∀ v, X v → ℂ,
        (∀ v, T v ∈ (mulVecRepresentation (R v)).invariants) ∧ c = fun a ↦ ∏ v, T v (φ a v)} := by
  rw [invariants_eq_comap_of_eq_submatrix φ hS, invariants_piKroneckerHom_eq_span,
    Submodule.comap_equiv_eq_map_symm, Submodule.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨T, hT, rfl⟩, rfl⟩

/-- **The dimension of the invariants of a representation of the product group that is a
Kronecker product after regrouping** is the product of the dimensions of the invariants of the
factors. -/
theorem finrank_invariants_of_eq_submatrix (φ : ι ≃ ∀ v, X v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ) :
    Module.finrank ℂ (mulVecRepresentation S).invariants =
      ∏ v, Module.finrank ℂ (mulVecRepresentation (R v)).invariants := by
  rw [invariants_eq_comap_of_eq_submatrix φ hS, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, finrank_invariants_piKroneckerHom]

/-- **The contragredient of a Kronecker product after regrouping** is the Kronecker product of the
contragredients, after the same regrouping. -/
theorem dualHom_eq_submatrix (φ : ι ≃ ∀ v, X v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ) (k : V → G) :
    dualHom S k = (piKroneckerHom (fun v ↦ dualHom (R v)) k).submatrix φ φ := by
  ext a a'
  simp [hS, transpose_apply]

/-- **The Kronecker product of two Kronecker products after regrouping** is the Kronecker product
over the vertices of the Kronecker products of the factors, after the paired regrouping
`LGT.pairEquiv`. -/
theorem kroneckerHom_eq_submatrix (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ)
    (hS' : ∀ k, S' k = (piKroneckerHom R' k).submatrix φ' φ') (k : V → G) :
    kroneckerHom S S' k =
      (piKroneckerHom (fun v ↦ kroneckerHom (R v) (R' v)) k).submatrix (LGT.pairEquiv φ φ')
        (LGT.pairEquiv φ φ') := by
  ext p q
  simp [hS, hS', kroneckerMap_apply, LGT.pairEquiv_apply, Finset.prod_mul_distrib]

/-- **A matrix intertwines two Kronecker products after regrouping exactly when, with its row and
column indices regrouped, it is invariant under the Kronecker product over the vertices of the
representations `R_v ⊗ R'^∨_v`.** -/
theorem mem_repIntertwiners_iff_of_eq_submatrix (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ)
    (hS' : ∀ k, S' k = (piKroneckerHom R' k).submatrix φ' φ') (M : Matrix ι ι' ℂ) :
    M ∈ repIntertwiners S S' ↔
      (fun c ↦ M (φ.symm fun v ↦ (c v).1) (φ'.symm fun v ↦ (c v).2)) ∈
        (mulVecRepresentation
          (piKroneckerHom fun v ↦ kroneckerHom (R v) (dualHom (R' v)))).invariants := by
  rw [mem_repIntertwiners_iff, invariants_eq_comap_of_eq_submatrix (LGT.pairEquiv φ φ')
    (kroneckerHom_eq_submatrix φ φ' hS (dualHom_eq_submatrix φ' hS'))]
  rfl

/-- **The intertwiners of two representations of the product group that are Kronecker products
after regrouping are spanned by products of intertwiners of the factors**: the matrices
`M(a, a') = Π_v T_v(φ a v, φ' a' v)` with `T_v` invariant under `R_v ⊗ R'^∨_v`. -/
theorem repIntertwiners_eq_span_of_eq_submatrix (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ)
    (hS' : ∀ k, S' k = (piKroneckerHom R' k).submatrix φ' φ') :
    repIntertwiners S S' =
      Submodule.span ℂ {M | ∃ T : ∀ v, X v × Y v → ℂ,
        (∀ v, T v ∈ (mulVecRepresentation (kroneckerHom (R v) (dualHom (R' v)))).invariants) ∧
          M = Matrix.of fun a a' ↦ ∏ v, T v (φ a v, φ' a' v)} := by
  rw [repIntertwiners_eq_map, invariants_eq_span_of_eq_submatrix (LGT.pairEquiv φ φ')
    (kroneckerHom_eq_submatrix φ φ' hS (dualHom_eq_submatrix φ' hS')), Submodule.map_span]
  congr 1
  ext M
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨T, hT, rfl⟩, rfl⟩

/-- **The dimension of the intertwiners of two Kronecker products after regrouping** is the
product over the vertices of the dimensions of the intertwiners of the factors. -/
theorem finrank_repIntertwiners_of_eq_submatrix (φ : ι ≃ ∀ v, X v) (φ' : ι' ≃ ∀ v, Y v)
    (hS : ∀ k, S k = (piKroneckerHom R k).submatrix φ φ)
    (hS' : ∀ k, S' k = (piKroneckerHom R' k).submatrix φ' φ') :
    Module.finrank ℂ (repIntertwiners S S') =
      ∏ v, Module.finrank ℂ
        (mulVecRepresentation (kroneckerHom (R v) (dualHom (R' v)))).invariants := by
  rw [repIntertwiners_eq_map, LinearEquiv.finrank_map_eq,
    finrank_invariants_of_eq_submatrix (LGT.pairEquiv φ φ')
      (kroneckerHom_eq_submatrix φ φ' hS (dualHom_eq_submatrix φ' hS'))]

/-- **The intertwiners of two Kronecker products of representations of a product group are spanned
by the products of intertwiners of the factors**, for any group. -/
theorem repIntertwiners_piKroneckerHom_eq_span (R : ∀ v, G →* Matrix (X v) (X v) ℂ)
    (R' : ∀ v, G →* Matrix (Y v) (Y v) ℂ) :
    repIntertwiners (piKroneckerHom R) (piKroneckerHom R') =
      Submodule.span ℂ {M | ∃ T : ∀ v, Matrix (X v) (Y v) ℂ,
        (∀ v, T v ∈ repIntertwiners (R v) (R' v)) ∧
          M = Matrix.of fun x y ↦ ∏ v, T v (x v) (y v)} := by
  rw [repIntertwiners_eq_span_of_eq_submatrix (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl)
    fun _ ↦ rfl]
  congr 1
  ext M
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨fun v ↦ Matrix.of fun a c ↦ T v (a, c),
      fun v ↦ (mem_repIntertwiners_iff _ _ _).mpr (hT v), rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨fun v p ↦ T v p.1 p.2, fun v ↦ (mem_repIntertwiners_iff _ _ _).mp (hT v), rfl⟩

end Matrix
