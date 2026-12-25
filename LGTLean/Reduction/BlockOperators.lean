/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensityProduct

/-!
# The ground state energy of a system made of blocks, for general operators

Let the basis vectors of a space `M` be labelled by the configurations `x = (r, (a_i)_i)` of a rest
and of finitely many copies `i ∈ ι` of a system `M₁` with configurations `a`. An operator `B` of `M`
acts on the copy `i` as `B₁` acts on `M₁` if it intertwines the maps `M₁ → M` that put a state of
`M₁` in the place `i` of a configuration (`LGT.FluxTail.blockMap`, `LGT.FluxTail.Intertwines`).

Let `B_i` act on the copy `i` as `H₁`. If the Hamiltonian `H` of `M` is at least `Σ_i B_i - C`, then

`E₀(H) ≥ |ι| E₀(H₁) - C`

(`LGT.FluxTail.card_mul_sub_le_groundEnergyOn`), and if its energy is at most that of `Σ_i B_i` in
the states in which the rest has a given configuration `r₀`, then

`E₀(H) ≤ |ι| E₀(H₁)`

(`LGT.FluxTail.groundEnergyOn_le_card_mul`). Both hold for the energies on the states of finite
support in given sets of configurations, so also for truncated theories.

*The argument.* A state `Ψ` of `M` is a sum of orthogonal states, one for every configuration `r` of
everything but the copy `i`, in each of which the copy is in a state `φ_r`, so that
`⟨Ψ, B_i Ψ⟩ = Σ_r ⟨φ_r, H₁ φ_r⟩` (`LGT.FluxTail.exists_blockDecomposition`). In a product state all
`φ_r` are multiples of the same state (`LGT.FluxTail.exists_productState`).

`LGTLean.Reduction.BlockEnergy` has the case of the Hamiltonians `Σ_e φ(l_e) - c Σ_k (T_k + T_k†)`
of an abelian group, whose ground states may be chosen nonnegative; here the operators are
arbitrary. The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.putBlock`, `LGT.FluxTail.blockMap` — a configuration, a state in one block.
* `LGT.FluxTail.Intertwines` — the operators that act on a block as given.

## Main results

* `LGT.FluxTail.exists_blockDecomposition` — the expectation values of the operators of a block.
* `LGT.FluxTail.exists_productState` — the product states.
* `LGT.FluxTail.groundEnergyOn_le_card_mul`, `LGT.FluxTail.card_mul_sub_le_groundEnergyOn` — **the
  ground state energy of a system made of blocks**.
-/

open scoped ComplexConjugate lp
open ManyBody

noncomputable section

namespace LGT

namespace FluxTail

open Finset

/-! ### Intertwined operators -/

section Intertwines

variable {M M₁ : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M₁] [Module ℂ M₁]
  {J : M₁ →ₗ[ℂ] M} {c c' : ℂ} {A B : Module.End ℂ M} {A₁ B₁ : Module.End ℂ M₁}

/-- **`A J = c J A₁`**: on the image of `J` the operator `A` acts as `A₁`, up to a factor `c`. -/
def Intertwines (J : M₁ →ₗ[ℂ] M) (c : ℂ) (A : Module.End ℂ M) (A₁ : Module.End ℂ M₁) : Prop :=
  ∀ φ, A (J φ) = c • J (A₁ φ)

namespace Intertwines

theorem one : Intertwines J 1 1 1 := fun φ ↦ by simp

theorem zero : Intertwines J c 0 0 := fun φ ↦ by simp

theorem mul (hA : Intertwines J c A A₁) (hB : Intertwines J c' B B₁) :
    Intertwines J (c * c') (A * B) (A₁ * B₁) := fun φ ↦ by
  rw [Module.End.mul_apply, hB φ, map_smul, hA, smul_smul, mul_comm c', Module.End.mul_apply]

theorem mul_one_left (hA : Intertwines J 1 A A₁) (hB : Intertwines J c B B₁) :
    Intertwines J c (A * B) (A₁ * B₁) := by
  simpa using hA.mul hB

theorem add (hA : Intertwines J c A A₁) (hB : Intertwines J c B B₁) :
    Intertwines J c (A + B) (A₁ + B₁) := fun φ ↦ by
  rw [LinearMap.add_apply, hA, hB, LinearMap.add_apply, map_add, smul_add]

theorem smul (z : ℂ) (hA : Intertwines J c A A₁) : Intertwines J c (z • A) (z • A₁) := fun φ ↦ by
  rw [LinearMap.smul_apply, hA, LinearMap.smul_apply, map_smul, smul_comm]

theorem sum {K : Type*} (s : Finset K) {A : K → Module.End ℂ M} {A₁ : K → Module.End ℂ M₁}
    (h : ∀ k ∈ s, Intertwines J c (A k) (A₁ k)) :
    Intertwines J c (∑ k ∈ s, A k) (∑ k ∈ s, A₁ k) := fun φ ↦ by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, smul_sum]
  exact sum_congr rfl fun k hk ↦ h k hk φ

/-- It is enough to compare the operators on a basis. -/
theorem of_basis {X₁ : Type*} (b₁ : Module.Basis X₁ ℂ M₁)
    (h : ∀ a, A (J (b₁ a)) = c • J (A₁ (b₁ a))) : Intertwines J c A A₁ := fun φ ↦
  LinearMap.congr_fun (b₁.ext (f₁ := A ∘ₗ J) (f₂ := c • (J ∘ₗ A₁)) h) φ

end Intertwines

end Intertwines

/-! ### Blocks -/

variable {ι X X₁ R M M₁ : Type*} [DecidableEq ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup M₁]
  [Module ℂ M₁] (σ : X ≃ R × (ι → X₁)) (b : Module.Basis X ℂ M) (b₁ : Module.Basis X₁ ℂ M₁)

/-- The configuration `x` with the copy `i` replaced by `a`. -/
def putBlock (i : ι) (x : X) (a : X₁) : X :=
  σ.symm ((σ x).1, Function.update (σ x).2 i a)

/-- **A state of the copy `i`** with everything else in the configuration `x`. -/
def blockMap (i : ι) (x : X) : M₁ →ₗ[ℂ] M :=
  b₁.constr ℂ fun a ↦ b (putBlock σ i x a)

@[simp]
theorem blockMap_basis (i : ι) (x : X) (a : X₁) :
    blockMap σ b b₁ i x (b₁ a) = b (putBlock σ i x a) :=
  b₁.constr_basis ℂ _ a

@[simp]
theorem equiv_putBlock (i : ι) (x : X) (a : X₁) :
    σ (putBlock σ i x a) = ((σ x).1, Function.update (σ x).2 i a) := by
  simp [putBlock]

@[simp]
theorem putBlock_putBlock (i : ι) (x : X) (a a' : X₁) :
    putBlock σ i (putBlock σ i x a) a' = putBlock σ i x a' := by
  simp [putBlock]

@[simp]
theorem putBlock_self (i : ι) (x : X) : putBlock σ i x ((σ x).2 i) = x := by
  simp [putBlock]

theorem putBlock_injective (i : ι) (x : X) : Function.Injective (putBlock σ i x) := fun a a' h ↦ by
  simpa using congrArg (fun x ↦ (σ x).2 i) h

/-- An operator that multiplies the configurations by a function of the copy `i` acts on this copy
as the multiplication by the function. -/
theorem intertwines_diagOp (i : ι) (x : X) {d : X → ℝ} (d₁ : X₁ → ℝ)
    (hd : ∀ a, d (putBlock σ i x a) = d₁ a) :
    Intertwines (blockMap σ b b₁ i x) 1 (diagOp b d) (diagOp b₁ d₁) :=
  .of_basis b₁ fun a ↦ by
    rw [blockMap_basis, diagOp_basis, diagOp_basis, map_smul, blockMap_basis, hd, one_smul]

/-- States of the copy `i` in different surroundings are orthogonal. -/
theorem basisInner_blockMap [DecidableEq X] (i : ι) (a₀ : X₁) (x x' : X) (φ φ' : M₁) :
    basisInner b (blockMap σ b b₁ i x φ) (blockMap σ b b₁ i x' φ') =
      if putBlock σ i x a₀ = putBlock σ i x' a₀ then basisInner b₁ φ φ' else 0 := by
  classical
  have h : ((basisInner b).comp (blockMap σ b b₁ i x)).compl₂ (blockMap σ b b₁ i x') =
      (if putBlock σ i x a₀ = putBlock σ i x' a₀ then (1 : ℂ) else 0) • basisInner b₁ := by
    refine b₁.ext fun a ↦ b₁.ext fun a' ↦ ?_
    rw [LinearMap.compl₂_apply, LinearMap.comp_apply, blockMap_basis, blockMap_basis,
      basisInner_basis, LinearMap.smul_apply, LinearMap.smul_apply, basisInner_basis]
    by_cases h1 : putBlock σ i x a₀ = putBlock σ i x' a₀
    · have h2 : ∀ a, putBlock σ i x a = putBlock σ i x' a := fun a ↦ by
        rw [← putBlock_putBlock σ i x a₀, h1, putBlock_putBlock]
      rw [ite_eq_left h1, one_smul, h2]
      simp only [(putBlock_injective σ i x').eq_iff]
    · rw [ite_eq_right h1, zero_smul, ite_eq_right]
      intro h2
      refine h1 ?_
      rw [← putBlock_putBlock σ i x a a₀, h2, putBlock_putBlock]
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h φ) φ'
  rw [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.smul_apply] at h1
  rw [h1]
  split_ifs <;> simp

variable {b b₁} in
/-- **The expectation values of the operators of a block.** A state `Ψ` is a sum over finitely many
configurations `r` of the surroundings of the copy `i` of states in which the copy is in the state
`φ_r`, and `⟨Ψ, B Ψ⟩ = Σ_r ⟨φ_r, B₁ φ_r⟩` for every `B` that acts on the copy as `B₁`. -/
theorem exists_blockDecomposition [Nonempty X₁] (i : ι) (Ψ : M) :
    ∃ (F : Finset X) (φ : X → M₁), (∀ r a, b₁.repr (φ r) a = b.repr Ψ (putBlock σ i r a)) ∧
      ∀ {B : Module.End ℂ M} {B₁ : Module.End ℂ M₁},
        (∀ x, Intertwines (blockMap σ b b₁ i x) 1 B B₁) →
          basisInner b Ψ (B Ψ) = ∑ r ∈ F, basisInner b₁ (φ r) (B₁ (φ r)) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty X₁›
  set F := (b.repr Ψ).support.image fun x ↦ putBlock σ i x a₀ with hF
  set φ : X → M₁ := fun r ↦ b₁.repr.symm
    ((b.repr Ψ).comapDomain (putBlock σ i r) (putBlock_injective σ i r).injOn) with hφ
  have hφr : ∀ r a, b₁.repr (φ r) a = b.repr Ψ (putBlock σ i r a) := fun r a ↦ by
    rw [hφ]
    dsimp only
    rw [LinearEquiv.apply_symm_apply, Finsupp.comapDomain_apply]
  have hFr : ∀ r ∈ F, putBlock σ i r a₀ = r := fun r hr ↦ by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hr
    exact putBlock_putBlock σ i x a₀ a₀
  have hJ : ∀ (r : X) (χ : M₁) (x : X), b.repr (blockMap σ b b₁ i r χ) x =
      if putBlock σ i x a₀ = putBlock σ i r a₀ then b₁.repr χ ((σ x).2 i) else 0 := fun r χ x ↦ by
    have h1 := basisInner_blockMap σ b b₁ i a₀ x r (b₁ ((σ x).2 i)) χ
    rw [blockMap_basis, putBlock_self, basisInner_basis_left, basisInner_basis_left] at h1
    exact h1
  have hΨ : Ψ = ∑ r ∈ F, blockMap σ b b₁ i r (φ r) := by
    refine b.repr.injective (Finsupp.ext fun x ↦ ?_)
    rw [map_sum, Finsupp.finsetSum_apply]
    by_cases hx : b.repr Ψ x = 0
    · rw [hx]
      refine (sum_eq_zero fun r _ ↦ ?_).symm
      rw [hJ]
      split_ifs with h1
      · rw [hφr, ← putBlock_putBlock σ i r a₀, ← h1, putBlock_putBlock, putBlock_self, hx]
      · rfl
    · have h1 : putBlock σ i x a₀ ∈ F := mem_image.2 ⟨x, Finsupp.mem_support_iff.2 hx, rfl⟩
      rw [sum_eq_single_of_mem _ h1 fun r hr hne ↦ ?_, hJ, putBlock_putBlock, ite_eq_left rfl, hφr,
        putBlock_putBlock, putBlock_self]
      rw [hJ, ite_eq_right]
      intro h2
      exact hne (by rw [h2, hFr r hr])
  refine ⟨F, φ, hφr, fun {B B₁} hB ↦ ?_⟩
  conv_lhs => rw [hΨ]
  simp only [map_sum, LinearMap.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [sum_eq_single_of_mem r hr fun r' hr' hne ↦ ?_]
  · rw [hB r, one_smul, basisInner_blockMap σ b b₁ i a₀, ite_eq_left rfl]
  · rw [hB, one_smul, basisInner_blockMap σ b b₁ i a₀, ite_eq_right]
    rw [hFr r hr, hFr r' hr']
    exact fun h ↦ hne h.symm

/-! ### Configurations of two kinds of sites -/

section Configurations

variable {V V₁ E E₁ Y Z : Type*}

/-- **The functions on a set that contains copies of `E₁`**, embedded by `f`: a function on the rest
and a function on each copy. -/
def piBlockEquiv (Z : Type*) {f : ι × E₁ → E} (hf : Function.Injective f) :
    (E → Z) ≃ ({e // e ∉ Set.range f} → Z) × (ι → E₁ → Z) := by
  classical
  exact
  { toFun := fun l ↦ (fun e ↦ l e, fun i e ↦ l (f (i, e)))
    invFun := fun p e ↦ if h : e ∈ Set.range f then p.2 h.choose.1 h.choose.2 else p.1 ⟨e, h⟩
    left_inv := fun l ↦ funext fun e ↦ by
      by_cases h : e ∈ Set.range f
      · exact (dite_eq_left h).trans (congrArg l h.choose_spec)
      · exact dite_eq_right h
    right_inv := fun p ↦ Prod.ext (funext fun e ↦ dite_eq_right e.2)
      (funext fun i ↦ funext fun e ↦ by
        have h : f (i, e) ∈ Set.range f := ⟨_, rfl⟩
        refine (dite_eq_left h).trans ?_
        rw [hf h.choose_spec]) }

/-- **The configurations of two kinds of sites `V` and `E`** that contain copies of `V₁` and `E₁`,
such as the vertices and the links of a lattice that contains copies of a smaller one. -/
def blockEquiv (Y Z : Type*) {fV : ι × V₁ → V} {fE : ι × E₁ → E} (hV : Function.Injective fV)
    (hE : Function.Injective fE) : (V → Y) × (E → Z) ≃
      (({v // v ∉ Set.range fV} → Y) × ({e // e ∉ Set.range fE} → Z)) ×
        (ι → (V₁ → Y) × (E₁ → Z)) where
  toFun x := ((((piBlockEquiv Y hV) x.1).1, ((piBlockEquiv Z hE) x.2).1),
    fun i ↦ (((piBlockEquiv Y hV) x.1).2 i, ((piBlockEquiv Z hE) x.2).2 i))
  invFun p := ((piBlockEquiv Y hV).symm (p.1.1, fun i ↦ (p.2 i).1),
    (piBlockEquiv Z hE).symm (p.1.2, fun i ↦ (p.2 i).2))
  left_inv x := by simp
  right_inv p := by simp

variable {fV : ι × V₁ → V} {fE : ι × E₁ → E} (hV : Function.Injective fV)
  (hE : Function.Injective fE) (i : ι) (x : (V → Y) × (E → Z)) (a : (V₁ → Y) × (E₁ → Z))

theorem putBlock_blockEquiv_fst (j : ι) (v : V₁) :
    (putBlock (blockEquiv Y Z hV hE) i x a).1 (fV (j, v)) =
      if j = i then a.1 v else x.1 (fV (j, v)) := by
  have h := congrArg (fun q ↦ (q.2 j).1 v) (equiv_putBlock (blockEquiv Y Z hV hE) i x a)
  refine h.trans ?_
  dsimp only
  rw [Function.update_apply]
  split_ifs <;> rfl

theorem putBlock_blockEquiv_snd (j : ι) (e : E₁) :
    (putBlock (blockEquiv Y Z hV hE) i x a).2 (fE (j, e)) =
      if j = i then a.2 e else x.2 (fE (j, e)) := by
  have h := congrArg (fun q ↦ (q.2 j).2 e) (equiv_putBlock (blockEquiv Y Z hV hE) i x a)
  refine h.trans ?_
  dsimp only
  rw [Function.update_apply]
  split_ifs <;> rfl

theorem putBlock_blockEquiv_fst_of_notMem {w : V} (hw : w ∉ Set.range fV) :
    (putBlock (blockEquiv Y Z hV hE) i x a).1 w = x.1 w :=
  congrArg (fun q ↦ q.1.1 ⟨w, hw⟩) (equiv_putBlock (blockEquiv Y Z hV hE) i x a)

theorem putBlock_blockEquiv_snd_of_notMem {w : E} (hw : w ∉ Set.range fE) :
    (putBlock (blockEquiv Y Z hV hE) i x a).2 w = x.2 w :=
  congrArg (fun q ↦ q.1.2 ⟨w, hw⟩) (equiv_putBlock (blockEquiv Y Z hV hE) i x a)

/-- A vertex outside the copy `i` keeps its label. -/
theorem putBlock_blockEquiv_fst_of_ne {w : V} (hw : ∀ v, fV (i, v) ≠ w) :
    (putBlock (blockEquiv Y Z hV hE) i x a).1 w = x.1 w := by
  by_cases h : w ∈ Set.range fV
  · obtain ⟨⟨j, v⟩, rfl⟩ := h
    rw [putBlock_blockEquiv_fst, ite_eq_right]
    rintro rfl
    exact hw v rfl
  · exact putBlock_blockEquiv_fst_of_notMem hV hE i x a h

theorem update_putBlock_blockEquiv_fst [DecidableEq V] [DecidableEq V₁] (v : V₁) (y : Y) :
    (Function.update (putBlock (blockEquiv Y Z hV hE) i x a).1 (fV (i, v)) y,
        (putBlock (blockEquiv Y Z hV hE) i x a).2) =
      putBlock (blockEquiv Y Z hV hE) i x (Function.update a.1 v y, a.2) := by
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · by_cases hw : w ∈ Set.range fV
    · obtain ⟨⟨j, v'⟩, rfl⟩ := hw
      rw [putBlock_blockEquiv_fst]
      dsimp only
      rw [Function.update_apply, putBlock_blockEquiv_fst]
      by_cases hj : j = i
      · simp [hj, Function.update_apply, hV.eq_iff]
      · simp [hj, hV.eq_iff]
    · rw [putBlock_blockEquiv_fst_of_notMem hV hE i x _ hw]
      dsimp only
      rw [Function.update_of_ne, putBlock_blockEquiv_fst_of_notMem hV hE i x _ hw]
      rintro rfl
      exact hw ⟨_, rfl⟩
  · by_cases hw : w ∈ Set.range fE
    · obtain ⟨⟨j, e⟩, rfl⟩ := hw
      rw [putBlock_blockEquiv_snd, putBlock_blockEquiv_snd]
    · rw [putBlock_blockEquiv_snd_of_notMem hV hE i x _ hw,
        putBlock_blockEquiv_snd_of_notMem hV hE i x _ hw]

theorem update_putBlock_blockEquiv_snd [DecidableEq E] [DecidableEq E₁] (e : E₁) (z : Z) :
    ((putBlock (blockEquiv Y Z hV hE) i x a).1,
        Function.update (putBlock (blockEquiv Y Z hV hE) i x a).2 (fE (i, e)) z) =
      putBlock (blockEquiv Y Z hV hE) i x (a.1, Function.update a.2 e z) := by
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · by_cases hw : w ∈ Set.range fV
    · obtain ⟨⟨j, v⟩, rfl⟩ := hw
      rw [putBlock_blockEquiv_fst, putBlock_blockEquiv_fst]
    · rw [putBlock_blockEquiv_fst_of_notMem hV hE i x _ hw,
        putBlock_blockEquiv_fst_of_notMem hV hE i x _ hw]
  · by_cases hw : w ∈ Set.range fE
    · obtain ⟨⟨j, e'⟩, rfl⟩ := hw
      rw [putBlock_blockEquiv_snd]
      dsimp only
      rw [Function.update_apply, putBlock_blockEquiv_snd]
      by_cases hj : j = i
      · simp [hj, Function.update_apply, hE.eq_iff]
      · simp [hj, hE.eq_iff]
    · rw [putBlock_blockEquiv_snd_of_notMem hV hE i x _ hw]
      dsimp only
      rw [Function.update_of_ne, putBlock_blockEquiv_snd_of_notMem hV hE i x _ hw]
      rintro rfl
      exact hw ⟨_, rfl⟩

end Configurations

/-! ### Product states -/

omit [DecidableEq ι] in
/-- The expectation value in a multiple of a state. -/
theorem basisInner_smul_smul (z : ℂ) (φ : M₁) (A : Module.End ℂ M₁) :
    basisInner b₁ (z • φ) (A (z • φ)) = star z * z * basisInner b₁ φ (A φ) := by
  have h : basisInner b₁ (z • φ) = star z • basisInner b₁ φ := (basisInner b₁).map_smulₛₗ z φ
  rw [h, LinearMap.smul_apply, map_smul A, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

variable {b b₁} in
/-- **Product states.** For a normalized state `φ` of one copy there is a normalized state `Ψ` with
the rest in the configuration `r₀` in which every copy is in the state `φ`: the expectation value of
an operator that acts on a copy as `B₁` is `⟨φ, B₁ φ⟩`. -/
theorem exists_productState [Finite ι] {φ : M₁} (hφ : basisInner b₁ φ φ = 1) (r₀ : R) :
    ∃ Ψ, basisInner b Ψ Ψ = 1 ∧
      (∀ x, b.repr Ψ x ≠ 0 → (σ x).1 = r₀ ∧ ∀ i, b₁.repr φ ((σ x).2 i) ≠ 0) ∧
      ∀ (i : ι) {B : Module.End ℂ M} {B₁ : Module.End ℂ M₁},
        (∀ x, Intertwines (blockMap σ b b₁ i x) 1 B B₁) →
          basisInner b Ψ (B Ψ) = basisInner b₁ φ (B₁ φ) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, b₁.repr φ a₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : φ = 0 := b₁.repr.injective (Finsupp.ext fun a ↦ by rw [h a, map_zero]; rfl)
    rw [h1, map_zero] at hφ
    exact zero_ne_one hφ
  have : Nonempty X₁ := ⟨a₀⟩
  set f : X → ℂ := fun x ↦ if (σ x).1 = r₀ then ∏ i, b₁.repr φ ((σ x).2 i) else 0 with hf
  have hfs : ∀ x, f x ≠ 0 → (σ x).1 = r₀ ∧ ∀ i, b₁.repr φ ((σ x).2 i) ≠ 0 := fun x hx ↦ by
    by_cases h1 : (σ x).1 = r₀
    · refine ⟨h1, fun i ↦ ?_⟩
      rw [hf] at hx
      dsimp only at hx
      rw [ite_eq_left h1] at hx
      exact prod_ne_zero_iff.1 hx i (mem_univ i)
    · exact absurd (ite_eq_right h1) hx
  set Φ : M := b.repr.symm (Finsupp.onFinset
    ((Fintype.piFinset fun _ : ι ↦ (b₁.repr φ).support).image fun a ↦ σ.symm (r₀, a)) f
    fun x hx ↦ mem_image.2 ⟨(σ x).2, Fintype.mem_piFinset.2 fun i ↦
      Finsupp.mem_support_iff.2 ((hfs x hx).2 i), by rw [← (hfs x hx).1]; simp⟩) with hΦ
  have hΦr : ∀ x, b.repr Φ x = f x := fun x ↦ by
    rw [hΦ, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]
  have hΦ0 : basisInner b Φ Φ ≠ 0 := fun h ↦ by
    rw [basisInner_self_eq_zero_iff] at h
    have h1 := hΦr (σ.symm (r₀, fun _ ↦ a₀))
    rw [h, map_zero, hf] at h1
    simp only [Equiv.apply_symm_apply, ite_true, Finsupp.zero_apply] at h1
    exact prod_ne_zero_iff.2 (fun _ _ ↦ ha₀) h1.symm
  have hΦB : ∀ (i : ι) {B : Module.End ℂ M} {B₁ : Module.End ℂ M₁},
      (∀ x, Intertwines (blockMap σ b b₁ i x) 1 B B₁) →
        basisInner b Φ (B Φ) = basisInner b Φ Φ * basisInner b₁ φ (B₁ φ) := fun i B B₁ hB ↦ by
    obtain ⟨F, χ, hχ, h1⟩ := exists_blockDecomposition σ (b := b) (b₁ := b₁) i Φ
    set g : X → ℂ := fun r ↦
      if (σ r).1 = r₀ then ∏ j ∈ univ \ {i}, b₁.repr φ ((σ r).2 j) else 0 with hg
    have h2 : ∀ r, χ r = g r • φ := fun r ↦ by
      refine b₁.repr.injective (Finsupp.ext fun a ↦ ?_)
      rw [hχ, hΦr, map_smul, Finsupp.smul_apply, hf, hg]
      simp only [equiv_putBlock]
      split_ifs with h3
      · have h4 : ∀ j, b₁.repr φ (Function.update (σ r).2 i a j) =
            Function.update (fun j ↦ b₁.repr φ ((σ r).2 j)) i (b₁.repr φ a) j := fun j ↦ by
          by_cases hj : j = i
          · subst hj
            simp
          · simp [hj]
        rw [prod_congr rfl fun j _ ↦ h4 j, prod_update_of_mem (mem_univ i), smul_eq_mul, mul_comm]
      · simp
    have h3 : ∀ (B₁ : Module.End ℂ M₁) (r : X), basisInner b₁ (χ r) (B₁ (χ r)) =
        star (g r) * g r * basisInner b₁ φ (B₁ φ) := fun B₁ r ↦ by
      rw [h2, basisInner_smul_smul]
    have h4 : basisInner b Φ Φ = ∑ r ∈ F, star (g r) * g r := by
      have h5 := h1 (B := 1) (B₁ := 1) fun x ↦ Intertwines.one
      rw [Module.End.one_apply] at h5
      rw [h5]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [h3, Module.End.one_apply, hφ, mul_one]
    rw [h1 hB, h4, sum_mul]
    exact sum_congr rfl fun r _ ↦ h3 B₁ r
  set N : ℝ := (basisInner b Φ Φ).re with hN
  have hN' : ((N : ℝ) : ℂ) = basisInner b Φ Φ := ofReal_re_basisInner_self _ Φ
  have hN0 : 0 < N := by
    refine lt_of_le_of_ne ?_ fun h ↦ hΦ0 ?_
    · rw [hN, ← norm_sq_toL2]
      positivity
    · rw [← hN', ← h, Complex.ofReal_zero]
  have hs : (((√N)⁻¹ : ℝ) : ℂ) * ((√N)⁻¹ : ℝ) * basisInner b Φ Φ = 1 := by
    rw [← hN', ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN0.le,
      inv_mul_cancel₀ hN0.ne', Complex.ofReal_one]
  have hsm : ∀ B : Module.End ℂ M, basisInner b ((((√N)⁻¹ : ℝ) : ℂ) • Φ)
      (B ((((√N)⁻¹ : ℝ) : ℂ) • Φ)) =
        (((√N)⁻¹ : ℝ) : ℂ) * ((√N)⁻¹ : ℝ) * basisInner b Φ (B Φ) := fun B ↦ by
    rw [basisInner_smul_smul]
    exact congrArg (· * _ * _) (Complex.conj_ofReal _)
  refine ⟨(((√N)⁻¹ : ℝ) : ℂ) • Φ, (hsm 1).trans hs, fun x hx ↦ hfs x ?_, fun i B B₁ hB ↦ ?_⟩
  · rw [map_smul, Finsupp.smul_apply, hΦr] at hx
    exact right_ne_zero_of_smul hx
  · rw [hsm, hΦB i hB, ← mul_assoc, hs, one_mul]

/-! ### The ground state energy -/

variable {σ b b₁} {H : Module.End ℂ M} {H₁ : Module.End ℂ M₁} {B : ι → Module.End ℂ M} {T : Set X}
  {T₁ : Set X₁}

/-- The ground state energy is a lower bound of the energy, if the energy is bounded below. -/
theorem groundEnergyOn_mul_le {e : ℝ}
    (hb : ∀ Ψ, e * (basisInner b Ψ Ψ).re ≤ (basisInner b Ψ (H Ψ)).re) {Ψ : M}
    (hΨ : ∀ x ∉ T, b.repr Ψ x = 0) :
    groundEnergyOn b H T * (basisInner b Ψ Ψ).re ≤ (basisInner b Ψ (H Ψ)).re := by
  set N : ℝ := (basisInner b Ψ Ψ).re with hN
  have hN' : ((N : ℝ) : ℂ) = basisInner b Ψ Ψ := ofReal_re_basisInner_self _ Ψ
  rcases (show 0 ≤ N by rw [hN, ← norm_sq_toL2]; positivity).eq_or_lt with h0 | h0
  · have h1 : Ψ = 0 := by
      rw [← basisInner_self_eq_zero_iff b, ← hN', ← h0, Complex.ofReal_zero]
    rw [← h0, h1]
    simp
  · have hsm : ∀ A : Module.End ℂ M, basisInner b ((((√N)⁻¹ : ℝ) : ℂ) • Ψ)
        (A ((((√N)⁻¹ : ℝ) : ℂ) • Ψ)) = ((N⁻¹ : ℝ) : ℂ) * basisInner b Ψ (A Ψ) := fun A ↦ by
      rw [basisInner_smul_smul, ← starRingEnd_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt h0.le]
    have h1 : groundEnergyOn b H T ≤ (basisInner b ((((√N)⁻¹ : ℝ) : ℂ) • Ψ)
        (H ((((√N)⁻¹ : ℝ) : ℂ) • Ψ))).re :=
      csInf_le ⟨e, by
        rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
        simpa [hy] using hb y⟩
        ⟨_, ⟨fun a ha ↦ by rw [map_smul, Finsupp.smul_apply, hΨ a ha, smul_zero],
          (hsm 1).trans (by
            rw [Module.End.one_apply, ← hN', ← Complex.ofReal_mul, inv_mul_cancel₀ h0.ne',
              Complex.ofReal_one])⟩, rfl⟩
    rwa [hsm, Complex.re_ofReal_mul, inv_mul_eq_div, le_div_iff₀ h0] at h1

omit [DecidableEq ι] in
/-- A lower bound of the energy of the vectors with coordinates in `T` is a lower bound of the
ground state energy. -/
theorem le_groundEnergyOn {c : ℝ} (hT : T.Nonempty) (h : ∀ Ψ, (∀ x, b.repr Ψ x ≠ 0 → x ∈ T) →
    c * (basisInner b Ψ Ψ).re ≤ (basisInner b Ψ (H Ψ)).re) : c ≤ groundEnergyOn b H T := by
  obtain ⟨x₀, hx₀⟩ := hT
  refine le_csInf ⟨_, b x₀, ⟨fun x hx ↦ ?_, ?_⟩, rfl⟩ ?_
  · rw [b.repr_self, Finsupp.single_eq_of_ne]
    exact fun h1 ↦ hx (h1 ▸ hx₀)
  · rw [basisInner_basis_left, b.repr_self, Finsupp.single_eq_same]
  · rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
    have h1 := h y fun x hx ↦ by
      by_contra h2
      exact hx (hy x h2)
    rwa [hy1, Complex.one_re, mul_one] at h1

omit [DecidableEq ι] in
/-- The expectation value of an operator bounded by `c` is at least `-c`. -/
theorem neg_mul_le_re_of_isBoundedBy {A : Module.End ℂ M} {c : ℝ} (hA : IsBoundedBy b A c) (Ψ : M) :
    -(c * (basisInner b Ψ Ψ).re) ≤ (basisInner b Ψ (A Ψ)).re := by
  rw [← norm_sq_toL2, ← inner_toL2]
  refine (neg_le_neg ?_).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hA Ψ)
    (norm_nonneg _)).trans_eq ?_)
  ring

omit [DecidableEq ι] in
/-- The energy `d + A` with `d ≥ d₀` and `A` bounded by `c` is at least `d₀ - c`. -/
theorem sub_mul_le_of_isBoundedBy {d : X → ℝ} {d₀ : ℝ} (hd : ∀ x, d₀ ≤ d x) {A : Module.End ℂ M}
    {c : ℝ} (hA : IsBoundedBy b A c) (Ψ : M) :
    (d₀ - c) * (basisInner b Ψ Ψ).re ≤ (basisInner b Ψ ((diagOp b d + A) Ψ)).re := by
  have h1 := weightSum_mono (b := b) hd Ψ
  have h2 : weightSum b (fun _ ↦ d₀) Ψ = d₀ * (basisInner b Ψ Ψ).re := by
    rw [weightSum, re_basisInner_self, ← Finset.mul_sum]
  have h3 := neg_mul_le_re_of_isBoundedBy hA Ψ
  rw [LinearMap.add_apply, map_add, Complex.add_re, re_basisInner_diagOp, sub_mul]
  linarith

/-- The states of finite support in a nonempty set are not empty. -/
theorem nonempty_groundEnergyOn (hT : T.Nonempty) :
    ((fun y ↦ (basisInner b y (H y)).re) ''
      {y | (∀ x ∉ T, b.repr y x = 0) ∧ basisInner b y y = 1}).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hT
  refine Set.Nonempty.image _ ⟨b x, fun x' hx' ↦ ?_, by simp [basisInner_basis]⟩
  rw [b.repr_self, Finsupp.single_eq_of_ne]
  rintro rfl
  exact hx' hx

variable [Fintype ι]

/-- **The energy of a system made of blocks is at most the sum of the energies of the blocks**, if
in the states in which the rest has the configuration `r₀` the energy is at most that of the
operators `B_i`, each of which acts on the copy `i` as `H₁`. -/
theorem groundEnergyOn_le_card_mul
    (hB : ∀ i x, Intertwines (blockMap σ b b₁ i x) 1 (B i) H₁) {e : ℝ}
    (hb : ∀ Ψ, e * (basisInner b Ψ Ψ).re ≤ (basisInner b Ψ (H Ψ)).re) (r₀ : R)
    (hle : ∀ Ψ, (∀ x, b.repr Ψ x ≠ 0 → (σ x).1 = r₀) →
      (basisInner b Ψ (H Ψ)).re ≤ ∑ i, (basisInner b Ψ (B i Ψ)).re)
    (hT : ∀ x, (σ x).1 = r₀ → (∀ i, (σ x).2 i ∈ T₁) → x ∈ T) (hT₁ : T₁.Nonempty) :
    groundEnergyOn b H T ≤ Fintype.card ι * groundEnergyOn b₁ H₁ T₁ := by
  have key : ∀ φ, (∀ a ∉ T₁, b₁.repr φ a = 0) → basisInner b₁ φ φ = 1 →
      groundEnergyOn b H T ≤ Fintype.card ι * (basisInner b₁ φ (H₁ φ)).re := fun φ hφ hφ1 ↦ by
    obtain ⟨Ψ, h1, h2, h3⟩ := exists_productState (b := b) σ hφ1 r₀
    have h4 := groundEnergyOn_mul_le (T := T) hb (Ψ := Ψ) fun x hx ↦ ?_
    · rw [h1, Complex.one_re, mul_one] at h4
      refine h4.trans ((hle Ψ fun x hx ↦ (h2 x hx).1).trans (le_of_eq ?_))
      rw [sum_congr rfl fun i _ ↦ by rw [h3 i (hB i)], sum_const, card_univ, nsmul_eq_mul]
    · by_contra h
      refine hx (hT x (h2 x h).1 fun i ↦ ?_)
      by_contra h4
      exact (h2 x h).2 i (hφ _ h4)
  obtain ⟨_, φ₀, hφ₀, -⟩ := nonempty_groundEnergyOn (b := b₁) (H := H₁) hT₁
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have := key φ₀ hφ₀.1 hφ₀.2
    rw [h0, Nat.cast_zero, zero_mul] at this ⊢
    exact this
  · have h0' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 h0
    rw [← div_le_iff₀' h0']
    refine le_csInf (nonempty_groundEnergyOn hT₁) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [div_le_iff₀' h0']
    exact key φ hφ.1 hφ.2

/-- **The energy of a system made of blocks is at least the sum of the energies of the blocks**
minus `C`, if the Hamiltonian is at least `Σ_i B_i - C` and each `B_i` acts on the copy `i` as `H₁`.
-/
theorem card_mul_sub_le_groundEnergyOn
    (hB : ∀ i x, Intertwines (blockMap σ b b₁ i x) 1 (B i) H₁) {e C : ℝ}
    (hb : ∀ φ, e * (basisInner b₁ φ φ).re ≤ (basisInner b₁ φ (H₁ φ)).re)
    (hle : ∀ Ψ, ∑ i, (basisInner b Ψ (B i Ψ)).re ≤
      (basisInner b Ψ (H Ψ)).re + C * (basisInner b Ψ Ψ).re)
    (hT : ∀ x ∈ T, ∀ i, (σ x).2 i ∈ T₁) (hT₀ : T.Nonempty) (hT₁ : T₁.Nonempty) :
    Fintype.card ι * groundEnergyOn b₁ H₁ T₁ - C ≤ groundEnergyOn b H T := by
  have : Nonempty X₁ := hT₁.to_type
  refine le_csInf (nonempty_groundEnergyOn hT₀) ?_
  rintro _ ⟨Ψ, ⟨hΨ, hΨ1⟩, rfl⟩
  have h1 : ∀ i, groundEnergyOn b₁ H₁ T₁ ≤ (basisInner b Ψ (B i Ψ)).re := fun i ↦ by
    obtain ⟨F, χ, hχ, h2⟩ := exists_blockDecomposition σ (b := b) (b₁ := b₁) i Ψ
    have h3 := h2 (B := 1) (B₁ := 1) fun x ↦ Intertwines.one
    rw [Module.End.one_apply, hΨ1] at h3
    have h4 := congrArg Complex.re h3
    rw [Complex.re_sum, Complex.one_re] at h4
    rw [h2 (hB i), Complex.re_sum, ← mul_one (groundEnergyOn b₁ H₁ T₁), h4, mul_sum]
    refine sum_le_sum fun r _ ↦ groundEnergyOn_mul_le hb fun a ha ↦ ?_
    rw [hχ]
    by_contra h5
    refine ha ?_
    have h6 : putBlock σ i r a ∈ T := by
      by_contra h
      exact h5 (hΨ _ h)
    simpa using hT _ h6 i
  have h2 := hle Ψ
  rw [hΨ1, Complex.one_re, mul_one] at h2
  have h3 := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) ↦ h1 i
  rw [sum_const, card_univ, nsmul_eq_mul] at h3
  dsimp only
  linarith

end FluxTail

end LGT
