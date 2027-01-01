/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Reduction.SiteNet

/-!
# The gauge-invariant operators of fermions in the net of the even operators

Consider the links and vertices of a lattice with fermions at the vertices, with the Jordan–Wigner
strings of an order of the vertices. The even operators form a net of local algebras
(`LGT.YangMills.MatterSites.evenNet`), the net `LGT.ProductVacuum.fermionNet` for the parities
`LGT.YangMills.MatterSites.vertexParity`. There is no condition on the gauge group.

* `LGT.ProductVacuum.extendL2_mem_fermionRegion`: **an operator in the algebra of local operators
  of the exchange factor** (`LGT.ProductVacuum.localAlgebra`) that preserves the parity is in the
  net, if it is bounded. This gives the Wilson loops and the products of an even number of fermion
  operators, strings included.
* `LGT.YangMills.MatterSites.fermionCoupling_mem_evenNet`: the plaquettes and the hopping terms are
  in the net, on their own links and vertices: no other link and no other vertex is needed.
-/

open ManyBody Matrix LGT.ProductVacuum LGT.LocalCutoff
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace ProductVacuum

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] {p : 𝔼 → κ → ZMod 2}
  {r : 𝔼 → 𝔼 → Prop} [DecidableRel r] {o : κ}

/-- The part of a configuration on the sites of `S`, with the vacuum elsewhere. -/
def restrictTo (o : κ) (S : Finset 𝔼) (x : 𝔼 → κ) : 𝔼 → κ := fun e ↦ if e ∈ S then x e else o

omit [Fintype 𝔼] in
theorem restrictTo_congr {S : Finset 𝔼} {x x' : 𝔼 → κ} (h : ∀ e ∈ S, x e = x' e) :
    restrictTo o S x = restrictTo o S x' := funext fun e ↦ by
  by_cases he : e ∈ S <;> simp [restrictTo, he, h]

theorem apart_restrictTo (S : Finset 𝔼) (x y : 𝔼 → κ) :
    Apart (X := fun _ : 𝔼 ↦ κ) (fun _ ↦ o) (restrictTo o Sᶜ x) (restrictTo o S y) := fun e ↦ by
  by_cases he : e ∈ S <;> simp [restrictTo, he]

theorem join_restrictTo (S : Finset 𝔼) (x y : 𝔼 → κ) :
    join (X := fun _ : 𝔼 ↦ κ) (fun _ ↦ o) (restrictTo o Sᶜ x) (restrictTo o S y) =
      S.piecewise y x := funext fun e ↦ by
  by_cases he : e ∈ S <;> by_cases hx : x e = o <;> simp [join, restrictTo, he, hx]

/-- The exchange factor of the two parts of a configuration. -/
theorem exchangeExponent_restrictTo (hp : ∀ e, p e o = 0) {S : Finset 𝔼} {x y : 𝔼 → κ}
    (h : ∀ e ∉ S, x e = y e) :
    exchangeExponent (X := fun _ : 𝔼 ↦ κ) p r (restrictTo o Sᶜ y) (restrictTo o S x) =
      cutExponent p r S x := by
  rw [cutExponent, pairExponent, exchangeExponent, ← Finset.sum_subset (Finset.subset_univ Sᶜ)]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have he1 := Finset.mem_compl.1 he
      simp [restrictTo, he1, he', h e he1]
    · intro e' _ he'
      simp [restrictTo, he', hp]
  · intro e _ he
    have he1 : e ∈ S := by simpa using he
    simp [restrictTo, he1, hp]

/-- **The matrix elements of an operator of the algebra of local operators**: up to the exchange
factors, those between the configurations with the vacuum outside `S`. -/
theorem repr_apply_of_mem_localAlgebra (hp : ∀ e, p e o = 0) {S : Finset 𝔼}
    {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)}
    (hA : A ∈ localAlgebra (X := fun _ : 𝔼 ↦ κ) (configBasisL2 𝔼 κ)
      (.fermionic (o := fun _ ↦ o) p r hp) S) (x y : 𝔼 → κ) :
    (configBasisL2 𝔼 κ).repr (A (configBasisL2 𝔼 κ y)) x =
      if ∀ e ∉ S, x e = y e then paritySign (cutExponent p r S x + cutExponent p r S y) *
        (configBasisL2 𝔼 κ).repr (A (configBasisL2 𝔼 κ (restrictTo o S y))) (restrictTo o S x)
      else 0 := by
  set B := configBasisL2 𝔼 κ with hB
  obtain ⟨h1, h2⟩ := mem_localAlgebra_iff.1 hA
  set w := restrictTo o Sᶜ y with hw
  set m := A (B (restrictTo o S y)) with hm
  -- the image has the vacuum outside `S`
  have h3 : ∀ z, B.repr m z ≠ 0 → ∀ e ∉ S, z e = o := fun z hz e he ↦ by
    by_contra hne
    have h4 := congrArg (fun v ↦ B.repr v z) (LinearMap.congr_fun (h2 e he).eq
      (B (restrictTo o S y)))
    simp only [mul_apply_eq_comp, excitedProj_basis, repr_excitedProj] at h4
    have h5 : restrictTo o S y e = o := by simp [restrictTo, he]
    rw [ite_eq_left h5, map_zero, map_zero, ite_eq_right hne] at h4
    exact hz h4.symm
  have hcut : join (X := fun _ : 𝔼 ↦ κ) (fun _ ↦ o) w (restrictTo o S y) = y := by
    rw [hw, join_restrictTo]
    exact Finset.piecewise_same _ _
  have h4 := congrArg (fun v ↦ B.repr v x) (LinearMap.congr_fun (h1 w fun e he ↦ by
    simp [hw, restrictTo, he]).eq (B (restrictTo o S y)))
  simp only [mul_apply_eq_comp] at h4
  rw [createEnd_basis, ite_eq_left (apart_restrictTo S y y), hcut, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul, ← hm] at h4
  have h5 : B.repr (createEnd (X := fun _ : 𝔼 ↦ κ) B (.fermionic (o := fun _ ↦ o) p r hp) w m) x =
      if ∀ e ∉ S, x e = y e then
        paritySign (cutExponent p r S x) * B.repr m (restrictTo o S x) else 0 := by
    conv_lhs => rw [← B.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    have h6 : ∀ z ∈ (B.repr m).support, B.repr (createEnd (X := fun _ : 𝔼 ↦ κ) B
        (.fermionic (o := fun _ ↦ o) p r hp) w (B.repr m z • B z)) x =
          if z = restrictTo o S x ∧ ∀ e ∉ S, x e = y e then
            paritySign (cutExponent p r S x) * B.repr m z else 0 := fun z hz ↦ by
      have hz1 := h3 z (Finsupp.mem_support_iff.1 hz)
      have hz2 : z = restrictTo o S z := funext fun e ↦ by
        by_cases he : e ∈ S <;> simp [restrictTo, he, hz1]
      have hap : Apart (X := fun _ : 𝔼 ↦ κ) (fun _ ↦ o) w z := by
        rw [hz2]; exact apart_restrictTo S y z
      rw [map_smul, createEnd_basis, ite_eq_left hap, map_smul, map_smul, Finsupp.smul_apply,
        Finsupp.smul_apply, B.repr_self, Finsupp.single_apply]
      have hj : join (X := fun _ : 𝔼 ↦ κ) (fun _ ↦ o) w z = S.piecewise z y := by
        conv_lhs => rw [hz2]
        exact join_restrictTo S y z
      have hiff : join (X := fun _ : 𝔼 ↦ κ) (fun _ ↦ o) w z = x ↔
          z = restrictTo o S x ∧ ∀ e ∉ S, x e = y e := by
        rw [hj]
        constructor
        · rintro rfl
          refine ⟨funext fun e ↦ ?_, fun e he ↦ Finset.piecewise_eq_of_notMem _ _ _ he⟩
          by_cases he : e ∈ S <;> simp [restrictTo, he, hz1]
        · rintro ⟨h7, h8⟩
          funext e
          by_cases he : e ∈ S <;> simp [he, h7, restrictTo, h8]
      by_cases hx : z = restrictTo o S x ∧ ∀ e ∉ S, x e = y e
      · rw [ite_eq_left (hiff.2 hx).symm, ite_eq_left hx]
        have h9 : (ExchangeFactor.fermionic (X := fun _ : 𝔼 ↦ κ) (o := fun _ ↦ o) p r hp).factor
            w z = paritySign (cutExponent p r S x) := by
          rw [hx.1]
          exact congrArg paritySign (exchangeExponent_restrictTo hp hx.2)
        rw [h9, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      · rw [ite_eq_right (Ne.symm (hiff.not.2 hx)), ite_eq_right hx, smul_zero, smul_zero]
    rw [Finset.sum_congr rfl h6]
    by_cases hx : ∀ e ∉ S, x e = y e
    · simp only [and_iff_left hx]
      rw [ite_eq_left hx, Finset.sum_ite_eq']
      split_ifs with h7
      · rfl
      · rw [Finsupp.notMem_support_iff.1 h7, mul_zero]
    · rw [ite_eq_right hx]
      exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun h ↦ hx h.2
  have h6 : (ExchangeFactor.fermionic (X := fun _ : 𝔼 ↦ κ) (o := fun _ ↦ o) p r hp).factor w
      (restrictTo o S y) = paritySign (cutExponent p r S y) :=
    congrArg paritySign (exchangeExponent_restrictTo hp fun _ _ ↦ rfl)
  rw [h5, h6] at h4
  have h7 := paritySign_mul_self (cutExponent p r S y)
  split_ifs at h4 ⊢ with hx
  · rw [paritySign_add]
    linear_combination paritySign (cutExponent p r S y) * h4 -
      B.repr (A (B y)) x * h7
  · have h8 : paritySign (cutExponent p r S y) ≠ 0 := fun h0 ↦ by simp [h0] at h7
    exact (mul_eq_zero.1 h4).resolve_left h8

/-- **A bounded operator of the algebra of local operators that preserves the parity is in the net
of the even operators.** -/
theorem extendL2_mem_fermionRegion (hp : ∀ e, p e o = 0) {S : Finset 𝔼}
    {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C : ℝ} (hC : IsL2Bounded (configBasisL2 𝔼 κ) A C)
    (hA : A ∈ localAlgebra (X := fun _ : 𝔼 ↦ κ) (configBasisL2 𝔼 κ)
      (.fermionic (o := fun _ ↦ o) p r hp) S)
    (hpar : ∀ x y, (configBasisL2 𝔼 κ).repr (A (configBasisL2 𝔼 κ y)) x ≠ 0 →
      parity (X := fun _ : 𝔼 ↦ κ) p x = parity (X := fun _ : 𝔼 ↦ κ) p y) :
    extendL2 (configBasisL2 𝔼 κ) A ∈ fermionRegion p r S := by
  rw [mem_fermionRegion_iff]
  simp only [extendL2_ketL2_apply hC]
  refine ⟨⟨fun x y ⟨e, he, hne⟩ ↦ ?_, fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩, hpar⟩
  · rw [repr_apply_of_mem_localAlgebra hp hA, ite_eq_right fun h ↦ hne (h e he)]
  · rw [repr_apply_of_mem_localAlgebra hp hA x y, repr_apply_of_mem_localAlgebra hp hA x' y',
      ite_eq_left h3, ite_eq_left h4, ← mul_assoc, ← mul_assoc, paritySign_mul_self,
          paritySign_mul_self,
      restrictTo_congr h1, restrictTo_congr h2]

/-! ### Odd operators -/

/-- The sign of the total parity, on the functions of finite support. -/
def parityEnd (p : 𝔼 → κ → ZMod 2) : Module.End ℂ ((𝔼 → κ) →₀ ℂ) :=
  (configBasisL2 𝔼 κ).constr ℂ fun x ↦ paritySign (parity (X := fun _ : 𝔼 ↦
      κ) p x) • configBasisL2 𝔼 κ x

omit [DecidableEq 𝔼] [DecidableEq κ] in
theorem parityEnd_basis (x : 𝔼 → κ) : parityEnd p (configBasisL2 𝔼 κ x) =
    paritySign (parity (X := fun _ : 𝔼 ↦ κ) p x) • configBasisL2 𝔼 κ x :=
  (configBasisL2 𝔼 κ).constr_basis ℂ _ x

/-- **An odd local operator times the total parity is local.** -/
theorem IsOddLocal.mul_parityEnd_mem (hp : ∀ e, p e o = 0) {S : Finset 𝔼}
    {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)}
    (hA : IsOddLocal (X := fun _ : 𝔼 ↦ κ) (configBasisL2 𝔼 κ) p
      (.fermionic (o := fun _ ↦ o) p r hp) S A) :
    A * parityEnd p ∈ localAlgebra (X := fun _ : 𝔼 ↦ κ) (configBasisL2 𝔼 κ)
      (.fermionic (o := fun _ ↦ o) p r hp) S := by
  refine mem_localAlgebra_iff.2 ⟨fun x hx ↦ ?_, fun e he ↦ (hA.commute_excitedProj e he).mul_left
    ((configBasisL2 𝔼 κ).ext fun y ↦ ?_)⟩
  · have h1 : parityEnd p * createEnd (X := fun _ : 𝔼 ↦ κ) (configBasisL2 𝔼 κ)
        (.fermionic (o := fun _ ↦ o) p r hp) x =
          paritySign (parity (X := fun _ : 𝔼 ↦ κ) p x) • (createEnd (X := fun _ : 𝔼 ↦ κ)
            (configBasisL2 𝔼 κ) (.fermionic (o := fun _ ↦ o) p r hp) x * parityEnd p) := by
      refine (configBasisL2 𝔼 κ).ext fun y ↦ ?_
      rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, parityEnd_basis, map_smul,
        createEnd_basis]
      split_ifs with h
      · rw [map_smul, parityEnd_basis, parity_join hp h, paritySign_add]
        simp only [smul_smul]
        congr 1
        ring
      · simp
    rw [Commute, SemiconjBy, mul_assoc, h1, mul_smul_comm, ← mul_assoc, hA.mul_createEnd x hx,
      smul_mul_assoc, smul_smul, paritySign_mul_self, one_smul, mul_assoc]
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, parityEnd_basis, map_smul, excitedProj_basis]
    split_ifs
    · simp
    · rw [parityEnd_basis]

/-- **A bounded odd local operator that changes the parity is an odd operator of its sites.** -/
theorem isOddIn_extendL2 (hp : ∀ e, p e o = 0) {S : Finset 𝔼}
    {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C : ℝ} (hC : IsL2Bounded (configBasisL2 𝔼 κ) A C)
    (hA : IsOddLocal (X := fun _ : 𝔼 ↦ κ) (configBasisL2 𝔼 κ) p
      (.fermionic (o := fun _ ↦ o) p r hp) S A)
    (hpar : ∀ x y, (configBasisL2 𝔼 κ).repr (A (configBasisL2 𝔼 κ y)) x ≠ 0 →
      parity (X := fun _ : 𝔼 ↦ κ) p x = parity (X := fun _ : 𝔼 ↦ κ) p y + 1) :
    IsOddIn p r S (extendL2 (configBasisL2 𝔼 κ) A) := by
  have h1 (x y : 𝔼 → κ) : (extendL2 (configBasisL2 𝔼 κ) A *
      signOp (parity (X := fun _ : 𝔼 ↦ κ) p)) (ketL2 y) x =
        (configBasisL2 𝔼 κ).repr ((A * parityEnd p) (configBasisL2 𝔼 κ y)) x := by
    change extendL2 _ A (signOp _ (ketL2 y)) x = _
    rw [signOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, extendL2_ketL2_apply hC,
      mul_apply_eq_comp, parityEnd_basis, map_smul, map_smul, Finsupp.smul_apply]
  have hA' := hA.mul_parityEnd_mem hp
  constructor
  · rw [mem_configNet_region_iff]
    simp only [signOp_mul_mul_apply, h1]
    refine ⟨fun x y ⟨e, he, hne⟩ ↦ ?_, fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
    · rw [repr_apply_of_mem_localAlgebra hp hA', ite_eq_right fun h ↦ hne (h e he), mul_zero]
    · rw [repr_apply_of_mem_localAlgebra hp hA' x y, repr_apply_of_mem_localAlgebra hp hA' x' y',
        ite_eq_left h3, ite_eq_left h4, ← mul_assoc, ← mul_assoc, paritySign_mul_self,
            paritySign_mul_self,
        restrictTo_congr h1, restrictTo_congr h2]
  · refine ext_ketL2_apply fun x y ↦ ?_
    have h2 : (-(extendL2 (configBasisL2 𝔼 κ) A * signOp (parity (X := fun _ : 𝔼 ↦ κ) p)))
        (ketL2 y) x = -((extendL2 (configBasisL2 𝔼 κ) A *
          signOp (parity (X := fun _ : 𝔼 ↦ κ) p)) (ketL2 y) x) := rfl
    rw [h2]
    change signOp _ (extendL2 _ A (ketL2 y)) x = -(extendL2 _ A (signOp _ (ketL2 y)) x)
    rw [signOp_apply, signOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      extendL2_ketL2_apply hC]
    by_cases h : (configBasisL2 𝔼 κ).repr (A (configBasisL2 𝔼 κ y)) x = 0
    · rw [h, mul_zero, mul_zero, neg_zero]
    · rw [hpar x y h, paritySign_add, paritySign_one]
      ring

end ProductVacuum

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Net

variable {V E κ m : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **The net of the even operators** on the links and vertices of a lattice with fermions, with the
Jordan–Wigner strings in the order `r` of the vertices: the states of a vertex have the parities
`t`, relative to the state `μ₀`, and the states of the links are even. -/
def evenNet (κ : Type*) (t : V → m → ℂ) (μ₀ : m) (r : V ↪ ℕ) :
    LocalNet ℂ (E ⊕ V) (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) :=
  letI := rankOrder r
  fermionNet (isOddOrder_vertexParity (E := E) (κ := κ) t μ₀)

theorem isSiteNet_evenNet (t : V → m → ℂ) (μ₀ : m) (r : V ↪ ℕ) :
    FluxTail.IsSiteNet (evenNet (E := E) κ t μ₀ r) :=
  letI := rankOrder r
  FluxTail.isSiteNet_fermionNet _

theorem star_mem_evenNet {t : V → m → ℂ} {μ₀ : m} {r : V ↪ ℕ} {S : Finset (E ⊕ V)}
    {O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hO : O ∈ (evenNet (E := E) κ t μ₀ r).region S) :
    star O ∈ (evenNet (E := E) κ t μ₀ r).region S :=
  letI := rankOrder r
  star_mem_fermionRegion hO

/-- **An odd operator of the links and fermions in `S`**, with the Jordan–Wigner strings in the
order `r` of the vertices, such as a product of an odd number of the `ψ_v`, `ψ†_v` with `v` in `S`.
-/
def IsOddOperator (t : V → m → ℂ) (μ₀ : m) (r : V ↪ ℕ) (S : Finset (E ⊕ V))
    (O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) : Prop :=
  letI := rankOrder r
  IsOddIn (vertexParity (E := E) (κ := κ) t μ₀) vertexRel S O

/-- The total parity of the fermions, relative to the state `μ₀` at every vertex. -/
def totalParity (κ : Type*) (t : V → m → ℂ) (μ₀ : m) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  signOp (parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity t μ₀))

end Net

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {μ₀ : m}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

namespace IsFermionMatter

variable (h : IsFermionMatter bm matter τ q) (r : V ↪ ℕ)

include h

open Classical in
/-- **A bounded operator of the algebra of local operators that commutes with the total parity is
in the net of the even operators.** -/
theorem extendL2_mem_evenNet (o : κ) {S : Finset (E ⊕ V)}
    {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ} (hC : IsL2Bounded 𝐁 A C)
    (hA : letI := rankOrder r
      A ∈ localAlgebra (X := fun _ : E ⊕ V ↦ κ × m) 𝐁 (exchange q o μ₀) S)
    (hpar : Commute ((𝐒).jwStringOn τ Finset.univ) A) :
    extendL2 𝐁 A ∈ (evenNet (E := E) κ q μ₀ r).region S := by
  let _ := rankOrder r
  exact extendL2_mem_fermionRegion (o := (o, μ₀)) (vertexParity_vacuum q o μ₀) hC hA fun x y ↦
    parity_eq_of_repr_ne_zero (Λ := Λ) (matter := matter) (b := b) h.string_apply h.mul_self hpar

open Classical in
/-- **The plaquettes and the hopping terms are even operators on their links and vertices**, for
every order of the vertices and every gauge group. -/
theorem fermionCoupling_mem_evenNet [Nonempty κ] (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (p : P ⊕ E) : fermionCoupling b bm Λ matter τ r plaq β t p ∈
      (evenNet (E := E) κ q μ₀ r).region (fermionSites plaq p) := by
  let _ := rankOrder r
  have hloop {x : V} (l : Λ.Path x x) {S : Finset (E ⊕ V)} (hl : ∀ e ∈ l.links, .inl e ∈ S) :=
    wilsonLoop_mem_localAlgebra (b := b) (bm := bm) (matter := matter) (t := q)
      (o := Classical.arbitrary κ) (μ₀ := μ₀) l hl
  have hhop {x y : V} (l : Λ.Path x y) {S : Finset (E ⊕ V)} (hx : .inr x ∈ S) (hy : .inr y ∈ S)
      (hl : ∀ e ∈ l.links, .inl e ∈ S) :=
    fermionHopping_mem_localAlgebra (b := b) (bm := bm) (matter := matter)
      (o := Classical.arbitrary κ) (μ₀ := μ₀) h.string_apply h.mul_self h.string l hx hy hl
  refine h.extendL2_mem_evenNet (b := b) r (Λ := Λ) (Classical.arbitrary κ)
    (h.isL2Bounded_smul_add hU r _ p) (add_mem (Subalgebra.smul_mem _ ?_ _)
      (Subalgebra.smul_mem _ ?_ _)) ((Commute.smul_right ?_ _).add_right (Commute.smul_right ?_ _))
  · rcases p with p | e
    · exact hloop _ fun e he ↦ Finset.mem_map_of_mem _ he
    · refine hhop _ (Finset.mem_insert_self _ _) (by simp [fermionSites, hopSites]) fun e' he' ↦ ?_
      obtain rfl : e' = e := by simpa [Lattice.Path.links] using he'
      simp [fermionSites, hopSites]
  · rcases p with p | e
    · exact hloop _ fun e he ↦ Finset.mem_map_of_mem _ (by rwa [Lattice.Path.links_reverse] at he)
    · refine hhop _ (by simp [fermionSites, hopSites]) (Finset.mem_insert_self _ _) fun e' he' ↦ ?_
      obtain rfl : e' = e := by simpa [Lattice.Path.links] using he'
      simp [fermionSites, hopSites]
  · rcases p with p | e
    exacts [commute_jwStringOn_wilsonLoop _, commute_jwStringOn_fermionHopping h.string _]
  · rcases p with p | e
    exacts [commute_jwStringOn_wilsonLoop _, commute_jwStringOn_fermionHopping h.string _]

open Classical in
/-- **A bounded odd local operator that anticommutes with the total parity is an odd operator of its
sites.** -/
theorem isOddIn_extendL2 (o : κ) {S : Finset (E ⊕ V)}
    {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ} (hC : IsL2Bounded 𝐁 A C)
    (hA : letI := rankOrder r
      IsOddLocal (X := fun _ : E ⊕ V ↦ κ × m) 𝐁 (vertexParity q μ₀) (exchange q o μ₀) S A)
    (hpar : (𝐒).jwStringOn τ Finset.univ * A = -(A * (𝐒).jwStringOn τ Finset.univ)) :
    IsOddOperator q μ₀ r S (extendL2 𝐁 A) := by
  let _ := rankOrder r
  refine ProductVacuum.isOddIn_extendL2 (o := (o, μ₀)) (vertexParity_vacuum q o μ₀) hC hA
    fun x y hxy ↦ ?_
  have h3 : ∀ k : E ⊕ V → κ × m,
      parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity q μ₀) k =
        ∑ v, vertexParity (E := E) q μ₀ (.inr v) (k (.inr v)) := fun k ↦ by
    rw [parity, Fintype.sum_sum_type]
    simp [vertexParity]
  have h1 := eq_of_eigenvector_of_repr_ne_zero
    (jwStringOn_configBasis (Λ := Λ) (matter := matter) (b := b) (μ₀ := μ₀) h.string_apply
      h.mul_self Finset.univ) (x := A (𝐁 y)) (by
      rw [← mul_apply_eq_comp, hpar, LinearMap.neg_apply, mul_apply_eq_comp,
        jwStringOn_configBasis (μ₀ := μ₀) h.string_apply h.mul_self, map_smul, ← neg_smul]) hxy
  have h2 : ∏ v, q v μ₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h0 ↦ by
    have := string_value_mul_self h.string_apply h.mul_self v μ₀
    simp [h0] at this
  rw [h3, h3]
  exact eq_add_one_of_neg_sign (mul_left_cancel₀ h2 (by rw [mul_neg]; exact h1.symm))

end IsFermionMatter

end MatterSites

end YangMills

end LGT

end
