/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.MatterMap
import LGTLean.Realization.FermionFock
import LGTLean.Realization.FinsuppOperator
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The Fock space of fermions with `N` colours in the occupation basis

For linearly ordered colours `n`, the Fock space `Λ(ℂⁿ)` of `LGT.FermionFock` has the basis of the
ordered products `|s⟩ = c†_{a₁} ⋯ c†_{a_k} |Ω⟩`, `a₁ < ⋯ < a_k`, indexed by the sets `s` of
occupied colours (`LGT.FermionFock.basis`, Mathlib's `Module.Basis.ExteriorAlgebra`). In this
basis

* `c†_a |t⟩ = ε_{a,t} |t ∪ {a}⟩` for `a ∉ t` and `0` for `a ∈ t`, with a sign `ε_{a,t} = ±1`
  (`LGT.FermionFock.cdag_basis_of_notMem`, `LGT.FermionFock.cdag_basis_of_mem`);
* `c_a |s⟩ = ε_{a,s∖{a}} |s ∖ {a}⟩` for `a ∈ s` and `0` for `a ∉ s`
  (`LGT.FermionFock.c_basis_of_mem`, `LGT.FermionFock.c_basis_of_notMem`);
* so the matrix of `c†_a` is the conjugate transpose of that of `c_a`
  (`LGT.FermionFock.basisConj_cdag_single_apply`), the parity is the diagonal matrix
  `(-1)^{|s|}` (`LGT.FermionFock.basisConj_parity`) and the number operator `Σ_a c†_a c_a` the
  diagonal matrix `|s|` (`LGT.FermionFock.basisConj_sum_number`).

Written in this basis, as operators on `Finset n →₀ ℂ`, the fermion site of `N` colours is a
matter site of the form required by the configuration matrices of
`LGT.GroupElement.matrixSystem` (`LGT.FermionFock.basisMatter`), for any representation
`D : G →* Matrix n n ℂ` and with the gauge action twisted by a character, such as the
determinant factor `det(D(g⁻¹))` of the staggered fermions on the odd vertices
(`LGT.FermionFock.detChar`).

Sources: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`, the fermionic
spinors `ψ†_m` in a representation of the gauge group and their staggering (lines 180–205);
Zohar and Cirac, arXiv:1805.05347, lines 66–72 (fermions of `N` colours).

## Main definitions

* `LGT.FermionFock.basis` — the occupation basis of `Λ(ℂⁿ)`.
* `LGT.FermionFock.insertSign` — the sign `ε_{a,t}`.
* `LGT.FermionFock.basisConj` — operators on `Λ(ℂⁿ)` as operators on `Finset n →₀ ℂ`.
* `LGT.FermionFock.detChar` — the determinant of a representation, as a character.
* `LGT.FermionFock.basisMatter` — the site of `N` colours as matter in the occupation basis.
* `LGT.FermionFock.powNumber` — the operator `u^N` of a site of `N` colours.

## Main results

* `LGT.FermionFock.basisConj_cdag_single_apply` — `⟨o|c†_a|o'⟩ = ⟨o'|c_a|o⟩*`.
* `LGT.FermionFock.basisConj_parity`, `LGT.FermionFock.basisConj_sum_number` — the parity and the
  number operator are diagonal.
* `LGT.FermionFock.diagEnd_mul_basisConj_cdag`, `LGT.FermionFock.diagEnd_mul_basisConj_c` — a
  diagonal operator moved past `c†_a` or `c_a`.
* `LGT.FermionFock.basisConj_secondQ_smul_one` — the second quantization of `z 1` is `z^N`.
* `LGT.FermionFock.parity_mem_basisMatter_invariants`,
  `LGT.FermionFock.number_mem_basisMatter_invariants` — both are gauge invariant.
* `LGT.FermionFock.isLadder_number_ψdag`, `LGT.FermionFock.isLadder_number_ψ` — `[N, ψ†_m] = ψ†_m`
  and `[N, ψ_m] = -ψ_m`; `LGT.FermionFock.isPhased_powNumber_ψdag`,
  `LGT.FermionFock.isPhased_powNumber_ψ` — `u^N ψ†_m = u ψ†_m u^N` and `u^N ψ_m = u⁻¹ ψ_m u^N`.
-/

open CliffordAlgebra

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-! ### The occupation basis -/

variable (n) in
/-- **The occupation basis** of the Fock space: the ordered product `c†_{a₁} ⋯ c†_{a_k} |Ω⟩`,
`a₁ < ⋯ < a_k`, of the colours of `s`. Source: arXiv:1607.08121, lines 180–205. -/
def basis : Module.Basis (Finset n) ℂ (Fock n) :=
  (Pi.basisFun ℂ n).ExteriorAlgebra

/-- The basis vector of `s` is the ordered product of the one-particle vectors of its colours. -/
theorem basis_eq (s : Finset n) :
    basis n s = (List.ofFn fun i ↦
      ExteriorAlgebra.ι ℂ (Pi.single (s.orderEmbOfFin rfl i) 1 : n → ℂ)).prod := by
  rw [basis, ExteriorAlgebra.basis_apply]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, Function.comp_apply,
    Pi.basisFun_apply]
  rfl

omit [Fintype n] [LinearOrder n] in
/-- `c_a` annihilates a product of one-particle vectors without the colour `a`. -/
theorem c_list_prod (a : n) :
    ∀ l : List (n → ℂ), (∀ m ∈ l, m a = 0) → c a (l.map (ExteriorAlgebra.ι ℂ)).prod = 0
  | [], _ => by simp [c, contractLeft_one]
  | m :: l, h => by
    rw [List.map_cons, List.prod_cons, c_ι_mul, h m List.mem_cons_self,
      c_list_prod a l fun m' hm' ↦ h m' (List.mem_cons_of_mem _ hm'), zero_smul, mul_zero,
      sub_zero]

/-- `c_a |t⟩ = 0` for `a ∉ t`. -/
theorem c_basis_of_notMem {a : n} {t : Finset n} (ha : a ∉ t) : c a (basis n t) = 0 := by
  rw [basis_eq, show (List.ofFn fun i ↦
      ExteriorAlgebra.ι ℂ (Pi.single (t.orderEmbOfFin rfl i) 1 : n → ℂ)) =
      (List.ofFn fun i ↦ (Pi.single (t.orderEmbOfFin rfl i) 1 : n → ℂ)).map
        (ExteriorAlgebra.ι ℂ) from List.map_ofFn.symm]
  refine c_list_prod a _ fun m hm ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  have hi := t.orderEmbOfFin_mem rfl i
  rw [Pi.single_apply]
  split_ifs with h
  · rw [← h] at hi
    exact absurd hi ha
  · rfl

/-- The parity is `(-1)^{|s|}` on the basis vector of `s`. -/
theorem involute_basis (s : Finset n) :
    involute (basis n s) = (-1 : ℂ) ^ s.card • basis n s := by
  rw [basis_eq, map_list_prod, List.map_ofFn]
  have h : ∀ m : n → ℂ, involute (ExteriorAlgebra.ι ℂ m) = -ExteriorAlgebra.ι ℂ m := fun m ↦
    involute_ι m
  have key : ∀ {k : ℕ} (F : Fin k → Fock n),
      (List.ofFn fun i ↦ -F i).prod = (-1) ^ k * (List.ofFn F).prod := fun F ↦ by
    rw [show (fun i ↦ -F i) = Neg.neg ∘ F from rfl, ← List.map_ofFn, List.prod_map_neg,
      List.length_ofFn]
  simp only [Function.comp_def, h]
  rw [key, Algebra.smul_def]
  simp
/-- The basis vector of `{a}` is the one-particle vector `e_a`. -/
theorem basis_singleton (a : n) : basis n {a} = ExteriorAlgebra.ι ℂ (Pi.single a 1) := by
  rw [basis, ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton a)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Function.comp_apply, Pi.basisFun_apply]
  change ExteriorAlgebra.ι ℂ (Pi.single (({a} : Finset n).orderEmbOfFin _ 0) 1) = _
  rw [Finset.orderEmbOfFin_singleton]

/-- `c†_a |t⟩ = 0` for `a ∈ t`: no colour is occupied twice. -/
theorem cdag_basis_of_mem {a : n} {t : Finset n} (ha : a ∈ t) : cdag a (basis n t) = 0 := by
  rw [cdag_apply, ← basis_singleton]
  exact ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ n)
    (Set.powersetCard.ofCard (Finset.card_singleton a)) (Set.powersetCard.ofCard rfl)
    (by simpa [Set.powersetCard.val_ofCard] using ha)

/-- `c†_a |t⟩ = ± |t ∪ {a}⟩` for `a ∉ t`. -/
theorem exists_cdag_basis_of_notMem {a : n} {t : Finset n} (ha : a ∉ t) :
    ∃ u : ℤˣ, cdag a (basis n t) = u • basis n (insert a t) := by
  have hd : Disjoint (Set.powersetCard.ofCard (Finset.card_singleton a)).val
      (Set.powersetCard.ofCard (rfl : t.card = t.card)).val := by
    simpa [Set.powersetCard.val_ofCard] using ha
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  rw [cdag_apply, ← basis_singleton]
  refine (ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ n) _ _ hd).trans ?_
  congr 2
  rw [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union, Finset.insert_eq]
  rfl


/-- **The sign `ε_{a,t}`** of `c†_a` on the basis vector of `t`: the coefficient of the basis
vector of `t ∪ {a}` in `c†_a |t⟩`. -/
def insertSign (a : n) (t : Finset n) : ℂ :=
  (basis n).repr (cdag a (basis n t)) (insert a t)

/-- `c†_a |t⟩ = ε_{a,t} |t ∪ {a}⟩` with `ε_{a,t} = ±1`, for `a ∉ t`. -/
theorem insertSign_spec {a : n} {t : Finset n} (ha : a ∉ t) :
    cdag a (basis n t) = insertSign a t • basis n (insert a t) ∧
      (insertSign a t = 1 ∨ insertSign a t = -1) := by
  obtain ⟨u, hu⟩ := exists_cdag_basis_of_notMem ha
  have hu' : cdag a (basis n t) = ((u : ℤ) : ℂ) • basis n (insert a t) := by
    rw [hu, Units.smul_def, Int.cast_smul_eq_zsmul]
  have hs : insertSign a t = ((u : ℤ) : ℂ) := by
    rw [insertSign, hu', map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [hs]
  refine ⟨hu', ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- `c†_a |t⟩ = ε_{a,t} |t ∪ {a}⟩` for `a ∉ t`. -/
theorem cdag_basis_of_notMem {a : n} {t : Finset n} (ha : a ∉ t) :
    cdag a (basis n t) = insertSign a t • basis n (insert a t) :=
  (insertSign_spec ha).1

/-- `ε_{a,t}² = 1` for `a ∉ t`. -/
theorem insertSign_mul_self {a : n} {t : Finset n} (ha : a ∉ t) :
    insertSign a t * insertSign a t = 1 := by
  rcases (insertSign_spec ha).2 with h | h <;> rw [h] <;> norm_num

/-- The sign `ε_{a,t}` is real. -/
theorem star_insertSign (a : n) (t : Finset n) : star (insertSign a t) = insertSign a t := by
  by_cases ha : a ∈ t
  · rw [insertSign, cdag_basis_of_mem ha, map_zero, Finsupp.zero_apply, star_zero]
  · rcases (insertSign_spec ha).2 with h | h <;> rw [h] <;> simp

omit [Fintype n] in
/-- `c_a c†_a = 1 - c†_a c_a`. -/
theorem c_cdag_self_apply (a : n) (x : Fock n) : c a (cdag a x) = x - cdag a (c a x) := by
  have h := LinearMap.congr_fun (c_cdag a a) x
  simp only [LinearMap.add_apply, Module.End.mul_apply, ite_true, Module.End.one_apply] at h
  rw [eq_sub_iff_add_eq, h]

/-- `c_a |s⟩ = ε_{a,s∖{a}} |s ∖ {a}⟩` for `a ∈ s`. -/
theorem c_basis_of_mem {a : n} {s : Finset n} (ha : a ∈ s) :
    c a (basis n s) = insertSign a (s.erase a) • basis n (s.erase a) := by
  have hat : a ∉ s.erase a := Finset.notMem_erase a s
  have hs : basis n s = insertSign a (s.erase a) • cdag a (basis n (s.erase a)) := by
    rw [cdag_basis_of_notMem hat, smul_smul, insertSign_mul_self hat, one_smul,
      Finset.insert_erase ha]
  rw [hs, map_smul, c_cdag_self_apply, c_basis_of_notMem hat, map_zero, sub_zero]

/-- The number operator `n_a` of a colour is diagonal: `1` on the sets containing `a`. -/
theorem number_basis (a : n) (s : Finset n) :
    number a (basis n s) = if a ∈ s then basis n s else 0 := by
  rw [number, Module.End.mul_apply]
  split_ifs with ha
  · rw [c_basis_of_mem ha, map_smul, cdag_basis_of_notMem (Finset.notMem_erase a s), smul_smul,
      insertSign_mul_self (Finset.notMem_erase a s), one_smul, Finset.insert_erase ha]
  · rw [c_basis_of_notMem ha, map_zero]



variable (n) in
/-- **The operators of the Fock space in the occupation basis**, as operators on
`Finset n →₀ ℂ`. -/
def basisConj : Module.End ℂ (Fock n) ≃ₐ[ℂ] Module.End ℂ (Finset n →₀ ℂ) :=
  (basis n).repr.conjAlgEquiv ℂ

/-- An operator in the occupation basis, on a basis vector. -/
theorem basisConj_single (K : Module.End ℂ (Fock n)) (t : Finset n) (r : ℂ) :
    basisConj n K (Finsupp.single t r) = (basis n).repr (K (r • basis n t)) := by
  rw [basisConj, LinearEquiv.conjAlgEquiv_apply]
  simp

/-- **The parity is diagonal**, `(-1)^{|s|}`. -/
theorem basisConj_parity : basisConj n parity = diagEnd fun s ↦ (-1 : ℂ) ^ s.card := by
  refine Finsupp.lhom_ext fun s r ↦ ?_
  rw [basisConj_single, diagEnd_single, map_smul, parity_apply, involute_basis, map_smul,
    map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
    smul_eq_mul, mul_one, mul_comm]

/-- **The number operator `Σ_a c†_a c_a` is diagonal**, `|s|`. Source: arXiv:1607.08121,
lines 400–405. -/
theorem basisConj_sum_number :
    basisConj n (∑ a, number a) = diagEnd fun s ↦ (s.card : ℂ) := by
  refine Finsupp.lhom_ext fun s r ↦ ?_
  rw [basisConj_single, diagEnd_single, map_smul, LinearMap.sum_apply]
  simp only [number_basis]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    map_smul, map_nsmul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single,
    smul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]

/-- **`c†_a` is the adjoint of `c_a` in the occupation basis**: `⟨o|c†_a|o'⟩ = ⟨o'|c_a|o⟩*`.
Source: arXiv:1607.08121, lines 410–418. -/
theorem basisConj_cdag_single_apply (a : n) (o o' : Finset n) :
    basisConj n (cdag a) (Finsupp.single o' 1) o =
      star (basisConj n (c a) (Finsupp.single o 1) o') := by
  rw [basisConj_single, basisConj_single, one_smul, one_smul]
  by_cases h1 : a ∈ o'
  · rw [cdag_basis_of_mem h1, map_zero, Finsupp.zero_apply]
    by_cases h2 : a ∈ o
    · rw [c_basis_of_mem h2, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply,
        ite_eq_right (fun (h : o.erase a = o') ↦ Finset.notMem_erase a o (h ▸ h1)), smul_zero,
        star_zero]
    · rw [c_basis_of_notMem h2, map_zero, Finsupp.zero_apply, star_zero]
  · rw [cdag_basis_of_notMem h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply]
    by_cases h2 : a ∈ o
    · rw [c_basis_of_mem h2, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply]
      by_cases h3 : insert a o' = o
      · subst h3
        rw [ite_eq_left rfl, Finset.erase_insert h1, ite_eq_left rfl, smul_eq_mul, mul_one,
          star_insertSign]
      · rw [ite_eq_right h3, ite_eq_right (fun h ↦ h3 (by rw [← h, Finset.insert_erase h2])),
          smul_zero, smul_zero, star_zero]
    · rw [c_basis_of_notMem h2, map_zero, Finsupp.zero_apply, star_zero,
        ite_eq_right (fun (h : insert a o' = o) ↦ h2 (h ▸ Finset.mem_insert_self a o')), smul_zero]

/-- **`c†_a` in the occupation basis**: `|t⟩ ↦ ε_{a,t} |t ∪ {a}⟩` for `a ∉ t`, and `0` for
`a ∈ t`. -/
theorem basisConj_cdag_single (a : n) (t : Finset n) (r : ℂ) :
    basisConj n (cdag a) (Finsupp.single t r) =
      if a ∈ t then 0 else Finsupp.single (insert a t) (insertSign a t * r) := by
  rw [basisConj_single, map_smul]
  split_ifs with ha
  · rw [cdag_basis_of_mem ha, smul_zero, map_zero]
  · rw [cdag_basis_of_notMem ha, smul_smul, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm]

/-- **`c_a` in the occupation basis**: `|s⟩ ↦ ε_{a,s∖{a}} |s ∖ {a}⟩` for `a ∈ s`, and `0` for
`a ∉ s`. -/
theorem basisConj_c_single (a : n) (s : Finset n) (r : ℂ) :
    basisConj n (c a) (Finsupp.single s r) =
      if a ∈ s then Finsupp.single (s.erase a) (insertSign a (s.erase a) * r) else 0 := by
  rw [basisConj_single, map_smul]
  split_ifs with ha
  · rw [c_basis_of_mem ha, smul_smul, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm]
  · rw [c_basis_of_notMem ha, smul_zero, map_zero]

/-- **A diagonal operator moved past `c†_a`**: if `f(t ∪ {a}) = g(t)` for `a ∉ t`, then
`f c†_a = c†_a g`. For the number of fermions, `f = g - 1`; for `u^N`, `f = u⁻¹ g`. -/
theorem diagEnd_mul_basisConj_cdag (a : n) {f g : Finset n → ℂ}
    (h : ∀ t, a ∉ t → f (insert a t) = g t) :
    diagEnd f * basisConj n (cdag a) = basisConj n (cdag a) * diagEnd g :=
  Finsupp.lhom_ext fun t r ↦ by
    simp only [Module.End.mul_apply, diagEnd_single, basisConj_cdag_single]
    split_ifs with ha
    · rw [map_zero]
    · rw [diagEnd_single, h t ha, mul_left_comm]

/-- **A diagonal operator moved past `c_a`**: if `f(s ∖ {a}) = g(s)` for `a ∈ s`, then
`f c_a = c_a g`. -/
theorem diagEnd_mul_basisConj_c (a : n) {f g : Finset n → ℂ}
    (h : ∀ s, a ∈ s → f (s.erase a) = g s) :
    diagEnd f * basisConj n (c a) = basisConj n (c a) * diagEnd g :=
  Finsupp.lhom_ext fun s r ↦ by
    simp only [Module.End.mul_apply, diagEnd_single, basisConj_c_single]
    split_ifs with ha
    · rw [diagEnd_single, h s ha, mul_left_comm]
    · rw [map_zero]

/-! ### The site as matter in the occupation basis -/

variable {G : Type*} [Group G]

/-- **The determinant of a representation**, as a character of the group. The staggered fermions
of arXiv:1607.08121 carry the factor `det(D(g⁻¹))` on the odd vertices (lines 195–205). -/
def detChar (D : G →* Matrix n n ℂ) : G →* ℂˣ :=
  (Matrix.detMonoidHom.comp D).toHomUnits

/-- The value of the determinant character. -/
@[simp]
theorem coe_detChar (D : G →* Matrix n n ℂ) (g : G) : (detChar D g : ℂ) = (D g).det :=
  rfl

variable (D : G →* Matrix n n ℂ) (χ : G →* ℂˣ)

/-- **The site of fermions with colours `n` in the occupation basis**: the matter
`LGT.FermionFock.matter` of the representation `D`, with the gauge action twisted by the
character `χ`, written as operators on `Finset n →₀ ℂ`. The gauge transformation `g` acts by
`χ(g) Λ(D(g))`. Source: arXiv:1607.08121, lines 180–205. -/
def basisMatter : Matter D (Module.End ℂ (Finset n →₀ ℂ)) :=
  ((matter D).twist χ).map (basisConj n).toAlgHom

/-- The annihilation multiplet in the occupation basis. -/
theorem basisMatter_ψ (a : n) : (basisMatter D χ).ψ a = basisConj n (c a) :=
  rfl

/-- The creation multiplet in the occupation basis. -/
theorem basisMatter_ψdag (a : n) : (basisMatter D χ).ψdag a = basisConj n (cdag a) :=
  rfl

/-- **`ψ†_a` is the adjoint of `ψ_a`** in the occupation basis: `⟨o|ψ†_a|o'⟩ = ⟨o'|ψ_a|o⟩*`. -/
theorem basisMatter_ψdag_single_apply (a : n) (o o' : Finset n) :
    (basisMatter D χ).ψdag a (Finsupp.single o' 1) o =
      star ((basisMatter D χ).ψ a (Finsupp.single o 1) o') :=
  basisConj_cdag_single_apply a o o'

/-- The site satisfies the canonical anticommutation relations in the occupation basis. -/
theorem isCAR_basisMatter : (basisMatter D χ).IsCAR where
  ψ_ψ a b := by
    simp only [basisMatter_ψ, ← map_mul, ← map_add, c_c, map_zero]
  ψdag_ψdag a b := by
    simp only [basisMatter_ψdag, ← map_mul, ← map_add, cdag_cdag, map_zero]
  ψ_ψdag a b := by
    simp only [basisMatter_ψ, basisMatter_ψdag, ← map_mul, ← map_add, c_cdag]
    split_ifs <;> simp

/-- **The parity `(-1)^{|s|}` is gauge invariant.** -/
theorem parity_mem_basisMatter_invariants :
    diagEnd (fun s : Finset n ↦ (-1 : ℂ) ^ s.card) ∈ (basisMatter D χ).invariants := by
  rw [← basisConj_parity]
  exact Matter.map_mem_invariants _ _ (Matter.mem_twist_invariants _ _ (parity_mem_invariants D))

/-- The parity `(-1)^{|s|}` is a Jordan–Wigner string element. -/
theorem isJWString_basisMatter :
    (basisMatter D χ).IsJWString (diagEnd fun s : Finset n ↦ (-1 : ℂ) ^ s.card) where
  mul_self := by rw [← basisConj_parity, ← map_mul, parity_mul_self, map_one]
  mem_invariants := parity_mem_basisMatter_invariants D χ
  anticomm_ψ a := by
    rw [← basisConj_parity, basisMatter_ψ, ← map_mul, parity_anticomm_c, map_neg, map_mul]
  anticomm_ψdag a := by
    rw [← basisConj_parity, basisMatter_ψdag, ← map_mul, parity_anticomm_cdag, map_neg, map_mul]

/-- **The number operator `|s|` is gauge invariant**: it is `Σ_a ψ†_a ψ_a`. Source:
arXiv:1607.08121, lines 400–405. -/
theorem number_mem_basisMatter_invariants :
    diagEnd (fun s : Finset n ↦ (s.card : ℂ)) ∈ (basisMatter D χ).invariants := by
  have h : (basisMatter D χ).ψdag ⬝ᵥ (basisMatter D χ).ψ =
      diagEnd fun s : Finset n ↦ (s.card : ℂ) := by
    rw [← basisConj_sum_number, map_sum]
    simp only [dotProduct, basisMatter_ψ, basisMatter_ψdag, number, map_mul]
  rw [← h]
  exact (basisMatter D χ).dotProduct_ψdag_ψ_mem_invariants


/-! ### Ladder and phase relations of the site

In the occupation basis the number `|s|` of fermions and `u^{|s|}` are diagonal, and moving them
past `ψ†_m` or `ψ_m` shifts `|s|` by `±1`. -/

variable (n) in
omit [Fintype n] [LinearOrder n] in
/-- **The operator `u^N` of a site of `N` colours**, `|s⟩ ↦ u^{|s|} |s⟩`. For `u = e^{iα}` it is
`e^{iα Σ_m ψ†_m ψ_m}`, the phase `V_{W'}` of the source. Source: arXiv:1607.08121, lines 1328
and 1812–1819. -/
def powNumber (u : ℂ) : Module.End ℂ (Finset n →₀ ℂ) :=
  diagEnd fun s ↦ u ^ s.card

omit [Fintype n] [LinearOrder n] in
/-- `u^N u'^N = (u u')^N`. -/
theorem powNumber_mul_powNumber (u u' : ℂ) :
    powNumber n u * powNumber n u' = powNumber n (u * u') := by
  rw [powNumber, powNumber, powNumber, diagEnd_mul]
  congr 1
  funext s
  rw [Pi.mul_apply, mul_pow]

omit [Fintype n] [LinearOrder n] in
/-- `1^N = 1`. -/
theorem powNumber_one : powNumber n 1 = 1 := by
  rw [powNumber, ← diagEnd_one]
  congr 1
  funext s
  rw [one_pow, Pi.one_apply]

/-- **The second quantization of a scalar is a power of the number of fermions**:
`Λ(z 1) |s⟩ = z^{|s|} |s⟩`. -/
theorem secondQ_smul_one_basis (z : ℂ) (s : Finset n) :
    secondQ (z • (1 : Matrix n n ℂ)) (basis n s) = z ^ s.card • basis n s := by
  rw [basis_eq, secondQ_apply, map_list_prod, List.map_ofFn]
  have h : ∀ m : n → ℂ, ExteriorAlgebra.map (Matrix.toLin' (z • (1 : Matrix n n ℂ)))
      (ExteriorAlgebra.ι ℂ m) = z • ExteriorAlgebra.ι ℂ m := fun m ↦ by
    rw [ExteriorAlgebra.map_apply_ι, map_smul, Matrix.toLin'_one, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul]
  have key : ∀ {k : ℕ} (F : Fin k → Fock n),
      (List.ofFn fun i ↦ z • F i).prod = z ^ k • (List.ofFn F).prod := fun {k} F ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ih,
        smul_mul_smul_comm, pow_succ']
  simp only [Function.comp_def, h]
  rw [key]

/-- In the occupation basis `Λ(z 1)` is `z^N`. -/
theorem basisConj_secondQ_smul_one (z : ℂ) :
    basisConj n (secondQ (z • (1 : Matrix n n ℂ))) = powNumber n z := by
  refine Finsupp.lhom_ext fun s r ↦ ?_
  rw [basisConj_single, powNumber, diagEnd_single, map_smul, secondQ_smul_one_basis, map_smul,
    map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
    smul_eq_mul, mul_one, mul_comm]

/-- The gauge action of the site in the occupation basis: `χ(g) Λ(D(g))`. -/
theorem basisMatter_charge (g : G) :
    ((basisMatter D χ).charge g : Module.End ℂ (Finset n →₀ ℂ)) =
      (χ g : ℂ) • basisConj n (secondQ (D g)) := by
  change basisConj n (algebraMap ℂ _ (χ g : ℂ) * secondQ (D g)) = _
  rw [map_mul, AlgEquiv.commutes, Algebra.smul_def]

omit [Fintype n] [LinearOrder n] in
/-- `u^N` commutes with the parity: both are diagonal. -/
theorem commute_powNumber_parity (u : ℂ) :
    Commute (powNumber n u) (diagEnd fun s : Finset n ↦ (-1 : ℂ) ^ s.card) := by
  change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

omit [Fintype n] [LinearOrder n] in
/-- The number of fermions commutes with the parity: both are diagonal. -/
theorem commute_number_parity :
    Commute (diagEnd fun s : Finset n ↦ (s.card : ℂ))
      (diagEnd fun s : Finset n ↦ (-1 : ℂ) ^ s.card) := by
  change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-- **The number of fermions rises by one under creation**: `[N, ψ†_m] = ψ†_m`, `N = Σ_m ψ†_m ψ_m`.
Source: arXiv:1607.08121, lines 1768–1774. -/
theorem isLadder_number_ψdag (a : n) :
    IsLadder (diagEnd fun s : Finset n ↦ (s.card : ℂ)) (1 : ℂ) ((basisMatter D χ).ψdag a) := by
  rw [IsLadder, basisMatter_ψdag, diagEnd_mul_basisConj_cdag a
    (g := fun t ↦ (t.card : ℂ) + 1) fun t ht ↦ by
      rw [Finset.card_insert_of_notMem ht]; push_cast; rfl,
    diagEnd_add_one, mul_add, mul_one, add_sub_cancel_left, one_smul]

/-- The number of fermions falls by one under annihilation: `[N, ψ_m] = -ψ_m`. -/
theorem isLadder_number_ψ (a : n) :
    IsLadder (diagEnd fun s : Finset n ↦ (s.card : ℂ)) (-1 : ℂ) ((basisMatter D χ).ψ a) := by
  have h : diagEnd (fun s : Finset n ↦ (s.card : ℂ) - 1) - diagEnd (fun s ↦ (s.card : ℂ)) =
      (-1 : ℂ) • 1 := Finsupp.lhom_ext fun s r ↦ by simp [sub_mul]
  rw [IsLadder, basisMatter_ψ, diagEnd_mul_basisConj_c a (g := fun s ↦ (s.card : ℂ) - 1)
    fun s hs ↦ by rw [← Finset.card_erase_add_one hs]; push_cast; ring, ← mul_sub, h,
    mul_smul_comm, mul_one]

/-- `u^N ψ†_m = u ψ†_m u^N`. -/
theorem isPhased_powNumber_ψdag (u : ℂ) (a : n) :
    IsPhased (powNumber n u) u ((basisMatter D χ).ψdag a) := by
  rw [IsPhased, basisMatter_ψdag, powNumber, diagEnd_mul_basisConj_cdag a
    (g := fun t ↦ u * u ^ t.card) fun t ht ↦ by rw [Finset.card_insert_of_notMem ht, pow_succ,
      mul_comm], diagEnd_const_mul, mul_smul_comm]

/-- `u^N ψ_m = u' ψ_m u^N` when `u' u = 1`. -/
theorem isPhased_powNumber_ψ {u u' : ℂ} (huu : u' * u = 1) (a : n) :
    IsPhased (powNumber n u) u' ((basisMatter D χ).ψ a) := by
  rw [IsPhased, basisMatter_ψ, powNumber, diagEnd_mul_basisConj_c a
    (g := fun s ↦ u' * u ^ s.card) fun s hs ↦ by
      rw [← Finset.card_erase_add_one hs, pow_succ, mul_left_comm, huu, mul_one],
    diagEnd_const_mul, mul_smul_comm]

end FermionFock

end LGT
