/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionInvariant
import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# Fermions in the defining representation of `SU(N)`

Let a group act on `N ≥ 1` fermionic modes by the matrices `D(g)`, and let these include every
matrix of `SU(N)`. The operators on the Fock space that commute with the action are the linear
combinations of

* the projections `P_k` onto the states with `k` particles, `k = 0, …, N`, and
* if `det D(g) = 1` for all `g`, the two operators `|full⟩⟨Ω|` and `|Ω⟩⟨full|`

(`LGT.FermionFock.toSubmodule_fockCommutant_eq_span`,
`LGT.FermionFock.toSubmodule_fockCommutant_eq_span_of_det_ne_one`). So the algebra has dimension
`N + 3` for `SU(N)` and `N + 1` for `U(N)` (`LGT.FermionFock.finrank_fockCommutant`,
`LGT.FermionFock.finrank_fockCommutant_of_det_ne_one`). For `SU(2)` this is the number five of the
states of a link in the transfer matrix of arXiv:1607.08115, `SU2PEPS.tex`, lines 1342–1350; the
other groups are not in the source.

The proof uses the diagonal matrices with two entries `i, -i` and the rotations by `π/2` in two
coordinates only.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-! ### Two families of special unitary matrices -/

/-- The diagonal matrix with the entries `i` at `a`, `-i` at `b` and `1` elsewhere. -/
private def phases (a b : n) : n → ℂ :=
  Function.update (Function.update 1 a Complex.I) b (-Complex.I)

omit [Fintype n] in
private theorem prod_phases {a b : n} (hab : a ≠ b) (S : Finset n) :
    ∏ x ∈ S, phases a b x = (if a ∈ S then Complex.I else 1) * if b ∈ S then -Complex.I else 1 := by
  have h : ∀ x, phases a b x = (if x = a then Complex.I else 1) * if x = b then -Complex.I else 1 :=
    fun x ↦ by
      unfold phases
      by_cases hb : x = b
      · subst hb
        simp [hab.symm]
      · by_cases ha : x = a
        · subst ha
          simp [hb]
        · simp [ha, hb]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq']

private theorem diagonal_phases_mem {a b : n} (hab : a ≠ b) :
    diagonal (phases a b) ∈ specialUnitaryGroup n ℂ := by
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    unfold phases
    by_cases hb : x = b
    · subst hb
      simp
    · by_cases ha : x = a
      · subst ha
        simp [hb]
      · simp [ha, hb]
  · rw [det_diagonal, prod_phases hab]
    simp

/-- The rotation `e_a ↦ -e_b`, `e_b ↦ e_a`. -/
private def quarterTurn (a b : n) : Matrix n n ℂ :=
  (Equiv.swap a b).permMatrix ℂ * diagonal (Function.update 1 a (-1))

private theorem quarterTurn_apply (a b x y : n) :
    quarterTurn a b x y =
      if Equiv.swap a b x = y then (Function.update 1 a (-1) : n → ℂ) y else 0 := by
  rw [quarterTurn, mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_some_iff, ite_mul, one_mul, zero_mul]

private theorem quarterTurn_mem {a b : n} (hab : a ≠ b) :
    quarterTurn a b ∈ specialUnitaryGroup n ℂ := by
  refine mem_specialUnitaryGroup_iff.mpr ⟨mul_mem (Equiv.Perm.permMatrix_mem_unitaryGroup _)
    (mem_unitaryGroup_iff'.mpr ?_), ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    by_cases ha : x = a
    · subst ha
      simp
    · simp [ha]
  · rw [quarterTurn, det_mul, det_permutation, Equiv.Perm.sign_swap hab, det_diagonal,
      Finset.prod_update_of_mem (Finset.mem_univ a)]
    simp

/-! ### Their action on the occupation basis -/

/-- The coordinate of `Λ(M) v` at an eigenstate of `Λ(Mᵀ)`. -/
theorem repr_secondQ_of_transpose {M : Matrix n n ℂ} {T : Finset n} {z : ℂ}
    (h : secondQ Mᵀ (basis n T) = z • basis n T) (v : Fock n) :
    (basis n).repr (secondQ M v) T = z * (basis n).repr v T := by
  refine LinearMap.congr_fun (f := (basis n).coord T ∘ₗ secondQ M)
    (g := z • (basis n).coord T) ((basis n).ext fun S ↦ ?_) v
  change (basis n).repr (secondQ M (basis n S)) T = z * (basis n).repr (basis n S) T
  rw [← repr_secondQ_transpose_basis, h, map_smul, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm]

/-- A matrix that fixes the unit vectors of the occupied modes fixes the state. -/
theorem secondQ_basis_of_fixed {M : Matrix n n ℂ} {S : Finset n}
    (h : ∀ x ∈ S, ∀ y, M y x = if y = x then 1 else 0) : secondQ M (basis n S) = basis n S := by
  induction S using Finset.induction_on with
  | empty =>
    rw [basis_empty, secondQ_apply_one]
  | insert a S ha ih =>
    have h1 := cdag_basis_of_notMem ha
    have h2 := insertSign_mul_self ha
    have h3 : basis n (insert a S) = insertSign a S • cdag a (basis n S) := by
      rw [h1, smul_smul, h2, one_smul]
    rw [h3, map_smul, secondQ_cdag_apply, ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)]
    congr 1
    simp [h a (Finset.mem_insert_self a S)]

private theorem secondQ_quarterTurn_basis {a b : n} {S : Finset n} (ha : a ∈ S) (hb : b ∉ S) :
    ∃ z : ℂ, z ≠ 0 ∧ secondQ (quarterTurn a b) (basis n S) =
      z • basis n (insert b (S.erase a)) := by
  have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
  have ha' := Finset.notMem_erase a S
  have hb' : b ∉ S.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
  have h3 : basis n S = insertSign a (S.erase a) • cdag a (basis n (S.erase a)) := by
    rw [cdag_basis_of_notMem ha', smul_smul, insertSign_mul_self ha', one_smul,
      Finset.insert_erase ha]
  refine ⟨-(insertSign a (S.erase a) * insertSign b (S.erase a)), ?_, ?_⟩
  · have h1 := insertSign_mul_self ha'
    have h2 := insertSign_mul_self hb'
    exact neg_ne_zero.mpr (mul_ne_zero (fun h ↦ by simp [h] at h1) fun h ↦ by simp [h] at h2)
  · rw [h3, map_smul, secondQ_cdag_apply, secondQ_basis_of_fixed, Finset.sum_eq_single b]
    · rw [quarterTurn_apply, Equiv.swap_apply_right, ite_eq_left rfl, Function.update_self,
        cdag_basis_of_notMem hb', smul_smul, smul_smul]
      congr 1
      ring
    · intro y _ hy
      rw [quarterTurn_apply, ite_eq_right, zero_smul]
      exact fun h ↦ hy ((Equiv.swap a b).injective (h.trans (Equiv.swap_apply_right a b).symm))
    · exact fun h ↦ absurd (Finset.mem_univ b) h
    · intro x hx y
      have hxa := Finset.ne_of_mem_erase hx
      have hxb : x ≠ b := fun h ↦ hb' (h ▸ hx)
      have hiff : Equiv.swap a b y = x ↔ y = x := by
        conv_lhs => rw [← Equiv.swap_apply_of_ne_of_ne hxa hxb]
        exact (Equiv.swap a b).injective.eq_iff
      rw [quarterTurn_apply, Function.update_of_ne hxa]
      exact ite_congr (propext hiff) (fun _ ↦ rfl) fun _ ↦ rfl

/-! ### The operators that commute with `SU(N)` -/

variable {G : Type*} [Group G] {D : G →* Matrix n n ℂ}

/-- An operator that commutes with `SU(N)` has matrix entries only between equal states and between
the vacuum and the full state. -/
theorem repr_eq_zero_of_mem_fockCommutant
    (hD : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U) {K : Module.End ℂ (Fock n)}
    (hK : K ∈ fockCommutant D) {S T : Finset n} (hST : S ≠ T)
    (h1 : ¬(S = ∅ ∧ T = Finset.univ)) (h2 : ¬(S = Finset.univ ∧ T = ∅)) :
    (basis n).repr (K (basis n S)) T = 0 := by
  by_contra hne
  have key : ∀ a b : n, a ≠ b → ∏ x ∈ S, phases a b x = ∏ x ∈ T, phases a b x := fun a b hab ↦ by
    obtain ⟨g, hg⟩ := hD _ (diagonal_phases_mem hab)
    have h3 := LinearMap.congr_fun (mem_fockCommutant_iff.mp hK g) (basis n S)
    rw [hg, mul_apply_eq_comp, mul_apply_eq_comp, secondQ_diagonal_basis, map_smul] at h3
    have h4 := DFunLike.congr_fun (congrArg (basis n).repr h3) T
    have h5 : (basis n).repr (secondQ (diagonal (phases a b)) (K (basis n S))) T =
        (∏ x ∈ T, phases a b x) * (basis n).repr (K (basis n S)) T :=
      repr_secondQ_of_transpose (by rw [diagonal_transpose, secondQ_diagonal_basis]) _
    rw [h5, map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
    exact (mul_right_cancel₀ hne h4).symm
  obtain ⟨a, ha⟩ : ∃ a, ¬(a ∈ S ↔ a ∈ T) := by
    by_contra h
    push Not at h
    exact hST (Finset.ext h)
  have hall : ∀ b, (b ∈ S ↔ a ∈ S) ∧ (b ∈ T ↔ a ∈ T) := fun b ↦ by
    by_cases hab : a = b
    · subst hab
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have h3 := key a b hab
      rw [prod_phases hab, prod_phases hab] at h3
      have hI := Complex.I_ne_zero
      have hI1 : (Complex.I : ℂ) ≠ 1 := fun h ↦ by simpa using congrArg Complex.im h
      have hI2 : (-Complex.I : ℂ) ≠ 1 := fun h ↦ by simpa using congrArg Complex.im h
      have hI3 : (Complex.I : ℂ) ≠ -Complex.I := fun h ↦ hI (self_eq_neg.mp h)
      by_cases h1 : a ∈ S <;> by_cases h2 : a ∈ T <;> by_cases h4 : b ∈ S <;>
        by_cases h5 : b ∈ T <;> simp_all [eq_comm]
  by_cases h3 : a ∈ S
  · have h4 : a ∉ T := fun h ↦ ha ⟨fun _ ↦ h, fun _ ↦ h3⟩
    exact h2 ⟨Finset.eq_univ_iff_forall.mpr fun b ↦ (hall b).1.mpr h3,
      Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ h4 ((hall b).2.mp hb)⟩
  · have h4 : a ∈ T := by
      by_contra h
      exact ha ⟨fun h' ↦ absurd h' h3, fun h' ↦ absurd h' h⟩
    exact h1 ⟨Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ h3 ((hall b).1.mp hb),
      Finset.eq_univ_iff_forall.mpr fun b ↦ (hall b).2.mpr h4⟩

private theorem repr_eq_of_swap (hD : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U)
    {K : Module.End ℂ (Fock n)} (hK : K ∈ fockCommutant D) {a b : n} {S : Finset n} (ha : a ∈ S)
    (hb : b ∉ S) : (basis n).repr (K (basis n S)) S =
      (basis n).repr (K (basis n (insert b (S.erase a)))) (insert b (S.erase a)) := by
  have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
  obtain ⟨g, hg⟩ := hD _ (quarterTurn_mem hab)
  obtain ⟨z, hz, hz'⟩ := secondQ_quarterTurn_basis ha hb
  have h1 : K (basis n S) = (basis n).repr (K (basis n S)) S • basis n S := by
    refine (basis n).repr.injective (Finsupp.ext fun T ↦ ?_)
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
    by_cases hT : S = T
    · subst hT
      simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm hT), mul_zero]
      exact repr_eq_zero_of_mem_fockCommutant hD hK hT
        (fun h ↦ absurd (h.1 ▸ ha) (Finset.notMem_empty a))
        fun h ↦ hb (h.1 ▸ Finset.mem_univ b)
  have h2 := LinearMap.congr_fun (mem_fockCommutant_iff.mp hK g) (basis n S)
  rw [hg, mul_apply_eq_comp, mul_apply_eq_comp, hz', map_smul, h1, map_smul, hz'] at h2
  have h3 := DFunLike.congr_fun (congrArg (basis n).repr h2) (insert b (S.erase a))
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one] at h3
  rw [mul_comm] at h3
  exact mul_left_cancel₀ hz h3

/-- An operator that commutes with `SU(N)` has the same expectation value in all occupation states
with the same number of particles. -/
theorem repr_eq_of_card_eq (hD : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U)
    {K : Module.End ℂ (Fock n)} (hK : K ∈ fockCommutant D) {S T : Finset n} (h : S.card = T.card) :
    (basis n).repr (K (basis n S)) S = (basis n).repr (K (basis n T)) T := by
  induction hm : (S \ T).card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    by_cases hST : S ⊆ T
    · rw [Finset.eq_of_subset_of_card_le hST h.ge]
    · obtain ⟨a, ha, haT⟩ := Finset.not_subset.mp hST
      obtain ⟨b, hb, hbS⟩ : ∃ b ∈ T, b ∉ S := Finset.not_subset.mp fun h' ↦
        hST (Finset.eq_of_subset_of_card_le h' h.le).ge
      rw [repr_eq_of_swap hD hK ha hbS]
      refine ih _ ?_ ?_ rfl
      · rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx ↦ ?_) |>.mpr
          ⟨a, Finset.mem_sdiff.mpr ⟨ha, haT⟩, fun h' ↦ ?_⟩)
        · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
          rcases Finset.mem_insert.mp h1 with rfl | h1
          · exact absurd hb h2
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase h1, h2⟩
        · rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp h').1 with rfl | h1
          · exact hbS ha
          · exact Finset.notMem_erase a S h1
      · rw [Finset.card_insert_of_notMem fun h' ↦ hbS (Finset.mem_of_mem_erase h'),
          Finset.card_erase_add_one ha, h]

variable (n) in
/-- **The operators `P_0, …, P_N`, `|full⟩⟨Ω|`, `|Ω⟩⟨full|`** on the Fock space of `N` modes. -/
def commutantFamily : Fin (Fintype.card n + 1) ⊕ Fin 2 → Module.End ℂ (Fock n)
  | .inl k => (basis n).constr ℂ fun S ↦ if S.card = k then basis n S else 0
  | .inr 0 => ((basis n).coord ∅).smulRight (basis n Finset.univ)
  | .inr 1 => ((basis n).coord Finset.univ).smulRight (basis n ∅)

theorem commutantFamily_inl_basis (k : Fin (Fintype.card n + 1)) (S : Finset n) :
    commutantFamily n (.inl k) (basis n S) = if S.card = k then basis n S else 0 :=
  (basis n).constr_basis ℂ _ S

/-- The projection onto the states with `k` particles is the vector `Σ_{|S| = k} |S⟩ ⊠ |S⟩`. -/
theorem pairVector_commutantFamily_inl (k : Fin (Fintype.card n + 1)) :
    pairVector (commutantFamily n (.inl k)) =
      ∑ S : Finset n with S.card = (k : ℕ), prodVec (basis n S) (basis n S) := by
  rw [pairVector_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [commutantFamily_inl_basis]
  split_ifs
  · rfl
  · rw [map_zero, LinearMap.zero_apply]

private theorem pairVector_coord_smulRight (S : Finset n) (x : Fock n) :
    pairVector (((basis n).coord S).smulRight x) = prodVec x (basis n S) := by
  rw [pairVector_apply, Finset.sum_eq_single S]
  · rw [LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, one_smul]
  · intro T _ hT
    rw [LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hT.symm, zero_smul, map_zero, LinearMap.zero_apply]
  · exact fun h ↦ absurd (Finset.mem_univ S) h

/-- `|full⟩⟨Ω|` is the vector `|full⟩ ⊠ |Ω⟩`. -/
theorem pairVector_commutantFamily_inr_zero :
    pairVector (commutantFamily n (.inr 0)) = prodVec (basis n Finset.univ) (basis n ∅) :=
  pairVector_coord_smulRight ∅ _

/-- `|Ω⟩⟨full|` is the vector `|Ω⟩ ⊠ |full⟩`. -/
theorem pairVector_commutantFamily_inr_one :
    pairVector (commutantFamily n (.inr 1)) = prodVec (basis n ∅) (basis n Finset.univ) :=
  pairVector_coord_smulRight Finset.univ _

private theorem repr_sum_commutantFamily (z : Fin (Fintype.card n + 1) ⊕ Fin 2 → ℂ)
    (S T : Finset n) : (basis n).repr ((∑ x, z x • commutantFamily n x) (basis n S)) T =
      (if S = T then z (.inl ⟨S.card, Nat.lt_succ_of_le S.card_le_univ⟩) else 0) +
        ((if S = ∅ ∧ T = Finset.univ then z (.inr 0) else 0) +
          if S = Finset.univ ∧ T = ∅ then z (.inr 1) else 0) := by
  rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  congr 1
  · rw [Finset.sum_eq_single ⟨S.card, Nat.lt_succ_of_le S.card_le_univ⟩]
    · simp [commutantFamily_inl_basis, Finsupp.single_apply, eq_comm]
    · intro k _ hk
      have h : S.card ≠ k := fun h ↦ hk (Fin.ext h.symm)
      simp [commutantFamily_inl_basis, h]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · congr 1
    · by_cases h1 : S = ∅ <;> by_cases h2 : T = Finset.univ <;>
        simp [commutantFamily, h1, h2, eq_comm]
    · by_cases h1 : S = Finset.univ <;> by_cases h2 : T = ∅ <;>
        simp [commutantFamily, h1, h2, eq_comm]

/-- The projections and the two operators between the vacuum and the full state are linearly
independent, if there is at least one mode. -/
theorem linearIndependent_commutantFamily [Nonempty n] :
    LinearIndependent ℂ (commutantFamily n) := by
  refine Fintype.linearIndependent_iff.mpr fun z hz ↦ ?_
  have hne : (∅ : Finset n) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  have h : ∀ S T, _ = (0 : ℂ) := fun S T ↦ (repr_sum_commutantFamily z S T).symm.trans (by
    rw [hz, LinearMap.zero_apply, map_zero, Finsupp.zero_apply])
  have h0 : z (.inr 0) = 0 := by simpa [hne, hne.symm] using h ∅ Finset.univ
  have h1 : z (.inr 1) = 0 := by simpa [hne, hne.symm] using h Finset.univ ∅
  rintro (k | k)
  · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n))
      (Nat.le_of_lt_succ k.isLt)
    have h2 := h S S
    rw [h0, h1, ite_eq_left rfl] at h2
    simpa [hS] using h2
  · fin_cases k
    · exact h0
    · exact h1

/-- The projections `P_k` commute with every second quantized map. -/
theorem secondQ_mul_commutantFamily_inl (M : Matrix n n ℂ) (k : Fin (Fintype.card n + 1)) :
    secondQ M * commutantFamily n (.inl k) = commutantFamily n (.inl k) * secondQ M := by
  refine (basis n).ext fun S ↦ (basis n).repr.injective (Finsupp.ext fun T ↦ ?_)
  have h : ∀ v, (basis n).repr (commutantFamily n (.inl k) v) T =
      (if T.card = k then 1 else 0) * (basis n).repr v T := fun v ↦ by
    refine LinearMap.congr_fun (f := (basis n).coord T ∘ₗ commutantFamily n (.inl k))
      (g := (if T.card = k then 1 else 0 : ℂ) • (basis n).coord T) ((basis n).ext fun S ↦ ?_) v
    change (basis n).repr (commutantFamily n (.inl k) (basis n S)) T =
      (if T.card = k then 1 else 0) * (basis n).repr (basis n S) T
    by_cases hS : S = T
    · subst hS
      by_cases h : S.card = k <;> simp [commutantFamily_inl_basis, h]
    · by_cases h : S.card = k <;> simp [commutantFamily_inl_basis, h, hS]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h]
  by_cases hST : S.card = T.card
  · by_cases hk : T.card = k <;> simp [commutantFamily_inl_basis, hST, hk]
  · rw [repr_secondQ_basis_of_card_ne M hST, mul_zero]
    by_cases hk : S.card = k
    · simp [commutantFamily_inl_basis, hk, repr_secondQ_basis_of_card_ne M hST]
    · simp [commutantFamily_inl_basis, hk]

/-- The operators `|full⟩⟨Ω|` and `|Ω⟩⟨full|` commute with `Λ(M)` if `det M = 1`. -/
theorem secondQ_mul_commutantFamily_inr {M : Matrix n n ℂ} (hM : M.det = 1) (k : Fin 2) :
    secondQ M * commutantFamily n (.inr k) = commutantFamily n (.inr k) * secondQ M := by
  refine LinearMap.ext fun v ↦ ?_
  have h0 : (basis n).repr (secondQ M v) ∅ = (basis n).repr v ∅ :=
    (repr_secondQ_of_transpose (z := 1) (by rw [basis_empty, secondQ_apply_one, one_smul]) v).trans
      (one_mul _)
  have h1 : (basis n).repr (secondQ M v) Finset.univ = (basis n).repr v Finset.univ :=
    (repr_secondQ_of_transpose (z := 1) (by rw [secondQ_basis_univ, det_transpose, hM]) v).trans
      (one_mul _)
  fin_cases k
  · simp [commutantFamily, h0, secondQ_basis_univ, hM]
  · simp [commutantFamily, h1, basis_empty]

private theorem eq_sum_of_mem_fockCommutant [Nonempty n]
    (hD : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U) {K : Module.End ℂ (Fock n)}
    (hK : K ∈ fockCommutant D) : ∃ z : Fin (Fintype.card n + 1) → ℂ,
      K = ∑ x, (Sum.elim z ![(basis n).repr (K (basis n ∅)) Finset.univ,
        (basis n).repr (K (basis n Finset.univ)) ∅] x) • commutantFamily n x := by
  choose S₀ _ hS₀ using fun k : Fin (Fintype.card n + 1) ↦
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset n)) (Nat.le_of_lt_succ k.isLt)
  refine ⟨fun k ↦ (basis n).repr (K (basis n (S₀ k))) (S₀ k),
    (basis n).ext fun S ↦ (basis n).repr.injective (Finsupp.ext fun T ↦ ?_)⟩
  have hne : (∅ : Finset n) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  rw [repr_sum_commutantFamily]
  by_cases hST : S = T
  · subst hST
    have h1 : ¬(S = ∅ ∧ S = Finset.univ) := fun h ↦ hne (h.1.symm.trans h.2)
    have h2 : ¬(S = Finset.univ ∧ S = ∅) := fun h ↦ hne (h.2.symm.trans h.1)
    rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
    exact repr_eq_of_card_eq hD hK (hS₀ ⟨S.card, Nat.lt_succ_of_le S.card_le_univ⟩).symm
  · rw [ite_eq_right hST, zero_add]
    by_cases h1 : S = ∅ ∧ T = Finset.univ
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hne]
    · by_cases h2 : S = Finset.univ ∧ T = ∅
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hne.symm]
      · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
        exact repr_eq_zero_of_mem_fockCommutant hD hK hST h1 h2

/-- **The operators that commute with `SU(N)`**: if the matrices `D(g)` have determinant one and
include every matrix of `SU(N)`, they are the linear combinations of the projections onto the states
with a given number of particles, of `|full⟩⟨Ω|` and of `|Ω⟩⟨full|`. -/
theorem toSubmodule_fockCommutant_eq_span [Nonempty n]
    (hD : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U) (hdet : ∀ g, (D g).det = 1) :
    Subalgebra.toSubmodule (fockCommutant D) =
      Submodule.span ℂ (Set.range (commutantFamily n)) := by
  refine le_antisymm (fun K hK ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨z, hz⟩ := eq_sum_of_mem_fockCommutant hD hK
    rw [hz]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · rintro _ ⟨k | k, rfl⟩
    · exact mem_fockCommutant_iff.mpr fun g ↦ secondQ_mul_commutantFamily_inl _ k
    · exact mem_fockCommutant_iff.mpr fun g ↦ secondQ_mul_commutantFamily_inr (hdet g) k

/-- **The operators that commute with `U(N)`**: if the matrices `D(g)` include every matrix of
`SU(N)` and one with a determinant other than one, they are the functions of the number of
particles. -/
theorem toSubmodule_fockCommutant_eq_span_of_det_ne_one [Nonempty n]
    (hD : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U) (hdet : ∃ g, (D g).det ≠ 1) :
    Subalgebra.toSubmodule (fockCommutant D) =
      Submodule.span ℂ (Set.range fun k ↦ commutantFamily n (.inl k)) := by
  refine le_antisymm (fun K hK ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨z, hz⟩ := eq_sum_of_mem_fockCommutant hD hK
    obtain ⟨g, hg⟩ := hdet
    have hKg := mem_fockCommutant_iff.mp hK g
    have h0 : (basis n).repr (K (basis n ∅)) Finset.univ = 0 := by
      have h1 := DFunLike.congr_fun (congrArg (basis n).repr
        (LinearMap.congr_fun hKg (basis n ∅))) Finset.univ
      rw [mul_apply_eq_comp, mul_apply_eq_comp, repr_secondQ_of_transpose
        (by rw [secondQ_basis_univ, det_transpose]), basis_empty, secondQ_apply_one,
        ← basis_empty] at h1
      exact by_contra fun hne ↦ hg (mul_right_cancel₀ hne (h1.trans (one_mul _).symm))
    have h2 : (basis n).repr (K (basis n Finset.univ)) ∅ = 0 := by
      have h1 := DFunLike.congr_fun (congrArg (basis n).repr
        (LinearMap.congr_fun hKg (basis n Finset.univ))) ∅
      rw [mul_apply_eq_comp, mul_apply_eq_comp, repr_secondQ_of_transpose (z := 1)
        (by rw [basis_empty, secondQ_apply_one, one_smul]), secondQ_basis_univ, map_smul, map_smul,
        Finsupp.smul_apply, one_mul, smul_eq_mul] at h1
      exact by_contra fun hne ↦ hg (mul_right_cancel₀ hne (h1.symm.trans (one_mul _).symm))
    rw [hz, h0, h2, Fintype.sum_sum_type]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)) ?_
    simp [Fin.sum_univ_two]
  · rintro _ ⟨k, rfl⟩
    exact mem_fockCommutant_iff.mpr fun g ↦ secondQ_mul_commutantFamily_inl _ k

/-- **The algebra of the operators that commute with `SU(N)` has dimension `N + 3`**, `N ≥ 1`. -/
theorem finrank_fockCommutant [Nonempty n] (hD : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U)
    (hdet : ∀ g, (D g).det = 1) :
    Module.finrank ℂ (fockCommutant D) = Fintype.card n + 3 := by
  refine (congrArg (fun W : Submodule ℂ _ ↦ Module.finrank ℂ W)
    (toSubmodule_fockCommutant_eq_span hD hdet)).trans ?_
  rw [finrank_span_eq_card linearIndependent_commutantFamily]
  simp

/-- **The algebra of the operators that commute with `U(N)` has dimension `N + 1`**, `N ≥ 1`. -/
theorem finrank_fockCommutant_of_det_ne_one [Nonempty n]
    (hD : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U) (hdet : ∃ g, (D g).det ≠ 1) :
    Module.finrank ℂ (fockCommutant D) = Fintype.card n + 1 := by
  refine (congrArg (fun W : Submodule ℂ _ ↦ Module.finrank ℂ W)
    (toSubmodule_fockCommutant_eq_span_of_det_ne_one hD hdet)).trans ?_
  refine (finrank_span_eq_card
    (linearIndependent_commutantFamily.comp _ Sum.inl_injective)).trans ?_
  simp

end FermionFock

end LGT

end
