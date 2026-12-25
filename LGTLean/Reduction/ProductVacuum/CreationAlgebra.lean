/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolymerClusters
import LGTLean.Reduction.ProductVacuum.CutExcitationNorm

/-!
# The commutative algebra of the creation operators

Let `σ` be an exchange factor. The creation operators `creation σ T` of the central functions `T` of
the configurations commute; for `σ = 1` every function is central, for fermions those on
configurations of even parity. They generate a commutative algebra
`LGT.ProductVacuum.CreationAlgebra`. An element is the creation operator of its vector, its value at
the vacuum (`LGT.ProductVacuum.CreationAlgebra.val_eq`), and this vector is a central function. The
norm on `ℓ²` is a seminorm of this ring (`LGT.ProductVacuum.CreationAlgebra.opSeminorm`), and that
of `creation σ T` is at most the block norm of `T` for `p = 2`.

The vector of a product of elements whose vectors are excited in disjoint sets of sites is the
product of the vectors and of a number of modulus one that depends on the configuration and the sets
only (`LGT.ProductVacuum.CreationAlgebra.vec_prod_of_pairwiseDisjoint`,
`LGT.ProductVacuum.CreationAlgebra.familyFactor`). For `σ = 1` this number is one, for fermions it
is the sign of the reordering.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped ENNReal

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X}

/-! ### Central configurations -/

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
/-- The creation of the vacuum configuration has the factor one. -/
theorem ExchangeFactor.factor_vacuum_left (σ : ExchangeFactor o) (y : Config X) :
    σ.factor o y = 1 := by
  have h1 := σ.cocycle o o y (fun _ ↦ .inl rfl) (fun _ ↦ .inl rfl) fun _ ↦ .inl rfl
  have h2 : join o o y = y := funext fun e ↦ by simp [join]
  rw [h2, σ.factor_vacuum, one_mul, join_vacuum] at h1
  have h3 : σ.factor o y ≠ 0 := fun h0 ↦ by simpa [h0] using σ.norm_factor o y
  exact mul_left_cancel₀ h3 (h1.trans (mul_one _).symm)

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem ExchangeFactor.isCentral_vacuum (σ : ExchangeFactor o) : σ.IsCentral o := fun y _ ↦ by
  rw [σ.factor_vacuum_left, σ.factor_vacuum]

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
/-- **The union of two central configurations is central.** -/
theorem ExchangeFactor.IsCentral.join {σ : ExchangeFactor o} {x y : Config X} (hx : σ.IsCentral x)
    (hy : σ.IsCentral y) (hxy : Apart o x y) : σ.IsCentral (join o x y) := fun z hz ↦ by
  have hxz : Apart o x z := fun e ↦ by
    have h1 := hz e
    grind [ProductVacuum.join]
  have hyz : Apart o y z := fun e ↦ by
    have h1 := hz e
    have h2 := hxy e
    grind [ProductVacuum.join]
  have hsymm : ∀ {x y : Config X}, Apart o x y → Apart o y x := fun h e ↦ (h e).symm
  have h1 := σ.cocycle x y z hxy hxz hyz
  have h2 := σ.cocycle z x y (hsymm hxz) (hsymm hyz) hxy
  have h3 := σ.cocycle y z x hyz (hsymm hxy) (hsymm hxz)
  have h4 : Apart o y (ProductVacuum.join o z x) := fun e ↦ by
    have h1 := hyz e
    have h2 := hxy e
    grind [ProductVacuum.join]
  have h5 : Apart o x (ProductVacuum.join o y z) := fun e ↦ by
    have h1 := hxz e
    have h2 := hxy e
    grind [ProductVacuum.join]
  have h6 : σ.factor x y ≠ 0 := fun h0 ↦ by simpa [h0] using σ.norm_factor x y
  refine mul_left_cancel₀ h6 ?_
  rw [← h1, h2, ← hy _ h4, h3, hx _ h5]

variable (σ : ExchangeFactor o)

open Classical in
/-- The part of a function on the central configurations. -/
def centralPart (T : Config X → ℂ) : Config X → ℂ := fun x ↦ if σ.IsCentral x then T x else 0

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem isCentralFun_centralPart (T : Config X → ℂ) : σ.IsCentralFun (centralPart σ T) :=
  fun _ hx ↦ by_contra fun h ↦ hx (ite_eq_right h)

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
variable {σ} in
theorem of_centralPart_ne_zero {T : Config X → ℂ} {x : Config X} (hx : centralPart σ T x ≠ 0) :
    T x ≠ 0 := fun h ↦ hx (by simp [centralPart, h])

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
variable {σ} in
theorem centralPart_eq {T : Config X → ℂ} (hT : σ.IsCentralFun T) : centralPart σ T = T :=
  funext fun x ↦ by
    rw [centralPart]
    split_ifs with h
    · rfl
    · exact (not_not.1 fun h0 ↦ h (hT x h0)).symm

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
variable {σ} in
theorem ExchangeFactor.IsCentralFun.sum {α : Type*} {s : Finset α} {T : α → Config X → ℂ}
    (hT : ∀ a ∈ s, σ.IsCentralFun (T a)) : σ.IsCentralFun (∑ a ∈ s, T a) := fun x hx ↦ by
  rw [Finset.sum_apply] at hx
  obtain ⟨a, ha, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact hT a ha x h

variable {σ} in
/-- Two operators that commute with all creation operators and agree at the vacuum are equal. -/
theorem eq_of_commute_create {B B' : L1 (Config X) →L[ℂ] L1 (Config X)}
    (hB : ∀ y, Commute B (create σ y)) (hB' : ∀ y, Commute B' (create σ y))
    (h : B (ket o) = B' (ket o)) : B = B' := ext_ket fun y ↦ by
  rw [← create_vacuum σ y, ← mul_apply_eq_comp, ← mul_apply_eq_comp, (hB y).eq, (hB' y).eq,
    mul_apply_eq_comp, mul_apply_eq_comp, h]

/-! ### The algebra -/

/-- **The algebra generated by the creation operators of the central functions.** -/
def creationSubalgebra : Subalgebra ℂ (L1 (Config X) →L[ℂ] L1 (Config X)) :=
  Algebra.adjoin ℂ (creation σ '' {T | σ.IsCentralFun T})

variable {σ} in
theorem commute_create_of_mem {B : L1 (Config X) →L[ℂ] L1 (Config X)}
    (hB : B ∈ creationSubalgebra σ) (y : Config X) : Commute B (create σ y) := by
  have h1 : creationSubalgebra σ ≤ Subalgebra.centralizer ℂ {create σ y} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨T, hT, rfl⟩
    refine (Subalgebra.mem_centralizer_iff ℂ).2 fun _ hz ↦ ?_
    rw [Set.mem_singleton_iff.1 hz]
    exact (commute_creation_of_forall σ fun x hx ↦ commute_create (hT x hx) y).eq.symm
  exact ((Subalgebra.mem_centralizer_iff ℂ).1 (h1 hB) _ rfl).symm

/-- **The algebra generated by the creation operators of the central functions**, as a ring. -/
def CreationAlgebra : Type _ := creationSubalgebra σ

instance : Ring (CreationAlgebra σ) := inferInstanceAs (Ring (creationSubalgebra σ))

instance : CommRing (CreationAlgebra σ) where
  mul_comm :=
    have h := Algebra.isMulCommutative_adjoin ℂ (s := creation σ '' {T | σ.IsCentralFun T}) (by
      rintro _ ⟨T, hT, rfl⟩ _ ⟨T', _, rfl⟩ _
      exact commute_creation hT T')
    h.is_comm.comm

namespace CreationAlgebra

/-- The operator of an element. -/
def val : CreationAlgebra σ →+* (L1 (Config X) →L[ℂ] L1 (Config X)) :=
  (creationSubalgebra σ).val.toRingHom

theorem val_injective : Function.Injective (val σ) := Subtype.val_injective

/-- The creation operator of `T`, restricted to the central configurations, as an element. -/
def of (T : Config X → ℂ) : CreationAlgebra σ :=
  ⟨creation σ (centralPart σ T),
    Algebra.subset_adjoin ⟨_, isCentralFun_centralPart σ T, rfl⟩⟩

theorem val_of_eq (T : Config X → ℂ) : val σ (of σ T) = creation σ (centralPart σ T) := rfl

variable {σ} in
theorem val_of {T : Config X → ℂ} (hT : σ.IsCentralFun T) : val σ (of σ T) = creation σ T := by
  rw [val_of_eq, centralPart_eq hT]

theorem of_add (T T' : Config X → ℂ) : of σ (T + T') = of σ T + of σ T' :=
  val_injective σ (by
    rw [map_add, val_of_eq, val_of_eq, val_of_eq, ← creation_add]
    congr 1
    funext x
    simp only [centralPart, Pi.add_apply]
    split_ifs <;> simp)

theorem of_zero : of σ (0 : Config X → ℂ) = 0 :=
  val_injective σ (by rw [val_of (T := 0) fun x hx ↦ absurd rfl hx, map_zero, creation_zero])

theorem of_sum {α : Type*} (s : Finset α) (T : α → Config X → ℂ) :
    of σ (∑ a ∈ s, T a) = ∑ a ∈ s, of σ (T a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [of_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, of_add, ih]

/-- The vector of an element: its value at the vacuum. -/
def vec (a : CreationAlgebra σ) : Config X → ℂ := WithLp.ofLp (val σ a (ket o))

variable {σ}

theorem vec_of_eq (T : Config X → ℂ) : vec σ (of σ T) = centralPart σ T :=
  funext fun x ↦ creation_vacuum_apply σ _ x

theorem vec_of {T : Config X → ℂ} (hT : σ.IsCentralFun T) : vec σ (of σ T) = T := by
  rw [vec_of_eq, centralPart_eq hT]

theorem vec_one : vec σ (1 : CreationAlgebra σ) = WithLp.ofLp (ket o) := by
  rw [vec, map_one]
  rfl

theorem vec_add (a b : CreationAlgebra σ) : vec σ (a + b) = vec σ a + vec σ b := by
  rw [vec, map_add]
  rfl

theorem vec_sum {α : Type*} (s : Finset α) (a : α → CreationAlgebra σ) :
    vec σ (∑ i ∈ s, a i) = ∑ i ∈ s, vec σ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, vec, map_zero]
    rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vec_add, ih]

theorem commute_create (a : CreationAlgebra σ) (y : Config X) :
    Commute (val σ a) (create σ y) := commute_create_of_mem a.property y

/-- An operator that commutes with the creation operators is the creation operator of its value at
the vacuum, if this is central. -/
theorem eq_creation_of_commute {B : L1 (Config X) →L[ℂ] L1 (Config X)}
    (hB : ∀ y, Commute B (create σ y)) (h : σ.IsCentralFun (WithLp.ofLp (B (ket o)))) :
    B = creation σ (WithLp.ofLp (B (ket o))) := by
  refine eq_of_commute_create hB (fun y ↦ commute_creation_of_forall σ fun x hx ↦
    ProductVacuum.commute_create (h x hx) y) ?_
  ext x
  exact (creation_vacuum_apply σ _ x).symm

/-- **The vector of an element is a central function.** -/
theorem isCentralFun_vec (a : CreationAlgebra σ) : σ.IsCentralFun (vec σ a) := by
  have key : ∀ B ∈ creationSubalgebra σ, σ.IsCentralFun (WithLp.ofLp (B (ket o))) := by
    intro B hB
    refine Algebra.adjoin_induction (p := fun B _ ↦ σ.IsCentralFun (WithLp.ofLp (B (ket o))))
      ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨T, hT, rfl⟩ x hx
      rw [creation_vacuum_apply] at hx
      exact hT x hx
    · intro z x hx
      have h1 : (algebraMap ℂ (L1 (Config X) →L[ℂ] L1 (Config X)) z) (ket o) x =
          z * if x = o then 1 else 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        change z * (ket o : L1 (Config X)) x = _
        rw [ket_apply]
      rw [h1] at hx
      rw [(ite_ne_right_iff.1 (right_ne_zero_of_mul hx)).1]
      exact σ.isCentral_vacuum
    · intro B B' _ _ h h' x hx
      by_cases h0 : B (ket o) x = 0
      · refine h' x fun h1 ↦ hx ?_
        change B (ket o) x + B' (ket o) x = 0
        rw [h0, h1, add_zero]
      · exact h x h0
    · intro B B' hB _ h h' z hz
      have h1 := eq_creation_of_commute (commute_create_of_mem hB) h
      rw [mul_apply_eq_comp, h1, creation_apply] at hz
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨⟨h2, rfl⟩, h3⟩ := ite_ne_right_iff.1 hy
      have h4 := left_ne_zero_of_mul h3
      exact (h x (left_ne_zero_of_mul h4)).join (h' y (right_ne_zero_of_mul h4)) h2
  exact key _ a.property

/-- **An element is the creation operator of its vector.** -/
theorem val_eq (a : CreationAlgebra σ) : val σ a = creation σ (vec σ a) :=
  eq_creation_of_commute (commute_create a) (isCentralFun_vec a)

theorem eq_of (a : CreationAlgebra σ) : a = of σ (vec σ a) :=
  val_injective σ (by rw [val_of (isCentralFun_vec a), ← val_eq])

/-! ### Products with disjoint supports -/

/-- **The product of two elements excited in disjoint sets of sites.** -/
theorem vec_mul_of_disjoint {a b : CreationAlgebra σ} {J J' : Finset E} (hJ : Disjoint J J')
    (ha : ∀ x, vec σ a x ≠ 0 → excited o x ⊆ J) (hb : ∀ x, vec σ b x ≠ 0 → excited o x ⊆ J')
    (z : Config X) : vec σ (a * b) z =
      if excited o z ⊆ J ∪ J' then
        vec σ a (keep o J z) * vec σ b (keep o J' z) * σ.factor (keep o J z) (keep o J' z)
      else 0 := by
  have h1 : vec σ (a * b) z = creation σ (vec σ a) (val σ b (ket o)) z := by
    rw [vec, map_mul, mul_apply_eq_comp, val_eq a]
  rw [h1, creation_apply]
  -- The configurations that contribute.
  have key : ∀ x y, (Apart o x y ∧ join o x y = z) → vec σ a x * vec σ b y ≠ 0 →
      excited o z ⊆ J ∪ J' ∧ x = keep o J z ∧ y = keep o J' z := by
    rintro x y ⟨hxy, rfl⟩ h
    have hx := ha x (left_ne_zero_of_mul h)
    have hy := hb y (right_ne_zero_of_mul h)
    have hx' : ∀ e ∉ J, x e = o e := fun e he ↦ by_contra fun h' ↦ he (hx ((mem_excited o).2 h'))
    have hy' : ∀ e ∉ J', y e = o e := fun e he ↦
      by_contra fun h' ↦ he (hy ((mem_excited o).2 h'))
    refine ⟨fun e he ↦ ?_, funext fun e ↦ ?_, funext fun e ↦ ?_⟩
    · rw [mem_excited, join] at he
      by_contra h2
      rw [Finset.mem_union, not_or] at h2
      rw [ite_eq_left (hx' e h2.1), hy' e h2.2] at he
      exact he rfl
    · rw [keep, join]
      by_cases he : e ∈ J
      · rw [ite_eq_left he, hy' e (Finset.disjoint_left.1 hJ he)]
        split_ifs with h2
        · exact h2
        · rfl
      · rw [ite_eq_right he, hx' e he]
    · rw [keep, join]
      by_cases he : e ∈ J'
      · rw [ite_eq_left he, ite_eq_left (hx' e (Finset.disjoint_right.1 hJ he))]
      · rw [ite_eq_right he, hy' e he]
  split_ifs with hz
  · have h2 : Apart o (keep o J z) (keep o J' z) := fun e ↦ by
      by_cases he : e ∈ J
      · exact Or.inr (by rw [keep, ite_eq_right (Finset.disjoint_left.1 hJ he)])
      · exact Or.inl (by rw [keep, ite_eq_right he])
    have h3 : join o (keep o J z) (keep o J' z) = z := funext fun e ↦ by
      rw [join, keep, keep]
      by_cases he : e ∈ J
      · rw [ite_eq_left he, ite_eq_right (Finset.disjoint_left.1 hJ he)]
        split_ifs with h4
        · exact h4.symm
        · rfl
      · rw [ite_eq_right he, ite_eq_left rfl]
        split_ifs with h4
        · rfl
        · by_contra h5
          exact (Finset.mem_union.1 (hz ((mem_excited o).2 (Ne.symm h5)))).elim he h4
    rw [Finset.sum_eq_single (keep o J z), Finset.sum_eq_single (keep o J' z), ite_eq_left ⟨h2, h3⟩]
    · rfl
    · intro y _ hy
      split_ifs with h
      · by_contra h0
        exact hy (key _ y h (left_ne_zero_of_mul h0)).2.2
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with h
      · by_contra h0
        exact hx (key x y h (left_ne_zero_of_mul h0)).2.1
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with h
    · by_contra h0
      exact hz (key x y h (left_ne_zero_of_mul h0)).1
    · rfl

omit [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem keep_keep_of_subset {J J' : Finset E} (h : J ⊆ J') (z : Config X) :
    keep o J (keep o J' z) = keep o J z := funext fun e ↦ by
  rw [keep, keep, keep]
  split_ifs with h1 h2
  · rfl
  · exact absurd (h h1) h2
  · rfl

/-- A configuration on which the vector of a product does not vanish is the union of two on which
the vectors of the factors do not vanish. -/
theorem exists_of_vec_mul_ne_zero {a b : CreationAlgebra σ} {z : Config X}
    (hz : vec σ (a * b) z ≠ 0) :
    ∃ x y, Apart o x y ∧ join o x y = z ∧ vec σ a x ≠ 0 ∧ vec σ b y ≠ 0 := by
  have h1 : vec σ (a * b) z = creation σ (vec σ a) (val σ b (ket o)) z := by
    rw [vec, map_mul, mul_apply_eq_comp, val_eq a]
  rw [h1, creation_apply] at hz
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨h2, h3⟩ := ite_ne_right_iff.1 hy
  have h4 := left_ne_zero_of_mul h3
  exact ⟨x, y, h2.1, h2.2, left_ne_zero_of_mul h4, right_ne_zero_of_mul h4⟩

variable (σ) in
/-- **The factor of a family of disjoint sets of sites** for the configuration `z`: the coefficient
of the restriction of `z` to the union of the sets `J i` in the product of the creation operators of
the restrictions of `z` to the `J i`. -/
def familyFactor {α : Type*} (J : α → Finset E) (A : Finset α) (z : Config X) : ℂ :=
  open Classical in
  vec σ (∏ i ∈ A, of σ (Pi.single (keep o (J i) z) 1)) (keep o (A.biUnion J) z)

omit [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem excited_keep_subset [∀ e, DecidableEq (X e)] (J : Finset E) (z : Config X) :
    excited o (keep o J z) ⊆ J := fun e he ↦ by
  rw [mem_excited, keep] at he
  by_contra h2
  rw [ite_eq_right h2] at he
  exact he rfl

theorem vec_of_single (x y : Config X) [Decidable (σ.IsCentral x)] :
    vec σ (of σ (Pi.single x 1)) y = if σ.IsCentral x ∧ y = x then 1 else 0 := by
  rw [vec_of_eq, centralPart]
  by_cases h : y = x
  · subst h
    simp
  · simp [h]

theorem excited_subset_of_vec_prod_single {α : Type*} {J : α → Finset E} (A : Finset α)
    (z x : Config X) (hx : vec σ (∏ i ∈ A, of σ (Pi.single (keep o (J i) z) 1)) x ≠ 0) :
    excited o x ⊆ A.biUnion J := by
  classical
  have key : ∀ F ⊆ A, ∀ x, vec σ (∏ i ∈ F, of σ (Pi.single (keep o (J i) z) 1)) x ≠ 0 →
      excited o x ⊆ F.biUnion J := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ x hx
      rw [Finset.prod_empty, vec_one, ket_apply] at hx
      rw [(ite_ne_right_iff.1 hx).1, (excited_eq_empty_iff o).2 rfl]
      exact Finset.empty_subset _
    | insert i F hi ih =>
      intro hF x hx
      rw [Finset.prod_insert hi] at hx
      obtain ⟨y, w, _, rfl, h2, h3⟩ := exists_of_vec_mul_ne_zero hx
      rw [vec_of_single] at h2
      have h4 := (ite_ne_right_iff.1 h2).1.2
      have h5 := ih ((Finset.subset_insert i F).trans hF) w h3
      rw [Finset.biUnion_insert]
      intro e he
      rw [mem_excited, join] at he
      split_ifs at he with h6
      · exact Finset.mem_union_right _ (h5 ((mem_excited o).2 he))
      · exact Finset.mem_union_left _ (excited_keep_subset (J i) z
          (h4 ▸ (mem_excited o).2 h6))
  exact key A subset_rfl x hx

@[simp]
theorem familyFactor_empty {α : Type*} (J : α → Finset E) (z : Config X) :
    familyFactor σ J ∅ z = 1 := by
  rw [familyFactor, Finset.prod_empty, vec_one, ket_apply, Finset.biUnion_empty]
  exact ite_eq_left (funext fun e ↦ by simp [keep])

open Classical in
/-- The factor of a family with one more set. -/
theorem familyFactor_insert {α : Type*} [DecidableEq α] {J : α → Finset E} {A : Finset α} {i : α}
    (hi : i ∉ A)    (hd : Disjoint (J i) (A.biUnion J)) (z : Config X) :
    familyFactor σ J (insert i A) z = if σ.IsCentral (keep o (J i) z) then
      σ.factor (keep o (J i) z) (keep o (A.biUnion J) z) * familyFactor σ J A z else 0 := by
  rw [familyFactor, Finset.prod_insert hi, vec_mul_of_disjoint hd (fun x hx ↦ ?_)
    (excited_subset_of_vec_prod_single A z), Finset.biUnion_insert,
    ite_eq_left (excited_keep_subset _ z), keep_keep_of_subset Finset.subset_union_left,
    keep_keep_of_subset Finset.subset_union_right, vec_of_single, familyFactor]
  · split_ifs with h1 h2 h2
    · rw [one_mul, mul_comm]
    · exact absurd h1.1 h2
    · exact absurd ⟨h2, rfl⟩ h1
    · rw [zero_mul, zero_mul]
  · rw [vec_of_single] at hx
    rw [(ite_ne_right_iff.1 hx).1.2]
    exact excited_keep_subset _ z

/-- For bosons and spins the factor of a family is one. -/
theorem familyFactor_trivial {α : Type*} {J : α → Finset E} {A : Finset α}
    (hJ : (A : Set α).PairwiseDisjoint J) (z : Config X) :
    familyFactor (.trivial o) J A z = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact familyFactor_empty J z
  | insert i A hi ih =>
    rw [familyFactor_insert hi ((Finset.disjoint_biUnion_right _ _ _).2 fun j hj ↦
      hJ (by simp) (by simp [hj]) fun h ↦ hi (h ▸ hj)), ite_eq_left (isCentral_trivial _),
      ih (hJ.subset (by simp))]
    exact mul_one _

/-- **The product of elements excited in pairwise disjoint sets of sites.** -/
theorem vec_prod_of_pairwiseDisjoint {α : Type*} {A : Finset α} {a : α → CreationAlgebra σ}
    {J : α → Finset E} (hJ : (A : Set α).PairwiseDisjoint J)
    (ha : ∀ i ∈ A, ∀ x, vec σ (a i) x ≠ 0 → excited o x ⊆ J i) (z : Config X) :
    vec σ (∏ i ∈ A, a i) z = if excited o z ⊆ A.biUnion J then
      familyFactor σ J A z * ∏ i ∈ A, vec σ (a i) (keep o (J i) z) else 0 := by
  classical
  induction A using Finset.induction_on generalizing z with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, vec_one, ket_apply, Finset.biUnion_empty,
      familyFactor_empty, one_mul]
    exact if_congr (by rw [Finset.subset_empty, excited_eq_empty_iff]) rfl rfl
  | insert i A hi ih =>
    have hJ' : (A : Set α).PairwiseDisjoint J := hJ.subset (by simp)
    have h1 := ih hJ' fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hd : Disjoint (J i) (A.biUnion J) := (Finset.disjoint_biUnion_right _ _ _).2 fun j hj ↦
      hJ (by simp) (by simp [hj]) fun h ↦ hi (h ▸ hj)
    have hF : familyFactor σ J A (keep o (A.biUnion J) z) = familyFactor σ J A z := by
      rw [familyFactor, familyFactor, keep_keep_of_subset subset_rfl]
      refine congrArg (fun a ↦ vec σ a (keep o (A.biUnion J) z))
        (Finset.prod_congr rfl fun j hj ↦ ?_)
      rw [keep_keep_of_subset (Finset.subset_biUnion_of_mem J hj)]
    rw [Finset.prod_insert hi, vec_mul_of_disjoint hd (ha i (Finset.mem_insert_self _ _))
      (fun x hx ↦ by
        rw [h1] at hx
        exact (ite_ne_right_iff.1 hx).1), Finset.biUnion_insert]
    refine if_congr Iff.rfl ?_ rfl
    rw [h1, ite_eq_left (excited_keep_subset _ z), hF, familyFactor_insert hi hd,
      Finset.prod_insert hi]
    have h2 : ∏ j ∈ A, vec σ (a j) (keep o (J j) (keep o (A.biUnion J) z)) =
        ∏ j ∈ A, vec σ (a j) (keep o (J j) z) := Finset.prod_congr rfl fun j hj ↦ by
      rw [keep_keep_of_subset (Finset.subset_biUnion_of_mem J hj)]
    rw [h2]
    split_ifs with hc
    · ring
    · have h3 : vec σ (a i) (keep o (J i) z) = 0 := not_not.1 fun h0 ↦
        hc (isCentralFun_vec (a i) _ h0)
      rw [h3]
      ring

/-- Induction for the configurations on which the vector of a product does not vanish. -/
theorem vec_prod_induction {α : Type*} [DecidableEq α] {a : α → CreationAlgebra σ}
    {P : Finset α → Config X → Prop} (h0 : P ∅ o) {A : Finset α}
    (h : ∀ F ⊆ A, ∀ i ∈ A, i ∉ F → ∀ x y, Apart o x y → vec σ (a i) x ≠ 0 → P F y →
      P (insert i F) (join o x y)) {z : Config X} (hz : vec σ (∏ i ∈ A, a i) z ≠ 0) : P A z := by
  have key : ∀ F ⊆ A, ∀ z, vec σ (∏ i ∈ F, a i) z ≠ 0 → P F z := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ z hz
      rw [Finset.prod_empty, vec_one, ket_apply] at hz
      rwa [(ite_ne_right_iff.1 hz).1]
    | insert i F hi ih =>
      intro hF z hz
      rw [Finset.prod_insert hi] at hz
      obtain ⟨x, y, h1, rfl, h2, h3⟩ := exists_of_vec_mul_ne_zero hz
      have hF' := (Finset.subset_insert i F).trans hF
      exact h F hF' i (hF (Finset.mem_insert_self i F)) hi x y h1 h2 (ih hF' y h3)
  exact key A subset_rfl z hz

/-- The square of a creation operator vanishes if its configurations have a common excited site. -/
theorem of_sq_eq_zero {T : Config X → ℂ} (h : ∀ x y, T x ≠ 0 → T y ≠ 0 → ¬ Apart o x y) :
    of σ T ^ 2 = 0 := by
  rw [eq_of (of σ T ^ 2), ← of_zero σ]
  congr 1
  funext z
  by_contra hz
  rw [sq] at hz
  obtain ⟨x, y, h1, -, h2, h3⟩ := exists_of_vec_mul_ne_zero hz
  rw [vec_of_eq] at h2 h3
  exact h x y (of_centralPart_ne_zero h2) (of_centralPart_ne_zero h3) h1

/-! ### The norm -/

/-- The operators on `ℓ¹` as operators on `ℓ²`. -/
def toL2Op : (L1 (Config X) →L[ℂ] L1 (Config X)) ≃A[ℂ]
    (EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X)) :=
  ((PiLp.continuousLinearEquiv 1 ℂ fun _ : Config X ↦ ℂ).trans
    (PiLp.continuousLinearEquiv 2 ℂ fun _ : Config X ↦ ℂ).symm).conjContinuousAlgEquiv

omit [∀ e, DecidableEq (X e)] in
theorem toL2Op_apply (B : L1 (Config X) →L[ℂ] L1 (Config X)) (f : L1 (Config X)) :
    toL2Op B (WithLp.toLp 2 (WithLp.ofLp f)) = WithLp.toLp 2 (WithLp.ofLp (B f)) := rfl

variable (σ) in
/-- **The operator norm on `ℓ²`** as a seminorm of the ring of creation operators. -/
def opSeminorm : RingSeminorm (CreationAlgebra σ) where
  toFun a := ‖toL2Op (val σ a)‖
  map_zero' := by rw [map_zero, map_zero, norm_zero]
  add_le' a b := by rw [map_add, map_add]; exact norm_add_le _ _
  neg' a := by rw [map_neg, map_neg, norm_neg]
  mul_le' a b := by rw [map_mul, map_mul]; exact norm_mul_le _ _

theorem opSeminorm_apply (a : CreationAlgebra σ) : opSeminorm σ a = ‖toL2Op (val σ a)‖ := rfl

theorem opSeminorm_one_le : opSeminorm σ 1 ≤ 1 := by
  rw [opSeminorm_apply, map_one, map_one]
  exact ContinuousLinearMap.norm_id_le

/-- The vector of a product. -/
theorem norm_vec_mul_le (a b : CreationAlgebra σ) :
    ‖WithLp.toLp 2 (vec σ (a * b))‖ ≤ opSeminorm σ a * ‖WithLp.toLp 2 (vec σ b)‖ := by
  have h : WithLp.toLp 2 (vec σ (a * b)) = toL2Op (val σ a) (WithLp.toLp 2 (vec σ b)) := by
    rw [vec, vec, toL2Op_apply, map_mul, mul_apply_eq_comp]
  rw [h]
  exact ContinuousLinearMap.le_opNorm _ _

/-- The norm of a creation operator is at most the block norm of its function. -/
theorem opSeminorm_of_le {T : Config X → ℂ} (hT : σ.IsCentralFun T) :
    opSeminorm σ (of σ T) ≤ excNorm (lpSeminorm 2) o T := by
  rw [opSeminorm_apply, val_of hT]
  refine ContinuousLinearMap.opNorm_le_bound _ (excNorm_nonneg _ o T) fun f ↦ ?_
  exact (isExcitationNorm_lpSeminorm 2 σ).seminorm_creation_le hT
    (WithLp.toLp 1 (WithLp.ofLp f))

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem _root_.LGT.ProductVacuum.exp_of_mul_self_eq_zero {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} (h : a * a = 0) :
    NormedSpace.exp a = 1 + a := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
  have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • a ^ n))
      (∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹ • a ^ n)) := hasSum_sum_of_ne_finset_zero
    fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (Finset.mem_range.not.1 hn))
      rw [pow_add, sq, h, zero_mul, smul_zero]
  rw [h1.unique h2]
  simp [Finset.sum_range_succ]

/-- The exponential of a sum of creation operators of vanishing square. -/
theorem exp_sum_eq_prod {α : Type*} (s : Finset α) (T : α → Config X → ℂ)
    (hT : ∀ i ∈ s, σ.IsCentralFun (T i)) (h : ∀ i ∈ s, of σ (T i) ^ 2 = 0) :
    NormedSpace.exp (creation σ (∑ i ∈ s, T i)) = val σ (∏ i ∈ s, (1 + of σ (T i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, creation_zero, NormedSpace.exp_zero, Finset.prod_empty, map_one]
  | insert i s hi ih =>
    have hTi := hT i (Finset.mem_insert_self i s)
    have h1 : creation σ (T i) * creation σ (T i) = 0 := by
      have h2 := congrArg (val σ) (h i (Finset.mem_insert_self i s))
      rwa [sq, map_mul, map_zero, val_of hTi] at h2
    have h2 := exp_of_mul_self_eq_zero h1
    rw [Finset.sum_insert hi, creation_add, exp_add_of_commute (commute_creation hTi _),
      ih (fun j hj ↦ hT j (Finset.mem_insert_of_mem hj)) fun j hj ↦
        h j (Finset.mem_insert_of_mem hj), Finset.prod_insert hi, map_mul, h2, map_add, map_one,
      val_of hTi]

end CreationAlgebra

end ProductVacuum

end LGT

end
