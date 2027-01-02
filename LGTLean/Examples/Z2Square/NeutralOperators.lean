/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.PlaneLoops
import LGTLean.Net.NeutralGap

/-!
# Neutral local operators

Consider qubits on the links of the plane `ℤ²`, with the operators `Z_e` and `X_e`, and for every
vertex `v` the product `A_v` of the `X_e` at `v`; a static charge at `v` means `A_v = -1`. A local
operator is *neutral* if it commutes with all `A_v`, that is, if it does not change the static
charges (`LGT.Z2.neutralOperators`). For one vertex the mean `(X + A_v X A_v) / 2` commutes with
`A_v`; it keeps the products `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` with an even number of the links in `G`
at `v`, and maps the others to zero. Hence

* a neutral local operator is a combination of products for *closed* sets `G` with links on the
  same sites (`LGT.Z2.mem_span_closed`);
* a quasi-local operator that commutes with all `A_v` is a limit of neutral local operators
  (`LGT.Z2.mem_closure_neutralOperators`);
* the dynamics of the Hamiltonian without a second field maps the neutral local operators to such
  limits (`LGT.Z2.starDynamics_neutral`).

## Main definitions

* `LGT.Z2.starOp`, `LGT.Z2.starMean`, `LGT.Z2.neutralOperators`.
-/

open Filter Finset ManyBody Topology

open scoped InnerProductSpace symmDiff

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

local notation "𝔼" => (ℤ × ℤ) × Bool
local notation "𝔅" => ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ
local notation "σ" => Matrix.signOn

/-- The operator `A_v` on the plane, as a bounded operator. -/
abbrev starOp (v : ℤ × ℤ) : 𝔅 := signFlip ∅ (shiftStar (Equiv.addRight 1) v)

/-- The sign that a product with the set `G` gets from `A_v`. -/
def starSign (G : Finset 𝔼) (v : ℤ × ℤ) : ℤˣ := ∏ e ∈ shiftStar (Equiv.addRight 1) v, σ G e

/-- A set of links is closed if and only if the product of its `Z_e` commutes with every `A_v`. -/
theorem isClosedSet_iff {G : Finset 𝔼} : IsClosedSet G ↔ ∀ v, starSign G v = 1 := by
  simp only [Prod.forall, starSign, prod_shiftStar]
  rfl

theorem starOp_apply (v : ℤ × ℤ) (f : ConfigL2 𝔼 ℤˣ) (x : 𝔼 → ℤˣ) :
    starOp v f x = f (x * σ (shiftStar (Equiv.addRight 1) v)) := by
  rw [signFlip_apply, signAt_empty, one_mul]

/-- `A_v² = 1`. -/
theorem starOp_mul_self (v : ℤ × ℤ) : starOp v * starOp v = 1 := by
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ ?_)
  rw [mul_apply_eq_comp, starOp_apply, starOp_apply, mul_assoc, Matrix.signOn_mul_self, mul_one,
    one_apply_eq_self]

theorem signAt_mul_flipAt_star (G : Finset 𝔼) (v : ℤ × ℤ) (x : 𝔼 → ℤˣ) :
    signAt G (x * σ (shiftStar (Equiv.addRight 1) v)) =
      signAt G x * ((starSign G v : ℤ) : ℂ) := by
  rw [starSign, ← prod_flipAt_comm]
  simp only [signAt, Pi.mul_apply]
  push_cast
  rw [prod_mul_distrib]

/-- A product conjugated with `A_v`. -/
theorem starOp_conj_signFlip (v : ℤ × ℤ) (G F : Finset 𝔼) :
    starOp v * signFlip G F * starOp v = ((starSign G v : ℤ) : ℂ) • signFlip G F := by
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, starOp_apply, signFlip_apply, starOp_apply,
    signAt_mul_flipAt_star, mul_right_comm x, mul_assoc (x * σ F), Matrix.signOn_mul_self, mul_one,
    _root_.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, signFlip_apply]
  ring

/-- The operators `A_v` commute with each other. -/
theorem commute_starOp (v w : ℤ × ℤ) : Commute (starOp v) (starOp w) := by
  have h1 := starOp_conj_signFlip v ∅ (shiftStar (Equiv.addRight 1) w)
  have h2 : starSign ∅ v = 1 := prod_eq_one fun e _ ↦ rfl
  rw [h2, Units.val_one, Int.cast_one, one_smul] at h1
  change starOp v * starOp w = starOp w * starOp v
  calc starOp v * starOp w = starOp v * starOp w * (starOp v * starOp v) := by
        rw [starOp_mul_self, mul_one]
    _ = starOp v * starOp w * starOp v * starOp v := by rw [mul_assoc, mul_assoc, mul_assoc]
    _ = _ := by rw [h1]

/-- The part of an operator that commutes with `A_v`. -/
def starMean (v : ℤ × ℤ) : 𝔅 →ₗ[ℂ] 𝔅 :=
  (1 / 2 : ℂ) • (LinearMap.id + LinearMap.mulLeft ℂ (starOp v) ∘ₗ LinearMap.mulRight ℂ (starOp v))

theorem starMean_apply (v : ℤ × ℤ) (X : 𝔅) :
    starMean v X = (1 / 2 : ℂ) • (X + starOp v * (X * starOp v)) := rfl

/-- The mean keeps a product with a set `G` that meets the links at `v` in an even number, and
maps the others to zero. -/
theorem starMean_signFlip (v : ℤ × ℤ) (G F : Finset 𝔼) :
    starMean v (signFlip G F) = if starSign G v = 1 then signFlip G F else 0 := by
  rw [starMean_apply, ← mul_assoc, starOp_conj_signFlip]
  rcases Int.units_eq_one_or (starSign G v) with h | h
  · rw [ite_eq_left h, h, Units.val_one, Int.cast_one, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  · rw [ite_eq_right (by rw [h]; decide), h, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_one_smul, add_neg_cancel, smul_zero]

/-- The mean leaves the operators that commute with `A_v` unchanged. -/
theorem starMean_eq_self {v : ℤ × ℤ} {X : 𝔅} (h : Commute (starOp v) X) : starMean v X = X := by
  rw [starMean_apply, ← h.eq, ← mul_assoc, starOp_mul_self, one_mul, ← two_smul ℂ, smul_smul]
  norm_num

/-- The mean commutes with `A_v`. -/
theorem commute_starMean (v : ℤ × ℤ) (X : 𝔅) : Commute (starOp v) (starMean v X) := by
  rw [starMean_apply]
  refine Commute.smul_right ?_ _
  change starOp v * (X + starOp v * (X * starOp v)) = (X + starOp v * (X * starOp v)) * starOp v
  have h := starOp_mul_self v
  rw [mul_add, add_mul, ← mul_assoc, h, one_mul, mul_assoc, mul_assoc X, h, mul_one, add_comm]

/-- If an operator commutes with `A_w`, so does its mean for `A_v`. -/
theorem Commute.starMean {v w : ℤ × ℤ} {X : 𝔅} (h : Commute (starOp w) X) :
    Commute (starOp w) (starMean v X) := by
  rw [starMean_apply]
  exact (h.add_right ((commute_starOp w v).mul_right (h.mul_right (commute_starOp w v)))).smul_right
    _

/-- The mean does not increase the norm. -/
theorem norm_starMean_le (v : ℤ × ℤ) (X : 𝔅) : ‖starMean v X‖ ≤ ‖X‖ := by
  have h1 : ‖starOp v‖ ≤ 1 := norm_signFlip_le _ _
  have h2 : ‖starOp v * (X * starOp v)‖ ≤ ‖X‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_mul h1 (norm_mul_le _ _) (norm_nonneg _)
      zero_le_one).trans ?_)
    rw [one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  rw [starMean_apply, norm_smul]
  have h3 := norm_add_le X (starOp v * (X * starOp v))
  norm_num
  linarith

/-- The mean of an operator on `S₀` acts on `S₀` and the links at `v`. -/
theorem starMean_mem_region {v : ℤ × ℤ} {S₀ : Finset 𝔼} {X : 𝔅}
    (hX : X ∈ (configNet 𝔼 ℤˣ).region S₀) : starMean v X ∈
      (configNet 𝔼 ℤˣ).region (S₀ ∪ shiftStar (Equiv.addRight 1) v) := by
  have h1 := signFlip_mem_region (∅ : Finset 𝔼) (shiftStar (Equiv.addRight 1) v)
  rw [empty_union] at h1
  have h2 := (configNet 𝔼 ℤˣ).mono (subset_union_right (s₁ := S₀)) h1
  have h3 := (configNet 𝔼 ℤˣ).mono (subset_union_left (s₂ := shiftStar (Equiv.addRight 1) v)) hX
  rw [starMean_apply]
  exact Subalgebra.smul_mem _ (add_mem h3 (mul_mem h2 (mul_mem h3 h2))) _

/-- An operator on links that start in the box of size `r` commutes with `A_v` if `v` is outside
of the box of size `r + 1`. -/
theorem commute_starOp_of_far {S₀ : Finset 𝔼} {r : ℕ} (hr : ∀ e ∈ S₀, e.1 ∈ boxVertices r)
    {X : 𝔅} (hX : X ∈ (configNet 𝔼 ℤˣ).region S₀) {v : ℤ × ℤ} (hv : v ∉ boxVertices (r + 1)) :
    Commute (starOp v) X := by
  have h1 := signFlip_mem_region (∅ : Finset 𝔼) (shiftStar (Equiv.addRight 1) v)
  rw [empty_union] at h1
  refine (configNet 𝔼 ℤˣ).commute_of_disjoint (disjoint_left.2 fun e he heS ↦ hv ?_) h1 hX
  have h2 := mem_boxVertices.1 (hr e heS)
  have h3 : ∀ x : ℤ, (Equiv.addRight (1 : ℤ)).symm x = x - 1 := fun _ ↦ rfl
  rw [mem_boxVertices]
  rcases mem_shiftStar he with rfl | rfl | rfl | rfl <;> simp only [h3] at h2 <;> omega

theorem exists_near_box (S₀ : Finset 𝔼) : ∃ r : ℕ, ∀ e ∈ S₀, e.1 ∈ boxVertices r :=
  ⟨S₀.sup linkDistance, fun e he ↦ by
    have h1 := Finset.le_sup (f := linkDistance) he
    rw [linkDistance] at h1
    rw [mem_boxVertices]
    omega⟩

/-- A local operator on the links of `S₀` that commutes with all `A_v` is a linear combination of
the products `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` with `G, F ⊆ S₀` and `G` closed. -/
theorem mem_span_closed {S₀ : Finset 𝔼} {X : 𝔅} (hX : X ∈ (configNet 𝔼 ℤˣ).region S₀)
    (hc : ∀ v, Commute (starOp v) X) :
    X ∈ Submodule.span ℂ {T | ∃ G F, G ⊆ S₀ ∧ F ⊆ S₀ ∧ IsClosedSet G ∧ T = signFlip G F} := by
  have key : ∀ W : Finset (ℤ × ℤ), X ∈ Submodule.span ℂ {T | ∃ G F, G ⊆ S₀ ∧ F ⊆ S₀ ∧
      (∀ v ∈ W, starSign G v = 1) ∧ T = signFlip G F} := fun W ↦ by
    induction W using Finset.induction_on with
    | empty =>
      refine Submodule.span_mono ?_ (region_le_span_signFlip S₀ hX)
      rintro T ⟨G, F, hG, hF, rfl⟩
      exact ⟨G, F, hG, hF, fun v hv ↦ (notMem_empty v hv).elim, rfl⟩
    | insert w W _ ih =>
      have h1 := Submodule.mem_map_of_mem (f := starMean w) ih
      rw [starMean_eq_self (hc w), Submodule.map_span] at h1
      refine Submodule.span_le.2 ?_ h1
      rintro _ ⟨_, ⟨G, F, hG, hF, hGW, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, starMean_signFlip]
      split_ifs with h2
      · refine Submodule.subset_span ⟨G, F, hG, hF, fun v hv ↦ ?_, rfl⟩
        rcases mem_insert.1 hv with rfl | hv
        exacts [h2, hGW v hv]
      · exact zero_mem _
  obtain ⟨r, hr⟩ := exists_near_box S₀
  refine Submodule.span_mono ?_ (key (boxVertices (r + 1)))
  rintro T ⟨G, F, hG, hF, hGW, rfl⟩
  refine ⟨G, F, hG, hF, isClosedSet_iff.2 fun v ↦ ?_, rfl⟩
  by_cases hv : v ∈ boxVertices (r + 1)
  · exact hGW v hv
  · -- the star is far from `G`
    refine prod_eq_one fun e he ↦ ite_eq_right fun h ↦ hv ?_
    have h2 := mem_boxVertices.1 (hr e (hG h))
    have h3 : ∀ x : ℤ, (Equiv.addRight (1 : ℤ)).symm x = x - 1 := fun _ ↦ rfl
    rw [mem_boxVertices]
    rcases mem_shiftStar he with rfl | rfl | rfl | rfl <;> simp only [h3] at h2 <;> omega

/-- **The neutral local operators**: those that commute with all `A_v`. -/
def neutralOperators : Submodule ℂ (quasiLocalStarAlgebra 𝔼 ℤˣ) where
  carrier := {X | (∃ S₀, X.val ∈ (configNet 𝔼 ℤˣ).region S₀) ∧ ∀ v, Commute (starOp v) X.val}
  add_mem' := by
    rintro X Y ⟨⟨S₀, hX⟩, hX'⟩ ⟨⟨S₁, hY⟩, hY'⟩
    exact ⟨⟨S₀ ∪ S₁, add_mem ((configNet 𝔼 ℤˣ).mono subset_union_left hX)
      ((configNet 𝔼 ℤˣ).mono subset_union_right hY)⟩, fun v ↦ (hX' v).add_right (hY' v)⟩
  zero_mem' := ⟨⟨∅, zero_mem _⟩, fun v ↦ Commute.zero_right _⟩
  smul_mem' := by
    rintro c X ⟨⟨S₀, hX⟩, hX'⟩
    exact ⟨⟨S₀, Subalgebra.smul_mem _ hX c⟩, fun v ↦ (hX' v).smul_right c⟩

theorem mem_neutralOperators {X : quasiLocalStarAlgebra 𝔼 ℤˣ} : X ∈ neutralOperators ↔
    (∃ S₀, X.val ∈ (configNet 𝔼 ℤˣ).region S₀) ∧ ∀ v, Commute (starOp v) X.val := Iff.rfl

/-- **Quasi-local operators that commute with all `A_v`** are limits of neutral local operators. -/
theorem mem_closure_neutralOperators {X : quasiLocalStarAlgebra 𝔼 ℤˣ}
    (hX : ∀ v, Commute (starOp v) X.val) :
    X ∈ closure (neutralOperators : Set (quasiLocalStarAlgebra 𝔼 ℤˣ)) := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X hε
  obtain ⟨r, hr⟩ := exists_near_box S₀
  have key : ∀ W : Finset (ℤ × ℤ), ∃ Z : 𝔅, (∃ S₁, Z ∈ (configNet 𝔼 ℤˣ).region S₁) ∧
      (∀ v ∈ W, Commute (starOp v) Z) ∧ (∀ v, Commute (starOp v) Y.val → Commute (starOp v) Z) ∧
        ‖X.val - Z‖ < ε := fun W ↦ by
    induction W using Finset.induction_on with
    | empty => exact ⟨Y.val, ⟨S₀, hY⟩, fun v hv ↦ (notMem_empty v hv).elim, fun _ h ↦ h, hXY⟩
    | insert w W _ ih =>
      obtain ⟨Z, ⟨S₁, h1⟩, h2, h3, h4⟩ := ih
      refine ⟨starMean w Z, ⟨_, starMean_mem_region h1⟩, fun v hv ↦ ?_,
        fun v hv ↦ Commute.starMean (h3 v hv), ?_⟩
      · rcases mem_insert.1 hv with rfl | hv
        exacts [commute_starMean v Z, Commute.starMean (h2 v hv)]
      · rw [← starMean_eq_self (hX w), ← map_sub]
        exact (norm_starMean_le _ _).trans_lt h4
  obtain ⟨Z, ⟨S₁, h1⟩, h2, h3, h4⟩ := key (boxVertices (r + 1))
  refine ⟨⟨Z, LocalNet.region_le_quasiLocal _ _ h1⟩, mem_neutralOperators.2 ⟨⟨S₁, h1⟩, fun v ↦ ?_⟩,
    by rw [dist_eq_norm]; exact h4⟩
  by_cases hv : v ∈ boxVertices (r + 1)
  · exact h2 v hv
  · exact h3 v (commute_starOp_of_far hr hY hv)

/-! ### The dynamics -/

/-- The product `W_p` of the `Z_e` of a plaquette commutes with every `A_v`. -/
theorem starSign_plaquette (p v : ℤ × ℤ) :
    starSign (shiftPlaquette (Equiv.addRight 1) p) v = 1 := by
  have hstar : ∀ e : 𝔼, σ (shiftStar (Equiv.addRight 1) v) e =
      (if e.1 = v then -1 else 1) * if linkEnd e = v then -1 else 1 := by
    rintro ⟨⟨x, y⟩, i⟩
    obtain ⟨a, b⟩ := v
    have h3 : ∀ x : ℤ, (Equiv.addRight (1 : ℤ)).symm x = x - 1 := fun _ ↦ rfl
    have h4 : ((x, y), i) ∈ shiftStar (Equiv.addRight 1) (a, b) ↔
        ¬((x, y) = (a, b) ↔ linkEnd ((x, y), i) = (a, b)) := by
      have e1 : x + 1 = a ↔ x = a - 1 := by omega
      have e2 : y + 1 = b ↔ y = b - 1 := by omega
      have e3 : ¬(x = a ∧ x = a - 1) := by omega
      have e4 : ¬(y = b ∧ y = b - 1) := by omega
      cases i <;> simp only [shiftStar, mem_symmDiff, mem_singleton, Prod.mk.injEq, h3, linkEnd,
        Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, e1, e2, and_true,
        and_false] <;> tauto
    rw [Matrix.signOn, if_congr h4 rfl rfl]
    by_cases h5 : (x, y) = (a, b) <;> by_cases h6 : linkEnd ((x, y), i) = (a, b) <;> simp [h5, h6]
  obtain ⟨a, b⟩ := p
  have h1 : shiftPlaquette (Equiv.addRight 1) (a, b) =
      {((a, b), false), ((a + 1, b), true), ((a, b + 1), false), ((a, b), true)} := by
    ext ⟨⟨u, v⟩, i⟩
    have h2 : ∀ x : ℤ, (Equiv.addRight (1 : ℤ)) x = x + 1 := fun _ ↦ rfl
    simp only [shiftPlaquette, mem_symmDiff, mem_singleton, mem_insert, Prod.mk.injEq, h2]
    cases i <;> simp <;> omega
  rw [starSign, prod_flipAt_comm, h1, prod_insert (by simp), prod_insert (by simp),
    prod_insert (by simp), prod_singleton]
  simp only [hstar, linkEnd, Bool.false_eq_true, ite_false, ite_true]
  generalize (if (a, b) = v then -1 else 1 : ℤˣ) = a₁
  generalize (if (a + 1, b) = v then -1 else 1 : ℤˣ) = a₂
  generalize (if (a, b + 1) = v then -1 else 1 : ℤˣ) = a₃
  generalize (if (a + 1, b + 1) = v then -1 else 1 : ℤˣ) = a₄
  revert a₁ a₂ a₃ a₄
  decide

theorem commute_signFlip_of_starSign {v : ℤ × ℤ} {G : Finset 𝔼} (h : starSign G v = 1)
    (F : Finset 𝔼) : Commute (starOp v) (signFlip G F) := by
  have h1 := commute_starMean v (signFlip G F)
  rwa [starMean_signFlip, ite_eq_left h] at h1

/-- **The `A_v` commute with the Hamiltonian** in every finite region, without a second field. -/
theorem commute_totalOn_planePotential (κ b J : ℝ) (Λ : Finset 𝔼) (v : ℤ × ℤ) :
    Commute (starOp v) (Potential.totalOn Λ (planePotential κ b J 0)) := by
  have h0 : ∀ F, Commute (starOp v) (signFlip ∅ F) := fun F ↦
    commute_signFlip_of_starSign (prod_eq_one fun e _ ↦ rfl) F
  refine Commute.sum_right _ _ _ fun Z _ ↦ ?_
  refine ((Commute.sum_right _ _ _ fun e _ ↦ ?_).add_right
    (Commute.sum_right _ _ _ fun p _ ↦ ?_)).add_right (Commute.sum_right _ _ _ fun w _ ↦ ?_)
  · rw [Complex.ofReal_zero, zero_smul, sub_zero]
    exact ((Commute.one_right _).sub_right (h0 _)).smul_right _
  · exact (commute_signFlip_of_starSign (starSign_plaquette p v) ∅).smul_right _
  · exact (h0 _).smul_right _

theorem planeStar_zero_mem_localCommutators (κ b J : ℝ) (v : ℤ × ℤ) :
    (planeStar v, 0) ∈ localCommutators (planePotential κ b J 0) := by
  refine ⟨⟨_, signFlip_mem_region _ _⟩, .of_forall fun Λ ↦ ?_⟩
  exact sub_eq_zero.2 (commute_totalOn_planePotential κ b J Λ v).eq.symm

/-- The static charges do not change with time. -/
theorem starDynamics_planeStar (κ b J : ℝ) (t : ℝ) (v : ℤ × ℤ) :
    (isDecayingPotential_plane κ b J 0).starDynamics (fun _ _ ↦ 0) t (planeStar v) =
      planeStar v := by
  have hNe : ∀ n : ℕ, NeZero (n + 1) := fun n ↦ inferInstance
  exact (convergesLocally_torusPotential κ b J 0 (L := fun n : ℕ ↦ n + 1)
    (tendsto_add_atTop_nat 1)).starDynamics_eq_self
      (planeStar_zero_mem_localCommutators κ b J v) t

/-- **The dynamics maps neutral local operators to limits of neutral local operators.** -/
theorem starDynamics_neutral (κ b J : ℝ) (t : ℝ) {X : quasiLocalStarAlgebra 𝔼 ℤˣ}
    (hX : X ∈ neutralOperators) :
    (isDecayingPotential_plane κ b J 0).starDynamics (fun _ _ ↦ 0) t X ∈
      closure (neutralOperators : Set (quasiLocalStarAlgebra 𝔼 ℤˣ)) := by
  refine mem_closure_neutralOperators fun v ↦ ?_
  have h1 : planeStar v * X = X * planeStar v := Subtype.ext (hX.2 v).eq
  have h2 := congrArg ((isDecayingPotential_plane κ b J 0).starDynamics (fun _ _ ↦ 0) t) h1
  rw [map_mul, map_mul, starDynamics_planeStar] at h2
  exact congrArg Subtype.val h2

theorem one_mem_neutralOperators : (1 : quasiLocalStarAlgebra 𝔼 ℤˣ) ∈ neutralOperators :=
  ⟨⟨∅, one_mem _⟩, fun _ ↦ Commute.one_right _⟩

end LGT.Z2

end
