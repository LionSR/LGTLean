/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FactorClusters
import LGTLean.Net.GroupChains
import LGTLean.Net.RandomCluster
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Random clusters for configurations with values in a finite abelian group

Let `B` be a finite abelian group. An open element `e` puts the constraint `σ ∈ Q e` on the
configurations `σ : V → B`, with a subgroup `Q e`, and a set of open elements has the number of the
configurations that satisfy all constraints as a factor.

* `LGT.GroupClusters.countFactor`: this number is a `LGT.ClusterFactor`, so all theorems of
  `LGTLean/Net/FactorClusters.lean` hold.
* `LGT.GroupClusters.exists_eq_on`: **duality.** Let `W` and `W'` be groups of functions on `V` with
  values in the characters of `B`, and let every element of `W` that vanishes outside `L` be in
  `W'`. Then every configuration on which `W'` is trivial agrees on `L` with one on which `W` is
  trivial.
* `LGT.GroupClusters.mean_congr`: **the conditional law of the elements in `K`, given the others,
  depends on these only through the configurations on `L` that they allow**, if the constraints of
  the elements in `K` are about the values on `L`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT

namespace GroupClusters

open SpinClusters GroupChains

variable {V E B : Type*} [AddCommGroup B]

/-! ### The number of solutions -/

/-- The configurations that satisfy the constraints of the open elements. -/
def solutions (Q : E → AddSubgroup (V → B)) (O : Finset E) : AddSubgroup (V → B) := ⨅ e ∈ O, Q e

theorem mem_solutions {Q : E → AddSubgroup (V → B)} {O : Finset E} {σ : V → B} :
    σ ∈ solutions Q O ↔ ∀ e ∈ O, σ ∈ Q e := by
  simp [solutions, AddSubgroup.mem_iInf]

theorem solutions_union [DecidableEq E] (Q : E → AddSubgroup (V → B)) (O O' : Finset E) :
    solutions Q (O ∪ O') = solutions Q O ⊓ solutions Q O' := by
  ext σ
  simp only [mem_solutions, AddSubgroup.mem_inf, mem_union]
  exact ⟨fun h ↦ ⟨fun e he ↦ h e (.inl he), fun e he ↦ h e (.inr he)⟩,
    fun h e he ↦ he.elim (h.1 e) (h.2 e)⟩

theorem solutions_anti (Q : E → AddSubgroup (V → B)) {O O' : Finset E} (h : O ⊆ O') :
    solutions Q O' ≤ solutions Q O := fun _ hσ ↦
  mem_solutions.2 fun e he ↦ mem_solutions.1 hσ e (h he)

/-- **The number of solutions is a factor for random clusters.** -/
def countFactor [Finite V] [Finite B] [DecidableEq E] (Q : E → AddSubgroup (V → B)) :
    ClusterFactor E where
  toFun O := Nat.card (solutions Q O)
  pos O := Nat.cast_pos.2 Nat.card_pos
  anti h := by
    exact_mod_cast Nat.card_mono (Set.toFinite _) (solutions_anti Q h)
  mul_le O O' := by
    have h := RandomCluster.card_mul_card_le (𝒢 := Multiplicative (V → B))
      (H := AddSubgroup.toSubgroup (solutions Q O)) (H' := AddSubgroup.toSubgroup (solutions Q O'))
      (K := AddSubgroup.toSubgroup (solutions Q (O ∩ O')))
      (fun _ hσ ↦ solutions_anti Q inter_subset_left hσ)
      (fun _ hσ ↦ solutions_anti Q inter_subset_right hσ)
    have h1 : Nat.card (AddSubgroup.toSubgroup (solutions Q O) ⊓
        AddSubgroup.toSubgroup (solutions Q O') : Subgroup (Multiplicative (V → B))) =
          Nat.card (solutions Q (O ∪ O')) := by
      rw [solutions_union]
      rfl
    rw [h1] at h
    exact_mod_cast h

/-! ### Duality -/

variable [Fintype V]

/-- The pairing of a function with values in the characters and a configuration. -/
def eval (c : V → AddChar B ℂ) (σ : V → B) : ℂ := ∏ v, c v (σ v)

theorem eval_add_right (c : V → AddChar B ℂ) (σ τ : V → B) :
    eval c (σ + τ) = eval c σ * eval c τ := by
  simp only [eval, Pi.add_apply, AddChar.map_add_eq_mul, prod_mul_distrib]

theorem eval_add_left (c c' : V → AddChar B ℂ) (σ : V → B) :
    eval (c + c') σ = eval c σ * eval c' σ := by
  simp only [eval, Pi.add_apply, AddChar.add_apply, prod_mul_distrib]

/-- A character of a product of groups. -/
theorem char_eq_prod [DecidableEq V] {C : Type*} [AddCommGroup C] (χ : AddChar (V → C) ℂ)
    (σ : V → C) : χ σ = ∏ v, χ (Pi.single v (σ v)) := by
  conv_lhs => rw [← univ_sum_single σ]
  exact map_prod χ.toMonoidHom (fun v ↦ Multiplicative.ofAdd (Pi.single v (σ v))) univ

/-- The configurations on which `W` is trivial. -/
def annihilator (W : AddSubgroup (V → AddChar B ℂ)) : Set (V → B) := {σ | ∀ w ∈ W, eval w σ = 1}

variable [Finite B]

/-- **The double annihilator.** -/
theorem exists_eval_ne_one {W : AddSubgroup (V → AddChar B ℂ)} {c : V → AddChar B ℂ} (hc : c ∉ W) :
    ∃ σ ∈ annihilator W, eval c σ ≠ 1 := by
  classical
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2
    (show (QuotientAddGroup.mk c : (V → AddChar B ℂ) ⧸ W) ≠ 0 from
      fun h ↦ hc ((QuotientAddGroup.eq_zero_iff c).1 h))
  let χ : AddChar (V → AddChar B ℂ) ℂ := ψ.compAddMonoidHom (QuotientAddGroup.mk' W)
  let φ : V → AddChar (AddChar B ℂ) ℂ := fun v ↦
    χ.compAddMonoidHom (AddMonoidHom.single (fun _ ↦ AddChar B ℂ) v)
  let σ : V → B := fun v ↦ AddChar.doubleDualEquiv.symm (φ v)
  have h1 : ∀ w, eval w σ = χ w := fun w ↦ by
    rw [char_eq_prod χ w]
    refine prod_congr rfl fun v _ ↦ ?_
    have h2 : AddChar.doubleDualEmb (σ v) (w v) = φ v (w v) :=
      DFunLike.congr_fun (AddChar.doubleDualEmb_doubleDualEquiv_symm_apply (φ v)) (w v)
    exact h2
  refine ⟨σ, fun w hw ↦ ?_, fun h ↦ hψ ?_⟩
  · rw [h1]
    change ψ (QuotientAddGroup.mk w) = 1
    rw [(QuotientAddGroup.eq_zero_iff w).2 hw, AddChar.map_zero_eq_one]
  · rw [h1] at h
    exact h

/-- **Duality.** See the module docstring. -/
theorem exists_eq_on {W W' : AddSubgroup (V → AddChar B ℂ)} {L : Set V}
    (h : W ⊓ supportedOn (AddChar B ℂ) L ≤ W') {σ' : V → B} (hσ' : σ' ∈ annihilator W') :
    ∃ σ ∈ annihilator W, ∀ v ∈ L, σ v = σ' v := by
  classical
  let H : AddSubgroup (V → B) :=
    { carrier := {τ | ∃ σ ∈ annihilator W, ∀ v ∈ L, σ v = τ v}
      zero_mem' := ⟨0, fun w _ ↦ by simp [eval], fun _ _ ↦ rfl⟩
      add_mem' := by
        rintro τ τ' ⟨σ, h1, h2⟩ ⟨σ', h3, h4⟩
        exact ⟨σ + σ', fun w hw ↦ by rw [eval_add_right, h1 w hw, h3 w hw, one_mul],
          fun v hv ↦ by rw [Pi.add_apply, Pi.add_apply, h2 v hv, h4 v hv]⟩
      neg_mem' := by
        rintro τ ⟨σ, h1, h2⟩
        refine ⟨-σ, fun w hw ↦ ?_, fun v hv ↦ by rw [Pi.neg_apply, Pi.neg_apply, h2 v hv]⟩
        have h3 := eval_add_right w σ (-σ)
        rw [add_neg_cancel, h1 w hw, one_mul] at h3
        rw [← h3]
        simp [eval] }
  by_contra h0
  have hσH : σ' ∉ H := h0
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2
    (show (QuotientAddGroup.mk σ' : (V → B) ⧸ H) ≠ 0 from
      fun h ↦ hσH ((QuotientAddGroup.eq_zero_iff σ').1 h))
  let χ : AddChar (V → B) ℂ := ψ.compAddMonoidHom (QuotientAddGroup.mk' H)
  let c : V → AddChar B ℂ := fun v ↦ χ.compAddMonoidHom (AddMonoidHom.single (fun _ ↦ B) v)
  have h1 : ∀ τ, eval c τ = χ τ := fun τ ↦ (char_eq_prod χ τ).symm
  have h2 : ∀ τ ∈ H, χ τ = 1 := fun τ hτ ↦ by
    change ψ (QuotientAddGroup.mk τ) = 1
    rw [(QuotientAddGroup.eq_zero_iff τ).2 hτ, AddChar.map_zero_eq_one]
  have h3 : c ∈ supportedOn (AddChar B ℂ) L := fun v hv ↦ by
    refine DFunLike.ext _ _ fun b ↦ h2 (Pi.single v b) ⟨0, fun w _ ↦ by simp [eval], fun u hu ↦ ?_⟩
    exact (Pi.single_eq_of_ne (M := fun _ ↦ B) (fun g : u = v ↦ hv (g ▸ hu)) b).symm
  have h4 : c ∈ W := by
    by_contra g
    obtain ⟨σ, hσ, h5⟩ := exists_eval_ne_one g
    exact h5 ((h1 σ).trans (h2 σ ⟨σ, hσ, fun _ _ ↦ rfl⟩))
  exact hψ ((h1 σ').symm.trans (hσ' c (h ⟨h4, h3⟩)))

/-! ### The conditional law -/

variable [Fintype E] [DecidableEq E]

omit [Fintype V] [Finite B] [Fintype E] in
/-- The number of the solutions of the constraints inside and outside, as a product. -/
theorem card_solutions_union {Q : E → AddSubgroup (V → B)} {L : Set V} {A : Finset E}
    (hA : ∀ e ∈ A, ∀ σ σ' : V → B, (∀ v ∈ L, σ v = σ' v) → σ ∈ Q e → σ' ∈ Q e) (O : Finset E) :
    Nat.card (solutions Q (A ∪ O)) =
      Nat.card {σ // σ ∈ solutions Q O ∧ ∀ v ∈ L, σ v = 0} *
        Nat.card ((fun σ : V → B ↦ L.domRestrict σ) '' (solutions Q (A ∪ O) : Set (V → B))) := by
  let r : solutions Q (A ∪ O) →+ (L → B) :=
    { toFun := fun σ ↦ L.domRestrict σ.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup r.ker
  have h2 : Nat.card (solutions Q (A ∪ O) ⧸ r.ker) =
      Nat.card ((fun σ : V → B ↦ L.domRestrict σ) '' (solutions Q (A ∪ O) : Set (V → B))) := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange r).toEquiv]
    refine congrArg (fun s : Set (L → B) ↦ Nat.card s) (Set.ext fun τ ↦ ?_)
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.val, σ.property, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨⟨σ, hσ⟩, rfl⟩
  have h3 : Nat.card r.ker = Nat.card {σ // σ ∈ solutions Q O ∧ ∀ v ∈ L, σ v = 0} := by
    refine Nat.card_congr
      { toFun := fun σ ↦ ⟨σ.val.val, solutions_anti Q subset_union_right σ.val.property,
          fun v hv ↦ congrFun (AddMonoidHom.mem_ker.1 σ.property) ⟨v, hv⟩⟩
        invFun := fun σ ↦ ⟨⟨σ.val, ?_⟩, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · rw [solutions_union]
      exact ⟨mem_solutions.2 fun e he ↦ hA e he 0 _ (fun v hv ↦ (σ.property.2 v hv).symm)
        (zero_mem _), σ.property.1⟩
    · exact AddMonoidHom.mem_ker.2 (funext fun v ↦ σ.property.2 v v.property)
  rw [h1, h2, h3, mul_comm]

/-- **The conditional law.** See the module docstring. -/
theorem mean_congr {Q : E → AddSubgroup (V → B)} {L : Set V} {K : Finset E} {p : E → ℝ}
    (hK : ∀ e ∈ K, ∀ σ σ' : V → B, (∀ v ∈ L, σ v = σ' v) → σ ∈ Q e → σ' ∈ Q e)
    {F : Finset E → ℝ} (hF : ∀ O O', O ∩ K = O' ∩ K → F O = F O') {η η' : Finset E}
    (h : ∀ σ ∈ solutions Q (η \ K), ∃ σ' ∈ solutions Q (η' \ K), ∀ v ∈ L, σ' v = σ v)
    (h' : ∀ σ ∈ solutions Q (η' \ K), ∃ σ' ∈ solutions Q (η \ K), ∀ v ∈ L, σ' v = σ v) :
    FactorClusters.mean (countFactor Q) (outerValues K p η) F =
      FactorClusters.mean (countFactor Q) (outerValues K p η') F := by
  let k : Finset E → ℕ := fun O ↦ Nat.card {σ // σ ∈ solutions Q O ∧ ∀ v ∈ L, σ v = 0}
  have hk : ∀ O, (k O : ℝ) ≠ 0 := fun O ↦ by
    have : Nonempty {σ // σ ∈ solutions Q O ∧ ∀ v ∈ L, σ v = 0} := ⟨0, zero_mem _, fun _ _ ↦ rfl⟩
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine FactorClusters.mean_outerValues_congr K hF (c := k (η \ K) / k (η' \ K))
    (div_ne_zero (hk _) (hk _)) fun A hA ↦ ?_
  have hA' := fun e he ↦ hK e (hA he)
  -- the solutions have the same restrictions
  have key : ∀ {ζ ζ' : Finset E},
      (∀ σ ∈ solutions Q (ζ \ K), ∃ σ' ∈ solutions Q (ζ' \ K), ∀ v ∈ L, σ' v = σ v) →
      (fun σ : V → B ↦ L.domRestrict σ) '' (solutions Q (A ∪ ζ \ K) : Set (V → B)) ⊆
        (fun σ : V → B ↦ L.domRestrict σ) '' (solutions Q (A ∪ ζ' \ K) : Set (V → B)) := by
    rintro ζ ζ' h _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, solutions_union] at hσ
    obtain ⟨σ', h1, h2⟩ := h σ hσ.2
    refine ⟨σ', ?_, funext fun v ↦ h2 v v.property⟩
    rw [SetLike.mem_coe, solutions_union]
    exact ⟨mem_solutions.2 fun e he ↦ hA' e he σ σ' (fun v hv ↦ (h2 v hv).symm)
      (mem_solutions.1 hσ.1 e he), h1⟩
  change ((Nat.card (solutions Q (A ∪ η \ K)) : ℕ) : ℝ) =
    k (η \ K) / k (η' \ K) * (Nat.card (solutions Q (A ∪ η' \ K)) : ℕ)
  rw [card_solutions_union hA', card_solutions_union hA',
    (key h).antisymm (key h')]
  push_cast
  rw [← mul_assoc, div_mul_cancel₀ _ (hk _)]

end GroupClusters

end LGT
