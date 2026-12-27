/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroupShell
import LGTLean.Net.HomogeneousClusters
import LGTLean.Net.ShellBlocks

/-!
# Duality of the random clusters of a finite abelian group in a box

Let `B` be a finite abelian group with `q` elements, `P` a set of open plaquettes and `E` a set
of open links of a box in three dimensions.

* `LGT.GroupClusters.card_annihilator_mul`: the numbers of the elements of a group of functions on
  `V` with values in the characters of `B` and of its annihilator have the product `q ^ |V|`.
* `LGT.CubicCells.card_solutions_mul`:
  **`N(P, E) · q ^ (|P| + |E|) = q ^ |links| · Z(P, E)`**, where `N(P, E)` is the
  number of the configurations of the links with the flux zero at `P` and the value zero at `E`, and
  `Z(P, E)` the number of the chains of plaquettes in `P`, with values in the characters, whose
  boundary is in `E`.
* `LGT.CubicCells.card_solutions_plaqs_mul`: **without open links,
  `N(P, ∅) · q ^ |P| · c₀ = q ^ |links| · c(P)`**, where `c(P)` is the number of the functions on
  the cubes and the exterior, with values in the characters, that are equal at the two sides of
  every closed plaquette, and `c₀` does not depend on `P`.
* `LGT.CubicCells.group_mean_plaqs_eq`, `LGT.CubicCells.group_mean_plaqs_eq_clusterWeight`:
  **so the closed plaquettes have the law of the open bonds of the Potts model with `q` colours on
  the graph of the cubes and the exterior**, with the odds `q (1 - p) / p`. In the first form some
  plaquettes may be closed with certainty, for example all plaquettes outside of a sub-box.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT

namespace GroupClusters

variable {V B : Type*} [AddCommGroup B] [Finite B] [Fintype V]

/-- **A group and its annihilator.** -/
theorem card_annihilator_mul (W : AddSubgroup (V → AddChar B ℂ)) :
    Nat.card (annihilator W) * Nat.card W = Nat.card (V → AddChar B ℂ) := by
  classical
  have h1 : Nat.card (annihilator W) = Nat.card (AddChar ((V → AddChar B ℂ) ⧸ W) ℂ) := by
    symm
    -- a character of the quotient is the pairing with a configuration
    let χ : AddChar ((V → AddChar B ℂ) ⧸ W) ℂ → AddChar (V → AddChar B ℂ) ℂ := fun ψ ↦
      ψ.compAddMonoidHom (QuotientAddGroup.mk' W)
    let φ : AddChar ((V → AddChar B ℂ) ⧸ W) ℂ → V → B := fun ψ v ↦ AddChar.doubleDualEquiv.symm
      ((χ ψ).compAddMonoidHom (AddMonoidHom.single (fun _ ↦ AddChar B ℂ) v))
    have h2 : ∀ ψ w, eval w (φ ψ) = ψ (QuotientAddGroup.mk w) := fun ψ w ↦ by
      change _ = χ ψ w
      rw [char_eq_prod (χ ψ) w]
      refine prod_congr rfl fun v _ ↦ ?_
      exact DFunLike.congr_fun (AddChar.doubleDualEmb_doubleDualEquiv_symm_apply
        ((χ ψ).compAddMonoidHom (AddMonoidHom.single (fun _ ↦ AddChar B ℂ) v))) (w v)
    refine Nat.card_congr (Equiv.ofBijective (fun ψ ↦ (⟨φ ψ, fun w hw ↦ by
      rw [h2, (QuotientAddGroup.eq_zero_iff w).2 hw, AddChar.map_zero_eq_one]⟩ :
        annihilator W)) ⟨fun ψ ψ' h ↦ ?_, fun σ ↦ ?_⟩)
    · refine DFunLike.ext _ _ fun x ↦ ?_
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [← h2, ← h2, show φ ψ = φ ψ' from congrArg Subtype.val h]
    · -- the pairing with a configuration in the annihilator
      let e : (V → AddChar B ℂ) →+ Additive ℂˣ :=
        { toFun := fun w ↦ Additive.ofMul (∏ v, (AddChar.toMonoidHom (w v)).toHomUnits
            (Multiplicative.ofAdd (σ.val v)))
          map_zero' := by
            refine congrArg Additive.ofMul (Units.ext ?_)
            simp
          map_add' := fun w w' ↦ by
            refine congrArg Additive.ofMul (Units.ext ?_)
            simp [prod_mul_distrib, AddChar.add_apply] }
      have he : ∀ w, ((Additive.toMul (e w) : ℂˣ) : ℂ) = eval w σ.val := fun w ↦ by
        simp [e, eval]
      have hW : W ≤ e.ker := fun w hw ↦ AddMonoidHom.mem_ker.2 (by
        refine congrArg Additive.ofMul (Units.ext ?_)
        exact (he w).trans (σ.property w hw))
      let ψ : AddChar ((V → AddChar B ℂ) ⧸ W) ℂ :=
        { toFun := fun x ↦ ((Additive.toMul (QuotientAddGroup.lift W e hW x) : ℂˣ) : ℂ)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun x y ↦ by simp }
      refine ⟨ψ, Subtype.ext (funext fun v ↦ ?_)⟩
      refine AddChar.doubleDualEmb_injective (DFunLike.ext _ _ fun a ↦ ?_)
      have h3 : ∀ τ : V → B, eval (Pi.single v a) τ = a (τ v) := fun τ ↦ by
        rw [eval, prod_eq_single v (fun u _ hu ↦ by rw [Pi.single_eq_of_ne hu]; rfl)
          fun h ↦ (h (mem_univ _)).elim, Pi.single_eq_same]
      change a (φ ψ v) = a (σ.val v)
      rw [← h3, ← h3, h2]
      exact he _
  have h2 : Nat.card (AddChar ((V → AddChar B ℂ) ⧸ W) ℂ) = Nat.card ((V → AddChar B ℂ) ⧸ W) := by
    have := Fintype.ofFinite ((V → AddChar B ℂ) ⧸ W)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  rw [h1, h2]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W).symm

end GroupClusters

namespace GroupChains

variable {A : Type*} [AddCommGroup A] {ι Q : Type*}

theorem card_supportedOn (P : Finset ι) :
    Nat.card (supportedOn A (P : Set ι)) = Nat.card A ^ #P := by
  classical
  let e : supportedOn A (P : Set ι) ≃ (P → A) :=
    { toFun := fun f i ↦ f.val i
      invFun := fun g ↦ ⟨fun i ↦ if h : i ∈ P then g ⟨i, h⟩ else 0, fun i hi ↦
        dite_eq_right fun g ↦ hi (mem_coe.2 g)⟩
      left_inv := fun f ↦ Subtype.ext (funext fun i ↦ by
        by_cases h : i ∈ P
        · simp [h]
        · simp [h, f.property i fun g ↦ h (mem_coe.1 g)])
      right_inv := fun g ↦ funext fun i ↦ by simp }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := P), Fintype.card_coe]

/-- The chains on `P` with their boundary on `E`. -/
def relativeCycles (d : (Q → A) →+ (ι → A)) (P : Set Q) (E : Set ι) : AddSubgroup (Q → A) :=
  supportedOn A P ⊓ (supportedOn A E).comap d

/-- **The number of the chains that the open elements span.** -/
theorem card_openSpan_mul (d : (Q → A) →+ (ι → A)) (P : Finset Q) (E : Finset ι) :
    Nat.card (openSpan d (P : Set Q) (E : Set ι)) *
      Nat.card (relativeCycles d (P : Set Q) (E : Set ι)) = Nat.card A ^ (#P + #E) := by
  let Φ : supportedOn A (P : Set Q) × supportedOn A (E : Set ι) →+ (ι → A) :=
    { toFun := fun x ↦ d x.1.val + x.2.val
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, map_add]
        abel }
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Φ.ker
  have h2 : Φ.range = openSpan d (P : Set Q) (E : Set ι) := by
    ext c
    constructor
    · rintro ⟨x, rfl⟩
      exact AddSubgroup.mem_sup.2 ⟨_, ⟨x.1.val, x.1.property, rfl⟩, _, x.2.property, rfl⟩
    · intro h
      obtain ⟨_, ⟨S, hS, rfl⟩, e, he, rfl⟩ := AddSubgroup.mem_sup.1 h
      exact ⟨(⟨S, hS⟩, ⟨e, he⟩), rfl⟩
  have h3 : Nat.card Φ.ker = Nat.card (relativeCycles d (P : Set Q) (E : Set ι)) := by
    have hker : ∀ x : Φ.ker, x.val.2.val = -d x.val.1.val := fun x ↦
      eq_neg_of_add_eq_zero_right (AddMonoidHom.mem_ker.1 x.property)
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.1.val, x.val.1.property, ?_⟩
        invFun := fun S ↦ ⟨(⟨S.val, S.property.1⟩, ⟨-d S.val, neg_mem S.property.2⟩), ?_⟩
        left_inv := fun x ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (hker x).symm))
        right_inv := fun _ ↦ rfl }
    · have h4 := neg_mem x.val.2.property
      rw [hker x, neg_neg] at h4
      exact h4
    · exact AddMonoidHom.mem_ker.2 (add_neg_cancel _)
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Φ).toEquiv, h2, h3, Nat.card_prod,
    card_supportedOn, card_supportedOn, ← pow_add] at h1
  exact h1.symm

end GroupChains

namespace CubicCells

open GroupClusters GroupChains

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B] [Finite B]

theorem card_char : Nat.card (AddChar B ℂ) = Nat.card B := by
  have := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

/-- The open plaquettes `P` and the open links `E`. -/
def cells (P : Finset (BoxPlaq n)) (E : Finset (BoxLink n)) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  P.map .inl ∪ E.map .inr

theorem coe_solutions_cells (P : Finset (BoxPlaq n)) (E : Finset (BoxLink n)) :
    (solutions (constraint B) (cells P E) : Set (BoxLink n → B)) =
      annihilator (openSpan (OrientedCells.boundary n (AddChar B ℂ)) (P : Set (BoxPlaq n))
        (E : Set (BoxLink n))) := by
  ext σ
  rw [SetLike.mem_coe, mem_annihilator_openSpan, mem_solutions]
  constructor
  · exact fun h ↦ ⟨fun p hp ↦ h (.inl p) (mem_union_left _ (mem_map_of_mem _ hp)),
      fun l hl ↦ h (.inr l) (mem_union_right _ (mem_map_of_mem _ hl))⟩
  · rintro ⟨h1, h2⟩ e he
    rcases mem_union.1 he with he | he <;> obtain ⟨x, hx, rfl⟩ := mem_map.1 he
    exacts [h1 x hx, h2 x hx]

/-- **The number of configurations and the number of chains.** -/
theorem card_solutions_mul (P : Finset (BoxPlaq n)) (E : Finset (BoxLink n)) :
    Nat.card (solutions (constraint B) (cells P E)) * Nat.card B ^ (#P + #E) =
      Nat.card B ^ Fintype.card (BoxLink n) *
        Nat.card (relativeCycles (OrientedCells.boundary n (AddChar B ℂ)) (P : Set (BoxPlaq n))
          (E : Set (BoxLink n))) := by
  have h1 := card_annihilator_mul (openSpan (OrientedCells.boundary n (AddChar B ℂ))
    (P : Set (BoxPlaq n)) (E : Set (BoxLink n)))
  have h2 := card_openSpan_mul (OrientedCells.boundary n (AddChar B ℂ)) P E
  rw [← coe_solutions_cells, Nat.card_fun, Nat.card_eq_fintype_card (α := BoxLink n),
    card_char] at h1
  rw [card_char] at h2
  rw [← h2, ← mul_assoc, ← h1]
  rfl

/-- The functions on the cubes and the exterior that are equal at the two sides of every plaquette
in `ω`. -/
def cubeFunctions (n : Fin 3 → ℕ) (A : Type*) [AddCommGroup A] (ω : Set (BoxPlaq n)) :
    AddSubgroup (Option (BoxCube n) → A) where
  carrier := {g | ∀ p ∈ ω, g (plaqSrc p) = g (plaqDst p)}
  zero_mem' _ _ := rfl
  add_mem' h h' p hp := by rw [Pi.add_apply, Pi.add_apply, h p hp, h' p hp]
  neg_mem' h p hp := by rw [Pi.neg_apply, Pi.neg_apply, h p hp]

/-- **Closed surfaces and functions on the cubes.** -/
theorem card_cubeFunctions {A : Type*} [AddCommGroup A] (P : Set (BoxPlaq n)) :
    Nat.card (cubeFunctions n A Pᶜ) = Nat.card (relativeCycles (OrientedCells.boundary n A) P ∅) *
      Nat.card (cubeFunctions n A Set.univ) := by
  let Φ : cubeFunctions n A Pᶜ →+ (BoxPlaq n → A) :=
    { toFun := fun g ↦ OrientedCells.cubeSurface g.val
      map_zero' := funext fun p ↦ sub_self _
      map_add' := fun g g' ↦ funext fun p ↦ add_sub_add_comm _ _ _ _ }
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Φ.ker
  have h2 : Φ.range = relativeCycles (OrientedCells.boundary n A) P ∅ := by
    ext S
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨fun p hp ↦ sub_eq_zero.2 (g.property p hp).symm, fun l _ ↦ ?_⟩
      exact congrFun ((OrientedCells.boundary_eq_zero_iff _).2 ⟨g.val, fun _ ↦ rfl⟩) l
    · rintro ⟨h3, h4⟩
      obtain ⟨g, hg⟩ := (OrientedCells.boundary_eq_zero_iff S).1
        (funext fun l ↦ h4 l (Set.notMem_empty l))
      exact ⟨⟨g, fun p hp ↦ (sub_eq_zero.1 ((hg p).symm.trans (h3 p hp))).symm⟩, (funext hg).symm⟩
  have h3 : Nat.card Φ.ker = Nat.card (cubeFunctions n A Set.univ) := by
    refine Nat.card_congr
      { toFun := fun g ↦ ⟨g.val.val, fun p _ ↦ ?_⟩
        invFun := fun g ↦ ⟨⟨g.val, fun p _ ↦ g.property p (Set.mem_univ p)⟩, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · exact (sub_eq_zero.1 (congrFun (AddMonoidHom.mem_ker.1 g.property) p)).symm
    · exact AddMonoidHom.mem_ker.2 (funext fun p ↦ sub_eq_zero.2 (g.property p trivial).symm)
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Φ).toEquiv, h2, h3] at h1
  exact h1

/-- **Duality without open links.** See the module docstring. -/
theorem card_solutions_plaqs_mul (P : Finset (BoxPlaq n)) :
    Nat.card (solutions (constraint B) (cells P ∅)) * Nat.card B ^ #P *
        Nat.card (cubeFunctions n (AddChar B ℂ) Set.univ) =
      Nat.card B ^ Fintype.card (BoxLink n) *
        Nat.card (cubeFunctions n (AddChar B ℂ) (P : Set (BoxPlaq n))ᶜ) := by
  have h1 := card_solutions_mul (B := B) P ∅
  rw [card_empty, add_zero, coe_empty] at h1
  rw [h1, card_cubeFunctions, mul_assoc]

/-! ### The law of the closed plaquettes -/

open scoped Classical in
/-- The plaquettes that are closed. -/
def closedPart (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Finset (BoxPlaq n) :=
  univ.filter fun p ↦ .inl p ∉ O

variable (B) in
/-- The weight of a set of closed plaquettes, if all links are closed. -/
def closedWeight (p : BoxPlaq n → ℝ) (ω : Finset (BoxPlaq n)) : ℝ :=
  (∏ e, if e ∈ ω then Nat.card B * (1 - p e) else p e) *
    Nat.card (cubeFunctions n (AddChar B ℂ) (ω : Set (BoxPlaq n)))

/-- **The law of the closed plaquettes without open links.** -/
theorem group_mean_plaqs_eq (p : BoxPlaq n → ℝ) (H : Finset (BoxPlaq n) → ℝ) :
    FactorClusters.mean (groupFactor n B) (Sum.elim p fun _ ↦ 0) (fun O ↦ H (closedPart O)) =
      (∑ ω, H ω * closedWeight B p ω) / ∑ ω, closedWeight B p ω := by
  classical
  set q : ℝ := (Nat.card B : ℝ) with hq
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  set c₀ : ℝ := (Nat.card (cubeFunctions n (AddChar B ℂ) Set.univ) : ℝ) with hc₀
  have hc0 : c₀ ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  set c : ℝ := q ^ Fintype.card (BoxLink n) / (c₀ * q ^ Fintype.card (BoxPlaq n)) with hc
  have hc' : c ≠ 0 := div_ne_zero (pow_ne_zero _ hq0) (mul_ne_zero hc0 (pow_ne_zero _ hq0))
  -- one set of closed plaquettes
  have h1 : ∀ ω : Finset (BoxPlaq n), FactorClusters.weight (groupFactor n B)
      (Sum.elim p fun _ ↦ 0) (cells ωᶜ ∅) = c * closedWeight B p ω := fun ω ↦ by
    have h2 := congrArg (Nat.cast : ℕ → ℝ) (card_solutions_plaqs_mul (B := B) ωᶜ)
    push_cast at h2
    rw [compl_compl, ← hq, ← hc₀] at h2
    have h3 : groupFactor n B (cells ωᶜ ∅) =
        (Nat.card (solutions (constraint B) (cells ωᶜ ∅)) : ℝ) := rfl
    have h4 : SpinClusters.bernoulli (Sum.elim p fun _ ↦ 0) (cells ωᶜ ∅) =
        ∏ e, if e ∈ ω then 1 - p e else p e := by
      rw [SpinClusters.bernoulli, Fintype.prod_sum_type]
      have h5 : ∀ l : BoxLink n, (Sum.inr l : BoxPlaq n ⊕ BoxLink n) ∉ cells ωᶜ ∅ := fun l h ↦ by
        simp [cells] at h
      have h6 : ∀ e : BoxPlaq n, (Sum.inl e : BoxPlaq n ⊕ BoxLink n) ∈ cells ωᶜ ∅ ↔ e ∉ ω :=
        fun e ↦ by simp [cells]
      rw [prod_eq_one (s := (univ : Finset (BoxLink n))) fun l _ ↦ by
        rw [ite_eq_right (h5 l), Sum.elim_inr, sub_zero], mul_one]
      refine prod_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ ω
      · rw [ite_eq_right fun h ↦ (h6 e).1 h he, ite_eq_left he, Sum.elim_inl]
      · rw [ite_eq_left ((h6 e).2 he), ite_eq_right he, Sum.elim_inl]
    have h7 : (∏ e, if e ∈ ω then q * (1 - p e) else p e) =
        q ^ #ω * ∏ e, if e ∈ ω then 1 - p e else p e := by
      rw [← prod_const, ← prod_filter_mul_prod_filter_not univ (· ∈ ω),
        ← prod_filter_mul_prod_filter_not univ (· ∈ ω), filter_mem_eq_inter, univ_inter,
        ← mul_assoc, ← prod_mul_distrib]
      congr 1
      · exact prod_congr rfl fun e he ↦ by rw [ite_eq_left he, ite_eq_left he]
      · exact prod_congr rfl fun e he ↦ by
          rw [ite_eq_right (mem_filter.1 he).2, ite_eq_right (mem_filter.1 he).2]
    have h8 : q ^ Fintype.card (BoxPlaq n) = q ^ #ω * q ^ #ωᶜ := by
      rw [← pow_add, card_add_card_compl]
    have h9 := pow_ne_zero #ω hq0
    have h10 := pow_ne_zero #ωᶜ hq0
    rw [FactorClusters.weight, h3, h4, closedWeight, ← hq, h7, hc, h8, div_mul_eq_mul_div,
      eq_div_iff (mul_ne_zero hc0 (mul_ne_zero h9 h10))]
    linear_combination (∏ e, if e ∈ ω then 1 - p e else p e) * q ^ #ω * h2
  -- the other sets have the weight zero
  have h2 : ∀ G : Finset (BoxPlaq n ⊕ BoxLink n) → ℝ, ∑ O, G O *
      FactorClusters.weight (groupFactor n B) (Sum.elim p fun _ ↦ 0) O =
        ∑ ω : Finset (BoxPlaq n), G (cells ωᶜ ∅) * (c * closedWeight B p ω) := fun G ↦ by
    have hinj : Function.Injective fun ω : Finset (BoxPlaq n) ↦ cells ωᶜ (∅ : Finset (BoxLink n)) :=
      fun ω ω' h ↦ by
        have h3 : ωᶜ = ω'ᶜ := by
          have h4 : ωᶜ.map .inl ∪ (∅ : Finset (BoxLink n)).map .inr =
            ω'ᶜ.map .inl ∪ (∅ : Finset (BoxLink n)).map .inr := h
          rw [map_empty, union_empty, union_empty] at h4
          exact map_injective _ h4
        exact compl_injective h3
    simp only [← h1]
    rw [← sum_image (f := fun O ↦ G O *
      FactorClusters.weight (groupFactor n B) (Sum.elim p fun _ ↦ 0) O) hinj.injOn]
    symm
    refine sum_subset (subset_univ _) fun O _ hO ↦ ?_
    obtain ⟨l, hl⟩ : ∃ l : BoxLink n, .inr l ∈ O := by
      by_contra h
      push Not at h
      refine hO (mem_image.2 ⟨closedPart O, mem_univ _, ?_⟩)
      ext (e | l)
      · simp [cells, closedPart]
      · simp [cells, h l]
    rw [FactorClusters.weight, SpinClusters.bernoulli, prod_eq_zero (mem_univ (Sum.inr l)),
      zero_mul, mul_zero]
    rw [ite_eq_left hl, Sum.elim_inr]
  have h3 : ∀ ω : Finset (BoxPlaq n), closedPart (cells ωᶜ (∅ : Finset (BoxLink n))) = ω :=
    fun ω ↦ by
      ext e
      simp [closedPart, cells]
  have h4 := h2 fun _ ↦ 1
  simp only [one_mul, ← mul_sum] at h4
  rw [FactorClusters.mean, h2, h4]
  simp only [h3]
  rw [sum_congr rfl fun ω _ ↦ mul_left_comm (H ω) c _, ← mul_sum, mul_div_mul_left _ _ hc']

/-- **The same with the random clusters of the Potts model.** -/
theorem group_mean_plaqs_eq_clusterWeight {p : BoxPlaq n → ℝ} (hp : ∀ e, 0 < p e)
    (H : Finset (BoxPlaq n) → ℝ) :
    FactorClusters.mean (groupFactor n B) (Sum.elim p fun _ ↦ 0) (fun O ↦ H (closedPart O)) =
      DecisionTree.mean (HomogeneousClusters.clusterWeight (AddChar B ℂ) plaqEnds
        (fun e ↦ Nat.card B * (1 - p e) / p e) ∅) H := by
  have h0 : (∏ e, p e) ≠ 0 := prod_ne_zero_iff.2 fun e _ ↦ (hp e).ne'
  have h1 : ∀ ω, closedWeight B p ω = (∏ e, p e) * HomogeneousClusters.clusterWeight
      (AddChar B ℂ) plaqEnds (fun e ↦ Nat.card B * (1 - p e) / p e) ∅ ω := fun ω ↦ by
    have h2 : Nat.card (cubeFunctions n (AddChar B ℂ) (ω : Set (BoxPlaq n))) =
        Nat.card (RandomCluster.comp (fun e : BoxPlaq n ↦ HomogeneousClusters.constOn (AddChar B ℂ)
          (plaqEnds e)) (HomogeneousClusters.constOn (AddChar B ℂ) ∅) ω) := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ ?_)
      rw [RandomCluster.mem_comp]
      constructor
      · refine fun h ↦ ⟨fun u hu ↦ (notMem_empty u hu).elim, fun e he u hu v hv ↦ ?_⟩
        have h3 := h e he
        simp only [plaqEnds, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        exacts [rfl, h3, h3.symm, rfl]
      · exact fun h e he ↦ h.2 e he _ (by simp [plaqEnds]) _ (by simp [plaqEnds])
    rw [closedWeight, HomogeneousClusters.clusterWeight, RandomCluster.weight, h2, ← mul_assoc]
    congr 1
    have h4 : ∏ e ∈ ω, (Nat.card B * (1 - p e) / p e : ℝ) =
        ∏ e, if e ∈ ω then (Nat.card B * (1 - p e) / p e : ℝ) else 1 := by
      rw [prod_ite_mem, univ_inter]
    rw [h4, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    split_ifs
    · rw [mul_div_cancel₀ _ (hp e).ne']
    · rw [mul_one]
  rw [group_mean_plaqs_eq, DecisionTree.mean]
  simp only [h1]
  rw [sum_congr rfl fun ω _ ↦ mul_left_comm (H ω) _ _, ← mul_sum, ← mul_sum,
    mul_div_mul_left _ _ h0]

end CubicCells

end LGT
