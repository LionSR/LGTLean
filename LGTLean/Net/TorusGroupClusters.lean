/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CubicOscillation
import LGTLean.Net.GroupShell

/-!
# Random clusters of a finite abelian group on a torus, and a box in it

The configurations `σ` of the links of a three-dimensional torus with values in a finite abelian
group `B`; an open plaquette asks for the flux zero and an open link for the value zero.

* `LGT.GroupClusters.sum_prod_eq`: the sum over the configurations of a product of weights
  `1 - p_e + p_e 1{σ ∈ Q_e}` is the partition function of the random clusters, and
  `LGT.GroupClusters.mul_sum_prod_eq` the same with one element open.
* `LGT.FactorClusters.mean_map`: means in a part of a system.
* `LGT.CubicCells.torus_openProb_mem_Icc`: **the probability that a link of a box is open in the
  torus lies between the two probabilities in the box, with free links and with fixed links in the
  surface.** The topology of the torus does not enter.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

/-! ### Sums over configurations -/

namespace GroupClusters

open SpinClusters FactorClusters

variable {V E B : Type*} [AddCommGroup B] [Finite B] [Fintype V] [DecidableEq V] [Fintype B]
  [Fintype E] [DecidableEq E] {Q : E → AddSubgroup (V → B)} {p : E → ℝ}

open scoped Classical in
/-- Sums of products over the sets of open elements. -/
theorem sum_mul_countFactor (p' : E → ℝ) :
    ∑ O : Finset E, (∏ e, if e ∈ O then p e else p' e) * countFactor Q O =
      ∑ σ : V → B, ∏ e, ((if σ ∈ Q e then p e else 0) + p' e) := by
  have h1 : ∀ O : Finset E, countFactor Q O =
      ∑ σ : V → B, if σ ∈ solutions Q O then (1 : ℝ) else 0 := fun O ↦ by
    rw [sum_boole]
    change (Nat.card (solutions Q O) : ℝ) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun O _ ↦ ?_
  have h2 : ∏ e, (if e ∈ O then p e else p' e) = (∏ e ∈ O, p e) * ∏ e ∈ univ \ O, p' e := by
    rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]
  rw [h2]
  by_cases h : σ ∈ solutions Q O
  · rw [ite_eq_left h, mul_one]
    congr 1
    exact prod_congr rfl fun e he ↦ (ite_eq_left (mem_solutions.1 h e he)).symm
  · rw [ite_eq_right h, mul_zero]
    have h3 : ∃ e ∈ O, σ ∉ Q e := by
      by_contra! h4
      exact h (mem_solutions.2 h4)
    obtain ⟨e, he, h4⟩ := h3
    rw [prod_eq_zero he (ite_eq_right h4), zero_mul]

open scoped Classical in
/-- **The partition function.** -/
theorem sum_prod_eq : ∑ σ : V → B, ∏ e, ((if σ ∈ Q e then p e else 0) + (1 - p e)) =
    ∑ O, FactorClusters.weight (countFactor Q) p O := (sum_mul_countFactor _).symm

open scoped Classical in
/-- **The sum over the configurations that satisfy one constraint.** -/
theorem mul_sum_prod_eq (ℓ : E) : p ℓ * ∑ σ : V → B, (if σ ∈ Q ℓ then 1 else 0) *
    ∏ e, ((if σ ∈ Q e then p e else 0) + (1 - p e)) =
      ∑ O, (if ℓ ∈ O then 1 else 0) * FactorClusters.weight (countFactor Q) p O := by
  have h1 := sum_mul_countFactor (Q := Q) (p := p) (Function.update (fun e ↦ 1 - p e) ℓ 0)
  have h2 : ∀ O : Finset E, (∏ e, if e ∈ O then p e else
      Function.update (fun e ↦ 1 - p e) ℓ 0 e) * countFactor Q O =
        (if ℓ ∈ O then 1 else 0) * FactorClusters.weight (countFactor Q) p O := fun O ↦ by
    by_cases h : ℓ ∈ O
    · rw [ite_eq_left h, one_mul, FactorClusters.weight, bernoulli]
      congr 1
      refine prod_congr rfl fun e _ ↦ ?_
      by_cases he : e = ℓ
      · subst he; simp only [h, ite_true]
      · rw [Function.update_of_ne he]
    · rw [ite_eq_right h, zero_mul, prod_eq_zero (mem_univ ℓ), zero_mul]
      rw [ite_eq_right h, Function.update_self]
  rw [sum_congr rfl fun O _ ↦ h2 O] at h1
  rw [h1, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← mul_prod_erase univ _ (mem_univ ℓ), ← mul_prod_erase univ (fun e ↦
    (if σ ∈ Q e then p e else 0) + Function.update (fun e ↦ 1 - p e) ℓ 0 e) (mem_univ ℓ),
    Function.update_self]
  have h3 : ∏ e ∈ univ.erase ℓ, ((if σ ∈ Q e then p e else 0) +
      Function.update (fun e ↦ 1 - p e) ℓ 0 e) =
        ∏ e ∈ univ.erase ℓ, ((if σ ∈ Q e then p e else 0) + (1 - p e)) :=
    prod_congr rfl fun e he ↦ by rw [Function.update_of_ne (ne_of_mem_erase he)]
  rw [h3]
  split_ifs <;> ring

end GroupClusters

/-! ### A part of a system -/

namespace FactorClusters

open SpinClusters

variable {E E₀ : Type*} [Fintype E] [DecidableEq E] [Fintype E₀] [DecidableEq E₀]
  {f : ClusterFactor E} {f₀ : ClusterFactor E₀} {p : E → ℝ} {p₀ : E₀ → ℝ}

/-- **Means in a part of a system**, with the values `η` outside. -/
theorem mean_map (ι : E₀ ↪ E) {η : Finset E} (hη : Disjoint η (univ.map ι)) {c : ℝ} (hc : c ≠ 0)
    (hp : ∀ e, p (ι e) = p₀ e)
    (hf : ∀ O, bernoulli p₀ O ≠ 0 → f (O.map ι ∪ η) = c * f₀ O) {F : Finset E → ℝ}
    {F₀ : Finset E₀ → ℝ} (hF : ∀ O, F (O.map ι ∪ η) = F₀ O) :
    mean f (outerValues (univ.map ι) p η) F = mean f₀ p₀ F₀ := by
  have key : ∀ (F : Finset E → ℝ) (F₀ : Finset E₀ → ℝ), (∀ O, F (O.map ι ∪ η) = F₀ O) →
      ∑ O, F O * weight f (outerValues (univ.map ι) p η) O = c * ∑ O, F₀ O * weight f₀ p₀ O :=
    fun F F₀ hF ↦ by
      rw [sum_outerValues, mul_sum]
      symm
      refine sum_bij (fun O _ ↦ O.map ι) (fun O _ ↦ mem_powerset.2 (map_subset_map.2
        (subset_univ O))) (fun O _ O' _ h ↦ map_injective ι h) (fun A hA ↦ ?_) fun O _ ↦ ?_
      · obtain ⟨O, -, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hA)
        exact ⟨O, mem_univ _, rfl⟩
      · have h1 : (∏ e ∈ univ.map ι, if e ∈ O.map ι then p e else 1 - p e) = bernoulli p₀ O := by
          rw [prod_map]
          exact prod_congr rfl fun e _ ↦ by simp only [mem_map', hp e]
        rw [sdiff_eq_self_of_disjoint hη, h1, hF, weight]
        by_cases h2 : bernoulli p₀ O = 0
        · rw [h2]; ring
        · rw [hf O h2]; ring
  have h1 := key F F₀ hF
  have h2 := key (fun _ ↦ 1) (fun _ ↦ 1) fun _ ↦ rfl
  simp only [one_mul] at h2
  rw [mean, mean, h1, h2, mul_div_mul_left _ _ hc]

end FactorClusters

/-! ### The torus -/

namespace CubicCells

open GroupClusters FactorClusters SpinClusters

variable {N n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B]

variable (B) in
/-- The flux through a plaquette of the torus. -/
def torusFlux (p : TorusVertex N × Fin 3) : (TorusLink N → B) →+ B where
  toFun σ := (σ (p.1, p.2 + 1) - σ (torusShift p.1 (p.2 + 2), p.2 + 1)) +
    (σ (torusShift p.1 (p.2 + 1), p.2 + 2) - σ (p.1, p.2 + 2))
  map_zero' := by simp
  map_add' σ τ := by
    simp only [Pi.add_apply]
    abel

variable (B) in
/-- The constraints of the open plaquettes and links of the torus. -/
def torusConstraint : (TorusVertex N × Fin 3) ⊕ TorusLink N → AddSubgroup (TorusLink N → B)
  | .inl p => (torusFlux B p).ker
  | .inr l => (Pi.evalAddMonoidHom (fun _ : TorusLink N ↦ B) l).ker

theorem mem_torusConstraint_place (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    (e : BoxPlaq n ⊕ BoxLink n) (σ : TorusLink N → B) :
    σ ∈ torusConstraint B (cellPlace hn o e) ↔ σ ∘ linkPlace hn o ∈ constraint B e := by
  rcases e with p | l
  · have hB : linkPlace hn o (plaqLinkB p) =
        (torusShift (place o p.val.1) (p.val.2 + 1), p.val.2 + 2) :=
      Prod.ext (place_boxShift o _ _ p.property.1) rfl
    have hC : linkPlace hn o (plaqLinkC p) =
        (torusShift (place o p.val.1) (p.val.2 + 2), p.val.2 + 1) :=
      Prod.ext (place_boxShift o _ _ p.property.2) rfl
    rw [mem_constraint_inl]
    change torusFlux B (place o p.val.1, p.val.2) σ = 0 ↔ (σ (linkPlace hn o (plaqLinkA p)) -
      σ (linkPlace hn o (plaqLinkC p))) + (σ (linkPlace hn o (plaqLinkB p)) -
        σ (linkPlace hn o (plaqLinkD p))) = 0
    rw [hB, hC]
    rfl
  · exact Iff.rfl

variable [∀ j, NeZero (N j)] [Finite B]

variable (N B) in
/-- **The factor of the random clusters on the torus.** -/
def torusFactor : ClusterFactor ((TorusVertex N × Fin 3) ⊕ TorusLink N) :=
  countFactor (torusConstraint B)

/-- The configurations that vanish outside of the box and on its surface. -/
theorem card_solutions_fixed (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    {O : Finset (BoxPlaq n ⊕ BoxLink n)} (hbd : ∀ e, IsBoundaryCell e → e ∈ O) :
    Nat.card (solutions (torusConstraint B)
      (O.map (cellPlace hn o) ∪ (univ.map (cellPlace hn o))ᶜ)) =
        Nat.card (solutions (constraint B) O) := by
  classical
  set ι := cellPlace hn o with hι
  set j := linkPlace hn o with hj
  set K : Finset ((TorusVertex N × Fin 3) ⊕ TorusLink N) := univ.map ι with hK
  have hKι : ∀ e, ι e ∈ K := fun e ↦ mem_map_of_mem ι (mem_univ e)
  have hsol : ∀ (O : Finset (BoxPlaq n ⊕ BoxLink n)) (σ : TorusLink N → B),
      σ ∈ solutions (torusConstraint B) (O.map ι) ↔ σ ∘ j ∈ solutions (constraint B) O :=
    fun O σ ↦ by
      rw [mem_solutions, mem_solutions, forall_mem_map]
      exact forall₂_congr fun e _ ↦ mem_torusConstraint_place hn o e σ
  let z : TorusLink N → B := 0
  have hψ : ∀ (s : BoxLink n → B) u, Function.extend j s z (j u) = s u :=
    fun s u ↦ j.injective.extend_apply s z u
  have hψ0 : ∀ (s : BoxLink n → B) v, v ∉ Set.range j → Function.extend j s z v = 0 :=
    fun s v h ↦ Function.extend_apply' s z v h
  have hout : ∀ l : TorusLink N, l ∉ Set.range j → .inr l ∈ Kᶜ := fun l hl ↦ by
    rw [mem_compl, hK, mem_map]
    rintro ⟨e, -, he⟩
    rcases e with q | l'
    · cases he
    · exact hl ⟨l', Sum.inr_injective he⟩
  have hinv : ∀ s ∈ solutions (constraint B) O,
      Function.extend j s z ∈ solutions (torusConstraint B) (O.map ι ∪ Kᶜ) := fun s hs ↦ by
    rw [solutions_union]
    refine ⟨(hsol O _).2 ?_, mem_solutions.2 fun e he ↦ ?_⟩
    · rw [show Function.extend j s z ∘ j = s from funext fun u ↦ hψ s u]
      exact hs
    have he' : ∀ e', ι e' ≠ e := fun e' h ↦ mem_compl.1 he (h ▸ hKι e')
    rcases e with q | l
    · -- the links of a plaquette outside are zero
      have h0 : ∀ l ∈ torusSet N (.inl q), Function.extend j s z l = 0 := fun l hl ↦ by
        by_cases h : l ∈ Set.range j
        · obtain ⟨u, rfl⟩ := h
          rw [hψ]
          have h1 := isBoundary_of_mem hn o q he' u hl
          exact mem_solutions.1 hs (.inr u) (hbd (.inr u) h1)
        · exact hψ0 _ _ h
      have h1 := h0 (q.1, q.2 + 1) (mem_insert_self _ _)
      have h2 := h0 (torusShift q.1 (q.2 + 1), q.2 + 2)
        (mem_insert_of_mem (mem_insert_self _ _))
      have h3 := h0 (torusShift q.1 (q.2 + 2), q.2 + 1)
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      have h4 := h0 (q.1, q.2 + 2)
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
      refine AddMonoidHom.mem_ker.2 ?_
      change (Function.extend j s z _ - Function.extend j s z _) +
        (Function.extend j s z _ - Function.extend j s z _) = (0 : B)
      rw [h1, h2, h3, h4, sub_zero, add_zero]
    · refine AddMonoidHom.mem_ker.2 (hψ0 _ _ ?_)
      rintro ⟨u, rfl⟩
      exact he' (.inr u) rfl
  have hleft : ∀ σ ∈ solutions (torusConstraint B) (O.map ι ∪ Kᶜ),
      Function.extend j (σ ∘ j) z = σ := fun σ hσ ↦ by
    funext v
    by_cases h : v ∈ Set.range j
    · obtain ⟨u, rfl⟩ := h
      exact hψ (σ ∘ j) u
    · have h1 : σ ∈ torusConstraint B (.inr v) :=
        mem_solutions.1 hσ (.inr v) (mem_union_right _ (hout v h))
      have h2 : σ v = 0 := AddMonoidHom.mem_ker.1 h1
      rw [hψ0 _ v h, h2]
  exact Nat.card_congr
    { toFun := fun σ ↦ ⟨σ.val ∘ j, (hsol O σ.val).1
        (solutions_anti _ subset_union_left σ.property)⟩
      invFun := fun s ↦ ⟨Function.extend j s.val z, hinv s.val s.property⟩
      left_inv := fun σ ↦ Subtype.ext (hleft σ.val σ.property)
      right_inv := fun s ↦ Subtype.ext (funext fun u ↦ hψ s.val u) }

/-- **Free links**: with all elements outside of the box closed, the factor is that of the box, up to
a constant. -/
theorem card_solutions_free (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Nat.card (solutions (torusConstraint B)
      (O.map (cellPlace hn o))) = Nat.card ({v // v ∉ Set.range (linkPlace hn o)} → B) *
        Nat.card (solutions (constraint B) O) := by
  classical
  set ι := cellPlace hn o with hι
  set j := linkPlace hn o with hj
  have hsol : ∀ (O : Finset (BoxPlaq n ⊕ BoxLink n)) (σ : TorusLink N → B),
      σ ∈ solutions (torusConstraint B) (O.map ι) ↔ σ ∘ j ∈ solutions (constraint B) O :=
    fun O σ ↦ by
      rw [mem_solutions, mem_solutions, forall_mem_map]
      exact forall₂_congr fun e _ ↦ mem_torusConstraint_place hn o e σ
  let ψ : (BoxLink n → B) → ({v // v ∉ Set.range j} → B) → TorusLink N → B := fun s t v ↦
    if h : v ∈ Set.range j then s h.choose else t ⟨v, h⟩
  have hψ : ∀ s t u, ψ s t (j u) = s u := fun s t u ↦ by
    have h : j u ∈ Set.range j := ⟨u, rfl⟩
    simp only [ψ, dite_eq_left h]
    rw [j.injective h.choose_spec]
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun σ ↦ (fun v ↦ σ.val v, ⟨σ.val ∘ j, (hsol O σ.val).1 σ.property⟩)
      invFun := fun x ↦ ⟨ψ x.2.val x.1, (hsol O _).2 ?_⟩
      left_inv := fun σ ↦ Subtype.ext (funext fun v ↦ ?_)
      right_inv := fun x ↦ Prod.ext (funext fun v ↦ dite_eq_right v.property)
        (Subtype.ext (funext fun u ↦ hψ _ _ u)) }
  · rw [show ψ x.2.val x.1 ∘ j = x.2.val from funext fun u ↦ hψ _ _ u]
    exact x.2.property
  · by_cases h : v ∈ Set.range j
    · obtain ⟨u, rfl⟩ := h
      exact hψ _ _ u
    · exact dite_eq_right h

/-- **The means with all elements outside of the box closed** are those in the box. -/
theorem torus_mean_free (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    {p : (TorusVertex N × Fin 3) ⊕ TorusLink N → ℝ} {p₀ : BoxPlaq n ⊕ BoxLink n → ℝ}
    (hp₀ : ∀ e, p (cellPlace hn o e) = p₀ e)
    {F : Finset ((TorusVertex N × Fin 3) ⊕ TorusLink N) → ℝ}
    {F₀ : Finset (BoxPlaq n ⊕ BoxLink n) → ℝ} (hF : ∀ O, F (O.map (cellPlace hn o)) = F₀ O) :
    FactorClusters.mean (torusFactor N B) (outerValues (univ.map (cellPlace hn o)) p ∅) F =
      FactorClusters.mean (groupFactor n B) p₀ F₀ :=
  mean_map (f := torusFactor N B) (f₀ := groupFactor n B) (cellPlace hn o)
    (η := ∅) (disjoint_empty_left _)
    (c := Nat.card ({v // v ∉ Set.range (linkPlace hn o)} → B))
    (Nat.cast_ne_zero.2 Nat.card_pos.ne') hp₀ (fun O _ ↦ by
      rw [union_empty]
      have h1 := congrArg (Nat.cast : ℕ → ℝ) (card_solutions_free (B := B) hn o O)
      push_cast at h1
      exact h1) fun O ↦ by rw [union_empty, hF]

open scoped Classical in
/-- **The box between free links and fixed links.** -/
theorem torus_openProb_mem_Icc (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    {p : (TorusVertex N × Fin 3) ⊕ TorusLink N → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    {p₀ : BoxPlaq n ⊕ BoxLink n → ℝ} (hp₀ : ∀ e, p (cellPlace hn o e) = p₀ e)
    (e₀ : BoxPlaq n ⊕ BoxLink n) :
    FactorClusters.openProb (torusFactor N B) p (cellPlace hn o e₀) ∈ Set.Icc
      (FactorClusters.openProb (groupFactor n B) p₀ e₀)
      (FactorClusters.openProb (groupFactor n B)
        (fun e ↦ if IsBoundaryCell e then 1 else p₀ e) e₀) := by
  set ι := cellPlace hn o with hι
  set j := linkPlace hn o with hj
  set K : Finset ((TorusVertex N × Fin 3) ⊕ TorusLink N) := univ.map ι with hK
  have hKι : ∀ e, ι e ∈ K := fun e ↦ mem_map_of_mem ι (mem_univ e)
  have hsol : ∀ (O : Finset (BoxPlaq n ⊕ BoxLink n)) (σ : TorusLink N → B),
      σ ∈ solutions (torusConstraint B) (O.map ι) ↔ σ ∘ j ∈ solutions (constraint B) O :=
    fun O σ ↦ by
      rw [mem_solutions, mem_solutions, forall_mem_map]
      exact forall₂_congr fun e _ ↦ mem_torusConstraint_place hn o e σ
  constructor
  · -- free links
    have h1 := torus_mean_free (B := B) hn o hp₀ (F := fun O ↦ if ι e₀ ∈ O then 1 else 0)
      (F₀ := fun O ↦ if e₀ ∈ O then 1 else 0) fun O ↦ if_congr (mem_map' ι) rfl rfl
    refine h1.symm.le.trans (FactorClusters.mean_le_mean (outerValues_nonneg K hp _) hp1
      (fun e ↦ ?_) fun O O' hO ↦ ?_)
    · rw [outerValues]
      split_ifs with h2 h3
      exacts [le_rfl, (notMem_empty e h3).elim, hp e]
    · split_ifs with h1 h2
      exacts [le_rfl, (h2 (hO h1)).elim, zero_le_one, le_rfl]
  · -- fixed links
    set p₁ : BoxPlaq n ⊕ BoxLink n → ℝ := fun e ↦ if IsBoundaryCell e then 1 else p₀ e with hp₁
    set P := Function.extend ι p₁ fun _ ↦ 1 with hP
    have hPι : ∀ e, P (ι e) = p₁ e := fun e ↦ ι.injective.extend_apply _ _ e
    have hcard : ∀ O, bernoulli p₁ O ≠ 0 →
        Nat.card (solutions (torusConstraint B) (O.map ι ∪ Kᶜ)) =
          Nat.card (solutions (constraint B) O) := fun O hO ↦ by
      have hbd : ∀ e, IsBoundaryCell e → e ∈ O := fun e he ↦ by
        by_contra h
        refine hO (prod_eq_zero (mem_univ e) ?_)
        rw [ite_eq_right h, hp₁]
        simp only [he, ite_true, sub_self]
      exact card_solutions_fixed hn o hbd
    have h1 := mean_map (f := torusFactor N B) (f₀ := groupFactor n B) (p := P) (p₀ := p₁) ι
      (η := Kᶜ) disjoint_compl_left (c := 1) one_ne_zero hPι (fun O hO ↦ by
        rw [one_mul]
        exact congrArg (Nat.cast : ℕ → ℝ) (hcard O hO)) (F := fun O ↦ if ι e₀ ∈ O then 1 else 0)
      (F₀ := fun O ↦ if e₀ ∈ O then 1 else 0) (fun O ↦ by
        simp only [mem_union, mem_map', mem_compl, hKι, not_true, or_false])
    refine (FactorClusters.mean_le_mean hp (outerValues_le_one K (fun e ↦ ?_) _)
      (fun e ↦ ?_) fun O O' hO ↦ ?_).trans h1.le
    · by_cases h : ∃ e', ι e' = e
      · obtain ⟨e', rfl⟩ := h
        rw [hPι, hp₁]
        dsimp only
        split_ifs
        exacts [le_rfl, hp₀ e' ▸ hp1 _]
      · rw [hP, Function.extend_apply' _ _ _ h]
    · rw [outerValues]
      split_ifs with h2 h3
      · obtain ⟨e', -, rfl⟩ := mem_map.1 h2
        rw [hPι, hp₁, hp₀]
        dsimp only
        split_ifs
        exacts [hp₀ e' ▸ hp1 _, le_rfl]
      · exact hp1 e
      · exact (h3 (mem_compl.2 h2)).elim
    · split_ifs with h1 h2
      exacts [le_rfl, (h2 (hO h1)).elim, zero_le_one, le_rfl]

end CubicCells

end LGT

end
