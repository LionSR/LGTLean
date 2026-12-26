/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Operators that are tensor networks

Let `S` be a finite set of sites with finite sets `X s`, `Y s` of basis states, `B` a finite set of
bonds and `inc s b` the relation that the bond `b` ends at the site `s`. A matrix `ρ` between
configurations is a tensor network with the bond dimensions `d b` if

`⟨u, ρ v⟩ = ∑_i ∏_s A_s(i)_{u_s v_s}`,

the sum over the labels `i_b < d b` of the bonds, where the tensor `A_s` depends only on the labels
of the bonds that end at `s` (`ManyBody.HasOperatorNetwork`). If two sites are the ends of each bond
this is a projected entangled pair operator on the graph of the bonds, and with one state in each
`Y s` it is a projected entangled pair state.

* `ManyBody.hasOperatorNetwork_of_fintype` — labels in any finite types;
* `ManyBody.HasOperatorNetwork.mul`, `pow`, `list_prod` — products; the bond dimensions multiply;
* `ManyBody.HasOperatorNetwork.submatrix` — **a restriction of the states of the sites does not
  change the bond dimensions**;
* `ManyBody.hasOperatorNetwork_product` — a product operator has bond dimension one.

The definition mentions no gauge theory; it belongs in QICLean, next to `ManyBody.ProductForm`,
where the coefficients may depend on all sites near a site and not only on bonds.
-/

open Finset

noncomputable section

namespace ManyBody

variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B] {X Y Z : S → Type*}

/-- **A tensor network**: `⟨u, ρ v⟩ = ∑_i ∏_s A_s(i)_{u_s v_s}`, the sum over the labels `i_b < d b`
of the bonds; the tensor of a site depends only on the labels of the bonds that end there. -/
def HasOperatorNetwork (inc : S → B → Prop) (d : B → ℕ)
    (ρ : Matrix (∀ s, X s) (∀ s, Y s) ℂ) : Prop :=
  ∃ A : (s : S) → ((b : B) → Fin (d b)) → Matrix (X s) (Y s) ℂ,
    (∀ s i j, (∀ b, inc s b → i b = j b) → A s i = A s j) ∧
      ∀ u v, ρ u v = ∑ i, ∏ s, A s i (u s) (v s)

variable {inc : S → B → Prop}

/-- The labels of the bonds may be in any finite types. -/
theorem hasOperatorNetwork_of_fintype {I : B → Type*} [∀ b, Fintype (I b)]
    {ρ : Matrix (∀ s, X s) (∀ s, Y s) ℂ} (A : (s : S) → ((b : B) → I b) → Matrix (X s) (Y s) ℂ)
    (hA : ∀ s i j, (∀ b, inc s b → i b = j b) → A s i = A s j)
    (hρ : ∀ u v, ρ u v = ∑ i, ∏ s, A s i (u s) (v s)) :
    HasOperatorNetwork inc (fun b ↦ Fintype.card (I b)) ρ := by
  refine ⟨fun s i ↦ A s fun b ↦ (Fintype.equivFin (I b)).symm (i b),
    fun s i j h ↦ hA s _ _ fun b hb ↦ by rw [h b hb], fun u v ↦ ?_⟩
  rw [hρ]
  exact (Equiv.sum_comp (Equiv.piCongrRight fun b ↦ (Fintype.equivFin (I b)).symm)
    fun i ↦ ∏ s, A s i (u s) (v s)).symm

/-- A product operator has bond dimension one. -/
theorem hasOperatorNetwork_product (a : (s : S) → Matrix (X s) (Y s) ℂ) :
    HasOperatorNetwork inc (fun _ ↦ 1) (Matrix.of fun u v ↦ ∏ s, a s (u s) (v s)) :=
  ⟨fun s _ ↦ a s, fun _ _ _ _ ↦ rfl, fun u v ↦ by simp⟩

/-- **A restriction of the states of the sites**, or any map of them, does not change the bond
dimensions. -/
theorem HasOperatorNetwork.submatrix {X' Y' : S → Type*} {d : B → ℕ}
    {ρ : Matrix (∀ s, X s) (∀ s, Y s) ℂ} (h : HasOperatorNetwork inc d ρ)
    (f : ∀ s, X' s → X s) (g : ∀ s, Y' s → Y s) :
    HasOperatorNetwork inc d (ρ.submatrix (fun u s ↦ f s (u s)) fun v s ↦ g s (v s)) := by
  obtain ⟨A, hA, hρ⟩ := h
  exact ⟨fun s i ↦ (A s i).submatrix (f s) (g s), fun s i j hij ↦
    congrArg (fun M ↦ M.submatrix (f s) (g s)) (hA s i j hij), fun u v ↦ hρ _ _⟩

/-- A multiple of a tensor network. The factor goes into the tensor of one site. -/
theorem HasOperatorNetwork.smul [Nonempty S] {d : B → ℕ} {ρ : Matrix (∀ s, X s) (∀ s, Y s) ℂ}
    (h : HasOperatorNetwork inc d ρ) (c : ℂ) : HasOperatorNetwork inc d (c • ρ) := by
  classical
  obtain ⟨A, hA, hρ⟩ := h
  obtain ⟨s₀⟩ := ‹Nonempty S›
  refine ⟨fun s i ↦ (if s = s₀ then c else 1) • A s i, fun s i j hij ↦
    congrArg (fun M ↦ (if s = s₀ then c else 1) • M) (hA s i j hij), fun u v ↦ ?_⟩
  rw [Matrix.smul_apply, hρ, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [prod_mul_distrib, prod_ite_eq' univ s₀ fun _ ↦ c, ite_eq_left (mem_univ s₀)]

variable [DecidableEq S] [∀ s, Fintype (Y s)]

/-- **Products.** The bond dimensions multiply. -/
theorem HasOperatorNetwork.mul {d d' : B → ℕ} {ρ : Matrix (∀ s, X s) (∀ s, Y s) ℂ}
    {σ : Matrix (∀ s, Y s) (∀ s, Z s) ℂ} (h : HasOperatorNetwork inc d ρ)
    (h' : HasOperatorNetwork inc d' σ) :
    HasOperatorNetwork inc (fun b ↦ d b * d' b) (ρ * σ) := by
  obtain ⟨A, hA, hρ⟩ := h
  obtain ⟨A', hA', hσ⟩ := h'
  have key := hasOperatorNetwork_of_fintype (inc := inc) (I := fun b ↦ Fin (d b) × Fin (d' b))
    (ρ := ρ * σ) (fun s i ↦ A s (fun b ↦ (i b).1) * A' s fun b ↦ (i b).2)
    (fun s i j hij ↦ by
      rw [hA s _ _ fun b hb ↦ congrArg Prod.fst (hij b hb),
        hA' s _ _ fun b hb ↦ congrArg Prod.snd (hij b hb)])
    fun u v ↦ by
      rw [← (Equiv.arrowProdEquivProdArrow _ (fun b ↦ Fin (d b)) fun b ↦ Fin (d' b)).symm.sum_comp,
        Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk,
        hρ, hσ, Finset.sum_mul_sum, Finset.prod_univ_sum, Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      simp [Fintype.piFinset_univ]
  simpa only [Fintype.card_prod, Fintype.card_fin] using key

omit [DecidableEq S] [∀ s, Fintype (Y s)] in
/-- The identity has bond dimension one. -/
theorem hasOperatorNetwork_one [∀ s, DecidableEq (Y s)] :
    HasOperatorNetwork inc (fun _ ↦ 1) (1 : Matrix (∀ s, Y s) (∀ s, Y s) ℂ) := by
  convert hasOperatorNetwork_product (inc := inc) fun s ↦ (1 : Matrix (Y s) (Y s) ℂ) using 1
  ext u v
  simp [Matrix.one_apply, Finset.prod_boole, funext_iff]

/-- Powers. -/
theorem HasOperatorNetwork.pow [∀ s, DecidableEq (Y s)] {d : B → ℕ}
    {ρ : Matrix (∀ s, Y s) (∀ s, Y s) ℂ} (h : HasOperatorNetwork inc d ρ) (m : ℕ) :
    HasOperatorNetwork inc (fun b ↦ d b ^ m) (ρ ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using hasOperatorNetwork_one
  | succ m ih => simpa only [pow_succ] using ih.mul h

/-- Products of several operators. The bond dimensions multiply, so a bond at which most factors
have dimension one keeps a small dimension. -/
theorem hasOperatorNetwork_list_prod [∀ s, DecidableEq (Y s)] {ν : Type*} (L : List ν)
    (d : ν → B → ℕ) (ρ : ν → Matrix (∀ s, Y s) (∀ s, Y s) ℂ)
    (h : ∀ i ∈ L, HasOperatorNetwork inc (d i) (ρ i)) :
    HasOperatorNetwork inc (fun b ↦ (L.map fun i ↦ d i b).prod) (L.map ρ).prod := by
  induction L with
  | nil => simpa using hasOperatorNetwork_one
  | cons i L ih =>
    simpa only [List.map_cons, List.prod_cons] using
      (h i List.mem_cons_self).mul (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))

end ManyBody

end
