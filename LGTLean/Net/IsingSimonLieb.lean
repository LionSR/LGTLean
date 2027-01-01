/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingCorrelations
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The inequality of Simon and Lieb for the Ising model on a finite graph

The Ising model of `LGTLean/Net/IsingCorrelations.lean`, `0 ≤ t_e`. Let `S` be a set of vertices
with `x ∈ S` and `z ∉ S`, and `⟨·⟩_S` the mean with the links inside `S` only. Then

`⟨σ_x σ_z⟩ ≤ Σ_{e = uv, u ∈ S, v ∉ S} t_e ⟨σ_x σ_u⟩_S ⟨σ_v σ_z⟩`

(`LGT.Ising.simon_lieb`).

*Proof.* The sum over the spins gives
`⟨σ_x σ_z⟩ = Σ_{∂F = {x, z}} t^F / Σ_{∂F = ∅} t^F` over sets `F` of links, with `∂F` the vertices of
odd degree (`LGT.Ising.sum_chi_mul_weight`). Take two sets, `F₁` with `∂F₁ = {x, z}`, and `F₂`
inside `S` with `∂F₂ = ∅`, and let `M` be their symmetric difference. As `∂M = {x, z}`, a part `T`
of `M` inside `S` joins `x` to a vertex `u` with a link `e = uv` of `M` that leaves `S`
(`LGT.Ising.exists_exit`). Then `F₁ △ T` without `e` has the boundary `{v, z}`, and `F₂ △ T` the
boundary `{x, u}`. If `T` and `e` are chosen as functions of `M`, this map is injective, since `M`
is known from its values, and it changes the weight by the factor `t_e`. The sets of links take the
place of the random currents in the usual proof, so no infinite sums occur.

The inequality in this form, with the free mean inside `S`, is Lemma `lem:finiteCriterion:ising` of
H. Duminil-Copin, V. Tassion, arXiv:1502.03050v3, stated there for the infinite volume and proved
with the backbone of the random currents.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset
open scoped symmDiff

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### Characters of the spins -/

/-- The product of the spins with `α v = 1`. -/
def chi (α : V → ZMod 2) (σ : V → ℤˣ) : ℝ := ∏ v, if α v = 0 then 1 else ((σ v : ℤ) : ℝ)

omit [DecidableEq V] in
theorem chi_add (α β : V → ZMod 2) (σ : V → ℤˣ) : chi (α + β) σ = chi α σ * chi β σ := by
  rw [chi, chi, chi, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [Pi.add_apply]
  rcases Hypercube.zmod_two_eq_zero_or_one (α v) with h | h <;> rcases
    Hypercube.zmod_two_eq_zero_or_one (β v) with h' | h' <;> rw [h, h'] <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, unit_sq]

omit [DecidableEq V] in
@[simp] theorem chi_zero (σ : V → ℤˣ) : chi 0 σ = 1 := by simp [chi]

theorem chi_single (v : V) (σ : V → ℤˣ) : chi (Pi.single v 1) σ = ((σ v : ℤ) : ℝ) := by
  rw [chi, prod_eq_single v]
  · simp
  · exact fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw]
  · exact fun h ↦ (h (mem_univ v)).elim

theorem sum_chi (α : V → ZMod 2) :
    ∑ σ : V → ℤˣ, chi α σ = if α = 0 then (Fintype.card (V → ℤˣ) : ℝ) else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    replace hv : α v ≠ 0 := hv
    set η : V → ℤˣ := Pi.mulSingle v (-1) with hη
    have h1 : ∀ σ, chi α (σ * η) = -chi α σ := fun σ ↦ by
      have h2 : chi α η = -1 := by
        rw [chi, prod_eq_single v]
        · rw [ite_eq_right hv]
          simp [hη]
        · exact fun w _ hw ↦ by simp [hη, Pi.mulSingle_eq_of_ne hw]
        · exact fun h ↦ (h (mem_univ v)).elim
      have h3 : chi α (σ * η) = chi α σ * chi α η := by
        rw [chi, chi, chi, ← prod_mul_distrib]
        refine prod_congr rfl fun w _ ↦ ?_
        split_ifs <;> simp
      rw [h3, h2, mul_neg_one]
    have h2 : ∑ σ : V → ℤˣ, chi α σ = ∑ σ : V → ℤˣ, chi α (σ * η) :=
      (Equiv.sum_comp (Equiv.mulRight η) _).symm
    simp only [h1, sum_neg_distrib] at h2
    linarith

/-! ### Sets of links -/

variable (src dst : E → V)

/-- The two ends of a link. -/
def ends (e : E) : V → ZMod 2 := Pi.single (src e) 1 + Pi.single (dst e) 1

/-- The vertices of odd degree of a set of links. -/
def bdry (F : Finset E) : V → ZMod 2 := ∑ e ∈ F, ends src dst e

omit [Fintype V] [Fintype E] in
theorem bdry_symmDiff (F F' : Finset E) :
    bdry src dst (F ∆ F') = bdry src dst F + bdry src dst F' := by
  have h0 : ∀ α : V → ZMod 2, α + α = 0 := fun α ↦ funext fun v ↦ by
    rcases Hypercube.zmod_two_eq_zero_or_one (α v) with h | h <;> simp
      [h, show (1 : ZMod 2) + 1 = 0 by decide]
  have h1 : bdry src dst F = bdry src dst (F \ F') + bdry src dst (F ∩ F') := by
    rw [bdry, bdry, bdry, add_comm, sum_inter_add_sum_sdiff]
  have h2 : bdry src dst F' = bdry src dst (F' \ F) + bdry src dst (F ∩ F') := by
    rw [bdry, bdry, bdry, add_comm, inter_comm, sum_inter_add_sum_sdiff]
  have h3 : bdry src dst (F ∆ F') = bdry src dst (F \ F') + bdry src dst (F' \ F) :=
    sum_union disjoint_sdiff_sdiff
  rw [h1, h2, h3]
  calc _ = bdry src dst (F \ F') + bdry src dst (F' \ F) + 0 := (add_zero _).symm
    _ = _ := by rw [← h0 (bdry src dst (F ∩ F'))]; abel

omit [Fintype E] [DecidableEq E] in
theorem chi_ends (e : E) (σ : V → ℤˣ) : chi (ends src dst e) σ = bond src dst e σ := by
  rw [ends, chi_add, chi_single, chi_single, bond_apply]

omit [Fintype E] in
theorem chi_bdry (F : Finset E) (σ : V → ℤˣ) :
    chi (bdry src dst F) σ = ∏ e ∈ F, bond src dst e σ := by
  induction F using Finset.induction_on with
  | empty => simp [bdry]
  | insert e F he ih =>
    rw [bdry, sum_insert he, chi_add, chi_ends, prod_insert he, ← ih, bdry]

/-- The sum of the weights of the sets of links with a given boundary. -/
def loopSum (t : E → ℝ) (α : V → ZMod 2) : ℝ :=
  ∑ F : Finset E with bdry src dst F = α, ∏ e ∈ F, t e

/-- **The expansion in sets of links.** -/
theorem sum_chi_mul_weight (t : E → ℝ) (α : V → ZMod 2) :
    ∑ σ, chi α σ * weight src dst t σ =
      Fintype.card (V → ℤˣ) * loopSum src dst t α := by
  have h1 : ∀ σ, chi α σ * weight src dst t σ =
      ∑ F : Finset E, (∏ e ∈ F, t e) * chi (α + bdry src dst F) σ := fun σ ↦ by
    rw [weight_apply, prod_one_add, mul_sum, powerset_univ]
    refine sum_congr rfl fun F _ ↦ ?_
    rw [prod_mul_distrib, chi_add, chi_bdry]
    ring
  simp only [h1]
  rw [sum_comm]
  simp only [← mul_sum, sum_chi]
  have h2 : ∀ F, α + bdry src dst F = 0 ↔ bdry src dst F = α := fun F ↦ by
    have h0 : ∀ β : V → ZMod 2, β + β = 0 := fun β ↦ funext fun v ↦ by
      rcases Hypercube.zmod_two_eq_zero_or_one (β v) with h | h <;> simp
        [h, show (1 : ZMod 2) + 1 = 0 by decide]
    constructor
    · intro h
      calc _ = (α + α) + bdry src dst F := by rw [h0, zero_add]
        _ = α := by rw [add_assoc, h, add_zero]
    · rintro h
      rw [h, h0]
  simp only [h2, mul_ite, mul_zero]
  rw [← sum_filter, loopSum, mul_sum]
  exact sum_congr rfl fun F _ ↦ mul_comm _ _

variable {src dst} {t : E → ℝ}

theorem mean_pair (x y : V) : mean src dst t (fun σ ↦ spin {x} σ * spin {y} σ) =
    loopSum src dst t (Pi.single x 1 + Pi.single y 1) / loopSum src dst t 0 := by
  have hc : (Fintype.card (V → ℤˣ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 := sum_chi_mul_weight src dst t (Pi.single x 1 + Pi.single y 1)
  have h2 := sum_chi_mul_weight src dst t 0
  simp only [chi_zero, one_mul] at h2
  have h3 : ∀ σ : V → ℤˣ, chi (Pi.single x 1 + Pi.single y 1) σ = spin {x} σ * spin {y} σ :=
    fun σ ↦ by rw [chi_add, chi_single, chi_single, spin, spin, prod_singleton, prod_singleton]
  simp only [h3] at h1
  rw [mean_eq, h1, h2, mul_div_mul_left _ _ hc]

theorem loopSum_nonneg (ht : ∀ e, 0 ≤ t e) (α : V → ZMod 2) : 0 ≤ loopSum src dst t α :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun e _ ↦ ht e

theorem loopSum_zero_pos (ht : ∀ e, 0 ≤ t e) : 0 < loopSum src dst t 0 := by
  refine sum_pos' (fun _ _ ↦ prod_nonneg fun e _ ↦ ht e)
    ⟨∅, mem_filter.2 ⟨mem_univ _, sum_empty⟩, by simp⟩

/-! ### The first exit -/

section Exit

variable (src dst) (S : Finset V)

/-- A link inside `S`. -/
def Inside (e : E) : Prop := src e ∈ S ∧ dst e ∈ S

/-- The link `e` leaves `S`, from `u ∈ S` to `v ∉ S`. -/
def Leaves (e : E) (u v : V) : Prop :=
  u ∈ S ∧ v ∉ S ∧ ((src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u))

variable {src dst S}

omit [Fintype E] in
/-- **The first exit.** If the vertices of odd degree of `M` are `x ∈ S` and `z ∉ S`, a part of `M`
inside `S` joins `x` to a link of `M` that leaves `S`. -/
theorem exists_exit {M : Finset E} {x z : V} (hx : x ∈ S) (hz : z ∉ S)
    (hM : bdry src dst M = Pi.single x 1 + Pi.single z 1) :
    ∃ (T : Finset E) (e : E) (u v : V), T ⊆ M ∧ (∀ f ∈ T, Inside src dst S f) ∧ e ∈ M ∧
      Leaves src dst S e u v ∧ bdry src dst T = Pi.single x 1 + Pi.single u 1 := by
  classical
  by_contra! hno
  have h0 : ∀ α : V → ZMod 2, α + α = 0 := fun α ↦ funext fun v ↦ by
    rcases Hypercube.zmod_two_eq_zero_or_one (α v) with h | h <;> simp
      [h, show (1 : ZMod 2) + 1 = 0 by decide]
  -- the vertices joined to `x` inside `S`
  set C : Finset V := univ.filter fun u ↦ u ∈ S ∧ ∃ T : Finset E, T ⊆ M ∧
    (∀ f ∈ T, Inside src dst S f) ∧ bdry src dst T = Pi.single x 1 + Pi.single u 1 with hC
  have hxC : x ∈ C := mem_filter.2 ⟨mem_univ _, hx, ∅, empty_subset _, by simp, by
    rw [h0]; simp [bdry]⟩
  have hzC : z ∉ C := fun h ↦ hz (mem_filter.1 h).2.1
  -- a neighbour of `C` along `M` is in `C`
  have hstep : ∀ e ∈ M, ∀ u v, ((src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) → u ∈ C →
      v ∈ C := fun e he u v huv hu ↦ by
    obtain ⟨-, huS, T, hTM, hTS, hT⟩ := mem_filter.1 hu
    by_cases hv : v ∈ S
    · refine mem_filter.2 ⟨mem_univ _, hv, T ∆ {e}, ?_, fun f hf ↦ ?_, ?_⟩
      · refine symmDiff_le_sup.trans (union_subset hTM (singleton_subset_iff.2 he))
      · rcases mem_symmDiff.1 hf with ⟨h, -⟩ | ⟨h, -⟩
        · exact hTS f h
        · rw [mem_singleton.1 h]
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ huS, h2 ▸ hv⟩
          · exact ⟨h1 ▸ hv, h2 ▸ huS⟩
      · have h3 : bdry src dst {e} = Pi.single u 1 + Pi.single v 1 := by
          rw [bdry, sum_singleton, ends]
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, add_comm]
        rw [bdry_symmDiff, hT, h3]
        calc _ = Pi.single x 1 + (Pi.single u 1 + Pi.single u 1) + Pi.single v 1 := by abel
          _ = _ := by rw [h0, add_zero]
    · exact (hno T e u v hTM hTS he ⟨huS, hv, huv⟩ hT).elim
  -- the sum of the degrees in `C`
  have h1 : ∑ v ∈ C, bdry src dst M v = 0 := by
    simp only [bdry, Finset.sum_apply]
    rw [sum_comm]
    refine sum_eq_zero fun e he ↦ ?_
    have h2 : src e ∈ C ↔ dst e ∈ C :=
      ⟨hstep e he _ _ (.inl ⟨rfl, rfl⟩), hstep e he _ _ (.inr ⟨rfl, rfl⟩)⟩
    simp only [ends, Pi.add_apply, sum_add_distrib, sum_pi_single']
    by_cases h3 : dst e ∈ C
    · simp [h2.2 h3, h3, show (1 : ZMod 2) + 1 = 0 by decide]
    · simp [mt h2.1 h3, h3]
  rw [hM] at h1
  simp [Pi.single_apply, sum_add_distrib, hxC, hzC] at h1

end Exit

/-! ### The inequality -/

section SimonLieb

variable (src dst) (S : Finset V)

open scoped Classical in
/-- The couplings inside `S`. -/
def inner (t : E → ℝ) (e : E) : ℝ := if Inside src dst S e then t e else 0

open scoped Classical in
/-- The links that leave `S`. -/
def leaving : Finset E := univ.filter fun e ↦ ¬(src e ∈ S ↔ dst e ∈ S)

/-- The end in `S` of a link that leaves `S`. -/
def inEnd (e : E) : V := if src e ∈ S then src e else dst e

/-- The end outside `S` of a link that leaves `S`. -/
def outEnd (e : E) : V := if src e ∈ S then dst e else src e

variable {src dst S}

theorem Leaves.spec {e : E} {u v : V} (h : Leaves src dst S e u v) :
    e ∈ leaving src dst S ∧ inEnd src dst S e = u ∧ outEnd src dst S e = v := by
  obtain ⟨hu, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · simp [leaving, inEnd, outEnd, hu, hv]
  · simp [leaving, inEnd, outEnd, hu, hv]

theorem ends_eq (e : E) :
    ends src dst e = Pi.single (inEnd src dst S e) 1 + Pi.single (outEnd src dst S e) 1 := by
  unfold ends inEnd outEnd
  split_ifs
  · rfl
  · rw [add_comm]

theorem not_inside_of_mem_leaving {e : E} (he : e ∈ leaving src dst S) : ¬ Inside src dst S e :=
  fun h ↦ (mem_filter.1 he).2 ⟨fun _ ↦ h.2, fun _ ↦ h.1⟩

open scoped Classical in
theorem loopSum_inner (α : V → ZMod 2) : loopSum src dst (inner src dst S t) α =
    ∑ F : Finset E with bdry src dst F = α ∧ ∀ f ∈ F, Inside src dst S f, ∏ e ∈ F, t e := by
  rw [loopSum, ← filter_filter, sum_filter (p := fun F : Finset E ↦ ∀ f ∈ F, Inside src dst S f)]
  refine sum_congr rfl fun F _ ↦ ?_
  split_ifs with h
  · exact prod_congr rfl fun e he ↦ ite_eq_left (h e he)
  · push Not at h
    obtain ⟨f, hf, hn⟩ := h
    exact prod_eq_zero hf (ite_eq_right hn)

theorem prod_symmDiff_mul {F₁ F₂ T : Finset E} (hT : T ⊆ F₁ ∆ F₂) :
    (∏ e ∈ F₁ ∆ T, t e) * ∏ e ∈ F₂ ∆ T, t e = (∏ e ∈ F₁, t e) * ∏ e ∈ F₂, t e := by
  have h1 : ∀ F : Finset E, ∏ e ∈ F, t e = ∏ e, if e ∈ F then t e else 1 := fun F ↦ by
    rw [prod_ite_mem, univ_inter]
  rw [h1, h1, h1 F₁, h1 F₂, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  have h2 := @hT e
  simp only [mem_symmDiff] at h2 ⊢
  by_cases h3 : e ∈ T <;> by_cases h4 : e ∈ F₁ <;> by_cases h5 : e ∈ F₂ <;>
    simp [h3, h4, h5] at h2 ⊢

/-- **The inequality of Simon and Lieb**, for the sums over sets of links. -/
theorem loopSum_mul_loopSum_le (ht : ∀ e, 0 ≤ t e) {x z : V} (hx : x ∈ S) (hz : z ∉ S) :
    loopSum src dst t (Pi.single x 1 + Pi.single z 1) * loopSum src dst (inner src dst S t) 0 ≤
      ∑ e ∈ leaving src dst S, t e *
        (loopSum src dst (inner src dst S t) (Pi.single x 1 + Pi.single (inEnd src dst S e) 1) *
          loopSum src dst t (Pi.single (outEnd src dst S e) 1 + Pi.single z 1)) := by
  classical
  have h0 : ∀ α : V → ZMod 2, α + α = 0 := fun α ↦ funext fun v ↦ by
    rcases Hypercube.zmod_two_eq_zero_or_one (α v) with h | h <;> simp
      [h, show (1 : ZMod 2) + 1 = 0 by decide]
  have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
  rcases isEmpty_or_nonempty E with hE | hE
  · have h1 : loopSum src dst t (Pi.single x 1 + Pi.single z 1) = 0 := by
      refine sum_eq_zero fun F hF ↦ ?_
      have h2 := (mem_filter.1 hF).2
      rw [eq_empty_of_isEmpty F, bdry, sum_empty] at h2
      have h3 := congrFun h2 x
      simp [Pi.single_eq_of_ne hxz] at h3
    rw [h1, zero_mul]
    exact sum_nonneg fun e _ ↦ (hE.false e).elim
  -- the exit as a function of the symmetric difference
  have hex : ∀ M : Finset E, bdry src dst M = Pi.single x 1 + Pi.single z 1 →
      ∃ p : Finset E × E, p.1 ⊆ M ∧ (∀ f ∈ p.1, Inside src dst S f) ∧ p.2 ∈ M ∧
        p.2 ∈ leaving src dst S ∧
          bdry src dst p.1 = Pi.single x 1 + Pi.single (inEnd src dst S p.2) 1 := fun M hM ↦ by
    obtain ⟨T, e, u, v, h1, h2, h3, h4, h5⟩ := exists_exit hx hz hM
    obtain ⟨h6, h7, -⟩ := h4.spec
    exact ⟨(T, e), h1, h2, h3, h6, by rw [h7]; exact h5⟩
  choose! p hp using hex
  set A₀ : Finset (Finset E × Finset E) :=
    (univ.filter fun F : Finset E ↦ bdry src dst F = Pi.single x 1 + Pi.single z 1) ×ˢ
      univ.filter fun F : Finset E ↦ bdry src dst F = 0 ∧ ∀ f ∈ F, Inside src dst S f with hA
  set B₀ : Finset (Σ _ : E, Finset E × Finset E) := (leaving src dst S).sigma fun e ↦
    (univ.filter fun F : Finset E ↦ bdry src dst F =
        Pi.single x 1 + Pi.single (inEnd src dst S e) 1 ∧ ∀ f ∈ F, Inside src dst S f) ×ˢ
      univ.filter fun F : Finset E ↦ bdry src dst F =
        Pi.single (outEnd src dst S e) 1 + Pi.single z 1 with hB
  set Φ : Finset E × Finset E → Σ _ : E, Finset E × Finset E := fun q ↦
    ⟨(p (q.1 ∆ q.2)).2, q.2 ∆ (p (q.1 ∆ q.2)).1,
      (q.1 ∆ (p (q.1 ∆ q.2)).1).erase (p (q.1 ∆ q.2)).2⟩ with hΦ
  -- the facts for a pair
  have hfact : ∀ q ∈ A₀, (p (q.1 ∆ q.2)).2 ∈ q.1 ∆ (p (q.1 ∆ q.2)).1 ∧ Φ q ∈ B₀ ∧
      (∏ e ∈ q.1, t e) * ∏ e ∈ q.2, t e = t (Φ q).1 *
        ((∏ e ∈ (Φ q).2.1, t e) * ∏ e ∈ (Φ q).2.2, t e) := fun ⟨F₁, F₂⟩ hq ↦ by
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    replace h1 := (mem_filter.1 h1).2
    obtain ⟨h2, h3⟩ := (mem_filter.1 h2).2
    dsimp only at h1 h2 h3 ⊢
    have hM : bdry src dst (F₁ ∆ F₂) = Pi.single x 1 + Pi.single z 1 := by
      rw [bdry_symmDiff, h1, h2, add_zero]
    obtain ⟨p1, p2, p3, p4, p5⟩ := hp _ hM
    simp only [hΦ]
    set T := (p (F₁ ∆ F₂)).1 with hT
    set e := (p (F₁ ∆ F₂)).2 with he
    have hnS := not_inside_of_mem_leaving p4
    have heT : e ∉ T := fun h ↦ hnS (p2 e h)
    have heF₂ : e ∉ F₂ := fun h ↦ hnS (h3 e h)
    have heF₁ : e ∈ F₁ := by
      rcases mem_symmDiff.1 p3 with h | h
      · exact h.1
      · exact (heF₂ h.1).elim
    have heT' : e ∈ F₁ ∆ T := mem_symmDiff.2 (.inl ⟨heF₁, heT⟩)
    have hb : bdry src dst ((F₁ ∆ T).erase e) =
        Pi.single (outEnd src dst S e) 1 + Pi.single z 1 := by
      have h4 : bdry src dst (F₁ ∆ T) = ends src dst e + bdry src dst ((F₁ ∆ T).erase e) :=
        (add_sum_erase _ _ heT').symm
      have h5 : bdry src dst ((F₁ ∆ T).erase e) = ends src dst e + bdry src dst (F₁ ∆ T) := by
        rw [h4, ← add_assoc, h0, zero_add]
      rw [h5, bdry_symmDiff, h1, p5, ends_eq (S := S)]
      calc _ = (Pi.single x 1 + Pi.single x 1) +
            (Pi.single (inEnd src dst S e) 1 + Pi.single (inEnd src dst S e) 1) +
              (Pi.single (outEnd src dst S e) 1 + Pi.single z 1) := by abel
        _ = _ := by rw [h0, h0, zero_add, zero_add]
    refine ⟨heT', mem_sigma.2 ⟨p4, mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩,
      mem_filter.2 ⟨mem_univ _, hb⟩⟩⟩, ?_⟩
    · rw [bdry_symmDiff, h2, p5, zero_add]
    · intro f hf
      rcases mem_symmDiff.1 hf with h | h
      · exact h3 f h.1
      · exact p2 f h.1
    · rw [← prod_symmDiff_mul p1, ← mul_prod_erase _ _ heT']
      ring
  have hinj : Set.InjOn Φ A₀ := by
    rintro ⟨F₁, F₂⟩ hq ⟨F₁', F₂'⟩ hq' h
    have h1 := (hfact _ hq).1
    have h1' := (hfact _ hq').1
    dsimp only at h1 h1'
    simp only [hΦ, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨h2, h3, h4⟩ := h
    have h5 : F₁ ∆ (p (F₁ ∆ F₂)).1 = F₁' ∆ (p (F₁' ∆ F₂')).1 := by
      rw [← insert_erase h1, ← insert_erase h1', h4, h2]
    have hsymm : ∀ A B C : Finset E, (A ∆ C) ∆ (B ∆ C) = A ∆ B := fun A B C ↦ by
      rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]
    have h6 : F₁ ∆ F₂ = F₁' ∆ F₂' := by
      rw [← hsymm F₁ F₂ (p (F₁ ∆ F₂)).1, ← hsymm F₁' F₂' (p (F₁' ∆ F₂')).1, h5, h3]
    rw [h6] at h3 h5
    exact Prod.ext (symmDiff_left_injective _ h5) (symmDiff_left_injective _ h3)
  -- the two sums
  have hL : loopSum src dst t (Pi.single x 1 + Pi.single z 1) *
      loopSum src dst (inner src dst S t) 0 =
        ∑ q ∈ A₀, (∏ e ∈ q.1, t e) * ∏ e ∈ q.2, t e := by
    rw [loopSum_inner, loopSum, sum_mul_sum, hA, sum_product]
  have hR : ∑ e ∈ leaving src dst S, t e *
      (loopSum src dst (inner src dst S t) (Pi.single x 1 + Pi.single (inEnd src dst S e) 1) *
        loopSum src dst t (Pi.single (outEnd src dst S e) 1 + Pi.single z 1)) =
          ∑ q ∈ B₀, t q.1 * ((∏ e ∈ q.2.1, t e) * ∏ e ∈ q.2.2, t e) := by
    rw [hB, sum_sigma]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [loopSum_inner, loopSum, sum_mul_sum, sum_product, mul_sum]
    exact sum_congr rfl fun F _ ↦ mul_sum _ _ _
  rw [hL, hR, sum_congr rfl fun q hq ↦ (hfact q hq).2.2,
    ← sum_image (f := fun q : Σ _ : E, Finset E × Finset E ↦
      t q.1 * ((∏ e ∈ q.2.1, t e) * ∏ e ∈ q.2.2, t e)) hinj]
  refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun q hq ↦ (hfact q hq).2.1)
    fun q _ _ ↦ mul_nonneg (ht _) (mul_nonneg ?_ ?_) <;> exact prod_nonneg fun e _ ↦ ht e

/-- **The inequality of Simon and Lieb.** For `x ∈ S`, `z ∉ S`, `0 ≤ t_e ≤ 1`:
`⟨σ_x σ_z⟩ ≤ Σ_e t_e ⟨σ_x σ_u⟩_S ⟨σ_v σ_z⟩`, the sum over the links `e` from `u ∈ S` to `v ∉ S`. -/
theorem simon_lieb (ht : ∀ e, 0 ≤ t e) {x z : V} (hx : x ∈ S) (hz : z ∉ S) :
    mean src dst t (fun σ ↦ spin {x} σ * spin {z} σ) ≤ ∑ e ∈ leaving src dst S, t e *
      (mean src dst (inner src dst S t)
          (fun σ ↦ spin {x} σ * spin {inEnd src dst S e} σ) *
        mean src dst t fun σ ↦ spin {outEnd src dst S e} σ * spin {z} σ) := by
  have ht' : ∀ e, 0 ≤ inner src dst S t e := fun e ↦ by
    unfold inner
    split_ifs
    exacts [ht e, le_rfl]
  have h1 := loopSum_zero_pos (src := src) (dst := dst) ht
  have h2 := loopSum_zero_pos (src := src) (dst := dst) ht'
  simp only [mean_pair]
  rw [div_le_iff₀ h1, sum_mul]
  have h3 := (le_div_iff₀ h2).2 (loopSum_mul_loopSum_le ht hx hz)
  refine h3.trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun e _ ↦ ?_
  field_simp

end SimonLieb

end LGT.Ising

end
