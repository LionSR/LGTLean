/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.Global
import LGTLean.Reduction.FermionElimination.Meson
import Mathlib.Tactic.IntervalCases

/-!
# Elimination of fermionic matter: Wilson loops and strings under `𝒰`

`LGT.FermionElimination.Setup.globalConj_linkOp` gives `Urtrans` for an operator `w` on a link
`ℓ` from `x` to `y`, `Φ(w) = i ξ_ℓ (1 - 2 f_ℓ f_ℓ†) c_x w c_y`, with `ξ_ℓ` the product of the
operators `P` of the links after `ℓ` in the order at `x` and of those after `ℓ` in the order at
`y`. This file names these lists (`LGT.FermionElimination.LinkOrder.after`,
`LGT.FermionElimination.LinkOrder.xiLinks`) and computes the image under `Φ` of a product of link
variables along any path of the lattice: the trace of a closed path (a Wilson loop) and a string
`ψ_x† W_1 ⋯ W_N ψ_y` with fermions at its ends. Each link of the path may be followed forwards
or backwards; the matrix `W_j` on the link `ℓ_j` is any matrix whose entries are operators on
`ℓ_j` commuting with the Majorana modes, such as the link variable `U_{ℓ_j}` or its adjoint.

The result has three factors. The sign factors `ξ_{ℓ_j}` collect on the left into the product of
the operators `P` over the concatenated lists of links after each `ℓ_j`; moving `ξ_{ℓ_j}` past
the earlier link variables gives the sign `(-1)^k`, with `k` the number of times the earlier
links of the path occur in the lists of the later ones (`LGT.FermionElimination.crossings`). The
Majorana modes of type I cancel along the path up to the sign `(-1)^r`, with `r` the number of
links followed backwards, leaving `c_x`, `c_y` at the ends of a string and nothing on a closed
path. The factors `i(1 - 2 f f†)` give `(-i)^N` on the vacuum `Ω` of the modes of type II.

No hypothesis on the boundary of the lattice enters: at a vertex with fewer links the lists are
shorter. For the order `h, v, h', v'` of the square lattice this gives the plaquette term `HBtr`
at every plaquette, with `ξ_p = P_a P_b ∏ P` over the links between the upper and the left link
of the plaquette at its upper left corner (`e` and `f` in the bulk, fewer at the left and upper
boundary), and the meson `mestr` for every string whose outgoing link precedes the incoming one at
every inner vertex, horizontal or vertical, with the coefficient `-i^L`.

The source states the transformation only for the link terms (`Urtrans`), the plaquette (`HBtr`)
and the horizontal meson (`mestr`), on the bulk of the square lattice. It says that Wilson loops
and mesons "transform similarly to the plaquette and link interactions" (line 304) and
announces the transformation of other gauge invariant observables in appendix B (line 302), which
treats only the plaquette (lines 591–615). The statements for vertical strings, general strings
and general Wilson loops are extensions of the source.

Source: Zohar and Cirac, arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), `HBtr`
(lines 294–301), `mes0` and `mestr` (lines 303–316), Fig. 2c–2e, and appendix B, lines 545–615.

## Main definitions

* `LGT.FermionElimination.LinkOrder.after` — the links after a link in the order at a vertex.
* `LGT.FermionElimination.LinkOrder.xiLinks` — the links of the sign factor `ξ_ℓ` of `Urtrans`.
* `LGT.FermionElimination.crossings` — the number of sign changes from collecting the sign
  factors along a path.
* `LGT.FermionElimination.xiVertMeson` — the sign factor of a vertical string in the bulk.

## Main results

* `LGT.FermionElimination.Setup.globalConj_linkOp_after` — `Urtrans` with `ξ_ℓ` the product of
  the operators `P` of `xiLinks ℓ`.
* `LGT.FermionElimination.Setup.globalConj_wilsonLoop` — the transformed Wilson loop of any closed
  path.
* `LGT.FermionElimination.Setup.globalConj_string` — the transformed string of any open path.
* `LGT.FermionElimination.LinkOrder.crossings_xiLinks_of_order` — a string whose outgoing link
  precedes the incoming link at every inner vertex crosses `N - 1` times.
* `LGT.FermionElimination.prod_range_xiHor` — the sign factors of a horizontal string in the bulk
  multiply to `ξ_𝓜`.
* `LGT.FermionElimination.Setup.globalConj_string_of_order` — the transformed string whose
  outgoing link precedes the incoming link at every inner vertex, with the coefficient `-i^N`.
* `LGT.FermionElimination.Setup.globalConj_plaquette_of_order`,
  `LGT.FermionElimination.Setup.globalConj_plaquette_adjoint_of_order` — `HBtr` for every
  plaquette of a lattice with the order `h, v, h', v'`, at the boundary included.
-/

noncomputable section

namespace LGT

namespace FermionElimination

section Crossings

variable {ι : Type*} [DecidableEq ι]

/-- **The sign changes from collecting the sign factors along a path**: the number of times the
link `ℓ i` of the path occurs in the list `L j` of the sign factor of a later link `ℓ j`,
`Σ_{i < j < N} #{ℓ i in L j}`. -/
def crossings (ℓ : ℕ → ι) (L : ℕ → List ι) (N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, (L j).count (ℓ i)

variable {S : Type*} [Ring S] [Algebra ℂ S]

/-- **Moving a product of operators `P` through a product of operators on links**: it picks up
a sign for every occurrence of each link. -/
theorem prod_range_mul_prod_map {P : ι → S} (ℓ : ℕ → ι) (W : ℕ → S) (l : List ι) (N : ℕ)
    (hW : ∀ j < N, IsLinkOp P (ℓ j) (W j)) :
    ((List.range N).map W).prod * (l.map P).prod =
      (-1 : ℂ) ^ (∑ i ∈ Finset.range N, l.count (ℓ i)) •
        ((l.map P).prod * ((List.range N).map W).prod) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.prod_range_succ, Finset.sum_range_succ, pow_add]
    exact mul_mul_eq_smul (ih fun j hj ↦ hW j (by omega)) ((hW N (by omega)).mul_prod l)

/-- **Collecting the sign factors along a path**: for operators `W_j` on the links `ℓ j`,
`∏_{j < N} ξ_j W_j = (-1)^k (∏_j ξ_j) (∏_j W_j)`, with `ξ_j` the product of the operators `P`
of the list `L j` and `k = crossings ℓ L N`. -/
theorem prod_range_prod_map_mul {P : ι → S} (ℓ : ℕ → ι) (L : ℕ → List ι) (W : ℕ → S) (N : ℕ)
    (hW : ∀ j < N, IsLinkOp P (ℓ j) (W j)) :
    ((List.range N).map fun j ↦ ((L j).map P).prod * W j).prod =
      (-1 : ℂ) ^ crossings ℓ L N •
        ((((List.range N).flatMap L).map P).prod * ((List.range N).map W).prod) := by
  induction N with
  | zero => simp [crossings]
  | succ N ih =>
    rw [List.prod_range_succ, ih fun j hj ↦ hW j (by omega),
      smul_mul_mul_step (prod_range_mul_prod_map ℓ W (L N) N fun j hj ↦ hW j (by omega)),
      List.prod_range_succ W, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.map_append, List.prod_append, crossings, crossings, Finset.sum_range_succ _ N,
      pow_add]

omit [DecidableEq ι] [Algebra ℂ S] in
/-- The product of the operators `P` over a concatenation of lists along `List.range N`. -/
theorem prod_map_flatMap_range (P : ι → S) (L : ℕ → List ι) (N : ℕ) :
    (((List.range N).flatMap L).map P).prod =
      ((List.range N).map fun j ↦ ((L j).map P).prod).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.prod_range_succ, ← ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.map_append, List.prod_append]

omit [DecidableEq ι] [Algebra ℂ S] in
/-- A product of commuting involutions squares to one. -/
theorem IsParityFamily.prod_map_mul_self {P : ι → S} (hP : IsParityFamily P) (l : List ι) :
    (l.map P).prod * (l.map P).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hc : Commute (l.map P).prod (P a) := Commute.list_prod_left _ _ fun x hx ↦ by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact hP.commute b a
    rw [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (l.map P).prod, hc.eq, mul_assoc,
      ih, mul_one, hP.mul_self]

omit [DecidableEq ι] [Algebra ℂ S] in
/-- **Cancelling repeated operators `P`**: the product of commuting involutions over a list that
is a permutation of `l' ++ D ++ D` is the product over `l'`. -/
theorem IsParityFamily.prod_map_eq_of_perm {P : ι → S} (hP : IsParityFamily P)
    {l l' D : List ι} (h : l.Perm (l' ++ (D ++ D))) : (l.map P).prod = (l'.map P).prod := by
  rw [(h.map P).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun x y ↦ hP.commute x y)),
    List.map_append, List.prod_append, List.map_append, List.prod_append,
    hP.prod_map_mul_self, mul_one]

omit [DecidableEq ι] [Algebra ℂ S] in
/-- **The sign factors of a horizontal string multiply to `ξ_𝓜`**: for the order `h, v, h', v'`
in the bulk, `∏_{0 ≤ j < L} ξ_{h_{j+1}} = ξ_𝓜`, the operators `P` of the lower links of the inner
vertices occurring twice. Source: arXiv:1805.05347, `sgnfactors` (lines 250–253), `mestr`
(lines 312–316) and Fig. 2e. -/
theorem prod_range_xiHor {P : ι → S} (hP : IsParityFamily P) (hor up down : ℕ → ι) {L : ℕ}
    (hL : L ≠ 0) :
    ((List.range L).map fun j ↦ xiHor P (up j) (hor j) (down j) (down (j + 1))).prod =
      xiMeson P hor up down L := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  induction L with
  | zero => simp [xiMeson, xiHor_eq, mul_assoc]
  | succ L ih =>
    rw [List.prod_range_succ, ih (Nat.succ_ne_zero _), xiMeson, xiMeson,
      List.prod_range_succ (fun j ↦ P (up j) * P (hor j)) (L + 1), xiHor_eq]
    set B := P (up (L + 1)) * P (hor (L + 1))
    have hxB : Commute (P (down (L + 1))) B := (hP.commute _ _).mul_right (hP.commute _ _)
    have h0B : Commute (P (down 0)) B := (hP.commute _ _).mul_right (hP.commute _ _)
    calc ((List.range (L + 1)).map fun j ↦ P (up j) * P (hor j)).prod *
          (P (down 0) * P (down (L + 1))) *
          (P (up (L + 1)) * P (hor (L + 1)) * P (down (L + 1)) * P (down (L + 1 + 1)))
        = ((List.range (L + 1)).map fun j ↦ P (up j) * P (hor j)).prod *
          (P (down 0) * (P (down (L + 1)) * B * P (down (L + 1)))) * P (down (L + 1 + 1)) := by
          simp only [B]; noncomm_ring
      _ = ((List.range (L + 1)).map fun j ↦ P (up j) * P (hor j)).prod * B *
          (P (down 0) * P (down (L + 1 + 1))) := by
          rw [hxB.eq, mul_assoc B, hP.mul_self, mul_one, h0B.eq]; noncomm_ring

omit [DecidableEq ι] [Algebra ℂ S] in
/-- **The sign factor of a vertical string**, for the order `h, v, h', v'` in the bulk:
`∏_{0 ≤ j < L} P_{left j} P_{ver j}`, the product of the operators `P` of the left links at the
vertices `z_0, …, z_{L-1}` of the string, of the lower link at its first vertex and of the
links `ver 1, …, ver (L-1)` of the string. This is the analogue of `ξ_𝓜` (Fig. 2e) for a string
along the vertical direction, which the source does not treat. -/
def xiVertMeson (P : ι → S) (ver left : ℕ → ι) (L : ℕ) : S :=
  ((List.range L).map fun j ↦ P (left j) * P (ver j)).prod

end Crossings

section Signs

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Scalars come out of a product of scalar multiples. -/
theorem list_prod_map_smul {α : Type*} (l : List α) (s : α → ℂ) (y : α → R) :
    (l.map fun a ↦ s a • y a).prod = (l.map s).prod • (l.map y).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- A product of signs `±1` is `(-1)` to the number of minus signs. -/
theorem list_prod_map_ite_neg_one {α : Type*} (l : List α) (p : α → Bool) :
    (l.map fun a ↦ if p a then (-1 : ℂ) else 1).prod = (-1) ^ l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons]
    cases p a <;> simp [pow_succ, mul_comm]

/-- `(-1)^(N-1) (-i)^N = -i^N` for `N ≠ 0`, the coefficient of a string of `N` links. -/
theorem neg_one_pow_pred_mul_neg_I_pow {N : ℕ} (hN : N ≠ 0) :
    (-1 : ℂ) ^ (N - 1) * (-Complex.I) ^ N = -(Complex.I ^ N) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [Nat.succ_sub_one, neg_pow Complex.I, ← mul_assoc, ← pow_add,
    show N + N.succ = 2 * N + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
    neg_one_mul]

end Signs

section Lattice

variable {V E : Type*}

namespace LinkOrder

variable {Λ : Lattice V E} (O : LinkOrder Λ) [DecidableEq E]

/-- **The links after `ℓ` in the order at `x`**: the list `A` with `O.links x = B ++ ℓ :: A`, empty
if `ℓ` is not at `x`. For the order `h, v, h', v'` of the square lattice and a vertex `x` of the
bulk, the links after the right link `h` are the upper, left and lower links. Source:
arXiv:1805.05347, `Ulocdef` and `VVdef`, lines 225–236, and lines 545–551. -/
def after (x : V) (ℓ : E) : List E :=
  ((O.links x).dropWhile fun e ↦ decide (e ≠ ℓ)).tail

/-- **The links of the sign factor `ξ_ℓ` of `Urtrans`**: the links after `ℓ` in the order at its
source, then those after `ℓ` in the order at its target. For the order `h, v, h', v'` they are
the links of `ξ_h` and `ξ_v` (`sgnfactors`) in the bulk, and those of them that exist at a
boundary. Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`, lines 244–255. -/
def xiLinks (ℓ : E) : List E :=
  O.after (Λ.src ℓ) ℓ ++ O.after (Λ.dst ℓ) ℓ

omit O in
theorem dropWhile_ne_append {B A : List E} {ℓ : E} (h : ℓ ∉ B) :
    (B ++ ℓ :: A).dropWhile (fun e ↦ decide (e ≠ ℓ)) = ℓ :: A := by
  induction B with
  | nil => simp
  | cons b B ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using Ne.symm h.1), ih h.2]

/-- The links after `ℓ` read off an order `B ++ ℓ :: A`. -/
theorem after_eq {x : V} {ℓ : E} {B A : List E} (h : O.links x = B ++ ℓ :: A) :
    O.after x ℓ = A := by
  have hB : ℓ ∉ B := fun hB ↦ notMem_of_eq_append (O.nodup_links x) h (List.mem_append_left _ hB)
  rw [after, h, dropWhile_ne_append hB, List.tail_cons]

theorem exists_eq_append_after {x : V} {ℓ : E} (h : ℓ ∈ O.links x) :
    ∃ B, O.links x = B ++ ℓ :: O.after x ℓ := by
  obtain ⟨B, A, hBA⟩ := List.append_of_mem h
  exact ⟨B, by rw [O.after_eq hBA]; exact hBA⟩

theorem mem_links_of_mem_after {x : V} {ℓ e : E} (h : e ∈ O.after x ℓ) : e ∈ O.links x :=
  (List.dropWhile_sublist _).subset (List.mem_of_mem_tail h)

/-- A link that is not at `x` does not occur among the links after any link at `x`. -/
theorem count_after_eq_zero {x : V} {ℓ e : E} (h : e ∉ O.links x) : (O.after x ℓ).count e = 0 :=
  List.count_eq_zero.2 fun he ↦ h (O.mem_links_of_mem_after he)

/-- **The sign changes of a string whose outgoing link precedes its incoming link**: if the
links `ℓ j` run from `v j` to `v (j + 1)`, the vertices `v 0, …, v N` are distinct, and at every
inner vertex the outgoing link `ℓ (j + 1)` comes before the incoming link `ℓ j` in the order,
then the sign factors cross the earlier links `N - 1` times, once at every inner vertex. For the
order `h, v, h', v'` this holds for horizontal strings to the right and vertical strings
upwards, at the boundary included. -/
theorem crossings_xiLinks_of_order {N : ℕ} {v : ℕ → V} {ℓ : ℕ → E}
    (hends : ∀ j < N, Λ.src (ℓ j) = v j ∧ Λ.dst (ℓ j) = v (j + 1))
    (hinj : ∀ i ≤ N, ∀ j ≤ N, v i = v j → i = j)
    (hord : ∀ j, j + 1 < N → ∃ B M A, O.links (v (j + 1)) = B ++ ℓ (j + 1) :: (M ++ ℓ j :: A)) :
    crossings ℓ (fun j ↦ O.xiLinks (ℓ j)) N = N - 1 := by
  have hnot : ∀ i k, i < N → k ≤ N → k ≠ i → k ≠ i + 1 → ℓ i ∉ O.links (v k) :=
    fun i k hi hk h₁ h₂ ↦ O.notMem_links
      (by rw [(hends i hi).1]; exact fun h ↦ h₁ (hinj k hk i (by omega) h))
      (by rw [(hends i hi).2]; exact fun h ↦ h₂ (hinj k hk (i + 1) (by omega) h))
  have hin : ∀ j < N,
      ∑ i ∈ Finset.range j, (O.xiLinks (ℓ j)).count (ℓ i) = if j = 0 then 0 else 1 := by
    intro j hj
    rcases j with _ | j
    · simp
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ ?_]
    · obtain ⟨B, M, A, h⟩ := hord j hj
      have hnd : (M ++ ℓ j :: A).Nodup := ((h ▸ O.nodup_links _).of_append_right).of_cons
      rw [xiLinks, List.count_append, (hends (j + 1) hj).1, (hends (j + 1) hj).2, O.after_eq h,
        O.count_after_eq_zero (hnot j (j + 1 + 1) (by omega) (by omega) (by omega) (by omega)),
        List.count_eq_one_of_mem hnd (by simp)]
      simp
    · have hi := Finset.mem_range.mp hi
      rw [xiLinks, List.count_append, (hends (j + 1) hj).1, (hends (j + 1) hj).2,
        O.count_after_eq_zero (hnot i (j + 1) (by omega) (by omega) (by omega) (by omega)),
        O.count_after_eq_zero (hnot i (j + 1 + 1) (by omega) (by omega) (by omega) (by omega))]
      rfl
  rw [crossings, Finset.sum_congr rfl fun j hj ↦ hin j (Finset.mem_range.mp hj)]
  rcases N with _ | N
  · simp
  rw [Finset.sum_range_succ']
  simp

/-- The links of the sign factors at a plaquette with the order `h, v, h', v'`, and the links of
the plaquette that do not occur in them. The corners are `x₀` (lower left), `x₁`, `x₂`, `x₃`, the
links `a` from `x₀` to `x₁`, `b` from `x₁` to `x₂`, `c` from `x₃` to `x₂` and `d` from `x₀` to
`x₃`; the lists `T₀`, `H₁`, `T₁`, `H₂`, `M₃` hold the other links at the corners, in order. -/
theorem plaquette_xiLinks {a b c d : E} {x₀ x₁ x₂ x₃ : V}
    (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
    (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃)
    (h₀₂ : x₀ ≠ x₂) (h₁₃ : x₁ ≠ x₃) {T₀ H₁ T₁ H₂ M₃ : List E}
    (h₀ : O.links x₀ = a :: d :: T₀) (h₁ : O.links x₁ = H₁ ++ b :: a :: T₁)
    (h₂ : O.links x₂ = H₂ ++ [c, b]) (h₃ : O.links x₃ = c :: (M₃ ++ [d])) :
    (O.xiLinks a = d :: T₀ ++ T₁ ∧ O.xiLinks b = a :: T₁ ∧ O.xiLinks c = M₃ ++ [d, b] ∧
      O.xiLinks d = T₀) ∧
    (a ∉ T₀ ∧ b ∉ T₀ ∧ c ∉ T₀ ∧ d ∉ T₀) ∧ (a ∉ T₁ ∧ b ∉ T₁ ∧ c ∉ T₁ ∧ d ∉ T₁) ∧
    (a ∉ M₃ ∧ b ∉ M₃ ∧ d ∉ M₃) ∧ (a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c ≠ a ∧ c ≠ d) := by
  have h₀₁ : x₀ ≠ x₁ := ha.1 ▸ ha.2 ▸ O.src_ne_dst a
  have h₁₂ : x₁ ≠ x₂ := hb.1 ▸ hb.2 ▸ O.src_ne_dst b
  have h₃₂ : x₃ ≠ x₂ := hc.1 ▸ hc.2 ▸ O.src_ne_dst c
  have h₀₃ : x₀ ≠ x₃ := hd.1 ▸ hd.2 ▸ O.src_ne_dst d
  have ha₃ : a ∉ O.links x₃ := O.notMem_links (by rw [ha.1]; exact h₀₃.symm)
    (by rw [ha.2]; exact h₁₃.symm)
  have hb₀ : b ∉ O.links x₀ := O.notMem_links (by rw [hb.1]; exact h₀₁) (by rw [hb.2]; exact h₀₂)
  have hb₃ : b ∉ O.links x₃ := O.notMem_links (by rw [hb.1]; exact h₁₃.symm)
    (by rw [hb.2]; exact h₃₂)
  have hc₀ : c ∉ O.links x₀ := O.notMem_links (by rw [hc.1]; exact h₀₃) (by rw [hc.2]; exact h₀₂)
  have hc₁ : c ∉ O.links x₁ := O.notMem_links (by rw [hc.1]; exact h₁₃)
    (by rw [hc.2]; exact h₁₂)
  have hd₁ : d ∉ O.links x₁ := O.notMem_links (by rw [hd.1]; exact h₀₁.symm)
    (by rw [hd.2]; exact h₁₃)
  have nd₀ := O.nodup_links x₀
  have nd₁ := O.nodup_links x₁
  have nd₃ := O.nodup_links x₃
  rw [h₀] at nd₀ hb₀ hc₀
  rw [h₁] at nd₁ hc₁ hd₁
  rw [h₃] at nd₃ ha₃ hb₃
  have nd₁' := nd₁.of_append_right
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or, List.nodup_append,
    List.nodup_nil, List.not_mem_nil] at nd₀ nd₁' nd₃ hb₀ hc₀ hc₁ hd₁ ha₃ hb₃
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [xiLinks, ha.1, ha.2, O.after_eq (B := []) (by rw [h₀]; rfl),
      O.after_eq (B := H₁ ++ [b]) (A := T₁) (by rw [h₁]; simp)]
  · rw [xiLinks, hb.1, hb.2, O.after_eq h₁, O.after_eq (B := H₂ ++ [c]) (A := [])
      (by rw [h₂]; simp), List.append_nil]
  · rw [xiLinks, hc.1, hc.2, O.after_eq (B := []) (by rw [h₃]; rfl), O.after_eq h₂]
    simp
  · rw [xiLinks, hd.1, hd.2, O.after_eq (B := [a]) (by rw [h₀]; rfl),
      O.after_eq (B := c :: M₃) (A := []) (by rw [h₃]; simp), List.append_nil]
  · exact ⟨⟨nd₀.1.2, hb₀.2.2, hc₀.2.2, nd₀.2.1⟩, ⟨nd₁'.2.1, nd₁'.1.2, hc₁.2.2.2, hd₁.2.2.2⟩,
      ⟨ha₃.2.1, hb₃.2.1, fun h ↦ nd₃.2.2.2 d h d (Or.inl rfl) rfl⟩,
      ⟨Ne.symm nd₁'.1.1, nd₀.1.1, hb₀.2.1, hc₀.1, hc₀.2.1⟩⟩

end LinkOrder

namespace Setup

open Matrix

variable {Λ : Lattice V E} {O : LinkOrder Λ} {R : Type*} [Ring R] [Algebra ℂ R]
  (S : Setup O R)

/-- `1 - 2 f f†` commutes with the Majorana modes of type I. -/
theorem commute_linkF_c (r : E) (x : V) : Commute (S.linkF r) (S.c x) := by
  rw [linkF_eq]
  exact ((commute_mul_of_anticomm (S.c_anticomm_ζ x _ r (O.src_mem r))
    (S.c_anticomm_ζ x _ r (O.dst_mem r))).smul_right _).symm

/-- `1 - 2 f f†` commutes with an element that anticommutes with the Majorana modes. -/
theorem commute_linkF_of_anticomm {w : R} (hw : S.AnticommutesWithModes w) (r : E) :
    Commute (S.linkF r) w := by
  rw [linkF_eq]
  exact ((commute_mul_of_anticomm (hw.2 _ r (O.src_mem r)) (hw.2 _ r (O.dst_mem r))).smul_right
    _).symm

/-- `1 - 2 f f†` commutes with an element that commutes with the Majorana modes. -/
theorem commute_linkF_of_commutesWithModes {w : R} (hw : S.CommutesWithModes w) (r : E) :
    Commute (S.linkF r) w := by
  rw [linkF_eq]
  exact ((hw.2 _ r (O.src_mem r)).mul_right (hw.2 _ r (O.dst_mem r))).symm.smul_left _

/-- `1 - 2 f f†` commutes with the operators `P`. -/
theorem commute_linkF_P (r ℓ : E) : Commute (S.linkF r) (S.P ℓ) := by
  rw [linkF_eq]
  exact ((S.P_ζ ℓ _ r).mul_right (S.P_ζ ℓ _ r)).symm.smul_left _

/-- The fermionic factor `i (1 - 2 f_r f_r†) c_x c_y` of `Urtrans` commutes with the operators that
commute with the Majorana modes. -/
theorem commute_fermionFactor {w : R} (hw : S.CommutesWithModes w) (r : E) (x y : V) :
    Commute (Complex.I • (S.linkF r * S.c x * S.c y)) w :=
  (((S.commute_linkF_of_commutesWithModes hw r).mul_left (hw.1 x).symm).mul_left
    (hw.1 y).symm).smul_left _

/-- The fermionic factor `i (1 - 2 f_r f_r†) c_x c_y` of `Urtrans` commutes with the operators
`P`. -/
theorem commute_fermionFactor_P (r : E) (x y : V) (ℓ : E) :
    Commute (Complex.I • (S.linkF r * S.c x * S.c y)) (S.P ℓ) :=
  (((S.commute_linkF_P r ℓ).mul_left (S.P_c ℓ x).symm).mul_left (S.P_c ℓ y).symm).smul_left _

/-- **The Majorana modes of type I along a path**: for the link `ℓ j` joining `v j` and
`v (j + 1)`, followed backwards when `rev j`,
`∏_{j < N} i F_j c_{x_j} c_{y_j} = i^N (-1)^r (∏_j F_j) c_{v 0} c_{v N}` with `r` the number of
links followed backwards and `F_j = 1 - 2 f_{ℓ_j} f_{ℓ_j}†`. Source: arXiv:1805.05347,
lines 609–615 (the modes of type I cancel in pairs). -/
theorem prod_fermionFactor {N : ℕ} {v : ℕ → V} {ℓ : ℕ → E} {rev : ℕ → Bool}
    (hends : ∀ j < N, Λ.src (ℓ j) = v (if rev j then j + 1 else j) ∧
      Λ.dst (ℓ j) = v (if rev j then j else j + 1)) :
    ((List.range N).map fun j ↦
        Complex.I • (S.linkF (ℓ j) * S.c (Λ.src (ℓ j)) * S.c (Λ.dst (ℓ j)))).prod =
      ((-1 : ℂ) ^ (List.range N).countP rev * Complex.I ^ N) •
        (((List.range N).map fun j ↦ S.linkF (ℓ j)).prod * (S.c (v 0) * S.c (v N))) := by
  have hstep : ∀ j ∈ List.range N,
      Complex.I • (S.linkF (ℓ j) * S.c (Λ.src (ℓ j)) * S.c (Λ.dst (ℓ j))) =
        (if rev j then (-1 : ℂ) else 1) •
          Complex.I • (S.linkF (ℓ j) * S.c (v j) * S.c (v (j + 1))) := by
    intro j hj
    obtain ⟨hs, hd⟩ := hends j (List.mem_range.mp hj)
    cases hr : rev j
    · simp only [hr] at hs hd
      simp [hs, hd]
    · simp only [hr, ↓reduceIte] at hs hd ⊢
      have hne : v (j + 1) ≠ v j := fun h ↦ O.src_ne_dst (ℓ j) (by rw [hs, hd, h])
      rw [hs, hd, mul_assoc, S.c_anticomm_c _ _ hne, mul_neg, smul_neg, ← mul_assoc,
        neg_one_smul]
  rw [List.map_congr_left hstep, list_prod_map_smul, list_prod_map_ite_neg_one,
    meson_fermion_factor (fun j ↦ S.linkF (ℓ j)) (fun j ↦ S.c (v j)) N
      (fun j _ ↦ S.c_mul_self _) fun i _ j _ ↦ S.commute_linkF_c _ _, smul_smul]

/-- `Ω` is the vacuum of the modes of type II: `(1 - 2 f f†) Ω = -Ω` on a product. -/
theorem prod_linkF_mul_vacuum (ℓ : ℕ → E) (N : ℕ) {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    ((List.range N).map fun j ↦ S.linkF (ℓ j)).prod * Ω = (-1 : ℂ) ^ N • Ω :=
  prod_range_mul_vacuum _ N fun _ _ ↦ S.linkF_mul_of_ffDag (hΩ _)

variable [DecidableEq E] [Fintype V]

/-- **`Urtrans` with the links after `ℓ`**: an operator `w` on the link `ℓ` that commutes with
the Majorana modes transforms as `Φ(w) = i ξ_ℓ (1 - 2 f_ℓ f_ℓ†) c_x w c_y`, with `ξ_ℓ` the
product of the operators `P` of `O.xiLinks ℓ`, the links after `ℓ` in the orders at its two ends.
Source: arXiv:1805.05347, `Urtrans`, lines 244–255, and lines 545–551. -/
theorem globalConj_linkOp_after {ℓ : E} {w : R} (hw : IsLinkOp S.P ℓ w)
    (hwm : S.CommutesWithModes w) :
    S.globalConj w = Complex.I • (((O.xiLinks ℓ).map S.P).prod * S.linkF ℓ *
      S.c (Λ.src ℓ) * w * S.c (Λ.dst ℓ)) := by
  obtain ⟨Bx, hx⟩ := O.exists_eq_append_after (O.src_mem ℓ)
  obtain ⟨By, hy⟩ := O.exists_eq_append_after (O.dst_mem ℓ)
  rw [S.globalConj_linkOp hw hwm hx hy, LinkOrder.xiLinks, List.map_append, List.prod_append]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The image of a product of link variables along a path**: for matrices `W j` whose entries
are operators on the links `ℓ j` commuting with the Majorana modes,
`Φ(W_0 ⋯ W_{N-1}) = (-1)^k ξ (W_0 ⋯ W_{N-1}) K` with `ξ` the product of the operators `P` over
the lists `xiLinks (ℓ j)`, `k` the number of times the links of the path occur in the lists of
the later links, and `K = ∏_j i (1 - 2 f_{ℓ_j} f_{ℓ_j}†) c_{x_j} c_{y_j}` for `ℓ j` from `x_j` to
`y_j`. Source: arXiv:1805.05347, `Urtrans`, lines 244–255, and lines 609–615 ("one has to simply
collect all the `ξ_r` operators"). -/
theorem globalConj_mapMatrix_prod {N : ℕ} {ℓ : ℕ → E} {W : ℕ → Matrix n n R}
    (hW : ∀ j < N, ∀ a b, IsLinkOp S.P (ℓ j) (W j a b) ∧ S.CommutesWithModes (W j a b)) :
    (S.globalConj : R →+* R).mapMatrix ((List.range N).map W).prod =
      (-1 : ℂ) ^ crossings ℓ (fun j ↦ O.xiLinks (ℓ j)) N •
        (scalar n (((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod *
          ((List.range N).map W).prod *
          scalar n ((List.range N).map fun j ↦
            Complex.I • (S.linkF (ℓ j) * S.c (Λ.src (ℓ j)) * S.c (Λ.dst (ℓ j)))).prod) := by
  set K : ℕ → R := fun j ↦ Complex.I • (S.linkF (ℓ j) * S.c (Λ.src (ℓ j)) * S.c (Λ.dst (ℓ j)))
    with hK
  have hKW : ∀ i, ∀ j < N, Commute (scalar n (K i)) (W j) := fun i j hj ↦
    commute_scalar_of_forall fun a b ↦ S.commute_fermionFactor (hW j hj a b).2 _ _ _
  have hKP : ∀ i (l : List E),
      Commute (scalar n (K i)) (l.map fun e ↦ scalar n (S.P e)).prod := fun i l ↦
    Commute.list_prod_right _ _ fun x hx ↦ by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      exact (S.commute_fermionFactor_P _ _ _ e).map (scalar n)
  have hstep : ∀ j ∈ List.range N, ((S.globalConj : R →+* R).mapMatrix ∘ W) j =
      ((O.xiLinks (ℓ j)).map fun e ↦ scalar n (S.P e)).prod * W j * scalar n (K j) := by
    intro j hj
    have hj := List.mem_range.mp hj
    have hU : Urtrans (S.globalConj : R →+* R) ((O.xiLinks (ℓ j)).map S.P).prod (S.linkF (ℓ j))
        (S.c (Λ.src (ℓ j))) (S.c (Λ.dst (ℓ j))) (W j) := fun a b ↦
      S.globalConj_linkOp_after (hW j hj a b).1 (hW j hj a b).2
    rw [Function.comp_apply, hU.mapMatrix fun a b ↦ ((hW j hj a b).2.1 _).symm, mul_assoc,
      (hKW j j hj).eq, ← mul_assoc, scalar_list_prod]
  rw [map_list_prod, List.map_map, List.map_congr_left hstep,
    prod_range_mul (fun j ↦ ((O.xiLinks (ℓ j)).map fun e ↦ scalar n (S.P e)).prod * W j)
      (fun j ↦ scalar n (K j)) N fun i j _ hj ↦ (hKP i _).mul_right (hKW i j hj),
    prod_range_prod_map_mul ℓ (fun j ↦ O.xiLinks (ℓ j)) W N
      fun j hj ↦ isLinkOp_scalar fun a b ↦ (hW j hj a b).1,
    ← scalar_list_prod, smul_mul_assoc, map_list_prod (scalar n) ((List.range N).map K),
    List.map_map]
  rfl

/-- **The transformed Wilson loop of a closed path under `𝒰`.** Let `v 0, v 1, …, v N = v 0`
be the vertices of a closed path and `ℓ j` the link joining `v j` and `v (j + 1)`, followed
forwards (from its source `v j` to its target `v (j + 1)`) or, when `rev j`, backwards. Let `W j`
be a matrix whose entries are operators on `ℓ j` commuting with the Majorana modes, such as the
link variable `U_{ℓ_j}` for a link followed forwards and its adjoint for a link followed
backwards. Then, on the vacuum `Ω` of the modes of type II,
`Φ(Tr(W_0 ⋯ W_{N-1})) Ω = (-1)^k (-i)^N (-1)^r ξ Tr(W_0 ⋯ W_{N-1}) Ω`, where `ξ` is the product
of the operators `P` over the lists `xiLinks (ℓ j)` of the links after `ℓ j` at its two ends,
`k = crossings` counts the occurrences of the links of the path in the lists of the later links,
and `r` is the number of links followed backwards. The path need not be simple and no hypothesis
on the boundary of the lattice enters.

The source states this for the plaquette only (`HBtr`); the general Wilson loop is an extension,
in line with the remark of line 304 that Wilson loops transform similarly to the plaquette.
Source: arXiv:1805.05347, `Urtrans` (lines 244–255), `HBtr` (lines 294–302), line 304, and
appendix B, lines 591–615. -/
theorem globalConj_wilsonLoop {N : ℕ} {v : ℕ → V} {ℓ : ℕ → E} {rev : ℕ → Bool}
    (hends : ∀ j < N, Λ.src (ℓ j) = v (if rev j then j + 1 else j) ∧
      Λ.dst (ℓ j) = v (if rev j then j else j + 1)) (hclosed : v N = v 0)
    {W : ℕ → Matrix n n R}
    (hW : ∀ j < N, ∀ a b, IsLinkOp S.P (ℓ j) (W j a b) ∧ S.CommutesWithModes (W j a b))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (trace ((List.range N).map W).prod) * Ω =
      ((-1 : ℂ) ^ crossings ℓ (fun j ↦ O.xiLinks (ℓ j)) N * (-Complex.I) ^ N *
        (-1) ^ (List.range N).countP rev) •
        ((((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod *
          trace ((List.range N).map W).prod * Ω) := by
  change (S.globalConj : R →+* R) _ * Ω = _
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, S.globalConj_mapMatrix_prod hW,
    trace_smul, trace_scalar_mul_mul_scalar, S.prod_fermionFactor hends, hclosed,
    S.c_mul_self, mul_one]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    S.prod_linkF_mul_vacuum ℓ N hΩ]
  rw [neg_pow Complex.I]
  congr 1
  ring

/-- **The transformed string of an open path under `𝒰`.** For a path through the vertices
`v 0 = x, v 1, …, v N = y` as in `LGT.FermionElimination.Setup.globalConj_wilsonLoop`, and
fermions `ψ†_x`, `ψ_y` (anticommuting with the Majorana modes and commuting with the operators
`P`), on the vacuum `Ω` of the modes of type II
`Φ(ψ_x† W_0 ⋯ W_{N-1} ψ_y) Ω = (-1)^k (-i)^N (-1)^r ξ η_x† W_0 ⋯ W_{N-1} η_y Ω`, with
`η_x† = ψ_x† c_x`, `η_y = c_y ψ_y` (`etadef`), `ξ` the product of the operators `P` over the lists
`xiLinks (ℓ j)`, `k = crossings` and `r` the number of links followed backwards.

The source states this for the horizontal meson only (`mestr`); the general string is an
extension. Source: arXiv:1805.05347, `Urtrans` (lines 244–255), `etadef` (line 267), `mes0` and
`mestr` (lines 303–316). -/
theorem globalConj_string {N : ℕ} {v : ℕ → V} {ℓ : ℕ → E} {rev : ℕ → Bool}
    (hends : ∀ j < N, Λ.src (ℓ j) = v (if rev j then j + 1 else j) ∧
      Λ.dst (ℓ j) = v (if rev j then j else j + 1))
    {W : ℕ → Matrix n n R}
    (hW : ∀ j < N, ∀ a b, IsLinkOp S.P (ℓ j) (W j a b) ∧ S.CommutesWithModes (W j a b))
    {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map W).prod *ᵥ ψ)) * Ω =
      ((-1 : ℂ) ^ crossings ℓ (fun j ↦ O.xiLinks (ℓ j)) N * (-Complex.I) ^ N *
        (-1) ^ (List.range N).countP rev) •
        ((((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod *
          ((fun m ↦ ψd m * S.c (v 0)) ⬝ᵥ
            (((List.range N).map W).prod *ᵥ fun m ↦ S.c (v N) * ψ m)) * Ω) := by
  classical
  set X := ((List.range N).map W).prod with hX
  set ξ := (((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod with hξ
  set Fp := ((List.range N).map fun j ↦ S.linkF (ℓ j)).prod with hFp
  have hfix : ∀ m, S.globalConj (ψd m) = ψd m ∧ S.globalConj (ψ m) = ψ m := fun m ↦
    ⟨S.globalConj_apply_of_anticomm (hψ m).1 fun ℓ ↦ ((hψ m).2.2 ℓ).1,
      S.globalConj_apply_of_anticomm (hψ m).2.1 fun ℓ ↦ ((hψ m).2.2 ℓ).2⟩
  change (S.globalConj : R →+* R) _ * Ω = _
  rw [RingHom.map_dotProduct]
  have h1 : (S.globalConj : R →+* R) ∘ ψd = ψd := funext fun m ↦ (hfix m).1
  have h2 : (S.globalConj : R →+* R) ∘ (X *ᵥ ψ) = (S.globalConj : R →+* R).mapMatrix X *ᵥ ψ :=
    funext fun i ↦ by
      rw [Function.comp_apply, RingHom.map_mulVec, RingHom.mapMatrix_apply]
      congr
      exact funext fun m ↦ (hfix m).2
  rw [h1, h2, S.globalConj_mapMatrix_prod hW, S.prod_fermionFactor hends]
  simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    mul_scalar_apply, Matrix.smul_apply, scalar_mul_apply]
  have hFc : ∀ x, Commute Fp (S.c x) := fun x ↦
    Commute.list_prod_left _ _ fun y hy ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact S.commute_linkF_c _ x
  have hFψ : ∀ m, Commute Fp (ψ m) := fun m ↦
    Commute.list_prod_left _ _ fun y hy ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact S.commute_linkF_of_anticomm (hψ m).2.1 _
  have hcX : ∀ a b, Commute (S.c (v 0)) (X a b) := Commute.of_scalar <|
    Commute.list_prod_right _ _ fun y hy ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact commute_scalar_of_forall fun a b ↦
        ((hW i (List.mem_range.mp hi) a b).2.1 _).symm
  have hψξ : ∀ m, Commute (ψd m) ξ := fun m ↦
    Commute.list_prod_right _ _ fun y hy ↦ by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
      exact ((hψ m).2.2 e).1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have key := meson_term (hψξ m) (hcX m i) (hFc (v 0)) (hFc (v N)) (hFψ i)
    (S.prod_linkF_mul_vacuum ℓ N hΩ)
  calc ψd m * ((-1 : ℂ) ^ crossings ℓ (fun j ↦ O.xiLinks (ℓ j)) N • (ξ * X m i *
        ((-1 : ℂ) ^ (List.range N).countP rev * Complex.I ^ N) • (Fp * (S.c (v 0) *
          S.c (v N)))) * ψ i) * Ω
      = ((-1 : ℂ) ^ crossings ℓ (fun j ↦ O.xiLinks (ℓ j)) N *
          ((-1 : ℂ) ^ (List.range N).countP rev * Complex.I ^ N)) •
          (ψd m * (ξ * X m i * (Fp * (S.c (v 0) * S.c (v N)))) * ψ i * Ω) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    _ = _ := by
        rw [key, smul_smul, neg_pow Complex.I, mul_assoc ξ]
        congr 1
        ring

/-- **The transformed string whose outgoing link precedes its incoming link.** For a string of
`N ≥ 1` links `ℓ j` from `v j` to `v (j + 1)` through distinct vertices, with the outgoing link
`ℓ (j + 1)` before the incoming link `ℓ j` in the order at every inner vertex,
`Φ(ψ_x† W_0 ⋯ W_{N-1} ψ_y) Ω = -i^N ξ η_x† W_0 ⋯ W_{N-1} η_y Ω`, with `ξ` the product of the
operators `P` over the lists `xiLinks (ℓ j)`. For the order `h, v, h', v'` this covers the
horizontal meson `mestr` (strings to the right) and the vertical strings upwards, at the boundary
included. Source: arXiv:1805.05347, `mes0` and `mestr`, lines 303–316; the strings other than the
horizontal ones in the bulk are an extension of the source. -/
theorem globalConj_string_of_order {N : ℕ} (hN : N ≠ 0) {v : ℕ → V} {ℓ : ℕ → E}
    (hends : ∀ j < N, Λ.src (ℓ j) = v j ∧ Λ.dst (ℓ j) = v (j + 1))
    (hinj : ∀ i ≤ N, ∀ j ≤ N, v i = v j → i = j)
    (hord : ∀ j, j + 1 < N → ∃ B M A, O.links (v (j + 1)) = B ++ ℓ (j + 1) :: (M ++ ℓ j :: A))
    {W : ℕ → Matrix n n R}
    (hW : ∀ j < N, ∀ a b, IsLinkOp S.P (ℓ j) (W j a b) ∧ S.CommutesWithModes (W j a b))
    {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map W).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ N)) • ((((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod *
        ((fun m ↦ ψd m * S.c (v 0)) ⬝ᵥ
          (((List.range N).map W).prod *ᵥ fun m ↦ S.c (v N) * ψ m)) * Ω) := by
  rw [S.globalConj_string (rev := fun _ ↦ false) (fun j hj ↦ by simpa using hends j hj) hW hψ hΩ,
    O.crossings_xiLinks_of_order hends hinj hord, neg_one_pow_pred_mul_neg_I_pow hN]
  simp

omit [DecidableEq E] [DecidableEq n] in
/-- **The transformed plaquette operator at every plaquette**, `HBtr`, for the order
`h, v, h', v'` with links possibly missing at the boundary. The plaquette has corners `x₀` (lower
left), `x₁`, `x₂`, `x₃` and links `a` from `x₀` to `x₁`, `b` from `x₁` to `x₂`, `c` from `x₃` to
`x₂` and `d` from `x₀` to `x₃`. The orders are `a, d, T₀` at `x₀` (`T₀` the left and lower links
that exist), `H₁, b, a, T₁` at `x₁`, `H₂, c, b` at `x₂` and `c, M₃, d` at `x₃` (`M₃` the upper and
left links that exist). Then `Φ(Tr(U_a U_b W_c W_d)) Ω = ξ_p Tr(U_a U_b W_c W_d) Ω` with
`ξ_p = P_a P_b ∏_{M₃} P`, for `W` the adjoint link variables (`W_ℓ = U_ℓ†` in the source). In the
bulk `M₃ = [e, f]` and this is the `ξ_p` of Fig. 2d; at the left and upper boundary the missing
links drop out. The source treats the bulk only. Source: arXiv:1805.05347, `HBtr`,
lines 294–301, Fig. 2d, and lines 591–615. -/
theorem globalConj_plaquette_of_order {a b c d : E} {x₀ x₁ x₂ x₃ : V}
    (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
    (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃)
    (h₀₂ : x₀ ≠ x₂) (h₁₃ : x₁ ≠ x₃) {T₀ H₁ T₁ H₂ M₃ : List E}
    (h₀ : O.links x₀ = a :: d :: T₀) (h₁ : O.links x₁ = H₁ ++ b :: a :: T₁)
    (h₂ : O.links x₂ = H₂ ++ [c, b]) (h₃ : O.links x₃ = c :: (M₃ ++ [d]))
    {U W : E → Matrix n n R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {Ω : R}
    (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace (U a * U b * W c * W d)) * Ω =
      S.P a * S.P b * (M₃.map S.P).prod * trace (U a * U b * W c * W d) * Ω := by
  classical
  obtain ⟨⟨xa, xb, xc, xd⟩, ⟨a0, b0, c0, -⟩, ⟨a1, -, -, -⟩, ⟨aM, bM, -⟩, ⟨hab, had, hbd, -, -⟩⟩ :=
    O.plaquette_xiLinks ha hb hc hd h₀₂ h₁₃ h₀ h₁ h₂ h₃
  have hprod : ((List.range 4).map fun j ↦ [U a, U b, W c, W d].getD j 0).prod =
      U a * U b * W c * W d := by
    simp [List.range_succ, mul_assoc]
  rw [← hprod, S.globalConj_wilsonLoop (N := 4) (v := fun j ↦ [x₀, x₁, x₂, x₃].getD j x₀)
    (ℓ := fun j ↦ [a, b, c, d].getD j a) (rev := fun j ↦ decide (2 ≤ j)) ?_ rfl ?_ hΩ]
  · have hcr : crossings (fun j ↦ [a, b, c, d].getD j a)
        (fun j ↦ O.xiLinks ([a, b, c, d].getD j a)) 4 = 2 := by
      simp [crossings, Finset.sum_range_succ, xa, xb, xc, xd, List.count_cons,
        List.count_eq_zero_of_not_mem, a0, b0, c0, a1, aM, bM, Ne.symm hab,
        Ne.symm had, Ne.symm hbd]
    have hξ : (((List.range 4).flatMap fun j ↦ O.xiLinks ([a, b, c, d].getD j a)).map S.P).prod =
        ((a :: b :: M₃).map S.P).prod := by
      refine S.parity.prod_map_eq_of_perm (D := d :: (T₀ ++ T₁)) ?_
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD_cons_zero,
        List.getD_cons_succ, xa, xb, xc, xd]
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    have hr : (List.range 4).countP (fun j ↦ decide (2 ≤ j)) = 2 := by decide
    have hcoef : (-1 : ℂ) ^ 2 * (-Complex.I) ^ 4 * (-1) ^ 2 = 1 := by
      rw [neg_pow Complex.I, Complex.I_pow_four]; norm_num
    rw [hcr, hξ, hr, hcoef, one_smul]
    simp [mul_assoc]
  · intro j hj
    interval_cases j <;> simp [ha, hb, hc, hd]
  · intro j hj i k
    interval_cases j
    exacts [hU a i k, hU b i k, hW c i k, hW d i k]

omit [DecidableEq E] [DecidableEq n] in
/-- **The transformed Hermitian conjugate plaquette operator at every plaquette**, the `h.c.`
part of `HBtr`: under the hypotheses of
`LGT.FermionElimination.Setup.globalConj_plaquette_of_order`, now for `Tr(U_d U_c W_b W_a)` (with
`W = U†` the Hermitian conjugate of `Tr(U_a U_b U_c† U_d†)`), the sign factor is again
`ξ_p = P_a P_b ∏_{M₃} P`. Notation as there: The plaquette has corners `x₀` (lower
left), `x₁`, `x₂`, `x₃` and links `a` from `x₀` to `x₁`, `b` from `x₁` to `x₂`, `c` from `x₃` to
`x₂` and `d` from `x₀` to `x₃`. The orders are `a, d, T₀` at `x₀` (`T₀` the left and lower links
that exist), `H₁, b, a, T₁` at `x₁`, `H₂, c, b` at `x₂` and `c, M₃, d` at `x₃` (`M₃` the upper and
left links that exist). Then `Φ(Tr(U_a U_b W_c W_d)) Ω = ξ_p Tr(U_a U_b W_c W_d) Ω` with
`ξ_p = P_a P_b ∏_{M₃} P`, for `W` the adjoint link variables (`W_ℓ = U_ℓ†` in the source). In the
bulk `M₃ = [e, f]` and this is the `ξ_p` of Fig. 2d; at the left and upper boundary the missing
links drop out. The source treats the bulk only. Source: arXiv:1805.05347, `HBtr`,
lines 294–301, Fig. 2d, and lines 591–615. -/
theorem globalConj_plaquette_adjoint_of_order {a b c d : E} {x₀ x₁ x₂ x₃ : V}
    (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
    (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃)
    (h₀₂ : x₀ ≠ x₂) (h₁₃ : x₁ ≠ x₃) {T₀ H₁ T₁ H₂ M₃ : List E}
    (h₀ : O.links x₀ = a :: d :: T₀) (h₁ : O.links x₁ = H₁ ++ b :: a :: T₁)
    (h₂ : O.links x₂ = H₂ ++ [c, b]) (h₃ : O.links x₃ = c :: (M₃ ++ [d]))
    {U W : E → Matrix n n R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {Ω : R}
    (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace (U d * U c * W b * W a)) * Ω =
      S.P a * S.P b * (M₃.map S.P).prod * trace (U d * U c * W b * W a) * Ω := by
  classical
  obtain ⟨⟨xa, xb, xc, xd⟩, ⟨-, b0, c0, d0⟩, ⟨-, b1, c1, d1⟩, ⟨-, -, dM⟩,
    ⟨-, had, hbd, hca, hcd⟩⟩ :=
    O.plaquette_xiLinks ha hb hc hd h₀₂ h₁₃ h₀ h₁ h₂ h₃
  have hprod : ((List.range 4).map fun j ↦ [U d, U c, W b, W a].getD j 0).prod =
      U d * U c * W b * W a := by
    simp [List.range_succ, mul_assoc]
  rw [← hprod, S.globalConj_wilsonLoop (N := 4) (v := fun j ↦ [x₀, x₃, x₂, x₁].getD j x₀)
    (ℓ := fun j ↦ [d, c, b, a].getD j d) (rev := fun j ↦ decide (2 ≤ j)) ?_ rfl ?_ hΩ]
  · have hcr : crossings (fun j ↦ [d, c, b, a].getD j d)
        (fun j ↦ O.xiLinks ([d, c, b, a].getD j d)) 4 = 2 := by
      simp [crossings, Finset.sum_range_succ, xa, xb, xc, xd, List.count_cons,
        List.count_eq_zero_of_not_mem, b0, c0, d0, b1, c1, d1, dM, had, hbd,
        Ne.symm hbd, Ne.symm hca, Ne.symm hcd]
    have hξ : (((List.range 4).flatMap fun j ↦ O.xiLinks ([d, c, b, a].getD j d)).map S.P).prod =
        ((a :: b :: M₃).map S.P).prod := by
      refine S.parity.prod_map_eq_of_perm (D := d :: (T₀ ++ T₁)) ?_
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD_cons_zero,
        List.getD_cons_succ, xa, xb, xc, xd]
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    have hr : (List.range 4).countP (fun j ↦ decide (2 ≤ j)) = 2 := by decide
    have hcoef : (-1 : ℂ) ^ 2 * (-Complex.I) ^ 4 * (-1) ^ 2 = 1 := by
      rw [neg_pow Complex.I, Complex.I_pow_four]; norm_num
    rw [hcr, hξ, hr, hcoef, one_smul]
    simp [mul_assoc]
  · intro j hj
    interval_cases j <;> simp [ha, hb, hc, hd]
  · intro j hj i k
    interval_cases j
    exacts [hU d i k, hU c i k, hW b i k, hW a i k]

end Setup

end Lattice

end FermionElimination

end LGT

end
