/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathSteps
import LGTLean.Reduction.FermionElimination.GeneralTerms

/-!
# Elimination of fermionic matter: Wilson loops and strings of lattice paths

`LGTLean.Reduction.FermionElimination.GeneralTerms` computes the image under the conjugation `Φ`
by the transformation `𝒰` of Zohar and Cirac of a Wilson loop `Tr(W_0 ⋯ W_{N-1})` and of a
string `ψ_x† W_0 ⋯ W_{N-1} ψ_y`, for a path given by sequences indexed by `ℕ`: links `ℓ j`,
vertices `v j`, flags `rev j` for the links followed backwards, and matrices `W j`. This file
states these results for the paths `LGT.Lattice.Path` of the lattice and for the Wilson lines
`LGT.GaugeSystem.wilsonLine` of a gauge system, and gives the sign of a string through any
vertices in closed form.

**Paths.** A path `p` gives the sequences through its steps (`LGT.Lattice.Path.steps`): the
`j`-th step follows a link forwards or backwards, `W j` is the link variable `U` or the inverse
link variable `U⁻¹` of that link (`U†` for unitary link variables, as in the source), and the
ordered product of the `W j` is the Wilson line (`LGT.GaugeSystem.wilsonLine_eq_prod_steps`). The
sign factor is the product of the operators `P` over the lists of links after each link of the
path, `((p.linkList.flatMap O.xiLinks).map S.P).prod`, the number `k` of sign changes from
collecting it is `LGT.FermionElimination.listCrossings`, and `r` is the number of steps taken
backwards.

**The fermion elimination and the gauge system.** The transformation lives in an algebra `R`
with Majorana modes and operators `P` (`LGT.FermionElimination.Setup`), and a gauge system is an
algebra of observables with embedded link and matter algebras. The two are joined when the
gauge system takes its observables in `R` and its link variables `U e` and `U⁻¹ e` have entries
that are operators on the link `e` (`P_e U = -U P_e` (`PU`) and commuting with the other `P`)
commuting with the Majorana modes, and its matter multiplets anticommute with the Majorana modes
and commute with the operators `P`. These are the hypotheses of the statements for gauge
systems, which hold for the realization of the source; nothing else relates the two structures.

**The sign of a string.** For a string through distinct vertices, a link of the path occurs in
the list of a later link only at the corner where the path passes from the one to the other.
Hence `k` is the number of corners at which the incoming link comes after the outgoing link in
the order of the links at the corner, whatever the directions of the steps
(`LGT.FermionElimination.LinkOrder.crossings_xiLinks_eq_countP`, for lattice paths
`LGT.FermionElimination.LinkOrder.listCrossings_xiLinks_eq_countP_corners`). The coefficient is
`(-1)^k (-i)^N (-1)^r`. For the order `h, v, h', v'` of the square lattice and links pointing
right and up, a string to the right or up has `k = N - 1` and `r = 0`, coefficient `-i^N`
(`mestr`); a string to the left or down follows every link backwards and has the incoming link
before the outgoing one at every corner, so `k = 0`, `r = N` and the coefficient is `i^N`
(`LGT.FermionElimination.Setup.globalConj_string_of_order`,
`LGT.FermionElimination.Setup.globalConj_reversedString_of_order`). At a corner where
a string turns, the sign changes when it arrives from the left and turns up, arrives from below
and turns right or left, or arrives from above and turns right; it does not change at a turn
down, at a turn after arriving from the right, or at a left turn after arriving from above.

The source states the transformation for the plaquette (`HBtr`) and the horizontal meson
(`mestr`) only, and says that Wilson loops and mesons "transform similarly to the plaquette and
link interactions" (line 304); the statements of this file are extensions of the source.

Source: Zohar and Cirac, arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), `etadef`
(line 267), `HBtr` (lines 294–302), `mes0` and `mestr` (lines 303–316), line 304, and appendix B,
lines 591–615.

## Main definitions

* `LGT.FermionElimination.listCrossings` — the number of times a link of a list occurs in the
  list of a later link.

## Main results

* `LGT.FermionElimination.LinkOrder.crossings_xiLinks_eq_countP` — the general rule for a string
  through distinct vertices: one sign change at every corner whose incoming link comes after its
  outgoing link.
* `LGT.FermionElimination.LinkOrder.crossings_xiLinks_of_order`,
  `LGT.FermionElimination.LinkOrder.crossings_xiLinks_eq_zero_of_reverse_order` — `N - 1` sign
  changes when the outgoing link comes first at every corner, none when the incoming one does.
* `LGT.FermionElimination.Setup.globalConj_string_of_injective` — strings with the sign in closed
  form.
* `LGT.FermionElimination.Setup.globalConj_reversedString`,
  `LGT.FermionElimination.Setup.globalConj_reversedWilsonLoop` — a string or Wilson loop followed
  backwards has the sign factor of the one followed forwards.
* `LGT.FermionElimination.Setup.globalConj_string_of_order`,
  `LGT.FermionElimination.Setup.globalConj_reversedString_of_order` — if the outgoing link
  precedes the incoming one at every inner vertex, the string carries `-i^N` and the string
  followed backwards `i^N`.
* `LGT.FermionElimination.Setup.globalConj_trace_path`,
  `LGT.FermionElimination.Setup.globalConj_string_path` — Wilson loops and strings of lattice
  paths.
* `LGT.FermionElimination.Setup.globalConj_wilsonLoop_path`,
  `LGT.FermionElimination.Setup.globalConj_hopping`,
  `LGT.FermionElimination.Setup.globalConj_hopping_of_injective` — the Wilson loops and hopping
  terms of a gauge system.
-/

noncomputable section

namespace LGT

namespace FermionElimination

section Crossings

variable {ι : Type*} [DecidableEq ι]

/-- **The sign changes from collecting the sign factors along a list of links**: the number of
times a link of the list occurs in the list `L b` of a later link `b`. This is
`LGT.FermionElimination.crossings` for the sequence of the entries of the list
(`LGT.FermionElimination.crossings_getD_eq_listCrossings`). -/
def listCrossings (L : ι → List ι) : List ι → ℕ
  | [] => 0
  | a :: l => (l.flatMap L).count a + listCrossings L l

omit [DecidableEq ι] in
/-- A sum over `Finset.range N` is the sum of the list over `List.range N`. -/
theorem finset_sum_range_eq_list_sum (f : ℕ → ℕ) (N : ℕ) :
    ∑ j ∈ Finset.range N, f j = ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih => simp [Finset.sum_range_succ, ih, List.range_succ]

omit [DecidableEq ι] in
/-- The number of `j < N` with a property, as a sum of zeros and ones. -/
theorem countP_range_eq_sum (q : ℕ → Bool) (N : ℕ) :
    (List.range N).countP q = ∑ j ∈ Finset.range N, if q j then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ, List.countP_singleton]

/-- `crossings` of a sequence of `N + 1` links: the occurrences of the first link in the lists of
the later ones, and the crossings of the shifted sequence. -/
theorem crossings_succ (ℓ : ℕ → ι) (L : ℕ → List ι) (N : ℕ) :
    crossings ℓ L (N + 1) = ∑ j ∈ Finset.range N, (L (j + 1)).count (ℓ 0) +
      crossings (fun j ↦ ℓ (j + 1)) (fun j ↦ L (j + 1)) N := by
  simp only [crossings, Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero,
    Finset.sum_add_distrib]
  rw [add_comm]

/-- **`crossings` of the entries of a list** is `listCrossings`. -/
theorem crossings_getD_eq_listCrossings (L : ι → List ι) (d : ι) : ∀ l : List ι,
    crossings (fun j ↦ l.getD j d) (fun j ↦ L (l.getD j d)) l.length = listCrossings L l
  | [] => by simp [crossings, listCrossings]
  | a :: l => by
    rw [List.length_cons, crossings_succ]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [crossings_getD_eq_listCrossings L d l, listCrossings, List.count_flatMap,
      List.map_eq_map_range_getD l d, finset_sum_range_eq_list_sum]
    rfl

end Crossings

section Lattice

variable {V E : Type*}

namespace LinkOrder

variable {Λ : Lattice V E} (O : LinkOrder Λ) [DecidableEq E]

/-- The links after a link are distinct. -/
theorem nodup_after (x : V) (ℓ : E) : (O.after x ℓ).Nodup :=
  ((List.tail_sublist _).trans (List.dropWhile_sublist _)).nodup (O.nodup_links x)

/-- The occurrences of a link in the list `xiLinks ℓ` of a link joining `v j` and `v (j + 1)` in
either direction: those after `ℓ` at `v j` and those after `ℓ` at `v (j + 1)`. -/
theorem count_xiLinks_of_ends {v : ℕ → V} {ℓ : E} {r : Bool} {j : ℕ}
    (h : Λ.src ℓ = v (if r then j + 1 else j) ∧ Λ.dst ℓ = v (if r then j else j + 1)) (a : E) :
    (O.xiLinks ℓ).count a = (O.after (v j) ℓ).count a + (O.after (v (j + 1)) ℓ).count a := by
  rw [xiLinks, List.count_append, h.1, h.2]
  cases r <;> simp [add_comm]

/-- **The sign changes of a string, at every corner**: if the links `ℓ j` join `v j` and
`v (j + 1)`, each followed forwards or backwards, and the vertices `v 0, …, v N` are distinct,
then the sign factors cross the earlier links once at every inner vertex `v (j + 1)` at which
the incoming link `ℓ j` comes after the outgoing link `ℓ (j + 1)` in the order, and nowhere else.
Source: arXiv:1805.05347, `Urtrans` (lines 244–255) and lines 609–615. -/
theorem crossings_xiLinks_eq_countP {N : ℕ} {v : ℕ → V} {ℓ : ℕ → E} {rev : ℕ → Bool}
    (hends : ∀ j < N, Λ.src (ℓ j) = v (if rev j then j + 1 else j) ∧
      Λ.dst (ℓ j) = v (if rev j then j else j + 1))
    (hinj : ∀ i ≤ N, ∀ j ≤ N, v i = v j → i = j) :
    crossings ℓ (fun j ↦ O.xiLinks (ℓ j)) N =
      (List.range (N - 1)).countP fun j ↦ ℓ j ∈ O.after (v (j + 1)) (ℓ (j + 1)) := by
  -- a link of the path is at its two ends only
  have hnot : ∀ i k, i < N → k ≤ N → k ≠ i → k ≠ i + 1 → ℓ i ∉ O.links (v k) := by
    intro i k hi hk h₁ h₂ hmem
    have hs : Λ.src (ℓ i) = v i ∨ Λ.src (ℓ i) = v (i + 1) := by
      rw [(hends i hi).1]; split_ifs <;> simp
    have hd : Λ.dst (ℓ i) = v i ∨ Λ.dst (ℓ i) = v (i + 1) := by
      rw [(hends i hi).2]; split_ifs <;> simp
    have key : v k = v i ∨ v k = v (i + 1) := by
      rcases (O.mem_links_iff _ _).1 hmem with h | h
      · rw [← h]; exact hs
      · rw [← h]; exact hd
    rcases key with h | h
    exacts [h₁ (hinj k hk i (by omega) h), h₂ (hinj k hk (i + 1) (by omega) h)]
  have hin : ∀ j, j + 1 < N →
      ∑ i ∈ Finset.range (j + 1), (O.xiLinks (ℓ (j + 1))).count (ℓ i) =
        if ℓ j ∈ O.after (v (j + 1)) (ℓ (j + 1)) then 1 else 0 := by
    intro j hj
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ ?_, zero_add,
      O.count_xiLinks_of_ends (hends (j + 1) hj),
      O.count_after_eq_zero (hnot j (j + 1 + 1) (by omega) (by omega) (by omega) (by omega)),
      add_zero]
    · by_cases hm : ℓ j ∈ O.after (v (j + 1)) (ℓ (j + 1))
      · simp [hm, List.count_eq_one_of_mem (O.nodup_after _ _) hm]
      · simp [hm, List.count_eq_zero.2 hm]
    · have hi := Finset.mem_range.mp hi
      rw [O.count_xiLinks_of_ends (hends (j + 1) hj),
        O.count_after_eq_zero (hnot i (j + 1) (by omega) (by omega) (by omega) (by omega)),
        O.count_after_eq_zero (hnot i (j + 1 + 1) (by omega) (by omega) (by omega) (by omega))]
      rfl
  rcases N with _ | N
  · simp [crossings]
  rw [crossings, Finset.sum_range_succ', Finset.sum_range_zero, add_zero, Nat.add_sub_cancel,
    countP_range_eq_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hin j (by have := Finset.mem_range.mp hj; omega)]
  simp

/-- **The sign changes of a string whose outgoing link precedes its incoming link**: for a string
through distinct vertices whose outgoing link `ℓ (j + 1)` comes before the incoming link `ℓ j` in
the order at every inner vertex, the sign factors cross the earlier links `N - 1` times, once at
every inner vertex. For the order `h, v, h', v'` this holds for horizontal strings to the right and
vertical strings upwards, at the boundary included. -/
theorem crossings_xiLinks_of_order {N : ℕ} {v : ℕ → V} {ℓ : ℕ → E} {rev : ℕ → Bool}
    (hends : ∀ j < N, Λ.src (ℓ j) = v (if rev j then j + 1 else j) ∧
      Λ.dst (ℓ j) = v (if rev j then j else j + 1))
    (hinj : ∀ i ≤ N, ∀ j ≤ N, v i = v j → i = j)
    (hord : ∀ j, j + 1 < N → ∃ B M A, O.links (v (j + 1)) = B ++ ℓ (j + 1) :: (M ++ ℓ j :: A)) :
    crossings ℓ (fun j ↦ O.xiLinks (ℓ j)) N = N - 1 := by
  rw [O.crossings_xiLinks_eq_countP hends hinj, List.countP_eq_length.2 fun j hj ↦ ?_,
    List.length_range]
  obtain ⟨B, M, A, h⟩ := hord j (by have := List.mem_range.mp hj; omega)
  rw [O.after_eq h]
  simp

/-- **No sign change when the incoming link comes first**: for a string through distinct
vertices whose incoming link `ℓ j` comes before the outgoing link `ℓ (j + 1)` in the order at
every inner vertex, the sign factors cross no earlier link. For the order `h, v, h', v'` and
links pointing right and up this holds for strings to the left and down. -/
theorem crossings_xiLinks_eq_zero_of_reverse_order {N : ℕ} {v : ℕ → V} {ℓ : ℕ → E}
    {rev : ℕ → Bool}
    (hends : ∀ j < N, Λ.src (ℓ j) = v (if rev j then j + 1 else j) ∧
      Λ.dst (ℓ j) = v (if rev j then j else j + 1))
    (hinj : ∀ i ≤ N, ∀ j ≤ N, v i = v j → i = j)
    (hord : ∀ j, j + 1 < N → ∃ B M A, O.links (v (j + 1)) = B ++ ℓ j :: (M ++ ℓ (j + 1) :: A)) :
    crossings ℓ (fun j ↦ O.xiLinks (ℓ j)) N = 0 := by
  rw [O.crossings_xiLinks_eq_countP hends hinj, List.countP_eq_zero]
  intro j hj
  obtain ⟨B, M, A, h⟩ := hord j (by have := List.mem_range.mp hj; omega)
  have hnd := List.nodup_cons.1 ((h ▸ O.nodup_links _).of_append_right)
  rw [O.after_eq (B := B ++ ℓ j :: M) (A := A) (by rw [h]; simp)]
  simpa using fun hA ↦ hnd.1 (List.mem_append_right _ (List.mem_cons_of_mem _ hA))

/-- **The sign changes of a lattice path through distinct vertices**: the corners of the path
at which the incoming link comes after the outgoing link. The path-indexed form of
`LGT.FermionElimination.LinkOrder.crossings_xiLinks_eq_countP`. -/
theorem listCrossings_xiLinks_eq_countP_corners {x y : V} (p : Λ.Path x y)
    (hinj : ∀ i ≤ p.length, ∀ j ≤ p.length, p.vertexAt i = p.vertexAt j → i = j) :
    listCrossings O.xiLinks p.linkList =
      p.corners.countP fun t ↦ t.1 ∈ O.after t.2.1 t.2.2 := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨d⟩⟩
  · have h1 : p.linkList = [] := by simp [Lattice.Path.linkList, p.steps_eq_nil_of_isEmpty]
    have h2 : p.corners = [] := by
      cases p.corners with
      | nil => rfl
      | cons t _ => exact isEmptyElim t.1
    rw [h1, h2]
    rfl
  rw [← crossings_getD_eq_listCrossings O.xiLinks d, p.length_linkList,
    p.corners_eq_map_range d, List.countP_map]
  simp only [p.linkList_getD _ d false]
  exact O.crossings_xiLinks_eq_countP (p.src_dst_getD_steps (d, false)) hinj

end LinkOrder

namespace Setup

open Matrix

variable {Λ : Lattice V E} {O : LinkOrder Λ} {R : Type*} [Ring R] [Algebra ℂ R]
  (S : Setup O R) [DecidableEq E] [Fintype V] {n : Type*} [Fintype n] [DecidableEq n]

section Sequences

omit [DecidableEq E] [Fintype V] in
/-- The ends of the links of a string followed backwards. -/
private theorem reversed_ends {N : ℕ} {z : ℕ → V} {ℓ : ℕ → E}
    (hends : ∀ j < N, Λ.src (ℓ j) = z j ∧ Λ.dst (ℓ j) = z (j + 1)) (j : ℕ) (hj : j < N) :
    Λ.src (ℓ (N - (j + 1))) = z (N - (if true then j + 1 else j)) ∧
      Λ.dst (ℓ (N - (j + 1))) = z (N - (if true then j else j + 1)) := by
  have h := hends (N - (j + 1)) (by omega)
  rwa [show N - (j + 1) + 1 = N - j by omega] at h

/-- **The transformed string through distinct vertices, with the sign in closed form.** For a
string of links `ℓ j` joining `v j` and `v (j + 1)`, each followed forwards or backwards (when
`rev j`), through distinct vertices `v 0 = x, …, v N = y`,
`Φ(ψ_x† W_0 ⋯ W_{N-1} ψ_y) Ω = (-1)^k (-i)^N (-1)^r ξ η_x† W_0 ⋯ W_{N-1} η_y Ω` with `k` the
number of inner vertices at which the incoming link comes after the outgoing link in the order,
`r` the number of links followed backwards and `ξ` the product of the operators `P` over the
lists `xiLinks (ℓ j)`. The source treats the horizontal meson only (`mestr`); this is an
extension (line 304). Source: arXiv:1805.05347, `Urtrans` (lines 244–255), `etadef` (line 267),
`mes0` and `mestr` (lines 303–316). -/
theorem globalConj_string_of_injective {N : ℕ} {v : ℕ → V} {ℓ : ℕ → E} {rev : ℕ → Bool}
    (hends : ∀ j < N, Λ.src (ℓ j) = v (if rev j then j + 1 else j) ∧
      Λ.dst (ℓ j) = v (if rev j then j else j + 1))
    (hinj : ∀ i ≤ N, ∀ j ≤ N, v i = v j → i = j) {W : ℕ → Matrix n n R}
    (hW : ∀ j < N, ∀ a b, IsLinkOp S.P (ℓ j) (W j a b) ∧ S.CommutesWithModes (W j a b))
    {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map W).prod *ᵥ ψ)) * Ω =
      ((-1 : ℂ) ^ ((List.range (N - 1)).countP fun j ↦ ℓ j ∈ O.after (v (j + 1)) (ℓ (j + 1))) *
        (-Complex.I) ^ N * (-1) ^ (List.range N).countP rev) •
        ((((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod *
          ((fun m ↦ ψd m * S.c (v 0)) ⬝ᵥ
            (((List.range N).map W).prod *ᵥ fun m ↦ S.c (v N) * ψ m)) * Ω) := by
  rw [S.globalConj_string hends hW hψ hΩ, O.crossings_xiLinks_eq_countP hends hinj]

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
  rw [S.globalConj_string (rev := fun _ ↦ false) hends hW hψ hΩ,
    O.crossings_xiLinks_of_order (rev := fun _ ↦ false) hends hinj hord,
    neg_one_pow_pred_mul_neg_I_pow hN]
  simp

omit [DecidableEq E] [Fintype V] in
/-- Reading `f (N - 1), …, f 0` along `List.range N`: the list `(f (N - (j + 1)))_{j < N}` is
`(f j)_{j < N}` reversed. -/
private theorem map_range_sub {α : Type*} (f : ℕ → α) (N : ℕ) :
    (List.range N).map (fun j ↦ f (N - (j + 1))) = (List.range N).reverse.map f :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp [Nat.sub_sub, Nat.add_comm]

omit [Algebra ℂ R] [Fintype V] in
/-- The sign factor of a string read backwards is that of the string. -/
private theorem prod_xiLinks_sub (ℓ : ℕ → E) (N : ℕ) :
    (((List.range N).flatMap fun j ↦ O.xiLinks (ℓ (N - (j + 1)))).map S.P).prod =
      (((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod := by
  refine S.parity.prod_map_eq_of_perm (D := []) ?_
  rw [List.append_nil, List.append_nil, List.flatMap_def, List.flatMap_def,
    map_range_sub fun j ↦ O.xiLinks (ℓ j), ← List.flatMap_def, ← List.flatMap_def]
  exact (List.reverse_perm _).flatMap_right _

/-- The coefficient `(-1)^k (-i)^N (-1)^N = i^N (-1)^k` of `N` links followed backwards. -/
private theorem neg_one_pow_mul_neg_I_pow_mul_neg_one_pow (k N : ℕ) :
    (-1 : ℂ) ^ k * (-Complex.I) ^ N * (-1) ^ N = Complex.I ^ N * (-1) ^ k := by
  rw [mul_assoc, ← mul_pow, mul_neg_one, neg_neg, mul_comm]

/-- **The transformed string followed backwards.** For links `ℓ j` from `z j` to `z (j + 1)`, the
string from `z N` back to `z 0` with matrices `W j` such as the adjoints `U_{ℓ_j}†` satisfies
`Φ(ψ_x† W_{N-1} ⋯ W_0 ψ_y) Ω = i^N (-1)^k ξ η_x† W_{N-1} ⋯ W_0 η_y Ω`, with `ξ` the sign factor
of the string from `z 0` to `z N` and `k` the number of crossings of the reversed sequence of
links. An extension of the source (line 304). Source: arXiv:1805.05347, `etadef` (line 267),
`mes0` and `mestr` (lines 303–316). -/
theorem globalConj_reversedString {N k : ℕ} {z : ℕ → V} {ℓ : ℕ → E}
    (hends : ∀ j < N, Λ.src (ℓ j) = z j ∧ Λ.dst (ℓ j) = z (j + 1))
    (hk : crossings (fun j ↦ ℓ (N - (j + 1))) (fun j ↦ O.xiLinks (ℓ (N - (j + 1)))) N = k)
    {W : ℕ → Matrix n n R}
    (hW : ∀ j < N, ∀ a b, IsLinkOp S.P (ℓ j) (W j a b) ∧ S.CommutesWithModes (W j a b))
    {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).reverse.map W).prod *ᵥ ψ)) * Ω =
      (Complex.I ^ N * (-1) ^ k) •
        ((((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod *
          ((fun m ↦ ψd m * S.c (z N)) ⬝ᵥ
            (((List.range N).reverse.map W).prod *ᵥ fun m ↦ S.c (z 0) * ψ m)) * Ω) := by
  have h := S.globalConj_string (v := fun j ↦ z (N - j)) (rev := fun _ ↦ true)
    (reversed_ends hends) (fun j _ ↦ hW (N - (j + 1)) (by omega)) hψ hΩ
  rwa [hk, S.prod_xiLinks_sub, map_range_sub W, List.countP_true, List.length_range,
    neg_one_pow_mul_neg_I_pow_mul_neg_one_pow, Nat.sub_zero, Nat.sub_self] at h

/-- **The transformed Wilson loop followed backwards**, as in
`LGT.FermionElimination.Setup.globalConj_reversedString` for a closed path. An extension of the
source (line 304). Source: arXiv:1805.05347, `HBtr` (lines 294–302) and lines 591–615. -/
theorem globalConj_reversedWilsonLoop {N k : ℕ} {z : ℕ → V} {ℓ : ℕ → E}
    (hends : ∀ j < N, Λ.src (ℓ j) = z j ∧ Λ.dst (ℓ j) = z (j + 1)) (hclosed : z N = z 0)
    (hk : crossings (fun j ↦ ℓ (N - (j + 1))) (fun j ↦ O.xiLinks (ℓ (N - (j + 1)))) N = k)
    {W : ℕ → Matrix n n R}
    (hW : ∀ j < N, ∀ a b, IsLinkOp S.P (ℓ j) (W j a b) ∧ S.CommutesWithModes (W j a b))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (trace ((List.range N).reverse.map W).prod) * Ω =
      (Complex.I ^ N * (-1) ^ k) •
        ((((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod *
          trace ((List.range N).reverse.map W).prod * Ω) := by
  have h := S.globalConj_wilsonLoop (v := fun j ↦ z (N - j)) (rev := fun _ ↦ true)
    (reversed_ends hends) (by simpa using hclosed.symm) (fun j _ ↦ hW (N - (j + 1)) (by omega)) hΩ
  rwa [hk, S.prod_xiLinks_sub, map_range_sub W, List.countP_true, List.length_range,
    neg_one_pow_mul_neg_I_pow_mul_neg_one_pow] at h

/-- **The transformed string to the left or down**, `i^N`: under the hypotheses of
`LGT.FermionElimination.Setup.globalConj_string_of_order` the string followed backwards, from
`v N` to `v 0`, satisfies `Φ(ψ_x† W_{N-1} ⋯ W_0 ψ_y) Ω = i^N ξ η_x† W_{N-1} ⋯ W_0 η_y Ω`, with
`W j` such as the adjoint `U_{ℓ_j}†`. For the order `h, v, h', v'` and links pointing right and up
these are the strings to the left and down, at the boundary included; their coefficient is the
opposite of the `-i^N` of `mestr`. Source: arXiv:1805.05347, `etadef` (line 267), `mes0` and
`mestr` (lines 303–316); an extension of the source (line 304). -/
theorem globalConj_reversedString_of_order {N : ℕ} {v : ℕ → V} {ℓ : ℕ → E}
    (hends : ∀ j < N, Λ.src (ℓ j) = v j ∧ Λ.dst (ℓ j) = v (j + 1))
    (hinj : ∀ i ≤ N, ∀ j ≤ N, v i = v j → i = j)
    (hord : ∀ j, j + 1 < N → ∃ B M A, O.links (v (j + 1)) = B ++ ℓ (j + 1) :: (M ++ ℓ j :: A))
    {W : ℕ → Matrix n n R}
    (hW : ∀ j < N, ∀ a b, IsLinkOp S.P (ℓ j) (W j a b) ∧ S.CommutesWithModes (W j a b))
    {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).reverse.map W).prod *ᵥ ψ)) * Ω =
      Complex.I ^ N • ((((List.range N).flatMap fun j ↦ O.xiLinks (ℓ j)).map S.P).prod *
        ((fun m ↦ ψd m * S.c (v N)) ⬝ᵥ
          (((List.range N).reverse.map W).prod *ᵥ fun m ↦ S.c (v 0) * ψ m)) * Ω) := by
  have hk := O.crossings_xiLinks_eq_zero_of_reverse_order (v := fun j ↦ v (N - j))
    (rev := fun _ ↦ true) (reversed_ends hends)
    (fun i hi j hj h ↦ by have := hinj _ (Nat.sub_le N i) _ (Nat.sub_le N j) h; omega)
    fun j hj ↦ by
      have h := hord (N - (j + 1 + 1)) (by omega)
      rwa [show N - (j + 1 + 1) + 1 = N - (j + 1) by omega] at h
  rw [S.globalConj_reversedString hends hk hW hψ hΩ, pow_zero, mul_one]

end Sequences

section Paths

variable {G : Type*} [Group G] {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]

omit [Algebra ℂ R] [DecidableEq E] [Fintype V] [Fintype n] [DecidableEq n] in
/-- The steps of a path carry operators on their links when the link variables and their inverses
do. -/
theorem isLinkOp_steps {U Urev : E → Matrix n n R}
    (hU : ∀ e a b, IsLinkOp S.P e (U e a b) ∧ S.CommutesWithModes (U e a b))
    (hUrev : ∀ e a b, IsLinkOp S.P e (Urev e a b) ∧ S.CommutesWithModes (Urev e a b))
    (s : E × Bool) (a b : n) :
    IsLinkOp S.P s.1 ((if s.2 then Urev s.1 else U s.1) a b) ∧
      S.CommutesWithModes ((if s.2 then Urev s.1 else U s.1) a b) := by
  rcases s with ⟨e, _ | _⟩
  exacts [hU e a b, hUrev e a b]

/-- **The transformed Wilson loop of a closed lattice path under `𝒰`.** For a closed path `p` and
families `U`, `Urev` of matrices whose entries are operators on their link commuting with the
Majorana modes, the product `W` of `U e` over the steps along `e` followed forwards and of
`Urev e` over those followed backwards satisfies, on the vacuum `Ω` of the modes of type II,
`Φ(Tr W) Ω = (-1)^k (-i)^N (-1)^r ξ Tr W Ω`, with `ξ` the product of the operators `P` over the
lists `xiLinks` of the links of `p`, `k = listCrossings`, `N` the length and `r` the number of
steps taken backwards. This is `LGT.FermionElimination.Setup.globalConj_wilsonLoop` for lattice
paths. Source: arXiv:1805.05347, `Urtrans` (lines 244–255), `HBtr` (lines 294–302), line 304, and
appendix B, lines 591–615; an extension of the source. -/
theorem globalConj_trace_path {x : V} (p : Λ.Path x x) {U Urev : E → Matrix n n R}
    (hU : ∀ e a b, IsLinkOp S.P e (U e a b) ∧ S.CommutesWithModes (U e a b))
    (hUrev : ∀ e a b, IsLinkOp S.P e (Urev e a b) ∧ S.CommutesWithModes (Urev e a b))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (trace (p.steps.map fun s ↦ if s.2 then Urev s.1 else U s.1).prod) * Ω =
      ((-1 : ℂ) ^ listCrossings O.xiLinks p.linkList * (-Complex.I) ^ p.length *
        (-1) ^ p.backwardCount) •
        (((p.linkList.flatMap O.xiLinks).map S.P).prod *
          trace (p.steps.map fun s ↦ if s.2 then Urev s.1 else U s.1).prod * Ω) := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨d⟩⟩
  · simp [p.steps_eq_nil_of_isEmpty, p.length_eq_zero_of_isEmpty, Lattice.Path.linkList,
      Lattice.Path.backwardCount, listCrossings]
  rw [p.prod_map_steps (d, false), ← crossings_getD_eq_listCrossings O.xiLinks d,
    p.length_linkList, p.flatMap_linkList d, p.backwardCount_eq (d, false)]
  simp only [p.linkList_getD _ d false]
  exact S.globalConj_wilsonLoop (v := p.vertexAt) (p.src_dst_getD_steps (d, false))
    (by simp) (fun j _ ↦ S.isLinkOp_steps hU hUrev _) hΩ

/-- **The transformed string of a lattice path under `𝒰`.** For a path `p` from `x` to `y`,
families `U`, `Urev` as in `LGT.FermionElimination.Setup.globalConj_trace_path` with `W` their
product along `p`, and fermions `ψ†_x`, `ψ_y` anticommuting with the Majorana modes and commuting
with the operators `P`,
`Φ(ψ_x† W ψ_y) Ω = (-1)^k (-i)^N (-1)^r ξ η_x† W η_y Ω` with `η_x† = ψ_x† c_x`, `η_y = c_y ψ_y`
(`etadef`). This is `LGT.FermionElimination.Setup.globalConj_string` for lattice paths. Source:
arXiv:1805.05347, `Urtrans` (lines 244–255), `etadef` (line 267), `mes0` and `mestr`
(lines 303–316); an extension of the source (line 304). -/
theorem globalConj_string_path {x y : V} (p : Λ.Path x y) {U Urev : E → Matrix n n R}
    (hU : ∀ e a b, IsLinkOp S.P e (U e a b) ∧ S.CommutesWithModes (U e a b))
    (hUrev : ∀ e a b, IsLinkOp S.P e (Urev e a b) ∧ S.CommutesWithModes (Urev e a b))
    {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj
        (ψd ⬝ᵥ ((p.steps.map fun s ↦ if s.2 then Urev s.1 else U s.1).prod *ᵥ ψ)) * Ω =
      ((-1 : ℂ) ^ listCrossings O.xiLinks p.linkList * (-Complex.I) ^ p.length *
        (-1) ^ p.backwardCount) •
        (((p.linkList.flatMap O.xiLinks).map S.P).prod *
          ((fun m ↦ ψd m * S.c x) ⬝ᵥ
            ((p.steps.map fun s ↦ if s.2 then Urev s.1 else U s.1).prod *ᵥ
              fun m ↦ S.c y * ψ m)) * Ω) := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨d⟩⟩
  · have hxy : x = y := by
      have h := p.vertexAt_length
      rwa [p.length_eq_zero_of_isEmpty, p.vertexAt_zero] at h
    subst hxy
    have hfix : ∀ m, S.globalConj (ψd m) = ψd m ∧ S.globalConj (ψ m) = ψ m := fun m ↦
      ⟨S.globalConj_apply_of_anticomm (hψ m).1 fun ℓ ↦ ((hψ m).2.2 ℓ).1,
        S.globalConj_apply_of_anticomm (hψ m).2.1 fun ℓ ↦ ((hψ m).2.2 ℓ).2⟩
    simp only [p.steps_eq_nil_of_isEmpty, p.length_eq_zero_of_isEmpty, Lattice.Path.linkList,
      Lattice.Path.backwardCount, List.map_nil, List.prod_nil, one_mulVec, List.flatMap_nil,
      List.countP_nil, listCrossings, pow_zero, mul_one, one_smul, one_mul]
    congr 1
    simp only [dotProduct, map_sum, map_mul, (hfix _).1, (hfix _).2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← mul_assoc (S.c x), S.c_mul_self, one_mul]
  rw [p.prod_map_steps (d, false), ← crossings_getD_eq_listCrossings O.xiLinks d,
    p.length_linkList, p.flatMap_linkList d, p.backwardCount_eq (d, false)]
  simp only [p.linkList_getD _ d false]
  have h := S.globalConj_string (v := p.vertexAt) (p.src_dst_getD_steps (d, false))
    (fun j _ ↦ S.isLinkOp_steps hU hUrev _) hψ hΩ
  rwa [p.vertexAt_zero, p.vertexAt_length] at h

/-- **The transformed string of a lattice path through distinct vertices**: under the
hypotheses of `LGT.FermionElimination.Setup.globalConj_string_path`, if the vertices of `p` are
distinct, `k` is the number of corners of `p` at which the incoming link comes after the
outgoing link in the order. Source: arXiv:1805.05347, `etadef` (line 267), `mes0` and `mestr`
(lines 303–316); an extension of the source (line 304). -/
theorem globalConj_string_path_of_injective {x y : V} (p : Λ.Path x y)
    (hinj : ∀ i ≤ p.length, ∀ j ≤ p.length, p.vertexAt i = p.vertexAt j → i = j)
    {U Urev : E → Matrix n n R}
    (hU : ∀ e a b, IsLinkOp S.P e (U e a b) ∧ S.CommutesWithModes (U e a b))
    (hUrev : ∀ e a b, IsLinkOp S.P e (Urev e a b) ∧ S.CommutesWithModes (Urev e a b))
    {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj
        (ψd ⬝ᵥ ((p.steps.map fun s ↦ if s.2 then Urev s.1 else U s.1).prod *ᵥ ψ)) * Ω =
      ((-1 : ℂ) ^ (p.corners.countP fun t ↦ t.1 ∈ O.after t.2.1 t.2.2) *
        (-Complex.I) ^ p.length * (-1) ^ p.backwardCount) •
        (((p.linkList.flatMap O.xiLinks).map S.P).prod *
          ((fun m ↦ ψd m * S.c x) ⬝ᵥ
            ((p.steps.map fun s ↦ if s.2 then Urev s.1 else U s.1).prod *ᵥ
              fun m ↦ S.c y * ψ m)) * Ω) := by
  rw [S.globalConj_string_path p hU hUrev hψ hΩ,
    O.listCrossings_xiLinks_eq_countP_corners p hinj]

variable (GS : GaugeSystem Λ D AL AM R)

/-- **The transformed Wilson loop of a gauge system under `𝒰`**: if the entries of the link
variables `U e` and of their inverses are operators on the link `e` commuting with the Majorana
modes, then for every closed path `p` of length `N`,
`Φ(Tr W(p)) Ω = (-1)^k (-i)^N (-1)^r ξ Tr W(p) Ω` with `ξ` the product of the operators `P` over
the lists `xiLinks` of the links of `p`, `k = listCrossings` and `r` the number of steps taken
backwards. For the plaquette this is `HBtr`. Source: arXiv:1805.05347, `Urtrans`
(lines 244–255), `HBtr` (lines 294–302), line 304, and appendix B, lines 591–615; an extension
of the source. -/
theorem globalConj_wilsonLoop_path {x : V} (p : Λ.Path x x)
    (hU : ∀ e a b, IsLinkOp S.P e (GS.U e a b) ∧ S.CommutesWithModes (GS.U e a b))
    (hUrev : ∀ e a b, IsLinkOp S.P e (GS.Urev e a b) ∧ S.CommutesWithModes (GS.Urev e a b))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (GS.wilsonLoop p) * Ω =
      ((-1 : ℂ) ^ listCrossings O.xiLinks p.linkList * (-Complex.I) ^ p.length *
        (-1) ^ p.backwardCount) •
        (((p.linkList.flatMap O.xiLinks).map S.P).prod * GS.wilsonLoop p * Ω) := by
  simp only [GaugeSystem.wilsonLoop, GS.wilsonLine_eq_prod_steps]
  exact S.globalConj_trace_path p hU hUrev hΩ

/-- **The transformed hopping term of a gauge system under `𝒰`**: under the hypotheses of
`LGT.FermionElimination.Setup.globalConj_wilsonLoop_path` on the link variables, and if the
creation multiplet at `x` and the annihilation multiplet at `y` anticommute with the Majorana
modes and commute with the operators `P`, then for every path `p` from `x` to `y`,
`Φ(ψ_x† W(p) ψ_y) Ω = (-1)^k (-i)^N (-1)^r ξ η_x† W(p) η_y Ω` with `η_x† = ψ_x† c_x` and
`η_y = c_y ψ_y` (`etadef`). For the horizontal string this is `mestr`. Source:
arXiv:1805.05347, `Urtrans` (lines 244–255), `etadef` (line 267), `mes0` and `mestr`
(lines 303–316); an extension of the source (line 304). -/
theorem globalConj_hopping {x y : V} (p : Λ.Path x y)
    (hU : ∀ e a b, IsLinkOp S.P e (GS.U e a b) ∧ S.CommutesWithModes (GS.U e a b))
    (hUrev : ∀ e a b, IsLinkOp S.P e (GS.Urev e a b) ∧ S.CommutesWithModes (GS.Urev e a b))
    (hψ : ∀ m, S.AnticommutesWithModes (GS.creation x m) ∧
      S.AnticommutesWithModes (GS.annihilation y m) ∧
      ∀ ℓ, Commute (GS.creation x m) (S.P ℓ) ∧ Commute (GS.annihilation y m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (GS.hopping p) * Ω =
      ((-1 : ℂ) ^ listCrossings O.xiLinks p.linkList * (-Complex.I) ^ p.length *
        (-1) ^ p.backwardCount) •
        (((p.linkList.flatMap O.xiLinks).map S.P).prod *
          ((fun m ↦ GS.creation x m * S.c x) ⬝ᵥ
            (GS.wilsonLine p *ᵥ fun m ↦ S.c y * GS.annihilation y m)) * Ω) := by
  simp only [GaugeSystem.hopping, GS.wilsonLine_eq_prod_steps]
  exact S.globalConj_string_path p hU hUrev hψ hΩ

/-- **The transformed hopping term along a path through distinct vertices**: under the
hypotheses of `LGT.FermionElimination.Setup.globalConj_hopping`, if the vertices of `p` are
distinct, the sign `(-1)^k` counts the corners of `p` at which the incoming link comes after the
outgoing link in the order. For the order `h, v, h', v'` and a straight string of length `N` to
the right or up the coefficient is `-i^N` (`mestr`), to the left or down `i^N`. Source:
arXiv:1805.05347, `etadef` (line 267), `mes0` and `mestr` (lines 303–316); an extension of the
source (line 304). -/
theorem globalConj_hopping_of_injective {x y : V} (p : Λ.Path x y)
    (hinj : ∀ i ≤ p.length, ∀ j ≤ p.length, p.vertexAt i = p.vertexAt j → i = j)
    (hU : ∀ e a b, IsLinkOp S.P e (GS.U e a b) ∧ S.CommutesWithModes (GS.U e a b))
    (hUrev : ∀ e a b, IsLinkOp S.P e (GS.Urev e a b) ∧ S.CommutesWithModes (GS.Urev e a b))
    (hψ : ∀ m, S.AnticommutesWithModes (GS.creation x m) ∧
      S.AnticommutesWithModes (GS.annihilation y m) ∧
      ∀ ℓ, Commute (GS.creation x m) (S.P ℓ) ∧ Commute (GS.annihilation y m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (GS.hopping p) * Ω =
      ((-1 : ℂ) ^ (p.corners.countP fun t ↦ t.1 ∈ O.after t.2.1 t.2.2) *
        (-Complex.I) ^ p.length * (-1) ^ p.backwardCount) •
        (((p.linkList.flatMap O.xiLinks).map S.P).prod *
          ((fun m ↦ GS.creation x m * S.c x) ⬝ᵥ
            (GS.wilsonLine p *ᵥ fun m ↦ S.c y * GS.annihilation y m)) * Ω) := by
  rw [S.globalConj_hopping GS p hU hUrev hψ hΩ,
    O.listCrossings_xiLinks_eq_countP_corners p hinj]

end Paths

end Setup

end Lattice

end FermionElimination

end LGT

end
