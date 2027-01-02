/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.DoubleTrace
import LGTLean.Models.DualWeights.NegativeWeight

/-!
# A surface of 30 plaquettes with a negative weight

Setting: link variables in `SU(N)`, `N ≥ 2`, on the box `{0, 1, 2}⁴`, whose sites have the labels
`∑ x_i 3^i < 81`. A plaquette with an orientation (`Face`) has a boundary word of four links, each
with a direction (`boundary`), and `moment N φ s` is the integral of the product of the traces of
a list `s` of words; `φ` is an injective map of the links of the box into those of a lattice.
Integrating a link variable that occurs in one trace and with its inverse in another merges the
two traces into one and gives a factor `1/N` (*gluing* of the two words).

The list `faces` consists of

* `sheet`: `26` plaquettes, given by a first one and `25` `steps`, each a plaquette with the link
  along which it is glued. They glue to a single word that runs twice around a rectangle of two
  adjacent plaquettes `left` and `right` (`circuit`);
* `filling`: these two plaquettes, each twice, with the opposite orientation.

Hence `moment N φ (faces) = N^{-25} ∫∫ tr(ABAB) (tr A⁻¹)² (tr B⁻¹)² = -4 N^{-25} / (N (N² - 1))`.
In a second example, `binary`, one copy of `left` and one of `right` are replaced by the other
five faces of a cube next to it. No plaquette then occurs twice, and the integral is multiplied by
`N^{-8}`. The combinatorics of the gluing is verified by evaluation in the kernel.

## Main definitions

* `LGT.DualWeights.DoubleDisc.moment`, `LGT.DualWeights.DoubleDisc.faces`,
  `LGT.DualWeights.DoubleDisc.binary`

## Main results

* `LGT.DualWeights.DoubleDisc.moment_faces`, `LGT.DualWeights.DoubleDisc.moment_binary`
-/

open MeasureTheory

noncomputable section

namespace LGT.DualWeights.DoubleDisc

/-- A link of the box: the label of its first site and its direction. -/
abbrev Edge := Label × Fin 4
/-- A path, as a list of links with `true` if the link is traversed forwards. -/
abbrev Word := List (Edge × Bool)
/-- A plaquette to be glued, with the link along which it is glued and the direction of this link
in the word obtained before. -/
abbrev Step := Face × Edge × Bool

/-- The first of the two adjacent plaquettes, with the orientation opposite to that of `circuit`.
-/
def left : Face := (39, ⟨(0, 1), by decide⟩, false)
/-- The second of the two adjacent plaquettes, with the orientation opposite to that of `circuit`.
-/
def right : Face := (40, ⟨(0, 1), by decide⟩, false)

/-- The closed path around the rectangle formed by the two adjacent plaquettes. -/
def circuit : Word :=
  [((42, 0), false), ((39, 1), false), ((39, 0), true),
   ((40, 0), true), ((41, 1), true), ((43, 0), false)]

/-- The first plaquette of the gluing. -/
def start : Face := (9, ⟨(1, 3), by decide⟩, true)

/-- The other 25 plaquettes of `sheet`, in the order of the gluing. -/
def steps : List Step :=
  [((12, ⟨(1, 3), by decide⟩, true), ((12, 3), true)),
    ((9, ⟨(0, 1), by decide⟩, true), ((9, 1), true)),
    ((12, ⟨(0, 1), by decide⟩, true), ((12, 0), false)),
    ((9, ⟨(0, 3), by decide⟩, false), ((9, 3), false)),
    ((15, ⟨(0, 3), by decide⟩, true), ((15, 0), false)),
    ((1, ⟨(1, 2), by decide⟩, true), ((10, 1), true)),
    ((36, ⟨(0, 1), by decide⟩, false), ((36, 1), false)),
    ((4, ⟨(2, 3), by decide⟩, false), ((4, 2), true)),
    ((16, ⟨(0, 3), by decide⟩, true), ((16, 3), true)),
    ((13, ⟨(0, 3), by decide⟩, false), ((13, 3), false)),
    ((14, ⟨(1, 3), by decide⟩, false), ((17, 3), true)),
    ((13, ⟨(0, 1), by decide⟩, true), ((14, 1), false)),
    ((1, ⟨(1, 3), by decide⟩, false), ((1, 1), true)),
    ((1, ⟨(2, 3), by decide⟩, true), ((1, 2), false)),
    ((28, ⟨(0, 1), by decide⟩, true), ((28, 1), true)),
    ((31, ⟨(0, 1), by decide⟩, true), ((31, 0), false)),
    ((37, ⟨(0, 1), by decide⟩, false), ((37, 1), false)),
    ((29, ⟨(1, 2), by decide⟩, false), ((29, 1), true)),
    ((30, ⟨(0, 2), by decide⟩, false), ((31, 2), true)),
    ((32, ⟨(1, 2), by decide⟩, false), ((32, 2), false)),
    ((30, ⟨(1, 2), by decide⟩, true), ((30, 2), true)),
    ((28, ⟨(0, 2), by decide⟩, false), ((28, 2), false)),
    ((30, ⟨(0, 1), by decide⟩, true), ((30, 0), false)),
    ((33, ⟨(0, 2), by decide⟩, true), ((33, 2), true)),
    ((34, ⟨(0, 2), by decide⟩, true), ((34, 2), true))]

/-- The 26 plaquettes that glue to a word running twice around `circuit`. -/
def sheet := start :: steps.map Prod.fst
/-- The two adjacent plaquettes, each of them twice. -/
def filling := [left, right, left, right]
/-- The 30 plaquettes of the first example. -/
def faces := sheet ++ filling

variable {N : ℕ} {E : Type*} [Fintype E] {φ : Edge → E}

/-- The integral `∫ ∏_w tr U(w) dU` over `SU(N)` link variables, for a list `s` of words `w` in
the links of the box, with `U(w)` the ordered product along `w`. -/
def moment (N : ℕ) (φ : Edge → E) (s : List Word) : ℂ :=
  ∫ U, (s.map (loop (U ∘ φ))).prod ∂linkMeasure N E

/-- The integral does not depend on the order of the words. -/
theorem perm (N : ℕ) (φ : Edge → E) {s t : List Word} (h : s.Perm t) :
    moment N φ s = moment N φ t :=
  integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (h.map (loop (U ∘ φ))).prod_eq)

/-- The boundary words of the plaquettes of a list of steps, with the links of the gluing. -/
def joins (P : List Step) : List (Word × Edge × Bool) :=
  P.map fun p ↦ (boundary p.1, p.2)

/-- **Gluing a list of plaquettes.** If the boundary of `w` and those of the plaquettes of the
steps `P` glue, in this order, to the word `target`, along links that do not occur in the
remaining plaquettes `R`, then the integral for all plaquettes is `N^{-|P|}` times the integral
for `target` and `R`. -/
theorem glue (hN : 2 ≤ N) (hφ : φ.Injective) (target : Word) (w : Face) (P : List Step)
    (R : List Face) (h : gluesTo target ((R.map boundary).flatten.map Prod.fst)
      (boundary w) (joins P) = true) :
    moment N φ (((w :: P.map Prod.fst) ++ R).map boundary) =
      (N : ℂ)⁻¹ ^ P.length * moment N φ (target :: R.map boundary) := by
  let F (V : Edge → SU N) := ((R.map boundary).map (loop V)).prod
  have hc : Continuous F :=
    continuous_list_prod _ fun x _ ↦ continuous_loop x
  have hu (e : Edge) (he : e ∉ (R.map boundary).flatten.map Prod.fst)
      (V : Edge → SU N) (g : SU N) : F (Function.update V e g) = F V := by
    unfold F
    congr 1
    refine List.map_congr_left fun x hx ↦ loop_update V g ?_
    intro hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact he (List.mem_map_of_mem (List.mem_flatten.mpr ⟨x, hx, hu⟩))
  have hi := integral_glue_with hN hφ target _ _ _ h hc hu
  simpa only [moment, F, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    joins, List.map_map, List.length_map, Function.comp_def, mul_assoc] using hi

private def A (V : Edge → SU N) :=
  (V (42, 0))⁻¹ * (V (39, 1))⁻¹ * (V (39, 0) * V (40, 1))

private def B (V : Edge → SU N) :=
  (V (40, 1))⁻¹ * (V (40, 0) * V (41, 1) * (V (43, 0))⁻¹)

private theorem value_circuit (V : Edge → SU N) :
    value V circuit = A V * B V := by
  simp [value, circuit, A, B, mul_assoc]

private theorem trace_left (V : Edge → SU N) :
    loop V (boundary left) = tr (A V)⁻¹ := by
  rw [A, _root_.mul_inv_rev, tr_mul_comm]
  simp [loop, left, boundary, value, mul_assoc]
  rfl

private theorem trace_right (V : Edge → SU N) :
    loop V (boundary right) = tr (B V)⁻¹ := by
  rw [B, _root_.mul_inv_rev, tr_mul_comm]
  simp [loop, right, boundary, value, mul_assoc]
  rfl

private theorem terminal (hN : 2 ≤ N) (hφ : φ.Injective) :
    moment N φ ((circuit ++ circuit) :: filling.map boundary) =
      -(4 / ((N : ℂ) * (N ^ 2 - 1))) := by
  let F (X Y : SU N) := tr (X * Y * (X * Y)) * tr X⁻¹ ^ 2 * tr Y⁻¹ ^ 2
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    exact ((continuous_tr.comp ((continuous_fst.mul continuous_snd).mul
      (continuous_fst.mul continuous_snd))).mul
      ((continuous_tr.comp continuous_fst.inv).pow 2)).mul
        ((continuous_tr.comp continuous_snd.inv).pow 2)
  have ha : Continuous (A (N := N)) := by unfold A; fun_prop
  have hb : Continuous (B (N := N)) := by unfold B; fun_prop
  refine Eq.trans ?_ (Eq.trans (integral_two_free hφ (39, 0) (40, 0) ha hb ?_ ?_ ?_ hc)
    (integral_double_trace hN))
  · refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only [List.map_cons, List.prod_cons, filling, List.map_nil, List.prod_nil,
      trace_left, trace_right]
    simp only [loop, value_append, value_circuit, F]
    ring
  · intro V
    refine ⟨(V (42, 0))⁻¹ * (V (39, 1))⁻¹, V (40, 1), fun g ↦ ?_⟩
    simp [A, Function.update, mul_assoc]
  · intro V
    refine ⟨(V (40, 1))⁻¹, V (41, 1) * (V (43, 0))⁻¹, fun g ↦ ?_⟩
    simp [B, Function.update, mul_assoc]
  · intro V g
    simp [A, Function.update]

private theorem glues_sheet : gluesTo (circuit ++ circuit)
    ((filling.map boundary).flatten.map Prod.fst) (boundary start) (joins steps) = true := by
  decide +kernel

/-- **The integral for the 30 plaquettes** is `-4 N^{-25} / (N (N² - 1))`, for `N ≥ 2`. -/
theorem moment_faces (hN : 2 ≤ N) (hφ : φ.Injective) :
    moment N φ (faces.map boundary) =
      (N : ℂ)⁻¹ ^ 25 * -(4 / ((N : ℂ) * (N ^ 2 - 1))) := by
  rw [faces, sheet, glue hN hφ _ _ _ _ glues_sheet, terminal hN hφ]
  rfl

/-- The five other faces of the cube over `left` in the direction `2`, as a first plaquette and
four steps that glue to the boundary of `left`. -/
def leftCap : Face × List Step :=
  ((48, ⟨(0, 1), by decide⟩, false),
  [((39, ⟨(1, 2), by decide⟩, true), ((48, 1), true)),
    ((40, ⟨(1, 2), by decide⟩, false), ((49, 1), false)),
    ((42, ⟨(0, 2), by decide⟩, true), ((43, 2), false)),
    ((39, ⟨(0, 2), by decide⟩, false), ((39, 2), false))])

/-- The five other faces of the cube over `right` in the direction `3`, as a first plaquette and
four steps that glue to the boundary of `right`. -/
def rightCap : Face × List Step :=
  ((67, ⟨(0, 1), by decide⟩, false),
  [((40, ⟨(1, 3), by decide⟩, true), ((67, 1), true)),
    ((41, ⟨(1, 3), by decide⟩, false), ((68, 1), false)),
    ((43, ⟨(0, 3), by decide⟩, true), ((44, 3), false)),
    ((40, ⟨(0, 3), by decide⟩, false), ((40, 3), false))])

/-- The plaquettes of a first plaquette with a list of steps. -/
def capFaces (c : Face × List Step) := c.1 :: c.2.map Prod.fst

/-- The 38 plaquettes of the second example: one copy each of `left` and `right` in `faces` is
replaced by five faces of a cube. -/
def binary := capFaces leftCap ++ (capFaces rightCap ++ [left, right] ++ sheet)

private theorem cap_left : gluesTo (boundary left)
    (((capFaces rightCap ++ [left, right] ++ sheet).map boundary).flatten.map Prod.fst)
      (boundary leftCap.1) (joins leftCap.2) = true := by decide +kernel

private theorem cap_right : gluesTo (boundary right)
    (((left :: left :: right :: sheet).map boundary).flatten.map Prod.fst)
      (boundary rightCap.1) (joins rightCap.2) = true := by decide +kernel

/-- **The integral for the 38 plaquettes** of `binary` is `-4 N^{-33} / (N (N² - 1))`, for
`N ≥ 2`. -/
theorem moment_binary (hN : 2 ≤ N) (hφ : φ.Injective) :
    moment N φ (binary.map boundary) =
      (N : ℂ)⁻¹ ^ 33 * -(4 / ((N : ℂ) * (N ^ 2 - 1))) := by
  let U := (capFaces rightCap ++ (left :: left :: right :: sheet)).map boundary
  have h1 : (boundary left :: (capFaces rightCap ++ [left, right] ++ sheet).map boundary).Perm U :=
    by decide +kernel
  have h2 : (boundary right :: (left :: left :: right :: sheet).map boundary).Perm
      (faces.map boundary) := by decide +kernel
  rw [binary, capFaces, glue hN hφ _ _ _ _ cap_left, perm N φ h1]
  unfold U capFaces
  rw [glue hN hφ _ _ _ _ cap_right, perm N φ h2, moment_faces hN hφ]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  rfl

end LGT.DualWeights.DoubleDisc
