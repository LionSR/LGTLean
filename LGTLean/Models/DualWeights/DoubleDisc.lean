/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.DoubleTrace
import LGTLean.Models.DualWeights.NegativeWeight

/-!
# A balanced negative surface in four dimensions

Twenty-six plaquettes glue to a word running twice around two adjacent plaquettes.
The latter, each traversed twice in the opposite direction, restore zero charge
at every link. This gives an order-30 negative weight for both unitary groups,
independent of rank. Replacing one copy of each filling face by a five-face cap
also gives a binary example.
-/

open MeasureTheory

noncomputable section

namespace LGT.DualWeights.DoubleDisc

abbrev Edge := Label × Fin 4
abbrev Word := List (Edge × Bool)
abbrev Step := Face × Edge × Bool

def left : Face := (39, ⟨(0, 1), by decide⟩, false)
def right : Face := (40, ⟨(0, 1), by decide⟩, false)

/-- A circuit of the rectangle of two plaquettes. -/
def circuit : Word :=
  [((42, 0), false), ((39, 1), false), ((39, 0), true),
   ((40, 0), true), ((41, 1), true), ((43, 0), false)]

def start : Face := (9, ⟨(1, 3), by decide⟩, true)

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

def sheet := start :: steps.map Prod.fst
def filling := [left, right, left, right]
def faces := sheet ++ filling

variable {N : ℕ} {E : Type*} [Fintype E] {φ : Edge → E}

/-- Integral of an explicit word list before or after gluing. -/
def moment (N : ℕ) (φ : Edge → E) (s : List Word) : ℂ :=
  ∫ U, (s.map (loop (U ∘ φ))).prod ∂linkMeasure N E

theorem perm (N : ℕ) (φ : Edge → E) {s t : List Word} (h : s.Perm t) :
    moment N φ s = moment N φ t :=
  integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (h.map (loop (U ∘ φ))).prod_eq)

def joins (P : List Step) : List (Word × Edge × Bool) :=
  P.map fun p ↦ (boundary p.1, p.2)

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

theorem moment_faces (hN : 2 ≤ N) (hφ : φ.Injective) :
    moment N φ (faces.map boundary) =
      (N : ℂ)⁻¹ ^ 25 * -(4 / ((N : ℂ) * (N ^ 2 - 1))) := by
  rw [faces, sheet, glue hN hφ _ _ _ _ glues_sheet, terminal hN hφ]
  rfl

/-- Five faces of the cube extending the left filling plaquette along axis 2. -/
def leftCap : Face × List Step :=
  ((48, ⟨(0, 1), by decide⟩, false),
  [((39, ⟨(1, 2), by decide⟩, true), ((48, 1), true)),
    ((40, ⟨(1, 2), by decide⟩, false), ((49, 1), false)),
    ((42, ⟨(0, 2), by decide⟩, true), ((43, 2), false)),
    ((39, ⟨(0, 2), by decide⟩, false), ((39, 2), false))])

/-- Five faces of the cube extending the right filling plaquette along axis 3. -/
def rightCap : Face × List Step :=
  ((67, ⟨(0, 1), by decide⟩, false),
  [((40, ⟨(1, 3), by decide⟩, true), ((67, 1), true)),
    ((41, ⟨(1, 3), by decide⟩, false), ((68, 1), false)),
    ((43, ⟨(0, 3), by decide⟩, true), ((44, 3), false)),
    ((40, ⟨(0, 3), by decide⟩, false), ((40, 3), false))])

def capFaces (c : Face × List Step) := c.1 :: c.2.map Prod.fst

def binary := capFaces leftCap ++ (capFaces rightCap ++ [left, right] ++ sheet)

private theorem cap_left : gluesTo (boundary left)
    (((capFaces rightCap ++ [left, right] ++ sheet).map boundary).flatten.map Prod.fst)
      (boundary leftCap.1) (joins leftCap.2) = true := by decide +kernel

private theorem cap_right : gluesTo (boundary right)
    (((left :: left :: right :: sheet).map boundary).flatten.map Prod.fst)
      (boundary rightCap.1) (joins rightCap.2) = true := by decide +kernel

/-- One copy of each repeated plaquette can be pushed into the two transverse axes.
The weight picks up a factor `N^(-8)`. -/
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
