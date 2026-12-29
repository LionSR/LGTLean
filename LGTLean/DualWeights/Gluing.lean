/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.SpecialUnitaryHaar
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Gluing traces of words in independent group elements

The group elements `U e`, `e ∈ E`, are independent and distributed with the Haar measure of `SU(N)`.
A word in the letters `U e` and `(U e)⁻¹` is a list of pairs `(e, b)`, with `b = true` for `U e`
and `b = false` for the inverse; this is the convention of `FreeGroup`. The function `loop` is
the trace of the value of a word.

If a letter occurs once in a word `w` and its inverse once in a word `q`, and it occurs nowhere else
in the integrand, then the integral over it replaces `loop w * loop q` by `1/N` times the trace of
the word obtained by joining `w` and `q` along the letter (`integral_merge`). A sequence of such
steps joins a list of words to a single one. The function `glues` checks a sequence by computation,
and `integral_glue` is the resulting identity: if the plaquettes of a list are joined in this way to
the word `c c`, where `c` has a letter which occurs in it only once, then

`∫ ∏_p tr U_p · (tr U_c)^{N-2} = - N^{1 - |list|}`  (`integral_glue_eq`).

The letters of the words belong to a type `α` of labels, with an injection `φ : α → E`. The
combinatorics is carried out on the labels, where the kernel can compute.
-/

open MeasureTheory Finset

namespace LGT.DualWeights

variable {N : ℕ} {E α : Type*}

/-! ### The product measure -/

section Measure

/-- The trace of an element of `SU(N)`. -/
noncomputable def tr (g : SU N) : ℂ := (g : Matrix (Fin N) (Fin N) ℂ).trace

theorem continuous_tr : Continuous (tr : SU N → ℂ) := continuous_subtypeVal.matrix_trace

theorem tr_mul_comm (g h : SU N) : tr (g * h) = tr (h * g) := Matrix.trace_mul_comm _ _

instance : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))

instance : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable [Fintype E]

/-- The product over the links of the normalized Haar measures of `SU(N)`. -/
noncomputable def linkMeasure (N : ℕ) (E : Type*) [Fintype E] : Measure (E → SU N) :=
  Measure.pi fun _ ↦ haar N

instance : IsProbabilityMeasure (linkMeasure N E) := by unfold linkMeasure; infer_instance

instance : (linkMeasure N E).IsMulLeftInvariant := by unfold linkMeasure; infer_instance

theorem integrable_link {F : (E → SU N) → ℂ} (hF : Continuous F) :
    Integrable F (linkMeasure N E) := by
  have : IsFiniteMeasureOnCompacts (linkMeasure N E) := inferInstance
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

variable [DecidableEq E]

/-- The variable `U e` may be integrated first. -/
theorem integral_link {F : (E → SU N) → ℂ} (hF : Continuous F) (e : E) :
    ∫ U, F U ∂linkMeasure N E =
      ∫ U, ∫ g, F (Function.update U e g) ∂haar N ∂linkMeasure N E := by
  have hup : Continuous fun p : (E → SU N) × SU N ↦ F (Function.update p.1 e p.2) :=
    hF.comp (continuous_fst.update e continuous_snd)
  have hmul (U : E → SU N) (g : SU N) :
      Pi.mulSingle e g * U = Function.update U e (g * U e) := by
    funext x
    by_cases hx : x = e
    · subst hx; simp
    · simp [hx]
  have hcm : Continuous fun p : (E → SU N) × SU N ↦ F (Function.update p.1 e (p.2 * p.1 e)) :=
    hF.comp (continuous_fst.update e
      (continuous_snd.mul ((continuous_apply e).comp continuous_fst)))
  calc ∫ U, F U ∂linkMeasure N E
      = ∫ _g : SU N, ∫ U, F U ∂linkMeasure N E ∂haar N := by simp
    _ = ∫ g : SU N, ∫ U, F (Function.update U e (g * U e)) ∂linkMeasure N E ∂haar N := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        change ∫ U, F U ∂linkMeasure N E = _
        rw [← integral_mul_left_eq_self F (Pi.mulSingle e g)]
        simp only [hmul]
    _ = ∫ U, ∫ g, F (Function.update U e (g * U e)) ∂haar N ∂linkMeasure N E := by
        refine (integral_integral_swap ?_).symm
        exact hcm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        exact integral_mul_right_eq_self (fun g ↦ F (Function.update U e g)) (U e)

end Measure

/-! ### Words -/

section Words

/-- The value of a word. -/
def value (V : α → SU N) (w : List (α × Bool)) : SU N :=
  (w.map fun x ↦ cond x.2 (V x.1) (V x.1)⁻¹).prod

/-- The trace of the value of a word. -/
noncomputable def loop (V : α → SU N) (w : List (α × Bool)) : ℂ := tr (value V w)

theorem value_append (V : α → SU N) (v w : List (α × Bool)) :
    value V (v ++ w) = value V v * value V w := by simp [value]

theorem loop_append_comm (V : α → SU N) (v w : List (α × Bool)) :
    loop V (v ++ w) = loop V (w ++ v) := by
  rw [loop, loop, value_append, value_append, tr_mul_comm]

theorem continuous_value (w : List (α × Bool)) :
    Continuous fun V : α → SU N ↦ value V w := by
  unfold value
  refine continuous_list_prod _ fun x _ ↦ ?_
  cases x.2
  · exact (continuous_apply x.1).inv
  · exact continuous_apply x.1

theorem continuous_loop (w : List (α × Bool)) : Continuous fun V : α → SU N ↦ loop V w :=
  continuous_tr.comp (continuous_value w)

variable [DecidableEq α]

theorem value_reduce (V : α → SU N) (w : List (α × Bool)) :
    value V (FreeGroup.reduce w) = value V w := by
  have h := congrArg (FreeGroup.lift V) (FreeGroup.reduce.self (L := w))
  rw [FreeGroup.lift_mk, FreeGroup.lift_mk] at h
  exact h

theorem value_update (V : α → SU N) {e : α} (g : SU N) {w : List (α × Bool)}
    (he : e ∉ w.map Prod.fst) : value (Function.update V e g) w = value V w := by
  unfold value
  congr 1
  refine List.map_congr_left fun x hx ↦ ?_
  have : x.1 ≠ e := fun h ↦ he (h ▸ List.mem_map_of_mem hx)
  simp only [Function.update_of_ne this]

theorem loop_update (V : α → SU N) {e : α} (g : SU N) {w : List (α × Bool)}
    (he : e ∉ w.map Prod.fst) : loop (Function.update V e g) w = loop V w := by
  rw [loop, value_update V g he, loop]

/-- The rest of the cyclic word `w` after its first letter `x`. -/
def cut (x : α × Bool) (w : List (α × Bool)) : List (α × Bool) :=
  w.drop (w.idxOf x + 1) ++ w.take (w.idxOf x)

theorem loop_cut (V : α → SU N) {x : α × Bool} {w : List (α × Bool)} (hx : x ∈ w) :
    loop V (x :: cut x w) = loop V w := by
  have hi : w.idxOf x < w.length := List.idxOf_lt_length_iff.mpr hx
  have h : w = w.take (w.idxOf x) ++ (x :: w.drop (w.idxOf x + 1)) := by
    conv_lhs => rw [← List.take_append_drop (w.idxOf x) w, List.drop_eq_getElem_cons hi,
      List.getElem_idxOf]
  conv_rhs => rw [h, loop_append_comm]
  rfl

end Words

/-! ### Gluing two words -/

section Gluing

variable [Fintype E] [DecidableEq α] {φ : α → E}

theorem integral_merge_aux (hN : 2 ≤ N) (hφ : φ.Injective) (e : α) {A B : List (α × Bool)}
    (hA : e ∉ A.map Prod.fst) (hB : e ∉ B.map Prod.fst) {G : (α → SU N) → ℂ} (hG : Continuous G)
    (hGe : ∀ V g, G (Function.update V e g) = G V) :
    ∫ U, loop (U ∘ φ) ((e, true) :: A) * loop (U ∘ φ) ((e, false) :: B) * G (U ∘ φ)
        ∂linkMeasure N E =
      (N : ℂ)⁻¹ * ∫ U, loop (U ∘ φ) (A ++ B) * G (U ∘ φ) ∂linkMeasure N E := by
  classical
  have hc : Continuous fun U : E → SU N ↦ U ∘ φ :=
    continuous_pi fun a ↦ continuous_apply (φ a)
  have hF : Continuous fun U : E → SU N ↦
      loop (U ∘ φ) ((e, true) :: A) * loop (U ∘ φ) ((e, false) :: B) * G (U ∘ φ) :=
    (((continuous_loop _).comp hc).mul ((continuous_loop _).comp hc)).mul (hG.comp hc)
  rw [integral_link hF (φ e), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change ∫ g, loop (Function.update U (φ e) g ∘ φ) ((e, true) :: A) *
    loop (Function.update U (φ e) g ∘ φ) ((e, false) :: B) *
      G (Function.update U (φ e) g ∘ φ) ∂haar N = _
  simp only [Function.update_comp_eq_of_injective U hφ, hGe, integral_mul_const]
  have h1 (g : SU N) : loop (Function.update (U ∘ φ) e g) ((e, true) :: A) =
      tr (g * value (U ∘ φ) A) := by
    rw [← value_update (U ∘ φ) g hA]; simp [loop, value]
  have h2 (g : SU N) : loop (Function.update (U ∘ φ) e g) ((e, false) :: B) =
      tr (g⁻¹ * value (U ∘ φ) B) := by
    rw [← value_update (U ∘ φ) g hB]; simp [loop, value]
  simp only [h1, h2]
  have h3 := integral_trace_mul_trace_inv hN (value (U ∘ φ) A : Matrix (Fin N) (Fin N) ℂ)
    (value (U ∘ φ) B : Matrix (Fin N) (Fin N) ℂ)
  rw [loop, value_append, ← mul_assoc]
  exact congrArg (· * G (U ∘ φ)) h3

/-- **Gluing.** The integral over a variable which occurs once in one word and once, with the other
sign, in a second word joins the two words. -/
theorem integral_merge (hN : 2 ≤ N) (hφ : φ.Injective) (x : α × Bool) {A B : List (α × Bool)}
    (hA : x.1 ∉ A.map Prod.fst) (hB : x.1 ∉ B.map Prod.fst) {G : (α → SU N) → ℂ}
    (hG : Continuous G) (hGe : ∀ V g, G (Function.update V x.1 g) = G V) :
    ∫ U, loop (U ∘ φ) (x :: A) * loop (U ∘ φ) ((x.1, !x.2) :: B) * G (U ∘ φ)
        ∂linkMeasure N E =
      (N : ℂ)⁻¹ * ∫ U, loop (U ∘ φ) (A ++ B) * G (U ∘ φ) ∂linkMeasure N E := by
  obtain ⟨e, s⟩ := x
  cases s
  · simp only [loop_append_comm _ A B, mul_comm (loop _ ((e, false) :: A))]
    exact integral_merge_aux hN hφ e hB hA hG hGe
  · exact integral_merge_aux hN hφ e hA hB hG hGe

/-- Check a sequence of gluings ending at the word `target`. Each merged link must
occur once in each of the two words with opposite signs, and neither in the
remaining words nor among the links used by an external integrand. -/
def gluesTo (target : List (α × Bool)) (keep : List α) :
    List (α × Bool) → List (List (α × Bool) × (α × Bool)) → Bool
  | w, [] => w = target
  | w, (q, x) :: P =>
      x ∈ w && (x.1, !x.2) ∈ q && x.1 ∉ (cut x w).map Prod.fst &&
        x.1 ∉ (cut (x.1, !x.2) q).map Prod.fst && P.all (fun p ↦ x.1 ∉ p.1.map Prod.fst) &&
        x.1 ∉ keep && gluesTo target keep (FreeGroup.reduce (cut x w ++ cut (x.1, !x.2) q)) P

/-- The original check for a disc whose boundary traverses the same curve twice. -/
def glues (c : List (α × Bool)) := gluesTo (c ++ c) (c.map Prod.fst)

/-- Checked gluing with an arbitrary continuous integrand on the protected links. -/
theorem integral_glue_with (hN : 2 ≤ N) (hφ : φ.Injective) (target : List (α × Bool))
    (keep : List α) (P : List (List (α × Bool) × (α × Bool))) (w : List (α × Bool))
    (h : gluesTo target keep w P = true) {F : (α → SU N) → ℂ} (hF : Continuous F)
    (hu : ∀ e, e ∉ keep → ∀ V g, F (Function.update V e g) = F V) :
    ∫ U, loop (U ∘ φ) w * ((P.map fun p ↦ loop (U ∘ φ) p.1).prod * F (U ∘ φ))
        ∂linkMeasure N E =
      (N : ℂ)⁻¹ ^ P.length *
        ∫ U, loop (U ∘ φ) target * F (U ∘ φ) ∂linkMeasure N E := by
  induction P generalizing w with
  | nil =>
    have hw : w = target := by simpa [gluesTo] using h
    simp [hw]
  | cons p P ih =>
    obtain ⟨q, x⟩ := p
    simp only [gluesTo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hw, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hG : Continuous fun V : α → SU N ↦
        (P.map fun p ↦ loop V p.1).prod * F V :=
      (continuous_list_prod _ fun p _ ↦ continuous_loop p.1).mul hF
    have hGe (V : α → SU N) (g : SU N) :
        (P.map fun p ↦ loop (Function.update V x.1 g) p.1).prod *
          F (Function.update V x.1 g) =
        (P.map fun p ↦ loop V p.1).prod * F V := by
      rw [hu x.1 h4 V g,
        List.map_congr_left fun p hp ↦ loop_update V g (h3 p hp)]
    have key := integral_merge (E := E) hN hφ x h1 h2 hG hGe
    simp only [loop_cut _ hw, loop_cut _ hq] at key
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have ih' := ih _ h5
    simp only [loop, value_reduce] at ih'
    simp only [mul_assoc] at key ⊢
    rw [key]
    simp only [loop]
    rw [ih', pow_succ']
    ring

/-- A checked sequence of gluings. -/
theorem integral_glue (hN : 2 ≤ N) (hφ : φ.Injective) (c : List (α × Bool)) (m : ℕ)
    (P : List (List (α × Bool) × (α × Bool))) (w : List (α × Bool)) (h : glues c w P = true) :
    ∫ U, loop (U ∘ φ) w * ((P.map fun p ↦ loop (U ∘ φ) p.1).prod * loop (U ∘ φ) c ^ m)
        ∂linkMeasure N E =
      (N : ℂ)⁻¹ ^ P.length *
        ∫ U, loop (U ∘ φ) (c ++ c) * loop (U ∘ φ) c ^ m ∂linkMeasure N E := by
  exact integral_glue_with hN hφ (c ++ c) (c.map Prod.fst) P w h
    (F := fun V ↦ loop V c ^ m) ((continuous_loop c).pow m)
    fun _ he V g ↦ congrArg (· ^ m) (loop_update V g he)

omit [DecidableEq α] in
/-- The integral which remains after the gluing. -/
theorem integral_loop_sq (hN : 2 ≤ N) (hφ : φ.Injective) (e : α) {c : List (α × Bool)}
    (hc : e ∉ c.map Prod.fst) :
    ∫ U, loop (U ∘ φ) (((e, true) :: c) ++ ((e, true) :: c)) *
      loop (U ∘ φ) ((e, true) :: c) ^ (N - 2) ∂linkMeasure N E = -1 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hcont : Continuous fun U : E → SU (m + 2) ↦ U ∘ φ :=
    continuous_pi fun a ↦ continuous_apply (φ a)
  have hF : Continuous fun U : E → SU (m + 2) ↦
      loop (U ∘ φ) (((e, true) :: c) ++ ((e, true) :: c)) *
        loop (U ∘ φ) ((e, true) :: c) ^ (m + 2 - 2) :=
    ((continuous_loop _).comp hcont).mul (((continuous_loop _).comp hcont).pow _)
  rw [integral_link hF (φ e)]
  have h (U : E → SU (m + 2)) : ∫ g, loop (Function.update U (φ e) g ∘ φ)
      (((e, true) :: c) ++ ((e, true) :: c)) *
        loop (Function.update U (φ e) g ∘ φ) ((e, true) :: c) ^ (m + 2 - 2) ∂haar (m + 2) = -1 := by
    have h1 (g : SU (m + 2)) : value (Function.update (U ∘ φ) e g) ((e, true) :: c) =
        g * value (U ∘ φ) c := by
      rw [← value_update (U ∘ φ) g hc]; simp [value]
    simp only [Function.update_comp_eq_of_injective U hφ, loop, value_append, h1]
    rw [integral_mul_right_eq_self (fun g : SU (m + 2) ↦ tr (g * g) * tr g ^ (m + 2 - 2))
      (value (U ∘ φ) c)]
    exact integral_trace_sq m
  simp only [h]
  simp

/-- **The integral over a surface glued to the word `c c`.** -/
theorem integral_glue_eq (hN : 2 ≤ N) (hφ : φ.Injective) (e : α) {c : List (α × Bool)}
    (hc : e ∉ c.map Prod.fst) (P : List (List (α × Bool) × (α × Bool))) (w : List (α × Bool))
    (h : glues ((e, true) :: c) w P = true) :
    ∫ U, loop (U ∘ φ) w * ((P.map fun p ↦ loop (U ∘ φ) p.1).prod *
        loop (U ∘ φ) ((e, true) :: c) ^ (N - 2)) ∂linkMeasure N E =
      -(N : ℂ)⁻¹ ^ P.length := by
  rw [integral_glue hN hφ _ _ P w h, integral_loop_sq hN hφ e hc, mul_neg_one]

end Gluing

end LGT.DualWeights
