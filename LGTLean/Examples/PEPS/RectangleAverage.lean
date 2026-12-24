/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.PlaquetteExpectation
import LGTLean.Examples.PEPS.RectangleTransfer

/-!
# The Haar average along a strip of plaquettes

The loop configurations of the lowest order around a strip of `n + 1` plaquettes are summed by the
transfer recursion of `LGTLean/Examples/PEPS/RectangleTransfer.lean`. This file integrates their
product with the trace of the boundary of the strip over the links. Integrating the bottom links
one after the other with

`∫ tr(gA) tr(gB) dg = ½ tr(A⁻¹B)`, `A⁻¹` the adjugate,

gives the factor `3/8` for each plaquette after the first and `½` for the first one:
`½ (3/8)ⁿ` in total (`LGT.RectangleAverage.integral_boundary_mul_transfer`). Of the `3/8`, one
quarter comes from the loops that close at the rung between two plaquettes and one eighth from those
that pass it.

Source of the loop expansion: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, lines 1584–1586.
-/

open Finset Matrix MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace LGT

namespace RectangleAverage

open RectangleTransfer PlaquetteExpansion FermionicPEPS.GaugedSU2 SU2Half SU2Irreps

theorem adjugate_doublet (g : SU2) : (doublet g).adjugate = doublet g⁻¹ := by
  have h1 : doublet g * doublet g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : (doublet g).adjugate * doublet g = 1 := by
    rw [adjugate_mul, show (doublet g).det = 1 from g.property.2, one_smul]
  calc (doublet g).adjugate = (doublet g).adjugate * (doublet g * doublet g⁻¹) := by
        rw [h1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

theorem adjugate_doublet_mul (g : SU2) : (doublet g).adjugate * doublet g = 1 := by
  rw [adjugate_doublet, ← map_mul, inv_mul_cancel, map_one]

theorem doublet_mul_adjugate (g : SU2) : doublet g * (doublet g).adjugate = 1 := by
  rw [adjugate_doublet, ← map_mul, mul_inv_cancel, map_one]

private theorem integrable_doublet (a b c d : Fin 2) :
    Integrable (fun g ↦ doublet g a b * star (doublet g c d)) haarSU2 :=
  ((continuous_doublet.matrix_elem _ _).mul
    (continuous_doublet.matrix_elem _ _).star).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **The average of two traces**, `∫ tr(gA) tr(gB) dg = ½ tr(A⁻¹B)` with the adjugate `A⁻¹`. -/
theorem integral_trace_mul_trace (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ g, (doublet g * A).trace * (doublet g * B).trace ∂haarSU2 =
      1 / 2 * (A.adjugate * B).trace := by
  have h1 : ∀ g, (doublet g * A).trace * (doublet g * B).trace =
      ∑ a, ∑ b, ∑ c, ∑ d, B b a * A.adjugate c d * (doublet g a b * star (doublet g c d)) :=
    fun g ↦ by
      have h2 : ∀ c d, star (doublet g c d) = (doublet g).adjugate d c := fun c d ↦ by
        rw [adjugate_doublet]
        rfl
      simp only [h2]
      rw [← trace_adjugate_two (doublet g * A), adjugate_mul_distrib]
      generalize (doublet g).adjugate = X
      generalize A.adjugate = Y
      simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  simp only [h1]
  have hi := fun a b c d ↦ (integrable_doublet a b c d).const_mul (B b a * A.adjugate c d)
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _
    fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hi a b c d]
  simp only [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _
    fun d _ ↦ hi _ b c d, integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
      hi _ _ c d, integral_finsetSum _ fun d _ ↦ hi _ _ _ d, integral_const_mul,
    CompactGroup.integral_mul_star_self_of_forall_commute continuous_doublet
      doublet_mem_unitaryGroup mem_range_scalar_of_forall_doublet]
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- For matrices of size two, `gKg = tr(Kg) g - det(g) K⁻¹` with the adjugate `K⁻¹`. -/
theorem mul_mul_self_two (g K : Matrix (Fin 2) (Fin 2) ℂ) :
    g * K * g = (K * g).trace • g - g.det • K.adjugate := by
  rw [det_fin_two, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

instance : SecondCountableTopology SU2 :=
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology _

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **One link may be averaged first.** -/
theorem integral_eq_integral_update {F : (E → SU2) → ℂ} (hF : Continuous F) (e : E) :
    ∫ g, F g ∂Measure.pi (fun _ ↦ haarSU2) =
      ∫ g, ∫ h, F (Function.update g e (h * g e)) ∂haarSU2 ∂Measure.pi (fun _ : E ↦ haarSU2) := by
  have h1 : ∀ h : SU2, ∫ g, F (Function.update g e (h * g e)) ∂Measure.pi (fun _ : E ↦ haarSU2) =
      ∫ g, F g ∂Measure.pi (fun _ ↦ haarSU2) := fun h ↦ by
    have h2 : ∀ g : E → SU2, Function.update g e (h * g e) = Pi.mulSingle e h * g := fun g ↦ by
      funext e'
      by_cases he : e' = e
      · subst he
        simp
      · simp [he]
    simp only [h2]
    exact integral_mul_left_eq_self F _
  have hc : Continuous fun q : (E → SU2) × SU2 ↦ F (Function.update q.1 e (q.2 * q.1 e)) :=
    hF.comp (continuous_fst.update e
      (continuous_snd.mul ((continuous_apply e).comp continuous_fst)))
  rw [integral_integral_swap (f := fun g h ↦ F (Function.update g e (h * g e)))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [h1, integral_const, probReal_univ, one_smul]

/-! ### The strip -/

variable (be te ve : ℕ → E)

/-- The matrices of a sequence of links. -/
def linkMatrix (ℓ : ℕ → E) (g : E → SU2) (i : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  doublet (g (ℓ i))

/-- The holonomy around the first `n` plaquettes without the last rung. -/
def openBoundary (g : E → SU2) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (linkMatrix ve g 0).adjugate
  | n + 1 => (linkMatrix te g n).adjugate * openBoundary g n * linkMatrix be g n

/-- The transfer recursion in a background field. -/
def loopTransfer (g : E → SU2) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  transfer (linkMatrix be g) (linkMatrix te g) (linkMatrix ve g) n

omit [Fintype E] [DecidableEq E] in
theorem continuous_linkMatrix (ℓ : ℕ → E) (i : ℕ) : Continuous fun g ↦ linkMatrix ℓ g i :=
  continuous_doublet.comp (continuous_apply _)

omit [Fintype E] [DecidableEq E] in
theorem continuous_openBoundary (n : ℕ) : Continuous fun g ↦ openBoundary be te ve g n := by
  induction n with
  | zero => exact (continuous_linkMatrix ve 0).matrix_adjugate
  | succ n ih =>
    exact ((continuous_linkMatrix te n).matrix_adjugate.matrix_mul ih).matrix_mul
      (continuous_linkMatrix be n)

omit [Fintype E] [DecidableEq E] in
theorem continuous_loopTransfer (n : ℕ) : Continuous fun g ↦ loopTransfer be te ve g n := by
  induction n with
  | zero => exact (continuous_linkMatrix ve 0).matrix_adjugate.const_smul (1 / 2 : ℂ)
  | succ n ih =>
    have hv := continuous_linkMatrix ve (n + 1)
    have hK := ((continuous_linkMatrix te n).matrix_adjugate.matrix_mul ih).matrix_mul
      (continuous_linkMatrix be n)
    exact (((hK.matrix_mul hv).matrix_trace.const_mul _).smul hv.matrix_adjugate).sub
      (((hv.matrix_mul hK).matrix_mul hv).matrix_adjugate.const_smul (1 / 4 : ℂ))

omit [Fintype E] in
theorem linkMatrix_update_of_ne {ℓ : ℕ → E} {i : ℕ} {e : E} (h : ℓ i ≠ e) (g : E → SU2) (x : SU2) :
    linkMatrix ℓ (Function.update g e x) i = linkMatrix ℓ g i := by
  rw [linkMatrix, Function.update_of_ne h, linkMatrix]

variable {be te ve} {l : ℕ} (hb : ∀ i < l, ∀ j < l, i ≠ j → be i ≠ be j)
  (ht : ∀ i < l, ∀ j < l, te j ≠ be i) (hv : ∀ i < l, ∀ j ≤ l, ve j ≠ be i)
include hb ht hv

omit [Fintype E] in
theorem openBoundary_update {n m : ℕ} (hn : n < l) (hm : m ≤ n) (g : E → SU2) (x : SU2) :
    openBoundary be te ve (Function.update g (be n) x) m = openBoundary be te ve g m := by
  induction m with
  | zero => rw [openBoundary, openBoundary, linkMatrix_update_of_ne (hv n hn 0 (by lia))]
  | succ m ih =>
    rw [openBoundary, openBoundary, ih (by lia), linkMatrix_update_of_ne (ht n hn m (by lia)),
      linkMatrix_update_of_ne (hb m (by lia) n hn (by lia))]

omit [Fintype E] in
theorem loopTransfer_update {n m : ℕ} (hn : n < l) (hm : m ≤ n) (g : E → SU2) (x : SU2) :
    loopTransfer be te ve (Function.update g (be n) x) m = loopTransfer be te ve g m := by
  induction m with
  | zero =>
    rw [loopTransfer, loopTransfer, transfer, transfer,
      linkMatrix_update_of_ne (hv n hn 0 (by lia))]
  | succ m ih =>
    rw [loopTransfer, loopTransfer, transfer, transfer, ← loopTransfer, ← loopTransfer,
      ih (by lia), linkMatrix_update_of_ne (ht n hn m (by lia)),
      linkMatrix_update_of_ne (hb m (by lia) n hn (by lia)),
      linkMatrix_update_of_ne (hv n hn (m + 1) (by lia))]

omit hb ht hv [Fintype E] in
/-- The average of a product of two traces over the last bottom link. -/
theorem average_link {n : ℕ} {A B : (E → SU2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ g x, A (Function.update g (be n) x) = A g)
    (hB : ∀ g x, B (Function.update g (be n) x) = B g) (g : E → SU2) :
    ∫ h, (linkMatrix be (Function.update g (be n) (h * g (be n))) n *
          A (Function.update g (be n) (h * g (be n)))).trace *
        (linkMatrix be (Function.update g (be n) (h * g (be n))) n *
          B (Function.update g (be n) (h * g (be n)))).trace ∂haarSU2 =
      1 / 2 * ((A g).adjugate * B g).trace := by
  have h1 : ∀ h : SU2, linkMatrix be (Function.update g (be n) (h * g (be n))) n =
      doublet h * linkMatrix be g n := fun h ↦ by
    rw [linkMatrix, Function.update_self, map_mul, linkMatrix]
  simp only [h1, hA, hB, Matrix.mul_assoc, integral_trace_mul_trace]
  rw [adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc (linkMatrix be g n).adjugate,
    linkMatrix, adjugate_doublet_mul, Matrix.one_mul]

omit hb ht hv in
/-- One step of the recursion, with the last bottom link `b` written out. -/
theorem step_identity {b t v : SU2} (Q M R : Matrix (Fin 2) (Fin 2) ℂ) :
    ((doublet t).adjugate * Q * doublet b *
      ((1 / 2 * ((doublet t).adjugate * M * doublet b * doublet v).trace : ℂ) •
        (doublet v).adjugate - (1 / 4 : ℂ) •
          (doublet v * ((doublet t).adjugate * M * doublet b) * doublet v).adjugate).adjugate *
            R).trace =
      1 / 4 * ((doublet b * (doublet v * (doublet t).adjugate * M)).trace *
        (doublet b * (doublet v * R * (doublet t).adjugate * Q)).trace) +
      1 / 4 * (Q * M.adjugate * (doublet t * R * (doublet t).adjugate)).trace := by
  have hv := adjugate_doublet_mul v
  have hb : (doublet b).det = 1 := b.property.2
  generalize doublet v = v at hv ⊢
  generalize doublet b = b at hb ⊢
  generalize doublet t = t
  rw [adjugate_sub_two, adjugate_smul_two, adjugate_smul_two, adjugate_adjugate_two,
    adjugate_adjugate_two]
  have h1 : b * (v * (t.adjugate * M * b) * v) =
      (b * (v * t.adjugate * M)).trace • (b * v) - M.adjugate * t := by
    have h2 := mul_mul_self_two b (v * t.adjugate * M)
    rw [hb, one_smul, trace_mul_comm] at h2
    calc b * (v * (t.adjugate * M * b) * v) = b * (v * t.adjugate * M) * b * v := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [h2, Matrix.sub_mul, Matrix.smul_mul, adjugate_mul_distrib, adjugate_mul_distrib,
          adjugate_adjugate_two, Matrix.mul_assoc M.adjugate, Matrix.mul_assoc t,
          hv, Matrix.mul_one]
  have h3 : (t.adjugate * M * b * v).trace = (b * (v * t.adjugate * M)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h4 : (t.adjugate * Q * (b * v) * R).trace = (b * (v * R * t.adjugate * Q)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h5 : (t.adjugate * Q * (M.adjugate * t) * R).trace =
      (Q * M.adjugate * (t * R * t.adjugate)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ b, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, h1, h3, smul_sub,
    smul_smul, ← h4, ← h5]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub,
    trace_smul, smul_eq_mul]
  ring

/-- **The induction over the plaquettes**: closing the strip with any matrix that does not depend
on the bottom links gives a factor `3/8` for each plaquette. -/
theorem integral_openBoundary (n : ℕ) (hn : n < l) {R : (E → SU2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hR : Continuous R) (hR' : ∀ i < n, ∀ g x, R (Function.update g (be i) x) = R g) :
    ∫ g, (openBoundary be te ve g n * (loopTransfer be te ve g n).adjugate * R g).trace
        ∂Measure.pi (fun _ ↦ haarSU2) =
      1 / 2 * (3 / 8) ^ n * ∫ g, (R g).trace ∂Measure.pi (fun _ : E ↦ haarSU2) := by
  induction n generalizing R with
  | zero =>
    rw [pow_zero, mul_one, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only [openBoundary, loopTransfer, transfer]
    rw [adjugate_smul_two, adjugate_adjugate_two, Matrix.mul_smul, linkMatrix,
      adjugate_doublet_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  | succ n ih =>
    have hn' : n < l := by lia
    have hv' := continuous_linkMatrix ve (n + 1)
    have ht' := continuous_linkMatrix te n
    have hc : Continuous fun g ↦ (openBoundary be te ve g (n + 1) *
        (loopTransfer be te ve g (n + 1)).adjugate * R g).trace :=
      (((continuous_openBoundary be te ve (n + 1)).matrix_mul
        (continuous_loopTransfer be te ve (n + 1)).matrix_adjugate).matrix_mul hR).matrix_trace
    let A : (E → SU2) → Matrix (Fin 2) (Fin 2) ℂ := fun g ↦
      linkMatrix ve g (n + 1) * (linkMatrix te g n).adjugate * loopTransfer be te ve g n
    let B : (E → SU2) → Matrix (Fin 2) (Fin 2) ℂ := fun g ↦
      linkMatrix ve g (n + 1) * R g * (linkMatrix te g n).adjugate * openBoundary be te ve g n
    let R' : (E → SU2) → Matrix (Fin 2) (Fin 2) ℂ := fun g ↦
      linkMatrix te g n * R g * (linkMatrix te g n).adjugate
    have hR1 : Continuous R' := (ht'.matrix_mul hR).matrix_mul ht'.matrix_adjugate
    have hv1 : ∀ g x, linkMatrix ve (Function.update g (be n) x) (n + 1) =
        linkMatrix ve g (n + 1) := linkMatrix_update_of_ne (hv n hn' (n + 1) (by lia))
    have ht1 : ∀ i < n + 1, ∀ g x, linkMatrix te (Function.update g (be i) x) n =
        linkMatrix te g n := fun i hi ↦ linkMatrix_update_of_ne (ht i (by lia) n hn')
    have hR2 : ∀ i < n + 1, ∀ g x, R' (Function.update g (be i) x) = R' g := fun i hi g x ↦ by
      simp only [R', ht1 i hi, hR' i hi]
    have hA : ∀ g x, A (Function.update g (be n) x) = A g := fun g x ↦ by
      simp only [A, ht1 n (by lia), hv1, loopTransfer_update hb ht hv hn' le_rfl]
    have hB : ∀ g x, B (Function.update g (be n) x) = B g := fun g x ↦ by
      simp only [B, ht1 n (by lia), hv1, openBoundary_update hb ht hv hn' le_rfl,
        hR' n (by lia)]
    let C : (E → SU2) → ℂ := fun g ↦
      (openBoundary be te ve g n * (loopTransfer be te ve g n).adjugate * R' g).trace
    have hC : ∀ g x, C (Function.update g (be n) x) = C g := fun g x ↦ by
      simp only [C, openBoundary_update hb ht hv hn' le_rfl,
        loopTransfer_update hb ht hv hn' le_rfl, hR2 n (by lia)]
    have hs : ∀ g, (openBoundary be te ve g (n + 1) *
        (loopTransfer be te ve g (n + 1)).adjugate * R g).trace =
        1 / 4 * ((linkMatrix be g n * A g).trace * (linkMatrix be g n * B g).trace) +
          1 / 4 * C g := fun g ↦ step_identity _ _ _
    have hAB : ∀ g, ((A g).adjugate * B g).trace = C g := fun g ↦ by
      have h1 := adjugate_doublet_mul (g (ve (n + 1)))
      simp only [A, B, C, R', linkMatrix, adjugate_mul_distrib, adjugate_adjugate_two]
      generalize doublet (g (ve (n + 1))) = v at h1 ⊢
      generalize doublet (g (te n)) = t
      generalize loopTransfer be te ve g n = M
      generalize openBoundary be te ve g n = Q
      calc (M.adjugate * (t * v.adjugate) * (v * R g * t.adjugate * Q)).trace =
          (M.adjugate * t * (v.adjugate * v) * (R g * t.adjugate * Q)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (M.adjugate * (t * R g * t.adjugate) * Q).trace := by
            rw [h1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [trace_mul_comm]
            simp only [Matrix.mul_assoc]
    have h1 := ih hn' hR1 fun i hi ↦ hR2 i (by lia)
    rw [integral_eq_integral_update hc (be n)]
    have h2 : ∀ g, ∫ h, (openBoundary be te ve (Function.update g (be n) (h * g (be n))) (n + 1) *
        (loopTransfer be te ve (Function.update g (be n) (h * g (be n))) (n + 1)).adjugate *
          R (Function.update g (be n) (h * g (be n)))).trace ∂haarSU2 = 3 / 8 * C g := fun g ↦ by
      simp only [hs, hC]
      rw [integral_add _ (integrable_const _), integral_const_mul, average_link hA hB, hAB,
        integral_const, probReal_univ, one_smul]
      · ring
      · have hA1 : Continuous A :=
          (hv'.matrix_mul ht'.matrix_adjugate).matrix_mul (continuous_loopTransfer be te ve n)
        have hB1 : Continuous B := ((hv'.matrix_mul hR).matrix_mul ht'.matrix_adjugate).matrix_mul
          (continuous_openBoundary be te ve n)
        have hF : Continuous fun g ↦ 1 / 4 * ((linkMatrix be g n * A g).trace *
            (linkMatrix be g n * B g).trace) :=
          (((continuous_linkMatrix be n).matrix_mul hA1).matrix_trace.mul
            ((continuous_linkMatrix be n).matrix_mul hB1).matrix_trace).const_mul _
        exact (hF.comp (continuous_const.update (be n)
          (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
            (.of_compactSpace _)
    simp only [h2]
    rw [integral_const_mul]
    change _ * ∫ g, (openBoundary be te ve g n * (loopTransfer be te ve g n).adjugate *
      R' g).trace ∂_ = _
    rw [h1]
    have h3 : ∀ g, (R' g).trace = (R g).trace := fun g ↦ by
      simp only [R', linkMatrix]
      rw [trace_mul_comm, ← Matrix.mul_assoc, adjugate_doublet_mul, Matrix.one_mul]
    simp only [h3]
    ring

/-- **The average of the boundary trace against the loop configurations of the lowest order**: for a
strip of `n + 1` plaquettes it is `½ (3/8)ⁿ`. -/
theorem integral_boundary_mul_transfer (n : ℕ) (hn : n + 1 = l) :
    ∫ g, (openBoundary be te ve g (n + 1) * linkMatrix ve g (n + 1)).trace *
        ((linkMatrix te g n).adjugate * loopTransfer be te ve g n * linkMatrix be g n *
          linkMatrix ve g (n + 1)).trace ∂Measure.pi (fun _ : E ↦ haarSU2) =
      1 / 2 * (3 / 8) ^ n := by
  have hn' : n < l := by lia
  have hv' := continuous_linkMatrix ve (n + 1)
  have ht' := continuous_linkMatrix te n
  let A : (E → SU2) → Matrix (Fin 2) (Fin 2) ℂ := fun g ↦
    linkMatrix ve g (n + 1) * (linkMatrix te g n).adjugate * loopTransfer be te ve g n
  let B : (E → SU2) → Matrix (Fin 2) (Fin 2) ℂ := fun g ↦
    linkMatrix ve g (n + 1) * (linkMatrix te g n).adjugate * openBoundary be te ve g n
  have hv1 : ∀ g x, linkMatrix ve (Function.update g (be n) x) (n + 1) =
      linkMatrix ve g (n + 1) := linkMatrix_update_of_ne (hv n hn' (n + 1) (by lia))
  have ht1 : ∀ g x, linkMatrix te (Function.update g (be n) x) n = linkMatrix te g n :=
    linkMatrix_update_of_ne (ht n hn' n hn')
  have hA : ∀ g x, A (Function.update g (be n) x) = A g := fun g x ↦ by
    simp only [A, ht1, hv1, loopTransfer_update hb ht hv hn' le_rfl]
  have hB : ∀ g x, B (Function.update g (be n) x) = B g := fun g x ↦ by
    simp only [B, ht1, hv1, openBoundary_update hb ht hv hn' le_rfl]
  have hs : ∀ g, (openBoundary be te ve g (n + 1) * linkMatrix ve g (n + 1)).trace *
      ((linkMatrix te g n).adjugate * loopTransfer be te ve g n * linkMatrix be g n *
        linkMatrix ve g (n + 1)).trace =
      (linkMatrix be g n * A g).trace * (linkMatrix be g n * B g).trace := fun g ↦ by
    simp only [A, B, openBoundary]
    have h1 : ∀ T X b v : Matrix (Fin 2) (Fin 2) ℂ, (T * X * b * v).trace =
        (b * (v * T * X)).trace := fun T X b v ↦ by
      rw [Matrix.mul_assoc _ b, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h1, h1, mul_comm]
  have hA1 : Continuous A :=
    (hv'.matrix_mul ht'.matrix_adjugate).matrix_mul (continuous_loopTransfer be te ve n)
  have hB1 : Continuous B :=
    (hv'.matrix_mul ht'.matrix_adjugate).matrix_mul (continuous_openBoundary be te ve n)
  have hF : Continuous fun g ↦ (linkMatrix be g n * A g).trace * (linkMatrix be g n * B g).trace :=
    ((continuous_linkMatrix be n).matrix_mul hA1).matrix_trace.mul
      ((continuous_linkMatrix be n).matrix_mul hB1).matrix_trace
  have hAB : ∀ g, ((A g).adjugate * B g).trace =
      (openBoundary be te ve g n * (loopTransfer be te ve g n).adjugate * 1).trace := fun g ↦ by
    have h1 := adjugate_doublet_mul (g (ve (n + 1)))
    have h2 := doublet_mul_adjugate (g (te n))
    simp only [A, B, linkMatrix, adjugate_mul_distrib, adjugate_adjugate_two]
    generalize doublet (g (ve (n + 1))) = v at h1 ⊢
    generalize doublet (g (te n)) = t at h2 ⊢
    generalize loopTransfer be te ve g n = M
    generalize openBoundary be te ve g n = Q
    calc (M.adjugate * (t * v.adjugate) * (v * t.adjugate * Q)).trace =
        (M.adjugate * (t * (v.adjugate * v) * t.adjugate) * Q).trace := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one, h2, Matrix.mul_one, trace_mul_comm, Matrix.mul_one]
  simp only [hs]
  rw [integral_eq_integral_update hF (be n)]
  simp only [average_link hA hB, hAB]
  rw [integral_const_mul, integral_openBoundary hb ht hv n hn' (R := fun _ ↦ 1) continuous_const
    fun _ _ _ _ ↦ rfl]
  simp only [integral_const, probReal_univ, one_smul, trace_one, Fintype.card_fin]
  push_cast
  ring

end RectangleAverage

end LGT

end
