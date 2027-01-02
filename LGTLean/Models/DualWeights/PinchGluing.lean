/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.PinchedSurface

/-!
# The two terms of a surface with one link at which four faces meet

Setting: take the five unit cubes at the sites `(0,0,0)`, `(0,0,1)`, `(0,1,0)`, `(1,0,1)`,
`(1,1,0)` of the box `{0, 1, 2}³`. Their boundary consists of `22` plaquettes, oriented outward.
Four of them meet at the link from `(1,1,1)` to `(2,1,1)`, called `contact`; at every other link
of the surface there are two. Place the box in the torus `(ℤ/L)^d`, `d ≥ 3`, `L ≥ 3`, and let `n`
be the occupation of each of the `22` plaquettes once (`occupation`)
(`LGTLean/Models/DualWeights/PinchedSurface.lean`).

Its weight in the strong coupling expansion of `SU(N)` lattice gauge theory is `W(n)`, the
integral of the product of the traces. It is a sum of two terms, one for the trivial and one for
the sign representation of the two factors `U_e` at `contact`. The file computes, for `N ≥ 2`,

* `W(n) = N^{-20}`;
* the term of the sign representation, `-(N(N-1)/2) N^{-21}`.

*Idea of the proof.* Integrating a link variable that occurs in one trace and with its inverse in
another merges the two traces into one and gives a factor `1/N` (*gluing* of the two words). After
gluing along `21` links there remains one trace. For the weight the word is trivial, and its trace
is `N`, so `W(n) = N · N^{-21}`. For the second term the two factors `U` at `contact` are replaced
by an independent variable `V` and the kernel `(N(N-1)/2) tr(V U⁻¹)^{N-2}` is inserted; the word
is `c²` with `c = V U⁻¹`, and `∫ tr(c²) (tr c)^{N-2} dc = -1`.

## Main results

* `LGT.DualWeights.Pinch.weight_occupation`, `LGT.DualWeights.Pinch.resolved_occupation`
-/

open Finset MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights.Pinch

variable {N d L : ℕ} {α : Type}

private def path (F B : Edge → α) (f : Face3) : List (α × Bool) :=
  if f.2 then
    [(F (side3 f.1 0), true), (F (side3 f.1 1), true),
      (B (side3 f.1 2), false), (B (side3 f.1 3), false)]
  else
    [(F (side3 f.1 3), true), (F (side3 f.1 2), true),
      (B (side3 f.1 1), false), (B (side3 f.1 0), false)]

private def joins (F B : Edge → α) :=
  steps.map fun p ↦ (path F B p.1, B p.2.1, p.2.2)

private def forward (e : Edge) : Edge ⊕ Edge :=
  if e = contact then .inr e else .inl e

private def cutLoop : List ((Edge ⊕ Edge) × Bool) :=
  [(.inr contact, true), (.inl contact, false)]

private theorem cut_glues :
    glues cutLoop (path forward Sum.inl firstFace) (joins forward Sum.inl) = true := by
  decide +kernel

private theorem closed_glues :
    glues [] (path id id firstFace) (joins id id) = true := by
  decide +kernel

variable [NeZero L]

private theorem traceProduct_eq (hd : 3 ≤ d) (R : Finset (Link d L)) (W : Fields N d L)
    (F B : Edge → α) (φ : α → Link d L ⊕ Link d L)
    (hF : ∀ e, forwardField R W (link3 hd L e) = W (φ (F e)))
    (hB : ∀ e, W (.inl (link3 hd L e)) = W (φ (B e))) :
    traceProduct R (occupation hd L) W =
      loop (W ∘ φ) (path F B firstFace) *
        ((joins F B).map fun p ↦ loop (W ∘ φ) p.1).prod := by
  rw [traceProduct, prod_occupation]
  suffices h : ∀ f ∈ faces, splitTrace R W (embed hd L f) = loop (W ∘ φ) (path F B f) by
    rw [List.map_congr_left h]
    simp only [faces, joins, List.map_cons, List.prod_cons, List.map_map]
    rfl
  intro f hf
  obtain ⟨h₁, h₂⟩ := in_box f hf
  simp only [splitTrace_eq, embed, side_plaquette3 hd _ h₁ h₂, hF, hB]
  obtain ⟨q, b⟩ := f
  cases b <;> simp [path, loop, value, mul_assoc]

/-- **The weight of the surface** of five cubes is `N^{-20}`, for `N ≥ 2`, `d ≥ 3` and `L ≥ 3`. -/
theorem weight_occupation (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    weight N (fun p ↦ occupation hd L (p, true)) (fun p ↦ occupation hd L (p, false)) =
      (N : ℂ)⁻¹ ^ 20 := by
  let φ : Edge → Link d L ⊕ Link d L := Sum.inl ∘ link3 hd L
  have hφ : φ.Injective := Sum.inl_injective.comp (link3_injective hd hL)
  have h := integral_glue hN hφ [] 0 (joins id id) (path id id firstFace) closed_glues
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [← splitWeight_empty, splitWeight]
  have ht (W : Fields N d L) :=
    traceProduct_eq hd ∅ W id id φ (fun _ ↦ by simp [forwardField, φ]) (fun _ ↦ rfl)
  simp only [selectedProduct, kernelProduct, prod_empty, one_mul, ht]
  simp only [pow_zero, mul_one, show (joins (id : Edge → Edge) id).length = 21 by decide] at h
  rw [h]
  simp only [List.append_nil, loop, value, List.map_nil, List.prod_nil, integral_const,
    probReal_univ, one_smul]
  have h1 : tr (1 : SU N) = (N : ℂ) := by
    change (1 : Matrix (Fin N) (Fin N) ℂ).trace = _
    simp
  rw [h1, show 21 = 20 + 1 from rfl, pow_succ, mul_assoc, inv_mul_cancel₀ hn, mul_one]

/-- **The term with the sign representation** at the link where four plaquettes meet is
`-(N(N-1)/2) N^{-21}`, for `N ≥ 2`, `d ≥ 3` and `L ≥ 3`. -/
theorem resolved_occupation (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    resolved N (occupation hd L) (signLabels _ _) =
      -((pairDimension N : ℂ) * (N : ℂ)⁻¹ ^ 21) := by
  let φ := Sum.map (link3 hd L) (link3 hd L)
  have hφ : φ.Injective := (link3_injective hd hL).sumMap (link3_injective hd hL)
  have h := integral_glue hN hφ cutLoop (N - 2) (joins forward Sum.inl)
    (path forward Sum.inl firstFace) cut_glues
  have hi := integral_loop_sq hN hφ (.inr contact) (c := [(.inl contact, false)]) (by decide)
  rw [show (joins forward Sum.inl).length = 21 by decide, cutLoop, hi, mul_neg_one] at h
  rw [resolved_eq_split hN hd hL, splitWeight, ← mul_neg, ← h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
  have hF (e : Edge) : forwardField (selected hd L) W (link3 hd L e) = W (φ (forward e)) := by
    simp only [forwardField, selected, mem_singleton, (link3_injective hd hL).eq_iff, forward]
    split <;> rfl
  rw [selectedProduct, traceProduct_eq hd _ W forward Sum.inl φ hF (fun _ ↦ rfl)]
  simp only [kernelProduct, selected, prod_singleton, count_contact hd hL, linkKernel, ite_true,
    pairKernel, loop, value, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Function.comp_apply, φ, Sum.map_inr, Sum.map_inl, Bool.cond_true, Bool.cond_false, mul_one]
  ring

end LGT.DualWeights.Pinch
