/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauge
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Flat connections on a surface of genus two

Williamson, Bultinck, Mariën, Şahinoğlu, Haegeman and Verstraete state that the classes of flat
`G`-connections on a surface of genus `n`, up to gauge transformations, are labelled uniquely by the
conjugacy classes of `n` pairs `(x_i, y_i)` with `x_i y_i = y_i x_i` and
`y_i x_{i+1} = x_{i+1} y_i`. This holds for the torus and for abelian `G`. For `n = 2` and `G = S₃`
it fails: there are `116` classes and `73` labels.

A flat connection is a homomorphism of the fundamental group, so the condition is the single
relation `∏ [x_i, y_i] = 1`; this is classical. The step of the source that fails is on line 1431,
"by the flatness condition the group elements along any loop must be the same": a dual loop that
meets two others is cut into two segments, and flatness at the intersections allows different group
elements on them.

The surface is the cell structure with one vertex, the four links `a₁, b₁, a₂, b₂` and one face with
boundary `[a₁, b₁][a₂, b₂]`. The two counts are by Burnside's lemma, with the sums evaluated in the
kernel.

Source: arXiv:1412.5604v3, lines 1427–1433.

## Main results

* `LGT.GenusTwo.flat_not_printed` — a flat connection whose holonomies along two curves
  that intersect once do not commute.
* `LGT.GenusTwo.natCard_flat_classes`, `LGT.GenusTwo.natCard_printed_classes` — `116` and `73`.
* `LGT.GenusTwo.isEmpty_equiv_printed` — the printed labels do not classify the flat connections.
-/

namespace LGT

namespace GenusTwo

/-- The surface of genus two with one vertex, four links `a₁, b₁, a₂, b₂` and one face. -/
def surface : Lattice Unit (Fin 4) := ⟨fun _ ↦ (), fun _ ↦ ()⟩

/-- The boundary `a₁ b₁ a₁⁻¹ b₁⁻¹ a₂ b₂ a₂⁻¹ b₂⁻¹` of the face. -/
def face : surface.Path () () :=
  .forward (Λ := surface) 0 (.forward (Λ := surface) 1 (.backward (Λ := surface) 0
    (.backward (Λ := surface) 1 (.forward (Λ := surface) 2 (.forward (Λ := surface) 3
      (.backward (Λ := surface) 2 (.backward (Λ := surface) 3 (.nil ()))))))))

/-- The symmetric group `S₃` on three letters. -/
abbrev S3 := Equiv.Perm (Fin 3)

variable {G : Type*} [Group G]

/-- The flat connections. -/
def Flat (φ : Fin 4 → G) : Prop := face.holonomy φ = 1

/-- The labels printed in the source: neighbours in the chain `x₁, y₁, x₂, y₂` commute. -/
def Printed (φ : Fin 4 → G) : Prop :=
  φ 0 * φ 1 = φ 1 * φ 0 ∧ φ 1 * φ 2 = φ 2 * φ 1 ∧ φ 2 * φ 3 = φ 3 * φ 2

/-- Flatness is the relation `[φ_{a₁}, φ_{b₁}] [φ_{a₂}, φ_{b₂}] = 1`. -/
theorem flat_iff (φ : Fin 4 → G) :
    Flat φ ↔ φ 0 * φ 1 * (φ 0)⁻¹ * (φ 1)⁻¹ * (φ 2 * φ 3 * (φ 2)⁻¹ * (φ 3)⁻¹) = 1 := by
  unfold Flat face
  simp [Lattice.Path.holonomy, mul_assoc]

instance [DecidableEq G] : DecidablePred (Flat (G := G)) :=
  fun _ ↦ decidable_of_iff _ (flat_iff _).symm

instance [DecidableEq G] : DecidablePred (Printed (G := G)) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The connection `(s, t, t, s)` with the transpositions `s = (0 1)` and `t = (1 2)`. -/
def quadruple : Fin 4 → S3 :=
  ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 2, Equiv.swap 0 1]

/-- **A flat connection without a printed label**: `(φ_{a₁}, φ_{b₁}, φ_{a₂}, φ_{b₂}) =
(s, t, t, s)` is flat, and the holonomies of the curves `a₁` and `b₁`, which intersect once, do not
commute, for it and for every gauge transform of it. -/
theorem flat_not_printed (k : Unit → S3) :
    Flat (GroupElement.gaugeAct (Λ := surface) k quadruple) ∧
      ¬ Printed (GroupElement.gaugeAct (Λ := surface) k quadruple) := by
  have key : ∀ g : S3, Flat (GroupElement.gaugeAct (Λ := surface) (fun _ ↦ g) quadruple) ∧
      ¬ Printed (GroupElement.gaugeAct (Λ := surface) (fun _ ↦ g) quadruple) := by
    decide +kernel
  exact key (k ())

/-! ### The number of classes -/

section Classes

variable {P : (Fin 4 → G) → Prop}

/-- The gauge transformations on the connections with an invariant property `P`: at the one
vertex, simultaneous conjugation. -/
@[implicit_reducible]
def gaugeAction (hP : ∀ (g : G) (φ : Fin 4 → G), P φ → P fun e ↦ g * φ e * g⁻¹) :
    MulAction G {φ : Fin 4 → G // P φ} where
  smul g φ := ⟨fun e ↦ g * φ.val e * g⁻¹, hP g φ.val φ.property⟩
  one_smul φ := Subtype.ext (funext fun e ↦ by
    change 1 * φ.val e * 1⁻¹ = φ.val e
    simp)
  mul_smul g h φ := Subtype.ext (funext fun e ↦ by
    change g * h * φ.val e * (g * h)⁻¹ = g * (h * φ.val e * h⁻¹) * g⁻¹
    simp [mul_assoc])

/-- The classes of the connections with the property `P` under gauge transformations. -/
def Classes (hP : ∀ (g : G) (φ : Fin 4 → G), P φ → P fun e ↦ g * φ e * g⁻¹) : Type _ :=
  Quotient (@MulAction.orbitRel G {φ : Fin 4 → G // P φ} _ (gaugeAction hP))

/-- The number of pairs of a group element and a connection with the property `P` fixed by it. -/
def fixedPairs (P : (Fin 4 → G) → Prop) [Fintype G] [DecidableEq G] [DecidablePred P] : ℕ :=
  ∑ g : G, (Finset.univ.filter fun x : G × G × G × G ↦
    g * x.1 = x.1 * g ∧ g * x.2.1 = x.2.1 * g ∧ g * x.2.2.1 = x.2.2.1 * g ∧
      g * x.2.2.2 = x.2.2.2 * g ∧ P ![x.1, x.2.1, x.2.2.1, x.2.2.2]).card

/-- Burnside's count of the classes. -/
theorem natCard_classes_mul [Fintype G] [DecidableEq G] [DecidablePred P]
    (hP : ∀ (g : G) (φ : Fin 4 → G), P φ → P fun e ↦ g * φ e * g⁻¹) :
    Nat.card (Classes hP) * Fintype.card G = fixedPairs P := by
  classical
  let := gaugeAction hP
  let : Fintype (Quotient (MulAction.orbitRel G {φ : Fin 4 → G // P φ})) := Fintype.ofFinite _
  rw [fixedPairs, Classes, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Fintype.card_subtype]
  have hv : ∀ φ : Fin 4 → G, ![φ 0, φ 1, φ 2, φ 3] = φ := fun φ ↦ by
    funext i; fin_cases i <;> rfl
  have hfix : ∀ φ : {φ : Fin 4 → G // P φ}, φ ∈ MulAction.fixedBy _ g ↔
      ∀ e, g * φ.val e = φ.val e * g := fun φ ↦ by
    rw [MulAction.mem_fixedBy, Subtype.ext_iff, funext_iff]
    exact forall_congr' fun e ↦ mul_inv_eq_iff_eq_mul
  refine Fintype.card_congr
    { toFun φ := ⟨(φ.val.val 0, φ.val.val 1, φ.val.val 2, φ.val.val 3),
        (hfix _).mp φ.property 0, (hfix _).mp φ.property 1, (hfix _).mp φ.property 2,
        (hfix _).mp φ.property 3, by rw [hv]; exact φ.val.property⟩
      invFun x := ⟨⟨![x.val.1, x.val.2.1, x.val.2.2.1, x.val.2.2.2], x.property.2.2.2.2⟩,
        (hfix _).mpr fun e ↦ by
          obtain ⟨x, h0, h1, h2, h3, -⟩ := x
          fin_cases e
          exacts [h0, h1, h2, h3]⟩
      left_inv φ := Subtype.ext (Subtype.ext (hv _))
      right_inv x := rfl }

theorem flat_conj (g : G) (φ : Fin 4 → G) (h : Flat φ) : Flat fun e ↦ g * φ e * g⁻¹ := by
  have := GroupElement.holonomy_gaugeAct (Λ := surface) (fun _ ↦ g) φ face
  change face.holonomy (GroupElement.gaugeAct (Λ := surface) (fun _ ↦ g) φ) = 1
  rw [this, h]
  simp

theorem printed_conj (g : G) (φ : Fin 4 → G) (h : Printed φ) :
    Printed fun e ↦ g * φ e * g⁻¹ := by
  have key : ∀ a b : G, a * b = b * a →
      g * a * g⁻¹ * (g * b * g⁻¹) = g * b * g⁻¹ * (g * a * g⁻¹) := fun a b hab ↦ by
    calc g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group
      _ = g * (b * a) * g⁻¹ := by rw [hab]
      _ = _ := by group
  exact ⟨key _ _ h.1, key _ _ h.2.1, key _ _ h.2.2⟩

theorem card_S3 : Fintype.card S3 = 6 := by decide

set_option maxRecDepth 100000 in
theorem fixedPairs_flat : fixedPairs (Flat (G := S3)) = 696 := by decide +kernel

set_option maxRecDepth 100000 in
theorem fixedPairs_printed : fixedPairs (Printed (G := S3)) = 438 := by decide +kernel

/-- **There are `116` classes of flat `S₃`-connections on the surface of genus two.** -/
theorem natCard_flat_classes : Nat.card (Classes (flat_conj (G := S3))) = 116 := by
  have h := natCard_classes_mul (flat_conj (G := S3))
  rw [fixedPairs_flat, card_S3] at h
  omega

/-- **The printed labels have only `73` classes.** -/
theorem natCard_printed_classes : Nat.card (Classes (printed_conj (G := S3))) = 73 := by
  have h := natCard_classes_mul (printed_conj (G := S3))
  rw [fixedPairs_printed, card_S3] at h
  omega

/-- **The printed classification fails**: no bijection exists between the classes of flat
`S₃`-connections on the surface of genus two and the printed labels up to conjugation. This
contradicts arXiv:1412.5604v3, lines 1427–1429, for `n = 2`. -/
theorem isEmpty_equiv_printed :
    IsEmpty (Classes (flat_conj (G := S3)) ≃ Classes (printed_conj (G := S3))) :=
  ⟨fun e ↦ by
    have := Nat.card_congr e
    rw [natCard_flat_classes, natCard_printed_classes] at this
    omega⟩

end Classes

end GenusTwo

end LGT
