/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The cubic dimer model in the sector of maximal winding

The model of arXiv:2508.03802v1, `arXiv.tex` (Steinegger, Banerjee, Huffman, Rammelmüller,
*Geometric fragmentation and anomalous thermalization in cubic dimer model*): the spin-1/2 `U(1)`
quantum link model on a periodic cubic lattice with the static charges `G_x = (-1)^x`
(lines 311-323, 445-447). The basis states are the orientations of the links, with the flux `±1/2`,
and the Hamiltonian reverses the four links of a plaquette whose links are oriented along its
boundary.

In the sector of maximal winding along `z` all links in the direction `z` point upwards, and the
source describes the states as stacks of two-dimensional dimer models (lines 453-498). This file
proves it:

* no plaquette with a link in the direction `z` can be flipped, and a flip acts on one layer
  (`IsFlip.exists_layer`);
* the total fluxes of each layer are conserved (`layerFlux_eq_of_isFlip`), so the sector consists of
  separate parts, one for each choice of the fluxes of the layers;
* the states are the stacks of states of the layers, where the charges of the layer `z` have the
  additional sign `(-1)^z` (`sectorEquiv`).

**Conventions.** All fluxes are multiplied by two, so that a link has the flux `±1` (`sign`). The
total flux `flux e i` of a lattice in the direction `i` is the sum over all links in this direction.
On a layer with `L × L` sites and winding `w` it is `2 L w`. The dimers are the links that are
oriented against the charges.
-/

open Finset

namespace LGT.CubicDimer

/-! ### Orientations of the links of a lattice -/

section General

variable {V ι : Type*} [AddCommGroup V]

/-- An orientation of the links of a lattice: the link from the site `r` in the direction `i` points
in this direction if the value is `true`. -/
abbrev Orientation (V ι : Type*) : Type _ := V → ι → Bool

/-- Twice the flux of a link. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> rfl

theorem sign_le_one (b : Bool) : sign b ≤ 1 := by cases b <;> decide

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> rfl

/-- Twice the divergence of the flux at a site, where `u i` is the step in the direction `i`. -/
def divergence [Fintype ι] (u : ι → V) (e : Orientation V ι) (r : V) : ℤ :=
  ∑ i, (sign (e r i) - sign (e (r - u i) i))

/-- Twice the total flux in the direction `i`. -/
def flux [Fintype V] (e : Orientation V ι) (i : ι) : ℤ := ∑ r, sign (e r i)

/-- The four links of the plaquette at the site `r` in the directions `i` and `j`. -/
def plaquette (u : ι → V) (r : V) (i j : ι) : Set (V × ι) :=
  {(r, i), (r + u i, j), (r + u j, i), (r, j)}

open Classical in
/-- The second orientation arises from the first one if the links of a plaquette are oriented along
its boundary, in one of the two senses `t`, and all four are reversed. -/
def IsFlip (u : ι → V) (e e' : Orientation V ι) : Prop :=
  ∃ (r : V) (i j : ι) (t : Bool), i ≠ j ∧ e r i = t ∧ e (r + u i) j = t ∧ e (r + u j) i = !t ∧
    e r j = !t ∧ ∀ s k, e' s k = if (s, k) ∈ plaquette u r i j then !e s k else e s k

/-- A flip does not change the total fluxes. -/
theorem IsFlip.flux_eq [Fintype V] {u : ι → V} {e e' : Orientation V ι} (h : IsFlip u e e')
    (k : ι) : flux e' k = flux e k := by
  classical
  obtain ⟨r, i, j, t, hij, h1, h2, h3, h4, h'⟩ := h
  have pair (a b : V) (hab : a ≠ b) (hs : sign (e a k) + sign (e b k) = 0)
      (hk : ∀ s, (s, k) ∈ plaquette u r i j ↔ s = a ∨ s = b) : flux e' k = flux e k := by
    rw [← sub_eq_zero, flux, flux, ← sum_sub_distrib,
      ← sum_subset (subset_univ {a, b}), sum_pair hab]
    · rw [h', h', ite_eq_left ((hk a).2 (.inl rfl)), ite_eq_left ((hk b).2 (.inr rfl)), sign_not,
        sign_not]
      linear_combination -2 * hs
    · intro s _ hs
      rw [h', ite_eq_right, sub_self]
      rw [hk]
      simpa using hs
  by_cases hki : k = i
  · subst hki
    refine pair r (r + u j) (fun h ↦ ?_) (by rw [h1, h3]; cases t <;> rfl) fun s ↦ ?_
    · rw [← h, h1] at h3
      cases t <;> simp at h3
    · simp [plaquette, hij]
  · by_cases hkj : k = j
    · subst hkj
      refine pair (r + u i) r (fun h ↦ ?_) (by rw [h2, h4]; cases t <;> rfl) fun s ↦ ?_
      · rw [h, h4] at h2
        cases t <;> simp at h2
      · simp [plaquette, hki]
    · refine sum_congr rfl fun s _ ↦ ?_
      rw [h', ite_eq_right]
      simp [plaquette, hki, hkj]

/-- All links reversed. -/
def reverse (e : Orientation V ι) : Orientation V ι := fun r i ↦ !e r i

omit [AddCommGroup V] in
theorem reverse_reverse (e : Orientation V ι) : reverse (reverse e) = e := by
  ext r i
  simp [reverse]

theorem divergence_reverse [Fintype ι] (u : ι → V) (e : Orientation V ι) (r : V) :
    divergence u (reverse e) r = -divergence u e r := by
  simp only [divergence, reverse, sign_not, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

omit [AddCommGroup V] in
theorem flux_reverse [Fintype V] (e : Orientation V ι) (i : ι) :
    flux (reverse e) i = -flux e i := by
  simp [flux, reverse]

end General

/-! ### The layers -/

/-- The sites of a layer. -/
abbrev Site (a b : ℕ) : Type := ZMod a × ZMod b

/-- The two steps in a layer. -/
def step (a b : ℕ) : Fin 2 → Site a b := ![(1, 0), (0, 1)]

/-- The sign `(-1)^x`. It is alternating on a cycle of even length. -/
def parity {a : ℕ} (x : ZMod a) : ℤ := (-1) ^ x.val

/-- The states of a layer with the charges `s (-1)^{x + y}`: the two-dimensional dimer model on a
torus. -/
def Layer (a b : ℕ) (s : ℤ) : Type :=
  {e : Orientation (Site a b) (Fin 2) //
    ∀ r, divergence (step a b) e r = 2 * (s * (parity r.1 * parity r.2))}

variable {a b c : ℕ}

instance [NeZero a] [NeZero b] (s : ℤ) : Finite (Layer a b s) := Subtype.finite

/-! ### The cubic lattice -/

/-- The sites of the cubic lattice, as the sites `(r, z)` with `r` in a layer. -/
abbrev Site3 (a b c : ℕ) : Type := Site a b × ZMod c

/-- The three steps of the cubic lattice. -/
def step3 (a b c : ℕ) : Fin 3 → Site3 a b c := ![((1, 0), 0), ((0, 1), 0), (0, 1)]

/-- Gauss's law with the static charges `(-1)^{x + y + z}`, the cubic dimer model. -/
def IsDimerState (e : Orientation (Site3 a b c) (Fin 3)) : Prop :=
  ∀ r, divergence (step3 a b c) e r = 2 * (parity r.2 * (parity r.1.1 * parity r.1.2))

/-- The layer at the height `z`. -/
def layer (e : Orientation (Site3 a b c) (Fin 3)) (z : ZMod c) : Orientation (Site a b) (Fin 2) :=
  fun r i ↦ e (r, z) i.castSucc

/-- The orientation of the cubic lattice with given layers and all links in the direction `z`
upwards. -/
def stack (f : ZMod c → Orientation (Site a b) (Fin 2)) : Orientation (Site3 a b c) (Fin 3) :=
  fun r ↦ Fin.snoc (α := fun _ ↦ Bool) (f r.2 r.1) true

theorem layer_stack (f : ZMod c → Orientation (Site a b) (Fin 2)) : layer (stack f) = f := by
  ext z r i
  simp [layer, stack]

theorem stack_layer {e : Orientation (Site3 a b c) (Fin 3)} (h : ∀ r, e r 2 = true) :
    stack (layer e) = e := by
  ext r i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp only [stack, Fin.snoc_last]
    exact (h r).symm
  · simp [stack, layer]

theorem step3_castSucc (i : Fin 2) : step3 a b c i.castSucc = (step a b i, 0) := by
  fin_cases i <;> rfl

theorem divergence_eq_layer {e : Orientation (Site3 a b c) (Fin 3)} (h : ∀ r, e r 2 = true)
    (r : Site a b) (z : ZMod c) :
    divergence (step3 a b c) e (r, z) = divergence (step a b) (layer e z) r := by
  rw [divergence, Fin.sum_univ_castSucc, divergence]
  have h1 : (Fin.last 2) = (2 : Fin 3) := rfl
  rw [h1, h, h, sub_self, add_zero]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [step3_castSucc, Prod.mk_sub_mk, sub_zero]
  rfl

theorem flux_castSucc [NeZero a] [NeZero b] [NeZero c] (e : Orientation (Site3 a b c) (Fin 3))
    (i : Fin 2) : flux e i.castSucc = ∑ z, flux (layer e z) i :=
  Fintype.sum_prod_type_right _

/-- The winding along `z` is maximal exactly if all links in this direction point upwards. -/
theorem flux_eq_card_iff [NeZero a] [NeZero b] [NeZero c] (e : Orientation (Site3 a b c) (Fin 3)) :
    flux e 2 = Fintype.card (Site3 a b c) ↔ ∀ r, e r 2 = true := by
  have h1 : (Fintype.card (Site3 a b c) : ℤ) = ∑ _r : Site3 a b c, 1 := by simp
  rw [flux, h1, sum_eq_sum_iff_of_le fun r _ ↦ sign_le_one _]
  refine ⟨fun h r ↦ ?_, fun h r _ ↦ by rw [h]; rfl⟩
  have := h r (mem_univ _)
  cases h2 : e r 2
  · rw [h2] at this; exact absurd this (by decide)
  · rfl

/-- **In the sector of maximal winding a flip acts on a single layer**, by a flip of the
two-dimensional model, and the links in the direction `z` do not change. -/
theorem IsFlip.exists_layer {e e' : Orientation (Site3 a b c) (Fin 3)}
    (h : IsFlip (step3 a b c) e e') (he : ∀ r, e r 2 = true) :
    (∀ r, e' r 2 = true) ∧ ∃ z, IsFlip (step a b) (layer e z) (layer e' z) ∧
      ∀ z', z' ≠ z → layer e' z' = layer e z' := by
  classical
  obtain ⟨⟨r, z⟩, i, j, t, hij, h1, h2, h3, h4, h'⟩ := h
  have hi : i ≠ 2 := by
    rintro rfl
    rw [he] at h1 h3
    simp [← h1] at h3
  have hj : j ≠ 2 := by
    rintro rfl
    rw [he] at h2 h4
    simp [← h2] at h4
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show i ≠ Fin.last 2 from hi)
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last 2 from hj)
  simp only [step3_castSucc, Prod.mk_add_mk, add_zero] at h2 h3
  have hmem (s : Site a b) (z' : ZMod c) (k : Fin 2) :
      ((s, z'), k.castSucc) ∈ plaquette (step3 a b c) (r, z) i.castSucc j.castSucc ↔
        z' = z ∧ (s, k) ∈ plaquette (step a b) r i j := by
    simp only [plaquette, step3_castSucc, Prod.mk_add_mk, add_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, Fin.castSucc_inj]
    tauto
  refine ⟨fun s ↦ ?_, z, ⟨r, i, j, t, fun h ↦ hij (congrArg _ h), h1, h2, h3, h4, fun s k ↦ ?_⟩,
    fun z' hz' ↦ ?_⟩
  · rw [h', ite_eq_right, he]
    simp [plaquette, Ne.symm hi, Ne.symm hj]
  · simp only [layer, h', hmem, true_and]
  · ext s k
    simp only [layer, h', hmem, hz', false_and, ite_false]

/-- **The fluxes of each layer are conserved.** -/
theorem layerFlux_eq_of_isFlip [NeZero a] [NeZero b] {e e' : Orientation (Site3 a b c) (Fin 3)}
    (h : IsFlip (step3 a b c) e e') (he : ∀ r, e r 2 = true) (z : ZMod c) :
    flux (layer e' z) = flux (layer e z) := by
  obtain ⟨-, z', h1, h2⟩ := h.exists_layer he
  by_cases hz : z = z'
  · subst hz
    exact funext h1.flux_eq
  · rw [h2 z hz]

/-- The sector of the cubic dimer model with maximal winding along `z` and the winding zero in the
two other directions, `(0, 0, W_z^max)` in the source. -/
def MaximalSector (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] : Type :=
  {e : Orientation (Site3 a b c) (Fin 3) // IsDimerState e ∧
    flux e 2 = Fintype.card (Site3 a b c) ∧ ∀ i : Fin 2, flux e i.castSucc = 0}

/-- **The states of the sector are the stacks of states of the layers** with total flux zero. -/
def sectorEquiv [NeZero a] [NeZero b] [NeZero c] : MaximalSector a b c ≃
    {f : ∀ z : ZMod c, Layer a b (parity z) // ∀ i, ∑ z, flux (f z).val i = 0} where
  toFun e := ⟨fun z ↦ ⟨layer e.val z, fun r ↦ by
      rw [← divergence_eq_layer ((flux_eq_card_iff _).1 e.property.2.1)]
      exact e.property.1 (r, z)⟩, by
    intro i
    rw [← flux_castSucc]
    exact e.property.2.2 i⟩
  invFun f := ⟨stack fun z ↦ (f.val z).val, by
    have h0 (r) : stack (fun z ↦ (f.val z).val) r 2 = true :=
      Fin.snoc_last (α := fun _ ↦ Bool) _ _
    refine ⟨fun r ↦ ?_, (flux_eq_card_iff _).2 h0, fun i ↦ ?_⟩
    · rw [show r = (r.1, r.2) from rfl, divergence_eq_layer h0, layer_stack]
      exact (f.val r.2).property r.1
    · rw [flux_castSucc, layer_stack]
      exact f.property i⟩
  left_inv e := Subtype.ext (stack_layer ((flux_eq_card_iff _).1 e.property.2.1))
  right_inv f := by
    apply Subtype.ext
    funext z
    exact Subtype.ext (congrFun (layer_stack fun z ↦ (f.val z).val) z)

instance [NeZero a] [NeZero b] [NeZero c] : Finite (MaximalSector a b c) := Subtype.finite

end LGT.CubicDimer
