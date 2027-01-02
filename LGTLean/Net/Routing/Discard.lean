/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Padding
import QICLean.Circuit.Core.Parallel

/-!
# Discarding the unused slots of every register

Each site of a finite set `S` holds a word of `b ≥ 1` symbols of a finite alphabet `G` with a
distinguished symbol `1`. The channel `discard G hb` at one site is the partial trace over all
slots but the slot zero. Its Kraus operators are labelled by words `z`: the operator `z` maps the
basis word `x` to its symbol `x 0` if the word `rest x`, in which the slot zero is reset to `1`,
equals `z`, and to zero otherwise. The channel `forget S G hb` does this at every site.

For a wave function `v` on `S → G` let `clean b v` be the state with `v` in the slots zero and all
other slots in the basis state `1`. Of all Kraus operators of `forget` only the one labelled by
words of ones does not annihilate it. Hence

    forget (|clean b v⟩⟨clean b w|) = |v⟩⟨w|

for all `v` and `w`, so that discarding unused slots preserves coherences.

## Main definitions

* `ManyBody.Routing.discard`, `ManyBody.Routing.forget`: the partial trace at one site and at all
  sites.

## Main results

* `ManyBody.Routing.isTP_discard`: the partial trace is trace preserving.
* `ManyBody.Routing.forget_clean`: the displayed identity.
-/

open Finset Matrix QuantumCircuit

noncomputable section

namespace ManyBody.Routing

variable {S G : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  [One G] {b : ℕ}

/-- The word `x` with the symbol in the slot zero replaced by `1`. -/
def rest (x : Fin b → G) (i : Fin b) := if i.val = 0 then 1 else x i

omit [Fintype G] [DecidableEq G] in
/-- For a padded symbol the slots other than zero contain only `1`. -/
theorem rest_pad (g : G) : rest (pad b g) = 1 := by
  ext i
  by_cases h : i.val = 0 <;> simp [rest, pad, h]

omit [Fintype G] [DecidableEq G] in
/-- Two words that agree in the slot zero and in all other slots are equal. -/
theorem rest_ext (hb : 0 < b) {x y : Fin b → G} (h : rest x = rest y)
    (hg : x ⟨0, hb⟩ = y ⟨0, hb⟩) : x = y := by
  funext i
  by_cases hi : i.val = 0
  · rw [show i = ⟨0, hb⟩ from Fin.ext hi, hg]
  · simpa [rest, hi] using congrFun h i

/-- The partial trace over all slots of a word except the slot zero, as a Kraus family. The Kraus
operator with label `z` keeps the symbol in the slot zero if the other slots contain the word `z`.
-/
def discard (G : Type) [Fintype G] [DecidableEq G] [One G] (hb : 0 < b) :
    KrausFamily (Fin b → G) G :=
  ⟨Fin b → G, fun z ↦ .of fun g x ↦
    if z = rest x then if g = x ⟨0, hb⟩ then 1 else 0 else 0⟩

/-- The partial trace over the unused slots is trace preserving. -/
theorem isTP_discard (hb : 0 < b) : (discard G hb).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  ext x y
  rw [Matrix.sum_apply]
  simp only [discard, Matrix.mul_apply, conjTranspose_apply, of_apply]
  rw [sum_eq_single (rest x)]
  · rw [sum_eq_single (x ⟨0, hb⟩)]
    · by_cases h : x = y
      · subst y
        simp
      rw [one_apply_ne h]
      by_cases h₁ : rest x = rest y
      · have h₂ : x ⟨0, hb⟩ ≠ y ⟨0, hb⟩ := fun he ↦ h (rest_ext hb h₁ he)
        simp [h₁, h₂]
      simp [h₁]
    · intro g _ hg
      simp [hg]
    simp
  · intro z _ hz
    simp [hz]
  exact fun h ↦ (h (mem_univ _)).elim

/-- The partial trace over all slots except the slot zero, at every site. -/
def forget (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G] [One G]
    (hb : 0 < b) : KrausFamily (S → Fin b → G) (S → G) :=
  prodFamily (X := fun _ : S ↦ Fin b → G) (Y := fun _ ↦ G) (fun _ ↦ discard G hb)

/-- On a padded configuration the Kraus operator labelled by words of ones is the inverse of
padding, and every other Kraus operator vanishes. -/
theorem forget_embed (hb : 0 < b) (z : S → Fin b → G) (y y' : S → G) :
    (forget S G hb).op z y (embed b y') =
      if z = 1 then if y = y' then 1 else 0 else 0 := by
  change (∏ i, (discard G hb).op (z i) (y i) (pad b (y' i))) = _
  simp only [discard, of_apply, rest_pad]
  simp only [pad, ↓reduceIte]
  by_cases hz : z = 1
  · subst z
    simp only [Pi.one_apply, ↓reduceIte]
    by_cases hy : y = y'
    · simp [hy]
    rw [ite_eq_right hy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  rw [ite_eq_right hz]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)


/-- On a state with unused slots in the basis state `1`, the Kraus operator labelled by words of
ones returns the wave function, and every other Kraus operator gives zero. -/
theorem forget_mulVec (hb : 0 < b) (z : S → Fin b → G) (v : (S → G) → ℂ) :
    (forget S G hb).op z *ᵥ clean b v = if z = 1 then v else 0 := by
  funext y
  rw [mulVec, dotProduct, sum_eq_single_of_mem (embed b y) (mem_univ _),
    clean_embed hb, forget_embed]
  · split <;> simp
  intro x _ hx
  by_cases h : clean b v x = 0
  · rw [h, mul_zero]
  obtain ⟨y', rfl⟩ := clean_support h
  have he : y ≠ y' := fun e ↦ hx (congrArg (embed b) e.symm)
  simp [forget_embed, he]

/-- Discarding the unused slots maps the matrix `|clean b v⟩⟨clean b w|` to `|v⟩⟨w|`, for all wave
functions `v` and `w`. -/
theorem forget_clean (hb : 0 < b) (v w : (S → G) → ℂ) :
    (forget S G hb).map (vecMulVec (clean b v) (star (clean b w))) =
      vecMulVec v (star w) := by
  rw [KrausFamily.map_apply]
  let j : (forget S G hb).Index := (1 : S → Fin b → G)
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
    erw [forget_mulVec, forget_mulVec, ite_eq_left rfl, ite_eq_left rfl]
  intro z _ hz
  rw [mul_vecMulVec]
  erw [forget_mulVec, ite_eq_right hz]
  simp

end ManyBody.Routing

end
