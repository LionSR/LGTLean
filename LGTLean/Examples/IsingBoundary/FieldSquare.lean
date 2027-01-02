/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.BlockBox
import LGTLean.Examples.IsingEvenGap

/-!
# The diagonal energies of periodic squares of consecutive widths

For a spin configuration `U` on the periodic square `(ℤ/L)²`, with signs `Z_p = sgn (U p) = ±1`, the
diagonal part of the Ising energy in a longitudinal field `u` (with its sign reversed) is
`W_L(U) = −a ∑_{⟨p,q⟩} (1 − Z_p Z_q) + u ∑_p Z_p`, in the code
`isingPotential (fun _ ↦ 1) a U + u * spinTotal U`.

Let `L ≤ N ≤ L + 1` and embed `(ℤ/L)²` in `(ℤ/N)²` by the representatives in `[0, L)`. The
restriction of a configuration `U` on the larger square then satisfies
`|W_N(U) − W_L(U|)| ≤ 6L (4a + u)` for `a, u ≥ 0`. Indeed at the sites of the square `[0, L − 1)²`
the contributions agree, the two squares together have at most `6L` other sites, and each site
contributes at most `4a + u`.

## Main definitions

* `LGT.Ising.Boundary.squareInclusion`: the embedding of the smaller square.
* `LGT.Ising.Boundary.siteValue`: the contribution of a site and its two forward bonds.

## Main results

* `LGT.Ising.Boundary.square_energy_bound`: the bound above.
-/

open LGT.GroupElement (sgn)
open Filter Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L N : ℕ} [NeZero L] [NeZero N] {a u : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕎" => Fin 2 → ZMod N
local notation "ℤ₂" => Multiplicative (ZMod 2)
local notation "D" => boxSites L 0 (L - 1)

/-- For `L ≤ N`, the embedding of `(ℤ/L)²` in `(ℤ/N)²` by the representatives in `[0, L)`. -/
def squareInclusion (h : L ≤ N) : (𝕍) ↪ (𝕎) where
  toFun p i := (p i).val
  inj' p q he := by
    funext i
    apply ZMod.val_injective L
    simpa only [ZMod.val_natCast_of_lt ((p i).val_lt.trans_le h),
      ZMod.val_natCast_of_lt ((q i).val_lt.trans_le h)] using
        congrArg ZMod.val (congrFun he i)

omit [NeZero N] in
/-- At the sites of `[0, L − 1)²` the embedding commutes with a step in either direction. -/
theorem squareInclusion_step (h : L ≤ N) {p : 𝕍} (hp : p ∈ D) (i : Fin 2) :
    squareInclusion h (p + Pi.single i 1) = squareInclusion h p + Pi.single i 1 := by
  rw [mem_boxSites (Nat.sub_le L 1)] at hp
  funext j
  change (((p j + (Pi.single i 1 : 𝕍) j).val : ℕ) : ZMod N) =
    ((p j).val : ZMod N) + (Pi.single i 1 : 𝕎) j
  by_cases he : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
    have hi := hp i
    have hh : (p i).val + 1 < L := by omega
    have he : p i + 1 = ((p i).val + 1 : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [he, ZMod.val_natCast_of_lt hh, Nat.cast_add, Nat.cast_one]
  rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, add_zero, add_zero]

/-- The contribution `u Z_p − a ∑_i (1 − Z_p Z_{p + e_i})` of the site `p` and its two forward
bonds. -/
def siteValue (a u : ℝ) (U : (𝕍) → ℤ₂) (p : 𝕍) :=
  u * sgn (U p) - a * ∑ i : Fin 2, (1 - sgn (U p) * sgn (U (p + Pi.single i 1)))

/-- The contributions of the sites add up to the diagonal energy
`isingPotential (fun _ ↦ 1) a U + u * spinTotal U`. -/
theorem sum_siteValue (a u : ℝ) (U : (𝕍) → ℤ₂) :
    ∑ p, siteValue a u U p = isingPotential (fun _ ↦ 1) a U + u * spinTotal U := by
  unfold siteValue
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, isingPotential_eq, spinTotal]
  rw [sum_comm (s := univ) (t := (univ : Finset (Fin 2)))]
  ring

omit [NeZero L] in
/-- For `a, u ≥ 0` the contribution of a site has absolute value at most `4a + u`. -/
theorem siteValue_bound (ha : 0 ≤ a) (hu : 0 ≤ u) (U : (𝕍) → ℤ₂) (p : 𝕍) :
    |siteValue a u U p| ≤ 4 * a + u := by
  rw [siteValue, Fin.sum_univ_two]
  rcases GroupElement.sgn_eq (U p) with he | he <;>
    rcases GroupElement.sgn_eq (U (p + Pi.single 0 1)) with h₁ | h₁ <;>
    rcases GroupElement.sgn_eq (U (p + Pi.single 1 1)) with h₂ | h₂ <;>
    rw [he, h₁, h₂, abs_le] <;> constructor <;> linarith

private theorem abs_tail {X : Type*} [Fintype X] (s : Finset X)
    {f : X → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∑ x, f x - ∑ x ∈ s, f x| ≤ ((Fintype.card X : ℝ) - s.card) * C := by
  classical
  rw [← sum_sdiff_eq_sub (subset_univ s)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ hf x).trans (le_of_eq ?_))
  rw [sum_const, card_sdiff_of_subset (subset_univ s), card_univ, nsmul_eq_mul,
    Nat.cast_sub (card_le_univ s)]

/-- For `L ≤ N ≤ L + 1` and `a, u ≥ 0`, the diagonal energy of a configuration on `(ℤ/N)²` and that
of its restriction to `(ℤ/L)²` differ by at most `6L (4a + u)`. -/
theorem square_energy_bound (h : L ≤ N) (hn : N ≤ L + 1)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (U : (𝕎) → ℤ₂) :
    |(isingPotential (fun _ ↦ 1) a U + u * spinTotal U) -
      (isingPotential (fun _ ↦ 1) a (U ∘ squareInclusion h) +
        u * spinTotal (U ∘ squareInclusion h))|
        ≤ 6 * L * (4 * a + u) := by
  let e := squareInclusion h
  have he : ∑ p ∈ (D).image e, siteValue a u U p = ∑ p ∈ D, siteValue a u (U ∘ e) p := by
    rw [sum_image e.injective.injOn]
    refine sum_congr rfl fun p hp ↦ ?_
    simp only [siteValue, Function.comp_apply, e, squareInclusion_step h hp]
  rw [← sum_siteValue, ← sum_siteValue]
  have h₁ := abs_tail ((D).image e) (siteValue_bound ha hu U)
  have h₂ := abs_tail (D) (siteValue_bound ha hu (U ∘ e))
  rw [he, card_image_of_injective _ e.injective] at h₁
  refine (abs_sub_le _ (∑ p ∈ D, siteValue a u (U ∘ e) p) _).trans ?_
  rw [abs_sub_comm (∑ p ∈ D, siteValue a u (U ∘ e) p) (∑ p, siteValue a u (U ∘ e) p)]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hl := NeZero.one_le (n := L)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin,
    card_boxSites 0 (Nat.sub_le L 1), Nat.sub_zero, Nat.cast_pow, Nat.cast_sub hl, Nat.cast_one]
  have hn' : (N : ℝ) ≤ L + 1 := by exact_mod_cast hn
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg N) hn' 2]

end LGT.Ising.Boundary
