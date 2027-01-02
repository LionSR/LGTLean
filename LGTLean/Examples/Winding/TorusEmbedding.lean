/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Extension
import LGTLean.Examples.Winding.TorusInput

/-!
# Gaussian domination on tori of odd side

Consider the transverse-field Ising model on the torus `(ℤ/L)²` with coupling `a ≥ 0`, field
`b ≥ 0` and signs at the seams, and let `score φ f` be the expectation in `φ` of minus the
periodic Hamiltonian in which the differences of neighbouring spins are shifted by a real field
`f` on the links (`LGT.Winding.score`). Let `ψ` be the ground state for the signs `s`. For every
`L ≥ 1` there is a constant `B` with

`score φ f ≤ B ‖φ‖²` for all `φ` and `f`, and `B - score ψ 0 ≤ 28aL`.

For even `L` this follows from reflections of the torus with the constant `8aL`. For odd `L` embed
the torus in the one of side `L + 1`. All links except a number proportional to `L` have the same
ends in both, and `LGT.Winding.score_bound_of_extension` gives the bound with the additional error
`20aL`.

## Main results

* `LGT.Ising.signed_shifted_score_deficit`: the statement above.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising

open GroupElement Z2 Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L M : ℕ} [NeZero L] [NeZero M]

local notation "𝕍" => Fin 2 → ZMod L
local notation "ℰ" => (Fin 2 → ZMod L) × Fin 2
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂
local notation "τ" => (fun g : ℤ₂ ↦ Multiplicative.ofAdd 1 * g)

omit [NeZero M] in
private theorem torus_inner_bonds (hL : L ≤ M) :
    ∃ (J : (𝕍) ↪ (Fin 2 → ZMod M)) (K : (ℰ) ↪ ((Fin 2 → ZMod M) × Fin 2))
      (A : Finset ℰ), (∀ e ∈ A, torusSrc (K e) = J (torusSrc e)) ∧
        (∀ e ∈ A, torusDst (K e) = J (torusDst e)) ∧
        Fintype.card (ℰ) ≤ A.card + 2 * L := by
  let J : (𝕍) ↪ (Fin 2 → ZMod M) := ⟨fun p μ ↦ ((p μ).val : ZMod M), by
    intro p q h
    funext μ
    have h' := congrArg ZMod.val (congrFun h μ)
    change ((↑(p μ).val : ZMod M)).val = ((↑(q μ).val : ZMod M)).val at h'
    rw [ZMod.val_natCast_of_lt ((p μ).val_lt.trans_le hL),
      ZMod.val_natCast_of_lt ((q μ).val_lt.trans_le hL)] at h'
    exact ZMod.val_injective _ h'⟩
  let K : (ℰ) ↪ ((Fin 2 → ZMod M) × Fin 2) := ⟨fun e ↦ (J e.1, e.2), fun x y h ↦
    Prod.ext (J.injective (congrArg Prod.fst h))
      (congrArg (fun q : (Fin 2 → ZMod M) × Fin 2 ↦ q.2) h)⟩
  let A := univ.filter (fun e : ℰ ↦ ¬ torusSign (-1) e = -1)
  refine ⟨J, K, A, fun _ _ ↦ rfl, ?_, ?_⟩
  · rintro ⟨p, ν⟩ he
    have h : p ν + 1 ≠ 0 := by
      intro h
      have ht := (mem_filter.mp he).2
      exact ht (by simp [torusSign, h])
    have hv : (p ν).val + 1 < L := by
      by_contra! h'
      have h₁ : (p ν).val.succ = L := by have := (p ν).val_lt; omega
      apply h
      rw [← ZMod.natCast_zmod_val (p ν), ← Nat.cast_succ, h₁, ZMod.natCast_self]
    funext μ
    change (↑(p μ).val : ZMod M) + (Pi.single ν 1 : Fin 2 → ZMod M) μ =
      (↑((p + Pi.single ν 1 : 𝕍) μ).val : ZMod M)
    by_cases hμ : μ = ν
    · subst μ
      rw [Pi.single_eq_same, Pi.add_apply, Pi.single_eq_same]
      have h₁ : (p ν + 1).val = (p ν).val + 1 := by
        simpa using ZMod.val_natCast_of_lt hv
      rw [h₁, Nat.cast_succ]
    simp [Pi.single_eq_of_ne hμ]
  · have h := card_negative_torusSign (L := L) (-1)
    have h' := card_filter_add_card_filter_not (s := (univ : Finset ℰ))
      (fun e ↦ torusSign (-1) e = -1)
    rw [card_univ] at h'
    unfold A
    omega

private theorem extended_score_bound (hL : L ≤ M) (hM : M ≤ L + 1) (hm : Even M)
    {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : ∀ ψ : 𝒮 → ℝ, score torusSrc torusDst sgn τ a b ψ 0 ≤ B * ∑ x, ψ x ^ 2)
    (ψ : 𝒮 → ℝ) (f : (ℰ) → ℝ) :
    score torusSrc torusDst sgn τ a b ψ f ≤ (B + 20 * a * L) * ∑ x, ψ x ^ 2 := by
  obtain ⟨J, K, A, hs, hd, hc⟩ := torus_inner_bonds hL
  have ht := score_bound_of_extension J K A hs hd ha hb
    (show ∀ g, |sgn g| ≤ 1 by intro g; rcases GroupElement.sgn_eq g with h | h <;> simp [h])
    (show Function.Involutive τ from by unfold Function.Involutive; decide)
    (torus_reflection_cut hm) hB ψ f
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hs : Fintype.card ((Fin 2 → ZMod M) × Fin 2) =
      M ^ 2 * 2 := by simp [ZMod.card]
  have hl : Fintype.card (ℰ) = L ^ 2 * 2 := by simp [ZMod.card]
  have hn := NeZero.pos L
  have h : Fintype.card (ℰ) + Fintype.card ((Fin 2 → ZMod M) × Fin 2) ≤
      2 * A.card + 10 * L := by
    rw [hl, hs]
    rw [hl] at hc
    nlinarith
  have h' : (Fintype.card (ℰ) : ℝ) + Fintype.card ((Fin 2 → ZMod M) × Fin 2) ≤
      2 * (A.card : ℝ) + 10 * L := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left h' ha]

/-- Let `ψ` be the ground state of the transverse-field Ising model on `(ℤ/L)²` with any signs at
the seams, `a, b ≥ 0`. For even or odd `L` there is a number `B` with `score φ f ≤ B ‖φ‖²` for all
real wave functions `φ` and all shifts `f` of the differences, and `B - score ψ 0 ≤ 28aL`, where
`score` is that of the periodic model. -/
theorem signed_shifted_score_deficit (s : Fin 2 → ℤˣ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {i : 𝒮}
    (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues j ≤
      (isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i) :
    ∃ B, (∀ (φ : 𝒮 → ℝ) f, score torusSrc torusDst sgn τ a b φ f ≤ B * ∑ x, φ x ^ 2) ∧
      B - score torusSrc torusDst sgn τ a b
        ((isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i) 0 ≤ 28 * a * L := by
  obtain ⟨B, hB, h⟩ := signed_score_deficit s ha hi
  refine ⟨B + 20 * a * L, ?_, by linarith only [h]⟩
  rcases Nat.even_or_odd L with he | ho
  · exact extended_score_bound le_rfl (Nat.le_succ _) he ha hb hB
  exact extended_score_bound (Nat.le_succ _) le_rfl (by
    obtain ⟨m, hm⟩ := ho
    exact ⟨m + 1, by omega⟩) ha hb hB

end LGT.Ising
