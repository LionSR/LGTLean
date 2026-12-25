/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.Stator

/-!
# The `ℤ_N` Q-stator and P-stator

For `ℤ_N` the source writes the link operators as `P |m⟩ = e^{2πim/N} |m⟩` and the cyclic
shift `Q |m⟩ = |m + 1⟩`, with `P^N = Q^N = 1`. The control is a copy of the link, `ZMod N → 𝕜`,
initially in the uniform state `|in⟩ ∝ Σ_m |m̃⟩`, fixed by `Q̃`. The interaction
`𝒰_i = Σ_m Q_i^m ⊗ |m̃⟩⟨m̃|` creates the Q-stator `S_Q = 𝒰_i |in⟩ = Σ_m c Q_i^m ⊗ |m̃⟩`, with
`c = 1/√N` in the source, and `Q̃ S_Q = S_Q Q_i†`. Conjugating the control by a unitary `Ṽ_D`
with `Q̃ = Ṽ_D† P̃ Ṽ_D` gives the P-stator `S_P = Ṽ_D S_Q`, with `P̃ S_P = S_P Q_i†`; it is used for
the gauge–matter interactions.

Here `Q_i` is any operator on the link with `Q_i^N = 1`; the relation is stated with
`Q_i^{N-1}`, which is `Q_i†` when `Q_i` is unitary (`LGT.Digital.conjTranspose_eq_pow_pred`). The
Fourier transform `Ṽ_D` enters only through its defining property.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the `ℤ_N`
operators (lines 806–813), the `ℤ_N` control, stator and interaction (lines 836–849), and the
`ℤ_3` Q-stator `Eq:Z3StatorQ`, its initial state `Eq:Z3StatorQIn`, the relation
`Eq:Z3StatorQRelation` and the P-stator (lines 880–924), stated here for every `N`.

## Main definitions

* `LGT.Digital.zmodShift` — the cyclic shift `Q̃ |m⟩ = |m + 1⟩`.
* `LGT.Digital.ctrlPow` — the interaction `𝒰_i = Σ_m Q^m ⊗ |m̃⟩⟨m̃|`.

## Main results

* `LGT.Digital.statorKraus_stator_ctrlPow` — `S_Q = Σ_m c Q^m ⊗ |m̃⟩`.
* `LGT.Digital.zmodShift_mulVec_const` — `Q̃ |in⟩ = |in⟩`.
* `LGT.Digital.isStatorEigenpair_ctrlPow` — `Q̃ S_Q = S_Q Q^{N-1}`.
* `LGT.Digital.isStatorEigenpair_ctrlPow_conjTranspose` — `Q̃ S_Q = S_Q Q†` for unitary `Q`.
* `LGT.Digital.isStatorEigenpair_pStator` — `P̃ S_P = S_P Q†`.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace Digital

variable {𝕜 a : Type*} [CommRing 𝕜] [Fintype a] [DecidableEq a] {N : ℕ}

variable (𝕜 N) in
/-- **The cyclic shift** `Q̃ |m⟩ = |m + 1⟩` on `ZMod N → 𝕜`. Source: arXiv:1607.08121,
lines 806–813. -/
def zmodShift : Matrix (ZMod N) (ZMod N) 𝕜 :=
  of fun m m' ↦ if m = m' + 1 then 1 else 0

/-- **The `ℤ_N` interaction** `𝒰_i = Σ_m Q^m ⊗ |m̃⟩⟨m̃|` of a link operator `Q` with the
control, the power of `Q` controlled by the control's state. Source: arXiv:1607.08121,
lines 846–849. -/
def ctrlPow (Q : Matrix a a 𝕜) : Matrix (a × ZMod N) (a × ZMod N) 𝕜 :=
  of fun p q ↦ if p.2 = q.2 then (Q ^ q.2.val) p.1 q.1 else 0

variable [NeZero N]

/-- **The `ℤ_N` initial state of the control is fixed by `Q̃`**: `Q̃ |in⟩ = |in⟩` for the uniform
state. Source: arXiv:1607.08121, lines 836–838. -/
theorem zmodShift_mulVec_const (c : 𝕜) : zmodShift 𝕜 N *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  funext m
  simp only [mulVec, dotProduct, zmodShift, of_apply, ite_mul, one_mul, zero_mul,
    ← sub_eq_iff_eq_add, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem stator_ctrlPow_apply (Q : Matrix a a 𝕜) (c : 𝕜) (i : a) (m : ZMod N) (k : a) :
    stator (ctrlPow Q) (fun _ ↦ c) (i, m) k = c * (Q ^ m.val) i k := by
  simp only [stator, Matrix.mul_apply, ctrlPow, attachKet_apply, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun i' _ hi' ↦ Finset.sum_eq_zero fun m' _ ↦ by simp [hi'])
    (by simp)]
  rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [Ne.symm hm']) (by simp)]
  simp [mul_comm]

/-- **The `ℤ_N` Q-stator** `S_Q = 𝒰_i |in⟩ = Σ_m c Q^m ⊗ |m̃⟩`: its Kraus operators are
`c Q^m`. With `Matrix.sum_attachKet_single_mul_statorKraus` this is `Eq:Z3StatorQ`
(arXiv:1607.08121, lines 840–845 and 883–887). -/
theorem statorKraus_stator_ctrlPow (Q : Matrix a a 𝕜) (c : 𝕜) (m : ZMod N) :
    statorKraus (stator (ctrlPow Q) (fun _ ↦ c)) m = c • Q ^ m.val := by
  ext i k
  rw [statorKraus_apply, stator_ctrlPow_apply, Matrix.smul_apply, smul_eq_mul]

omit [Fintype a] [DecidableEq a] in
theorem pow_val_sub_one {M : Type*} [Monoid M] {Q : M} (hQ : Q ^ N = 1) (m : ZMod N) :
    Q ^ (m - 1).val = Q ^ m.val * Q ^ (N - 1) := by
  have h1 : (m - 1 : ZMod N) = m + ((N - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub, sub_eq_add_neg]
  rw [← pow_add, h1, ZMod.val_add, ZMod.val_natCast,
    Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos N) one_pos), ← pow_eq_pow_mod _ hQ]

/-- **The eigenoperator relation of the Q-stator**, `Q̃ S_Q = S_Q Q^{N-1}`, where
`Q^{N-1} = Q†` for a unitary `Q`. Source: arXiv:1607.08121, lines 840–845 and
`Eq:Z3StatorQRelation` (lines 911–915). -/
theorem isStatorEigenpair_ctrlPow {Q : Matrix a a 𝕜} (hQ : Q ^ N = 1) (c : 𝕜) :
    IsStatorEigenpair (stator (ctrlPow Q) (fun _ ↦ c)) (Q ^ (N - 1)) (zmodShift 𝕜 N) := by
  ext ⟨i, m⟩ k
  have hL : (((1 : Matrix a a 𝕜) ⊗ₖ zmodShift 𝕜 N) * stator (ctrlPow Q) (fun _ ↦ c) :
      Matrix (a × ZMod N) a 𝕜) (i, m) k = c * (Q ^ (m - 1).val) i k := by
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, zmodShift, of_apply,
      Fintype.sum_prod_type, stator_ctrlPow_apply]
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun m' _ ↦ by
      simp [Ne.symm hi']) (by simp)]
    simp [← sub_eq_iff_eq_add]
  rw [hL, pow_val_sub_one hQ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stator_ctrlPow_apply, mul_assoc]

/-- For a unitary `Q` with `Q^N = 1`, `Q† = Q^{N-1}`. -/
theorem conjTranspose_eq_pow_pred [StarRing 𝕜] {Q : Matrix a a 𝕜}
    (hU : Qᴴ * Q = 1) (hQ : Q ^ N = 1) : Qᴴ = Q ^ (N - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [hk, pow_succ'] at hQ
  rw [hk, Nat.add_sub_cancel, ← Matrix.mul_one Qᴴ, ← hQ, ← Matrix.mul_assoc, hU,
    Matrix.one_mul]

/-- **The Q-stator relation with the adjoint**, `Q̃ S_Q = S_Q Q†`, for a unitary `Q` with
`Q^N = 1`. Source: arXiv:1607.08121, lines 840–845 and `Eq:Z3StatorQRelation`
(lines 911–915). -/
theorem isStatorEigenpair_ctrlPow_conjTranspose [StarRing 𝕜] {Q : Matrix a a 𝕜}
    (hU : Qᴴ * Q = 1) (hQ : Q ^ N = 1) (c : 𝕜) :
    IsStatorEigenpair (stator (ctrlPow Q) (fun _ ↦ c)) Qᴴ (zmodShift 𝕜 N) := by
  rw [conjTranspose_eq_pow_pred hU hQ]
  exact isStatorEigenpair_ctrlPow hQ c

/-- **The P-stator** `S_P = Ṽ_D S_Q` and its eigenoperator relation `P̃ S_P = S_P Q†`, for a
unitary `Ṽ_D` of the control with `Q̃ = Ṽ_D† P̃ Ṽ_D`. Source: arXiv:1607.08121, lines
899–900 and 916–923. -/
theorem isStatorEigenpair_pStator [StarRing 𝕜] {Q : Matrix a a 𝕜} (hU : Qᴴ * Q = 1)
    (hQ : Q ^ N = 1) (c : 𝕜) {V P : Matrix (ZMod N) (ZMod N) 𝕜} (hV : Vᴴ * V = 1)
    (hPQ : zmodShift 𝕜 N = Vᴴ * P * V) :
    IsStatorEigenpair (((1 : Matrix a a 𝕜) ⊗ₖ V) * stator (ctrlPow Q) (fun _ ↦ c)) Qᴴ P := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have h := (isStatorEigenpair_ctrlPow_conjTranspose hU hQ c).ancilla_conj hV
  rwa [hPQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV', Matrix.one_mul, Matrix.mul_assoc,
    hV', Matrix.mul_one] at h

end Digital

end LGT
