/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDStrongCoupling
import LGTLean.Examples.ReindexSpectrum
import LGTLean.Examples.StrongCouplingUntruncated

/-!
# Translations of the electric flux shift the spectrum by a constant

Let `H` be the untruncated Hamiltonian of arXiv:1503.02312v2, line 726, on a finite lattice: on
functions of the integer fluxes `l : E → ℤ` of the links it is the electric energy
`d(l) = (g²/2) ∑_e l_e²` plus, for every plaquette, the shifts of `l` by its boundary in both
directions with the coefficient `-1/(2 g²)` (`hamiltonianKS`; `hopData` contains the same data).

The plaquette terms commute with the translation `l ↦ l + w` by any fixed flux `w : E → ℤ`. Let
`S` and `S' = S + w` be sets of fluxes, and suppose that `d(l + w) = d(l) + c` for all `l ∈ S`.
Then all min–max values of `H` on the functions on `S'` are those on `S` plus `c`. The set `S` can
prescribe charges and a winding.

## Main results

* `LGT.CompactQED.minMaxValue_translate`: the min–max values.
* `LGT.CompactQED.groundEnergy_translate`: the ground energy.
-/

open Finset

noncomputable section

namespace LGT.CompactQED

open FluxTail Compression ZNLimit

variable {V E P : Type*} [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {pl : P → Σ v, Λ.Path v v} {g : ℝ} {w : E → ℤ}
  {S S' : Set (E → ℤ)} {c : ℝ} {k : ℕ}

/-- For a function `y` of the fluxes, `(H y)(l + w)` is `(H y(· + w))(l) + c y(l + w)`, if the
electric energy changes by `c` from `l` to `l + w` or `y(l + w) = 0`. -/
theorem act_translate (y : (E → ℤ) → ℂ) (l : E → ℤ)
    (he : y (l + w) ≠ 0 → (hopData Λ pl g).diag (l + w) = (hopData Λ pl g).diag l + c) :
    (hopData Λ pl g).act y (l + w) =
      (hopData Λ pl g).act (fun x ↦ y (x + w)) l + (c : ℂ) * y (l + w) := by
  have hd : ((hopData Λ pl g).diag (l + w) : ℂ) * y (l + w) =
      (hopData Λ pl g).diag l * y (l + w) + (c : ℂ) * y (l + w) := by
    by_cases h : y (l + w) = 0
    · simp [h]
    · rw [he h, Complex.ofReal_add, add_mul]
  rw [HopData.act, HopData.act, hd, add_right_comm]
  refine congrArg (· + (c : ℂ) * y (l + w)) ?_
  refine congrArg (((hopData Λ pl g).diag l : ℂ) * y (l + w) + ·) ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have ha (u t : E → ℤ) : Equiv.addRight u t = t + u := rfl
  simp only [hopData, Equiv.addRight_symm, ha]
  rw [add_right_comm l w, add_right_comm l w]

variable [Fintype V] [DecidableEq V]

private theorem hamiltonian_translate
    (hd : ∀ l ∈ S, (hopData Λ pl g).diag (l + w) = (hopData Λ pl g).diag l + c)
    (x : (E → ℤ) →₀ ℂ) (hx : ∀ l ∉ S, x l = 0) (l : E → ℤ) :
    hamiltonianKS Λ pl g (x.equivMapDomain (Equiv.addRight w)) (l + w) =
      hamiltonianKS Λ pl g x l + (c : ℂ) * x l := by
  let t := Equiv.addRight w
  let y := x.equivMapDomain t
  have hy (i) : y (i + w) = x i := congrArg x (t.symm_apply_apply i)
  have he : y (l + w) ≠ 0 → (hopData Λ pl g).diag (l + w) = (hopData Λ pl g).diag l + c :=
    fun h ↦ hd l (by_contra fun hn ↦ h ((hy l).trans (hx _ hn)))
  rw [hamiltonianKS_apply, hamiltonianKS_apply, act_translate y l he, hy,
    show (fun i ↦ y (i + w)) = ⇑x from funext hy]

/-- Let `S' = S + w`, and let the electric energy of `l + w` exceed that of `l` by `c` for all
`l ∈ S`. Then `a + c` bounds the form of `H` on some `(k + 1)`-dimensional space of functions on
`S'` if and only if `a` does on one of functions on `S`. -/
theorem mem_minMaxBounds_translate_iff (hs : ∀ l, l + w ∈ S' ↔ l ∈ S)
    (hd : ∀ l ∈ S, (hopData Λ pl g).diag (l + w) = (hopData Λ pl g).diag l + c) (a : ℝ) :
    a + c ∈ minMaxBounds (hamiltonianKS Λ pl g) S' k ↔
      a ∈ minMaxBounds (hamiltonianKS Λ pl g) S k := by
  have hf : Set.MapsTo (Equiv.addRight w) S S' := fun {l} ↦ (hs l).mpr
  refine ⟨fun h ↦ ?_, add_mem_minMaxBounds_of_reindex _ hf (hamiltonian_translate hd)⟩
  have hb (l) (hl : l ∈ S') : l + -w ∈ S := (hs _).mp (by rwa [neg_add_cancel_right])
  have he (l) (hl : l ∈ S') :
      (hopData Λ pl g).diag (l + -w) = (hopData Λ pl g).diag l + -c := by
    have hh := hd _ (hb l hl)
    rw [neg_add_cancel_right] at hh
    rw [hh, add_neg_cancel_right]
  have h' := add_mem_minMaxBounds_of_reindex (Equiv.addRight (-w))
    (show Set.MapsTo _ S' S from fun {l} ↦ hb l) (hamiltonian_translate he) h
  rwa [add_neg_cancel_right] at h'

/-- Let `S' = S + w`, and let the electric energy of `l + w` exceed that of `l` by `c` for all
`l ∈ S`. If `S` carries a `(k + 1)`-dimensional space of functions, the `k`-th min–max value on `S'`
is that on `S` plus `c`. -/
theorem minMaxValue_translate (hs : ∀ l, l + w ∈ S' ↔ l ∈ S)
    (hd : ∀ l ∈ S, (hopData Λ pl g).diag (l + w) = (hopData Λ pl g).diag l + c)
    (hne : (minMaxBounds (hamiltonianKS Λ pl g) S k).Nonempty) :
    minMaxValue (hamiltonianKS Λ pl g) S' k = minMaxValue (hamiltonianKS Λ pl g) S k + c := by
  have hb (A : Set (E → ℤ)) : BddBelow (minMaxBounds (hamiltonianKS Λ pl g) A k) :=
    ⟨_, fun _ he ↦ StrongCoupling.neg_le_of_mem_minMaxBounds_hamiltonianKS Λ pl he⟩
  have hf : Set.MapsTo (Equiv.addRight w) S S' := fun {l} ↦ (hs l).mpr
  refine le_antisymm (minMaxValue_le_add_of_reindex _ hf
    (hamiltonian_translate hd) hne (hb _)) ?_
  obtain ⟨a, ha⟩ := hne
  refine le_csInf ⟨_, (mem_minMaxBounds_translate_iff hs hd a).mpr ha⟩ fun r hr ↦ ?_
  refine le_sub_iff_add_le.mp (csInf_le (hb _) ?_)
  exact (mem_minMaxBounds_translate_iff hs hd _).mp (by rwa [sub_add_cancel])

omit [Fintype V] [DecidableEq V] in
/-- Let `S' = S + w`, `S` nonempty, and let the electric energy of `l + w` exceed that of `l` by `c`
for all `l ∈ S`. Then the ground energy on `S'` is that on `S` plus `c`. -/
theorem groundEnergy_translate [Finite V] (hs : ∀ l, l + w ∈ S' ↔ l ∈ S)
    (hd : ∀ l ∈ S, (hopData Λ pl g).diag (l + w) = (hopData Λ pl g).diag l + c)
    (hne : S.Nonempty) :
    (hopData Λ pl g).groundEnergy S' = (hopData Λ pl g).groundEnergy S + c := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨b, hb⟩ := hne
  have h0 : ∀ l, 0 ≤ (hopData Λ pl g).diag l := fun l ↦ by
    simp only [hopData]
    positivity
  rw [← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ pl g) h0
    (show S'.Nonempty from ⟨b + w, (hs b).mpr hb⟩),
    ← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ pl g) h0
    (show S.Nonempty from ⟨b, hb⟩)]
  exact minMaxValue_translate hs hd
    (minMaxBounds_nonempty _ (s := {b}) (by simpa using hb) (by simp))

end LGT.CompactQED
