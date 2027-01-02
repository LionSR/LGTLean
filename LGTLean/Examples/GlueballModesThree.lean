/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballInfiniteThree
import LGTLean.Models.YangMills.ModesThree

/-!
# The eigenvalues of the `SU(3)` band at each momentum

Let `M(k)` be the matrix of the first band of energies of pure `SU(3)` gauge theory on `ℤ^D`, for
the Hamiltonian `a ∑_e E_e² + β ∑_p (tr U_p + h.c.)`, `β` real. The hypothesis is
`IsGlueballSpectrumThree a β g δ σ M`: the eigenvalues of `M(k)` belong to the spectrum `σ` and
are matched, with multiplicity, with those of the second-order matrix `blochThree a β k` up to
`δ`.

For `D ≥ 3` the `D (D - 1)` eigenvalues of `blochThree a β k` are

* `evenCenter D a β`, independent of `k`, `D (D - 3) / 2` times;
* the `D` roots `e_i` of an explicit polynomial `evenSecular a β k`;
* `oddCenter D a β`, independent of `k`, `(D - 1) (D - 2) / 2` times;
* `oddMoving a β k`, `D - 1` times.

So the energies of the band are within `δ` of these. Even and odd refer to charge conjugation. For
`D = 2` there are two energies, one even and one odd.

## Main definitions

* `LGT.YangMills.ThreeMode`, `LGT.YangMills.modeEnergy`: the four families and their energies.

## Main results

* `LGT.YangMills.charpoly_modes`: the characteristic polynomial of the second-order matrix.
* `LGT.YangMills.IsGlueballSpectrumThree.modes`: the energies of the band for `D ≥ 3`.
* `LGT.YangMills.IsGlueballSpectrumThree.square`: the energies for `D = 2`.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

open Polynomial

/-- The labels of the `D (D - 1)` eigenvalues for `D ≥ 3`: `D (D - 3) / 2` even ones independent of
the momentum, `D` other even ones, `(D - 1) (D - 2) / 2` odd ones independent of the momentum, and
`D - 1` other odd ones. -/
abbrev ThreeMode (D : ℕ) :=
  Fin (D.choose 2 - D) ⊕ Fin D ⊕ Fin (D.choose 2 - (D - 1)) ⊕ Fin (D - 1)

/-- The second-order energies of the four families, where `e` lists the `D` roots of
`evenSecular a β k`. -/
def modeEnergy (a β : ℝ) (k : Fin D → ℝ) (e : Fin D → ℝ) : ThreeMode D → ℝ :=
  Sum.elim (fun _ ↦ evenCenter D a β) (Sum.elim e (Sum.elim (fun _ ↦ oddCenter D a β)
    (fun _ ↦ oddMoving a β k)))

/-- For `D ≥ 3`, the polynomial `evenSecular a β k` has `D` real roots `e_i`, and the characteristic
polynomial of `blochThree a β k` is the product of `X - modeEnergy a β k e i` over all labels `i`.
-/
theorem charpoly_modes (hD : 3 ≤ D) (a β : ℝ) (k : Fin D → ℝ) :
    ∃ e : Fin D → ℝ, evenSecular a β k = ∏ i, (X - C (e i : ℂ)) ∧
      (blochThree a β fun μ ↦ k μ).charpoly =
        ∏ i, (X - C (modeEnergy a β k e i : ℂ)) := by
  have h := affineGram_hermitian (evenCenter D a β) (evenHopping a β) (pairFactor 1 (plusWave k))ᴴ
  have he := (evenSecular_eq_charpoly a β k).trans h.charpoly_eq
  refine ⟨h.eigenvalues, he, ?_⟩
  rw [charpoly_blochThree, charpoly_evenThree hD, charpoly_oddThree (by omega), he]
  simp only [modeEnergy, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    Fintype.card_fin, mul_assoc]
  rfl

namespace IsGlueballSpectrumThree

variable {g δ : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}

/-- For `D ≥ 3` and every real momentum `k`, the eigenvalues of `M(k)`, with multiplicity, can be
labelled by `ThreeMode D` such that each belongs to the spectrum `σ` and differs from
`modeEnergy a β k e i` by at most `δ`, where `e` lists the roots of `evenSecular a β k`. -/
theorem modes (h : IsGlueballSpectrumThree a β g δ σ M) (hD : 3 ≤ D) (k : Fin D → ℝ) :
    ∃ (e : Fin D → ℝ) (E : ThreeMode D → ℝ),
      evenSecular a β k = ∏ i, (X - C (e i : ℂ)) ∧
      (M fun μ ↦ k μ).charpoly = ∏ i, (X - C (E i : ℂ)) ∧
      ∀ i, (E i : ℂ) ∈ σ ∧ |E i - modeEnergy a β k e i| ≤ δ := by
  obtain ⟨e, he, h1⟩ := charpoly_modes hD a β k
  obtain ⟨E, hE, h2⟩ := (h.matched k).label h1
  exact ⟨e, E, he, hE, fun i ↦
    ⟨(h.band k _ ((mem_spectrum_of_product_iff hE).2 ⟨i, rfl⟩)).1, h2 i⟩⟩

/-- For `D = 2` the matrix `M(k)` has two eigenvalues, which belong to the spectrum `σ`. The even
one differs from `evenSquare a β k`, and the odd one from `oddMoving a β k`, by at most `δ`. -/
theorem square {M : (Fin 2 → ℂ) → Matrix (Plane 2 × Bool) (Plane 2 × Bool) ℂ}
    (h : IsGlueballSpectrumThree a β g δ σ M) (k : Fin 2 → ℝ) :
    ∃ E : Bool → ℝ, (M fun μ ↦ k μ).charpoly = ∏ i, (X - C (E i : ℂ)) ∧
      (∀ i, (E i : ℂ) ∈ σ) ∧ |E false - evenSquare a β k| ≤ δ ∧
      |E true - oddMoving a β k| ≤ δ := by
  let e := fun i : Bool ↦ if i then oddMoving a β k else evenSquare a β k
  have h1 : (blochThree a β fun μ ↦ k μ).charpoly = ∏ i, (X - C (e i : ℂ)) := by
    rw [charpoly_blochThree_two]
    simp [e, mul_comm]
  obtain ⟨E, hE, h2⟩ := (h.matched k).label h1
  exact ⟨E, hE, fun i ↦ (h.band k _ ((mem_spectrum_of_product_iff hE).2 ⟨i, rfl⟩)).1,
    h2 false, h2 true⟩

end IsGlueballSpectrumThree

end LGT.YangMills

end
