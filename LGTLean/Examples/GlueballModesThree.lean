/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballInfiniteThree
import LGTLean.Models.YangMills.ModesThree

/-!
# Mode counts for the physical SU(3) band

Apply `IsGlueballSpectrumThree.modes` to the spectrum obtained in
`exists_glueball_dispersion_three`. The same labeling counts roots
at degeneracies. Flat branches refer to the prediction, not to
exactly constant energies beyond the controlled order.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

open Polynomial

/-- Even flat, even residual, odd flat and odd moving modes, respectively.
Used for D ≥ 3. -/
abbrev ThreeMode (D : ℕ) :=
  Fin (D.choose 2 - D) ⊕ Fin D ⊕ Fin (D.choose 2 - (D - 1)) ⊕ Fin (D - 1)

/-- Only `e`, the D roots of the symmetric secular polynomial, must be supplied. -/
def modeEnergy (a β : ℝ) (k : Fin D → ℝ) (e : Fin D → ℝ) : ThreeMode D → ℝ :=
  Sum.elim (fun _ ↦ evenCenter D a β) (Sum.elim e (Sum.elim (fun _ ↦ oddCenter D a β)
    (fun _ ↦ oddMoving a β k)))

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
  {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}

/-- **Mode counts with a certified error for every physical energy**.
In particular the two flat families have D(D−3)/2 and (D−1)(D−2)/2
members within error δ. No separation of the predictions is needed. -/
theorem modes (h : IsGlueballSpectrumThree a β g δ σ M) (hD : 3 ≤ D) (k : Fin D → ℝ) :
    ∃ (e : Fin D → ℝ) (E : ThreeMode D → ℝ),
      evenSecular a β k = ∏ i, (X - C (e i : ℂ)) ∧
      (M fun μ ↦ k μ).charpoly = ∏ i, (X - C (E i : ℂ)) ∧
      ∀ i, (E i : ℂ) ∈ σ ∧ |E i - modeEnergy a β k e i| ≤ δ := by
  obtain ⟨e, he, h1⟩ := charpoly_modes hD a β k
  obtain ⟨E, hE, h2⟩ := (h.matched k).label h1
  exact ⟨e, E, he, hE, fun i ↦
    ⟨(h.band k _ ((mem_spectrum_of_product_iff hE).2 ⟨i, rfl⟩)).1, h2 i⟩⟩

/-- There are only two modes on the square lattice. -/
theorem square {M : (Fin 2 → ℂ) → Matrix (Directions 2 × Bool) (Directions 2 × Bool) ℂ}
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
