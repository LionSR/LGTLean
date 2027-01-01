/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.State
import LGTLean.Models.PureGauge.Double.VertexGauge

/-!
# Removing one pin by a star projection

For a fixed position on the smaller orbit, exactly one term in
the group average obeys an extra pin when there is already an anchor.
This is where connectedness is used.
-/

open Matrix Finset LGT.GroupElement ManyBody

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}

variable [DecidableEq V] [Fintype G]

theorem fixed (hv : v ∉ S) : vertexAverage Λ v (wave G Λ S) = wave G Λ S := by
  classical
  ext x
  have he (g : G) : wave G Λ S (gaugeAct (Λ := Λ) (Pi.mulSingle v g) x) = wave G Λ S x := by
    simp [wave, indicatorWave, single_off hv]
  change (Fintype.card G : ℂ)⁻¹ * ∑ g : G, wave G Λ S
    (gaugeAct (Λ := Λ) (Pi.mulSingle v g) x) = _
  simp only [he, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := G)) _

private theorem sum_at (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hs : S.Nonempty)
    (hv : v ∉ S) (hk : ∀ i ∈ S, k i = 1) :
    ∑ g : G, wave G Λ (insert v S)
      (gaugeAct (Λ := Λ) (Pi.mulSingle v g) (gaugeAct (Λ := Λ) k 1)) = 1 := by
  have hh (g : G) :
      Allows Λ (insert v S) (gaugeAct (Λ := Λ) (Pi.mulSingle v g)
        (gaugeAct (Λ := Λ) k 1)) ↔ g = (k v)⁻¹ := by
    have h (i : V) (hi : i ∈ S) : ((Pi.mulSingle v g : V → G) * k) i = 1 := by
      have hn : i ≠ v := fun he ↦ hv (he ▸ hi)
      simp [Pi.mulSingle_eq_of_ne hn, hk i hi]
    rw [gaugeAct_gaugeAct, insert_iff hΛ hs h, Pi.mul_apply, Pi.mulSingle_eq_same,
      mul_eq_one_iff_eq_inv]
  rw [sum_eq_single_of_mem (k v)⁻¹ (mem_univ _)]
  · exact wave_eq ((hh _).2 rfl)
  exact fun g _ hg ↦ wave_zero ((hh g).not.2 hg)

/-- The group average on the unnormalized wave. This formula is the
same for abelian groups and groups with no one-dimensional charges. -/
theorem release (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hs : S.Nonempty) (hv : v ∉ S) :
    vertexAverage Λ v (wave G Λ (insert v S)) = (Fintype.card G : ℂ)⁻¹ • wave G Λ S := by
  ext x
  apply congrArg ((Fintype.card G : ℂ)⁻¹ * ·)
  change ∑ g : G, wave G Λ (insert v S)
    (gaugeAct (Λ := Λ) (Pi.mulSingle v g) x) = wave G Λ S x
  by_cases hx : Allows Λ S x
  · rw [wave_eq hx]
    obtain ⟨k, hk, rfl⟩ := hx
    exact sum_at hΛ hs hv hk
  rw [wave_zero hx]
  exact sum_eq_zero fun g _ ↦ wave_zero fun hy ↦
    hx ((single_off hv g).1 (hy.restrict (subset_insert ..)))

omit [DecidableEq V] [Fintype G] in
theorem flat [DecidableEq G] (p : Λ.Path v v) : flatPart Λ p (wave G Λ S) = wave G Λ S := by
  ext x
  change (if p.holonomy x = 1 then wave G Λ S x else 0) = _
  split
  · rfl
  next hn =>
    apply Eq.symm
    apply wave_zero
    rintro ⟨k, -, rfl⟩
    exact hn (by rw [holonomy_gaugeAct, Lattice.Path.holonomy_one, mul_one, mul_inv_cancel])

end LGT.QuantumDouble.Pinned

end
