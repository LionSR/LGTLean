/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDIntegralGradient
import LGTLean.Gauge.Lattices.SlabField
import LGTLean.Reduction.FiniteVolumeGap

/-!
# A uniform physical gap and arbitrarily large fluxes

Take compact QED with its full plaquette term as in arXiv:1503.02312v2, line 726,
at the fixed coupling `g = 5`. Put opposite unit charges in the two halves of the
square. The physical ground vector has a gap greater than 48, and each individual
link carries its classical flux with probability at least 99 percent. In particular
the physical gap cannot bound even a median of the absolute flux, uniformly in
the box, for prescribed static charges of magnitude one.

The gap is the variational bound on the finite-support core in the specified
Gauss sector. Each probability bound concerns a single link, with the same
state for all links. The Hamiltonian has no matter degrees of freedom.
-/

open scoped lp
open Finset Real

noncomputable section

namespace LGT.CompactQED

open FluxTail

variable {L : ℕ}

private theorem vacuum_link_weight {Ω : ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ)}
    (hn : ‖Ω‖ = 1)
    (he : ∀ l, (hopData (hypercubicOpen L 2) hypercubicOpenSquare 5).act Ω l =
      ((hopData (hypercubicOpen L 2) hypercubicOpenSquare 5).groundEnergy Set.univ : ℂ) * Ω l)
    (e : HypercubicOpenLink L 2) : 99 / 100 ≤ ‖cut {x | x e = 0} Ω‖ ^ 2 := by
  have hr : √(2 : ℝ) ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hc : ‖cut {l : HypercubicOpenLink L 2 → ℤ | (1 : ℤ) ≤ |l e|} Ω‖ ^ 2 ≤ 1 / 100 := by
    refine (norm_sq_cut_flux_le (n := 2) (M := 1) (by norm_num) hn he
      (fun p t ↦ abs_flow_hypercubicOpenPlaquette_le p.val t) (by norm_num)
      card_filter_flow_hypercubicOpenSquare_le (by push_cast; linarith) e).trans ?_
    have h₁ : exp 1 * √(2 : ℝ) / ((5 : ℝ) ^ 2 * (1 : ℕ)) ≤ 6 / 25 := by
      have h₂ : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h₃ := mul_le_mul h₂ hr (Real.sqrt_nonneg _) (by norm_num)
      push_cast
      linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) (by norm_num)).trans
      (by norm_num)
  have h := norm_cut_sq_add_norm_cut_compl_sq {x | x e = 0} Ω
  have hs : {x : HypercubicOpenLink L 2 → ℤ | x e = 0}ᶜ =
      {l : HypercubicOpenLink L 2 → ℤ | (1 : ℤ) ≤ |l e|} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred, le_abs]
    omega
  rw [hs, hn] at h
  linarith

/-- With the magnetic term present, the gap stays uniformly positive in the
slab sector and the flux at each link takes its classical value with probability
at least `99/100`. The latter bound is on the individual marginals. -/
theorem exists_gapped_slab (L : ℕ) (μ : Fin 2) :
    ∃ (Ω : ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ)) (Δ : ℝ), 48 < Δ ∧
      (hopData (hypercubicOpen L 2) hypercubicOpenSquare 5).IsGappedGroundStateOn
        {x | ∀ v, (hypercubicOpen L 2).divergence x v =
          (hypercubicOpen L 2).divergence (slabField μ) v} Ω
        ((hopData (hypercubicOpen L 2) hypercubicOpenSquare 5).groundEnergy Set.univ +
          (hopData (hypercubicOpen L 2) hypercubicOpenSquare 5).diag (slabField μ)) Δ ∧
      ∀ e : HypercubicOpenLink L 2, 99 / 100 ≤ ‖cut {x | x e = slabField μ e} Ω‖ ^ 2 := by
  obtain ⟨ψ, hp⟩ := exists_isGappedGroundStateOn_gauss 2 L (g := 5) (by norm_num)
    (by norm_num; linarith [Real.exp_one_lt_d9])
  exact ⟨_, _, by norm_num; linarith [Real.exp_one_lt_d9],
    gap_add_gradient (slabField_eq_gradient μ) hp, fun e ↦ by
      have h := vacuum_link_weight hp.norm_eq_one hp.eigen e
      refine h.trans (le_of_eq ?_)
      let w : HypercubicOpenLink L 2 → ℤ := slabField μ
      let t := Equiv.addRight w
      rw [← tsum_norm_sq, ← tsum_norm_sq, ← t.tsum_eq
        (fun x ↦ ‖cut {l | l e = w e} (linkShift (-w) ψ) x‖ ^ 2)]
      refine tsum_congr fun l ↦ ?_
      have ht : t l = l + w := rfl
      have hl : t l ∈ {x | x e = w e} ↔ l e = 0 := by simp [ht]
      by_cases hl' : l e = 0
      · rw [cut_apply_of_mem (show l ∈ {x | x e = 0} from hl'),
          cut_apply_of_mem (hl.mpr hl'), linkShift_apply, ht, add_neg_cancel_right]
      · rw [cut_apply_of_notMem (show l ∉ {x | x e = 0} from hl'),
          cut_apply_of_notMem (mt hl.mp hl')]⟩

/-- The gap and all charge magnitudes are bounded uniformly in the square, but
a central link has a prescribed, arbitrarily large flux with probability at
least `99/100`. A dipole of unit charges at its ends can release energy linear
in the side length. -/
theorem exists_gapped_large_flux (m : ℕ) (hm : 0 < m) :
    let Λ := hypercubicOpen (2 * m) 2
    let H := hopData Λ hypercubicOpenSquare 5
    ∃ (q : (Fin 2 → Fin (2 * m)) → ℤ)
      (e : HypercubicOpenLink (2 * m) 2) (Ω : ℓ²(HypercubicOpenLink (2 * m) 2 → ℤ, ℂ))
      (Δ : ℝ), (∀ v, |q v| = 1) ∧ 48 < Δ ∧
      H.IsGappedGroundStateOn {x | ∀ v, Λ.divergence x v = q v} Ω
        (H.groundEnergy {x | ∀ v, Λ.divergence x v = q v}) Δ ∧
      99 / 100 ≤ ‖cut {x | x e = (m : ℤ)} Ω‖ ^ 2 ∧
      H.groundEnergy {x | ∀ v, Λ.divergence x v = q v -
        ((if Λ.src e = v then 1 else 0) - (if Λ.dst e = v then 1 else 0))} +
        25 / 2 * (2 * (m : ℝ) - 1) ≤ H.groundEnergy {x | ∀ v, Λ.divergence x v = q v} := by
  intro Λ H
  let w : HypercubicOpenLink (2 * m) 2 → ℤ := slabField 0
  let v : Fin 2 → Fin (2 * m) := fun _ ↦ ⟨m - 1, by omega⟩
  let e : HypercubicOpenLink (2 * m) 2 := ⟨(v, 0), by
    change m - 1 + 1 < 2 * m
    omega⟩
  have he : w e = (m : ℤ) := by
    simp [w, e, v, slabField, Nat.sub_add_cancel hm, show 2 * m - m = m by omega]
  have hw : ∀ i, w i = slabPotential 0 (Λ.src i) - slabPotential 0 (Λ.dst i) :=
    slabField_eq_gradient _
  obtain ⟨Ω, Δ, hΔ, hΩ, hcut⟩ := exists_gapped_slab (2 * m) 0
  refine ⟨Λ.divergence w, e, Ω, Δ, ?_, hΔ, ?_, ?_, ?_⟩
  · intro x
    change |(hypercubicOpen (2 * m) 2).divergence (slabField 0) x| = 1
    rw [divergence_slabField_even]
    split <;> norm_num
  · rw [groundEnergy_gradient (pl := hypercubicOpenSquare) (g := 5) (by norm_num) hw]
    exact hΩ
  · rw [← he]
    exact hcut e
  · have hs := release_single_link (pl := hypercubicOpenSquare) (g := 5) (by norm_num) hw e
    rw [he, Int.cast_natCast, show (5 : ℝ) ^ 2 = 25 by norm_num] at hs
    exact hs

end LGT.CompactQED
