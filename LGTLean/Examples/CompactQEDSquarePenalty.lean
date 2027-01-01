/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDChargePenalty
import LGTLean.States.PEPS.SubvolumeGauge

/-!
# The penalty for static charges of compact QED on the square lattice

On the `L × L` square lattice a ground state of compact QED among the states without static charges,
with a gap `Δ` among these states, is a ground state with the gap `Δ` on all integer fluxes of the
Hamiltonian with the penalty `λ ∑_v (1 - cos (2π ρ_v / k))`, with `λ` and `k` that depend on `g` and
`Δ` only (`LGT.CompactQED.exists_isGappedGroundState_penalized`). The penalty at a vertex is given
by a product of phases of the links that begin or end there (`LGT.CompactQED.penaltyPhase`).
-/

open ManyBody Matrix LGT.FluxTail LGT.AbelianFlux LGT.StrongCoupling LGT.PlanarLinks
open Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

/-- The partition function of the electric energy of a link. -/
theorem exists_sum_exp_electric_le {g : ℝ} (hg : g ≠ 0) :
    ∃ Z : ℝ, ∀ A : Finset ℤ, ∑ a ∈ A, Real.exp (-(1 * (g ^ 2 / 2 * (a : ℝ) ^ 2))) ≤ Z := by
  have hb : 0 < g ^ 2 / 2 := by positivity
  have hs : Summable fun a : ℤ ↦ Real.exp (-(1 * (g ^ 2 / 2 * (a : ℝ) ^ 2))) := by
    have h1 : Summable fun n : ℕ ↦ Real.exp (-(1 * (g ^ 2 / 2 * ((n : ℤ) : ℝ) ^ 2))) := by
      refine (Real.summable_exp_nat_mul_of_ge (c := -(g ^ 2 / 2)) (by linarith)
        (f := fun n : ℕ ↦ (n : ℝ) ^ 2) fun n ↦ by
          exact_mod_cast Nat.le_self_pow two_ne_zero n).congr fun n ↦ ?_
      push_cast
      ring_nf
    exact Summable.of_nat_of_neg h1 (by simpa using h1)
  exact ⟨_, fun A ↦ hs.sum_le_tsum A fun _ _ ↦ (Real.exp_pos _).le⟩

/-- At most four links of the square lattice begin or end at a vertex. -/
theorem card_star_le {L : ℕ} (x : Fin (L + 1) × Fin (L + 1)) :
    (Finset.univ.filter fun e ↦ (squareLinks L).src e = x).card +
      (Finset.univ.filter fun e ↦ (squareLinks L).dst e = x).card ≤ 4 := by
  have h1 : (Finset.univ.filter fun e ↦ (squareLinks L).src e = x).card ≤ 2 := by
    refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2)))
      (fun e : Link L ↦ e.2) (fun _ _ ↦ Finset.mem_univ _) fun e he e' he' h ↦ ?_
    have h2 := (Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm
    simp only [squareLinks, Prod.mk.injEq, Fin.castSucc_inj] at h2
    exact Prod.ext (Prod.ext h2.1 h2.2) h
  have h2 : (Finset.univ.filter fun e ↦ (squareLinks L).dst e = x).card ≤ 2 := by
    refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2)))
      (fun e : Link L ↦ e.2) (fun _ _ ↦ Finset.mem_univ _) fun e he e' he' h ↦ ?_
    obtain ⟨v, b⟩ := e
    obtain ⟨v', b'⟩ := e'
    obtain rfl : b = b' := h
    have h3 := (Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm
    fin_cases b
    · have h4 := (squareLinks_dst_zero v).symm.trans (h3.trans (squareLinks_dst_zero v'))
      simp only [Prod.mk.injEq, Fin.castSucc_inj, Fin.succ_inj] at h4
      exact Prod.ext (Prod.ext h4.1 h4.2) rfl
    · have h4 := (squareLinks_dst_one v).symm.trans (h3.trans (squareLinks_dst_one v'))
      simp only [Prod.mk.injEq, Fin.castSucc_inj, Fin.succ_inj] at h4
      exact Prod.ext (Prod.ext h4.1 h4.2) rfl
  omega

/-- **The penalty for static charges on the square lattice.** For `g ≠ 0` and `Δ > 0` there are
`λ ≥ 0` and `k` such that, for every `L`, a ground state among the states without static charges,
with a gap `Δ` among these states, is a ground state with gap `Δ` of the Hamiltonian with the
penalty `λ ∑_v (1 - cos (2π ρ_v / k))` on all fluxes. -/
theorem exists_isGappedGroundState_penalized {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (lam : ℝ) (k : ℕ), 0 ≤ lam ∧ ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      (penalized (squareLinks L) (plaquettes L) g lam k).IsGappedGroundState Ω E₀ Δ := by
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * Δ / g ^ 2 + 2)
  have hk2 : (2 : ℝ) ≤ k := le_trans (le_add_of_nonneg_left (by positivity)) hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hkΔ : ((4 : ℕ) : ℝ) * Δ ≤ g ^ 2 / 2 * (2 * k - ((4 : ℕ) : ℝ)) := by
    have h1 : 4 * Δ / g ^ 2 ≤ k - 2 := by linarith
    rw [div_le_iff₀ hg2] at h1
    push_cast
    linarith
  have hcos : 0 < 1 - Real.cos (2 * Real.pi / k) := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi / k) le_rfl
      (by rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]) (by positivity)
    rw [Real.cos_zero] at h1
    linarith
  set lam := Δ / (1 - Real.cos (2 * Real.pi / k)) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  exact ⟨lam, k, hlam0, fun L Ω E₀ hsec ↦ isGappedGroundState_penalized hg hΔ hsec hlam0 (D := 4)
    (by norm_num) hk0 card_star_le hkΔ (by rw [hlam, div_mul_cancel₀ _ hcos.ne'])⟩

/-- The phases `exp (± 2π i l / k)` of the penalty for static charges. -/
def penaltyPhase (L k : ℕ) (x : Fin (L + 1) × Fin (L + 1)) (e : Link L) (a : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi / k * (((if (squareLinks L).src e = x then a else 0) -
    if (squareLinks L).dst e = x then a else 0 : ℤ) : ℝ) : ℝ) * Complex.I)

theorem isVertexPhase_penaltyPhase (L k : ℕ) : IsVertexPhase (penaltyPhase L k) where
  norm_le x e a := (Complex.norm_exp_ofReal_mul_I _).le
  eq_one x e he a := by
    have h1 : ¬(squareLinks L).src e = x ∧ ¬(squareLinks L).dst e = x := by
      simpa [PlanarLinks.vertexStar] using he
    simp [penaltyPhase, h1.1, h1.2]
  zero x e := by simp [penaltyPhase]

theorem re_prod_penaltyPhase {L k : ℕ} (x : Fin (L + 1) × Fin (L + 1)) (l : Link L → ℤ) :
    (∏ e, penaltyPhase L k x e (l e)).re =
      Real.cos (2 * Real.pi * (squareLinks L).divergence l x / k) := by
  simp only [penaltyPhase]
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Complex.exp_ofReal_mul_I_re,
    ← Finset.mul_sum]
  congr 1
  rw [Lattice.divergence, ← Int.cast_sum, Finset.sum_sub_distrib]
  ring

end CompactQED

end LGT

end
