/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.EvenCount
import LGTLean.Examples.IsingBoundary.PhysicalGap
import LGTLean.Examples.Z2Square.Winding.GaugeTower

/-!
# A lower bound on the number of low energy states of the ℤ₂ gauge theory

The ℤ₂ lattice gauge theory on the `L × L` torus has the Hamiltonian `a ∑_ℓ (1 − X_ℓ) − b ∑_p W_p`,
the sums being over links and plaquettes (`(couplings a b).interaction.hamiltonian`). The space
`chargeClass L 1 1` consists of the states without static charges on which the 't Hooft loops along
both noncontractible cycles act as `1`; it is called the untwisted sector.
`HasSectorTower L a b 1 k g` says that the gauge theory has, in the untwisted sector, at least `k`
orthonormal eigenstates with energies above the lowest energy `E₀` of this sector and at most
`E₀ + g`. The levels are counted with multiplicity, and `k` may be a real number.

On the untwisted sector the gauge Hamiltonian is unitarily equivalent, up to an additive constant,
to the transverse-field Ising Hamiltonian `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)` of the
periodic square `(ℤ/L)²` on functions that are even under the flip of all spins.
`periodicMatrix L a b` is the matrix `M = −H`. For a normalized ground state `v` with energy `E₀`,
`groundPair L a b i x y = ⟨v, Z_x Z_y v⟩` is the equal-time correlation and
`groundTwo L a b i J Φ Ψ = ⟨Φ v, e^{−J (H − E₀)} Ψ v⟩` is the correlation at imaginary time
separation `J`, where `i` is the index of `v` in the eigenbasis of `M`.

Let `S = ∑_y ⟨v, Z_0 Z_y v⟩` and let `K = ⟨Z_p v, e^{−J (H − E₀)} Z_q v⟩` be any correlation at an
integer separation `J ≥ 1`. The number of states of the untwisted sector with energy in
`(E₀, E₀ + g]` is at least `L² (K² − e^{−gJ})/S − 1`. This is the counting inequality for the even
functions of the dual spins; the ground state itself accounts for the `−1`.

## Main results

* `LGT.Z2.tower_of_real`: from states of the Ising model to states of the gauge theory.
* `LGT.Z2.hasSectorTower_of_pair`: the lower bound on the number of states.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L] {a b k g : ℝ} {m J : ℕ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- Let `b > 0` and let `v_1, …, v_m` be an orthonormal eigenbasis of the even functions of the dual
spins. If at least `k + 1` of these states have an energy at most `g` above the ground state energy,
then the gauge theory has at least `k` orthonormal states in the untwisted sector with energies in
`(E₀, E₀ + g]`. -/
theorem tower_of_real (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    {v : Fin m → 𝕌 → ℝ} {e : Fin m → ℝ}
    (h : IsEvenResolution a b v e) (hk : k + 1 ≤
      ((univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j)).card : ℝ)) :
    HasSectorTower L a b 1 k g := by
  let S := univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j ∧ e j < (𝕄).eigenvalues i)
  have hc : k ≤ S.card := by
    have hc' : (univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j)).card ≤ S.card + 1 := by
      let T := univ.filter (fun j ↦ (𝕄).eigenvalues i ≤ e j)
      have hs : univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j) ⊆ S ∪ T := by
        intro j hj
        rcases lt_or_ge (e j) ((𝕄).eigenvalues i) with hlt | hge
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2, hlt⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hge⟩)
      exact (card_le_card hs).trans ((card_union_le S T).trans
        (Nat.add_le_add_left (h.top_card_le hb hi) _))
    apply le_of_add_le_add_right (a := (1 : ℝ))
    exact hk.trans (by exact_mod_cast hc')
  let j : Fin S.card → Fin m := fun t ↦ S.equivFin.symm t
  have hj : Function.Injective j := Subtype.val_injective.comp S.equivFin.symm.injective
  let w (t) : EuclideanSpace ℂ (𝕌) := WithLp.toLp 2 fun U ↦ (v (j t) U : ℂ)
  have ho : Orthonormal ℂ w := by
    refine orthonormal_iff_ite.mpr fun t r ↦ ?_
    have he := congrArg (fun z : ℝ ↦ (z : ℂ)) (h.orthogonal (j t) (j r))
    simp only [hj.eq_iff] at he
    push_cast at he
    rw [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero] at he
    rw [PiLp.inner_apply, ← he]
    exact sum_congr rfl fun U _ ↦ by
      rw [RCLike.inner_apply, mul_comm]
      exact congrArg (· * (v (j r) U : ℂ)) (Complex.conj_ofReal (v (j t) U))
  refine hasSectorTower_of_even (i := i) hb ?_ (e := fun t ↦ -(e (j t))) hc ho ?_
  · simpa only [sectorEigenvalue, sign_trivial] using hi
  intro t
  obtain ⟨hl, hu⟩ := (mem_filter.mp (S.equivFin.symm t).property).2
  change (𝕄).eigenvalues i - g ≤ e (j t) at hl
  change e (j t) < (𝕄).eigenvalues i at hu
  simp only [sectorEigenvalue, sign_trivial]
  refine ⟨fun U ↦ by simp only [w, h.even],
    neg_lt_neg hu, by linarith only [hl], ?_⟩
  apply WithLp.ofLp_injective 2
  change (-((periodicMatrix L a b).map ((↑) : ℝ → ℂ))) *ᵥ (w t).ofLp =
    ((-e (j t) : ℝ) : ℂ) • (w t).ofLp
  rw [Matrix.neg_mulVec, Complex.ofReal_neg, neg_smul]
  congr 1
  funext U
  have hh := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun (h.eigen (j t)) U)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hh
  push_cast at hh
  exact hh

/-- Let `a ≥ 0`, `b > 0`, `J ≥ 1`, and let `K` be the correlation of `Z_p` and `Z_q` in the dual
ground state `v` at time separation `J`. If `(k + 1) ∑_y ⟨v, Z_0 Z_y v⟩ ≤ L² (K² − e^{−gJ})`, then
the gauge theory has at least `k` states in the untwisted sector with energies in `(E₀, E₀ + g]`. -/
theorem hasSectorTower_of_pair (ha : 0 ≤ a) (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (p q : 𝕍)
    (hk : (k + 1) * (∑ y, groundPair L a b i 0 y) ≤
      (L : ℝ) ^ 2 * (groundTwo L a b i J (oneSign p) (oneSign q) ^ 2 - Real.exp (-(g * J)))) :
    HasSectorTower L a b 1 k g := by
  obtain ⟨m, v, e, h⟩ := exists_even_resolution (L := L) a b
  have hs : 0 < ∑ y, groundPair L a b i 0 y := by
    refine sum_pos' (fun y _ ↦ groundPair_nonneg ha hb hi 0 y) ⟨0, mem_univ _, ?_⟩
    rw [groundPair_self]
    exact one_pos
  exact tower_of_real hb hi h ((mul_le_mul_iff_left₀ hs).mp
    (hk.trans (h.count_pair ha hb hi hJ g p q)))

end LGT.Z2
