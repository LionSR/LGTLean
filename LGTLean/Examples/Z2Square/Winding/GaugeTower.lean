/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.IsingTower
import LGTLean.Examples.Z2Square.LocalIndistinguishability

/-!
# Excited levels at fixed 't Hooft loops in the `ℤ₂` gauge theory

Consider the `ℤ₂` gauge theory `H = a Σ_e (1 - X_e) - b Σ_p W_p` on the gauge-invariant states of
the links of the `L × L` torus, `a ≥ 0`, `b > 0`. The two 't Hooft loops around the torus commute
with `H`; the gauge-invariant states with given values `s = (s₁, s₂)`, `s_i = ±1`, form a sector.
The sector is nontrivial if `s ≠ 1`, and its lowest state then contains an electric string that
winds around the torus.

By duality the sector is the space of even functions of the spins of an Ising model in a
transverse field with matrix `T_s = LGT.Z2.twistedMatrix (torusSign s) a b`, whose couplings have
the sign `-1` across a line of the torus for every nontrivial component of `s`. The energy is
`-t - b L²` for the eigenvalue `t` of `T_s`. An orthonormal family of even eigenvectors of the
dual model therefore gives an orthonormal family of gauge-invariant eigenvectors with the same
differences of energies.

Main consequence: let `0 < α`, `0 < γ`, `α + 3γ ≤ 1`, and let `γ ≤ α`, or `L` be a prime number or
a power of two. If in the ground state of `T_s`, `s ≠ 1`, the mean of the spins over a square of
side `⌊L^α⌋` has a second moment of at least `d > 0`, then for all large `L` the sector has at
least `(d / 256) L^γ` levels above its lowest energy by at most

`64 (b + 8 a) d^{-2} L^{-2α}`.

The lower bound for the second moment is a hypothesis.

## Main definitions

* `LGT.Z2.IsSectorTower`: an orthonormal family of excited states of a sector with bounds for
  their energies.
* `LGT.Z2.HasSectorTower`: a lower bound for the number of excited levels of a sector in a window.

## Main results

* `LGT.Z2.isSectorTower_of_even`, `LGT.Z2.hasSectorTower_of_even`: the transfer by duality.
* `LGT.Z2.eventually_hasSectorTower_of_moment`: the main consequence.
-/

open LGT.GroupElement (sgn)
open Matrix Finset Filter
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LGT.Z2

open GroupElement Ising Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L : ℕ} [NeZero L]

local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

variable (L) in
/-- The vectors `v_i` are orthonormal gauge-invariant eigenvectors of `H` with the values `s` of
the 't Hooft loops, and the energy of `v_i` is larger than the lowest energy `E` of this sector
and at most `E + u_i`. -/
def IsSectorTower (a b : ℝ) (s : ℤˣ × ℤˣ) {m : ℕ} (u : Fin m → ℝ)
    (v : Fin m → 𝓗) : Prop :=
  ∃ (E : ℝ) (φ : 𝓗) (e : Fin m → ℝ), IsSectorGround L a b s φ ∧
    (couplings (L := L) a b).interaction.hamiltonian φ = (E : ℂ) • φ ∧
    LinearIndependent ℂ v ∧
    (∀ i j, stateInner L (v i) (v j) = if i = j then 1 else 0) ∧
    ∀ i, v i ∈ (system (L := L)).physical ∧
      (∀ w, tHooftLoop L w (v i) = ((sectorSign s w : ℤ) : ℂ) • v i) ∧
      E < e i ∧ e i ≤ E + u i ∧
      (couplings (L := L) a b).interaction.hamiltonian (v i) = (e i : ℂ) • v i

variable (L) in
/-- The sector `s` has at least `k` levels, counted with multiplicity, with energies in
`(E, E + u]`, where `E` is the lowest energy of the sector. -/
def HasSectorTower (a b : ℝ) (s : ℤˣ × ℤˣ) (k u : ℝ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → 𝓗), k ≤ m ∧ IsSectorTower L a b s (fun _ ↦ u) v

variable {a b k u : ℝ} {s : ℤˣ × ℤˣ} {m : ℕ}
  {i : (Fin 2 → ZMod L) → ℤ₂}

/-- The lowest energy of the sector `s` is `-t - b L²`, `t` the largest eigenvalue of the dual
matrix with the signs `s`. -/
theorem IsSectorGround.energy_of_max (hb : 0 < b) {φ : 𝓗} (h : IsSectorGround L a b s φ)
    (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i) :
    (couplings (L := L) a b).interaction.hamiltonian φ =
      ((-sectorEigenvalue a b ![s.2, s.1] i - b * L ^ 2 : ℝ) : ℂ) • φ := by
  obtain ⟨c, _, _, rfl⟩ := h.exists_dual hb hi
  have hH := LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) s a b)
    (sectorState a b s i)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twistedDualHamiltonian_sectorState,
    map_smul] at hH
  rw [map_smul, map_smul, hH, smul_comm]

private theorem gauge_independent {v : Fin m → 𝓗}
    (ho : ∀ i j, stateInner L (v i) (v j) = if i = j then 1 else 0) :
    LinearIndependent ℂ v := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have h := congrArg (stateInner L (v i)) hg
  simpa [map_sum, map_smul, ho] using h

/-- An orthonormal family of even eigenvectors of the dual model with the signs `s`, whose
energies exceed the lowest one by more than zero and at most `w_j`, gives an orthonormal family of
gauge-invariant eigenvectors in the sector `s` with the same bounds. It is the image under the
duality map, multiplied by a constant. -/
theorem isSectorTower_of_even (hb : 0 < b)
    (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    {v : Fin m → EuclideanSpace ℂ 𝒮} {e : Fin m → ℝ}
    {w : Fin m → ℝ} (ho : Orthonormal ℂ v)
    (hv : ∀ j, (∀ x, v j (flipAll x) = v j x) ∧
      -sectorEigenvalue a b ![s.2, s.1] i < e j ∧
      e j ≤ -sectorEigenvalue a b ![s.2, s.1] i + w j ∧
      toEuclideanLin (-((twistedMatrix (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ))) (v j) =
        (e j : ℂ) • v j) :
    ∃ c : ℂ, IsSectorTower L a b s w
      (fun j ↦ c • torusDualityMap s (dualFourierEquiv.symm (v j).ofLp)) := by
  obtain ⟨φ, hφ⟩ := exists_isSectorGround L a hb s
  obtain ⟨N, hN, hnorm⟩ := exists_stateInner_eq L
  let c : ℂ := ((Real.sqrt N)⁻¹ : ℝ)
  let x (j : Fin m) : DualSpace (ZMod L × ZMod L) := dualFourierEquiv.symm (v j).ofLp
  let y (j : Fin m) := c • torusDualityMap s (x j)
  have hc : conj c * c * (N : ℂ) = 1 := by
    unfold c
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hn : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * N = 1 := by
      rw [← sq, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    rw [hn, Complex.ofReal_one]
  have hx (j) : dualFourier (x j) = (v j).ofLp := dualFourierEquiv.apply_symm_apply _
  have hx' (j) : x j ∈ dualConstraint L := by
    apply mem_dualConstraint_of_even
    rw [hx]
    exact (hv j).1
  have hy (j l) : stateInner L (y j) (y l) = if j = l then 1 else 0 := by
    have hu : ∑ z, star (v j z) * v l z = if j = l then 1 else 0 := by
      rw [← (orthonormal_iff_ite.mp ho) j l, PiLp.inner_apply]
      exact sum_congr rfl fun z _ ↦ by rw [RCLike.inner_apply, mul_comm]; rfl
    unfold y
    rw [LinearMap.map_smulₛₗ (stateInner L), LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul,
      hnorm _ _ _ _ (hx' j), ite_eq_left rfl, hx, hx, hu, ← mul_assoc, ← mul_assoc, hc, one_mul]
  let e' (j) := e j - b * L ^ 2
  refine ⟨c, ?_⟩
  change IsSectorTower L a b s w y
  refine ⟨_, φ, e', hφ, hφ.energy_of_max hb hi, gauge_independent hy, hy, ?_⟩
  intro j
  have hd : twistedDualHamiltonian s a b (x j) = (e' j : ℂ) • x j := by
    rw [mulVec_dualFourier, hx]
    have hg := congrArg (WithLp.ofLp) (hv j).2.2.2
    change (-((twistedMatrix (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ))) *ᵥ
      (v j).ofLp = (e j : ℂ) • (v j).ofLp at hg
    rw [Matrix.neg_mulVec, neg_eq_iff_eq_neg] at hg
    rw [hg, ← neg_smul]
    congr 1
    unfold e'
    push_cast
    ring
  have hH := LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) s a b) (x j)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hd, map_smul] at hH
  refine ⟨Submodule.smul_mem _ c (torusDualityMap_mem_physical s _), ?_, ?_, ?_, ?_⟩
  · intro w
    have hw := LinearMap.congr_fun (tHooftLoop_comp_torusDualityMap w s) (x j)
    rw [LinearMap.comp_apply, LinearMap.smul_apply] at hw
    unfold y
    rw [map_smul, hw, smul_comm]
  · exact sub_lt_sub_right (hv j).2.1 _
  · unfold e'
    linarith only [(hv j).2.2.1]
  · unfold y
    rw [map_smul, hH, smul_comm]

/-- If the dual model with the signs `s` has at least `k` orthonormal even eigenvectors with
energies in `(E, E + u]`, `E` its lowest energy, then the sector `s` of the gauge theory has at
least `k` levels in the window of width `u` above its lowest energy. -/
theorem hasSectorTower_of_even (hb : 0 < b)
    (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    {v : Fin m → EuclideanSpace ℂ 𝒮} {e : Fin m → ℝ}
    (hk : k ≤ m) (ho : Orthonormal ℂ v)
    (hv : ∀ j, (∀ x, v j (flipAll x) = v j x) ∧
      -sectorEigenvalue a b ![s.2, s.1] i < e j ∧
      e j ≤ -sectorEigenvalue a b ![s.2, s.1] i + u ∧
      toEuclideanLin (-((twistedMatrix (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ))) (v j) =
        (e j : ℂ) • v j) : HasSectorTower L a b s k u := by
  obtain ⟨c, hc⟩ := isSectorTower_of_even hb hi (v := v) (e := e) (w := fun _ ↦ u) ho hv
  exact ⟨m, _, hk, hc⟩

/-- The bounds for the energies may be increased. -/
theorem IsSectorTower.mono {v : Fin m → 𝓗} {w w' : Fin m → ℝ}
    (h : IsSectorTower L a b s w v) (hle : ∀ j, w j ≤ w' j) : IsSectorTower L a b s w' v := by
  obtain ⟨E, φ, e, hφ, hH, hlin, horth, hv⟩ := h
  refine ⟨E, φ, e, hφ, hH, hlin, horth, fun j ↦ ?_⟩
  obtain ⟨hp, hs, hlt, hu, he⟩ := hv j
  exact ⟨hp, hs, hlt, hu.trans (add_le_add_right (hle j) _), he⟩

/-- **Low excitations in a nontrivial sector of the 't Hooft loops.** Let `α, γ, d > 0` and
`α + 3 γ ≤ 1`. For all sufficiently large `L`, all `a ≥ 0`, `b > 0` and all `s ≠ 1`: let `γ ≤ α`,
or `L` be a prime number or a power of two. If the mean of the spins over the square of side
`⌊L^α⌋` has a second moment of at least `d` in the ground state of the dual model with the signs
`s`, the sector `s` has at least `(d / 256) L^γ` levels above its lowest energy by at most
`64 (b + 8 a) d^{-2} L^{-2α}`. The bound for `L` does not depend on the couplings. For example
`α = γ = 1/1200` is allowed for all `L`, and `α = 1/1200`, `γ = 1199/3600` if `L` is a prime
number or a power of two. -/
theorem eventually_hasSectorTower_of_moment {α γ d : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hα' : α + 3 * γ ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] {a b : ℝ} (s : ℤˣ × ℤˣ),
      0 ≤ a → 0 < b → (γ ≤ α ∨ Nat.Prime L ∨ ∃ t : ℕ, L = 2 ^ t) → s ≠ 1 →
      ∀ (i : (Fin 2 → ZMod L) → ℤ₂),
        (∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
          sectorEigenvalue a b ![s.2, s.1] i) →
        d ≤ ∑ x, (isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).eigenfunction i x ^ 2 *
          (Block.average ⌊(L : ℝ) ^ α⌋₊ 0 (sgn ∘ x)) ^ 2 →
        HasSectorTower L a b s (d / 256 * (L : ℝ) ^ γ)
          (64 * (b + 8 * a) / d ^ 2 * (L : ℝ) ^ (-(2 * α))) := by
  filter_upwards [eventually_twistedMatrix_tower hγ hα hα' hd] with L h
  intro _ a b s ha hb hcases hs i hi hmoment
  have hneg : ∃ μ : Fin 2, (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1 :=
    (by decide : ∀ s : ℤˣ × ℤˣ, s ≠ 1 → ∃ μ : Fin 2, (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1) s hs
  have hm : d ≤ ‖trial (twistedEigenstate (torusSign ![s.2, s.1]) a b i)
      (squareSpinMean ⌊(L : ℝ) ^ α⌋₊)‖ ^ 2 := by
    simpa only [norm_trial_sq, twistedEigenstate, squareSpinMean, WithLp.ofLp_toLp,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using hmoment
  obtain ⟨m, v, e, hk, ho, hv⟩ := h ha hb hcases hneg i hi hm
  exact hasSectorTower_of_even hb hi (e := e) hk ho hv

end LGT.Z2
