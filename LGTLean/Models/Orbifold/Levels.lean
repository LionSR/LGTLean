/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianLattice
import LGTLean.Models.Orbifold.LevelsLower
import LGTLean.Models.Orbifold.LevelsUpper

/-!
# The infinite-mass limit of all levels of the orbifold Hamiltonian

For finitely many links and every `k`, the `k`-th min-max value of the orbifold form minus the
ground energy of the scalars converges, as the masses tend to infinity at a fixed ratio, to the
`k`-th min-max value of the Kogut–Susskind form (`LGT.Orbifold.tendsto_orbifoldLevel_sub`). In
particular the excitation energies converge (`LGT.Orbifold.tendsto_orbifoldLevel_excitation`). For
the potentials of arXiv:2506.00755v4 on a finite spatial lattice this is
`LGT.Orbifold.tendsto_orbifold_level`.

**Scope restriction (levels):** arXiv:2506.00755v4 states the limit for the Hamiltonian. Here it is
proved for the min-max values of the energy forms on real functions, without a rate. The Gauss law
is imposed in `LGTLean.Models.Orbifold.GaugeInvariantLevels`. The identification with eigenvalues of
self-adjoint operators and the dynamics are not treated. See
`docs/paper-gaps/bhm25_ground_energy.tex`.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure] {κ : ℝ}
  {S : (L → Matrix n n ℂ) → ℝ}

/-! ### Trial spaces of the Kogut–Susskind form -/

/-- A special unitary matrix with a prescribed real number `y` in `[-1, 1]` as real part of a
diagonal entry, and with `Re Tr = 2 y + N - 2`. -/
theorem exists_re_entry_eq {i₀ i₁ : n} (h : i₀ ≠ i₁) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∃ g : specialUnitaryGroup n ℂ, ((g : Matrix n n ℂ) i₀ i₀).re = y ∧
      (trace (g : Matrix n n ℂ)).re = 2 * y + (Fintype.card n - 2) := by
  set z : ℂ := ⟨y, √(1 - y ^ 2)⟩ with hz
  have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_mk, Real.mul_self_sqrt hy2]
    have : y * y + (1 - y ^ 2) = 1 := by ring
    rw [this, Complex.ofReal_one]
  let d : n → ℂ := fun j ↦ if j = i₀ then z else if j = i₁ then star z else 1
  have hd : ∀ j, d j * star (d j) = 1 := fun j ↦ by
    simp only [d]
    split_ifs
    · exact hzz
    · rw [star_star, mul_comm]; exact hzz
    · simp
  refine ⟨⟨diagonal d, mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    exact congrArg _ (funext hd)
  · rw [det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ i₁⟩),
      Finset.prod_eq_one]
    · simp only [d, ite_true, ite_eq_right h.symm, mul_one]
      exact hzz
    · intro j hj
      have h1 := Finset.mem_erase.1 hj
      have h2 := Finset.mem_erase.1 h1.2
      simp only [d, ite_eq_right h1.1, ite_eq_right h2.1]
  · change (diagonal d i₀ i₀).re = y
    simp [d, hz]
  · change (trace (diagonal d)).re = _
    have h1 : ∀ j, d j = 1 + ((if j = i₀ then z - 1 else 0) +
        if j = i₁ then star z - 1 else 0) := fun j ↦ by
      simp only [d]
      by_cases h0 : j = i₀
      · have h2 : j ≠ i₁ := fun h' ↦ h (h0.symm.trans h')
        simp [h0, h]
      · by_cases h2 : j = i₁ <;> simp [h0, h2, h.symm]
    rw [trace_diagonal, Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀, Finset.sum_ite_eq' Finset.univ i₁]
    simp [hz]
    ring

/-- The powers of a function that takes infinitely many values on the group span trial spaces of the
Kogut–Susskind form. -/
theorem exists_isTrial_pow [Nonempty n] [ν.IsHaarMeasure] (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S)
    (k : ℕ) {x : (L → Matrix n n ℂ) → ℝ} (hx : ContDiff ℝ 1 x)
    (hinf : (range fun u : L → specialUnitaryGroup n ℂ ↦ x (coeLinks u)).Infinite) :
    ∃ e, IsTrial {φ | ContDiff ℝ 1 φ} (ksForm ν S) (ksNorm ν) k e
      fun (i : Fin (k + 1)) Y ↦ x Y ^ (i : ℕ) := by
  let φ : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ := fun i Y ↦ x Y ^ (i : ℕ)
  have hφ : ∀ i, ContDiff ℝ 1 (φ i) := fun i ↦ hx.pow _
  refine exists_isTrial_of_pos ν hS hSc hφ fun c hc ↦ ?_
  -- a combination is a polynomial in `x`, which has finitely many roots
  let p : Polynomial ℝ := ∑ i : Fin (k + 1), Polynomial.monomial (i : ℕ) (c i)
  have hp : ∀ Y, combo c φ Y = p.eval (x Y) := fun Y ↦ by
    simp only [p, combo, φ, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have hp0 : p ≠ 0 := by
    intro h0
    refine hc (funext fun i ↦ ?_)
    have h1 := congrArg (fun q : Polynomial ℝ ↦ q.coeff i) h0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.val_inj, hj])
      (by simp), Finsupp.single_eq_same] at h1
    exact h1
  obtain ⟨u, hu⟩ : ∃ u : L → specialUnitaryGroup n ℂ, p.eval (x (coeLinks u)) ≠ 0 := by
    by_contra hno
    have hno : ∀ u : L → specialUnitaryGroup n ℂ, p.eval (x (coeLinks u)) = 0 := fun u ↦ by
      by_contra h'; exact hno ⟨u, h'⟩
    exact hp0 (Polynomial.eq_zero_of_infinite_isRoot p (hinf.mono (range_subset_iff.2 hno)))
  have hcc : Continuous fun u : L → specialUnitaryGroup n ℂ ↦ combo c φ (coeLinks u) ^ 2 :=
    ((ContDiff.sum fun i _ ↦ contDiff_const.mul (hφ i) :
      ContDiff ℝ 1 (combo c φ)).continuous.comp continuous_coeLinks).pow 2
  refine hcc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun u ↦ sq_nonneg _) (x := u) ?_
  rw [hp]
  exact pow_ne_zero 2 hu

/-- For `N ≥ 2` and at least one link the Kogut–Susskind form has trial spaces of every
dimension. -/
theorem exists_isTrial_ks [Nontrivial n] [Nonempty L] [ν.IsHaarMeasure] (hS : ∀ Y, 0 ≤ S Y)
    (hSc : Continuous S) (k : ℕ) :
    ∃ e φ, IsTrial {φ | ContDiff ℝ 1 φ} (ksForm (L := L) ν S) (ksNorm ν) k e φ := by
  obtain ⟨i₀, i₁, h⟩ := exists_pair_ne n
  obtain ⟨l⟩ := ‹Nonempty L›
  let x : (L → Matrix n n ℂ) → ℝ := fun Y ↦ (Y l i₀ i₀).re
  have hx : ContDiff ℝ 1 x := by
    have h1 : ContDiff ℝ 1 fun Y : L → Matrix n n ℂ ↦ entryL i₀ i₀ (Y l) :=
      (entryL i₀ i₀).contDiff.comp (contDiff_pi.1 contDiff_id l)
    exact Complex.reCLM.contDiff.comp h1
  obtain ⟨e, he⟩ := exists_isTrial_pow ν hS hSc k hx
    ((Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun y hy ↦ by
      obtain ⟨g, hg, -⟩ := exists_re_entry_eq h hy
      exact ⟨fun _ ↦ g, hg⟩)
  exact ⟨e, _, he⟩

/-! ### The limit -/

/-- **The infinite-mass limit of every level.** For finitely many links, every ratio `κ > 0` of the
mass terms and every continuous potential `S ≥ 0`, the `k`-th min-max value of the orbifold form
minus the ground energy of the scalars converges to the `k`-th min-max value of the Kogut–Susskind
form on `SU(N)^L`, provided that the latter has a trial space of dimension `k + 1`. -/
theorem tendsto_orbifoldLevel_sub_of_isTrial [Nonempty n] [ν.IsHaarMeasure] (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {k : ℕ}
    (hne : ∃ e φ, IsTrial {φ | ContDiff ℝ 1 φ} (ksForm (L := L) ν S) (ksNorm ν) k e φ) :
    Tendsto (fun t : ℝ ↦ orbifoldLevel μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) k -
      groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y)) atTop (𝓝 (ksLevel ν S k)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨e, φ, hφ, he⟩ := exists_isTrial_lt hne (show 0 < ε / 4 by positivity)
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  filter_upwards [eventually_exists_isTrial (μ := μ) ν hκ hS hSc hφ
    (show 0 < ε / 4 by positivity), eventually_ksLevel_le_of_isTrial (μ := μ) ν hκ hS hSc k
      (show 0 < ε / 2 by positivity)] with t ⟨ψ, hψ⟩ hlow
  have hW : ∀ Y : L → Matrix n n ℂ, 0 ≤ t ^ 2 * massPotential κ Y + S Y := fun Y ↦
    add_nonneg (mul_nonneg (sq_nonneg t) (hV0 Y)) (hS Y)
  have h1 : orbifoldLevel μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) k ≤ _ :=
    minMax_le (formOf_nonneg hW) hψ
  have h2 : ksLevel ν S k - ε / 2 + groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) ≤
      orbifoldLevel μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) k :=
    le_minMax ⟨_, ψ, hψ⟩ fun e' ψ' h ↦ by
      have := hlow e' ψ' h
      linarith
  have h3 : e < ksLevel ν S k + ε / 4 := he
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The infinite-mass limit of every level, for `N ≥ 2` and at least one link. -/
theorem tendsto_orbifoldLevel_sub [Nontrivial n] [Nonempty L] [ν.IsHaarMeasure] (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ orbifoldLevel μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) k -
      groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y)) atTop (𝓝 (ksLevel ν S k)) :=
  tendsto_orbifoldLevel_sub_of_isTrial ν hκ hS hSc (exists_isTrial_ks ν hS hSc k)

/-- **The excitation energies converge** to those of the Kogut–Susskind form. -/
theorem tendsto_orbifoldLevel_excitation [Nontrivial n] [Nonempty L] [ν.IsHaarMeasure]
    (hκ : 0 < κ) (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ orbifoldLevel μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) k -
      orbifoldLevel μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) 0) atTop
        (𝓝 (ksLevel ν S k - ksLevel ν S 0)) := by
  refine ((tendsto_orbifoldLevel_sub (μ := μ) ν hκ hS hSc k).sub
    (tendsto_orbifoldLevel_sub (μ := μ) ν hκ hS hSc 0)).congr fun t ↦ ?_
  ring

/-! ### The Hamiltonian of the source on a spatial lattice -/

variable {Λ D : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype D] [LinearOrder D]
  (e : D → Equiv.Perm Λ) (P : Couplings)

/-- **The infinite-mass limit of every level of the orbifold Hamiltonian** (arXiv:2506.00755v4,
Section 3), in units of `1 / (2 c)`. On a finite spatial lattice of any dimension with at least one
link, for every `N ≥ 2` and every fixed ratio `m²_U(1) / m² = κ / 4 > 0`, the `k`-th min-max value
of the energy with the magnetic terms minus the ground energy of the scalars without them converges,
as `m² → ∞`, to the `k`-th min-max value of the Kogut–Susskind Hamiltonian of `SU(N)`. -/
theorem tendsto_orbifold_level [Nontrivial n] [Nonempty Λ] [Nonempty D] [ν.IsHaarMeasure]
    (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure] (hκ : 0 < κ) (k : ℕ) :
    Tendsto (fun m2 : ℝ ↦
      orbifoldLevel μ (fun Y ↦ 2 * P.scale D * (massHamiltonian P m2 (κ / 4 * m2)
        (√(P.scale D) • Y) + magneticPotential e P (√(P.scale D) • Y))) k -
      groundEnergy μ (fun Y ↦ 2 * P.scale D * massHamiltonian P m2 (κ / 4 * m2)
        (√(P.scale D) • Y))) atTop
      (𝓝 (ksLevel ν (fun Y ↦ 2 * P.scale D * magneticPotential e P (√(P.scale D) • Y)) k)) := by
  have hc : 0 < P.scale D := P.scale_pos
  set c := P.scale D with hcdef
  have hS0 : ∀ Y : Λ × D → Matrix n n ℂ, 0 ≤ 2 * c * magneticPotential e P (√c • Y) := fun Y ↦
    mul_nonneg (by positivity) (magneticPotential_nonneg e P _)
  have hSc : Continuous fun Y : Λ × D → Matrix n n ℂ ↦ 2 * c * magneticPotential e P (√c • Y) :=
    continuous_const.mul ((continuous_magneticPotential e P).comp (continuous_const_smul _))
  have h := tendsto_orbifoldLevel_sub ν (μ := μ) hκ hS0 hSc k
  have ht : Tendsto (fun m2 : ℝ ↦ √(m2 * (c ^ 2 / 2))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const (by positivity))
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m2 hm
  have hsq : √(m2 * (c ^ 2 / 2)) ^ 2 = m2 * (c ^ 2 / 2) := Real.sq_sqrt (by positivity)
  have e1 : ∀ Y : Λ × D → Matrix n n ℂ, 2 * c * massHamiltonian P m2 (κ / 4 * m2) (√c • Y) =
      √(m2 * (c ^ 2 / 2)) ^ 2 * massPotential κ Y := fun Y ↦ by
    rw [hsq, hcdef, massHamiltonian_smul]; ring
  simp only [Function.comp, mul_add, e1]

end LGT.Orbifold
