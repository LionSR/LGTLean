/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.TransportDistance

/-!
# An explicit finite-volume bound along a gapped path

The first length `u` measures how far to evolve one summand of the
perturbation. The second length `r` measures the available space in
units of the enlarged supports. The latter control the propagation of
the transported observable. The estimates are uniform over all test
observables on the inner region.

This is a discrete spectral-flow argument in the spirit of
arXiv:1102.0842, Proposition 2.4 and Theorem 4.5. No differentiability
of the eigenvectors or of the path is assumed.
-/

open Matrix ManyBody SpectralFilter Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-- Error of local evolution on a time interval of radius `T` for one
perturbation of norm at most `m`. The bound `Q` is on the number of sites
and `B` bounds one interaction term. -/
def localEvolutionError (Q B m v u T : ℝ) : ℝ :=
  2 * (Q * B) * m * Q * Real.exp (2 * Real.exp 1 * v * T - u) * T

/-- Per-step error in the transfer of vectors. -/
def stepError (p : ℕ) (s Q B m v u T : ℝ) : ℝ :=
  transportError p s (Q * m) T (Q * localEvolutionError Q B m v u T)

/-- Total change of the upper bound on distinguishability. The enlarged
interaction meets at most `a` enlarged terms, counting itself. -/
def pathError (p : ℕ) (s Q B m v u T a N r : ℝ) : ℝ :=
  2 * Q * Real.exp (2 * (a * (filterL1 p s * (m * T)) * Real.exp 2) * N - r) +
    4 * (N * stepError p s Q B m v u T)

variable {s Q B m v T : ℝ} {u p : ℕ}

theorem localEvolutionError_nonneg (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hT : 0 ≤ T) (v u : ℝ) : 0 ≤ localEvolutionError Q B m v u T := by
  unfold localEvolutionError
  positivity

theorem stepError_nonneg (p : ℕ) (hs : 0 < s) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hT : 0 ≤ T) (v u : ℝ) : 0 ≤ stepError p s Q B m v u T := by
  have := localEvolutionError_nonneg hQ hB hm hT v u
  have := filterLocalityConst_nonneg p hs (C := 2) (by norm_num) 1
  have := filterL1_nonneg p s
  unfold stepError transportError transportTail
  positivity

theorem _root_.ManyBody.HasDistinguishabilityLE.mono {n : Type*} [Fintype n] [DecidableEq n]
    {W : Submodule ℂ (EuclideanSpace ℂ n)} {A : StarSubalgebra ℂ (Matrix n n ℂ)}
    {η η' : ℝ} (h : HasDistinguishabilityLE W A η) (he : η ≤ η') :
    HasDistinguishabilityLE W A η' := by
  intro X hx hh hn y hy hym z hz hzm
  exact (h X hx hh hn y hy hym z hz hzm).trans (mul_le_mul_of_nonneg_left he (by norm_num))

variable {V J : Type*} [Fintype V] [DecidableEq V] [Nonempty J]
  {σ : V → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]

local notation "Mat" => Matrix (Config σ) (Config σ) ℂ

variable {S R : V → Finset V} {δ Δ : ℝ}

/-- The approximation on all time intervals needed to construct the
local generator for one step. -/
theorem exists_truncation_family {h F : V → Mat}
    (hcard : (Fintype.card V : ℝ) ≤ Q)
    (hB : 0 ≤ B) (hm : 0 ≤ m) (hv : 0 < v) (hu : 1 ≤ u) (hT : 0 ≤ T)
    (hS : ∀ i, h i ∈ supportedOperators σ (S i)) (hh : ∀ i, (h i).IsHermitian)
    (hb : ∀ i, ‖h i‖ ≤ B) (hn : ∀ j, ∑ i ∈ near S j, ‖h i‖ ≤ v)
    (hf : ∀ i, F i ∈ supportedOperators σ (S i)) (hfn : ∀ i, ‖F i‖ ≤ m)
    (hd : ∀ i, ∃ d : V → ℕ, (∀ j, ∀ x ∈ S j, ∀ y ∈ S j, d x ≤ d y + 1) ∧
      (∀ x ∈ S i, d x = 0) ∧ ∀ x, d x ≤ u → x ∈ R i) :
    ∀ i, ∃ K : Mat, K.IsHermitian ∧ K ∈ supportedOperators σ (R i) ∧
      ∀ t : ℝ, |t| ≤ T →
        ‖heisenbergEvolution (∑ j, h j) t (F i) - heisenbergEvolution K t (F i)‖ ≤
          localEvolutionError Q B m v u T := by
  intro i
  obtain ⟨d, hvar, hX, hY⟩ := hd i
  obtain ⟨K, hK, hKY, hprop⟩ :=
    exists_truncation_on_buffer hS hh hv hn hvar hX hu hY
  refine ⟨K, hK, hKY, fun t ht ↦ (hprop (F i) (hf i) T t ht).trans ?_⟩
  have ht' : ∑ i, ‖h i‖ ≤ Q * B := by
    refine (sum_le_sum (s := univ) (fun j _ ↦ hb j)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right hcard hB
  have hQ : 0 ≤ Q := le_trans (by positivity) hcard
  unfold localEvolutionError
  gcongr
  exact hfn i

/-- **Distinguishability along a gapped discrete path.** Start the indexing
at the band to be tested. The last band is the reference band. Each step
changes an individual term by at most `m`. The two distance conditions
separate the two uses of propagation. -/
theorem distinguishability_le_of_path
    {N r a : ℕ} {η : ℝ} {X Y : Finset V}
    {h : ℕ → V → Mat} {w : ℕ → J → EuclideanSpace ℂ (Config σ)} {E : ℕ → ℝ}
    (hcard : (Fintype.card V : ℝ) ≤ Q)
    (hB : 0 ≤ B) (hm : 0 ≤ m) (hv : 0 < v) (hu : 1 ≤ u) (hT : 0 ≤ T)
    (hp : 1 ≤ p) (hs : 0 < s) (hδ : δ < Δ) (hΔ : 0 ≤ Δ)
    (hsep : δ + δ + Q * m + s ≤ Δ) (hsmall : Q * m * T ≤ 1)
    (he : N * stepError p s Q B m v u T < 1)
    (hg : ∀ j ≤ N, IsGappedVacua (∑ i, h j i) (w j) (E j) δ Δ)
    (heig : ∀ j ≤ N, ∀ k, ∃ e : ℝ,
      toEuclideanLin (∑ i, h j i) (w j k) = (e : ℂ) • w j k ∧ e ≤ E j + δ)
    (hS : ∀ j ≤ N, ∀ i, h j i ∈ supportedOperators σ (S i))
    (hh : ∀ j ≤ N, ∀ i, (h j i).IsHermitian)
    (hb : ∀ j ≤ N, ∀ i, ‖h j i‖ ≤ B)
    (hn : ∀ j ≤ N, ∀ k, ∑ i ∈ near S k, ‖h j i‖ ≤ v)
    (hchange : ∀ j < N, ∀ i, ‖h (j + 1) i - h j i‖ ≤ m)
    (hd : ∀ i, ∃ d : V → ℕ, (∀ j, ∀ x ∈ S j, ∀ y ∈ S j, d x ≤ d y + 1) ∧
      (∀ x ∈ S i, d x = 0) ∧ ∀ x, d x ≤ u → x ∈ R i)
    (hR : ∀ i, i ∈ R i) (ha : ∀ i, (near R i).card ≤ a) {d : V → ℕ}
    (hvar : ∀ i, ∀ x ∈ R i, ∀ y ∈ R i, d x ≤ d y + 1)
    (hX : ∀ i ∈ X, d i = 0) (hY : ∀ i, d i ≤ r → i ∈ Y)
    (hvis : HasDistinguishabilityLE (Submodule.span ℂ (Set.range (w N)))
      (supportedOperators σ Y) η) :
    HasDistinguishabilityLE (Submodule.span ℂ (Set.range (w 0))) (supportedOperators σ X)
      (η + pathError p s Q B m v u T a N r) := by
  have hQ : 0 ≤ Q := le_trans (by positivity) hcard
  have hf := filterL1_nonneg p s
  have hε := localEvolutionError_nonneg hQ hB hm hT v u
  have hstep (j : ℕ) (hj : j < N) : ∃ D : V → Mat,
      (∀ i, (D i).IsHermitian) ∧ (∀ i, D i ∈ supportedOperators σ (R i)) ∧
      (∀ i, ‖D i‖ ≤ filterL1 p s * (m * T)) ∧
      Transfers (hermitianUnitaryPath (∑ i, D i) 1) (Submodule.span ℂ (Set.range (w j)))
        (Submodule.span ℂ (Set.range (w (j + 1)))) (stepError p s Q B m v u T) := by
    let F (i : V) := h (j + 1) i - h j i
    have hj' : j + 1 ≤ N := hj
    have hsF : ∀ i, F i ∈ supportedOperators σ (S i) :=
      fun i ↦ sub_mem (hS _ hj' i) (hS _ hj.le i)
    have hR' : ∀ i, F i ∈ supportedOperators σ (R i) := by
      intro i
      obtain ⟨d', _, h1, h2⟩ := hd i
      exact supportedOperators_mono (fun x hx ↦ h2 x ((h1 x hx).le.trans (Nat.zero_le _))) (hsF i)
    have hhF : ∀ i, (F i).IsHermitian := fun i ↦ (hh _ hj' i).sub (hh _ hj.le i)
    have hF : (∑ i, h (j + 1) i) - (∑ i, h j i) = ∑ i, F i := by
      unfold F
      rw [sum_sub_distrib]
    have hprop := exists_truncation_family hcard hB hm hv hu hT (hS _ hj') (hh _ hj')
      (hb _ hj') (hn _ hj') hsF (hchange _ hj) hd
    obtain ⟨D, hD, hDS, hDn, htr⟩ := (hg _ hj').exists_local_transport (hg _ hj.le)
      hδ hΔ (heig _ hj.le) hp hs hsep hT hε (mul_le_mul_of_nonneg_right hcard hm)
      hsmall hF hhF hR' (hchange _ hj) hprop
    refine ⟨D, hD, hDS, hDn, htr.mono ?_⟩
    unfold stepError transportError
    gcongr
  have hbound := distinguishability_le_of_transport_distance
    (stepError_nonneg p hs hQ hB hm hT v u) he hR hvar ha (by positivity) hX hY hstep hvis
  apply hbound.mono
  unfold pathError
  rw [← add_assoc]
  gcongr

end LGT
