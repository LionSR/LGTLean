/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterEquation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Weakly coupled systems above a product state: the energies of the charged sectors

For the systems of `LGTLean/Reduction/ClusterEquation.lean`, given by Hermitian matrices, the bound
on the eigenvalues is turned into bounds on expectation values.

The terms are matrices on the configurations (`LGT.ClusterAlgebra.ofKernel`). A matrix that connects
only configurations equal outside a set `p` of sites, with matrix elements that do not depend on the
labels outside `p`, is a local term, and its norm is the largest sum of the absolute values of a
column (`LGT.ClusterAlgebra.IsLocalKernel.isLocalTerm`).

Let `σ` be a charge of the configurations, additive over the excitations and conserved by all terms.
**There is a vector `Ω` of charge zero with `Ω(0) = 1` and `H Ω = E₀ Ω`, and every vector `u` of
charge `q` orthogonal to `Ω` satisfies**

`⟨u, H u⟩ ≥ (E₀ + κ) ‖u‖²`, if `κ ≤ ν(l) - 2 e n v |l|` for all `l ≠ 0` of charge `q`

(`LGT.ClusterAlgebra.IsClusterSystem.exists_groundState`; here `e` is Euler's number). For `q ≠ 0`
the orthogonality holds by itself, and this is a bound of the energy of the charges; for `q = 0` it
is a bound of the gap.

The statements mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.ClusterAlgebra.ofKernel` — the operator of a matrix.
* `LGT.ClusterAlgebra.IsLocalKernel` — a matrix that acts on a set of sites.

## Main results

* `LGT.exists_eigenvector_le` — the least eigenvalue on an invariant subspace.
* `LGT.ClusterAlgebra.IsLocalKernel.isLocalTerm` — the local term of a local matrix.
* `LGT.ClusterAlgebra.IsClusterSystem.exists_groundState` — **the ground state and the energies of
  the sectors**.
-/

noncomputable section

namespace LGT

open Finset NormedSpace

/-! ### The least eigenvalue on an invariant subspace -/

section Eigenvector

open scoped InnerProductSpace

variable {X : Type*} [Fintype X]

/-- **The least eigenvalue on an invariant subspace.** Let `K` be a Hermitian matrix and `W` an
invariant subspace. For every nonzero `u ∈ W` there is an eigenvector `φ ∈ W` with a real eigenvalue
`z` such that `z ‖u‖² ≤ ⟨u, K u⟩`. -/
theorem exists_eigenvector_le {K : X → X → ℂ} (hK : ∀ x x', K x x' = star (K x' x))
    {W : Submodule ℂ (X → ℂ)} (hW : ∀ φ ∈ W, (fun x ↦ ∑ x', K x x' * φ x') ∈ W) {u : X → ℂ}
    (hu : u ∈ W) (hu0 : u ≠ 0) :
    ∃ φ ∈ W, φ ≠ 0 ∧ ∃ z : ℝ, (∀ x, ∑ x', K x x' * φ x' = z * φ x) ∧
      z * ∑ x, ‖u x‖ ^ 2 ≤ (∑ x, star (u x) * ∑ x', K x x' * u x').re := by
  classical
  set T : EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X := Matrix.toEuclideanLin (Matrix.of K)
    with hT
  have hTa : ∀ φ x, T φ x = ∑ x', K x x' * φ x' := fun φ x ↦ rfl
  have hsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 (by
    ext x x'
    exact (hK x x').symm)
  set W' : Submodule ℂ (EuclideanSpace ℂ X) := W.comap (WithLp.linearEquiv 2 ℂ (X → ℂ)).toLinearMap
    with hW'
  have hmem : ∀ φ, φ ∈ W' ↔ (φ : X → ℂ) ∈ W := fun φ ↦ Iff.rfl
  have hinv : ∀ φ ∈ W', T φ ∈ W' := fun φ hφ ↦ hW _ hφ
  have hsym' := hsym.restrict_invariant hinv
  let u' : W' := ⟨WithLp.toLp 2 u, hu⟩
  have hu' : u' ≠ 0 := fun h ↦ hu0 (congrArg (fun φ : W' ↦ (φ : EuclideanSpace ℂ X).ofLp) h)
  have : Nontrivial W' := ⟨u', 0, hu'⟩
  obtain ⟨φ, hφ, hφ0⟩ := hsym'.hasEigenvalue_iInf_of_finiteDimensional.exists_hasEigenvector
  set z : ℝ := ⨅ x : { x : W' // x ≠ 0 },
    RCLike.re ⟪(T.restrict hinv) x, (x : W')⟫_ℂ / ‖(x : W')‖ ^ 2 with hz
  refine ⟨(φ : EuclideanSpace ℂ X), φ.2, fun h ↦ hφ0 ?_, z, fun x ↦ ?_, ?_⟩
  · ext x
    exact congrFun h x
  · have h1 := congrArg (fun φ : W' ↦ (φ : EuclideanSpace ℂ X) x)
      (Module.End.mem_eigenspace_iff.1 hφ)
    exact h1
  · have hb : BddBelow (Set.range fun x : { x : W' // x ≠ 0 } ↦
        RCLike.re ⟪(T.restrict hinv) x, (x : W')⟫_ℂ / ‖(x : W')‖ ^ 2) := by
      refine ⟨-‖LinearMap.toContinuousLinearMap (T.restrict hinv)‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h1 := (LinearMap.toContinuousLinearMap (T.restrict hinv)).rayleighQuotient_le_norm
        (x : W')
      exact (abs_le.1 h1).1
    have h1 := ciInf_le hb ⟨u', hu'⟩
    rw [← hz] at h1
    have h2 : 0 < ‖u'‖ ^ 2 := pow_pos (norm_pos_iff.2 hu') 2
    have h3 : ‖u'‖ ^ 2 = ∑ x, ‖u x‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    rw [le_div_iff₀ h2, h3] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← inner_re_symm]
    change (⟪WithLp.toLp 2 u, T (WithLp.toLp 2 u)⟫_ℂ).re = _
    rw [PiLp.inner_apply]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hTa, RCLike.inner_apply, mul_comm]
    rfl

end Eigenvector

namespace ClusterAlgebra

variable {E B : Type*} [Fintype E] [DecidableEq E] [Fintype B]

/-! ### Terms given by matrices -/

/-- **The operator of a matrix** on the configurations. -/
def ofKernel (K : (E → B) → (E → B) → ℂ) : ClusterAlgebra E B →ₗ[ℂ] ClusterAlgebra E B where
  toFun φ := fun l ↦ ∑ l', K l l' * φ l'
  map_add' φ χ := by
    ext l
    simp only [add_apply, mul_add, sum_add_distrib]
    rfl
  map_smul' c φ := by
    ext l
    refine (sum_congr rfl fun l' _ ↦ ?_).trans (mul_sum _ _ _).symm
    exact mul_left_comm _ _ _

theorem ofKernel_apply (K : (E → B) → (E → B) → ℂ) (φ : ClusterAlgebra E B) (l : E → B) :
    ofKernel K φ l = ∑ l', K l l' * φ l' := rfl

/-- **A matrix that acts on the sites of `p`**: it connects only configurations that are equal
outside `p`, its matrix elements do not depend on the labels outside `p`, and the sums of the
absolute values in its columns are at most `v`. -/
structure IsLocalKernel (K : (E → B) → (E → B) → ℂ) (p : Finset E) (v : ℝ) : Prop where
  eq_of_ne_zero : ∀ l l', K l l' ≠ 0 → ∀ e ∉ p, l e = l' e
  update : ∀ l l', ∀ e ∉ p, l e = l' e → ∀ z,
    K (Function.update l e z) (Function.update l' e z) = K l l'
  sum_le : ∀ l', ∑ l, ‖K l l'‖ ≤ v

variable [DecidableEq B] [Zero B]

omit [Fintype B] [DecidableEq B] in
theorem restrict_compl_insert (A : Finset E) (e : E) (l : E → B) :
    restrict (insert e A)ᶜ l = Function.update (restrict Aᶜ l) e 0 := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp [restrict_apply]
  · rw [Function.update_of_ne h, restrict_apply, restrict_apply]
    simp [h]

namespace IsLocalKernel

variable {K : (E → B) → (E → B) → ℂ} {p : Finset E} {v : ℝ}

omit [DecidableEq B] in
/-- The matrix elements do not see the labels outside `p`. -/
theorem restrict_eq (h : IsLocalKernel K p v) {l l' : E → B} (hl : ∀ e ∉ p, l e = l' e)
    {A : Finset E} (hA : Disjoint A p) : K (restrict Aᶜ l) (restrict Aᶜ l') = K l l' := by
  induction A using Finset.induction_on with
  | empty =>
    have h1 : ∀ l : E → B, restrict (∅ᶜ : Finset E) l = l := fun l ↦ by
      funext e
      simp [restrict_apply]
    rw [h1, h1]
  | insert e A he ih =>
    rw [disjoint_insert_left] at hA
    rw [restrict_compl_insert, restrict_compl_insert, h.update _ _ e hA.1, ih hA.2]
    simp only [restrict_apply, hl e hA.1]

/-- **The operator of a local matrix is a local term.** -/
theorem isLocalTerm (h : IsLocalKernel K p v) : IsLocalTerm (ofKernel K) p v where
  norm_le φ := by
    rw [norm_def, norm_def, mul_sum]
    calc ∑ l, ‖ofKernel K φ l‖ ≤ ∑ l, ∑ l', ‖K l l'‖ * ‖φ l'‖ :=
          sum_le_sum fun l _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun l' _ ↦ (norm_mul _ _).le)
      _ = ∑ l', (∑ l, ‖K l l'‖) * ‖φ l'‖ := by
          rw [sum_comm]
          exact sum_congr rfl fun l' _ ↦ (sum_mul _ _ _).symm
      _ ≤ _ := sum_le_sum fun l' _ ↦ mul_le_mul_of_nonneg_right (h.sum_le l') (norm_nonneg _)
  atSite e he φ := by
    ext l
    rw [weight_apply, ofKernel_apply, ofKernel_apply, mul_sum]
    refine sum_congr rfl fun l' _ ↦ ?_
    rw [weight_apply]
    by_cases h1 : K l l' = 0
    · simp [h1]
    · rw [ClusterAlgebra.atSite, ClusterAlgebra.atSite, h.eq_of_ne_zero l l' h1 e he]
      ring
  mul a φ ha := by
    ext l
    -- the sets of excited sites off `p`
    set 𝒜 := (excited l).powerset.filter fun A ↦ Disjoint A p with h𝒜
    have h1 : ∀ (l' : E → B) (φ : ClusterAlgebra E B), (∀ e ∉ p, l e = l' e) →
        (a * φ) l' = ∑ A ∈ 𝒜, a (restrict A l) * φ (restrict Aᶜ l') := fun l' φ hl ↦ by
      have h2 : (excited l').powerset.filter (fun A ↦ Disjoint A p) = 𝒜 := by
        ext A
        simp only [h𝒜, mem_filter, mem_powerset, and_congr_left_iff]
        intro hA
        refine ⟨fun h3 e he ↦ ?_, fun h3 e he ↦ ?_⟩
        · rw [mem_excited, hl e (disjoint_left.1 hA he)]
          exact mem_excited.1 (h3 he)
        · rw [mem_excited, ← hl e (disjoint_left.1 hA he)]
          exact mem_excited.1 (h3 he)
      have h3 : ∀ A ∈ (excited l').powerset, a (restrict A l') * φ (restrict Aᶜ l') ≠ 0 →
          Disjoint A p := fun A hA h4 ↦ disjoint_left.2 fun e he hep ↦ by
        have h5 := ha _ (left_ne_zero_of_mul h4) e hep
        rw [restrict_apply, ite_eq_left he] at h5
        exact mem_excited.1 (mem_powerset.1 hA he) h5
      rw [mul_apply, ← sum_filter_of_ne h3, h2]
      refine sum_congr rfl fun A hA ↦ ?_
      congr 2
      funext e
      rw [restrict_apply, restrict_apply]
      split_ifs with he
      · exact (hl e (disjoint_left.1 (mem_filter.1 hA).2 he)).symm
      · rfl
    rw [h1 l _ fun _ _ ↦ rfl, ofKernel_apply]
    have h2 : ∀ l', K l l' * (a * φ) l' =
        ∑ A ∈ 𝒜, a (restrict A l) * (K l l' * φ (restrict Aᶜ l')) := fun l' ↦ by
      by_cases h3 : K l l' = 0
      · simp [h3]
      · rw [h1 l' φ (h.eq_of_ne_zero l l' h3), mul_sum]
        exact sum_congr rfl fun A _ ↦ mul_left_comm _ _ _
    rw [sum_congr rfl fun l' _ ↦ h2 l', sum_comm]
    refine sum_congr rfl fun A hA ↦ ?_
    have hAp := (mem_filter.1 hA).2
    rw [← mul_sum, ofKernel_apply]
    congr 1
    refine sum_bij_ne_zero (fun l' _ _ ↦ restrict Aᶜ l') (fun _ _ _ ↦ mem_univ _) ?_ ?_ ?_
    · intro l₁ _ h₁ l₂ _ h₂ h12
      funext e
      by_cases he : e ∈ A
      · have hep := disjoint_left.1 hAp he
        rw [← h.eq_of_ne_zero _ _ (left_ne_zero_of_mul h₁) e hep,
          ← h.eq_of_ne_zero _ _ (left_ne_zero_of_mul h₂) e hep]
      · simpa [restrict_apply, he] using congrFun h12 e
    · intro l₂ _ h₂
      have h3 := h.eq_of_ne_zero _ _ (left_ne_zero_of_mul h₂)
      have h4 : restrict Aᶜ (fun e ↦ if e ∈ A then l e else l₂ e) = l₂ := by
        funext e
        rw [restrict_apply]
        by_cases he : e ∈ A
        · have h5 := h3 e (disjoint_left.1 hAp he)
          rw [restrict_apply] at h5
          simpa [he] using h5
        · simp [he]
      have h5 : ∀ e ∉ p, l e = if e ∈ A then l e else l₂ e := fun e he ↦ by
        split_ifs with h6
        · rfl
        · rw [← h3 e he, restrict_apply, ite_eq_left (mem_compl.2 h6)]
      refine ⟨_, mem_univ _, ?_, h4⟩
      rw [h4, ← h.restrict_eq h5 hAp, h4]
      exact h₂
    · intro l' _ h'
      rw [h.restrict_eq (h.eq_of_ne_zero _ _ (left_ne_zero_of_mul h')) hAp]

end IsLocalKernel

/-! ### The ground state and the energies of the sectors -/

section Sector

variable {ι : Type*} [Fintype ι] {ν : (E → B) → ℝ} {K : ι → (E → B) → (E → B) → ℂ}
  {S : ι → Finset E} {v Δ : ℝ} {n k : ℕ} {𝒬 : Type*} [AddCommGroup 𝒬] {σ : (E → B) → 𝒬}

omit [Fintype ι] in
/-- The vacuum component of an exponential. -/
theorem exp_apply_zero (s : ClusterAlgebra E B) : exp s 0 = Complex.exp (s 0) := by
  let f : ClusterAlgebra E B →+* ℂ :=
    { toFun := fun φ ↦ φ 0
      map_one' := by rw [one_apply, ite_eq_left rfl]
      map_mul' := fun φ χ ↦ mul_apply_zero φ χ
      map_zero' := rfl
      map_add' := fun φ χ ↦ rfl }
  rw [Complex.exp_eq_exp_ℂ]
  exact map_exp f (continuous_apply' 0) s

/-- **The ground state and the energies of the sectors.** Let `H = ν + Σ_i K_i` be a weakly coupled
system above the vacuum with Hermitian matrices `K_i`, and `σ` a charge of the configurations that
is additive over the excitations and conserved by the `K_i`. There are a vector `Ω` of charge zero
with vacuum component `1` and a real `E₀` with `H Ω = E₀ Ω`, such that every vector `u` of charge
`q` orthogonal to `Ω` satisfies `⟨u, H u⟩ ≥ (E₀ + κ) ‖u‖²` for every lower bound `κ` of
`ν(l) - 2 e n v |l|` over the configurations `l ≠ 0` of charge `q`, `|l|` the number of excited
sites and `e` Euler's number. -/
theorem IsClusterSystem.exists_groundState
    (h : IsClusterSystem ν (fun i ↦ ofKernel (K i)) S (fun l ↦ σ l = 0) v Δ n k)
    (hK : ∀ i l l', K i l l' = star (K i l' l))
    (hσ : ∀ l, ∀ A ⊆ excited l, σ l = σ (restrict A l) + σ (restrict Aᶜ l))
    (hKσ : ∀ i l l', K i l l' ≠ 0 → σ l = σ l') :
    ∃ (Ω : (E → B) → ℂ) (E₀ : ℝ), Ω 0 = 1 ∧ (∀ l, Ω l ≠ 0 → σ l = 0) ∧
      (∀ l, ν l * Ω l + ∑ i, ∑ l', K i l l' * Ω l' = E₀ * Ω l) ∧
      ∀ (q : 𝒬) (κ : ℝ), (∀ l ≠ 0, σ l = q → κ ≤ ν l - 2 * Real.exp 1 * n * v * size l) →
        ∀ u : (E → B) → ℂ, (∀ l, u l ≠ 0 → σ l = q) → ∑ l, star (Ω l) * u l = 0 →
          (E₀ + κ) * ∑ l, ‖u l‖ ^ 2 ≤
            (∑ l, star (u l) * (ν l * u l + ∑ i, ∑ l', K i l l' * u l')).re := by
  obtain ⟨s, hs, hF⟩ := h.exists_clusterMap_eq
  set z₀ := (∑ i, exp (-s) * ofKernel (K i) (exp s)) 0 with hz₀
  -- the matrix of the Hamiltonian
  set H : (E → B) → (E → B) → ℂ := fun l l' ↦
    (if l = l' then (ν l : ℂ) else 0) + ∑ i, K i l l' with hH
  have hHa : ∀ (φ : (E → B) → ℂ) l, ∑ l', H l l' * φ l' =
      ν l * φ l + ∑ i, ∑ l', K i l l' * φ l' := fun φ l ↦ by
    simp only [hH, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul, sum_ite_eq, mem_univ,
      ite_true]
    rw [sum_comm]
  have hHh : ∀ l l', H l l' = star (H l' l) := fun l l' ↦ by
    simp only [hH, star_add, star_sum]
    congr 1
    · by_cases h1 : l = l'
      · subst h1
        simp
      · simp [h1, Ne.symm h1]
    · exact sum_congr rfl fun i _ ↦ hK i l l'
  have hHσ : ∀ l l', H l l' ≠ 0 → σ l = σ l' := fun l l' h1 ↦ by
    by_cases h2 : l = l'
    · rw [h2]
    · simp only [hH, ite_eq_right h2, zero_add] at h1
      obtain ⟨i, _, h3⟩ := exists_ne_zero_of_sum_ne_zero h1
      exact hKσ i l l' h3
  have hop : ∀ (φ : ClusterAlgebra E B) l, (weight ν φ + ∑ i, ofKernel (K i) φ) l =
      ∑ l', H l l' * φ l' := fun φ l ↦ by
    refine Eq.trans ?_ (hHa φ l).symm
    rw [add_apply, weight_apply, sum_apply]
    rfl
  -- the ground state
  obtain ⟨Ω, hΩ0, hΩσ, hΩe, hΩs⟩ : ∃ Ω : (E → B) → ℂ, Ω 0 = 1 ∧ (∀ l, Ω l ≠ 0 → σ l = 0) ∧
      (∀ l, ∑ l', H l l' * Ω l' = z₀ * Ω l) ∧
        ∀ (φ : ClusterAlgebra E B) c, φ = c • exp s → ∀ l, φ l = c * Ω l := by
    obtain ⟨Ω₀, hΩ₀⟩ : ∃ Ω₀ : ClusterAlgebra E B, Ω₀ = exp s := ⟨_, rfl⟩
    refine ⟨Ω₀, ?_, ?_, fun l ↦ ?_, fun φ c hc l ↦ ?_⟩
    · rw [hΩ₀, exp_apply_zero, hs.apply_zero, Complex.exp_zero]
    · exact hΩ₀ ▸ h.exp_mem_neutral hs.neutral
    · rw [← hop, hΩ₀, h.weight_add_sum_exp hs hF, smul_apply]
    · rw [hc, hΩ₀, smul_apply]
  have hsym : ∀ f g : (E → B) → ℂ, ∑ l, star (f l) * ∑ l', H l l' * g l' =
      ∑ l, star (∑ l', H l l' * f l') * g l := fun f g ↦ by
    simp only [mul_sum, star_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l' _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [star_mul', ← hHh]
    ring
  have hN : 0 < ∑ l, ‖Ω l‖ ^ 2 :=
    sum_pos' (fun l _ ↦ by positivity) ⟨0, mem_univ _, by rw [hΩ0]; norm_num⟩
  have hN' : ∑ l, star (Ω l) * Ω l = ((∑ l, ‖Ω l‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun l _ ↦ Complex.conj_mul' _
  have hz : z₀ = z₀.re := by
    have h1 := hsym Ω Ω
    simp only [hΩe, star_mul'] at h1
    have h2 : z₀ * ∑ l, star (Ω l) * Ω l = star z₀ * ∑ l, star (Ω l) * Ω l := by
      rw [mul_sum, mul_sum]
      calc _ = ∑ l, star (Ω l) * (z₀ * Ω l) := sum_congr rfl fun l _ ↦ by ring
        _ = _ := h1
        _ = _ := sum_congr rfl fun l _ ↦ by ring
    rw [hN'] at h2
    have h3 := mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hN.ne') h2
    exact (Complex.conj_eq_iff_re.1 h3.symm).symm
  refine ⟨Ω, z₀.re, hΩ0, hΩσ, fun l ↦ ?_, fun q κ hκ u hu huΩ ↦ ?_⟩
  · rw [← hHa, hΩe, ← hz]
  by_cases hu0 : u = 0
  · simp [hu0]
  -- the vectors of charge `q` orthogonal to the ground state
  let W : Submodule ℂ ((E → B) → ℂ) :=
    { carrier := {φ | (∀ l, φ l ≠ 0 → σ l = q) ∧ ∑ l, star (Ω l) * φ l = 0}
      add_mem' := fun {f g} hf hg ↦ by
        refine ⟨fun l hl ↦ ?_, ?_⟩
        · by_cases h1 : f l = 0
          · refine hg.1 l fun h2 ↦ hl ?_
            rw [Pi.add_apply, h1, h2, add_zero]
          · exact hf.1 l h1
        · simp only [Pi.add_apply, mul_add, sum_add_distrib, hf.2, hg.2, add_zero]
      zero_mem' := ⟨fun l hl ↦ absurd rfl hl, by simp⟩
      smul_mem' := fun c f hf ↦ by
        refine ⟨fun l hl ↦ hf.1 l (right_ne_zero_of_mul hl), ?_⟩
        calc ∑ l, star (Ω l) * (c * f l) = c * ∑ l, star (Ω l) * f l := by
              rw [mul_sum]
              exact sum_congr rfl fun l _ ↦ mul_left_comm _ _ _
          _ = 0 := by rw [hf.2, mul_zero] }
  have hW : ∀ φ ∈ W, (fun l ↦ ∑ l', H l l' * φ l') ∈ W := fun φ hφ ↦ by
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · obtain ⟨l', _, h1⟩ := exists_ne_zero_of_sum_ne_zero hl
      rw [hHσ l l' (left_ne_zero_of_mul h1)]
      exact hφ.1 l' (right_ne_zero_of_mul h1)
    · beta_reduce
      rw [hsym]
      simp only [hΩe, star_mul', mul_assoc]
      rw [← mul_sum, hφ.2, mul_zero]
  obtain ⟨φ, hφW, hφ0, z, hφz, hzu⟩ := exists_eigenvector_le hHh hW (u := u) ⟨hu, huΩ⟩ hu0
  simp only [hHa] at hzu
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hzu
  -- the eigenvalue
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : ClusterAlgebra E B, ∀ l, φ₀ l = φ l := ⟨φ, fun _ ↦ rfl⟩
  have h1 : weight ν φ₀ + ∑ i, ofKernel (K i) φ₀ = (z : ℂ) • φ₀ := by
    ext l
    simp only [hop, hφ₀, hφz, smul_apply]
  rcases h.eq_smul_or_exists hs hF h1 with ⟨c, hc⟩ | ⟨l, hl0, hl, h2⟩
  · refine absurd ?_ hφ0
    have h2 : c * ((∑ l, ‖Ω l‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← hN', ← hφW.2, mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [← hφ₀, hΩs φ₀ c hc l]
      ring
    have h3 := (mul_eq_zero.1 h2).resolve_right (Complex.ofReal_ne_zero.2 hN.ne')
    funext l
    rw [← hφ₀, hΩs φ₀ c hc l, h3, zero_mul]
    rfl
  · have h3 : σ l = q := by
      rw [mul_apply] at hl
      obtain ⟨A, hA, h4⟩ := exists_ne_zero_of_sum_ne_zero hl
      have h5 := right_ne_zero_of_mul h4
      rw [hφ₀] at h5
      have h6 : s ∈ h.neutral := hs.neutral
      rw [hσ l A (mem_powerset.1 hA), hφW.1 _ h5,
        h.exp_mem_neutral (neg_mem h6) _ (left_ne_zero_of_mul h4), zero_add]
    have h4 := hκ l hl0 h3
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    linarith

end Sector

end ClusterAlgebra

end LGT
