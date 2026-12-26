/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterGroundState
import LGTLean.Reduction.PenalizedGap

/-!
# The gap of the matrix of a weakly coupled system

Let `H = ν(l) + Σ_k V_k` be a weakly coupled system of variables `l_i` with values in a finite set
(`LGT.ClusterAlgebra.IsClusterSystem`): the energy `ν` is a sum over the variables, every term `V_k`
has norm at most `v` and acts on at most `k₀` variables, every variable occurs in at most `n` terms,
and an excited variable costs enough energy for the cluster expansion to converge. This file turns
the bounds on the spectrum into statements on the matrix of `H`. Let `|l|` be the number of excited
variables, `l_i ≠ 0`.

* `LGT.ClusterAlgebra.IsClusterSystem.exists_isGapped`: if `m ≤ ν(l) - 2 e n v |l|` for all `l ≠ 0`,
  with `m > 0`, then `H` has a unique ground state, with a gap of at least `m`.
* `LGT.ClusterAlgebra.IsClusterSystem.exists_isGapped_add_penalty`: let the system be weakly coupled
  only among the configurations with `σ(l) = 0`, for a quantity `σ` that is additive over the
  excitations and conserved by the terms, such as the static charges of Gauss' law, and let
  `W(σ(l))` be an energy of the sectors that vanishes for `σ = 0`. If
  `m ≤ ν(l) + W(σ(l)) - 2 e n v |l|` for all `l ≠ 0`, with `m > 0`, then `H + W(σ)` has a unique
  ground state among all states, with a gap of at least `m`, and it lies in the sector `σ = 0`.

The bounds are the library's own. The statements mention no gauge theory; the file moves to QICLean
with `LGT.ClusterAlgebra`.
-/

open Finset Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ClusterAlgebra

open NormedSpace

variable {I B ι : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Zero B]
  [Fintype ι] {ν : (I → B) → ℝ} {V : ι → ClusterAlgebra I B →ₗ[ℂ] ClusterAlgebra I B}
  {p : ι → Finset I} {v Δ : ℝ} {n k : ℕ}

/-- **The gap of a weakly coupled system with energies of the sectors.** Let `σ` be a charge of the
configurations, additive over the excitations, that the terms `V_i` conserve, and let the vacuum
sector `σ = 0` obey the conditions of a weakly coupled system. Add to the Hamiltonian an energy
`W(σ)` of the charge, `W(0) = 0`. If `ν(l) + W(σ(l)) - 2 e n v |l| ≥ m > 0` for all `l ≠ 0`, the
Hamiltonian has a unique ground state among all states, with the gap `m`; it has charge zero and
does not vanish at the vacuum. -/
theorem IsClusterSystem.exists_isGapped_add_penalty {𝒬 : Type*} [AddMonoid 𝒬]
    {σ : (I → B) → 𝒬} (h : IsClusterSystem ν V p (fun l ↦ σ l = 0) v Δ n k)
    (hσ : ∀ l, ∀ A ⊆ excited l, σ l = σ (restrict A l) + σ (restrict Aᶜ l))
    (hVσ : ∀ i (φ φ' : ClusterAlgebra I B) l, (∀ l', σ l' = σ l → φ l' = φ' l') →
      V i φ l = V i φ' l) {W : 𝒬 → ℝ} (hW : W 0 = 0)
    {H : Matrix (I → B) (I → B) ℂ} (hH : H.IsHermitian)
    (hV : ∀ f : (I → B) → ℂ, H *ᵥ f = weight (fun l ↦ ν l + W (σ l)) f + ∑ i, V i f) {m : ℝ}
    (hm0 : 0 < m) (hm : ∀ l, l ≠ 0 → m ≤ ν l + W (σ l) - 2 * Real.exp 1 * n * v * size l) :
    ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (I → B)), ‖Ω‖ = 1 ∧ Ω 0 ≠ 0 ∧ (∀ l, Ω l ≠ 0 → σ l = 0) ∧
      IsGapped H E₀ m ∧ groundSpace H E₀ = Submodule.span ℂ {Ω} := by
  classical
  obtain ⟨s, hs, hF⟩ := h.exists_clusterMap_eq
  set ε : ℂ := (∑ i, exp (-s) * V i (exp s)) 0 with hε
  obtain ⟨g, hg⟩ : ∃ g : ClusterAlgebra I B, g = exp s := ⟨_, rfl⟩
  have hexp0 : g 0 = 1 := by rw [hg, exp_apply_zero, hs.apply_zero, Complex.exp_zero]
  have hgσ : ∀ l, g l ≠ 0 → σ l = 0 := hg ▸ h.exp_mem_neutral hs.neutral
  let y : EuclideanSpace ℂ (I → B) := WithLp.toLp 2 g
  have hy0 : y ≠ 0 := fun h0 ↦ one_ne_zero (hexp0.symm.trans
    (congrArg (fun u : EuclideanSpace ℂ (I → B) ↦ u 0) h0))
  have hHy : H *ᵥ (g : (I → B) → ℂ) = ε • g := by
    refine (hV g).trans (Eq.trans ?_ (show weight ν g + ∑ i, V i g = ε • g by
      rw [hg]
      exact h.weight_add_sum_exp hs hF))
    refine congrArg (· + ∑ i, V i g) (ClusterAlgebra.ext fun l ↦ ?_)
    rw [weight_apply, weight_apply]
    by_cases hl : g l = 0
    · rw [hl, mul_zero, mul_zero]
    · rw [hgσ l hl, hW, add_zero]
  -- the alternative for the eigenvectors
  have key (ψ : EuclideanSpace ℂ (I → B)) (z : ℂ) (hψ : toEuclideanLin H ψ = z • ψ) :
      (∃ a : ℂ, ψ = a • y) ∨ ε.re + m ≤ z.re := by
    obtain ⟨f, hf⟩ : ∃ f : ClusterAlgebra I B, f = WithLp.ofLp ψ := ⟨_, rfl⟩
    have hfψ (l) : f l = ψ l := congrFun hf l
    have h1 (l : I → B) : ((ν l + W (σ l) : ℝ) : ℂ) * f l + ∑ i, V i f l = z * f l := by
      have h2 : H *ᵥ (f : (I → B) → ℂ) = z • (f : (I → B) → ℂ) := by
        rw [hf]
        exact congrArg WithLp.ofLp hψ
      have h3 := congrFun ((hV f).symm.trans h2) l
      rwa [ClusterAlgebra.add_apply, weight_apply, ClusterAlgebra.sum_apply] at h3
    -- the component of the charge `q`
    let c (q : 𝒬) : ClusterAlgebra I B := fun l ↦ if σ l = q then f l else 0
    have hc1 (l : I → B) : c (σ l) l = f l := ite_eq_left rfl
    have hc2 {q : 𝒬} {l : I → B} (hl : σ l ≠ q) : c q l = 0 := ite_eq_right hl
    have hc (q : 𝒬) : weight ν (c q) + ∑ i, V i (c q) = (z - W q) • c q := by
      refine ClusterAlgebra.ext fun l ↦ ?_
      rw [ClusterAlgebra.add_apply, weight_apply, ClusterAlgebra.sum_apply,
        ClusterAlgebra.smul_apply]
      by_cases hl : σ l = q
      · subst hl
        rw [hc1, sum_congr rfl fun i _ ↦ hVσ i (c (σ l)) f l fun l' hl' ↦
          hl' ▸ hc1 l']
        have h2 := h1 l
        push_cast at h2
        linear_combination h2
      · rw [hc2 hl, mul_zero, mul_zero, zero_add]
        refine sum_eq_zero fun i _ ↦ ?_
        rw [hVσ i (c q) 0 l fun l' hl' ↦ hc2 (hl'.symm ▸ hl), map_zero]
        rfl
    by_cases hex : ∃ l₀, f l₀ ≠ 0 ∧ ¬∃ a : ℂ, c (σ l₀) = a • g
    · obtain ⟨l₀, -, hl₀⟩ := hex
      refine Or.inr ?_
      rcases h.eq_smul_or_exists hs hF (hc (σ l₀)) with ⟨a, ha⟩ | ⟨l, hl0, hl1, hE⟩
      · exact absurd ⟨a, hg ▸ ha⟩ hl₀
      have h3 : σ l = σ l₀ := by
        rw [mul_apply] at hl1
        obtain ⟨A, hA, h4⟩ := exists_ne_zero_of_sum_ne_zero hl1
        have h5 : σ (restrict Aᶜ l) = σ l₀ :=
          by_contra fun h6 ↦ right_ne_zero_of_mul h4 (hc2 h6)
        have h6 : s ∈ h.neutral := hs.neutral
        rw [hσ l A (mem_powerset.1 hA), h5,
          h.exp_mem_neutral (neg_mem h6) _ (left_ne_zero_of_mul h4), zero_add]
      have h4 := hm l hl0
      rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re] at hE
      rw [h3] at h4
      linarith
    · push Not at hex
      refine Or.inl ?_
      have h3 (l : I → B) (hl : f l ≠ 0) : σ l = 0 := by
        obtain ⟨a, ha⟩ := hex l hl
        have ha0 : a ≠ 0 := by
          rintro rfl
          refine hl ((hc1 l).symm.trans ?_)
          rw [ha, zero_smul]
          rfl
        have h4 : c (σ l) 0 ≠ 0 := by
          rw [ha, ClusterAlgebra.smul_apply, hexp0, mul_one]
          exact ha0
        rw [← by_contra fun h5 ↦ h4 (hc2 h5)]
        exact h.neutral_zero
      by_cases h4 : ψ = 0
      · exact ⟨0, by rw [h4, zero_smul]⟩
      obtain ⟨l₀, hl₀⟩ : ∃ l, f l ≠ 0 := by
        by_contra h5
        push Not at h5
        exact h4 (by ext l; exact (hfψ l).symm.trans (h5 l))
      obtain ⟨a, ha⟩ := hex l₀ hl₀
      refine ⟨a, ?_⟩
      ext l
      refine (hfψ l).symm.trans (Eq.trans ?_ (congrFun ha l))
      by_cases hl : f l = 0
      · rw [hl]
        by_cases h5 : σ l = σ l₀
        · exact (h5 ▸ (hc1 l).trans hl).symm
        · exact (hc2 h5).symm
      · rw [h3 l₀ hl₀, ← h3 l hl, hc1]
  -- the eigenvalue is real
  have hsymm := isSymmetric_toEuclideanLin_iff.2 hH
  have hyE : toEuclideanLin H y = ε • y := by
    rw [toLpLin_apply]
    exact congrArg (WithLp.toLp 2) hHy
  have hreal (z : ℂ) (ψ : EuclideanSpace ℂ (I → B)) (hψ0 : ψ ≠ 0)
      (hψ : toEuclideanLin H ψ = z • ψ) : (z.re : ℂ) = z :=
    Complex.conj_eq_iff_re.1 (hsymm.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hψ, hψ0⟩))
  have hεr : (ε.re : ℂ) = ε := hreal ε y hy0 hyE
  have hspan : groundSpace H ε.re = Submodule.span ℂ {y} := by
    refine le_antisymm (fun ψ hψ ↦ ?_) ?_
    · rcases key ψ ε.re (mem_groundSpace_iff.1 hψ) with ⟨a, rfl⟩ | h1
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)
      · rw [Complex.ofReal_re] at h1
        linarith
    · rw [Submodule.span_singleton_le_iff_mem, mem_groundSpace_iff, hεr]
      exact hyE
  have hy1 : (‖y‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy0))
  refine ⟨ε.re, (‖y‖ : ℂ)⁻¹ • y, norm_smul_inv_norm (𝕜 := ℂ) hy0, ?_,
    fun l hl ↦ hgσ l (right_ne_zero_of_mul hl), ⟨?_, fun μ hμ ↦ ?_⟩, ?_⟩
  · refine mul_ne_zero hy1 ?_
    change g 0 ≠ 0
    rw [hexp0]
    exact one_ne_zero
  · rw [hspan, Ne, Submodule.span_singleton_eq_bot]
    exact hy0
  · obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
    have h1 := Module.End.mem_eigenspace_iff.1 hψ.1
    have hμr := hreal μ ψ hψ.2 h1
    rcases key ψ μ h1 with ⟨a, rfl⟩ | h2
    · left
      have h3 : μ • a • y = ε • a • y := by rw [← h1, map_smul, hyE, smul_comm]
      rw [hεr]
      exact smul_left_injective ℂ hψ.2 h3
    · right
      rw [← hμr]
      exact Complex.real_le_real.2 h2
  · rw [hspan, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hy1)]

/-- **The gap of the matrix of a weakly coupled system**: the ground state is unique among all
states, does not vanish at the vacuum, and has the gap `m`. -/
theorem IsClusterSystem.exists_isGapped (h : IsClusterSystem ν V p (fun _ ↦ True) v Δ n k)
    {H : Matrix (I → B) (I → B) ℂ} (hH : H.IsHermitian)
    (hV : ∀ f : (I → B) → ℂ, H *ᵥ f = weight ν f + ∑ i, V i f) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ l, l ≠ 0 → m ≤ ν l - 2 * Real.exp 1 * n * v * size l) :
    ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (I → B)), ‖Ω‖ = 1 ∧ Ω 0 ≠ 0 ∧ IsGapped H E₀ m ∧
      groundSpace H E₀ = Submodule.span ℂ {Ω} := by
  obtain ⟨E₀, Ω, h1, h2, -, h3⟩ := IsClusterSystem.exists_isGapped_add_penalty
    (σ := fun _ ↦ (0 : ℕ)) (W := fun _ ↦ 0) (by simpa using h) (fun _ _ _ ↦ rfl)
    (fun i φ φ' l hl ↦ congrArg (V i · l) (ClusterAlgebra.ext fun l' ↦ hl l' rfl)) rfl hH
    (by simpa using hV) hm0 (by simpa using hm)
  exact ⟨E₀, Ω, h1, h2, h3⟩

end ClusterAlgebra

end LGT
