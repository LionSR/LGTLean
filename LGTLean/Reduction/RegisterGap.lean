/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterGroundState
import LGTLean.Reduction.GroundStateBox
import LGTLean.Reduction.PenalizedGap
import LGTLean.Reduction.StrongCoupling
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.ManyBody.Dynamics.Interaction

/-!
# The gap at strong coupling on a finite register

Let every site `e` of a finite set carry a variable `l_e` with values in a finite subset `R ∋ 0` of
a commutative group `G`: all of `G = ℤ_N`, or the fluxes `|l| ≤ Λ` of a truncated `U(1)` theory. The
Hamiltonian

`H = Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})`,

where `T_w` translates `l` by `w` if this does not leave the register and is zero otherwise, is a
sum of Hermitian terms on single sites and on the supports of the `w_k`
(`LGT.FluxTail.registerInteraction`), of norm at most `max_R |φ|` and `2 c`. Let `φ(0) = 0` and
`φ ≥ Δ` elsewhere, let every `w_k` act on at most `k₀` sites and every site belong to at most `n` of
them. If `4 (k₀ + 2) e n c < Δ`, then

* `H` has a unique ground state among all states, with a gap of at least `Δ - 4 e n c`, whatever the
  number of sites and the register;
* the ground state does not vanish at `l = 0`, so that it belongs to the sector of `l = 0` of every
  quantity that the translations `w_k` conserve, such as the static charges of Gauss' law.

(`LGT.FluxTail.exists_isGapped_registerInteraction`.) This is the matrix form of the theorems of
`LGTLean/Reduction/StrongCouplingGap.lean`, for the use with statements on finite systems. The
first step is a statement on every weakly coupled system
(`LGT.ClusterAlgebra.IsClusterSystem.exists_isGapped`). The bounds are the library's own.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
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

/-- **The gap of the matrix of a weakly coupled system**: the ground state is unique among all
states, does not vanish at the vacuum, and has the gap `m`. -/
theorem IsClusterSystem.exists_isGapped (h : IsClusterSystem ν V p (fun _ ↦ True) v Δ n k)
    {H : Matrix (I → B) (I → B) ℂ} (hH : H.IsHermitian)
    (hV : ∀ f : (I → B) → ℂ, H *ᵥ f = weight ν f + ∑ i, V i f) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ l, l ≠ 0 → m ≤ ν l - 2 * Real.exp 1 * n * v * size l) :
    ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (I → B)), ‖Ω‖ = 1 ∧ Ω 0 ≠ 0 ∧ IsGapped H E₀ m ∧
      groundSpace H E₀ = Submodule.span ℂ {Ω} := by
  obtain ⟨s, hs, hF⟩ := h.exists_clusterMap_eq
  set ε : ℂ := (∑ i, exp (-s) * V i (exp s)) 0 with hε
  obtain ⟨g, hg⟩ : ∃ g : ClusterAlgebra I B, g = exp s := ⟨_, rfl⟩
  have hexp0 : g 0 = 1 := by rw [hg, exp_apply_zero, hs.apply_zero, Complex.exp_zero]
  let y : EuclideanSpace ℂ (I → B) := WithLp.toLp 2 g
  have hy0 : y ≠ 0 := fun h0 ↦ one_ne_zero (hexp0.symm.trans
    (congrArg (fun u : EuclideanSpace ℂ (I → B) ↦ u 0) h0))
  have hHy : H *ᵥ (g : (I → B) → ℂ) = ε • g := (hV g).trans (by
    rw [hg]
    exact h.weight_add_sum_exp hs hF)
  -- the alternative for the eigenvectors
  have key (ψ : EuclideanSpace ℂ (I → B)) (z : ℂ) (hψ : toEuclideanLin H ψ = z • ψ) :
      (∃ a : ℂ, ψ = a • y) ∨ ε.re + m ≤ z.re := by
    have h1 : weight ν (WithLp.ofLp ψ : ClusterAlgebra I B) + ∑ i, V i (WithLp.ofLp ψ) =
        z • (WithLp.ofLp ψ : ClusterAlgebra I B) := by
      rw [← hV]
      have := congrArg WithLp.ofLp hψ
      rwa [toLpLin_apply] at this
    rcases h.eq_smul_or_exists hs hF h1 with ⟨a, ha⟩ | ⟨l, hl0, -, hE⟩
    · rw [← hg] at ha
      exact Or.inl ⟨a, congrArg (WithLp.toLp 2) ha⟩
    · refine Or.inr ?_
      have h2 := hm l hl0
      rw [Complex.sub_re] at hE
      linarith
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
  refine ⟨ε.re, (‖y‖ : ℂ)⁻¹ • y, norm_smul_inv_norm (𝕜 := ℂ) hy0, ?_, ⟨?_, fun μ hμ ↦ ?_⟩, ?_⟩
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

end ClusterAlgebra

namespace FluxTail

open ClusterAlgebra

variable {E G K H : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] [Fintype K]
  [AddCommGroup H] {R : Finset G}

/-! ### The Hamiltonian as a sum of local terms -/

/-- The matrix of the translation by `w` on a register, zero where it leaves the register. -/
def shiftMatrix (w : E → G) : Matrix (E → R) (E → R) ℂ :=
  Matrix.of fun l l' ↦ if lift l' = lift l + w then 1 else 0

theorem shiftMatrix_mulVec (w : E → G) (f : ClusterAlgebra E R) :
    shiftMatrix w *ᵥ (f : (E → R) → ℂ) = shiftOp w f := by
  funext l
  refine (sum_congr rfl fun l' _ ↦ ?_).trans (shiftOp_apply w f l).symm
  change (if lift l' = lift l + w then (1 : ℂ) else 0) * f l' = _
  split_ifs
  exacts [one_mul _, zero_mul _]

omit [DecidableEq E] in
theorem conjTranspose_shiftMatrix (w : E → G) :
    (shiftMatrix (R := R) w)ᴴ = shiftMatrix (-w) := by
  ext l l'
  simp only [conjTranspose_apply, shiftMatrix, of_apply, apply_ite star, star_one, star_zero]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
  · rw [h, add_neg_cancel_right]
  · rw [h, neg_add_cancel_right]

theorem norm_shiftMatrix_le (w : E → G) : ‖shiftMatrix (R := R) w‖ ≤ 1 := by
  refine l2_opNorm_le_one_of_conjTranspose_mul_self_le_one ?_
  have h1 : (shiftMatrix (R := R) w)ᴴ * shiftMatrix w =
      diagonal fun l' ↦ if ∃ l : E → R, lift l' = lift l + w then 1 else 0 := by
    ext l₁ l₂
    have h2 (l : E → R) : (shiftMatrix (R := R) w)ᴴ l₁ l * shiftMatrix w l l₂ =
        if lift l₁ = lift l + w ∧ lift l₂ = lift l + w then 1 else 0 := by
      simp only [conjTranspose_apply, shiftMatrix, of_apply, apply_ite star, star_one, star_zero,
        ite_and]
      split_ifs <;> simp
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [h2]
    by_cases h3 : ∃ l : E → R, lift l₁ = lift l + w ∧ lift l₂ = lift l + w
    · obtain ⟨l, hl₁, hl₂⟩ := h3
      rw [sum_eq_single l (fun l' _ hl' ↦ ite_eq_right fun h4 ↦ hl' (lift_injective
        (add_right_cancel (h4.1.symm.trans hl₁)))) fun h4 ↦ absurd (mem_univ l) h4,
        ite_eq_left ⟨hl₁, hl₂⟩, ite_eq_left (lift_injective (hl₁.trans hl₂.symm)),
        ite_eq_left ⟨l, hl₁⟩]
    · rw [sum_eq_zero fun l _ ↦ ite_eq_right fun h4 ↦ h3 ⟨l, h4⟩]
      split_ifs with h4 h5
      · subst h4
        exact absurd (h5.imp fun l hl ↦ ⟨hl, hl⟩) h3
      · rfl
      · rfl
  rw [h1, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro l
  split_ifs
  exacts [norm_one.le, norm_zero.trans_le zero_le_one]

theorem shiftMatrix_mem_supportedOperators (w : E → G) :
    shiftMatrix (R := R) w ∈
      supportedOperators (fun _ : E ↦ R) (univ.filter fun e ↦ w e ≠ 0) := by
  rw [mem_supportedOperators_iff]
  refine ⟨fun l l' ⟨e, he, hne⟩ ↦ ite_eq_right fun h ↦ hne ?_, fun l l' m m' h1 h2 h3 h4 ↦ ?_⟩
  · have h1 : w e = 0 := by simpa using he
    have h2 := congrFun h e
    rw [Pi.add_apply, h1, add_zero] at h2
    exact Subtype.ext h2.symm
  · refine if_congr ?_ rfl rfl
    simp only [funext_iff, Pi.add_apply]
    refine forall_congr' fun e ↦ ?_
    by_cases he : e ∈ univ.filter fun e ↦ w e ≠ 0
    · rw [lift_apply, lift_apply, lift_apply, lift_apply, h1 e he, h2 e he]
    · have h5 : w e = 0 := by simpa using he
      rw [lift_apply, lift_apply, lift_apply, lift_apply, h3 e he, h4 e he, h5, add_zero, add_zero]
      exact iff_of_true rfl rfl

variable (R) in
/-- **The Hamiltonian `Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` on a register** as a sum of local
terms. -/
def registerInteraction (φ : G → ℝ) (c : ℝ) (w : K → E → G) :
    Interaction (fun _ : E ↦ R)
      (Sum.elim (fun e ↦ {e}) fun k ↦ univ.filter fun e ↦ w k e ≠ 0 : E ⊕ K → Finset E) where
  term := Sum.elim (fun e ↦ diagonal fun l ↦ (φ (l e) : ℂ))
    fun k ↦ ((-c : ℝ) : ℂ) • (shiftMatrix (w k) + shiftMatrix (-w k))
  mem := by
    rintro (e | k)
    · refine diagonal_mem_supportedOperators fun l l' h ↦ ?_
      rw [h e (mem_singleton_self e)]
    · have h1 := shiftMatrix_mem_supportedOperators (R := R) (-w k)
      simp only [Pi.neg_apply, neg_ne_zero] at h1
      exact (supportedOperators _ _).smul_mem
        (add_mem (shiftMatrix_mem_supportedOperators (w k)) h1) _

omit [Fintype K] in
theorem isHermitian_registerInteraction (φ : G → ℝ) (c : ℝ) (w : K → E → G) (j : E ⊕ K) :
    ((registerInteraction R φ c w).term j).IsHermitian := by
  rcases j with e | k
  · exact isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _
  · change (((-c : ℝ) : ℂ) • (shiftMatrix (w k) + shiftMatrix (-w k)))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_shiftMatrix, conjTranspose_shiftMatrix,
      neg_neg, add_comm (shiftMatrix (-w k)), Complex.star_def, Complex.conj_ofReal]
    rfl

omit [Fintype K] in
/-- The terms have norm at most `J` if `|φ| ≤ J` on the register and `2 c ≤ J`. -/
theorem norm_registerInteraction_le {φ : G → ℝ} {c J : ℝ} (hc : 0 ≤ c) (hφ : ∀ b ∈ R, |φ b| ≤ J)
    (hcJ : 2 * c ≤ J) (w : K → E → G) (j : E ⊕ K) :
    ‖(registerInteraction R φ c w).term j‖ ≤ J := by
  have hJ : 0 ≤ J := by linarith
  rcases j with e | k
  · change ‖diagonal fun l : E → R ↦ (φ (l e) : ℂ)‖ ≤ J
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hJ]
    intro l
    rw [Complex.norm_real]
    exact hφ _ (l e).2
  · change ‖((-c : ℝ) : ℂ) • (shiftMatrix (w k) + shiftMatrix (-w k))‖ ≤ J
    rw [norm_smul, Complex.norm_real, norm_neg, Real.norm_of_nonneg hc]
    have h1 := (norm_add_le (shiftMatrix (R := R) (w k)) (shiftMatrix (-w k))).trans
      (add_le_add (norm_shiftMatrix_le _) (norm_shiftMatrix_le _))
    nlinarith

theorem hamiltonian_registerInteraction (φ : G → ℝ) (c : ℝ) (w : K → E → G) :
    (registerInteraction R φ c w).hamiltonian =
      diagonal (fun l ↦ (registerDiag φ l : ℂ)) +
        ∑ k, ((-c : ℝ) : ℂ) • (shiftMatrix (w k) + shiftMatrix (-w k)) := by
  rw [Interaction.hamiltonian, Fintype.sum_sum_type]
  congr 1
  ext l l'
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl, registerDiag, Complex.ofReal_sum]
    exact sum_congr rfl fun e _ ↦ diagonal_apply_eq _ _
  · rw [ite_eq_right h]
    exact sum_eq_zero fun e _ ↦ diagonal_apply_ne _ h

/-- **The Hamiltonian on a register is the matrix of the Hamiltonian on all configurations** between
the configurations of the register. -/
theorem IsFluxSystem.boxMatrix_eq {𝓗 : HopData (E → G) K} {φ : G → ℝ} {c : ℝ} {w : K → E → G}
    (h : IsFluxSystem 𝓗 φ c w) :
    boxMatrix ⟨lift, lift_injective⟩ 𝓗.diag (hoppingPart 𝓗) =
      (registerInteraction R φ c w).hamiltonian := by
  ext l l'
  rw [boxMatrix_hoppingPart_apply, hamiltonian_registerInteraction, Matrix.add_apply,
    diagonal_apply, Matrix.sum_apply]
  refine congrArg₂ _ (if_congr Iff.rfl ?_ rfl) (sum_congr rfl fun k _ ↦ ?_)
  · exact congrArg _ (h.diag _)
  · rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add]
    simp only [h.perm, h.coeff, Complex.conj_ofReal]
    refine congrArg₂ _ ?_ ?_
    · change (if lift l + w k = lift l' then _ else 0) =
        _ * (if lift l' = lift l + w k then (1 : ℂ) else 0)
      rw [mul_ite, mul_one, mul_zero]
      exact if_congr eq_comm rfl rfl
    · change (if lift l' + w k = lift l then _ else 0) =
        _ * (if lift l' = lift l + -w k then (1 : ℂ) else 0)
      rw [mul_ite, mul_one, mul_zero]
      exact if_congr ⟨fun h1 ↦ by rw [← h1, add_neg_cancel_right], fun h1 ↦ by
        rw [h1, neg_add_cancel_right]⟩ rfl rfl

/-- The Hamiltonian connects only configurations with the same conserved quantity. -/
theorem eq_of_hamiltonian_registerInteraction_ne_zero {φ : G → ℝ} {c : ℝ} {w : K → E → G}
    (D : (E → G) →+ H) (hD : ∀ k, D (w k) = 0) {l l' : E → R}
    (h : (registerInteraction R φ c w).hamiltonian l l' ≠ 0) : D (lift l) = D (lift l') := by
  by_contra h1
  have h2 (u : E → G) (hu : D u = 0) : shiftMatrix u l l' = 0 := ite_eq_right fun h3 ↦ h1 (by
    rw [h3, map_add, hu, add_zero])
  refine h ?_
  rw [hamiltonian_registerInteraction, Matrix.add_apply,
    diagonal_apply_ne _ fun h3 ↦ h1 (by rw [h3]), zero_add, Matrix.sum_apply]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.add_apply, h2 _ (hD k), h2 _ (by rw [map_neg, hD, neg_zero]),
    add_zero, smul_zero]

/-- **The gap at strong coupling on a finite register.** Let `φ(0) = 0` and `φ ≥ Δ > 0` elsewhere,
let every translation act on at most `k₀` sites and every site belong to at most `n` of them, and
let `4 (k₀ + 2) e n c < Δ`. Then `Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` has a unique ground state
among all states of the register, with a gap of at least `Δ - 4 e n c`, and the ground state does
not vanish at `l = 0`. -/
theorem exists_isGapped_registerInteraction [Fact ((0 : G) ∈ R)] {φ : G → ℝ} {c Δ : ℝ}
    {w : K → E → G} {n k₀ : ℕ} (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) :
    0 < Δ - 4 * Real.exp 1 * n * c ∧ ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (E → R)),
      ‖Ω‖ = 1 ∧ Ω 0 ≠ 0 ∧
        IsGapped (registerInteraction R φ c w).hamiltonian E₀ (Δ - 4 * Real.exp 1 * n * c) ∧
          groundSpace (registerInteraction R φ c w).hamiltonian E₀ = Submodule.span ℂ {Ω} := by
  have hsys := isClusterSystem_register (R := R) (D := (0 : (E → G) →+ ℤ)) hc hφ0 hφ hΔ hk₀ hk hn
    hsmall fun _ ↦ rfl
  have h0 : (fun l : E → R ↦ (0 : (E → G) →+ ℤ) (lift l) = 0) = fun _ ↦ True :=
    funext fun _ ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  rw [h0] at hsys
  have hx : 0 ≤ Real.exp 1 * n * c := by positivity
  have hm0 : 0 < Δ - 4 * Real.exp 1 * n * c := by
    have h1 : 4 * (k₀ + 2) * Real.exp 1 * n * c =
      4 * Real.exp 1 * n * c + (4 * k₀ + 4) * (Real.exp 1 * n * c) := by ring
    have h2 : 0 ≤ (4 * (k₀ : ℝ) + 4) * (Real.exp 1 * n * c) := by positivity
    linarith
  refine ⟨hm0, hsys.exists_isGapped (isSelfAdjoint_sum _ fun j _ ↦
    isHermitian_registerInteraction φ c w j) (fun f ↦ ?_) hm0 fun l hl ↦ ?_⟩
  · refine (congrArg (· *ᵥ f) (hamiltonian_registerInteraction φ c w)).trans ?_
    rw [add_mulVec, sum_mulVec]
    refine congrArg₂ _ (funext fun l ↦ mulVec_diagonal _ _ _) (sum_congr rfl fun k _ ↦ ?_)
    rw [smul_mulVec, add_mulVec]
    exact congrArg _ (congrArg₂ _ (shiftMatrix_mulVec (w k) f) (shiftMatrix_mulVec (-w k) f))
  · have h1 : (1 : ℝ) ≤ size l := by
      obtain ⟨e, he⟩ := Function.ne_iff.1 hl
      exact Nat.one_le_cast.2 (card_pos.2 ⟨e, mem_excited.2 he⟩)
    have h2 := hsys.mul_size_le l trivial
    nlinarith

end FluxTail

end LGT
