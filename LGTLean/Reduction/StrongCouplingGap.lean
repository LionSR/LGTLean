/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateGap
import LGTLean.Reduction.StrongCoupling

/-!
# The gap at strong coupling

Let `H = Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` on the functions of `l ∈ G^E`, `G` a commutative
group, and let `D` be a homomorphism on `G^E` that the shifts `w_k` do not change. Under the
conditions of `LGTLean/Reduction/StrongCoupling.lean` the Hamiltonian has a unique ground state
among the states with `D l = 0`, and the gap above it is at least the least value of

`Σ_{e : l_e ≠ 0} (φ(l_e) - 4 e n c)`   over the `l ≠ 0` with `D l = 0`

(`LGT.FluxTail.IsFluxSystem.exists_isGappedGroundStateOn`). The bound depends neither on the number
of variables nor on a truncation of `G`.

*The argument.* On the finite set of the `l` with values in a finite set `R` all eigenvectors other
than the ground state have an energy larger by at least this value, by
`LGT.ClusterAlgebra.IsClusterSystem.eq_smul_or_exists`; adding `m |χ⟩⟨χ|`, `χ` the ground state, to
the Hamiltonian therefore gives an operator with the least eigenvalue at least `E + m`
(`LGT.FluxTail.IsFluxSystem.exists_register_gap`). The limit of large `R` is
`LGT.FluxTail.add_mul_norm_sq_le_energy_of_eventually`.

The bounds are the library's own. The statements mention no gauge theory; the file moves to QICLean
with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.IsFluxSystem.exists_register_gap` — the gap on a finite register.
* `LGT.FluxTail.IsFluxSystem.exists_isGappedGroundStateOn` — **the ground state is unique, with a
  gap**, uniformly in the volume and without truncation.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset Filter ClusterAlgebra

namespace FluxTail

variable {E G K H : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] [Fintype K]
  [AddCommGroup H] {R : Finset G} {𝓗 : HopData (E → G) K} {φ : G → ℝ} {c Δ m : ℝ} {w : K → E → G}
  {D : (E → G) →+ H} {n k₀ : ℕ}

omit [DecidableEq E] in
/-- **The gap on a finite register.** At strong coupling there is a normalized state `χ` on the
configurations with values in `R` and `D x = 0` such that every state `y` of finite support on these
configurations satisfies `(E₀ + m) ‖y‖² ≤ ⟨y, H y⟩ + m |⟨χ, y⟩|²`, `E₀` the least energy with
`D x = 0`. The number `m` is a lower bound of `Σ_{e : x_e ≠ 0} (φ(x_e) - 4 e n c)` over the
configurations `x ≠ 0` with `D x = 0` and does not depend on the register. -/
theorem IsFluxSystem.exists_register_gap (h : IsFluxSystem 𝓗 φ c w)
    (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b)
    (hΔ : 0 < Δ) (hk₀ : 0 < k₀) (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (hD : ∀ k, D (w k) = 0) (hm0 : 0 < m)
    (hm : ∀ x, x ≠ 0 → D x = 0 →
      m ≤ ∑ e, if x e = 0 then 0 else φ (x e) - 4 * Real.exp 1 * n * c)
    (hR : (0 : G) ∈ R) :
    ∃ χ : ℓ²(E → G, ℂ), ‖χ‖ = 1 ∧ ∀ y ∈ trialStates (registerSector (E := E) R D 0),
      (𝓗.groundEnergy {x | D x = 0} + m) * ‖y‖ ^ 2 ≤
        energy 𝓗.diag (hoppingPart 𝓗) y + m * ‖inner ℂ χ y‖ ^ 2 := by
  classical
  have : Fact ((0 : G) ∈ R) := ⟨hR⟩
  have hφ' : ∀ b, 0 ≤ φ b := fun b ↦ by
    by_cases hb : b = 0
    · rw [hb, hφ0]
    · exact hΔ.le.trans (hφ b hb)
  set S : Set (E → G) := registerSector R D 0 with hS
  have hne : S.Nonempty := ⟨0, fun _ ↦ hR, map_zero D⟩
  set T := cutHopping 𝓗 S with hT
  have hTs : IsSelfAdjoint T := isSelfAdjoint_cutHopping 𝓗 S
  -- the ground state on the register
  obtain ⟨χ, h1, h2, h3⟩ := exists_apply_eq_groundEnergy hd hTs hne
    fun y _ x hx ↦ cutHopping_apply_of_notMem y hx
  refine ⟨χ, h1, ?_⟩
  set E₁ := groundEnergy 𝓗.diag T S with hE₁
  -- the exponential
  have hsys := isClusterSystem_register (R := R) (D := D) hc hφ0 hφ hΔ hk₀ hk hn hsmall hD
  obtain ⟨s, hs, hF⟩ := hsys.exists_clusterMap_eq
  set ε : ℂ := (∑ i, NormedSpace.exp (-s) * registerHop c w i (NormedSpace.exp s)) 0 with hε
  have hexp0 : NormedSpace.exp s ≠ 0 := fun h0 ↦ by
    have h1 : NormedSpace.exp (-s) * NormedSpace.exp s = 1 := by
      rw [← NormedSpace.exp_add, neg_add_cancel, NormedSpace.exp_zero]
    rw [h0, mul_zero] at h1
    simpa using congrArg norm h1
  have hEε : E₁ ≤ ε.re := by
    rw [hE₁, hT, groundEnergy_cutHopping]
    exact h.groundEnergy_le_re hφ' (S := registerSector R D 0) hexp0
      (fun l hl ↦ ⟨fun e ↦ (l e).2, hsys.exp_mem_neutral hs.neutral l hl⟩)
      (hsys.weight_add_sum_exp hs hF)
  have hE₀ : 𝓗.groundEnergy {x | D x = 0} ≤ E₁ := by
    rw [hE₁, hT, groundEnergy_cutHopping]
    exact groundEnergy_anti (d₀ := 0) (h.zero_le_diag hφ') _ hne fun x hx ↦ hx.2
  -- the alternative for the eigenvectors on the register
  have key : ∀ ψ : ℓ²(E → G, ℂ), (∀ x ∉ S, ψ x = 0) → ∀ z : ℝ,
      (∀ x, 𝓗.diag x * ψ x + T ψ x = z * ψ x) →
        (∃ a : ℂ, ∀ l : E → R, ψ (lift l) = a * NormedSpace.exp s l) ∨ E₁ + m ≤ z := by
    intro ψ hψ z hz
    set f : ClusterAlgebra E R := fun l ↦ ψ (lift l) with hf
    have hfE := h.register_eq hD hψ hz (f := f) fun _ ↦ rfl
    rcases hsys.eq_smul_or_exists hs hF hfE with ⟨a, ha⟩ | ⟨l, hl0, hl, hE⟩
    · left
      refine ⟨a, fun l ↦ ?_⟩
      have h4 := congrFun ha l
      rwa [ClusterAlgebra.smul_apply] at h4
    · right
      have hlq : D (lift l) = 0 := by
        rw [mul_apply] at hl
        obtain ⟨A, _, h2⟩ := exists_ne_zero_of_sum_ne_zero hl
        have h3 := hsys.exp_mem_neutral (neg_mem hs.neutral) _ (left_ne_zero_of_mul h2)
        rw [lift_eq_add A l, map_add, h3, zero_add]
        by_contra h4
        exact right_ne_zero_of_mul h2 (hψ _ fun h5 ↦ h4 h5.2)
      have h2 := hm _ (fun h4 ↦ hl0 (lift_injective (h4.trans lift_zero.symm))) hlq
      rw [registerDiag_sub_eq hφ0, Complex.sub_re, Complex.ofReal_re] at hE
      linarith
  obtain ⟨a₀, ha₀⟩ : ∃ a : ℂ, ∀ l : E → R, χ (lift l) = a * NormedSpace.exp s l :=
    (key χ h2 E₁ h3).resolve_right (by linarith)
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    rw [eq_zero_of_register h2 fun l ↦ by rw [ha₀, zero_mul], norm_zero] at h1
    exact zero_ne_one h1
  -- the Hamiltonian with the projection on the ground state added
  set Q : ℓ²(E → G, ℂ) →L[ℂ] ℓ²(E → G, ℂ) := (m : ℂ) • InnerProductSpace.rankOne ℂ χ χ with hQ
  have hQa : ∀ y, Q y = ((m : ℂ) * inner ℂ χ y) • χ := fun y ↦ by
    rw [hQ, _root_.smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
  have hQs : IsSelfAdjoint Q := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', hQ, map_smulₛₗ,
      InnerProductSpace.adjoint_rankOne, Complex.conj_ofReal]
  have hQe : ∀ y, energy 𝓗.diag (T + Q) y = energy 𝓗.diag T y + m * ‖inner ℂ χ y‖ ^ 2 :=
    fun y ↦ by
      rw [energy, energy, _root_.add_apply, inner_add_right, Complex.add_re,
        add_assoc, hQa, inner_smul_right, mul_assoc, ← inner_conj_symm y χ, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨y₁, h4, h5, h6⟩ := exists_apply_eq_groundEnergy hd (hTs.add hQs) hne fun y _ x hx ↦ by
    rw [_root_.add_apply, lp.coeFn_add, Pi.add_apply,
      cutHopping_apply_of_notMem y hx, hQa, lp.coeFn_smul, Pi.smul_apply, h2 x hx, smul_zero,
      add_zero]
  set E₂ := groundEnergy 𝓗.diag (T + Q) S with hE₂
  have h6' : ∀ x, 𝓗.diag x * y₁ x + T y₁ x + (m : ℂ) * inner ℂ χ y₁ * χ x = E₂ * y₁ x := fun x ↦ by
    rw [← h6 x, _root_.add_apply, lp.coeFn_add, Pi.add_apply, hQa, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, add_assoc]
  have hE₂ : E₁ + m ≤ E₂ := by
    by_cases hin : inner ℂ χ y₁ = 0
    · have h7 : ∀ x, 𝓗.diag x * y₁ x + T y₁ x = E₂ * y₁ x := fun x ↦ by
        rw [← h6' x, hin, mul_zero, zero_mul, add_zero]
      refine (key y₁ h5 E₂ h7).resolve_left fun ⟨a, ha⟩ ↦ ?_
      have h8 : y₁ - (a / a₀) • χ = 0 := by
        refine eq_zero_of_register (R := R) (D := D) (q := 0) (fun x hx ↦ ?_) fun l ↦ ?_
        · rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, h5 x hx, h2 x hx, smul_zero,
            sub_zero]
        · rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, ha, ha₀, smul_eq_mul]
          field_simp
          ring
      rw [sub_eq_zero] at h8
      rw [h8, inner_smul_right, inner_self_eq_norm_sq_to_K, h1] at hin
      have h9 : a / a₀ = 0 := by simpa using hin
      rw [h8, h9, zero_smul, norm_zero] at h4
      exact zero_ne_one h4
    · -- the overlap with the ground state
      have h7 : inner ℂ χ (T y₁) = inner ℂ (T χ) y₁ :=
        ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hTs) χ y₁).symm
      have h8 : inner ℂ χ ((E₂ : ℂ) • y₁ - T y₁ - ((m : ℂ) * inner ℂ χ y₁) • χ) =
          inner ℂ ((E₁ : ℂ) • χ - T χ) y₁ := by
        refine (lp.inner_eq_tsum _ _).trans (Eq.trans (tsum_congr fun x ↦ ?_)
          (lp.inner_eq_tsum _ _).symm)
        have h9 : ((E₂ : ℂ) • y₁ - T y₁ - ((m : ℂ) * inner ℂ χ y₁) • χ) x = 𝓗.diag x * y₁ x := by
          rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← h6' x]
          ring
        have h10 : ((E₁ : ℂ) • χ - T χ) x = 𝓗.diag x * χ x := by
          rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← h3 x]
          ring
        rw [h9, h10, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
        ring
      rw [inner_sub_right, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_right,
        inner_smul_left, h7, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, h1] at h8
      have h9 : (((E₂ - m - E₁ : ℝ)) : ℂ) * inner ℂ χ y₁ = 0 := by
        push_cast
        push_cast at h8
        linear_combination h8
      have h10 : E₂ - m - E₁ = 0 := by
        exact_mod_cast (mul_eq_zero.1 h9).resolve_right hin
      linarith
  intro y hy
  have h7 := groundEnergy_mul_le (d := 𝓗.diag) (d₀ := 0) (h.zero_le_diag hφ') (T + Q) hy
  rw [hQe, hT, energy_cutHopping _ fun _ ↦ apply_eq_zero_of_mem_trialStates hy] at h7
  exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans h7

omit [DecidableEq E] in
/-- **The mass gap at strong coupling.** Let `D` be a homomorphism that the shifts `w_k` do not
change, `φ(0) = 0` and `φ ≥ Δ` off zero, let every shift change at most `k₀` of the variables and
every variable be changed by at most `n` of the shifts, and `4 (k₀ + 2) e n c < Δ`. Let `m > 0` be a
lower bound of `Σ_{e : x_e ≠ 0} (φ(x_e) - 4 e n c)` over the `x ≠ 0` with `D x = 0`. Then the
Hamiltonian has a ground state in the sector `D x = 0` with the gap `m`. -/
theorem IsFluxSystem.exists_isGappedGroundStateOn (h : IsFluxSystem 𝓗 φ c w)
    (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b)
    (hΔ : 0 < Δ) (hk₀ : 0 < k₀) (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (hD : ∀ k, D (w k) = 0) (hm0 : 0 < m)
    (hm : ∀ x, x ≠ 0 → D x = 0 →
      m ≤ ∑ e, if x e = 0 then 0 else φ (x e) - 4 * Real.exp 1 * n * c) :
    ∃ Ω, 𝓗.IsGappedGroundStateOn {x | D x = 0} Ω (𝓗.groundEnergy {x | D x = 0}) m := by
  classical
  obtain ⟨ψ₀, h1, h2, h3⟩ := exists_apply_eq_groundEnergy hd (isSelfAdjoint_hoppingPart 𝓗)
    (S := {x | D x = 0}) ⟨0, map_zero D⟩ fun y hy x hx ↦ by
      rw [hoppingPart_apply]
      refine sum_eq_zero fun k _ ↦ ?_
      have h4 : (𝓗.perm k).symm x = x + -w k := by
        rw [Equiv.symm_apply_eq, h.perm, neg_add_cancel_right]
      rw [hy (𝓗.perm k x) fun h5 ↦ hx ?_, hy ((𝓗.perm k).symm x) fun h5 ↦ hx ?_, mul_zero, mul_zero,
        add_zero]
      · change D ((𝓗.perm k).symm x) = 0 at h5
        rwa [h4, map_add, map_neg, hD, neg_zero, add_zero] at h5
      · change D (𝓗.perm k x) = 0 at h5
        rwa [h.perm, map_add, hD, add_zero] at h5
  have key : ∀ R : Finset G, ∃ χ : ℓ²(E → G, ℂ), ‖χ‖ = 1 ∧
      ∀ y ∈ trialStates (registerSector (E := E) (insert 0 R) D 0),
        (𝓗.groundEnergy {x | D x = 0} + m) * ‖y‖ ^ 2 ≤
          energy 𝓗.diag (hoppingPart 𝓗) y + m * ‖inner ℂ χ y‖ ^ 2 := fun R ↦
    h.exists_register_gap hd hc hφ0 hφ hΔ hk₀ hk hn hsmall hD hm0 hm (mem_insert_self 0 R)
  choose χ hχ1 hχ using key
  refine ⟨ψ₀, HopData.isGappedGroundStateOn_of_le h1 h2 h3 fun y hyS ↦ ?_⟩
  refine add_mul_norm_sq_le_energy_of_eventually (U := atTop) (χ := χ) (fun R ↦ (hχ1 R).le) hm0
    (fun y hy ↦ ?_) h1 h2 (summable_diag_of_apply_eq h3)
    (by rw [energy_eq_of_apply_eq h3, h1, one_pow, mul_one]; exact le_rfl)
    (fun x ↦ apply_eq_zero_of_mem_trialStates hyS)
    (summable_of_mem_trialStates hyS fun x hx ↦ by rw [hx]; simp)
  refine eventually_atTop.2 ⟨hy.1.toFinset.biUnion fun x ↦ univ.image x, fun R hR ↦ hχ R y
    ⟨hy.1, fun x hx ↦ ⟨fun e ↦ mem_insert_of_mem (hR (mem_biUnion.2 ⟨x, hy.1.mem_toFinset.2 hx,
      mem_image_of_mem x (mem_univ e)⟩)), hy.2 hx⟩⟩⟩

end FluxTail

end LGT
