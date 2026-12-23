/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.Reduction.SchriefferWolffSpectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.ZMod.Basic

/-!
# Plaquettes from a Gauss-law penalty with gauge group `ℤ_m`: the ground energy per hop

The plaquette mechanism of arXiv:1503.02312 with the fluxes of the links in `ℤ_m`. The space is
`ℓ²(E → ℤ_m)`; a hop `|n + e_p - e_q⟩⟨n|` moves one unit of flux between two links that share a
vertex and changes the sum Gauss law `Σ_{e ∋ v} n_e` at the other two ends; the penalty is
`λ Σ_v (1 - P_v)`, with `P_v` the projection onto the configurations with the charge `Δ_v` at `v`,
since the square of a charge in `ℤ_m` has no meaning. For this model the condition of
`LGT.GaussPenaltyUniform` on the ground state is a theorem for every size of the lattice: the
translation by the difference of two configurations commutes with all hops, and the one from a
configuration with violations to an invariant one removes them all (`repairable`). Hence, for
`8 r J ≤ λ` with at most `r` hops ending at each vertex and amplitudes at most `J`, the lowest
eigenvalues of `λ Σ_v (1 - P_v) + V` and of `-(2 λ)⁻¹ P V² P` on the gauge-invariant subspace
differ by at most `1200 r² |κ| J³ / λ²` (`abs_sub_le_of_isLeast_lattice`), so the ground energy per
hop is given by the plaquettes and the back-and-forth hops up to `O(J³ / λ²)`, uniformly in the
lattice.

The argument uses only a finite abelian group of configurations, characters with values in `ℤ_m`
and hops that are translations, and is stated in this generality first.

**Scope restriction (gauge group `ℤ_m`, projector penalty):** the source has gauge group `U(1)`,
bosonic hops with amplitudes `√(n_q (n_p + 1))` and the penalty `λ Σ_v G_v²`. Here the hops are the
unitary shifts of the rotor limit with fluxes modulo `m`, and the penalty counts the violated
vertices. The bosonic model is treated, without the statement on the ground state for every size, in
`LGTLean.Examples.PenaltyPlaquetteUniform`: truncated hops do not commute with translations. See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760),
`fig:Generation-of-plaquette` (lines 1815–1834) and `eq:modgauss` (lines 1842–1844).

## Main definitions

* `LGT.PenaltyTranslation.hop`, `LGT.PenaltyTranslation.violation` — the translations with
  amplitudes, and the projections `1 - P_v`.
* `LGT.PenaltyTranslation.invariants` — the gauge-invariant subspace.
* `LGT.PenaltyTranslation.sumFlux`, `LGT.PenaltyTranslation.moveFlux` — the sum Gauss law and the
  hop on a lattice.

## Main results

* `LGT.PenaltyTranslation.localTerms`, `LGT.PenaltyTranslation.isOffDiagonal`,
  `LGT.PenaltyTranslation.repairable` — the hypotheses of `LGTLean.Reduction.SchriefferWolffGround`.
* `LGT.PenaltyTranslation.abs_sub_le_of_isLeast`,
  `LGT.PenaltyTranslation.abs_sub_le_of_isLeast_lattice` — the ground energy.
-/

namespace LGT

namespace PenaltyTranslation

open SchriefferWolff Module.End

open scoped InnerProductSpace Real

variable {A ι κ : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype ι] [Fintype κ]
  {m : ℕ}

/-- The diagonal operator of a function of the configuration. -/
noncomputable def diag (f : A → ℂ) : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal f)

omit [AddCommGroup A] in
@[simp]
theorem diag_apply (f : A → ℂ) (x : EuclideanSpace ℂ A) (n : A) : diag f x n = f n * x n := by
  simp [diag, Matrix.mulVec_diagonal]

/-- The translation `|n⟩ ↦ |n + s⟩` of the configurations. -/
noncomputable def translate (s : A) : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight s)

omit [DecidableEq A] in
@[simp]
theorem translate_apply (s : A) (x : EuclideanSpace ℂ A) (n : A) :
    translate s x n = x (n - s) := by
  simp [translate, sub_eq_add_neg]

/-- The hop `w_k |n + s_k⟩⟨n|`. -/
noncomputable def hop (w : κ → ℂ) (s : κ → A) (k : κ) :
    EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A :=
  w k • ((translate (s k)).toContinuousLinearEquiv : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A)

omit [DecidableEq A] [Fintype κ] in
@[simp]
theorem hop_apply (w : κ → ℂ) (s : κ → A) (k : κ) (x : EuclideanSpace ℂ A) (n : A) :
    hop w s k x n = w k * x (n - s k) := by
  simp [hop]

variable (Q : ι → A →+ ZMod m) (Δ : ι → ZMod m)

/-- The violation of the Gauss law at `v`: the projection onto the configurations `n` with
`Q_v n ≠ Δ_v`. -/
noncomputable def violation (v : ι) : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A :=
  diag fun n ↦ if Q v n = Δ v then 0 else 1

/-- The charge at `v`, `Q_v n - Δ_v` represented in `{0, …, m - 1}`. -/
noncomputable def charge (v : ι) : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A :=
  diag fun n ↦ ((Q v n - Δ v).val : ℂ)

/-- The configurations satisfying the Gauss law: the vectors without violation. -/
noncomputable def invariants : Submodule ℂ (EuclideanSpace ℂ A) :=
  ⨅ v, LinearMap.ker (violation Q Δ v : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A)

/-- The generators changed by the hop `k`. -/
def changed (s : κ → A) (k : κ) : Finset ι :=
  Finset.univ.filter fun v ↦ Q v (s k) ≠ 0

/-- The hops that change a generator changed by the hop `k`. -/
def neighbours [DecidableEq ι] (s : κ → A) (k : κ) : Finset κ :=
  Finset.univ.filter fun l ↦ ¬Disjoint (changed Q s k) (changed Q s l)

variable {Q Δ} {w : κ → ℂ} {s : κ → A} {J : ℝ}

omit [Fintype ι] in
theorem mem_invariants {x : EuclideanSpace ℂ A} :
    x ∈ invariants Q Δ ↔ ∀ v, violation Q Δ v x = 0 := by
  simp [invariants, Submodule.mem_iInf]

omit [Fintype ι] in
theorem violation_eq_zero_iff {v : ι} {x : EuclideanSpace ℂ A} :
    violation Q Δ v x = 0 ↔ ∀ n, x n ≠ 0 → Q v n = Δ v := by
  constructor
  · intro h n hn
    have h1 := congrArg (fun y : EuclideanSpace ℂ A ↦ y n) h
    simp only [violation, diag_apply, PiLp.zero_apply] at h1
    by_contra hne
    rw [ite_eq_right hne, one_mul] at h1
    exact hn h1
  · intro h
    ext n
    simp only [violation, diag_apply, PiLp.zero_apply]
    by_cases hn : x n = 0
    · rw [hn, mul_zero]
    · rw [ite_eq_left (h n hn), zero_mul]

omit [AddCommGroup A] in
theorem isSelfAdjoint_diag {f : A → ℂ} (hf : ∀ n, starRingEnd ℂ (f n) = f n) :
    IsSelfAdjoint (diag f) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, diag_apply, RCLike.inner_apply,
    map_mul, hf]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

omit [AddCommGroup A] in
theorem commute_diag (f g : A → ℂ) : Commute (diag f) (diag g) := by
  ext x n
  change diag f (diag g x) n = diag g (diag f x) n
  simp only [diag_apply]
  ring

omit [Fintype κ] in
theorem commute_diag_hop {f : A → ℂ} {k : κ} (hf : ∀ n, f (n + s k) = f n) :
    Commute (diag f) (hop w s k) := by
  ext x n
  change diag f (hop w s k x) n = hop w s k (diag f x) n
  simp only [diag_apply, hop_apply]
  have h1 := hf (n - s k)
  rw [sub_add_cancel] at h1
  rw [h1]
  ring

omit [DecidableEq A] [Fintype κ] in
theorem inner_hop (k : κ) (x y : EuclideanSpace ℂ A) :
    ⟪hop w s k x, y⟫_ℂ = ⟪x, starRingEnd ℂ (w k) • translate (-s k) y⟫_ℂ := by
  simp only [PiLp.inner_apply, hop_apply, PiLp.smul_apply, translate_apply, RCLike.inner_apply,
    map_mul, smul_eq_mul, sub_neg_eq_add]
  rw [← Equiv.sum_comp (Equiv.addRight (s k))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  ring

omit [Fintype ι] in
/-- The violations have eigenvalues `0` and `1`. -/
theorem isPenalty : IsPenalty (violation Q Δ) where
  isSymmetric v := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_diag fun n ↦ by split_ifs <;> simp)
  commute _ _ := commute_diag _ _
  exists_nat v μ hμ := by
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    obtain ⟨n, hn⟩ : ∃ n, x n ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hx.2 (by ext n; exact hne n)
    have h1 : (if Q v n = Δ v then (0 : ℂ) else 1) * x n = μ * x n := by
      have h2 := congrArg (fun y : EuclideanSpace ℂ A ↦ y n) hx.apply_eq_smul
      simpa [violation] using h2
    have h2 := mul_right_cancel₀ hn h1
    split_ifs at h2
    · exact ⟨0, Complex.ofReal_injective (h2.symm.trans (by simp))⟩
    · exact ⟨1, Complex.ofReal_injective (h2.symm.trans (by simp))⟩

omit [Fintype κ] in
/-- Every hop violates the Gauss law at the vertices whose charge it changes. -/
theorem isOffDiagonal (hs : ∀ k, (changed Q s k).Nonempty) :
    IsOffDiagonal (violation Q Δ) (hop w s) (changed Q s) := fun k ↦ by
  refine ⟨hs k, fun v hv x y hx hy ↦ ?_⟩
  rw [violation_eq_zero_iff] at hx hy
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [hop_apply, RCLike.inner_apply]
  by_cases hyn : y n = 0
  · rw [hyn, map_zero, mul_zero]
  by_cases hxn : x (n - s k) = 0
  · rw [hxn, mul_zero, zero_mul]
  have h1 := hx _ hxn
  rw [map_sub, hy n hyn, sub_eq_self] at h1
  exact absurd h1 (Finset.mem_filter.mp hv).2

omit [DecidableEq A] [Fintype κ] in
/-- Sums of hops closed under reversal are self-adjoint. -/
theorem isSelfAdjoint_sum_hop (σ : κ ≃ κ) (hσ : ∀ k, s (σ k) = -s k)
    (hw : ∀ k, w (σ k) = starRingEnd ℂ (w k)) (B : Finset κ) (hB : ∀ k, k ∈ B ↔ σ k ∈ B) :
    IsSelfAdjoint (∑ k ∈ B, hop w s k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, sum_inner, inner_sum, inner_hop]
  refine Finset.sum_equiv σ hB fun k _ ↦ ?_
  congr 1
  ext n
  simp [hσ, hw]

variable [DecidableEq ι]

/-- **Translations against a penalty for a `ℤ_m` Gauss law are local terms.** The hops
`w_k |n + s_k⟩⟨n|` are closed under reversal, `|w_k| ≤ J`, and each changes `c` charges, each
charge being changed by at most `r` hops. -/
theorem localTerms (σ : κ ≃ κ) (hσ : ∀ k, s (σ k) = -s k)
    (hw : ∀ k, w (σ k) = starRingEnd ℂ (w k)) (hJ : ∀ k, ‖w k‖ ≤ J) {c r : ℕ}
    (hc : ∀ k, (changed Q s k).card = c)
    (hr : ∀ v, (Finset.univ.filter fun k ↦ v ∈ changed Q s k).card ≤ r) :
    LocalTerms (violation Q Δ) (hop w s) (changed Q s) (neighbours Q s) (c * r) J where
  isSelfAdjoint_h v := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isPenalty.isSymmetric v)
  commute_h := isPenalty.commute
  periodic := isPenalty.periodic
  isSelfAdjoint_V := isSelfAdjoint_sum_hop σ hσ hw _ (by simp)
  commute_V_h k v hv := by
    have h0 : Q v (s k) = 0 := by
      by_contra h
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact (commute_diag_hop fun n ↦ by rw [map_add, h0, add_zero]).symm
  commute_V k l _ := by
    ext x n
    change hop w s k (hop w s l x) n = hop w s l (hop w s k x) n
    simp only [hop_apply, sub_right_comm n (s k) (s l)]
    ring
  disjoint k l hl := by
    by_contra h
    exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  symm k l hl := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hl).2 h.symm⟩
  card_le k := by
    classical
    have hsub : neighbours Q s k ⊆ (changed Q s k).biUnion fun v ↦
        Finset.univ.filter fun l ↦ v ∈ changed Q s l := fun l hl ↦ by
      obtain ⟨v, h1, h2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hl).2
      exact Finset.mem_biUnion.mpr ⟨v, h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le_card_mul _ _ r fun v _ ↦ hr v).trans_eq (by rw [hc]))
  norm_le k := ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hJ k)) fun x ↦ by
    have h1 : hop w s k x = w k • translate (s k) x := rfl
    rw [h1, norm_smul, LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (hJ k) (norm_nonneg x)

omit [Fintype κ] [DecidableEq ι] in
/-- **Violations can be repaired by a translation**, once one configuration satisfies the Gauss
law: a common eigenvector of the charges is supported on configurations with the same charges, and
the difference of one of them and the invariant configuration removes them all. A translation
commutes with every hop. -/
theorem repairable [NeZero m] {n₀ : A} (hn₀ : ∀ v, Q v n₀ = Δ v) :
    Repairable (violation Q Δ) (hop w s) (changed Q s) (charge Q Δ) where
  isSelfAdjoint v := isSelfAdjoint_diag fun n ↦ Complex.conj_natCast _
  commute _ _ := commute_diag _ _
  commute_h _ _ := commute_diag _ _
  commute_V k v hv := by
    have h0 : Q v (s k) = 0 := by
      by_contra h
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact commute_diag_hop fun n ↦ by rw [map_add, h0, add_zero]
  apply_eq_zero v x hx := by
    rw [violation_eq_zero_iff] at hx
    ext n
    simp only [charge, diag_apply, PiLp.zero_apply]
    by_cases hn : x n = 0
    · rw [hn, mul_zero]
    · rw [hx n hn, sub_self, ZMod.val_zero, Nat.cast_zero, zero_mul]
  exists_repair x hx0 t ht := by
    obtain ⟨n₁, hn₁⟩ : ∃ n, x n ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hx0 (by ext n; exact hne n)
    -- all configurations in the support have the same charges
    have hsame : ∀ v n, x n ≠ 0 → Q v n = Q v n₁ := fun v n hn ↦ by
      have h1 : ∀ n, x n ≠ 0 → ((Q v n - Δ v).val : ℂ) = t v := fun n hn ↦ by
        have h2 := congrArg (fun y : EuclideanSpace ℂ A ↦ y n) (ht v)
        simp only [charge, diag_apply, PiLp.smul_apply, smul_eq_mul] at h2
        exact mul_right_cancel₀ hn h2
      have h3 : (Q v n - Δ v).val = (Q v n₁ - Δ v).val := by
        exact_mod_cast (h1 n hn).trans (h1 n₁ hn₁).symm
      exact sub_left_injective (ZMod.val_injective m h3)
    refine ⟨(translate (n₀ - n₁)).toLinearIsometry, fun k ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · ext y n
      change translate (n₀ - n₁) (hop w s k y) n = hop w s k (translate (n₀ - n₁) y) n
      simp only [hop_apply, translate_apply, sub_right_comm n (s k)]
    · have h1 : Q v (n₀ - n₁) = 0 := by
        rw [map_sub, hn₀, violation_eq_zero_iff.mp hv n₁ hn₁, sub_self]
      ext y n
      change translate (n₀ - n₁) (violation Q Δ v y) n =
        violation Q Δ v (translate (n₀ - n₁) y) n
      have h2 : Q v (n - (n₀ - n₁)) = Q v n := by rw [map_sub, h1, sub_zero]
      simp only [violation, diag_apply, translate_apply, h2]
    · rw [violation_eq_zero_iff]
      intro n hn
      have h1 : x (n - (n₀ - n₁)) ≠ 0 := by simpa using hn
      have h2 := hsame v _ h1
      rw [map_sub, map_sub, hn₀, sub_eq_iff_eq_add] at h2
      rw [h2]
      abel

omit [DecidableEq ι] in
/-- On vectors without violation, `λ N V x = λ c V x`. -/
theorem resolvent {lam : ℝ} {c : ℕ} (hlc : lam * c ≠ 0) (hc : ∀ k, (changed Q s k).card = c)
    (hs : ∀ k, (changed Q s k).Nonempty) :
    ∀ x ∈ invariants Q Δ,
      (((lam * c : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ (EuclideanSpace ℂ A)) ((∑ k, hop w s k) x) ∈
          (invariants Q Δ)ᗮ ∧
        lam • (∑ v, violation Q Δ v)
            ((((lam * c : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ (EuclideanSpace ℂ A))
              ((∑ k, hop w s k) x)) = (∑ k, hop w s k) x := fun x hx ↦ by
  classical
  have hlc' : ((lam * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlc
  rw [mem_invariants] at hx
  have hk : ∀ k, (∑ v, violation Q Δ v) (hop w s k x) = (c : ℂ) • hop w s k x := fun k ↦ by
    ext n
    rw [_root_.sum_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [violation, diag_apply, hop_apply, ← Finset.sum_mul]
    by_cases hxn : x (n - s k) = 0
    · simp [hxn]
    have h1 : ∀ v, (if Q v n = Δ v then (0 : ℂ) else 1) = if v ∈ changed Q s k then 1 else 0 :=
      fun v ↦ by
        have h2 := violation_eq_zero_iff.mp (hx v) _ hxn
        rw [map_sub, sub_eq_iff_eq_add] at h2
        rw [h2]
        by_cases h0 : Q v (s k) = 0 <;> simp [changed, h0]
    rw [Finset.sum_congr rfl fun v _ ↦ h1 v]
    simp [hc k]
  have hN : (∑ v, violation Q Δ v) ((∑ k, hop w s k) x) = (c : ℂ) • (∑ k, hop w s k) x := by
    have h1 : (∑ k, hop w s k) x = ∑ k, hop w s k x := _root_.sum_apply _ _ _
    rw [h1, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hk k
  simp only [LinearMap.smul_apply, one_apply_eq_self, map_smul, hN]
  constructor
  · refine Submodule.smul_mem _ _ fun y hy ↦ ?_
    rw [_root_.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    obtain ⟨v, hv⟩ := hs k
    exact (isOffDiagonal hs k).2 v hv x y (hx v) (mem_invariants.mp hy v)
  · rw [← Complex.coe_smul, smul_smul, smul_smul]
    convert one_smul ℂ ((∑ k, hop w s k) x) using 2
    rw [mul_right_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hlc']

/-- **The ground energy per hop of a `ℤ_m` Gauss-law penalty, to second order.** For hops
`V = Σ_k w_k |n + s_k⟩⟨n|` closed under reversal, `|w_k| ≤ J`, each changing `c > 0` of the
charges and each charge changed by at most `r` hops, and for `4 c r J ≤ λ`, the lowest eigenvalue
of `λ · #violations + V` and the lowest eigenvalue of `-(λ c)⁻¹ P V² P` on the vectors that satisfy
the Gauss law differ by at most `300 |κ| (c r)² J³ / λ²`. Neither the condition nor the error per
hop depends on the size of the system. -/
theorem abs_sub_le_of_isLeast [NeZero m] (σ : κ ≃ κ) (hσ : ∀ k, s (σ k) = -s k)
    (hw : ∀ k, w (σ k) = starRingEnd ℂ (w k)) (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖w k‖ ≤ J) {c r : ℕ}
    (hc0 : 0 < c) (hc : ∀ k, (changed Q s k).card = c)
    (hr : ∀ v, (Finset.univ.filter fun k ↦ v ∈ changed Q s k).card ≤ r) {lam : ℝ}
    (hl : 0 < lam) (hlJ : 4 * (c * r * J) ≤ lam) {e μ : ℝ}
    (he : IsLeast {e : ℝ | HasEigenvalue ((lam • ∑ v, violation Q Δ v + ∑ k, hop w s k :
      EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) :
        EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A) (e : ℂ)} e)
    (hμ : IsLeast {μ : ℝ | HasEigenvalue (Feshbach.effectiveOn (invariants Q Δ)
      (∑ k, hop w s k : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A)
      (((lam * c : ℝ) : ℂ)⁻¹ • 1)) (μ : ℂ)} μ) :
    |e - μ| ≤ 300 * Fintype.card κ * (c * r) ^ 2 * J ^ 3 / lam ^ 2 := by
  have hs : ∀ k, (changed Q s k).Nonempty := fun k ↦ Finset.card_pos.mp (by rw [hc]; exact hc0)
  -- an invariant vector exists, hence an invariant configuration
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ v, Q v n₀ = Δ v := by
    obtain ⟨y, hy⟩ := hμ.1.exists_hasEigenvector
    obtain ⟨n, hn⟩ : ∃ n, (y : EuclideanSpace ℂ A) n ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hy.2 (Subtype.ext (by ext n; exact hne n))
    exact ⟨n, fun v ↦ violation_eq_zero_iff.mp (mem_invariants.mp y.property v) n hn⟩
  have L := localTerms (Δ := Δ) σ hσ hw hJ hc hr
  have h := L.abs_sub_le_of_repairable (isOffDiagonal hs) isPenalty (fun x ↦ mem_invariants)
    (resolvent (mul_pos hl (by exact_mod_cast hc0)).ne' hc hs)
    (fun S ↦ isSelfAdjoint_sum_hop σ hσ hw _ fun k ↦ ?_) (repairable hn₀) hJ0 hl
    (by push_cast; exact hlJ) he hμ
  · refine h.trans_eq ?_
    push_cast
    ring
  · have h1 : changed Q s (σ k) = changed Q s k := by
      ext v
      simp [changed, hσ]
    simp [h1]

/-! ### The sum Gauss law on a lattice -/

section Lattice

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}

/-- The sum Gauss law `Σ_{e ∋ v} n_e` of the flux configurations `n : E → ℤ_m`, each link counted
at each of its endpoints. Source: arXiv:1503.02312, `eq:modgauss`, reduced modulo `m`. -/
def sumFlux (Λ : Lattice V E) (v : V) : (E → ZMod m) →+ ZMod m :=
  ∑ e, ((if Λ.src e = v then 1 else 0) + (if Λ.dst e = v then 1 else 0) : ℕ) •
    Pi.evalAddMonoidHom (fun _ ↦ ZMod m) e

omit [Fintype V] in
theorem sumFlux_single (Λ : Lattice V E) (v : V) (e : E) :
    sumFlux Λ v (Pi.single e 1 : E → ZMod m) =
      (if Λ.src e = v then 1 else 0) + (if Λ.dst e = v then 1 else 0) := by
  simp only [sumFlux, AddMonoidHom.finsetSum_apply, AddMonoidHom.nsmul_apply,
    Pi.evalAddMonoidHom_apply]
  rw [Finset.sum_eq_single e (fun e' _ he' ↦ by rw [Pi.single_eq_of_ne he', nsmul_zero])
    (fun h ↦ absurd (Finset.mem_univ e) h), Pi.single_eq_same]
  simp

variable {κ : Type*} [Fintype κ]

/-- The link `e` joins the vertices `a` and `b`, in either orientation. -/
def Joins (Λ : Lattice V E) (e : E) (a b : V) : Prop :=
  Λ.src e = a ∧ Λ.dst e = b ∨ Λ.src e = b ∧ Λ.dst e = a

omit [Fintype V] in
theorem Joins.sumFlux_single {Λ : Lattice V E} {e : E} {a b : V} (h : Joins Λ e a b) (v : V) :
    sumFlux Λ v (Pi.single e 1 : E → ZMod m) =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  rw [PenaltyTranslation.sumFlux_single]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

/-- The hop from the link `q` to the link `p`: one unit of flux is added on `p` and removed on
`q`; in the variables of the links it is `U_p U_q†` up to the orientation convention. -/
def moveFlux (p q : E) : E → ZMod m :=
  Pi.single p 1 - Pi.single q 1

/-- **Plaquettes from a `ℤ_m` Gauss-law penalty: the ground energy per hop, on a lattice of any
size.** Let `V = Σ_k w_k |n + e_{p k} - e_{q k}⟩⟨n|` be a sum of hops between links `p k` joining
`a k, b k` and `q k` joining `b k, c k`, `a k ≠ c k`, closed under reversal, with `|w_k| ≤ J` and
at most `r` hops ending at each vertex. For `8 r J ≤ λ`, the lowest eigenvalue of
`λ Σ_v (1 - P_v) + V`, where `P_v` projects onto the configurations with the charge `Δ_v` at `v`,
and the lowest eigenvalue of `-(2 λ)⁻¹ P V² P` on the gauge-invariant subspace differ by at most
`1200 r² |κ| J³ / λ²`. The energy per hop, and with a bounded number of hops for each link the
energy per link, is therefore that of the second-order Hamiltonian up to `O(J³ / λ²)` uniformly
in the lattice. -/
theorem abs_sub_le_of_isLeast_lattice [NeZero m] (hm : 1 < m) (Λ : Lattice V E) (Δ : V → ZMod m)
    (p q : κ → E) (a b c : κ → V) (hac : ∀ k, a k ≠ c k) (hp : ∀ k, Joins Λ (p k) (a k) (b k))
    (hq : ∀ k, Joins Λ (q k) (b k) (c k)) (w : κ → ℂ) (σ : κ ≃ κ)
    (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) (hw : ∀ k, w (σ k) = starRingEnd ℂ (w k)) {J : ℝ}
    (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖w k‖ ≤ J) {r : ℕ}
    (hr : ∀ v, (Finset.univ.filter fun k ↦ a k = v ∨ c k = v).card ≤ r) {lam : ℝ} (hl : 0 < lam)
    (hlJ : 8 * r * J ≤ lam) {e μ : ℝ}
    (he : IsLeast {e : ℝ | HasEigenvalue ((lam • ∑ v, violation (sumFlux Λ) Δ v +
      ∑ k, hop w (fun k ↦ moveFlux (m := m) (p k) (q k)) k :
        EuclideanSpace ℂ (E → ZMod m) →L[ℂ] EuclideanSpace ℂ (E → ZMod m)) :
        EuclideanSpace ℂ (E → ZMod m) →ₗ[ℂ] EuclideanSpace ℂ (E → ZMod m)) (e : ℂ)} e)
    (hμ : IsLeast {μ : ℝ | HasEigenvalue (Feshbach.effectiveOn (invariants (sumFlux Λ) Δ)
      (∑ k, hop w (fun k ↦ moveFlux (m := m) (p k) (q k)) k :
        EuclideanSpace ℂ (E → ZMod m) →L[ℂ] EuclideanSpace ℂ (E → ZMod m))
      (((lam * (2 : ℕ) : ℝ) : ℂ)⁻¹ • 1)) (μ : ℂ)} μ) :
    |e - μ| ≤ 1200 * r ^ 2 * Fintype.card κ * J ^ 3 / lam ^ 2 := by
  have : Fact (1 < m) := ⟨hm⟩
  have hch : ∀ k, changed (sumFlux Λ) (fun k ↦ moveFlux (m := m) (p k) (q k)) k = {a k, c k} := by
    intro k
    ext v
    have h1 : sumFlux Λ v (moveFlux (m := m) (p k) (q k)) =
        (if a k = v then 1 else 0) - (if c k = v then 1 else 0) := by
      rw [moveFlux, map_sub, (hp k).sumFlux_single, (hq k).sumFlux_single]
      ring
    simp only [changed, Finset.mem_filter, Finset.mem_univ, true_and, h1, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases ha : a k = v
    · have hc : c k ≠ v := fun h ↦ hac k (ha.trans h.symm)
      simp [ha, hc]
    · by_cases hc : c k = v
      · simp [ha, hc]
      · simp [ha, hc, Ne.symm ha, Ne.symm hc]
  have h := abs_sub_le_of_isLeast (Δ := Δ) (J := J) (r := r) σ (fun k ↦ ?_) hw hJ0 hJ two_pos
    (fun k ↦ by rw [hch, Finset.card_pair (hac k)]) (fun v ↦ ?_) hl ?_ he hμ
  · refine h.trans_eq ?_
    push_cast
    ring
  · simp only [moveFlux, (hσ k).1, (hσ k).2, neg_sub]
  · refine (Finset.card_le_card fun k hk ↦ ?_).trans (hr v)
    have h1 := (Finset.mem_filter.mp hk).2
    rw [hch, Finset.mem_insert, Finset.mem_singleton] at h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.imp Eq.symm Eq.symm⟩
  · push_cast
    linarith

end Lattice

end PenaltyTranslation

end LGT
