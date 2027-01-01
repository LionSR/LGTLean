/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianInsertionDecay
import LGTLean.Examples.AbelianPlane.CharacterShifts
import LGTLean.Examples.AbelianTwoFieldOrder
import LGTLean.Net.LevelVariance

/-!
# Local operators do not distinguish the levels, for every finite abelian group in two fields

The Hamiltonian is `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on
all functions of the configurations of the links of the `L × L` torus, for a finite abelian group
`G` with `q > 1` elements (`LGTLean/Examples/AbelianTwoFieldOrder.lean`). For `h > 0` no sector is
conserved.

* `LGT.AbelianFields.exists_orderedLevels`: if the clusters of the dual quantum Potts model decay
  exponentially at the couplings `(a', b)`, then for every `J > 0` there are `h₀, c > 0` and `L₀`
  such that for all `0 < a ≤ a'`, `0 ≤ h ≤ h₀` and `L ≥ L₀` the operator `H` has `q²` orthonormal
  eigenvectors `ψ_i` with energies within `e^{-c L}` of a number `E₀`, every other eigenvector is a
  combination of them or has an energy of at least `E₀ + c`, and **for every operator `X` on a set
  `R` of links in a square with the side `L / 8`, with matrix elements of modulus at most one, there
  is a number `m` with `|⟨ψ_i, X ψ_j⟩ - m δ_ij| ≤ q^{2 |R|} e^{-c L}`**
  (`LGT.AbelianFields.HasOrderedLevels`).
* `LGT.AbelianFields.exists_twoFieldOrder`: **so this holds for every `a' < λ b`, `λ` the critical
  ratio of the topological order at `h = 0`.**

The square may be anywhere on the torus, also at `h = 0`, where
`LGT.AbelianPotts.HasTopologicalOrder` has local operators away from the seam of the dual model
only. The latter gives more there: matrix elements between two flux sectors are exactly zero.

Only `h ≥ 0` is covered, and nothing is said at `a = λ b`.

*Proof.* Let `X` be a product of characters times a translation of the links in the square. For the
Hamiltonian `X` at the time `0` and `X*` at the time `L` are uncorrelated in the state `e^{-2LH}`,
up to `e^{-c L}` (`LGT.AbelianFields.exists_twoPoint_ins`, the limit of
`LGT.AbelianFields.exists_decoupling`). This correlation is a variance: with `y_i = e^{-L E_i}` it
is `Σ_ij y_i y_j |⟨ψ_i, X ψ_j⟩ - m δ_ij|² / Σ_i y_i²` over **all** levels
(`LGT.TraceSpectrum.weight_mul_norm_sub_le`). All terms are nonnegative, and the weights of the `q²`
lowest levels are of the order one. The general operator is a combination of `q^{2 |R|}` such `X`
with coefficients of modulus at most one (`LGT.AbelianFields.localOperator_eq_sum`).
-/

open LGT.AbelianPotts (linkPhase)
open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement ManyBody PottsTrace

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### Two operators at the times `0` and `L` -/

/-- The product with two operators. -/
theorem insProduct_two {N : ℕ} (hN : 0 < N) (u₁ u₂ : TorusLink L L → Dual G)
    (f₁ f₂ : TorusLink L L → G) (S : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ) :
    insProduct (Pi.mulSingle 0 u₁ * Pi.mulSingle N u₂) (Pi.mulSingle 0 f₁ * Pi.mulSingle N f₂) S
      (2 * N - 1) = insMatrix u₁ f₁ * S ^ N * (insMatrix u₂ f₂ * S ^ N) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [insProduct, show 2 * (r + 1) - 1 + 1 = (r + 1) + (r + 1) by omega, List.range_add,
    List.map_append, List.prod_append, List.map_map]
  have h1 : ((List.range (r + 1)).map fun i ↦ insMatrix
      ((Pi.mulSingle 0 u₁ * Pi.mulSingle (r + 1) u₂ : ℕ → TorusLink L L → Dual G) i)
      ((Pi.mulSingle 0 f₁ * Pi.mulSingle (r + 1) f₂ : ℕ → TorusLink L L → G) i) * S) =
        (List.range (r + 1)).map fun i ↦ if i = 0 then insMatrix u₁ f₁ * S else S := by
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_range.1 hi
    have h2 : i ≠ r + 1 := by omega
    by_cases h : i = 0
    · subst h
      simp [Pi.mul_apply]
    · rw [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h,
        Pi.mulSingle_eq_of_ne h2, Pi.mulSingle_eq_of_ne h2, one_mul, one_mul, insMatrix_one,
        Matrix.one_mul, ite_eq_right h]
  have h3 : ((fun i ↦ insMatrix
      ((Pi.mulSingle 0 u₁ * Pi.mulSingle (r + 1) u₂ : ℕ → TorusLink L L → Dual G) i)
      ((Pi.mulSingle 0 f₁ * Pi.mulSingle (r + 1) f₂ : ℕ → TorusLink L L → G) i) * S) ∘
        fun x ↦ r + 1 + x) = fun i ↦ if i = 0 then insMatrix u₂ f₂ * S else S := by
    funext i
    have h2 : r + 1 + i ≠ 0 := by omega
    rw [Function.comp_apply, Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_of_ne h2,
      Pi.mulSingle_eq_of_ne h2, one_mul, one_mul]
    by_cases h : i = 0
    · subst h
      simp
    · have h4 : r + 1 + i ≠ r + 1 := by omega
      rw [Pi.mulSingle_eq_of_ne h4, Pi.mulSingle_eq_of_ne h4, insMatrix_one, Matrix.one_mul,
        ite_eq_right h]
  rw [h1, h3, Ising.prod_range_first, Ising.prod_range_first]

variable (G L) in
/-- The operator `e^{L X}`, `-X` the Hamiltonian up to a constant, with complex entries. -/
def expC (a b J h : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ :=
  (NormedSpace.exp ((L : ℝ) • fieldMatrix G L a b J h)).map ((↑) : ℝ → ℂ)

/-- **The mean of two operators** at the times `0` and `L` of a cycle of the length `2 L`. -/
def twoPoint (a b J h : ℝ) (A A' : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ) : ℂ :=
  (A * expC G L a b J h * (A' * expC G L a b J h)).trace /
    (expC G L a b J h * expC G L a b J h).trace

theorem trace_expC_mul (a b J h : ℝ) : (expC G L a b J h * expC G L a b J h).trace =
    ((NormedSpace.exp ((2 * L : ℝ) • fieldMatrix G L a b J h)).trace : ℂ) := by
  have h1 : NormedSpace.exp ((2 * L : ℝ) • fieldMatrix G L a b J h) =
      NormedSpace.exp ((L : ℝ) • fieldMatrix G L a b J h) *
        NormedSpace.exp ((L : ℝ) • fieldMatrix G L a b J h) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, two_mul]
  rw [h1, ← trace_map_ofReal]
  congr 1
  ext i j
  simp [expC, Matrix.mul_apply]

/-- **The means of the clusters converge to those of the Hamiltonian**, as the time step tends to
zero. -/
theorem tendsto_cmean_ins {a b J h : ℝ} (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hh : 0 ≤ h)
    (u₁ u₂ : TorusLink L L → Dual G) (f₁ f₂ : TorusLink L L → G) :
    Tendsto (fun m : ℕ ↦ GroupClusters.cmean
      (CubicCells.torusFactor (Z2.timeSides L (2 * L * (m + 1) - 1)) (Additive G))
        (torusProb (Fintype.card G) a b J h ((m : ℝ) + 1))
          (GroupClusters.ins (CubicCells.torusHom _ (Additive G))
            (shiftCond (Pi.mulSingle 0 f₁ * Pi.mulSingle (L * (m + 1)) f₂))
            (pathChar L _ (Pi.mulSingle 0 u₁ * Pi.mulSingle (L * (m + 1)) u₂)))) atTop
      (𝓝 (twoPoint a b J h (insMatrix u₁ f₁) (insMatrix u₂ f₂))) := by
  set M := fieldMatrix G L a b J h with hM
  let S : ℕ → Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ := fun m ↦
    stepC G L (a / ((m : ℝ) + 1)) (b / ((m : ℝ) + 1)) (J / ((m : ℝ) + 1)) (h / ((m : ℝ) + 1))
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  -- the powers of a step
  have hlim : Tendsto (fun m : ℕ ↦ S m ^ (L * (m + 1))) atTop (𝓝 (expC G L a b J h)) := by
    have h1 := tendsto_pow_exp (F := fun t ↦ stepMatrix G L (t * a) (t * b) (t * J) (t * h))
      (by simp only [zero_mul, stepMatrix_zero]) (hasDerivAt_stepMatrix' a b J h) L
    have h2 : Continuous fun A : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ ↦
        A.map ((↑) : ℝ → ℂ) := continuous_id.matrix_map Complex.continuous_ofReal
    refine ((h2.tendsto _).comp h1).congr fun m ↦ ?_
    have h3 : ∀ (A : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ) (k : ℕ),
        (A ^ k).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) ^ k := fun A k ↦
      map_pow (Complex.ofRealHom.mapMatrix :
        Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ →+* _) A k
    simp only [Function.comp_apply, h3, inv_mul_eq_div]
    rfl
  have hZ : (expC G L a b J h * expC G L a b J h).trace ≠ 0 := by
    rw [trace_expC_mul]
    exact Complex.ofReal_ne_zero.2 (((isHermitian_fieldMatrix (G := G) (L := L) a b J h).smul
      (IsSelfAdjoint.all (2 * L : ℝ))).trace_exp_pos.ne')
  have htwo : ∀ A A' : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ,
      Tendsto (fun m : ℕ ↦ (A * S m ^ (L * (m + 1)) * (A' * S m ^ (L * (m + 1)))).trace /
        (S m ^ (L * (m + 1)) * S m ^ (L * (m + 1))).trace) atTop
          (𝓝 (twoPoint a b J h A A')) := fun A A' ↦ by
    have h1 : Continuous fun E : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ ↦
        (A * E * (A' * E)).trace := by fun_prop
    have h2 : Continuous fun E : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ ↦
        (E * E).trace := by fun_prop
    exact ((h1.tendsto _).comp hlim).div ((h2.tendsto _).comp hlim) hZ
  refine (htwo _ _).congr fun m ↦ ?_
  have hN : 0 < L * (m + 1) := by positivity
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : 0 < 2 * L * (m + 1) - 1 := by rw [mul_assoc]; omega
  rw [← trace_insertions hn ha hb hJ hh hr, mul_assoc 2 L, insProduct_two hN,
    show 2 * (L * (m + 1)) - 1 + 1 = L * (m + 1) + L * (m + 1) by omega, pow_add]

theorem mulSingle_mul_one {A : Type} [Monoid A] (i : ℕ) (x : A) :
    (Pi.mulSingle 0 x * Pi.mulSingle i 1 : ℕ → A) = Pi.mulSingle 0 x := by simp

theorem mulSingle_one_mul {A : Type} [Monoid A] (i : ℕ) (x : A) :
    (Pi.mulSingle 0 1 * Pi.mulSingle i x : ℕ → A) = Pi.mulSingle i x := by simp

/-- **Two local operators decouple**, for the Hamiltonian. -/
theorem exists_twoPoint_ins {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, ∀ v : ZMod L × ZMod L,
        ∀ (u₁ u₂ : TorusLink L L → Dual G) (f₁ f₂ : TorusLink L L → G),
        (∀ e, u₁ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        (∀ e, u₂ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        (∀ e, f₁ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        (∀ e, f₂ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        ‖twoPoint a b J h (insMatrix u₁ f₁) (insMatrix u₂ f₂) -
          twoPoint a b J h (insMatrix u₁ f₁) 1 * twoPoint a b J h 1 (insMatrix u₂ f₂)‖ ≤
            Real.exp (-(c * L)) := by
  obtain ⟨h₀, c, hh₀, hc, L₀, key⟩ := exists_decoupling H ha' hb hJ hκ
  refine ⟨h₀, c, hh₀, hc, L₀, fun L _ hL a ha h hh v u₁ u₂ f₁ f₂ hu₁ hu₂ hf₁ hf₂ ↦ ?_⟩
  have h1 := tendsto_cmean_ins (L := L) ha.1 hb hJ hh.1 u₁ u₂ f₁ f₂
  have h2 := tendsto_cmean_ins (L := L) ha.1 hb hJ hh.1 u₁ 1 f₁ 1
  have h3 := tendsto_cmean_ins (L := L) ha.1 hb hJ hh.1 1 u₂ 1 f₂
  simp only [insMatrix_one, mulSingle_mul_one] at h2
  simp only [insMatrix_one, mulSingle_one_mul] at h3
  exact le_of_tendsto_of_frequently (h1.sub (h2.mul h3)).norm
    ((key L hL).mono fun m hm ↦ hm a ha h hh v u₁ u₂ f₁ f₂ hu₁ hu₂ hf₁ hf₂)

/-! ### Products of characters and translations -/

theorem insMatrix_mulVec (u : TorusLink L L → Dual G) (f : TorusLink L L → G)
    (ψ : (TorusLink L L → G) → ℂ) : insMatrix u f *ᵥ ψ = AbelianPotts.linkShift u f ψ := by
  funext g
  simp only [mulVec, dotProduct, insMatrix, of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true, AbelianPotts.linkShift, linkPhase]

theorem norm_linkPhase (u : TorusLink L L → Dual G) (g : TorusLink L L → G) :
    ‖linkPhase u g‖ = 1 := by
  rw [linkPhase, norm_prod]
  exact prod_eq_one fun e _ ↦ norm_chr _ _

/-- The adjoint is of the same form. -/
theorem conjTranspose_insMatrix (u : TorusLink L L → Dual G) (f : TorusLink L L → G) :
    (insMatrix u f)ᴴ = linkPhase u f • insMatrix u⁻¹ f⁻¹ := by
  ext g g'
  simp only [conjTranspose_apply, insMatrix, of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : g = g' * f
  · have h1 : g' = g * f⁻¹ := by rw [h, mul_inv_cancel_right]
    rw [ite_eq_left h, ite_eq_left h1]
    have h2 : linkPhase u g * linkPhase u⁻¹ g = 1 := by
      rw [linkPhase, linkPhase, ← prod_mul_distrib]
      refine prod_eq_one fun e _ ↦ ?_
      rw [← mul_chr, Pi.inv_apply, mul_inv_cancel, one_chr]
    have h3 : star (linkPhase u g') * linkPhase u g' = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_linkPhase]
      simp
    have h4 : linkPhase u g = linkPhase u g' * linkPhase u f := by rw [h, linkPhase_mul]
    calc star (linkPhase u g') = star (linkPhase u g') * (linkPhase u g * linkPhase u⁻¹ g) := by
          rw [h2, mul_one]
      _ = (star (linkPhase u g') * linkPhase u g') * (linkPhase u f * linkPhase u⁻¹ g) := by
          rw [h4]; ring
      _ = _ := by rw [h3, one_mul]
  · have h1 : ¬g' = g * f⁻¹ := fun h1 ↦ h (by rw [h1, inv_mul_cancel_right])
    rw [ite_eq_right h, ite_eq_right h1, star_zero, mul_zero]

/-- The coefficient of a product of characters and a translation in a local operator. -/
def shiftCoeff (R : Finset (TorusLink L L)) (A : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ)
    (k : {e // e ∈ R} → G) (χ : {e // e ∈ R} → Dual G) : ℂ :=
  ((Fintype.card G : ℂ) ^ R.card)⁻¹ * ∑ x, A x (x * k) * ∏ e, chr (χ e) (x e)⁻¹

theorem norm_shiftCoeff_le {R : Finset (TorusLink L L)}
    {A : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ} (hA : ∀ x y, ‖A x y‖ ≤ 1)
    (k : {e // e ∈ R} → G) (χ : {e // e ∈ R} → Dual G) : ‖shiftCoeff R A k χ‖ ≤ 1 := by
  have hq : (0 : ℝ) < (Fintype.card G : ℝ) ^ R.card :=
    pow_pos (Nat.cast_pos.2 Fintype.card_pos) _
  rw [shiftCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hq, mul_one]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun x _ ↦ ?_).trans_eq ?_)
  · rw [norm_mul, norm_prod, prod_eq_one fun e _ ↦ norm_chr (χ e) _, mul_one]
    exact hA _ _
  · rw [card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul, mul_one]
    push_cast
    rfl

/-- **A local operator as a combination of characters and translations.** -/
theorem localOperator_eq_sum (R : Finset (TorusLink L L))
    (A : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ) (ψ : (TorusLink L L → G) → ℂ) :
    localOperator R A ψ = ∑ k : {e // e ∈ R} → G, ∑ χ : {e // e ∈ R} → Dual G,
      shiftCoeff R A k χ • AbelianPotts.linkShift (withValues R χ 1) (withValues R k 1) ψ := by
  have hq : (Fintype.card G : ℂ) ^ R.card ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  funext g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [localOperator, ← Equiv.sum_comp (Equiv.mulLeft (valuesOn R g))]
  refine sum_congr rfl fun k _ ↦ ?_
  have h1 : AbelianPotts.join R (Equiv.mulLeft (valuesOn R g) k) (fun e ↦ g e) =
      g * withValues R k 1 := by
    funext e
    simp only [AbelianPotts.join, Pi.mul_apply, withValues, Equiv.coe_mulLeft, valuesOn,
      Pi.one_apply]
    split_ifs
    · rfl
    · rw [mul_one]
  have h2 : ∀ χ : {e // e ∈ R} → Dual G, ∏ e, chr (withValues R χ 1 e) (g e) =
      ∏ e : {e // e ∈ R}, chr (χ e) (g e) := fun χ ↦ by
    rw [← prod_subset (subset_univ R) fun e _ he ↦ by
      rw [withValues_of_notMem _ _ he, Pi.one_apply, one_chr],
      ← prod_coe_sort R fun e ↦ chr (withValues R χ 1 e) (g e)]
    refine prod_congr rfl fun e _ ↦ ?_
    have h3 : withValues R χ 1 e = χ e := congrFun (valuesOn_withValues χ 1) e
    rw [h3]
  simp only [AbelianPotts.linkShift, h1, h2, ← mul_assoc]
  rw [← sum_mul]
  congr 1
  simp only [shiftCoeff, mul_assoc, sum_mul]
  rw [← mul_sum, sum_comm, eq_inv_mul_iff_mul_eq₀ hq]
  have h3 : ∀ x : {e // e ∈ R} → G, ∑ χ : {e // e ∈ R} → Dual G,
      A x (x * k) * ((∏ e, chr (χ e) (x e)⁻¹) * ∏ e : {e // e ∈ R}, chr (χ e) (g e)) =
        if valuesOn R g = x then (Fintype.card G : ℂ) ^ R.card * A x (x * k) else 0 := fun x ↦ by
    rw [← mul_sum]
    have h4 := sum_prod_chr R x g
    simp only [chr_mul, prod_mul_distrib] at h4
    simp only [mul_comm (∏ e, chr (_ : Dual G) (x _)⁻¹)]
    rw [h4]
    split_ifs
    · rw [mul_comm]
    · rw [mul_zero]
  simp only [h3, sum_ite_eq, mem_univ, ite_true]
  rfl

/-! ### Local operators in the levels -/

/-- The link has its corner in the square with the side `L / 8` at the vertex `v`. -/
def IsInSquare (v : ZMod L × ZMod L) (e : TorusLink L L) : Prop :=
  ∃ x y : ℕ, 8 * x ≤ L ∧ 8 * y ≤ L ∧ e.1 = (v.1 + x, v.2 + y)

theorem IsInSquare.isNearLink {v : ZMod L × ZMod L} {e : TorusLink L L} (h : IsInSquare v e)
    (hL : 200 ≤ L) :
    IsNearLink (v.1 + ((L / 10 - 2 : ℕ) : ZMod L), v.2 + ((L / 10 - 2 : ℕ) : ZMod L))
      (L / 10 - 2) e := by
  obtain ⟨x, y, hx, hy, he⟩ := h
  refine ⟨x, y, by omega, by omega, ?_⟩
  rw [he, add_sub_cancel_right, add_sub_cancel_right]

theorem twoPoint_smul (a b J h : ℝ) (A A' : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ)
    (z : ℂ) : twoPoint a b J h A (z • A') = z * twoPoint a b J h A A' := by
  rw [twoPoint, twoPoint, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_div_assoc]

theorem dot_sum_smul {ι : Type*} (s : Finset ι) (φ : (TorusLink L L → G) → ℂ) (c : ι → ℂ)
    (f : ι → (TorusLink L L → G) → ℂ) :
    dot φ (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * dot φ (f i) := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

variable (G L) in
/-- **`q²` topologically ordered levels on the `L × L` torus**: orthonormal eigenvectors `ψ_i` with
energies within `C e^{-c L}` of `E₀`; all eigenvectors outside of their span have an energy of at
least `E₀ + g`; and for every operator `X` on a set `R` of links in a square with the side `L / 8`,
with matrix elements of modulus at most one in the basis of the configurations, there is a number
`m` with `|⟨ψ_i, X ψ_j⟩ - m δ_ij| ≤ q^{2 |R|} e^{-c L}`. -/
def HasOrderedLevels (a b J h C c g : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (E : Fin (Fintype.card G ^ 2) → ℝ)
    (ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ),
    (∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) ∧ AreLowLevels G L a b J h C c g E₀ E ψ ∧
    ∀ (v : ZMod L × ZMod L) (R : Finset (TorusLink L L))
      (A : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ),
      (∀ e ∈ R, IsInSquare v e) → (∀ x y, ‖A x y‖ ≤ 1) → ∃ m : ℂ, ∀ i j,
        ‖dot (ψ i) (localOperator R A (ψ j)) - if i = j then m else 0‖ ≤
          (Fintype.card G : ℝ) ^ (2 * R.card) * Real.exp (-(c * L))

theorem HasOrderedLevels.hasLowLevels {a b J h C c g : ℝ} (H : HasOrderedLevels G L a b J h C c g) :
    HasLowLevels G L a b J h C c g := by
  obtain ⟨E₀, E, ψ, -, h1, -⟩ := H
  exact ⟨E₀, E, ψ, h1⟩

theorem HasOrderedLevels.of_mul {a b J h C c g r : ℝ} (hr : 0 < r)
    (H : HasOrderedLevels G L (r * a) (r * b) (r * J) (r * h) C c g) :
    HasOrderedLevels G L a b J h (C / r) c (g / r) := by
  obtain ⟨E₀, E, ψ, h0, h1, h2⟩ := H
  exact ⟨_, _, ψ, h0, h1.of_mul hr, h2⟩

theorem AreLowLevels.mono {a b J h C c c' g g' E₀ : ℝ} {E : Fin (Fintype.card G ^ 2) → ℝ}
    {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}
    (H : AreLowLevels G L a b J h C c g E₀ E ψ) (hC : 0 ≤ C) (hc : c' ≤ c) (hg : g' ≤ g) :
    AreLowLevels G L a b J h C c' g' E₀ E ψ := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨h1, fun i ↦ ⟨(h2 i).1, (h2 i).2.trans ?_⟩, fun φ hφ μ hμ ↦ ?_⟩
  · gcongr
  · obtain ⟨x, h4, h5⟩ := h3 φ hφ μ hμ
    exact ⟨x, h4, h5.imp_right fun h6 ↦ by linarith⟩

/-- **The levels and the products of characters and translations**: `q²` orthonormal low levels in
which `X(u, f)`, for `u` and `f` in a square with a side of about `L / 5`, is the multiple
`Tr(X e^{-2LH}) / Tr e^{-2LH}` of the identity up to `e^{-c L}`. -/
theorem exists_shiftLevels_near {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, ∃ (E₀ : ℝ) (E : Fin (Fintype.card G ^ 2) → ℝ)
        (ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ),
        (∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) ∧
        AreLowLevels G L a b J h 1 c c E₀ E ψ ∧
        ∀ (v : ZMod L × ZMod L) (u : TorusLink L L → Dual G) (f : TorusLink L L → G),
          (∀ e, u e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
          (∀ e, f e ≠ 1 → IsNearLink v (L / 10 - 2) e) → ∀ i j,
            ‖dot (ψ i) (AbelianPotts.linkShift u f (ψ j)) -
              if i = j then twoPoint a b J h (insMatrix u f) 1 else 0‖ ≤ Real.exp (-(c * L)) := by
  obtain ⟨h₁, c₁, hh₁, hc₁, L₁, hlev⟩ := exists_matrixLevels H ha' hb hJ hκ
  obtain ⟨h₂, c₂, hh₂, hc₂, L₂, hdec⟩ := exists_twoPoint_ins H ha' hb hJ hκ
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨L₃, hsmall⟩ : ∃ L₃ : ℕ, ∀ L : ℕ, L₃ ≤ L → 8 * q ^ 2 ≤ Real.exp (c₂ / 2 * L) := by
    have h1 : Tendsto (fun L : ℕ ↦ Real.exp (c₂ / 2 * L)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    exact eventually_atTop.1 (h1.eventually_ge_atTop (8 * q ^ 2))
  set c := min c₁ (c₂ / 4) with hc
  refine ⟨min h₁ h₂, c, lt_min hh₁ hh₂, lt_min hc₁ (by positivity), max (max L₁ L₂) (max L₃ 200),
    fun L _ hL a ha h hh ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨hL1, hL2⟩, hL3, hL4⟩ := hL
  obtain ⟨x₀, S, hcard, hnear, hfar, hsum⟩ :=
    hlev L hL1 a ha h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hlow := areLowLevels_of_matrix (fun i hi ↦ (hnear i hi).1) hfar
    (S.equivFinOfCardEq hcard).symm
  set hM := isHermitian_fieldMatrix (G := G) (L := L) a b J h with hMdef
  set σ := (S.equivFinOfCardEq hcard).symm with hσ
  -- one product of characters and a translation
  have hone : ∀ (v : ZMod L × ZMod L) (u : TorusLink L L → Dual G) (f : TorusLink L L → G),
      (∀ e, u e ≠ 1 → IsNearLink v (L / 10 - 2) e) → (∀ e, f e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
      ∀ i ∈ S, ∀ j ∈ S, ‖TraceSpectrum.levelElement hM (insMatrix u f) i j -
        if i = j then twoPoint a b J h (insMatrix u f) 1 else 0‖ ≤
          Real.exp (-(c₂ / 4 * L)) := fun v u f hu hf ↦ by
    have h1 := hdec L hL2 a ha h ⟨hh.1, hh.2.trans (min_le_right _ _)⟩ _ u u⁻¹ f f⁻¹
      (fun e he ↦ hu e he) (fun e he ↦ hu e fun h2 ↦ he (by
        rw [Pi.inv_apply, h2, inv_one])) (fun e he ↦ hf e he)
      (fun e he ↦ hf e fun h2 ↦ he (by rw [Pi.inv_apply, h2, inv_one]))
    have h2 : ‖twoPoint a b J h (insMatrix u f) (insMatrix u f)ᴴ -
        twoPoint a b J h (insMatrix u f) 1 * twoPoint a b J h 1 (insMatrix u f)ᴴ‖ ≤
          Real.exp (-(c₂ * L)) := by
      rw [conjTranspose_insMatrix, twoPoint_smul, twoPoint_smul, mul_left_comm, ← mul_sub, norm_mul,
        norm_linkPhase, one_mul]
      exact h1
    simp only [twoPoint, Matrix.one_mul] at h2
    have hmean : twoPoint a b J h (insMatrix u f) 1 =
        (insMatrix u f * expC G L a b J h * expC G L a b J h).trace /
          (expC G L a b J h * expC G L a b J h).trace := by rw [twoPoint, Matrix.one_mul]
    rw [hmean]
    intro i hi j hj
    · have h3 := TraceSpectrum.weight_mul_norm_sub_le hM (t := L) (T := expC G L a b J h) rfl h2 i j
      set X := ‖TraceSpectrum.levelElement hM (insMatrix u f) i j - if i = j then _ else 0‖ with hX
      have h4 : ∀ k, Real.exp (L * hM.eigenvalues k) =
          Real.exp (L * x₀) * Real.exp (L * (hM.eigenvalues k - x₀)) := fun k ↦ by
        rw [← Real.exp_add]
        congr 1
        ring
      simp only [h4, mul_pow, ← mul_sum] at h3
      set w := Real.exp (L * x₀) with hw
      have hw0 : 0 < w := Real.exp_pos _
      set yi := Real.exp (L * (hM.eigenvalues i - x₀)) with hyi
      set yj := Real.exp (L * (hM.eigenvalues j - x₀)) with hyj
      set Y := ∑ i, Real.exp (L * (hM.eigenvalues i - x₀)) ^ 2 with hY
      have hi2 : 1 / 2 ≤ yi := (hnear i hi).2
      have hj2 : 1 / 2 ≤ yj := (hnear j hj).2
      have h5 : yi * yj * X ^ 2 ≤ Y * Real.exp (-(c₂ * L)) := by
        have h6 : w ^ 2 * (yi * yj * X ^ 2) ≤ w ^ 2 * (Y * Real.exp (-(c₂ * L))) := by
          linarith
        exact le_of_mul_le_mul_left h6 (by positivity)
      have h6 : 1 / 4 ≤ yi * yj := by nlinarith
      have h7 : 1 / 4 * X ^ 2 ≤ 2 * q ^ 2 * Real.exp (-(c₂ * L)) :=
        (mul_le_mul_of_nonneg_right h6 (sq_nonneg X)).trans
          (h5.trans (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le))
      have h8 : Real.exp (c₂ / 2 * L) * Real.exp (-(c₂ * L)) = Real.exp (-(c₂ / 4 * L)) ^ 2 := by
        rw [← Real.exp_add, sq, ← Real.exp_add]
        congr 1
        ring
      have h9 := mul_le_mul_of_nonneg_right (hsmall L hL3) (Real.exp_pos (-(c₂ * L))).le
      refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
      rw [← h8]
      linarith
  have hdot : ∀ (X : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ) i j,
      dot (hM.complexEigenfunction i) (X *ᵥ hM.complexEigenfunction j) =
        TraceSpectrum.levelElement hM X i j := fun X i j ↦ by
    rw [TraceSpectrum.levelElement_apply]
    rfl
  refine ⟨_, _, _, fun i j ↦ ?_, hlow.mono zero_le_one (min_le_left _ _) (min_le_left _ _),
    fun v u f hu hf i j ↦ ?_⟩
  · have h1 := hdot 1 (σ i) (σ j)
    rw [Matrix.one_mulVec, TraceSpectrum.levelElement_one, Matrix.one_apply] at h1
    rw [h1]
    simp only [Subtype.val_inj, σ.injective.eq_iff]
  · rw [← insMatrix_mulVec, hdot]
    refine le_trans (le_of_eq ?_) ((hone v u f hu hf _ (σ i).property _ (σ j).property).trans ?_)
    · simp only [Subtype.val_inj, σ.injective.eq_iff]
    · have : c ≤ c₂ / 4 := min_le_right _ _
      gcongr

/-- **The same for a square with the side `L / 8`**: `q²` orthonormal low levels in
which `X(u, f)`, for `u` and `f` in a square with the side `L / 8`, is the multiple
`Tr(X e^{-2LH}) / Tr e^{-2LH}` of the identity up to `e^{-c L}`. -/
theorem exists_shiftLevels {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, ∃ (E₀ : ℝ) (E : Fin (Fintype.card G ^ 2) → ℝ)
        (ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ),
        (∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) ∧
        AreLowLevels G L a b J h 1 c c E₀ E ψ ∧
        ∀ (v : ZMod L × ZMod L) (u : TorusLink L L → Dual G) (f : TorusLink L L → G),
          (∀ e, u e ≠ 1 → IsInSquare v e) → (∀ e, f e ≠ 1 → IsInSquare v e) → ∀ i j,
            ‖dot (ψ i) (AbelianPotts.linkShift u f (ψ j)) -
              if i = j then twoPoint a b J h (insMatrix u f) 1 else 0‖ ≤ Real.exp (-(c * L)) := by
  obtain ⟨h₀, c, hh₀, hc, L₀, hlev⟩ := exists_shiftLevels_near H ha' hb hJ hκ
  refine ⟨h₀, c, hh₀, hc, max L₀ 200, fun L _ hL a ha h hh ↦ ?_⟩
  obtain ⟨E₀, E, ψ, h0, h1, h2⟩ := hlev L ((le_max_left _ _).trans hL) a ha h hh
  have hL2 : 200 ≤ L := (le_max_right _ _).trans hL
  exact ⟨E₀, E, ψ, h0, h1, fun v u f hu hf ↦ h2 _ u f (fun e he ↦ (hu e he).isNearLink hL2)
    fun e he ↦ (hf e he).isNearLink hL2⟩

/-- A local operator in functions in which the products of characters and translations are nearly
multiples of the identity. -/
theorem exists_norm_localOperator_sub_le {ν : Type*} {ψ : ν → (TorusLink L L → G) → ℂ} {ε : ℝ}
    {v : ZMod L × ZMod L} [DecidableEq ν]
    {M : (TorusLink L L → Dual G) → (TorusLink L L → G) → ℂ}
    (h : ∀ (u : TorusLink L L → Dual G) (f : TorusLink L L → G), (∀ e, u e ≠ 1 → IsInSquare v e) →
      (∀ e, f e ≠ 1 → IsInSquare v e) → ∀ i j,
        ‖dot (ψ i) (AbelianPotts.linkShift u f (ψ j)) - if i = j then M u f else 0‖ ≤ ε)
    {R : Finset (TorusLink L L)} {A : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ}
    (hR : ∀ e ∈ R, IsInSquare v e) (hA : ∀ x y, ‖A x y‖ ≤ 1) : ∃ m : ℂ, ∀ i j,
      ‖dot (ψ i) (localOperator R A (ψ j)) - if i = j then m else 0‖ ≤
        (Fintype.card G : ℝ) ^ (2 * R.card) * ε := by
  have h0 : ∀ {X : Type} [Group X] [Fintype X] [DecidableEq X]
      (x : {e // e ∈ R} → X) (e : TorusLink L L), withValues R x 1 e ≠ 1 →
        IsInSquare v e := fun x e he ↦ by
    by_contra h1
    exact he (withValues_of_notMem _ _ fun h2 ↦ h1 (hR e h2))
  refine ⟨∑ p : ({e // e ∈ R} → G) × ({e // e ∈ R} → Dual G), shiftCoeff R A p.1 p.2 *
    M (withValues R p.2 1) (withValues R p.1 1), fun i j ↦ ?_⟩
  have h1 : dot (ψ i) (localOperator R A (ψ j)) =
      ∑ p : ({e // e ∈ R} → G) × ({e // e ∈ R} → Dual G), shiftCoeff R A p.1 p.2 *
        dot (ψ i) (AbelianPotts.linkShift (withValues R p.2 1) (withValues R p.1 1) (ψ j)) := by
    rw [localOperator_eq_sum, ← Fintype.sum_prod_type' fun k χ ↦ shiftCoeff R A k χ •
      AbelianPotts.linkShift (withValues R χ 1) (withValues R k 1) (ψ j), dot_sum_smul]
  have h2 : (if i = j then
      ∑ p : ({e // e ∈ R} → G) × ({e // e ∈ R} → Dual G), shiftCoeff R A p.1 p.2 *
        M (withValues R p.2 1) (withValues R p.1 1) else 0) =
      ∑ p : ({e // e ∈ R} → G) × ({e // e ∈ R} → Dual G), shiftCoeff R A p.1 p.2 *
        if i = j then M (withValues R p.2 1) (withValues R p.1 1) else 0 := by
    split_ifs <;> simp
  rw [h1, h2, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ε fun p _ ↦ ?_).trans_eq ?_)
  · rw [← mul_sub, norm_mul]
    refine (mul_le_mul (norm_shiftCoeff_le hA _ _) (h _ _ (h0 p.2) (h0 p.1) i j)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have h3 : Fintype.card (Dual G) = Fintype.card G := by
      rw [AddChar.card_eq, Fintype.card_additive]
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, h3, Fintype.card_coe,
      nsmul_eq_mul, two_mul, pow_add]
    push_cast
    rfl

/-- **The levels, the gap and the local operators in two fields**, for decaying clusters of the dual
Potts model. -/
theorem exists_orderedLevels {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, HasOrderedLevels G L a b J h 1 c c := by
  obtain ⟨h₀, c, hh₀, hc, L₀, hlev⟩ := exists_shiftLevels H ha' hb hJ hκ
  refine ⟨h₀, c, hh₀, hc, L₀, fun L _ hL a ha h hh ↦ ?_⟩
  obtain ⟨E₀, E, ψ, h0, h1, h2⟩ := hlev L hL a ha h hh
  exact ⟨E₀, E, ψ, h0, h1, fun v R A hR hA ↦ exists_norm_localOperator_sub_le
    (M := fun u f ↦ twoPoint a b J h (insMatrix u f) 1) (h2 v) hR hA⟩

/-- The splitting of the levels is less than the gap on large tori. -/
theorem exists_mul_exp_lt {C c g : ℝ} (hc : 0 < c) (hg : 0 < g) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → C * Real.exp (-(c * L)) < g := by
  have h1 : Tendsto (fun L : ℕ ↦ C * Real.exp (-(c * L))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul C
  exact eventually_atTop.1 (h1.eventually (gt_mem_nhds hg))

variable (G) in
/-- **The critical ratio, and the decay of the clusters below it** for a multiple of the
couplings. -/
theorem exists_criticalRatio_scaled [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧ ∀ b : ℝ, 0 < b →
    (∀ a, 0 < a → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ a' : ℝ, 0 < a' → a' < lam * b → ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧
      SpaceTime.HasDecay (Dual G) 2 (r * a') (r * b) κ := by
  obtain ⟨lam, hlam, h1, h2⟩ := AbelianPotts.exists_criticalCoupling_iff (G := G) one_pos
  refine ⟨lam, hlam, fun b hb ↦ ⟨fun a ha ↦ ⟨fun hlt ↦ ?_, fun hlt H ↦ ?_⟩,
    fun a' ha' hlt ↦ ?_⟩⟩
  · refine AbelianPotts.HasTopologicalOrder.of_mul (r := b⁻¹) (inv_pos.2 hb) ?_
    rw [inv_mul_cancel₀ hb.ne']
    refine (h1 _ (by positivity) ?_).1
    rwa [inv_mul_lt_iff₀ hb, mul_comm]
  · refine (h2 (b⁻¹ * a) ?_).2.1 (AbelianPotts.HasTopologicalOrder.of_mul (r := b) hb ?_)
    · rwa [lt_inv_mul_iff₀ hb, mul_comm]
    · rwa [mul_inv_cancel_left₀ hb.ne', mul_one]
  · have h3 : b⁻¹ * a' < lam := by rwa [inv_mul_lt_iff₀ hb, mul_comm]
    exact exists_scaled_decay ha' hb (h1 (b⁻¹ * a') (by positivity) h3).2

variable (G) in
/-- **Topological order in two fields up to the critical point, for every finite abelian gauge
group.** There is a number `λ > 0` such that for all `b > 0`:

* at `h = 0`, on the gauge-invariant states, there is topological order for `0 < a < λ b` and not
  for `a > λ b`;
* for `J > 0` and `0 < a' < λ b` there are `h₀, C, c, g > 0` and `L₀` such that for all
  `0 < a ≤ a'`, `0 ≤ h ≤ h₀` and `L ≥ L₀` the Hamiltonian on all states of the `L × L` torus has
  `q²` levels with energies within `C e^{-c L} < g` of a number `E₀`, a gap `g` above, and every
  operator on a set `R` of links in a square with the side `L / 8` acts in them as a multiple of
  the identity up to `q^{2 |R|} e^{-c L}` (`LGT.AbelianFields.HasOrderedLevels`). -/
theorem exists_twoFieldOrder [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧ ∀ b : ℝ, 0 < b →
    (∀ a, 0 < a → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ J a' : ℝ, 0 < J → 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧
      0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → C * Real.exp (-(c * L)) < g ∧
        ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, HasOrderedLevels G L a b J h C c g := by
  obtain ⟨lam, hlam, H⟩ := exists_criticalRatio_scaled G
  refine ⟨lam, hlam, fun b hb ↦ ⟨(H b hb).1, fun J a' hJ ha' hlt ↦ ?_⟩⟩
  obtain ⟨r, κ, hr0, hκ, h5⟩ := (H b hb).2 a' ha' hlt
  obtain ⟨h₀, c, hh₀, hc, L₀, hlev⟩ := exists_orderedLevels (J := r * J) h5 (by positivity)
    (by positivity) (by positivity) hκ
  obtain ⟨L₁, hL₁⟩ := exists_mul_exp_lt (C := 1 / r) (g := c / r) hc (by positivity)
  refine ⟨h₀ / r, 1 / r, c, c / r, by positivity, by positivity, hc, by positivity, max L₀ L₁,
    fun L _ hL ↦ ⟨hL₁ L ((le_max_right _ _).trans hL), fun a ha h hh ↦ .of_mul hr0 ?_⟩⟩
  refine hlev L ((le_max_left _ _).trans hL) (r * a) ⟨mul_pos hr0 ha.1, ?_⟩
    (r * h) ⟨mul_nonneg hr0.le hh.1, ?_⟩
  · exact mul_le_mul_of_nonneg_left ha.2 hr0.le
  · rw [mul_comm]
    exact (le_div_iff₀ hr0).1 hh.2

end LGT.AbelianFields

end
