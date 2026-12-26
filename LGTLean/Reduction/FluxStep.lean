/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ConjugationBound
import LGTLean.Reduction.EnergyStage
import LGTLean.Reduction.NormLocal

/-!
# One local Schrieffer–Wolff step above a degenerate low space

Let `H = H₀ + ∑_X T_X` with local self-adjoint terms of size `a` relative to the energies
`h_b ∈ {0} ∪ [J, ∞)`, and let `K_X` be the part of `T_X` that creates energy from the states without
energy inside `X`. Nothing is assumed on `T_X` between the states without energy: the low space can
be degenerate, in contrast to `LGTLean/Reduction/EnergyStage.lean`. The generator is
`S = ∑_X (O_X - O_X^*)` with
`O_X = E_X⁻¹ K_X`. With `R_X = T_X - K_X - K_X^*` the conjugated operator is

`e^S H e^{-S} = H₀ + ∑_X (R_X + [S, R]_X + ½ [S, K + K^*]_X + Q_X)`

(`LGT.PatternGap.exists_flux_step`), where the brackets are the families of commutators
(`LGT.PatternGap.commFamily`) and `Q` has the size `16000 (u / δ)² a`, if `K` has the size `u` and
the exponential weight is lowered by `2 δ`. So the creators of the new terms are smaller than those
of the old ones by a factor of the order `a`, and the terms of second order are explicit.

A fixed number of such steps can be done. An infinite number is not possible in this form, since
every step lowers the exponential weight and the gain is linear only.

The file mentions no gauge theory and belongs in QICLean. The method is that of the local
transformation of Bravyi, DiVincenzo and Loss, arXiv:1105.0675; the norms and the estimates of the
series are those of `LGTLean/Reduction/EnergyFamily.lean`.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-! ### The algebra of the second order -/

section Algebra

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]

/-- **The transformed interaction with the second order split off**, for `[S, H₀] = -K`. -/
theorem flux_identity {S K R F W₁ W₂ : 𝒜}
    (hF : HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • ((adMap S) ^ n) (-K)) F)
    (hW₁ : HasSum (fun n : ℕ ↦ ((n + 2).factorial : ℂ)⁻¹ • ((adMap S) ^ (n + 1)) (adMap S R)) W₁)
    (hW₂ : HasSum (fun n : ℕ ↦ (((n + 2).factorial : ℂ)⁻¹ - ((n + 3).factorial : ℂ)⁻¹) •
      ((adMap S) ^ (n + 1)) (adMap S K)) W₂) :
    F + exp S * (R + K) * exp (-S) = R + adMap S R + (2⁻¹ : ℂ) • adMap S K + (W₁ + W₂) := by
  have hpow : ∀ (n : ℕ) (A : 𝒜), ((adMap S) ^ n) (adMap S A) = ((adMap S) ^ (n + 1)) A :=
    fun n A ↦ by rw [pow_succ]; rfl
  -- the whole series of `K`
  have hP := (summable_adMap S (adMap S K)).hasSum
  set P := ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • ((adMap S) ^ n) (adMap S K)
  have hP' : HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • ((adMap S) ^ (n + 1)) K) P :=
    hP.congr_fun fun n ↦ by rw [hpow]
  have hD : HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹ - ((n + 2).factorial : ℂ)⁻¹) •
      ((adMap S) ^ (n + 1)) K) (W₂ + (2⁻¹ : ℂ) • adMap S K) := by
    have h1 := (hasSum_nat_add_iff (f := fun n : ℕ ↦
      (((n + 1).factorial : ℂ)⁻¹ - ((n + 2).factorial : ℂ)⁻¹) • ((adMap S) ^ (n + 1)) K) 1).1
        (hW₂.congr_fun fun n ↦ by rw [hpow])
    convert h1 using 1
    rw [Finset.sum_range_one]
    congr 2
    · norm_num [Nat.factorial]
  have hT₁ : HasSum (fun n : ℕ ↦ ((n + 2).factorial : ℂ)⁻¹ • ((adMap S) ^ (n + 1))
      (adMap S R + -K)) (W₁ - (P - (W₂ + (2⁻¹ : ℂ) • adMap S K))) := by
    refine (hW₁.sub (hP'.sub hD)).congr_fun fun n ↦ ?_
    rw [map_add, map_neg]
    module
  rw [step_identity hF hT₁ hP']
  abel

end Algebra

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ k : Finset 𝔼 → ℝ} {c a u δ : ℝ}

/-! ### The families of the step -/

/-- The creators and their adjoints. -/
def creatorPair (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼)
    (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  creatorPart h I X (T X) + star (creatorPart h I X (T X))

/-- The terms without the creators and their adjoints. -/
def diagonalPair (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼)
    (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  T X - creatorPair h I T X

/-- **The generator** `O_X - O_X^*`, `O_X = E_X⁻¹ K_X`. -/
def fluxGenerator (I : B → Finset 𝔼) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  invEnergy h I X J hJ hh * creatorPart h I X (T X) -
    star (invEnergy h I X J hJ hh * creatorPart h I X (T X))

omit [Fintype 𝔼] in
theorem star_fluxGenerator (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (X : Finset 𝔼) :
    star (fluxGenerator I hJ hh T X) = -fluxGenerator I hJ hh T X := by
  rw [fluxGenerator, star_sub, star_star, neg_sub]

theorem invEnergy_mul_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : A ∈ 𝒞 X) : invEnergy h I X J hJ hh * A ∈ 𝒞 X :=
  h𝒞.diagonal_mul X A hA _ (fun l ↦ ((labelEnergy l)⁻¹ : ℝ)) fun ψ x ↦ invEnergy_apply hJ hh ψ x

theorem fluxGenerator_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, T X ∈ 𝒞 X) (X : Finset 𝔼) :
    fluxGenerator I hJ hh T X ∈ 𝒞 X := by
  have h1 := invEnergy_mul_mem h𝒞 hJ hh (h𝒞.creatorPart_mem (hT X))
  exact Submodule.sub_mem _ h1 (h𝒞.star_mem X _ h1)

theorem creatorPair_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hT : ∀ X, T X ∈ 𝒞 X) (X : Finset 𝔼) :
    creatorPair h I T X ∈ 𝒞 X :=
  Submodule.add_mem _ (h𝒞.creatorPart_mem (hT X)) (h𝒞.star_mem X _ (h𝒞.creatorPart_mem (hT X)))

/-- The size of the generator. -/
theorem hasRaise_fluxGenerator (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, T X ∈ 𝒞 X) {X : Finset 𝔼} {r : ℝ}
    (hk : HasColumn (energyLabel h I X) 1 (creatorPart h I X (T X)) fun _ ↦ r * J) :
    HasRaise h I J X (fluxGenerator I hJ hh T X) (2 * r) := by
  have hm := invEnergy_mul_mem h𝒞 hJ hh (h𝒞.creatorPart_mem (hT X))
  obtain ⟨t, ht, htr⟩ := exists_sizes (h𝒞.admissible X _ hm)
    (by rw [mul_assoc, creatorPart_mul_patternCut]) (hasColumn_invEnergy_mul hJ hh hk)
  have hP : patternCut h I X * (invEnergy h I X J hJ hh * creatorPart h I X (T X)) = 0 := by
    rw [← mul_assoc]
    change labelCut _ 0 * invEnergy h I X J hJ hh * _ = 0
    rw [labelCut_mul_invEnergy]
    simp [labelEnergy]
  refine (ht.hasRaise hP hJ hh).mono hJ (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rwa [div_le_iff₀ hJ]

/-- The commutator of the generator with the energy. -/
theorem hasEnergyCommutator_fluxGenerator (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, T X ∈ 𝒞 X) (X : Finset 𝔼) :
    HasEnergyCommutator (fun x ↦ ∑ b, h b x) (fluxGenerator I hJ hh T X)
      (-creatorPair h I T X) := by
  classical
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  refine hasEnergyCommutator_creator (h𝒞.admissible X _
    (invEnergy_mul_mem h𝒞 hJ hh (h𝒞.creatorPart_mem (hT X))))
    (by rw [mul_assoc, creatorPart_mul_patternCut]) hpos fun x y ↦ ?_
  change _ = _ * (invEnergy h I X J hJ hh (creatorPart h I X (T X) (ketL2 y))) x
  rw [invEnergy_apply]
  rcases labelEnergy_zero_or_le (I := I) (X := X) hh x with h2 | h2
  · have h3 : creatorPart h I X (T X) (ketL2 y) x = 0 := by
      have h4 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x)
        (patternCut_mul_creatorPart (h := h) (I := I) (X := X) (T := T X))
      change labelCut (energyLabel h I X) 0 (creatorPart h I X (T X) (ketL2 y)) x = 0 at h4
      rwa [labelCut_apply, ite_eq_left h2] at h4
    rw [h3, mul_zero, mul_zero]
  · have h3 : (labelEnergy (energyLabel h I X x) : ℂ) ≠ 0 := by
      exact_mod_cast (hJ.trans_le h2).ne'
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ h3, one_mul]

/-! ### The step -/

/-- **One local Schrieffer–Wolff step above a degenerate low space**, with the second order split
off. The unitary operator preserves every closed subspace that the local operators preserve, and
changes local observables by quasi-local operators of the size `u / δ`. Its conjugates by the
operators `Φ` of `LGT.PatternGap.HasConjBound` have a norm of at most `e^{2 u |𝔼|}`, and its inverse
is quasi-local in the norm (`LGT.PatternGap.HasLocalInverse`). The last statement gives the terms
`Q` of higher order as a series of iterated commutators. -/
theorem exists_flux_step (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hk0 : ∀ X, 0 ≤ k X)
    (hk : ∀ X, HasColumn (energyLabel h I X) 1 (creatorPart h I X (T X)) fun _ ↦ k X * J)
    (hτw : HasWeight c τ a) (hkw : HasWeight c k u) (hδ : 0 < δ) (hc : 2 * δ ≤ c) (hu0 : 0 ≤ u)
    (hua : u ≤ a) (hu : u ≤ δ / 400) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (Q : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (q : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 Q q ∧ (∀ X, IsSelfAdjoint (Q X)) ∧
      HasWeight (c - 2 * δ) q (16000 * (u / δ) ^ 2 * a) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, T X)
        (∑ X, (diagonalPair h I T X + commFamily (fluxGenerator I hJ hh T) (diagonalPair h I T) X +
          (2⁻¹ : ℂ) • commFamily (fluxGenerator I hJ hh T) (creatorPair h I T) X + Q X)) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocalAbove h I J 𝒞 c (c - 2 * δ) (132 * (u / δ)) U ∧ IsNearlyLocal 𝒞 (4 * u) U ∧
      HasConjBound 𝒞 c (2 * u) U ∧ HasLocalInverse 𝒞 c (2 * δ) (132 * (u / δ)) U ∧
      ∀ X, HasSum (fun n : ℕ ↦ (((n + 2).factorial : ℝ)⁻¹ : ℂ) •
          (commFamily (fluxGenerator I hJ hh T))^[n + 1]
            (commFamily (fluxGenerator I hJ hh T) (diagonalPair h I T)) X +
        ((((n + 2).factorial : ℝ)⁻¹ - ((n + 3).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
          (commFamily (fluxGenerator I hJ hh T))^[n + 1]
            (commFamily (fluxGenerator I hJ hh T) (creatorPair h I T)) X) (Q X) := by
  classical
  have ha0 : 0 ≤ a := hu0.trans hua
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  let S := fluxGenerator I hJ hh T
  let K := creatorPair h I T
  let R := diagonalPair h I T
  let o : Finset 𝔼 → ℝ := fun X ↦ 2 * k X
  have ho0 : ∀ X, 0 ≤ o X := fun X ↦ mul_nonneg zero_le_two (hk0 X)
  have hSm : ∀ X, S X ∈ 𝒞 X := fluxGenerator_mem h𝒞 hJ hh hT.mem
  have hSs : ∀ X, star (S X) = -S X := star_fluxGenerator hJ hh
  have hSo : ∀ X, HasRaise h I J X (S X) (o X) := fun X ↦
    hasRaise_fluxGenerator h𝒞 hJ hh hT.mem (hk X)
  have how : HasWeight c o (2 * u) := hkw.const_mul zero_le_two
  -- the creators and the remaining terms as families
  have hKb : IsBoundedFamily h I J 𝒞 K o :=
    ⟨creatorPair_mem h𝒞 hT.mem, ho0, fun X ↦ by
      have h1 := hasColumn_star (creatorPart_mul_patternCut (h := h) (I := I) (X := X) (T := T X))
        (mul_nonneg (hk0 X) hJ.le) (g := 1) zero_le_one (hk X)
      refine (HasColumn.add (hk X) h1 fun _ ↦ zero_le_one).mono fun l ↦ ?_
      rw [Pi.one_apply, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J) (hk0 X)]⟩
  have hRb : IsBoundedFamily h I J 𝒞 R fun X ↦ τ X + o X :=
    ⟨fun X ↦ Submodule.sub_mem _ (hT.mem X) (hKb.mem X), fun X ↦ add_nonneg (hT.nonneg X) (ho0 X),
      fun X ↦ by
        have h1 := HasColumn.add (hT.column X) (HasColumn.smul (hKb.column X) (-1))
          fun _ ↦ zero_le_one
        rw [neg_one_smul, ← sub_eq_add_neg] at h1
        exact h1.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one]; ring)⟩
  have hKs : ∀ X, IsSelfAdjoint (K X) := fun X ↦ IsSelfAdjoint.add_star_self _
  have hRs : ∀ X, IsSelfAdjoint (R X) := fun X ↦ (hTs X).sub (hKs X)
  have hRw : HasWeight c (fun X ↦ τ X + o X) (3 * a) := fun e ↦
    ((hτw.add how) e).trans (by linarith)
  -- the commutators of first order
  have hc1 : 0 ≤ c - δ := by linarith
  have hCR := hRb.comm h𝒞.toIsLocalSpace hJ hSm ho0 hSo
  have hCK := hKb.comm h𝒞.toIsLocalSpace hJ hSm ho0 hSo
  have hCRw := (hasWeight_commSize hc1 hδ ho0 hRb.nonneg how hRw (by positivity)
    (by positivity)).const_mul (r := 6) (by norm_num)
  have hCKw := (hasWeight_commSize hc1 hδ ho0 ho0 how how (by positivity)
    (by positivity)).const_mul (r := 6) (by norm_num)
  have hCRs : ∀ Z, IsSelfAdjoint (commFamily S R Z) := isSelfAdjoint_commFamily hSs hRs
  have hCKs : ∀ Z, IsSelfAdjoint (commFamily S K Z) := isSelfAdjoint_commFamily hSs hKs
  -- the two series
  have hsmall : 12 * Real.exp 1 * (2 * u) / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_right he hu0]
  have hsize : 24 * Real.exp 1 * (2 * u) / δ ≤ 132 * (u / δ) := by
    calc 24 * Real.exp 1 * (2 * u) / δ = Real.exp 1 * (48 * (u / δ)) := by ring
      _ ≤ 2.72 * (48 * (u / δ)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ _ := by linarith [show 0 ≤ u / δ by positivity]
  have how' : HasWeight (c - δ) o (2 * u) := how.mono ho0 (by linarith) le_rfl
  let z₁ : ℕ → ℝ := fun n ↦ ((n + 1).factorial : ℝ)⁻¹
  let z₂ : ℕ → ℝ := fun n ↦ ((n + 1).factorial : ℝ)⁻¹ - ((n + 2).factorial : ℝ)⁻¹
  have hfac : ∀ n : ℕ, ((n + 1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := fun n ↦
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  obtain ⟨W₁, w₁, hW₁b, hW₁s, hW₁, hW₁w⟩ := hCR.exists_adjoint_series h𝒞.toIsLocalSpace hJ hSm ho0
    hSo (c := c - δ) (δ := δ) (by linarith) hδ how' hCRw (by positivity) (by positivity) hsmall
    (z := fun n ↦ (z₁ n : ℂ)) fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hfac n
  obtain ⟨W₂, w₂, hW₂b, hW₂s, hW₂, hW₂w⟩ := hCK.exists_adjoint_series h𝒞.toIsLocalSpace hJ hSm ho0
    hSo (c := c - δ) (δ := δ) (by linarith) hδ how' hCKw (by positivity) (by positivity) hsmall
    (z := fun n ↦ (z₂ n : ℂ)) fun n ↦ by
      have h1 := hfac (n + 1)
      have h2 : (0 : ℝ) ≤ ((n + 2).factorial : ℝ)⁻¹ := by positivity
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 h1)]
      exact (sub_le_self _ h2).trans (hfac n)
  have hW₁a : ∀ Z, IsSelfAdjoint (W₁ Z) := fun Z ↦
    isSelfAdjoint_of_hasSum (z := z₁) hSs hCRs Z (hW₁s Z)
  have hW₂a : ∀ Z, IsSelfAdjoint (W₂ Z) := fun Z ↦
    isSelfAdjoint_of_hasSum (z := z₂) hSs hCKs Z (hW₂s Z)
  -- the unitary operator
  let Stot := ∑ X, S X
  have hStot : star Stot = -Stot := by
    rw [star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ hSs X
  have hinv1 : exp (-Stot) * exp Stot = 1 := by
    let _ : NormedAlgebra ℚ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, exp_zero]
  have hinv2 : exp Stot * exp (-Stot) = 1 := by
    let _ : NormedAlgebra ℚ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, exp_zero]
  have hU : exp Stot ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := by
    rw [Unitary.mem_iff, star_exp, hStot]
    exact ⟨hinv1, hinv2⟩
  have hG : HasEnergyCommutator (fun x ↦ ∑ b, h b x) Stot (∑ X, -K X) :=
    HasEnergyCommutator.sum _ fun X _ ↦ hasEnergyCommutator_fluxGenerator h𝒞 hJ hh hT.mem X
  rw [Finset.sum_neg_distrib] at hG
  have hF := (summable_adMap Stot (-∑ X, K X)).hasSum
  have hsR := sum_commFamily h𝒞.toIsLocalSpace hSm hRb.mem
  have hsK := sum_commFamily h𝒞.toIsLocalSpace hSm hKb.mem
  have hid := flux_identity (R := ∑ X, R X) (W₁ := ∑ Z, W₁ Z) (W₂ := ∑ Z, W₂ Z) hF
    (by
      rw [hsR] at hW₁
      refine hW₁.congr_fun fun n ↦ ?_
      simp only [z₁]
      push_cast
      rfl)
    (by
      rw [hsK] at hW₂
      refine hW₂.congr_fun fun n ↦ ?_
      simp only [z₂]
      push_cast
      rfl)
  refine ⟨exp Stot, fun Z ↦ W₁ Z + W₂ Z, fun Z ↦ w₁ Z + w₂ Z,
    ⟨fun Z ↦ Submodule.add_mem _ (hW₁b.mem Z) (hW₂b.mem Z),
      fun Z ↦ add_nonneg (hW₁b.nonneg Z) (hW₂b.nonneg Z), fun Z ↦
        (HasColumn.add (hW₁b.column Z) (hW₂b.column Z) fun _ ↦ zero_le_one).mono
          fun l ↦ le_of_eq (by ring)⟩,
    fun Z ↦ (hW₁a Z).add (hW₂a Z), fun e ↦ ?_, ⟨hU, fun ψ φ hφ x ↦ ?_, fun ψ φ hφ ↦ ?_⟩,
    ?_, ?_, ?_, ?_, ?_, fun X ↦ ?_⟩
  · -- the size of the terms of higher order
    have h1 := (hW₁w.add hW₂w) e
    rw [show c - δ - δ = c - 2 * δ by ring] at h1
    refine h1.trans ?_
    have h2 : 24 * Real.exp 1 * (2 * u) / δ * (6 * (2 * (2 * u) * (3 * a) / δ)) +
        24 * Real.exp 1 * (2 * u) / δ * (6 * (2 * (2 * u) * (2 * u) / δ)) =
          Real.exp 1 * ((u / δ) ^ 2 * (3456 * a + 2304 * u)) := by ring
    rw [h2]
    have h3 : 0 ≤ (u / δ) ^ 2 * (3456 * a + 2304 * u) := by positivity
    calc _ ≤ 2.72 * ((u / δ) ^ 2 * (3456 * a + 2304 * u)) := mul_le_mul_of_nonneg_right he h3
      _ ≤ 2.72 * ((u / δ) ^ 2 * (3456 * a + 2304 * a)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (u / δ)) ha0]
  · -- the transformation
    have h1 := hG.exp_apply hF hφ x
    set F := ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • ((adMap Stot) ^ n) (-∑ X, K X)
    have h2 : ∑ X, (R X + commFamily S R X + (2⁻¹ : ℂ) • commFamily S K X + (W₁ X + W₂ X)) =
        F + exp Stot * (∑ X, T X) * exp (-Stot) := by
      have h3 : ∑ X, T X = ∑ X, R X + ∑ X, K X := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun X _ ↦ (sub_add_cancel (T X) (K X)).symm
      rw [h3, hid, ← hsR, ← hsK]
      simp only [Finset.sum_add_distrib, Finset.smul_sum]
    rw [h2]
    have h5 : (exp Stot * (∑ X, T X) * exp (-Stot)) (exp Stot ψ) = exp Stot ((∑ X, T X) ψ) := by
      have h6 : exp Stot * (∑ X, T X) * exp (-Stot) * exp Stot = exp Stot * ∑ X, T X := by
        rw [mul_assoc, hinv1, mul_one]
      exact DFunLike.congr_fun h6 ψ
    change exp Stot φ x + exp Stot ((∑ X, T X) ψ) x = _ * _ +
      (F (exp Stot ψ) x + (exp Stot * (∑ X, T X) * exp (-Stot)) (exp Stot ψ) x)
    rw [h5, h1]
    ring
  · -- the inverse
    have hG' : HasEnergyCommutator (fun x ↦ ∑ b, h b x) (-Stot) (∑ X, K X) := fun ψ φ hφ x ↦ by
      have h1 := hG ψ φ hφ x
      change Stot φ x - -((∑ X, K X) ψ x) = _ * Stot ψ x at h1
      change -(Stot φ x) - (∑ X, K X) ψ x = _ * -(Stot ψ x)
      linear_combination -h1
    have h2 := hG'.exp_apply (summable_adMap (-Stot) (∑ X, K X)).hasSum hφ
    rw [star_exp, hStot]
    refine ⟨exp (-Stot) φ - (∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ •
      ((adMap (-Stot)) ^ n) (∑ X, K X)) (exp (-Stot) ψ), fun x ↦ ?_⟩
    rw [lp.coeFn_sub, Pi.sub_apply, h2 x]
    ring
  · intro F hFc hF' ψ hψ
    have h1 : ∀ χ ∈ F, Stot χ ∈ F := fun χ hχ ↦ by
      rw [_root_.sum_apply]
      exact Submodule.sum_mem _ fun X _ ↦ hF' X _ (hSm X) χ hχ
    have h2 : ∀ n : ℕ, (Stot ^ n) ψ ∈ F := fun n ↦ by
      induction n with
      | zero => exact hψ
      | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact h1 _ ih
    have h3 := (exp_series_hasSum_exp' (𝕂 := ℂ) Stot).mapL
      (ContinuousLinearMap.apply ℂ (ConfigL2 𝔼 κ) ψ)
    exact hFc.mem_of_tendsto h3 (Eventually.of_forall fun s ↦
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (h2 n))
  · -- the local observables
    refine fun 𝒞' h𝒞' hle ↦ (isQuasiLocal_exp h𝒞' hJ (fun X ↦ hle X (hSm X)) hSs ho0
      hSo (by linarith) hδ how
      (by positivity) hsmall).mono (by linarith) hsize
  · exact (isNearlyLocal_exp hSm hSs ho0 hSo (by linarith) how).mono (by linarith)
  · exact hasConjBound_exp hSm hSs ho0
      (fun X ↦ norm_le_of_hasColumn (hSs X) (ho0 X) (hSo X).column) how
  · exact hasLocalInverse_exp hSm hSs ho0 hSo hδ (by linarith) how (by positivity) hsmall hsize
  · refine ((hW₁s X).add (hW₂s X)).congr_fun fun n ↦ ?_
    simp only [z₁, z₂]
    push_cast
    rfl

end PatternGap

end LGT

end
