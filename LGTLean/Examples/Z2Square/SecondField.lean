/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ConfigTrace
import LGTLean.Examples.Z2Square.CriticalPoint
import LGTLean.Examples.Z2Square.WilsonLoops
import LGTLean.Net.OrderedPottsLevels

/-!
# A second field for the toric code: the reduction to one estimate

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on the space of all states of the links
of the `L × L` torus (`LGT.Z2.twoFieldHamiltonian`): the toric code in fields along two axes. For
`h ≠ 0` the charges move, and neither the Gauss law nor the 't Hooft loops are conserved.

This file proves that one estimate implies topological order for `h ≠ 0`. **The estimate is not
proved here.** It is proved, for every `a < l |β|`, every `J > 0` and small `h`, in later files; the
theorem without a hypothesis is `LGT.Z2.exists_uniformTwoFieldOrder`
(`LGTLean/Examples/Z2Square/TwoFieldOrder.lean`).

**The estimate, a hypothesis** (`LGT.Z2.HasTimeStability`): for all large `L`, all `0 ≤ s ≤ h` and
every link `e`, the mean of `Z_e` in the state `e^{-u H_s}` is the same at the inverse temperatures
`u = L, 2L, 3L`, up to `C e^{-c L}`. The argument is in sections 4.4 and 4.5 of
`docs/conjectures/z2_phase_diagram.md`.

* `LGT.Z2.hasTwoFieldOrder_of_timeStability` — if the finite criterion for the decay of the
  correlations of the dual spins holds, which is the case for every `a < l |β|`, the estimate
  implies that `H` has four linearly independent eigenvectors with energies within `C e^{-c L}` of a
  number `E₀`, and that every eigenvector outside their span has an energy of at least `E₀ + g`,
  `g > 0`, uniformly in `L`.
* `LGT.Z2.exists_hasFourLevels_of_timeStability` — the constants are the same for all fields in
  `[0, h]`.
* `LGT.Z2.exists_twoFieldOrder_of_timeStability` — the same with the critical value `l` of the
  `ℤ₂` gauge theory.

*Proof.* At `h = 0` the traces of `e^{-u H}`, `u = L, 2L, 3L`, are `4 e^{-u E₀}` up to an
exponentially small relative error: from above by `LGT.Z2.trace_chargedMatrix_le` and the bounds
for the dual Ising models, from below by the four levels of the gauge theory. The estimate carries
this to `h` (`LGT.TraceSpectrum.exists_levels_of_mean`), without a bound of the second field by the
energy.

## Main definitions

* `LGT.Z2.linkZ`, `LGT.Z2.twoFieldHamiltonian`, `LGT.Z2.fieldMatrix` — the operator `Z_e`, the
  Hamiltonian, and the matrix of `-H`.
* `LGT.Z2.HasFourLevels`, `LGT.Z2.HasTwoFieldOrder` — four levels on one torus, and uniformly in
  `L`.
* `LGT.Z2.linkMean`, `LGT.Z2.HasTimeStability` — the mean of `Z_e`, and the hypothesis on it.

## Main results

* `LGT.Z2.exists_trace_estimate`, `LGT.Z2.exists_matrixLevels_of_timeStability`,
  `LGT.Z2.exists_hasFourLevels_of_timeStability`, `LGT.Z2.exists_twoFieldOrder_of_timeStability`.
-/

open Finset Matrix
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace Matrix.IsHermitian

variable {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ} (hM : M.IsHermitian)

/-- A complex eigenvector has coefficients only at its eigenvalue. -/
theorem eigenvalue_eq_of_coefficient_ne_zero {f : X → ℂ} {z : ℂ}
    (h : M.map ((↑) : ℝ → ℂ) *ᵥ f = z • f) {i : X} (hi : hM.coefficient f i ≠ 0) :
    z = hM.eigenvalues i := by
  have h2 := hM.coefficient_mulVec f i
  have h3 : hM.coefficient (z • f) i = z * hM.coefficient f i := by
    simp only [coefficient, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun U _ ↦ by ring
  rw [h, h3] at h2
  exact mul_right_cancel₀ hi h2

/-- An eigenvector as a complex function. -/
def complexEigenfunction (i : X) : X → ℂ := fun U ↦ (hM.eigenfunction i U : ℂ)

/-- A function whose coefficients vanish outside of `S` is a linear combination of the
eigenfunctions in `S`. -/
theorem mem_span_of_coefficient {f : X → ℂ} {S : Finset X}
    (h : ∀ i ∉ S, hM.coefficient f i = 0) :
    f ∈ Submodule.span ℂ (Set.range fun i : S ↦ hM.complexEigenfunction i) := by
  have h1 : f = ∑ i ∈ S, hM.coefficient f i • hM.complexEigenfunction i := by
    funext U
    rw [hM.eq_sum_coefficient f U, Finset.sum_apply]
    symm
    refine sum_subset (subset_univ S) fun i _ hi ↦ ?_
    rw [Pi.smul_apply, h i hi, zero_smul]
  rw [h1]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

/-- The eigenvalue equation for `complexEigenfunction`. -/
theorem mulVec_complexEigenfunction (i : X) : M.map ((↑) : ℝ → ℂ) *ᵥ hM.complexEigenfunction i =
    (hM.eigenvalues i : ℂ) • hM.complexEigenfunction i := by
  funext U
  have h1 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun (hM.mulVec_eigenfunction i) U)
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
  push_cast at h1
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply,
    complexEigenfunction]
  exact h1

/-- The eigenfunctions are linearly independent over `ℂ`. -/
theorem linearIndependent_complexEigenfunction : LinearIndependent ℂ hM.complexEigenfunction := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 : hM.coefficient (∑ j, c j • hM.complexEigenfunction j) i = c i := by
    simp only [coefficient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    have h2 : ∀ j, ∑ U, (hM.eigenfunction i U : ℂ) * (c j * hM.complexEigenfunction j U) =
        if i = j then c j else 0 := fun j ↦ by
      have h3 := congrArg (fun x : ℝ ↦ (x : ℂ)) (hM.sum_eigenfunction_mul i j)
      push_cast at h3
      rw [sum_congr rfl fun U _ ↦ mul_left_comm _ _ _, ← mul_sum]
      refine (congrArg (c j * ·) h3).trans ?_
      split_ifs <;> simp
    rw [sum_congr rfl fun j _ ↦ h2 j]
    simp
  rw [← h1, hc]
  simp [coefficient]

/-- **Counting levels with independent eigenvectors.** -/
theorem card_le_card_filter {ι : Type*} [Fintype ι] {f : ι → X → ℂ} (hf : LinearIndependent ℂ f)
    {μ : ι → ℝ} (h : ∀ k, M.map ((↑) : ℝ → ℂ) *ᵥ f k = (μ k : ℂ) • f k) {t : ℝ}
    (ht : ∀ k, t ≤ μ k) :
    Fintype.card ι ≤ (univ.filter fun i ↦ t ≤ hM.eigenvalues i).card := by
  classical
  set S := univ.filter fun i ↦ t ≤ hM.eigenvalues i with hS
  have h1 : Set.range f ≤ Submodule.span ℂ ((S.image hM.complexEigenfunction : Finset (X → ℂ)) :
      Set (X → ℂ)) := by
    rintro _ ⟨k, rfl⟩
    have h2 := hM.mem_span_of_coefficient (f := f k) (S := S) fun i hi ↦ by
      by_contra h3
      have h4 := hM.eigenvalue_eq_of_coefficient_ne_zero (h k) h3
      have h5 : μ k = hM.eigenvalues i := by exact_mod_cast h4
      exact hi (mem_filter.2 ⟨mem_univ _, h5 ▸ ht k⟩)
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.2 (mem_image_of_mem _ i.property)
  have h2 := linearIndependent_le_span' f hf _ h1
  rw [Cardinal.mk_fintype, Nat.cast_le] at h2
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at h2
  exact h2.trans card_image_le

end Matrix.IsHermitian

namespace LGT.Z2

open GroupElement LGT.Ising LGT.TraceSpectrum

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-! ### The Hamiltonian with two fields -/

variable (L) in
/-- The operator `Z_e`: the sign of the link `e`, diagonal in the basis of the configurations. -/
def linkZ (e : (ZMod L × ZMod L) × Bool) : Module.End ℂ 𝓗 :=
  (configBasis _ _).constr ℂ fun q ↦ ((q.2 e : ℤ) : ℂ) • configBasis _ _ q

variable (L) in
/-- **The toric code in two fields**,
`κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`. -/
def twoFieldHamiltonian (κ b J h : ℂ) : Module.End ℂ 𝓗 :=
  toricCodeFieldHamiltonian L κ b J - h • ∑ e, linkZ L e

variable (L) in
/-- **Four low levels on the `L × L` torus**: four eigenvectors with energies within `C e^{-c L}` of
`E₀`, and all eigenvectors outside of their span have an energy of at least `E₀ + g`. -/
def HasFourLevels (κ b J h C c g : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (E : Fin 4 → ℝ)
    (ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
    LinearIndependent ℂ ψ ∧
    (∀ i, twoFieldHamiltonian L κ b J h (ψ i) = (E i : ℂ) • ψ i ∧
      |E i - E₀| ≤ C * Real.exp (-(c * L))) ∧
    ∀ φ, φ ≠ 0 → ∀ μ : ℂ, twoFieldHamiltonian L κ b J h φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (Set.range ψ) ∨ E₀ + g ≤ x)

/-- **Topological order without conserved sectors**: four eigenvectors with exponentially close
energies, and a gap above their span that is uniform in `L`. -/
def HasTwoFieldOrder (κ b J h : ℝ) : Prop :=
  ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    HasFourLevels L κ b J h C c g

/-- The matrix of `Z_e`. -/
def linkZMatrix (e : (ZMod L × ZMod L) × Bool) : Matrix 𝒞 𝒞 ℝ := diagonal fun g ↦ sgnR (g e)

theorem isHermitian_linkZMatrix (e : (ZMod L × ZMod L) × Bool) :
    (linkZMatrix e).IsHermitian := isHermitian_diagonal _

/-- The mean of `Z_e` in the state `e^{-u H}`, for the Hamiltonian with the second field `s`. -/
def linkMean (κ b J u s : ℝ) (e : (ZMod L × ZMod L) × Bool) : ℝ :=
  (linkZMatrix e * NormedSpace.exp (u • (chargedMatrix κ b J + s • ∑ e, linkZMatrix e))).trace /
    (NormedSpace.exp (u • (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e))).trace

/-- **The estimate for the time**: the mean of `Z_e` in a finite volume depends little on the length
of the time. This is a hypothesis of the theorems below; it follows from `LGT.Z2.HasBoxDecay` by
`LGT.Z2.hasTimeStability_of_boxDecay`. -/
def HasTimeStability (κ b J h : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s ∈ Set.Icc 0 h,
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ e : (ZMod L × ZMod L) × Bool,
      |linkMean κ b J (k * L) s e - linkMean κ b J L s e| ≤ C * Real.exp (-(c * L))

/-! ### The matrix of the Hamiltonian -/

theorem isHermitian_gaugeMatrix (k : ZMod L × ZMod L → ℤˣ) : (gaugeMatrix k).IsHermitian := by
  refine Matrix.IsHermitian.ext fun g g' ↦ ?_
  rw [star_trivial, gaugeMatrix_apply, gaugeMatrix_apply]
  have hkk : k * k = 1 := funext fun _ ↦ Int.units_mul_self _
  have h1 : g = gaugeAct (Λ := squareTorus L) k g' ↔ g' = gaugeAct (Λ := squareTorus L) k g := by
    constructor <;> rintro rfl <;> rw [gaugeAct_gaugeAct, hkk, gaugeAct_one]
  simp only [h1]

theorem isHermitian_chargedMatrix (κ b J : ℝ) : (chargedMatrix (L := L) κ b J).IsHermitian := by
  have h1 : (∑ v, gaugeMatrix (L := L) (Pi.mulSingle v (-1))).IsHermitian :=
    isSelfAdjoint_sum _ fun v _ ↦ isHermitian_gaugeMatrix _
  exact (isHermitian_configMatrix κ b).add (h1.smul (IsSelfAdjoint.all J))

theorem isHermitian_sum_linkZMatrix : (∑ e, linkZMatrix (L := L) e).IsHermitian :=
  isSelfAdjoint_sum _ fun e _ ↦ isHermitian_linkZMatrix e

/-- The operator `A_v` on the wave functions is the gauge transformation by `-1` at `v`. -/
theorem linkFun_starOperator (v : ZMod L × ZMod L) (φ : 𝓗) (g : 𝒞) :
    linkFun (starOperator L v φ) g =
      linkFun φ (gaugeAct (Λ := squareTorus L) (Pi.mulSingle v (-1)) g) := by
  set k : ZMod L × ZMod L → ℤˣ := Pi.mulSingle v (-1) with hk
  have h : linkFun (((system (L := L)).gauge k : Module.End ℂ 𝓗) φ)
      (gaugeAct (Λ := squareTorus L) k (gaugeAct (Λ := squareTorus L) k g)) =
        linkFun φ (gaugeAct (Λ := squareTorus L) k g) :=
    repr_gauge_gaugeAct _ k φ (fun _ ↦ (), gaugeAct (Λ := squareTorus L) k g)
  have hkk : k * k = 1 := funext fun _ ↦ Int.units_mul_self _
  rw [gaugeAct_gaugeAct, hkk, gaugeAct_one] at h
  exact h

/-- The operator `Z_e` on the wave functions is multiplication by the sign of the link `e`. -/
theorem linkFun_linkZ (e : (ZMod L × ZMod L) × Bool) (φ : 𝓗) (g : 𝒞) :
    linkFun (linkZ L e φ) g = ((g e : ℤ) : ℂ) * linkFun φ g :=
  (configBasis _ _).repr_apply_eq_mul_of_apply_eq_smul (linkZ L e)
    (fun q ↦ ((q.2 e : ℤ) : ℂ)) (fun q ↦ (configBasis _ _).constr_basis ℂ _ q) φ (fun _ ↦ (), g)

/-- The matrix of the Hamiltonian with two fields, up to the sign. -/
theorem linkFun_twoFieldHamiltonian (κ b J h : ℝ) (φ : 𝓗) :
    linkFun (twoFieldHamiltonian L κ b J h φ) =
      -((chargedMatrix (L := L) κ b J + h • ∑ e, linkZMatrix e).map ((↑) : ℝ → ℂ) *ᵥ
        linkFun φ) := by
  funext g
  have h1 : linkFun (twoFieldHamiltonian L κ b J h φ) g =
      linkFun ((couplings (L := L) κ b).interaction.hamiltonian φ) g -
        J * ∑ v, linkFun (starOperator L v φ) g - h * ∑ e, linkFun (linkZ L e φ) g := by
    simp only [linkFun, twoFieldHamiltonian, toricCodeFieldHamiltonian, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, map_sub, map_smul, map_sum, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  have h2 : linkFun ((couplings (L := L) κ b).interaction.hamiltonian φ) g =
      -((configMatrix κ b).map ((↑) : ℝ → ℂ) *ᵥ linkFun φ) g :=
    repr_hamiltonian κ b φ (fun _ ↦ ()) g
  have h3 : ((chargedMatrix (L := L) κ b J + h • ∑ e, linkZMatrix e).map ((↑) : ℝ → ℂ) *ᵥ
      linkFun φ) g = ((configMatrix κ b).map ((↑) : ℝ → ℂ) *ᵥ linkFun φ) g +
        J * ∑ v, linkFun φ (gaugeAct (Λ := squareTorus L) (Pi.mulSingle v (-1)) g) +
          h * ∑ e, ((g e : ℤ) : ℂ) * linkFun φ g := by
    have h4 : ∀ g', (chargedMatrix κ b J + h • ∑ e, linkZMatrix e : Matrix 𝒞 𝒞 ℝ) g g' =
        configMatrix κ b g g' + J * (∑ v, if g' = gaugeAct (Λ := squareTorus L)
          (Pi.mulSingle v (-1)) g then 1 else 0) +
            h * (∑ e, if g = g' then sgnR (g e) else 0) := fun g' ↦ by
      rw [chargedMatrix, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.sum_apply]
      simp only [gaugeMatrix_apply, linkZMatrix, diagonal_apply, smul_eq_mul]
    simp only [mulVec, dotProduct, Matrix.map_apply, h4]
    push_cast
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    congr 1
    · congr 2
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun v _ ↦ ?_
      simp only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
        one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    · congr 1
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun e _ ↦ ?_
      simp only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_zero, ite_mul, zero_mul, sum_ite_eq,
        mem_univ, ite_true, sgnR, Complex.ofReal_intCast]
  rw [h1, h2, Pi.neg_apply, h3]
  simp only [linkFun_starOperator, linkFun_linkZ]
  ring

/-- A state is an eigenvector of the Hamiltonian with eigenvalue `μ` if and only if its wave
function is an eigenvector of the matrix of `-H` with eigenvalue `-μ`. -/
theorem twoFieldHamiltonian_iff (κ b J h : ℝ) (φ : 𝓗) (μ : ℂ) :
    twoFieldHamiltonian L κ b J h φ = μ • φ ↔
      (chargedMatrix (L := L) κ b J + h • ∑ e, linkZMatrix e).map ((↑) : ℝ → ℂ) *ᵥ linkFun φ =
        (-μ) • linkFun φ := by
  have h1 : linkFun (μ • φ) = μ • linkFun φ := funext fun g ↦ by
    rw [linkFun, map_smul]
    rfl
  rw [← linkFun_injective.eq_iff, linkFun_twoFieldHamiltonian, h1, neg_smul, neg_eq_iff_eq_neg]

/-! ### The traces at `h = 0` -/

/-- The partition functions of the four Ising models at a long time `T` are at most
`exp (T Λ + C l² e^{-c T})`, `Λ` the largest eigenvalue with periodic boundary conditions. -/
theorem exists_twistedTrace_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ (C c : ℝ) (M : ℕ), 0 ≤ C ∧ 0 < c ∧ ∀ (l : ℕ) [NeZero l], M ≤ l → ∀ (T : ℕ) [NeZero T],
      M ≤ T → ∀ Λ : ℝ, IsGreatest (Set.range
        (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a (-(2 * β))).eigenvalues) Λ →
          ∀ s : Fin 2 → ℤˣ, twistedTrace (l := l) (torusSign s) a (-(2 * β)) T ≤
            Real.exp (l ^ 2 * (C * Real.exp (-(c * T))) + T * Λ) := by
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨M, R, hpow⟩ := exists_twistedTrace_pow_le ha hβ h
  obtain ⟨C, c, hC, hc, htime⟩ := exists_decay_time ha hb (D := 2 * (R + 2)) (by omega)
  refine ⟨C, c, max (M + 1) (R + 2), hC, hc, fun l _ hl T _ hT Λ hΛ s ↦
    (twistedTrace_le _ ha hb T).trans ?_⟩
  simp only [max_le_iff] at hl hT
  rw [twistedTrace_eq_sum]
  refine sum_exp_le_of_pow_le (Nat.cast_nonneg T) (fun i ↦ hΛ.2 ⟨i, rfl⟩) fun q hq ↦ ?_
  have : NeZero q := ⟨hq.ne'⟩
  have h1 := hpow l hl.1 T hT.2 q
  rw [twistedTrace_eq_sum, twistedTrace_eq_sum] at h1
  push_cast at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htime T) (sq_nonneg _))
    (Nat.cast_nonneg q)

/-- **The traces without the second field**: `4 e^{-u E₀}` up to a small relative error, at the
times `L`, `2 L`, `3 L`. -/
theorem exists_trace_estimate {a β J : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion a β) : ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
      L₀ ≤ L → ∃ Λ : ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |∑ i, Real.exp (k * L * ((isHermitian_chargedMatrix (L := L) a (-(2 * β)) J).eigenvalues i
          - Λ)) - (4 : ℕ)| ≤ 4 * (Real.exp (A * L ^ 3 * Real.exp (-(c * L))) - 1) := by
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨C₁, c₁, M, hC₁, hc₁, hup⟩ := exists_twistedTrace_le ha hβ h
  obtain ⟨C₂, c₂, g, hc₂, hg, L₁, hlev⟩ := hasTopologicalOrder_of_criterion ha hβ h
  set b := -(2 * β) with hbdef
  set c := min (2 * J) (min c₁ c₂) with hc
  have hc0 : 0 < c := lt_min (by linarith) (lt_min hc₁ hc₂)
  refine ⟨1 + C₁ + 3 * |C₂|, c, by positivity, hc0, max L₁ M, fun L _ hL ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨E₀, E, ψ, hli, hE1, hψ, hlow⟩ := hlev L hL.1
  have hE₀ : IsLowestEnergy L a b E₀ := by
    refine ⟨⟨ψ 1, (hψ 1).1, hli.ne_zero 1, ?_⟩, fun φ hφ hφ0 μ hμ ↦ ?_⟩
    · rw [(hψ 1).2.1, hE1]
    · obtain ⟨x, hx, hE, -⟩ := hlow φ hφ hφ0 μ hμ
      exact ⟨x, hx, hE⟩
  have hΛ := isGreatest_of_isLowestEnergy ha hb hE₀
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans hL1
  refine ⟨-E₀ + J * L ^ 2, fun k hk1 hk3 ↦ ?_⟩
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk3' : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  set x := (isHermitian_chargedMatrix (L := L) a b J).eigenvalues with hx
  set w := Real.exp (-(c * L)) with hw
  have hw0 : 0 < w := Real.exp_pos _
  set η := (1 + C₁ + 3 * |C₂|) * L ^ 3 * w with hη
  have hdec : ∀ d : ℝ, c ≤ d → ∀ y : ℝ, (L : ℝ) ≤ y → Real.exp (-(d * y)) ≤ w := fun d hd y hy ↦
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul hd hy hL0 (hc0.le.trans hd)))
  have hkL : (L : ℝ) ≤ k * L := le_mul_of_one_le_left hL0 hk1'
  have hL23 : (L : ℝ) ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  -- from above
  have hupper : ∑ i, Real.exp (k * L * (x i - (-E₀ + J * L ^ 2))) ≤ 4 * Real.exp η := by
    have hkL0 : (0 : ℝ) ≤ k * L := by positivity
    have h1 := trace_chargedMatrix_le (L := L) ha hJ.le hkL0 (b := b)
    rw [(isHermitian_chargedMatrix (L := L) a b J).trace_exp_smul] at h1
    have hne : NeZero (k * L) := ⟨by
      have := NeZero.one_le (n := L)
      positivity⟩
    have h2 : ∑ s : ℤˣ × ℤˣ, twistedTrace (torusSign (l := L) ![s.2, s.1]) a b (k * L) ≤
        4 * Real.exp (L ^ 2 * (C₁ * w) + k * L * (-E₀ - b * L ^ 2)) := by
      have h3 : ∀ s : ℤˣ × ℤˣ, twistedTrace (torusSign (l := L) ![s.2, s.1]) a b (k * L) ≤
          Real.exp (L ^ 2 * (C₁ * w) + k * L * (-E₀ - b * L ^ 2)) := fun s ↦ by
        have h4 := hup L hL.2 (k * L) (hL.2.trans (Nat.le_mul_of_pos_left L hk1)) _ hΛ ![s.2, s.1]
        push_cast at h4
        refine h4.trans (Real.exp_le_exp.2 (add_le_add ?_ le_rfl))
        have h5 := hdec c₁ ((min_le_right _ _).trans (min_le_left _ _)) _ hkL
        gcongr
      refine (sum_le_sum fun s _ ↦ h3 s).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_units_int, nsmul_eq_mul]
      norm_num
    have h3 : (1 + Real.exp (-(2 * (k * L) * J))) ^ L ^ 2 ≤ Real.exp (L ^ 2 * w) := by
      have h4 := hdec (2 * J) (min_le_left _ _) _ hkL
      have h5 : 1 + Real.exp (-(2 * (k * L) * J)) ≤ Real.exp w := by
        have h6 := Real.add_one_le_exp w
        rw [show 2 * (k * L) * J = 2 * J * (k * L) by ring]
        linarith
      refine (pow_le_pow_left₀ (by positivity) h5 _).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      push_cast
      rfl
    have h4 : ∑ i, Real.exp (k * L * (x i - (-E₀ + J * L ^ 2))) =
        Real.exp (-(k * L * (-E₀ + J * L ^ 2))) * ∑ i, Real.exp (k * L * x i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      ring
    have h5 : ∑ i, Real.exp (k * L * x i) ≤ Real.exp (L ^ 2 * w) *
        Real.exp (k * L * ((b + J) * L ^ 2)) *
          (4 * Real.exp (L ^ 2 * (C₁ * w) + k * L * (-E₀ - b * L ^ 2))) :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) h2
        (sum_nonneg fun s _ ↦ by rw [twistedTrace_eq_sum]; exact sum_nonneg fun _ _ ↦
          (Real.exp_pos _).le) (by positivity))
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans ?_
    have h6 : Real.exp (-(k * L * (-E₀ + J * L ^ 2))) * (Real.exp (L ^ 2 * w) *
        Real.exp (k * L * ((b + J) * L ^ 2)) *
          (4 * Real.exp (L ^ 2 * (C₁ * w) + k * L * (-E₀ - b * L ^ 2)))) =
        4 * Real.exp ((1 + C₁) * L ^ 2 * w) := by
      have h7 : (1 + C₁) * L ^ 2 * w = -(k * L * (-E₀ + J * L ^ 2)) + (L ^ 2 * w +
          k * L * ((b + J) * L ^ 2) + (L ^ 2 * (C₁ * w) + k * L * (-E₀ - b * L ^ 2))) := by ring
      have h8 : ∀ p q r s : ℝ, Real.exp p * (Real.exp q * Real.exp r * (4 * Real.exp s)) =
          4 * Real.exp (p + (q + r + s)) := fun p q r s ↦ by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [h7, h8]
    rw [h6]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [hη]
    have : 1 + C₁ ≤ 1 + C₁ + 3 * |C₂| := by linarith [abs_nonneg C₂]
    gcongr
  -- from below
  have hlower : 4 * Real.exp (-η) ≤ ∑ i, Real.exp (k * L * (x i - (-E₀ + J * L ^ 2))) := by
    set t := -E₀ + J * L ^ 2 - |C₂| * L * w with ht
    have hstar : ∀ s v, starOperator L v (ψ s) = ψ s := fun s v ↦
      (GaugeSystem.mem_physical_iff _ _).1 (hψ s).1 _
    have h1 : ∀ s, (chargedMatrix (L := L) a b J).map ((↑) : ℝ → ℂ) *ᵥ linkFun (ψ s) =
        ((-E s + J * L ^ 2 : ℝ) : ℂ) • linkFun (ψ s) := fun s ↦ by
      have h2 := (twoFieldHamiltonian_iff a b J 0 (ψ s) ((E s - J * L ^ 2 : ℝ) : ℂ)).1 (by
        rw [twoFieldHamiltonian, Complex.ofReal_zero, LinearMap.sub_apply, LinearMap.smul_apply,
          zero_smul, sub_zero, toricCodeFieldHamiltonian, LinearMap.sub_apply,
          (hψ s).2.1, LinearMap.smul_apply,
          LinearMap.sum_apply]
        simp only [hstar, sum_const, card_univ, Fintype.card_prod, ZMod.card]
        push_cast
        module)
      rw [zero_smul, add_zero] at h2
      rw [h2]
      push_cast
      congr 1
      ring
    have h2 : LinearIndependent ℂ fun s ↦ linkFun (ψ s) :=
      hli.map' { toFun := linkFun
                 map_add' := fun φ φ' ↦ funext fun g ↦ by rw [linkFun, map_add]; rfl
                 map_smul' := fun z φ ↦ funext fun g ↦ by rw [linkFun, map_smul]; rfl }
        (LinearMap.ker_eq_bot.2 linkFun_injective)
    have h3 := (isHermitian_chargedMatrix (L := L) a b J).card_le_card_filter h2 h1 (t := t)
      fun s ↦ by
        have h4 := (hψ s).2.2.2.2
        have h5 : C₂ * L * Real.exp (-(c₂ * L)) ≤ |C₂| * L * w := by
          have h6 := hdec c₂ ((min_le_right _ _).trans (min_le_right _ _)) _ le_rfl
          have h7 := le_abs_self C₂
          exact mul_le_mul (mul_le_mul_of_nonneg_right h7 hL0) h6 (Real.exp_pos _).le
            (by positivity)
        rw [ht]
        linarith
    rw [Fintype.card_prod, Fintype.card_units_int] at h3
    have h4 : ∀ i ∈ univ.filter fun i ↦ t ≤ x i,
        Real.exp (-η) ≤ Real.exp (k * L * (x i - (-E₀ + J * L ^ 2))) := fun i hi ↦ by
      have h5 : t ≤ x i := (mem_filter.1 hi).2
      refine Real.exp_le_exp.2 ?_
      have h6 : k * L * (-(|C₂| * L * w)) ≤ k * L * (x i - (-E₀ + J * L ^ 2)) :=
        mul_le_mul_of_nonneg_left (by rw [ht] at h5; linarith) (by positivity)
      have h7 : k * L * (|C₂| * L * w) ≤ η := by
        calc k * L * (|C₂| * L * w) ≤ 3 * L * (|C₂| * L * w) := by gcongr
          _ = 3 * |C₂| * L ^ 2 * w := by ring
          _ ≤ (1 + C₁ + 3 * |C₂|) * L ^ 3 * w := by
            have : 3 * |C₂| ≤ 1 + C₁ + 3 * |C₂| := by linarith
            gcongr
      linarith
    have h5 : (4 : ℝ) ≤ (univ.filter fun i ↦ t ≤ x i).card := by exact_mod_cast h3
    calc 4 * Real.exp (-η) ≤ (univ.filter fun i ↦ t ≤ x i).card * Real.exp (-η) := by gcongr
      _ = ∑ _i ∈ univ.filter fun i ↦ t ≤ x i, Real.exp (-η) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ univ.filter fun i ↦ t ≤ x i, Real.exp (k * L * (x i - (-E₀ + J * L ^ 2))) :=
        sum_le_sum h4
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have h2 : 2 ≤ Real.exp η + Real.exp (-η) := by
    linarith [Real.add_one_le_exp η, Real.add_one_le_exp (-η)]
  rw [abs_le]
  push_cast
  constructor <;> linarith

/-! ### Four levels with the second field -/

/-- A power times a decaying exponential is below any small constant, with half of the rate. -/
theorem exists_pow_mul_exp_le (A : ℝ) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) : ∃ L₀ : ℕ, ∀ L : ℕ,
    L₀ ≤ L → A * L ^ 3 * Real.exp (-(c * L)) ≤ ν * Real.exp (-(c / 2 * L)) := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop 3 (half_pos hc)).bound
    (c := ν / (|A| + 1)) (by positivity)
  obtain ⟨L₀, h2⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h1)
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have h3 := h2 L hL
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at h3
  have h4 : Real.exp (-(c * L)) = Real.exp (-(c / 2 * L)) * Real.exp (-(c / 2 * L)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : Real.exp (c / 2 * L) * Real.exp (-(c / 2 * L)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h6 : A * L ^ 3 * Real.exp (-(c / 2 * L)) ≤ ν := by
    calc A * L ^ 3 * Real.exp (-(c / 2 * L))
        ≤ (|A| + 1) * L ^ 3 * Real.exp (-(c / 2 * L)) := by
          have : A ≤ |A| + 1 := by linarith [le_abs_self A]
          gcongr
      _ ≤ (|A| + 1) * (ν / (|A| + 1) * Real.exp (c / 2 * L)) * Real.exp (-(c / 2 * L)) := by gcongr
      _ = ((|A| + 1) * (ν / (|A| + 1))) * (Real.exp (c / 2 * L) * Real.exp (-(c / 2 * L))) := by
          ring
      _ = ν := by rw [h5, mul_one, mul_div_cancel₀ _ (by positivity)]
  rw [h4, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le

/-- The mean of `Σ_e Z_e` in the state `e^{-uH_s}` is the sum of the means of the `Z_e`. -/
theorem perturbedMean_sum_linkZMatrix (κ b J u s : ℝ) :
    perturbedMean (chargedMatrix (L := L) κ b J) (∑ e, linkZMatrix e) u s =
      ∑ e : (ZMod L × ZMod L) × Bool, linkMean κ b J u s e := by
  simp only [perturbedMean, linkMean]
  rw [← sum_div, Matrix.sum_mul, trace_sum]

variable (L) in
/-- The matrix of `-H` with the second field `s`. -/
def fieldMatrix (κ b J s : ℝ) : Matrix 𝒞 𝒞 ℝ :=
  chargedMatrix κ b J + s • ∑ e, linkZMatrix e

theorem isHermitian_fieldMatrix (κ b J s : ℝ) : (fieldMatrix L κ b J s).IsHermitian :=
  isHermitian_perturbed (isHermitian_chargedMatrix κ b J) isHermitian_sum_linkZMatrix s

/-- **Four levels of the matrix, if the mean of `Z_e` depends little on the length of the time**,
with the same constants for all fields in `[0, h₀]`. The numbers `e^{L x_i - Λ}` for the eigenvalues
`x_i` of `-H` are at least `1/2` for the four levels, and the sum of their squares is at most `5`.
-/
theorem exists_matrixLevels_of_timeStability {a β J h₀ : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (hJ : 0 < J) (hh₀ : 0 ≤ h₀) (hcrit : HasFiniteCriterion a β)
    (hstab : HasTimeStability a (-(2 * β)) J h₀) :
    ∃ c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ h ∈ Set.Icc 0 h₀,
      ∃ (Λ : ℝ) (S : Finset ((ZMod L × ZMod L) × Bool → ℤˣ)), S.card = 4 ∧
        (∀ i ∈ S, |-(isHermitian_fieldMatrix (L := L) a (-(2 * β)) J h).eigenvalues i -
            -Λ / L| ≤ Real.exp (-(c * L)) ∧ 1 / 2 ≤ Real.exp
              (L * (isHermitian_fieldMatrix (L := L) a (-(2 * β)) J h).eigenvalues i - Λ)) ∧
        (∀ i ∉ S, -Λ / L + g ≤
          -(isHermitian_fieldMatrix (L := L) a (-(2 * β)) J h).eigenvalues i) ∧
        ∑ i, Real.exp (L * (isHermitian_fieldMatrix (L := L) a (-(2 * β)) J h).eigenvalues i -
          Λ) ^ 2 ≤ 5 := by
  obtain ⟨A₁, c₁, hA₁, hc₁, L₁, hest⟩ := exists_trace_estimate ha hβ hJ hcrit
  obtain ⟨C₂, c₂, hc₂, L₂, hst⟩ := hstab
  set b := -(2 * β) with hbdef
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  set A := A₁ + 6 * h₀ * |C₂| with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨L₃, hsmall⟩ := exists_pow_mul_exp_le A hc0 (ν := 1 / 8000) (by norm_num)
  refine ⟨c / 4, c / 4, by linarith, by linarith, max L₁ (max L₂ L₃),
    fun L _ hL h ⟨hh, hhh₀⟩ ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hL2, hL3⟩ := hL
  obtain ⟨Λ, hΛ⟩ := hest L hL1
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans hLone
  have hLpos : (0 : ℝ) < L := by linarith
  set η := A * L ^ 3 * Real.exp (-(c * L)) with hη
  have hη0 : 0 ≤ η := by positivity
  set q := Real.exp (-(c / 4 * L)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ c / 4 * L := by positivity
    linarith)
  have hqq : Real.exp (-(c / 2 * L)) = q ^ 2 := by
    rw [hq, sq, ← Real.exp_add]
    congr 1
    ring
  have hηq : η ≤ 1 / 8000 * q ^ 2 := hqq ▸ hsmall L hL3
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1
  -- the two errors
  set δ := 4 * (Real.exp η - 1) with hδ
  set ε := 2 * L ^ 2 * (|C₂| * Real.exp (-(c₂ * L))) with hε
  have hε0 : 0 ≤ ε := by positivity
  have h0 : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |∑ i, Real.exp (k * L * ((isHermitian_chargedMatrix (L := L) a b J).eigenvalues i - Λ)) -
        (4 : ℕ)| ≤ δ := fun k hk1 hk3 ↦ by
    refine (hΛ k hk1 hk3).trans ?_
    have h1 : A₁ * L ^ 3 * Real.exp (-(c₁ * L)) ≤ η := by
      have h2 : A₁ ≤ A := by
        have : 0 ≤ 6 * h₀ * |C₂| := by positivity
        linarith
      have h3 : c ≤ c₁ := min_le_left _ _
      rw [hη]
      gcongr
    have h2 := Real.exp_le_exp.2 h1
    linarith
  have h1 : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ s ∈ Set.Icc 0 h,
      |perturbedMean (chargedMatrix (L := L) a b J) (∑ e, linkZMatrix e) (k * L) s -
        perturbedMean (chargedMatrix (L := L) a b J) (∑ e, linkZMatrix e) L s| ≤ ε :=
    fun k hk1 hk3 s hs ↦ by
      rw [perturbedMean_sum_linkZMatrix, perturbedMean_sum_linkZMatrix, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun _ ↦ |C₂| * Real.exp (-(c₂ * L))) fun e _ ↦
        (hst L hL2 s ⟨hs.1, hs.2.trans hhh₀⟩ k hk1 hk3 e).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool,
        nsmul_eq_mul, hε]
      push_cast
      ring
  have hεη : 3 * L * h * ε ≤ η := by
    have h2 : 6 * h * |C₂| ≤ A := by
      have : h * |C₂| ≤ h₀ * |C₂| := mul_le_mul_of_nonneg_right hhh₀ (abs_nonneg _)
      linarith
    have h3 : c ≤ c₂ := min_le_right _ _
    calc 3 * L * h * ε = 6 * h * |C₂| * L ^ 3 * Real.exp (-(c₂ * L)) := by rw [hε]; ring
      _ ≤ η := by rw [hη]; gcongr
  have hδ' : δ + (((4 : ℕ) : ℝ) + δ) * (Real.exp (3 * L * h * ε) - 1) ≤ 1 / 400 * q ^ 2 := by
    have h2 : Real.exp (3 * L * h * ε) ≤ Real.exp η := Real.exp_le_exp.2 hεη
    have h3 : 1 ≤ Real.exp η := Real.one_le_exp hη0
    have h4 : Real.exp η ≤ 1 + 2 * η := by
      have h5 : η ≤ 1 := by linarith
      have h6 := Real.abs_exp_sub_one_le (x := η) (by rwa [abs_of_nonneg hη0])
      rw [abs_of_nonneg hη0] at h6
      linarith [(abs_le.1 h6).2]
    have h5 : (((4 : ℕ) : ℝ) + δ) * (Real.exp (3 * L * h * ε) - 1) ≤ (4 + δ) * (2 * η) := by
      push_cast
      refine mul_le_mul_of_nonneg_left (by linarith) (by rw [hδ]; linarith)
    have h6 : δ ≤ 8 * η := by rw [hδ]; linarith
    have h7 : δ ≤ 1 := by linarith
    have h8 : (4 + δ) * (2 * η) ≤ 5 * (2 * η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine (add_le_add h6 (h5.trans h8)).trans ?_
    linarith
  obtain ⟨Λ', S, hcard, hnear, hfar, hpow⟩ := exists_levels_of_mean
    (isHermitian_chargedMatrix a b J) isHermitian_sum_linkZMatrix hL0 hh hε0 h0 h1 hδ' (by linarith)
  set x := (isHermitian_fieldMatrix (L := L) a b J h).eigenvalues with hx
  replace hnear : ∀ i ∈ S, (1 - Real.exp (L * x i - Λ')) ^ 2 ≤ 8 * (1 / 400 * q ^ 2) := hnear
  replace hfar : ∀ i ∉ S, Real.exp (L * x i - Λ') ≤ 16 * (1 / 400 * q ^ 2) := hfar
  replace hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |∑ i, Real.exp (L * x i - Λ') ^ k - (4 : ℕ)| ≤ 1 / 400 * q ^ 2 := hpow
  -- the energies
  have hnear' : ∀ i ∈ S, |-x i - -Λ' / L| ≤ q := fun i hi ↦ by
    have h2 : |1 - Real.exp (L * x i - Λ')| ≤ q / 2 := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h3 := hnear i hi
      nlinarith [sq_nonneg q]
    have h3 := SpaceTime.abs_le_of_abs_one_sub_exp (by linarith) h2
    have h4 : -x i - -Λ' / L = -(L * x i - Λ') / L := by field_simp; ring
    rw [h4, abs_div, abs_neg, abs_of_pos hLpos, div_le_iff₀ hLpos]
    nlinarith
  have hfar' : ∀ i ∉ S, -Λ' / L + c / 4 ≤ -x i := fun i hi ↦ by
    have h2 : Real.exp (L * x i - Λ') ≤ Real.exp (-(c / 4 * L)) := by
      refine (hfar i hi).trans ?_
      rw [← hq]
      nlinarith
    have h3 := Real.exp_le_exp.1 h2
    have h4 : -Λ' / L + c / 4 = (-Λ' + c / 4 * L) / L := by field_simp
    rw [h4, div_le_iff₀ hLpos]
    linarith
  refine ⟨Λ', S, hcard, fun i hi ↦ ⟨hnear' i hi, ?_⟩, hfar', ?_⟩
  · have h2 : |1 - Real.exp (L * x i - Λ')| ≤ q / 2 := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h3 := hnear i hi
      nlinarith [sq_nonneg q]
    have h3 := (abs_le.1 h2).2
    linarith
  · have h2 := (abs_le.1 (hpow 2 (by norm_num) (by norm_num))).2
    push_cast at h2
    have h3 : 1 / 400 * q ^ 2 ≤ 1 := by linarith
    linarith

/-! ### The states of the levels -/

/-- The coefficients of a state in the basis of the configurations of the links. -/
def linkFunHom : 𝓗 →ₗ[ℂ] 𝒞 → ℂ where
  toFun := linkFun
  map_add' φ φ' := funext fun g ↦ by rw [linkFun, map_add]; rfl
  map_smul' z φ := funext fun g ↦ by rw [linkFun, map_smul]; rfl

/-- The states of the eigenfunctions. -/
theorem exists_eigenstates (κ b J h : ℝ) : ∃ Ψ : 𝒞 → 𝓗, ∀ i,
    linkFun (Ψ i) = (isHermitian_fieldMatrix κ b J h).complexEigenfunction i := by
  choose Ψ hΨ using fun i ↦ linkFun_surjective (V := ZMod L × ZMod L)
    ((isHermitian_fieldMatrix (L := L) κ b J h).complexEigenfunction i)
  exact ⟨Ψ, hΨ⟩

/-- An eigenstate that is not a combination of the eigenstates in `S` has the energy of one outside
of `S`. -/
theorem mem_span_or_le {κ b J h : ℝ} {Ψ : 𝒞 → 𝓗}
    (hΨ : ∀ i, linkFun (Ψ i) = (isHermitian_fieldMatrix κ b J h).complexEigenfunction i)
    {S : Finset 𝒞} {x₀ : ℝ}
    (hfar : ∀ i ∉ S, x₀ ≤ -(isHermitian_fieldMatrix (L := L) κ b J h).eigenvalues i)
    {ι : Type*} (σ : ι ≃ S) {φ : 𝓗} (hφ : φ ≠ 0) {μ : ℂ}
    (hμ : twoFieldHamiltonian L κ b J h φ = μ • φ) :
    ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (Set.range fun j ↦ Ψ (σ j)) ∨ x₀ ≤ x) := by
  set hMh := isHermitian_fieldMatrix (L := L) κ b J h with hMhdef
  set x := hMh.eigenvalues with hx
  rw [twoFieldHamiltonian_iff] at hμ
  have hφ0 : linkFun φ ≠ 0 := fun h2 ↦
    hφ (linkFun_injective (h2.trans (map_zero linkFunHom).symm))
  obtain ⟨i, hi⟩ : ∃ i, hMh.coefficient (linkFun φ) i ≠ 0 := by
    by_contra! h2
    exact hφ0 (funext fun U ↦ by rw [hMh.eq_sum_coefficient (linkFun φ) U]; simp [h2])
  have h2 := hMh.eigenvalue_eq_of_coefficient_ne_zero hμ hi
  have h3 : μ = ((-x i : ℝ) : ℂ) := by
    push_cast
    rw [← h2, neg_neg]
  refine ⟨-x i, h3, ?_⟩
  by_cases hall : ∀ j ∉ S, hMh.coefficient (linkFun φ) j = 0
  · left
    have h4 := hMh.mem_span_of_coefficient hall
    have h5 : (Set.range fun i : S ↦ hMh.complexEigenfunction i) =
        linkFunHom '' Set.range fun j ↦ Ψ (σ j) := by
      rw [← Set.range_comp]
      have h6 : (linkFunHom ∘ fun j ↦ Ψ (σ j)) =
          (fun i : S ↦ hMh.complexEigenfunction i) ∘ σ := funext fun j ↦ hΨ _
      rw [h6, σ.surjective.range_comp]
    rw [h5, Submodule.span_image] at h4
    obtain ⟨φ', h7, h8⟩ := h4
    rwa [← linkFun_injective h8]
  · right
    push Not at hall
    obtain ⟨j, hj, h4⟩ := hall
    have h5 := hMh.eigenvalue_eq_of_coefficient_ne_zero hμ h4
    have h6 : x i = x j := by exact_mod_cast h2.symm.trans h5
    rw [h6]
    exact hfar j hj

/-- An eigenfunction of the matrix gives an eigenstate of the Hamiltonian. -/
theorem twoFieldHamiltonian_eigenstate {κ b J h : ℝ} {Ψ : 𝒞 → 𝓗}
    (hΨ : ∀ i, linkFun (Ψ i) = (isHermitian_fieldMatrix κ b J h).complexEigenfunction i) (i : 𝒞) :
    twoFieldHamiltonian L κ b J h (Ψ i) =
      ((-(isHermitian_fieldMatrix (L := L) κ b J h).eigenvalues i : ℝ) : ℂ) • Ψ i := by
  rw [twoFieldHamiltonian_iff, hΨ]
  refine ((isHermitian_fieldMatrix κ b J h).mulVec_complexEigenfunction _).trans ?_
  push_cast
  rw [neg_neg]

/-- The eigenstates are linearly independent. -/
theorem linearIndependent_eigenstates {κ b J h : ℝ} {Ψ : 𝒞 → 𝓗}
    (hΨ : ∀ i, linkFun (Ψ i) = (isHermitian_fieldMatrix κ b J h).complexEigenfunction i) :
    LinearIndependent ℂ Ψ := by
  refine LinearIndependent.of_comp linkFunHom ?_
  have h2 : linkFunHom ∘ Ψ = (isHermitian_fieldMatrix (L := L) κ b J h).complexEigenfunction :=
    funext hΨ
  rw [h2]
  exact (isHermitian_fieldMatrix κ b J h).linearIndependent_complexEigenfunction

/-- **Four levels and a gap with a second field, if the mean of `Z_e` depends little on the length
of the time**, with the same constants for all fields in `[0, h₀]`. The hypothesis
`LGT.Z2.HasTimeStability` is not proved here. -/
theorem exists_hasFourLevels_of_timeStability {a β J h₀ : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (hJ : 0 < J) (hh₀ : 0 ≤ h₀) (hcrit : HasFiniteCriterion a β)
    (hstab : HasTimeStability a (-(2 * β)) J h₀) :
    ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ h ∈ Set.Icc 0 h₀,
      HasFourLevels L a (-(2 * β)) J h C c g := by
  obtain ⟨c, g, hc, hg, L₀, H⟩ :=
    exists_matrixLevels_of_timeStability ha hβ hJ hh₀ hcrit hstab
  refine ⟨1, c, g, hc, hg, L₀, fun L _ hL h hh ↦ ?_⟩
  obtain ⟨Λ, S, hcard, hnear, hfar, -⟩ := H L hL h hh
  obtain ⟨Ψ, hΨ⟩ := exists_eigenstates (L := L) a (-(2 * β)) J h
  let σ : Fin 4 ≃ S := (S.equivFinOfCardEq hcard).symm
  refine ⟨-Λ / L,
    fun j ↦ -(isHermitian_fieldMatrix (L := L) a (-(2 * β)) J h).eigenvalues (σ j),
    fun j ↦ Ψ (σ j), ?_, fun j ↦ ⟨twoFieldHamiltonian_eigenstate hΨ _, ?_⟩,
    fun φ hφ μ hμ ↦ mem_span_or_le hΨ hfar σ hφ hμ⟩
  · exact (linearIndependent_eigenstates hΨ).comp _ (Subtype.val_injective.comp σ.injective)
  · rw [one_mul]
    exact (hnear _ (σ j).property).1

/-- The same for one value of the second field. -/
theorem hasTwoFieldOrder_of_timeStability {a β J h : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (hJ : 0 < J)
    (hh : 0 ≤ h) (hcrit : HasFiniteCriterion a β) (hstab : HasTimeStability a (-(2 * β)) J h) :
    HasTwoFieldOrder a (-(2 * β)) J h := by
  obtain ⟨C, c, g, hc, hg, L₀, H⟩ := exists_hasFourLevels_of_timeStability ha hβ hJ hh hcrit hstab
  exact ⟨C, c, g, hc, hg, L₀, fun L _ hL ↦ H L hL h ⟨hh, le_rfl⟩⟩

/-- **The second field up to the critical point, conditionally.** `l` is the critical value of the
`ℤ₂` gauge theory. The hypothesis `LGT.Z2.HasTimeStability` is not proved here; the theorem
without it is `LGT.Z2.exists_uniformTwoFieldOrder`. -/
theorem exists_twoFieldOrder_of_timeStability : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J h : ℝ, 0 < J → 0 ≤ h → HasTimeStability a (2 * |β|) J h →
        HasTwoFieldOrder a (2 * |β|) J h) := by
  obtain ⟨l, hl, h⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, fun h1 J h₂ hJ hh hstab ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((h ha hβ).2.1 h2).2) ha hβ h1
  rw [abs_of_neg hβ, mul_neg] at hstab ⊢
  exact hasTwoFieldOrder_of_timeStability ha.le hβ hJ hh hcrit hstab

end LGT.Z2

end
