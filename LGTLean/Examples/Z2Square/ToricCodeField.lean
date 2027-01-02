/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.TopologicalOrder

/-!
# The toric code in a field up to the critical point

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v` on the space of all states of the links of the `L × L`
torus, `κ, b, J > 0`, `A_v` the gauge transformation by `-1` at the vertex `v`
(`LGT.Z2.starOperator`), for `L ≥ 2` the product of the `X_e` of the four links at `v`: the toric
code in a field along one axis.

**Topological order on the full space** (`LGT.Z2.HasToricCodeOrder`): four linearly independent
eigenvectors with energies that are exponentially close to the lowest one, and a gap above them that
is uniform in `L`, for all states and not only for the gauge-invariant ones.

* `LGT.Z2.hasToricCodeOrder_of` — this holds for every `J > 0` if the gauge theory has topological
  order (`LGT.Z2.HasTopologicalOrder`).
* `LGT.Z2.exists_toricCodeOrder` — there is `l > 0` such that it holds for all `κ < l b / 2` and
  `J > 0`; `l` is the critical value of the `ℤ₂` gauge theory.

*Proof.* The `A_v` commute with `H`. In the basis of the configurations the matrix of
`κ Σ_e (1 - X_e) - b Σ_p W_p` is nonpositive outside the diagonal, so it has a gauge-invariant state
with the lowest energy (`Matrix.IsHermitian.exists_invariant_top`). Hence its energy with any
charges is at least that without charges, and `- J Σ_v A_v` is at least `2 J` higher with charges.

**Scope.** The field is along the axis of the electric term only; with a field along a second axis
the charges move and the argument does not apply. For weak fields along all axes the stability is a
theorem of arXiv:1001.0344. See `docs/conjectures/toric_code_critical_point.md`.

## Main definitions

* `LGT.Z2.starOperator`, `LGT.Z2.toricCodeFieldHamiltonian`, `LGT.Z2.HasToricCodeOrder`.
* `LGT.Z2.configMatrix`, `LGT.Z2.chargePart` — the matrix of the gauge theory on all states, and
  the component of a state with given charges.

## Main results

* `LGT.Z2.exists_physical_le` — charges do not lower the energy.
* `LGT.Z2.hasToricCodeOrder_of`, `LGT.Z2.exists_toricCodeOrder`.
-/

open LGT.GroupElement (sgn)
open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising

variable {L : ℕ} [NeZero L]

/-- The states of the links. -/
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

variable (L) in
/-- The operator `A_v` of the toric code: the gauge transformation by `-1` at the vertex `v`. -/
def starOperator (v : ZMod L × ZMod L) : Module.End ℂ 𝓗 :=
  ((system (L := L)).gauge (Pi.mulSingle v (-1)) : Module.End ℂ 𝓗)

variable (L) in
/-- **The toric code in a field**, `κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v`. -/
def toricCodeFieldHamiltonian (κ b J : ℂ) : Module.End ℂ 𝓗 :=
  (couplings (L := L) κ b).interaction.hamiltonian - J • ∑ v, starOperator L v

/-- **Topological order on the space of all states**: for all large `L` four linearly independent
eigenvectors with `A_v = 1`, one for each pair of values of the 't Hooft loops, with energies in
`[E₀, E₀ + C L e^{-c L}]`, `E₀` the lowest energy, and all eigenvectors with an energy below
`E₀ + g` are combinations of them. -/
def HasToricCodeOrder (κ b J : ℝ) : Prop :=
  ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ (E₀ : ℝ) (E : ℤˣ × ℤˣ → ℝ)
      (ψ : ℤˣ × ℤˣ → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
      LinearIndependent ℂ ψ ∧ E 1 = E₀ ∧
      (∀ s, (∀ v, starOperator L v (ψ s) = ψ s) ∧
        toricCodeFieldHamiltonian L κ b J (ψ s) = (E s : ℂ) • ψ s ∧
        (∀ w, tHooftLoop L w (ψ s) = ((sectorSign s w : ℤ) : ℂ) • ψ s) ∧
        E₀ ≤ E s ∧ E s ≤ E₀ + C * L * Real.exp (-(c * L))) ∧
      ∀ φ, φ ≠ 0 → ∀ μ : ℂ, toricCodeFieldHamiltonian L κ b J φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ E₀ ≤ x ∧ (x < E₀ + g → φ ∈ Submodule.span ℂ (Set.range ψ))

/-! ### The matrix on all states -/

/-- The matrix of `-κ Σ_e (1 - X_e) + b Σ_p W_p` in the basis of the configurations. -/
def configMatrix (κ b : ℝ) : Matrix ((ZMod L × ZMod L) × Bool → ℤˣ)
    ((ZMod L × ZMod L) × Bool → ℤˣ) ℝ :=
  .of fun g g' ↦ (∑ e, if g' = g * Pi.mulSingle e (-1) then κ else 0) +
    if g' = g then b * ∑ v, ((plaquetteSign g v : ℤ) : ℝ) -
      κ * Fintype.card ((ZMod L × ZMod L) × Bool) else 0

theorem isHermitian_configMatrix (κ b : ℝ) : (configMatrix (L := L) κ b).IsHermitian := by
  refine Matrix.IsHermitian.ext fun g g' ↦ ?_
  rw [star_trivial]
  simp only [configMatrix, Matrix.of_apply]
  have h1 : ∀ e, g = g' * Pi.mulSingle e (-1) ↔ g' = g * Pi.mulSingle e (-1) := fun e ↦ by
    constructor <;> rintro rfl <;> rw [mul_assoc, mul_self_config, mul_one]
  simp only [h1]
  by_cases h : g = g'
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- For `κ ≥ 0` the entries of the matrix outside the diagonal are nonnegative. -/
theorem configMatrix_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (b : ℝ) (g g' : (ZMod L × ZMod L) × Bool → ℤˣ)
    (h : g ≠ g') : 0 ≤ configMatrix κ b g g' := by
  rw [configMatrix, Matrix.of_apply, ite_eq_right (Ne.symm h), add_zero]
  exact sum_nonneg fun e _ ↦ by split_ifs <;> [exact hκ; exact le_rfl]

/-- The gauge transformations as permutations of the configurations. -/
def gaugePermHom : (ZMod L × ZMod L → ℤˣ) →*
    Equiv.Perm ((ZMod L × ZMod L) × Bool → ℤˣ) where
  toFun k :=
    { toFun := gaugeAct (Λ := squareTorus L) k
      invFun := gaugeAct (Λ := squareTorus L) k⁻¹
      left_inv := fun g ↦ by rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
      right_inv := fun g ↦ by rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one] }
  map_one' := Equiv.ext fun g ↦ gaugeAct_one g
  map_mul' k k' := Equiv.ext fun g ↦ (gaugeAct_gaugeAct k k' g).symm

theorem gaugeAct_mul (k : ZMod L × ZMod L → ℤˣ) (g g' : (ZMod L × ZMod L) × Bool → ℤˣ) :
    gaugeAct (Λ := squareTorus L) k (g * g') = gaugeAct (Λ := squareTorus L) k g * g' := by
  funext e
  simp only [gaugeAct, Pi.mul_apply]
  rw [← mul_assoc (k _), mul_right_comm]

/-- The matrix is invariant under gauge transformations of both indices. -/
theorem configMatrix_gauge (κ b : ℝ) (k : ZMod L × ZMod L → ℤˣ)
    (g g' : (ZMod L × ZMod L) × Bool → ℤˣ) :
    configMatrix κ b (gaugePermHom k g) (gaugePermHom k g') = configMatrix κ b g g' := by
  have h0 : ∀ g, gaugePermHom k g = gaugeAct (Λ := squareTorus L) k g := fun _ ↦ rfl
  have hinj : ∀ g g', gaugeAct (Λ := squareTorus L) k g = gaugeAct (Λ := squareTorus L) k g' ↔
      g = g' := fun g g' ↦ (gaugePermHom (L := L) k).injective.eq_iff
  simp only [configMatrix, Matrix.of_apply, h0, ← gaugeAct_mul, hinj, plaquetteSign_gaugeAct]

/-- The coefficients of the image under the Hamiltonian. -/
theorem repr_hamiltonian (κ b : ℝ) (φ : 𝓗) (m : ZMod L × ZMod L → Unit)
    (g : (ZMod L × ZMod L) × Bool → ℤˣ) :
    (configBasis _ _).repr ((couplings (L := L) κ b).interaction.hamiltonian φ) (m, g) =
      -((configMatrix κ b).map ((↑) : ℝ → ℂ)).mulVec
        (fun g ↦ (configBasis _ _).repr φ (m, g)) g := by
  have h1 : ∀ e, (configBasis _ _).repr ((latticeSystem (squareTorus L)).linkEmb e flip φ) (m, g) =
      (configBasis _ _).repr φ (m, g * Pi.mulSingle e (-1)) := fun e ↦ by
    rw [← flipOp_mulSingle, configBasis_repr_flipOp]
  have h2 : ∀ p, (configBasis _ _).repr
      ((latticeSystem (squareTorus L)).wilsonLoop (squarePlaquette p) φ) (m, g) =
        ((plaquetteSign g p : ℤ) : ℂ) * (configBasis _ _).repr φ (m, g) := fun p ↦ by
    have h3 := (configBasis _ _).repr_apply_eq_mul_of_apply_eq_smul
      ((latticeSystem (squareTorus L)).wilsonLoop (squareTorusPlaquettes L p).2)
      (fun q ↦ ((((squareTorusPlaquettes L p).2.holonomy q.2 : ℤˣ) : ℤ) : ℂ))
      (fun q ↦ by
        rw [tensorBasisBasis_apply]
        exact wilsonLoop_tensorBasis' _ (squareTorusPlaquettes L p).2 q.2) φ (m, g)
    refine h3.trans ?_
    rw [← fluxMap_torus]
    rfl
  rw [hamiltonian_eq]
  simp only [electricHamiltonian, magneticHamiltonian, electric_eq, map_sub, map_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, one_apply_eq_self, map_sum,
    map_smul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, h1, h2, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, configMatrix, Matrix.of_apply]
  push_cast
  simp only [add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul, apply_ite Complex.ofReal,
    Complex.ofReal_zero]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  push_cast
  rw [← mul_sum, ← sum_mul]
  ring

/-- **The energy with charges is at least that without charges.** -/
theorem exists_physical_le {κ : ℝ} (hκ : 0 ≤ κ) (b : ℝ) {φ : 𝓗} (hφ : φ ≠ 0) {μ : ℂ}
    (h : (couplings (L := L) κ b).interaction.hamiltonian φ = μ • φ) :
    ∃ (x y : ℝ) (φ' : 𝓗), μ = x ∧ y ≤ x ∧ φ' ≠ 0 ∧ φ' ∈ (system (L := L)).physical ∧
      (couplings (L := L) κ b).interaction.hamiltonian φ' = (y : ℂ) • φ' := by
  have hM := isHermitian_configMatrix (L := L) κ b
  set m₀ : ZMod L × ZMod L → Unit := fun _ ↦ () with hm₀
  set F : ((ZMod L × ZMod L) × Bool → ℤˣ) → ℂ := fun g ↦ (configBasis _ _).repr φ (m₀, g) with hF
  have hF0 : F ≠ 0 := fun h1 ↦ hφ ((configBasis _ _).ext_elem fun q ↦ by
    rw [map_zero, Finsupp.zero_apply]
    exact congrFun h1 q.2)
  have h1 : ((configMatrix κ b).map ((↑) : ℝ → ℂ)).mulVec F = (-μ) • F := funext fun g ↦ by
    have h2 := repr_hamiltonian κ b φ m₀ g
    rw [h, map_smul, Finsupp.smul_apply] at h2
    rw [Pi.smul_apply, neg_smul]
    exact (neg_eq_iff_eq_neg.2 h2).symm
  obtain ⟨i, hi, -⟩ := hM.eq_eigenvalue_of_complex hF0 h1
  obtain ⟨w, i₁, hw0, hwk, hi₁, hw⟩ := hM.exists_invariant_top (configMatrix_nonneg hκ b)
    (gaugePermHom (L := L)) (configMatrix_gauge κ b)
  set φ' : 𝓗 := (configBasis _ _).equivFun.symm fun q ↦ (w q.2 : ℂ) with hφ'
  have hr : ∀ q, (configBasis _ _).repr φ' q = (w q.2 : ℂ) := fun q ↦ by
    rw [hφ', configBasis_repr_equivFun_symm]
  refine ⟨-hM.eigenvalues i, -hM.eigenvalues i₁, φ', ?_, neg_le_neg (hi₁ i), fun h2 ↦ ?_, ?_, ?_⟩
  · push_cast
    rw [← hi, neg_neg]
  · refine hw0 (funext fun g ↦ ?_)
    have h3 := hr (m₀, g)
    rw [h2, map_zero, Finsupp.zero_apply] at h3
    exact (Complex.ofReal_eq_zero.1 h3.symm)
  · rw [GaugeSystem.mem_physical_iff, GroupElement.gauge_invariant_iff]
    intro k q
    rw [hr, hr]
    exact congrArg _ (hwk k q.2)
  · refine (configBasis _ _).ext_elem fun q ↦ ?_
    have h3 := repr_hamiltonian κ b φ' q.1 q.2
    have h4 : (fun g ↦ (configBasis _ _).repr φ' (q.1, g)) = fun g ↦ (w g : ℂ) :=
      funext fun g ↦ hr (q.1, g)
    rw [h4] at h3
    have h5 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun hw q.2)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h5
    push_cast at h5
    refine h3.trans ?_
    rw [map_smul, Finsupp.smul_apply, hr, Matrix.mulVec, dotProduct]
    simp only [Matrix.map_apply]
    rw [h5, smul_eq_mul]
    push_cast
    ring

/-! ### The charges -/

/-- The sign of a gauge transformation at one vertex. -/
theorem spinCharacter_mulSingle (U : (Fin 2 → ZMod L) → Multiplicative (ZMod 2))
    (p : ZMod L × ZMod L) :
    spinCharacter U (Pi.mulSingle p (-1)) = signEquiv (U (vertexEquiv L p)) := by
  rw [spinCharacter, prod_eq_single p]
  · rw [Pi.mulSingle_eq_same]
    generalize U (vertexEquiv L p) = g
    revert g
    unfold spinPairing
    decide
  · intro q _ hq
    rw [Pi.mulSingle_eq_of_ne hq, spinPairing, ite_self]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- The component of a state with the charges `U`, times the number of gauge transformations. -/
def chargePart (U : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)) : Module.End ℂ 𝓗 :=
  ∑ k : ZMod L × ZMod L → ℤˣ, ((spinCharacter U k : ℤ) : ℂ) •
    ((system (L := L)).gauge k : Module.End ℂ 𝓗)

/-- The components of a state for all charge configurations add up to the state times the number
of gauge transformations. -/
theorem sum_chargePart (φ : 𝓗) :
    ∑ U, chargePart U φ = (2 : ℂ) ^ Fintype.card (ZMod L × ZMod L) • φ := by
  simp only [chargePart, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [sum_comm]
  simp only [← sum_smul, sum_spinCharacter, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  rw [map_one]
  rfl

/-- The map to the component with charges `U` commutes with every gauge-invariant operator. -/
theorem commute_chargePart (U : (Fin 2 → ZMod L) → Multiplicative (ZMod 2))
    {A : Module.End ℂ 𝓗} (hA : ∀ k, Commute ((system (L := L)).gauge k : Module.End ℂ 𝓗) A) :
    Commute (chargePart U) A :=
  Commute.sum_left _ _ _ fun k _ ↦ (hA k).smul_left _

/-- On the component with charges `U` the operator `A_v` is the sign of `U` at `v`. -/
theorem starOperator_chargePart (U : (Fin 2 → ZMod L) → Multiplicative (ZMod 2))
    (v : ZMod L × ZMod L) (φ : 𝓗) : starOperator L v (chargePart U φ) =
      ((sgn (U (vertexEquiv L v)) : ℝ) : ℂ) • chargePart U φ := by
  simp only [chargePart, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft (Pi.mulSingle v (-1) : ZMod L × ZMod L → ℤˣ))
    fun k ↦ ((sgn (U (vertexEquiv L v)) : ℝ) : ℂ) • ((spinCharacter U k : ℤ) : ℂ) •
      ((system (L := L)).gauge k : Module.End ℂ 𝓗) φ]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Equiv.coe_mulLeft, spinCharacter_mul, spinCharacter_mulSingle, map_mul, smul_smul]
  have h1 : ((sgn (U (vertexEquiv L v)) : ℝ) : ℂ) *
      (((signEquiv (U (vertexEquiv L v)) * spinCharacter U k : ℤˣ) : ℤ) : ℂ) =
        ((spinCharacter U k : ℤ) : ℂ) := by
    rw [sgn]
    push_cast
    rw [← mul_assoc]
    have h2 : (((signEquiv (U (vertexEquiv L v)) : ℤˣ) : ℤ) : ℂ) *
        (((signEquiv (U (vertexEquiv L v)) : ℤˣ) : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (signEquiv (U (vertexEquiv L v))) with h | h <;> simp [h]
    rw [h2, one_mul]
  rw [h1]
  rfl

/-- The component without charges is gauge invariant. -/
theorem chargePart_one_mem (φ : 𝓗) : chargePart 1 φ ∈ (system (L := L)).physical := by
  have h1 : chargePart (L := L) 1 φ = gaugeSum (squareTorus L) φ := by
    simp only [chargePart, gaugeSum, LinearMap.sum_apply, LinearMap.smul_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    have h2 : spinCharacter (1 : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)) k = 1 :=
      prod_eq_one fun p _ ↦ ite_eq_left rfl
    rw [h2]
    simp
  rw [h1]
  exact gaugeSum_mem_physical (squareTorus L) φ

/-- The sum of the signs of the charges. -/
def chargeSum (U : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)) : ℝ :=
  ∑ v : ZMod L × ZMod L, sgn (U (vertexEquiv L v))

/-- The sum of the signs of the charges is at most `L²`, and at most `L² - 2` if there is a
charge. -/
theorem chargeSum_le (U : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)) :
    chargeSum U ≤ L ^ 2 ∧ (U ≠ 1 → chargeSum U ≤ L ^ 2 - 2) := by
  have hle : ∀ g, sgn g ≤ 1 := fun g ↦ by rcases GroupElement.sgn_eq g with h | h <;> linarith
  have hcard : ∑ _v : ZMod L × ZMod L, (1 : ℝ) = L ^ 2 := by
    rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨(sum_le_sum fun v _ ↦ hle _).trans_eq hcard, fun hU ↦ ?_⟩
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hU
  obtain ⟨v, rfl⟩ := (vertexEquiv L).surjective q
  have h1 : sgn (U (vertexEquiv L v)) = -1 := by
    have h2 : ∀ g : Multiplicative (ZMod 2), g ≠ 1 → signEquiv g = -1 := by decide
    rw [sgn, h2 _ hq]
    norm_num
  have h2 : chargeSum U + 2 ≤ ∑ _v : ZMod L × ZMod L, (1 : ℝ) := by
    rw [chargeSum, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), h1]
    linarith [sum_le_sum (s := univ.erase v) fun w _ ↦ hle (U (vertexEquiv L w))]
  linarith

/-- An eigenvector of the toric code in a field gives eigenvectors of the gauge theory with
charges. -/
theorem hamiltonian_chargePart {κ b J : ℝ} {φ : 𝓗} {μ : ℂ}
    (h : toricCodeFieldHamiltonian L κ b J φ = μ • φ)
    (U : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)) :
    (couplings (L := L) κ b).interaction.hamiltonian (chargePart U φ) =
      (μ + ((J * chargeSum U : ℝ) : ℂ)) • chargePart U φ := by
  have hg : ∀ k k' : ZMod L × ZMod L → ℤˣ, Commute ((system (L := L)).gauge k : Module.End ℂ 𝓗)
      ((system (L := L)).gauge k' : Module.End ℂ 𝓗) := fun k k' ↦ by
    change _ * _ = _ * _
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, mul_comm]
  have h1 : Commute (chargePart U) (toricCodeFieldHamiltonian L κ b J) :=
    commute_chargePart U fun k ↦ (commute_gauge_hamiltonian κ b k).sub_right
      ((Commute.sum_right _ _ _ fun v _ ↦ hg k _).smul_right _)
  have h2 := LinearMap.congr_fun h1.eq φ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h, map_smul, toricCodeFieldHamiltonian,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply] at h2
  simp only [starOperator_chargePart, ← sum_smul] at h2
  rw [eq_sub_iff_add_eq] at h2
  rw [← h2, add_smul, chargeSum, smul_smul]
  push_cast
  rfl

/-! ### Topological order on the full space -/

/-- **From the gauge theory to the space of all states.** -/
theorem hasToricCodeOrder_of {κ b J : ℝ} (hκ : 0 ≤ κ) (hJ : 0 < J)
    (h : HasTopologicalOrder κ b) : HasToricCodeOrder κ b J := by
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := h
  refine ⟨C, c, min g (2 * J), hc, lt_min hg (by linarith), L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E₀, E, ψ, hli, hE1, hψ, hlow⟩ := h L hL
  have hstar : ∀ s v, starOperator L v (ψ s) = ψ s := fun s v ↦
    (GaugeSystem.mem_physical_iff _ _).1 (hψ s).1 _
  refine ⟨E₀ - J * L ^ 2, fun s ↦ E s - J * L ^ 2, ψ, hli,
    congrArg (· - J * (L : ℝ) ^ 2) hE1, fun s ↦ ⟨hstar s, ?_,
    (hψ s).2.2.1, by linarith [(hψ s).2.2.2.1], by linarith [(hψ s).2.2.2.2]⟩, fun φ hφ μ hμ ↦ ?_⟩
  · rw [toricCodeFieldHamiltonian, LinearMap.sub_apply, (hψ s).2.1, LinearMap.smul_apply,
      LinearMap.sum_apply]
    simp only [hstar, sum_const, card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    module
  · -- the energy in every sector of the charges
    have hsec : ∀ U, chargePart U φ ≠ 0 → ∃ x : ℝ, μ + ((J * chargeSum U : ℝ) : ℂ) = x ∧
        E₀ ≤ x := fun U hU ↦ by
      obtain ⟨x, y, φ', hx, hyx, hφ'0, hφ'p, hφ'⟩ :=
        exists_physical_le hκ b hU (hamiltonian_chargePart hμ U)
      obtain ⟨x', hx', h1, -⟩ := hlow φ' hφ'p hφ'0 y hφ'
      have h2 : y = x' := by exact_mod_cast hx'
      exact ⟨x, hx, by linarith⟩
    have hsum := sum_chargePart φ
    have h2V : (2 : ℂ) ^ Fintype.card (ZMod L × ZMod L) ≠ 0 := by positivity
    obtain ⟨U, hU⟩ : ∃ U, chargePart U φ ≠ 0 := by
      by_contra! h1
      rw [sum_eq_zero fun U _ ↦ h1 U] at hsum
      exact (smul_ne_zero h2V hφ) hsum.symm
    obtain ⟨x, hx, hEx⟩ := hsec U hU
    have hμx : μ = ((x - J * chargeSum U : ℝ) : ℂ) := by
      push_cast at hx ⊢
      rw [← hx]
      ring
    refine ⟨x - J * chargeSum U, hμx, ?_, fun hlt ↦ ?_⟩
    · have := mul_le_mul_of_nonneg_left (chargeSum_le U).1 hJ.le
      linarith
    · -- low energies are without charges
      have hzero : ∀ U', U' ≠ 1 → chargePart U' φ = 0 := fun U' hU' ↦ by
        by_contra hne
        obtain ⟨x', hx', hEx'⟩ := hsec U' hne
        have h1 : x - J * chargeSum U + J * chargeSum U' = x' := by
          rw [hμx] at hx'
          exact_mod_cast hx'
        have h2 := mul_le_mul_of_nonneg_left ((chargeSum_le U').2 hU') hJ.le
        have h3 := min_le_right g (2 * J)
        linarith
      rw [sum_eq_single 1 (fun U' _ hU' ↦ hzero U' hU') fun h ↦ (h (mem_univ _)).elim] at hsum
      have hφp : φ ∈ (system (L := L)).physical := by
        have h1 := Submodule.smul_mem _ ((2 : ℂ) ^ Fintype.card (ZMod L × ZMod L))⁻¹
          (chargePart_one_mem φ)
        rwa [hsum, inv_smul_smul₀ h2V] at h1
      have h1 := hamiltonian_chargePart hμ 1
      rw [hsum, map_smul, smul_comm] at h1
      have h2 := smul_right_injective _ h2V h1
      obtain ⟨x', hx', -, h3⟩ := hlow φ hφp hφ _ h2
      refine h3 ?_
      have h4 : chargeSum (1 : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)) = L ^ 2 := by
        have h5 : sgn 1 = 1 := by simp [sgn, signEquiv]
        simp only [chargeSum, Pi.one_apply, h5, sum_const, card_univ, Fintype.card_prod, ZMod.card,
          nsmul_eq_mul]
        push_cast
        ring
      have h5 : x - J * chargeSum U + J * L ^ 2 = x' := by
        rw [hμx, h4] at hx'
        exact_mod_cast hx'
      have h6 := min_le_left g (2 * J)
      linarith

/-- **The toric code in a field along one axis has topological order up to the critical point** `l`
of the `ℤ₂` gauge theory: four exponentially close levels and a gap that is uniform in `L`, on the
space of all states, for all `0 < a < l |β|` and `J > 0` with `b = 2 |β|`. In this range the energy
of two static charges of the gauge theory is bounded, for `a > l |β|` they are confined, so `l` is
unique. -/
theorem exists_toricCodeOrder : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (a < l * |β| → HasBoundedEnergy a β ∧ ∀ J : ℝ, 0 < J → HasToricCodeOrder a (2 * |β|) J) ∧
      (l * |β| < a → HasLinearEnergyLimit a β) := by
  obtain ⟨l, hl, h⟩ := exists_sharp_topologicalOrder
  exact ⟨l, hl, fun ha hβ ↦ ⟨fun h1 ↦ ⟨((h ha hβ).1 h1).2, fun _ hJ ↦
    hasToricCodeOrder_of ha.le hJ ((h ha hβ).1 h1).1⟩, (h ha hβ).2⟩⟩

end LGT.Z2

end
