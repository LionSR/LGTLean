/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeDuality

/-!
# The energies of the `ℤ₂` gauge theory from the dual spins

`H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)`, `a ≥ 0`, `β ≤ 0`, with the Gauss law, on a finite
lattice of any dimension, and the same with static charges at `x ≠ y`. Let `Z*_n(h, k)` be the
partition functions of the dual spins (`LGTLean/Examples/IsingGaugeDuality.lean`) at the inverse
temperature `β₀` with `n + 1` time steps, `h` a set of links and `k` one of plaquettes with reversed
signs.

* If `Z*_n(γ, 0) ≥ r Z*_n(0, 0)` for infinitely many `n`, for one set `γ` of links with the boundary
  `{x, y}`, then `2^{|E| + 2|P|} Z_{xy} ≥ r Z` (`LGT.GroupElement.le_sum_exp_pair`).
* If `Z*_n(h, k) ≤ r Z*_n(0, 0)` for infinitely many `n` and all `h, k` with `∂h = {x, y}`, then
  `Z_{xy} ≤ 2^{|E| + 2|P|} r Z` (`LGT.GroupElement.sum_exp_pair_le`).
* The factor does not depend on `β₀`. If the first bound holds with `r = e^{-C β₀}` for arbitrarily
  large `β₀`, then `E_{xy} - E₀ ≤ C` for the lowest energies
  (`LGT.GroupElement.sub_le_of_frequently`), and the same for the second bound and
  `E_{xy} - E₀ ≥ C` (`LGT.GroupElement.le_sub_of_frequently`).

It is enough to have the bounds for infinitely many `n`, since the limits `n → ∞` exist.
-/

open Matrix Finset Filter
open scoped TensorProduct Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

open Ising

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  [DecidableEq P] {Λ : Lattice V E} {A : P → Finset E}

/-! ### The dual partition functions with reversed signs -/

theorem dualSum_zero (A : P → Finset E) (n : ℕ)
    (t : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ℝ) :
    dualSum A n t 0 0 = ∑ σ, coupledWeight (dualSets A n) (dualCoupling t) σ := by
  have h1 : (fun x ↦ sgnR (dualSign n (0 : E → ZMod 2) (0 : P → ZMod 2) x) * dualCoupling t x) =
      dualCoupling t := by
    funext x
    have h2 : dualSign n (0 : E → ZMod 2) (0 : P → ZMod 2) x = 1 := by
      rcases x with q | q <;> simp [dualSign, signTwo]
    rw [h2]
    simp [sgnR]
  rw [dualSum, h1]

theorem dualCoupling_nonneg {I : Type*} {t : I → ℝ} (ht : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)
    (x : I) : 0 ≤ dualCoupling t x :=
  div_nonneg (sub_nonneg.2 (ht1 x)) (by linarith [ht x])

theorem dualCoupling_le_one {I : Type*} {t : I → ℝ} (ht : ∀ x, 0 ≤ t x) (x : I) :
    dualCoupling t x ≤ 1 := by
  have := ht x
  rw [dualCoupling, div_le_one (by linarith)]
  linarith

theorem dualSum_zero_pos {n : ℕ} {t : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ℝ}
    (ht : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1) : 0 < dualSum A n t 0 0 := by
  rw [dualSum_zero]
  exact sum_coupledWeight_pos (dualCoupling_nonneg ht ht1) (dualCoupling_le_one ht)

theorem dualSum_le_dualSum_zero {n : ℕ} {t : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ℝ}
    (ht : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1) (h : E → ZMod 2) (k : P → ZMod 2) :
    dualSum A n t h k ≤ dualSum A n t 0 0 := by
  rw [dualSum_zero]
  exact sum_signed_coupledWeight_le (dualCoupling_nonneg ht ht1) _

theorem sum_sum_le {f : (E → ZMod 2) → (P → ZMod 2) → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (p : (E → ZMod 2) → Prop) [DecidablePred p] (hf : ∀ h, p h → ∀ k, f h k ≤ r) :
    ∑ h with p h, ∑ k, f h k ≤ 2 ^ (Fintype.card E + Fintype.card P) * r := by
  have h1 : ∑ h with p h, ∑ k, f h k ≤ ∑ h : E → ZMod 2, ∑ _k : P → ZMod 2, r :=
    (sum_le_sum fun h hh ↦ sum_le_sum fun k _ ↦ hf h (mem_filter.1 hh).2 k).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sum_nonneg fun _ _ ↦ hr)
  refine h1.trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-! ### The partition functions of the gauge theory -/

/-- The couplings of the approximation with `n + 1` time steps at the inverse temperature `β₀`. -/
def stepCouplings (E P : Type*) (n : ℕ) (β₀ a β : ℝ) :
    (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ℝ :=
  pathCouplings E P n (((n + 1 : ℕ) : ℝ)⁻¹ * (β₀ * a)) (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * -(β₀ * β)))

theorem tanh_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Real.tanh r :=
  Real.tanh_zero.symm.le.trans (tanh_mono hr)

theorem stepCouplings_nonneg {β₀ a β : ℝ} (hβ : β₀ * β ≤ 0) (n : ℕ)
    (x : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1))) : 0 ≤ stepCouplings E P n β₀ a β x := by
  rcases x with q | q
  · exact (Real.exp_pos _).le
  · exact tanh_nonneg (mul_nonneg (by positivity) (by linarith))

theorem stepCouplings_le_one {β₀ a β : ℝ} (ha : 0 ≤ β₀ * a) (_hβ : β₀ * β ≤ 0) (n : ℕ)
    (x : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1))) : stepCouplings E P n β₀ a β x ≤ 1 := by
  rcases x with q | q
  · refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg zero_le_two (mul_nonneg ?_ ha)))
    positivity
  · exact (Real.tanh_lt_one _).le

/-- The two charges as a function on the vertices. -/
def pairCharge (x y : V) : V → ZMod 2 := Pi.single x 1 + Pi.single y 1

section Energies

variable {plaq : P → Σ x : V, Λ.Path x x} {a β β₀ : ℝ} {x y : V}
  {J₀ J : Type*} [Fintype J₀] [Fintype J]
  {φ₀ : J₀ → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ}
  {φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
    (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω : J → ℝ}

/-- The two partition functions are limits of sums over chains, with common positive factors. -/
theorem exists_tendsto_chainSum (hA : ∀ p, ∀ U : E → ℤ₂, sgn ((plaq p).2.holonomy U) =
      Ising.spin (A p) fun e ↦ signEquiv (U e)) (hxy : x ≠ y)
    (h₀ : IsFixedEigenbasis (groupBasis (YangMills.noMatterBasis V))
      (gaugeHom Λ (YangMills.noMatter V (cyclicCharge 2)))
      (ksHamiltonian Λ (YangMills.noMatter V (cyclicCharge 2))
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ₀ ω₀)
    (h : IsFixedEigenbasis
      (groupBasis fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index Unit))
      (gaugeHom Λ (YangMills.quarkPair (cyclicCharge 2) x y))
      (ksHamiltonian Λ (YangMills.quarkPair (cyclicCharge 2) x y)
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ ω) (β₀ : ℝ) :
    ∃ K : ℕ → ℝ, (∀ n, 0 < K n) ∧
      Tendsto (fun n ↦ K n * chainSum (pathSets Λ A n) (stepCouplings E P n β₀ a β)
        (chargeChain n 0)) atTop (𝓝 (∑ i, Real.exp (-(β₀ * ω₀ i)))) ∧
      Tendsto (fun n ↦ K n * chainSum (pathSets Λ A n) (stepCouplings E P n β₀ a β)
        (chargeChain n (pairCharge x y))) atTop (𝓝 (∑ j, Real.exp (-(β₀ * ω j)))) := by
  set K₁ : ℕ → ℝ := fun n ↦ ((1 / 2) ^ (n + 1)) ^ Fintype.card E *
    Real.cosh (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * -(β₀ * β))) ^ Fintype.card (P × Fin (n + 1)) with hK₁
  have hK₁0 : ∀ n, 0 < K₁ n := fun n ↦
    mul_pos (by positivity) (pow_pos (Real.cosh_pos _) _)
  have hc : 0 < (Fintype.card (V → ℤ₂) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hlim : ∀ (f : (V → ℤ₂) → ℝ), Tendsto (fun n ↦ (∑ g : V → ℤ₂, (f g : ℂ) *
      GroupFold.trotterTrace Λ.src Λ.dst (ClassHeat.laplace (cyclicWeight 2)) (β₀ * a)
        (loopEnergy A (-(β₀ * β))) n g fun _ ↦ 1).re) atTop (𝓝 (∑ g : V → ℤ₂, (f g : ℂ) *
          GroupFold.twisted Λ.src Λ.dst (ClassHeat.laplace (cyclicWeight 2)) (β₀ * a)
            (loopEnergy A (-(β₀ * β))) g).re) := fun f ↦ by
    refine (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ fun g _ ↦ ?_)
    refine Tendsto.const_mul _ ?_
    have h1 := GroupFold.tendsto_trotter_trace Λ.src Λ.dst (ClassHeat.laplace (cyclicWeight 2))
      (β₀ * a) (loopEnergy A (-(β₀ * β))) g fun _ ↦ 1
    rwa [Matrix.diagonal_one, Matrix.one_mul] at h1
  refine ⟨fun n ↦ (Fintype.card (V → ℤ₂) : ℝ)⁻¹ * (K₁ n *
    Fintype.card (V ⊕ (E × Fin (n + 1)) → ℤˣ)), fun n ↦ mul_pos hc (mul_pos (hK₁0 n)
      (Nat.cast_pos.2 Fintype.card_pos)), ?_, ?_⟩
  · rw [sum_exp_ksHamiltonian_two hA h₀]
    refine ((hlim fun _ ↦ 1).const_mul _).congr fun n ↦ ?_
    rw [sum_mul_trotterTrace_two A (β₀ * a) (-(β₀ * β)) n (F := fun _ ↦ 1) (f := fun _ ↦ 1)
      fun _ _ ↦ rfl, Complex.ofReal_re]
    have h1 := sum_coupledWeight_eq_chainSum (pathSets Λ A n) (stepCouplings E P n β₀ a β)
    have h2 : chargeChain (E := E) n (0 : V → ZMod 2) = 0 := by
      funext w
      rcases w with v | q <;> rfl
    simp only [one_mul]
    rw [h2, mul_assoc (_⁻¹) (K₁ n * _) _, mul_assoc (K₁ n) _ _, ← h1]
    rfl
  · rw [sum_exp_ksHamiltonian_pair_two hA hxy h]
    refine ((hlim fun g ↦ sgn (g x) * sgn (g y)).const_mul _).congr fun n ↦ ?_
    rw [sum_mul_trotterTrace_two A (β₀ * a) (-(β₀ * β)) n
      (F := chi (chargeChain n (pairCharge x y))) (f := fun g ↦ sgn (g x) * sgn (g y))
      fun g ω ↦ ?_, Complex.ofReal_re, mul_assoc (_⁻¹) (K₁ n * _) _,
      mul_assoc (K₁ n) _ _, ← sum_chi_mul_coupledWeight]
    · rfl
    · have h2 : chargeChain (E := E) n (pairCharge x y) =
          Pi.single (.inl x) 1 + Pi.single (.inl y) 1 := by
        funext w
        rcases w with v | q <;> simp [chargeChain, pairCharge, Pi.single_apply]
      rw [h2, chi_add, chi_single, chi_single]
      rfl

/-- **A lower bound for the partition function with charges** from one of the dual ones, if it holds
for infinitely many numbers of time steps. -/
theorem le_sum_exp_pair (hA : ∀ p, ∀ U : E → ℤ₂, sgn ((plaq p).2.holonomy U) =
      Ising.spin (A p) fun e ↦ signEquiv (U e))
    (hcl : ∀ p, linkBoundary Λ (fun e ↦ incidence A e p) = 0) (hxy : x ≠ y)
    (h₀ : IsFixedEigenbasis (groupBasis (YangMills.noMatterBasis V))
      (gaugeHom Λ (YangMills.noMatter V (cyclicCharge 2)))
      (ksHamiltonian Λ (YangMills.noMatter V (cyclicCharge 2))
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ₀ ω₀)
    (h : IsFixedEigenbasis
      (groupBasis fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index Unit))
      (gaugeHom Λ (YangMills.quarkPair (cyclicCharge 2) x y))
      (ksHamiltonian Λ (YangMills.quarkPair (cyclicCharge 2) x y)
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ ω) (ha : 0 ≤ β₀ * a) (hβ : β₀ * β ≤ 0)
    {γ : E → ZMod 2} (hγ : linkBoundary Λ γ = pairCharge x y) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∃ᶠ n in atTop, r * dualSum A n (stepCouplings E P n β₀ a β) 0 0 ≤
      dualSum A n (stepCouplings E P n β₀ a β) γ 0) :
    r * ∑ i, Real.exp (-(β₀ * ω₀ i)) ≤
      2 ^ (Fintype.card E + 2 * Fintype.card P) * ∑ j, Real.exp (-(β₀ * ω j)) := by
  obtain ⟨K, hK, h1, h2⟩ := exists_tendsto_chainSum hA hxy h₀ h β₀
  refine le_of_tendsto_of_tendsto_of_frequently (h1.const_mul r) (h2.const_mul _)
    (hle.mono fun n hn ↦ ?_)
  have ht := stepCouplings_nonneg (E := E) (P := P) (a := a) hβ n
  have h3 := pathSum_le (Λ := Λ) (A := A) ht 0
  have h4 := dualSum_le hcl ht γ
  rw [hγ] at h4
  have hF := dualFactor_pos ht
  have hD := dualSum_zero_pos (A := A) ht (stepCouplings_le_one ha hβ n)
  have h5 := sum_sum_le hD.le (fun h ↦ linkBoundary Λ h = 0)
    fun h _ k ↦ dualSum_le_dualSum_zero (A := A) ht (stepCouplings_le_one ha hβ n) h k
  have h6 := h3.trans (mul_le_mul_of_nonneg_left h5 hF.le)
  have h7 := mul_le_mul_of_nonneg_left hn hF.le
  have e1 : (2 : ℝ) ^ (Fintype.card E + 2 * Fintype.card P) =
      2 ^ (Fintype.card E + Fintype.card P) * 2 ^ Fintype.card P := by
    rw [← pow_add]
    congr 1
    ring
  have h8 : r * chainSum (pathSets Λ A n) (stepCouplings E P n β₀ a β) (chargeChain n 0) ≤
      2 ^ (Fintype.card E + 2 * Fintype.card P) *
        chainSum (pathSets Λ A n) (stepCouplings E P n β₀ a β)
          (chargeChain n (pairCharge x y)) := by
    refine (mul_le_mul_of_nonneg_left h6 hr).trans ?_
    calc _ = 2 ^ (Fintype.card E + Fintype.card P) * (dualFactor (stepCouplings E P n β₀ a β) *
          (r * dualSum A n (stepCouplings E P n β₀ a β) 0 0)) := by ring
      _ ≤ 2 ^ (Fintype.card E + Fintype.card P) * (2 ^ Fintype.card P *
          chainSum (pathSets Λ A n) (stepCouplings E P n β₀ a β)
            (chargeChain n (pairCharge x y))) :=
        mul_le_mul_of_nonneg_left (h7.trans h4) (by positivity)
      _ = _ := by rw [e1]; ring
  have h9 := mul_le_mul_of_nonneg_left h8 (hK n).le
  linarith

/-- **An upper bound for the partition function with charges** from the dual ones, if it holds for
infinitely many numbers of time steps. -/
theorem sum_exp_pair_le (hA : ∀ p, ∀ U : E → ℤ₂, sgn ((plaq p).2.holonomy U) =
      Ising.spin (A p) fun e ↦ signEquiv (U e))
    (hcl : ∀ p, linkBoundary Λ (fun e ↦ incidence A e p) = 0) (hxy : x ≠ y)
    (h₀ : IsFixedEigenbasis (groupBasis (YangMills.noMatterBasis V))
      (gaugeHom Λ (YangMills.noMatter V (cyclicCharge 2)))
      (ksHamiltonian Λ (YangMills.noMatter V (cyclicCharge 2))
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ₀ ω₀)
    (h : IsFixedEigenbasis
      (groupBasis fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index Unit))
      (gaugeHom Λ (YangMills.quarkPair (cyclicCharge 2) x y))
      (ksHamiltonian Λ (YangMills.quarkPair (cyclicCharge 2) x y)
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ ω) (ha : 0 ≤ β₀ * a) (hβ : β₀ * β ≤ 0)
    {r : ℝ} (hr : 0 ≤ r)
    (hle : ∃ᶠ n in atTop, ∀ h, linkBoundary Λ h = pairCharge x y → ∀ k,
      dualSum A n (stepCouplings E P n β₀ a β) h k ≤
        r * dualSum A n (stepCouplings E P n β₀ a β) 0 0) :
    ∑ j, Real.exp (-(β₀ * ω j)) ≤
      2 ^ (Fintype.card E + 2 * Fintype.card P) * (r * ∑ i, Real.exp (-(β₀ * ω₀ i))) := by
  obtain ⟨K, hK, h1, h2⟩ := exists_tendsto_chainSum hA hxy h₀ h β₀
  refine le_of_tendsto_of_tendsto_of_frequently h2 ((h1.const_mul r).const_mul _)
    (hle.mono fun n hn ↦ ?_)
  have ht := stepCouplings_nonneg (E := E) (P := P) (a := a) hβ n
  have h3 := pathSum_le (Λ := Λ) (A := A) ht (pairCharge x y)
  have h4 := dualSum_le hcl ht 0
  have h0 : linkBoundary Λ 0 = 0 := by simp [linkBoundary]
  rw [h0] at h4
  have hF := dualFactor_pos ht
  have hD := dualSum_zero_pos (A := A) ht (stepCouplings_le_one ha hβ n)
  have h5 := sum_sum_le (mul_nonneg hr hD.le) (fun h ↦ linkBoundary Λ h = pairCharge x y) hn
  have h6 := h3.trans (mul_le_mul_of_nonneg_left h5 hF.le)
  have e1 : (2 : ℝ) ^ (Fintype.card E + 2 * Fintype.card P) =
      2 ^ (Fintype.card E + Fintype.card P) * 2 ^ Fintype.card P := by
    rw [← pow_add]
    congr 1
    ring
  have h8 : chainSum (pathSets Λ A n) (stepCouplings E P n β₀ a β)
      (chargeChain n (pairCharge x y)) ≤ 2 ^ (Fintype.card E + 2 * Fintype.card P) *
        (r * chainSum (pathSets Λ A n) (stepCouplings E P n β₀ a β) (chargeChain n 0)) := by
    refine h6.trans ?_
    calc _ = 2 ^ (Fintype.card E + Fintype.card P) * (r *
          (dualFactor (stepCouplings E P n β₀ a β) *
            dualSum A n (stepCouplings E P n β₀ a β) 0 0)) := by ring
      _ ≤ 2 ^ (Fintype.card E + Fintype.card P) * (r * (2 ^ Fintype.card P *
          chainSum (pathSets Λ A n) (stepCouplings E P n β₀ a β) (chargeChain n 0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hr) (by positivity)
      _ = _ := by rw [e1]; ring
  have h9 := mul_le_mul_of_nonneg_left h8 (hK n).le
  linarith

end Energies

/-! ### The lowest energies -/

section Lowest

variable {J₀ J : Type*} [Fintype J₀] [Fintype J] {ω₀ : J₀ → ℝ} {ω : J → ℝ} {E₀ E₁ C M : ℝ}

/-- `Σ_i e^{-T ω₀_i} ≤ M e^{CT} Σ_j e^{-T ω_j}` for arbitrarily large `T` gives `E₁ ≤ E₀ + C` for
the lowest energies `E₀` of `ω₀` and `E₁` of `ω`. -/
theorem sub_le_of_frequently (h₀ : IsLeast (Set.range ω₀) E₀) (h : IsLeast (Set.range ω) E₁)
    (hM : 0 < M) (hle : ∃ᶠ T : ℝ in atTop, Real.exp (-(C * T)) * ∑ i, Real.exp (-(T * ω₀ i)) ≤
      M * ∑ j, Real.exp (-(T * ω j))) : E₁ - E₀ ≤ C := by
  obtain ⟨⟨i₀, rfl⟩, -⟩ := h₀
  obtain ⟨⟨j₀, rfl⟩, hmin⟩ := h
  have hcard : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j₀⟩)
  by_contra! hlt
  set δ := ω j₀ - ω₀ i₀ - C with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨T, h1, hT, hT'⟩ := (hle.and_eventually ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_gt_atTop (Real.log (M * Fintype.card J) / δ)))).exists
  have h2 : Real.exp (-(T * ω₀ i₀)) ≤ ∑ i, Real.exp (-(T * ω₀ i)) :=
    single_le_sum (f := fun i ↦ Real.exp (-(T * ω₀ i))) (fun _ _ ↦ (Real.exp_pos _).le)
      (mem_univ i₀)
  have h3 : ∑ j, Real.exp (-(T * ω j)) ≤ Fintype.card J * Real.exp (-(T * ω j₀)) := by
    refine (sum_le_sum fun j _ ↦ Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (hmin ⟨j, rfl⟩) hT))).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h4 := (mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(C * T))).le).trans
    (h1.trans (mul_le_mul_of_nonneg_left h3 hM.le))
  rw [← Real.exp_add, ← mul_assoc] at h4
  have h5 := Real.log_le_log (Real.exp_pos _) h4
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h5
  rw [div_lt_iff₀ hδ0] at hT'
  nlinarith

/-- `Σ_j e^{-T ω_j} ≤ M e^{-CT} Σ_i e^{-T ω₀_i}` for arbitrarily large `T` gives `E₁ ≥ E₀ + C`. -/
theorem le_sub_of_frequently (h₀ : IsLeast (Set.range ω₀) E₀) (h : IsLeast (Set.range ω) E₁)
    (hM : 0 < M) (hle : ∃ᶠ T : ℝ in atTop, ∑ j, Real.exp (-(T * ω j)) ≤
      M * (Real.exp (-(C * T)) * ∑ i, Real.exp (-(T * ω₀ i)))) : C ≤ E₁ - E₀ := by
  have h1 := sub_le_of_frequently (C := -C) h h₀ hM (hle.mono fun T hT ↦ ?_)
  · linarith
  · have h2 := mul_le_mul_of_nonneg_left hT (Real.exp_pos (C * T)).le
    have h3 : Real.exp (C * T) * Real.exp (-(C * T)) = 1 := by rw [← Real.exp_add]; simp
    calc _ = Real.exp (C * T) * ∑ j, Real.exp (-(T * ω j)) := by congr 2; ring
      _ ≤ _ := h2
      _ = (Real.exp (C * T) * Real.exp (-(C * T))) * (M * ∑ i, Real.exp (-(T * ω₀ i))) := by
        ring
      _ = _ := by rw [h3, one_mul]

end Lowest

end GroupElement

end LGT

end
