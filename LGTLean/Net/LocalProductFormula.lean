/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNetPropagation
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Product formulas for local observables

Let `𝔄` be a net of local algebras in a C*-algebra over a finite set `V`, and let
`H = Σ_v D_v + Σ_k h_k`, with `D_v` localized at `v` and `h_k` in the region `S(k)`. One step of the
first-order product formula evolves an observable `Z` to

`Θ(Z) = S† Z S`, `S = e^{-iτ h_{k_m}} ⋯ e^{-iτ h_{k_1}} e^{-iτ D}`,

with one gate for every term, in any order `k_1, …, k_m`. For an observable `O` localized in `Y`,

`‖Θ^r(O) - e^{itH} O e^{-itH}‖ ≤ ‖O‖ t τ N₀ (4 b J² + γ) e^{2 b² J (t + τ)}`, `t = r τ`,

(`ManyBody.LocalNet.norm_iterate_productStep_sub_le`), where `‖h_k‖ ≤ J`, `‖[D, h_k]‖ ≤ γ`, every
support meets at most `b` supports and `N₀` supports meet `Y`. **The number of sites and of terms
does not enter**, nor does the norm of the on-site terms, which enter only through the commutators
with the `h_k`. So the number of steps for a given accuracy does not depend on the volume, and
neither does the depth of the circuit if the gates are ordered in layers of disjoint supports.

The proof compares `e^{iτ(A + B)}` with `e^{iτA} e^{iτB}` for one gate after another
(`ManyBody.norm_conjEvolution_add_sub_le`): the error is a double commutator with an evolved
observable, and the commutators of the `h_k` with an evolved observable decay with the distance. The
decay is stated for products of evolutions under different Hamiltonians with terms of the same
supports (`ManyBody.LocalNet.IsSpread.conjEvolution`).

That the error of product formulas for local observables does not depend on the size of the system
is known for bounded local terms (Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854,
Section 4.2); here the on-site terms may have an arbitrarily large norm.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main definitions

* `ManyBody.LocalNet.dualRegion` — the elements that commute with all regions disjoint from `Y`.
* `ManyBody.LocalNet.IsSpread` — the decay of the commutators of an element with the distance.
* `ManyBody.gateStep`, `ManyBody.productStep` — one step of the product formula on observables.
* `ManyBody.circuitStep` — one step of the circuit.

## Main results

* `ManyBody.norm_conjEvolution_add_sub_le` — the error of one splitting.
* `ManyBody.LocalNet.IsSpread.conjEvolution` — the spreading under one layer of a circuit.
* `ManyBody.LocalNet.norm_iterate_productStep_sub_le` — **the error of the product formula for a
  local observable**.
-/

open Finset
open scoped Topology

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

/-! ### Evolutions -/

theorem conjEvolution_add_time (H : 𝒜) (s t : ℝ) (A : 𝒜) :
    conjEvolution H (s + t) A = conjEvolution H s (conjEvolution H t A) := by
  let : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℂ _
  have h : ∀ a b : ℂ, NormedSpace.exp ((a + b) • (Complex.I • H)) =
      NormedSpace.exp (a • (Complex.I • H)) * NormedSpace.exp (b • (Complex.I • H)) := fun a b ↦ by
    rw [add_smul, NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _)]
  rw [conjEvolution, conjEvolution, conjEvolution, Complex.ofReal_add, h, neg_add,
    add_comm (-(s : ℂ)), h]
  simp only [mul_assoc]

/-- The Hamiltonian does not evolve. -/
theorem conjEvolution_self (H : 𝒜) (t : ℝ) : conjEvolution H t H = H := by
  have hc : Commute (NormedSpace.exp ((t : ℂ) • (Complex.I • H))) H :=
    (((Commute.refl H).smul_left Complex.I).smul_left (t : ℂ)).exp_left
  rw [conjEvolution, hc.eq, mul_assoc, exp_mul_exp_neg, mul_one]

theorem conjEvolution_neg_conjEvolution (H : 𝒜) (t : ℝ) (A : 𝒜) :
    conjEvolution H (-t) (conjEvolution H t A) = A := by
  have h := conjEvolution_conjEvolution_neg H (-t) A
  rwa [neg_neg] at h

theorem star_exp_neg {H : 𝒜} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (NormedSpace.exp ((-t : ℂ) • (Complex.I • H))) =
      NormedSpace.exp ((t : ℂ) • (Complex.I • H)) := by
  have h1 := (Unitary.mem_iff.1 (exp_mem_unitary hH (-t))).1
  rw [Complex.ofReal_neg] at h1
  calc _ = star (NormedSpace.exp ((-t : ℂ) • (Complex.I • H))) *
        (NormedSpace.exp ((-t : ℂ) • (Complex.I • H)) *
          NormedSpace.exp ((t : ℂ) • (Complex.I • H))) := by rw [exp_neg_mul_exp, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem norm_lie_le (A B : 𝒜) : ‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le A B
  have h2 := norm_mul_le B A
  linarith

theorem lie_sum_left {ι : Type*} (F : Finset ι) (a : ι → 𝒜) (B : 𝒜) :
    ⁅∑ i ∈ F, a i, B⁆ = ∑ i ∈ F, ⁅a i, B⁆ := by
  simp only [Ring.lie_def, sum_mul, mul_sum, sum_sub_distrib]

theorem lie_sum_right {ι : Type*} (F : Finset ι) (A : 𝒜) (b : ι → 𝒜) :
    ⁅A, ∑ i ∈ F, b i⁆ = ∑ i ∈ F, ⁅A, b i⁆ := by
  simp only [Ring.lie_def, sum_mul, mul_sum, sum_sub_distrib]

/-- **The error of one splitting.** If `‖[[A, B], e^{is'A} e^{isB} Z e^{-isB} e^{-is'A}]‖ ≤ C` for
`0 ≤ s' ≤ s ≤ τ`, then the evolution of `Z` under `A + B` for the time `τ` differs from the
evolution under `B` followed by that under `A` by at most `C τ² / 2`. -/
theorem norm_conjEvolution_add_sub_le {A B : 𝒜} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {Z : 𝒜} {τ C : ℝ} (hτ : 0 ≤ τ) (hC : ∀ s ∈ Set.Icc 0 τ, ∀ s' ∈ Set.Icc 0 s,
      ‖⁅⁅A, B⁆, conjEvolution A s' (conjEvolution B s Z)⁆‖ ≤ C) :
    ‖conjEvolution (A + B) τ Z - conjEvolution A τ (conjEvolution B τ Z)‖ ≤ C * (τ ^ 2 / 2) := by
  -- the inner derivative
  have h1 : ∀ s ∈ Set.Icc 0 τ, ‖⁅conjEvolution A (-s) B - B, conjEvolution B s Z⁆‖ ≤ C * s := by
    intro s hs
    set Y := conjEvolution B s Z with hY
    have hderiv : ∀ x : ℝ, HasDerivAt (fun x ↦ ⁅conjEvolution (-A) x B - B, Y⁆)
        ⁅conjEvolution (-A) x (Complex.I • ⁅-A, B⁆), Y⁆ x := fun x ↦ by
      have h2 := (hasDerivAt_conjEvolution (-A) (hasDerivAt_const x B)).sub_const B
      rw [add_zero] at h2
      simp only [Ring.lie_def] at h2 ⊢
      exact (h2.mul_const Y).sub (h2.const_mul Y)
    have h3 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s) (C := C)
      (f := fun x ↦ ⁅conjEvolution (-A) x B - B, Y⁆) (fun x _ ↦ (hderiv x).hasDerivWithinAt)
      (fun x hx ↦ by
        have h4 : ⁅conjEvolution (-A) x (Complex.I • ⁅-A, B⁆), Y⁆ =
            conjEvolution (-A) x (-(Complex.I • ⁅⁅A, B⁆, conjEvolution A x Y⁆)) := by
          have h5 : Y = conjEvolution (-A) x (conjEvolution A x Y) := by
            rw [← conjEvolution_neg, conjEvolution_neg_conjEvolution]
          conv_lhs => rw [h5]
          rw [← conjEvolution_lie]
          have h7 : Complex.I • ⁅-A, B⁆ = -(Complex.I • ⁅A, B⁆) := by
            rw [← smul_neg]
            congr 1
            simp only [Ring.lie_def, neg_mul, mul_neg]
            abel
          rw [h7]
          generalize ⁅A, B⁆ = P
          congr 1
          simp only [Ring.lie_def, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub]
          abel
        rw [h4, norm_conjEvolution hA.neg, norm_neg, norm_smul, Complex.norm_I, one_mul]
        exact hC s hs x ⟨hx.1, hx.2.le⟩) s ⟨hs.1, le_rfl⟩
    have h6 : ⁅conjEvolution (-A) 0 B - B, Y⁆ = 0 := by
      rw [conjEvolution_zero, sub_self, Ring.lie_def, zero_mul, mul_zero, sub_zero]
    simp only [h6, sub_zero] at h3
    rwa [← conjEvolution_neg] at h3
  -- the outer derivative
  set W : ℝ → 𝒜 := fun s ↦ conjEvolution A s (conjEvolution B s Z) with hW
  have hderiv : ∀ s, HasDerivAt (fun s ↦ conjEvolution (-(A + B)) s (W s) - Z)
      (conjEvolution (-(A + B)) s (Complex.I • ⁅conjEvolution A s B - B, W s⁆)) s := fun s ↦ by
    have h2 := (hasDerivAt_conjEvolution (-(A + B)) (hasDerivAt_conjEvolution A
      (hasDerivAt_conjEvolution_const B Z s))).sub_const Z
    refine h2.congr_deriv ?_
    congr 1
    have h3 : conjEvolution A s (Complex.I • ⁅A, conjEvolution B s Z⁆ +
        Complex.I • ⁅B, conjEvolution B s Z⁆) =
        Complex.I • (⁅conjEvolution A s A, W s⁆ + ⁅conjEvolution A s B, W s⁆) := by
      rw [← conjEvolution_lie, ← conjEvolution_lie, ← smul_add]
      simp only [conjEvolution, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    rw [h3, conjEvolution_self, ← smul_add]
    congr 1
    simp only [Ring.lie_def]
    noncomm_ring
  have h5 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := τ)
    (f := fun s ↦ conjEvolution (-(A + B)) s (W s) - Z) (B := fun s ↦ C * (s ^ 2 / 2))
    (B' := fun s ↦ C * s)
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) (by simp [hW, conjEvolution_zero])
    (fun s ↦ (((hasDerivAt_pow 2 s).div_const 2).const_mul C).congr_deriv (by simp))
    (fun s hs ↦ by
      rw [norm_conjEvolution (hA.add hB).neg, norm_smul, Complex.norm_I, one_mul]
      have h6 : ⁅conjEvolution A s B - B, W s⁆ =
          conjEvolution A s (-⁅conjEvolution A (-s) B - B, conjEvolution B s Z⁆) := by
        have h7 : conjEvolution A s B - B = conjEvolution A s (B - conjEvolution A (-s) B) := by
          rw [conjEvolution_sub, conjEvolution_conjEvolution_neg]
        rw [h7, hW, ← conjEvolution_lie]
        congr 1
        simp only [Ring.lie_def]
        noncomm_ring
      rw [h6, norm_conjEvolution hA, norm_neg]
      exact h1 s ⟨hs.1, hs.2.le⟩) ⟨hτ, le_rfl⟩
  have h6 : conjEvolution (A + B) τ Z - W τ =
      -conjEvolution (A + B) τ (conjEvolution (-(A + B)) τ (W τ) - Z) := by
    rw [conjEvolution_sub, ← conjEvolution_neg, conjEvolution_conjEvolution_neg, neg_sub]
  rw [h6, norm_neg, norm_conjEvolution (hA.add hB)]
  exact h5

/-! ### The product formula -/

variable {K : Type*}

/-- The gates `e^{-iτ h_k}` for the terms of a list, acting on an observable:
`Z ↦ e^{iτh_{k_1}} ⋯ e^{iτh_{k_m}} Z e^{-iτh_{k_m}} ⋯ e^{-iτh_{k_1}}`. -/
def gateStep (h : K → 𝒜) (τ : ℝ) (l : List K) (Z : 𝒜) : 𝒜 :=
  l.foldr (fun k Z ↦ conjEvolution (h k) τ Z) Z

/-- **One step of the first-order product formula** for `H = D + Σ_k h_k` in the Heisenberg
picture, with the gates in the order of the list `l`. -/
def productStep (D : 𝒜) (h : K → 𝒜) (l : List K) (τ : ℝ) (Z : 𝒜) : 𝒜 :=
  conjEvolution D τ (gateStep h τ l Z)

theorem gateStep_cons (h : K → 𝒜) (τ : ℝ) (k : K) (l : List K) (Z : 𝒜) :
    gateStep h τ (k :: l) Z = conjEvolution (h k) τ (gateStep h τ l Z) :=
  rfl

theorem gateStep_sub (h : K → 𝒜) (τ : ℝ) (l : List K) (Z Z' : 𝒜) :
    gateStep h τ l (Z - Z') = gateStep h τ l Z - gateStep h τ l Z' := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [gateStep_cons, ih, conjEvolution_sub, gateStep_cons, gateStep_cons]

theorem norm_gateStep {h : K → 𝒜} (hh : ∀ k, IsSelfAdjoint (h k)) (τ : ℝ) (l : List K) (Z : 𝒜) :
    ‖gateStep h τ l Z‖ = ‖Z‖ := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [gateStep_cons, norm_conjEvolution (hh k), ih]

theorem productStep_sub (D : 𝒜) (h : K → 𝒜) (l : List K) (τ : ℝ) (Z Z' : 𝒜) :
    productStep D h l τ (Z - Z') = productStep D h l τ Z - productStep D h l τ Z' := by
  rw [productStep, gateStep_sub, conjEvolution_sub, productStep, productStep]

theorem norm_productStep {D : 𝒜} (hD : IsSelfAdjoint D) {h : K → 𝒜} (hh : ∀ k, IsSelfAdjoint (h k))
    (l : List K) (τ : ℝ) (Z : 𝒜) : ‖productStep D h l τ Z‖ = ‖Z‖ := by
  rw [productStep, norm_conjEvolution hD, norm_gateStep hh]

/-- The gates `e^{-iτh_{k_m}} ⋯ e^{-iτh_{k_1}}` for the terms of a list. -/
def gateCircuit (h : K → 𝒜) (τ : ℝ) (l : List K) : 𝒜 :=
  l.foldr (fun k G ↦ G * NormedSpace.exp ((-τ : ℂ) • (Complex.I • h k))) 1

/-- **One step of the circuit**, `S = e^{-iτh_{k_m}} ⋯ e^{-iτh_{k_1}} e^{-iτD}`. -/
def circuitStep (D : 𝒜) (h : K → 𝒜) (l : List K) (τ : ℝ) : 𝒜 :=
  gateCircuit h τ l * NormedSpace.exp ((-τ : ℂ) • (Complex.I • D))

theorem conjEvolution_eq_star_mul {H : 𝒜} (hH : IsSelfAdjoint H) (t : ℝ) (A : 𝒜) :
    conjEvolution H t A = star (NormedSpace.exp ((-t : ℂ) • (Complex.I • H))) * A *
      NormedSpace.exp ((-t : ℂ) • (Complex.I • H)) := by
  rw [star_exp_neg hH, conjEvolution]

theorem gateStep_eq {h : K → 𝒜} (hh : ∀ k, IsSelfAdjoint (h k)) (τ : ℝ) (l : List K) (Z : 𝒜) :
    gateStep h τ l Z = star (gateCircuit h τ l) * Z * gateCircuit h τ l := by
  induction l with
  | nil => simp [gateStep, gateCircuit]
  | cons k l ih =>
    rw [gateStep_cons, ih, conjEvolution_eq_star_mul (hh k)]
    change _ = star (gateCircuit h τ l * _) * Z * (gateCircuit h τ l * _)
    rw [star_mul]
    simp only [mul_assoc]

theorem productStep_eq {D : 𝒜} (hD : IsSelfAdjoint D) {h : K → 𝒜} (hh : ∀ k, IsSelfAdjoint (h k))
    (l : List K) (τ : ℝ) (Z : 𝒜) :
    productStep D h l τ Z = star (circuitStep D h l τ) * Z * circuitStep D h l τ := by
  rw [productStep, gateStep_eq hh, conjEvolution_eq_star_mul hD, circuitStep, star_mul]
  simp only [mul_assoc]

/-- **`r` steps of the product formula** in the Heisenberg picture are the conjugation with the
circuit `S^r`. -/
theorem iterate_productStep_eq {D : 𝒜} (hD : IsSelfAdjoint D) {h : K → 𝒜}
    (hh : ∀ k, IsSelfAdjoint (h k)) (l : List K) (τ : ℝ) (r : ℕ) (Z : 𝒜) :
    (productStep D h l τ)^[r] Z =
      star (circuitStep D h l τ ^ r) * Z * circuitStep D h l τ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, productStep_eq hD hh, pow_succ, star_mul]
    simp only [mul_assoc]

/-- The circuit commutes with whatever commutes with the terms. -/
theorem commute_circuitStep {D B : 𝒜} {h : K → 𝒜} (hD : Commute B D) (hh : ∀ k, Commute B (h k))
    (l : List K) (τ : ℝ) : Commute B (circuitStep D h l τ) := by
  have h1 : ∀ {A : 𝒜}, Commute B A →
      Commute B (NormedSpace.exp ((-τ : ℂ) • (Complex.I • A))) := fun hA ↦
    ((hA.smul_right Complex.I).smul_right _).exp_right
  refine Commute.mul_right ?_ (h1 hD)
  induction l with
  | nil => exact Commute.one_right B
  | cons k l ih => exact ih.mul_right (h1 (hh k))

/-! ### Elements localized in the sense of duality -/

variable {V : Type*} [Fintype V]

namespace LocalNet

variable (𝔄 : LocalNet ℂ V 𝒜)

/-- **The elements that commute with every region disjoint from `Y`.** They form a closed algebra
that contains the region `Y` and is preserved by the evolution under on-site terms. -/
def dualRegion (Y : Finset V) : Subalgebra ℂ 𝒜 :=
  Subalgebra.centralizer ℂ {B | ∃ Z, Disjoint Z Y ∧ B ∈ 𝔄.region Z}

variable {𝔄} {D : V → 𝒜} {Y Z : Finset V} {A B : 𝒜}

omit [Fintype V] in
theorem mem_dualRegion :
    A ∈ 𝔄.dualRegion Y ↔ ∀ Z, Disjoint Z Y → ∀ B ∈ 𝔄.region Z, Commute B A := by
  rw [dualRegion, Subalgebra.mem_centralizer_iff]
  exact ⟨fun h Z hZ B hB ↦ h B ⟨Z, hZ, hB⟩, fun h B hB ↦ hB.elim fun Z hZ ↦ h Z hZ.1 B hZ.2⟩

omit [Fintype V] in
theorem region_le_dualRegion (Y : Finset V) : 𝔄.region Y ≤ 𝔄.dualRegion Y := fun _ hA ↦
  mem_dualRegion.2 fun _ hZ _ hB ↦ 𝔄.commute_of_disjoint hZ hB hA

/-- On-site terms preserve the elements localized in the sense of duality. -/
theorem conjEvolution_mem_dualRegion (hD : ∀ v, D v ∈ 𝔄.region {v}) (hA : A ∈ 𝔄.dualRegion Y)
    (t : ℝ) : conjEvolution (∑ v, D v) t A ∈ 𝔄.dualRegion Y := by
  classical
  refine mem_dualRegion.2 fun Z hZ B hB ↦ ?_
  have h1 : ∑ v ∈ Z, D v ∈ 𝔄.region Z :=
    sum_mem fun v hv ↦ 𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (hD v)
  have h2 : ∑ v ∈ Zᶜ, D v ∈ 𝔄.region Zᶜ :=
    sum_mem fun v hv ↦ 𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (hD v)
  have hc : Disjoint Zᶜ Z := disjoint_compl_left
  have h3 : Commute A (conjEvolution (∑ v, D v) (-t) B) := by
    rw [← sum_add_sum_compl Z, conjEvolution_add_eq fun s ↦ commute_conjEvolution_of_commute
      (𝔄.commute_of_disjoint hc h2 h1) (𝔄.commute_of_disjoint hc h2 hB) s]
    exact commute_conjEvolution_of_commute (mem_dualRegion.1 hA Z hZ _ h1).symm
      (mem_dualRegion.1 hA Z hZ B hB).symm _
  have h4 := congrArg (conjEvolution (∑ v, D v) t) h3.eq
  rw [conjEvolution_mul, conjEvolution_mul, conjEvolution_conjEvolution_neg] at h4
  exact h4.symm

/-! ### Spreading -/

variable {K : Type*} {S : K → Finset V} {ρ : K → ℕ} {c x : ℝ}

variable (𝔄 S ρ c x Z) in
/-- **An element spread by at most `x`**: `‖Z‖ ≤ c`, and the commutator with an element localized in
the support `S(j)` at the distance `ρ(j)` is at most `2 ‖A‖ c x^{ρ(j)} / ρ(j)!`. The bound is
required for all `n ≤ ρ(j)` in place of `ρ(j)`, since `x^n / n!` need not decrease. -/
structure IsSpread (Z : 𝒜) : Prop where
  /-- the norm -/
  norm_le : ‖Z‖ ≤ c
  /-- the commutators -/
  norm_lie_le : ∀ j, ∀ n ≤ ρ j, ∀ A ∈ 𝔄.dualRegion (S j),
    ‖⁅A, Z⁆‖ ≤ 2 * ‖A‖ * c * (x ^ n / n.factorial)

omit [Fintype V] in
theorem IsSpread.mono {Z : 𝒜} (h : 𝔄.IsSpread S ρ c x Z) (hx : 0 ≤ x) {y : ℝ} (hxy : x ≤ y) :
    𝔄.IsSpread S ρ c y Z where
  norm_le := h.norm_le
  norm_lie_le j n hn A hA := by
    have hc : 0 ≤ c := (norm_nonneg _).trans h.norm_le
    exact (h.norm_lie_le j n hn A hA).trans (by gcongr)

omit [Fintype V] in
/-- A local observable is not spread. -/
theorem isSpread_of_mem_region [IsLocallyFinite S] [DecidableEq K] {O : 𝒜}
    (hO : O ∈ 𝔄.region Y) (R : ℕ) : 𝔄.IsSpread S (depth S Y R) ‖O‖ 0 O where
  norm_le := le_rfl
  norm_lie_le j n hn A hA := by
    obtain _ | n := n
    · simpa using ManyBody.norm_lie_le A O
    · have h1 : Commute O A := mem_dualRegion.1 hA Y
        (disjoint_of_one_le_depth (by omega : 1 ≤ depth S Y R j)).symm O hO
      rw [Ring.lie_def, h1.eq, sub_self, norm_zero]
      positivity

/-- **The spreading under one layer of a circuit**: the evolution under `Σ_v D_v + Σ_{k ∈ F} h_k`
for the time `t ≥ 0` spreads by at most `2 v t`, where `v` bounds the sum of `‖h_k‖` over the
neighbours of any support. The on-site terms do not enter. -/
theorem IsSpread.conjEvolution [IsLocallyFinite S] {Z : 𝒜} (h : 𝔄.IsSpread S ρ c x Z)
    (hx : 0 ≤ x) (hD : ∀ v, D v ∈ 𝔄.region {v}) (hDs : ∀ v, IsSelfAdjoint (D v)) {g : K → 𝒜}
    (hg : ∀ k, g k ∈ 𝔄.region (S k)) (hgs : ∀ k, IsSelfAdjoint (g k))
    (hρ : ∀ j, ∀ k ∈ near S j, ρ j ≤ ρ k + 1) {v : ℝ} (hv : ∀ j, ∑ k ∈ near S j, ‖g k‖ ≤ v)
    (F : Finset K) {t : ℝ} (ht : 0 ≤ t) :
    𝔄.IsSpread S ρ c (x + 2 * v * t) (ManyBody.conjEvolution (∑ v, D v + ∑ k ∈ F, g k) t Z) := by
  classical
  have hc : 0 ≤ c := (norm_nonneg _).trans h.norm_le
  have hDa : IsSelfAdjoint (∑ v, D v) := isSelfAdjoint_sum _ fun v _ ↦ hDs v
  have hH : IsSelfAdjoint (∑ v, D v + ∑ k ∈ F, g k) :=
    hDa.add (isSelfAdjoint_sum _ fun k _ ↦ hgs k)
  refine ⟨(norm_conjEvolution hH t Z).trans_le h.norm_le, fun j n ↦ ?_⟩
  induction n generalizing j t with
  | zero =>
    intro _ A _
    have h1 := ManyBody.norm_lie_le A (ManyBody.conjEvolution (∑ v, D v + ∑ k ∈ F, g k) t Z)
    rw [norm_conjEvolution hH] at h1
    simpa using h1.trans (mul_le_mul_of_nonneg_left h.norm_le (by positivity))
  | succ n ih =>
    intro hn A hA
    have hv0 : 0 ≤ v := (sum_nonneg fun k _ ↦ norm_nonneg _).trans (hv j)
    set R := ∑ k ∈ F.filter (· ∈ near S j), g k with hR
    set R' := ∑ k ∈ F.filter (· ∉ near S j), g k with hR'
    have hsum : ∑ v, D v + ∑ k ∈ F, g k = ∑ v, D v + R' + R := by
      rw [add_assoc, hR, hR', add_comm (∑ k ∈ F.filter (· ∉ near S j), g k),
        sum_filter_add_sum_filter_not]
    have hcomm : ∀ s : ℝ, Commute R' (ManyBody.conjEvolution (∑ v, D v) s A) := fun s ↦
      Commute.sum_left _ _ _ fun k hk ↦ by
        have h1 := (mem_filter.1 hk).2
        rw [mem_near, not_not] at h1
        exact mem_dualRegion.1 (conjEvolution_mem_dualRegion hD hA s) _ h1.symm _ (hg k)
    have hφ : ∀ s : ℝ, HasDerivAt
        (fun s ↦ c * ((x + 2 * v * s) ^ (n + 1) / (n + 1).factorial))
        (2 * v * c * ((x + 2 * v * s) ^ n / n.factorial)) s := fun s ↦ by
      have h1 : HasDerivAt (fun s ↦ x + 2 * v * s) (2 * v) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * v)).const_add x
      refine (((h1.pow (n + 1)).div_const _).const_mul c).congr_deriv ?_
      rw [Nat.factorial_succ]
      have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    have h1 := norm_lie_conjEvolution_le_add (A := A) (B := Z) (R := R)
      (hDa.add (isSelfAdjoint_sum _ fun k _ ↦ hgs k)) hcomm hφ ht fun s hs ↦ by
      rw [← hsum]
      rw [hR, lie_sum_left]
      have h4 : 0 ≤ (x + 2 * v * s) ^ n / n.factorial := by
        have := hs.1
        positivity
      calc _ ≤ ∑ k ∈ F.filter (· ∈ near S j),
            2 * ‖g k‖ * c * ((x + 2 * v * s) ^ n / n.factorial) :=
            (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ih hs.1 k
              (by have := hρ j k (mem_filter.1 hk).2; omega) _ (region_le_dualRegion _ (hg k)))
        _ = 2 * (∑ k ∈ F.filter (· ∈ near S j), ‖g k‖) * c *
            ((x + 2 * v * s) ^ n / n.factorial) := by
            rw [← sum_mul, ← sum_mul, ← mul_sum]
        _ ≤ _ := by
            have h5 : ∑ k ∈ F.filter (· ∈ near S j), ‖g k‖ ≤ v :=
              (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (mem_filter.1 hk).2)
                fun k _ _ ↦ norm_nonneg _).trans (hv j)
            gcongr
    rw [hsum]
    refine h1.trans ?_
    have h6 := h.norm_lie_le j (n + 1) hn _ (conjEvolution_mem_dualRegion hD hA (-t))
    rw [norm_conjEvolution hDa] at h6
    refine (add_le_add h6 le_rfl).trans (le_of_eq ?_)
    rw [mul_zero, add_zero]
    ring

/-! ### One step of the product formula -/

/-- The commutator with a commutator. -/
theorem _root_.ManyBody.norm_lie_lie_le (A B Y : 𝒜) :
    ‖⁅⁅A, B⁆, Y⁆‖ ≤ 2 * ‖A‖ * ‖⁅B, Y⁆‖ + 2 * ‖B‖ * ‖⁅A, Y⁆‖ := by
  have h1 : ⁅⁅A, B⁆, Y⁆ = ⁅A, ⁅B, Y⁆⁆ - ⁅B, ⁅A, Y⁆⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h1]
  exact (norm_sub_le _ _).trans (add_le_add (ManyBody.norm_lie_le _ _) (ManyBody.norm_lie_le _ _))

variable [Fintype K]

section Step

variable {g : K → 𝒜} {J v τ : ℝ}

omit [Fintype V] [Fintype K] in
/-- The error of splitting off one gate. -/
private theorem norm_gate_sub_le [Finite V] [IsLocallyFinite S] {Z : 𝒜}
    (h : 𝔄.IsSpread S ρ c x Z) (hx : 0 ≤ x)
    (hg : ∀ k, g k ∈ 𝔄.region (S k)) (hgs : ∀ k, IsSelfAdjoint (g k)) (hJ : ∀ k, ‖g k‖ ≤ J)
    (hρ : ∀ j, ∀ k ∈ near S j, ρ j ≤ ρ k + 1) (hv : ∀ j, ∑ k ∈ near S j, ‖g k‖ ≤ v) (hv0 : 0 ≤ v)
    (hτ : 0 ≤ τ) (k : K) (F : Finset K) :
    ‖ManyBody.conjEvolution (g k + ∑ k ∈ F, g k) τ Z -
        ManyBody.conjEvolution (g k) τ (ManyBody.conjEvolution (∑ k ∈ F, g k) τ Z)‖ ≤
      4 * J ^ 2 * c * (∑ k' ∈ near S k, ((x + 4 * v * τ) ^ ρ k / (ρ k).factorial +
        (x + 4 * v * τ) ^ ρ k' / (ρ k').factorial)) * (τ ^ 2 / 2) := by
  have := Fintype.ofFinite V
  classical
  have hc : 0 ≤ c := (norm_nonneg _).trans h.norm_le
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ k)
  refine norm_conjEvolution_add_sub_le (hgs k) (isSelfAdjoint_sum _ fun k _ ↦ hgs k) hτ
    fun s hs s' hs' ↦ ?_
  have hlayer : ∀ {W : 𝒜} {y : ℝ}, 𝔄.IsSpread S ρ c y W → 0 ≤ y → ∀ (F : Finset K) {t : ℝ},
      0 ≤ t → 𝔄.IsSpread S ρ c (y + 2 * v * t) (ManyBody.conjEvolution (∑ k ∈ F, g k) t W) :=
    fun {W y} hW hy F {t} ht ↦ by
      have h1 := hW.conjEvolution (D := fun _ ↦ 0) hy (fun _ ↦ zero_mem _)
        (fun _ ↦ IsSelfAdjoint.zero _) hg hgs hρ hv F ht
      rwa [sum_const_zero, zero_add] at h1
  have h1 := hlayer h hx F hs.1
  have h2 := hlayer h1 (by have := hs.1; positivity) {k} hs'.1
  rw [sum_singleton] at h2
  have h3 := h2.mono (y := x + 4 * v * τ) (by have := hs.1; have := hs'.1; positivity) (by
    have h4 : 2 * v * s ≤ 2 * v * τ := by have := hs.2; gcongr
    have h5 : 2 * v * s' ≤ 2 * v * τ := by have := hs'.2.trans hs.2; gcongr
    linarith)
  set W := ManyBody.conjEvolution (g k) s' (ManyBody.conjEvolution (∑ k ∈ F, g k) s Z) with hW
  have h4 : ⁅g k, ∑ k ∈ F, g k⁆ = ∑ k' ∈ F.filter (· ∈ near S k), ⁅g k, g k'⁆ := by
    rw [lie_sum_right, sum_filter_of_ne fun k' _ hne ↦ ?_]
    by_contra h6
    rw [mem_near, not_not] at h6
    exact hne (by rw [Ring.lie_def, (𝔄.commute_of_disjoint h6 (hg k) (hg k')).eq, sub_self])
  rw [h4, lie_sum_left, mul_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k' _ ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (fun k' hk' ↦ (mem_filter.1 hk').2) fun k' _ _ ↦ ?_))
  · have h6 := h3.norm_lie_le k _ le_rfl _ (region_le_dualRegion _ (hg k))
    have h7 := h3.norm_lie_le k' _ le_rfl _ (region_le_dualRegion _ (hg k'))
    have hy : 0 ≤ x + 4 * v * τ := by positivity
    calc _ ≤ 2 * ‖g k‖ * ‖⁅g k', W⁆‖ + 2 * ‖g k'‖ * ‖⁅g k, W⁆‖ := ManyBody.norm_lie_lie_le _ _ _
      _ ≤ 2 * J * (2 * J * c * ((x + 4 * v * τ) ^ ρ k' / (ρ k').factorial)) +
          2 * J * (2 * J * c * ((x + 4 * v * τ) ^ ρ k / (ρ k).factorial)) := by
          have h8 := hJ k
          have h9 := hJ k'
          have h10 : ‖⁅g k', W⁆‖ ≤ 2 * J * c * ((x + 4 * v * τ) ^ ρ k' / (ρ k').factorial) :=
            h7.trans (by gcongr)
          have h11 : ‖⁅g k, W⁆‖ ≤ 2 * J * c * ((x + 4 * v * τ) ^ ρ k / (ρ k).factorial) :=
            h6.trans (by gcongr)
          gcongr
      _ = _ := by ring
  · positivity

omit [Fintype V] [Fintype K] in
/-- The error of replacing the evolution under `Σ_k h_k` by the product of the gates. -/
private theorem norm_gateStep_sub_le [Finite V] [IsLocallyFinite S] {Z : 𝒜}
    (h : 𝔄.IsSpread S ρ c x Z) (hx : 0 ≤ x)
    (hg : ∀ k, g k ∈ 𝔄.region (S k)) (hgs : ∀ k, IsSelfAdjoint (g k)) (hJ : ∀ k, ‖g k‖ ≤ J)
    (hρ : ∀ j, ∀ k ∈ near S j, ρ j ≤ ρ k + 1) (hv : ∀ j, ∑ k ∈ near S j, ‖g k‖ ≤ v) (hv0 : 0 ≤ v)
    (hτ : 0 ≤ τ) (l : List K) (hl : l.Nodup) [DecidableEq K] :
    ‖ManyBody.conjEvolution (∑ k ∈ l.toFinset, g k) τ Z - gateStep g τ l Z‖ ≤
      ∑ k ∈ l.toFinset, 4 * J ^ 2 * c * (∑ k' ∈ near S k,
        ((x + 4 * v * τ) ^ ρ k / (ρ k).factorial +
          (x + 4 * v * τ) ^ ρ k' / (ρ k').factorial)) * (τ ^ 2 / 2) := by
  have := Fintype.ofFinite V
  induction l with
  | nil => simp [gateStep, ManyBody.conjEvolution]
  | cons k l ih =>
    have hk : k ∉ l.toFinset := by simpa using (List.nodup_cons.1 hl).1
    rw [List.toFinset_cons, sum_insert hk, sum_insert hk, gateStep_cons]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ManyBody.conjEvolution (g k) τ
      (ManyBody.conjEvolution (∑ k ∈ l.toFinset, g k) τ Z)) _).trans (add_le_add
        (norm_gate_sub_le h hx hg hgs hJ hρ hv hv0 hτ k _) ?_)
    rw [← conjEvolution_sub, norm_conjEvolution (hgs k)]
    exact ih (List.nodup_cons.1 hl).2

/-- **The error of one step of the product formula** on a spread observable. -/
theorem IsSpread.norm_productStep_sub_le {Z : 𝒜} (h : 𝔄.IsSpread S ρ c x Z) (hx : 0 ≤ x)
    (hD : ∀ v, D v ∈ 𝔄.region {v}) (hDs : ∀ v, IsSelfAdjoint (D v))
    (hg : ∀ k, g k ∈ 𝔄.region (S k)) (hgs : ∀ k, IsSelfAdjoint (g k)) (hJ : ∀ k, ‖g k‖ ≤ J)
    {γ : ℝ} (hγ : ∀ k, ‖⁅∑ v, D v, g k⁆‖ ≤ γ)
    (hρ : ∀ j, ∀ k ∈ near S j, ρ j ≤ ρ k + 1) {b : ℕ} (hb : ∀ j, (near S j).card ≤ b)
    (hv : ∀ j, ∑ k ∈ near S j, ‖g k‖ ≤ v) (hv0 : 0 ≤ v)
    (hτ : 0 ≤ τ) {l : List K} (hl : l.Nodup) (hl' : ∀ k, k ∈ l) :
    ‖ManyBody.conjEvolution (∑ v, D v + ∑ k, g k) τ Z - productStep (∑ v, D v) g l τ Z‖ ≤
      τ ^ 2 * c * (4 * b * J ^ 2 + γ) * ∑ k, (x + 4 * v * τ) ^ ρ k / (ρ k).factorial := by
  classical
  have hc : 0 ≤ c := (norm_nonneg _).trans h.norm_le
  have hy : 0 ≤ x + 4 * v * τ := by positivity
  have hDa : IsSelfAdjoint (∑ v, D v) := isSelfAdjoint_sum _ fun v _ ↦ hDs v
  have hluniv : l.toFinset = univ := eq_univ_iff_forall.2 fun k ↦ by simpa using hl' k
  set Φ : K → ℝ := fun k ↦ (x + 4 * v * τ) ^ ρ k / (ρ k).factorial with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k ↦ by positivity
  -- the on-site terms
  have h1 : ‖ManyBody.conjEvolution (∑ v, D v + ∑ k, g k) τ Z -
      ManyBody.conjEvolution (∑ v, D v) τ (ManyBody.conjEvolution (∑ k, g k) τ Z)‖ ≤
      (∑ k, 2 * γ * c * Φ k) * (τ ^ 2 / 2) := by
    refine norm_conjEvolution_add_sub_le hDa (isSelfAdjoint_sum _ fun k _ ↦ hgs k) hτ
      fun s hs s' hs' ↦ ?_
    have h2 := h.conjEvolution (D := fun _ ↦ 0) hx (fun _ ↦ zero_mem _)
      (fun _ ↦ IsSelfAdjoint.zero _) hg hgs hρ hv univ hs.1
    rw [sum_const_zero, zero_add] at h2
    have h3 := h2.conjEvolution (g := fun _ ↦ 0) (v := v) (by have := hs.1; positivity) hD hDs
      (fun _ ↦ zero_mem _) (fun _ ↦ IsSelfAdjoint.zero _) hρ (fun _ ↦ by simpa using hv0) univ hs'.1
    rw [sum_const_zero, add_zero] at h3
    have h4 := h3.mono (y := x + 4 * v * τ) (by have := hs.1; have := hs'.1; positivity) (by
      have h4 : 2 * v * s ≤ 2 * v * τ := by have := hs.2; gcongr
      have h5 : 2 * v * s' ≤ 2 * v * τ := by have := hs'.2.trans hs.2; gcongr
      linarith)
    set W := ManyBody.conjEvolution (∑ v, D v) s' (ManyBody.conjEvolution (∑ k, g k) s Z)
    rw [lie_sum_right, lie_sum_left]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
    have h6 : ⁅∑ v, D v, g k⁆ ∈ 𝔄.region (S k) := by
      have h7 : ∑ v ∈ S k, D v ∈ 𝔄.region (S k) :=
        sum_mem fun v hv ↦ 𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (hD v)
      have h8 : Commute (∑ v ∈ (S k)ᶜ, D v) (g k) := 𝔄.commute_of_disjoint disjoint_compl_left
        (sum_mem fun v hv ↦ 𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (hD v)) (hg k)
      have h9 : ⁅∑ v, D v, g k⁆ = (∑ v ∈ S k, D v) * g k - g k * ∑ v ∈ S k, D v := by
        rw [Ring.lie_def, ← sum_add_sum_compl (S k), add_mul, mul_add, h8.eq]
        abel
      rw [h9]
      exact sub_mem (mul_mem h7 (hg k)) (mul_mem (hg k) h7)
    refine (h4.norm_lie_le k _ le_rfl _ (region_le_dualRegion _ h6)).trans ?_
    have h7 := hγ k
    have := hΦ0 k
    gcongr
  -- the gates
  have h2 := norm_gateStep_sub_le h hx hg hgs hJ hρ hv hv0 hτ l hl
  rw [hluniv] at h2
  have h3 : ∑ k, ∑ k' ∈ near S k, (Φ k + Φ k') ≤ 2 * b * ∑ k, Φ k := by
    have h4 : ∑ k, ∑ k' ∈ near S k, Φ k ≤ b * ∑ k, Φ k := by
      rw [mul_sum]
      refine sum_le_sum fun k _ ↦ ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb k) (hΦ0 k)
    have h5 : ∑ k, ∑ k' ∈ near S k, Φ k' = ∑ k, ∑ k' ∈ near S k, Φ k :=
      sum_comm' fun k k' ↦ by simp [mem_near_comm (S := S) (j := k)]
    simp only [sum_add_distrib]
    rw [h5]
    linarith
  rw [productStep]
  calc _ ≤ ‖ManyBody.conjEvolution (∑ v, D v + ∑ k, g k) τ Z -
          ManyBody.conjEvolution (∑ v, D v) τ (ManyBody.conjEvolution (∑ k, g k) τ Z)‖ +
        ‖ManyBody.conjEvolution (∑ v, D v) τ (ManyBody.conjEvolution (∑ k, g k) τ Z) -
          ManyBody.conjEvolution (∑ v, D v) τ (gateStep g τ l Z)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (∑ k, 2 * γ * c * Φ k) * (τ ^ 2 / 2) +
        ∑ k, 4 * J ^ 2 * c * (∑ k' ∈ near S k, (Φ k + Φ k')) * (τ ^ 2 / 2) := by
        rw [← conjEvolution_sub, norm_conjEvolution hDa]
        exact add_le_add h1 h2
    _ = (2 * γ * c * ∑ k, Φ k) * (τ ^ 2 / 2) +
        4 * J ^ 2 * c * (∑ k, ∑ k' ∈ near S k, (Φ k + Φ k')) * (τ ^ 2 / 2) := by
        rw [← mul_sum, ← sum_mul, ← mul_sum]
    _ ≤ (2 * γ * c * ∑ k, Φ k) * (τ ^ 2 / 2) +
        4 * J ^ 2 * c * (2 * b * ∑ k, Φ k) * (τ ^ 2 / 2) := by gcongr
    _ = _ := by ring

end Step

/-! ### The product formula for a local observable -/

/-- **The error of the product formula for a local observable does not depend on the volume.** Let
`H = Σ_v D_v + Σ_k h_k` with self-adjoint terms, `D_v` localized at `v` and `h_k` in `S(k)`, let
every support meet at most `b` supports, and let `‖h_k‖ ≤ J` and `‖[Σ_v D_v, h_k]‖ ≤ γ`. Then `r`
steps of length `τ` of the first-order product formula, with one gate for each term `h_k` in any
order, reproduce the evolution of an observable `O` localized in `Y` for the time `t = r τ` up to

`‖O‖ t τ N₀ (4 b J² + γ) e^{2 b² J (t + τ)}`, `N₀` the number of supports that meet `Y`. -/
theorem norm_iterate_productStep_sub_le [DecidableEq K] {g : K → 𝒜}
    (hD : ∀ v, D v ∈ 𝔄.region {v}) (hDs : ∀ v, IsSelfAdjoint (D v))
    (hg : ∀ k, g k ∈ 𝔄.region (S k)) (hgs : ∀ k, IsSelfAdjoint (g k)) {J γ : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖g k‖ ≤ J) (hγ0 : 0 ≤ γ) (hγ : ∀ k, ‖⁅∑ v, D v, g k⁆‖ ≤ γ)
    {b : ℕ} (hb : ∀ j, (near S j).card ≤ b) {l : List K} (hl : l.Nodup) (hl' : ∀ k, k ∈ l)
    {O : 𝒜} (hO : O ∈ 𝔄.region Y) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) :
    ‖(productStep (∑ v, D v) g l τ)^[r] O -
        ManyBody.conjEvolution (∑ v, D v + ∑ k, g k) (r * τ) O‖ ≤
      ‖O‖ * (r * τ * τ * (reach S Y 0).card * (4 * b * J ^ 2 + γ) *
        Real.exp (2 * b ^ 2 * J * (r * τ + τ))) := by
  set H := ∑ v, D v + ∑ k, g k with hH
  have hDa : IsSelfAdjoint (∑ v, D v) := isSelfAdjoint_sum _ fun v _ ↦ hDs v
  have hv : ∀ j, ∑ k ∈ near S j, ‖g k‖ ≤ b * J := fun j ↦
    calc _ ≤ ∑ _k ∈ near S j, J := sum_le_sum fun k _ ↦ hJ k
      _ = (near S j).card * J := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb j) hJ0
  set y : ℝ := 2 * (b * J) * (r * τ + τ) with hy
  have hy0 : 0 ≤ y := by positivity
  -- for every cutoff of the distance
  have hR : ∀ R : ℕ, ‖(productStep (∑ v, D v) g l τ)^[r] O - ManyBody.conjEvolution H (r * τ) O‖ ≤
      r * (τ ^ 2 * ‖O‖ * (4 * b * J ^ 2 + γ) *
        ((reach S Y 0).card * Real.exp (b * y) + Fintype.card K * (y ^ R / R.factorial))) := by
    intro R
    have hstep : ∀ i : ℕ, i < r →
        ‖ManyBody.conjEvolution H τ (ManyBody.conjEvolution H (i * τ) O) -
          productStep (∑ v, D v) g l τ (ManyBody.conjEvolution H (i * τ) O)‖ ≤
        τ ^ 2 * ‖O‖ * (4 * b * J ^ 2 + γ) *
        ((reach S Y 0).card * Real.exp (b * y) + Fintype.card K * (y ^ R / R.factorial)) := by
      intro i hi
      have h1 := (isSpread_of_mem_region (S := S) hO R).conjEvolution le_rfl hD hDs hg hgs
        (fun j k hk ↦ depth_le_succ hk) hv univ (by positivity : 0 ≤ (i : ℝ) * τ)
      rw [zero_add] at h1
      have h2 := h1.norm_productStep_sub_le (by positivity) hD hDs hg hgs hJ hγ
        (fun j k hk ↦ depth_le_succ hk) hb hv (by positivity) hτ hl hl'
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h3 : 2 * (b * J) * (i * τ) + 4 * (b * J) * τ ≤ y := by
        have h4 : (i : ℝ) + 1 ≤ r := by exact_mod_cast hi
        have h5 : 0 ≤ (b : ℝ) * J * τ := by positivity
        rw [hy]
        nlinarith
      refine (sum_le_sum fun k _ ↦ ?_).trans (sum_pow_div_factorial_depth_le hb hy0 R)
      have h4 : 0 ≤ 2 * (b * J) * (i * τ) + 4 * (b * J) * τ := by positivity
      gcongr
    have hind : ∀ i : ℕ, i ≤ r →
        ‖(productStep (∑ v, D v) g l τ)^[i] O - ManyBody.conjEvolution H (i * τ) O‖ ≤
        i * (τ ^ 2 * ‖O‖ * (4 * b * J ^ 2 + γ) *
          ((reach S Y 0).card * Real.exp (b * y) + Fintype.card K * (y ^ R / R.factorial))) := by
      intro i
      induction i with
      | zero => intro _; simp [conjEvolution_zero]
      | succ i ih =>
        intro hi
        have h1 : ManyBody.conjEvolution H ((i + 1 : ℕ) * τ) O =
            ManyBody.conjEvolution H τ (ManyBody.conjEvolution H (i * τ) O) := by
          rw [← conjEvolution_add_time]
          congr 1
          push_cast
          ring
        rw [Function.iterate_succ_apply', h1]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (productStep (∑ v, D v) g l τ
          (ManyBody.conjEvolution H (i * τ) O)) _).trans ?_
        rw [← productStep_sub, norm_productStep hDa hgs, norm_sub_rev (productStep _ _ _ _ _)]
        refine (add_le_add (ih (by omega)) (hstep i (by omega))).trans (le_of_eq ?_)
        push_cast
        ring
    exact hind r le_rfl
  have hlim : Filter.Tendsto (fun R : ℕ ↦ r * (τ ^ 2 * ‖O‖ * (4 * b * J ^ 2 + γ) *
      ((reach S Y 0).card * Real.exp (b * y) + Fintype.card K * (y ^ R / R.factorial))))
      Filter.atTop (𝓝 (r * (τ ^ 2 * ‖O‖ * (4 * b * J ^ 2 + γ) *
        ((reach S Y 0).card * Real.exp (b * y) + Fintype.card K * 0)))) :=
    (((FloorSemiring.tendsto_pow_div_factorial_atTop y).const_mul _).const_add _).const_mul _
      |>.const_mul _
  refine (ge_of_tendsto' hlim hR).trans (le_of_eq ?_)
  rw [mul_zero, add_zero, hy]
  have h1 : (b : ℝ) * (2 * (b * J) * (r * τ + τ)) = 2 * b ^ 2 * J * (r * τ + τ) := by ring
  rw [h1]
  ring

end LocalNet

end ManyBody
