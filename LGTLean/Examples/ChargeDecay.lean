/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FillingGapTorus
import LGTLean.Models.YangMills.GaugeThermal
import LGTLean.Models.YangMills.TwistOperator
import LGTLean.Reduction.FamilyProjection
import LGTLean.Reduction.ThermalShift

/-!
# Charged operators in the Gibbs state of a lattice gauge theory with fermions

The Hamiltonian of a compact group of matrices with fermions on a finite lattice,

`H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`,

commutes with the number of fermions. At a positive temperature on a lattice of dimension one or
two this symmetry is not broken, for any values of the electric, magnetic and hopping couplings.

* `LGT.YangMills.IsLinkBasis.norm_mean_le_of_weightedNumber`: an operator that raises
  `Σ_v φ_v n_v` by `c` has a mean of absolute value at most
  `‖O‖ exp (-c + 2 N t₀ β₀ Σ_e (cosh (φ_x - φ_y) - 1))`, for all real weights `φ`.
* `LGT.YangMills.IsLinkBasis.norm_mean_le_of_shells`: decay for operators that move a charge from
  one set of vertices to another, on a lattice whose shells grow at most linearly.

## Method

This is the argument of Koma and Tasaki (arXiv:cond-mat/9709068v1) for the Hubbard model, who
follow McBryan and Spencer: a rotation `e^{Σ φ_v n_v}` with real weights multiplies `O` by `e^c`,
and changes the Hamiltonian by terms whose Hermitian part is `Σ_e (cosh (φ_x - φ_y) - 1) T_e`, with
the hopping terms `T_e`. The electric energy, the masses and the plaquette terms commute with the
numbers of fermions, are not changed, and leave no trace in the bound.

The operator `O` may contain operators of the links: the string `ψ†_x U ⋯ U ψ_y` moves one fermion
from `y` to `x`. Without operators of the links the charge must be neutral for the gauge group at
each vertex, as for the baryon operators of `SU(N)`; for a gauge group that contains the phases the
mean of such an operator vanishes by the Gauss law.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {par : V → m → ℂ} {N : m → ℕ} {f : κ → ℕ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

/-- **The weighted fermion number** `Σ_v φ_v n_v` of a configuration. -/
def weightedNumber (N : m → ℕ) (φ : V → ℝ) (x : E ⊕ V → κ × m) : ℝ :=
  ∑ v, φ v * N (x (.inr v)).2

/-- The unit `e^x`. -/
def expRealUnit (x : ℝ) : ℂˣ :=
  Units.mk0 (Real.exp x : ℂ) (Complex.ofReal_ne_zero.2 (Real.exp_pos x).ne')

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem prod_expRealUnit (φ : V → ℝ) (x : E ⊕ V → κ × m) :
    ∏ v, (expRealUnit (φ v) : ℂ) ^ N (x (.inr v)).2 = (Real.exp (weightedNumber N φ x) : ℂ) := by
  rw [weightedNumber, Real.exp_sum, Complex.ofReal_prod]
  refine prod_congr rfl fun v _ ↦ ?_
  change (Real.exp (φ v) : ℂ) ^ _ = _
  rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul, mul_comm]

/-- **The matrix elements of an operator with a phase** under the rotations `∏_v e^{φ_v n_v}` change
the weighted number by the logarithm of the phase. -/
theorem weightedNumber_sub_eq_of_isPhased {φ : V → ℝ} {c : ℝ}
    {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (h : IsPhased (twist bm N b Λ matter 1 fun v ↦ expRealUnit (φ v)).val (Real.exp c : ℂ) A)
    {x y : E ⊕ V → κ × m} (hxy : (𝐁).repr (A (𝐁 y)) x ≠ 0) :
    weightedNumber N φ x - weightedNumber N φ y = c := by
  set U := (twist bm N b Λ matter 1 fun v ↦ expRealUnit (φ v)).val with hU
  have hUb : ∀ k, U (𝐁 k) = (Real.exp (weightedNumber N φ k) : ℂ) • 𝐁 k := fun k ↦ by
    rw [hU, twist_one_left_basis, prod_expRealUnit]
  have hUd : U = diagonalEnd 𝐁 fun k ↦ (Real.exp (weightedNumber N φ k) : ℂ) :=
    (𝐁).ext fun k ↦ by rw [hUb, diagonalEnd_basis]
  have h1 := congrArg (fun v ↦ (𝐁).repr v x) (LinearMap.congr_fun h (𝐁 y))
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul, hUb] at h1
  rw [hUd, repr_diagonalEnd, ← mul_assoc] at h1
  have h2 := mul_right_cancel₀ hxy h1
  rw [← Complex.ofReal_mul, ← Real.exp_add] at h2
  have h3 := Real.exp_injective (Complex.ofReal_injective h2)
  linarith

variable (hF : IsFermionMatter bm matter τ par) (hN : IsNumberedMatter bm matter N) (r : V ↪ ℕ)

include hF hN

/-- **The terms change the weighted number** by nothing, for a plaquette, and by the difference of
the weights at the ends of the link, up to a sign, for a hopping term. -/
theorem abs_weightedNumber_sub_eq (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (φ : V → ℝ)
    (i : P ⊕ E) {x y : E ⊕ V → κ × m}
    (hxy : fermionCoupling b bm Λ matter τ r plaq β t i (ketL2 y) x ≠ 0) :
    |weightedNumber N φ x - weightedNumber N φ y| =
      Sum.elim (fun _ ↦ 0) (fun e ↦ |φ (Λ.src e) - φ (Λ.dst e)|) i := by
  classical
  let _ := rankOrder r
  set ζ : V → ℂˣ := fun v ↦ expRealUnit (φ v) with hζ
  -- the rotation of the matter
  have htw : (twist bm N b Λ matter 1 ζ).val =
      ((𝐒).matterRotation fun v ↦ numberUnit bm N (ζ v)).val := by
    have h1 : (𝐒).linkTranslation (1 : E → G) = 1 := by
      refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun e _ ↦ ?_).trans (one_pow _)
      change Units.map _ (((𝐒).link e).left 1) = 1
      rw [map_one, map_one]
    rw [twist, h1, mul_one]
  have hph : ∀ {x y : V} (l : Λ.Path x y), IsPhased (twist bm N b Λ matter 1 ζ).val
      (Real.exp (φ x - φ y) : ℂ) ((𝐒).fermionHopping τ l) := fun {x y} l ↦ by
    have h1 := (𝐒).isPhased_matterRotation_fermionHopping (u := fun v ↦ numberUnit bm N (ζ v))
      (ζ := ζ) (τ := τ) (fun v ↦ commute_numberUnit (hF.string_apply v))
      (fun v a ↦ hN.isPhased_creation (ζ v) v a) (fun v a ↦ hN.isPhased_annihilation (ζ v) v a) l
    rw [htw]
    convert h1 using 1
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    change _ = (Real.exp (φ x) : ℂ) * ((Real.exp (φ y) : ℝ) : ℂ)⁻¹
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.exp_neg, ← Real.exp_add, sub_eq_add_neg]
  have hloop : ∀ {x : V} (l : Λ.Path x x), IsPhased (twist bm N b Λ matter 1 ζ).val
      (Real.exp 0 : ℂ) ((𝐒).wilsonLoop l) := fun {x} l ↦ by
    rw [htw, Real.exp_zero, Complex.ofReal_one]
    exact IsPhased.of_commute ((𝐒).commute_matterRotation_wilsonLoop _ l)
  -- the matrix elements
  have h1 : fermionCoupling b bm Λ matter τ r plaq β t i (ketL2 y) x =
      Sum.elim β t i * (𝐁).repr (fermionTerm b bm Λ matter τ r plaq i (𝐁 y)) x +
        star (Sum.elim β t i) *
          (𝐁).repr (fermionTermAdjoint b bm Λ matter τ r plaq i (𝐁 y)) x := by
    refine (LocalCutoff.extendL2_ketL2_apply (hF.isL2Bounded_smul_add hU r _ i) x y).trans ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
  rw [h1] at hxy
  have h2 : (𝐁).repr (fermionTerm b bm Λ matter τ r plaq i (𝐁 y)) x ≠ 0 ∨
      (𝐁).repr (fermionTermAdjoint b bm Λ matter τ r plaq i (𝐁 y)) x ≠ 0 := by
    by_contra! h3
    rw [h3.1, h3.2, mul_zero, mul_zero, add_zero] at hxy
    exact hxy rfl
  rcases i with p | e
  · rcases h2 with h2 | h2 <;>
      rw [weightedNumber_sub_eq_of_isPhased (hloop _) h2] <;> exact abs_zero
  · rcases h2 with h2 | h2 <;> rw [weightedNumber_sub_eq_of_isPhased (hph _) h2]
    · rfl
    · exact abs_sub_comm _ _

omit hF in
/-- The gauge transformations do not change the numbers of fermions. -/
theorem number_eq_of_gaugeMatrices (g : V → G) (s : E ⊕ V) (x y : κ × m)
    (h : gaugeMatrices b bm Λ matter g s x y ≠ 0) :
    Sum.elim (fun _ ↦ 0) (fun _ ↦ (N x.2 : ℝ)) s =
      Sum.elim (fun _ ↦ 0) (fun _ ↦ (N y.2 : ℝ)) s := by
  rcases s with e | v
  · rfl
  · rw [gaugeMatrices_inr] at h
    exact congrArg Nat.cast (hN.charge v (g v) _ _ (right_ne_zero_of_mul h))

end MatterSites

open MatterSites MatterLattice GaugeSystem

/-- **The cost of a profile.** Let the links have two ends at the distances `a_e` and `b_e` from a
set, `|a_e - b_e| ≤ 1`, let `g` be the increments of a profile `H_k = Σ_{j < k} g_j`,
`0 ≤ g ≤ 1`, and let the number of links with `min (a_e, b_e) = k` be at most `A / g_k`. Then

`Σ_e (cosh (s H_{min (a_e, R)} - s H_{min (b_e, R)}) - 1) ≤ s² A H_R` for `|s| ≤ 1`. -/
theorem sum_cosh_profile_sub_one_le {E : Type*} [Fintype E] {a b : E → ℕ}
    (hab : ∀ e, a e ≤ b e + 1 ∧ b e ≤ a e + 1) {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    (hg1 : ∀ k, g k ≤ 1) {A : ℝ}
    (hA : ∀ k, #{e | min (a e) (b e) = k} * g k ≤ A) (R : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    ∑ e, (Real.cosh (s * ∑ j ∈ range (min (a e) R), g j - s * ∑ j ∈ range (min (b e) R), g j) - 1)
      ≤ s ^ 2 * A * ∑ j ∈ range R, g j := by
  classical
  have hcosh : ∀ u : ℝ, |u| ≤ 1 → Real.cosh u - 1 ≤ u ^ 2 := fun u hu ↦ by
    have h1 : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).2 hu
    have h2 := Real.abs_exp_sub_one_le (x := u ^ 2 / 2) (by
      rw [abs_of_nonneg (by positivity)]
      linarith)
    rw [abs_of_nonneg (a := u ^ 2 / 2) (by positivity)] at h2
    linarith [Real.cosh_le_exp_half_sq u, le_abs_self (Real.exp (u ^ 2 / 2) - 1)]
  have hstep : ∀ k, |s * ∑ j ∈ range (min (k + 1) R), g j - s * ∑ j ∈ range (min k R), g j| =
      if k < R then |s| * g k else 0 := fun k ↦ by
    split_ifs with hk
    · rw [min_eq_left (Nat.succ_le_of_lt hk), min_eq_left hk.le, sum_range_succ, ← mul_sub,
        add_sub_cancel_left, abs_mul, abs_of_nonneg (hg k)]
    · rw [min_eq_right (by omega), min_eq_right (by omega), sub_self, abs_zero]
  have hterm : ∀ e, Real.cosh (s * ∑ j ∈ range (min (a e) R), g j -
      s * ∑ j ∈ range (min (b e) R), g j) - 1 ≤
        ∑ k ∈ range R, if min (a e) (b e) = k then s ^ 2 * g k ^ 2 else 0 := fun e ↦ by
    rw [sum_ite_eq]
    have h0 : ∀ k, 0 ≤ if k ∈ range R then s ^ 2 * g k ^ 2 else 0 := fun k ↦ by
      split_ifs <;> positivity
    have hk : ∀ (u : ℝ) (k : ℕ), |u| = (if k < R then |s| * g k else 0) →
        Real.cosh u - 1 ≤ if k ∈ range R then s ^ 2 * g k ^ 2 else 0 := fun u k hu ↦ by
      have h1 : |u| ≤ 1 := by
        rw [hu]
        split_ifs
        · exact (mul_le_of_le_one_left (hg k) hs).trans (hg1 k)
        · exact zero_le_one
      refine (hcosh u h1).trans_eq ?_
      rw [← sq_abs, hu]
      simp only [mem_range]
      split_ifs
      · rw [mul_pow, sq_abs]
      · ring
    rcases lt_trichotomy (a e) (b e) with h | h | h
    · have h1 : b e = a e + 1 := le_antisymm (hab e).2 h
      rw [min_eq_left h.le, h1]
      exact hk _ _ (by rw [abs_sub_comm, hstep])
    · rw [h, sub_self, Real.cosh_zero, sub_self]
      exact h0 _
    · have h1 : a e = b e + 1 := le_antisymm (hab e).1 h
      rw [min_eq_right h.le, h1]
      exact hk _ _ (hstep _)
  refine (sum_le_sum fun e _ ↦ hterm e).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc (#{e | min (a e) (b e) = k} : ℝ) * (s ^ 2 * g k ^ 2) =
        s ^ 2 * g k * (#{e | min (a e) (b e) = k} * g k) := by ring
    _ ≤ s ^ 2 * g k * A := mul_le_mul_of_nonneg_left (hA k) (mul_nonneg (sq_nonneg s) (hg k))
    _ = _ := by ring

/-- **Charged operators at every coupling.** Let `ρ` be the Gibbs state on the gauge-invariant
states at the inverse temperature `β₀` of the Hamiltonian
`H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` of a compact
group of `N × N` matrices with fermions, `|t_e| ≤ t₀`. Let `O` be a bounded operator that raises
the weighted number `Σ_v φ_v n_v` by `c`. Then

`|ρ(O)| ≤ ‖O‖ exp (-c + 2 N t₀ β₀ Σ_e (cosh (φ_x - φ_y) - 1))`,

with the sum over the links `e = (x, y)`. The electric and magnetic couplings and the masses do not
enter. -/
theorem IsLinkBasis.norm_mean_le_of_weightedNumber {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm]
    [Module ℂ Mm] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {bm : Module.Basis m ℂ Mm}
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hc₀ : 0 < c₀) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {μ₀ : m} {V E P η : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E}
    {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {par : V → m → ℂ}
    {N : m → ℕ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {M : V → m → ℝ} {β : P → ℂ}
    {t : E → ℂ} {β₀ t₀ : ℝ} (hF : IsFermionMatter bm matter τ par)
    (hN : IsNumberedMatter bm matter N) (r : V ↪ ℕ) (ha : ∀ e, 0 ≤ a e) (hM : ∀ v ν, 0 ≤ M v ν)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (ht : ∀ e, ‖t e‖ ≤ t₀) (hβ₀ : 0 < β₀)
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam p : η → ℝ} {z : ℝ}
    (hψ : IsThermalFamily (latticeEnergy ev a M) (∑ i, fermionCoupling b bm Λ matter τ r plaq β t i)
      β₀ ψ lam p z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀)
    (hψc : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (φ : V → ℝ) {c : ℝ}
    {O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hO : ∀ x y, O (ketL2 y) x ≠ 0 → weightedNumber N φ x - weightedNumber N φ y = c) {x₀ : ℂ}
    (hx₀ : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x₀) :
    ‖x₀‖ ≤ ‖O‖ * Real.exp (-c + β₀ * (2 * Fintype.card n * t₀ *
      ∑ e, (Real.cosh (φ (Λ.src e) - φ (Λ.dst e)) - 1))) := by
  classical
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  set 𝒰 := physicalSymmetries b bm Λ matter o μ₀ with h𝒰
  have hstar := star_mem_physicalSymmetries (Λ := Λ) hl hr hF.unitary o μ₀
  have h𝓥 : ∀ x, x ∈ physicalSubspace b bm Λ matter o μ₀ ↔ fixedProjection 𝒰 x = x := fun x ↦
    (mem_physicalSubspace_iff_symmetries hl hr hF.unitary o μ₀).trans
      fixedProjection_apply_eq_self_iff.symm
  -- functions of the states of the sites that the projection does not change
  have hcons : ∀ {u : E ⊕ V → κ × m → ℝ},
      (∀ g s x y, gaugeMatrices b bm Λ matter g s x y ≠ 0 → u s x = u s y) →
      ∀ x y, fixedProjection 𝒰 (ketL2 y) x ≠ 0 → ∀ s, u s (x s) = u s (y s) :=
    fun {u} hu x y hxy s ↦ fixedProjection_conserve hstar (w := fun x ↦ u s (x s))
      (fun U hU x y h ↦ physicalSymmetries_conserve hl hr hF.unitary o μ₀ hu U hU x y s h) hxy
  have h1 := hψ.norm_mean_le_of_shift (P := fixedProjection 𝒰) (lvl := fun x ↦ ev x.1)
    (θ := weightedNumber N φ)
    (δ := Sum.elim (fun _ ↦ 0) fun e ↦ |φ (Λ.src e) - φ (Λ.dst e)|) (c := c) (O := O) hβ₀
    (fun x ↦ ?_) (fun i ↦ hF.isSelfAdjoint hf r i) (isStarProjection_fixedProjection _)
    (fun i ↦ (commute_fixedProjection hstar ?_).symm) (fun k ↦ (h𝓥 _).1 (hψP k))
    (fun x hx ↦ hψc x ((h𝓥 x).2 hx))
    (fun c ↦ ((hb.finite c).prod (Set.finite_univ (α := m))).subset fun x hx ↦
      ⟨hx, Set.mem_univ _⟩)
    (fun x y hxy s ↦ hcons (u := fun _ x ↦ ev x.1) (fun g s x y h ↦
      (eq_of_gaugeMatrices_ne_zero hT hb.casimir_eq h).1) x y hxy s) (fun x y hxy ↦ ?_)
    (fun x y hxy ↦ ?_) (fun i x y hxy ↦ abs_weightedNumber_sub_eq hF hN r hf φ i hxy) hO hx₀
  · refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ₀.le)
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Real.cosh_zero, sub_self, mul_zero, sum_const_zero,
      zero_add, Real.cosh_abs]
    rw [mul_sum]
    refine sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.one_le_cosh _))
    have ht₀ : 0 ≤ t₀ := (norm_nonneg _).trans (ht e)
    refine (norm_extendL2_le (by positivity) (hF.isL2Bounded_smul_add hf r _ (.inr e))).trans ?_
    calc 2 * ‖t e‖ * (Fintype.card n : ℝ) ≤ 2 * t₀ * Fintype.card n := by
          gcongr
          exact ht e
      _ = _ := by ring
  · exact add_nonneg (sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hb.ev_nonneg hc₀ _))
      (sum_nonneg fun v _ ↦ hM v _)
  · rintro _ (⟨v, g, rfl⟩ | ⟨s, rfl⟩)
    · exact (hF.commute_gaugeL2 hf r hl hr _ i).symm
    · exact (hF.commute_idleSign hf r o μ₀ s i).symm
  · have h2 := hcons (u := fun s x ↦ Sum.elim (fun e ↦ a e * ev x.1) (fun v ↦ M v x.2) s)
      (fun g s x y h ↦ by
        obtain ⟨h3, -, h4⟩ := eq_of_gaugeMatrices_ne_zero hT hb.casimir_eq h
        rcases s with e | v
        · simp only [Sum.elim_inl, h3]
        · exact_mod_cast h4 v rfl _ (hmass v (g v))) x y hxy
    exact congrArg₂ (· + ·) (sum_congr rfl fun e _ ↦ h2 (.inl e))
      (sum_congr rfl fun v _ ↦ h2 (.inr v))
  · have h2 := hcons (u := fun s x ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ (N x.2 : ℝ)) s)
      (number_eq_of_gaugeMatrices hN) x y hxy
    exact sum_congr rfl fun v _ ↦ congrArg (φ v * ·) (h2 (.inr v))

/-- **Decay of charged correlations on lattices with slowly growing shells**, at every coupling and
temperature. In the Gibbs state of `LGT.YangMills.IsLinkBasis.norm_mean_le_of_weightedNumber` let
`O` be a bounded operator that changes the numbers of fermions only in two sets `W₀` and `W₁` of
vertices, and raises the number in `W₁` by `q`. Let `δ` be a function on the vertices that is `0` on
`W₀`, at least `R` on `W₁`, and changes by at most one along a link. If `0 ≤ g_k ≤ 1` and the number
of links whose nearer end has `δ = k` is at most `A / g_k`, then

`|ρ(O)| ≤ ‖O‖ exp (-q² H_R / (4 (2 N t₀ β₀ A + |q|)))` with `H_R = Σ_{k < R} g_k`. -/
theorem IsLinkBasis.norm_mean_le_of_shells {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm]
    [Module ℂ Mm] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {bm : Module.Basis m ℂ Mm}
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hc₀ : 0 < c₀) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {μ₀ : m} {V E P η : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E}
    {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {par : V → m → ℂ}
    {N : m → ℕ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {M : V → m → ℝ} {β : P → ℂ}
    {t : E → ℂ} {β₀ t₀ : ℝ} (hF : IsFermionMatter bm matter τ par)
    (hN : IsNumberedMatter bm matter N) (r : V ↪ ℕ) (ha : ∀ e, 0 ≤ a e) (hM : ∀ v ν, 0 ≤ M v ν)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (ht : ∀ e, ‖t e‖ ≤ t₀) (hβ₀ : 0 < β₀)
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam p : η → ℝ} {z : ℝ}
    (hψ : IsThermalFamily (latticeEnergy ev a M) (∑ i, fermionCoupling b bm Λ matter τ r plaq β t i)
      β₀ ψ lam p z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀)
    (hψc : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    {W₀ W₁ : Finset V} {q : ℝ} {O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hO : ∀ x y, O (ketL2 y) x ≠ 0 →
      (∀ v, v ∉ W₀ → v ∉ W₁ → N (x (.inr v)).2 = N (y (.inr v)).2) ∧
        ∑ v ∈ W₁, ((N (x (.inr v)).2 : ℝ) - N (y (.inr v)).2) = q)
    {δ : V → ℕ} {R : ℕ} (hδ₀ : ∀ v ∈ W₀, δ v = 0) (hδ₁ : ∀ v ∈ W₁, R ≤ δ v)
    (hδ : ∀ e, δ (Λ.src e) ≤ δ (Λ.dst e) + 1 ∧ δ (Λ.dst e) ≤ δ (Λ.src e) + 1)
    {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hg1 : ∀ k, g k ≤ 1) {A : ℝ} (hA₀ : 0 ≤ A) (ht₀ : 0 ≤ t₀)
    (hA : ∀ k, #{e | min (δ (Λ.src e)) (δ (Λ.dst e)) = k} * g k ≤ A) {x₀ : ℂ}
    (hx₀ : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x₀) :
    ‖x₀‖ ≤ ‖O‖ * Real.exp (-(q ^ 2 / (4 * (2 * Fintype.card n * t₀ * β₀ * A + |q|)) *
      ∑ k ∈ range R, g k)) := by
  classical
  set K : ℝ := 2 * Fintype.card n * t₀ * β₀ * A with hK
  have hK₀ : 0 ≤ K := by positivity
  set H : ℝ := ∑ k ∈ range R, g k with hH
  have hH₀ : 0 ≤ H := sum_nonneg fun k _ ↦ hg k
  set s : ℝ := q / (2 * (K + |q|)) with hs
  have hs1 : |s| ≤ 1 := by
    rw [hs, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (K + |q|))]
    exact div_le_one_of_le₀ (by linarith [abs_nonneg q]) (by positivity)
  set φ : V → ℝ := fun v ↦ s * ∑ j ∈ range (min (δ v) R), g j with hφ
  have h1 := hb.norm_mean_le_of_weightedNumber hT hc₀ hf hF hN r ha hM hmass ht hβ₀ hψ hψP hψc φ
    (c := q * s * H) (O := O) (fun x y hxy ↦ ?_) hx₀
  · refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    have h2 := sum_cosh_profile_sub_one_le hδ hg hg1 hA R hs1
    have h3 : β₀ * (2 * Fintype.card n * t₀ *
        ∑ e, (Real.cosh (φ (Λ.src e) - φ (Λ.dst e)) - 1)) ≤ K * s ^ 2 * H :=
      calc _ ≤ β₀ * (2 * Fintype.card n * t₀ * (s ^ 2 * A * H)) := by gcongr
        _ = _ := by rw [hK]; ring
    have h4 : K * s ^ 2 - q * s ≤ -(q ^ 2 / (4 * (K + |q|))) := by
      rcases (add_nonneg hK₀ (abs_nonneg q)).eq_or_lt with h0 | h0
      · have hq : |q| = 0 := by linarith [abs_nonneg q]
        rw [hs, ← h0]
        simp
      · have h5 : K * s ^ 2 - q * s = -(q ^ 2 / (4 * (K + |q|))) -
            q ^ 2 * |q| / (4 * (K + |q|) ^ 2) := by
          rw [hs]
          field_simp
          ring
        rw [h5]
        exact sub_le_self _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h4 hH₀]
  · obtain ⟨h2, h3⟩ := hO x y hxy
    rw [weightedNumber, weightedNumber, ← sum_sub_distrib, ← h3, sum_mul, sum_mul]
    rw [← sum_subset (subset_univ W₁) fun v _ hv ↦ ?_]
    · refine sum_congr rfl fun v hv ↦ ?_
      rw [hφ]
      simp only [min_eq_right (hδ₁ v hv)]
      ring
    · by_cases hv0 : v ∈ W₀
      · simp only [hφ, hδ₀ v hv0, Nat.zero_min, range_zero, sum_empty, mul_zero, zero_mul,
          sub_self]
      · rw [h2 v hv0 hv, sub_self]

end YangMills

end LGT

end
