/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.PlaneState
import LGTLean.Examples.Z2Square.StaticCharges
import LGTLean.Net.DisjointStates
import LGTLean.Reduction.FiniteStatesLimit

/-!
# One static charge on the infinite plane

`H = κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v`, `J > 0`. The operators `A_v` commute with `H`, and
a static charge at `v` means `A_v = -1`. On a torus the charges come in pairs. With the critical
value `l` of the `ℤ₂` gauge theory we prove (`LGT.Z2.exists_isolatedCharge`):

* **for `κ < l |β|` a single charge can be isolated**: the energy of two charges is bounded for all
  distances and all tori, and on the infinite plane there is a state `ω_v` with one charge, at `v`,
  that is a limit of such pairs. It is invariant under the dynamics, and a ground state among the
  states with the same charges;
* **it is a sector of its own**: `ω_v` is disjoint from the vacuum `ω`, the gapped state of
  `LGT.Z2.exists_planeState`. No local operation, and no density matrix in the Hilbert space of the
  vacuum, gives a single charge;
* for `κ > l |β|` the energy of two charges grows at least linearly with their distance.

*Proof.* The state `ω_v` exists by compactness. The product of the `X_e` over the links that leave a
box is the product of the `A_u` in the box, a closed 't Hooft loop (`LGT.Z2.boxLoop`). It commutes
with every operator inside the box, and it is `1` in the vacuum and `-1` in `ω_v` if `v` is in the
box. So the two states differ at infinity (`ManyBody.areDisjoint_of_tendsto`).

**Limits.** For `κ > l |β|` a state of the plane with one charge exists too, by the same
compactness; only the energy distinguishes the phases, and it is that of the approximating states.
That `ω_v` is unique, or has a gap above it, is not proved. Nor is it that `ω_v` is a ground state
for all local operators, also those that change or move the charges.
Nothing is said about `κ = l |β|` and about a second field `h ≠ 0`.
-/

open Finset Filter ManyBody Topology
open scoped ComplexOrder InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

local notation "𝔼" => (ℤ × ℤ) × Bool

/-! ### The states with static charges on the torus -/

section Torus

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-- **A gauge transformation of a state with static charges** gives the product of the signs of the
charges at the vertices where it is `-1`. -/
theorem linkFun_gaugeAct_of_mem_chargeSpace {s : ZMod L × ZMod L → ℤˣ} {φ : 𝓗}
    (hφ : φ ∈ chargeSpace L s) (k : ZMod L × ZMod L → ℤˣ) (g : 𝒞) :
    linkFun φ (gaugeAct (Λ := squareTorus L) k g) =
      (((∏ u, if k u = -1 then s u else 1 : ℤˣ) : ℤ) : ℂ) * linkFun φ g := by
  have hs : ∀ a a' u : ℤˣ, (if a * a' = -1 then u else 1) =
      (if a = -1 then u else 1) * if a' = -1 then u else 1 := by decide
  let N : Submonoid (ZMod L × ZMod L → ℤˣ) :=
    { carrier := {k | ∀ g, linkFun φ (gaugeAct (Λ := squareTorus L) k g) =
        (((∏ u, if k u = -1 then s u else 1 : ℤˣ) : ℤ) : ℂ) * linkFun φ g}
      one_mem' := fun g ↦ by
        have h1 : (∏ u : ZMod L × ZMod L, if (1 : ZMod L × ZMod L → ℤˣ) u = -1 then s u else 1) =
          1 := prod_eq_one fun u _ ↦ ite_eq_right (by rw [Pi.one_apply]; decide)
        rw [gaugeAct_one, h1]
        simp
      mul_mem' := fun {k k'} hk hk' g ↦ by
        rw [← gaugeAct_gaugeAct, hk, hk']
        simp only [Pi.mul_apply, hs, prod_mul_distrib]
        push_cast
        ring }
  suffices h : k ∈ N from h g
  rw [← Finset.univ_prod_mulSingle k]
  refine Submonoid.prod_mem _ fun v _ ↦ ?_
  rcases Int.units_eq_one_or (k v) with hv | hv
  · rw [hv, Pi.mulSingle_one]
    exact one_mem _
  · intro g
    have h1 := congrFun (congrArg linkFun (mem_chargeSpace.1 hφ v)) g
    rw [linkFun_starOperator] at h1
    rw [hv, h1, prod_eq_single v, Pi.mulSingle_eq_same, ite_eq_left rfl, linkFun, map_smul]
    · rfl
    · intro u _ hu
      rw [Pi.mulSingle_eq_of_ne hu]
      exact ite_eq_right (by decide)
    · exact fun h ↦ (h (mem_univ _)).elim

/-- The states with given charges are preserved by the Hamiltonian. -/
theorem twoFieldHamiltonian_mem_chargeSpace {s : ZMod L × ZMod L → ℤˣ} {κ b J : ℝ} {φ : 𝓗}
    (hφ : φ ∈ chargeSpace L s) : twoFieldHamiltonian L κ b J (0 : ℝ) φ ∈ chargeSpace L s := by
  refine mem_chargeSpace.2 fun v ↦ ?_
  have hg : ∀ k k' : ZMod L × ZMod L → ℤˣ, Commute ((system (L := L)).gauge k : Module.End ℂ 𝓗)
      ((system (L := L)).gauge k' : Module.End ℂ 𝓗) := fun k k' ↦ by
    change _ * _ = _ * _
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, mul_comm]
  have h1 : Commute (starOperator L v) (toricCodeFieldHamiltonian L κ b J) :=
    (commute_gauge_hamiltonian (κ : ℂ) b _).sub_right
      ((Commute.sum_right _ _ _ fun v _ ↦ hg _ _).smul_right _)
  have h2 : twoFieldHamiltonian L κ b J (0 : ℝ) = toricCodeFieldHamiltonian L κ b J := by
    rw [twoFieldHamiltonian, Complex.ofReal_zero, zero_smul]
    exact LinearMap.ext fun x ↦ sub_zero _
  have h3 := LinearMap.congr_fun h1.eq φ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mem_chargeSpace.1 hφ v, map_smul] at h3
  rw [h2, h3]

/-- `A_v` is the product of the `X_e` of the links at `v`. -/
theorem starOperator_eq_localProduct (v : ZMod L × ZMod L) (φ : 𝓗) :
    starOperator L v φ = localProduct ∅ (starSet L v) φ := by
  refine linkFun_injective (funext fun g ↦ ?_)
  rw [linkFun_starOperator, linkFun_localProduct, signProduct, prod_empty, Complex.ofReal_one,
    one_mul]
  refine congrArg _ (funext fun e ↦ ?_)
  rw [gaugeAct_mulSingle, Pi.mul_apply, flipOn]
  split_ifs <;> simp

theorem torusState_injective : Function.Injective (torusState L) := fun φ φ' h ↦ by
  refine linkFun_injective (funext fun g ↦ ?_)
  have h1 := congrArg (fun x : ConfigL2 𝔼 ℤˣ ↦ x (extendConfig (torusLink L) g)) h
  simpa only [torusState, placeState_apply] using h1

variable (L) in
/-- The states of the torus with the static charges `s`, on the plane. -/
def chargedTorusSpace (s : ZMod L × ZMod L → ℤˣ) : Submodule ℂ (ConfigL2 𝔼 ℤˣ) :=
  (chargeSpace L s).map ((placeState (torusLink L)).comp (linkEquiv L).toLinearMap)

theorem mem_chargedTorusSpace {s : ZMod L × ZMod L → ℤˣ} {x : ConfigL2 𝔼 ℤˣ} :
    x ∈ chargedTorusSpace L s ↔ ∃ φ ∈ chargeSpace L s, torusState L φ = x := Iff.rfl

instance (s : ZMod L × ZMod L → ℤˣ) : FiniteDimensional ℂ (chargedTorusSpace L s) :=
  Submodule.finiteDimensional_of_le (S₂ := torusSpace L) fun x hx ↦ by
    obtain ⟨φ, -, rfl⟩ := mem_chargedTorusSpace.1 hx
    exact (mem_torusSpace L).2 ⟨φ, rfl⟩

/-- **The lowest energy bounds the quadratic form** on the states with the same charges. -/
theorem IsLowestChargeEnergy.le_inner {κ b J E : ℝ} {s : ZMod L × ZMod L → ℤˣ} (hL : 2 ≤ L)
    (h : IsLowestChargeEnergy L κ b J s E) {x : ConfigL2 𝔼 ℤˣ} (hx : x ∈ chargedTorusSpace L s) :
    E * ‖x‖ ^ 2 ≤
      (⟪x, Potential.totalOn (torusWindow L) (torusPotential L κ b J 0) x⟫_ℂ).re := by
  set H := Potential.totalOn (torusWindow L) (torusPotential L κ b J 0) with hH
  set K := chargedTorusSpace L s with hK
  have hHK : ∀ y ∈ K, H y ∈ K := fun y hy ↦ by
    obtain ⟨φ, hφ, rfl⟩ := mem_chargedTorusSpace.1 hy
    rw [hH, totalOn_torusState L hL]
    exact mem_chargedTorusSpace.2 ⟨_, twoFieldHamiltonian_mem_chargeSpace hφ, rfl⟩
  set T : K →ₗ[ℂ] K := (H : ConfigL2 𝔼 ℤˣ →ₗ[ℂ] ConfigL2 𝔼 ℤˣ).restrict hHK with hT
  have hsym : (H : ConfigL2 𝔼 ℤˣ →ₗ[ℂ] ConfigL2 𝔼 ℤˣ).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (Potential.isSelfAdjoint_totalOn
      (isFiniteRange_shiftPotential (isNearShift_torusShift L) κ b J 0).star_eq _)
  have hTs : T.IsSymmetric := fun y z ↦ hsym y z
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hne : Nontrivial K := ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
  -- the lowest value of the quadratic form is an eigenvalue
  have h1 := hTs.hasEigenvalue_iInf_of_finiteDimensional
  set m : ℝ := ⨅ y : {y : K // y ≠ 0}, RCLike.re ⟪T y, y⟫_ℂ / ‖(y : K)‖ ^ 2 with hm
  obtain ⟨y, hy⟩ := h1.exists_hasEigenvector
  obtain ⟨φ, hφ, hφy⟩ := mem_chargedTorusSpace.1 y.property
  have h2 : E ≤ m := by
    refine h.2 ⟨φ, hφ, fun h0 ↦ hy.2 (Subtype.ext ?_), torusState_injective ?_⟩
    · rw [← hφy, h0, torusState, show linkFun (0 : 𝓗) = 0 from map_zero linkFunHom, map_zero]
      rfl
    · have h3 := congrArg Subtype.val hy.apply_eq_smul
      change H (y : ConfigL2 𝔼 ℤˣ) = (m : ℂ) • (y : ConfigL2 𝔼 ℤˣ) at h3
      rw [← hφy, hH, totalOn_torusState L hL] at h3
      rw [h3, torusState, torusState, linkFun_smul, map_smul]
  have hb : BddBelow (Set.range fun y : {y : K // y ≠ 0} ↦
      RCLike.re ⟪T y, y⟫_ℂ / ‖(y : K)‖ ^ 2) := by
    refine ⟨-‖H‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy0 : 0 < ‖(y : K)‖ := norm_pos_iff.2 y.property
    dsimp only
    rw [le_div_iff₀ (by positivity)]
    have h3 : ‖⟪T y, (y : K)⟫_ℂ‖ ≤ ‖H‖ * ‖(y : K)‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
    have h4 := (abs_le.1 (RCLike.abs_re_le_norm ⟪T y, (y : K)⟫_ℂ)).1
    linarith
  have h3 : m ≤ RCLike.re ⟪T ⟨x, hx⟩, (⟨x, hx⟩ : K)⟫_ℂ / ‖(⟨x, hx⟩ : K)‖ ^ 2 :=
    ciInf_le hb (⟨⟨x, hx⟩, fun h ↦ hx0 (congrArg Subtype.val h)⟩ : {y : K // y ≠ 0})
  have hx1 : 0 < ‖(⟨x, hx⟩ : K)‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0 : 0 < ‖x‖) 2
  rw [le_div_iff₀ hx1] at h3
  have h4 : RCLike.re ⟪T ⟨x, hx⟩, (⟨x, hx⟩ : K)⟫_ℂ = (⟪x, H x⟫_ℂ).re := by
    change (⟪H x, x⟫_ℂ).re = _
    rw [← inner_conj_symm, Complex.conj_re]
  rw [h4] at h3
  exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h3

end Torus

/-! ### The operators `A_v` and the loops on the plane -/

/-- **The operator `A_v` on the plane**: the product of the `X_e` of the four links at `v`. -/
def planeStar (v : ℤ × ℤ) : quasiLocalStarAlgebra 𝔼 ℤˣ :=
  ⟨signFlip ∅ (shiftStar (Equiv.addRight 1) v),
    LocalNet.region_le_quasiLocal _ _ (signFlip_mem_region _ _)⟩

/-- The vertices with coordinates of at most `R`. -/
def boxVertices (R : ℕ) : Finset (ℤ × ℤ) := Icc (-(R : ℤ)) R ×ˢ Icc (-(R : ℤ)) R

theorem mem_boxVertices {R : ℕ} {v : ℤ × ℤ} :
    v ∈ boxVertices R ↔ v.1.natAbs ≤ R ∧ v.2.natAbs ≤ R := by
  rw [boxVertices, mem_product, mem_Icc, mem_Icc]
  omega

/-- The end of a link of the plane. -/
def linkEnd (e : 𝔼) : ℤ × ℤ := if e.2 then (e.1.1, e.1.2 + 1) else (e.1.1 + 1, e.1.2)

/-- The links that leave the box. -/
def boxCut (R : ℕ) : Finset 𝔼 :=
  (boxVertices (R + 1) ×ˢ (univ : Finset Bool)).filter fun e ↦
    ¬(e.1 ∈ boxVertices R ↔ linkEnd e ∈ boxVertices R)

theorem mem_boxCut {R : ℕ} {e : 𝔼} :
    e ∈ boxCut R ↔ ¬(e.1 ∈ boxVertices R ↔ linkEnd e ∈ boxVertices R) := by
  rw [boxCut, mem_filter, and_iff_right_iff_imp]
  intro h
  refine mem_product.2 ⟨?_, mem_univ _⟩
  obtain ⟨⟨x, y⟩, i⟩ := e
  rw [mem_boxVertices, mem_boxVertices] at h
  rw [mem_boxVertices]
  cases i <;> simp only [linkEnd, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> omega

/-- **The closed 't Hooft loop** around the box: the product of the `X_e` of the links that leave
the box. It measures the parity of the charge in the box. -/
def boxLoop (R : ℕ) : quasiLocalStarAlgebra 𝔼 ℤˣ :=
  ⟨signFlip ∅ (boxCut R), LocalNet.region_le_quasiLocal _ _ (signFlip_mem_region _ _)⟩

theorem norm_boxLoop_le (R : ℕ) : ‖boxLoop R‖ ≤ 1 := norm_signFlip_le _ _

theorem star_boxLoop (R : ℕ) : star (boxLoop R) = boxLoop R :=
  Subtype.ext (star_signFlip (.inl rfl))

theorem boxLoop_mul_self (R : ℕ) : boxLoop R * boxLoop R = 1 := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ ?_))
  change signFlip ∅ (boxCut R) (signFlip ∅ (boxCut R) f) x = f x
  rw [signFlip_apply, signFlip_apply, signAt_empty, signAt_empty, one_mul, one_mul, mul_assoc,
    flipAt_mul_self, mul_one]

/-- **The loop commutes with the operators in the box.** -/
theorem commute_boxLoop {S₀ : Finset 𝔼} {X : quasiLocalStarAlgebra 𝔼 ℤˣ}
    (hX : X.val ∈ (configNet 𝔼 ℤˣ).region S₀) {R : ℕ}
    (hR : ∀ e ∈ S₀, linkDistance e + 1 ≤ R) : boxLoop R * X = X * boxLoop R := by
  refine Subtype.ext ?_
  have h1 := signFlip_mem_region (∅ : Finset 𝔼) (boxCut R)
  rw [empty_union] at h1
  refine ((configNet 𝔼 ℤˣ).commute_of_disjoint (disjoint_left.2 fun e he heS ↦ ?_) h1 hX).eq
  have h2 := hR e heS
  rw [linkDistance] at h2
  refine mem_boxCut.1 he (iff_of_true (mem_boxVertices.2 ?_) (mem_boxVertices.2 ?_))
  · omega
  · obtain ⟨⟨x, y⟩, i⟩ := e
    cases i <;> simp only [linkEnd, Bool.false_eq_true, ite_true, ite_false] at h2 ⊢ <;> omega

theorem tendsto_commutator_boxLoop {X : quasiLocalStarAlgebra 𝔼 ℤˣ}
    (hX : X ∈ {X : quasiLocalStarAlgebra 𝔼 ℤˣ | ∃ S₀, X.val ∈ (configNet 𝔼 ℤˣ).region S₀}) :
    Tendsto (fun R ↦ boxLoop R * X - X * boxLoop R) atTop (𝓝 0) := by
  obtain ⟨S₀, hS⟩ := hX
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (S₀.sup linkDistance + 1)] with R hR
  rw [commute_boxLoop hS fun e he ↦ (Nat.add_le_add_right (Finset.le_sup he) 1).trans hR, sub_self]

/-- A sharp value `±1` of the loops in a state. -/
theorem apply_sub_smul_eq_zero {ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) {R : ℕ}
    {z : ℂ} (hz : z = 1 ∨ z = -1) (h : ω (boxLoop R) = z) :
    ω (star (boxLoop R - z • 1) * (boxLoop R - z • 1)) = 0 := by
  have hz1 : (starRingEnd ℂ) z = z := by rcases hz with rfl | rfl <;> simp
  have hz2 : z * z = 1 := by rcases hz with rfl | rfl <;> norm_num
  have h2 : star (boxLoop R - z • 1) * (boxLoop R - z • 1) = (2 : ℂ) • 1 - (2 * z) • boxLoop R := by
    rw [star_sub, star_smul, star_one, star_boxLoop, ← starRingEnd_apply, hz1, sub_mul, mul_sub,
      mul_sub, boxLoop_mul_self, smul_one_mul, mul_smul_one, smul_one_mul, smul_smul, hz2]
    module
  rw [h2, map_sub, map_smul, map_smul, h1, h, smul_eq_mul, smul_eq_mul]
  linear_combination -2 * hz2

/-! ### The loops and the operators `A_v` on the torus -/

section TorusLoop

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

variable (L) in
/-- The links of the torus with one end in the box. -/
def torusCut (R : ℕ) : Finset ((ZMod L × ZMod L) × Bool) :=
  univ.filter fun e ↦ ¬(torusVertex L ((squareTorus L).src e) ∈ boxVertices R ↔
    torusVertex L ((squareTorus L).dst e) ∈ boxVertices R)

/-- The coordinates in the box do not see the seam. -/
theorem natAbs_centred_add_one_le {R : ℕ} (hL : 2 * R + 6 < L) (x : ZMod L) :
    (centred L (x + 1)).natAbs ≤ R ↔ (centred L x + 1).natAbs ≤ R := by
  by_cases h : 2 * (centred L x).natAbs + 2 < L
  · rw [← torusShift_centred, torusShift_eq L h]
  · have h1 := (isNearShift_torusShift L (centred L x)).2
    rw [torusShift_centred] at h1
    omega

theorem map_torusCut {R : ℕ} (hL : 2 * R + 6 < L) :
    (torusCut L R).map (torusLink L) = boxCut R := by
  have hend : ∀ e : (ZMod L × ZMod L) × Bool, torusVertex L ((squareTorus L).dst e) ∈
      boxVertices R ↔ linkEnd (torusLink L e) ∈ boxVertices R := by
    rintro ⟨⟨x, y⟩, i⟩
    rw [mem_boxVertices, mem_boxVertices]
    cases i
    · exact and_congr (natAbs_centred_add_one_le hL x) Iff.rfl
    · exact and_congr Iff.rfl (natAbs_centred_add_one_le hL y)
  ext e
  constructor
  · intro he
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    have h1 := (mem_filter.1 he').2
    rw [hend] at h1
    exact mem_boxCut.2 h1
  · intro he
    have h1 := (mem_product.1 (mem_filter.1 he).1).1
    rw [mem_boxVertices] at h1
    obtain ⟨e', -, rfl⟩ := mem_map.1 (mem_torusWindow L (e := e) (by omega) (by omega))
    refine mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [hend]
    exact mem_boxCut.1 he

/-- **The loop gives the sign of the charge in the box**, on the states with static charges. -/
theorem boxLoop_torusState {R : ℕ} (hL : 2 * R + 6 < L) {s : ZMod L × ZMod L → ℤˣ} {φ : 𝓗}
    (hφ : φ ∈ chargeSpace L s) : (boxLoop R).val (torusState L φ) =
      (((∏ u, if torusVertex L u ∈ boxVertices R then s u else 1 : ℤˣ) : ℤ) : ℂ) •
        torusState L φ := by
  set k : ZMod L × ZMod L → ℤˣ := fun u ↦ if torusVertex L u ∈ boxVertices R then -1 else 1 with hk
  change signFlip ∅ (boxCut R) (torusState L φ) = _
  rw [← map_torusCut hL, show (∅ : Finset 𝔼) =
    (∅ : Finset ((ZMod L × ZMod L) × Bool)).map (torusLink L) from rfl, signFlip_torusState]
  have h1 : localProduct ∅ (torusCut L R) φ =
      (((∏ u, if torusVertex L u ∈ boxVertices R then s u else 1 : ℤˣ) : ℤ) : ℂ) • φ := by
    refine linkFun_injective (funext fun g ↦ ?_)
    rw [linkFun_localProduct, signProduct, prod_empty, Complex.ofReal_one, one_mul, linkFun_smul]
    have h2 : g * flipOn (torusCut L R) = gaugeAct (Λ := squareTorus L) k g := funext fun e ↦ by
      rw [Pi.mul_apply, flipOn, gaugeAct, torusCut]
      simp only [mem_filter, mem_univ, true_and, hk]
      by_cases h3 : torusVertex L ((squareTorus L).src e) ∈ boxVertices R <;>
        by_cases h4 : torusVertex L ((squareTorus L).dst e) ∈ boxVertices R <;>
        simp [h3, h4]
    rw [h2, linkFun_gaugeAct_of_mem_chargeSpace hφ, Pi.smul_apply, smul_eq_mul]
    congr 3
    refine prod_congr rfl fun u _ ↦ ?_
    rw [hk]
    dsimp only
    by_cases h3 : torusVertex L u ∈ boxVertices R
    · simp [h3]
    · simp [h3, show (1 : ℤˣ) ≠ -1 by decide]
  rw [h1, torusState, torusState, linkFun_smul, map_smul]

/-- Near the origin the stars of the torus are those of the plane. -/
theorem map_starSet_eq {u : ZMod L × ZMod L} (h1 : 2 * (torusVertex L u).1.natAbs + 2 < L)
    (h2 : 2 * (torusVertex L u).2.natAbs + 2 < L) :
    (starSet L u).map (torusLink L) = shiftStar (Equiv.addRight 1) (torusVertex L u) := by
  rw [map_starSet, shiftStar, shiftStar, torusShift_symm_eq L h1, torusShift_symm_eq L h2]
  rfl

theorem starOperator_torusState (u : ZMod L × ZMod L) (φ : 𝓗) :
    torusState L (starOperator L u φ) =
      signFlip ∅ ((starSet L u).map (torusLink L)) (torusState L φ) := by
  rw [starOperator_eq_localProduct, ← signFlip_torusState]
  rfl

/-- The operator `A_v` of the plane on the states of a large torus. -/
theorem planeStar_torusState {v : ℤ × ℤ} (h1 : 2 * v.1.natAbs + 2 < L)
    (h2 : 2 * v.2.natAbs + 2 < L) {s : ZMod L × ZMod L → ℤˣ} {φ : 𝓗} (hφ : φ ∈ chargeSpace L s) :
    (planeStar v).val (torusState L φ) =
      ((s ((v.1 : ZMod L), (v.2 : ZMod L)) : ℤ) : ℂ) • torusState L φ := by
  have h3 : torusVertex L ((v.1 : ZMod L), (v.2 : ZMod L)) = v :=
    Prod.ext (centred_intCast L (by omega)) (centred_intCast L (by omega))
  have h4 := map_starSet_eq (L := L) (u := ((v.1 : ZMod L), (v.2 : ZMod L)))
    (by rw [h3]; exact h1) (by rw [h3]; exact h2)
  rw [h3] at h4
  change signFlip ∅ (shiftStar (Equiv.addRight 1) v) _ = _
  rw [← h4, ← starOperator_torusState, mem_chargeSpace.1 hφ, torusState, torusState, linkFun_smul,
    map_smul]

/-- **Local operators that commute with all `A_v` preserve the static charges** of the states of
large tori. -/
theorem apply_mem_chargedTorusSpace {S₀ : Finset 𝔼} {r : ℕ} (hS : ∀ e ∈ S₀, linkDistance e ≤ r)
    (hL : 2 * r + 6 < L) {X : quasiLocalStarAlgebra 𝔼 ℤˣ}
    (hX : X.val ∈ (configNet 𝔼 ℤˣ).region S₀) (hc : ∀ v, Commute (planeStar v) X)
    {s : ZMod L × ZMod L → ℤˣ} {x : ConfigL2 𝔼 ℤˣ} (hx : x ∈ chargedTorusSpace L s) :
    X.val x ∈ chargedTorusSpace L s := by
  obtain ⟨φ, hφ, rfl⟩ := mem_chargedTorusSpace.1 hx
  have hw : S₀ ⊆ torusWindow L := fun e he ↦ by
    have h1 := hS e he
    rw [linkDistance] at h1
    exact mem_torusWindow L (by omega) (by omega)
  obtain ⟨φ', hφ'⟩ := (mem_torusSpace L).1 (apply_torusState_mem L hw hX φ)
  refine mem_chargedTorusSpace.2 ⟨φ', mem_chargeSpace.2 fun u ↦ torusState_injective ?_, hφ'⟩
  have hcomm : signFlip ∅ ((starSet L u).map (torusLink L)) * X.val =
      X.val * signFlip ∅ ((starSet L u).map (torusLink L)) := by
    by_cases hd : Disjoint ((starSet L u).map (torusLink L)) S₀
    · have h1 := signFlip_mem_region (∅ : Finset 𝔼) ((starSet L u).map (torusLink L))
      rw [empty_union] at h1
      exact ((configNet 𝔼 ℤˣ).commute_of_disjoint hd h1 hX).eq
    · obtain ⟨e, he, heS⟩ := not_disjoint_iff.1 hd
      have h1 := hS e heS
      rw [linkDistance] at h1
      rw [map_starSet] at he
      have h2 := (isNearShift_torusShift L).symm (torusVertex L u).1
      have h3 := (isNearShift_torusShift L).symm (torusVertex L u).2
      have h4 : (torusVertex L u).1.natAbs ≤ r + 1 ∧ (torusVertex L u).2.natAbs ≤ r + 1 := by
        rcases mem_shiftStar he with rfl | rfl | rfl | rfl <;> dsimp only at h1 <;> omega
      rw [map_starSet_eq (by omega) (by omega)]
      exact congrArg Subtype.val (hc (torusVertex L u)).eq
  rw [starOperator_torusState, hφ', ← mul_apply_eq_comp, hcomm, mul_apply_eq_comp,
    ← starOperator_torusState, mem_chargeSpace.1 hφ]
  have hsm : ∀ ξ : 𝓗, torusState L (((s u : ℤ) : ℂ) • ξ) =
      ((s u : ℤ) : ℂ) • torusState L ξ := fun ξ ↦ by
    rw [torusState, torusState, linkFun_smul, map_smul]
  rw [hsm, hsm, map_smul, hφ']

end TorusLoop

/-! ### States of the plane with static charges -/

/-- **A ground state of the plane with the static charges `s`**, at `h = 0`: a state `ω` that is
invariant under the dynamics, with `A_v = s_v` for all `v`, and with `ω(O* [H, O]) ≥ 0` for every
local operator `O` that commutes with all `A_v`, that is, that does not change the charges. -/
structure IsStaticGroundState (κ b J : ℝ) (s : ℤ × ℤ → ℤˣ)
    (ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ) : Prop where
  /-- The state is normalized. -/
  map_one : ω 1 = 1
  /-- The state is invariant. -/
  invariant : ∀ t X, ω ((isDecayingPotential_plane κ b J 0).starDynamics (fun _ _ ↦ 0) t X) = ω X
  /-- The charges. -/
  charge : ∀ v, ω (planeStar v) = ((s v : ℤ) : ℂ)
  /-- The energy is lowest among the states with the same charges. -/
  nonneg : ∀ p ∈ localCommutators (planePotential κ b J 0), (∀ v, Commute (planeStar v) p.1) →
    0 ≤ (ω (star p.1 * p.2)).re

/-- One charge at the vertex `v` of the plane. -/
def oneCharge (v u : ℤ × ℤ) : ℤˣ := if u = v then -1 else 1

section Sequence

variable {κ b J : ℝ} {L : ℕ → ℕ} [∀ n, NeZero (L n)]
  {ψ : ∀ n, StateSpace (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool)}
  {s : ∀ n, ZMod (L n) × ZMod (L n) → ℤˣ} {E : ℕ → ℝ}
  {ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ}

/-- **A limit of lowest states with static charges** is a ground state with static charges. -/
theorem isStaticGroundState_of_tendsto (hL : Tendsto L atTop atTop) (hL2 : ∀ n, 2 ≤ L n)
    (hE : ∀ n, IsLowestChargeEnergy (L n) κ b J (s n) (E n))
    (hψs : ∀ n, ψ n ∈ chargeSpace (L n) (s n)) (hψ1 : ∀ n, ‖torusState (L n) (ψ n)‖ = 1)
    (hψE : ∀ n, twoFieldHamiltonian (L n) κ b J (0 : ℝ) (ψ n) = (E n : ℂ) • ψ n)
    {s₀ : ℤ × ℤ → ℤˣ}
    (hs : ∀ v : ℤ × ℤ, ∀ᶠ n in atTop, s n ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) = s₀ v)
    (hω1 : ω 1 = 1) (hω : ∀ X, Tendsto (fun n ↦ ⟪torusState (L n) (ψ n),
      X.val (torusState (L n) (ψ n))⟫_ℂ) atTop (𝓝 (ω X))) : IsStaticGroundState κ b J s₀ ω := by
  have hconv := convergesLocally_torusPotential κ b J 0 hL
  have hψe : ∀ n, Potential.totalOn (torusWindow (L n)) (torusPotential (L n) κ b J 0)
      (torusState (L n) (ψ n)) = (E n : ℂ) • torusState (L n) (ψ n) := fun n ↦ by
    rw [totalOn_torusState (L n) (hL2 n), hψE, torusState, torusState, linkFun_smul, map_smul]
  have hin : ∀ n, ⟪torusState (L n) (ψ n), torusState (L n) (ψ n)⟫_ℂ = 1 := fun n ↦ by
    rw [inner_self_eq_norm_sq_to_K, hψ1]
    simp
  refine ⟨hω1, (hconv.isVacuumLimit hψe hψ1 hω).apply_eq, fun v ↦ ?_, fun p hp hc ↦ ?_⟩
  · refine tendsto_nhds_unique (hω _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hs v, hL.eventually_ge_atTop (2 * (v.1.natAbs + v.2.natAbs) + 3)] with n hn hn'
    rw [planeStar_torusState (by omega) (by omega) (hψs n), hn, inner_smul_right, hin, mul_one]
  · refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hω _)) ?_
    obtain ⟨⟨S₀, hS₀⟩, -⟩ := id hp
    filter_upwards [hconv.eventually_mem_generator_graph hψe hp,
      hL.eventually_ge_atTop (2 * S₀.sup linkDistance + 7)] with n hn hn'
    rw [mem_generator_graph_rotate_onSiteFlow_zero_iff] at hn
    have h1 := apply_mem_chargedTorusSpace (L := L n) (fun e he ↦ Finset.le_sup he) (by omega) hS₀
      hc (mem_chargedTorusSpace.2 ⟨ψ n, hψs n, rfl⟩)
    have h2 := (hE n).le_inner (hL2 n) h1
    have h3 : ⟪torusState (L n) (ψ n), (star p.1 * p.2).val (torusState (L n) (ψ n))⟫_ℂ =
        ⟪p.1.val (torusState (L n) (ψ n)), Potential.totalOn (torusWindow (L n))
          (torusPotential (L n) κ b J 0) (p.1.val (torusState (L n) (ψ n))) -
            (E n : ℂ) • p.1.val (torusState (L n) (ψ n))⟫_ℂ := by
      change ⟪_, (star p.1.val * p.2.val) _⟫_ℂ = _
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      exact congrArg (fun y ↦ ⟪p.1.val (torusState (L n) (ψ n)), y⟫_ℂ) hn
    change 0 ≤ (⟪torusState (L n) (ψ n), (star p.1 * p.2).val (torusState (L n) (ψ n))⟫_ℂ).re
    rw [h3, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
    have h4 : ((E n : ℂ) * ((‖p.1.val (torusState (L n) (ψ n))‖ : ℂ) ^ 2)).re =
        E n * ‖p.1.val (torusState (L n) (ψ n))‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact sub_nonneg.2 (h4.trans_le h2)

/-- The value of the loops in the limit. -/
theorem apply_boxLoop_of_tendsto (hL : Tendsto L atTop atTop)
    (hψs : ∀ n, ψ n ∈ chargeSpace (L n) (s n)) (hψ1 : ∀ n, ‖torusState (L n) (ψ n)‖ = 1)
    (hω : ∀ X, Tendsto (fun n ↦ ⟪torusState (L n) (ψ n), X.val (torusState (L n) (ψ n))⟫_ℂ) atTop
      (𝓝 (ω X))) {R : ℕ} {z : ℤˣ}
    (hz : ∀ᶠ n in atTop, ∏ u, (if torusVertex (L n) u ∈ boxVertices R then s n u else 1) = z) :
    ω (boxLoop R) = ((z : ℤ) : ℂ) := by
  refine tendsto_nhds_unique (hω _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hz, hL.eventually_ge_atTop (2 * R + 7)] with n hn hn'
  rw [boxLoop_torusState (by omega) (hψs n), hn, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]
  simp

end Sequence

/-- The sign of the charge in a box with one of the two charges. -/
theorem prod_pairCharge_box {L : ℕ} [NeZero L] {R : ℕ} {v w : ZMod L × ZMod L}
    (hv : torusVertex L v ∈ boxVertices R) (hw : torusVertex L w ∉ boxVertices R) :
    ∏ u, (if torusVertex L u ∈ boxVertices R then pairCharge v w u else 1) = -1 := by
  rw [prod_eq_single v (fun u _ hu ↦ ?_) fun h ↦ (h (mem_univ _)).elim, ite_eq_left hv, pairCharge,
    ite_eq_left (.inl rfl)]
  by_cases h : torusVertex L u ∈ boxVertices R
  · rw [ite_eq_left h, pairCharge, ite_eq_right]
    rintro (h' | rfl)
    exacts [hu h', hw h]
  · exact ite_eq_right h

/-- The lowest energy is attained by a state of norm one. -/
theorem IsLowestChargeEnergy.exists_state {L : ℕ} [NeZero L] {κ b J E : ℝ}
    {s : ZMod L × ZMod L → ℤˣ} (h : IsLowestChargeEnergy L κ b J s E) :
    ∃ ψ ∈ chargeSpace L s, ‖torusState L ψ‖ = 1 ∧
      twoFieldHamiltonian L κ b J (0 : ℝ) ψ = (E : ℂ) • ψ := by
  obtain ⟨φ, hφ, hφ0, hE⟩ := h.1
  have h0 : ‖torusState L φ‖ ≠ 0 := fun h0 ↦ hφ0 (torusState_injective (by
    rw [norm_eq_zero.1 h0, torusState,
      show linkFun (0 : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) = 0 from
        map_zero linkFunHom, map_zero]))
  refine ⟨((‖torusState L φ‖⁻¹ : ℝ) : ℂ) • φ, Submodule.smul_mem _ _ hφ, ?_, ?_⟩
  · rw [torusState, linkFun_smul, map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ h0
  · rw [map_smul, hE, smul_comm]

/-- **A state with one charge from pairs of charges.** On larger and larger tori let `ψ_n` be a
lowest state with charges at `v` and `w_n`, where `w_n` leaves every box. Then a subsequence
converges on all quasi-local operators to a ground state of the plane with one charge, at `v`, and
all loops around `v` have the value `-1`. -/
theorem exists_oneCharge_limit {κ b J : ℝ} {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) (hL2 : ∀ n, 2 ≤ L n) (v : ℤ × ℤ)
    {w : ∀ n, ZMod (L n) × ZMod (L n)}
    (hw : ∀ R, ∀ᶠ n in atTop, torusVertex (L n) (w n) ∉ boxVertices R)
    {ψ : ∀ n, StateSpace (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool)} {E : ℕ → ℝ}
    (hE : ∀ n, IsLowestChargeEnergy (L n) κ b J
      (pairCharge ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) (w n)) (E n))
    (hψs : ∀ n, ψ n ∈ chargeSpace (L n)
      (pairCharge ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) (w n)))
    (hψ1 : ∀ n, ‖torusState (L n) (ψ n)‖ = 1)
    (hψE : ∀ n, twoFieldHamiltonian (L n) κ b J (0 : ℝ) (ψ n) = (E n : ℂ) • ψ n) :
    ∃ (φ : ℕ → ℕ) (ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ), StrictMono φ ∧
      (∀ X, Tendsto (fun n ↦ ⟪torusState (L (φ n)) (ψ (φ n)),
        X.val (torusState (L (φ n)) (ψ (φ n)))⟫_ℂ) atTop (𝓝 (ω X))) ∧
      IsStaticGroundState κ b J (oneCharge v) ω ∧
      ∀ R, v ∈ boxVertices R → ω (boxLoop R) = -1 := by
  obtain ⟨φ, hφ, ω, hω1, hω⟩ := exists_subseq_limitState (ψ := fun n ↦ torusState (L n) (ψ n)) hψ1
  have hcast : ∀ u : ℤ × ℤ, ∀ᶠ n in atTop,
      torusVertex (L n) ((u.1 : ZMod (L n)), (u.2 : ZMod (L n))) = u := fun u ↦ by
    filter_upwards [hL.eventually_ge_atTop (2 * (u.1.natAbs + u.2.natAbs) + 1)] with n hn
    exact Prod.ext (centred_intCast _ (by omega)) (centred_intCast _ (by omega))
  refine ⟨φ, ω, hφ, hω, isStaticGroundState_of_tendsto (L := fun n ↦ L (φ n))
    (ψ := fun n ↦ ψ (φ n)) (hL.comp hφ.tendsto_atTop) (fun n ↦ hL2 _) (fun n ↦ hE _)
    (fun n ↦ hψs _) (fun n ↦ hψ1 _) (fun n ↦ hψE _) (fun u ↦ ?_) hω1 hω, fun R hv ↦ ?_⟩
  · refine hφ.tendsto_atTop.eventually (p := fun n ↦ pairCharge ((v.1 : ZMod (L n)),
      (v.2 : ZMod (L n))) (w n) ((u.1 : ZMod (L n)), (u.2 : ZMod (L n))) = oneCharge v u) ?_
    filter_upwards [hcast u, hcast v, hw (u.1.natAbs + u.2.natAbs)] with n h1 h2 h3
    rw [pairCharge, oneCharge]
    refine if_congr ⟨?_, fun h ↦ .inl (by rw [h])⟩ rfl rfl
    rintro (h | h)
    · rw [← h1, h, h2]
    · refine (h3 ?_).elim
      rw [← h, h1, mem_boxVertices]
      omega
  · have h1 := apply_boxLoop_of_tendsto (L := fun n ↦ L (φ n)) (ψ := fun n ↦ ψ (φ n))
      (hL.comp hφ.tendsto_atTop) (fun n ↦ hψs _) (fun n ↦ hψ1 _) hω (R := R) (z := -1)
      (hφ.tendsto_atTop.eventually (p := fun n ↦ ∏ u, (if torusVertex (L n) u ∈ boxVertices R then
        pairCharge ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) (w n) u else 1) = -1) (by
          filter_upwards [hcast v, hw R] with n h2 h3
          exact prod_pairCharge_box (by rw [h2]; exact hv) h3))
    rw [h1]
    norm_num

/-- **States with one charge and without a charge are disjoint**: the loops have the values `-1`
and `1` far away. -/
theorem areDisjoint_of_boxLoop {ω ω' : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    (h1' : ω' 1 = 1) (h : ∀ᶠ R in atTop, ω (boxLoop R) = 1)
    (h' : ∀ᶠ R in atTop, ω' (boxLoop R) = -1) : AreDisjoint ω ω' ∧
      ∀ {ν : Type} (x : ν → ω.GNS),
        ¬ ∀ X, HasSum (fun n ↦ ⟪x n, ω.gnsStarAlgHom X (x n)⟫_ℂ) (ω' X) := by
  have hS : Dense {X : quasiLocalStarAlgebra 𝔼 ℤˣ | ∃ S₀, X.val ∈ (configNet 𝔼 ℤˣ).region S₀} :=
    fun X ↦ Metric.mem_closure_iff.2 fun ε hε ↦ by
      obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X hε
      exact ⟨Y, ⟨S₀, hY⟩, by rwa [dist_eq_norm]⟩
  have hz : Tendsto (fun R ↦ ω (star (boxLoop R - (1 : ℂ) • 1) * (boxLoop R - (1 : ℂ) • 1))) atTop
      (𝓝 0) := tendsto_const_nhds.congr' (h.mono fun R hR ↦
    (apply_sub_smul_eq_zero h1 (.inl rfl) hR).symm)
  have hz' : Tendsto (fun R ↦ ω' (star (boxLoop R - (-1 : ℂ) • 1) * (boxLoop R - (-1 : ℂ) • 1)))
      atTop (𝓝 0) := tendsto_const_nhds.congr' (h'.mono fun R hR ↦
    (apply_sub_smul_eq_zero h1' (.inr rfl) hR).symm)
  exact ⟨areDisjoint_of_tendsto hS norm_boxLoop_le (fun X hX ↦ tendsto_commutator_boxLoop hX) hz
    hz' (by norm_num), fun x ↦ not_mem_folium_of_tendsto hS norm_boxLoop_le
      (fun X hX ↦ tendsto_commutator_boxLoop hX) hz hz' (by norm_num) h1' x⟩

/-! ### The vacuum -/

/-- **The four low states have no charges**, at `h = 0` and for large `L`. -/
theorem exists_mem_chargeSpace_of_isLowStates {κ b J C c g : ℝ} (hc : 0 < c) (hg : 0 < g)
    (H : HasToricCodeOrder κ b J) : ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], L₁ ≤ L →
      ∀ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L κ b J 0 C c g ψ → ∀ i, ψ i ∈ chargeSpace L fun _ ↦ 1 := by
  obtain ⟨C₁, c₁, g₁, -, hg₁, L₀, H⟩ := H
  have h1 := (tendsto_mul_exp (L := id) tendsto_id hc C).eventually_lt_const
    (show (0 : ℝ) < min g g₁ / 4 by have := lt_min hg hg₁; positivity)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 h1
  refine ⟨max L₀ L₂, fun L _ hL ψ hψ i ↦ ?_⟩
  obtain ⟨E₀, E, ψ', hli, hE1, hψ', hlow'⟩ := H L ((le_max_left _ _).trans hL)
  obtain ⟨horth, E₀', E', hE', hlow⟩ := hψ
  have hδ : C * Real.exp (-(c * L)) < min g g₁ / 4 := hL₂ L ((le_max_right _ _).trans hL)
  have hδ1 : C * Real.exp (-(c * L)) < g / 4 := hδ.trans_le (by linarith [min_le_left g g₁])
  have hδ2 : C * Real.exp (-(c * L)) < g₁ / 4 := hδ.trans_le (by linarith [min_le_right g g₁])
  have hH : twoFieldHamiltonian L κ b J ((0 : ℝ) : ℂ) = toricCodeFieldHamiltonian L κ b J := by
    rw [twoFieldHamiltonian, Complex.ofReal_zero, zero_smul]
    exact LinearMap.ext fun x ↦ sub_zero _
  have hψ0 : ∀ i, ψ i ≠ 0 := fun i h0 ↦ by
    have h2 := horth i i
    rw [ite_eq_left rfl, h0, map_zero] at h2
    exact zero_ne_one h2
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range ψ'), φ ∈ chargeSpace L fun _ ↦ 1 :=
    fun φ hφ ↦ (Submodule.span_le.2 (by
      rintro _ ⟨s, rfl⟩
      refine mem_chargeSpace.2 fun v ↦ ?_
      rw [(hψ' s).1 v]
      simp) : Submodule.span ℂ (Set.range ψ') ≤ _) hφ
  -- the lowest state is a combination of the four states
  have hE0 : E₀' ≤ E₀ + C * Real.exp (-(c * L)) := by
    have h2 := (hψ' 1).2.1
    rw [← hH, hE1] at h2
    obtain ⟨x, hx, h3⟩ := hlow (ψ' 1) (hli.ne_zero 1) _ h2
    have hx' : x = E₀ := (Complex.ofReal_injective hx).symm
    rcases h3 with h3 | h3
    · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h3
      have hin : ∀ (d : Fin 4 → ℂ) (j : Fin 4), stateInner L (ψ j) (∑ i, d i • ψ i) = d j :=
        fun d j ↦ by
          rw [map_sum, sum_eq_single j]
          · rw [map_smul, horth, smul_eq_mul]
            simp
          · intro i _ hij
            rw [map_smul, horth, ite_eq_right hij.symm, smul_zero]
          · exact fun h ↦ (h (mem_univ _)).elim
      obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
        by_contra! h0
        exact hli.ne_zero 1 (by rw [← ha]; simp [h0])
      have h4 : twoFieldHamiltonian L κ b J ((0 : ℝ) : ℂ) (∑ i, a i • ψ i) =
          ∑ i, (a i * E' i) • ψ i := by
        rw [map_sum]
        exact sum_congr rfl fun i _ ↦ by rw [map_smul, (hE' i).1, smul_smul]
      rw [← ha, h4] at h2
      have h5 := congrArg (stateInner L (ψ j)) h2
      rw [hin, map_smul, hin, smul_eq_mul, mul_comm] at h5
      have h6 : E' j = E₀ := by exact_mod_cast mul_right_cancel₀ hj h5
      have h7 := (abs_le.1 (hE' j).2).1
      linarith
    · have h4 := (abs_nonneg _).trans (hE' 0).2
      linarith
  have h2 := (hE' i).1
  rw [hH] at h2
  obtain ⟨x, hx, -, h3⟩ := hlow' (ψ i) (hψ0 i) _ h2
  refine hspan _ (h3 ?_)
  rw [← Complex.ofReal_injective hx]
  have h4 := (abs_le.1 (hE' i).2).2
  linarith

/-- **An isolated static charge.** `l` is the critical value of the `ℤ₂` gauge theory,
`H = κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v`, `J > 0`, and a static charge at `v` means
`A_v = -1`. Let `E₀` be the lowest energy on a torus without charges, and `E₁` that with the charges
at two vertices.

**For `κ < l |β|`**:

* `E₁ - E₀ ≤ C`, for all tori and all positions of the charges;
* the vacuum `ω` of the infinite plane, a state with a gap `g > 0` and `A_v = 1` for all `v`, and
  for every vertex `v` a state `ω_v` with one charge, at `v`. `ω_v` is invariant under the dynamics
  and a ground state among the states with the same charges (`LGT.Z2.IsStaticGroundState`), and it
  is the limit of lowest states with two charges on larger and larger tori, where the other charge
  goes to infinity, so that the energies `E₁ - E₀` are bounded by `C`;
* **`ω_v` and `ω` are disjoint**, and `ω_v` is not given by a density matrix in the Hilbert space
  of `ω`.

**For `κ > l |β|`**: `E₁ - E₀ ≥ σ d + 4 J`, `σ > 0`, for two charges at the distance `d ≤ r` on
every torus of the side `L ≥ L₀(r)`. So the energies go to infinity if a charge is isolated in this
way.

For `κ > l |β|` there are states of the plane with one charge as well, by compactness, and they are
disjoint from the states without charges for the same reason. What distinguishes the two phases is
the energy, and it is a property of the approximating states. Nothing is said about `κ = l |β|`,
or about a gap above `ω_v`. That `ω_v` is the only limit, without a subsequence, is
`LGT.Z2.exists_isolatedChargeState`. -/
theorem exists_isolatedCharge : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ C : ℝ,
      (∀ (L : ℕ) [NeZero L] (v w : ZMod L × ZMod L), v ≠ w → ∀ E₀ E₁ : ℝ,
        IsLowestChargeEnergy L a (2 * |β|) J (fun _ ↦ 1) E₀ →
        IsLowestChargeEnergy L a (2 * |β|) J (pairCharge v w) E₁ → E₁ - E₀ ≤ C) ∧
      ∃ (ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ) (g : ℝ), 0 < g ∧
        IsGappedState (isDecayingPotential_plane a (2 * |β|) J 0) ω g ∧
        (∀ v, ω (planeStar v) = 1) ∧
        ∀ v : ℤ × ℤ, ∃ ω' : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ,
          IsStaticGroundState a (2 * |β|) J (oneCharge v) ω' ∧
          (∃ (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n)) (w : ∀ n, ZMod (L n) × ZMod (L n))
            (ψ : ∀ n, StateSpace (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool))
            (E : ℕ → ℝ), Tendsto L atTop atTop ∧
              (∀ R, ∀ᶠ n in atTop, torusVertex (L n) (w n) ∉ boxVertices R) ∧
              (∀ n, IsLowestChargeEnergy (L n) a (2 * |β|) J
                (pairCharge ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) (w n)) (E n)) ∧
              (∀ n, ψ n ∈ chargeSpace (L n)
                (pairCharge ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) (w n)) ∧
                twoFieldHamiltonian (L n) a ((2 * |β| : ℝ) : ℂ) J (0 : ℝ) (ψ n) =
                  (E n : ℂ) • ψ n) ∧
              ∀ X, Tendsto (fun n ↦ ⟪torusState (L n) (ψ n), X.val (torusState (L n) (ψ n))⟫_ℂ)
                atTop (𝓝 (ω' X))) ∧
          AreDisjoint ω ω' ∧ ∀ {ν : Type} (x : ν → ω.GNS),
            ¬ ∀ X, HasSum (fun n ↦ ⟪x n, ω.gnsStarAlgHom X (x n)⟫_ℂ) (ω' X)) ∧
    (l * |β| < a → ∃ σ : ℝ, 0 < σ ∧ ∀ r : ℕ, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ v w : ZMod L × ZMod L, v ≠ w → vertexDist L v w ≤ r → ∀ J E₀ E₁ : ℝ,
        IsLowestChargeEnergy L a (2 * |β|) J (fun _ ↦ 1) E₀ →
        IsLowestChargeEnergy L a (2 * |β|) J (pairCharge v w) E₁ →
          σ * vertexDist L v w + 4 * J ≤ E₁ - E₀) := by
  obtain ⟨l, hl, H⟩ := exists_isolatedCharge_energy
  obtain ⟨l', -, H'⟩ := exists_planeState
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 J hJ ↦ ?_, (H ha hβ).2.2⟩⟩
  obtain ⟨C, hC⟩ := (H ha hβ).2.1 h1 J
  have htop := (H ha hβ).1.2 h1
  obtain ⟨h₀, hh₀, C₁, c, g, hc, hg, L₀, C', c', L', D, d, hc', -, Hω⟩ :=
    (H' ha hβ).2 ((H' ha hβ).1.1 htop) J hJ
  obtain ⟨ω, hgap, htr, -, hlow⟩ := Hω 0 (by rw [abs_zero]; exact hh₀.le)
  have hcharge : ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], L₁ ≤ L →
      ∀ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L a (2 * |β|) J 0 C₁ c g ψ → ∀ i, ψ i ∈ chargeSpace L fun _ ↦ 1 :=
    exists_mem_chargeSpace_of_isLowStates hc hg (hasToricCodeOrder_of ha.le hJ htop)
  obtain ⟨L₁, hL₁⟩ := hcharge
  -- the values of products of `X_e` that fix the states without charges
  have hval : ∀ F : Finset 𝔼, (∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∀ φ ∈ chargeSpace L fun _ ↦ 1, signFlip ∅ F (torusState L φ) = torusState L φ) →
        ∀ X : quasiLocalStarAlgebra 𝔼 ℤˣ, X.val = signFlip ∅ F → ω X = 1 := by
    intro F hF X hX
    obtain ⟨z, r, hz⟩ := exists_image_planeLink F
    obtain ⟨Q, hQ, hQF⟩ := hz F subset_rfl
    have hXQ : X = planeProduct z ∅ Q := Subtype.ext (by
      change _ = signFlip (image (planeLink z) ∅) (image (planeLink z) Q)
      rw [hX, hQF, image_empty])
    rw [hXQ, htr]
    have hlim : Tendsto (fun L : ℕ ↦ C' r * Real.exp (-(c' r * L))) atTop (𝓝 0) :=
      tendsto_mul_exp (L := id) tendsto_id (hc' r) (C' r)
    refine eq_of_sub_eq_zero (norm_le_zero_iff.1 (ge_of_tendsto hlim ?_))
    filter_upwards [hF, eventually_ge_atTop (max (max L₀ L₁) (max (L' r)
      (2 * (z.1.natAbs + z.2.natAbs + r) + 1)))] with L h2 h3
    simp only [max_le_iff] at h3
    have : NeZero L := ⟨by omega⟩
    obtain ⟨ψ, h4, h5⟩ := hlow L h3.1.1
    have h6 := h5 r h3.2.1 ((z.1 : ZMod L), (z.2 : ZMod L)) ∅ Q
      (fun e he ↦ hQ e (by simpa using he)) 0 0
    rw [← inner_planeProduct L (z := z) (P := ∅) (Q := Q) (r := r)
      (fun e he ↦ hQ e (by simpa using he)) (by omega), ← hXQ, hX,
      h2 _ (hL₁ L h3.1.2 ψ h4 0), inner_torusState, h4.1, ite_eq_left rfl, ite_eq_left rfl] at h6
    rwa [norm_sub_rev] at h6
  have hstar : ∀ v, ω (planeStar v) = 1 := fun v ↦ hval _ (by
    filter_upwards [eventually_ge_atTop (2 * (v.1.natAbs + v.2.natAbs) + 3)] with L hL _ φ hφ
    have h2 := planeStar_torusState (v := v) (by omega) (by omega) hφ
    refine h2.trans ?_
    simp) (planeStar v) rfl
  have hloop : ∀ R, ω (boxLoop R) = 1 := fun R ↦ hval _ (by
    filter_upwards [eventually_ge_atTop (2 * R + 7)] with L hL _ φ hφ
    have h2 := boxLoop_torusState (R := R) (by omega) hφ
    refine h2.trans ?_
    simp) (boxLoop R) rfl
  refine ⟨C, hC, ω, g, hg, hgap, hstar, fun v ↦ ?_⟩
  -- the pairs of charges on the tori
  set N : ℕ → ℕ := fun n ↦ 2 * (v.1.natAbs + v.2.natAbs + n) + 4 with hN
  have hNe : ∀ n, NeZero (N n) := fun n ↦ ⟨by simp only [hN]; omega⟩
  have hNtop : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by simp only [hN]; omega : ∀ n, n ≤ N n) tendsto_id
  let w : ∀ n, ZMod (N n) × ZMod (N n) := fun n ↦
    (((v.1.natAbs + v.2.natAbs + n + 1 : ℕ) : ℤ), 0)
  have hwv : ∀ n, torusVertex (N n) (w n) = (((v.1.natAbs + v.2.natAbs + n + 1 : ℕ) : ℤ), 0) :=
    fun n ↦ Prod.ext (centred_intCast (N n) (by simp only [hN]; omega)) (by
      have h2 := centred_intCast (N n) (x := 0) (by simp only [hN]; omega)
      rwa [Int.cast_zero] at h2)
  have hvv : ∀ n, torusVertex (N n) ((v.1 : ZMod (N n)), (v.2 : ZMod (N n))) = v := fun n ↦
    Prod.ext (centred_intCast (N n) (by simp only [hN]; omega))
      (centred_intCast (N n) (by simp only [hN]; omega))
  have hne : ∀ n, ((v.1 : ZMod (N n)), (v.2 : ZMod (N n))) ≠ w n := fun n h ↦ by
    have h2 := congrArg (fun u ↦ (torusVertex (N n) u).1) h
    simp only [hvv, hwv] at h2
    omega
  have hw : ∀ R, ∀ᶠ n in atTop, torusVertex (N n) (w n) ∉ boxVertices R := fun R ↦ by
    filter_upwards [eventually_ge_atTop R] with n hn h
    rw [hwv, mem_boxVertices] at h
    have := h.1
    dsimp only at this
    omega
  choose E hE using fun n ↦ (exists_isLowestChargeEnergy (L := N n) a (2 * |β|) J (hne n)).2
  choose ψ hψs hψ1 hψE using fun n ↦ (hE n).exists_state
  obtain ⟨φ, ω', hφ, hω', hstat, hloop'⟩ := exists_oneCharge_limit hNtop
    (fun n ↦ by simp only [hN]; omega) v hw hE hψs hψ1 hψE
  refine ⟨ω', hstat, ⟨fun n ↦ N (φ n), fun n ↦ hNe _, fun n ↦ w (φ n), fun n ↦ ψ (φ n),
    fun n ↦ E (φ n), hNtop.comp hφ.tendsto_atTop, fun R ↦ hφ.tendsto_atTop.eventually (hw R),
    fun n ↦ hE _, fun n ↦ ⟨hψs _, hψE _⟩, hω'⟩, ?_⟩
  refine areDisjoint_of_boxLoop hgap.map_one hstat.map_one (.of_forall hloop) ?_
  filter_upwards [eventually_ge_atTop (v.1.natAbs + v.2.natAbs)] with R hR
  exact hloop' R (mem_boxVertices.2 (by omega))

end LGT.Z2

end
