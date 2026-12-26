/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GraphLiebRobinson
import LGTLean.Net.LocalSchriefferWolff.ChargelessStates
import LGTLean.Net.State
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# A quench from a state without particles

Let `G = λ N + Σ_i h_i` with local terms `h_i` and the number `N = Σ_v n_v` of heavy particles of
the mass `λ`. Let `J` be the strength of all terms `h_i` at a site and `θ` the strength of those
that do not commute with `N`. The initial state `ω` is **any** state without particles, for example
an eigenstate of the terms that commute with `N`; in contrast to `ManyBody.exists_dressing` no
transformation is applied to it.

* `ManyBody.IsHeavySystem.sum_number_le`: **the density of the particles stays of the second
  order**, `|V|⁻¹ Σ_v ⟨n_v⟩_t ≤ 96 π² β (θ / λ)² + 16 (J / λ) (1 + 3 J |t|) e^{-(ln 2) λ / λ₁}`.
* `ManyBody.IsHeavySystem.norm_sum_commuting_sub_le`: **the energy of the terms that commute with
  `N` is conserved**, up to `(4 π + 192 π² β) θ² / λ` for each site and an exponentially small rate.
* `ManyBody.IsHeavySystem.sum_lowered_le`: if the initial state has the largest energy of the
  commuting terms, then most of them keep this energy.

The conservation of the energy alone gives at all times that the density of the particles is at
most `2 J / λ` (`ManyBody.norm_flow_charge_sub_le_of_terms`). This says nothing about the
energy of the terms, since `λ` times this density is as large as `J`.

The bounds are for the sum over the sites. A bound at a single site is not claimed: the particles
that are created anywhere can move, and nothing here excludes that they meet at one site.

The proof uses the dressed number `Y* N Y` of arXiv:1509.05386, lines 785–830. The statements are
not in that source.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset NormedSpace LGT LGT.PeriodicAverage
open scoped ComplexOrder

namespace ManyBody

open Potential CommutatorSolution LocalSplitting

variable {A : Type*} [CStarAlgebra A]

/-! ### Inequalities for a state -/

namespace IsState

variable {ω : A →L[ℂ] ℂ} (hω : IsState ω)
include hω

theorem re_nonneg (X : A) : 0 ≤ (ω (star X * X)).re :=
  (Complex.nonneg_iff.1 (hω.nonneg X)).1

theorem re_le_of_sub_eq {X Y B : A} (h : Y - X = star B * B) : (ω X).re ≤ (ω Y).re := by
  have h1 := hω.re_nonneg B
  rw [← h, map_sub, Complex.sub_re] at h1
  linarith

/-- `Re ω(X) ≤ ‖X‖` for a self-adjoint `X`. -/
theorem re_le_norm {X : A} (hX : IsSelfAdjoint X) : (ω X).re ≤ ‖X‖ := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (sub_nonneg.2 (hX.le_algebraMap_norm_self))
  refine (hω.re_le_of_sub_eq hB).trans (le_of_eq ?_)
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, hω.map_one]
  simp

/-- The inequality of Cauchy and Schwarz. -/
theorem norm_star_mul_le (X Y : A) :
    ‖ω (star X * Y)‖ ≤ √(ω (star X * X)).re * √(ω (star Y * Y)).re := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ω.toLinearMap fun x hx ↦ by
    obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    exact hω.nonneg B
  have h1 : ∀ B : A, ‖ω (star B * B)‖ = (ω (star B * B)).re := fun B ↦ by
    have h2 := Complex.eq_coe_norm_of_nonneg (hω.nonneg B)
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re h2.symm)
  rw [← h1, ← h1]
  exact PositiveLinearMap.norm_map_star_mul_le f X Y

theorem re_star_mul_add_le (X Y : A) : (ω (star (X + Y) * (X + Y))).re ≤
    2 * (ω (star X * X)).re + 2 * (ω (star Y * Y)).re := by
  have h1 := hω.re_nonneg (X - Y)
  have h2 : star (X + Y) * (X + Y) + star (X - Y) * (X - Y) =
      (star X * X + star X * X) + (star Y * Y + star Y * Y) := by
    rw [star_add, star_sub]
    noncomm_ring
  have h3 := congrArg (fun Z ↦ (ω Z).re) h2
  simp only [map_add, Complex.add_re] at h3
  linarith

/-- The state at the time `t`. -/
theorem flow {G : A} (hG : IsSelfAdjoint G) (t : ℝ) : ∃ ρ : A →L[ℂ] ℂ, IsState ρ ∧
    ∀ X, ρ X = ω (LGT.PeriodicAverage.flow G t X) := by
  refine ⟨ω.comp (ContinuousLinearMap.mulLeftRight ℂ A (exp (t • (Complex.I • G)))
    (exp ((-t) • (Complex.I • G)))), ⟨?_, fun X ↦ ?_⟩, fun X ↦ rfl⟩
  · change ω (LGT.PeriodicAverage.flow G t 1) = 1
    rw [flow_of_commute _ _ _ (Commute.one_left G), hω.map_one]
  · change 0 ≤ ω (LGT.PeriodicAverage.flow G t (star X * X))
    rw [flow_mul, ← star_flow _ _ hG]
    exact hω.nonneg _

/-- The square of a self-adjoint operator and of its transform. -/
theorem re_sq_le_of_norm_conj_sub_le {b Y : A} (hb : IsSelfAdjoint b) (hY : Y ∈ unitary A) {r : ℝ}
    (h : ‖Y * b * star Y - b‖ ≤ r) :
    (ω (b * b)).re ≤ 2 * (ω (star Y * (b * b) * Y)).re + 2 * r ^ 2 ∧
      (ω (star Y * (b * b) * Y)).re ≤ 2 * (ω (b * b)).re + 2 * r ^ 2 := by
  have h1 : Y * star Y = 1 := (Unitary.mem_iff.mp hY).2
  set Z := star Y * b * Y with hZ
  have hZs : star Z = Z := by
    rw [hZ, star_mul, star_mul, star_star, hb.star_eq, mul_assoc]
  have hZ2 : star Z * Z = star Y * (b * b) * Y := by
    rw [hZs, hZ]
    calc _ = star Y * b * (Y * star Y) * b * Y := by noncomm_ring
      _ = _ := by rw [h1]; noncomm_ring
  have hE : ‖b - Z‖ ≤ r := by
    refine le_of_eq_of_le ?_ h
    have h3 : Y * (b - Z) * star Y = Y * b * star Y - b := by
      calc _ = Y * b * star Y - Y * star Y * b * (Y * star Y) := by rw [hZ]; noncomm_ring
        _ = _ := by rw [h1, one_mul, mul_one]
    rw [← h3, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hY),
      CStarRing.norm_mem_unitary_mul _ hY]
  have hr : ∀ X : A, ‖X‖ ≤ r → (ω (star X * X)).re ≤ r ^ 2 := fun X hX ↦ by
    refine (hω.re_le_norm (IsSelfAdjoint.star_mul_self X)).trans ?_
    rw [CStarRing.norm_star_mul_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hX 2
  constructor
  · have h4 := hω.re_star_mul_add_le Z (b - Z)
    rw [add_sub_cancel, hb.star_eq, hZ2] at h4
    linarith [hr _ hE]
  · have h4 := hω.re_star_mul_add_le b (Z - b)
    rw [add_sub_cancel, hb.star_eq, hZ2] at h4
    linarith [hr (Z - b) (by rwa [norm_sub_rev])]

/-- **A term that creates particles** has a small mean in a state with few particles: if `q` is a
projection and `(1 - q) V (1 - q) = 0`, then `|ω(V)| ≤ ‖V‖ (2 √ω(q) + ω(q))`. -/
theorem norm_le_of_compress_eq_zero {q V : A} (hq : IsStarProjection q)
    (hV : (1 - q) * V * (1 - q) = 0) :
    ‖ω V‖ ≤ ‖V‖ * (2 * √(ω q).re + (ω q).re) := by
  have hq' := hq.one_sub
  have hqq : star q * q = q := by rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
  have hq0 : 0 ≤ (ω q).re := by simpa only [hqq] using hω.re_nonneg q
  have hp1 : (ω (star (1 - q) * (1 - q))).re ≤ 1 := by
    rw [hq'.isSelfAdjoint.star_eq, hq'.isIdempotentElem.eq, map_sub, hω.map_one, Complex.sub_re,
      Complex.one_re]
    linarith
  -- a bound of the operator between the two vectors
  have hop : ∀ X : A, (ω (star (V * X) * (V * X))).re ≤ ‖V‖ ^ 2 * (ω (star X * X)).re :=
    fun X ↦ by
    let _ := CStarAlgebra.spectralOrder A
    have _ := CStarAlgebra.spectralOrderedRing A
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
      (sub_nonneg.2 (IsSelfAdjoint.star_mul_self V).le_algebraMap_norm_self)
    have h1 : (‖V‖ ^ 2) • (star X * X) - star (V * X) * (V * X) = star (B * X) * (B * X) := by
      have h2 : star (B * X) * (B * X) = star X * (star B * B) * X := by
        rw [star_mul]; noncomm_ring
      rw [h2, ← hB, CStarRing.norm_star_mul_self, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul,
        mul_smul_comm, mul_one, smul_mul_assoc, star_mul, sq]
      noncomm_ring
    refine (hω.re_le_of_sub_eq h1).trans (le_of_eq ?_)
    rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hcs : ∀ X Z : A, ‖ω (star X * (V * Z))‖ ≤
      ‖V‖ * (√(ω (star X * X)).re * √(ω (star Z * Z)).re) := fun X Z ↦ by
    refine (hω.norm_star_mul_le X (V * Z)).trans ?_
    have h1 := Real.sqrt_le_sqrt (hop Z)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h1
    calc _ ≤ √(ω (star X * X)).re * (‖V‖ * √(ω (star Z * Z)).re) := by gcongr
      _ = _ := by ring
  have h1 : V = star q * (V * q) + star q * (V * (1 - q)) + star (1 - q) * (V * q) := by
    rw [hq.isSelfAdjoint.star_eq, hq'.isSelfAdjoint.star_eq]
    calc V = q * (V * q) + q * (V * (1 - q)) + (1 - q) * (V * q) + (1 - q) * V * (1 - q) := by
          noncomm_ring
      _ = _ := by rw [hV, add_zero]
  have h2 : √(ω (star (1 - q) * (1 - q))).re ≤ 1 := Real.sqrt_le_one.2 hp1
  have h3 := hcs q q
  have h4 := hcs q (1 - q)
  have h5 := hcs (1 - q) q
  rw [hqq] at h3 h4 h5
  rw [Real.mul_self_sqrt hq0] at h3
  calc ‖ω V‖ ≤ ‖ω (star q * (V * q))‖ + ‖ω (star q * (V * (1 - q)))‖ +
        ‖ω (star (1 - q) * (V * q))‖ := by
        conv_lhs => rw [h1]
        rw [map_add, map_add]
        exact norm_add₃_le
    _ ≤ ‖V‖ * (ω q).re + ‖V‖ * (√(ω q).re * 1) + ‖V‖ * (1 * √(ω q).re) := by
        refine add_le_add (add_le_add h3 (h4.trans ?_)) (h5.trans ?_) <;> gcongr
    _ = _ := by ring

end IsState

/-! ### The theorem -/

section Quench

variable {V : Type*} [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V A} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {c : Finset ι} {T : ι → Finset V} {h : ι → A} {n b : V → A} {κ₀ κ' lam J θ β : ℝ}

/-- **The dressing and the dressed number.** Under the hypotheses of `ManyBody.exists_dressing`, let
the terms `h_i` with `i ∉ c` commute with `N`, and let `θ` be the strength at a site of the others.
There is a unitary `Y` with `‖Y X Y* - X‖ ≤ (4 π θ / λ) |S| ‖X‖` for `X ∈ 𝔄(S)`, such that the
dressed number `Y* N Y` changes up to the time `t` by at most
`|V| (8 J / λ) (1 + 3 J |t|) e^{-(ln 2) λ / λ₁}`. -/
theorem exists_dressing_of_creating {N : A} (hN : IsSelfAdjoint N)
    (hs : star (gather T h) = gather T h)
    (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄.closure N)
    (hh : ∀ i, h i ∈ 𝔄.region (T i)) (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀)
    (hJ0 : 0 < J) (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J) (hθ0 : 0 ≤ θ)
    (hc : ∀ i ∉ c, Commute (h i) N)
    (hθ : ∀ x, ∑ i ∈ c with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ θ)
    (hlam : energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary A,
      (∀ (S : Finset V), ∀ X ∈ 𝔄.region S,
        ‖Y * X * star Y - X‖ ≤ 4 * Real.pi * θ / lam * #S * ‖X‖) ∧
      ∀ t, ‖flow (lam • N + ∑ i, h i) t (star Y * N * Y) - star Y * N * Y‖ ≤
        Fintype.card V * (8 * J / lam * (1 + 3 * J * |t|) *
          Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ')))) := by
  have hE0 : 0 < energyScale J κ₀ κ' := by
    have := sub_pos.mpr hκ
    have := Real.pi_pos
    rw [energyScale]
    positivity
  have hl : 0 < lam := hE0.trans_le hlam
  have h1n : 1 ≤ lam / energyScale J κ₀ κ' := (one_le_div hE0).mpr hlam
  set k := ⌊lam / energyScale J κ₀ κ'⌋₊ with hkdef
  have hk : 0 < k := Nat.floor_pos.mpr h1n
  have hlamn : k * energyScale J κ₀ κ' ≤ lam :=
    (le_div_iff₀ hE0).mp (Nat.floor_le (zero_le_one.trans h1n))
  have hE := isEffectiveHamiltonian_periodic hN hs hl hper hloc hh hT hκ' hκ hk hJ0.le hJ hlamn
  refine ⟨_, hE.mem_unitary, fun S X hX ↦ ?_, fun t ↦ (hE.norm_flow_charge_sub_le t).trans ?_⟩
  · have hcl := 𝔄.isClosed_closure
    set H := gather T h with hHdef
    have hH : IsLocal 𝔄.closure H := isLocal_gather fun i ↦ 𝔄.region_le_closure _ (hh i)
    set C := CommutatorSolution.periodic hN hper hloc hcl with hCdef
    have hC : C.IsStar := isStar_periodic hN hper hloc hcl
    have hHf : HasFiniteNorm κ₀ H := .of_finite _ _ _
    have hP : protectionScale H κ₀ κ' ≤ energyScale J κ₀ κ' :=
      energyScale_mono (localNorm_gather_le hJ0.le hJ) hκ
    have hlam' : k * C.scale H κ₀ κ' ≤ lam :=
      mul_scale_le_of_protectionScale one_pos (by ring) C.toLocalSplitting H hκ
        (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)).trans hlamn) hHf
    have h1 : (fun Z ↦ H Z - C.diag Z (H Z)) = gather T fun i ↦ h i - average N (h i) :=
      funext fun Z ↦ by
        change (∑ i with T i = Z, h i) - average N (∑ i with T i = Z, h i) =
          ∑ i with T i = Z, (h i - average N (h i))
        rw [map_sum, sum_sub_distrib]
    have h2 : localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) ≤ 2 * θ := by
      rw [h1]
      refine localNorm_gather_le (by positivity) fun x ↦ ?_
      calc _ ≤ ∑ i with x ∈ T i, if i ∈ c then
            2 * (Real.exp (κ₀ * #(T i)) * ‖h i‖) else 0 := sum_le_sum fun i _ ↦ by
            split_ifs with hi
            swap
            · rw [average_of_commute (hc i hi), sub_self, norm_zero, mul_zero]
            · have h3 := norm_sub_le (h i) (average N (h i))
              have h4 := norm_average_le (h i) hN
              calc _ ≤ Real.exp (κ₀ * #(T i)) * (2 * ‖h i‖) := by gcongr; linarith
                _ = _ := by ring
        _ = 2 * ∑ i ∈ c with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ := by
            rw [mul_sum, ← sum_filter, filter_filter]
            exact sum_congr (by ext; simp [and_comm]) fun _ _ ↦ rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (hθ x) zero_le_two
    refine (norm_conj_rotation_sub_le_card hC hcl hH hs hl hκ' hκ hk hlam' hHf
      (𝔄.region_le_closure S hX)).trans ?_
    have := Real.pi_pos
    calc _ ≤ 4 * (Real.pi / 2) / lam * #S * ‖X‖ * (2 * θ) := by gcongr
      _ = _ := by ring
  · have h1 : ((1 : ℝ) / 2) ^ k ≤ 2 * Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ'))) :=
      half_pow_floor_le _
    calc _ ≤ Fintype.card V * ((2 * Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ')))) *
          (4 * J + 12 * J ^ 2 * |t|) / lam) := by gcongr
      _ = _ := by ring

/-- **A system with heavy particles**: the number `N = Σ_v n_v` with `n_v = b_v²` for self-adjoint
`b_v` at the site `v`, `‖b_v‖² ≤ β`, and an integer spectrum of `N`; terms `h_i` on nonempty sets
`T_i` with the strength `J` at a site; and the strength `θ` of the terms with `i ∈ c`;
the other terms commute with `N`. The energy `λ` of a particle is at least
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`. -/
structure IsHeavySystem (𝔄 : LocalNet ℂ V A) (T : ι → Finset V) (h : ι → A) (c : Finset ι)
    (b : V → A) (κ₀ κ' lam J θ β : ℝ) : Prop where
  isSelfAdjoint_root : ∀ v, IsSelfAdjoint (b v)
  root_mem : ∀ v, b v ∈ 𝔄.region {v}
  norm_root_le : ∀ v, ‖b v‖ ^ 2 ≤ β
  exp_eq_one : exp ((2 * Real.pi) • (Complex.I • ∑ v, b v * b v)) = 1
  star_gather : star (gather T h) = gather T h
  mem_region : ∀ i, h i ∈ 𝔄.region (T i)
  nonempty : ∀ i, (T i).Nonempty
  rate_nonneg : 0 ≤ κ'
  rate_lt : κ' < κ₀
  strength_pos : 0 < J
  strength_le : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J
  creating_nonneg : 0 ≤ θ
  commute_number : ∀ i ∉ c, Commute (h i) (∑ v, b v * b v)
  creating_le : ∀ x, ∑ i ∈ c with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ θ
  scale_le : energyScale J κ₀ κ' ≤ lam

/-- **The bound of the density of the particles** after a quench,
`96 π² β (θ / λ)² + 16 (J / λ) (1 + 3 J |t|) e^{-(ln 2) λ / λ₁}`. -/
noncomputable def quenchDensity (κ₀ κ' lam J θ β t : ℝ) : ℝ :=
  96 * Real.pi ^ 2 * β * (θ / lam) ^ 2 + 16 * (J / lam) * (1 + 3 * J * |t|) *
    Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ')))

namespace IsHeavySystem

variable (hS : IsHeavySystem 𝔄 T h c b κ₀ κ' lam J θ β)
include hS

omit [DecidableEq ι] in
theorem scale_pos : 0 < energyScale J κ₀ κ' := by
  have := sub_pos.mpr hS.rate_lt
  have := Real.pi_pos
  have := hS.strength_pos
  rw [energyScale]
  positivity

omit [DecidableEq ι] in
theorem lam_pos : 0 < lam := hS.scale_pos.trans_le hS.scale_le

omit [DecidableEq ι] in
theorem isSelfAdjoint_number : IsSelfAdjoint (∑ v, b v * b v) :=
  isSelfAdjoint_sum _ fun v _ ↦ by
    simpa only [(hS.isSelfAdjoint_root v).star_eq] using IsSelfAdjoint.star_mul_self (b v)

omit [DecidableEq ι] in
theorem isSelfAdjoint_hamiltonian : IsSelfAdjoint (lam • ∑ v, b v * b v + ∑ i, h i) := by
  refine ((IsSelfAdjoint.all lam).smul hS.isSelfAdjoint_number).add ?_
  rw [← total_gather T h]
  exact isSelfAdjoint_total hS.star_gather

variable {ω : A →L[ℂ] ℂ} (hω : IsState ω) (h0 : ∀ v, ω (b v * b v) = 0)
include hω h0

/-- **The density of the particles after a quench.** In a state `ω` without particles, under
`λ N + Σ_i h_i`, the mean number of particles at the time `t` satisfies

`Σ_v ⟨n_v⟩_t ≤ |V| (96 π² β (θ / λ)² + 16 (J / λ) (1 + 3 J |t|) e^{-(ln 2) λ / λ₁})`.

The first term does not depend on the time. -/
theorem sum_number_le (t : ℝ) :
    ∑ v, (ω (flow (lam • ∑ v, b v * b v + ∑ i, h i) t (b v * b v))).re ≤
      Fintype.card V * quenchDensity κ₀ κ' lam J θ β t := by
  have hl := hS.lam_pos
  have hθ := hS.creating_nonneg
  have hπ := Real.pi_pos
  have hmem : ∀ v, b v * b v ∈ 𝔄.region {v} := fun v ↦ mul_mem (hS.root_mem v) (hS.root_mem v)
  obtain ⟨Y, hY, hYX, hYt⟩ := exists_dressing_of_creating hS.isSelfAdjoint_number hS.star_gather
    hS.exp_eq_one (isLocallyGenerated_sum hmem).closure hS.mem_region hS.nonempty hS.rate_nonneg
    hS.rate_lt hS.strength_pos hS.strength_le hθ hS.commute_number hS.creating_le hS.scale_le
  obtain ⟨ρ, hρ, hρX⟩ := hω.flow hS.isSelfAdjoint_hamiltonian t
  set N := ∑ v, b v * b v with hN
  set G := lam • N + ∑ i, h i with hG
  set r := 4 * Real.pi * θ / lam with hr
  have hd : ∀ v, ‖Y * b v * star Y - b v‖ ≤ r * ‖b v‖ := fun v ↦ by
    simpa using hYX {v} (b v) (hS.root_mem v)
  have hb : ∀ v, (r * ‖b v‖) ^ 2 ≤ r ^ 2 * β := fun v ↦ by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hS.norm_root_le v) (sq_nonneg _)
  have hsum : star Y * N * Y = ∑ v, star Y * (b v * b v) * Y := by
    rw [hN, mul_sum, sum_mul]
  -- the dressed number at the time zero and at the time `t`
  have h1 : (ω (star Y * N * Y)).re ≤ Fintype.card V * (2 * (r ^ 2 * β)) := by
    rw [hsum, map_sum, Complex.re_sum, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun v _ ↦ ?_
    have h2 := (hω.re_sq_le_of_norm_conj_sub_le (hS.isSelfAdjoint_root v) hY (hd v)).2
    rw [h0 v, Complex.zero_re] at h2
    linarith [hb v]
  have h2 : (ρ (star Y * N * Y)).re ≤ (ω (star Y * N * Y)).re +
      Fintype.card V * (8 * J / lam * (1 + 3 * J * |t|) *
          Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ')))) := by
    have hsa : IsSelfAdjoint (star Y * N * Y) := hS.isSelfAdjoint_number.conjugate' Y
    have h3 : IsSelfAdjoint (flow G t (star Y * N * Y) - star Y * N * Y) := by
      refine IsSelfAdjoint.sub ?_ hsa
      rw [IsSelfAdjoint, star_flow _ _ hS.isSelfAdjoint_hamiltonian, hsa.star_eq]
    have h4 := (hω.re_le_norm h3).trans (hYt t)
    rw [map_sub, Complex.sub_re, ← hρX] at h4
    linarith
  have h3 : ∑ v, (ρ (b v * b v)).re ≤ 2 * (ρ (star Y * N * Y)).re +
      Fintype.card V * (2 * (r ^ 2 * β)) := by
    rw [hsum, map_sum, Complex.re_sum, mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const,
      ← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    have h4 := (hρ.re_sq_le_of_norm_conj_sub_le (hS.isSelfAdjoint_root v) hY (hd v)).1
    linarith [hb v]
  simp only [hρX] at h3
  rw [← hρX] at h3
  refine h3.trans ((add_le_add_left (mul_le_mul_of_nonneg_left
    (h2.trans (add_le_add_left h1 _)) zero_le_two) _).trans (le_of_eq ?_))
  rw [quenchDensity, hr]
  field_simp
  ring

/-- **The energy of the terms that commute with the number of particles** after a quench. Let every
term `h_i` with `i ∈ c` have no matrix elements between states without particles
in `T_i`: `(1 - q_i) h_i (1 - q_i) = 0` for a projection `q_i` with `q_i ≤ Σ_{v ∈ T_i} n_v`. For
`4 π θ ≤ λ` and a state `ω` without particles, under `λ N + Σ_i h_i`,

`|Σ_i (⟨h_i⟩_t - ⟨h_i⟩_0)| ≤ |V| ((4 π + 192 π² β) θ² / λ + 32 J (1 + 3 J |t|) e^{-(ln 2) λ / λ₁})`,

where the sum is over the terms with `i ∉ c`. -/
theorem norm_sum_commuting_sub_le {q : ι → A} (hq : ∀ i, IsStarProjection (q i))
    (hqh : ∀ i ∈ c, (1 - q i) * h i * (1 - q i) = 0)
    (hqn : ∀ i ∈ c,
      ∃ B : A, ∑ v ∈ T i, b v * b v - q i = star B * B)
    (hθl : 4 * Real.pi * θ ≤ lam) (t : ℝ) :
    ‖∑ i ∈ cᶜ,
        (ω (flow (lam • ∑ v, b v * b v + ∑ i, h i) t (h i)) - ω (h i))‖ ≤
      Fintype.card V * ((4 * Real.pi + 192 * Real.pi ^ 2 * β) * (θ ^ 2 / lam) +
        32 * J * (1 + 3 * J * |t|) * Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ')))) := by
  have hl := hS.lam_pos
  have hθ := hS.creating_nonneg
  have hπ := Real.pi_gt_three
  have hdens := hS.sum_number_le hω h0 t
  obtain ⟨ρ, hρ, hρX⟩ := hω.flow hS.isSelfAdjoint_hamiltonian t
  have hflow : ρ (lam • ∑ v, b v * b v + ∑ i, h i) = ω (lam • ∑ v, b v * b v + ∑ i, h i) := by
    rw [hρX, flow_of_commute _ _ _ (Commute.refl _)]
  simp only [← hρX] at hdens ⊢
  set N := ∑ v, b v * b v with hN
  set D := quenchDensity κ₀ κ' lam J θ β t with hD
  have hpos : ∀ {σ : A →L[ℂ] ℂ}, IsState σ → ∀ v, 0 ≤ (σ (b v * b v)).re := fun hσ v ↦ by
    simpa only [(hS.isSelfAdjoint_root v).star_eq] using hσ.re_nonneg (b v)
  have hqle : ∀ {σ : A →L[ℂ] ℂ}, IsState σ → ∀ i ∈ c,
      (σ (q i)).re ≤ ∑ v ∈ T i, (σ (b v * b v)).re := fun {σ} hσ i hi ↦ by
    obtain ⟨B, hB⟩ := hqn i hi
    have h1 := hσ.re_le_of_sub_eq hB
    rwa [map_sum, Complex.re_sum] at h1
  have hq0 : ∀ {σ : A →L[ℂ] ℂ}, IsState σ → ∀ i, 0 ≤ (σ (q i)).re := fun hσ i ↦ by
    simpa only [(hq i).isSelfAdjoint.star_eq, (hq i).isIdempotentElem.eq] using hσ.re_nonneg (q i)
  -- the creating terms have no mean in the initial state
  have h1 : ∀ i ∈ c, ω (h i) = 0 := fun i hi ↦ by
    have h2 : (ω (q i)).re = 0 := le_antisymm ((hqle hω i hi).trans_eq
      (sum_eq_zero fun v _ ↦ by rw [h0 v, Complex.zero_re])) (hq0 hω i)
    have h3 := hω.norm_le_of_compress_eq_zero (hq i) (hqh i hi)
    rw [h2, Real.sqrt_zero, mul_zero, add_zero, mul_zero] at h3
    exact norm_le_zero_iff.1 h3
  -- the conservation of the energy
  have h2 : ∑ i ∈ cᶜ, (ρ (h i) - ω (h i)) =
      -((lam : ℂ) * ρ N) - ∑ i ∈ c, ρ (h i) := by
    have h3 : ω N = 0 := by rw [hN, map_sum]; exact sum_eq_zero fun v _ ↦ h0 v
    have h4 : ∑ i ∈ c, ω (h i) = 0 :=
      sum_eq_zero fun i hi ↦ h1 i hi
    have h5 := hflow
    rw [map_add, map_add, ← Complex.coe_smul, map_smul, map_smul, h3, smul_zero, zero_add,
      map_sum ρ h, map_sum ω h, ← sum_compl_add_sum c fun i ↦ ρ (h i),
      ← sum_compl_add_sum c fun i ↦ ω (h i), h4, smul_eq_mul] at h5
    rw [sum_sub_distrib]
    linear_combination h5
  have hNn : ‖ρ N‖ ≤ Fintype.card V * D := by
    have h3 : ∀ v, ρ (b v * b v) = ((ρ (b v * b v)).re : ℂ) := fun v ↦ by
      have h4 := hρ.nonneg (b v)
      rw [(hS.isSelfAdjoint_root v).star_eq] at h4
      exact Complex.ext rfl (Complex.nonneg_iff.1 h4).2.symm
    rw [hN, map_sum, sum_congr rfl fun v _ ↦ h3 v, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg fun v _ ↦ hpos hρ v)]
    exact hdens
  -- the creating terms at the time `t`
  have hD0 : 0 ≤ Fintype.card V * D := (norm_nonneg _).trans hNn
  have hcr : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∑ i ∈ c, ‖h i‖ * ∑ v ∈ T i, w v ≤
      θ * ∑ v, w v := fun w hw ↦ by
    calc _ = ∑ v, (∑ i ∈ c with v ∈ T i, ‖h i‖) * w v := by
          simp only [mul_sum, sum_mul, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun i _ ↦ ?_
          simp [ite_mul]
      _ ≤ ∑ v, θ * w v := sum_le_sum fun v _ ↦ by
          refine mul_le_mul_of_nonneg_right (le_trans (sum_le_sum fun i _ ↦ ?_)
            (hS.creating_le v)) (hw v)
          refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
          have := hS.rate_nonneg.trans hS.rate_lt.le
          positivity
      _ = _ := (mul_sum _ _ _).symm
  have hV : ‖∑ i ∈ c, ρ (h i)‖ ≤
      Fintype.card V * (4 * Real.pi * (θ ^ 2 / lam)) +
        (lam / (4 * Real.pi) + θ) * (Fintype.card V * D) := by
    rcases hθ.eq_or_lt with h3 | h3
    · have h4 : ∑ i ∈ c, ‖h i‖ * ∑ v ∈ T i, (1 : ℝ) ≤ 0 := by
        simpa [← h3] using hcr (fun _ ↦ 1) fun _ ↦ zero_le_one
      have h5 : ∀ i ∈ c, ρ (h i) = 0 := fun i hi ↦ by
        have h6 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1
          (le_antisymm h4 (sum_nonneg fun i _ ↦ by positivity)) i hi
        have h7 : (0 : ℝ) < ∑ v ∈ T i, (1 : ℝ) := by
          rw [sum_const, nsmul_one]
          exact_mod_cast (hS.nonempty i).card_pos
        rw [norm_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right h7.ne'), map_zero]
      rw [sum_eq_zero h5, norm_zero]
      positivity
    set η := 4 * Real.pi * θ / lam with hη
    have hη0 : 0 < η := by positivity
    have h4 : ∀ i ∈ c, ‖ρ (h i)‖ ≤
        ‖h i‖ * ∑ v ∈ T i, (η + (1 / η + 1) * (ρ (b v * b v)).re) := fun i hi ↦ by
      refine (hρ.norm_le_of_compress_eq_zero (hq i) (hqh i hi)).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      set x := (ρ (q i)).re with hx
      have hx0 : 0 ≤ x := hq0 hρ i
      have h5 : 2 * √x ≤ η + 1 / η * x := by
        have h6 := sq_nonneg (√x - η)
        have h7 := Real.sq_sqrt hx0
        rw [one_div, inv_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ hη0]
        nlinarith
      have h6 : (1 : ℝ) ≤ #(T i) := by exact_mod_cast (hS.nonempty i).card_pos
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      have h7 := mul_le_mul_of_nonneg_left (hqle hρ i hi) (by positivity : 0 ≤ 1 / η + 1)
      have h8 := le_mul_of_one_le_left hη0.le h6
      linarith
    refine (norm_sum_le_of_le _ fun i hi ↦ h4 i hi).trans ?_
    refine (hcr _ fun v ↦ by have := hpos hρ v; positivity).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have h5 := mul_le_mul_of_nonneg_left hdens (by positivity : 0 ≤ θ * (1 / η + 1))
    have h6 : θ * (1 / η + 1) = lam / (4 * Real.pi) + θ := by
      rw [hη]
      field_simp
    have h7 : θ * η = 4 * Real.pi * (θ ^ 2 / lam) := by
      rw [hη]
      ring
    calc _ = Fintype.card V * (θ * η) + θ * (1 / η + 1) * ∑ v, (ρ (b v * b v)).re := by ring
      _ ≤ _ := by
          rw [h7, ← h6]
          exact add_le_add le_rfl h5
  rw [h2]
  have h3 : ‖-((lam : ℂ) * ρ N)‖ ≤ lam * (Fintype.card V * D) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    exact mul_le_mul_of_nonneg_left hNn hl.le
  have h4 : lam / (4 * Real.pi) + θ ≤ lam := by
    have h5 : lam / (4 * Real.pi) ≤ lam / 2 := by
      gcongr
      linarith
    have h6 : θ ≤ lam / 2 := by nlinarith
    linarith
  calc _ ≤ lam * (Fintype.card V * D) + (Fintype.card V * (4 * Real.pi * (θ ^ 2 / lam)) +
        lam * (Fintype.card V * D)) := (norm_sub_le _ _).trans (add_le_add h3 (hV.trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 hD0))))
    _ = _ := by
        rw [hD, quenchDensity]
        field_simp
        ring

/-- **A state of the largest energy of the commuting terms stays one, for most of the terms.** In
addition to `norm_sum_commuting_sub_le` let `h_i ≤ E_i - g p_i` for `i ∉ c`, with `g > 0`, and let
the initial state have `⟨h_i⟩ = E_i`. Then the means of the `p_i` add up to at most

`(|V| / g) ((4 π + 192 π² β) θ² / λ + 32 J (1 + 3 J |t|) e^{-(ln 2) λ / λ₁})`

at the time `t`. For example `h_i` is the electric energy of a link, `E_i` its largest value and
`p_i` the projection on the states of the link with at most the energy `E_i - g`. -/
theorem sum_lowered_le {q : ι → A} (hq : ∀ i, IsStarProjection (q i))
    (hqh : ∀ i ∈ c, (1 - q i) * h i * (1 - q i) = 0)
    (hqn : ∀ i ∈ c, ∃ B : A, ∑ v ∈ T i, b v * b v - q i = star B * B)
    (hθl : 4 * Real.pi * θ ≤ lam) {E : ι → ℝ} {p : ι → A} {g : ℝ} (hg : 0 < g)
    (hE : ∀ i ∉ c, ∃ B : A, E i • (1 : A) - h i - g • p i = star B * B)
    (hE0 : ∀ i ∉ c, ω (h i) = E i) (t : ℝ) :
    ∑ i ∈ cᶜ, (ω (flow (lam • ∑ v, b v * b v + ∑ i, h i) t (p i))).re ≤
      Fintype.card V * ((4 * Real.pi + 192 * Real.pi ^ 2 * β) * (θ ^ 2 / lam) +
        32 * J * (1 + 3 * J * |t|) * Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ')))) / g :=
    by
  have h1 := hS.norm_sum_commuting_sub_le hω h0 hq hqh hqn hθl t
  obtain ⟨ρ, hρ, hρX⟩ := hω.flow hS.isSelfAdjoint_hamiltonian t
  simp only [← hρX] at h1 ⊢
  rw [le_div_iff₀ hg, sum_mul]
  refine le_trans (b := ∑ i ∈ cᶜ, -(ρ (h i) - ω (h i)).re) (sum_le_sum fun i hi ↦ ?_) ?_
  · obtain ⟨B, hB⟩ := hE i (mem_compl.1 hi)
    have h2 := hρ.re_nonneg B
    rw [← hB, map_sub, map_sub, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul,
      hρ.map_one, Complex.sub_re, Complex.sub_re, smul_eq_mul, smul_eq_mul, mul_one,
      Complex.ofReal_re, Complex.re_ofReal_mul] at h2
    rw [Complex.sub_re, hE0 i (mem_compl.1 hi), Complex.ofReal_re]
    linarith
  · rw [sum_neg_distrib, ← Complex.re_sum, ← Complex.neg_re]
    exact (Complex.re_le_norm _).trans ((norm_neg _).trans_le h1)

end IsHeavySystem

end Quench

end ManyBody
