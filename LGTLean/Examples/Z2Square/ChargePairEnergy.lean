/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeEnergy

/-!
# There is no force between distant static charges, up to an exponentially small one

Consider `H = κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v` on the `L × L` torus, where `A_v` is the
product of the `X_e` at the vertex `v` and a static charge at `v` means `A_v = -1`, for
`0 < κ < l |β|`, `l` the critical value. Let `E₀` be the lowest energy without charges.

* **Two charges** (`LGT.Z2.exists_pairEnergy`): there are `ε ≥ 0`, `C` and `c > 0` such that for
  all large `L`, all `v ≠ w` and all `J` the lowest energy `E₁` with charges at `v` and `w`
  satisfies `|E₁ - E₀ - 2 (2 J + ε)| ≤ C e^{-c |v - w|}`. So `2 J + ε` is half of the limit of
  `E₁ - E₀` for distant charges, and it does not depend on the positions.
* **Several charges** (`LGT.Z2.exists_chargeEnergy`): with the same `ε`, for every set `A` of at
  least two charges, `|E - E₀ - |A| (2 J + ε)| ≤ C Σ_{v ≠ w ∈ A} e^{-c |v - w|}`, the sum over the
  ordered pairs.

`2 J + ε` is the energy of one charge on the plane: `ε` is the sum over `y ∈ ℤ²` of the energy
that a charge at `y` adds to the terms of `H` at the origin, in the limit state `ω_s` of
`LGT.Z2.exists_chargeStates_plane` (`LGT.Z2.addedEnergy`). By translations this is the sum over
the terms of `H` of the energy added by one charge at the origin.

*Proof.* The energy is a sum of local energies (`LGT.Z2.energy_eq_sum`). Near the nearest charge
the other ones add an exponentially small amount, and conversely, since the local energies depend
on distant charges in this way only (`LGT.Z2.exists_localEnergy`). `ε ≥ 0` follows from
`LGT.Z2.energy_one_le` for pairs at a large distance.

**Limits.** It is not proved that `ε > 0`. The bound for several charges is useful if all of them
are far from each other; groups of charges close to each other are not treated. Nothing is said
about `κ ≥ l |β|`, where for `κ > l |β|` the energy of a pair grows with the distance
(`LGT.Z2.exists_isolatedCharge_energy`), or about a second field.
-/

open Filter Finset ManyBody Topology

open scoped ComplexOrder InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement Ising

local notation "𝔼" => (ℤ × ℤ) × Bool

/-! ### Exponential sums on the plane -/

/-- The larger one of the coordinates, without the signs. -/
def supNorm (y : ℤ × ℤ) : ℕ := max y.1.natAbs y.2.natAbs

/-- The box of size `R` is the ball of radius `R` for `supNorm`. -/
theorem mem_boxVertices_iff {y : ℤ × ℤ} {R : ℕ} : y ∈ boxVertices R ↔ supNorm y ≤ R := by
  rw [mem_boxVertices, supNorm, max_le_iff]

/-- The sum `Σ_y e^{-κ |y|}` over the plane converges for `κ > 0`. -/
theorem summable_exp_supNorm {κ : ℝ} (hκ : 0 < κ) :
    Summable fun y : ℤ × ℤ ↦ Real.exp (-(κ * supNorm y)) := by
  set ρ := Real.exp (-(κ / 2)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := (Real.exp_lt_exp.2 (by linarith : -(κ / 2) < 0)).trans_eq Real.exp_zero
  have h1 : Summable fun n : ℤ ↦ ρ ^ n.natAbs := by
    have h2 : Summable fun n : ℕ ↦ ρ ^ n := summable_geometric_of_lt_one hρ0 hρ1
    exact Summable.of_nat_of_neg (by simpa using h2) (by simpa using h2)
  refine Summable.of_nonneg_of_le (fun y ↦ (Real.exp_pos _).le) (fun y ↦ ?_)
    (h1.mul_of_nonneg h1 (fun _ ↦ by positivity) fun _ ↦ by positivity)
  rw [← pow_add, hρ, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  have h2 : ((y.1.natAbs + y.2.natAbs : ℕ) : ℝ) ≤ 2 * supNorm y := by
    have h3 : y.1.natAbs + y.2.natAbs ≤ 2 * supNorm y := by rw [supNorm]; omega
    exact_mod_cast h3
  nlinarith

/-! ### The local energies -/

section Local

variable {a b C κ : ℝ} {L₀ : ℕ} {ω : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ}

/-- The local energy at the origin of the state with the static charges `s₀`. -/
def planeEnergy (a b : ℝ) (ω : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ)
    (s₀ : ℤ × ℤ → ℤˣ) : ℝ := originEnergy a b fun G F ↦ ω s₀ (linkProduct G F)

/-- The bound for all sizes of the box, also for the smallest ones. -/
theorem le_exp_of_boxError (hC : 0 < C) (hκ : 0 < κ) {m : ℕ} {x : ℝ} (h0 : x ≤ 2)
    (h : 2 ≤ m → x ≤ boxError C κ m 1) :
    x ≤ (C * 5 ^ 4 + 2) * Real.exp (2 * κ) * Real.exp (-(κ * m)) := by
  rw [mul_assoc, ← Real.exp_add]
  by_cases hm : 2 ≤ m
  · refine (h hm).trans ?_
    have h1 : ((m - (1 + 1) : ℕ) : ℝ) = m - 2 := by push_cast [Nat.cast_sub hm]; ring
    rw [boxError, h1]
    have h2 : -(κ * ((m : ℝ) - 2)) = 2 * κ + -(κ * m) := by ring
    rw [h2]
    push_cast
    norm_num
    refine mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · have h1 : (m : ℝ) ≤ 2 := by
      have : m ≤ 2 := by omega
      exact_mod_cast this
    have h2 : 1 ≤ Real.exp (2 * κ + -(κ * m)) := Real.one_le_exp (by nlinarith)
    have h3 : 0 < C * 5 ^ 4 := by positivity
    nlinarith

/-- The means of products of `Z_e` and `X_e` in a normalized state have absolute value at most
one. -/
theorem norm_torusMean_le {L : ℕ} [NeZero L]
    {ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)} (h : ‖torusState L ψ‖ = 1)
    (G F : Finset 𝔼) : ‖torusMean ψ G F‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := (signFlip G F).le_opNorm (torusState L ψ)
  rw [h, mul_one] at h1
  rw [h, one_mul]
  exact h1.trans (norm_signFlip_le G F)

/-- The values of a state on products of `Z_e` and `X_e` have absolute value at most one. -/
theorem norm_apply_linkProduct_le {ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ} (h : ω 1 = 1)
    (G F : Finset 𝔼) : ‖ω (linkProduct G F)‖ ≤ 1 :=
  (norm_apply_le_of_map_one h _).trans (norm_signFlip_le G F)

/-- The limits are unique. -/
theorem IsChargeLimit.unique {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β)
    {ω ω' : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ}
    (hω : IsChargeLimit a (-(2 * β)) ω) (hω' : IsChargeLimit a (-(2 * β)) ω') : ω = ω' :=
  funext fun s₀ ↦ DFunLike.ext _ _ fun X ↦ by
    obtain ⟨L, _, s, ψ, hL, -, hs, hψ⟩ := exists_chargeSequence ha hβ h s₀
    exact tendsto_nhds_unique (hω s₀ L _ s ψ hL hs hψ X) (hω' s₀ L _ s ψ hL hs hψ X)

/-- **The local energy depends on distant charges by an exponentially small amount**, on the torus
and on the plane. -/
theorem exists_localEnergy {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ (D κ : ℝ) (L₀ : ℕ), 0 < D ∧ 0 < κ ∧ ∀ ω, IsChargeLimit a (-(2 * β)) ω →
      (∀ (m L : ℕ) [NeZero L], L₀ ≤ L → 2 * m + 5 ≤ L → ∀ (s₀ : ℤ × ℤ → ℤˣ)
        (s : ZMod L × ZMod L → ℤˣ) (ψ),
        (∀ v ∈ boxVertices m, s ((v.1 : ZMod L), (v.2 : ZMod L)) = s₀ v) →
        HasSignedMeans L a (-(2 * β)) s ψ →
          |originEnergy a (-(2 * β)) (torusMean ψ) - planeEnergy a (-(2 * β)) ω s₀| ≤
            D * Real.exp (-(κ * m))) ∧
      (∀ s₀ s₀', |planeEnergy a (-(2 * β)) ω s₀ - planeEnergy a (-(2 * β)) ω s₀'| ≤ D) ∧
      ∀ (m : ℕ) (s₀ s₀' : ℤ × ℤ → ℤˣ), (∀ v ∈ boxVertices m, s₀ v = s₀' v) →
        |planeEnergy a (-(2 * β)) ω s₀ - planeEnergy a (-(2 * β)) ω s₀'| ≤
          D * Real.exp (-(κ * m)) := by
  obtain ⟨C, κ, L₀, ω₁, hC, hκ, h1, hω₁, hnear, hplane⟩ := exists_chargeStates ha hβ h
  have hb : 0 < -(2 * β) := by linarith
  refine ⟨(2 * a + -(2 * β)) * ((C * 5 ^ 4 + 2) * Real.exp (2 * κ)), κ, L₀, by positivity, hκ,
    fun ω hω ↦ ?_⟩
  obtain rfl : ω = ω₁ := hω.unique ha hβ h hω₁
  refine ⟨fun m L _ hL hm s₀ s ψ hs hψ ↦ ?_, fun s₀ s₀' ↦ ?_, fun m s₀ s₀' hs ↦ ?_⟩
  · rw [mul_assoc]
    refine abs_originEnergy_sub_le ha hb.le fun G F hG hF ↦ le_exp_of_boxError hC hκ ?_ fun hm2 ↦
      hnear s₀ m 1 hm2 L hL hm s ψ hs hψ G F hG hF
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_torusMean_le hψ.norm_eq G F, norm_apply_linkProduct_le (h1 s₀) G F]
  · refine (abs_originEnergy_sub_le ha hb.le (δ := 2) fun G F _ _ ↦ (norm_sub_le _ _).trans
      (by linarith [norm_apply_linkProduct_le (h1 s₀) G F,
        norm_apply_linkProduct_le (h1 s₀') G F])).trans
      (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h2 : 1 ≤ Real.exp (2 * κ) := Real.one_le_exp (by linarith)
    have h3 : 0 < C * 5 ^ 4 := by positivity
    nlinarith
  · rw [mul_assoc]
    refine abs_originEnergy_sub_le ha hb.le fun G F hG hF ↦ le_exp_of_boxError hC hκ ?_ fun hm2 ↦
      hplane m 1 hm2 s₀ s₀' hs G F hG hF
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_apply_linkProduct_le (h1 s₀) G F, norm_apply_linkProduct_le (h1 s₀') G F]

/-- **The energy that a charge at `y` adds to the local energy at the origin.** Its sum over `y` is
the energy of one charge, without the term with the `A_v`. -/
def addedEnergy (a b : ℝ) (ω : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ) (y : ℤ × ℤ) :
    ℝ := planeEnergy a b ω (oneCharge y) - planeEnergy a b ω fun _ ↦ 1

theorem supNorm_eq_zero {y : ℤ × ℤ} (h : supNorm y = 0) : y = 0 := by
  rw [supNorm, ← Nat.le_zero, max_le_iff] at h
  exact Prod.ext (by simpa using h.1) (by simpa using h.2)

section Estimates

variable {D : ℝ} (hD : 0 < D) (hκ : 0 < κ)
  (h0 : ∀ s₀ s₀', |planeEnergy a b ω s₀ - planeEnergy a b ω s₀'| ≤ D)
  (hplane : ∀ (m : ℕ) (s₀ s₀' : ℤ × ℤ → ℤˣ), (∀ v ∈ boxVertices m, s₀ v = s₀' v) →
    |planeEnergy a b ω s₀ - planeEnergy a b ω s₀'| ≤ D * Real.exp (-(κ * m)))

include hD hκ h0 hplane in
/-- The energy that a charge at `y` adds at the origin is exponentially small in `|y|`. -/
theorem abs_addedEnergy_le (y : ℤ × ℤ) :
    |addedEnergy a b ω y| ≤ D * Real.exp κ * Real.exp (-(κ * supNorm y)) := by
  rcases Nat.eq_zero_or_pos (supNorm y) with hy | hy
  · refine (h0 _ _).trans ?_
    rw [hy, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_right hD.le (Real.one_le_exp hκ.le)
  · refine (hplane (supNorm y - 1) (oneCharge y) (fun _ ↦ 1) fun v hv ↦ ?_).trans_eq ?_
    · rw [mem_boxVertices_iff] at hv
      refine ite_eq_right fun h2 ↦ ?_
      rw [h2] at hv
      omega
    · rw [mul_assoc, ← Real.exp_add, Nat.cast_sub hy]
      congr 2
      push_cast
      ring

include hD hκ h0 hplane in
/-- The sum over `y` of the energies that a charge at `y` adds at the origin converges absolutely.
-/
theorem summable_addedEnergy : Summable (addedEnergy a b ω) :=
  Summable.of_norm_bounded ((summable_exp_supNorm hκ).mul_left (D * Real.exp κ)) fun y ↦ by
    rw [Real.norm_eq_abs]
    exact abs_addedEnergy_le hD hκ h0 hplane y

variable {L : ℕ} [NeZero L] (htorus : ∀ (m : ℕ), 2 * m + 5 ≤ L → ∀ (s₀ : ℤ × ℤ → ℤˣ)
    (s : ZMod L × ZMod L → ℤˣ) (ψ),
    (∀ v ∈ boxVertices m, s ((v.1 : ZMod L), (v.2 : ZMod L)) = s₀ v) → HasSignedMeans L a b s ψ →
      |originEnergy a b (torusMean ψ) - planeEnergy a b ω s₀| ≤ D * Real.exp (-(κ * m)))

theorem two_mul_supNorm_torusVertex_le (x : ZMod L × ZMod L) :
    2 * supNorm (torusVertex L x) ≤ L := by
  have h1 := ZMod.natAbs_valMinAbs_le x.1
  have h2 := ZMod.natAbs_valMinAbs_le x.2
  change 2 * max (x.1.valMinAbs.natAbs) (x.2.valMinAbs.natAbs) ≤ L
  omega

theorem torusVertex_zero : torusVertex L 0 = 0 := Prod.ext centred_zero centred_zero

variable (L) in
/-- Static charges at the vertices in `A`. -/
def setCharge (A : Finset (ZMod L × ZMod L)) (u : ZMod L × ZMod L) : ℤˣ := if u ∈ A then -1 else 1

include hD hκ h0 hplane htorus in
/-- The local energy, for the nearest charge `v` and the second nearest one `w`. -/
theorem abs_originEnergy_set_le_aux (hL : 5 ≤ L) (hb : 0 < b) {A : Finset (ZMod L × ZMod L)}
    {ψ ψ₀} (hψ : HasSignedMeans L a b (setCharge L A) ψ)
    (hψ₀ : HasSignedMeans L a b (fun _ ↦ 1) ψ₀) (u : ZMod L × ZMod L) {v w : ZMod L × ZMod L}
    (hv : v ∈ A) (hw : w ∈ A.erase v)
    (hle : supNorm (torusVertex L (v - u)) ≤ supNorm (torusVertex L (w - u)))
    (hmin : ∀ x ∈ A.erase v, supNorm (torusVertex L (w - u)) ≤ supNorm (torusVertex L (x - u))) :
    |originEnergy a b (torusMean (translate u ψ)) - originEnergy a b (torusMean (translate u ψ₀)) -
      ∑ x ∈ A, addedEnergy a b ω (torusVertex L (x - u))| ≤
        3 * D * Real.exp (3 * κ) *
          ∑ x ∈ A.erase v, Real.exp (-(κ * supNorm (torusVertex L (x - u)))) := by
  set n := supNorm (torusVertex L (w - u)) with hn
  have hn1 : 1 ≤ n := by
    by_contra h
    have h1 : n = 0 := by omega
    have h2 := supNorm_eq_zero (hn.symm.trans h1)
    have h3 := supNorm_eq_zero (Nat.le_zero.1 (hle.trans h1.le))
    have h4 := (torusVertex L).injective (h2.trans h3.symm)
    exact (ne_of_mem_erase hw) (sub_left_injective h4)
  have hnL : 2 * n ≤ L := two_mul_supNorm_torusVertex_le _
  have hcast : ∀ x ∈ boxVertices (n - 3), torusVertex L ((x.1 : ZMod L), (x.2 : ZMod L)) = x :=
    fun x hx ↦ by
      rw [mem_boxVertices] at hx
      exact Prod.ext (centred_intCast L (by omega)) (centred_intCast L (by omega))
  have h1 := htorus (n - 3) (by omega) (oneCharge (torusVertex L (v - u))) _ _ (fun x hx ↦ by
    rw [setCharge, oneCharge]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · by_cases h2 : ((x.1 : ZMod L), (x.2 : ZMod L)) + u = v
      · rw [← hcast x hx, ← h2, add_sub_cancel_right]
      · have h3 := hmin _ (mem_erase.2 ⟨h2, h⟩)
        rw [add_sub_cancel_right, hcast x hx] at h3
        have h4 := mem_boxVertices_iff.1 hx
        omega
    · have h2 : ((x.1 : ZMod L), (x.2 : ZMod L)) + u = v := by
        rw [h]
        refine eq_sub_iff_add_eq.1 ?_
        exact Prod.ext (intCast_centred _) (intCast_centred _)
      rwa [h2]) (hψ.translate hb u)
  have h2 := htorus (n - 3) (by omega) (fun _ ↦ 1) _ _ (fun x hx ↦ rfl) (hψ₀.translate hb u)
  set S := ∑ x ∈ A.erase v, Real.exp (-(κ * supNorm (torusVertex L (x - u)))) with hS
  have hnS : Real.exp (-(κ * n)) ≤ S :=
    single_le_sum (f := fun x ↦ Real.exp (-(κ * supNorm (torusVertex L (x - u)))))
      (fun _ _ ↦ (Real.exp_pos _).le) hw
  have h5 : Real.exp κ ≤ Real.exp (3 * κ) := Real.exp_le_exp.2 (by linarith)
  have hS0 : 0 < S := (Real.exp_pos _).trans_le hnS
  have h3 : |∑ x ∈ A.erase v, addedEnergy a b ω (torusVertex L (x - u))| ≤
      D * Real.exp (3 * κ) * S := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦
      abs_addedEnergy_le hD hκ h0 hplane _).trans ?_)
    rw [← mul_sum]
    gcongr
  have h4 : D * Real.exp (-(κ * ((n - 3 : ℕ) : ℝ))) ≤ D * Real.exp (3 * κ) * S := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (mul_le_mul_of_nonneg_left hnS (Real.exp_pos _).le)) hD.le
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : (n : ℝ) ≤ ((n - 3 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : n ≤ n - 3 + 3)
    nlinarith
  have h9 : addedEnergy a b ω (torusVertex L (v - u)) =
      planeEnergy a b ω (oneCharge (torusVertex L (v - u))) - planeEnergy a b ω fun _ ↦ 1 := rfl
  rw [← add_sum_erase _ _ hv, h9]
  have h1' := abs_le.1 (h1.trans h4)
  have h2' := abs_le.1 (h2.trans h4)
  have h3' := abs_le.1 h3
  rw [show 3 * D * Real.exp (3 * κ) * S = 3 * (D * Real.exp (3 * κ) * S) by ring, abs_le]
  constructor <;> linarith

include hD hκ h0 hplane htorus in
/-- **The local energy with several charges** is the sum of those of the single charges, up to terms
for the pairs of charges that are exponentially small in the distance from the more distant one. -/
theorem abs_originEnergy_set_le (hL : 5 ≤ L) (hb : 0 < b) {A : Finset (ZMod L × ZMod L)}
    (hA : 1 < A.card) {ψ ψ₀} (hψ : HasSignedMeans L a b (setCharge L A) ψ)
    (hψ₀ : HasSignedMeans L a b (fun _ ↦ 1) ψ₀) (u : ZMod L × ZMod L) :
    |originEnergy a b (torusMean (translate u ψ)) - originEnergy a b (torusMean (translate u ψ₀)) -
      ∑ x ∈ A, addedEnergy a b ω (torusVertex L (x - u))| ≤
        3 * D * Real.exp (3 * κ) * ∑ v ∈ A, ∑ w ∈ A.erase v,
          Real.exp (-(κ * (max (supNorm (torusVertex L (v - u)))
            (supNorm (torusVertex L (w - u))) : ℕ))) := by
  obtain ⟨v, hv, hv'⟩ := exists_min_image A (fun x ↦ supNorm (torusVertex L (x - u)))
    (card_pos.1 (by omega))
  have hne : (A.erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem hv]
    omega
  obtain ⟨w, hw, hw'⟩ := exists_min_image _ (fun x ↦ supNorm (torusVertex L (x - u))) hne
  refine (abs_originEnergy_set_le_aux hD hκ h0 hplane htorus hL hb hψ hψ₀ u hv hw
    (hv' w (mem_of_mem_erase hw)) hw').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun v ↦ ∑ w ∈ A.erase v,
    Real.exp (-(κ * (max (supNorm (torusVertex L (v - u)))
      (supNorm (torusVertex L (w - u))) : ℕ)))) (fun _ _ ↦ sum_nonneg fun _ _ ↦
        (Real.exp_pos _).le) hv)
  refine sum_congr rfl fun x hx ↦ ?_
  rw [max_eq_right (hv' x (mem_of_mem_erase hx))]

/-! ### The sums over the torus -/

/-- An exponential sum over the torus is at most the one over the plane. -/
theorem sum_exp_torusVertex_le {κ : ℝ} (hκ : 0 < κ) (v : ZMod L × ZMod L) :
    ∑ u, Real.exp (-(κ * supNorm (torusVertex L (v - u)))) ≤
      ∑' y : ℤ × ℤ, Real.exp (-(κ * supNorm y)) := by
  have h1 := (summable_exp_supNorm hκ).sum_le_tsum (univ.map (torusVertex L))
    fun _ _ ↦ (Real.exp_pos _).le
  rw [sum_map] at h1
  rw [← Equiv.sum_comp (Equiv.subLeft v)] at h1
  exact h1

include hD hκ h0 hplane in
/-- The sum over a torus of side at least `2 d` of the energies that a charge at `v` adds to the
local energies differs from the sum over the plane by at most a constant times `e^{-κ d / 2}`. -/
theorem abs_sum_addedEnergy_sub_le {d : ℕ} (hd : 2 * d ≤ L) (v : ZMod L × ZMod L) :
    |∑ u, addedEnergy a b ω (torusVertex L (v - u)) - ∑' y, addedEnergy a b ω y| ≤
      D * Real.exp κ * Real.exp (-(κ / 2 * d)) *
        ∑' y : ℤ × ℤ, Real.exp (-(κ / 2 * supNorm y)) := by
  classical
  have hs := summable_addedEnergy hD hκ h0 hplane
  have h1 : ∑ u, addedEnergy a b ω (torusVertex L (v - u)) =
      ∑ y ∈ univ.map (torusVertex L), addedEnergy a b ω y := by
    rw [sum_map]
    exact Equiv.sum_comp (Equiv.subLeft v) fun x ↦ addedEnergy a b ω (torusVertex L x)
  set f : ℤ × ℤ → ℝ := fun y ↦
    if y ∈ univ.map (torusVertex L) then 0 else addedEnergy a b ω y with hf
  have h2 : HasSum f (∑' y, addedEnergy a b ω y -
      ∑ y ∈ univ.map (torusVertex L), addedEnergy a b ω y) := by
    have h3 := hs.hasSum.sub (hasSum_sum_of_ne_finset_zero
      (f := fun y ↦ if y ∈ univ.map (torusVertex L) then addedEnergy a b ω y else 0)
      (s := univ.map (torusVertex L)) fun y hy ↦ ite_eq_right hy)
    rw [sum_congr rfl fun y hy ↦ ite_eq_left hy] at h3
    refine h3.congr_fun fun y ↦ ?_
    simp only [hf]
    split_ifs <;> simp
  rw [h1, abs_sub_comm, ← h2.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (((summable_exp_supNorm (half_pos hκ)).hasSum).mul_left _) fun y ↦ ?_
  simp only [hf]
  split_ifs with hy
  · rw [norm_zero]
    positivity
  · rw [Real.norm_eq_abs]
    refine (abs_addedEnergy_le hD hκ h0 hplane y).trans ?_
    rw [mul_assoc (D * Real.exp κ), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h3 : d ≤ supNorm y := by
      by_contra h3
      refine hy (Finset.mem_map.2 ⟨((y.1 : ZMod L), (y.2 : ZMod L)), mem_univ _, ?_⟩)
      have h4 := mem_boxVertices.1 (mem_boxVertices_iff.2 (le_refl (supNorm y)))
      exact Prod.ext (centred_intCast L (by omega)) (centred_intCast L (by omega))
    have h4 : (d : ℝ) ≤ supNorm y := by exact_mod_cast h3
    nlinarith

/-- The triangle inequality for the distance on the torus. -/
theorem supNorm_torusVertex_sub_le (u v w : ZMod L × ZMod L) : supNorm (torusVertex L (v - w)) ≤
    supNorm (torusVertex L (v - u)) + supNorm (torusVertex L (w - u)) := by
  have key : ∀ x y z : ZMod L, (centred L (y - z)).natAbs ≤
      (centred L (y - x)).natAbs + (centred L (z - x)).natAbs := fun x y z ↦ by
    have h1 := ZMod.natAbs_valMinAbs_add_le (y - x) (-(z - x))
    have h2 := ZMod.natAbs_valMinAbs_neg (z - x)
    rw [show y - x + -(z - x) = y - z by ring] at h1
    change (y - z).valMinAbs.natAbs ≤ (y - x).valMinAbs.natAbs + (z - x).valMinAbs.natAbs
    omega
  have h1 := key u.1 v.1 w.1
  have h2 := key u.2 v.2 w.2
  change max (centred L (v.1 - w.1)).natAbs (centred L (v.2 - w.2)).natAbs ≤
    max (centred L (v.1 - u.1)).natAbs (centred L (v.2 - u.2)).natAbs +
      max (centred L (w.1 - u.1)).natAbs (centred L (w.2 - u.2)).natAbs
  omega

/-- The sum over `u` of `e^{-κ max(|v - u|, |w - u|)}` is at most a constant times
`e^{-κ |v - w| / 4}`. -/
theorem sum_exp_max_le {κ : ℝ} (hκ : 0 < κ) (v w : ZMod L × ZMod L) :
    ∑ u, Real.exp (-(κ * (max (supNorm (torusVertex L (v - u)))
      (supNorm (torusVertex L (w - u))) : ℕ))) ≤
        Real.exp (-(κ / 4 * supNorm (torusVertex L (v - w)))) *
          ∑' y : ℤ × ℤ, Real.exp (-(κ / 2 * supNorm y)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_exp_torusVertex_le (half_pos hκ) v)
    (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 : (supNorm (torusVertex L (v - w)) : ℝ) ≤
      supNorm (torusVertex L (v - u)) + supNorm (torusVertex L (w - u)) := by
    exact_mod_cast supNorm_torusVertex_sub_le u v w
  have h5 : (supNorm (torusVertex L (v - u)) : ℝ) ≤ (max (supNorm (torusVertex L (v - u)))
      (supNorm (torusVertex L (w - u))) : ℕ) := by exact_mod_cast le_max_left _ _
  have h6 : (supNorm (torusVertex L (w - u)) : ℝ) ≤ (max (supNorm (torusVertex L (v - u)))
      (supNorm (torusVertex L (w - u))) : ℕ) := by exact_mod_cast le_max_right _ _
  nlinarith

/-- The energy of the charges themselves: `2 J` for each. -/
theorem sum_setCharge (A : Finset (ZMod L × ZMod L)) :
    ∑ u, ((setCharge L A u : ℤ) : ℝ) =
      ∑ _u : ZMod L × ZMod L, (((1 : ℤˣ) : ℤ) : ℝ) - 2 * A.card := by
  have h1 : ∀ u, ((setCharge L A u : ℤ) : ℝ) = (((1 : ℤˣ) : ℤ) : ℝ) - if u ∈ A then 2 else 0 :=
    fun u ↦ by
      rw [setCharge]
      split_ifs <;> norm_num
  simp only [h1, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

include hD hκ h0 hplane htorus in
/-- **The energy of several charges** on one torus: for a set `A` of at least two charges,
`|E - E₀ - |A| (2 J + Σ_y e(y))|` is at most a constant times `Σ_{v ≠ w ∈ A} e^{-κ |v - w| / 4}`,
where `e(y)` is the energy that a charge at `y` adds at the origin. -/
theorem abs_setEnergy_sub_le (hL : 5 ≤ L) (hb : 0 < b) {A : Finset (ZMod L × ZMod L)}
    (hA : 1 < A.card) {J E₀ E : ℝ} (h₀ : IsLowestChargeEnergy L a b J (fun _ ↦ 1) E₀)
    (h₁ : IsLowestChargeEnergy L a b J (setCharge L A) E) :
    |E - E₀ - A.card * (2 * J + ∑' y, addedEnergy a b ω y)| ≤
      4 * D * Real.exp (3 * κ) * (∑' y : ℤ × ℤ, Real.exp (-(κ / 2 * supNorm y))) *
        ∑ v ∈ A, ∑ w ∈ A.erase v, Real.exp (-(κ / 4 * supNorm (torusVertex L (v - w)))) := by
  obtain ⟨ψ₀, hm₀, hn₀, he₀⟩ := h₀.exists_state
  obtain ⟨ψ, hm, hn, he⟩ := h₁.exists_state
  have hψ₀ := (IsLowestChargeState.mk hm₀ hn₀ ⟨E₀, h₀, he₀⟩).hasSignedMeans hb
  have hψ := (IsLowestChargeState.mk hm hn ⟨E, h₁, he⟩).hasSignedMeans hb
  set M := ∑' y : ℤ × ℤ, Real.exp (-(κ / 2 * supNorm y)) with hM
  have hM0 : 0 ≤ M := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  set R := ∑ v ∈ A, ∑ w ∈ A.erase v, Real.exp (-(κ / 4 * supNorm (torusVertex L (v - w)))) with hR
  have h2 : E - E₀ = ∑ u, (originEnergy a b (torusMean (translate u ψ)) -
      originEnergy a b (torusMean (translate u ψ₀))) + A.card * (2 * J) := by
    rw [energy_eq_sum (by omega) hm hn he, energy_eq_sum (by omega) hm₀ hn₀ he₀,
      sum_setCharge, sum_sub_distrib]
    ring
  have h3 : |∑ u, (originEnergy a b (torusMean (translate u ψ)) -
      originEnergy a b (torusMean (translate u ψ₀)) -
        ∑ x ∈ A, addedEnergy a b ω (torusVertex L (x - u)))| ≤
          3 * (D * Real.exp (3 * κ) * M * R) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ ↦
      abs_originEnergy_set_le hD hκ h0 hplane htorus hL hb hA hψ hψ₀ u).trans ?_)
    rw [← mul_sum, sum_comm]
    have h4 : ∑ v ∈ A, ∑ u, ∑ w ∈ A.erase v,
        Real.exp (-(κ * (max (supNorm (torusVertex L (v - u)))
          (supNorm (torusVertex L (w - u))) : ℕ))) ≤ M * R := by
      rw [hR, mul_sum]
      refine sum_le_sum fun v _ ↦ ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun w _ ↦ ?_
      rw [mul_comm M]
      exact sum_exp_max_le hκ v w
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)
  have h5 : |∑ x ∈ A, (∑ u, addedEnergy a b ω (torusVertex L (x - u)) -
      ∑' y, addedEnergy a b ω y)| ≤ D * Real.exp (3 * κ) * M * R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hR, mul_sum]
    refine sum_le_sum fun v hv ↦ ?_
    obtain ⟨w, hw⟩ : (A.erase v).Nonempty := by
      rw [← card_pos, card_erase_of_mem hv]
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun w ↦ Real.exp (-(κ / 4 * supNorm (torusVertex L (v - w)))))
      (fun _ _ ↦ (Real.exp_pos _).le) hw) (by positivity))
    refine (abs_sum_addedEnergy_sub_le hD hκ h0 hplane
      (two_mul_supNorm_torusVertex_le (v - w)) v).trans ?_
    rw [← hM, mul_right_comm]
    have h6 : Real.exp κ ≤ Real.exp (3 * κ) := Real.exp_le_exp.2 (by linarith)
    have h7 : Real.exp (-(κ / 2 * supNorm (torusVertex L (v - w)))) ≤
        Real.exp (-(κ / 4 * supNorm (torusVertex L (v - w)))) := by
      refine Real.exp_le_exp.2 ?_
      have h8 : (0 : ℝ) ≤ supNorm (torusVertex L (v - w)) := Nat.cast_nonneg _
      nlinarith
    gcongr
  rw [sum_sub_distrib, sum_comm] at h3
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h5
  have h6 := abs_le.1 h3
  have h7 := abs_le.1 h5
  rw [h2, show 4 * D * Real.exp (3 * κ) * M * R = 4 * (D * Real.exp (3 * κ) * M * R) by ring,
    abs_le]
  constructor <;> linarith

end Estimates

end Local

/-- The distance on the torus is at most twice the one in the maximum norm. -/
theorem vertexDist_le_two_mul {L : ℕ} (v w : ZMod L × ZMod L) :
    vertexDist L v w ≤ 2 * supNorm (torusVertex L (v - w)) := by
  have h1 : vertexDist L v w =
      (v.1 - w.1).valMinAbs.natAbs + (v.2 - w.2).valMinAbs.natAbs := by
    rw [vertexDist, YangMills.latticeDist, Fin.sum_univ_two]
    rfl
  rw [h1]
  change _ ≤ 2 * max (v.1 - w.1).valMinAbs.natAbs (v.2 - w.2).valMinAbs.natAbs
  omega

/-- Charges at `v` and `w` are the charges at the vertices of the set `{v, w}`. -/
theorem pairCharge_eq_setCharge {L : ℕ} [NeZero L] (v w : ZMod L × ZMod L) :
    pairCharge v w = setCharge L {v, w} := funext fun u ↦ by
  rw [pairCharge, setCharge]
  exact if_congr (by simp) rfl rfl

/-- **Static charges do not interact, up to exponentially small terms.** For `a < l |β|`, `l` the
critical value of the `ℤ₂` gauge theory, let `ω` be the limit states with static charges, and `ε`
the energy of one charge on the plane without the term with the `A_v`, an absolutely convergent sum.
Then `ε ≥ 0`, and on all large tori, for all `J` and every finite set `A` of at least two charges,
the lowest energy `E` with the charges `A` and the lowest energy `E₀` without charges satisfy
`|E - E₀ - |A| (2 J + ε)| ≤ C Σ_{v ≠ w ∈ A} e^{-c |v - w|}`, with the same `C` and `c > 0`. -/
theorem exists_chargeEnergy : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → ∃ ω, IsChargeLimit a (2 * |β|) ω ∧ Summable (addedEnergy a (2 * |β|) ω) ∧
      0 ≤ ∑' y, addedEnergy a (2 * |β|) ω y ∧
      ∃ (C c : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ A : Finset (ZMod L × ZMod L), 1 < A.card → ∀ J E₀ E : ℝ,
          IsLowestChargeEnergy L a (2 * |β|) J (fun _ ↦ 1) E₀ →
          IsLowestChargeEnergy L a (2 * |β|) J (setCharge L A) E →
            |E - E₀ - A.card * (2 * J + ∑' y, addedEnergy a (2 * |β|) ω y)| ≤
              C * ∑ v ∈ A, ∑ w ∈ A.erase v, Real.exp (-(c * vertexDist L v w))) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  obtain ⟨-, -, -, ω, -, -, -, hω, -, -⟩ := exists_chargeStates ha.le hβ hcrit
  have hω' : IsChargeLimit a (-(2 * β)) ω := hω
  obtain ⟨D, κ, L₀, hD, hκ, Hloc⟩ := exists_localEnergy ha.le hβ hcrit
  obtain ⟨htorus, h0, hplane⟩ := Hloc ω hω'
  have hb : 0 < -(2 * β) := by linarith
  rw [show 2 * |β| = -(2 * β) by rw [abs_of_neg hβ, mul_neg]]
  set M := ∑' y : ℤ × ℤ, Real.exp (-(κ / 2 * supNorm y)) with hM
  have hM0 : 0 < M := (summable_exp_supNorm (half_pos hκ)).tsum_pos
    (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have key : ∀ (L : ℕ) [NeZero L], max L₀ 5 ≤ L → ∀ A : Finset (ZMod L × ZMod L), 1 < A.card →
      ∀ J E₀ E : ℝ, IsLowestChargeEnergy L a (-(2 * β)) J (fun _ ↦ 1) E₀ →
        IsLowestChargeEnergy L a (-(2 * β)) J (setCharge L A) E →
          |E - E₀ - A.card * (2 * J + ∑' y, addedEnergy a (-(2 * β)) ω y)| ≤
            4 * D * Real.exp (3 * κ) * M * ∑ v ∈ A, ∑ w ∈ A.erase v,
              Real.exp (-(κ / 4 * supNorm (torusVertex L (v - w)))) :=
    fun L _ hL A hA J E₀ E h₀ h₁ ↦ abs_setEnergy_sub_le hD hκ h0 hplane
      (fun m hm ↦ htorus m L ((le_max_left _ _).trans hL) hm) ((le_max_right _ _).trans hL) hb
      hA h₀ h₁
  refine ⟨ω, hω', summable_addedEnergy hD hκ h0 hplane, ?_, 4 * D * Real.exp (3 * κ) * M, κ / 8,
    max L₀ 5, by positivity, by positivity, fun L _ hL A hA J E₀ E h₀ h₁ ↦ ?_⟩
  · -- pairs at a large distance
    have hlim : Tendsto (fun k : ℕ ↦ 4 * D * Real.exp (3 * κ) * M *
        (2 * Real.exp (-(κ / 4 * k)))) atTop (𝓝 0) := by
      have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < κ / 4))).const_mul
          2).const_mul (4 * D * Real.exp (3 * κ) * M)
      rwa [mul_zero, mul_zero] at h2
    have h3 : ∀ k : ℕ, 1 ≤ k → -(4 * D * Real.exp (3 * κ) * M * (2 * Real.exp (-(κ / 4 * k)))) ≤
        2 * ∑' y, addedEnergy a (-(2 * β)) ω y := fun k hk ↦ by
      have : NeZero (L₀ + 5 + 2 * k) := ⟨by omega⟩
      set v : ZMod (L₀ + 5 + 2 * k) × ZMod (L₀ + 5 + 2 * k) := (((k : ℤ) : ZMod _), 0) with hv
      have h4 : torusVertex (L₀ + 5 + 2 * k) v = ((k : ℤ), 0) :=
        Prod.ext (centred_intCast _ (by omega)) centred_zero
      have hne : v ≠ 0 := fun h ↦ by
        rw [h, torusVertex_zero] at h4
        have h5 : (0 : ℤ) = k := congrArg Prod.fst h4
        omega
      have h4' : supNorm (torusVertex (L₀ + 5 + 2 * k) (0 - v)) = k := by
        have h5 : 0 - v = (((-(k : ℤ) : ℤ) : ZMod (L₀ + 5 + 2 * k)), 0) := by
          rw [zero_sub, hv, Prod.neg_mk, neg_zero, Int.cast_neg]
        have h6 : torusVertex (L₀ + 5 + 2 * k) (0 - v) = (-(k : ℤ), 0) := by
          rw [h5]
          exact Prod.ext (centred_intCast _ (by omega)) centred_zero
        rw [h6]
        simp [supNorm]
      obtain ⟨⟨E₀, h₀⟩, E₁, h₁⟩ := exists_isLowestChargeEnergy_zero (L := L₀ + 5 + 2 * k) a
        (-(2 * β)) hne
      have h6 := energy_one_le (by omega) ha.le h₀ h₁
      rw [pairCharge_eq_setCharge] at h₁
      have h5 := key (L₀ + 5 + 2 * k) (by omega) _ (by rw [card_pair hne]; omega) 0 E₀ E₁ h₀ h₁
      have h8 : (({v, 0} : Finset (ZMod (L₀ + 5 + 2 * k) × ZMod (L₀ + 5 + 2 * k))).erase v) = {0} :=
        by rw [erase_insert (by simpa using hne)]
      have h9 : (({v, 0} : Finset (ZMod (L₀ + 5 + 2 * k) × ZMod (L₀ + 5 + 2 * k))).erase 0) = {v} :=
        by rw [pair_comm, erase_insert (by simpa using hne.symm)]
      rw [card_pair hne, sum_pair hne, h8, h9, sum_singleton, sum_singleton, sub_zero, h4, h4',
        show supNorm ((k : ℤ), 0) = k by simp [supNorm]] at h5
      have h7 := (abs_le.1 h5).2
      push_cast at h7
      linarith
    have h5 := le_of_tendsto hlim.neg ((eventually_ge_atTop 1).mono h3)
    linarith
  · refine (key L hL A hA J E₀ E h₀ h₁).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ Real.exp_le_exp.2 ?_) (by positivity))
    have h2 : (vertexDist L v w : ℝ) ≤ 2 * supNorm (torusVertex L (v - w)) := by
      exact_mod_cast vertexDist_le_two_mul v w
    nlinarith

/-- **There is no force between two distant static charges, up to an exponentially small one.** For
`a < l |β|`, `l` the critical value of the `ℤ₂` gauge theory, there is `ε ≥ 0` that does not depend
on the size of the torus, on the positions of the charges or on `J`, such that the lowest energies
`E₁` with charges at `v ≠ w` and `E₀` without charges satisfy
`|E₁ - E₀ - 2 (2 J + ε)| ≤ C e^{-c d}`, `d` the distance of `v` and `w` on the torus, for all large
tori. In particular `E₁ - E₀ → 2 (2 J + ε)` for `d → ∞`, and this determines `ε`. The formula for
`ε` is that of `LGT.Z2.exists_chargeEnergy`. -/
theorem exists_pairEnergy : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → ∃ (ε C c : ℝ) (L₀ : ℕ), 0 ≤ ε ∧ 0 < C ∧ 0 < c ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ v w : ZMod L × ZMod L, v ≠ w → ∀ J E₀ E₁ : ℝ,
        IsLowestChargeEnergy L a (2 * |β|) J (fun _ ↦ 1) E₀ →
        IsLowestChargeEnergy L a (2 * |β|) J (pairCharge v w) E₁ →
          |E₁ - E₀ - 2 * (2 * J + ε)| ≤ C * Real.exp (-(c * vertexDist L v w))) := by
  obtain ⟨l, hl, H⟩ := exists_chargeEnergy
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 ↦ ?_⟩⟩
  obtain ⟨ω, -, -, hε, C, c, L₀, hC, hc, Hset⟩ := (H ha hβ).2 h1
  refine ⟨_, 2 * C, c, L₀, hε, by positivity, hc, fun L _ hL v w hvw J E₀ E₁ h₀ h₁ ↦ ?_⟩
  rw [pairCharge_eq_setCharge] at h₁
  have h2 := Hset L hL _ (by rw [card_pair hvw]; omega) J E₀ E₁ h₀ h₁
  have h8 : ({v, w} : Finset (ZMod L × ZMod L)).erase v = {w} := by
    rw [erase_insert (by simpa using hvw)]
  have h9 : ({v, w} : Finset (ZMod L × ZMod L)).erase w = {v} := by
    rw [pair_comm, erase_insert (by simpa using hvw.symm)]
  have h10 : vertexDist L w v = vertexDist L v w := latticeDist_comm _ _
  rw [card_pair hvw, sum_pair hvw, h8, h9, sum_singleton, sum_singleton, h10, ← two_mul,
    ← mul_assoc, mul_comm C 2] at h2
  exact_mod_cast h2

end LGT.Z2

end
