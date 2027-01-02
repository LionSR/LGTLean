/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeLevels
import LGTLean.Examples.Z2Square.ChargePlane
import LGTLean.Examples.Z2Square.NeutralOperators

/-!
# A gap at fixed charges on the plane for every distribution of static charges

Consider `H = κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v` on the links of `ℤ²`, where `A_v` is the
product of the `X_e` at the vertex `v` and static charges `s` are given eigenvalues
`A_v = s_v = ±1`, for `0 < κ < l |β|`, `l` the critical value. Let `ω_s` be the state of the plane
with the static charges `s`, the limit of the lowest states on tori
(`LGT.Z2.exists_chargeStates_plane`), and let `𝒦_s` be the closure of the vectors `O Ω`, `O` local
and *neutral*, that is, commuting with all `A_v`, in the Hilbert space of `ω_s`. **The Hamiltonian
of the infinite system, restricted to `𝒦_s`, has `0` as a simple eigenvalue and the rest of its
spectrum in `[g, ∞)`, with one `g > 0` for all distributions `s` of charges, finitely or
infinitely many, and all `J`** (`LGT.Z2.exists_chargeState_gap`).

*Proof.* On the tori the lowest state of one class has the gap `g` in its class
(`LGT.Z2.exists_chargeLevels_of_criterion`). A neutral local operator does not change the class if
the torus is large (`LGT.Z2.signFlip_mem_classTorusSpace`), and the dynamics preserves `𝒦_s`
(`LGT.Z2.starDynamics_neutral`). So `ManyBody.ConvergesLocally.isGappedStateOn` applies.

**Why at fixed charges.** The whole Hilbert space of `ω_s` contains states with other charges, for
instance those in which one charge was moved. If `s` has a charge, these can have the same energy,
so a gap on the whole space is not expected. Without charges and for `J > 0` a change of the
charges costs energy, and `ω_1` has a gap on the whole space, `LGT.Z2.exists_planeState`; there
the statement here is weaker, but it holds for `J ≤ 0` as well.

**Limits.** Nothing is said about `κ ≥ l |β|`, about a second field, or about other states of the
plane with the same charges than the limit of the lowest states on tori.

## Main results

* `LGT.Z2.signFlip_mem_classTorusSpace`, `LGT.Z2.gap_classTorusSpace`,
  `LGT.Z2.exists_chargeState_gap`.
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

section Torus

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

variable (L) in
/-- The states of the torus in one class, on the plane. -/
def classTorusSpace (s : ZMod L × ZMod L → ℤˣ) (w : ℤˣ × ℤˣ) : Submodule ℂ (ConfigL2 𝔼 ℤˣ) :=
  (chargeClass L s w).map ((placeState (torusLink L)).comp (linkEquiv L).toLinearMap)

/-- A vector lies in `classTorusSpace L s w` if and only if it is a state of the torus in this
class, placed on the plane. -/
theorem mem_classTorusSpace {s : ZMod L × ZMod L → ℤˣ} {w : ℤˣ × ℤˣ} {x : ConfigL2 𝔼 ℤˣ} :
    x ∈ classTorusSpace L s w ↔ ∃ φ ∈ chargeClass L s w, torusState L φ = x := Iff.rfl

theorem finiteDimensional_of_le_classTorusSpace {s : ZMod L × ZMod L → ℤˣ} {w : ℤˣ × ℤˣ}
    {K : Submodule ℂ (ConfigL2 𝔼 ℤˣ)} (h : K ≤ classTorusSpace L s w) : FiniteDimensional ℂ K :=
  Submodule.finiteDimensional_of_le (S₂ := torusSpace L) fun x hx ↦ by
    obtain ⟨φ, -, rfl⟩ := mem_classTorusSpace.1 (h hx)
    exact (mem_torusSpace L).2 ⟨φ, rfl⟩

instance (s : ZMod L × ZMod L → ℤˣ) (w : ℤˣ × ℤˣ) :
    FiniteDimensional ℂ (classTorusSpace L s w) := finiteDimensional_of_le_classTorusSpace le_rfl

/-- **The product `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` does not change the class** if `G` is closed, that
is, has an even number of links at every vertex, and the torus is large compared with `G` and `F`.
-/
theorem signFlip_mem_classTorusSpace {r : ℕ} (hL : 2 * r + 6 < L) {s : ZMod L × ZMod L → ℤˣ}
    (hs : ∏ v, s v = 1) {w : ℤˣ × ℤˣ} {G F : Finset 𝔼} (hG : ∀ e ∈ G, e.1 ∈ boxVertices r)
    (hF : ∀ e ∈ F, e.1 ∈ boxVertices r) (hcl : IsClosedSet G) {x : ConfigL2 𝔼 ℤˣ}
    (hx : x ∈ classTorusSpace L s w) : signFlip G F x ∈ classTorusSpace L s w := by
  obtain ⟨φ, hφ, rfl⟩ := mem_classTorusSpace.1 hx
  obtain ⟨S₀, hS₀, hGS⟩ := exists_plaquettes hcl hG
  obtain ⟨G', rfl⟩ := exists_map_torusLink (L := L) (by omega) hG
  obtain ⟨F', rfl⟩ := exists_map_torusLink (L := L) (by omega) hF
  obtain ⟨S, hS⟩ := exists_map_torusVertex (L := L) (by omega) hS₀
  obtain ⟨j, h1, h2⟩ := exists_linkSigns hs w
  obtain ⟨y, -, rfl⟩ := exists_chargeMap_eq h1 h2 hφ
  obtain ⟨z, hz, -⟩ := exists_localProduct_chargeMap (F := F') j
    (prod_eq_prod_plaquetteSign hL hS₀ hS hGS) y
  rw [signFlip_torusState, hz]
  exact mem_classTorusSpace.2 ⟨_, chargeMap_mem h1 h2 z, rfl⟩

/-- A local operator that commutes with all `A_v` preserves each class on a large torus. -/
theorem apply_mem_classTorusSpace {r : ℕ} (hL : 2 * r + 6 < L) {s : ZMod L × ZMod L → ℤˣ}
    (hs : ∏ v, s v = 1) {w : ℤˣ × ℤˣ} {S₀ : Finset 𝔼} (hr : ∀ e ∈ S₀, e.1 ∈ boxVertices r)
    {X : ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ} (hX : X ∈ (configNet 𝔼 ℤˣ).region S₀)
    (hc : ∀ v, Commute (starOp v) X) {x : ConfigL2 𝔼 ℤˣ} (hx : x ∈ classTorusSpace L s w) :
    X x ∈ classTorusSpace L s w := by
  have h1 := mem_span_closed hX hc
  clear hX hc
  induction h1 using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨G, F, hG, hF, hcl, rfl⟩ := hT
    exact signFlip_mem_classTorusSpace hL hs (fun e he ↦ hr e (hG he)) (fun e he ↦ hr e (hF he))
      hcl hx
  | zero => exact zero_mem _
  | add T T' _ _ h h' => exact add_mem h h'
  | smul c T _ h => exact Submodule.smul_mem _ c h

/-- The Hamiltonian of the torus preserves each class. -/
theorem totalOn_mem_classTorusSpace (hL : 2 ≤ L) {κ b J : ℝ} {s : ZMod L × ZMod L → ℤˣ}
    (hs : ∏ v, s v = 1) {w : ℤˣ × ℤˣ} {x : ConfigL2 𝔼 ℤˣ} (hx : x ∈ classTorusSpace L s w) :
    Potential.totalOn (torusWindow L) (torusPotential L κ b J 0) x ∈ classTorusSpace L s w := by
  obtain ⟨φ, hφ, rfl⟩ := mem_classTorusSpace.1 hx
  obtain ⟨j, h1, h2⟩ := exists_linkSigns hs w
  obtain ⟨y, -, rfl⟩ := exists_chargeMap_eq h1 h2 hφ
  rw [totalOn_torusState L hL, twoFieldHamiltonian_chargeMap h1 h2]
  exact mem_classTorusSpace.2 ⟨_, chargeMap_mem h1 h2 _, rfl⟩

/-- **The gap in one class as a bound for the quadratic form**: if `ψ` is an eigenvector with the
energy `E` and all other energies in the class are at least `E + g`, then
`⟨x, H x⟩ ≥ (E + g) ‖x‖²` for all `x` in the class that are orthogonal to `ψ`. -/
theorem gap_classTorusSpace (hL : 2 ≤ L) {κ b J E g : ℝ} {s : ZMod L × ZMod L → ℤˣ}
    (hs : ∏ v, s v = 1) {w : ℤˣ × ℤˣ} {ψ : 𝓗}
    (hψE : twoFieldHamiltonian L κ b J (0 : ℝ) ψ = (E : ℂ) • ψ)
    (hgap : ∀ φ ∈ chargeClass L s w, φ ≠ 0 → ∀ μ : ℂ,
      twoFieldHamiltonian L κ b J (0 : ℝ) φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ (x = E ∧ φ ∈ Submodule.span ℂ {ψ} ∨ E + g ≤ x))
    {x : ConfigL2 𝔼 ℤˣ} (hx : x ∈ classTorusSpace L s w) (hψx : ⟪torusState L ψ, x⟫_ℂ = 0) :
    (E + g) * ‖x‖ ^ 2 ≤
      (⟪x, Potential.totalOn (torusWindow L) (torusPotential L κ b J 0) x⟫_ℂ).re := by
  set H := Potential.totalOn (torusWindow L) (torusPotential L κ b J 0) with hH
  have hHs : IsSelfAdjoint H := Potential.isSelfAdjoint_totalOn
    (isFiniteRange_shiftPotential (isNearShift_torusShift L) κ b J 0).star_eq _
  have hsm : ∀ (c : ℂ) (ξ : 𝓗), torusState L (c • ξ) = c • torusState L ξ := fun c ξ ↦ by
    rw [torusState, torusState, linkFun_smul, map_smul]
  have hHψ : H (torusState L ψ) = (E : ℂ) • torusState L ψ := by
    rw [hH, totalOn_torusState L hL, hψE, hsm]
  set K : Submodule ℂ (ConfigL2 𝔼 ℤˣ) :=
    classTorusSpace L s w ⊓ LinearMap.ker (innerSL ℂ (torusState L ψ)).toLinearMap with hK
  have hmem : ∀ y, y ∈ K ↔ y ∈ classTorusSpace L s w ∧ ⟪torusState L ψ, y⟫_ℂ = 0 := fun y ↦ by
    rw [hK, Submodule.mem_inf, LinearMap.mem_ker]
    rfl
  have := finiteDimensional_of_le_classTorusSpace (K := K) inf_le_left
  refine mul_sq_le_form_of_eigenvalues hHs (K := K) (fun y hy ↦ ?_) (fun y hy hy0 m hm ↦ ?_)
    ((hmem x).2 ⟨hx, hψx⟩)
  · obtain ⟨h1, h2⟩ := (hmem y).1 hy
    refine (hmem _).2 ⟨totalOn_mem_classTorusSpace hL hs h1, ?_⟩
    have h3 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hHs (torusState L ψ) y
    change ⟪H (torusState L ψ), y⟫_ℂ = ⟪torusState L ψ, H y⟫_ℂ at h3
    rw [← h3, hHψ, inner_smul_left, h2, mul_zero]
  · obtain ⟨h1, h2⟩ := (hmem y).1 hy
    obtain ⟨φ, hφ, rfl⟩ := mem_classTorusSpace.1 h1
    have hφ0 : φ ≠ 0 := fun h ↦ hy0 (by
      rw [h, torusState, show linkFun (0 : 𝓗) = 0 from map_zero linkFunHom, map_zero])
    obtain ⟨m', hm', h3⟩ := hgap φ hφ hφ0 m (torusState_injective (by
      rw [← totalOn_torusState L hL, hsm]
      exact hm))
    obtain rfl := Complex.ofReal_injective hm'
    refine h3.resolve_left fun h4 ↦ hy0 ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h4.2
    rw [hsm, inner_smul_right, inner_self_eq_norm_sq_to_K] at h2
    rw [hsm]
    rcases mul_eq_zero.1 h2 with h5 | h5
    · rw [h5, zero_smul]
    · have h6 : ‖torusState L ψ‖ = 0 := by simpa using h5
      rw [norm_eq_zero.1 h6, smul_zero]

end Torus

/-- **Every distribution of static charges has a gapped state on the plane**, at fixed charges. For
`a < l |β|`, `l` the critical value of the `ℤ₂` gauge theory, there are `g > 0` and states `ω s₀`,
one for every distribution `s₀` of static charges on `ℤ²`, finitely or infinitely many, with:

* `ω s₀` is the limit of every sequence of lowest states on tori with charges that converge to `s₀`;
* the Hamiltonian of the plane in the Hilbert space of `ω s₀`, restricted to the closure of the
  vectors `O Ω`, `O` local and commuting with all `A_v`, has **`0` as a simple eigenvalue and the
  rest of its spectrum in `[g, ∞)`**, with the same `g` for all `s₀` and all `J`. -/
theorem exists_chargeState_gap : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → ∃ (ω : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ) (g : ℝ), 0 < g ∧
      IsChargeLimit a (2 * |β|) ω ∧ ∀ s₀ J,
        IsStaticGroundState a (2 * |β|) J s₀ (ω s₀) ∧
        IsGappedStateOn (isDecayingPotential_plane a (2 * |β|) J 0) (ω s₀) neutralOperators g) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨C, κ, L₀, ω, hC, hκ, hω1, hω, hnear, -⟩ := exists_chargeStates ha.le hβ hcrit
  obtain ⟨_, _, g, L₁, _, _, hg, Hlev⟩ := exists_chargeLevels_of_criterion ha.le hβ hcrit
  have hω' : IsChargeLimit a (-(2 * β)) ω := hω
  rw [show 2 * |β| = -(2 * β) by rw [abs_of_neg hβ, mul_neg]]
  refine ⟨ω, g, hg, hω', fun s₀ J ↦
    ⟨hω'.isStaticGroundState ha.le hβ hcrit hω1 s₀ J, ?_⟩⟩
  -- lowest states of the first class on tori
  set N : ℕ → ℕ := fun n ↦ L₀ + L₁ + 2 * n + 5 with hN
  have hNe : ∀ n, NeZero (N n) := fun n ↦ ⟨by simp only [hN]; omega⟩
  have hNtop : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by simp only [hN]; omega : ∀ n, n ≤ N n) tendsto_id
  have hN2 : ∀ n, 2 ≤ N n := fun n ↦ by simp only [hN]; omega
  choose s hs hs' using fun n ↦ exists_torusCharges (L := N n) s₀ (m := n)
    (by simp only [hN]; omega)
  choose E ψ hψ _ hlow using fun n ↦ Hlev (N n) (by simp only [hN]; omega) J (s n) (hs n)
  have hconv := convergesLocally_torusPotential a (-(2 * β)) J 0 hNtop
  refine hconv.isGappedStateOn hg (F := fun n ↦ classTorusSpace (N n) (s n) 1)
    (fun n x hx ↦ totalOn_mem_classTorusSpace (hN2 n) (hs n) hx)
    (ψ := fun n ↦ torusState (N n) (ψ n 1)) (fun n ↦ mem_classTorusSpace.2 ⟨_, (hψ n 1).mem, rfl⟩)
    (fun n ↦ (hψ n 1).norm_eq) (e := fun n ↦ E n 1) (fun n ↦ ?_)
    (fun Δ' hΔ' ↦ .of_forall fun n x hx hx0 ↦ ?_) (hω1 s₀) ?_ one_mem_neutralOperators
    (fun X hX ↦ ?_) fun t X hX ↦ starDynamics_neutral a (-(2 * β)) J t hX
  · rw [totalOn_torusState (N n) (hN2 n), (hψ n 1).energy, torusState, torusState, linkFun_smul,
      map_smul]
  · refine le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (gap_classTorusSpace (hN2 n) (hs n) (hψ n 1).energy (hlow n 1) hx hx0)
  · refine tendsto_of_linkProduct (hω1 s₀) (fun n ↦ (hψ n 1).norm_eq) fun G F ↦ ?_
    obtain ⟨r, hr⟩ := exists_near_box (G ∪ F)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_boxError C hκ r))
    filter_upwards [eventually_ge_atTop (r + 1)] with n hn
    exact hnear s₀ n r hn (N n) (by simp only [hN]; omega) (by simp only [hN]; omega) (s n) _
      (hs' n) ((hψ n 1).hasSignedMeans hb) G F (fun e he ↦ hr e (mem_union_left _ he))
      fun e he ↦ hr e (mem_union_right _ he)
  · obtain ⟨⟨S₀, hS₀⟩, hc⟩ := mem_neutralOperators.1 hX
    obtain ⟨r, hr⟩ := exists_near_box S₀
    filter_upwards [hNtop.eventually_gt_atTop (2 * r + 6)] with n hn
    exact apply_mem_classTorusSpace hn (hs n) hr hS₀ hc
      (mem_classTorusSpace.2 ⟨_, (hψ n 1).mem, rfl⟩)

end LGT.Z2

end
