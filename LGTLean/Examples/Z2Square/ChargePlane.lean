/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeTranslation

/-!
# The states of the plane with static charges

Consider `H = κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v` on the links of `ℤ²`, where `A_v` is the
product of the `X_e` at the vertex `v` and a distribution `s` of static charges is a choice of the
eigenvalues `A_v = s_v = ±1`. Let `0 < κ < l |β|`, `l` the critical value, that is, consider the
whole phase with topological order. The following is proved in `LGT.Z2.exists_chargeStates_plane`.

* For every distribution `s` of static charges on the plane there is a state `ω_s` that is the
  limit of every sequence of lowest states on tori with charges that converge to `s`
  (`LGT.Z2.IsChargeLimit`). It is a ground state among the states with these charges.
* If `s` and `s'` agree in the box of size `m` around `z`, the values of the products of `Z_e` and
  `X_e` in the box of size `r < m` around `z` differ by at most `C (2 r + 3)⁴ e^{-c (m - r - 1)}`.
* Translations move the charges, the closed 't Hooft loops measure the parity of the charge
  inside, and without charges `ω_s` is, for `J > 0`, the gapped state of `LGT.Z2.exists_planeState`.
* **One charge** (`LGT.Z2.exists_isolatedChargeState`): the state of
  `LGT.Z2.exists_isolatedCharge` is the only limit of pairs of charges, no subsequence is needed,
  and far from the charge it is exponentially close to the vacuum.

**Limits.** The uniqueness is that of the limit of *lowest states on tori*. It is not claimed that
`ω_s` is the only state of the plane with the charges `s` and the properties of a ground state
(`LGT.Z2.IsStaticGroundState`). The gap above `ω_s` at fixed charges is
`LGT.Z2.exists_chargeState_gap`. Nothing is said about open boundary conditions, about
`κ ≥ l |β|`, or about a second field.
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

/-- **The limits of the lowest states with static charges**: for every distribution `s₀` of charges
on the plane all sequences of lowest states on larger and larger tori, with charges that converge to
`s₀` at every vertex, converge to the state `ω s₀`. -/
def IsChargeLimit (a b : ℝ) (ω : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ) : Prop :=
  ∀ s₀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (J : ℕ → ℝ) (s : ∀ n, ZMod (L n) × ZMod (L n) → ℤˣ)
    (ψ : ∀ n, StateSpace (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool)),
    Tendsto L atTop atTop →
    (∀ v : ℤ × ℤ, ∀ᶠ n in atTop, s n ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) = s₀ v) →
    (∀ n, IsLowestChargeState (L n) a b (J n) (s n) (ψ n)) →
    ∀ X, Tendsto (fun n ↦ ⟪torusState (L n) (ψ n), X.val (torusState (L n) (ψ n))⟫_ℂ) atTop
      (𝓝 (ω s₀ X))

/-- A vertex `v` with `|v₁| + |v₂| ≤ R` is in the box of size `R`. -/
theorem mem_boxVertices_of_le {v : ℤ × ℤ} {R : ℕ} (h : v.1.natAbs + v.2.natAbs ≤ R) :
    v ∈ boxVertices R := mem_boxVertices.2 (by omega)

section Limit

variable {a β : ℝ} {ω : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ}

/-- For every distribution `s₀` of static charges on the plane there is a sequence of lowest
states on tori whose size tends to infinity, with charges that converge to `s₀` at every vertex. -/
theorem exists_chargeSequence (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β)
    (s₀ : ℤ × ℤ → ℤˣ) : ∃ (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n))
      (s : ∀ n, ZMod (L n) × ZMod (L n) → ℤˣ)
      (ψ : ∀ n, StateSpace (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool)),
      Tendsto L atTop atTop ∧ (∀ n, 2 ≤ L n) ∧
      (∀ v : ℤ × ℤ, ∀ᶠ n in atTop, s n ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) = s₀ v) ∧
      ∀ n, IsLowestChargeState (L n) a (-(2 * β)) 0 (s n) (ψ n) := by
  obtain ⟨L₁, hL₁⟩ := exists_lowestState_box ha hβ h
  have hNe : ∀ n, NeZero (L₁ + 2 * n + 3) := fun n ↦ ⟨by omega⟩
  choose s ψ hs hψ using fun n ↦ hL₁ (L₁ + 2 * n + 3) (by omega) n (by omega) s₀
  refine ⟨_, hNe, s, ψ, tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ L₁ + 2 * n + 3) tendsto_id,
    fun n ↦ by omega, fun v ↦ ?_, hψ⟩
  filter_upwards [eventually_ge_atTop (v.1.natAbs + v.2.natAbs)] with n hn
  exact hs n v (mem_boxVertices_of_le hn)

/-- **The limits are ground states with static charges.** -/
theorem IsChargeLimit.isStaticGroundState (hω : IsChargeLimit a (-(2 * β)) ω) (ha : 0 ≤ a)
    (hβ : β < 0) (h : HasFiniteCriterion a β) (h1 : ∀ s₀, ω s₀ 1 = 1) (s₀ : ℤ × ℤ → ℤˣ) (J : ℝ) :
    IsStaticGroundState a (-(2 * β)) J s₀ (ω s₀) := by
  obtain ⟨L, _, s, ψ, hL, hL2, hs, hψ⟩ := exists_chargeSequence ha hβ h s₀
  choose E hE hψE using fun n ↦ ((hψ n).of_coupling J).energy
  exact isStaticGroundState_of_tendsto hL hL2 hE (fun n ↦ (hψ n).mem) (fun n ↦ (hψ n).norm_eq) hψE
    hs (h1 s₀) (hω s₀ L _ s ψ hL hs hψ)

/-- **The loops measure the parity of the charge in a box.** -/
theorem IsChargeLimit.apply_boxLoop (hω : IsChargeLimit a (-(2 * β)) ω) (ha : 0 ≤ a)
    (hβ : β < 0) (h : HasFiniteCriterion a β) (s₀ : ℤ × ℤ → ℤˣ) (R : ℕ) :
    ω s₀ (boxLoop R) = ((∏ v ∈ boxVertices R, s₀ v : ℤˣ) : ℤ) := by
  obtain ⟨L, _, s, ψ, hL, -, hs, hψ⟩ := exists_chargeSequence ha hβ h s₀
  refine apply_boxLoop_of_tendsto hL (fun n ↦ (hψ n).mem) (fun n ↦ (hψ n).norm_eq)
    (hω s₀ L _ s ψ hL hs hψ) ?_
  filter_upwards [(Finset.eventually_all (boxVertices R)).2 fun v _ ↦ hs v,
    hL.eventually_ge_atTop (2 * R + 1)] with n hn hn'
  rw [← prod_filter]
  refine prod_bij' (fun u _ ↦ torusVertex (L n) u)
    (fun v _ ↦ ((v.1 : ZMod (L n)), (v.2 : ZMod (L n)))) (fun u hu ↦ (mem_filter.1 hu).2)
    (fun v hv ↦ ?_) (fun u _ ↦ Prod.ext (intCast_centred _) (intCast_centred _)) (fun v hv ↦ ?_)
    fun u hu ↦ ?_
  · have h2 := mem_boxVertices.1 hv
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rwa [show torusVertex (L n) ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) = v from
      Prod.ext (centred_intCast _ (by omega)) (centred_intCast _ (by omega))]
  · have h2 := mem_boxVertices.1 hv
    exact Prod.ext (centred_intCast _ (by omega)) (centred_intCast _ (by omega))
  · rw [← hn _ (mem_filter.1 hu).2]
    exact congrArg (s n) (Prod.ext (intCast_centred _) (intCast_centred _)).symm

/-- **Translations** move the charges. -/
theorem IsChargeLimit.apply_translation (hω : IsChargeLimit a (-(2 * β)) ω) (ha : 0 ≤ a)
    (hβ : β < 0) (h : HasFiniteCriterion a β) (s₀ : ℤ × ℤ → ℤˣ) (z : ℤ × ℤ) (G F : Finset 𝔼) :
    ω s₀ (linkProduct (G.map (planeTranslation z)) (F.map (planeTranslation z))) =
      ω (fun v ↦ s₀ (v + z)) (linkProduct G F) := by
  obtain ⟨L, _, s, ψ, hL, -, hs, hψ⟩ := exists_chargeSequence ha hβ h s₀
  have h1 := hω s₀ L _ s ψ hL hs hψ
    (linkProduct (G.map (planeTranslation z)) (F.map (planeTranslation z)))
  have h2 := hω (fun v ↦ s₀ (v + z)) L _ (fun n v ↦ s n (v + ((z.1 : ZMod (L n)),
    (z.2 : ZMod (L n))))) (fun n ↦ translate ((z.1 : ZMod (L n)), (z.2 : ZMod (L n))) (ψ n)) hL
    (fun v ↦ by
      filter_upwards [hs (v + z)] with n hn
      rw [← hn]
      refine congrArg (s n) (Prod.ext ?_ ?_)
      · change (v.1 : ZMod (L n)) + (z.1 : ZMod (L n)) = ((v.1 + z.1 : ℤ) : ZMod (L n))
        push_cast; rfl
      · change (v.2 : ZMod (L n)) + (z.2 : ZMod (L n)) = ((v.2 + z.2 : ℤ) : ZMod (L n))
        push_cast; rfl)
    (fun n ↦ (hψ n).translate _) (linkProduct G F)
  set r := (G ∪ F).sup linkDistance with hr
  have hGF : ∀ e ∈ G ∪ F, e.1 ∈ boxVertices r := fun e he ↦
    mem_boxVertices_of_le (Finset.le_sup (f := linkDistance) he)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hL.eventually_gt_atTop (2 * (z.1.natAbs + z.2.natAbs + r))] with n hn
  exact inner_translate hn (fun e he ↦ hGF e (mem_union_left _ he))
    (fun e he ↦ hGF e (mem_union_right _ he)) (ψ n)

/-- **Without charges the limit is the gapped state of the plane.** -/
theorem IsChargeLimit.eq_planeState (hω : IsChargeLimit a (-(2 * β)) ω) {J C c g : ℝ}
    (hc : 0 < c) (hg : 0 < g) (hT : HasToricCodeOrder a (-(2 * β)) J)
    {ω₀ : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ} (h1' : ω₀ 1 = 1)
    (htr : ∀ z P Q, ω₀ (planeProduct z P Q) = ω₀ (planeProduct 0 P Q)) {C' c' : ℕ → ℝ}
    {L' : ℕ → ℕ} (hc' : ∀ r, 0 < c' r) {L₀ : ℕ} (H : ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L a (-(2 * β)) J 0 C c g ψ ∧
        ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L) (P Q : Finset ((ℕ × ℕ) × Bool)),
          (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → ∀ i j,
            ‖stateInner L (ψ i) (localProduct (P.image (linkAt v)) (Q.image (linkAt v))
              (ψ j)) - if i = j then ω₀ (planeProduct 0 P Q) else 0‖ ≤
                C' r * Real.exp (-(c' r * L))) : ω (fun _ ↦ 1) = ω₀ := by
  obtain ⟨L₁, hL₁⟩ := exists_mem_chargeSpace_of_isLowStates (C := C) hc hg hT
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1
    ((tendsto_mul_exp (L := id) tendsto_id hc C).eventually_lt_const hg)
  -- the lowest of the four states
  have key : ∀ n : ℕ, ∃ ψ : StateSpace (ZMod (L₀ + L₁ + L₂ + n + 1) × ZMod (L₀ + L₁ + L₂ + n + 1))
      ((ZMod (L₀ + L₁ + L₂ + n + 1) × ZMod (L₀ + L₁ + L₂ + n + 1)) × Bool),
      IsLowestChargeState (L₀ + L₁ + L₂ + n + 1) a (-(2 * β)) J (fun _ ↦ 1) ψ ∧
      ∀ r, L' r ≤ L₀ + L₁ + L₂ + n + 1 → ∀ (v) (P Q : Finset ((ℕ × ℕ) × Bool)),
        (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) →
          ‖stateInner (L₀ + L₁ + L₂ + n + 1) ψ (localProduct (P.image (linkAt v))
            (Q.image (linkAt v)) ψ) - ω₀ (planeProduct 0 P Q)‖ ≤
              C' r * Real.exp (-(c' r * (L₀ + L₁ + L₂ + n + 1 : ℕ))) := fun n ↦ by
    set L := L₀ + L₁ + L₂ + n + 1 with hL
    obtain ⟨ψ, hψ, hloc⟩ := H L (by omega)
    have hmem := hL₁ L (by omega) ψ hψ
    obtain ⟨horth, E₀, E, hE, hlow⟩ := hψ
    obtain ⟨i, hi⟩ := Finite.exists_min E
    have hne : ∀ i, ψ i ≠ 0 := fun i h ↦ by
      have h2 := horth i i
      rw [h, map_zero, ite_eq_left rfl] at h2
      exact zero_ne_one h2
    refine ⟨ψ i, ⟨hmem i, ?_, E i, ⟨⟨ψ i, hmem i, hne i, (hE i).1⟩, ?_⟩, (hE i).1⟩,
      fun r hr v P Q hPQ ↦ ?_⟩
    · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_torusState, horth, ite_eq_left rfl]
      simp
    · rintro e ⟨φ, -, hφ0, hφE⟩
      obtain ⟨x, hx, h2⟩ := hlow φ hφ0 e hφE
      obtain rfl := Complex.ofReal_injective hx
      rcases h2 with h2 | h2
      · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h2
        obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
          by_contra! h3
          exact hφ0 (sum_eq_zero fun k _ ↦ by rw [h3, zero_smul])
        have h5 : ∑ k, (c k * E k) • ψ k = (e : ℂ) • ∑ k, c k • ψ k := by
          rw [← hφE, map_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, mul_smul]
          exact congrArg _ (hE k).1.symm
        have h3 := congrArg (stateInner L (ψ k)) h5
        simp only [map_sum, map_smul, horth, smul_eq_mul, mul_ite, mul_one, mul_zero,
          sum_ite_eq, mem_univ, ite_true] at h3
        have h4 : (E k : ℂ) = e := mul_left_cancel₀ hk (h3.trans (mul_comm _ _))
        exact (hi k).trans (Complex.ofReal_injective h4).le
      · have h3 := (abs_le.1 (hE i).2).2
        have h4 : C * Real.exp (-(c * L)) < g := hL₂ L (by omega)
        linarith
    · have h2 := hloc r hr v P Q hPQ i i
      rwa [ite_eq_left rfl] at h2
  choose ψ hψ hloc using key
  have hLtop : Tendsto (fun n ↦ L₀ + L₁ + L₂ + n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ L₀ + L₁ + L₂ + n + 1) tendsto_id
  have h2 := hω (fun _ ↦ 1) _ (fun _ ↦ J) _ ψ hLtop (fun v ↦ .of_forall fun n ↦ rfl) hψ
  refine DFunLike.ext _ _ fun X ↦ tendsto_nhds_unique (h2 X)
    (tendsto_of_linkProduct h1' (fun n ↦ (hψ n).norm_eq) (fun G F ↦ ?_) X)
  obtain ⟨z, r, hz⟩ := exists_image_planeLink (G ∪ F)
  obtain ⟨P, hP, rfl⟩ := hz G subset_union_left
  obtain ⟨Q, hQ, rfl⟩ := hz F subset_union_right
  have hPQ : ∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r := fun e he ↦
    (mem_union.1 he).elim (hP e) (hQ e)
  change Tendsto _ _ (𝓝 (ω₀ (planeProduct z P Q)))
  rw [htr]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_mul_exp hLtop (hc' r) (C' r)))
  filter_upwards [eventually_ge_atTop (max (L' r) (2 * (z.1.natAbs + z.2.natAbs + r) + 1))]
    with n hn
  simp only [max_le_iff] at hn
  have h3 := hloc n r (by omega) ((z.1 : ZMod _), (z.2 : ZMod _)) P Q hPQ
  rw [← inner_planeProduct _ hPQ (by omega)] at h3
  exact h3

end Limit

/-- **The states with one charge and without charges are disjoint.** -/
theorem areDisjoint_oneCharge {ω : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ}
    (h1 : ∀ s₀, ω s₀ 1 = 1)
    (hloop : ∀ s₀ R, ω s₀ (boxLoop R) = ((∏ v ∈ boxVertices R, s₀ v : ℤˣ) : ℤ)) (v : ℤ × ℤ) :
    AreDisjoint (ω fun _ ↦ 1) (ω (oneCharge v)) := by
  refine (areDisjoint_of_boxLoop (h1 _) (h1 _) (.of_forall fun R ↦ ?_) ?_).1
  · rw [hloop, prod_const_one]
    norm_num
  · filter_upwards [eventually_ge_atTop (v.1.natAbs + v.2.natAbs)] with R hR
    have h2 : ∏ u ∈ boxVertices R, oneCharge v u = -1 := by
      have h3 : ∀ u, u ≠ v → oneCharge v u = 1 := fun u hu ↦ ite_eq_right hu
      rw [prod_eq_single v (fun u _ hu ↦ h3 u hu)
        fun h ↦ (h (mem_boxVertices_of_le hR)).elim, oneCharge, ite_eq_left rfl]
    rw [hloop, h2]
    norm_num

/-- **One state of the plane for every distribution of static charges.** For `a < l |β|`, `l` the
critical value of the `ℤ₂` gauge theory, there are states `ω s₀`, one for every distribution `s₀`
of static charges on `ℤ²`, finitely or infinitely many, with:

* `ω s₀` is a ground state among the states with the charges `s₀`, for every `J`;
* **every sequence of lowest states on tori whose size tends to infinity, with charges that
  converge to `s₀` at every vertex, converges to `ω s₀`** on all quasi-local operators;
* **the influence of distant charges is exponentially small**: if `s₀` and `s₀'` agree in the box of
  size `m` around `z`, the values on the products of `Z_e` and `X_e` in the box of size `r` around
  `z` differ by at most `C (2 r + 3)⁴ e^{-κ (m - r - 1)}`, with the same `C` and `κ` for all
  charges;
* a translation of the operators is a translation of the charges;
* the closed 't Hooft loop around a box is the sign of the charge in the box;
* the state without charges has a gap, for `J > 0`. -/
theorem exists_chargeStates_plane : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → ∃ (C κ : ℝ) (ω : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ),
      0 < C ∧ 0 < κ ∧
      (∀ s₀ J, IsStaticGroundState a (2 * |β|) J s₀ (ω s₀)) ∧
      IsChargeLimit a (2 * |β|) ω ∧
      (∀ (z : ℤ × ℤ) (m r : ℕ), r + 1 ≤ m → ∀ s₀ s₀' : ℤ × ℤ → ℤˣ,
        (∀ v ∈ boxVertices m, s₀ (v + z) = s₀' (v + z)) → ∀ G F : Finset 𝔼,
          (∀ e ∈ G, e.1 ∈ boxVertices r) → (∀ e ∈ F, e.1 ∈ boxVertices r) →
            ‖ω s₀ (linkProduct (G.map (planeTranslation z)) (F.map (planeTranslation z))) -
              ω s₀' (linkProduct (G.map (planeTranslation z)) (F.map (planeTranslation z)))‖ ≤
                boxError C κ m r) ∧
      (∀ (s₀ : ℤ × ℤ → ℤˣ) (z : ℤ × ℤ) (G F : Finset 𝔼),
        ω s₀ (linkProduct (G.map (planeTranslation z)) (F.map (planeTranslation z))) =
          ω (fun v ↦ s₀ (v + z)) (linkProduct G F)) ∧
      (∀ s₀ R, ω s₀ (boxLoop R) = ((∏ v ∈ boxVertices R, s₀ v : ℤˣ) : ℤ)) ∧
      ∀ J : ℝ, 0 < J → ∃ g : ℝ, 0 < g ∧
        IsGappedState (isDecayingPotential_plane a (2 * |β|) J 0) (ω fun _ ↦ 1) g) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  obtain ⟨l', -, H'⟩ := exists_planeState
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  have htop := (H ha hβ).1.2 h1
  obtain ⟨C, κ, -, ω, hC, hκ, hω1, hω, -, hnear⟩ := exists_chargeStates ha.le hβ hcrit
  have hω' : IsChargeLimit a (-(2 * β)) ω := hω
  have hb : 2 * |β| = -(2 * β) := by rw [abs_of_neg hβ, mul_neg]
  have hplane := (H' ha hβ).2 ((H' ha hβ).1.1 htop)
  rw [hb] at hplane htop ⊢
  have htrans := hω'.apply_translation ha.le hβ hcrit
  refine ⟨C, κ, ω, hC, hκ, hω'.isStaticGroundState ha.le hβ hcrit hω1, hω',
    fun z m r hrm s₀ s₀' hs G F hG hF ↦ ?_, htrans, hω'.apply_boxLoop ha.le hβ hcrit,
    fun J hJ ↦ ?_⟩
  · rw [htrans, htrans]
    exact hnear m r hrm _ _ hs G F hG hF
  · obtain ⟨h₀, hh₀, C₁, c, g, hc, hg, L₀, C', c', L', D, d, hc', -, Hω⟩ := hplane J hJ
    obtain ⟨ω₀, hgap, htr, -, hlow⟩ := Hω 0 (by rw [abs_zero]; exact hh₀.le)
    rw [hω'.eq_planeState hc hg (hasToricCodeOrder_of ha.le hJ htop) hgap.map_one htr hc' hlow]
    exact ⟨g, hg, hgap⟩

/-- **One static charge on the plane.** For `a < l |β|`, `l` the critical value, there are a gapped
state `ω₀` without charges and for every vertex `v` a state `ω_v` with one charge, at `v`, with:

* `ω_v` is a ground state among the states with this charge;
* **`ω_v` is the only limit of pairs of charges**: if `ψ_n` is a lowest state with charges at `v`
  and `w_n` on tori whose size tends to infinity, and `w_n` leaves every box, then the expectation
  values of all quasi-local operators in `ψ_n` converge to those in `ω_v`, without passing to a
  subsequence;
* **far from `v` the state `ω_v` is exponentially close to `ω₀`**: for products of `Z_e` and `X_e`
  in the box of size `r` around `z`, if `v` is not in the box of size `m` around `z`, the difference
  is at most `C (2 r + 3)⁴ e^{-κ (m - r - 1)}`;
* `ω_v` and `ω₀` are disjoint. -/
theorem exists_isolatedChargeState : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → ∃ (C κ : ℝ) (ω₀ : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ), 0 < C ∧ 0 < κ ∧
      (∀ J : ℝ, 0 < J → ∃ g : ℝ, 0 < g ∧
        IsGappedState (isDecayingPotential_plane a (2 * |β|) J 0) ω₀ g) ∧
      ∀ v : ℤ × ℤ, ∃ ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ,
        (∀ J, IsStaticGroundState a (2 * |β|) J (oneCharge v) ω) ∧
        (∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (J : ℕ → ℝ) (w : ∀ n, ZMod (L n) × ZMod (L n))
          (ψ : ∀ n, StateSpace (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool)),
          Tendsto L atTop atTop → (∀ R, ∀ᶠ n in atTop, torusVertex (L n) (w n) ∉ boxVertices R) →
          (∀ n, IsLowestChargeState (L n) a (2 * |β|) (J n)
            (pairCharge ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) (w n)) (ψ n)) →
          ∀ X, Tendsto (fun n ↦ ⟪torusState (L n) (ψ n), X.val (torusState (L n) (ψ n))⟫_ℂ) atTop
            (𝓝 (ω X))) ∧
        (∀ (z : ℤ × ℤ) (m r : ℕ), r + 1 ≤ m → v - z ∉ boxVertices m → ∀ G F : Finset 𝔼,
          (∀ e ∈ G, e.1 ∈ boxVertices r) → (∀ e ∈ F, e.1 ∈ boxVertices r) →
            ‖ω (linkProduct (G.map (planeTranslation z)) (F.map (planeTranslation z))) -
              ω₀ (linkProduct (G.map (planeTranslation z)) (F.map (planeTranslation z)))‖ ≤
                boxError C κ m r) ∧
        AreDisjoint ω₀ ω) := by
  obtain ⟨l, hl, H⟩ := exists_chargeStates_plane
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 ↦ ?_⟩⟩
  obtain ⟨C, κ, ω, hC, hκ, hstat, hlim, hnear, -, hloop, hgap⟩ := (H ha hβ).2 h1
  refine ⟨C, κ, ω fun _ ↦ 1, hC, hκ, hgap, fun v ↦ ⟨ω (oneCharge v), hstat _, ?_, ?_,
    areDisjoint_oneCharge (fun s₀ ↦ (hstat s₀ 0).map_one) hloop v⟩⟩
  · intro L _ J w ψ hL hw hψ
    refine hlim (oneCharge v) L J _ ψ hL (fun u ↦ ?_) hψ
    filter_upwards [hL.eventually_ge_atTop (2 * (u.1.natAbs + u.2.natAbs) + 1),
      hL.eventually_ge_atTop (2 * (v.1.natAbs + v.2.natAbs) + 1),
      hw (u.1.natAbs + u.2.natAbs)] with n h1 h2 h3
    have hu : torusVertex (L n) ((u.1 : ZMod (L n)), (u.2 : ZMod (L n))) = u :=
      Prod.ext (centred_intCast _ (by omega)) (centred_intCast _ (by omega))
    have hv : torusVertex (L n) ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) = v :=
      Prod.ext (centred_intCast _ (by omega)) (centred_intCast _ (by omega))
    rw [pairCharge, oneCharge]
    refine if_congr ⟨?_, fun h ↦ .inl (by rw [h])⟩ rfl rfl
    rintro (h | h)
    · rw [← hu, h, hv]
    · refine (h3 ?_).elim
      rw [← h, hu]
      exact mem_boxVertices_of_le le_rfl
  · intro z m r hrm hv G F hG hF
    refine hnear z m r hrm _ _ (fun u hu ↦ ite_eq_right fun h ↦ hv ?_) G F hG hF
    rwa [← h, add_sub_cancel_right]

end LGT.Z2

end
