/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupPlane.TorusStates
import LGTLean.Net.LimitGroundState

/-!
# Two ground states of the infinite plane at the corner of the energy

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a > 0`, for a finite group `G`, abelian or not, on the
links of the infinite square lattice (`LGT.GroupPlane.gaugePotential`), with its dynamics on the
C*-algebra of the quasi-local operators (`LGT.GroupPlane.planeDynamics`).

* `LGT.GroupPlane.exists_planeState`: for couplings `b_n → b` and tori with sides `L_n → ∞`, a
  subsequence of the ground states of the tori converges on all quasi-local operators, and the limit
  is a ground state of the dynamics of the plane with the coupling `b`.
* `LGT.GroupPlane.exists_two_groundStates`: **for all finite groups of large order there is a
  coupling `b_c` near `2 a`, at which the energy per plaquette is not differentiable, and the
  dynamics of the plane has two ground states `ω₁`, `ω₂` with `ω₁(1 - Q_p) ≥ 1 - ε` and
  `ω₂(1 - Q_p) ≤ ε` for every plaquette `p`**, `ε = C |G| ^ (-1/1792) ≤ 1/4`. In the first one
  nearly all plaquettes are excited, in the second one nearly none. Both are gauge invariant: the
  gauge transformations at the vertices (`LGT.GroupPlane.gaugeOp`) have the mean one. Both are
  invariant under the translations of the plane (`LGT.GroupPlane.translate`).

So the corner of `LGT.GroupElement.exists_corner_large_group` is the coexistence of two ground
states that a local operator distinguishes.

*Proof.* `ω₁` is a limit of ground states of tori with couplings `b_n < b_c`, `b_n → b_c`, and `ω₂`
with `b_n > b_c`. On a torus the ground state is unique, so all plaquettes have the same mean, and
`LGT.GroupElement.exists_corner_large_group` bounds their sum. The limit is a ground state for the
coupling `b_c` by `ManyBody.ConvergesTermwise.exists_isGroundState`.

**What is not proved.** That these are the only ground states, that they are pure, or that there is
a gap above them; and nothing on the number of the low levels on a torus with the coupling `b_c`.
The dynamics is that on all states of the links, without an energy for the charges.
-/

open Finset Filter Topology ManyBody
open scoped InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.GroupPlane

open GroupElement
open Z2 (torusShift torusWindow linkGrowth isNearShift_addRight isNearShift_torusShift)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-! ### The dynamics of the plane -/

theorem isDecayingPotential_gauge (a b : ℝ) :
    IsDecayingPotential (gaugePotential G (Equiv.addRight 1) a b) :=
  (isFiniteRange_gaugePotential isNearShift_addRight le_rfl le_rfl).isDecayingPotential

variable (G) in
/-- **The dynamics of the gauge theory on the plane**, `X ↦ e^{itH} X e^{-itH}`. -/
def planeDynamics (a b t : ℝ) (X : quasiLocalStarAlgebra 𝔼 G) : quasiLocalStarAlgebra 𝔼 G :=
  (isDecayingPotential_gauge a b).starDynamics (fun _ _ ↦ 0) t X

variable (G) in
/-- The operator `1 - Q_p` of the plaquette at `v`: it is one if the plaquette is excited. -/
def excited (v : ℤ × ℤ) : quasiLocalStarAlgebra 𝔼 G :=
  ⟨1 - flatPlane (Equiv.addRight 1) v, LocalNet.region_le_quasiLocal _ _
    (sub_mem (one_mem _) (flatPlane_mem_region (Equiv.addRight 1) v))⟩

/-- The gauge transformation by `k` at the vertex `v`. -/
def gaugeOp (v : ℤ × ℤ) (k : G) : quasiLocalStarAlgebra 𝔼 G :=
  ⟨vertexOp (Equiv.addRight 1) v k,
    LocalNet.region_le_quasiLocal _ _ (vertexOp_mem_region v k)⟩

variable (G) in
/-- **The translation by `z`** of the quasi-local operators. -/
def translate (z : ℤ × ℤ) (X : quasiLocalStarAlgebra 𝔼 G) : quasiLocalStarAlgebra 𝔼 G :=
  ⟨relabelOperator (planeShift z) X.val, relabelOperator_mem_quasiLocal _ X.property⟩

theorem continuous_translate (z : ℤ × ℤ) : Continuous (translate G z) :=
  Continuous.subtype_mk (continuous_const.clm_comp
    (continuous_subtypeVal.clm_comp continuous_const)) _

/-- The terms depend continuously on the magnetic coupling. -/
theorem continuous_gaugePotential (s : Equiv.Perm ℤ) (a : ℝ) (Z : Finset 𝔼) :
    Continuous fun b : ℝ ↦ gaugePotential G s a b Z := by
  simp only [gaugePotential, Pi.add_apply, Potential.ofTerms]
  exact continuous_const.add (continuous_finsetSum _ fun v _ ↦
    Complex.continuous_ofReal.smul continuous_const)

/-- **The tori with couplings that converge.** -/
theorem convergesTermwise_gaugePotential (a : ℝ) {b : ℕ → ℝ} {b₀ B : ℝ}
    (hb : Tendsto b atTop (𝓝 b₀)) (hB : ∀ n, |b n| ≤ B) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) :
    ConvergesTermwise atTop (fun n ↦ gaugePotential G (torusShift (L n)) a (b n))
      (fun n ↦ torusWindow (L n)) (gaugePotential G (Equiv.addRight 1) a b₀) Z2.linkDistance 2 4
        ((1 : ℕ) * (|a| * 2) + (3 : ℕ) * (B * 2)) linkGrowth where
  limit := isFiniteRange_gaugePotential isNearShift_addRight le_rfl
    (le_of_tendsto hb.abs (Eventually.of_forall hB))
  finite n := isFiniteRange_gaugePotential (isNearShift_torusShift (L n)) le_rfl (hB n)
  ball_subset R := by
    filter_upwards [hL.eventually_ge_atTop (2 * R + 3)] with n hn e he
    rw [Z2.linkDistance] at he
    exact Z2.mem_torusWindow (L n) (by omega) (by omega)
  tendsto Z := by
    refine (((continuous_gaugePotential (Equiv.addRight 1) a Z).tendsto b₀).comp hb).congr' ?_
    filter_upwards [hL.eventually_ge_atTop (2 * Z.sup Z2.linkDistance + 3)] with n hn
    refine gaugePotential_congr a (b n) fun e he ↦ ?_
    have h1 := Finset.le_sup (f := Z2.linkDistance) he
    rw [Z2.linkDistance] at h1
    exact ⟨(Z2.torusShift_eq (L n) (by omega)).symm, (Z2.torusShift_eq (L n) (by omega)).symm⟩

/-! ### The local operators -/

theorem unitRegion_mem_region (S : Finset 𝔼) (h h' : {e // e ∈ S} → G) :
    unitRegion S h h' ∈ (configNet 𝔼 G).region S := by
  refine diagShift_mem_region (fun k ↦ by split_ifs <;> simp) _ (fun x y hxy ↦ ?_) fun e he ↦
    withValues_of_notMem _ _ he
  have h1 : valuesOn S x = valuesOn S y := funext fun e ↦ hxy e e.property
  rw [h1]

variable (G) in
/-- The operators with one matrix element. -/
def units : Set (quasiLocalStarAlgebra 𝔼 G) :=
  Set.range fun p : Σ S : Finset 𝔼, ({e // e ∈ S} → G) × ({e // e ∈ S} → G) ↦
    ⟨unitRegion p.1 p.2.1 p.2.2, LocalNet.region_le_quasiLocal _ _
      (unitRegion_mem_region p.1 p.2.1 p.2.2)⟩

theorem mem_span_units (S : Finset 𝔼) (X : quasiLocalStarAlgebra 𝔼 G)
    (hX : X.val ∈ (configNet 𝔼 G).region S) : X ∈ Submodule.span ℂ (units G) := by
  have h1 : X = ∑ h : {e // e ∈ S} → G, ∑ h' : {e // e ∈ S} → G,
      X.val (ketL2 (withValues S h' 1)) (withValues S h 1) •
        (⟨unitRegion S h h', LocalNet.region_le_quasiLocal _ _ (unitRegion_mem_region S h h')⟩ :
          quasiLocalStarAlgebra 𝔼 G) := by
    refine Subtype.ext ((eq_regionOperator hX).trans ?_)
    simp only [regionOperator, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [h1]
  exact sum_mem fun h _ ↦ sum_mem fun h' _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨S, h, h'⟩, rfl⟩)

/-! ### Limits of the ground states of the tori -/

/-- **A limit of the ground states of tori.** See the module docstring. -/
theorem exists_planeState {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ} {b₀ : ℝ} (hb : Tendsto b atTop (𝓝 b₀))
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) {E₀ : ℕ → ℝ}
    {φ : ∀ n, PureState ℂ G (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool)}
    (hφ : ∀ n, GroupElement.IsGroundState a (b n) (E₀ n) (φ n)) :
    ∃ (σ : ℕ → ℕ) (ω : quasiLocalStarAlgebra 𝔼 G →L[ℂ] ℂ), StrictMono σ ∧
      ManyBody.IsGroundState (planeDynamics G a b₀) ω ∧ (∀ v k, ω (gaugeOp v k) = 1) ∧
      (∀ z X, ω (translate G z X) = ω X) ∧
      ∀ v, Tendsto (fun n ↦ ((excitedPlaquettes (φ (σ n)) / (L (σ n) : ℝ) ^ 2 : ℝ) : ℂ)) atTop
        (𝓝 (ω (excited G v))) := by
  obtain ⟨B, hB⟩ := hb.abs.bddAbove_range
  have hB' : ∀ n, |b n| ≤ B := fun n ↦ hB ⟨n, rfl⟩
  choose f u hu hu1 hgauss hshift hue hlow hplaq using fun n ↦ exists_torusState ha (hφ n)
  have hconv := convergesTermwise_gaugePotential (G := G) a hb hB' hL
  obtain ⟨σ, ω, hσ, hω, hgs⟩ := hconv.exists_isGroundState (F := fun n ↦ planeSpace G (L n))
    (ψ := u) (e := E₀) hu1 hue (fun n x hx ↦ by
      obtain ⟨f, rfl⟩ := hx
      exact (totalOn_eq_torusOp a (b n) f).symm ▸ onPlane_mem _) hlow (fun S₀ ↦ by
      filter_upwards [hconv.ball_subset (S₀.sup Z2.linkDistance)] with n hn X hX
      rw [hu]
      exact apply_onPlane_mem (fun e he ↦ hn e (Finset.le_sup he)) hX (f n))
    (Set.countable_range _ : (units G).Countable) mem_span_units
  -- the vertices of the large tori
  have hv : ∀ v : ℤ × ℤ, ∀ᶠ n in atTop, 2 * (v.1.natAbs + v.2.natAbs) + 3 ≤ L (σ n) ∧
      ∃ w, planeVertex (L (σ n)) w = v := fun v ↦ by
    filter_upwards [(hL.comp hσ.tendsto_atTop).eventually_ge_atTop
      (2 * (v.1.natAbs + v.2.natAbs) + 3)] with n hn
    simp only [Function.comp_apply] at hn
    have h1 : (v, false) ∈ torusWindow (L (σ n)) :=
      Z2.mem_torusWindow (L (σ n)) (by dsimp only; omega) (by dsimp only; omega)
    rw [← univ_map_planeLink] at h1
    obtain ⟨e, -, he⟩ := mem_map.1 h1
    exact ⟨hn, e.1, congrArg Prod.fst he⟩
  refine ⟨σ, ω, hσ, hgs, fun v k ↦ ?_, fun z ↦ ?_,
    fun v ↦ (hω (excited G v)).congr' ?_⟩
  · -- the Gauss law
    refine tendsto_nhds_unique (hω (gaugeOp v k)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hv v] with n ⟨hn, w, hw⟩
    subst hw
    change (1 : ℂ) = ⟪u (σ n),
      vertexOp (Equiv.addRight 1) (planeVertex (L (σ n)) w) k (u (σ n))⟫_ℂ
    have h1 : vertexOp (Equiv.addRight 1) (planeVertex (L (σ n)) w) k (u (σ n)) = u (σ n) := by
      rw [vertexOp_congr (s' := torusShift (L (σ n)))
        (Z2.torusShift_symm_eq (L (σ n)) (by omega)).symm
        (Z2.torusShift_symm_eq (L (σ n)) (by omega)).symm, hu, vertexOp_onPlane]
      simp only [hgauss]
    rw [h1, inner_self_eq_norm_sq_to_K, hu1]
    simp
  · -- the translations: first the local operators
    have hloc : ∀ S₀, ∀ Y : quasiLocalStarAlgebra 𝔼 G, Y.val ∈ (configNet 𝔼 G).region S₀ →
        ω (translate G z Y) = ω Y := fun S₀ Y hY ↦ by
      refine tendsto_nhds_unique (hω (translate G z Y)) ((hω Y).congr' ?_)
      filter_upwards [(hL.comp hσ.tendsto_atTop).eventually_gt_atTop
        (2 * (S₀.sup Z2.linkDistance + z.1.natAbs + z.2.natAbs))] with n hn
      simp only [Function.comp_apply] at hn
      rw [hu]
      refine (inner_relabel_onPlane hY (fun e he ↦ ?_) (hshift (σ n))).symm
      have h1 := Finset.le_sup (f := Z2.linkDistance) he
      omega
    have hclosed : IsClosed {X | ω (translate G z X) = ω X} :=
      isClosed_eq (ω.continuous.comp (continuous_translate z)) ω.continuous
    refine fun X ↦ hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X hε
    exact ⟨Y, hloc S₀ Y hY, by rwa [dist_eq_norm]⟩
  filter_upwards [hv v] with n ⟨hn, w, h2⟩
  rw [← hplaq (σ n) w, h2]
  have h3 : (flatPlane (Equiv.addRight 1) v : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) =
      flatPlane (torusShift (L (σ n))) v := by
    have h4 : (shiftFlux (Equiv.addRight 1) v : (𝔼 → G) → G) =
        shiftFlux (torusShift (L (σ n))) v := by
      funext x
      rw [shiftFlux, shiftFlux, Z2.torusShift_eq (L (σ n)) (by omega),
        Z2.torusShift_eq (L (σ n)) (by omega)]
      rfl
    rw [flatPlane, flatPlane, h4]
  rw [← h3]
  rfl

/-- A sequence of larger and larger tori with the couplings `b_n` and their ground states, with a
property that all ground states of large tori have. -/
theorem exists_tori {a : ℝ} {b : ℕ → ℝ}
    {P : ℕ → ∀ L : ℕ, [NeZero L] →
      PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) → Prop}
    (hP : ∀ n, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (E₀ : ℝ) φ,
      GroupElement.IsGroundState (G := G) (L := L) a (b n) E₀ φ → P n L φ) :
    ∃ (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n)) (E₀ : ℕ → ℝ)
      (φ : ∀ n, PureState ℂ G (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool)),
      Tendsto L atTop atTop ∧ (∀ n, GroupElement.IsGroundState a (b n) (E₀ n) (φ n)) ∧
        ∀ n, P n (L n) (φ n) := by
  have h1 : ∀ n, ∃ L : ℕ, n + 1 ≤ L ∧ ∀ [NeZero L] (E₀ : ℝ) φ,
      GroupElement.IsGroundState (G := G) (L := L) a (b n) E₀ φ → P n L φ := fun n ↦
    ((eventually_ge_atTop (n + 1)).and (hP n)).exists
  choose L hL hLP using h1
  have hne : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  choose E₀ φ hφ using fun n ↦ exists_isGroundState G (L n) a (b n)
  exact ⟨L, hne, E₀, φ, tendsto_atTop_mono (fun n ↦ (Nat.le_succ n).trans (hL n)) tendsto_id,
    fun n ↦ (hφ n).1, fun n ↦ hLP n _ _ (hφ n).1⟩

/-- **Two ground states of the infinite plane at the corner of the energy, for every finite group of
large order.** There are `C > 0` and `q₀` such that `C q ^ (-1/1792) ≤ 1/4` for all `q ≥ q₀`, and
for every finite group `G` with at least `q₀` elements, `ε = C |G| ^ (-1/1792)` and `a > 0` there
are a function `e` and a coupling `b_c` with `|b_c - 2 a| ≤ 4 a / √|G|` such that

* `e(b)` is the limit of the lowest energy per plaquette of the tori, for all `b ≥ 0`, and `e` is
  not differentiable at `b_c`;
* the dynamics of the infinite plane with the couplings `a`, `b_c` has ground states `ω₁`, `ω₂`
  with `ω₁(1 - Q_p) ≥ 1 - ε ≥ 3/4` and `ω₂(1 - Q_p) ≤ ε ≤ 1/4` for every plaquette `p`, and in both
  every gauge transformation at a vertex has the mean one, so there is no charge. Both are
  invariant under the translations of the plane. -/
theorem exists_two_groundStates : ∃ (C : ℝ) (q₀ : ℕ), 0 < C ∧
    (∀ q : ℕ, q₀ ≤ q → C * (q : ℝ) ^ (-(1 / 1792) : ℝ) ≤ 1 / 4) ∧
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, ε = C * (Fintype.card G : ℝ) ^ (-(1 / 1792) : ℝ) → ∀ a : ℝ, 0 < a →
    ∃ (e : ℝ → ℝ) (b_c : ℝ), |b_c - 2 * a| ≤ 4 * a / √(Fintype.card G) ∧
      (∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ φ, GroupElement.IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) ∧
      ¬ DifferentiableAt ℝ e b_c ∧
      ∃ ω₁ ω₂ : quasiLocalStarAlgebra 𝔼 G →L[ℂ] ℂ,
        ManyBody.IsGroundState (planeDynamics G a b_c) ω₁ ∧
        ManyBody.IsGroundState (planeDynamics G a b_c) ω₂ ∧
        (∀ v k, ω₁ (gaugeOp v k) = 1 ∧ ω₂ (gaugeOp v k) = 1) ∧
        (∀ z X, ω₁ (translate G z X) = ω₁ X ∧ ω₂ (translate G z X) = ω₂ X) ∧
        ∀ v, 1 - ε ≤ (ω₁ (excited G v)).re ∧ (ω₂ (excited G v)).re ≤ ε := by
  obtain ⟨C, q₀, hC, hq₀, H⟩ := exists_corner_large_group
  refine ⟨C, q₀, hC, hq₀, fun G _ _ _ hG ε hε a ha ↦ ?_⟩
  obtain ⟨e, he, -, b_c, hb_c, hb_c2, -, -, hnd, hlow, hhigh⟩ := H G hG ε hε a ha
  refine ⟨e, b_c, hb_c2, he, hnd, ?_⟩
  have hbc0 : 0 < b_c := ha.trans hb_c
  -- the couplings
  have hδ : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hδ1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hb₁ : Tendsto (fun n : ℕ ↦ b_c - b_c * (1 / ((n : ℝ) + 1))) atTop (𝓝 b_c) := by
    simpa using (hδ.const_mul b_c).const_sub b_c
  have hb₂ : Tendsto (fun n : ℕ ↦ b_c + 1 / ((n : ℝ) + 1)) atTop (𝓝 b_c) := by
    simpa using hδ.const_add b_c
  obtain ⟨L₁, _, E₁, φ₁, hL₁, hφ₁, hP₁⟩ := exists_tori (G := G) (a := a)
    (P := fun n L _ φ ↦ (L : ℝ) ^ 2 * (1 - ε - 1 / ((n : ℝ) + 1)) ≤ excitedPlaquettes φ)
    fun n ↦ hlow (b_c - b_c * (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))
      (by nlinarith [hδ1 n]) (by nlinarith [mul_pos hbc0 (hδ0 n)]) (hδ0 n)
  obtain ⟨L₂, _, E₂, φ₂, hL₂, hφ₂, hP₂⟩ := exists_tori (G := G) (a := a)
    (P := fun n L _ φ ↦ excitedPlaquettes φ ≤ (L : ℝ) ^ 2 * (ε + 1 / ((n : ℝ) + 1)))
    fun n ↦ hhigh (b_c + 1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) (by linarith [hδ0 n]) (hδ0 n)
  obtain ⟨σ₁, ω₁, hσ₁, hω₁, hg₁, ht₁, hlim₁⟩ := exists_planeState ha hb₁ hL₁ hφ₁
  obtain ⟨σ₂, ω₂, hσ₂, hω₂, hg₂, ht₂, hlim₂⟩ := exists_planeState ha hb₂ hL₂ hφ₂
  refine ⟨ω₁, ω₂, hω₁, hω₂, fun v k ↦ ⟨hg₁ v k, hg₂ v k⟩,
    fun z X ↦ ⟨ht₁ z X, ht₂ z X⟩, fun v ↦ ⟨?_, ?_⟩⟩
  · have h1 := ((Complex.continuous_re.tendsto _).comp (hlim₁ v))
    have h2 : Tendsto (fun n ↦ 1 - ε - 1 / (((σ₁ n : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - ε)) := by
      simpa using (hδ.comp hσ₁.tendsto_atTop).const_sub (1 - ε)
    refine le_of_tendsto_of_tendsto' h2 h1 fun n ↦ ?_
    have h3 : (0 : ℝ) < (L₁ (σ₁ n) : ℝ) ^ 2 :=
      pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 2
    rw [Function.comp_apply, Complex.ofReal_re, le_div_iff₀ h3, mul_comm]
    exact hP₁ (σ₁ n)
  · have h1 := ((Complex.continuous_re.tendsto _).comp (hlim₂ v))
    have h2 : Tendsto (fun n ↦ ε + 1 / (((σ₂ n : ℕ) : ℝ) + 1)) atTop (𝓝 ε) := by
      simpa using (hδ.comp hσ₂.tendsto_atTop).const_add ε
    refine le_of_tendsto_of_tendsto' h1 h2 fun n ↦ ?_
    have h3 : (0 : ℝ) < (L₂ (σ₂ n) : ℝ) ^ 2 :=
      pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 2
    rw [Function.comp_apply, Complex.ofReal_re, div_le_iff₀ h3, mul_comm]
    exact hP₂ (σ₂ n)

end LGT.GroupPlane

end
