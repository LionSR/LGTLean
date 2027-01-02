/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupLattice.ShiftLattice
import LGTLean.Models.PureGauge.TwoFieldSymmetry
import LGTLean.Net.LimitGroundState

/-!
# Ground states of the gauge theory in two fields on the infinite lattice `ℤ^d`

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` for a finite group `G`,
abelian or not, on the links of `ℤ^d`, with its dynamics on the C*-algebra of the quasi-local
operators (`LGT.GroupLattice.latticeDynamics`).

* `LGT.GroupLattice.convergesTermwise`: the Hamiltonians of the tori `(ℤ/L)^d`, cut open and placed
  around the origin, converge to that of `ℤ^d`, also if the field `h` converges.
* `LGT.GroupLattice.exists_limitState`: **let `h_n → h₀` and `L_n → ∞`. A subsequence of the ground
  states of the tori converges on all quasi-local operators. The limit is a ground state of the
  dynamics of `ℤ^d` with the field `h₀`, and it is invariant under the translations.**
* `LGT.GroupLattice.nonunit_bounds`, `LGT.GroupLattice.excited_bounds`: on a torus the probability
  that a link has a value other than one is at most `d` times the mean over all links, and the same
  for the probability of the value one; for the holonomies of the plaquettes the factor is the
  number of the planes.

**What is not proved.** That the limit does not depend on the subsequence. If the tori have a
uniform gap, it is pure: `LGT.Hypercubic.IsGappedLimit.hasGap_and_pure`.

The links carry the matter field in the unitary gauge, so for `h > 0` there is no gauge symmetry.
-/

open Finset Filter Topology Function ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.GroupLattice

open GroupElement TwoFieldSymmetry
open Z2 (isNearShift_addRight isNearShift_torusShift torusShift)

variable {d : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b J h : ℝ}

/-! ### The dynamics -/

variable (d G a b J h) in
/-- The potential on `ℤ^d`. -/
def latticePotential : Finset ((Fin d → ℤ) × Fin d) →
    ConfigL2 ((Fin d → ℤ) × Fin d) G →L[ℂ] ConfigL2 ((Fin d → ℤ) × Fin d) G :=
  (shiftSystem d (Equiv.addRight 1)).potential G a b J h

variable (d G a b J h) in
theorem isDecayingPotential_lattice : IsDecayingPotential (latticePotential d G a b J h) :=
  (isFiniteRange_shift isNearShift_addRight le_rfl le_rfl le_rfl le_rfl).isDecayingPotential

variable (d G a b J h) in
/-- **The dynamics of the gauge theory in two fields on `ℤ^d`**, `X ↦ e^{itH} X e^{-itH}`. -/
def latticeDynamics (t : ℝ) (X : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G) :
    quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G :=
  (isDecayingPotential_lattice d G a b J h).starDynamics (fun _ _ ↦ 0) t X

variable (G) in
/-- The operator `1 - P'_e`: it is one if the link has a value other than one. -/
def nonunit (e : (Fin d → ℤ) × Fin d) : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G :=
  ⟨1 - CellSystem.unitOp G e, LocalNet.region_le_quasiLocal _ _
    (sub_mem (one_mem _) (CellSystem.unitOp_mem_region e))⟩

variable (G) in
/-- The operator `1 - Q_p`: it is one if the plaquette has nontrivial holonomy. -/
def excited (p : (Fin d → ℤ) × Plane d) : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G :=
  ⟨1 - (shiftSystem d (Equiv.addRight 1)).flatOp G p, LocalNet.region_le_quasiLocal _ _
    (sub_mem (one_mem _) (CellSystem.flatOp_mem_region _ p))⟩

/-- The translation of the links by `z`. -/
def linkTranslation (z : Fin d → ℤ) : Equiv.Perm ((Fin d → ℤ) × Fin d) :=
  (Equiv.addRight z).prodCongr (.refl _)

variable (G) in
/-- **The translation by `z`** of the quasi-local operators. -/
def translate (z : Fin d → ℤ) (X : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G) :
    quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G :=
  ⟨relabelOperator (linkTranslation z) X.val, relabelOperator_mem_quasiLocal _ X.property⟩

omit [Group G] [Fintype G] [DecidableEq G] in
theorem continuous_translate (z : Fin d → ℤ) : Continuous (translate G z) :=
  Continuous.subtype_mk (continuous_const.clm_comp
    (continuous_subtypeVal.clm_comp continuous_const)) _

/-- **The tori with fields that converge.** -/
theorem convergesTermwise (hd : 0 < d) (a b J : ℝ) {h : ℕ → ℝ} {h₀ B : ℝ}
    (hh : Tendsto h atTop (𝓝 h₀)) (hB : ∀ n, |h n| ≤ B) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) :
    ConvergesTermwise atTop (fun n ↦ (shiftSystem d (torusShift (L n))).potential G a b J (h n))
      (fun n ↦ univ.map (torusPlacement G hd (L n)).link) (latticePotential d G a b J h₀)
      (fun e ↦ size e.1) 2 (2 * d + 4) (strength d |a| |b| |J| B) (d * 3 ^ d) where
  limit := isFiniteRange_shift isNearShift_addRight le_rfl le_rfl le_rfl
    (le_of_tendsto hh.abs (Eventually.of_forall hB))
  finite n := isFiniteRange_shift (isNearShift_torusShift (L n)) le_rfl le_rfl le_rfl (hB n)
  ball_subset R := by
    filter_upwards [hL.eventually_gt_atTop (2 * R)] with n hn e he
    exact mem_torusLinks hd (by omega)
  tendsto Z := by
    have hcont : Continuous fun h : ℝ ↦ latticePotential d G a b J h Z := by
      simp only [latticePotential, CellSystem.potential, CellSystem.familyPotential, Pi.add_apply,
        Potential.ofCover]
      exact continuous_const.add (continuous_const.add (continuous_finsetSum _ fun e _ ↦
        Complex.continuous_ofReal.smul continuous_const))
    refine ((hcont.tendsto h₀).comp hh).congr' ?_
    filter_upwards [hL.eventually_gt_atTop (2 * (Z.sup fun e ↦ size e.1) + 4)] with n hn
    exact potential_congr (R := Z.sup fun e ↦ size e.1) isNearShift_addRight
      (isNearShift_torusShift (L n)) (fun x hx ↦ (Z2.torusShift_eq (L n) (by omega)).symm)
      (fun x hx ↦ (Z2.torusShift_symm_eq (L n) (by omega)).symm) a b J (h n)
      fun e he ↦ Finset.le_sup (f := fun e ↦ size e.1) he

/-! ### The ground states of the tori -/

section Torus

variable {L : ℕ} [NeZero L]

variable (G L) in
/-- The translation of the torus by `z`. -/
def torusTranslation (z : Fin d → ZMod L) :
    LatticeSymmetry G (hypercubicTorus L d) (hypercubicSquares L d) where
  link := (Equiv.addRight z).prodCongr (.refl _)
  vertex := Equiv.addRight z
  square := (Equiv.addRight z).prodCongr (.refl _)
  src_link _ := rfl
  dst_link e := add_right_comm e.1 z _
  holonomy_eq p g := by
    refine (holonomy_hypercubicPlaquette _ _ _ _).trans
      (Eq.trans ?_ (holonomy_hypercubicPlaquette _ _ _ _).symm)
    change g (p.1 + z, _) * g (p.1 + Pi.single _ 1 + z, _) * (g (p.1 + Pi.single _ 1 + z, _))⁻¹ *
      (g (p.1 + z, _))⁻¹ = _
    rw [add_right_comm _ _ z, add_right_comm _ _ z]
    rfl

/-- A local operator and its translate have the same mean in a translation-invariant state of a
large torus. -/
theorem inner_translate (hd : 0 < d) {S : Finset ((Fin d → ℤ) × Fin d)}
    {X : ConfigL2 ((Fin d → ℤ) × Fin d) G →L[ℂ] ConfigL2 ((Fin d → ℤ) × Fin d) G}
    (hX : X ∈ (configNet _ G).region S) {z : Fin d → ℤ} (hS : ∀ e ∈ S, 2 * (size e.1 + size z) < L)
    {f : ((Fin d → ZMod L) × Fin d → G) → ℂ}
    (hf : ∀ w g, f (g ∘ (torusTranslation G L w).link) = f g) :
    ⟪placed (torusPlacement G hd L).link f, relabelOperator (linkTranslation z) X
      (placed (torusPlacement G hd L).link f)⟫_ℂ =
        ⟪placed (torusPlacement G hd L).link f, X (placed (torusPlacement G hd L).link f)⟫_ℂ := by
  set w := (torusPlacement G hd L).link with hw
  set τ := (torusTranslation G L fun i ↦ (z i : ZMod L)).link with hτ
  have hplace : ∀ (x : Fin d → ℤ) (i : Fin d), 2 * size x < L →
      w ((fun j ↦ (x j : ZMod L)), i) = (x, i) := fun x i hx ↦
    Prod.ext (funext fun j ↦ Z2.centred_intCast L (by have := natAbs_le_size x j; omega)) rfl
  have hadd : ∀ x : Fin d → ℤ, size (x + z) ≤ size x + size z := fun x ↦ by
    unfold size
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ Int.natAbs_add_le _ _
  have key : ∀ x ∈ S, ∃ e, w e = x ∧ w (τ e) = linkTranslation z x := fun x hx ↦ by
    have h1 := hS x hx
    refine ⟨((fun j ↦ (x.1 j : ZMod L)), x.2), hplace x.1 x.2 (by omega), ?_⟩
    have h2 := hplace (x.1 + z) x.2 (by have := hadd x.1; omega)
    rw [show linkTranslation z x = (x.1 + z, x.2) from rfl, ← h2]
    refine congrArg w (Prod.ext (funext fun j ↦ ?_) rfl)
    change (x.1 j : ZMod L) + (z j : ZMod L) = (((x.1 + z) j : ℤ) : ZMod L)
    rw [Pi.add_apply, Int.cast_add]
  rw [inner_placed_relabel, ← placed_perm (w := w.trans (linkTranslation z).symm.toEmbedding) τ
    (hf _)]
  refine (inner_placed_congr hX (fun x hx ↦ ?_) (fun e he ↦ ?_) f).symm
  · obtain ⟨e, he, -⟩ := key x hx
    exact mem_map.2 ⟨e, mem_univ _, he⟩
  · change w e = (linkTranslation z).symm (w (τ e))
    rcases he with he | he
    · obtain ⟨e', h1, h2⟩ := key _ he
      obtain rfl := w.injective h1
      rw [h2, Equiv.symm_apply_apply]
    · obtain ⟨e', h1, h2⟩ := key _ he
      have h3 : w (τ e') = w (τ e) := h2.trans ((linkTranslation z).apply_symm_apply _)
      obtain rfl := τ.injective (w.injective h3)
      exact h1

/-- A function on the cells of the torus that is invariant under translations. -/
theorem le_of_invariant {K : Type*} [Fintype K] {y : (Fin d → ZMod L) × K → ℝ} (hy : ∀ x, 0 ≤ y x)
    (hinv : ∀ t z k, y (t + z, k) = y (t, k)) (x : (Fin d → ZMod L) × K) :
    y x ≤ Fintype.card K * ((∑ x, y x) / Fintype.card ((Fin d → ZMod L) × K)) := by
  have hK : Nonempty K := ⟨x.2⟩
  have hT : (0 : ℝ) < Fintype.card (Fin d → ZMod L) := Nat.cast_pos.2 Fintype.card_pos
  have hK0 : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have h1 : Fintype.card (Fin d → ZMod L) * y x ≤ ∑ x, y x := by
    rw [Fintype.sum_prod_type_right]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k ↦ ∑ t, y (t, k))
      (fun k _ ↦ sum_nonneg fun t _ ↦ hy _) (mem_univ x.2))
    have h2 : ∀ t, y (t, x.2) = y x := fun t ↦ by
      have h3 := hinv x.1 (t - x.1) x.2
      rwa [add_sub_cancel] at h3
    simp only [h2]
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [Fintype.card_prod, Nat.cast_mul, mul_div_assoc', le_div_iff₀ (by positivity)]
  calc _ = Fintype.card K * (Fintype.card (Fin d → ZMod L) * y x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK0.le

variable {E₀ : ℝ} {f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G)} (ha : 0 < a) (hb : 0 ≤ b)
  (hJ : 0 ≤ J) (hh : 0 ≤ h) (hn : ‖f‖ = 1)
  (hf : IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f)

omit [DecidableEq G] in
/-- A sum over the configurations is invariant under translations. -/
theorem sum_comp_torusTranslation (z : Fin d → ZMod L)
    (F : ((Fin d → ZMod L) × Fin d → G) → ℝ) :
    ∑ g, F (g ∘ (torusTranslation G L z).link) = ∑ g, F g :=
  Equiv.sum_comp (Equiv.arrowCongr (torusTranslation G L z).link.symm (Equiv.refl G)) F

include ha hb hJ hh hn hf in
/-- **The probability of a value other than one** at a link, and the mean over all links. -/
theorem nonunit_bounds (e : (Fin d → ZMod L) × Fin d) :
    1 - ‖unitPart e f‖ ^ 2 ≤ d * fieldMean f ∧ ‖unitPart e f‖ ^ 2 ≤ d * (1 - fieldMean f) := by
  have hinv : ∀ t z i, ‖unitPart (t + z, i) f‖ ^ 2 = ‖unitPart (t, i) f‖ ^ 2 := fun t z i ↦ by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← sum_comp_torusTranslation z fun g ↦ ‖unitPart (t, i) f g‖ ^ 2]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [unitPart_apply, unitPart_apply, comp_eq_of_isLowest ha hb hJ hh hf]
    rfl
  have h0 : ∀ e, ‖unitPart e f‖ ^ 2 ≤ 1 := fun e ↦ by
    have h1 := norm_sq_projection_le (isSymmetric_unitPart (G := G) e) (unitPart_unitPart e) f
    rwa [hn, one_pow] at h1
  have hm : fieldMean f = (∑ e, (1 - ‖unitPart e f‖ ^ 2)) /
      Fintype.card ((Fin d → ZMod L) × Fin d) := by
    rw [fieldMean, fieldForm, hn, one_pow, mul_one]
  have hc : (Fintype.card ((Fin d → ZMod L) × Fin d) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨e⟩).ne'
  have hm' : 1 - fieldMean f = (∑ e, ‖unitPart e f‖ ^ 2) /
      Fintype.card ((Fin d → ZMod L) × Fin d) := by
    rw [hm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div, div_self hc,
      sub_sub_cancel]
  have h1 := le_of_invariant (y := fun e ↦ 1 - ‖unitPart e f‖ ^ 2) (fun e ↦ sub_nonneg.2 (h0 e))
    (fun t z i ↦ by rw [hinv]) e
  have h2 := le_of_invariant (y := fun e ↦ ‖unitPart e f‖ ^ 2) (fun e ↦ sq_nonneg _) hinv e
  rw [← hm, Fintype.card_fin] at h1
  rw [← hm', Fintype.card_fin] at h2
  exact ⟨h1, h2⟩

include ha hb hJ hh hn hf in
/-- **The probability of nontrivial holonomy** of a plaquette, and the mean over all plaquettes. -/
theorem excited_bounds (p : (Fin d → ZMod L) × Plane d) :
    1 - ‖flatPart (hypercubicTorus L d) (hypercubicSquares L d p).2 f‖ ^ 2 ≤
      Fintype.card (Plane d) * vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ∧
    ‖flatPart (hypercubicTorus L d) (hypercubicSquares L d p).2 f‖ ^ 2 ≤ Fintype.card (Plane d) *
      (1 - vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f) := by
  set y : (Fin d → ZMod L) × Plane d → ℝ := fun p ↦
    ‖flatPart (hypercubicTorus L d) (hypercubicSquares L d p).2 f‖ ^ 2 with hy
  have hinv : ∀ t z i, y (t + z, i) = y (t, i) := fun t z i ↦ by
    simp only [hy, EuclideanSpace.norm_sq_eq]
    rw [← sum_comp_torusTranslation z fun g ↦
      ‖flatPart (hypercubicTorus L d) (hypercubicSquares L d (t, i)).2 f g‖ ^ 2]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [flatPart_apply, flatPart_apply, comp_eq_of_isLowest ha hb hJ hh hf,
      (torusTranslation G L z).holonomy_eq (t, i) g]
    rfl
  have h0 : ∀ p, y p ≤ 1 := fun p ↦ by
    have h1 := norm_sq_projection_le (isSymmetric_flatPart (hypercubicTorus L d)
      (hypercubicSquares L d p).2) (flatPart_flatPart (hypercubicTorus L d) _) f
    rwa [hn, one_pow] at h1
  have hm : vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f = (∑ p, (1 - y p)) /
      Fintype.card ((Fin d → ZMod L) × Plane d) := by
    rw [vortexMean, vortexForm, hn, one_pow, mul_one]
  have hc : (Fintype.card ((Fin d → ZMod L) × Plane d) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨p⟩).ne'
  have hm' : 1 - vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f = (∑ p, y p) /
      Fintype.card ((Fin d → ZMod L) × Plane d) := by
    rw [hm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div, div_self hc,
      sub_sub_cancel]
  have h1 := le_of_invariant (y := fun p ↦ 1 - y p) (fun p ↦ sub_nonneg.2 (h0 p))
    (fun t z i ↦ by rw [hinv]) p
  have h2 := le_of_invariant (y := y) (fun p ↦ sq_nonneg _) hinv p
  rw [← hm] at h1
  rw [← hm'] at h2
  exact ⟨h1, h2⟩

omit [DecidableEq G] in
/-- The mean of `1 - T` for a projection `T`. -/
theorem inner_one_sub {E : Type*} [Fintype E] [DecidableEq E] {𝔼 : Type*} (w : E ↪ 𝔼)
    {f : EuclideanSpace ℂ (E → G)} (hn : ‖f‖ = 1) {X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G}
    {T : EuclideanSpace ℂ (E → G) →ₗ[ℂ] EuclideanSpace ℂ (E → G)} (hT : T.IsSymmetric)
    (hT2 : ∀ x, T (T x) = T x) (hX : X (placed w fun g ↦ f g) = placed w fun g ↦ T f g) :
    ⟪placed w fun g ↦ f g, (1 - X) (placed w fun g ↦ f g)⟫_ℂ = ((1 - ‖T f‖ ^ 2 : ℝ) : ℂ) := by
  rw [_root_.sub_apply, one_apply_eq_self, inner_sub_right, inner_placed,
    inner_self_eq_norm_sq_to_K, hn, hX, inner_placed, inner_projection_self hT hT2]
  push_cast
  simp

end Torus

/-! ### The limits -/

/-- **Limits of the ground states of the tori.** -/
theorem exists_limitState (hd : 0 < d) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) {h : ℕ → ℝ} {h₀ : ℝ}
    (hh0 : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 h₀)) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) {E₀ : ℕ → ℝ}
    {f : ∀ n, EuclideanSpace ℂ ((Fin d → ZMod (L n)) × Fin d → G)} (hn : ∀ n, ‖f n‖ = 1)
    (hf : ∀ n, IsLowestTwoField (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) a b J (h n)
      (E₀ n) (f n)) :
    ∃ (σ : ℕ → ℕ) (ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ), StrictMono σ ∧
      (∀ X, Tendsto (fun n ↦ ⟪placed (torusPlacement G hd (L (σ n))).link fun g ↦ f (σ n) g,
        X.val (placed (torusPlacement G hd (L (σ n))).link fun g ↦ f (σ n) g)⟫_ℂ) atTop (𝓝 (ω X))) ∧
      IsGroundState (latticeDynamics d G a b J h₀) ω ∧ ∀ z X, ω (translate G z X) = ω X := by
  obtain ⟨M, hM⟩ := hh.abs.bddAbove_range
  have hM' : ∀ n, |h n| ≤ M := fun n ↦ hM ⟨n, rfl⟩
  set w := fun n ↦ (torusPlacement G hd (L n)).link with hw
  have hconv := convergesTermwise (G := G) hd a b J hh hM' hL
  have hp : ∀ n, ∀ p, ((shiftSystem d (torusShift (L n))).plaq p).2.links.Nonempty := fun n p ↦ by
    rw [links_plaq]
    exact insert_nonempty _ _
  have hv : ∀ n, ∀ v, ((shiftSystem d (torusShift (L n))).linksAt v).Nonempty := fun n v ↦
    ⟨(v, ⟨0, hd⟩), mem_shiftStar.2 (.inl rfl)⟩
  have htot := fun n F ↦ (torusPlacement G hd (L n)).totalOn_potential (hv n) (hp n) a b J (h n) F
  obtain ⟨σ, ω, hσ, hω, hgs⟩ := hconv.exists_isGroundState (F := fun n ↦ placedSpace G (w n))
    (ψ := fun n ↦ placed (w n) fun g ↦ f n g) (e := E₀) (fun n ↦ (norm_placed (f n)).trans (hn n))
    (fun n ↦ by
      rw [htot, ← placed_smul]
      refine congrArg _ (funext fun g ↦ ?_)
      exact congrArg (fun F : EuclideanSpace ℂ _ ↦ F g) (hf n).energy) (fun n x hx ↦ by
      obtain ⟨F, rfl⟩ := exists_of_mem_placedSpace hx
      rw [htot]
      exact placed_mem _) (fun n x hx ↦ by
      obtain ⟨F, rfl⟩ := exists_of_mem_placedSpace hx
      rw [htot, norm_placed, inner_placed]
      exact (hf n).lowest F) (fun S₀ ↦ by
      filter_upwards [hconv.ball_subset (S₀.sup fun e ↦ size e.1)] with n hn X hX
      exact apply_placed_mem (fun e he ↦ hn e (Finset.le_sup (f := fun e ↦ size e.1) he)) hX _)
    countable_matrixUnits mem_span_matrixUnits
  refine ⟨σ, ω, hσ, hω, hgs, fun z ↦ ?_⟩
  -- the translations: first the local operators
  have hloc : ∀ S₀, ∀ Y : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G,
      Y.val ∈ (configNet _ G).region S₀ → ω (translate G z Y) = ω Y := fun S₀ Y hY ↦ by
    refine tendsto_nhds_unique (hω (translate G z Y)) ((hω Y).congr' ?_)
    filter_upwards [(hL.comp hσ.tendsto_atTop).eventually_gt_atTop
      (2 * ((S₀.sup fun e ↦ size e.1) + size z))] with n hn
    refine (inner_translate hd hY (fun e he ↦ ?_) fun w g ↦ ?_).symm
    · have h1 := Finset.le_sup (f := fun e : (Fin d → ℤ) × Fin d ↦ size e.1) he
      simp only [Function.comp_apply] at hn
      omega
    · exact comp_eq_of_isLowest ha hb hJ (hh0 _) (hf (σ n)) (torusTranslation G (L (σ n)) w) g
  have hclosed : IsClosed {X | ω (translate G z X) = ω X} :=
    isClosed_eq (ω.continuous.comp (continuous_translate z)) ω.continuous
  refine fun X ↦ hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X hε
  exact ⟨Y, hloc S₀ Y hY, by rwa [dist_eq_norm]⟩

/-- **The probabilities in the limit**, if the densities on the tori are at least `1 - η` or at most
`η`. -/
theorem limit_bounds (hd : 0 < d) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) {h : ℕ → ℝ}
    (hh0 : ∀ n, 0 ≤ h n) {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) {E₀ : ℕ → ℝ}
    {f : ∀ n, EuclideanSpace ℂ ((Fin d → ZMod (L n)) × Fin d → G)} (hn : ∀ n, ‖f n‖ = 1)
    (hf : ∀ n, IsLowestTwoField (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) a b J (h n)
      (E₀ n) (f n)) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ}
    (hω : ∀ X, Tendsto (fun n ↦ ⟪placed (torusPlacement G hd (L (σ n))).link fun g ↦ f (σ n) g,
      X.val (placed (torusPlacement G hd (L (σ n))).link fun g ↦ f (σ n) g)⟫_ℂ) atTop (𝓝 (ω X)))
    {η : ℝ} :
    ((∀ n, 1 - η ≤ fieldMean (f n)) → ∀ e, 1 - d * η ≤ (ω (nonunit G e)).re) ∧
    ((∀ n, fieldMean (f n) ≤ η) → ∀ e, (ω (nonunit G e)).re ≤ d * η) ∧
    ((∀ n, 1 - η ≤ vortexMean (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) (f n)) →
      ∀ p, 1 - Fintype.card (Plane d) * η ≤ (ω (excited G p)).re) ∧
    ((∀ n, vortexMean (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) (f n) ≤ η) →
      ∀ p, (ω (excited G p)).re ≤ Fintype.card (Plane d) * η) := by
  have hre := fun X ↦ (Complex.continuous_re.tendsto _).comp (hω X)
  have hLσ := hL.comp hσ.tendsto_atTop
  -- the links
  have hlink : ∀ e, ∀ᶠ n in atTop, ∃ e', (⟪placed (torusPlacement G hd (L (σ n))).link
      fun g ↦ f (σ n) g, (nonunit G e).val (placed (torusPlacement G hd (L (σ n))).link
        fun g ↦ f (σ n) g)⟫_ℂ).re = 1 - ‖unitPart e' (f (σ n))‖ ^ 2 := fun e ↦ by
    filter_upwards [hLσ.eventually_gt_atTop (2 * size e.1)] with n hnL
    obtain ⟨e', -, he'⟩ := mem_map.1 (mem_torusLinks (G := G) hd (L := L (σ n)) hnL)
    refine ⟨e', ?_⟩
    have h1 := inner_one_sub (torusPlacement G hd (L (σ n))).link (hn (σ n))
      (isSymmetric_unitPart (G := G) e') (unitPart_unitPart e')
      (X := CellSystem.unitOp G e) (by
        rw [← he']
        exact Placement.unitOp_placed _ e' _)
    exact (congrArg Complex.re h1).trans (Complex.ofReal_re _)
  have hplaq : ∀ p, ∀ᶠ n in atTop, ∃ p', (⟪placed (torusPlacement G hd (L (σ n))).link
      fun g ↦ f (σ n) g, (excited G p).val (placed (torusPlacement G hd (L (σ n))).link
        fun g ↦ f (σ n) g)⟫_ℂ).re = 1 - ‖flatPart (hypercubicTorus (L (σ n)) d)
          (hypercubicSquares (L (σ n)) d p').2 (f (σ n))‖ ^ 2 := fun p ↦ by
    filter_upwards [hLσ.eventually_gt_atTop (2 * size p.1 + 4)] with n hnL
    simp only [Function.comp_apply] at hnL
    obtain ⟨e', -, he'⟩ := mem_map.1 (mem_torusLinks (G := G) hd (L := L (σ n))
      (e := (p.1, ⟨0, hd⟩)) (by dsimp only; omega))
    have hp : (torusPlacement G hd (L (σ n))).square (e'.1, p.2) = p :=
      Prod.ext (Prod.ext_iff.1 he').1 rfl
    refine ⟨(e'.1, p.2), ?_⟩
    have h2 : (shiftSystem d (Equiv.addRight 1)).flatOp G p =
        (shiftSystem d (torusShift (L (σ n)))).flatOp G p :=
      flatOp_congr (R := size p.1) (fun x hx ↦ (Z2.torusShift_eq _ (by omega)).symm)
        (Nat.le_succ _)
    have h1 := inner_one_sub (torusPlacement G hd (L (σ n))).link (hn (σ n))
      (isSymmetric_flatPart (hypercubicTorus (L (σ n)) d) _)
      (flatPart_flatPart (hypercubicTorus (L (σ n)) d) _)
      (X := (shiftSystem d (Equiv.addRight 1)).flatOp G p) (by
        rw [h2]
        conv_lhs => rw [← hp]
        exact Placement.flatOp_placed _ (e'.1, p.2) _)
    exact (congrArg Complex.re h1).trans (Complex.ofReal_re _)
  have hb1 := fun n e ↦ nonunit_bounds ha hb hJ (hh0 n) (hn n) (hf n) e
  have hb2 := fun n p ↦ excited_bounds ha hb hJ (hh0 n) (hn n) (hf n) p
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hP0 : (0 : ℝ) ≤ Fintype.card (Plane d) := Nat.cast_nonneg _
  refine ⟨fun H e ↦ ge_of_tendsto (hre _) ?_, fun H e ↦ le_of_tendsto (hre _) ?_,
    fun H p ↦ ge_of_tendsto (hre _) ?_, fun H p ↦ le_of_tendsto (hre _) ?_⟩
  · filter_upwards [hlink e] with n ⟨e', h1⟩
    have h2 := (hb1 (σ n) e').2
    have h3 := mul_le_mul_of_nonneg_left (H (σ n)) hd0
    simp only [Function.comp_apply, h1]
    linarith
  · filter_upwards [hlink e] with n ⟨e', h1⟩
    simp only [Function.comp_apply, h1]
    exact (hb1 (σ n) e').1.trans (mul_le_mul_of_nonneg_left (H (σ n)) hd0)
  · filter_upwards [hplaq p] with n ⟨p', h1⟩
    have h2 := (hb2 (σ n) p').2
    have h3 := mul_le_mul_of_nonneg_left (H (σ n)) hP0
    simp only [Function.comp_apply, h1]
    linarith
  · filter_upwards [hplaq p] with n ⟨p', h1⟩
    simp only [Function.comp_apply, h1]
    exact (hb2 (σ n) p').1.trans (mul_le_mul_of_nonneg_left (H (σ n)) hP0)

end LGT.GroupLattice

end
