/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupPlane.TwoFieldPotential
import LGTLean.Examples.LargeGroupHiggsLine
import LGTLean.Examples.LargeGroupPlaneStates

/-!
# Confinement and the Higgs regime coexist on the infinite plane

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` for a finite group `G`,
abelian or not, on the links of the infinite square lattice (`LGT.GroupPlane.twoFieldPotential`),
with its dynamics on the C*-algebra of the quasi-local operators
(`LGT.GroupPlane.twoFieldDynamics`).

* `LGT.GroupElement.exists_invariant_lowest`: on every torus there is a ground state that is a
  positive function and invariant under the translations.
* `LGT.GroupPlane.exists_twoFieldState`: for `h_n → h₀` and tori with sides `L_n → ∞` a subsequence
  of these states converges on all quasi-local operators, and the limit is a ground state of the
  dynamics of the plane with the coupling `h₀`.
* `LGT.GroupPlane.exists_confinement_higgs_states`: **for all finite groups of large order, if
  `2a > b`, there is a coupling `h_c` at which the energy per vertex has a corner, and at which the
  dynamics of the plane has two ground states `ω₁`, `ω₂`, both translation invariant: in `ω₁` every
  plaquette has nontrivial holonomy and every link a value other than one, up to a probability
  `ε`, and in `ω₂` every plaquette has trivial holonomy and every link the value one, up to `ε`.**
  So a confined and a Higgs state coexist at `h_c`.

*Proof.* As in `LGTLean/Examples/LargeGroupPlaneStates.lean`: `ω₁` is a limit of ground states of
tori with `h_n < h_c`, `h_n → h_c`, and `ω₂` with `h_n > h_c`.

**What is not proved.** That these are the only ground states, that they are pure, or that there is
a gap above them. The names of the two states refer to these probabilities; nothing is proved on the
energy of charges.
-/

open Finset Filter Topology ManyBody Function
open scoped InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

/-! ### A positive ground state of the torus that is invariant under translations -/

namespace LGT.GroupElement

open GroupPlane MatterCells HistoryCells TorusDensity

/-- The translation of the links by `w`. -/
local notation "shift" => SquareTorus.linkTranslation

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- The operator commutes with the translations. -/
theorem linkOp_comp_linkShift (a b J h : ℝ) (w : ZMod L × ZMod L)
    (F : ((ZMod L × ZMod L) × Bool → G) → ℝ) (g : (ZMod L × ZMod L) × Bool → G) :
    linkOp a b J h (fun g ↦ F (g ∘ shift w)) g = linkOp a b J h F (g ∘ shift w) := by
  classical
  unfold linkOp
  congr 1
  · congr 1
    · congr 1
      rw [← Equiv.sum_comp (shift w) fun e ↦ (Fintype.card G : ℝ)⁻¹ *
        ∑ x, F (update g e x ∘ shift w)]
      refine sum_congr rfl fun e _ ↦ ?_
      congr 1
      refine sum_congr rfl fun x _ ↦ congrArg F ?_
      rw [update_comp_equiv, Equiv.symm_apply_apply]
    · congr 1
      rw [← Equiv.sum_comp (Equiv.addRight w) fun p ↦ if Flat p g then F (g ∘ shift w) else 0]
      simp only [flat_comp_linkShift]
      rfl
  · congr 1
    · congr 1
      rw [← Equiv.sum_comp (Equiv.addRight w) fun v ↦ (Fintype.card G : ℝ)⁻¹ *
        ∑ x, F (gaugeAct (Λ := squareTorus L) (Pi.mulSingle v x) g ∘ shift w)]
      refine sum_congr rfl fun v _ ↦ ?_
      congr 1
      refine sum_congr rfl fun x _ ↦ congrArg F (funext fun e ↦ ?_)
      have h1 : ∀ u : ZMod L × ZMod L, (Pi.mulSingle (v + w) x : ZMod L × ZMod L → G) (u + w) =
          (Pi.mulSingle v x : ZMod L × ZMod L → G) u := fun u ↦ by
        simp only [Pi.mulSingle_apply, add_left_inj]
      have h2 : (squareTorus L).dst (shift w e) = (squareTorus L).dst e + w := by
        obtain ⟨⟨i, j⟩, _ | _⟩ := e
        · exact Prod.ext (add_right_comm _ _ _) rfl
        · exact Prod.ext rfl (add_right_comm _ _ _)
      change (Pi.mulSingle (v + w) x : ZMod L × ZMod L → G) (e.1 + w) * g (shift w e) *
        ((Pi.mulSingle (v + w) x : ZMod L × ZMod L → G) ((squareTorus L).dst (shift w e)))⁻¹ =
          _
      rw [h2, h1, h1]
      rfl
    · congr 1
      rw [← Equiv.sum_comp (shift w) fun e ↦ if g e = 1 then F (g ∘ shift w) else 0]
      rfl

/-- **A ground state that is positive and invariant under the translations.** -/
theorem exists_invariant_lowest {a b J h E₀ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J)
    (hh : 0 ≤ h) {f₀ : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)}
    (hf : IsLowest a b J h E₀ f₀) :
    ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h E₀ f ∧ ‖f‖ = 1 ∧
      ∀ w g, f (g ∘ shift w) = f g := by
  classical
  obtain ⟨l, φ, hφ⟩ := VariableRates.exists_isTop (G := G) (z := rate (L := L) a J)
    (fun e ↦ by
      rcases e with e | v
      exacts [ha, hJ]) (pot b h)
  have hE := lowest_eq ha.le hb hJ.le hh hf hφ
  obtain ⟨F, hF0, hF⟩ := exists_positive hφ
  set F' : ((ZMod L × ZMod L) × Bool → G) → ℝ := fun g ↦ ∑ w, F (g ∘ shift w) with hF'
  have hF'0 : ∀ g, 0 < F' g := fun g ↦ sum_pos (fun _ _ ↦ hF0 _) univ_nonempty
  have h1 : ∀ g, linkOp a b J h F' g = l * F' g := fun g ↦ by
    have h2 : linkOp a b J h F' g =
        ∑ w, linkOp a b J h (fun g ↦ F (g ∘ shift w)) g := by
      have h3 : ∀ (P : Prop) [Decidable P] (F : ZMod L × ZMod L → ℝ),
          (if P then ∑ w, F w else 0) = ∑ w, if P then F w else 0 := fun P _ F ↦ by
        split_ifs <;> simp
      simp only [linkOp, hF', h3, mul_sum, sum_add_distrib]
      exact congrArg₂ _ (congrArg₂ _ ((sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm) sum_comm)
        (congrArg₂ _ ((sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm) sum_comm)
    rw [h2, hF', mul_sum]
    exact sum_congr rfl fun w _ ↦ (linkOp_comp_linkShift a b J h w F g).trans (hF _)
  set f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G) := WithLp.toLp 2 fun g ↦ (F' g : ℂ)
    with hfdef
  have hf0 : f ≠ 0 := fun h0 ↦ by
    have h5 : (F' 1 : ℂ) = 0 :=
      congrArg (fun f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G) ↦ f 1) h0
    exact (hF'0 1).ne' (Complex.ofReal_eq_zero.1 h5)
  have hlow : IsLowest a b J h E₀ f := by
    refine ⟨hf0, ?_, hf.lowest⟩
    ext g
    rw [hamiltonian_apply]
    have h4 : linkOp (a : ℂ) b J h (fun g ↦ f g) g = (l : ℂ) * (F' g : ℂ) := by
      rw [← Complex.ofReal_mul, ← h1 g]
      exact linkOp_ofReal a b J h F' g
    rw [h4, PiLp.smul_apply, smul_eq_mul, hE]
    change _ * (F' g : ℂ) - _ = _ * (F' g : ℂ)
    push_cast
    ring
  have hn : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hf0)
  refine ⟨(‖f‖ : ℂ)⁻¹ • f, ⟨smul_ne_zero (inv_ne_zero hn) hf0, ?_, hlow.lowest⟩,
    norm_smul_inv_norm hf0, fun w g ↦ ?_⟩
  · rw [map_smul, hlow.energy, smul_comm]
  · have h2 : F' (g ∘ shift w) = F' g := by
      simp only [hF']
      refine Fintype.sum_equiv (Equiv.addRight w) _ _ fun u ↦ congrArg F (funext fun e ↦ ?_)
      change g (e.1 + u + w, e.2) = g (e.1 + (u + w), e.2)
      rw [add_assoc]
    change _ * (F' (g ∘ shift w) : ℂ) = _ * (F' g : ℂ)
    rw [h2]

end LGT.GroupElement

namespace LGT.GroupPlane

open GroupElement
open Z2 (torusShift torusWindow linkGrowth isNearShift_addRight isNearShift_torusShift)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-! ### The dynamics of the plane -/

theorem isDecayingPotential_twoField (a b J h : ℝ) :
    IsDecayingPotential (twoFieldPotential G (Equiv.addRight 1) a b J h) :=
  (isFiniteRange_twoFieldPotential isNearShift_addRight le_rfl le_rfl le_rfl
    le_rfl).isDecayingPotential

variable (G) in
/-- **The dynamics of the gauge theory in two fields on the plane**, `X ↦ e^{itH} X e^{-itH}`. -/
def twoFieldDynamics (a b J h t : ℝ) (X : quasiLocalStarAlgebra 𝔼 G) :
    quasiLocalStarAlgebra 𝔼 G :=
  (isDecayingPotential_twoField a b J h).starDynamics (fun _ _ ↦ 0) t X

variable (G) in
/-- The operator `1 - P'_e` of the link `e`: it is one if the link has a value other than one. -/
def nonunit (e : 𝔼) : quasiLocalStarAlgebra 𝔼 G :=
  ⟨1 - unitPlane G e, LocalNet.region_le_quasiLocal _ _
    (sub_mem (one_mem _) (unitPlane_mem_region e))⟩

/-- **The tori with couplings that converge.** -/
theorem convergesTermwise_twoFieldPotential (a b J : ℝ) {h : ℕ → ℝ} {h₀ B : ℝ}
    (hh : Tendsto h atTop (𝓝 h₀)) (hB : ∀ n, |h n| ≤ B) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) :
    ConvergesTermwise atTop (fun n ↦ twoFieldPotential G (torusShift (L n)) a b J (h n))
      (fun n ↦ torusWindow (L n)) (twoFieldPotential G (Equiv.addRight 1) a b J h₀)
      Z2.linkDistance 2 4 ((1 : ℕ) * (|a| * 2) + (3 : ℕ) * (|b| * 2) +
        ((3 : ℕ) * (|J| * 2) + (1 : ℕ) * (B * 2))) linkGrowth where
  limit := isFiniteRange_twoFieldPotential isNearShift_addRight le_rfl le_rfl le_rfl
    (le_of_tendsto hh.abs (Eventually.of_forall hB))
  finite n := isFiniteRange_twoFieldPotential (isNearShift_torusShift (L n)) le_rfl le_rfl le_rfl
    (hB n)
  ball_subset R := (convergesTermwise_gaugePotential (G := G) a (b := fun _ ↦ 0) (B := 0)
    tendsto_const_nhds (fun _ ↦ abs_zero.le) hL).ball_subset R
  tendsto Z := by
    have hcont : Continuous fun h : ℝ ↦ twoFieldPotential G (Equiv.addRight 1) a b J h Z := by
      simp only [twoFieldPotential, matterPotential, Pi.add_apply, Potential.ofTerms]
      exact continuous_const.add (continuous_const.add (continuous_finsetSum _ fun e _ ↦
        Complex.continuous_ofReal.smul continuous_const))
    refine ((hcont.tendsto h₀).comp hh).congr' ?_
    filter_upwards [hL.eventually_ge_atTop (2 * Z.sup Z2.linkDistance + 3)] with n hn
    refine twoFieldPotential_congr a b J (h n) fun e he ↦ ?_
    have h1 := Finset.le_sup (f := Z2.linkDistance) he
    rw [Z2.linkDistance] at h1
    exact ⟨(Z2.torusShift_eq (L n) (by omega)).symm, (Z2.torusShift_eq (L n) (by omega)).symm,
      (Z2.torusShift_symm_eq (L n) (by omega)).symm, (Z2.torusShift_symm_eq (L n) (by omega)).symm⟩

/-! ### The states of the tori -/

section Torus

variable {L : ℕ} [NeZero L]

theorem inner_onPlane (f f' : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)) :
    ⟪onPlane fun g ↦ f g, onPlane fun g ↦ f' g⟫_ℂ = ⟪f, f'⟫_ℂ := by
  rw [inner_onPlane_eq_sum, PiLp.inner_apply]
  exact sum_congr rfl fun g _ ↦ mul_comm _ _

theorem norm_onPlane (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)) :
    ‖onPlane fun g ↦ f g‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine Complex.ofReal_injective ?_
  have h1 := inner_onPlane f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  push_cast
  exact h1

/-- A sum over the configurations is invariant under translations. -/
theorem sum_comp_linkShift (w : ZMod L × ZMod L) (F : ((ZMod L × ZMod L) × Bool → G) → ℝ) :
    ∑ g, F (g ∘ SquareTorus.linkTranslation w) = ∑ g, F g :=
  Equiv.sum_comp (Equiv.arrowCongr (SquareTorus.linkTranslation w).symm (Equiv.refl G)) F

/-- **The probability of nontrivial holonomy** is the same for all plaquettes. -/
theorem inner_flat_eq {f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)} (hn : ‖f‖ = 1)
    (hf : ∀ w g, f (g ∘ SquareTorus.linkTranslation w) = f g) (v : ZMod L × ZMod L) :
    ⟪onPlane fun g ↦ f g, (1 - flatPlane (torusShift L) (planeVertex L v) :
      ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) (onPlane fun g ↦ f g)⟫_ℂ = ((vortexDensity f : ℝ) : ℂ) := by
  classical
  set A : ZMod L × ZMod L → ℝ := fun v ↦ ‖flatPart (squareTorus L) (squarePlaquette v) f‖ ^ 2
    with hA
  have hA0 : ∀ v, A v = A 0 := fun v ↦ by
    simp only [hA, EuclideanSpace.norm_sq_eq]
    rw [← sum_comp_linkShift v fun g ↦ ‖flatPart (squareTorus L) (squarePlaquette 0) f g‖ ^ 2]
    refine sum_congr rfl fun g _ ↦ ?_
    have h1 : (squarePlaquette 0).holonomy (g ∘ SquareTorus.linkTranslation v) = 1 ↔
        (squarePlaquette v).holonomy g = 1 := by
      have h2 := flat_comp_linkShift v 0 g
      rwa [zero_add] at h2
    rw [flatPart_apply, flatPart_apply, hf]
    simp only [h1]
  have h1 : vortexDensity f = 1 - A v := by
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    rw [vortexDensity_eq (norm_ne_zero_iff.1 (hn ▸ one_ne_zero)), hn]
    change 1 - (∑ v, A v) / _ = _
    simp only [hA0]
    rw [sum_const, card_univ, nsmul_eq_mul, card_plaquettes]
    field_simp
  have h2 := inner_onPlane f (flatPart (squareTorus L) (squarePlaquette v) f)
  rw [_root_.sub_apply, one_apply_eq_self, inner_sub_right, inner_onPlane,
    inner_self_eq_norm_sq_to_K, hn, flatPlane_onPlane_holonomy]
  simp only [flatPart_apply] at h2
  rw [h2, inner_projection_self (isSymmetric_flatPart (squareTorus L) _)
    (flatPart_flatPart (squareTorus L) _), h1]
  push_cast
  simp [hA]

/-- **The probability of a value other than one** is the same for all links of one direction, and
the sum over the two directions is twice the mean density. -/
theorem inner_unit_eq {f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)} (hn : ‖f‖ = 1)
    (hf : ∀ w g, f (g ∘ SquareTorus.linkTranslation w) = f g) : ∃ B : Bool → ℝ,
      B false + B true = 2 * fieldDensity f ∧ (∀ i, B i ≤ 1) ∧ (∀ i, 0 ≤ B i) ∧
      ∀ v i, ⟪onPlane fun g ↦ f g, (1 - unitPlane G (planeLink L (v, i)) :
        ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) (onPlane fun g ↦ f g)⟫_ℂ = ((B i : ℝ) : ℂ) := by
  classical
  set A : (ZMod L × ZMod L) × Bool → ℝ := fun e ↦ ‖unitPart e f‖ ^ 2 with hA
  have hA0 : ∀ v i, A (v, i) = A (0, i) := fun v i ↦ by
    simp only [hA, EuclideanSpace.norm_sq_eq]
    rw [← sum_comp_linkShift v fun g ↦ ‖unitPart (0, i) f g‖ ^ 2]
    refine sum_congr rfl fun g _ ↦ ?_
    have h1 : (g ∘ SquareTorus.linkTranslation v) (0, i) = g (v, i) := by
      change g (0 + v, i) = _
      rw [zero_add]
    rw [unitPart_apply, unitPart_apply, hf, h1]
  refine ⟨fun i ↦ 1 - A (0, i), ?_, fun i ↦ sub_le_self _ (sq_nonneg _), fun i ↦ ?_,
    fun v i ↦ ?_⟩
  · have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    rw [fieldDensity_eq (norm_ne_zero_iff.1 (hn ▸ one_ne_zero)), hn]
    change _ = 2 * (1 - (∑ e, A e) / _)
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hA0]
    rw [sum_const, card_univ, nsmul_eq_mul, card_plaquettes]
    field_simp
    ring
  · have h1 := norm_sq_projection_le (isSymmetric_unitPart (G := G) (0, i))
      (unitPart_unitPart (0, i)) f
    rw [hn, one_pow] at h1
    exact sub_nonneg.2 h1
  · have h2 := inner_onPlane f (unitPart (v, i) f)
    rw [_root_.sub_apply, one_apply_eq_self, inner_sub_right, inner_onPlane,
      inner_self_eq_norm_sq_to_K, hn, unitPlane_onPlane]
    simp only [unitPart_apply] at h2
    rw [h2, inner_projection_self (isSymmetric_unitPart _) (unitPart_unitPart _)]
    change _ = ((1 - A (0, i) : ℝ) : ℂ)
    rw [← hA0 v i]
    push_cast
    simp [hA]

end Torus

/-! ### Limits of the ground states of the tori -/

/-- **A limit of the ground states of tori.** See the module docstring. The last statements compare
the probabilities in the limit with the densities on the tori. -/
theorem exists_twoFieldState {a b J : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) {h : ℕ → ℝ}
    {h₀ : ℝ} (hh0 : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 h₀)) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) {E₀ : ℕ → ℝ}
    {f₀ : ∀ n, EuclideanSpace ℂ ((ZMod (L n) × ZMod (L n)) × Bool → G)}
    (hf₀ : ∀ n, IsLowest a b J (h n) (E₀ n) (f₀ n)) :
    ∃ (f : ∀ n, EuclideanSpace ℂ ((ZMod (L n) × ZMod (L n)) × Bool → G)) (σ : ℕ → ℕ)
      (ω : quasiLocalStarAlgebra 𝔼 G →L[ℂ] ℂ),
      (∀ n, IsLowest a b J (h n) (E₀ n) (f n)) ∧ StrictMono σ ∧
      ManyBody.IsGroundState (twoFieldDynamics G a b J h₀) ω ∧
      (∀ z X, ω (translate G z X) = ω X) ∧
      (∀ v, Tendsto (fun n ↦ vortexDensity (f (σ n))) atTop (𝓝 (ω (excited G v)).re)) ∧
      ∃ B : ℕ → Bool → ℝ, (∀ n, B n false + B n true = 2 * fieldDensity (f n)) ∧
        (∀ n i, B n i ≤ 1) ∧ (∀ n i, 0 ≤ B n i) ∧
        ∀ v i, Tendsto (fun n ↦ B (σ n) i) atTop (𝓝 (ω (nonunit G (v, i))).re) := by
  obtain ⟨M, hM⟩ := hh.abs.bddAbove_range
  have hM' : ∀ n, |h n| ≤ M := fun n ↦ hM ⟨n, rfl⟩
  choose f hf hf1 hshift using fun n ↦ exists_invariant_lowest ha hb hJ (hh0 n) (hf₀ n)
  choose B hB hB1 hB0 hBe using fun n ↦ inner_unit_eq (hf1 n) (hshift n)
  set u : ∀ n, ConfigL2 𝔼 G := fun n ↦ onPlane fun g ↦ f n g with hu
  have hconv := convergesTermwise_twoFieldPotential (G := G) a b J hh hM' hL
  obtain ⟨σ, ω, hσ, hω, hgs⟩ := hconv.exists_isGroundState (F := fun n ↦ planeSpace G (L n))
    (ψ := u) (e := E₀) (fun n ↦ (norm_onPlane (f n)).trans (hf1 n)) (fun n ↦ by
      rw [hu]
      beta_reduce
      rw [totalOn_twoFieldPotential, ← onPlane_smul]
      congr 1
      funext g
      exact congrArg (fun F : EuclideanSpace ℂ ((ZMod (L n) × ZMod (L n)) × Bool → G) ↦ F g)
        (hf n).energy) (fun n x hx ↦ by
      obtain ⟨F, rfl⟩ := hx
      exact (totalOn_twoFieldPotential a b J (h n) F).symm ▸ onPlane_mem _) (fun n x hx ↦ by
      obtain ⟨F, rfl⟩ := hx
      change E₀ n * ‖onPlane F‖ ^ 2 ≤ (⟪onPlane F, Potential.totalOn (torusWindow (L n))
        (twoFieldPotential G (torusShift (L n)) a b J (h n)) (onPlane F)⟫_ℂ).re
      have h1 := (hf n).lowest (WithLp.toLp 2 F)
      have h2 := norm_onPlane (WithLp.toLp 2 F)
      have h3 := inner_onPlane (WithLp.toLp 2 F)
        (torusTwoFieldHamiltonian G (L n) a b J (h n) (WithLp.toLp 2 F))
      rw [totalOn_twoFieldPotential]
      rw [← h2, ← h3] at h1
      exact h1) (fun S₀ ↦ by
      filter_upwards [hconv.ball_subset (S₀.sup Z2.linkDistance)] with n hn X hX
      exact apply_onPlane_mem (fun e he ↦ hn e (Finset.le_sup he)) hX _)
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
  refine ⟨f, σ, ω, hf, hσ, hgs, fun z ↦ ?_, fun v ↦ ?_, B, hB, hB1, hB0, fun v i ↦ ?_⟩
  · -- the translations: first the local operators
    have hloc : ∀ S₀, ∀ Y : quasiLocalStarAlgebra 𝔼 G, Y.val ∈ (configNet 𝔼 G).region S₀ →
        ω (translate G z Y) = ω Y := fun S₀ Y hY ↦ by
      refine tendsto_nhds_unique (hω (translate G z Y)) ((hω Y).congr' ?_)
      filter_upwards [(hL.comp hσ.tendsto_atTop).eventually_gt_atTop
        (2 * (S₀.sup Z2.linkDistance + z.1.natAbs + z.2.natAbs))] with n hn
      simp only [Function.comp_apply] at hn
      refine (inner_relabel_onPlane hY (fun e he ↦ ?_) (hshift (σ n))).symm
      have h1 := Finset.le_sup (f := Z2.linkDistance) he
      omega
    have hclosed : IsClosed {X | ω (translate G z X) = ω X} :=
      isClosed_eq (ω.continuous.comp (continuous_translate z)) ω.continuous
    refine fun X ↦ hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X hε
    exact ⟨Y, hloc S₀ Y hY, by rwa [dist_eq_norm]⟩
  · refine ((Complex.continuous_re.tendsto _).comp (hω (excited G v))).congr' ?_
    filter_upwards [hv v] with n ⟨hn, w, h2⟩
    have h3 : (flatPlane (Equiv.addRight 1) v : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) =
        flatPlane (torusShift (L (σ n))) v := by
      have h4 : (shiftFlux (Equiv.addRight 1) v : (𝔼 → G) → G) =
          shiftFlux (torusShift (L (σ n))) v := by
        funext x
        rw [shiftFlux, shiftFlux, Z2.torusShift_eq (L (σ n)) (by omega),
          Z2.torusShift_eq (L (σ n)) (by omega)]
        rfl
      rw [flatPlane, flatPlane, h4]
    have h5 := inner_flat_eq (hf1 (σ n)) (hshift (σ n)) w
    rw [h2, ← h3] at h5
    exact (congrArg Complex.re h5).trans (Complex.ofReal_re _)
  · refine ((Complex.continuous_re.tendsto _).comp (hω (nonunit G (v, i)))).congr' ?_
    filter_upwards [hv v] with n ⟨hn, w, h2⟩
    have h5 := hBe (σ n) w i
    rw [planeLink_apply, h2] at h5
    exact (congrArg Complex.re h5).trans (Complex.ofReal_re _)

/-- A sequence of larger and larger tori with the couplings `h_n`, with a property that all ground
states of large tori have. -/
theorem exists_twoField_tori {a b J : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) {h : ℕ → ℝ}
    (hh0 : ∀ n, 0 ≤ h n) {P : ℕ → ℝ → ℝ → Prop}
    (hP : ∀ n, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J (h n) E₀ f →
        P n (vortexDensity f) (fieldDensity f)) :
    ∃ (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n)) (E₀ : ℕ → ℝ)
      (f : ∀ n, EuclideanSpace ℂ ((ZMod (L n) × ZMod (L n)) × Bool → G)),
      Tendsto L atTop atTop ∧ (∀ n, IsLowest a b J (h n) (E₀ n) (f n)) ∧
        ∀ n E (f : EuclideanSpace ℂ ((ZMod (L n) × ZMod (L n)) × Bool → G)),
          IsLowest a b J (h n) E f → P n (vortexDensity f) (fieldDensity f) := by
  have h1 : ∀ n, ∃ L : ℕ, n + 2 ≤ L ∧ ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J (h n) E₀ f →
        P n (vortexDensity f) (fieldDensity f) := fun n ↦
    ((eventually_ge_atTop (n + 2)).and (hP n)).exists
  choose L hL hLP using h1
  have hne : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  have h2 : ∀ n, ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ ((ZMod (L n) × ZMod (L n)) × Bool → G)),
      IsLowest a b J (h n) E₀ f := fun n ↦ by
    obtain ⟨E, hE⟩ := exists_states (G := G) ha hJ hb (hh0 n)
    exact ⟨_, hE (L n) (by have := hL n; omega)⟩
  choose E₀ f hf using h2
  exact ⟨L, hne, E₀, f, tendsto_atTop_mono (fun n ↦ (Nat.le_add_right n 2).trans (hL n))
    tendsto_id, hf, fun n E f hf ↦ hLP n E f hf⟩

/-- **Coexistence of confinement and the Higgs regime on the infinite plane, for every finite group
of large order.** For `K` and `0 < ε ≤ 1/2` there is `q₀` such that for every finite group `G` with
`q ≥ q₀` elements, abelian or not, and all `a, b, J > 0` with `b < 2a` and `max(a, J)` at most
`K` times the least of `a`, `b`, `J`, `2a - b` there are a function `e` and a coupling `h_c > 0`
with `|h_c - (2a + J - b)/2| ≤ (2a + J)/√q` such that

* `e h` is the limit of the lowest energy per vertex of the tori, for all `h ≥ 0`; all its slopes
  before `h_c` are at least `2 - ε` and all after it at most `ε`;
* the dynamics of the infinite plane with the couplings `a`, `b`, `J`, `h_c` has ground states `ω₁`,
  `ω₂`, both invariant under the translations, with `ω₁(1 - Q_p) ≥ 1 - ε` and
  `ω₁(1 - P'_e) ≥ 1 - ε` for every plaquette `p` and every link `e`, and `ω₂(1 - Q_p) ≤ ε` and
  `ω₂(1 - P'_e) ≤ ε`. -/
theorem exists_confinement_higgs_states (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → b < 2 * a →
    max a J ≤ K * min (min (min a b) J) (2 * a - b) →
    ∃ (e : ℝ → ℝ) (h_c : ℝ),
      (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) ∧
      |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧ 0 < h_c ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → (2 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ ε * (y - x)) ∧
      ∃ ω₁ ω₂ : quasiLocalStarAlgebra 𝔼 G →L[ℂ] ℂ,
        ManyBody.IsGroundState (twoFieldDynamics G a b J h_c) ω₁ ∧
        ManyBody.IsGroundState (twoFieldDynamics G a b J h_c) ω₂ ∧
        (∀ z X, ω₁ (translate G z X) = ω₁ X ∧ ω₂ (translate G z X) = ω₂ X) ∧
        (∀ v, 1 - ε ≤ (ω₁ (excited G v)).re ∧ (ω₂ (excited G v)).re ≤ ε) ∧
        ∀ l, 1 - ε ≤ (ω₁ (nonunit G l)).re ∧ (ω₂ (nonunit G l)).re ≤ ε := by
  obtain ⟨q₁, hq₁⟩ := exists_confinement_higgs (max K 0) (ε := ε / 4) (by positivity)
    (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((24 * max K 0 / ε + 1) ^ 2)
  refine ⟨max q₁ n, fun G _ _ _ hG a b J ha hb hJ hab hK ↦ ?_⟩
  set s := min (min (min a b) J) (2 * a - b) with hs
  have hs0 : 0 < s := lt_min (lt_min (lt_min ha hb) hJ) (by linarith)
  have hs1 : s ≤ min (min a b) J := min_le_left _ _
  have hK' : max a J ≤ max K 0 * s :=
    hK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  obtain ⟨e, c, h1, h2, h3, h4, h5, h6⟩ := hq₁ G ((le_max_left _ _).trans hG) a b J ha hb hJ hab
    (hK'.trans (mul_le_mul_of_nonneg_left hs1 hK0))
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hsq : 0 < √(Fintype.card G : ℝ) := Real.sqrt_pos.2 hq
  have hqn : 24 * max K 0 / ε + 1 ≤ √(Fintype.card G : ℝ) := by
    refine Real.le_sqrt_of_sq_le (hn.le.trans ?_)
    exact Nat.cast_le.2 ((le_max_right _ _).trans hG)
  -- the error of the densities
  have h8 : (2 * a + J) / (√(Fintype.card G) * s) ≤ ε / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have k1 : 24 * max K 0 / ε ≤ √(Fintype.card G : ℝ) := by linarith
    rw [div_le_iff₀ hε] at k1
    have k2 := mul_le_mul_of_nonneg_right k1 hs0.le
    have k3 := (le_max_left a J).trans hK'
    have k4 := (le_max_right a J).trans hK'
    linarith
  have hsb : s ≤ b := hs1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsJ : s ≤ J := hs1.trans (min_le_right _ _)
  have hsa : b + s ≤ 2 * a := by
    have : s ≤ 2 * a - b := min_le_right _ _
    linarith
  have hdens := fun h hh ↦ (h6 s hs0 hsb hsJ hsa h hh).1
  refine ⟨e, c, h1, h2, h3, fun x y hx hxy hy ↦ ?_, fun x y hx hxy ↦ ?_, ?_⟩
  · refine le_trans ?_ (h4 x y hx hxy hy)
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · refine (h5 x y hx hxy).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  -- the couplings
  have hδ : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hδ1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hh₁ : Tendsto (fun n : ℕ ↦ c - c * (1 / ((n : ℝ) + 1))) atTop (𝓝 c) := by
    simpa using (hδ.const_mul c).const_sub c
  have hh₂ : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using hδ.const_add c
  have hp₁ : ∀ n : ℕ, 0 ≤ c - c * (1 / ((n : ℝ) + 1)) := fun n ↦ by nlinarith [hδ1 n]
  have hp₂ : ∀ n : ℕ, 0 ≤ c + 1 / ((n : ℝ) + 1) := fun n ↦ by linarith [hδ0 n]
  obtain ⟨L₁, _, E₁, f₁, hL₁, hf₁, hP₁⟩ := exists_twoField_tori (G := G) ha hb.le hJ hp₁
    (P := fun _ x y ↦ 1 - ε / 2 ≤ x ∧ 1 - ε / 2 ≤ y) fun n ↦ by
      filter_upwards [hdens _ (hp₁ n) (ε / 8) (by positivity)] with L h9 _ E₀ f hf
      obtain ⟨m1, m2⟩ := (h9 E₀ f hf).1 (by nlinarith [mul_pos h3 (hδ0 n)])
      constructor <;> linarith
  obtain ⟨L₂, _, E₂, f₂, hL₂, hf₂, hP₂⟩ := exists_twoField_tori (G := G) ha hb.le hJ hp₂
    (P := fun _ x y ↦ x ≤ ε / 2 ∧ y ≤ ε / 2) fun n ↦ by
      filter_upwards [hdens _ (hp₂ n) (ε / 8) (by positivity)] with L h9 _ E₀ f hf
      obtain ⟨m1, m2⟩ := (h9 E₀ f hf).2 (by linarith [hδ0 n])
      constructor <;> linarith
  obtain ⟨u₁, σ₁, ω₁, hu₁, -, hω₁, ht₁, hv₁, B₁, hB₁, hB₁1, -, hl₁⟩ :=
    exists_twoFieldState ha hb.le hJ hp₁ hh₁ hL₁ hf₁
  obtain ⟨u₂, σ₂, ω₂, hu₂, -, hω₂, ht₂, hv₂, B₂, hB₂, -, hB₂0, hl₂⟩ :=
    exists_twoFieldState ha hb.le hJ hp₂ hh₂ hL₂ hf₂
  refine ⟨ω₁, ω₂, hω₁, hω₂, fun z X ↦ ⟨ht₁ z X, ht₂ z X⟩, fun v ↦ ⟨?_, ?_⟩, fun l ↦ ⟨?_, ?_⟩⟩
  · exact ge_of_tendsto' (hv₁ v) fun n ↦ by linarith [(hP₁ _ _ _ (hu₁ (σ₁ n))).1]
  · exact le_of_tendsto' (hv₂ v) fun n ↦ by linarith [(hP₂ _ _ _ (hu₂ (σ₂ n))).1]
  · obtain ⟨v, i⟩ := l
    refine ge_of_tendsto' (hl₁ v i) fun n ↦ ?_
    have k1 := (hP₁ _ _ _ (hu₁ (σ₁ n))).2
    have k2 := hB₁ (σ₁ n)
    have k3 := hB₁1 (σ₁ n) false
    have k4 := hB₁1 (σ₁ n) true
    cases i <;> linarith
  · obtain ⟨v, i⟩ := l
    refine le_of_tendsto' (hl₂ v i) fun n ↦ ?_
    have k1 := (hP₂ _ _ _ (hu₂ (σ₂ n))).2
    have k2 := hB₂ (σ₂ n)
    have k3 := hB₂0 (σ₂ n) false
    have k4 := hB₂0 (σ₂ n) true
    cases i <;> linarith

end LGT.GroupPlane

end
