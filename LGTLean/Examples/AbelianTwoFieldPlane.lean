/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianVolumeLimit

/-!
# The infinite plane in two fields, for every finite abelian gauge group: one gapped state

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` for a finite abelian
group `G` with `q > 1` elements, on all states of the links
(`LGTLean/Examples/AbelianTwoFieldOrder.lean`), `P'_e` the projection on the value `1` of a link.

* `LGT.AbelianFields.exists_twoFieldPlaneState`: with `λ` the critical ratio of the topological
  order at `h = 0`, for all `b, J > 0` and `0 < a' < λ b` there are `h₀, g > 0` such that for all
  `0 < a ≤ a'` and `0 ≤ h ≤ h₀` **the matrix elements of every quasi-local operator in the `q²`
  levels of the tori converge to `ω(X) δ_ij`, where `ω` is one state of the C*-algebra of the
  quasi-local operators on the links of the infinite plane, and in the Hilbert space of `ω` the
  Hamiltonian of the plane has `0` as a simple eigenvalue and no spectrum in `(0, g)`**
  (`LGT.AbelianFields.HasPlaneLevels`). The gap `g` is the same for all these `a` and `h`.

*Proof.* The gap of the tori on all states is that of `LGT.AbelianFields.exists_shiftLevels`. The
products of characters and translations span the local operators
(`LGT.AbelianPotts.region_le_span_characterShift`), and they are nearly multiples of the identity
in the levels, with a factor that converges (`LGT.AbelianFields.exists_tendsto_twoPoint`). The
general theorem is `ManyBody.ConvergesLocally.exists_gapped_limitState`.

**Limits.** Only `h ≥ 0`. The convergence has no rate here. The theorem does not say that `ω` is the
only ground state of the dynamics of the plane, nor that `ω` is pure.
-/

open Finset Filter ManyBody
open scoped ComplexOrder InnerProductSpace Topology lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement GroupPlane
open Z2 (linkGrowth torusWindow)

local notation "𝔼" => (ℤ × ℤ) × Bool

/-! ### The potential of the second field -/

section Potential

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The projection on the value `1` of a link. -/
def unitPlane (e : 𝔼) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  diagShift (fun x ↦ if x e = 1 then 1 else 0) 1

theorem norm_unit_le (e : 𝔼) (x : 𝔼 → G) : ‖(if x e = 1 then 1 else 0 : ℂ)‖ ≤ 1 := by
  split_ifs <;> simp

variable (G) in
/-- The second field `h Σ_e (1 - P'_e)`. -/
def unitPotential (h : ℝ) : Finset 𝔼 → ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  Potential.ofTerms id (fun e ↦ {e}) fun e ↦ (h : ℂ) • (1 - unitPlane e)

variable (G) in
/-- **The gauge theory on the plane in two fields.** -/
def twoFieldPotential (a b J h : ℝ) : Finset 𝔼 → ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  planePotential G a b J + unitPotential G h

theorem isFiniteRange_unitPotential (h : ℝ) :
    IsFiniteRange (unitPotential G h) Z2.linkDistance 2 4 ((1 : ℕ) * (|h| * 2)) linkGrowth := by
  have h1 := fun e : 𝔼 ↦ term_properties (G := G) (S := {e}) (T := unitPlane e)
    (star_diagShift_one_right (norm_unit_le e) fun x ↦ by split_ifs <;> simp)
    (diagShift_mem_region (norm_unit_le e) 1
      (fun x y hxy ↦ by rw [hxy e (mem_singleton_self e)]) fun _ _ ↦ rfl)
    (norm_diagShift_le (norm_unit_le e) 1) h
  refine IsFiniteRange.ofTerms (C := fun e ↦ {e}) (fun e ↦ (h1 e).1) (fun e ↦ (h1 e).2.1)
    (by positivity) (fun e ↦ (h1 e).2.2) (fun e ↦ (card_singleton e).le)
    (fun e x hx ↦ mem_singleton.2 (mem_singleton.1 hx).symm)
    (fun e ↦ (card_singleton e).le.trans (by norm_num)) (fun e x hx y hy ↦ ?_)
    fun Λ ↦ Z2.summable_linkDistance.sum_le_tsum Λ fun _ _ ↦ by positivity
  rw [mem_singleton.1 hx, mem_singleton.1 hy]
  exact Nat.le_add_right _ _

/-- **The tori converge locally to the plane.** -/
theorem convergesLocally_twoFieldPotential (a b J h : ℝ) {I : Type*} {l : Filter I} {L : I → ℕ}
    [∀ i, NeZero (L i)] (hL : Tendsto L l atTop) :
    ConvergesLocally l (fun i ↦ torusPotential G (L i) a b J + unitPotential G h)
      (fun i ↦ torusWindow (L i)) (twoFieldPotential G a b J h) Z2.linkDistance 2 4
        (linkStrength a b J + (1 : ℕ) * (|h| * 2)) linkGrowth := by
  have h1 := convergesLocally_torusPotential (G := G) a b J hL
  exact ⟨h1.limit.add (isFiniteRange_unitPotential h),
    fun i ↦ (h1.finite i).add (isFiniteRange_unitPotential h), h1.ball_subset,
    fun R ↦ (h1.eq_of_ball R).mono fun i hi Z hZ ↦ congrArg (· + unitPotential G h Z) (hi Z hZ)⟩

/-- The dynamics of the plane is that of a decaying potential. -/
theorem isDecayingPotential_twoField (a b J h : ℝ) :
    IsDecayingPotential (twoFieldPotential G a b J h) :=
  ((isFiniteRange_shiftPotential Z2.isNearShift_addRight a b J).add
    (isFiniteRange_unitPotential h)).isDecayingPotential

variable {L : ℕ} [NeZero L]

theorem unitPlane_onPlane (e : TorusLink L L) (f : (TorusLink L L → G) → ℂ) :
    unitPlane (planeLink L e) (onPlane f) = onPlane fun g ↦ if g e = 1 then f g else 0 := by
  have h1 : (1 : 𝔼 → G) = placeValues (planeLink L) 1 := by
    funext x
    by_cases hx : ∃ e, planeLink L e = x
    · obtain ⟨e, rfl⟩ := hx
      rw [placeValues_apply]
      rfl
    · push Not at hx
      rw [placeValues_of_notMem _ _ hx]
      rfl
  rw [unitPlane, h1, onPlane, diagShift_finiteL2 _ (norm_unit_le _)]
  simp only [placeValues_apply, mul_one, ite_mul, one_mul, zero_mul]
  rfl

/-- **The potential of the torus gives the Hamiltonian of the torus.** -/
theorem totalOn_twoFieldPotential (a b J h : ℝ) (f : (TorusLink L L → G) → ℂ) :
    Potential.totalOn (torusWindow L) (torusPotential G L a b J + unitPotential G h) (onPlane f) =
      onPlane (twoFieldOperator G L a b J h f) := by
  have hw : ∀ e : 𝔼, e ∈ torusWindow L ↔ ({e} : Finset 𝔼) ⊆ torusWindow L ∧
      e ∈ ({e} : Finset 𝔼).image id := fun e ↦ by simp
  have h1 : twoFieldOperator G L a b J h f = chargedHamiltonian a b J f +
      ∑ e, (h : ℂ) • (f - fun g ↦ if g e = 1 then f g else 0) := by
    funext g
    simp only [twoFieldOperator, chargedHamiltonian, gaugeHamiltonian, vertexMean, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sum]
  let F : ((TorusLink L L → G) → ℂ) →ₗ[ℂ] ConfigL2 𝔼 G :=
    { toFun := onPlane, map_add' := onPlane_add, map_smul' := onPlane_smul }
  have hF : ∀ f : (TorusLink L L → G) → ℂ, onPlane f = F f := fun _ ↦ rfl
  rw [Potential.totalOn_add, _root_.add_apply, totalOn_torusPotential, unitPotential,
    Potential.totalOn_ofTerms _ hw, h1, onPlane_add, ← univ_map_planeLink, sum_map]
  congr 1
  rw [hF (∑ e, _), map_sum, _root_.sum_apply]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [_root_.smul_apply, _root_.sub_apply, one_apply_eq_self, unitPlane_onPlane, map_smul, map_sub]
  rfl

end Potential

/-! ### The gap on all states of the torus -/

section Gap

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- **The gap as a bound for the quadratic form** on the functions orthogonal to the levels. -/
theorem AreLowLevels.gap {a b J h C c g E₀ : ℝ} {E : Fin (Fintype.card G ^ 2) → ℝ}
    {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}
    (H : AreLowLevels G L a b J h C c g E₀ E ψ) {f : (TorusLink L L → G) → ℂ}
    (hf : ∀ i, dot (ψ i) f = 0) :
    (E₀ + g) * ∑ x, ‖f x‖ ^ 2 ≤ (dot f (twoFieldOperator G L a b J h f)).re := by
  set hM := isHermitian_fieldMatrix (G := G) (L := L) a b J h with hMdef
  set K : ℝ := (2 * a + b + J + 2 * h) * L ^ 2 with hK
  -- the coefficients in the eigenvectors
  have hcoef : ∀ (f : (TorusLink L L → G) → ℂ) i,
      hM.coefficient f i = dot (hM.complexEigenfunction i) f := fun f i ↦ by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.IsHermitian.complexEigenfunction, Complex.conj_ofReal]
  have hdot : ∀ f f' : (TorusLink L L → G) → ℂ,
      dot f f' = ∑ i, (starRingEnd ℂ) (hM.coefficient f i) * hM.coefficient f' i := fun f f' ↦ by
    have h1 : f = ∑ i, hM.coefficient f i • hM.complexEigenfunction i := funext fun U ↦ by
      rw [hM.eq_sum_coefficient f U, Finset.sum_apply]
      rfl
    conv_lhs => rw [h1]
    simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hcoef f', dot, mul_sum]
    exact sum_congr rfl fun x _ ↦ mul_assoc _ _ _
  have h1 : ∀ i, hM.coefficient (twoFieldOperator G L a b J h f) i =
      ((K - hM.eigenvalues i : ℝ) : ℂ) * hM.coefficient f i := fun i ↦ by
    rw [twoFieldOperator_eq]
    have h2 := hM.coefficient_mulVec f i
    simp only [Matrix.IsHermitian.coefficient, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      sum_sub_distrib] at h2 ⊢
    rw [h2, Complex.ofReal_sub, sub_mul, mul_sum univ _ (K : ℂ)]
    exact congrArg₂ (· - ·) (sum_congr rfl fun x _ ↦ mul_left_comm _ _ _) rfl
  have h2 : ∑ x, ‖f x‖ ^ 2 = ∑ i, ‖hM.coefficient f i‖ ^ 2 := by
    have h3 := hdot f f
    rw [dot_self_eq] at h3
    refine Complex.ofReal_injective (h3.trans ?_)
    push_cast
    exact sum_congr rfl fun i _ ↦ Complex.conj_mul' _
  have h3 : (dot f (twoFieldOperator G L a b J h f)).re =
      ∑ i, (K - hM.eigenvalues i) * ‖hM.coefficient f i‖ ^ 2 := by
    rw [hdot, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [h1, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [h2, h3, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hne : hM.complexEigenfunction i ≠ 0 := hM.linearIndependent_complexEigenfunction.ne_zero i
  have heig : twoFieldOperator G L a b J h (hM.complexEigenfunction i) =
      ((K - hM.eigenvalues i : ℝ) : ℂ) • hM.complexEigenfunction i := by
    rw [twoFieldOperator_eq, hM.mulVec_complexEigenfunction, ← sub_smul, ← Complex.ofReal_sub]
  obtain ⟨x, hx, h4 | h4⟩ := H.2.2 _ hne _ heig
  · rw [hcoef, dot_eq_zero_of_mem_span hf h4]
    simp
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rwa [Complex.ofReal_injective hx]

end Gap

/-! ### The limit state -/

section State

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- A square around the origin of the plane is in a square of the torus. -/
theorem isInSquare_middle {L : ℕ} [NeZero L] {r : ℕ} (hL : 16 * r ≤ L) {e : TorusLink L L}
    (h1 : (planeLink L e).1.1.natAbs ≤ r) (h2 : (planeLink L e).1.2.natAbs ≤ r) :
    IsInSquare ((middle L).1 - (r : ZMod L), (middle L).2 - (r : ZMod L)) e := by
  obtain ⟨x, y, hx, hy, he⟩ := isNearLink_middle h1 h2
  exact ⟨x, y, by omega, by omega, he⟩

/-- **The matrix elements of the local operators converge** to a multiple of the identity. -/
theorem exists_tendsto_inner_levels {c : ℝ} (hc : 0 < c) {ν : Type} [DecidableEq ν]
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    {ψ : ∀ n, ν → (TorusLink (L n) (L n) → G) → ℂ}
    {M : ∀ n, (TorusLink (L n) (L n) → Dual G) → (TorusLink (L n) (L n) → G) → ℂ}
    (hψ : ∀ n, ∀ (v : ZMod (L n) × ZMod (L n)) (u : TorusLink (L n) (L n) → Dual G)
      (f : TorusLink (L n) (L n) → G), (∀ e, u e ≠ 1 → IsInSquare v e) →
      (∀ e, f e ≠ 1 → IsInSquare v e) → ∀ i j,
        ‖dot (ψ n i) (AbelianPotts.linkShift u f (ψ n j)) -
          if i = j then M n u f else 0‖ ≤ Real.exp (-(c * L n)))
    (hlim : ∀ (r : ℕ) (χ : 𝔼 → Dual G) (w : 𝔼 → G),
      (∀ e, χ e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) →
      (∀ e, w e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) →
      ∃ z : ℂ, Tendsto (fun n ↦ M n (fun e ↦ χ (planeLink (L n) e))
        fun e ↦ w (planeLink (L n) e)) atTop (𝓝 z)) (S₀ : Finset 𝔼)
    {X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G} (hX : X ∈ (configNet 𝔼 G).region S₀) :
    ∃ z : ℂ, ∀ i j, Tendsto (fun n ↦ ⟪onPlane (ψ n i), X (onPlane (ψ n j))⟫_ℂ) atTop
      (𝓝 (if i = j then z else 0)) := by
  have h1 := region_le_span_characterShift S₀ hX
  clear hX
  induction h1 using Submodule.span_induction with
  | zero => exact ⟨0, fun i j ↦ by simp⟩
  | add T T' _ _ h h' =>
    obtain ⟨z, hz⟩ := h
    obtain ⟨z', hz'⟩ := h'
    refine ⟨z + z', fun k k' ↦ ?_⟩
    have h2 := (hz k k').add (hz' k k')
    simp only [← inner_add_right] at h2
    convert h2 using 2
    split_ifs <;> simp
  | smul r T _ h =>
    obtain ⟨z, hz⟩ := h
    refine ⟨r * z, fun k k' ↦ ?_⟩
    have h2 := (hz k k').const_mul r
    simp only [← inner_smul_right] at h2
    convert h2 using 2
    split_ifs <;> simp
  | mem T hT =>
    obtain ⟨χ, w, hχ, hw, rfl⟩ := hT
    set r := S₀.sup Z2.linkDistance with hr
    have hSr : ∀ e ∈ S₀, e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r := fun e he ↦ by
      have h1 := Finset.le_sup (f := Z2.linkDistance) he
      rw [← hr, Z2.linkDistance] at h1
      omega
    have hχr : ∀ e, χ e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r := fun e he ↦
      hSr e (by_contra fun h ↦ he (hχ e h))
    have hwr : ∀ e, w e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r := fun e he ↦
      hSr e (by_contra fun h ↦ he (hw e h))
    obtain ⟨z, hz⟩ := hlim r χ w hχr hwr
    refine ⟨z, fun i j ↦ ?_⟩
    have herr : Tendsto (fun n ↦ Real.exp (-(c * L n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hL).const_mul_atTop hc)
    have hz' : Tendsto (fun n ↦ if i = j then M n (fun e ↦ χ (planeLink (L n) e))
        (fun e ↦ w (planeLink (L n) e)) else 0) atTop (𝓝 (if i = j then z else 0)) := by
      split_ifs
      exacts [hz, tendsto_const_nhds]
    refine tendsto_of_tendsto_of_dist hz' (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ herr)
    filter_upwards [hL.eventually_ge_atTop (16 * r + 3)] with n hn
    have hwin : S₀ ⊆ torusWindow (L n) := fun e he ↦ by
      obtain ⟨h1, h2⟩ := hSr e he
      exact Z2.mem_torusWindow (L n) (by omega) (by omega)
    rw [characterShift_onPlane hwin hχ hw, inner_onPlane, dist_comm, dist_eq_norm]
    exact hψ n _ _ _
      (fun e he ↦ isInSquare_middle (by omega) (hχr _ he).1 (hχr _ he).2)
      (fun e he ↦ isInSquare_middle (by omega) (hwr _ he).1 (hwr _ he).2) i j

variable (G) in
/-- **The infinite plane in two fields**: `q²` orthonormal low levels on all large tori, with a gap
`g` above them, and one state `ω` of the plane with the gap `g` to which they converge. See the
module docstring. -/
def HasPlaneLevels (a b J h C c g : ℝ) : Prop :=
  ∃ (L₀ : ℕ) (ψ : ∀ n : ℕ, Fin (Fintype.card G ^ 2) →
      (TorusLink (L₀ + n + 1) (L₀ + n + 1) → G) → ℂ) (E₀ : ℕ → ℝ)
    (E : ℕ → Fin (Fintype.card G ^ 2) → ℝ) (ω : quasiLocalStarAlgebra 𝔼 G →ₚ[ℂ] ℂ),
    (∀ n i j, dot (ψ n i) (ψ n j) = if i = j then 1 else 0) ∧
    (∀ n, AreLowLevels G (L₀ + n + 1) a b J h C c g (E₀ n) (E n) (ψ n)) ∧
    (∀ (X : quasiLocalStarAlgebra 𝔼 G) (i j : Fin (Fintype.card G ^ 2)),
      Tendsto (fun n ↦ ⟪onPlane (ψ n i), X.val (onPlane (ψ n j))⟫_ℂ) atTop
        (𝓝 (if i = j then ω X else 0))) ∧
    IsGappedState (isDecayingPotential_twoField a b J h) ω g

/-- **The gapped state from the levels of the tori.** -/
theorem exists_isGappedState_twoField {a b J h C c g : ℝ} (hc : 0 < c) (hg : 0 < g)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    {ψ : ∀ n, Fin (Fintype.card G ^ 2) → (TorusLink (L n) (L n) → G) → ℂ} {E₀ : ℕ → ℝ}
    {E : ℕ → Fin (Fintype.card G ^ 2) → ℝ}
    (horth : ∀ n i j, dot (ψ n i) (ψ n j) = if i = j then 1 else 0)
    (hlow : ∀ n, AreLowLevels G (L n) a b J h C c g (E₀ n) (E n) (ψ n))
    (hind : ∀ S₀, ∀ X ∈ (configNet 𝔼 G).region S₀, ∃ z : ℂ, ∀ i j,
      Tendsto (fun n ↦ ⟪onPlane (ψ n i), X (onPlane (ψ n j))⟫_ℂ) atTop
        (𝓝 (if i = j then z else 0))) :
    ∃ ω : quasiLocalStarAlgebra 𝔼 G →ₚ[ℂ] ℂ,
      (∀ (X : quasiLocalStarAlgebra 𝔼 G) (i j : Fin (Fintype.card G ^ 2)),
        Tendsto (fun n ↦ ⟪onPlane (ψ n i), X.val (onPlane (ψ n j))⟫_ℂ) atTop
          (𝓝 (if i = j then ω X else 0))) ∧
      IsGappedState (isDecayingPotential_twoField a b J h) ω g := by
  have hconv := convergesLocally_twoFieldPotential (G := G) a b J h hL
  have hne : Nonempty (Fin (Fintype.card G ^ 2)) :=
    ⟨⟨0, Nat.pow_pos Fintype.card_pos⟩⟩
  have herr : Tendsto (fun n ↦ C * Real.exp (-(c * L n))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hL).const_mul_atTop hc)).const_mul C
  have hgap : ∀ D' < g, ∀ᶠ n in atTop, ∀ x ∈ planeSpace G (L n),
      (∀ i, ⟪onPlane (ψ n i), x⟫_ℂ = 0) → ∀ i, (E n i + D') * ‖x‖ ^ 2 ≤
        (⟪x, Potential.totalOn (torusWindow (L n))
          (torusPotential G (L n) a b J + unitPotential G h) x⟫_ℂ).re := by
    intro D' hD'
    filter_upwards [herr.eventually (gt_mem_nhds (sub_pos.2 hD'))] with n hn x hx hx0 i
    obtain ⟨f, rfl⟩ := hx
    change (E n i + D') * ‖onPlane f‖ ^ 2 ≤ (⟪onPlane f, Potential.totalOn
      (torusWindow (L n)) (torusPotential G (L n) a b J + unitPotential G h) (onPlane f)⟫_ℂ).re
    have h1 := (hlow n).gap (f := f) fun i ↦ (inner_onPlane _ _).symm.trans (hx0 i)
    have h2 : ‖onPlane f‖ ^ 2 = ∑ g, ‖f g‖ ^ 2 := by
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (onPlane f)
      rw [inner_onPlane, dot_self_eq] at h3
      refine Complex.ofReal_injective (Eq.trans ?_ h3.symm)
      push_cast
      rfl
    rw [totalOn_twoFieldPotential, inner_onPlane, h2]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)) h1
    have h3 := (abs_le.1 ((hlow n).2.1 i).2).2
    linarith
  refine Exists.imp (fun ω h ↦ ⟨fun X i j ↦ by convert h.1 X i j, h.2⟩) <|
    hconv.exists_gapped_limitState hg (F := fun n ↦ planeSpace G (L n))
    (ψ := fun n i ↦ onPlane (ψ n i)) (e := E) (fun n x hx ↦ ?_)
    (fun n i ↦ onPlane_mem _) (fun n ↦ ?_) (fun n i ↦ ?_) hgap (fun S₀ ↦ ?_) (fun S₀ X hX ↦ ?_)
  · obtain ⟨f, rfl⟩ := hx
    exact (totalOn_twoFieldPotential a b J h f).symm ▸ onPlane_mem _
  · rw [orthonormal_iff_ite]
    intro i j
    rw [inner_onPlane, horth]
  · rw [totalOn_twoFieldPotential, ((hlow n).2.1 i).1, onPlane_smul]
  · filter_upwards [hconv.ball_subset (S₀.sup Z2.linkDistance)] with n hn X hX i
    exact apply_onPlane_mem (fun e he ↦ hn e (Finset.le_sup he)) hX _
  · obtain ⟨z, hz⟩ := hind S₀ X hX
    exact ⟨z, fun i j ↦ by convert hz i j⟩

/-- **The plane where the clusters of the dual model decay**, for a multiple of the
Hamiltonian. -/
theorem exists_hasPlaneLevels {a' b J r κ : ℝ} (hr : 0 < r)
    (H : SpaceTime.HasDecay (Dual G) 2 (r * a') (r * b) κ) (ha' : 0 < a') (hb : 0 < b)
    (hJ : 0 < J) (hκ : 0 < κ) : ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < c ∧ 0 < g ∧
      ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, HasPlaneLevels G a b J h C c g := by
  obtain ⟨h₁, c, hh₁, hc, L₀, hlev⟩ := exists_shiftLevels (J := r * J) H (by positivity)
    (by positivity) (by positivity) hκ
  obtain ⟨h₂, hh₂, hlim⟩ := exists_tendsto_twoPoint (J := r * J) H (by positivity)
    (by positivity) (by positivity) hκ
  have hh₀ : 0 < min h₁ h₂ := lt_min hh₁ hh₂
  refine ⟨min h₁ h₂ / r, 1 / r, c, c / r, by positivity, hc, by positivity, fun a ha h hh ↦ ?_⟩
  have ha1 : r * a ∈ Set.Ioc 0 (r * a') := ⟨mul_pos hr ha.1, mul_le_mul_of_nonneg_left ha.2 hr.le⟩
  have hh3 : r * h ≤ min h₁ h₂ := by
    rw [mul_comm]
    exact (le_div_iff₀ hr).1 hh.2
  have hh4 : 0 ≤ r * h := mul_nonneg hr.le hh.1
  have hL : Tendsto (fun n ↦ L₀ + n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ L₀ + n + 1) tendsto_id
  choose E₀ E ψ h1 h2 h3 using fun n : ℕ ↦ hlev (L₀ + n + 1) (by omega) (r * a) ha1 (r * h)
    ⟨hh4, hh3.trans (min_le_left _ _)⟩
  have h4 := fun n ↦ (h2 n).of_mul hr
  obtain ⟨ω, hω, hgap⟩ := exists_isGappedState_twoField hc (by positivity) hL h1 h4
    fun S₀ X hX ↦ exists_tendsto_inner_levels
      (M := fun _ u f ↦ twoPoint (r * a) (r * b) (r * J) (r * h) (insMatrix u f) 1) hc hL h3
      (fun R χ w hχ hw ↦ hlim (r * a) ha1 (r * h) ⟨hh4, hh3.trans (min_le_right _ _)⟩ R χ w hχ hw
        (fun n ↦ L₀ + n + 1) hL) S₀ hX
  exact ⟨L₀, ψ, _, _, ω, h1, h4, hω, hgap⟩

variable (G) in
/-- **One gapped state of the infinite plane in two fields, up to the critical point, for every
finite abelian gauge group.** There is a number `λ > 0` such that for all `b > 0`:

* at `h = 0`, on the gauge-invariant states, there is topological order for `0 < a < λ b` and not
  for `a > λ b`;
* for `J > 0` and `0 < a' < λ b` there are `h₀, C, c, g > 0` such that for all `0 < a ≤ a'` and
  `0 ≤ h ≤ h₀` the `q²` low levels of the tori converge to one state of the infinite plane with the
  gap `g` (`LGT.AbelianFields.HasPlaneLevels`). -/
theorem exists_twoFieldPlaneState [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧ ∀ b : ℝ, 0 < b →
    (∀ a, 0 < a → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ J a' : ℝ, 0 < J → 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < c ∧ 0 < g ∧
      ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, HasPlaneLevels G a b J h C c g := by
  obtain ⟨lam, hlam, H⟩ := exists_criticalRatio_scaled G
  refine ⟨lam, hlam, fun b hb ↦ ⟨(H b hb).1, fun J a' hJ ha' hlt ↦ ?_⟩⟩
  obtain ⟨r, κ, hr, hκ, h1⟩ := (H b hb).2 a' ha' hlt
  exact exists_hasPlaneLevels hr h1 ha' hb hJ hκ

end State

end LGT.AbelianFields

end
