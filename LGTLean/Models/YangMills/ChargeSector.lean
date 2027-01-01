/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhaseLinks
import LGTLean.Reduction.TwistedPartitionShift

/-!
# The sector of two static charges of the abelian flux

Let the gauge group contain all phases. A gauge transformation by the phases `e^{i t_v}` multiplies
the basis state `x` of the links by `e^{i Σ_e (t_v - t_w) q(x_e)}`, `e : v → w`
(`LGT.YangMills.linksGaugeL2_phase`). The *sector* of static charges at `x₀` and `y₀` consists of
the
states with `Σ_e (t_v - t_w) q(x_e) = t_{y₀} - t_{x₀}` for all `t : V → ℝ`
(`LGT.YangMills.IsPairSector`): the abelian flux has its sources at `x₀` and `y₀`.

* An operator that commutes with the gauge transformations by phases commutes with the projection
  onto the sector (`LGT.YangMills.sectorL2_comm`).
* The mean of `tr g_{x₀} (tr g_{y₀})* Γ(g)` over the gauge transformations acts in the sector
  (`LGT.YangMills.integral_inner_gauge_sector`).
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [Fintype E] {Λ : Lattice V E}

/-- **The sector of two static charges** at `x₀` and `y₀`. -/
def IsPairSector (Λ : Lattice V E) (q : κ → ℝ) (x₀ y₀ : V) (x : E → κ) : Prop :=
  ∀ t : V → ℝ, ∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (x e) = t y₀ - t x₀

open Classical in
/-- The indicator function of the sector. -/
def pairIndicator (Λ : Lattice V E) (q : κ → ℝ) (x₀ y₀ : V) (x : E → κ) : ℂ :=
  if IsPairSector Λ q x₀ y₀ x then 1 else 0

theorem norm_pairIndicator_le (q : κ → ℝ) (x₀ y₀ : V) (x : E → κ) :
    ‖pairIndicator Λ q x₀ y₀ x‖ ≤ 1 := by
  rw [pairIndicator]
  split_ifs <;> simp

/-- **The projection onto the sector.** -/
def sectorL2 (Λ : Lattice V E) (q : κ → ℝ) (x₀ y₀ : V) : ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  multL2 (pairIndicator Λ q x₀ y₀) (norm_pairIndicator_le q x₀ y₀)

theorem sectorL2_apply (q : κ → ℝ) (x₀ y₀ : V) (f : ConfigL2 E κ) (x : E → κ) :
    sectorL2 Λ q x₀ y₀ f x = pairIndicator Λ q x₀ y₀ x * f x := multL2_apply _ f x

theorem isSelfAdjoint_sectorL2 (q : κ → ℝ) (x₀ y₀ : V) :
    IsSelfAdjoint (sectorL2 Λ q x₀ y₀) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g ↦ ?_
  change ⟪sectorL2 Λ q x₀ y₀ f, g⟫_ℂ = ⟪f, sectorL2 Λ q x₀ y₀ g⟫_ℂ
  refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
    ((lp.hasSum_inner (𝕜 := ℂ) f (sectorL2 Λ q x₀ y₀ g)).congr_fun fun x ↦ ?_)
  rw [sectorL2_apply, sectorL2_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    pairIndicator]
  split_ifs <;> simp

theorem sectorL2_sectorL2 (q : κ → ℝ) (x₀ y₀ : V) (f : ConfigL2 E κ) :
    sectorL2 Λ q x₀ y₀ (sectorL2 Λ q x₀ y₀ f) = sectorL2 Λ q x₀ y₀ f :=
  lp.ext (funext fun x ↦ by
    rw [sectorL2_apply, sectorL2_apply, pairIndicator]
    split_ifs <;> simp)

/-- A real number whose multiples have trivial phases vanishes. -/
theorem eq_zero_of_exp_eq_one {w : ℝ}
    (h : ∀ s : ℝ, Complex.exp ((s * w : ℝ) * Complex.I) = 1) : w = 0 := by
  by_contra hw
  have h1 := h (Real.pi / w)
  rw [div_mul_cancel₀ _ hw, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- **An operator that commutes with the phases commutes with the projection onto the sector.** Here
`m t` is the phase of the states under the transformation `t`. -/
theorem sectorL2_comm {A : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} {q : κ → ℝ}
    {U : (V → ℝ) → ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hU : ∀ t f x, U t f x =
      Complex.exp ((∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (x e) : ℝ) * Complex.I) * f x)
    (hA : ∀ t f, A (U t f) = U t (A f)) (x₀ y₀ : V) (f : ConfigL2 E κ) :
    sectorL2 Λ q x₀ y₀ (A f) = A (sectorL2 Λ q x₀ y₀ f) := by
  classical
  -- the matrix elements between different sectors vanish
  have h1 : ∀ x y : E → κ, A (ketL2 y) x ≠ 0 → ∀ t : V → ℝ,
      ∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (x e) =
        ∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (y e) := fun x y hxy t ↦ by
    refine sub_eq_zero.1 (eq_zero_of_exp_eq_one fun s ↦ ?_)
    have h2 : U (s • t) (ketL2 y) = Complex.exp ((∑ e, ((s • t) (Λ.src e) - (s • t) (Λ.dst e)) *
        q (y e) : ℝ) * Complex.I) • ketL2 y := lp.ext (funext fun x' ↦ by
      change _ = _ * ketL2 y x'
      rw [hU, ketL2_apply]
      by_cases h : x' = y
      · rw [h]
      · rw [ite_eq_right h, mul_zero, mul_zero])
    have h3 := congrArg (fun f : ConfigL2 E κ ↦ f x) (hA (s • t) (ketL2 y))
    beta_reduce at h3
    rw [h2, map_smul, hU] at h3
    change _ * A (ketL2 y) x = _ at h3
    have h4 := mul_right_cancel₀ hxy h3
    have h5 : ∀ x : E → κ, ∑ e, ((s • t) (Λ.src e) - (s • t) (Λ.dst e)) * q (x e) =
        s * ∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (x e) := fun x ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    rw [h5, h5] at h4
    rw [mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h4, div_self (Complex.exp_ne_zero _)]
  -- the sums over the basis states
  have h2 : ∀ (f : ConfigL2 E κ) (x : E → κ), HasSum (fun y ↦ f y * A (ketL2 y) x) (A f x) :=
    fun f x ↦ by
      have h3 := ((hasSum_smul_ketL2 f).mapL A).mapL (lp.evalCLM ℂ (fun _ : E → κ ↦ ℂ) 2 x)
      refine h3.congr_fun fun y ↦ ?_
      rw [map_smul, map_smul]
      rfl
  refine lp.ext (funext fun x ↦ ?_)
  rw [sectorL2_apply]
  refine ((h2 f x).mul_left (pairIndicator Λ q x₀ y₀ x)).unique
    ((h2 (sectorL2 Λ q x₀ y₀ f) x).congr_fun fun y ↦ ?_)
  rw [sectorL2_apply]
  by_cases hxy : A (ketL2 y) x = 0
  · rw [hxy, mul_zero, mul_zero, mul_zero]
  · have h3 : pairIndicator Λ q x₀ y₀ x = pairIndicator Λ q x₀ y₀ y := by
      rw [pairIndicator, pairIndicator]
      congr 1
      exact propext (forall_congr' fun t ↦ by rw [h1 x y hxy t])
    rw [h3, mul_assoc]

/-! ### The gauge transformations -/

section Gauge

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  [Fintype V] [DecidableEq V] [DecidableEq E] (hb : IsLinkBasis μ hD hU T b ev o c₀)
  {Q : lieAlgebra D} {z : ℝ → G} {q : κ → ℝ} (hq : IsChargedBasis b Q z q)
  (hinj : Function.Injective D)

include hq hinj in
theorem phase_comm (θ : ℝ) (u : G) : z θ * u = u * z θ := hinj (by
  rw [map_mul, map_mul, hq.phase, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])

include hq hinj in
theorem rightHom_phase (θ : ℝ) (k : κ) :
    rightHom D (z θ) (b k) = Complex.exp ((-(θ * q k) : ℝ) * Complex.I) • b k := by
  have h1 : (z θ)⁻¹ = z (-θ) := inv_eq_of_mul_eq_one_right (hinj (by
    rw [map_mul, hq.phase, hq.phase, map_one, Matrix.smul_mul, one_mul, smul_smul,
      ← Complex.exp_add]
    push_cast
    rw [neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]))
  have h2 : rightHom D (z θ) (b k) = leftHom D (z (-θ)) (b k) := RepFunctions.ext fun u ↦ by
    rw [rightHom_apply, rightTranslate_apply, leftHom_apply, leftTranslate_apply, ← h1, inv_inv,
      phase_comm hq hinj]
  rw [h2, hq.left, neg_mul]

include hb in
/-- The gauge transformations of the links are a representation. -/
theorem linksGaugeL2_mul (g g' : V → G) (f : ConfigL2 E κ) :
    linksGaugeL2 b Λ (g * g') f = linksGaugeL2 b Λ g (linksGaugeL2 b Λ g' f) := by
  have h1 := extendL2_mul zero_le_one (isL2Bounded_linksGauge (Λ := Λ) hb g)
    (isL2Bounded_linksGauge (Λ := Λ) hb g')
  have h2 : linksGaugeL2 b Λ (g * g') = linksGaugeL2 b Λ g * linksGaugeL2 b Λ g' := by
    rw [linksGaugeL2, linksGaugeL2, linksGaugeL2, ← h1, map_mul]
    rfl
  rw [h2]
  rfl

include hb hq hinj in
/-- **The gauge transformations by phases are diagonal.** -/
theorem linksGaugeL2_phase (t : V → ℝ) (f : ConfigL2 E κ) (x : E → κ) :
    linksGaugeL2 b Λ (fun v ↦ z (t v)) f x =
      Complex.exp ((∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (x e) : ℝ) * Complex.I) * f x := by
  classical
  have h1 : ∀ (y : E → κ) e, b.repr ((leftHom D (z (t (Λ.src e))) * rightHom D (z (t (Λ.dst e))))
      (b (y e))) = Complex.exp (((t (Λ.src e) - t (Λ.dst e)) * q (y e) : ℝ) * Complex.I) •
        Finsupp.single (y e) 1 := fun y e ↦ by
    rw [mul_apply_eq_comp, rightHom_phase hq hinj, map_smul, hq.left, smul_smul, map_smul,
      Module.Basis.repr_self, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine clm_apply_eq_mul (m := fun x ↦
    Complex.exp ((∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (x e) : ℝ) * Complex.I))
    (fun y ↦ ?_) (fun x y hxy ↦ ?_) f x
  · rw [linksGaugeL2_ketL2 hb]
    simp only [h1, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  · obtain ⟨e', he'⟩ := Function.ne_iff.1 hxy
    rw [linksGaugeL2_ketL2 hb]
    refine Finset.prod_eq_zero (Finset.mem_univ e') ?_
    rw [h1, Finsupp.smul_apply, Finsupp.single_eq_of_ne he', smul_zero]

include hb hq hinj in
/-- Every gauge transformation commutes with the projection onto the sector. -/
theorem sectorL2_linksGaugeL2 (x₀ y₀ : V) (g : V → G) (f : ConfigL2 E κ) :
    sectorL2 Λ q x₀ y₀ (linksGaugeL2 b Λ g f) = linksGaugeL2 b Λ g (sectorL2 Λ q x₀ y₀ f) :=
  sectorL2_comm (U := fun t ↦ linksGaugeL2 b Λ fun v ↦ z (t v)) (linksGaugeL2_phase hb hq hinj)
    (fun t f ↦ by
      rw [← linksGaugeL2_mul hb, ← linksGaugeL2_mul hb]
      congr 2
      funext v
      exact (phase_comm hq hinj _ _).symm) x₀ y₀ f

include hb hq hinj in
/-- The magnetic term commutes with the projection onto the sector. -/
theorem sectorL2_magnetic (x₀ y₀ : V) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (f : ConfigL2 E κ) :
    sectorL2 Λ q x₀ y₀ ((∑ i, hb.magneticOperator (β i) (plaq i).2.steps) f) =
      (∑ i, hb.magneticOperator (β i) (plaq i).2.steps) (sectorL2 Λ q x₀ y₀ f) := by
  refine sectorL2_comm (U := fun t ↦ linksGaugeL2 b Λ fun v ↦ z (t v))
    (linksGaugeL2_phase hb hq hinj) (fun t f ↦ ?_) x₀ y₀ f
  refine (denseRange_toL2 (configBasis b V E)).induction_on
    (p := fun f ↦ (∑ i, hb.magneticOperator (β i) (plaq i).2.steps)
      (linksGaugeL2 b Λ (fun v ↦ z (t v)) f) = linksGaugeL2 b Λ (fun v ↦ z (t v))
        ((∑ i, hb.magneticOperator (β i) (plaq i).2.steps) f)) f
    (isClosed_eq ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _))
      ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _))) fun x ↦ ?_
  have h1 := isL2Bounded_linksGauge (Λ := Λ) hb fun v ↦ z (t v)
  have h2 : Commute ((system Λ (noMatter V D)).gauge (fun v ↦ z (t v)) : Module.End ℂ _)
      (∑ p, loopTerm (noMatter V D) β plaq p) := by
    have h3 : ∀ {v : V} (p : Λ.Path v v), Commute
        ((system Λ (noMatter V D)).gauge (fun v ↦ z (t v)) : Module.End ℂ _)
        ((system Λ (noMatter V D)).wilsonLoop p) := fun p ↦ by
      have h4 := (system Λ (noMatter V D)).conj_gauge_wilsonLoop (fun v ↦ z (t v)) p
      exact (Units.mul_inv_eq_iff_eq_mul _).1 h4
    exact Commute.sum_right _ _ _ fun p _ ↦
      ((h3 _).smul_right _).add_right ((h3 _).smul_right _)
  rw [linksGaugeL2, extendL2_toL2 h1, hb.sum_magneticOperator_toL2, hb.sum_magneticOperator_toL2,
    extendL2_toL2 h1]
  exact congrArg _ (LinearMap.congr_fun h2.eq x).symm

/-! ### The mean over the gauge transformations -/

variable [SecondCountableTopology G] (x₀ y₀ : V)

include hb in
/-- The matrix elements of the gauge transformations are continuous. -/
theorem continuous_inner_linksGaugeL2 (f f' : ConfigL2 E κ) :
    Continuous fun g : V → G ↦ ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ :=
  continuous_inner_of_matrix (norm_linksGaugeL2_apply_le (hb := hb)) (fun x y ↦ by
    simp only [linksGaugeL2_ketL2 hb]
    exact continuous_finsetProd _ fun e _ ↦
      continuous_repr_leftHom_mul_rightHom (hD := hD) _ _ _ _) f f'

variable (D) in
/-- The characters of a static quark at `x₀` and an antiquark at `y₀`. -/
def pairCharacter (x₀ y₀ : V) (g : V → G) : ℂ := (D (g x₀)).trace * star (D (g y₀)).trace

include hD in
omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [Fintype V]
  [DecidableEq V] [SecondCountableTopology G] in
theorem continuous_pairCharacter : Continuous (pairCharacter D x₀ y₀) :=
  (hD.matrix_trace.comp (continuous_apply x₀)).mul
    (hD.matrix_trace.comp (continuous_apply y₀)).star

include hU in
omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Fintype V] [DecidableEq V] [SecondCountableTopology G] in
theorem norm_pairCharacter_le (g : V → G) :
    ‖pairCharacter D x₀ y₀ g‖ ≤ (Fintype.card n : ℝ) ^ 2 := by
  have htr : ∀ u, ‖(D u).trace‖ ≤ (Fintype.card n : ℝ) := fun u ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      entry_norm_bound_of_unitary (hU u) i i).trans ?_)
    simp
  rw [pairCharacter, norm_mul, norm_star, sq]
  exact mul_le_mul (htr _) (htr _) (norm_nonneg _) (Nat.cast_nonneg _)

include hb hq hinj in
/-- **The mean of `tr g_{x₀} (tr g_{y₀})* Γ(g)` acts in the sector** of static charges at `x₀` and
`y₀`. -/
theorem integral_inner_gauge_sector (f f' : ConfigL2 E κ) :
    ∫ g, pairCharacter D x₀ y₀ g * ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ ∂Measure.pi (fun _ : V ↦ μ) =
      ∫ g, pairCharacter D x₀ y₀ g * ⟪f, linksGaugeL2 b Λ g (sectorL2 Λ q x₀ y₀ f')⟫_ℂ
        ∂Measure.pi (fun _ : V ↦ μ) := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  set π := Measure.pi fun _ : V ↦ μ with hπ
  have hcont : ∀ f', Continuous fun g : V → G ↦
      pairCharacter D x₀ y₀ g * ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ := fun f' ↦
    (continuous_pairCharacter (hD := hD) x₀ y₀).mul (continuous_inner_linksGaugeL2 hb f f')
  have hint : ∀ f', Integrable (fun g : V → G ↦
      pairCharacter D x₀ y₀ g * ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ) π := fun f' ↦
    (hcont f').integrable_of_hasCompactSupport (.of_compactSpace _)
  -- the functional of the second vector
  set F : ConfigL2 E κ →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f' ↦ ∫ g, pairCharacter D x₀ y₀ g * ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ ∂π
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_add (hint f₁) (hint f₂)]
        exact integral_congr_ae (.of_forall fun g ↦ by
          beta_reduce
          rw [map_add, inner_add_right, mul_add])
      map_smul' := fun r f₁ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun g ↦ by
          beta_reduce
          rw [map_smul, inner_smul_right]
          ring) } ((Fintype.card n : ℝ) ^ 2 * ‖f‖) (fun f' ↦ by
      refine (norm_integral_le_of_norm_le_const (C := (Fintype.card n : ℝ) ^ 2 * ‖f‖ * ‖f'‖)
        (.of_forall fun g ↦ ?_)).trans_eq (by rw [probReal_univ, mul_one])
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (norm_pairCharacter_le (hU := hU) x₀ y₀ g) ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_linksGaugeL2_apply_le (hb := hb) g f')
          (norm_nonneg _))) (norm_nonneg _) (by positivity)) with hF
  have hFa : ∀ f', F f' = ∫ g, pairCharacter D x₀ y₀ g * ⟪f, linksGaugeL2 b Λ g f'⟫_ℂ ∂π :=
    fun f' ↦ rfl
  -- the functional vanishes on the basis states outside the sector
  have hzero : ∀ x : E → κ, ¬ IsPairSector Λ q x₀ y₀ x → F (ketL2 x) = 0 := fun x hx ↦ by
    rw [IsPairSector] at hx
    push Not at hx
    obtain ⟨t, ht⟩ := hx
    by_contra hne
    refine ht ?_
    have h1 : ∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (x e) - (t y₀ - t x₀) = 0 :=
      eq_zero_of_exp_eq_one fun s ↦ by
        set r : V → G := fun v ↦ z ((s • t) v) with hr
        have h2 : linksGaugeL2 b Λ r (ketL2 x) = Complex.exp ((s * ∑ e, (t (Λ.src e) -
            t (Λ.dst e)) * q (x e) : ℝ) * Complex.I) • ketL2 x := lp.ext (funext fun x' ↦ by
          change _ = _ * ketL2 x x'
          rw [hr, linksGaugeL2_phase hb hq hinj, ketL2_apply]
          by_cases h : x' = x
          · rw [h, Finset.mul_sum]
            congr 4
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          · rw [ite_eq_right h, mul_zero, mul_zero])
        have h3 : ∀ g : V → G, pairCharacter D x₀ y₀ (g * r) =
            Complex.exp ((s * (t x₀ - t y₀) : ℝ) * Complex.I) * pairCharacter D x₀ y₀ g :=
          fun g ↦ by
            have h4 : ∀ v, (D ((g * r) v)).trace =
                Complex.exp (((s * t v : ℝ) : ℂ) * Complex.I) * (D (g v)).trace := fun v ↦ by
              rw [Pi.mul_apply, map_mul, hr, hq.phase, Matrix.mul_smul, mul_one, trace_smul,
                smul_eq_mul]
              rfl
            rw [pairCharacter, h4, h4, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul,
              Complex.conj_I, Complex.conj_ofReal, pairCharacter]
            have h5 : Complex.exp ((s * (t x₀ - t y₀) : ℝ) * Complex.I) =
                Complex.exp (((s * t x₀ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (((s * t y₀ : ℝ) : ℂ) * -Complex.I) := by
              rw [← Complex.exp_add]
              congr 1
              push_cast
              ring
            rw [h5, Complex.star_def]
            ring
        have h4 : F (ketL2 x) = Complex.exp ((s * (∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (x e) -
            (t y₀ - t x₀)) : ℝ) * Complex.I) * F (ketL2 x) := by
          rw [hFa]
          nth_rewrite 1 [← integral_mul_right_eq_self (μ := π) (fun g : V → G ↦
            pairCharacter D x₀ y₀ g * ⟪f, linksGaugeL2 b Λ g (ketL2 x)⟫_ℂ) r]
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun g ↦ ?_)
          beta_reduce
          rw [h3, linksGaugeL2_mul hb, h2, map_smul, inner_smul_right]
          have h5 : Complex.exp ((s * (∑ e, (t (Λ.src e) - t (Λ.dst e)) * q (x e) -
              (t y₀ - t x₀)) : ℝ) * Complex.I) =
              Complex.exp ((s * (t x₀ - t y₀) : ℝ) * Complex.I) * Complex.exp ((s * ∑ e,
                (t (Λ.src e) - t (Λ.dst e)) * q (x e) : ℝ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [h5]
          ring
        exact (mul_right_cancel₀ hne ((one_mul _).trans h4)).symm
    linarith
  rw [← hFa, ← hFa]
  refine ((hasSum_smul_ketL2 f').mapL F).unique
    (((hasSum_smul_ketL2 (sectorL2 Λ q x₀ y₀ f')).mapL F).congr_fun fun x ↦ ?_)
  rw [map_smul, map_smul, sectorL2_apply, pairIndicator]
  split_ifs with hx
  · rw [one_mul]
  · rw [hzero x hx, smul_zero, smul_zero]

end Gauge

end YangMills

end LGT
