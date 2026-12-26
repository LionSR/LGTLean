/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FiniteGroupMagneticTransition
import LGTLean.Net.IsingCorrelations

/-!
# The `ℤ₂` gauge theory at positive temperature: the confining temperatures are an interval

The pure `ℤ₂` gauge theory with the Gauss law and the electric energy `H = a Σ_e (1 - Θ_e)`,
`a > 0`, without the magnetic term, on a finite lattice. Let `Z` be the partition function on the
gauge-invariant states and `Z_{xy}` that with static charges at `x ≠ y`.

* **Two charges are two spins** (`LGT.GroupElement.IsPairEnergies.sum_exp_eq_mean`):
  `Z_{xy} = ⟨σ_x σ_y⟩ Z` with the mean of the Ising model with one spin at every vertex and
  `tanh K = e^{-2a/T}`. The coupling `K` of the spins increases with the temperature of the gauge
  theory.
* `Z_{xy}/Z` increases with the temperature, by the second inequality of Griffiths
  (`LGT.GroupElement.torusCorrelation_mono`).
* **An interval** (`LGT.GroupElement.exists_criticalTemperature`). On the tori `(ℤ/L)^d`, `d ≥ 2`,
  there is `T_c ∈ (0, ∞)`, a multiple of `a`, such that the free energy of the two charges grows at
  least linearly in their distance, uniformly in `L`, for every `T < T_c`, and for no `T > T_c`.

**Scope.** Above `T_c` only the absence of a linear bound that is uniform in `L` is proved in this
file. That the free energy stays bounded at every `T > T_c`, the sharpness of the transition, is
`LGT.GroupElement.exists_sharp_transition` in `LGTLean/Examples/IsingSharpness.lean`.
-/

open Matrix Finset
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GroupElement

/-! ### The weight of the Polyakov loops for `ℤ₂` -/

/-- The elements of `ℤ₂` as signs. -/
def signEquiv : Multiplicative (ZMod 2) ≃ ℤˣ where
  toFun g := if g.toAdd = 0 then 1 else -1
  invFun u := Multiplicative.ofAdd (if u = 1 then 0 else 1)
  left_inv := by decide
  right_inv := by decide

theorem signEquiv_mul (g h : Multiplicative (ZMod 2)) :
    signEquiv (g * h) = signEquiv g * signEquiv h := by
  revert g h
  decide

theorem trace_cyclicCharge (g : Multiplicative (ZMod 2)) :
    (cyclicCharge 2 g).trace = (((signEquiv g : ℤˣ) : ℤ) : ℂ) := by
  have h1 : (cyclicCharge 2 g).trace = ZMod.stdAddChar g.toAdd := by
    rw [cyclicCharge_apply]
    simp
  have h2 : ZMod.stdAddChar (1 : ZMod 2) = (-1 : ℂ) := by
    have h3 : ZMod.stdAddChar (1 : ZMod 2) * ZMod.stdAddChar (1 : ZMod 2) = (1 : ℂ) := by
      rw [← AddChar.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 by decide, AddChar.map_zero_eq_one]
    rcases mul_self_eq_one_iff.1 h3 with h | h
    · exact absurd (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
        (by decide)
    · exact h
  rw [h1]
  have h3 : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
  rcases h3 g with rfl | rfl
  · rw [toAdd_one, AddChar.map_zero_eq_one]
    simp [signEquiv]
  · rw [toAdd_ofAdd, h2]
    simp [signEquiv]

/-- The heat kernel of `ℤ₂`: `p_s(g) = (1 + e^{-2s} σ_g)/2`. -/
theorem weight_cyclicWeight_two (s : ℝ) (g : Multiplicative (ZMod 2)) :
    ClassHeat.weight (ClassHeat.laplace (cyclicWeight 2)) s g =
      (1 + Real.exp (-(2 * s)) * (((signEquiv g : ℤˣ) : ℤ) : ℝ)) / 2 := by
  set c := ClassHeat.laplace (cyclicWeight 2) with hc
  have hreal := ClassHeat.isReal_laplace (isLaplaceWeight_cyclicWeight 2)
  have huniv : (univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by decide
  have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
  have hsum : ∀ f : Multiplicative (ZMod 2) → ℝ, ∑ g, f g = f 1 + f (Multiplicative.ofAdd 1) :=
    fun f ↦ by rw [huniv, sum_pair hne]
  have w0 : cyclicWeight 2 1 = 0 := by
    unfold cyclicWeight
    exact ite_eq_right (by decide)
  have w1 : cyclicWeight 2 (Multiplicative.ofAdd 1) = 1 := by
    unfold cyclicWeight
    exact ite_eq_left (by decide)
  have c0 : c 1 = 1 := by rw [hc, ClassHeat.laplace, ite_eq_left rfl, hsum, w0, w1]; norm_num
  have c1 : c (Multiplicative.ofAdd 1) = -1 := by
    rw [hc, ClassHeat.laplace, ite_eq_right hne.symm, w1]; norm_num
  -- the sum and the difference
  have h1 := ClassHeat.sum_weight hreal (s := s)
  rw [hsum] at h1
  set v : Multiplicative (ZMod 2) → ℝ := fun g ↦ (((signEquiv g : ℤˣ) : ℤ) : ℝ) with hv
  have v0 : v 1 = 1 := by simp [hv, signEquiv]
  have v1 : v (Multiplicative.ofAdd 1) = -1 := by simp [hv, signEquiv]
  set A : Matrix (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ℝ :=
    -(s • ClassHeat.conv c) with hA
  have hB : (A + (2 * s) • 1) *ᵥ v = 0 := by
    funext x
    have hx : x = 1 ∨ x = Multiplicative.ofAdd 1 := by revert x; decide
    simp only [mulVec, dotProduct, hsum, Matrix.add_apply, Matrix.smul_apply, v0, v1,
      Pi.zero_apply, hA, ClassHeat.neg_smul_conv_apply, smul_eq_mul]
    rcases hx with rfl | rfl
    · rw [Matrix.one_apply_eq, Matrix.one_apply_ne hne,
        show (1 : Multiplicative (ZMod 2)) * 1⁻¹ = 1 by decide,
        show (1 : Multiplicative (ZMod 2)) * (Multiplicative.ofAdd 1)⁻¹ = Multiplicative.ofAdd 1 by
          decide, c0, c1]
      ring
    · rw [Matrix.one_apply_eq, Matrix.one_apply_ne hne.symm,
        show Multiplicative.ofAdd (1 : ZMod 2) * 1⁻¹ = Multiplicative.ofAdd 1 by decide,
        show Multiplicative.ofAdd (1 : ZMod 2) * (Multiplicative.ofAdd 1)⁻¹ = 1 by decide, c0, c1]
      ring
  have h2 : NormedSpace.exp A = Real.exp (-(2 * s)) • NormedSpace.exp (A + (2 * s) • 1) := by
    have h3 : A = (-(2 * s)) • (1 : Matrix (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ℝ) +
        (A + (2 * s) • 1) := by module
    have h4 : NormedSpace.exp ((-(2 * s)) •
        (1 : Matrix (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ℝ)) =
          Real.exp (-(2 * s)) • 1 := by
      have h5 : ∀ r : ℝ, r • (1 : Matrix (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ℝ) =
          diagonal fun _ ↦ r := fun r ↦ by rw [smul_one_eq_diagonal]
      rw [h5, h5, Matrix.exp_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    conv_lhs => rw [h3]
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), h4, smul_mul_assoc,
      one_mul]
  have h3 := congrFun (ClassHeat.exp_mulVec_of_mulVec_eq_zero _ hB) 1
  have h4 : ClassHeat.weight c s 1 - ClassHeat.weight c s (Multiplicative.ofAdd 1) =
      Real.exp (-(2 * s)) := by
    have h5 : (NormedSpace.exp A *ᵥ v) 1 = Real.exp (-(2 * s)) := by
      rw [h2, smul_mulVec, Pi.smul_apply, h3, v0, smul_eq_mul, mul_one]
    simp only [mulVec, dotProduct, hsum, v0, v1, hA, ClassHeat.exp_apply_eq] at h5
    rw [show (1 : Multiplicative (ZMod 2)) * 1⁻¹ = 1 by decide,
      show (1 : Multiplicative (ZMod 2)) * (Multiplicative.ofAdd 1)⁻¹ = Multiplicative.ofAdd 1 by
        decide] at h5
    linarith
  have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
  change _ = (1 + Real.exp (-(2 * s)) * v g) / 2
  rcases hg with rfl | rfl
  · rw [v0]; linarith
  · rw [v1]; linarith

theorem loop_cyclicWeight_two (s : ℝ) (x y : Multiplicative (ZMod 2)) :
    ClassHeat.loop (ClassHeat.laplace (cyclicWeight 2)) s x y =
      1 + Real.exp (-(2 * s)) *
        ((((signEquiv x : ℤˣ) : ℤ) : ℝ) * (((signEquiv y : ℤˣ) : ℤ) : ℝ)) := by
  have h1 : ∀ u, x * u * y⁻¹ * u⁻¹ = x * y := by revert x y; decide
  rw [ClassHeat.loop]
  simp only [h1, weight_cyclicWeight_two, signEquiv_mul]
  rw [sum_const, card_univ, show Fintype.card (Multiplicative (ZMod 2)) = 2 by decide]
  push_cast
  ring

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {a β₀ : ℝ} {x y : V} {J₀ J : Type*} [Fintype J₀] [Fintype J]
  {φ₀ : J₀ → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (Multiplicative (ZMod 2) →₀ ℂ))}
  {φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
    (⨂[ℂ] _ : E, (Multiplicative (ZMod 2) →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ}

omit [Fintype V] [DecidableEq E] in
/-- The weight of the Polyakov loops is that of the Ising model with `tanh K = e^{-2 s}`. -/
theorem loopWeight_eq (s : ℝ) (g : V → Multiplicative (ZMod 2)) :
    loopWeight Λ (ClassHeat.laplace (cyclicWeight 2)) s g =
      Ising.weight Λ.src Λ.dst (fun _ ↦ Real.exp (-(2 * s))) fun v ↦ signEquiv (g v) :=
  prod_congr rfl fun e _ ↦ by
    rw [loop_cyclicWeight_two]
    exact congrArg (fun r ↦ 1 + Real.exp (-(2 * s)) * r)
      (Ising.bond_apply Λ.src Λ.dst e fun v ↦ signEquiv (g v)).symm

/-- **Two static charges of the `ℤ₂` theory are two spins of the Ising model**:
`Z_{xy} = ⟨σ_x σ_y⟩ Z` and `Z > 0`, `tanh K = e^{-2 a/T}`, on every finite lattice. -/
theorem IsPairEnergies.sum_exp_eq_mean (hβ : 0 ≤ β₀ * a) (hxy : x ≠ y)
    (h₀ : IsPureEnergies Λ (cyclicCharge 2) (ClassHeat.laplace (cyclicWeight 2)) a φ₀ ω₀)
    (h : IsPairEnergies Λ (cyclicCharge 2) (ClassHeat.laplace (cyclicWeight 2)) a x y φ ω) :
    0 < ∑ i, Real.exp (-(β₀ * ω₀ i)) ∧ ∑ j, Real.exp (-(β₀ * ω j)) =
      Ising.mean Λ.src Λ.dst (fun _ ↦ Real.exp (-(2 * (β₀ * a))))
        (fun σ ↦ Ising.spin {x} σ * Ising.spin {y} σ) * ∑ i, Real.exp (-(β₀ * ω₀ i)) := by
  have hreal := ClassHeat.isReal_laplace (isLaplaceWeight_cyclicWeight 2)
  set t : E → ℝ := fun _ ↦ Real.exp (-(2 * (β₀ * a))) with ht
  have ht0 : ∀ e, 0 ≤ t e := fun e ↦ (Real.exp_pos _).le
  have ht1 : ∀ e, t e ≤ 1 := fun e ↦ Real.exp_le_one_iff.2 (by linarith)
  set q : ℝ := (Fintype.card (V → Multiplicative (ZMod 2)) : ℝ)⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  set ι : (V → Multiplicative (ZMod 2)) ≃ (V → ℤˣ) := Equiv.piCongrRight fun _ ↦ signEquiv with hι
  have h1 := h₀.sum_exp hreal (β₀ := β₀)
  simp only [loopWeight_eq] at h1
  have e1 : ∑ g : V → Multiplicative (ZMod 2),
      Ising.weight Λ.src Λ.dst t (fun v ↦ signEquiv (g v)) =
        ∑ σ, Ising.weight Λ.src Λ.dst t σ := Equiv.sum_comp ι _
  rw [e1] at h1
  have hZ := Ising.sum_weight_pos (src := Λ.src) (dst := Λ.dst) ht0 ht1
  have h2 := h.sum_exp hreal (cyclicCharge_mem_unitaryGroup 2) hxy (β₀ := β₀)
  have h3 : ∑ j, Real.exp (-(β₀ * ω j)) =
      q * ∑ σ, Ising.spin {x} σ * Ising.spin {y} σ * Ising.weight Λ.src Λ.dst t σ := by
    apply Complex.ofReal_injective
    rw [h2, ← Equiv.sum_comp ι]
    push_cast
    congr 1
    · rw [hq]; push_cast; rfl
    refine sum_congr rfl fun g _ ↦ ?_
    rw [trace_cyclicCharge, trace_cyclicCharge, loopWeight_eq]
    simp only [Ising.spin, prod_singleton, Complex.star_def, map_intCast]
    push_cast
    rfl
  refine ⟨by rw [h1]; exact mul_pos hq0 hZ, ?_⟩
  rw [h3, h1, Ising.mean_eq, div_mul_eq_mul_div, eq_div_iff hZ.ne']
  ring

/-! ### The critical temperature -/

section Critical

/-- The correlation of two spins of the Ising model on the torus, `tanh K = t`. -/
def torusCorrelation (d L : ℕ) [NeZero L] (t : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  Ising.mean (hypercubicTorus L d).src (hypercubicTorus L d).dst (fun _ ↦ t)
    fun σ ↦ Ising.spin {x} σ * Ising.spin {y} σ

/-- **The free energy of two static charges grows at least linearly** in their distance, uniformly
in the size of the torus: `Z_{xy} ≤ C e^{-σ |x-y|} Z` for some `C, σ > 0`, every `L` and all
`x ≠ y`, for the `ℤ₂` theory `H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)` at the temperature
`T`. -/
def IsConfining (d : ℕ) (a β T : ℝ) : Prop :=
  ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ (L : ℕ) [NeZero L] {x y : Fin d → ZMod L}, x ≠ y →
    ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
      {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (Multiplicative (ZMod 2) →₀ ℂ))}
      {φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (Multiplicative (ZMod 2) →₀ ℂ))}
      {ω₀ : J₀ → ℝ} {ω : J → ℝ},
      IsTorusEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀ →
      IsTorusPairEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω →
        ∑ j, Real.exp (-(T⁻¹ * ω j)) ≤ C * Real.exp (-(σ * YangMills.latticeDist y x)) *
          ∑ i, Real.exp (-(T⁻¹ * ω₀ i))

/-- Exponential decay of the correlations of the Ising model, uniformly in the size of the torus. -/
def Decays (d : ℕ) (t : ℝ) : Prop :=
  ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ (L : ℕ) [NeZero L] {x y : Fin d → ZMod L}, x ≠ y →
    torusCorrelation d L t x y ≤ C * Real.exp (-(σ * YangMills.latticeDist y x))

theorem torusCorrelation_mono {d L : ℕ} [NeZero L] {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t')
    (ht' : t' < 1) (x y : Fin d → ZMod L) :
    torusCorrelation d L t x y ≤ torusCorrelation d L t' x y :=
  Ising.mean_mono (fun _ ↦ ht) (fun _ ↦ htt) (fun _ ↦ ht')
    ((Ising.isPositive_spin _).mul (Ising.isPositive_spin _))

theorem Decays.mono {d : ℕ} {t t' : ℝ} (h : Decays d t') (ht : 0 ≤ t) (htt : t ≤ t')
    (ht' : t' < 1) : Decays d t := by
  obtain ⟨C, σ, hC, hσ, h⟩ := h
  exact ⟨C, σ, hC, hσ, fun L _ x y hxy ↦
    (torusCorrelation_mono ht htt ht' x y).trans (h L hxy)⟩

/-- Without the magnetic term the energies are those of the electric Hamiltonian. -/
theorem isTorusEnergies_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*}
    [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {w : G → ℝ} {d L : ℕ} [NeZero L] {a : ℝ}
    {J : Type*} {φ : J → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω : J → ℝ} :
    IsTorusEnergies L d D w a 0 φ ω ↔
      IsPureEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a φ ω := by
  rw [IsTorusEnergies, ksHamiltonian, Complex.ofReal_zero, zero_smul, add_zero]

theorem isTorusPairEnergies_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*}
    [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {w : G → ℝ} {d L : ℕ} [NeZero L] {a : ℝ}
    {x y : Fin d → ZMod L} {J : Type*}
    {φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index n → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω : J → ℝ} :
    IsTorusPairEnergies L d D w a 0 x y φ ω ↔
      IsPairEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a x y φ ω := by
  rw [IsTorusPairEnergies, ksHamiltonian, Complex.ofReal_zero, zero_smul, add_zero]

/-- Eigenbases of the two spaces exist. -/
theorem exists_energies_two (d L : ℕ) [NeZero L] (a : ℝ) (x y : Fin d → ZMod L) :
    ∃ (J₀ J : Type) (_ : Fintype J₀) (_ : Fintype J)
      (φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (Multiplicative (ZMod 2) →₀ ℂ)))
      (φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (Multiplicative (ZMod 2) →₀ ℂ)))
      (ω₀ : J₀ → ℝ) (ω : J → ℝ),
      IsPureEnergies (hypercubicTorus L d) (cyclicCharge 2)
        (ClassHeat.laplace (cyclicWeight 2)) a φ₀ ω₀ ∧
      IsPairEnergies (hypercubicTorus L d) (cyclicCharge 2)
        (ClassHeat.laplace (cyclicWeight 2)) a x y φ ω := by
  have hreal := ClassHeat.isReal_laplace (isLaplaceWeight_cyclicWeight 2)
  obtain ⟨J₀, φ₀, ω₀, h₀⟩ := exists_isFixedEigenbasis_electric
    (Λ := hypercubicTorus L d)
    (matter := YangMills.noMatter (Fin d → ZMod L) (cyclicCharge 2))
    (bM := YangMills.noMatterBasis (Fin d → ZMod L)) hreal a fun _ _ _ _ ↦ rfl
  obtain ⟨J, φ, ω, h⟩ := exists_isFixedEigenbasis_electric
    (Λ := hypercubicTorus L d) (matter := YangMills.quarkPair (cyclicCharge 2) x y)
    (bM := fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index Unit)) hreal a
    fun v g ↦ YangMills.basisInner_static_charge (fun g ↦
      YangMills.staticColour_hom_mem_unitaryGroup (cyclicCharge_mem_unitaryGroup 2) g _) g
  exact ⟨J₀, J, inferInstance, inferInstance, φ₀, φ, ω₀, ω, h₀, h⟩

/-- Confinement is the decay of the correlations of the Ising model with `tanh K = e^{-2a/T}`. -/
theorem isConfining_iff {d : ℕ} {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    IsConfining d a 0 T ↔ Decays d (Real.exp (-(2 * (T⁻¹ * a)))) := by
  have hs : 0 ≤ T⁻¹ * a := by positivity
  constructor
  · rintro ⟨C, σ, hC, hσ, h⟩
    refine ⟨C, σ, hC, hσ, fun L _ x y hxy ↦ ?_⟩
    obtain ⟨J₀, J, _, _, φ₀, φ, ω₀, ω, h₀, h₁⟩ := exists_energies_two d L a x y
    obtain ⟨hZ, h2⟩ := IsPairEnergies.sum_exp_eq_mean hs hxy h₀ h₁
    have h3 := h L hxy (isTorusEnergies_zero.2 h₀) (isTorusPairEnergies_zero.2 h₁)
    rw [h2] at h3
    exact le_of_mul_le_mul_right h3 hZ
  · rintro ⟨C, σ, hC, hσ, h⟩
    refine ⟨C, σ, hC, hσ, fun L _ x y hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ h₁ ↦ ?_⟩
    obtain ⟨hZ, h2⟩ := IsPairEnergies.sum_exp_eq_mean hs hxy (isTorusEnergies_zero.1 h₀)
      (isTorusPairEnergies_zero.1 h₁)
    rw [h2]
    exact mul_le_mul_of_nonneg_right (h L hxy) hZ.le

/-- The bounds of `LGT.GroupElement.exists_transition_zmod` for the Ising model. -/
theorem exists_correlation_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ γ C s₀ : ℝ, 0 < γ ∧ 0 < C ∧ 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ (s : ℝ) (_ : 0 < s) (L : ℕ) [NeZero L]
      {x y : Fin d → ZMod L}, x ≠ y →
      (C * Real.exp (-(s * γ)) ≤ 1 → torusCorrelation d L (Real.exp (-(2 * s))) x y ≤
        4 * (C * Real.exp (-(s * γ))) ^ YangMills.latticeDist y x) ∧
      (s ≤ s₀ → L₀ ≤ L → 4 ∣ L → 1 / 2 ≤ torusCorrelation d L (Real.exp (-(2 * s))) x y) := by
  obtain ⟨γ, C, s₀, hγ, hC, hs₀, L₀, h⟩ := exists_transition_zmod 2 le_rfl hd
  refine ⟨γ, C, s₀, hγ, hC, hs₀, L₀, ?_⟩
  intro s hs L _ x y hxy
  obtain ⟨J₀, J, _, _, φ₀, φ, ω₀, ω, h₀, h₁⟩ := exists_energies_two d L 1 x y
  obtain ⟨hZ, h2⟩ := IsPairEnergies.sum_exp_eq_mean (β₀ := s) (by linarith) hxy h₀ h₁
  obtain ⟨h3, h4⟩ := h L one_pos hs hxy h₀ h₁
  rw [mul_one] at h2 h3 h4
  rw [h2] at h3 h4
  simp only [Fintype.card_unit, Nat.cast_one, one_pow, mul_one] at h3 h4
  exact ⟨fun h5 ↦ le_of_mul_le_mul_right (h3 h5) hZ,
    fun h5 h6 h7 ↦ le_of_mul_le_mul_right (h4 h5 h6 h7) hZ⟩

/-- At a low temperature the correlations decay, and at a high temperature they do not. -/
theorem exists_decays_two {d : ℕ} (hd : 2 ≤ d) :
    (∃ s : ℝ, 0 < s ∧ Decays d (Real.exp (-(2 * s)))) ∧
      ∃ s : ℝ, 0 < s ∧ ¬ Decays d (Real.exp (-(2 * s))) := by
  obtain ⟨γ, C, s₀, hγ, hC, hs₀, L₀, hcorr⟩ := exists_correlation_bounds hd
  constructor
  · -- low temperature
    set s : ℝ := (Real.log C + 1) / γ ⊔ 1 with hs
    have hs0 : 0 < s := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h1 : C * Real.exp (-(s * γ)) ≤ Real.exp (-1) := by
      have h2 : Real.log C + 1 ≤ s * γ := (div_le_iff₀ hγ).1 (le_max_left _ _)
      rw [← Real.exp_log hC, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    refine ⟨s, hs0, 4, 1, by norm_num, one_pos, fun L _ x y hxy ↦ ?_⟩
    refine ((hcorr s hs0 L hxy).1 (h1.trans (Real.exp_le_one_iff.2 (by norm_num)))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  · -- high temperature
    refine ⟨s₀, hs₀, ?_⟩
    rintro ⟨C', σ, hC', hσ, h'⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C' / σ)
    set m : ℕ := N + L₀ + 1 with hm
    have : NeZero (4 * m) := ⟨by omega⟩
    set i₀ : Fin d := ⟨0, by omega⟩ with hi₀
    set x : Fin d → ZMod (4 * m) := Pi.single i₀ (m : ZMod (4 * m)) with hx
    have hmin : ((m : ZMod (4 * m))).valMinAbs = m := ZMod.valMinAbs_natCast_of_le_half (by omega)
    have hdist : YangMills.latticeDist 0 x = m := by
      rw [YangMills.latticeDist, sum_eq_single i₀]
      · simp only [torusDist, hx, Pi.single_eq_same, Pi.zero_apply, sub_zero, hmin,
          Int.natAbs_natCast]
      · intro i _ hi
        simp [torusDist, hx, Pi.single_eq_of_ne hi]
      · exact fun h ↦ (h (mem_univ _)).elim
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, YangMills.latticeDist_self] at hdist
      omega
    have h1 := (hcorr s₀ hs₀ (4 * m) hx0).2 le_rfl (by omega) ⟨m, rfl⟩
    have h2 := h1.trans (h' (4 * m) hx0)
    rw [hdist] at h2
    have h3 : 2 * C' < σ * m := by
      rw [div_lt_iff₀ hσ] at hN
      have h4 : (N : ℝ) ≤ m := by exact_mod_cast (by omega : N ≤ m)
      nlinarith
    have h4 := Real.add_one_le_exp (σ * m)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h2
    linarith

/-- **The temperatures with linear confinement form an interval.** For the `ℤ₂` gauge theory on the
tori `(ℤ/L)^d`, `d ≥ 2`, with the electric energy `H = a Σ_e (1 - Θ_e)`, there is a number
`r > 0`, dependent on `d` only, such that with `T_c = r a`

* for `0 < T < T_c` the free energy of two static charges grows at least linearly in their
  distance, uniformly in `L`;
* for `T > T_c` it does not. -/
theorem exists_criticalTemperature {d : ℕ} (hd : 2 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a T : ℝ}, 0 < a → 0 < T →
      (T < r * a → IsConfining d a 0 T) ∧ (r * a < T → ¬ IsConfining d a 0 T) := by
  obtain ⟨⟨s₁, hs₁, h1⟩, s₂, hs₂, h2⟩ := exists_decays_two hd
  set A : Set ℝ := {s | 0 < s ∧ Decays d (Real.exp (-(2 * s)))} with hA
  have hlt : ∀ s, 0 < s → Real.exp (-(2 * s)) < 1 := fun s hs ↦
    Real.exp_lt_one_iff.2 (by linarith)
  have hup : ∀ s ∈ A, ∀ s', s ≤ s' → s' ∈ A := fun s hs s' hss ↦
    ⟨hs.1.trans_le hss, hs.2.mono (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
      (hlt s hs.1)⟩
  have hlow : ∀ s ∈ A, s₂ ≤ s := fun s hs ↦ by
    by_contra! h
    exact h2 (hup s hs s₂ h.le).2
  have hbdd : BddBelow A := ⟨s₂, hlow⟩
  have hne : A.Nonempty := ⟨s₁, hs₁, h1⟩
  set c := sInf A with hc
  have hc0 : 0 < c := hs₂.trans_le (le_csInf hne hlow)
  refine ⟨c⁻¹, inv_pos.2 hc0, fun {a T} ha hT ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [isConfining_iff ha hT]
    have h3 : c < T⁻¹ * a := by
      rw [inv_mul_eq_div, lt_div_iff₀ hc0] at h
      rw [inv_mul_eq_div, lt_div_iff₀ hT]
      linarith
    obtain ⟨s, hs, hsc⟩ := exists_lt_of_csInf_lt hne h3
    exact (hup s hs _ hsc.le).2
  · rw [isConfining_iff ha hT]
    have h3 : T⁻¹ * a < c := by
      rw [inv_mul_eq_div, div_lt_iff₀ hc0] at h
      rw [inv_mul_eq_div, div_lt_iff₀ hT]
      linarith
    exact fun h4 ↦ (csInf_le hbdd (⟨by positivity, h4⟩ : T⁻¹ * a ∈ A)).not_gt h3

end Critical

end GroupElement

end LGT

end
