/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TwoFieldHamiltonian

/-!
# The lowest energy for a finite group of large order, on any lattice

Let `G` be a finite group with `q` elements, abelian or not, on a finite graph with the vertices
`V`, the links `E` and the plaquettes `P`, where every plaquette has the same number of links and
every link is in the same number of plaquettes (`LGT.GroupElement.HasUniformSides`), and

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`, `a, b, J, h ≥ 0`

(`LGT.GroupElement.twoFieldHamiltonian`).

* `LGT.GroupElement.fluxMean`, `LGT.GroupElement.vortexMean`, `LGT.GroupElement.chargeMean`,
  `LGT.GroupElement.fieldMean`: the densities `x, y, z, w ∈ [0, 1]` of the excitations of the four
  terms in a state. **`x + y`, `x + w`, `z + w` are at least `1 - 1/√q`.**
* `LGT.GroupElement.exists_lowest_twoField`: **the lowest energy is between `(1 - 1/√q) m` and
  `m`**, `m = min (a |E| + h |E|) (min (b |P| + h |E|) (a |E| + J |V|))`.
* `LGT.GroupElement.exists_lowest_pure`: without the last two terms and on the gauge-invariant
  states the lowest energy is between `(1 - 1/√q) m` and `m`, `m = min (a |E|) (b |P|)`, and the
  lower bound holds for every eigenvector.
* `LGT.GroupElement.IsPhysicalGround.pure_regimes`: **a crossover that is sharp for
  large `q`**: in every gauge-invariant ground state nearly all plaquettes have trivial holonomy for
  `a |E| < b |P|`, and nearly all links have no flux for `a |E| > b |P|`.
* `LGT.GroupElement.IsLowestTwoField.regimes`: the three regimes with matter.

*Proof.* A link in a plaquette determines its holonomy, so the two projections are nearly
orthogonal, and the same holds for the other two pairs. The inequalities for the densities follow
by taking means, and then the energy is bounded by a linear problem with three conditions
(`LGT.le_chain`). Three simple states give the upper bound.

The square and the hypercubic torus are in `LGTLean/Examples/LargeGroupCrossover.lean`,
`LGTLean/Examples/LargeGroupTwoFields.lean` and `LGTLean/Examples/LargeGroupDimensions.lean`.
-/

open Finset
open scoped InnerProductSpace


noncomputable section

namespace LGT.GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] (Λ : Lattice V E)
  (plaq : P → Σ x : V, Λ.Path x x)

/-! ### The lattice -/

variable {Λ} (G) in
/-- **Uniform plaquettes**: `S p` are links of the plaquette `p`, each of which determines its
holonomy, `r` for every plaquette, and every link is in `S p` for `k` plaquettes `p`. -/
structure HasUniformSides (S : P → Finset E) (r k : ℕ) : Prop where
  unique : ∀ p, ∀ e ∈ S p, ∀ (g : E → G) (h h' : G),
    (plaq p).2.holonomy (Function.update g e h) = 1 →
      (plaq p).2.holonomy (Function.update g e h') = 1 → h = h'
  card_side : ∀ p, #(S p) = r
  card_around : ∀ e, #{p | e ∈ S p} = k
  pos : 0 < r

/-- **Uniform vertices**: no link is a loop, and `δ > 0` links begin at every vertex. -/
structure HasUniformLinks (δ : ℕ) : Prop where
  src_ne_dst : ∀ e, Λ.src e ≠ Λ.dst e
  card_out : ∀ v, #{e | Λ.src e = v} = δ
  pos : 0 < δ

variable {Λ plaq}

theorem HasUniformSides.sum_sum {S : P → Finset E} {r k : ℕ} (H : HasUniformSides G plaq S r k)
    (A : P → ℝ) (B : E → ℝ) : ∑ p, ∑ e ∈ S p, (A p + B e) = r * ∑ p, A p + k * ∑ e, B e := by
  simp only [sum_add_distrib, sum_const, H.card_side, nsmul_eq_mul]
  rw [← mul_sum]
  congr 1
  have h1 : ∀ p, ∑ e ∈ S p, B e = ∑ e, if e ∈ S p then B e else 0 := fun p ↦ by
    rw [sum_ite_mem, univ_inter]
  simp only [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← sum_filter, sum_const, H.card_around, nsmul_eq_mul]

theorem HasUniformSides.card_eq {S : P → Finset E} {r k : ℕ} (H : HasUniformSides G plaq S r k) :
    (r * Fintype.card P : ℝ) = k * Fintype.card E := by
  have h1 := H.sum_sum (fun _ ↦ 1) fun _ ↦ 0
  have h2 := H.sum_sum (fun _ ↦ 0) fun _ ↦ 1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  linarith

theorem HasUniformLinks.sum_src {δ : ℕ} (H : HasUniformLinks Λ δ) (A : V → ℝ) :
    ∑ e, A (Λ.src e) = δ * ∑ v, A v := by
  rw [← sum_fiberwise univ Λ.src, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_congr rfl fun e he ↦ by rw [(mem_filter.1 he).2], sum_const, H.card_out, nsmul_eq_mul]

/-! ### The mean densities -/

variable (Λ plaq)

/-- The mean density of the links with flux, `Σ_e ⟨1 - P_e⟩ / |E|`. -/
def fluxMean (f : EuclideanSpace ℂ (E → G)) : ℝ := fluxForm f / (Fintype.card E * ‖f‖ ^ 2)

/-- The mean density of the plaquettes with nontrivial holonomy, `Σ_p ⟨1 - Q_p⟩ / |P|`. -/
def vortexMean (f : EuclideanSpace ℂ (E → G)) : ℝ :=
  vortexForm Λ plaq f / (Fintype.card P * ‖f‖ ^ 2)

/-- The mean density of the charges, `Σ_v ⟨1 - R_v⟩ / |V|`. -/
def chargeMean (f : EuclideanSpace ℂ (E → G)) : ℝ := chargeForm Λ f / (Fintype.card V * ‖f‖ ^ 2)

/-- The mean density of the links with a value other than one, `Σ_e ⟨1 - P'_e⟩ / |E|`. -/
def fieldMean (f : EuclideanSpace ℂ (E → G)) : ℝ := fieldForm f / (Fintype.card E * ‖f‖ ^ 2)

variable {Λ plaq} {f : EuclideanSpace ℂ (E → G)}

/-- A mean of `1 - x i / N`. -/
theorem sum_sub_div {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) {N : ℝ} (hN : N ≠ 0) :
    (∑ i, (N - x i)) / (Fintype.card ι * N) = 1 - (∑ i, x i) / (Fintype.card ι * N) := by
  have h : (Fintype.card ι : ℝ) * N ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hN
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_div, div_self h]

theorem means_mem (f : EuclideanSpace ℂ (E → G)) :
    (0 ≤ fluxMean f ∧ fluxMean f ≤ 1) ∧ (0 ≤ vortexMean Λ plaq f ∧ vortexMean Λ plaq f ≤ 1) ∧
      (0 ≤ chargeMean Λ f ∧ chargeMean Λ f ≤ 1) ∧ 0 ≤ fieldMean f ∧ fieldMean f ≤ 1 := by
  have h1 := fluxForm_mem f
  have h2 := vortexForm_mem Λ plaq f
  have h3 := chargeForm_mem Λ f
  have h4 := fieldForm_mem f
  exact ⟨⟨div_nonneg h1.1 (by positivity), div_le_one_of_le₀ h1.2 (by positivity)⟩,
    ⟨div_nonneg h2.1 (by positivity), div_le_one_of_le₀ h2.2 (by positivity)⟩,
    ⟨div_nonneg h3.1 (by positivity), div_le_one_of_le₀ h3.2 (by positivity)⟩,
    div_nonneg h4.1 (by positivity), div_le_one_of_le₀ h4.2 (by positivity)⟩

/-- A count times its mean. -/
theorem card_mul_div {ι : Type*} [Fintype ι] {F N : ℝ} (hN : 0 < N)
    (hF : 0 ≤ F ∧ F ≤ Fintype.card ι * N) :
    F = Fintype.card ι * (F / (Fintype.card ι * N)) * N := by
  by_cases h : (Fintype.card ι : ℝ) = 0
  · rw [h, zero_mul] at hF
    rw [h, le_antisymm hF.2 hF.1]
    simp
  · field_simp

/-- **The energy as a function of the densities.** -/
theorem energy_eq_means (a b J h : ℝ) (hf : f ≠ 0) :
    a * fluxForm f + b * vortexForm Λ plaq f + (J * chargeForm Λ f + h * fieldForm f) =
      (a * Fintype.card E * fluxMean f + b * Fintype.card P * vortexMean Λ plaq f +
        (J * Fintype.card V * chargeMean Λ f + h * Fintype.card E * fieldMean f)) * ‖f‖ ^ 2 := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  conv_lhs => rw [card_mul_div hn (fluxForm_mem f), card_mul_div hn (vortexForm_mem Λ plaq f),
    card_mul_div hn (chargeForm_mem Λ f), card_mul_div hn (fieldForm_mem f)]
  rw [fluxMean, vortexMean, chargeMean, fieldMean]
  ring

/-! ### The inequalities for the densities -/

/-- **Trivial holonomy of the plaquettes and zero flux of the links are nearly exclusive.** -/
theorem HasUniformSides.le_flux_add_vortex [Nonempty P] {S : P → Finset E} {r k : ℕ}
    (H : HasUniformSides G plaq S r k) (hf : f ≠ 0) :
    1 - 1 / √(Fintype.card G) ≤ fluxMean f + vortexMean Λ plaq f := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 H.pos
  have hP : (0 : ℝ) < Fintype.card P := Nat.cast_pos.2 Fintype.card_pos
  have hkE : (0 : ℝ) < k * Fintype.card E := by rw [← H.card_eq]; positivity
  have hk : (0 : ℝ) < k := (pos_iff_pos_of_mul_pos hkE).2 (pos_of_mul_pos_right hkE
    (Nat.cast_nonneg _))
  have hE : (0 : ℝ) < Fintype.card E := pos_of_mul_pos_right hkE hk.le
  have : Nonempty E := Fintype.card_pos_iff.1 (by exact_mod_cast hE)
  have h1 := sum_le_sum fun p (_ : p ∈ (univ : Finset P)) ↦ sum_le_sum fun e he ↦
    norm_sq_add_norm_sq_le (isSymmetric_flatPart (G := G) Λ (plaq p).2)
      (flatPart_flatPart (G := G) Λ (plaq p).2) (isSymmetric_linkAverage (G := G) e)
      (linkAverage_linkAverage (G := G) e) hq
      (norm_sq_linkAverage_flatPart_le (G := G) Λ (plaq p).2 e (H.unique p e he)) f
  rw [H.sum_sum] at h1
  simp only [sum_const, H.card_side, card_univ, nsmul_eq_mul] at h1
  rw [fluxMean, vortexMean, fluxForm, vortexForm, sum_sub_div _ hn.ne', sum_sub_div _ hn.ne']
  revert h1
  generalize ∑ p, ‖flatPart Λ (plaq p).2 f‖ ^ 2 = A
  generalize ∑ e, ‖linkAverage e f‖ ^ 2 = B
  intro h1
  have h2 : B / (Fintype.card E * ‖f‖ ^ 2) + A / (Fintype.card P * ‖f‖ ^ 2) =
      (r * A + k * B) / (r * Fintype.card P * ‖f‖ ^ 2) := by
    rw [add_div, add_comm]
    congr 1
    · rw [mul_assoc, mul_div_mul_left _ _ hr.ne']
    · rw [H.card_eq, mul_assoc, mul_div_mul_left _ _ hk.ne']
  have h3 : (r * A + k * B) / (r * Fintype.card P * ‖f‖ ^ 2) ≤ 1 + 1 / √(Fintype.card G) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Zero flux and the value one of the links are nearly exclusive.** -/
theorem le_flux_add_field [Nonempty E] (hf : f ≠ 0) :
    1 - 1 / √(Fintype.card G) ≤ fluxMean f + fieldMean f := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hE : (0 : ℝ) < Fintype.card E := Nat.cast_pos.2 Fintype.card_pos
  have h1 := sum_le_sum fun e (_ : e ∈ (univ : Finset E)) ↦
    norm_sq_add_norm_sq_le (isSymmetric_unitPart (G := G) e) (unitPart_unitPart e)
      (isSymmetric_linkAverage e) (linkAverage_linkAverage e) hq
      (norm_sq_linkAverage_unitPart_le e) f
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
  rw [fluxMean, fieldMean, fluxForm, fieldForm, sum_sub_div _ hn.ne', sum_sub_div _ hn.ne']
  have h2 : (∑ e, ‖linkAverage e f‖ ^ 2) / (Fintype.card E * ‖f‖ ^ 2) +
      (∑ e, ‖unitPart e f‖ ^ 2) / (Fintype.card E * ‖f‖ ^ 2) ≤ 1 + 1 / √(Fintype.card G) := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **No charge and the value one of the links are nearly exclusive.** -/
theorem HasUniformLinks.le_charge_add_field [Nonempty V] {δ : ℕ} (H : HasUniformLinks Λ δ)
    (hf : f ≠ 0) : 1 - 1 / √(Fintype.card G) ≤ chargeMean Λ f + fieldMean f := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hδ : (0 : ℝ) < δ := Nat.cast_pos.2 H.pos
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hcard : (Fintype.card E : ℝ) = δ * Fintype.card V := by
    have := H.sum_src fun _ ↦ 1
    simpa using this
  have hE : (0 : ℝ) < Fintype.card E := by rw [hcard]; positivity
  have : Nonempty E := Fintype.card_pos_iff.1 (by exact_mod_cast hE)
  have h1 := sum_le_sum fun e (_ : e ∈ (univ : Finset E)) ↦
    norm_sq_add_norm_sq_le (isSymmetric_unitPart (G := G) e) (unitPart_unitPart e)
      (isSymmetric_vertexAverage Λ (Λ.src e)) (vertexAverage_vertexAverage _ _) hq
      (norm_sq_vertexAverage_unitPart_le Λ (H.src_ne_dst e) (Or.inl rfl)) f
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    H.sum_src fun v ↦ ‖vertexAverage Λ v f‖ ^ 2] at h1
  rw [chargeMean, fieldMean, chargeForm, fieldForm, sum_sub_div _ hn.ne', sum_sub_div _ hn.ne']
  have h2 : (∑ v, ‖vertexAverage Λ v f‖ ^ 2) / (Fintype.card V * ‖f‖ ^ 2) +
      (∑ e, ‖unitPart e f‖ ^ 2) / (Fintype.card E * ‖f‖ ^ 2) ≤ 1 + 1 / √(Fintype.card G) := by
    rw [← mul_div_mul_left _ (Fintype.card V * ‖f‖ ^ 2) hδ.ne', ← mul_assoc (δ : ℝ), ← hcard,
      ← add_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-! ### Three simple states -/

variable (G E) in
/-- The state without flux: the constant function. -/
def noFluxState : EuclideanSpace ℂ (E → G) := WithLp.toLp 2 fun _ ↦ 1

variable (G plaq) in
open scoped Classical in
/-- The state without charges and with trivial holonomy. -/
def flatState : EuclideanSpace ℂ (E → G) := WithLp.toLp 2 fun g ↦ if IsFlat plaq g then 1 else 0

variable (G E) in
/-- The state with the value one on all links. -/
def unitState : EuclideanSpace ℂ (E → G) := WithLp.toLp 2 fun g ↦ if g = 1 then 1 else 0

theorem ne_zero_of_apply_one (h : f 1 = 1) : f ≠ 0 := fun h0 ↦ by simp [h0] at h

theorem noFluxState_ne_zero : noFluxState G E ≠ 0 := ne_zero_of_apply_one rfl

theorem flatState_ne_zero : flatState G plaq ≠ 0 := ne_zero_of_apply_one (ite_eq_left fun p ↦
  Lattice.Path.holonomy_one (plaq p).2)

theorem unitState_ne_zero : unitState G E ≠ 0 := ne_zero_of_apply_one (ite_eq_left rfl)

theorem fluxForm_noFluxState : fluxForm (noFluxState G E) = 0 := sum_eq_zero fun e _ ↦ by
  have h1 : linkAverage e (noFluxState G E) = noFluxState G E := by
    ext g
    rw [linkAverage_apply]
    simp [noFluxState]
  rw [h1, sub_self]

/-- A gauge-invariant function has no charges. -/
theorem chargeForm_eq_zero (h : ∀ k g, f (gaugeAct (Λ := Λ) k g) = f g) : chargeForm Λ f = 0 :=
  sum_eq_zero fun v _ ↦ by
    have h1 : vertexAverage Λ v f = f := by
      ext g
      have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      rw [vertexAverage_apply]
      simp only [h, sum_const, card_univ, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ hq]
    rw [h1, sub_self]

theorem noFluxState_gaugeAct (k : V → G) (g : E → G) :
    noFluxState G E (gaugeAct (Λ := Λ) k g) = noFluxState G E g := rfl

theorem flatState_gaugeAct (k : V → G) (g : E → G) :
    flatState G plaq (gaugeAct (Λ := Λ) k g) = flatState G plaq g := by
  have h1 := isFlat_gaugeAct_iff (Λ := Λ) plaq k g
  by_cases h : IsFlat plaq g
  · exact (ite_eq_left (h1.2 h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right fun h2 ↦ h (h1.1 h2)).trans (ite_eq_right h).symm

theorem vortexForm_flatState : vortexForm Λ plaq (flatState G plaq) = 0 := sum_eq_zero fun p _ ↦ by
  have h1 : flatPart Λ (plaq p).2 (flatState G plaq) = flatState G plaq := by
    ext g
    rw [flatPart_apply]
    split_ifs with h2
    · rfl
    · exact (ite_eq_right fun h3 ↦ h2 (h3 p)).symm
  rw [h1, sub_self]

theorem vortexForm_unitState : vortexForm Λ plaq (unitState G E) = 0 := sum_eq_zero fun p _ ↦ by
  have h1 : flatPart Λ (plaq p).2 (unitState G E) = unitState G E := by
    ext g
    rw [flatPart_apply]
    split_ifs with h2
    · rfl
    · refine (ite_eq_right fun h3 ↦ h2 ?_).symm
      rw [h3]
      exact Lattice.Path.holonomy_one _
  rw [h1, sub_self]

theorem fieldForm_unitState : fieldForm (unitState G E) = 0 := sum_eq_zero fun e _ ↦ by
  have h1 : unitPart e (unitState G E) = unitState G E := by
    ext g
    rw [unitPart_apply]
    split_ifs with h2
    · rfl
    · exact (ite_eq_right fun h3 ↦ h2 (by rw [h3]; rfl)).symm
  rw [h1, sub_self]

/-! ### Two fields -/

variable (Λ plaq) in
/-- `f` is a state of the lowest energy `E₀` of the Hamiltonian in two fields. -/
structure IsLowestTwoField (a b J h E₀ : ℝ) (f : EuclideanSpace ℂ (E → G)) : Prop where
  ne_zero : f ≠ 0
  energy : twoFieldHamiltonian Λ plaq a b J h f = (E₀ : ℂ) • f
  lowest : ∀ f' : EuclideanSpace ℂ (E → G),
    E₀ * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ

/-- The energy of an eigenvector is the mean of the Hamiltonian. -/
theorem eigenvalue_mul_norm {T : EuclideanSpace ℂ (E → G) →ₗ[ℂ] EuclideanSpace ℂ (E → G)} {E₀ : ℝ}
    (h : T f = (E₀ : ℂ) • f) : RCLike.re ⟪f, T f⟫_ℂ = E₀ * ‖f‖ ^ 2 := by
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have : ((E₀ : ℂ) * ((‖f‖ : ℂ) ^ 2)) = ((E₀ * ‖f‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  exact (congrArg Complex.re this).trans (Complex.ofReal_re _)

section TwoFields

variable {a b J h E₀ : ℝ}

theorem IsLowestTwoField.smul (hf : IsLowestTwoField Λ plaq a b J h E₀ f) {c : ℂ} (hc : c ≠ 0) :
    IsLowestTwoField Λ plaq a b J h E₀ (c • f) where
  ne_zero := smul_ne_zero hc hf.ne_zero
  energy := by rw [map_smul, hf.energy, smul_comm]
  lowest := hf.lowest

/-- The lowest energy is unique. -/
theorem IsLowestTwoField.energy_unique {E₀ E₁ : ℝ} {f f' : EuclideanSpace ℂ (E → G)}
    (hf : IsLowestTwoField Λ plaq a b J h E₀ f) (hf' : IsLowestTwoField Λ plaq a b J h E₁ f') :
    E₀ = E₁ := by
  have key : ∀ {E₀ E₁ : ℝ} {f f' : EuclideanSpace ℂ (E → G)},
      IsLowestTwoField Λ plaq a b J h E₀ f → IsLowestTwoField Λ plaq a b J h E₁ f' → E₀ ≤ E₁ :=
    fun {E₀ E₁ f f'} hf hf' ↦ by
      have hn : 0 < ‖f'‖ ^ 2 := by have := hf'.ne_zero; positivity
      have h1 := hf.lowest f'
      rw [eigenvalue_mul_norm hf'.energy] at h1
      exact le_of_mul_le_mul_right h1 hn
  exact le_antisymm (key hf hf') (key hf' hf)

theorem IsLowestTwoField.energy_eq (hf : IsLowestTwoField Λ plaq a b J h E₀ f) :
    E₀ = a * Fintype.card E * fluxMean f + b * Fintype.card P * vortexMean Λ plaq f +
      (J * Fintype.card V * chargeMean Λ f + h * Fintype.card E * fieldMean f) := by
  have hn : 0 < ‖f‖ ^ 2 := by have := hf.ne_zero; positivity
  have h1 := eigenvalue_mul_norm hf.energy
  rw [inner_twoFieldHamiltonian, energy_eq_means a b J h hf.ne_zero] at h1
  exact (mul_right_cancel₀ hn.ne' ((Complex.ofReal_re _).symm.trans h1)).symm

/-- **The upper bound**, from three simple states. -/
theorem IsLowestTwoField.le_min (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hf : IsLowestTwoField Λ plaq a b J h E₀ f) :
    E₀ ≤ min (a * Fintype.card E + h * Fintype.card E)
      (min (b * Fintype.card P + h * Fintype.card E)
        (a * Fintype.card E + J * Fintype.card V)) := by
  have hmin : ∀ f' : EuclideanSpace ℂ (E → G), f' ≠ 0 → ∀ m,
      a * fluxForm f' + b * vortexForm Λ plaq f' + (J * chargeForm Λ f' + h * fieldForm f') ≤
        m * ‖f'‖ ^ 2 → E₀ ≤ m := fun f' h0 m hm ↦ by
    have hn : 0 < ‖f'‖ ^ 2 := by positivity
    have h3 := hf.lowest f'
    rw [inner_twoFieldHamiltonian] at h3
    exact le_of_mul_le_mul_right ((h3.trans_eq (Complex.ofReal_re _)).trans hm) hn
  refine _root_.le_min (hmin (flatState G plaq) flatState_ne_zero _ ?_)
    (_root_.le_min (hmin (noFluxState G E) noFluxState_ne_zero _ ?_)
      (hmin (unitState G E) unitState_ne_zero _ ?_))
  · rw [vortexForm_flatState, chargeForm_eq_zero flatState_gaugeAct]
    linarith [mul_le_mul_of_nonneg_left (fluxForm_mem (flatState G plaq)).2 ha,
      mul_le_mul_of_nonneg_left (fieldForm_mem (flatState G plaq)).2 hh]
  · rw [fluxForm_noFluxState, chargeForm_eq_zero (Λ := Λ) noFluxState_gaugeAct]
    linarith [mul_le_mul_of_nonneg_left (vortexForm_mem Λ plaq (noFluxState G E)).2 hb,
      mul_le_mul_of_nonneg_left (fieldForm_mem (noFluxState G E)).2 hh]
  · rw [vortexForm_unitState, fieldForm_unitState]
    linarith [mul_le_mul_of_nonneg_left (fluxForm_mem (unitState G E)).2 ha,
      mul_le_mul_of_nonneg_left (chargeForm_mem Λ (unitState G E)).2 hJ]

/-- **The lowest energy in two fields**: there is a state of the lowest energy, and the energy is
between `(1 - 1/√q) m` and `m`. See the module docstring. -/
theorem exists_lowest_twoField [Nonempty P] [Nonempty V] {S : P → Finset E} {r k δ : ℕ}
    (HS : HasUniformSides G plaq S r k) (HL : HasUniformLinks Λ δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) : ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (E → G)),
      IsLowestTwoField Λ plaq a b J h E₀ f ∧
      (1 - 1 / √(Fintype.card G)) * min (a * Fintype.card E + h * Fintype.card E)
        (min (b * Fintype.card P + h * Fintype.card E)
          (a * Fintype.card E + J * Fintype.card V)) ≤ E₀ ∧
      E₀ ≤ min (a * Fintype.card E + h * Fintype.card E)
        (min (b * Fintype.card P + h * Fintype.card E)
          (a * Fintype.card E + J * Fintype.card V)) := by
  obtain ⟨e, -⟩ := Finset.card_pos.1 (HL.card_out (Classical.arbitrary V) ▸ HL.pos)
  have : Nonempty E := ⟨e⟩
  obtain ⟨E₀, f, -, hf0, hf, hmin⟩ := exists_lowest
    (isSymmetric_twoFieldHamiltonian (G := G) Λ plaq a b J h)
    (W := ⊤) (fun _ _ ↦ Submodule.mem_top) top_ne_bot
  have h1 : IsLowestTwoField Λ plaq a b J h E₀ f :=
    ⟨hf0, hf, fun x ↦ hmin x Submodule.mem_top⟩
  refine ⟨E₀, f, h1, ?_, h1.le_min ha hb hJ hh⟩
  rw [h1.energy_eq]
  obtain ⟨m1, m2, m3, m4⟩ := means_mem (Λ := Λ) (plaq := plaq) f
  exact le_chain (by positivity) (by positivity) (by positivity) (by positivity) m1.1 m2.1 m3.1
    m4.1 (HS.le_flux_add_vortex hf0) (le_flux_add_field hf0) (HL.le_charge_add_field hf0)

/-- **Three regimes in two fields**: see `LGT.chain_regimes`. -/
theorem IsLowestTwoField.regimes [Nonempty P] [Nonempty V] {S : P → Finset E} {r k δ : ℕ}
    (hf : IsLowestTwoField Λ plaq a b J h E₀ f) (HS : HasUniformSides G plaq S r k)
    (HL : HasUniformLinks Λ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {N s : ℝ}
    (hN : 0 < N) (hs : 0 < s) {A B C D : ℝ} (hA : a * Fintype.card E = N * A)
    (hB : b * Fintype.card P = N * B) (hC : J * Fintype.card V = N * C)
    (hD : h * Fintype.card E = N * D) :
    let c := 1 / √(Fintype.card G : ℝ)
    let ε := c * min (A + D) (min (B + D) (A + C)) / s
    (A + s ≤ B → D + s ≤ C → vortexMean Λ plaq f + chargeMean Λ f ≤ ε ∧
      1 - c - ε ≤ fluxMean f ∧ 1 - c - ε ≤ fieldMean f) ∧
    (B + s ≤ A → B + D + 2 * s ≤ A + C → s ≤ C → fluxMean f + chargeMean Λ f ≤ ε ∧
      1 - c - ε ≤ vortexMean Λ plaq f ∧ 1 - c - ε ≤ fieldMean f) ∧
    (C + s ≤ D → C + A + 2 * s ≤ D + B → s ≤ B → vortexMean Λ plaq f + fieldMean f ≤ ε ∧
      1 - c - ε ≤ fluxMean f ∧ 1 - c - ε ≤ chargeMean Λ f) := by
  obtain ⟨e, -⟩ := Finset.card_pos.1 (HL.card_out (Classical.arbitrary V) ▸ HL.pos)
  have : Nonempty E := ⟨e⟩
  obtain ⟨m1, m2, m3, m4⟩ := means_mem (Λ := Λ) (plaq := plaq) f
  have h1 := hf.le_min ha hb hJ hh
  rw [hf.energy_eq, hA, hB, hC, hD, ← mul_add, ← mul_add, ← mul_add,
    ← mul_min_of_nonneg _ _ hN.le, ← mul_min_of_nonneg _ _ hN.le] at h1
  have pos : ∀ {t : ℝ}, 0 ≤ N * t → 0 ≤ t := fun h ↦ nonneg_of_mul_nonneg_right h hN
  refine chain_regimes (pos (hA ▸ by positivity)) (pos (hB ▸ by positivity))
    (pos (hC ▸ by positivity)) (pos (hD ▸ by positivity)) m1.1 m2.1 m3.1 m4.1
    (HS.le_flux_add_vortex hf.ne_zero) (le_flux_add_field hf.ne_zero)
    (HL.le_charge_add_field hf.ne_zero) hs (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1) hN)
  ring

end TwoFields

/-! ### The pure gauge theory on the gauge-invariant states -/

section Pure

variable (G Λ) in
/-- The gauge-invariant states. -/
abbrev physicalStates : Submodule ℂ (PureState ℂ G V E) :=
  (pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).physical

variable (Λ plaq) in
/-- `φ` is a gauge-invariant ground state with the energy `E₀`. -/
structure IsPhysicalGround (a b E₀ : ℝ) (φ : PureState ℂ G V E) : Prop where
  mem : φ ∈ physicalStates G Λ
  ne_zero : φ ≠ 0
  energy : projectionHamiltonian G Λ plaq a b φ = (E₀ : ℂ) • φ
  lowest : ∀ ψ ∈ physicalStates G Λ, ψ ≠ 0 → ∀ μ : ℂ,
    projectionHamiltonian G Λ plaq a b ψ = μ • ψ → ∃ x : ℝ, μ = x ∧ E₀ ≤ x

/-- The mean number of excited links, `Σ_e ⟨1 - P_e⟩`, in a state. -/
def fluxNumber (φ : PureState ℂ G V E) : ℝ :=
  fluxForm (waveEquiv G V E φ) / ‖waveEquiv G V E φ‖ ^ 2

variable (Λ plaq) in
/-- The mean number of excited plaquettes, `Σ_p ⟨1 - Q_p⟩`, in a state. -/
def vortexNumber (φ : PureState ℂ G V E) : ℝ :=
  vortexForm Λ plaq (waveEquiv G V E φ) / ‖waveEquiv G V E φ‖ ^ 2

variable {a b E₀ : ℝ} {φ : PureState ℂ G V E}

theorem wave_ne_zero (hφ : φ ≠ 0) : waveEquiv G V E φ ≠ 0 := fun h ↦
  hφ ((waveEquiv G V E).map_eq_zero_iff.1 h)

theorem norm_wave_pos (hφ : φ ≠ 0) : 0 < ‖waveEquiv G V E φ‖ ^ 2 := by
  have := wave_ne_zero hφ
  positivity

theorem numbers_eq (hφ : φ ≠ 0) :
    fluxNumber φ = Fintype.card E * fluxMean (waveEquiv G V E φ) ∧
      vortexNumber Λ plaq φ = Fintype.card P * vortexMean Λ plaq (waveEquiv G V E φ) := by
  have hn := norm_wave_pos hφ
  refine ⟨?_, ?_⟩
  · rw [fluxNumber, div_eq_iff hn.ne']
    exact card_mul_div hn (fluxForm_mem _)
  · rw [vortexNumber, div_eq_iff hn.ne']
    exact card_mul_div hn (vortexForm_mem Λ plaq _)

/-- The energy of an eigenvector is a real number, the mean of the Hamiltonian. -/
theorem energy_eq_numbers (hφ : φ ≠ 0) {μ : ℂ} (h : projectionHamiltonian G Λ plaq a b φ = μ • φ) :
    μ = ((a * fluxNumber φ + b * vortexNumber Λ plaq φ : ℝ) : ℂ) := by
  have hn := norm_wave_pos hφ
  have h1 := congrArg (waveEquiv G V E) h
  rw [waveEquiv_projectionHamiltonian, map_smul] at h1
  have h2 := inner_waveHamiltonian Λ plaq a b (waveEquiv G V E φ)
  rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ((‖waveEquiv G V E φ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  refine mul_right_cancel₀ h3 ?_
  rw [← Complex.ofReal_mul]
  have h4 : (a * fluxNumber φ + b * vortexNumber Λ plaq φ) * ‖waveEquiv G V E φ‖ ^ 2 =
      a * fluxForm (waveEquiv G V E φ) + b * vortexForm Λ plaq (waveEquiv G V E φ) := by
    rw [fluxNumber, vortexNumber, add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hn.ne',
      div_mul_cancel₀ _ hn.ne']
  rw [h4, ← h2]
  push_cast
  rfl

/-- **The lower bound for all couplings**, in any state. -/
theorem HasUniformSides.le_numbers [Nonempty P] {S : P → Finset E} {r k : ℕ}
    (H : HasUniformSides G plaq S r k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : φ ≠ 0) :
    (1 - 1 / √(Fintype.card G)) * min (a * Fintype.card E) (b * Fintype.card P) ≤
      a * fluxNumber φ + b * vortexNumber Λ plaq φ := by
  obtain ⟨h1, h2⟩ := numbers_eq (Λ := Λ) (plaq := plaq) hφ
  obtain ⟨m1, m2, -, -⟩ := means_mem (Λ := Λ) (plaq := plaq) (waveEquiv G V E φ)
  have h3 := H.le_flux_add_vortex (wave_ne_zero hφ)
  have h4 := le_chain (A := a * Fintype.card E) (B := b * Fintype.card P) (C := 0) (D := 0)
    (x := fluxMean (waveEquiv G V E φ)) (y := vortexMean Λ plaq (waveEquiv G V E φ)) (z := 1)
    (w := 1) (t := 1 - 1 / √(Fintype.card G)) (by positivity) (by positivity) le_rfl le_rfl m1.1
    m2.1 zero_le_one zero_le_one h3 ?_ ?_
  · rw [h1, h2]
    have h5 : min (a * Fintype.card E) (b * Fintype.card P) =
        min (a * (Fintype.card E : ℝ) + 0)
          (min (b * Fintype.card P + 0) (a * Fintype.card E + 0)) := by
      simp only [add_zero, min_comm (b * (Fintype.card P : ℝ)), ← min_assoc, min_self]
    rw [h5]
    linarith
  · have : 0 ≤ 1 / √(Fintype.card G : ℝ) := by positivity
    linarith [m1.1]
  · have : 0 ≤ 1 / √(Fintype.card G : ℝ) := by positivity
    linarith

variable (Λ) in
theorem mem_physicalStates_iff : φ ∈ physicalStates G Λ ↔
    ∀ k g, groupFun G V E φ (gaugeAct (Λ := Λ) k g) = groupFun G V E φ g := by
  rw [GaugeSystem.mem_physical_iff, gauge_invariant_iff]
  exact ⟨fun h k g ↦ h k (fun _ ↦ (), g), fun h k p ↦ h k p.2⟩

variable (G Λ) in
/-- The gauge-invariant states as wave functions. -/
def physicalWaves : Submodule ℂ (EuclideanSpace ℂ (E → G)) :=
  (physicalStates G Λ).map (waveEquiv G V E).toLinearMap

theorem mem_physicalWaves_iff (x : EuclideanSpace ℂ (E → G)) :
    x ∈ physicalWaves G Λ ↔ (waveEquiv G V E).symm x ∈ physicalStates G Λ := by
  rw [physicalWaves, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ ↦ by rw [← h]; simpa using hy,
    fun h ↦ ⟨_, h, (waveEquiv G V E).apply_symm_apply x⟩⟩

theorem mem_physicalWaves (hf : ∀ k g, f (gaugeAct (Λ := Λ) k g) = f g) :
    f ∈ physicalWaves G Λ := by
  rw [mem_physicalWaves_iff, mem_physicalStates_iff]
  have h1 : ∀ g, groupFun G V E ((waveEquiv G V E).symm f) g = f g := fun g ↦
    congrFun (congrArg WithLp.ofLp ((waveEquiv G V E).apply_symm_apply f)) g
  simpa only [h1] using hf

variable (G Λ plaq) in
/-- **There is a gauge-invariant ground state, and its energy is the least mean energy of the
gauge-invariant states**, for all real couplings. -/
theorem exists_isPhysicalGround (a b : ℝ) : ∃ (E₀ : ℝ) (φ : PureState ℂ G V E),
    IsPhysicalGround Λ plaq a b E₀ φ ∧ ∀ ψ ∈ physicalStates G Λ, ψ ≠ 0 →
      E₀ ≤ a * fluxNumber ψ + b * vortexNumber Λ plaq ψ := by
  set U := waveEquiv G V E with hU
  have hTU : ∀ x, waveHamiltonian Λ plaq a b x =
      U (projectionHamiltonian G Λ plaq a b (U.symm x)) := fun x ↦ by
    rw [waveEquiv_projectionHamiltonian, ← hU, U.apply_symm_apply]
  have hinv : ∀ x ∈ physicalWaves G Λ, waveHamiltonian Λ plaq a b x ∈ physicalWaves G Λ :=
    fun x hx ↦ by
      rw [mem_physicalWaves_iff, hTU, U.symm_apply_apply]
      have h1 := (mem_physicalWaves_iff x).1 hx
      exact add_mem (GaugeSystem.KogutSusskind.mapsTo_physical _ _ h1)
        (Submodule.smul_mem _ _ h1)
  have hW0 : physicalWaves G Λ ≠ ⊥ := fun h ↦ by
    have h1 := mem_physicalWaves (G := G) (Λ := Λ) noFluxState_gaugeAct
    rw [h, Submodule.mem_bot] at h1
    exact noFluxState_ne_zero h1
  obtain ⟨E₀, x, hxW, hx0, hx, hmin⟩ := exists_lowest
    (isSymmetric_waveHamiltonian Λ plaq a b) hinv hW0
  have hφ0 : U.symm x ≠ 0 := fun h ↦ hx0 (U.symm.map_eq_zero_iff.1 h)
  have hφ : projectionHamiltonian G Λ plaq a b (U.symm x) = (E₀ : ℂ) • U.symm x := by
    apply U.injective
    rw [← hTU, hx, map_smul, U.apply_symm_apply]
  have hmean : ∀ ψ ∈ physicalStates G Λ, ψ ≠ 0 →
      E₀ ≤ a * fluxNumber ψ + b * vortexNumber Λ plaq ψ := fun ψ hψ hψ0 ↦ by
    have hn := norm_wave_pos hψ0
    rw [fluxNumber, vortexNumber, ← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ hn]
    have h1 := hmin _ (Submodule.mem_map_of_mem hψ)
    rw [inner_waveHamiltonian] at h1
    exact h1
  exact ⟨E₀, U.symm x, ⟨(mem_physicalWaves_iff x).1 hxW, hφ0, hφ, fun ψ hψ hψ0 μ hμ ↦
    ⟨_, energy_eq_numbers hψ0 hμ, hmean ψ hψ hψ0⟩⟩, hmean⟩

/-- **The upper bound**, from the states without flux and with trivial holonomy. -/
theorem IsPhysicalGround.le_min (hφ : IsPhysicalGround Λ plaq a b E₀ φ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    E₀ ≤ min (a * Fintype.card E) (b * Fintype.card P) := by
  obtain ⟨E₁, φ₁, h₁, hmean⟩ := exists_isPhysicalGround G Λ plaq a b
  obtain ⟨x, hx, h3⟩ := hφ.lowest φ₁ h₁.mem h₁.ne_zero _ h₁.energy
  have h4 : E₁ = x := by exact_mod_cast hx
  refine (h4 ▸ h3 : E₀ ≤ E₁).trans ?_
  have hmin : ∀ y : EuclideanSpace ℂ (E → G), y ≠ 0 → (∀ k g, y (gaugeAct (Λ := Λ) k g) = y g) →
      ∀ m, a * fluxForm y + b * vortexForm Λ plaq y ≤ m * ‖y‖ ^ 2 → E₁ ≤ m := fun y hy hyG m hm ↦ by
    have hn : 0 < ‖y‖ ^ 2 := by positivity
    have h1 := hmean _ ((mem_physicalWaves_iff y).1 (mem_physicalWaves hyG)) fun h ↦
      hy ((LinearEquiv.map_eq_zero_iff _).1 h)
    rw [fluxNumber, vortexNumber, LinearEquiv.apply_symm_apply, ← mul_div_assoc, ← mul_div_assoc,
      ← add_div, le_div_iff₀ hn] at h1
    exact le_of_mul_le_mul_right (h1.trans hm) hn
  refine _root_.le_min (hmin _ (flatState_ne_zero (plaq := plaq)) flatState_gaugeAct _ ?_)
    (hmin _ noFluxState_ne_zero noFluxState_gaugeAct _ ?_)
  · rw [vortexForm_flatState]
    linarith [mul_le_mul_of_nonneg_left (fluxForm_mem (flatState G plaq)).2 ha]
  · rw [fluxForm_noFluxState]
    linarith [mul_le_mul_of_nonneg_left (vortexForm_mem Λ plaq (noFluxState G E)).2 hb]

/-- **The lowest energy of the gauge-invariant states** for a group of large order. There is a
gauge-invariant ground state, its energy is between `(1 - 1/√q) m` and `m`,
`m = min (a |E|) (b |P|)`, and every eigenvector, gauge invariant or not, has at least the energy
`(1 - 1/√q) m`. -/
theorem exists_lowest_pure [Nonempty P] {S : P → Finset E} {r k : ℕ}
    (H : HasUniformSides G plaq S r k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ (E₀ : ℝ) (φ : PureState ℂ G V E), IsPhysicalGround Λ plaq a b E₀ φ ∧
      (1 - 1 / √(Fintype.card G)) * min (a * Fintype.card E) (b * Fintype.card P) ≤ E₀ ∧
        E₀ ≤ min (a * Fintype.card E) (b * Fintype.card P)) ∧
    ∀ ψ : PureState ℂ G V E, ψ ≠ 0 → ∀ μ : ℂ, projectionHamiltonian G Λ plaq a b ψ = μ • ψ →
      ∃ x : ℝ, μ = x ∧
        (1 - 1 / √(Fintype.card G)) * min (a * Fintype.card E) (b * Fintype.card P) ≤ x := by
  have hlow : ∀ ψ : PureState ℂ G V E, ψ ≠ 0 → ∀ μ : ℂ,
      projectionHamiltonian G Λ plaq a b ψ = μ • ψ → ∃ x : ℝ, μ = x ∧
        (1 - 1 / √(Fintype.card G)) * min (a * Fintype.card E) (b * Fintype.card P) ≤ x :=
    fun ψ hψ μ hμ ↦ ⟨_, energy_eq_numbers hψ hμ, H.le_numbers ha hb hψ⟩
  refine ⟨?_, hlow⟩
  obtain ⟨E₀, φ, hφ, -⟩ := exists_isPhysicalGround G Λ plaq a b
  refine ⟨E₀, φ, hφ, ?_, hφ.le_min ha hb⟩
  obtain ⟨y, hy, h1⟩ := hlow _ hφ.ne_zero _ hφ.energy
  have h2 : E₀ = y := by exact_mod_cast hy
  rwa [h2]

/-- **A crossover that is sharp for large `q`**, in every gauge-invariant ground state. With
`c = 1/√q`: for `a |E| + s ≤ b |P|` the density of the plaquettes with nontrivial holonomy is at
most `c a |E| / s`, and that of the links with flux nearly one; for `b |P| + s ≤ a |E|` the density
of the links with flux is at most `c b |P| / s`, and that of the plaquettes nearly one. -/
theorem IsPhysicalGround.pure_regimes [Nonempty P] {S : P → Finset E} {r k : ℕ}
    (hφ : IsPhysicalGround Λ plaq a b E₀ φ) (H : HasUniformSides G plaq S r k) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {s : ℝ} (hs : 0 < s) :
    let c := 1 / √(Fintype.card G : ℝ)
    let x := fluxMean (waveEquiv G V E φ)
    let y := vortexMean Λ plaq (waveEquiv G V E φ)
    (a * Fintype.card E + s ≤ b * Fintype.card P →
      y ≤ c * (a * Fintype.card E) / s ∧ 1 - c - c * (a * Fintype.card E) / s ≤ x) ∧
    (b * Fintype.card P + s ≤ a * Fintype.card E →
      x ≤ c * (b * Fintype.card P) / s ∧ 1 - c - c * (b * Fintype.card P) / s ≤ y) := by
  intro c x y
  obtain ⟨m1, m2, -, -⟩ := means_mem (Λ := Λ) (plaq := plaq) (waveEquiv G V E φ)
  obtain ⟨h1, h2⟩ := numbers_eq (Λ := Λ) (plaq := plaq) hφ.ne_zero
  have h3 := energy_eq_numbers hφ.ne_zero hφ.energy
  have h4 : E₀ = a * fluxNumber φ + b * vortexNumber Λ plaq φ := by exact_mod_cast h3
  have h5 := hφ.le_min ha hb
  rw [h4, h1, h2, ← mul_assoc, ← mul_assoc] at h5
  exact pair_regimes (by positivity) (by positivity) m1.1 m2.1
    (H.le_flux_add_vortex (wave_ne_zero hφ.ne_zero)) hs h5

end Pure

end LGT.GroupElement
