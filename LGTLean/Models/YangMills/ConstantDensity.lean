/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.Diamagnetic
import LGTLean.Models.YangMills.ForestState
import LGTLean.Models.YangMills.ModulusEnergy

/-!
# A variational bound from a constant-density eigenstate

Let `χ` be a physical electric eigenstate of energy `C` with constant pointwise
norm. Multiplication by `χ` transports a scalar vacuum trial function into the
sector of its static charges. The average Rayleigh quotient for the two trials
`ψχ` and `conj(ψ)χ` is exactly the quotient of `ψ` plus `C`, at every coupling.

There are two cancellations. The real part of the derivative of the current
vanishes, so the weighted sum of squared derivatives of `χ` is constant. The
mixed terms for `ψ` and its conjugate cancel because the current is real.
Neither step requires an eigenstate of the magnetic Hamiltonian.

This extends the static Wilson-line variational argument to arbitrary static
matter and link-dependent electric couplings. In particular any physical
electric eigenstate supported on a forest has the required density when the
matter is unitary. The Hamiltonian convention is that of arXiv:1503.02312v2,
`eq:KS_Ham` (line 699).
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type*} [∀ v, Fintype (κM v)]
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {χ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} {d C : ℝ} {a : E → ℝ}

local notation "𝓜" => (⨂[ℂ] v, MM v)
local notation "𝓗" => (𝓜 ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
local notation "𝓟" => ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))

/-- A gauge-invariant state of unitary matter depending only on a forest has
constant density. Gauge fixing need only be done on the forest. -/
theorem density_eq_of_isForest {s : Finset E} (hf : (Λ.sublattice s id).IsForest)
    (hM : ∀ v g, IsAdjoint (bM v) ((matter v).charge g) ((matter v).charge g⁻¹))
    (hχ : χ ∈ (system Λ matter).physical) (hs : DependsOnLinks s χ) (u : E → G) :
    density bM χ u = density bM χ 1 := by
  obtain ⟨g, hg⟩ := Lattice.exists_gauge_one_of_isForest hf u
  rw [← density_gauge bM hM hχ g u, density, density, hs _ 1 hg]

section Constant

variable (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hd : ∀ u, density bM χ u = d)

include hU hd

/-- A state of constant density has real current in every Hermitian direction. -/
theorem star_current_of_density_eq (e : E) {X : lieAlgebra D} (hX : X.val.IsHermitian)
    (u : E → G) : star (current bM e X χ u) = current bM e X χ u := by
  have h := hasLinkDeriv_density bM hU e hX χ
  simp only [hd] at h
  have h0 := h.unique (HasLinkDeriv.const e X (d : ℂ)) u
  apply Eq.symm
  rw [← sub_eq_zero, Complex.star_def, Complex.sub_conj]
  push_cast
  linear_combination h0

/-- For a unit-length vector field, the component of its second electric derivative
along the field has real part equal to the squared length of the first derivative. -/
theorem density_linkGen_of_density_eq (e : E) {X : lieAlgebra D} (hX : X.val.IsHermitian)
    (u : E → G) :
    density bM (linkGen _ e X χ) u =
      (basisInner (Basis.piTensorProduct bM) (value u χ)
        (value u (linkGen _ e X (linkGen _ e X χ)))).re := by
  have h (φ : 𝓗) (m : ∀ v, κM v) :
      HasLinkDeriv e X (fun u ↦ (Basis.piTensorProduct bM).coord m (value u φ))
        fun u ↦ (Basis.piTensorProduct bM).coord m (value u (linkGen _ e X φ)) :=
    HasLinkDeriv.map (N := 𝓜) ⟨φ, fun _ ↦ rfl, fun _ ↦ rfl⟩ _
  have hj : HasLinkDeriv e X (current bM e X χ) fun u ↦
      basisInner (Basis.piTensorProduct bM) (value u χ)
        (value u (linkGen _ e X (linkGen _ e X χ))) - (density bM (linkGen _ e X χ) u : ℂ) := by
    refine (HasLinkDeriv.sum Finset.univ fun m _ ↦
      ((h χ m).star hU hX).mul (h (linkGen _ e X χ) m)).congr (fun _ ↦ rfl) fun v ↦ ?_
    rw [basisInner_eq_sum _ (Finset.subset_univ _), ofReal_density, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Module.Basis.coord_apply, neg_mul, sub_eq_add_neg]
  have hj' := hj.star hU hX
  simp only [star_current_of_density_eq hU hd e hX] at hj'
  have h0 := congrArg Complex.re (hj.unique hj' u)
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re, Complex.sub_re,
    Complex.ofReal_re] at h0
  linarith only [h0]

/-- The electric kinetic energy of a constant-density electric eigenstate is
constant pointwise, even with link-dependent couplings. -/
theorem sum_density_linkGen_of_density_eq (hT : ∀ i, (T i).val.IsHermitian)
    (hE : (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) χ = (C : ℂ) • χ)
    (u : E → G) :
    ∑ i : E × ι, a i.1 * density bM (linkGen _ i.1 (T i.2) χ) u = C * d := by
  calc
    _ = (basisInner (Basis.piTensorProduct bM) (value u χ)
        (value u ((system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) χ))).re := by
      rw [Fintype.sum_prod_type, GaugeSystem.electric, LinearMap.sum_apply, map_sum,
        map_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul,
        casimir, map_sum, LinearMap.sum_apply, map_sum, map_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, mul_apply_eq_comp, density_linkGen_of_density_eq hU hd e (hT i)]
      rfl
    _ = _ := by
      rw [hE, map_smul, map_smul, smul_eq_mul, ← ofReal_density_eq_basisInner, hd,
        ← Complex.ofReal_mul, Complex.ofReal_re]

end Constant

/-! ### Conjugate scalar trials -/

omit [DecidableEq E] in
theorem density_noMatter_eq_wave (ψ : 𝓟) (u : E → G) :
    density (noMatterBasis V) ψ u = ‖wave ψ u‖ ^ 2 := by
  rw [density, Fintype.sum_unique, wave_eq]
  rfl

private theorem wave_gauge_of_physical {ψ : 𝓟}
    (hψ : ψ ∈ (system Λ (noMatter V D)).physical) (g : V → G) (u : E → G) :
    wave ψ (fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e)) = wave ψ u := by
  have h := value_gauge (Λ := Λ) (noMatter V D) g u ψ
  rw [((system Λ (noMatter V D)).mem_physical_iff _).mp hψ g, coe_gauge_matterSystem] at h
  rw [wave_eq, wave_eq, h]
  exact congrArg (scalar V)
    (LinearMap.congr_fun (PiTensorProduct.map_id (R := ℂ) (s := fun _ : V ↦ ℂ)) _).symm

private theorem physical_of_value_smul {φ : 𝓗} (hχ : χ ∈ (system Λ matter).physical)
    {f : (E → G) → ℂ} (hf : ∀ (g : V → G) (u : E → G),
      f (fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e)) = f u)
    (hφ : ∀ u, value u φ = f u • value u χ) : φ ∈ (system Λ matter).physical := by
  refine ((system Λ matter).mem_physical_iff _).mpr fun g ↦ value_ext fun u ↦ ?_
  have h := value_gauge (Λ := Λ) matter g u χ
  rw [((system Λ matter).mem_physical_iff _).mp hχ g] at h
  rw [value_gauge, hφ, hf, map_smul, ← h, hφ]

omit [DecidableEq E] in
private theorem density_of_value_smul {φ : 𝓗} {u : E → G} {z : ℂ}
    (hφ : value u φ = z • value u χ) :
    density bM φ u = ‖z‖ ^ 2 * density bM χ u := by
  simp only [density, hφ, map_smul, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem density_pair_linkGen {ψ : 𝓟} {φ φ' : 𝓗} (e : E) {X : lieAlgebra D}
    (u : E → G) (hc : star (current bM e X χ u) = current bM e X χ u)
    (hφ : value u (linkGen _ e X φ) =
      wave ψ u • value u (linkGen _ e X χ) + wave (linkGen _ e X ψ) u • value u χ)
    (hφ' : value u (linkGen _ e X φ') =
      star (wave ψ u) • value u (linkGen _ e X χ) + -star (wave (linkGen _ e X ψ) u) • value u χ) :
    density bM (linkGen _ e X φ) u + density bM (linkGen _ e X φ') u =
      2 * (density (noMatterBasis V) ψ u * density bM (linkGen _ e X χ) u +
        density (noMatterBasis V) (linkGen _ e X ψ) u * density bM χ u) := by
  rw [current_eq_basisInner, star_basisInner] at hc
  rw [density_noMatter_eq_wave, density_noMatter_eq_wave, ← Complex.ofReal_inj]
  push_cast
  simp only [ofReal_density_eq_basisInner, hφ, hφ', map_add, LinearMap.add_apply,
    map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, ← Complex.conj_mul',
    starRingEnd_apply, star_neg, star_star, hc]
  ring

/-- Two physical trials with equal density. Their kinetic cross terms cancel
separately on every link and in every Hermitian direction. -/
theorem exists_trials_of_density_eq (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hχ : χ ∈ (system Λ matter).physical) (hd : ∀ u, density bM χ u = d)
    {ψ : 𝓟} (hψ : ψ ∈ (system Λ (noMatter V D)).physical) :
    ∃ φ ∈ (system Λ matter).physical, ∃ φ' ∈ (system Λ matter).physical,
      (∀ u, density bM φ u = d * density (noMatterBasis V) ψ u) ∧
      (∀ u, density bM φ' u = d * density (noMatterBasis V) ψ u) ∧
      ∀ (e : E) (X : lieAlgebra D), X.val.IsHermitian → ∀ u,
        density bM (linkGen _ e X φ) u + density bM (linkGen _ e X φ') u =
          2 * (density (noMatterBasis V) ψ u * density bM (linkGen _ e X χ) u +
            density (noMatterBasis V) (linkGen _ e X ψ) u * d) := by
  have h (e : E) (X : lieAlgebra D) :
      HasLinkDeriv e X (fun u ↦ value u χ) (fun u ↦ value u (linkGen _ e X χ)) :=
    ⟨χ, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h₁ (e : E) (X : lieAlgebra D) :=
    (hasLinkDeriv_wave Λ ψ e X).bilin (h e X) (LinearMap.lsmul ℂ 𝓜)
  have h₂ (e : E) (X : lieAlgebra D) (hX : X.val.IsHermitian) :=
    ((hasLinkDeriv_wave Λ ψ e X).star hU hX).bilin (h e X) (LinearMap.lsmul ℂ 𝓜)
  obtain ⟨φ, hφ⟩ := HasLinkDeriv.isRegular fun e ↦ h₁ e 0
  obtain ⟨φ', hφ'⟩ := HasLinkDeriv.isRegular fun e ↦ h₂ e 0 (by
    rw [ZeroMemClass.coe_zero]; exact Matrix.isHermitian_zero)
  refine ⟨φ, physical_of_value_smul hχ (wave_gauge_of_physical hψ) hφ, φ',
    physical_of_value_smul (f := fun u ↦ star (wave ψ u)) hχ
      (fun g u ↦ congrArg star (wave_gauge_of_physical hψ g u)) hφ',
    fun u ↦ ?_, fun u ↦ ?_, fun e X hX u ↦ ?_⟩
  · rw [density_of_value_smul (z := wave ψ u) (χ := χ) (hφ u), hd, density_noMatter_eq_wave,
      mul_comm]
  · rw [density_of_value_smul (z := star (wave ψ u)) (χ := χ) (hφ' u), hd,
      density_noMatter_eq_wave, norm_star, mul_comm]
  · rw [← hd u]
    exact density_pair_linkGen e u (star_current_of_density_eq hU hd e hX u)
      ((h₁ e X).value_linkGen hφ u) ((h₂ e X hX).value_linkGen hφ' u)

/-! ### Variational comparison at every coupling -/

variable [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G] [CompactSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  {P : Type*} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

include hD hU

/-- Multiplying a vacuum trial or its conjugate by the charged eigenstate costs
at most the bare electric energy in the Rayleigh quotient. -/
theorem exists_trial_of_density_eq (hT : ∀ i, (T i).val.IsHermitian)
    (hχ : χ ∈ (system Λ matter).physical) (hd : ∀ u, density bM χ u = d)
    (hE : (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) χ = (C : ℂ) • χ)
    {ψ : 𝓟} (hψ : ψ ∈ (system Λ (noMatter V D)).physical) :
    ∃ φ ∈ (system Λ matter).physical,
      (latticeInner bM μ φ φ).re = d * (latticeInner (noMatterBasis V) μ ψ ψ).re ∧
      (latticeInner bM μ φ (couplingHamiltonian Λ matter T a β plaq φ)).re ≤
        d * ((latticeInner (noMatterBasis V) μ ψ
          (couplingHamiltonian Λ (noMatter V D) T a β plaq ψ)).re +
            C * (latticeInner (noMatterBasis V) μ ψ ψ).re) := by
  obtain ⟨φ, hφ, φ', hφ', h₁, h₂, hsum⟩ := exists_trials_of_density_eq hU hχ hd hψ
  let ν := Measure.pi (fun _ : E ↦ μ)
  let K := fun (f : 𝓗) (u : E → G) ↦
    ∑ i : E × ι, a i.1 * density bM (linkGen _ i.1 (T i.2) f) u
  let K₀ := fun u : E → G ↦ ∑ i : E × ι,
    a i.1 * density (noMatterBasis V) (linkGen _ i.1 (T i.2) ψ) u
  have hK (f : 𝓗) : Integrable (K f) ν :=
    integrable_finsetSum _ fun _ _ ↦ (integrable_density bM μ hD _).const_mul _
  have hK₀ : Integrable K₀ ν :=
    integrable_finsetSum _ fun _ _ ↦ (integrable_density (noMatterBasis V) μ hD _).const_mul _
  have hpoint (u : E → G) : K φ u + K φ' u =
      2 * d * (K₀ u + C * density (noMatterBasis V) ψ u) := by
    calc
      _ = 2 * (density (noMatterBasis V) ψ u * K χ u + K₀ u * d) := by
        unfold K K₀
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_add, hsum _ _ (hT _)]
        ring
      _ = _ := by
        rw [show K χ u = C * d from sum_density_linkGen_of_density_eq hU hd hT hE u]
        ring
  have hnorm (f : 𝓗) (hf : ∀ u, density bM f u = d * density (noMatterBasis V) ψ u) :
      (latticeInner bM μ f f).re = d * (latticeInner (noMatterBasis V) μ ψ ψ).re := by
    rw [latticeInner_self_eq_integral_density bM μ hD,
      latticeInner_self_eq_integral_density (noMatterBasis V) μ hD, Complex.ofReal_re,
      Complex.ofReal_re, funext hf, integral_const_mul]
  have hmag (f : 𝓗) (hf : ∀ u, density bM f u = d * density (noMatterBasis V) ψ u) :
      (∫ u, magneticEnergy D Λ β plaq u * density bM f u ∂ν) =
        d * ∫ u, magneticEnergy D Λ β plaq u * density (noMatterBasis V) ψ u ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp only [hf, mul_left_comm d])
  let Q := fun f : 𝓗 ↦ (latticeInner bM μ f (couplingHamiltonian Λ matter T a β plaq f)).re
  have hpair : Q φ + Q φ' = 2 * d * ((latticeInner (noMatterBasis V) μ ψ
      (couplingHamiltonian Λ (noMatter V D) T a β plaq ψ)).re +
        C * (latticeInner (noMatterBasis V) μ ψ ψ).re) := by
    unfold Q
    rw [re_latticeInner_couplingHamiltonian bM μ hD hU Λ matter hT,
      re_latticeInner_couplingHamiltonian bM μ hD hU Λ matter hT,
      re_latticeInner_couplingHamiltonian (noMatterBasis V) μ hD hU Λ _ hT,
      latticeInner_self_eq_integral_density (noMatterBasis V) μ hD, Complex.ofReal_re,
      hmag φ h₁, hmag φ' h₂, add_add_add_comm, ← integral_add (hK φ) (hK φ'),
      funext hpoint, integral_const_mul,
      integral_add hK₀ ((integrable_density (noMatterBasis V) μ hD ψ).const_mul C),
      integral_const_mul]
    unfold K₀ ν
    ring
  rcases le_total (Q φ) (Q φ') with h | h
  · exact ⟨φ, hφ, hnorm φ h₁, show Q φ ≤ _ from by linarith only [hpair, h]⟩
  · exact ⟨φ', hφ', hnorm φ' h₂, show Q φ' ≤ _ from by linarith only [hpair, h]⟩

/-- **Upper bound for a general static sector at every coupling.** If there is a
physical electric eigenstate with energy `C` and nonzero constant density, the
magnetic ground energy is at most that of the pure theory plus `C`. -/
theorem groundEnergy_le_of_density_eq [DecidableEq ι] (hT : IsColourBasis T)
    (ha : ∀ e, 0 ≤ a e) (hχ : χ ∈ (system Λ matter).physical) (hd₀ : 0 < d)
    (hd : ∀ u, density bM χ u = d)
    (hE : (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) χ = (C : ℂ) • χ) :
    groundEnergy Λ matter bM μ (couplingHamiltonian Λ matter T a β plaq) ≤
      groundEnergy Λ (noMatter V D) (noMatterBasis V) μ
        (couplingHamiltonian Λ (noMatter V D) T a β plaq) + C := by
  obtain ⟨l, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas := casimir_eq_casimir hT' hT
  simp only [couplingHamiltonian, hcas] at hE ⊢
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_, _, pureVacuum_mem_physical Λ, pureVacuum_ne_zero, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, hψ₀, rfl⟩
  rw [sub_le_iff_le_add]
  obtain ⟨φ, hφ, hn, he⟩ := exists_trial_of_density_eq μ hD hU β plaq hTh hχ hd hE hψ
  have hpos := re_latticeInner_self_pos μ hD hU (noMatterBasis V) hψ₀
  have hφ₀ : φ ≠ 0 := by
    intro heq
    rw [heq, (latticeInner_self_eq_zero bM μ hD hU).mpr rfl, Complex.zero_re] at hn
    exact (mul_pos hd₀ hpos).ne hn
  refine (csInf_le (bddBelow_physicalEnergies_couplingHamiltonian bM μ hD hU Λ matter hTh ha β plaq)
    ⟨φ, hφ, hφ₀, rfl⟩).trans ?_
  rw [hn]
  refine (div_le_div_of_nonneg_right he (mul_pos hd₀ hpos).le).trans_eq ?_
  rw [mul_div_mul_left _ _ hd₀.ne', add_div, mul_div_cancel_right₀ _ hpos.ne']
  rfl

/-- **Forest trial bound.** Every physical electric eigenstate sustained on a forest
gives an upper bound on the magnetic energy difference for unitary static matter. -/
theorem groundEnergy_le_of_isForest [DecidableEq ι] (hT : IsColourBasis T)
    (ha : ∀ e, 0 ≤ a e) {s : Finset E} (hf : (Λ.sublattice s id).IsForest)
    (hM : ∀ v g, IsAdjoint (bM v) ((matter v).charge g) ((matter v).charge g⁻¹))
    (hχ : χ ∈ (system Λ matter).physical) (hχ₀ : χ ≠ 0) (hs : DependsOnLinks s χ)
    (hE : (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) χ = (C : ℂ) • χ) :
    groundEnergy Λ matter bM μ (couplingHamiltonian Λ matter T a β plaq) ≤
      groundEnergy Λ (noMatter V D) (noMatterBasis V) μ
        (couplingHamiltonian Λ (noMatter V D) T a β plaq) + C := by
  have hd := density_eq_of_isForest hf hM hχ hs
  refine groundEnergy_le_of_density_eq μ hD hU β plaq hT ha hχ ?_ hd hE
  have hp := re_latticeInner_self_pos μ hD hU bM hχ₀
  rw [latticeInner_self_eq_integral_density bM μ hD, Complex.ofReal_re,
    funext hd, integral_const, smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end LGT.YangMills
