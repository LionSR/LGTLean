/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.EliminationUnitary
import LGTLean.Models.YangMills.GaussLaw
import LGTLean.Models.YangMills.MassGap
import LGTLean.Net.ModulusTrial
import LGTLean.Realization.ConjugateDerivative

/-!
# The modulus of a charged state as a state of the pure theory

Let `ψ` be a gauge-invariant state of the Kogut–Susskind Hamiltonian with matter, for instance
static charges, and `|ψ(u)|²` its density at the configuration `u` of the links, summed over an
orthonormal basis of the matter. The density is a gauge-invariant function of the links, so `|ψ|`
is a trial state for the theory without matter. The magnetic term multiplies by a function, hence
has the same expectation in both states. The electric energy of `|ψ|` is smaller than that of `ψ`
by at least the energy of the current `Re ⟨ψ(u), (E_X ψ)(u)⟩`: this is the diamagnetic inequality.
Therefore, if at every configuration

`Σ_{e,a} a_e (Re ⟨ψ, E_{T_a,e} ψ⟩)² ≥ c |ψ|⁴`,

the energy of `ψ` is at least the vacuum energy plus `c`, whatever the magnetic couplings
(`LGT.YangMills.add_mul_le_re_latticeInner_of_current`). As `|ψ|` is in general not a representative
function, the trial states are polynomials in the density, which approximate it
(`LGTLean/Net/ModulusTrial.lean`).

## Main definitions and results

* `LGT.YangMills.density`, `LGT.YangMills.current`: the functions `|ψ|²` and `⟨ψ, E_X ψ⟩` of the
  configuration of the links.
* `LGT.YangMills.re_latticeInner_couplingHamiltonian`: the energy as an integral over the
  configurations.
* `LGT.YangMills.exists_modulusState`: a polynomial in the density is a gauge-invariant state of the
  theory without matter.
* `LGT.YangMills.add_mul_le_re_latticeInner_of_current`: the comparison of the energies.

*Source.* The Hamiltonian is `eq:KS_Ham` of arXiv:1503.02312v2. The comparison is not in the
sources of this library; the diamagnetic inequality is standard (Lieb and Loss, *Analysis*, Theorem
7.21).
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

section Density

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*} [∀ v, Fintype (κM v)]
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- **The probability density** `|ψ(u)|²` of a state at the configuration `u` of the links, summed
over the orthonormal basis `bM` of the matter. -/
def density [DecidableEq V] (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) : ℝ :=
  ∑ m, ‖(Basis.piTensorProduct bM).coord m (value u ψ)‖ ^ 2

/-- The function `⟨ψ(u), (E_X ψ)(u)⟩` for the left electric field of the link `e` in the direction
`X`. Its real part is the electric field carried by the phase of `ψ`, its imaginary part is
`-½` times the derivative of the density. -/
def current [DecidableEq V] [DecidableEq E] (e : E) (X : lieAlgebra D)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) : ℂ :=
  ∑ m, star ((Basis.piTensorProduct bM).coord m (value u ψ)) *
    (Basis.piTensorProduct bM).coord m (value u (linkGen _ e X ψ))

variable [DecidableEq V]

theorem density_nonneg (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    0 ≤ density bM ψ u :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem ofReal_density (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    (density bM ψ u : ℂ) = ∑ m, star ((Basis.piTensorProduct bM).coord m (value u ψ)) *
      (Basis.piTensorProduct bM).coord m (value u ψ) := by
  rw [density, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', starRingEnd_apply]

theorem ofReal_density_eq_basisInner (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (u : E → G) : (density bM ψ u : ℂ) =
      basisInner (Basis.piTensorProduct bM) (value u ψ) (value u ψ) := by
  rw [ofReal_density, basisInner_eq_sum _ (Finset.subset_univ _)]
  rfl

theorem current_eq_basisInner [DecidableEq E] (e : E) (X : lieAlgebra D)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    current bM e X ψ u =
      basisInner (Basis.piTensorProduct bM) (value u ψ) (value u (linkGen _ e X ψ)) := by
  rw [current, basisInner_eq_sum _ (Finset.subset_univ _)]
  rfl

/-- **The derivative of the density** is `2 i Im ⟨ψ, E_X ψ⟩`, for a Hermitian generator `X`. -/
theorem hasLinkDeriv_density [DecidableEq E] (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (e : E)
    {X : lieAlgebra D} (hX : X.val.IsHermitian)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    HasLinkDeriv e X (fun u ↦ (density bM ψ u : ℂ))
      fun u ↦ 2 * Complex.I * ((current bM e X ψ u).im : ℂ) := by
  have h : ∀ m, HasLinkDeriv e X (fun u ↦ (Basis.piTensorProduct bM).coord m (value u ψ))
      fun u ↦ (Basis.piTensorProduct bM).coord m (value u (linkGen _ e X ψ)) := fun m ↦
    HasLinkDeriv.map (N := ⨂[ℂ] v, MM v) ⟨ψ, fun _ ↦ rfl, fun _ ↦ rfl⟩ _
  refine (HasLinkDeriv.sum Finset.univ fun m _ ↦ ((h m).star hU hX).mul (h m)).congr
    (fun u ↦ (ofReal_density bM ψ u).symm) fun u ↦ ?_
  have h1 : (2 * Complex.I * ((current bM e X ψ u).im : ℂ)) =
      current bM e X ψ u - star (current bM e X ψ u) := by
    rw [← starRingEnd_apply, Complex.sub_conj]
    push_cast
    ring
  rw [h1, current, star_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_mul', star_star]
  ring

/-- **The density of a gauge-invariant state is gauge invariant**, for unitary matter. -/
theorem density_gauge [DecidableEq E] {Λ : Lattice V E}
    {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
    (hM : ∀ v g, IsAdjoint (bM v) ((matter v).charge g) ((matter v).charge g⁻¹))
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hψ : ψ ∈ (system Λ matter).physical)
    (h : V → G) (u : E → G) :
    density bM ψ (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) = density bM ψ u := by
  have h1 := value_gauge (Λ := Λ) matter h u ψ
  rw [((system Λ matter).mem_physical_iff ψ).1 hψ h] at h1
  rw [← Complex.ofReal_inj, ofReal_density_eq_basisInner, ofReal_density_eq_basisInner, h1,
    basisInner_gauge_gauge hM]

section Integral

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] (hD : Continuous D)

include hD

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_density (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    Continuous (density bM ψ) :=
  continuous_finsetSum _ fun m _ ↦
    (continuous_component hD ((Basis.piTensorProduct bM).coord m) ψ).norm.pow 2

theorem integrable_density (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    Integrable (density bM ψ) (Measure.pi fun _ ↦ μ) :=
  integrable_finsetSum _ fun m _ ↦
    (memLp_component μ hD ((Basis.piTensorProduct bM).coord m) ψ 2).integrable_norm_pow
      two_ne_zero

/-- The norm of a state is the integral of its density. -/
theorem latticeInner_self_eq_integral_density
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner bM μ ψ ψ = ((∫ u, density bM ψ u ∂Measure.pi fun _ ↦ μ : ℝ) : ℂ) := by
  rw [latticeInner_eq_integral bM μ hD, ← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦
    (ofReal_density_eq_basisInner bM ψ u).symm)

/-- **The electric energy as an integral of squares of derivatives.** -/
theorem latticeInner_electric_eq_integral [DecidableEq E] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure]
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (Λ : Lattice V E)
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
    (hT : ∀ a, (T a).val.IsHermitian) (a : E → ℝ)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner bM μ ψ ((system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ) =
      ((∫ u, ∑ i : E × ι, a i.1 * density bM (linkGen _ i.1 (T i.2) ψ) u
        ∂Measure.pi fun _ ↦ μ : ℝ) : ℂ) := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  have hI := latticeInner_eq_basisInner (E := E) bM μ hD hU hb
  have hadj : ∀ e (j : ι), IsAdjoint (productBasis bM fun _ : E ↦ b)
      ((system Λ matter).linkEmb e (leftGen D (T j)))
      ((system Λ matter).linkEmb e (leftGen D (T j))) := fun e j ↦
    GaugeSystem.isAdjoint_linkEmb fun f f' ↦ by
      rw [← hb, ← hb, haarInner_leftGen μ hD hU (hT j)]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_density bM μ hD _).const_mul _,
    Fintype.sum_prod_type, Complex.ofReal_sum, GaugeSystem.electric, LinearMap.sum_apply, hI,
    map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, casimir, map_sum, LinearMap.sum_apply, map_sum,
    smul_eq_mul, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, Complex.ofReal_mul, ← latticeInner_self_eq_integral_density bM μ hD, hI,
    map_mul, mul_apply_eq_comp, ← hadj]
  rfl

end Integral

/-! ### The potential -/

omit [Fintype E] [DecidableEq V] [Fintype V] in
variable (D) in
/-- The magnetic energy `Σ_p 2 Re (β_p Tr D(U_p))` at a configuration of the links. -/
def magneticEnergy (Λ : Lattice V E) {P : Type*} [Fintype P] (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (u : E → G) : ℝ :=
  2 * ∑ p, (β p * (D ((plaq p).2.holonomy u)).trace).re

section Magnetic

variable [DecidableEq E] {P : Type*} [Fintype P]

omit [Fintype V] in
/-- The magnetic term multiplies by the magnetic energy. -/
theorem value_couplingHamiltonian (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (Λ : Lattice V E)
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {ι : Type*} [Fintype ι] (T : ι → lieAlgebra D)
    (a : E → ℝ) (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    value u (couplingHamiltonian Λ matter T a β plaq ψ) =
      value u ((system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ) +
        (magneticEnergy D Λ β plaq u : ℂ) • value u ψ := by
  have htr : ∀ g, (D g⁻¹).trace = star (D g).trace := fun g ↦ by
    simp only [Matrix.trace, Matrix.diag, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_inv_apply_eq_star D (hU g) i i
  rw [couplingHamiltonian, LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum,
    magneticEnergy, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_smul]
  refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
    value_wilsonLoop, value_wilsonLoop, Lattice.Path.holonomy_reverse, htr, smul_smul, smul_smul,
    ← add_smul]
  congr 1
  rw [← star_mul', ← starRingEnd_apply, Complex.add_conj]
  push_cast
  ring

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD

omit [MeasurableSpace G] [BorelSpace G] [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] in
/-- The magnetic energy is bounded. -/
theorem exists_abs_magneticEnergy_le (Λ : Lattice V E) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) :
    ∃ B, 0 ≤ B ∧ ∀ u : E → G, |magneticEnergy D Λ β plaq u| ≤ B := by
  have h : Continuous (magneticEnergy D Λ β plaq) :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦ Complex.continuous_re.comp
      (continuous_const.mul (hD.comp (continuous_holonomy (plaq p).2)).matrix_trace))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun u ↦ (hB u (Set.mem_univ u)).trans (le_max_left _ _)⟩

include hU

omit [DecidableEq E] in
theorem integrable_magneticEnergy_mul_density (Λ : Lattice V E)
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    Integrable (fun u ↦ magneticEnergy D Λ β plaq u * density bM ψ u)
      (Measure.pi fun _ ↦ μ) := by
  classical
  have h : ∀ u : E → G, magneticEnergy D Λ β plaq u * density bM ψ u =
      (∑ m, star ((Basis.piTensorProduct bM).coord m (value u ψ)) *
        (Basis.piTensorProduct bM).coord m (value u (couplingHamiltonian Λ matter
          (Empty.elim : Empty → lieAlgebra D) (fun _ ↦ 0) β plaq ψ))).re := fun u ↦ by
    have h0 : (system Λ matter).electric (fun _ : E ↦ ((0 : ℝ) : ℂ) •
        casimir (Empty.elim : Empty → lieAlgebra D)) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by rw [Complex.ofReal_zero, zero_smul, map_zero]
    rw [value_couplingHamiltonian hU, h0, LinearMap.zero_apply, map_zero, zero_add]
    simp only [map_smul, smul_eq_mul, mul_left_comm _ (magneticEnergy D Λ β plaq u : ℂ)]
    rw [← Finset.mul_sum, ← ofReal_density, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [h]
  exact (integrable_finsetSum _ fun m _ ↦ integrable_star_component_mul μ hD
    ((Basis.piTensorProduct bM).coord m) ((Basis.piTensorProduct bM).coord m) _ _).re

/-- **The energy as an integral over the configurations.** -/
theorem re_latticeInner_couplingHamiltonian [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {ι : Type*} [Fintype ι]
    {T : ι → lieAlgebra D} (hT : ∀ a, (T a).val.IsHermitian) (a : E → ℝ) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (latticeInner bM μ ψ (couplingHamiltonian Λ matter T a β plaq ψ)).re =
      ∫ u, ∑ i : E × ι, a i.1 * density bM (linkGen _ i.1 (T i.2) ψ) u
          ∂Measure.pi (fun _ ↦ μ) +
        ∫ u, magneticEnergy D Λ β plaq u * density bM ψ u ∂Measure.pi fun _ ↦ μ := by
  have h1 : latticeInner bM μ ψ (couplingHamiltonian Λ matter T a β plaq ψ) =
      latticeInner bM μ ψ ((system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ) +
        ((∫ u, magneticEnergy D Λ β plaq u * density bM ψ u ∂Measure.pi fun _ ↦ μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, latticeInner_eq_integral bM μ hD,
      latticeInner_eq_integral bM μ hD, ← integral_add]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      beta_reduce
      rw [value_couplingHamiltonian hU, map_add, map_smul, Complex.ofReal_mul,
        ofReal_density_eq_basisInner, smul_eq_mul]
    · simp only [basisInner_eq_sum _ (Finset.subset_univ _)]
      exact integrable_finsetSum _ fun m _ ↦ integrable_star_component_mul μ hD
        ((Basis.piTensorProduct bM).coord m) ((Basis.piTensorProduct bM).coord m) _ _
    · exact (integrable_magneticEnergy_mul_density bM μ hD hU Λ matter β plaq ψ).ofReal
  rw [h1, latticeInner_electric_eq_integral bM μ hD hU Λ matter hT a ψ, ← Complex.ofReal_add,
    Complex.ofReal_re]

end Magnetic

/-! ### The trial state -/

/-- **The modulus of a state as a trial state**: for a gauge-invariant state `ψ` with matter and a
real polynomial `q` there is a gauge-invariant state of the pure theory with the wave function
`q(|ψ|²)`. -/
theorem exists_modulusState [DecidableEq E] (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {Λ : Lattice V E}
    {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
    (hM : ∀ v g, IsAdjoint (bM v) ((matter v).charge g) ((matter v).charge g⁻¹))
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hψ : ψ ∈ (system Λ matter).physical)
    (q : Polynomial ℝ) :
    ∃ φ ∈ (system Λ (noMatter V D)).physical,
      (∀ u, density (noMatterBasis V) φ u = q.eval (density bM ψ u) ^ 2) ∧
      ∀ (e : E) (X : lieAlgebra D), X.val.IsHermitian → ∀ u,
        density (noMatterBasis V) (linkGen _ e X φ) u =
          (2 * q.derivative.eval (density bM ψ u) * (current bM e X ψ u).im) ^ 2 := by
  set o : ⨂[ℂ] _ : V, ℂ := Basis.piTensorProduct (noMatterBasis V) fun _ ↦ () with ho
  have hev : ∀ (p : Polynomial ℝ) (r : ℝ),
      (p.map Complex.ofRealHom).eval (r : ℂ) = ((p.eval r : ℝ) : ℂ) := fun p r ↦
    Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := p) r
  have hder : ∀ (e : E) (X : lieAlgebra D), X.val.IsHermitian →
      HasLinkDeriv e X (fun u : E → G ↦ ((q.eval (density bM ψ u) : ℝ) : ℂ) • o) fun u ↦
        (((q.derivative.eval (density bM ψ u) : ℝ) : ℂ) *
          (2 * Complex.I * ((current bM e X ψ u).im : ℂ))) • o := fun e X hX ↦
    (((hasLinkDeriv_density bM hU e hX ψ).polynomial (q.map Complex.ofRealHom)).map
      (LinearMap.toSpanSingleton ℂ _ o)).congr (fun u ↦ by
        rw [hev, LinearMap.toSpanSingleton_apply]) fun u ↦ by
        rw [Polynomial.derivative_map, hev, LinearMap.toSpanSingleton_apply]
  obtain ⟨φ, hφ⟩ := HasLinkDeriv.isRegular fun e ↦ hder e 0 (by
    rw [ZeroMemClass.coe_zero]
    exact Matrix.isHermitian_zero)
  have hdens : ∀ (z : ℂ) (χ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G),
      value u χ = z • o → density (noMatterBasis V) χ u = ‖z‖ ^ 2 := fun z χ u h ↦ by
    rw [density, h, Fintype.sum_unique, map_smul, ho, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, ite_eq_left (Subsingleton.elim _ _),
      smul_eq_mul, mul_one]
  refine ⟨φ, ((system Λ (noMatter V D)).mem_physical_iff φ).2 fun g ↦ value_ext fun u ↦ ?_,
    fun u ↦ ?_, fun e X hX u ↦ ?_⟩
  · rw [value_gauge, hφ, hφ]
    beta_reduce
    rw [density_gauge bM hM hψ, map_smul, coe_gauge_matterSystem,
      map_noMatter_charge]
  · rw [hdens _ φ u (hφ u), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [hdens _ _ u ((hder e X hX).value_linkGen hφ u)]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
      Complex.norm_ofNat, mul_one, mul_pow, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    ring

/-! ### The comparison of the energies -/

section Comparison

variable [DecidableEq E] {P : Type*} [Fintype P] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (Λ : Lattice V E)
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  (hT : ∀ a, (T a).val.IsHermitian) {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x)

include hD hU hT ha

/-- The energies of the gauge-invariant states are bounded below, for all couplings with
`a_e ≥ 0`. -/
theorem bddBelow_physicalEnergies_couplingHamiltonian :
    BddBelow (physicalEnergies Λ matter bM μ (couplingHamiltonian Λ matter T a β plaq)) := by
  obtain ⟨B, -, hB⟩ := exists_abs_magneticEnergy_le hD Λ β plaq
  refine ⟨-B, ?_⟩
  rintro _ ⟨Ψ, -, hne, rfl⟩
  rw [le_div_iff₀ (re_latticeInner_self_pos μ hD hU bM hne),
    re_latticeInner_couplingHamiltonian bM μ hD hU Λ matter hT,
    latticeInner_self_eq_integral_density bM μ hD, Complex.ofReal_re, ← integral_const_mul]
  refine le_add_of_nonneg_of_le (integral_nonneg fun u ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ha _) (density_nonneg _ _ _)) (integral_mono
      ((integrable_density bM μ hD Ψ).const_mul _)
      (integrable_magneticEnergy_mul_density bM μ hD hU Λ matter β plaq Ψ) fun u ↦ ?_)
  exact mul_le_mul_of_nonneg_right (abs_le.1 (hB u)).1 (density_nonneg _ _ _)

/-- **The energy of a state with matter is at least the vacuum energy plus the energy of its
current**: if `Σ_{e,a} a_e (Re ⟨ψ, E_{T_a} ψ⟩)² ≥ c |ψ|⁴` at every configuration, the energy of `ψ`
exceeds every lower bound `t` for the energies of the gauge-invariant states of the pure theory by
`c`. The trial states of the pure theory are polynomials in `|ψ|²` close to `|ψ|`. -/
theorem add_mul_le_re_latticeInner_of_current
    (hM : ∀ v g, IsAdjoint (bM v) ((matter v).charge g) ((matter v).charge g⁻¹))
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hψ : ψ ∈ (system Λ matter).physical)
    {c t : ℝ} (hc : ∀ u, c * density bM ψ u ^ 2 ≤
      ∑ i : E × ι, a i.1 * (current bM i.1 (T i.2) ψ u).re ^ 2)
    (ht : t ∈ lowerBounds (physicalEnergies Λ (noMatter V D) (noMatterBasis V) μ
      (couplingHamiltonian Λ (noMatter V D) T a β plaq))) :
    (t + c) * (latticeInner bM μ ψ ψ).re ≤
      (latticeInner bM μ ψ (couplingHamiltonian Λ matter T a β plaq ψ)).re := by
  set ν : Measure (E → G) := Measure.pi fun _ ↦ μ with hν
  obtain ⟨B, hB0, hB⟩ := exists_abs_magneticEnergy_le hD Λ β plaq
  obtain ⟨M, hM0, hMb⟩ : ∃ M, 0 ≤ M ∧ ∀ u, density bM ψ u ≤ M := by
    obtain ⟨M, h⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_density bM hD ψ).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun u ↦
      (le_abs_self _).trans ((h u (Set.mem_univ u)).trans (le_max_left _ _))⟩
  rw [re_latticeInner_couplingHamiltonian bM μ hD hU Λ matter hT,
    latticeInner_self_eq_integral_density bM μ hD, Complex.ofReal_re]
  set ρ := density bM ψ with hρ
  set K : (E → G) → ℝ := fun u ↦ ∑ i : E × ι, a i.1 * density bM (linkGen _ i.1 (T i.2) ψ) u
  set W := magneticEnergy D Λ β plaq
  have hρi : Integrable ρ ν := integrable_density bM μ hD ψ
  have hKi : Integrable K ν :=
    integrable_finsetSum _ fun i _ ↦ (integrable_density bM μ hD _).const_mul _
  have hWi : Integrable (fun u ↦ W u * ρ u) ν :=
    integrable_magneticEnergy_mul_density bM μ hD hU Λ matter β plaq ψ
  -- the inequality up to an error proportional to `δ`
  have key : ∀ δ > 0, t * ∫ u, ρ u ∂ν ≤ ∫ u, K u ∂ν - c * ∫ u, ρ u ∂ν + ∫ u, W u * ρ u ∂ν +
      δ * (∫ u, K u ∂ν - c * ∫ u, ρ u ∂ν + (|t| + B) * ν.real Set.univ) := by
    intro δ hδ
    obtain ⟨q, hq⟩ := exists_polynomial_sq_near hM0 hδ
    replace hq := fun u ↦ hq (ρ u) ⟨density_nonneg bM ψ u, hMb u⟩
    obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_modulusState bM hU hM hψ q
    have hE : t * ∫ u, density (noMatterBasis V) φ u ∂ν ≤
        ∫ u, ∑ i : E × ι, a i.1 * density (noMatterBasis V) (linkGen _ i.1 (T i.2) φ) u ∂ν +
          ∫ u, W u * density (noMatterBasis V) φ u ∂ν := by
      rw [← re_latticeInner_couplingHamiltonian (noMatterBasis V) μ hD hU Λ (noMatter V D) hT,
        ← Complex.ofReal_re (∫ u, _ ∂ν),
        ← latticeInner_self_eq_integral_density (noMatterBasis V) μ hD]
      by_cases h0 : φ = 0
      · subst h0
        rw [map_zero, (latticeInner_self_eq_zero (noMatterBasis V) μ hD hU).2 rfl,
          Complex.zero_re, mul_zero]
      · exact (le_div_iff₀ (re_latticeInner_self_pos μ hD hU _ h0)).1 (ht ⟨φ, hφ, h0, rfl⟩)
    have hφi : Integrable (density (noMatterBasis V) φ) ν := integrable_density _ μ hD φ
    have hWφ : Integrable (fun u ↦ W u * density (noMatterBasis V) φ u) ν :=
      integrable_magneticEnergy_mul_density _ μ hD hU Λ (noMatter V D) β plaq φ
    -- the norm
    have h1 : t * ∫ u, ρ u ∂ν - |t| * δ * ν.real Set.univ ≤
        t * ∫ u, density (noMatterBasis V) φ u ∂ν := by
      rw [← integral_const_mul, ← integral_const_mul, ← smul_eq_mul (b := ν.real Set.univ),
        smul_eq_mul, mul_comm _ (ν.real Set.univ), ← smul_eq_mul, ← integral_const,
        ← integral_sub (hρi.const_mul _) (integrable_const _)]
      refine integral_mono ((hρi.const_mul _).sub (integrable_const _)) (hφi.const_mul _)
        fun u ↦ ?_
      have h2 := abs_le.1 ((abs_mul t _).trans_le
        (mul_le_mul_of_nonneg_left (hq u).1 (abs_nonneg t)))
      rw [hφ0]
      linarith [h2.1]
    -- the magnetic energy
    have h2 : ∫ u, W u * density (noMatterBasis V) φ u ∂ν ≤
        ∫ u, W u * ρ u ∂ν + B * δ * ν.real Set.univ := by
      rw [mul_comm _ (ν.real Set.univ), ← smul_eq_mul (a := ν.real Set.univ), ← integral_const,
        ← integral_add hWi (integrable_const _)]
      refine integral_mono hWφ (hWi.add (integrable_const _)) fun u ↦ ?_
      have h2 := abs_le.1 ((abs_mul (W u) _).trans_le
        (mul_le_mul (hB u) (hq u).1 (abs_nonneg _) hB0))
      rw [hφ0]
      linarith [h2.2]
    -- the electric energy
    have h3 : ∫ u, ∑ i : E × ι, a i.1 * density (noMatterBasis V) (linkGen _ i.1 (T i.2) φ) u ∂ν ≤
        (1 + δ) * (∫ u, K u ∂ν - c * ∫ u, ρ u ∂ν) := by
      rw [← integral_const_mul, ← integral_sub hKi (hρi.const_mul _), ← integral_const_mul]
      refine integral_mono
        (integrable_finsetSum _ fun i _ ↦ (integrable_density _ μ hD _).const_mul _)
        ((hKi.sub (hρi.const_mul _)).const_mul _) fun u ↦ ?_
      simp only [hφ1 _ _ (hT _)]
      exact modulus_kinetic_le (a := fun i : E × ι ↦ a i.1) (fun i ↦ ha _) _
        (fun i m ↦ (Basis.piTensorProduct bM).coord m (value u (linkGen _ i.1 (T i.2) ψ)))
        (hq u).2 (hc u)
    linarith
  by_contra hcon
  rw [not_le] at hcon
  set A := ∫ u, K u ∂ν - c * ∫ u, ρ u ∂ν + (|t| + B) * ν.real Set.univ
  set g := (t + c) * ∫ u, ρ u ∂ν - (∫ u, K u ∂ν + ∫ u, W u * ρ u ∂ν)
  have hg : 0 < g := sub_pos.2 hcon
  have h4 := key (g / (2 * (|A| + 1))) (by positivity)
  have h5 : g / (2 * (|A| + 1)) * A ≤ g / 2 := by
    calc _ ≤ g / (2 * (|A| + 1)) * (|A| + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self A).trans (by linarith)) (by positivity)
      _ = g / 2 := by field_simp
  linarith

end Comparison

end Density

end YangMills

end LGT

end
