/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CutPotential
import LGTLean.Models.YangMills.ModulusEnergy
import LGTLean.Models.YangMills.StaticPotential

/-!
# The Coulomb energy as a lower bound for the energy of static charges

Let the gauge group contain the scalar phases, as `U(N)` does. The electric field `E_e` of the
scalar generator is then a conserved flux: on a gauge-invariant state with static charges `q_v` it
obeys the Gauss law of electrodynamics, whatever the other components of the field do. By Thomson's
principle the energy of its current is at least the Coulomb energy of the charges, and by the
comparison of `LGTLean/Models/YangMills/ModulusEnergy.lean` this energy adds to the energy of the
vacuum. For the Hamiltonian `Σ_e a_e E_e² + ` (magnetic term), on every finite lattice, for every
choice of plaquettes and **at every coupling**,

`E(q) ≥ E₀ + (Σ_v q_v h_v)² / (2 N C)`  if  `Σ_e (h(src e) - h(dst e))² / a_e ≤ C`

(`LGT.YangMills.groundEnergy_add_coulomb_le`). For a static quark and a static antiquark separated
by disjoint cuts with at most `A_0, …, A_{R-1}` links, and `a_e = g²/2`,

`E(x, y) ≥ E₀ + (g²/(4N)) Σ_{k<R} 1/A_k`

(`LGT.YangMills.groundEnergy_add_sum_cut_le_quarkPair`). Lattices are in
`LGTLean/Models/YangMills/PlanarConfinement.lean`. The argument does not apply to `SU(N)`, whose
centre is finite.

*Source.* Not in the sources of this library. In the Euclidean formulation the logarithmic bound in
three dimensions for such groups is classical: J. Glimm and A. Jaffe, Phys. Lett. B 66 (1977) 67,
for `U(1)`; J. Fröhlich, Phys. Lett. B 83 (1979) 195, Corollary 2; a short proof is in S.
Chatterjee, arXiv:2602.00436, Theorem 3.1.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

section Central

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜}

/-- **The electric field of a scalar generator is the same on the left and on the right**, up to
the sign: `E^R_1 = -E^L_1`. -/
theorem rightGen_of_val_eq_one {X : lieAlgebra D} (hX : X.val = 1) :
    rightGen D X = -leftGen D X :=
  LinearMap.ext fun f ↦ ext fun g ↦ by
    have h : Ad D g X = X := Subtype.ext (by
      rw [coe_Ad, hX, Matrix.mul_one, ← map_mul, mul_inv_cancel, map_one])
    rw [rightGen_apply_apply, h]
    rfl

/-- The coefficients of the scalar generator `1` in a colour basis: `1 = Σ_a c_a T_a` with real
`c_a` and `Σ_a c_a² = 2 N`, for Hermitian generators. -/
theorem IsColourBasis.exists_sum_smul_eq_one {G : Type*} [Group G] {D : G →* Matrix n n ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) {X : lieAlgebra D} (hX : X.val = 1) :
    ∃ c : ι → ℝ, X = ∑ a, (c a : ℂ) • T a ∧ ∑ a, c a ^ 2 = 2 * Fintype.card n := by
  have htr : ∀ a, (((T a).val.trace.re : ℝ) : ℂ) = (T a).val.trace := fun a ↦
    Complex.conj_eq_iff_re.1 (by rw [starRingEnd_apply, ← trace_conjTranspose, (hTh a).eq])
  have hsum := hT.eq_sum X
  simp only [hX, Matrix.one_mul] at hsum
  refine ⟨fun a ↦ 2 * (T a).val.trace.re, ?_, ?_⟩
  · refine hsum.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [Complex.ofReal_mul, htr, Complex.ofReal_ofNat]
  · have h1 := congrArg (fun X : lieAlgebra D ↦ X.val.trace) hsum
    have h2 : (∑ a, (2 * (T a).val.trace) • T a : lieAlgebra D).val =
        ∑ a, (2 * (T a).val.trace) • (T a).val :=
      map_sum (lieAlgebra D).toSubmodule.subtype _ _
    simp only [hX, h2, Matrix.trace_one, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] at h1
    rw [← Complex.ofReal_inj]
    push_cast
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [htr]
      ring

end Central

end RepFunctions

namespace YangMills

open RepFunctions

section Current

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*} [∀ v, Fintype (κM v)]
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- The function `⟨ψ, E_X ψ⟩` is linear in `X`. -/
theorem current_sum_smul (e : E) {ι : Type*} [Fintype ι] (c : ι → ℂ) (T : ι → lieAlgebra D)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    current bM e (∑ a, c a • T a) ψ u = ∑ a, c a * current bM e (T a) ψ u := by
  have h : linkGen (⨂[ℂ] v, MM v) e (∑ a, c a • T a) =
      ∑ a, c a • linkGen (⨂[ℂ] v, MM v) e (T a) := by
    let F : lieAlgebra D →ₗ[ℂ] Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
      LinearMap.lTensorHom _ ∘ₗ (siteEnd (M := fun _ : E ↦ Space D) e).toLinearMap ∘ₗ leftGenₗ D
    exact (map_sum F _ _).trans (Finset.sum_congr rfl fun a _ ↦ map_smul F _ _)
  simp only [current_eq_basisInner, h, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, smul_eq_mul]

/-- **Summation by parts in the Gauss law**: for the scalar generator `1`, static charges `q_v` and
a function `h` on the vertices, `Σ_e (h(src e) - h(dst e)) ⟨ψ, E_{1,e} ψ⟩ = -(Σ_v q_v h_v) |ψ|²`
at every configuration. -/
theorem sum_sub_mul_current {Λ : Lattice V E} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
    {Q : ∀ v, lieAlgebra D →ₗ[ℂ] Module.End ℂ (MM v)} {X : lieAlgebra D} (hX : X.val = 1)
    {q : V → ℝ} (hQ : ∀ v, Q v X = (q v : ℂ) • 1)
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ∀ v, gauss Λ matter Q v X ψ = 0) (h : V → ℝ) (u : E → G) :
    ∑ e, (h (Λ.src e) - h (Λ.dst e)) * (current bM e X ψ u).re =
      -((∑ v, q v * h v) * density bM ψ u) := by
  have h1 : ∀ v, (∑ e with Λ.src e = v, linkGen (⨂[ℂ] v, MM v) e X ψ) -
      (∑ e with Λ.dst e = v, linkGen (⨂[ℂ] v, MM v) e X ψ) + (q v : ℂ) • ψ = 0 := fun v ↦ by
    have h2 := hψ v
    rw [gauss_apply, GaugeSystem.gauss, hQ, rightGen_of_val_eq_one hX, map_smul, map_one] at h2
    simp only [map_neg, Finset.sum_neg_distrib, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, one_apply_eq_self] at h2
    rwa [← sub_eq_add_neg] at h2
  have h2 : ∑ e, ((h (Λ.src e) - h (Λ.dst e) : ℝ) : ℂ) • linkGen (⨂[ℂ] v, MM v) e X ψ =
      -(((∑ v, q v * h v : ℝ) : ℂ) • ψ) := by
    have h3 := Finset.sum_eq_zero fun v (_ : v ∈ Finset.univ) ↦
      (congrArg ((h v : ℂ) • ·) (h1 v)).trans (smul_zero _)
    have h4 : ∀ p : E → V, ∑ v, (h v : ℂ) • ∑ e with p e = v, linkGen (⨂[ℂ] v, MM v) e X ψ =
        ∑ e, (h (p e) : ℂ) • linkGen (⨂[ℂ] v, MM v) e X ψ := fun p ↦ by
      simp only [Finset.smul_sum, Finset.sum_filter, smul_ite, smul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h4] at h3
    rw [eq_neg_iff_add_eq_zero, ← h3, Complex.ofReal_sum, Finset.sum_smul]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, sub_smul, Finset.sum_sub_distrib,
      smul_smul, mul_comm (h _ : ℂ) (q _ : ℂ)]
  have h3 := congrArg (fun χ ↦ (basisInner (Basis.piTensorProduct bM) (value u ψ)
    (value u χ)).re) h2
  simp only [map_sum, map_smul, map_neg, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul,
    ← current_eq_basisInner, Complex.neg_re, ← ofReal_density_eq_basisInner,
    Complex.ofReal_re] at h3
  exact h3

/-- **The energy of the current is at least the Coulomb energy of the charges** (Thomson's
principle): at every configuration,
`Σ_{e,a} a_e (Re ⟨ψ, E_{T_a} ψ⟩)² ≥ (Σ_v q_v h_v)² / (2 N Σ_e (h(src e) - h(dst e))²/a_e) |ψ|⁴`. -/
theorem coulomb_le_sum_current_sq {Λ : Lattice V E} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian)
    {Q : ∀ v, lieAlgebra D →ₗ[ℂ] Module.End ℂ (MM v)} {X : lieAlgebra D} (hX : X.val = 1)
    {q : V → ℝ} (hQ : ∀ v, Q v X = (q v : ℂ) • 1) {a : E → ℝ} (ha : ∀ e, 0 < a e)
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ∀ v, gauss Λ matter Q v X ψ = 0) {h : V → ℝ} {C : ℝ}
    (hC : ∑ e, (h (Λ.src e) - h (Λ.dst e)) ^ 2 / a e ≤ C) (u : E → G) :
    (∑ v, q v * h v) ^ 2 / (2 * Fintype.card n * C) * density bM ψ u ^ 2 ≤
      ∑ i : E × ι, a i.1 * (current bM i.1 (T i.2) ψ u).re ^ 2 := by
  obtain ⟨c, hc, hc2⟩ := hT.exists_sum_smul_eq_one hTh hX
  set S := ∑ i : E × ι, a i.1 * (current bM i.1 (T i.2) ψ u).re ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha _).le (sq_nonneg _)
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun e _ ↦ div_nonneg (sq_nonneg _) (ha e).le).trans hC
  -- the colours
  have h1 : ∀ e, (current bM e X ψ u).re ^ 2 ≤
      2 * Fintype.card n * ∑ j, (current bM e (T j) ψ u).re ^ 2 := fun e ↦ by
    rw [hc, current_sum_smul, Complex.re_sum, ← hc2]
    simp only [Complex.re_ofReal_mul]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- the links
  have h2 : ((∑ v, q v * h v) * density bM ψ u) ^ 2 ≤
      C * ∑ e, a e * (current bM e X ψ u).re ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC
      (Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (sq_nonneg _)))
    rw [← neg_sq, ← sum_sub_mul_current bM hX hQ hψ h u]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun e _ ↦ div_nonneg (sq_nonneg _) (ha e).le)
      (fun e _ ↦ mul_nonneg (ha e).le (sq_nonneg _)) fun e _ ↦ le_of_eq ?_
    have := (ha e).ne'
    field_simp
  have h3 : ∑ e, a e * (current bM e X ψ u).re ^ 2 ≤ 2 * Fintype.card n * S := by
    rw [hS, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    change _ ≤ _ * ∑ j, a e * (current bM e (T j) ψ u).re ^ 2
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h1 e) (ha e).le
  rw [div_mul_eq_mul_div, ← mul_pow]
  refine div_le_of_le_mul₀ (by positivity) hS0 (h2.trans ?_)
  calc _ ≤ C * (2 * Fintype.card n * S) := mul_le_mul_of_nonneg_left h3 hC0
    _ = _ := by ring

end Current

/-! ### The energy of static charges -/

section Energy

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {D : G →* Matrix n n ℂ} (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
  {γ : ℝ → G} (hγ : IsOneParameter D 1 γ) {a : E → ℝ} (ha : ∀ e, 0 < a e)
  {P : Type*} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

include hD hU hT hγ ha

/-- **The Coulomb energy is a lower bound for the energy of static charges, at every coupling.** -/
theorem groundEnergy_add_coulomb_le {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type*}
    [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    (hM : ∀ v g, IsAdjoint (bM v) ((matter v).charge g) ((matter v).charge g⁻¹)) {q : V → ℝ}
    (hq : ∀ v t (m : MM v), ((matter v).charge (γ t) : Module.End ℂ (MM v)) m =
      Complex.exp (q v * t * Complex.I) • m) {h : V → ℝ} {C : ℝ}
    (hC : ∑ e, (h (Λ.src e) - h (Λ.dst e)) ^ 2 / a e ≤ C) {ε : ℝ}
    (hε : ε ∈ physicalEnergies Λ matter bM μ (couplingHamiltonian Λ matter T a β plaq)) :
    groundEnergy Λ (noMatter V D) (noMatterBasis V) μ
        (couplingHamiltonian Λ (noMatter V D) T a β plaq) +
      (∑ v, q v * h v) ^ 2 / (2 * Fintype.card n * C) ≤ ε := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hH : couplingHamiltonian Λ matter T a β plaq =
      couplingHamiltonian Λ matter T' a β plaq := by
    rw [couplingHamiltonian, couplingHamiltonian, casimir_eq_casimir hT hT']
  have hH₀ : couplingHamiltonian Λ (noMatter V D) T a β plaq =
      couplingHamiltonian Λ (noMatter V D) T' a β plaq := by
    rw [couplingHamiltonian, couplingHamiltonian, casimir_eq_casimir hT hT']
  obtain ⟨ψ, hψ, hne, rfl⟩ := hε
  rw [hH, hH₀, le_div_iff₀ (re_latticeInner_self_pos μ hD hU bM hne)]
  let X : lieAlgebra D := ⟨1, hγ.mem_lieAlgebra⟩
  let Q : ∀ v, lieAlgebra D →ₗ[ℂ] Module.End ℂ (MM v) := fun v ↦
    ((Matrix.traceLinearMap n ℂ ℂ).comp (lieAlgebra D).toSubmodule.subtype).smulRight
      (((q v : ℂ) / Fintype.card n) • (1 : Module.End ℂ (MM v)))
  have hQ : ∀ v, Q v X = (q v : ℂ) • 1 := fun v ↦ by
    change (Matrix.trace (1 : Matrix n n ℂ)) • (((q v : ℂ) / Fintype.card n) •
      (1 : Module.End ℂ (MM v))) = _
    rw [Matrix.trace_one, smul_smul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  have hflow : ∀ v, IsFlowGenerator (fun t ↦ ((matter v).charge (γ t) : Module.End ℂ (MM v)))
      (Complex.I • Q v ⟨1, hγ.mem_lieAlgebra⟩) := fun v ψ ↦ by
    have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (q v * t * Complex.I))
        (Complex.exp (q v * t * Complex.I) * (q v * Complex.I)) t := fun t ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (q v : ℂ) * t * Complex.I) (q v * Complex.I) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (q v : ℂ)).mul_const
          Complex.I
      exact h1.cexp
    have h2 := HasCurveDeriv.smul_const hc ψ
    refine (congrArg₂ HasCurveDeriv (funext fun t ↦ hq v t ψ) (funext fun t ↦ ?_)).mpr h2
    change ((matter v).charge (γ t) : Module.End ℂ (MM v)) (Complex.I • Q v X ψ) = _
    rw [hQ, hq, LinearMap.smul_apply, one_apply_eq_self, smul_smul, smul_smul, mul_assoc,
      mul_comm Complex.I (q v : ℂ)]
  exact add_mul_le_re_latticeInner_of_current bM μ hD hU Λ matter hTh (fun e ↦ (ha e).le) β plaq hM
    hψ (fun u ↦ coulomb_le_sum_current_sq bM hT' hTh (X := X) rfl hQ ha
      (fun v ↦ gauss_eq_zero_of_mem_physical Λ matter hγ hγ.mem_lieAlgebra hflow hψ v) hC u)
    fun s hs ↦ csInf_le (bddBelow_physicalEnergies_couplingHamiltonian (noMatterBasis V) μ hD hU Λ
      (noMatter V D) hTh (fun e ↦ (ha e).le) β plaq) hs

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [Fintype V] hD hT hγ ha in
/-- The gauge transformations of a static quark and a static antiquark are unitary. -/
theorem isAdjoint_quarkPair_charge (x y v : V) (g : G) :
    IsAdjoint (pairBasis n x y v) ((quarkPair D x y v).charge g)
      ((quarkPair D x y v).charge g⁻¹) := by
  have h : ∀ (c : StaticColour) (g : G) (k l : c.Index n),
      star (c.hom D g l k) = c.hom D g⁻¹ k l := by
    intro c g k l
    cases c with
    | none =>
      have h1 : ∀ k l : PUnit, star ((1 : Matrix PUnit PUnit ℂ) l k) =
          (1 : Matrix PUnit PUnit ℂ) k l := fun k l ↦ by simp
      exact h1 k l
    | quark => exact (map_inv_apply_eq_star D (hU g) l k).symm
    | antiquark =>
      change star (D g⁻¹ k l) = D g⁻¹⁻¹ l k
      exact (map_inv_apply_eq_star D (hU g⁻¹) k l).symm
  classical
  refine isAdjoint_iff.2 fun k l ↦ ?_
  rw [pairBasis, Pi.basisFun_repr, Pi.basisFun_repr, Pi.basisFun_apply, Pi.basisFun_apply]
  refine (congrArg star (congrFun (Matter.static_charge_apply D _ g _) l)).trans
    (Eq.trans ?_ (congrFun (Matter.static_charge_apply D _ g⁻¹ _) k).symm)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  exact h _ g k l

/-- **The energy of a static quark and a static antiquark is at least the Coulomb energy, at every
coupling**, for the Hamiltonian with arbitrary couplings. -/
theorem groundEnergy_add_coulomb_le_quarkPair {x y : V} (hxy : x ≠ y) (p : Λ.Path x y)
    {h : V → ℝ} {C : ℝ} (hC : ∑ e, (h (Λ.src e) - h (Λ.dst e)) ^ 2 / a e ≤ C) :
    groundEnergy Λ (noMatter V D) (noMatterBasis V) μ
        (couplingHamiltonian Λ (noMatter V D) T a β plaq) +
      (h x - h y) ^ 2 / (2 * Fintype.card n * C) ≤
    groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
      (couplingHamiltonian Λ (quarkPair D x y) T a β plaq) := by
  refine le_csInf ⟨_, _, pairState_mem_physical Λ hxy p (pureVacuum_mem_physical Λ),
    pairState_pureVacuum_ne_zero Λ hD hU hxy p, rfl⟩ fun ε hε ↦ ?_
  let q : V → ℝ := fun v ↦ (if v = x then 1 else 0) - if v = y then 1 else 0
  have hq : ∀ v t (m : (pairColour x y v).Index n → ℂ),
      ((quarkPair D x y v).charge (γ t) : Module.End ℂ _) m =
        Complex.exp (q v * t * Complex.I) • m := fun v t m ↦ by
    have hz : D (γ t) = Complex.exp (t * Complex.I) • 1 := by
      rw [hγ.apply, smul_one_eq_diagonal, smul_one_eq_diagonal, Matrix.exp_diagonal]
      exact congrArg _ (funext fun _ ↦ by rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ])
    rw [quarkPair_charge_of_eq_smul (Complex.exp_ne_zero _) hz]
    congr 1
    rcases eq_or_ne v x with rfl | hx
    · rw [pairColour_left]
      simp [q, hxy, StaticColour.centralCharge]
    · rcases eq_or_ne v y with rfl | hy
      · rw [pairColour_right hxy]
        simp [q, hx, StaticColour.centralCharge, ← Complex.exp_neg]
      · rw [pairColour_of_ne hx hy]
        simp [q, hx, hy, StaticColour.centralCharge]
  have h1 := groundEnergy_add_coulomb_le hD hU Λ μ hT hγ ha β plaq (pairBasis n x y)
    (isAdjoint_quarkPair_charge hU x y) hq hC hε
  have h2 : ∑ v, q v * h v = h x - h y := by
    simp [q, sub_mul, Finset.sum_sub_distrib]
  rwa [h2] at h1

omit ha in
/-- **The static potential is at least a sum over disjoint cuts, at every coupling.** -/
theorem groundEnergy_add_sum_cut_le_quarkPair {g2 : ℝ} (hg : 0 < g2) {x y : V} (hxy : x ≠ y)
    (p : Λ.Path x y) {r : V → ℕ} {A : ℕ → ℝ} {R : ℕ}
    (hr : ∀ e, r (Λ.src e) ≤ r (Λ.dst e) + 1 ∧ r (Λ.dst e) ≤ r (Λ.src e) + 1) (hx : r x = 0)
    (hy : R ≤ r y) (hA : ∀ k < R, 0 < A k) (hcard : ∀ k < R, ((Λ.levelCut r k).card : ℝ) ≤ A k) :
    groundEnergy Λ (noMatter V D) (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq) +
      g2 / (4 * Fintype.card n) * ∑ k ∈ Finset.range R, (A k)⁻¹ ≤
    groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
      (staticHamiltonian Λ (quarkPair D x y) T g2 plaq) := by
  have h𝓔 := Lattice.sum_sq_cutPotential_le hr hA hcard
  set s := ∑ k ∈ Finset.range R, (A k)⁻¹ with hs
  have h1 := groundEnergy_add_coulomb_le_quarkPair hD hU Λ μ hT hγ (a := fun _ ↦ g2 / 2)
    (fun _ ↦ half_pos hg) (fun _ ↦ -(1 / (2 * (g2 : ℂ)))) plaq hxy p
    (h := Lattice.cutPotential r A R) (C := s / (g2 / 2)) (by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right h𝓔 (half_pos hg).le)
  rw [← staticHamiltonian_eq_couplingHamiltonian, ← staticHamiltonian_eq_couplingHamiltonian,
    staticHamiltonian_noMatter Λ hT, Lattice.cutPotential_of_eq_zero r A R hx,
    Lattice.cutPotential_of_le r A R hy, zero_sub, neg_sq, ← hs] at h1
  refine le_trans (add_le_add_right (le_of_eq ?_) _) h1
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rcases eq_or_ne s 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

end Energy

end YangMills

end LGT

end
