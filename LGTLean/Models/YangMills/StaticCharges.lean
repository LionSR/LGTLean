/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ShortestPath
import LGTLean.Models.YangMills.StaticQuarks
import LGTLean.Models.YangMills.StrongCouplingGap
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The energy of static charges of `SU(N)` at strong coupling

In the strong-coupling limit the Hamiltonian of the `SU(N)` theory is the electric energy
`H_E = (g²/2) Σ_e E_e²`. On the untruncated link space and any finite lattice, with
`C_F = (N² - 1)/(2N)`:

* if a central element of `SU(N)` acts nontrivially on the static charge at `x` and trivially on
  the matter of all vertices other than `x` and `y`, then every energy of a gauge-invariant state
  is at least `(g²/2) C_F dist(x, y)` (`LGT.YangMills.exists_eigenvalue_eq_and_le_static`), and
  `⟨Ψ, H_E Ψ⟩ ≥ (g²/2) C_F dist(x, y) ‖Ψ‖²` (`LGT.YangMills.mul_latticeInner_le_electric_static`);
* **for a static quark at `x` and a static antiquark at `y ≠ x` the least energy is
  `(g²/2) C_F dist(x, y)`**, attained by the flux string along a shortest path
  (`LGT.YangMills.isLeast_electric_quarkPair`): the static potential is linear in the distance.

The lower bound does not refer to the string: the excited links meet every cut between the charges
(`LGT.YangMills.le_card_excitedLinks`), and an excited link has at least the energy `(g²/2) C_F`. It
holds for charges of any nontrivial `N`-ality. Charges of trivial `N`-ality, such as adjoint
charges, are screened by the gauge field.

**Scope restriction (finite lattice, electric Hamiltonian alone):** the source works on the infinite
lattice, and the energy is that of `H_E`, the order zero in the magnetic term. See
`docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`. An upper bound at every coupling is in
`LGTLean/Models/YangMills/StringTensionUpper.lean`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1127–1157.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions StaticColour

variable {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] (Λ : Lattice V E) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-! ### The lower bound -/

section Lower

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter (specialUnitaryHom n) (Module.End ℂ (MM v)))

/-- **The energies of static charges of nontrivial `N`-ality grow linearly with their distance.**
Let the central element `z` of `SU(N)` act on the matter of `x` by a number other than one and
trivially on the matter of all vertices other than `x` and `y`, and let every path from `x` to `y`
have at least `R` links. Then every eigenvalue of `H_E` with a gauge-invariant eigenvector is real
and at least `(g²/2) (N² - 1)/(2N) R`. Source: arXiv:1503.02312v2, lines 1127–1157. -/
theorem exists_eigenvalue_eq_and_le_static (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 ≤ g2)
    {z : specialUnitaryGroup n ℂ} (hz : z ∈ Subgroup.center (specialUnitaryGroup n ℂ)) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom n))}
    (hΨ : Ψ ∈ (system Λ matter).physical) (hne : Ψ ≠ 0) {lam : ℂ}
    (h : (system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = lam • Ψ) :
    ∃ t : ℝ, lam = t ∧ g2 / 2 * fundamentalCasimir n * R ≤ t := by
  obtain ⟨κ, b, ev, hev, hev0, hgap⟩ := exists_spectral_basis hT
  let bM := fun v ↦ Module.Basis.ofVectorSpace ℂ (MM v)
  obtain ⟨p, hp, rfl⟩ := exists_eigenvalue_eq Λ matter bM hev hne h
  refine ⟨_, rfl, ?_⟩
  have h1 := le_card_excitedLinks Λ matter bM hT hev hev0 hz hχ hx hv hΨ hR hp
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (fundamentalCasimir_mul_card_le hgap p.2))
    (by linarith)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) fundamentalCasimir_nonneg

/-- **The linear growth as an inequality of quadratic forms**, in the inner product of
`L²(SU(N)^E)` and an orthonormal basis `bM` of the matter:
`⟨Ψ, H_E Ψ⟩ ≥ (g²/2) (N² - 1)/(2N) R ‖Ψ‖²` for every gauge-invariant state of static charges of
nontrivial `N`-ality whose distance is at least `R`. -/
theorem mul_latticeInner_le_electric_static {κM : V → Type*} [∀ v, Fintype (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 ≤ g2)
    {z : specialUnitaryGroup n ℂ} (hz : z ∈ Subgroup.center (specialUnitaryGroup n ℂ)) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom n))}
    (hΨ : Ψ ∈ (system Λ matter).physical) :
    g2 / 2 * fundamentalCasimir n * R * (latticeInner bM μ Ψ Ψ).re ≤
      (latticeInner bM μ Ψ ((system Λ matter).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ)).re := by
  obtain ⟨κ, b, ev, hb, hev, hev0, hgap⟩ := exists_eigenbasis_specialUnitary μ hT
  have hI := latticeInner_eq_basisInner (E := E) bM μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hb
  rw [hI, hI, basisInner_apply_of_eigenbasis _ (electric_productBasis bM Λ matter hev g2),
    basisInner_self_eq_sum, Complex.ofReal_re, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := le_card_excitedLinks Λ matter bM hT hev (fun k ↦ (hev0 k).1) hz hχ hx hv hΨ hR
    (Finsupp.mem_support_iff.1 hp)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (fundamentalCasimir_mul_card_le hgap p.2))
    (by linarith)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) fundamentalCasimir_nonneg

end Lower

/-! ### The centre of `SU(N)` -/

variable (n) in
/-- **The centre of `SU(N)`**, `N ≥ 2`, contains a scalar matrix `ζ` with a number `ζ ≠ 1`. -/
theorem exists_mem_center_specialUnitaryGroup [Nontrivial n] :
    ∃ z ∈ Subgroup.center (specialUnitaryGroup n ℂ), ∃ ζ : ℂ, ζ ≠ 1 ∧ ζ ≠ 0 ∧
      specialUnitaryHom n z = ζ • 1 := by
  have hN : 1 < Fintype.card n := Fintype.one_lt_card
  have hζ := Complex.isPrimitiveRoot_exp (Fintype.card n) (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / Fintype.card n)
  have h1 : ζ * star ζ = 1 := by
    have h := Complex.mul_conj' ζ
    rw [Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)] at h
    simpa using h
  have hz : ζ • (1 : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_smul, star_one, smul_mul_smul_comm, h1, one_smul, mul_one]
    · rw [det_smul, det_one, mul_one, hζ.pow_eq_one]
  refine ⟨⟨_, hz⟩, Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext ?_, ζ, hζ.ne_one hN,
    left_ne_zero_of_mul_eq_one h1, rfl⟩
  change (g : Matrix n n ℂ) * (ζ • 1) = (ζ • 1) * g
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- The number by which a central element acting on the colours by `ζ` acts on a static charge. -/
def _root_.LGT.StaticColour.centralCharge (ζ : ℂ) : StaticColour → ℂ
  | .none => 1
  | .quark => ζ
  | .antiquark => ζ⁻¹

omit [Fintype V] in
/-- A group element represented by the number `ζ` acts by a number on every static charge. -/
theorem quarkPair_charge_of_eq_smul {G : Type*} [Group G] {D : G →* Matrix n n ℂ} {z : G} {ζ : ℂ}
    (hζ : ζ ≠ 0) (hz : D z = ζ • 1) (x y v : V) (m : (pairColour x y v).Index n → ℂ) :
    ((quarkPair D x y v).charge z : Module.End ℂ _) m =
      (pairColour x y v).centralCharge ζ • m := by
  have hzinv : D z⁻¹ = ζ⁻¹ • 1 := by
    have h : D z⁻¹ * D z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hz, mul_smul_comm, mul_one] at h
    rw [← h, smul_smul, inv_mul_cancel₀ hζ, one_smul]
  refine (Matter.static_charge_apply D ((pairColour x y v).hom D) z m).trans ?_
  generalize pairColour x y v = c at m ⊢
  cases c
  · exact (Matrix.one_mulVec (m : PUnit → ℂ)).trans (one_smul ℂ _).symm
  · have h : ∀ w : n → ℂ, D z *ᵥ w = ζ • w := fun w ↦ by
      rw [hz, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact h m
  · have h : ∀ w : n → ℂ, (D z⁻¹)ᵀ *ᵥ w = ζ⁻¹ • w := fun w ↦ by
      rw [hzinv, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    exact h m

/-! ### A quark and an antiquark -/

omit [Fintype E] in
/-- The string state on the vacuum does not vanish. -/
theorem pairState_pureVacuum_ne_zero [Finite E] [Nonempty n] {x y : V} (hxy : x ≠ y)
    (p : Λ.Path x y) :
    pairState Λ p (pureVacuum (specialUnitaryHom n) V E) ≠ 0 := by
  have := Fintype.ofFinite E
  let _ : MeasurableSpace (specialUnitaryGroup n ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup n ℂ) := ⟨rfl⟩
  intro h
  have hμ : IsProbabilityMeasure (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (specialUnitaryGroup n ℂ))) :=
    ⟨Measure.haarMeasure_self⟩
  have h1 := latticeInner_pairState (Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts (specialUnitaryGroup n ℂ)))
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup Λ hxy p
    (pureVacuum (specialUnitaryHom n) V E) (pureVacuum (specialUnitaryHom n) V E)
  rw [h, latticeInner_pureVacuum_self, mul_one,
    (latticeInner_self_eq_zero (E := E) (pairBasis n x y) _ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup).2 rfl] at h1
  exact Fintype.card_ne_zero (α := n) (by exact_mod_cast h1.symm)

/-- **The flux string between a quark and an antiquark** along a path `p` that follows no link
twice is an eigenstate of `H_E` with the energy `(g²/2) (N² - 1)/(2N) |p|`.
Source: arXiv:1503.02312v2, lines 1127–1157. -/
theorem electric_pairState_pureVacuum [Nonempty n] (hT : IsColourBasis T) (g2 : ℝ) {x y : V}
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    (system Λ (quarkPair (specialUnitaryHom n) x y)).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) (pairState Λ p (pureVacuum _ V E)) =
      ((g2 / 2 * fundamentalCasimir n * p.length : ℝ) : ℂ) •
        pairState Λ p (pureVacuum _ V E) := by
  rw [apply_pairState Λ p (electric_insertMatter Λ (quarkPair (specialUnitaryHom n) x y) _),
    pairState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_smul, pureVacuum, electric_wilsonLine_vacuum_specialUnitary Λ
    (noMatter V (specialUnitaryHom n)) hT _ p hp i j]
  simp [fundamentalCasimir]

/-- **The static potential of `SU(N)` at strong coupling is linear**: for `N ≥ 2`, `g² ≥ 0`, a
static quark at `x` and a static antiquark at `y ≠ x`, the least eigenvalue of `H_E` on the
gauge-invariant states is `(g²/2) (N² - 1)/(2N)` times the length of a shortest path from `x` to
`y`. Source: arXiv:1503.02312v2, lines 1127–1157. -/
theorem isLeast_electric_quarkPair [Nontrivial n] (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 ≤ g2)
    {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) (hp : ∀ q : Λ.Path x y, p.length ≤ q.length) :
    IsLeast {t : ℝ | ∃ Ψ ∈ (system Λ (quarkPair (specialUnitaryHom n) x y)).physical, Ψ ≠ 0 ∧
        (system Λ (quarkPair (specialUnitaryHom n) x y)).electric
          (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (g2 / 2 * fundamentalCasimir n * p.length) := by
  constructor
  · exact ⟨_, pairState_mem_physical Λ hxy p (pureVacuum_mem_physical Λ),
      pairState_pureVacuum_ne_zero Λ hxy p,
      electric_pairState_pureVacuum Λ hT g2 p (p.card_links_eq_length_of_shortest hp)⟩
  · rintro t ⟨Ψ, hΨ, hne, h⟩
    obtain ⟨z, hz, ζ, hζ, hζ0, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
    obtain ⟨t', ht', h'⟩ := exists_eigenvalue_eq_and_le_static Λ _ hT hg hz
      (fun v m ↦ quarkPair_charge_of_eq_smul hζ0 hzζ x y v m)
      (by rw [pairColour_left]; exact hζ)
      (fun v hvx hvy ↦ by rw [pairColour_of_ne hvx hvy]; rfl) hp hΨ hne h
    rw [Complex.ofReal_inj] at ht'
    exact ht' ▸ h'

end YangMills

end LGT

end
