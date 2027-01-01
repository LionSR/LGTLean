/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ShortestPath
import LGTLean.Models.YangMills.ElectricGap
import LGTLean.Models.YangMills.StaticQuarks

/-!
# The electric energy of static charges of a compact gauge group

Let the compact gauge group have the link gap `c` (`LGT.RepFunctions.HasLinkGap`). On the
untruncated link space and any finite lattice, for `H_E = (g²/2) Σ_e E_e²`:

* if a central element of the group acts nontrivially on the static charge at `x` and trivially on
  the matter of all vertices other than `x` and `y`, then every energy of a gauge-invariant state is
  at least `(g²/2) c dist(x, y)`
  (`LGT.YangMills.exists_eigenvalue_eq_and_le_static_of_hasLinkGap`), and
  `⟨Ψ, H_E Ψ⟩ ≥ (g²/2) c dist(x, y) ‖Ψ‖²`
  (`LGT.YangMills.mul_latticeInner_le_electric_static_of_hasLinkGap`);
* if moreover `c` is the Casimir number of the defining representation, the least energy of a static
  quark at `x` and a static antiquark at `y ≠ x` is `(g²/2) c dist(x, y)`, attained by the flux
  string along a shortest path (`LGT.YangMills.isLeast_electric_quarkPair_of_hasLinkGap`).

The central element is needed: a group with trivial centre, such as `SO(3)`, can screen a static
charge in the defining representation by the gauge field.

The instances are `LGTLean/Models/YangMills/StaticCharges.lean` for `SU(N)` and
`LGTLean/Models/YangMills/UnitaryStrongCoupling.lean` for `U(N)`.

**Scope restriction (finite lattice, electric Hamiltonian alone):** the source works on the infinite
lattice, and the energy is that of `H_E`, the order zero in the magnetic term. See
`docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1127–1157.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions StaticColour

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E) (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {c : ℝ}

/-! ### The lower bound -/

section Lower

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

include hD hU in
/-- **The energies of static charges of nontrivial central charge grow linearly with their
distance**, for a compact gauge group with the link gap `c`. Let the central element `z`
act on the matter of `x` by a number other than one and trivially on the matter of all vertices
other than `x` and `y`, and let every path from `x` to `y` have at least `R` links. Then every
eigenvalue of `H_E` with a gauge-invariant eigenvector is real and at least `(g²/2) c R`. Source:
arXiv:1503.02312v2, lines 1127–1157. -/
theorem exists_eigenvalue_eq_and_le_static_of_hasLinkGap (hT : IsColourBasis T)
    (hc : HasLinkGap T c) {g2 : ℝ} (hg : 0 ≤ g2)
    {z : G} (hz : z ∈ Subgroup.center G) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : Ψ ∈ (system Λ matter).physical) (hne : Ψ ≠ 0) {lam : ℂ}
    (h : (system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = lam • Ψ) :
    ∃ t : ℝ, lam = t ∧ g2 / 2 * c * R ≤ t := by
  obtain ⟨κ, b, ev, hev, hev0, hgap⟩ := exists_spectral_basis_of_hasLinkGap hD hU hT hc
  let bM := fun v ↦ Module.Basis.ofVectorSpace ℂ (MM v)
  obtain ⟨p, hp, rfl⟩ := exists_eigenvalue_eq Λ matter bM hev hne h
  refine ⟨_, rfl, ?_⟩
  have h1 := le_card_excitedLinks Λ matter bM hT hev hev0 hz hχ hx hv hΨ hR hp
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_card_excitedLinks_le hc.pos.le hgap p.2))
    (by linarith)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hc.pos.le

include hD hU in
/-- **The linear growth as an inequality of quadratic forms**, in the inner product of
`L²(G^E)` and an orthonormal basis `bM` of the matter:
`⟨Ψ, H_E Ψ⟩ ≥ (g²/2) c R ‖Ψ‖²` for every gauge-invariant state of static charges of
nontrivial central charge whose distance is at least `R`. -/
theorem mul_latticeInner_le_electric_static_of_hasLinkGap {κM : V → Type*} [∀ v, Fintype (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (hT : IsColourBasis T) (hc : HasLinkGap T c) {g2 : ℝ} (hg : 0 ≤ g2)
    {z : G} (hz : z ∈ Subgroup.center G) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : Ψ ∈ (system Λ matter).physical) :
    g2 / 2 * c * R * (latticeInner bM μ Ψ Ψ).re ≤
      (latticeInner bM μ Ψ ((system Λ matter).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ)).re := by
  obtain ⟨κ, b, ev, hb, hev, hev0, hgap⟩ := hc.exists_eigenbasis μ hD hU hT
  have hI := latticeInner_eq_basisInner (E := E) bM μ hD hU hb
  rw [hI, hI, basisInner_apply_of_eigenbasis _ (electric_productBasis bM Λ matter hev g2),
    basisInner_self_eq_sum, Complex.ofReal_re, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := le_card_excitedLinks Λ matter bM hT hev (fun k ↦ (hev0 k).1) hz hχ hx hv hΨ hR
    (Finsupp.mem_support_iff.1 hp)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_card_excitedLinks_le hc.pos.le hgap p.2))
    (by linarith)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hc.pos.le

end Lower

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
include hD hU in
/-- The string state on the vacuum does not vanish. -/
theorem pairState_pureVacuum_ne_zero [Finite E] [Nonempty n] {x y : V} (hxy : x ≠ y)
    (p : Λ.Path x y) :
    pairState Λ p (pureVacuum D V E) ≠ 0 := by
  have := Fintype.ofFinite E
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro h
  have hμ : IsProbabilityMeasure (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts G)) :=
    ⟨Measure.haarMeasure_self⟩
  have h1 := latticeInner_pairState (Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts G))
    hD hU Λ hxy p
    (pureVacuum D V E) (pureVacuum D V E)
  rw [h, latticeInner_pureVacuum_self, mul_one,
    (latticeInner_self_eq_zero (E := E) (pairBasis n x y) _ hD hU).2 rfl] at h1
  exact Fintype.card_ne_zero (α := n) (by exact_mod_cast h1.symm)

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [DecidableEq ι] in
/-- **The flux string between a quark and an antiquark** along a path `p` that follows no link
twice is an eigenstate of `H_E` with the energy `(g²/2) c |p|`, for the
Casimir number `Σ_a T_a T_a = c` of the defining representation.
Source: arXiv:1503.02312v2, lines 1127–1157. -/
theorem electric_pairState_pureVacuum_of_eq_smul
    (hC : ∑ a, (T a).val * (T a).val = (c : ℂ) • 1) (g2 : ℝ) {x y : V}
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    (system Λ (quarkPair D x y)).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) (pairState Λ p (pureVacuum _ V E)) =
      ((g2 / 2 * c * p.length : ℝ) : ℂ) •
        pairState Λ p (pureVacuum _ V E) := by
  rw [apply_pairState Λ p (electric_insertMatter Λ (quarkPair D x y) _),
    pairState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_smul, pureVacuum, electric_wilsonLine_vacuum Λ
    (noMatter V D) hC _ p hp i j]
  simp

include hD hU in
/-- **The static potential at strong coupling is linear**: let the link gap `c` be the Casimir
number `Σ_a T_a T_a = c` of the defining representation, and let a central element of the gauge
group be represented by a number `ζ ≠ 1`. For `g² ≥ 0`, a static quark at `x` and a
static antiquark at `y ≠ x`, the least eigenvalue of `H_E` on the gauge-invariant states is
`(g²/2) c` times the length of a shortest path from `x` to `y`. Source: arXiv:1503.02312v2, lines
1127–1157. -/
theorem isLeast_electric_quarkPair_of_hasLinkGap [Nonempty n] (hT : IsColourBasis T)
    (hc : HasLinkGap T c) (hC : ∑ a, (T a).val * (T a).val = (c : ℂ) • 1) {z : G}
    (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hzζ : D z = ζ • 1) {g2 : ℝ}
    (hg : 0 ≤ g2) {x y : V} (hxy : x ≠ y) (p : Λ.Path x y)
    (hp : ∀ q : Λ.Path x y, p.length ≤ q.length) :
    IsLeast {t : ℝ | ∃ Ψ ∈ (system Λ (quarkPair D x y)).physical, Ψ ≠ 0 ∧
        (system Λ (quarkPair D x y)).electric
          (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (g2 / 2 * c * p.length) := by
  constructor
  · exact ⟨_, pairState_mem_physical Λ hxy p (pureVacuum_mem_physical Λ),
      pairState_pureVacuum_ne_zero Λ hD hU hxy p,
      electric_pairState_pureVacuum_of_eq_smul Λ hC g2 p (p.card_links_eq_length_of_shortest hp)⟩
  · rintro t ⟨Ψ, hΨ, hne, h⟩
    obtain ⟨t', ht', h'⟩ := exists_eigenvalue_eq_and_le_static_of_hasLinkGap Λ hD hU _ hT hc hg hz
      (fun v m ↦ quarkPair_charge_of_eq_smul hζ0 hzζ x y v m)
      (by rw [pairColour_left]; exact hζ)
      (fun v hvx hvy ↦ by rw [pairColour_of_ne hvx hvy]; rfl) hp hΨ hne h
    rw [Complex.ofReal_inj] at ht'
    exact ht' ▸ h'

end YangMills

end LGT

end
