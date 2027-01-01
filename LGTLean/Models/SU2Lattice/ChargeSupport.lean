/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StaticCharge
import LGTLean.Gauge.WilsonColumnSum
import LGTLean.Models.SU2Lattice.FluxTubeMinimal
import LGTLean.Models.SU2Lattice.StrongCouplingGap

/-!
# The excited links of the basis states in a charge sector

The Gauss law restricts the set of excited links, those with a nontrivial representation, in
every product basis state `|m, y⟩` that occurs in a gauge-invariant state. This file states the
restriction for the coefficients in the product basis `LGT.productBasis` of the representation
basis, for any basis of the blocks, and without any Hamiltonian.

* **Without charges** the excited links have no loose end, so there are none or at least as many
  as the length of a shortest cycle of the lattice, four on the hypercubic lattices
  (`LGT.RepBasis.isLeafless_excitedLinks_of_repr_ne_zero`,
  `LGT.RepBasis.girth_le_card_excitedLinks_of_repr_ne_zero`).
* **With charges** at `x` and `y` on which a central element acts nontrivially, the number of
  excited links is **at least the distance between `x` and `y`**, the length of a shortest path
  (`LGT.RepBasis.le_card_excitedLinks_of_repr_ne_zero`).
* For untruncated and truncated `SU(2)` with static charges `q_v` (doubled spins), odd at `x` and
  even at every vertex other than `x` and `y`, for instance a charge of spin `½` at `x` and `y`
  and none elsewhere: at least `dist(x, y)` excited links
  (`LGT.SU2Lattice.Untruncated.le_card_excitedLinks_static`), and at strong coupling **every energy
  is at least `(g²/2)(3/4) dist(x, y)`**
  (`LGT.SU2Lattice.Untruncated.exists_eigenvalue_eq_and_le_static`).

The counts do not refer to an energy, so they apply as well when a magnetic term is present. The
gauge transformations do not depend on the coupling, so the counts hold for the truncated links.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1131–1157: the flux lines between
static charges, "The minimal energy is obtained for the direct line". The source asserts the
minimality; see `docs/paper-gaps/zcr16_flux_tube_minimality.tex`.

## Main results

* `LGT.RepBasis.repr_configProj` — the projection onto a configuration of representations in the
  product basis.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (C : Coupling D Dj) (Λ : Lattice V E)

/-! ### The configuration of representations of a basis state -/

section Projection

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*}
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {κ : ι → Type*}
  (bJ : ∀ J, Module.Basis (κ J) ℂ (Matrix (d J) (d J) ℂ))

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] [Fintype V] in
/-- The projection onto the configuration `r` of representations fixes the basis states with the
representations `r` and annihilates the others. -/
theorem configProj_productBasis [Finite V] (r : E → ι) (m : ∀ v, κM v) (y : E → Σ J, κ J) :
    configProj d MM r (productBasis bM (fun _ ↦ DFinsupp.basis bJ) (m, y)) =
      if (fun e ↦ (y e).1) = r then productBasis bM (fun _ ↦ DFinsupp.basis bJ) (m, y) else 0 := by
  rw [productBasis_apply, configProj_tprod]
  have hlink : ∀ e, blockProj d (r e) (DFinsupp.basis bJ (y e)) =
      if (y e).1 = r e then DFinsupp.basis bJ (y e) else 0 := fun e ↦ by
    rw [dfinsuppBasis_apply]
    refine DFinsupp.ext fun K ↦ ?_
    rw [blockProj_apply]
    by_cases hK : K = r e
    · subst hK
      rw [ite_eq_left rfl]
      split_ifs with h
      · rfl
      · rw [DFinsupp.single_eq_of_ne (Ne.symm h), DFinsupp.zero_apply]
    · rw [ite_eq_right hK]
      split_ifs with h
      · rw [DFinsupp.single_eq_of_ne fun h' ↦ hK (h'.trans h)]
      · rfl
  simp only [hlink]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨e, he⟩ : ∃ e, (y e).1 ≠ r e := by
      by_contra! h'
      exact h (funext h')
    rw [(PiTensorProduct.tprod ℂ).map_coord_zero e (ite_eq_right he), TensorProduct.tmul_zero]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] [Fintype V] in
/-- **The projection onto a configuration of representations in the product basis**: it keeps the
coefficients of the basis states with these representations. -/
theorem repr_configProj [Finite V] (r : E → ι) (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))
    (m : ∀ v, κM v) (y : E → Σ J, κ J) :
    (productBasis bM fun _ ↦ DFinsupp.basis bJ).repr (configProj d MM r Ψ) (m, y) =
      if (fun e ↦ (y e).1) = r then
        (productBasis bM fun _ ↦ DFinsupp.basis bJ).repr Ψ (m, y) else 0 := by
  classical
  set B := productBasis bM fun _ : E ↦ DFinsupp.basis bJ with hB
  have h : B.coord (m, y) ∘ₗ configProj d MM r =
      if (fun e ↦ (y e).1) = r then B.coord (m, y) else 0 := by
    refine B.ext fun ⟨m', y'⟩ ↦ ?_
    rw [LinearMap.comp_apply, hB, configProj_productBasis, ← hB]
    by_cases h' : (m', y') = (m, y)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h'
      split_ifs <;> simp
    · have h0 : B.coord (m, y) (B (m', y')) = 0 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
          ite_eq_right (Ne.symm h')]
      split_ifs <;> simp [h0]
  have h' := LinearMap.congr_fun h Ψ
  split_ifs at h' ⊢ <;> exact h'

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] in
/-- A basis state that occurs in `Ψ` has a configuration of representations that occurs in `Ψ`. -/
theorem configProj_ne_zero_of_repr_ne_zero [Finite V] [Finite E]
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)} {m : ∀ v, κM v} {y : E → Σ J, κ J}
    (h : (productBasis bM fun _ ↦ DFinsupp.basis bJ).repr Ψ (m, y) ≠ 0) :
    configProj d MM (fun e ↦ (y e).1) Ψ ≠ 0 := by
  have := Fintype.ofFinite E
  intro h0
  have h' := repr_configProj bM bJ (fun e ↦ (y e).1) Ψ m y
  rw [h0, ite_eq_left rfl, map_zero, Finsupp.zero_apply] at h'
  exact h h'.symm

end Projection

/-! ### Excited links without charges -/

section Pure

open SectorBasis

variable {o : ι} {κ : ι → Type*} (bJ : ∀ J, Module.Basis (κ J) ℂ (Matrix (d J) (d J) ℂ))

omit [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- The component of a state of the pure theory in a sector is the projection onto the labelling. -/
theorem configProj_eq_sectorEmb_coeff (j : E → ι) (Ψ : PureSpace d V E) :
    configProj d (fun _ : V ↦ Unit →₀ ℂ) j Ψ =
      sectorEmb (labelBasis d V E) j (coeff (labelBasis d V E) j Ψ) := by
  classical
  have h : configProj d (fun _ : V ↦ Unit →₀ ℂ) j =
      sectorEmb (labelBasis d V E) j ∘ₗ coeff (labelBasis d V E) j := by
    refine (labelBasis d V E).ext fun ⟨j', a⟩ ↦ ?_
    have h1 : labelBasis d V E ⟨j', a⟩ = productBasis (fun _ : V ↦ Finsupp.basisSingleOne)
        (fun _ : E ↦ DFinsupp.basis fun J ↦ Matrix.stdBasis ℂ (d J) (d J))
        ((fun _ ↦ ()), fun e ↦ ⟨j' e, a e⟩) := by
      rw [labelBasis_apply, matterLabelBasis, Module.Basis.reindex_apply]
      rfl
    have h2 := configProj_productBasis (d := d) (fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit))
      (fun J ↦ Matrix.stdBasis ℂ (d J) (d J)) j (fun _ ↦ ()) fun e ↦ ⟨j' e, a e⟩
    rw [← h1] at h2
    rw [h2, LinearMap.comp_apply, basis_eq_sectorEmb]
    split_ifs with hj
    · obtain rfl : j' = j := hj
      rw [coeff_sectorEmb]
    · rw [coeff_sectorEmb_of_ne _ hj, map_zero]
  exact LinearMap.congr_fun h Ψ

/-- **The excited links of a basis state that occurs in a gauge-invariant state of the pure theory
have no loose end**, in the product basis of any bases of the blocks. Source: arXiv:1503.02312v2,
lines 1131–1137. -/
theorem isLeafless_excitedLinks_of_repr_ne_zero (hD : IsTrivialLabel D o) {Ψ : PureSpace d V E}
    (hΨ : Ψ ∈ (pureSystem C Λ).physical) {m : V → Unit} {y : E → Σ J, κ J}
    (hy : (productBasis (fun _ : V ↦ Finsupp.basisSingleOne) fun _ ↦ DFinsupp.basis bJ).repr Ψ
      (m, y) ≠ 0) :
    Λ.IsLeafless (· ∈ excitedLinks o fun e ↦ (y e).1) := by
  refine isLeafless_excitedLinks_of_coeff_ne_zero C Λ hD hΨ fun h0 ↦
    configProj_ne_zero_of_repr_ne_zero _ bJ hy ?_
  rw [configProj_eq_sectorEmb_coeff, h0, map_zero]

/-- **A basis state that occurs in a gauge-invariant state of the pure theory has no excited link,
or at least as many as a shortest cycle of the lattice has links.** -/
theorem girth_le_card_excitedLinks_of_repr_ne_zero (hD : IsTrivialLabel D o)
    {Ψ : PureSpace d V E} (hΨ : Ψ ∈ (pureSystem C Λ).physical) {m : V → Unit}
    {y : E → Σ J, κ J}
    (hy : (productBasis (fun _ : V ↦ Finsupp.basisSingleOne) fun _ ↦ DFinsupp.basis bJ).repr Ψ
      (m, y) ≠ 0) (hne : ∃ e, (y e).1 ≠ o) :
    Λ.girth ≤ (excitedLinks o fun e ↦ (y e).1).card := by
  obtain ⟨e, he⟩ := hne
  exact (isLeafless_excitedLinks_of_repr_ne_zero C Λ bJ hD hΨ hy).girth_le_card
    ⟨e, mem_excitedLinks.mpr he⟩

end Pure

/-! ### Excited links between charges -/

section Charges

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*}
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {κ : ι → Type*}
  (bJ : ∀ J, Module.Basis (κ J) ℂ (Matrix (d J) (d J) ℂ))
  (matter : ∀ v, Matter Dj (Module.End ℂ (MM v)))

/-- **The number of excited links between two charges is at least their distance.** Let `z` act on
every block `J` as a scalar `χ J`, with `χ o = 1`. Let `Ψ` be gauge invariant, with `z` acting on
the matter at `x` by `ω ≠ 1` and trivially at every vertex other than `x` and `y`. If every path
from `x` to `y` has at least `R` links, every product basis state that occurs in `Ψ` has at least
`R` links with a representation other than `o`. Source: arXiv:1503.02312v2, lines 1131–1137. -/
theorem le_card_excitedLinks_of_repr_ne_zero {z : G} {χ : ι → ℂ}
    (hz : ∀ J, D J z = χ J • 1) {o : ι} (ho : χ o = 1) {x y : V} {ω : ℂ} (hω : ω ≠ 1)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)}
    (hΨ : ∀ g, ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) Ψ = Ψ)
    (hx : (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb x
      ((matter x).charge z) Ψ = ω • Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y → (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v
      ((matter v).charge z) Ψ = Ψ)
    {R : ℕ} (hR : ∀ p : Λ.Path x y, R ≤ p.length) {m : ∀ v, κM v} {k : E → Σ J, κ J}
    (hk : (productBasis bM fun _ ↦ DFinsupp.basis bJ).repr Ψ (m, k) ≠ 0) :
    R ≤ (excitedLinks o fun e ↦ (k e).1).card := by
  refine Λ.le_card_of_forall_cut _ hR fun A hxA hyA ↦ ?_
  obtain ⟨e, he, h⟩ := exists_mem_cut_of_configProj_ne_zero Λ C matter hz hω hΨ hx hv
    (configProj_ne_zero_of_repr_ne_zero bM bJ hk) A hxA hyA
  exact ⟨e, mem_excitedLinks.mpr fun h' ↦ he (h' ▸ ho), h⟩

end Charges

end RepBasis

/-! ### Static charges of `SU(2)` -/

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ)
  (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

/-- **The `SU(2)` theory with static charges**: at every vertex `v` a static charge of spin
`q_v / 2`, `q_v = 0` for no charge, and on every link the coupling `C`, for instance that of all
spins (`LGT.SU2Irreps.normCoupling`) or a truncation of it. Source: arXiv:1503.02312v2,
lines 1087–1093. -/
abbrev staticSystem (q : V → ℕ) :=
  GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) fun v ↦ Matter.static D (irrep D (q v))

omit [Fintype V] [Fintype E] in
/-- The element `z` with `D z = -1` acts on a static charge of spin `q/2` by `(-1)^q`. -/
theorem matterEmb_static_charge {z : G} (hz : D z = -1) (q : V → ℕ) (v : V)
    (Ψ : (⨂[ℂ] v, (Fin (q v + 1) → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :
    (staticSystem D C Λ q).matterEmb v ((Matter.static D (irrep D (q v))).charge z) Ψ =
      (-1 : ℂ) ^ q v • Ψ := by
  have h : ((Matter.static D (irrep D (q v))).charge z : Module.End ℂ (Fin (q v + 1) → ℂ)) =
      algebraMap ℂ _ ((-1 : ℂ) ^ q v) := by
    refine LinearMap.ext fun w ↦ ?_
    rw [Matter.static_charge_apply, irrep_apply, hz, rep_neg_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Module.algebraMap_end_apply]
  rw [h, AlgHom.commutes, Module.algebraMap_end_apply]

/-- **Between static charges of `SU(2)` at least `dist(x, y)` links are excited.** Let the static
charge at `x` have half-integer spin and the charges at the vertices other than `x` and `y` integer
spin, for instance spin `½` at `x` and `y` and none elsewhere. If every path from `x` to `y` has
at least `R` links, every state `|m, k⟩` of the orthonormal product basis that occurs in a
gauge-invariant state has at least `R` links with `j_e ≠ 0`. The coupling is arbitrary, in
particular that of all spins or a truncation. Source: arXiv:1503.02312v2, lines 1131–1137. -/
theorem le_card_excitedLinks_static {z : G} (hz : D z = -1) {q : V → ℕ} {x y : V}
    (hx : Odd (q x)) (hv : ∀ v, v ≠ x → v ≠ y → Even (q v))
    {Ψ : (⨂[ℂ] v, (Fin (q v + 1) → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (hΨ : Ψ ∈ (staticSystem D C Λ q).physical) {R : ℕ} (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (Fin (q v + 1) → ℂ)) {m : ∀ v, κM v}
    {k : E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)}
    (hk : (productBasis bM fun _ ↦ linkBasis).repr Ψ (m, k) ≠ 0) :
    R ≤ (excitedLinks 0 fun e ↦ (k e).1).card := by
  refine RepBasis.le_card_excitedLinks_of_repr_ne_zero C Λ bM blockBasis
    (fun v ↦ Matter.static D (irrep D (q v))) (z := z) (χ := fun k ↦ (-1 : ℂ) ^ k)
    (fun k ↦ by rw [irrep_apply, hz, rep_neg_one]) (pow_zero _) (x := x) (y := y) (ω := -1)
    (by norm_num) ((GaugeSystem.mem_physical_iff _ _).mp hΨ) ?_ (fun v hvx hvy ↦ ?_) hR hk
  · rw [← hx.neg_one_pow]
    exact matterEmb_static_charge D C Λ hz q x Ψ
  · have h := matterEmb_static_charge D C Λ hz q v Ψ
    rwa [(hv v hvx hvy).neg_one_pow, one_smul] at h

/-- **Linear confinement of static `SU(2)` charges at strong coupling**: in the sector of
`LGT.SU2Lattice.Untruncated.le_card_excitedLinks_static`, every eigenvalue of
`H_E = (g²/2) Σ_e j_e(j_e + 1)` is real and at least `(g²/2) · (3/4) · R`. This is the electric
Hamiltonian alone, at a fixed lattice spacing. Source: arXiv:1503.02312v2, lines 1131–1157. -/
theorem exists_eigenvalue_eq_and_le_static {z : G} (hz : D z = -1) {g2 : ℝ} (hg : 0 ≤ g2)
    {q : V → ℕ} {x y : V} (hx : Odd (q x)) (hv : ∀ v, v ≠ x → v ≠ y → Even (q v))
    {Ψ : (⨂[ℂ] v, (Fin (q v + 1) → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (hΨ : Ψ ∈ (staticSystem D C Λ q).physical) {R : ℕ} (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {a : ℂ} (ha : Module.End.HasEigenvector ((staticSystem D C Λ q).electric
      (fun _ ↦ RepBasis.electric (casimir g2))) a Ψ) :
    ∃ t : ℝ, a = t ∧ g2 / 2 * (3 / 4) * R ≤ t := by
  let B := productBasis (fun v ↦ Pi.basisFun ℂ (Fin (q v + 1))) fun _ : E ↦ linkBasis
  obtain ⟨⟨m, k⟩, hk⟩ : ∃ p, B.repr Ψ p ≠ 0 := by
    by_contra! h
    exact ha.2 (B.ext_elem fun p ↦ by rw [h p, map_zero, Finsupp.zero_apply])
  have hcard := le_card_excitedLinks_static D C Λ hz hx hv hΨ hR _ hk
  -- the eigenvalue is the energy of the basis state
  have hr := RepBasis.configProj_ne_zero_of_repr_ne_zero _ blockBasis hk
  obtain ⟨hHP, hcomm⟩ := RepBasis.electric_mul_configProj Λ C
    (fun v ↦ Matter.static D (irrep D (q v))) (casimir g2) fun e ↦ (k e).1
  have heq : a = ∑ e, casimir g2 (k e).1 := by
    have h1 := LinearMap.congr_fun hcomm.eq Ψ
    rw [hHP, mul_apply_eq_comp, Module.End.mem_eigenspace_iff.mp ha.1, map_smul,
      LinearMap.smul_apply] at h1
    exact (smul_left_injective ℂ hr h1).symm
  refine ⟨∑ e, realCasimir g2 (k e).1, ?_, ?_⟩
  · rw [heq, casimir_eq_realCasimir]
    push_cast
    rfl
  · refine le_trans ?_ (RepBasis.mul_card_excitedLinks_le (o := 0) (realCasimir_zero g2)
      (fun J hJ ↦ le_realCasimir hg hJ) fun e ↦ (k e).1)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)

end Untruncated

end SU2Lattice

end LGT

end
