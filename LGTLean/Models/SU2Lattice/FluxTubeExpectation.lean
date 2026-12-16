/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.FluxTubeMinimal
import LGTLean.Net.BasisInner

/-!
# The strong-coupling flux tube minimizes the expectation of the electric energy

The source asserts that between a static charge at `x` and its partner at `y` "the minimal
energy is obtained for the direct line, and thus the ground state is" the flux tube
(arXiv:1503.02312v2, lines 1131–1137). `LGTLean/Models/SU2Lattice/FluxTubeMinimal.lean` proves
the bound for the eigenvalues of `H_E`; this file proves it for the expectation value of every
state of the sector, which is the statement about the ground state:
`⟨Ψ, H_E Ψ⟩ ≥ c (φ(y) - φ(x)) ⟨Ψ, Ψ⟩`.

## The inner product

The state space `(⨂_v M_v) ⊗ (⨂_e ⊕_J V_J ⊗ V_J^*)` of finitely supported wave functions has no
`InnerProductSpace` instance. Its inner product is the one in which a product basis is
orthonormal, `⟨u, v⟩ = Σ_k conj(u_k) v_k` (`ManyBody.basisInner`), for the basis
`LGT.RepBasis.stateBasis bM bJ` made of a basis `bM v` of the matter at every vertex and, on
every link, the union over the blocks `J` of a basis `bJ J` of the block `V_J ⊗ V_J^*`. Choosing
for `bJ J` an orthonormal basis `|J m m'⟩` of every block and for `bM v` an orthonormal basis of
the matter gives the inner product of the source; the bound holds for every such choice.

The bound itself holds for every positive semidefinite sesquilinear form for which the
configuration projections `P_r` are self-adjoint (`LGT.RepBasis.le_expectation_electric`), and
the projections are self-adjoint for `basisInner (stateBasis bM bJ)` because every vector of the
basis lies in one configuration (`LGT.RepBasis.configProj_stateBasis`).

## The argument

Every state is the finite sum `Ψ = Σ_r P_r Ψ` of its components in the configurations `r` of
representations on the links, and `H_E P_r = E_r P_r` with `E_r = Σ_e f(r e)`. With `P_r`
self-adjoint and idempotent, `⟨Ψ, P_r Ψ⟩ = ⟨P_r Ψ, P_r Ψ⟩ = q_r ≥ 0`, so
`⟨Ψ, Ψ⟩ = Σ_r q_r` and `⟨Ψ, H_E Ψ⟩ = Σ_r E_r q_r`. Every configuration with `P_r Ψ ≠ 0` has
`E_r ≥ c (φ(y) - φ(x))` (`LGT.RepBasis.le_sum_of_configProj_ne_zero`, the per-configuration form
of the eigenvalue bound), and the others have `q_r = 0`. No orthogonality between different
configurations is needed.

For untruncated `SU(2)` with fermions the bound is `(g²/2) · (3/4) · (φ(y) - φ(x)) ⟨Ψ, Ψ⟩`, and
the string `ψ†_x W(p) ψ_y |Ω_φ⟩` along a path of length `φ(y) - φ(x)`, an eigenvector of `H_E` in
the sector, attains it (`LGT.SU2Lattice.Untruncated.basisInner_electric_fermionHopping_vacuum`).

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1131–1157, in particular line 1136
("The minimal energy is obtained for the direct line, and thus the ground state is") and
lines 1150–1157 (`E₀ = (g²/2) C₂(r) R`). The source asserts the minimality; the argument by the
centre, cuts and configurations is ours.

**Corrected (false-source, flux-tube minimality):** as in `FluxTubeMinimal.lean`, the statement
assumes a central element acting nontrivially on the charge; line 1136 read for a general
representation is refuted by `LGTLean/Examples/S3Screening.lean` and
`LGTLean/Examples/SU2AdjointScreening.lean`. See `docs/paper-gaps/zcr16_flux_tube_minimality.tex`.

**Scope restriction (normalization and basis):** the `SU(2)` statements use the link variable of
`LGT.SU2Irreps.normCoupling`, as in `FluxTube.lean`; the bound only uses the representations on
the blocks and holds for every basis of every block. See
`docs/paper-gaps/su2_monomial_coupling.tex`.

## Main definitions

* `LGT.RepBasis.stateBasis` — the product basis of the state space from bases of the matter and
  of the blocks.

## Main results

* `LGT.RepBasis.le_expectation_electric` — **`⟨Ψ, H_E Ψ⟩ ≥ c (φ(y) - φ(x)) ⟨Ψ, Ψ⟩`** for every
  state of the sector and every positive form in which the configuration projections are
  self-adjoint.
* `LGT.RepBasis.basisInner_configProj` — the configuration projections are self-adjoint for the
  inner product of `stateBasis`.
* `LGT.RepBasis.le_basisInner_electric` — the bound for that inner product.
* `LGT.SU2Lattice.Untruncated.le_basisInner_electric` — for untruncated `SU(2)` with fermions:
  `⟨Ψ, H_E Ψ⟩ ≥ (g²/2) · (3/4) · (φ(y) - φ(x)) ⟨Ψ, Ψ⟩`.
* `LGT.SU2Lattice.Untruncated.basisInner_electric_fermionHopping_vacuum` — the string attains
  the bound.
-/

open scoped Matrix TensorProduct ComplexOrder
open ManyBody

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The projection onto a block is idempotent. -/
theorem blockProj_mul_self (J : ι) : blockProj d J * blockProj d J = blockProj d J := by
  rw [blockProj, electric_mul_electric]
  congr 1
  funext K
  simp only [Pi.mul_apply]
  split_ifs <;> simp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]

omit [DecidableEq V] [DecidableEq E] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The configuration projections are idempotent.** -/
theorem configProj_mul_self (r : E → ι) :
    configProj d MM r * configProj d MM r = configProj d MM r := by
  rw [configProj, ← LinearMap.lTensor_mul, ← PiTensorProduct.map_mul]
  congr 2
  funext e
  exact blockProj_mul_self _

variable {D : ∀ J, G →* Matrix (d J) (d J) ℂ} {n : Type*} [Fintype n] [DecidableEq n]
  {Dj : G →* Matrix n n ℂ} (C : Coupling D Dj) (matter : ∀ v, Matter Dj (Module.End ℂ (MM v)))

/-- **The flux tube minimizes the expectation of the electric energy between two charges.** Let
`z` act on every block `J` as a scalar `χ J`, and let the electric energy `f` be nonnegative and
at least `c ≥ 0` on every block on which `z` acts nontrivially. Let `Ψ` be gauge invariant, with
`z` acting at `x` by `ω ≠ 1` and trivially at every vertex other than `x` and `y`. For every
positive semidefinite sesquilinear form `B` in which the configuration projections are
self-adjoint, `B(Ψ, H_E Ψ) ≥ c (φ(y) - φ(x)) B(Ψ, Ψ)` for every potential `φ` of slope at most
one; the inequality is that of `ℂ` ordered by `ComplexOrder`, so `B(Ψ, H_E Ψ)` is real. Source:
arXiv:1503.02312v2, lines 1131–1157. -/
theorem le_expectation_electric [Fintype V] [Fintype E] {z : G} {χ : ι → ℂ}
    (hz : ∀ J, D J z = χ J • 1) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf0 : ∀ J, 0 ≤ f J)
    (hfc : ∀ J, χ J ≠ 1 → c ≤ f J) {x y : V} {ω : ℂ} (hω : ω ≠ 1) (φ : V → ℤ)
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    (B : ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) →ₗ⋆[ℂ]
      ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) →ₗ[ℂ] ℂ)
    (hB : ∀ u, 0 ≤ B u u)
    (hBP : ∀ r u v, B (configProj d MM r u) v = B u (configProj d MM r v))
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)}
    (hΨ : ∀ g, ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) Ψ = Ψ)
    (hx : (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb x
      ((matter x).charge z) Ψ = ω • Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y → (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v
      ((matter v).charge z) Ψ = Ψ) :
    ((c * ((φ y - φ x : ℤ) : ℝ) : ℝ) : ℂ) * B Ψ Ψ ≤
      B Ψ ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric
        (fun _ ↦ electric fun J ↦ (f J : ℂ)) Ψ) := by
  classical
  set S := GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter
  obtain ⟨F, hF⟩ := exists_projTensor_eq (MM := MM) Ψ
  set R := Fintype.piFinset fun _ : E ↦ F
  have hsum : Ψ = ∑ r ∈ R, configProj d MM r Ψ := by
    rw [← LinearMap.sum_apply, sum_configProj, hF]
  -- `⟨Ψ, P_r Ψ⟩ = ⟨P_r Ψ, P_r Ψ⟩`
  have hq : ∀ r, B Ψ (configProj d MM r Ψ) = B (configProj d MM r Ψ) (configProj d MM r Ψ) :=
    fun r ↦ by rw [hBP, ← Module.End.mul_apply, configProj_mul_self]
  have hBΨ : B Ψ Ψ = ∑ r ∈ R, B (configProj d MM r Ψ) (configProj d MM r Ψ) := by
    rw [← Finset.sum_congr rfl fun r _ ↦ hq r, ← map_sum, ← hsum]
  have hHΨ : S.electric (fun _ ↦ electric fun J ↦ (f J : ℂ)) Ψ =
      ∑ r ∈ R, ((∑ e, f (r e) : ℝ) : ℂ) • configProj d MM r Ψ := by
    rw [congrArg (S.electric (fun _ ↦ electric fun J ↦ (f J : ℂ))) hsum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Module.End.mul_apply, (electric_mul_configProj Λ C matter _ r).1,
      LinearMap.smul_apply]
    push_cast
    rfl
  rw [hBΨ, hHΨ, map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul, hq]
  by_cases hr : configProj d MM r Ψ = 0
  · simp [hr]
  · exact mul_le_mul_of_nonneg_right (Complex.real_le_real.mpr
      (le_sum_of_configProj_ne_zero Λ C matter hz hc hf0 hfc hω φ hφ hΨ hx hv hr)) (hB _)

/-! ### The inner product of a product basis -/

variable (d MM) in
/-- **The product basis of the state space**: the products over the vertices and links of a
basis `bM v` of the matter at every vertex and, on every link, of the union over the blocks `J`
of a basis `bJ J` of the block `V_J ⊗ V_J^*`. For orthonormal `bM v` and `bJ J`,
`ManyBody.basisInner (stateBasis d MM bM bJ)` is the inner product of the state space. -/
def stateBasis [Finite V] [Finite E] {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {κ : ι → Type*} (bJ : ∀ J, Module.Basis (κ J) ℂ (Matrix (d J) (d J) ℂ)) :
    Module.Basis ((∀ v, κM v) × (E → Σ J, κ J)) ℂ
      ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :=
  (Basis.piTensorProduct bM).tensorProduct
    (Basis.piTensorProduct fun _ : E ↦ DFinsupp.basis bJ)

omit [DecidableEq V] [DecidableEq E] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **Every vector of the product basis lies in one configuration**: `P_r` fixes it if its blocks
are those of `r`, and annihilates it otherwise. -/
theorem configProj_stateBasis [Finite V] [Fintype E] {κM : V → Type*}
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {κ : ι → Type*}
    (bJ : ∀ J, Module.Basis (κ J) ℂ (Matrix (d J) (d J) ℂ)) (r : E → ι)
    (k : (∀ v, κM v) × (E → Σ J, κ J)) :
    configProj d MM r (stateBasis d MM bM bJ k) =
      if ∀ e, (k.2 e).1 = r e then stateBasis d MM bM bJ k else 0 := by
  classical
  rw [stateBasis, Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply,
    Basis.piTensorProduct_apply, configProj_tprod]
  split_ifs with h
  · congr 2
    funext e
    rw [dfinsuppBasis_apply, blockProj_single, ite_eq_left (h e)]
  · push Not at h
    obtain ⟨e, he⟩ := h
    rw [MultilinearMap.map_coord_zero _ e
      (by rw [dfinsuppBasis_apply, blockProj_single, ite_eq_right he]), TensorProduct.tmul_zero]

omit [DecidableEq V] [DecidableEq E] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The configuration projections are self-adjoint** for the inner product of the product
basis. -/
theorem basisInner_configProj [Finite V] [Finite E] {κM : V → Type*}
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {κ : ι → Type*}
    (bJ : ∀ J, Module.Basis (κ J) ℂ (Matrix (d J) (d J) ℂ)) (r : E → ι)
    (u v : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :
    basisInner (stateBasis d MM bM bJ) (configProj d MM r u) v =
      basisInner (stateBasis d MM bM bJ) u (configProj d MM r v) := by
  have := Fintype.ofFinite E
  exact basisInner_map_left _ (configProj_stateBasis bM bJ r) u v

/-- **The flux tube minimizes the expectation of the electric energy**, for the inner product in
which the product basis `stateBasis d MM bM bJ` is orthonormal:
`⟨Ψ, H_E Ψ⟩ ≥ c (φ(y) - φ(x)) ⟨Ψ, Ψ⟩` for every state `Ψ` of the sector of
`le_expectation_electric`. Source: arXiv:1503.02312v2, lines 1131–1157. -/
theorem le_basisInner_electric [Fintype V] [Fintype E] {z : G} {χ : ι → ℂ}
    (hz : ∀ J, D J z = χ J • 1) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf0 : ∀ J, 0 ≤ f J)
    (hfc : ∀ J, χ J ≠ 1 → c ≤ f J) {x y : V} {ω : ℂ} (hω : ω ≠ 1) (φ : V → ℤ)
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) {κM : V → Type*}
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {κ : ι → Type*}
    (bJ : ∀ J, Module.Basis (κ J) ℂ (Matrix (d J) (d J) ℂ))
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)}
    (hΨ : ∀ g, ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) Ψ = Ψ)
    (hx : (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb x
      ((matter x).charge z) Ψ = ω • Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y → (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v
      ((matter v).charge z) Ψ = Ψ) :
    ((c * ((φ y - φ x : ℤ) : ℝ) : ℝ) : ℂ) * basisInner (stateBasis d MM bM bJ) Ψ Ψ ≤
      basisInner (stateBasis d MM bM bJ) Ψ
        ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric
          (fun _ ↦ electric fun J ↦ (f J : ℂ)) Ψ) :=
  le_expectation_electric Λ C matter hz hc hf0 hfc hω φ hφ _ (basisInner_self_nonneg _)
    (basisInner_configProj bM bJ) hΨ hx hv

end RepBasis

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- **The flux tube minimizes the expectation of the electric energy of untruncated `SU(2)`
between two charges.** Let `G` contain an element `z` with `D z = -1`, as `SU(2)` does, and
`g² ≥ 0`. For every gauge-invariant state `Ψ` with odd fermion number at `x` and even fermion
number at every vertex other than `x` and `y`, and for the inner product in which the product of
bases `bM v` of the fermion sites and `bJ k` of the blocks of spin `k/2` is orthonormal,
`⟨Ψ, H_E Ψ⟩ ≥ (g²/2) · (3/4) · (φ(y) - φ(x)) ⟨Ψ, Ψ⟩` for every potential `φ` of slope at most
one, in particular `⟨Ψ, H_E Ψ⟩ ≥ (g²/2) C₂(½) dist(x, y) ⟨Ψ, Ψ⟩`. Source: arXiv:1503.02312v2,
lines 1131–1157 (line 1136, "The minimal energy is obtained for the direct line, and thus the
ground state is"). -/
theorem le_basisInner_electric [Fintype V] [Fintype E] {z : G} (hz : D z = -1) {g2 : ℝ}
    (hg : 0 ≤ g2) {x y : V} (φ : V → ℤ) (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ SU2Fermion.Site) {κ : ℕ → Type*}
    (bJ : ∀ k : ℕ, Module.Basis (κ k) ℂ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
    {Ψ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΨ : ∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ψ = Ψ)
    (hx : (RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity Ψ = -Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y →
      (RepBasis.system D (normCoupling D hD) Λ).matterEmb v SU2Fermion.parity Ψ = Ψ) :
    ((g2 / 2 * (3 / 4) * ((φ y - φ x : ℤ) : ℝ) : ℝ) : ℂ) *
        basisInner (LGT.RepBasis.stateBasis _ _ bM bJ) Ψ Ψ ≤
      basisInner (LGT.RepBasis.stateBasis _ _ bM bJ) Ψ
        ((RepBasis.system D (normCoupling D hD) Λ).electric
          (fun _ ↦ LGT.RepBasis.electric (casimir (g2 : ℂ))) Ψ) := by
  rw [casimir_ofReal]
  have hpar : ((SU2Fermion.matter D).charge z : Module.End ℂ SU2Fermion.Site) =
      SU2Fermion.parity := by
    change SU2Fermion.secondQ (D z) = _
    rw [hz, secondQ_neg_one]
  refine LGT.RepBasis.le_basisInner_electric Λ (normCoupling D hD)
    (fun _ ↦ SU2Fermion.matter D) (z := z) (χ := fun k ↦ (-1 : ℂ) ^ k)
    (f := fun k : ℕ ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (fun k ↦ by rw [irrep_apply, hz, rep_neg_one]) (by positivity) (fun k ↦ by positivity)
    (fun k hk ↦ ?_) (ω := -1) (by norm_num) φ hφ bM bJ hΨ
    (by rw [hpar, neg_one_smul]; exact hx) (fun v hvx hvy ↦ by rw [hpar]; exact hv v hvx hvy)
  have hk1 : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h] at hk
    · exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable [Fintype V] [Fintype E] [LinearOrder V]

/-- **The string attains the bound on the expectation.** For a path from `x ≠ y` followed
forwards along distinct links and a nonzero even matter state, empty at `x` and doubly occupied
at `y`, which is an eigenvector of the fermion number at every vertex, the string
`Φ = ψ†_x W(p) ψ_y |Ω_φ⟩` lies in the sector of `le_basisInner_electric`
(`fermionHopping_vacuum_charges`) and `⟨Φ, H_E Φ⟩ = (g²/2) · (3/4) · |p| ⟨Φ, Φ⟩` for every
sesquilinear form, in particular for the inner product of every product basis. For a path of
length `φ(y) - φ(x)` it attains the bound, so the minimum of `⟨Ψ, H_E Ψ⟩ / ⟨Ψ, Ψ⟩` over the
nonzero states of the sector is `(g²/2) · (3/4) · (φ(y) - φ(x))`. Source: arXiv:1503.02312v2,
lines 1131–1157. -/
theorem basisInner_electric_fermionHopping_vacuum (g2 : ℂ) {x y : V} (p : Λ.Path x y)
    (hp : p.IsForwardSimple) (hxy : x ≠ y) {φ : V → SU2Fermion.Site} {k : V → ℂ}
    (hk : ∀ v, siteNumber (φ v) = k v • φ v) (hφ : ∀ v, φ v ≠ 0)
    (hpar : ∀ v, SU2Fermion.parity (φ v) = φ v) (hx : (φ x).1 ≠ 0) (hy : (φ y).2.2 ≠ 0)
    (B : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E →ₗ⋆[ℂ]
      RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E →ₗ[ℂ] ℂ) :
    B ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ))
        ((RepBasis.system D (normCoupling D hD) Λ).electric
          (fun _ ↦ LGT.RepBasis.electric (casimir g2))
          ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ))) =
      g2 / 2 * (3 / 4) * p.length *
        B ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ))
          ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) := by
  rw [Module.End.mem_eigenspace_iff.mp
    (hasEigenvector_electric_fermionHopping_vacuum D hD Λ g2 p hp hxy hk hφ hpar hx hy).1,
    map_smul, smul_eq_mul]

end Untruncated

end SU2Lattice

end LGT

end
