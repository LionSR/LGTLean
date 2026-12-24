/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareRectangle
import LGTLean.Gauge.StaticCharge
import LGTLean.Models.SU2Lattice.FluxTubeMinimal

/-!
# Example: screening of adjoint charges of `SU(2)` by loops of flux

`LGT.RepBasis.exists_eigenvalue_eq_and_le` (`LGTLean/Models/RepBasisLattice/FluxTubeMinimal.lean`)
proves the assertion of arXiv:1503.02312v2, line 1136, that the flux tube minimizes the electric
energy between two static charges, under the hypothesis that a central element acts on the charge
at `x` by a scalar `ω ≠ 1`. `LGTLean/Examples/S3Screening.lean` shows for `S₃` that the hypothesis
cannot be replaced by the nontriviality of the charge. This file does the same for `SU(2)` and its
adjoint representation, the screening of adjoint charges by gluons, with no truncation of the
links.

The gauge group is any group `G` with a representation `D : G → SL(2, ℂ)` (`SU(2)` with its
defining representation, or any subgroup). The links carry the untruncated representation basis
with the link variable `LGT.SU2Irreps.normCoupling`, and the electric term is
`H_E = (g²/2) Σ_e J_e (J_e + 1)`. Static charges of spin one (`LGT.Matter.static` of the Wigner
matrices `D¹ = LGT.SU2Irreps.irrep D 2`) sit at two vertices `x ≠ y`, with neutral matter `ℂ³`
elsewhere. Spin one occurs in `½ ⊗ ½`, so two quanta of flux `½` through a vertex can absorb the
charge there. For closed paths `p_x` through `x` and `p_y` through `y` that follow no link twice
and share no link, the screened state
`Σ_{βγ} T_β(p_x) T_γ(p_y) |β⟩_x |γ⟩_y |0⟩`, with the loop operators
`T_β(p) = Σ_{ab} (C_β ε)_{ab} W(p)_{ab}` built from the Clebsch–Gordan coefficients `C_β` of
`½ ⊗ ½ → 1` (`LGT.SU2AdjointScreening.cg`), is

* gauge invariant (`LGT.SU2AdjointScreening.gauge_screenedState`): under a gauge transformation
  `k` the loop operators transform as a vector of spin one at the base point,
  `Σ_β D¹(k u)_{β'β} Θ_k T_β Θ_k⁻¹ = T_{β'}`, and the charges in the dual way;
* an eigenvector of `H_E` with the eigenvalue `(g²/2) · (3/4) · (|p_x| + |p_y|)`
  (`LGT.SU2AdjointScreening.electric_screenedState`): one quantum of flux `½` on every link of
  the loops;
* nonzero (`LGT.SU2AdjointScreening.screenedState_ne_zero`): a product functional with the
  coordinate `0` at every vertex takes the value `T_x(0, 1) T_y(0, 1) ≠ 0` on it, the transports
  of `LGTLean/Models/SU2Lattice/FluxTubeNonzero.lean`.

The eigenvalue does not depend on the distance of the charges. On the square lattice on the
rectangle of `(k + 4) × (l + 2)` vertices, with the charges at the lower left corners of the two
end plaquettes and the loops around them, the eigenvalue is `8 · (g²/2) · (3/4) = 3 g²` while the
horizontal coordinate `LGT.rectangleCoordinate`, a potential of slope at most one, differs by
`k + 2` between the charges (`LGT.SU2AdjointScreening.screenedState_rectangle`). So for no
`c > 0` does the conclusion of the flux-tube bound hold on the whole family
(`LGT.SU2AdjointScreening.not_forall_le_eigenvalue`). The ingredient that fails is the centre:
an element acting by scalars on every block has `D z = ±1`, and acts trivially on spin one
(`LGT.SU2AdjointScreening.eq_one_of_matterEmb_charge`). Adjoint charges have trivial `N`-ality.

Unlike the finite group `S₃`, `SU(2)` has no finite gauge average; the gauge-invariant state is
written down explicitly by Clebsch–Gordan contraction instead.

**Corrected (false-source, flux-tube minimality):** line 1136 of the source, read for a general
representation `r`, fails for the adjoint representation of `SU(2)`; the permanent corrected
statement assumes a central element acting nontrivially on the charge. See
`docs/paper-gaps/zcr16_flux_tube_minimality.tex`.

**Scope restriction (normalization and basis):** the link variable is that of
`LGT.SU2Irreps.normCoupling`, as in `LGTLean/Models/SU2Lattice/FluxTube.lean`; the statements
use its covariance and that it sends the singlet block into the block of spin `½`. See
`docs/paper-gaps/su2_monomial_coupling.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1095–1157, in particular line 1136
and lines 1150–1157 (`E₀ = (g²/2) C₂(r) R`). The Clebsch–Gordan maps of `SU(2)` in the monomial
bases: Zohar and Burrello, arXiv:1409.3085v2, Proposition 3 and lines 460–493. The screening
example is ours.

The file sets `maxSynthPendingDepth` to `5`: the ring structure on the operators of the tensor
product of the matter and link spaces is not found at the library's depth `3`.

## Main definitions

* `LGT.SU2AdjointScreening.cg`, `LGT.SU2AdjointScreening.adj` — the Clebsch–Gordan coefficients
  of `½ ⊗ ½ → 1` and the coefficients `C_β ε` of the loop operators.
* `LGT.SU2AdjointScreening.system` — untruncated `SU(2)` links with adjoint charges at `x`, `y`.
* `LGT.SU2AdjointScreening.screenedState` — the two charges bound by loops of flux `½`.

## Main results

* `LGT.SU2AdjointScreening.sum_irrep_smul_adj` — the loop coefficients are covariant.
* `LGT.SU2AdjointScreening.hasEigenvector_screenedState` — on any finite lattice, the screened
  state is a nonzero gauge-invariant eigenvector of `H_E` with the energy of the loops.
* `LGT.SU2AdjointScreening.screenedState_rectangle` — on the rectangle, eigenvalue `3 g²` at
  distance `k + 2`.
* `LGT.SU2AdjointScreening.not_forall_le_eigenvalue` — **the flux-tube bound fails for adjoint
  charges of `SU(2)`**.
* `LGT.SU2AdjointScreening.eq_one_of_matterEmb_charge` — no element acting by scalars on the
  blocks acts nontrivially on the charge.

The products of two Wilson lines on disjoint paths are evaluated with
`LGT.GaugeSystem.tensorFunctional_wilsonLine_mul_prod` (`LGTLean/Gauge/TensorFunctional.lean`).
-/

open scoped Matrix TensorProduct

noncomputable section

set_option maxSynthPendingDepth 5

namespace LGT

namespace SU2AdjointScreening

open SU2Irreps SU2Lattice.Untruncated

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)

/-! ### The Clebsch–Gordan coefficients of `½ ⊗ ½ → 1` -/

/-- The Clebsch–Gordan coefficients of `½ ⊗ ½ → 1` in the monomial bases: the entry `(i, c)` of
`cg β` is the coefficient of `x₀^{2-β} x₁^β` in `x_i x_c`. -/
def cg (β : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i c ↦ mat 2 1 (psiMap i) β c

include hD in
/-- **The coefficients `cg` intertwine `½ ⊗ ½` with spin one**:
`Σ_β D¹(h)_{β'β} cg_β = D(h)ᵀ cg_{β'} D(h)`. -/
theorem sum_irrep_smul_cg (h : G) (β' : Fin 3) :
    ∑ β, irrep D 2 h β' β • cg β = (D h)ᵀ * cg β' * D h := by
  ext m c
  have key := congrFun (congrFun (rep_mul_mat_eq (l := 2) (k := 1) (L := psiMap) (M := D h)
    (c := fun i ↦ (D h)ᵀ m i) (m := m)
    (fun p ↦ psiMap_subst (det_transpose_eq_one hD h) m p)) β') c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, rep_spinHalf, smul_eq_mul,
    Matrix.transpose_apply] at key
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, cg, Matrix.of_apply,
    Matrix.transpose_apply, smul_eq_mul, irrep_apply]
  rw [key]

/-- The coefficients of the adjoint loop: `cg_β ε`, so that the Wilson loop `W` of a closed path
through the charge enters as `Σ_{ab} (cg_β ε)_{ab} W_{ab}`. -/
def adj (β : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  cg β * eps

include hD in
/-- **The adjoint loop coefficients are covariant**:
`Σ_β D¹(h)_{β'β} D(h⁻¹)ᵀ adj_β D(h)ᵀ = adj_{β'}`. -/
theorem sum_irrep_smul_adj (h : G) (β' : Fin 3) :
    ∑ β, irrep D 2 h β' β • ((D h⁻¹)ᵀ * adj β * (D h)ᵀ) = adj β' := by
  have h1 : (D h⁻¹)ᵀ * (D h)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
  have h2 : D h * eps * (D h)ᵀ = eps := by rw [mul_eps_mul_transpose, hD, one_smul]
  calc ∑ β, irrep D 2 h β' β • ((D h⁻¹)ᵀ * adj β * (D h)ᵀ)
      = (D h⁻¹)ᵀ * (∑ β, irrep D 2 h β' β • cg β) * eps * (D h)ᵀ := by
        simp only [adj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
    _ = ((D h⁻¹)ᵀ * (D h)ᵀ) * cg β' * (D h * eps * (D h)ᵀ) := by
        rw [sum_irrep_smul_cg D hD h β']
        simp only [Matrix.mul_assoc]
    _ = adj β' := by rw [h1, h2, Matrix.one_mul, adj]

/-- The coefficients of the highest weight: `adj₀ = E₀₁`. -/
theorem adj_zero : adj 0 = Matrix.single 0 1 1 := by
  ext a b
  have h0 : ∀ c : Fin 2, mat 2 1 (psiMap 0) 0 c = if c = 0 then 1 else 0 := fun c ↦ by
    rw [mat_psiMap_zero_apply]
    fin_cases c <;> simp
  have h1 : ∀ c : Fin 2, mat 2 1 (psiMap 1) 0 c = 0 := fun c ↦ by
    rw [mat_psiMap_one_apply]
    fin_cases c <;> simp
  fin_cases a <;> fin_cases b <;>
    simp [adj, cg, Matrix.mul_apply, h0, h1, eps_apply_zero_zero, eps_apply_zero_one]

/-! ### Contractions with a matrix of operators -/

section Contract

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The contraction `Σ_{ab} C_{ab} W_{ab}` of a matrix of numbers with a matrix of operators. -/
def contract (C : Matrix (Fin 2) (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 2) A) : A :=
  ∑ a, ∑ b, C a b • W a b

/-- A contraction with `X W Y`, for matrices of numbers `X` and `Y`, is the contraction with `W`
of `Xᵀ C Yᵀ`. -/
theorem contract_liftMatrix_mul_mul (C X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (W : Matrix (Fin 2) (Fin 2) A) :
    contract C (liftMatrix A X * W * liftMatrix A Y) = contract (Xᵀ * C * Yᵀ) W := by
  simp only [contract, Matrix.mul_apply, liftMatrix_apply, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    Matrix.transpose_apply]
  module

/-- The contraction is linear in the matrix of numbers. -/
theorem contract_sum_smul (c : Fin 3 → ℂ) (C : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (W : Matrix (Fin 2) (Fin 2) A) :
    contract (∑ β, c β • C β) W = ∑ β, c β • contract (C β) W := by
  simp only [contract, Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
    smul_eq_mul]
  module

/-- An algebra automorphism moves into the contraction. -/
theorem map_contract (φ : A ≃ₐ[ℂ] A) (C : Matrix (Fin 2) (Fin 2) ℂ)
    (W : Matrix (Fin 2) (Fin 2) A) :
    φ (contract C W) = contract C (φ.mapMatrix W) := by
  simp [contract, map_smul]

end Contract

/-- **Contracting covariant operators with a charge.** Let the unit `u` transform the operators
`T β` by `Σ_β Q_{β'β} u T_β u⁻¹ = T_{β'}` and the states `Φ β` by `u Φ_β = Σ_{β'} Q_{β'β} Φ'_{β'}`.
Then `u Σ_β T_β Φ_β = Σ_β T_β Φ'_β`. -/
theorem units_apply_sum_eq {M κ : Type*} [AddCommMonoid M] [Module ℂ M] [Fintype κ]
    (u : (Module.End ℂ M)ˣ) (T : κ → Module.End ℂ M) (Q : Matrix κ κ ℂ)
    (hT : ∀ β', ∑ β, Q β' β • ((u : Module.End ℂ M) * T β * ↑u⁻¹) = T β') (Φ Φ' : κ → M)
    (hΦ : ∀ β, (u : Module.End ℂ M) (Φ β) = ∑ β', Q β' β • Φ' β') :
    (u : Module.End ℂ M) (∑ β, T β (Φ β)) = ∑ β, T β (Φ' β) := by
  have hstep : ∀ β, (u : Module.End ℂ M) (T β (Φ β)) =
      ((u : Module.End ℂ M) * T β * ↑u⁻¹) ((u : Module.End ℂ M) (Φ β)) := fun β ↦ by
    rw [Module.End.mul_apply, ← Module.End.mul_apply (↑u⁻¹ : Module.End ℂ M), Units.inv_mul,
      Module.End.one_apply, Module.End.mul_apply]
  simp only [map_sum, hstep, hΦ, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β' _ ↦ ?_
  rw [← hT β', LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-! ### Two adjoint charges screened by loops on any lattice -/

section Lattice

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  (x y : V)

/-- The charges: spin one at `x` and `y`, no charge elsewhere. -/
def chargeRep (v : V) : G →* Matrix (Fin 3) (Fin 3) ℂ :=
  if v = x ∨ v = y then irrep D 2 else 1

/-- **Static charges of spin one at `x` and `y`**, neutral matter `ℂ³` at the other vertices. -/
abbrev matter (v : V) : Matter D (Module.End ℂ (Fin 3 → ℂ)) :=
  Matter.static D (chargeRep D x y v)

variable (V E) in
/-- The state space: `ℂ³` at every vertex, the untruncated representation basis on every link. -/
abbrev State : Type _ :=
  (⨂[ℂ] _ : V, Fin 3 → ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))

/-- The gauge system: untruncated `SU(2)` links with the normalized Clebsch–Gordan coupling and
the static charges. -/
abbrev system :=
  GaugeSystem.tensor Λ (fun _ ↦ (normCoupling D hD).gaugeLink) (matter D x y)

/-- The matter factors: the basis vector `β` at `x`, `γ` at `y`, `0` elsewhere. -/
def matterState (β γ : Fin 3) : V → Fin 3 → ℂ :=
  Function.update (Function.update (fun _ ↦ Pi.single 0 1) x (Pi.single β 1)) y (Pi.single γ 1)

/-- The product state with the matter factors `matterState β γ` and no flux on any link. -/
def productState (β γ : Fin 3) : State V E :=
  PiTensorProduct.tprod ℂ (matterState x y β γ) ⊗ₜ[ℂ]
    PiTensorProduct.tprod ℂ fun _ : E ↦ linkVacuum

/-- The loop operator `Σ_{ab} (adj_β)_{ab} W(p)_{ab}` of a closed path. -/
def loopOp {u : V} (p : Λ.Path u u) (β : Fin 3) : Module.End ℂ (State V E) :=
  contract (adj β) ((system D hD Λ x y).wilsonLine p)

/-- **The screened state**: a loop of flux `½` through each charge, the two loops and the charges
contracted to a gauge invariant by the Clebsch–Gordan coefficients of `½ ⊗ ½ → 1`,
`Σ_{βγ} T_β(p_x) T_γ(p_y) |β⟩_x |γ⟩_y |0⟩`. -/
def screenedState (px : Λ.Path x x) (py : Λ.Path y y) : State V E :=
  ∑ β, loopOp D hD Λ x y px β (∑ γ, loopOp D hD Λ x y py γ (productState x y β γ))

/-- A column of a matrix as a combination of basis vectors. -/
theorem col_eq_sum (Q : Matrix (Fin 3) (Fin 3) ℂ) (β : Fin 3) :
    Q.col β = ∑ β', Q β' β • Pi.single β' 1 := by
  funext i
  simp [Pi.single_apply, Finset.sum_apply]

/-- The link without flux is gauge invariant. -/
theorem leftRight_linkVacuum (g h : G) :
    ((normCoupling D hD).gaugeLink.leftRight (g, h) :
      Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) linkVacuum = linkVacuum := by
  simp only [GaugeLink.leftRight_apply, Units.val_mul]
  change RepBasis.leftHom _ _ (RepBasis.rightHom _ _ linkVacuum) = linkVacuum
  rw [linkVacuum, RepBasis.linkVacuum, RepBasis.rightHom_single, RepBasis.leftHom_single]
  simp [irrep_apply, rep_zero]

/-- **A gauge transformation on the product state** acts by `D¹(k x)` on the charge at `x` and
`D¹(k y)` on the charge at `y`. -/
theorem gauge_productState (hxy : x ≠ y) (k : V → G) (β γ : Fin 3) :
    ((system D hD Λ x y).gauge k : Module.End ℂ (State V E)) (productState x y β γ) =
      ∑ γ', irrep D 2 (k y) γ' γ • ∑ β', irrep D 2 (k x) β' β • productState x y β' γ' := by
  rw [productState, GaugeSystem.tensor_gauge_tprod]
  have hl : (fun e : E ↦ ((normCoupling D hD).gaugeLink.leftRight (k (Λ.src e), k (Λ.dst e)) :
      Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) linkVacuum) =
      fun _ ↦ linkVacuum := funext fun e ↦ leftRight_linkVacuum D hD _ _
  have hm : (fun v ↦ (((matter D x y) v).charge (k v) : Module.End ℂ (Fin 3 → ℂ))
      (matterState x y β γ v)) = Function.update (Function.update (fun _ ↦ Pi.single 0 1) y
        (∑ γ', irrep D 2 (k y) γ' γ • Pi.single γ' 1)) x
        (∑ β', irrep D 2 (k x) β' β • Pi.single β' 1) := by
    funext v
    rw [Matter.static_charge_apply]
    by_cases hvx : v = x
    · subst hvx
      simp [matterState, Function.update_of_ne hxy, chargeRep, col_eq_sum]
    by_cases hvy : v = y
    · subst hvy
      simp [matterState, Function.update_of_ne (Ne.symm hxy), chargeRep, col_eq_sum]
    · simp only [matterState, Function.update_of_ne hvx, Function.update_of_ne hvy, chargeRep, hvx,
        hvy, or_self, ite_false, MonoidHom.one_apply, Matrix.one_mulVec]
  simp only [hl]
  rw [show (fun v ↦ (((matter D x y) v).charge (k v) : Module.End ℂ (Fin 3 → ℂ))
      (matterState x y β γ v)) = _ from hm]
  simp only [MultilinearMap.map_update_sum, MultilinearMap.map_update_smul,
    Function.update_comm (Ne.symm hxy)]
  simp only [MultilinearMap.map_update_sum, MultilinearMap.map_update_smul,
    Function.update_comm hxy, productState, matterState, Finset.smul_sum, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul', smul_smul]

/-- **The loop operators are covariant**: `Σ_β D¹(h)_{β'β} Θ_k T_β Θ_k⁻¹ = T_{β'}` for
`h = k(u)`, the gauge transformation at the base point `u` of the loop. -/
theorem sum_conj_loopOp (k : V → G) {u : V} (p : Λ.Path u u) (β' : Fin 3) :
    ∑ β, irrep D 2 (k u) β' β • (((system D hD Λ x y).gauge k : Module.End ℂ (State V E)) *
        loopOp D hD Λ x y p β * ↑((system D hD Λ x y).gauge k)⁻¹) = loopOp D hD Λ x y p β' := by
  have h : ∀ β, ((system D hD Λ x y).gauge k : Module.End ℂ (State V E)) *
      loopOp D hD Λ x y p β * ↑((system D hD Λ x y).gauge k)⁻¹ =
      contract ((D (k u)⁻¹)ᵀ * adj β * (D (k u))ᵀ) ((system D hD Λ x y).wilsonLine p) := by
    intro β
    rw [← conjAlgEquiv_apply (𝕜 := ℂ), loopOp, map_contract,
      GaugeSystem.conj_gauge_wilsonLine, contract_liftMatrix_mul_mul]
  simp_rw [h]
  rw [← contract_sum_smul, sum_irrep_smul_adj D hD, loopOp]

/-- **The screened state is gauge invariant.** -/
theorem gauge_screenedState (hxy : x ≠ y) (px : Λ.Path x x) (py : Λ.Path y y) (k : V → G) :
    ((system D hD Λ x y).gauge k : Module.End ℂ (State V E)) (screenedState D hD Λ x y px py) =
      screenedState D hD Λ x y px py := by
  refine units_apply_sum_eq (κ := Fin 3) _ _ (irrep D 2 (k x))
    (sum_conj_loopOp D hD Λ x y k px) _ _ fun β ↦ ?_
  rw [units_apply_sum_eq (κ := Fin 3) _ _ (irrep D 2 (k y)) (sum_conj_loopOp D hD Λ x y k py) _
    (fun γ ↦ ∑ β', irrep D 2 (k x) β' β • productState x y β' γ)
    fun γ ↦ gauge_productState D hD Λ x y hxy k β γ]
  simp only [map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

/-! ### The electric energy -/

omit [Fintype V] [Fintype E] in
/-- The product state has no flux on any set of links. -/
theorem fluxFree_productState (β γ : Fin 3) (s : Finset E) :
    (system D hD Λ x y).fluxFree (fun _ ↦ RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) s
      (productState x y β γ) = productState x y β γ := by
  unfold GaugeSystem.fluxFree productState
  erw [GaugeSystem.tensor_noncommProd_linkEmb_tprod]
  congr 2
  funext e
  split_ifs
  · exact RepBasis.blockProj_linkVacuum
  · rfl

omit [Fintype V] in
/-- The product state has no electric energy. -/
theorem electric_productState (g2 : ℂ) (β γ : Fin 3) :
    (system D hD Λ x y).electric (fun _ ↦ RepBasis.electric (casimir g2))
      (productState x y β γ) = 0 := by
  have he : ∀ e, (system D hD Λ x y).linkEmb e (RepBasis.electric (casimir g2))
      (productState x y β γ) = (0 : ℂ) • productState x y β γ := fun e ↦
    GaugeSystem.tensor_linkEmb_tprod_of_eq_smul _ _ _ e _ _ _
      (by simp [RepBasis.electric_linkVacuum (casimir_zero g2)])
  simp only [GaugeSystem.electric, LinearMap.sum_apply, he, zero_smul, Finset.sum_const_zero]

omit [Fintype V] in
/-- **The screened state is an eigenvector of the electric term** `H_E = (g²/2) Σ_e J_e (J_e + 1)`,
with the energy `(g²/2) · (3/4) · (|p_x| + |p_y|)` of one quantum of flux `½` on every link of
the two loops. -/
theorem electric_screenedState (g2 : ℂ) (px : Λ.Path x x) (py : Λ.Path y y)
    (hpx : px.links.card = px.length) (hpy : py.links.card = py.length)
    (hdisj : Disjoint px.links py.links) :
    (system D hD Λ x y).electric (fun _ ↦ RepBasis.electric (casimir g2))
        (screenedState D hD Λ x y px py) =
      (g2 / 2 * (3 / 4) * (px.length + py.length)) • screenedState D hD Λ x y px py := by
  have hterm : ∀ β γ a b c d, (system D hD Λ x y).wilsonLine px a b
      ((system D hD Λ x y).wilsonLine py c d (productState x y β γ)) ∈
      Module.End.eigenspace ((system D hD Λ x y).electric
        (fun _ ↦ RepBasis.electric (casimir g2))) (g2 / 2 * (3 / 4) * (px.length + py.length)) := by
    intro β γ a b c d
    have h1 := GaugeSystem.electric_wilsonLine_of_card (system D hD Λ x y)
      (fun _ ↦ RepBasis.electric (casimir g2))
      (fun _ ↦ RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) (g2 / 2 * (3 / 4))
      (fun _ a b ↦ electric_mul_U_mul_blockProj D hD g2 a b)
      (fun _ a b ↦ electric_mul_Urev_mul_blockProj D hD g2 a b)
      (fun _ ↦ electric_mul_blockProj g2) py hpy c d (productState x y β γ) 0
      (by rw [electric_productState, zero_smul]) (fluxFree_productState D hD Λ x y β γ _)
    have hcomm : Commute ((system D hD Λ x y).fluxFree
        (fun _ ↦ RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) px.links)
        ((system D hD Λ x y).wilsonLine py c d) := by
      unfold GaugeSystem.fluxFree
      exact (Finset.noncommProd_commute _ _ _ _ fun e he ↦
        ((system D hD Λ x y).commute_linkEmb_wilsonLine _ py
          (Finset.disjoint_left.mp hdisj he) c d).symm).symm
    have hQ : (system D hD Λ x y).fluxFree
        (fun _ ↦ RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) px.links
        ((system D hD Λ x y).wilsonLine py c d (productState x y β γ)) =
        (system D hD Λ x y).wilsonLine py c d (productState x y β γ) := by
      rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, fluxFree_productState]
    have h2 := GaugeSystem.electric_wilsonLine_of_card (system D hD Λ x y)
      (fun _ ↦ RepBasis.electric (casimir g2))
      (fun _ ↦ RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) (g2 / 2 * (3 / 4))
      (fun _ a b ↦ electric_mul_U_mul_blockProj D hD g2 a b)
      (fun _ a b ↦ electric_mul_Urev_mul_blockProj D hD g2 a b)
      (fun _ ↦ electric_mul_blockProj g2) px hpx a b _ _ h1 hQ
    refine Module.End.mem_eigenspace_iff.mpr ?_
    rw [h2]
    congr 1
    ring
  refine Module.End.mem_eigenspace_iff.mp ?_
  simp only [screenedState, loopOp, contract, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.sum_mem _ fun γ _ ↦ Submodule.sum_mem _ fun c _ ↦
    Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦
      Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hterm β γ a b c d))

/-! ### The screened state is nonzero -/

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The transport of the link functionals marking the links of `T` by `allOnes` is nonzero along
a path that follows no link twice and meets `T` in exactly one link. -/
theorem transport_linkFunctional_ne_zero (T : Finset E) {u w : V} (p : Λ.Path u w)
    (hp : p.links.card = p.length) {e₀ : E} (he₀ : e₀ ∈ p.links)
    (hT : ∀ e ∈ p.links, e ∈ T ↔ e = e₀) (i j : Fin 2) :
    p.transport
      (fun e ↦ Matrix.of fun a b ↦ linkFunctional (if e ∈ T then allOnes else 1)
        ((normCoupling D hD).gaugeLink.U a b linkVacuum))
      (fun e ↦ Matrix.of fun a b ↦ linkFunctional (if e ∈ T then allOnes else 1)
        ((normCoupling D hD).gaugeLink.Urev a b linkVacuum)) i j ≠ 0 := by
  rw [Lattice.Path.transport_congr p
    (N := fun e ↦ Matrix.of fun a b ↦ linkFunctional (if e = e₀ then allOnes else 1)
        ((normCoupling D hD).gaugeLink.U a b linkVacuum))
    (N' := fun e ↦ Matrix.of fun a b ↦ linkFunctional (if e = e₀ then allOnes else 1)
        ((normCoupling D hD).gaugeLink.Urev a b linkVacuum)) fun e he ↦ by
      simp only [hT e he, and_self]]
  refine Lattice.Path.transport_apply_ne_zero pairWeight_zero_ne_zero (e₀ := e₀) (fun e he ↦ ?_)
    (fun a b ↦ ?_) (fun a b ↦ ?_) p hp he₀ i j
  · simp only [ite_eq_right he, RepBasis.Coupling.gaugeLink, Matrix.of_apply]
    exact ⟨by rw [of_linkFunctional_U, Matrix.transpose_one],
      by rw [of_linkFunctional_Urev, eps_mul_one_mul_transpose]⟩
  · have hU := congrFun (congrFun (of_linkFunctional_U D hD allOnes) a) b
    simp only [ite_true, RepBasis.Coupling.gaugeLink, Matrix.of_apply] at hU ⊢
    rw [hU, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero pairWeight_zero_ne_zero (allOnes_transpose_apply_ne_zero a b)
  · have hU := congrFun (congrFun (of_linkFunctional_Urev D hD allOnes) a) b
    simp only [ite_true, RepBasis.Coupling.gaugeLink, Matrix.of_apply] at hU ⊢
    rw [hU, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero pairWeight_zero_ne_zero (eps_mul_allOnes_mul_transpose_apply_ne_zero a b)

omit [Fintype E] [DecidableEq E] in
/-- The coordinate `0` of the matter factors at every vertex: `1` when both charges are in the
state `0`, and `0` otherwise. -/
theorem prod_proj_matterState (hxy : x ≠ y) (β γ : Fin 3) :
    ∏ v, (LinearMap.proj 0 : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (matterState x y β γ v) =
      if β = 0 ∧ γ = 0 then 1 else 0 := by
  by_cases hβ : β = 0
  · by_cases hγ : γ = 0
    · subst hβ hγ
      simp [matterState]
    · rw [ite_eq_right (by tauto)]
      exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [matterState, hγ])
  · rw [ite_eq_right (by tauto)]
    exact Finset.prod_eq_zero (Finset.mem_univ x)
      (by simp [matterState, Function.update_of_ne hxy, hβ])

omit [Fintype V] [Fintype E] in
/-- **The screened state is nonzero** when the two loops have at least one link each. The
product functional with the coordinate `0` at every vertex and `linkFunctional allOnes` on one
link of each loop takes the value `T_x(0, 1) T_y(0, 1) ≠ 0` on it. -/
theorem screenedState_ne_zero [Finite V] [Finite E] (hxy : x ≠ y) (px : Λ.Path x x)
    (py : Λ.Path y y)
    (hpx : px.links.card = px.length) (hpy : py.links.card = py.length)
    (hdisj : Disjoint px.links py.links) (hx : px.length ≠ 0) (hy : py.length ≠ 0) :
    screenedState D hD Λ x y px py ≠ 0 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  obtain ⟨ex, hex⟩ : px.links.Nonempty := Finset.card_ne_zero.mp (hpx ▸ hx)
  obtain ⟨ey, hey⟩ : py.links.Nonempty := Finset.card_ne_zero.mp (hpy ▸ hy)
  let T : Finset E := {ex, ey}
  let g : V → Module.Dual ℂ (Fin 3 → ℂ) := fun _ ↦ LinearMap.proj 0
  let f : E → Module.Dual ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
    fun e ↦ linkFunctional (if e ∈ T then allOnes else 1)
  have hf : ∀ s : Finset E, ∏ e ∈ s, f e linkVacuum = 1 := fun s ↦
    Finset.prod_eq_one fun e _ ↦ linkFunctional_linkVacuum _
  have hterm : ∀ β γ a b c d, tensorFunctional g f ((system D hD Λ x y).wilsonLine px a b
      ((system D hD Λ x y).wilsonLine py c d (productState x y β γ))) =
      (if β = 0 ∧ γ = 0 then 1 else 0) *
        (px.transport (fun e ↦ Matrix.of fun a b ↦ f e
            ((normCoupling D hD).gaugeLink.U a b linkVacuum))
          (fun e ↦ Matrix.of fun a b ↦ f e
            ((normCoupling D hD).gaugeLink.Urev a b linkVacuum)) a b *
        py.transport (fun e ↦ Matrix.of fun a b ↦ f e
            ((normCoupling D hD).gaugeLink.U a b linkVacuum))
          (fun e ↦ Matrix.of fun a b ↦ f e
            ((normCoupling D hD).gaugeLink.Urev a b linkVacuum)) c d) := by
    intro β γ a b c d
    have h1 := GaugeSystem.tensorFunctional_wilsonLine_mul_prod Λ
      (fun _ ↦ (normCoupling D hD).gaugeLink) (matter D x y) g (matterState x y β γ)
      (fun _ ↦ linkVacuum) px hpx hdisj f a b
      (GaugeSystem.wilsonLine_mem_tprodSpanOn Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
        (matter D x y) _ _ py _ subset_rfl c d)
    have h2 := GaugeSystem.tensorFunctional_wilsonLine Λ
      (fun _ ↦ (normCoupling D hD).gaugeLink) (matter D x y) g (matterState x y β γ)
      (fun _ ↦ linkVacuum) py hpy f c d
    rw [hf, mul_one] at h1
    rw [hf, mul_one, prod_proj_matterState x y hxy] at h2
    rw [productState, h1, h2]
    ring
  have hTx : ∀ e ∈ px.links, e ∈ T ↔ e = ex := fun e he ↦ by
    have : e ≠ ey := fun h ↦ Finset.disjoint_left.mp hdisj he (h ▸ hey)
    simp [T, this]
  have hTy : ∀ e ∈ py.links, e ∈ T ↔ e = ey := fun e he ↦ by
    have : e ≠ ex := fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hex) he
    simp [T, this]
  intro h
  have h' := congrArg (tensorFunctional g f) h
  simp only [screenedState, loopOp, contract, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, hterm, smul_eq_mul, map_zero] at h'
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, adj_zero, Matrix.single_apply] at h'
  simp only [Fin.isValue, one_ne_zero, and_false, ↓reduceIte, and_self, one_mul, zero_mul,
    zero_add, zero_ne_one, and_true, add_zero, mul_zero, Fin.reduceEq, mul_eq_zero] at h'
  rcases h' with h' | h'
  · exact transport_linkFunctional_ne_zero D hD Λ T px hpx hex hTx 0 1 h'
  · exact transport_linkFunctional_ne_zero D hD Λ T py hpy hey hTy 0 1 h'

/-- **The screened state is a nonzero gauge-invariant eigenvector of the electric term**, with
the energy `(g²/2) · (3/4) · (|p_x| + |p_y|)` of the two loops, whatever the distance of the
charges. -/
theorem hasEigenvector_screenedState (hxy : x ≠ y) (g2 : ℂ) (px : Λ.Path x x) (py : Λ.Path y y)
    (hpx : px.links.card = px.length) (hpy : py.links.card = py.length)
    (hdisj : Disjoint px.links py.links) (hx : px.length ≠ 0) (hy : py.length ≠ 0) :
    (∀ k, ((system D hD Λ x y).gauge k : Module.End ℂ (State V E))
        (screenedState D hD Λ x y px py) = screenedState D hD Λ x y px py) ∧
      Module.End.HasEigenvector ((system D hD Λ x y).electric
        (fun _ ↦ RepBasis.electric (casimir g2))) (g2 / 2 * (3 / 4) * (px.length + py.length))
        (screenedState D hD Λ x y px py) :=
  ⟨gauge_screenedState D hD Λ x y hxy px py,
    Module.End.mem_eigenspace_iff.mpr (electric_screenedState D hD Λ x y g2 px py hpx hpy hdisj),
    screenedState_ne_zero D hD Λ x y hxy px py hpx hpy hdisj hx hy⟩

/-! ### No central element acts nontrivially on the charge -/

omit [Fintype V] [Fintype E] in
/-- **The hypothesis of the flux-tube bound cannot be met.** If `z` acts as a scalar `χ k` on
every block `k` of the representation basis, as `LGT.RepBasis.exists_eigenvalue_eq_and_le`
requires, then `D z = ±1` and `z` acts trivially on the adjoint charge at `x`: on a nonzero state
its eigenvalue `ω` is `1`. -/
theorem eq_one_of_matterEmb_charge {z : G} {χ : ℕ → ℂ} (hz : ∀ k, irrep D k z = χ k • 1)
    {ω : ℂ} {Ψ : State V E} (hΨ : Ψ ≠ 0)
    (hx : (system D hD Λ x y).matterEmb x ((matter D x y x).charge z) Ψ = ω • Ψ) : ω = 1 := by
  have h1 : D z = χ 1 • 1 := by rw [← rep_spinHalf (D z), ← irrep_apply, hz]
  have hdet : χ 1 ^ 2 = 1 := by
    have h := hD z
    rwa [h1, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h
  have h2 : irrep D 2 z = 1 := by
    have hdiag : χ 1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal fun _ ↦ χ 1 := by
      ext i j
      by_cases h : i = j <;> simp [h]
    ext a b
    rw [irrep_apply, h1, hdiag, rep_diagonal, Matrix.one_apply]
    split_ifs
    · rw [← pow_add, Nat.sub_add_cancel (by omega), hdet]
    · rfl
  have hq : (matter D x y x).charge z = 1 := Units.ext <| LinearMap.ext fun w ↦ by
    rw [Matter.static_charge_apply, chargeRep, ite_eq_left (Or.inl rfl), h2, Matrix.one_mulVec]
    rfl
  rw [hq, Units.val_one, map_one, Module.End.one_apply] at hx
  have h : (ω - 1) • Ψ = 0 := by rw [sub_smul, one_smul, ← hx, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hΨ)

end Lattice

/-! ### The rectangle -/

variable (k l : ℕ)

/-- The charge at the lower left corner of the rectangle of `(k + 4) × (l + 2)` vertices, the
base point of the left end plaquette. -/
def leftCharge : Fin (k + 4) × Fin (l + 2) :=
  ((rectangleLeftPlaquette k l).1.castSucc, (rectangleLeftPlaquette k l).2.castSucc)

/-- The base point of the right end plaquette, at distance `k + 2` from the left charge. -/
def rightCharge : Fin (k + 4) × Fin (l + 2) :=
  ((rectangleRightPlaquette k l).1.castSucc, (rectangleRightPlaquette k l).2.castSucc)

/-- The loop around the left end plaquette. -/
def leftLoop : (squareRectangle (k + 3) (l + 1)).Path (leftCharge k l) (leftCharge k l) :=
  rectanglePlaquette (rectangleLeftPlaquette k l)

/-- The loop around the right end plaquette. -/
def rightLoop : (squareRectangle (k + 3) (l + 1)).Path (rightCharge k l) (rightCharge k l) :=
  rectanglePlaquette (rectangleRightPlaquette k l)

/-- The left loop has four links. -/
theorem length_leftLoop : (leftLoop k l).length = 4 :=
  rfl

/-- The right loop has four links. -/
theorem length_rightLoop : (rightLoop k l).length = 4 :=
  rfl

/-- The two charges are distinct. -/
theorem leftCharge_ne_rightCharge : leftCharge k l ≠ rightCharge k l := by
  simp [leftCharge, rightCharge, rectangleLeftPlaquette, rectangleRightPlaquette,
    Prod.ext_iff, Fin.ext_iff]

/-- The charges are `k + 2` apart in the horizontal coordinate. -/
theorem coordinate_rightCharge_sub :
    rectangleCoordinate (rightCharge k l) - rectangleCoordinate (leftCharge k l) =
      k + 2 := by
  simp [rectangleCoordinate, rightCharge, leftCharge, rectangleLeftPlaquette,
    rectangleRightPlaquette]

/-- **Two adjoint charges of `SU(2)` at distance `k + 2` are screened at the energy `3 g²`**: on
the square lattice on the rectangle of `(k + 4) × (l + 2)` vertices, with charges of spin one at
the lower left corners of the two end plaquettes, the loops of flux `½` around the two
plaquettes give a nonzero gauge-invariant eigenvector of `H_E = (g²/2) Σ_e J_e (J_e + 1)` with
the eigenvalue `8 · (g²/2) · (3/4) = 3 g²`, whatever the distance. -/
theorem screenedState_rectangle (g2 : ℝ) :
    (∀ g, ((system D hD (squareRectangle (k + 3) (l + 1)) (leftCharge k l)
        (rightCharge k l)).gauge g :
        Module.End ℂ (State (Fin (k + 4) × Fin (l + 2))
          ((Fin (k + 3) × Fin (l + 2)) ⊕ (Fin (k + 4) × Fin (l + 1)))))
        (screenedState D hD _ _ _ (leftLoop k l) (rightLoop k l)) =
        screenedState D hD _ _ _ (leftLoop k l) (rightLoop k l)) ∧
      Module.End.HasEigenvector ((system D hD (squareRectangle (k + 3) (l + 1)) (leftCharge k l)
        (rightCharge k l)).electric (fun _ ↦ RepBasis.electric (casimir (g2 : ℂ))))
        ((3 * g2 : ℝ) : ℂ) (screenedState D hD _ _ _ (leftLoop k l) (rightLoop k l)) := by
  have h := hasEigenvector_screenedState D hD (squareRectangle (k + 3) (l + 1)) _ _
    (leftCharge_ne_rightCharge k l) (g2 : ℂ) (leftLoop k l) (rightLoop k l)
    (card_links_rectanglePlaquette _) (card_links_rectanglePlaquette _)
    (disjoint_rectangleLeftPlaquette_rectangleRightPlaquette k l)
    (by rw [length_leftLoop]; norm_num)
    (by rw [length_rightLoop]; norm_num)
  have he : (g2 : ℂ) / 2 * (3 / 4) * ((leftLoop k l).length + (rightLoop k l).length) =
      ((3 * g2 : ℝ) : ℂ) := by
    rw [length_leftLoop, length_rightLoop]
    push_cast
    ring
  rwa [he] at h

/-- **The flux-tube bound fails for adjoint charges of `SU(2)`**: for `g² ∈ ℝ` and no `c > 0` is
every eigenvalue of `H_E` on a gauge-invariant state with charges of spin one at the two lower
corners of the end plaquettes of the rectangle at least `c` times the difference
`φ(y) - φ(x) = k + 2` of the horizontal coordinate, a potential of slope at most one. This is the
conclusion of `LGT.RepBasis.exists_eigenvalue_eq_and_le` for these charges and this potential;
the hypothesis of that theorem that fails is the central element acting nontrivially on the
charge (`LGT.SU2AdjointScreening.eq_one_of_matterEmb_charge`). -/
theorem not_forall_le_eigenvalue (g2 : ℝ) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ k : ℕ, ∀ Ψ, (∀ g, ((system D hD (squareRectangle (k + 3) (l + 1)) (leftCharge k l)
        (rightCharge k l)).gauge g :
        Module.End ℂ (State (Fin (k + 4) × Fin (l + 2))
          ((Fin (k + 3) × Fin (l + 2)) ⊕ (Fin (k + 4) × Fin (l + 1))))) Ψ = Ψ) →
      ∀ a, Module.End.HasEigenvector ((system D hD (squareRectangle (k + 3) (l + 1))
        (leftCharge k l) (rightCharge k l)).electric
          (fun _ ↦ RepBasis.electric (casimir (g2 : ℂ)))) a Ψ →
        ∃ t : ℝ, a = t ∧ c * ((rectangleCoordinate (rightCharge k l) -
          rectangleCoordinate (leftCharge k l) : ℤ) : ℝ) ≤ t := by
  intro h
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * g2 / c)
  obtain ⟨hinv, heig⟩ := screenedState_rectangle D hD k l g2
  obtain ⟨t, ht, hle⟩ := h k _ hinv _ heig
  rw [Complex.ofReal_inj] at ht
  rw [coordinate_rightCharge_sub, ← ht] at hle
  rw [div_lt_iff₀ hc] at hk
  push_cast at hle
  nlinarith

end SU2AdjointScreening

end LGT
