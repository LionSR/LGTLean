/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RepBasisLattice.InfiniteLattice
import LGTLean.Models.SU2Lattice.FluxTubeMinimal

/-!
# The strong-coupling limit of untruncated `SU(2)` on an infinite lattice

The statements of `LGTLean/Models/RepBasisLattice/InfiniteLattice.lean` for the link variable
`LGT.SU2Irreps.normCoupling` of `SU(2)`, with a two-colour fermion site at every vertex and the
electric energy `(g²/2) j (j + 1)`, on any lattice, finite or infinite. The flux tubes
`W(p)_{ij} |Ω_φ⟩` and the excited loops are nonzero, hence eigenvectors of `H_E`: the product
functional that is `Ψ ↦ Ψ_{0,00} + Tr (X Ψ_1)` on every link has the value `1` on `|0⟩`, so it is
defined on the product states of an infinite lattice (`ManyBody.productFunctional`).

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1075–1157, on the infinite lattice. The
review does not state that the states are nonzero.

## Main results

* `LGT.SU2Lattice.Untruncated.hasEigenvector_electricFiniteFlux_wilsonLine_vacuum` — the flux tube
  is an eigenvector with eigenvalue `(g²/2) (3/4) |p|`; for one link, the excited link.
* `LGT.SU2Lattice.Untruncated.hasEigenvector_electricFiniteFlux_wilsonLoop_vacuum` — the same for
  the excited loop.
* `LGT.SU2Lattice.Untruncated.exists_eigenvalue_eq_and_le_of_finiteFlux` — between two charges of
  odd fermion number the energy is at least `(g²/2) (3/4) dist(x, y)`.
-/

open scoped Matrix TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

omit [DecidableEq V] in
/-- A product functional with the value `1` on a product state with nonzero factors, over any set of
vertices. -/
theorem exists_dual_tprod_eq_one {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    ∃ F : Module.Dual ℂ (⨂[ℂ] _ : V, SU2Fermion.Site), F (PiTensorProduct.tprod ℂ φ) = 1 := by
  choose g hg using fun v ↦ Module.Projective.exists_dual_eq_one ℂ (hφ v)
  exact ⟨productFunctional g, productFunctional_tprod_of_eq_one hg⟩

/-- **The flux tube is nonzero on every lattice**: for a path that follows no link twice and a
matter state with nonzero factors, `W(p)_{ij} |Ω_φ⟩ ≠ 0` if `i = j` or the path has positive
length. -/
theorem wilsonLine_vacuum_ne_zero_of_infinite {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) {i j : Fin 2} (hij : i = j ∨ p.length ≠ 0)
    {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    (RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i j (vacuum φ) ≠ 0 := by
  obtain ⟨F, hF⟩ := exists_dual_tprod_eq_one hφ
  have key : ∀ X : E → Matrix (Fin 2) (Fin 2) ℂ,
      p.transport (fun e ↦ pairWeight 0 • (X e)ᵀ) (fun e ↦ pairWeight 0 • (eps * X e * epsᵀ)) i j ≠
        0 → (RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i j (vacuum φ) ≠ 0 := by
    intro X hX h
    have h' := GaugeSystem.productFunctional_wilsonLine Λ
      (fun _ ↦ (normCoupling D hD).gaugeLink) (fun _ ↦ FermionFock.matter D) F
      (fun e ↦ linkFunctional (X e)) φ (fun _ ↦ linkVacuum)
      (fun e ↦ linkFunctional_linkVacuum (X e)) p hp i j
    rw [hF, one_mul] at h'
    refine hX ?_
    rw [← map_zero (TensorProduct.dualDistrib ℂ _ _
      (F ⊗ₜ[ℂ] productFunctional fun e : E ↦ linkFunctional (X e)))]
    refine Eq.trans ?_ (h'.symm.trans (congrArg _ h))
    simp only [← of_linkFunctional_U D hD, ← of_linkFunctional_Urev D hD]
    rfl
  by_cases hlen : p.length = 0
  · obtain rfl := hij.resolve_right (not_not.mpr hlen)
    refine key (fun _ ↦ 1) ?_
    rw [Lattice.Path.transport_eq_pow (c := pairWeight 0 • 1) p fun e _ ↦
      ⟨by rw [Matrix.transpose_one], by rw [eps_mul_one_mul_transpose]⟩, hlen, pow_zero,
      Matrix.one_apply_eq]
    exact one_ne_zero
  · obtain ⟨e₀, he₀⟩ : p.links.Nonempty := Finset.card_ne_zero.mp (hp ▸ hlen)
    refine key (fun e ↦ if e = e₀ then allOnes else 1)
      (Lattice.Path.transport_apply_ne_zero pairWeight_zero_ne_zero (e₀ := e₀) (fun e he ↦ ?_)
        (fun a b ↦ ?_) (fun a b ↦ ?_) p hp he₀ i j)
    · simp only [ite_eq_right he]
      exact ⟨by rw [Matrix.transpose_one], by rw [eps_mul_one_mul_transpose]⟩
    · simp only [ite_true, Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero pairWeight_zero_ne_zero (allOnes_transpose_apply_ne_zero a b)
    · simp only [ite_true, Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero pairWeight_zero_ne_zero (eps_mul_allOnes_mul_transpose_apply_ne_zero a b)

/-- **The excited loop is nonzero on every lattice.** -/
theorem wilsonLoop_vacuum_ne_zero_of_infinite {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    (RepBasis.system D (normCoupling D hD) Λ).wilsonLoop p (vacuum φ) ≠ 0 := by
  obtain ⟨F, hF⟩ := exists_dual_tprod_eq_one hφ
  intro h
  have h' : ∀ i, TensorProduct.dualDistrib ℂ _ _
      (F ⊗ₜ[ℂ] productFunctional fun _ : E ↦ linkFunctional 1)
      ((RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i i (vacuum φ)) =
        pairWeight 0 ^ p.length := fun i ↦ by
    refine (GaugeSystem.productFunctional_wilsonLine Λ
      (fun _ ↦ (normCoupling D hD).gaugeLink) (fun _ ↦ FermionFock.matter D) F
      (fun _ ↦ linkFunctional 1) φ (fun _ ↦ linkVacuum)
      (fun _ ↦ linkFunctional_linkVacuum 1) p hp i i).trans ?_
    rw [hF, one_mul]
    refine (congrFun₂ (Lattice.Path.transport_eq_pow (R := Matrix (Fin 2) (Fin 2) ℂ)
      (c := pairWeight 0 • 1) p fun e _ ↦
      ⟨(of_linkFunctional_U D hD 1).trans (congrArg (pairWeight 0 • ·) Matrix.transpose_one),
        (of_linkFunctional_Urev D hD 1).trans
          (congrArg (pairWeight 0 • ·) eps_mul_one_mul_transpose)⟩) i i).trans ?_
    rw [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have h1 := congrArg (TensorProduct.dualDistrib ℂ _ _
      (F ⊗ₜ[ℂ] productFunctional fun _ : E ↦ linkFunctional 1)) h
  simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum, h',
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_zero, nsmul_eq_mul] at h1
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ pairWeight_zero_ne_zero) (by exact_mod_cast h1)

/-- **The flux tube on an infinite lattice** is an eigenvector of `H_E` with eigenvalue
`(g²/2) · (3/4) · |p|`, for a path that follows no link twice and a matter state with nonzero
factors. A path of one link gives the energy `(g²/2) · (3/4)` of an excited link. Source:
arXiv:1503.02312v2, lines 1106–1157. -/
theorem hasEigenvector_electricFiniteFlux_wilsonLine_vacuum (g2 : ℂ) {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) {i j : Fin 2} (hij : i = j ∨ p.length ≠ 0)
    {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    Module.End.HasEigenvector
      (LGT.RepBasis.electricFiniteFlux (normCoupling D hD) Λ (fun _ ↦ FermionFock.matter D)
        (casimir_zero g2)) (g2 / 2 * (3 / 4) * p.length)
      ⟨_, LGT.RepBasis.wilsonLine_mem_finiteFlux (normCoupling D hD) Λ
        (fun _ ↦ FermionFock.matter D) (LGT.RepBasis.vacuum_mem_finiteFlux φ) p i j⟩ := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦
    wilsonLine_vacuum_ne_zero_of_infinite D hD Λ p hp hij hφ (congrArg Subtype.val h)⟩
  rw [← casimir_one]
  exact LGT.RepBasis.electricFiniteFlux_wilsonLine_vacuum (normCoupling D hD) Λ _ _
    (φ_eq_zero_of_ne_one D hD) (φ'_eq_zero_of_ne_one D hD) rfl φ p hp i j

/-- **The excited loop on an infinite lattice** is an eigenvector of `H_E` with eigenvalue
`(g²/2) · (3/4) · |p|`. It is gauge invariant when the matter state is
(`LGT.RepBasis.tensorGauge_wilsonLoop_vacuum`). Source: arXiv:1503.02312v2, lines 1127–1131. -/
theorem hasEigenvector_electricFiniteFlux_wilsonLoop_vacuum (g2 : ℂ) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    Module.End.HasEigenvector
      (LGT.RepBasis.electricFiniteFlux (normCoupling D hD) Λ (fun _ ↦ FermionFock.matter D)
        (casimir_zero g2)) (g2 / 2 * (3 / 4) * p.length)
      ⟨_, LGT.RepBasis.wilsonLoop_mem_finiteFlux (normCoupling D hD) Λ
        (fun _ ↦ FermionFock.matter D) (LGT.RepBasis.vacuum_mem_finiteFlux φ) p⟩ := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦
    wilsonLoop_vacuum_ne_zero_of_infinite D hD Λ p hp hφ (congrArg Subtype.val h)⟩
  rw [← casimir_one]
  exact LGT.RepBasis.electricFiniteFlux_wilsonLoop_vacuum (normCoupling D hD) Λ _ _
    (φ_eq_zero_of_ne_one D hD) (φ'_eq_zero_of_ne_one D hD) rfl φ p hp

/-- **The flux tube minimizes the electric energy of untruncated `SU(2)` between two charges on an
infinite lattice.** Let `G` contain an element `z` with `D z = -1`, and let `Ψ` be an eigenvector of
`H_E` with flux on finitely many links that obeys the Gauss law at every vertex, with odd fermion
number at `x` and even fermion number at every vertex other than `x` and `y`. Then its eigenvalue is
real and at least `(g²/2) · (3/4) · (φ(y) - φ(x))` for every potential `φ` of slope at most one.
Source: arXiv:1503.02312v2, lines 1131–1157. -/
theorem exists_eigenvalue_eq_and_le_of_finiteFlux {z : G} (hz : D z = -1) {g2 : ℝ}
    (hg : 0 ≤ g2) {x y : V} (φ : V → ℤ) (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    {Ψ : LGT.RepBasis.finiteFlux (fun k : ℕ ↦ Fin (k + 1)) E (fun _ : V ↦ SU2Fermion.Site) 0}
    (hΨ : ∀ v g, GaugeSystem.tensorGauge Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
      (fun _ ↦ FermionFock.matter D) (Pi.mulSingle v g) Ψ.val = Ψ.val)
    (hx : (RepBasis.system D (normCoupling D hD) Λ).matterEmb x FermionFock.parity Ψ.val = -Ψ.val)
    (hv : ∀ v, v ≠ x → v ≠ y →
      (RepBasis.system D (normCoupling D hD) Λ).matterEmb v FermionFock.parity Ψ.val = Ψ.val)
    {a : ℂ} (ha : Module.End.HasEigenvector
      (LGT.RepBasis.electricFiniteFlux (normCoupling D hD) Λ (fun _ ↦ FermionFock.matter D)
        (casimir_zero g2)) a Ψ) :
    ∃ t : ℝ, a = t ∧ g2 / 2 * (3 / 4) * ((φ y - φ x : ℤ) : ℝ) ≤ t := by
  have hpar : ((FermionFock.matter D).charge z : Module.End ℂ SU2Fermion.Site) =
      FermionFock.parity := by
    change FermionFock.secondQ (D z) = _
    rw [hz, FermionFock.secondQ_neg_one]
  simp only [casimir_ofReal] at ha
  refine LGT.RepBasis.exists_eigenvalue_eq_and_le_of_finiteFlux (normCoupling D hD) Λ
    (fun _ ↦ FermionFock.matter D) (z := z) (χ := fun k ↦ (-1 : ℂ) ^ k)
    (f := fun k : ℕ ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (fun k ↦ by rw [irrep_apply, hz, rep_neg_one]) (by positivity) (by simp)
    (fun k ↦ by positivity) (fun k hk ↦ ?_) (ω := -1) (by norm_num) φ hφ hΨ
    (by rw [hpar, neg_one_smul]; exact hx) (fun v hvx hvy ↦ by rw [hpar]; exact hv v hvx hvy) ha
  have hk1 : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h] at hk
    · exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

end Untruncated

end SU2Lattice

end LGT

end
