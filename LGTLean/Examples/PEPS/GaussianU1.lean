/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.GaugedCompact
import LGTLean.States.PEPS.Fermionic.GaussianSymmetry
import Mathlib.MeasureTheory.Group.Circle

/-!
# Gaussian fermionic projected entangled pair states with gauge group `U(1)`

On an arbitrary finite lattice let every mode carry an integer charge, so that the mode `i` has the
phase `z ^ q_i` under `z ∈ U(1)`. A Gaussian state has the symmetry as soon as the matrices of the
vertices and of the links pair only modes of opposite charges
(`LGT.FermionicPEPS.GaugedU1.gaussian`). The gauged state is a gauge-invariant vector of
`L²(U(1)^E; Λ)`, and for the normalized Haar measure

`⟨W_k(C)⟩ = ∫ D𝒢 hol_C(𝒢)^k p(𝒢)`, `p(𝒢) = w(𝒢) / ∫ D𝒢' w(𝒢')`,
`w(𝒢) = √det((1 - Γ_in(𝒢) M_D)/2)`

(`LGT.FermionicPEPS.GaugedU1.expect_wilsonLoop`, `LGT.FermionicPEPS.GaugedU1.density_eq`).

In arXiv:1507.08837 the modes are the physical fermion, of charge `±1` with a sign alternating on
the two sublattices, and the virtual modes `α_±` of charge `±1` on every leg.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 55–94, 159–206; Zohar, Burrello, Wahl
and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 268–337 and 1347–1467.
-/

open Matrix MeasureTheory ManyBody.FibreL2

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace GaugedU1

open FermionFock
open scoped FermionFock

/-- The normalized Haar measure of `U(1)`. -/
def haar : Measure Circle :=
  Measure.haarMeasure ⊤

instance : IsProbabilityMeasure haar := ⟨by
  have h := Measure.haarMeasure_self (G := Circle) (K₀ := ⊤)
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

instance : haar.IsMulLeftInvariant := by
  unfold haar
  infer_instance

/-- **The representation of modes with integer charges**: the mode `i` has the phase `z ^ q_i`. -/
def chargeRep {l : Type*} [Fintype l] [DecidableEq l] (q : l → ℤ) : Circle →* Matrix l l ℂ :=
  diagonalRep fun i ↦ zpowGroupHom (q i)

theorem continuous_chargeRep {l : Type*} [Fintype l] [DecidableEq l] (q : l → ℤ) :
    Continuous (chargeRep q) :=
  Continuous.matrix_diagonal (continuous_pi fun i ↦ continuous_subtypeVal.comp
    (continuous_zpow (q i)))

theorem chargeRep_mem_unitaryGroup {l : Type*} [Fintype l] [DecidableEq l] (q : l → ℤ)
    (z : Circle) : chargeRep q z ∈ unitaryGroup l ℂ :=
  diagonalRep_mem_unitaryGroup _ z

variable {V E : Type*} {n : V → Type*} {r s : E → Type*}

/-- The charge of a mode. -/
def modeCharge (p : ∀ x, n x → ℤ) (q : ∀ e, r e → ℤ) (q' : ∀ e, s e → ℤ) : Mode n r s → ℤ
  | .inl i => p i.1 i.2
  | .inr (.inl i) => q i.1 i.2
  | .inr (.inr i) => q' i.1 i.2

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {Λ : Lattice V E}
  {p : ∀ x, n x → ℤ} {q : ∀ e, r e → ℤ} {q' : ∀ e, s e → ℤ}

private theorem ne_or_of_sub_transpose_ne {l : Type*} {A : Matrix l l ℂ} {i j : l}
    (h : (A - Aᵀ) i j ≠ 0) : A i j ≠ 0 ∨ A j i ≠ 0 := by
  by_contra h'
  push Not at h'
  exact h (by rw [Matrix.sub_apply, transpose_apply, h'.1, h'.2, sub_zero])

/-- **The Gaussian state of modes with integer charges** whose vertices and links create only
neutral pairs. Source: arXiv:1507.08837, Statement `th:gauss`, lines 301–337, and `prjinv`, lines
356–361. -/
def gaussian (T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ)
    (B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ)
    (hT : ∀ x i j, T x i j ≠ 0 → modeCharge p q q' i.val + modeCharge p q q' j.val = 0)
    (hB : ∀ e i j, B e i j ≠ 0 → Sum.elim (q e) (q' e) i + Sum.elim (q e) (q' e) j = 0) :
    FermionicPEPS Λ (fun x ↦ chargeRep (p x)) (fun e ↦ chargeRep (q e))
      fun e ↦ chargeRep (q' e) :=
  FermionicPEPS.gaussian T B
    (fun x g ↦ (vertexRep_diagonalRep_iff x g _).mpr fun i j h ↦ by
      have hc : ∀ i, modeChar (fun x i ↦ zpowGroupHom (p x i)) (fun e i ↦ zpowGroupHom (q e i))
          (fun e i ↦ zpowGroupHom (q' e i)) i g = g ^ modeCharge p q q' i := by
        rintro (i | i | i) <;> rfl
      rw [hc, hc, ← _root_.zpow_add]
      rcases ne_or_of_sub_transpose_ne h with h | h
      · rw [hT x i j h, zpow_zero]
      · rw [add_comm, hT x j i h, zpow_zero])
    (fun e g ↦ (linkRep_diagonalRep_iff e g _).mpr fun i j h ↦ by
      have hc : ∀ i, Sum.elim (fun i ↦ zpowGroupHom (α := Circle) (q e i))
          (fun i ↦ zpowGroupHom (q' e i)) i g = g ^ Sum.elim (q e) (q' e) i := by
        rintro (i | i) <;> rfl
      rw [hc, hc, ← _root_.zpow_add]
      rcases ne_or_of_sub_transpose_ne h with h | h
      · rw [hB e i j h, zpow_zero]
      · rw [add_comm, hB e j i h, zpow_zero])

variable (T : FermionicPEPS Λ (fun x ↦ chargeRep (p x)) (fun e ↦ chargeRep (q e))
  fun e ↦ chargeRep (q' e))

/-- **The gauged state** of a fermionic projected entangled pair state with symmetry `U(1)`, a
vector of `L²(U(1)^E; Λ)`. -/
def gaugedState : Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ haar) :=
  T.gaugedStateL2 haar fun e ↦ continuous_chargeRep (q e)

/-- **The gauged state is gauge invariant**, for the gauge field of charge `k`. Source:
arXiv:1507.08837, Statement `lemma:local`, lines 1411–1445. -/
theorem gaugedState_mem_physical (k : ℤ) :
    gaugedState T ∈ (compactSystem r s Λ (fun x ↦ chargeRep (p x)) haar
      (continuous_chargeRep fun _ : Unit ↦ k)).physical :=
  T.gaugedStateL2_mem_physical haar _ _

/-- **A Wilson loop of charge `k`** has the expectation value `∫ D𝒢 hol_C(𝒢)^k p(𝒢)`. Source:
arXiv:1710.11013, lines 191–206. -/
theorem expect_wilsonLoop (k : ℤ) {x : V} (c : Λ.Path x x) :
    expect ((compactSystem r s Λ (fun x ↦ chargeRep (p x)) haar
        (continuous_chargeRep fun _ : Unit ↦ k)).wilsonLoop c) (gaugedState T) =
      ∫ g, ((c.holonomy g ^ k : Circle) : ℂ) *
        (density (Measure.pi fun _ : E ↦ haar) T.backgroundState g : ℂ)
          ∂Measure.pi fun _ : E ↦ haar := by
  refine (T.expect_wilsonLoop haar _ _ c).trans
    (integral_congr_ae (.of_forall fun g ↦ congrArg (· * _) ?_))
  rw [chargeRep, diagonalRep_apply, trace_diagonal, Fintype.sum_unique, zpowGroupHom_apply]

/-- **The probability density of a background field for a Gaussian state with symmetry `U(1)`.**
Source: arXiv:1710.11013, lines 198–206 and appendix `appd`, lines 503–522. -/
theorem density_eq {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
    {B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}
    (hT : ∀ x i j, T x i j ≠ 0 → modeCharge p q q' i.val + modeCharge p q q' j.val = 0)
    (hB : ∀ e i j, B e i j ≠ 0 → Sum.elim (q e) (q' e) i + Sum.elim (q e) (q' e) j = 0)
    (g : E → Circle) :
    density (Measure.pi fun _ : E ↦ haar) (gaussian T B hT hB).backgroundState g =
      overlapWeight Λ T B (fun e ↦ chargeRep (q e)) g /
        ∫ g', overlapWeight Λ T B (fun e ↦ chargeRep (q e)) g' ∂Measure.pi fun _ : E ↦ haar := by
  unfold gaussian
  exact density_gaussian haar (fun e g ↦ chargeRep_mem_unitaryGroup (q e) g) g

/-- **Permutations of the modes with phases as symmetries of Gaussian states with symmetry
`U(1)`**, over an isomorphism of lattices and a homomorphism `α` of `U(1)`, such as the identity
or the charge conjugation. Source: arXiv:1507.08837, lines 201–216, 460–535 and 615–643. -/
theorem isSymmetry_gaussian {Λ' : Lattice V E} {φ : Λ.Iso Λ'} {α : Circle →* Circle}
    {p₂ : ∀ x, n x → ℤ} {q₂ : ∀ e, r e → ℤ} {q₂' : ∀ e, s e → ℤ} {π : Equiv.Perm (Mode n r s)}
    {η : Mode n r s → ℂ} (hη : ∀ i, star (η i) * η i = 1)
    (hv : ∀ i, modeVertex Λ' (π i) = φ.vertex (modeVertex Λ i))
    (he : ∀ i, modeEnd (π i) = (modeEnd i).map φ.endMap)
    (hπ : ∀ e i z, α z ^ modeCharge p₂ q₂ q₂' (π (Sum.inr (Sum.inl ⟨e, i⟩))) = z ^ q e i)
    {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
    {T' : ∀ x, Matrix (VertexMode n r s Λ' x) (VertexMode n r s Λ' x) ℂ}
    {B B' : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}
    (hT : ∀ x i j, T x i j ≠ 0 → modeCharge p q q' i.val + modeCharge p q q' j.val = 0)
    (hB : ∀ e i j, B e i j ≠ 0 → Sum.elim (q e) (q' e) i + Sum.elim (q e) (q' e) j = 0)
    (hT' : ∀ x i j, T' x i j ≠ 0 → modeCharge p₂ q₂ q₂' i.val + modeCharge p₂ q₂ q₂' j.val = 0)
    (hB' : ∀ e i j, B' e i j ≠ 0 → Sum.elim (q₂ e) (q₂' e) i + Sum.elim (q₂ e) (q₂' e) j = 0)
    (hTT : ∀ x (i j : VertexMode n r s Λ x) (i' j' : VertexMode n r s Λ' (φ.vertex x)),
      i'.val = π i.val → j'.val = π j.val →
      T' _ i' j' - T' _ j' i' = η i.val * η j.val * (T x i j - T x j i))
    (hBB : ∀ e i j i' j', linkIncl (φ.link e) i' = π (linkIncl e i) →
      linkIncl (φ.link e) j' = π (linkIncl e j) →
      B' _ i' j' - B' _ j' i' = η (linkIncl e i) * η (linkIncl e j) * (B e i j - B e j i)) :
    IsSymmetry φ α (gaussian T B hT hB) (gaussian T' B' hT' hB') (monomial π η) (fun _ ↦ 1)
      fun _ ↦ 1 := by
  unfold gaussian
  refine isSymmetry_gaussian_monomial hη hv he (fun e i z ↦ ?_) _ _ _ _ hTT hBB
  have hc : ∀ i z, modeChar (fun x i ↦ zpowGroupHom (p₂ x i)) (fun e i ↦ zpowGroupHom (q₂ e i))
      (fun e i ↦ zpowGroupHom (q₂' e i)) i z = z ^ modeCharge p₂ q₂ q₂' i := by
    rintro (i | i | i) z <;> rfl
  rw [hc]
  exact hπ e i z

end GaugedU1

end FermionicPEPS

end LGT

end
