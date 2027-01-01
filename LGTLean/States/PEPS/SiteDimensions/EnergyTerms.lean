/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors, TNLean contributors
-/
import LGTLean.Net.ProductTerms.TruncatedConstraints
import TNLean.PEPS.AreaLaw.Scanner.Statuses.ActualEnergyTerms

/-!
# Energy terms of the scanner for sites of different dimensions

The proof of the area law in two dimensions compares states by the energies of truncated positive
constraints on several copies of the system. TNLean defines these energy terms
(`TNLean/PEPS/AreaLaw/Scanner/Statuses/ActualEnergyTerms.lean`) for sites of one dimension `q`, and
for the constraints of a finite-range Hamiltonian. For a lattice gauge theory with a cutoff that
grows with the distance neither is given.

Here the site `v` has dimension `q v`, and the constraints are **a finite family of positive
contractions `k_i` with anchors**, each supported on the connected component of its anchor. No
Hamiltonian enters. The definitions of TNLean are the case of a constant `q` and of the constraints
`h.positiveTerm`, and the two sides are equal by definition
(`LGT.SiteDimensions.truncatedEnergyTerm_eq`, `LGT.SiteDimensions.energyTerms_eq`).

This file generalizes the file of TNLean and is to be moved there, in its place. The proofs are
those of TNLean with the types changed. It is a pilot for
`docs/conjectures/area_law_site_dimensions.md`.

## Main definitions

* `LGT.SiteDimensions.augmentOperator` — an operator on the sites, extended by the identity to two
  auxiliary factors.
* `LGT.SiteDimensions.truncatedEnergyTerm`, `LGT.SiteDimensions.energyTerms` — the truncated
  constraints as energy terms.

## Main results

* `LGT.SiteDimensions.energyTerms_spec` — the three hypotheses of the transport of energy.
* `LGT.SiteDimensions.replicaEnergy_energyTerms` — the energy on several copies.
-/

open Matrix ManyBody
open Entropy TensorPower TensorPower.ReplicaTransport
open LGT.ProductTerms
open TNLean.PEPS.AreaLaw.Scan (CollarScan physicalRegion)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace LGT

namespace SiteDimensions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The dimensions `q v` of the sites and those of the two auxiliary factors. -/
abbrev augmentedDims (q : V → ℕ) (aux : Bool → ℕ) : V ⊕ Bool → ℕ :=
  Sum.elim q aux

instance {q : V → ℕ} {aux : Bool → ℕ} [∀ v, NeZero (q v)] [∀ b, NeZero (aux b)]
    (v : V ⊕ Bool) : NeZero (augmentedDims q aux v) := by
  cases v <;> dsimp [augmentedDims] <;> infer_instance

/-- An operator on the sites, extended by the identity to the auxiliary factors. -/
def augmentOperator (q : V → ℕ) (aux : Bool → ℕ)
    (h : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ) :
    Matrix (∀ v, Fin (augmentedDims q aux v)) (∀ v, Fin (augmentedDims q aux v)) ℂ :=
  let e : (∀ v, Fin (augmentedDims q aux v)) ≃
      (∀ v, Fin (q v)) × ((b : Bool) → Fin (aux b)) :=
    Equiv.sumPiEquivProdPi (fun v => Fin (augmentedDims q aux v))
  (h ⊗ₖ (1 : Matrix ((b : Bool) → Fin (aux b))
    ((b : Bool) → Fin (aux b)) ℂ)).submatrix e e

omit [DecidableEq V] in
/-- Identity extension preserves the identity on the whole augmented space. -/
theorem augmentOperator_one (q : V → ℕ) (aux : Bool → ℕ) :
    augmentOperator (V := V) q aux 1 = 1 := by
  dsimp only [augmentOperator]
  rw [Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv
    (Equiv.sumPiEquivProdPi (fun v => Fin (augmentedDims q aux v)))

omit [Fintype V] [DecidableEq V] in
/-- Identity extension preserves subtraction. -/
theorem augmentOperator_sub (q : V → ℕ) (aux : Bool → ℕ)
    (h k : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ) :
    augmentOperator q aux (h - k) = augmentOperator q aux h - augmentOperator q aux k := by
  ext σ τ
  simp only [augmentOperator, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sub_apply, sub_mul]

omit [Fintype V] [DecidableEq V] in
/-- Identity extension preserves every labelled finite sum. -/
theorem augmentOperator_sum (q : V → ℕ) (aux : Bool → ℕ) {I : Type*} (s : Finset I)
    (h : I → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ) :
    augmentOperator q aux (∑ i ∈ s, h i) = ∑ i ∈ s, augmentOperator q aux (h i) := by
  ext σ τ
  simp only [augmentOperator, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Finset.sum_mul]

omit [DecidableEq V] in
/-- Extending by both auxiliary identities preserves positive contractions. -/
theorem augmentOperator_mem_Icc (q : V → ℕ) (aux : Bool → ℕ)
    {h : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ augmentOperator q aux h ∧ augmentOperator q aux h ≤ 1 := by
  have hpos : ∀ {A : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ}, 0 ≤ A →
      0 ≤ augmentOperator q aux A := by
    intro A hA
    apply Matrix.nonneg_iff_posSemidef.mpr
    have hK := (Matrix.nonneg_iff_posSemidef.mp hA).kronecker
      (Matrix.PosSemidef.one :
        (1 : Matrix ((b : Bool) → Fin (aux b)) ((b : Bool) → Fin (aux b)) ℂ).PosSemidef)
    exact hK.submatrix
      (Equiv.sumPiEquivProdPi (fun v => Fin (augmentedDims q aux v)))
  refine ⟨hpos h0, ?_⟩
  have hdiff := hpos (sub_nonneg.mpr h1)
  rw [augmentOperator_sub, augmentOperator_one] at hdiff
  exact sub_nonneg.mp hdiff

omit [Fintype V] [DecidableEq V] in
/-- Identity extension has the embedded physical support, even when C and R
have unequal dimensions. The designated support need not be minimal. -/
theorem augmentOperator_isSupportedOn (q : V → ℕ) (aux : Bool → ℕ)
    {h : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ} {D : Finset V}
    (hh : IsSupportedOn (X := fun v ↦ Fin (q v)) h D) :
    IsSupportedOn (augmentOperator q aux h) (physicalRegion D) := by
  classical
  refine ⟨?_, ?_⟩
  · intro σ τ hex
    obtain ⟨v, hv, hne⟩ := hex
    change h (fun x => σ (.inl x)) (fun x => τ (.inl x)) *
      (1 : Matrix ((b : Bool) → Fin (aux b)) ((b : Bool) → Fin (aux b)) ℂ)
        (fun b => σ (.inr b)) (fun b => τ (.inr b)) = 0
    cases v with
    | inl x =>
      have hx : x ∉ D := by simpa [physicalRegion] using hv
      exact mul_eq_zero_of_left
        (hh.1 (fun x => σ (.inl x)) (fun x => τ (.inl x)) ⟨x, hx, hne⟩) _
    | inr b =>
      have haux : (fun b => σ (.inr b)) ≠ (fun b => τ (.inr b)) :=
        fun he => hne (congrFun he b)
      have hz : (1 : Matrix ((b : Bool) → Fin (aux b)) ((b : Bool) → Fin (aux b)) ℂ)
          (fun b => σ (.inr b)) (fun b => τ (.inr b)) = 0 := Matrix.one_apply_ne haux
      exact mul_eq_zero_of_right (h (fun x => σ (.inl x)) (fun x => τ (.inl x))) hz
  · intro σ τ σ' τ' h1 h2 h3 h4
    have ha : (fun b => σ (.inr b)) = (fun b => τ (.inr b)) :=
      funext fun b => h3 (.inr b) (by simp [physicalRegion])
    have hb : (fun b => σ' (.inr b)) = (fun b => τ' (.inr b)) :=
      funext fun b => h4 (.inr b) (by simp [physicalRegion])
    change h (fun x => σ (.inl x)) (fun x => τ (.inl x)) *
      (1 : Matrix ((b : Bool) → Fin (aux b)) ((b : Bool) → Fin (aux b)) ℂ)
        (fun b => σ (.inr b)) (fun b => τ (.inr b)) =
      h (fun x => σ' (.inl x)) (fun x => τ' (.inl x)) *
        (1 : Matrix ((b : Bool) → Fin (aux b)) ((b : Bool) → Fin (aux b)) ℂ)
          (fun b => σ' (.inr b)) (fun b => τ' (.inr b))
    have hphys : h (fun x => σ (.inl x)) (fun x => τ (.inl x)) =
        h (fun x => σ' (.inl x)) (fun x => τ' (.inl x)) := hh.2 _ _ _ _
      (fun x hx => h1 (.inl x) (by simpa [physicalRegion] using hx))
      (fun x hx => h2 (.inl x) (by simpa [physicalRegion] using hx))
      (fun x hx => h3 (.inl x) (by simpa [physicalRegion] using hx))
      (fun x hx => h4 (.inl x) (by simpa [physicalRegion] using hx))
    have haux : (1 : Matrix ((b : Bool) → Fin (aux b)) ((b : Bool) → Fin (aux b)) ℂ)
        (fun b => σ (.inr b)) (fun b => τ (.inr b)) = 1 :=
      Matrix.one_apply.trans (ite_eq_left ha)
    have haux' : (1 : Matrix ((b : Bool) → Fin (aux b)) ((b : Bool) → Fin (aux b)) ℂ)
        (fun b => σ' (.inr b)) (fun b => τ' (.inr b)) = 1 :=
      Matrix.one_apply.trans (ite_eq_left hb)
    exact congrArg₂ (fun z w : ℂ => z * w) hphys (haux.trans haux'.symm)

/-! ### The energy terms of a family of constraints -/

variable {I : Type*} {q : V → ℕ} (S : CollarScan V I)
  (k : I → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)

/-- The constraint `k_i`, truncated near the compact set of the scanner at its base radius. -/
def truncatedEnergyTerm (L : ℕ) (i : I) : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ :=
  truncConstraint (X := fun v ↦ Fin (q v)) S.graph (S.truncationSet L) S.r₀ (S.anchor i) (k i)

/-- The truncated constraints with their designated supports, extended to the auxiliary factors. -/
def energyTerms (L : ℕ) (aux : Bool → ℕ) : EnergyTerms (V ⊕ Bool) (augmentedDims q aux) I where
  term i := augmentOperator q aux (truncatedEnergyTerm S k L i)
  support i := physicalRegion (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i))

variable {S k}

/-- The truncated constraints are positive contractions. -/
theorem truncatedEnergyTerm_mem_Icc (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1) (L : ℕ) (i : I) :
    0 ≤ truncatedEnergyTerm S k L i ∧ truncatedEnergyTerm S k L i ≤ 1 :=
  truncConstraint_mem_Icc _ _ _ _ (hk i).1 (hk i).2

/-- The sum of the truncated constraints is Hermitian. -/
theorem isHermitian_sum_truncatedEnergyTerm [Fintype I] (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1) (L : ℕ) :
    (∑ i, truncatedEnergyTerm S k L i).IsHermitian :=
  Matrix.isHermitian_sum _ fun i _ ↦
    (Matrix.nonneg_iff_posSemidef.mp (truncatedEnergyTerm_mem_Icc hk L i).1).isHermitian

/-- A truncated constraint acts on its designated support. -/
theorem truncatedEnergyTerm_isSupportedOn
    (hsupp : ∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
      (componentFinset S.graph (S.anchor i))) (L : ℕ) (i : I) :
    IsSupportedOn (X := fun v ↦ Fin (q v)) (truncatedEnergyTerm S k L i)
      (designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) :=
  truncConstraint_mem_supportedOperators _ _ _ _ (by
    convert hsupp i
    ext x
    simp [componentFinset])

/-- The three hypotheses of the transport of energy hold for the extended terms. -/
theorem energyTerms_spec (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (hsupp : ∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
      (componentFinset S.graph (S.anchor i))) (L : ℕ) (aux : Bool → ℕ) :
    (∀ i, 0 ≤ (energyTerms S k L aux).term i) ∧ (∀ i, (energyTerms S k L aux).term i ≤ 1) ∧
    (∀ i, IsSupportedOn ((energyTerms S k L aux).term i) ((energyTerms S k L aux).support i)) := by
  have hc := fun i => truncatedEnergyTerm_mem_Icc (S := S) hk L i
  have ha := fun i => augmentOperator_mem_Icc q aux (hc i).1 (hc i).2
  exact ⟨fun i => (ha i).1, fun i => (ha i).2, fun i =>
    augmentOperator_isSupportedOn q aux (truncatedEnergyTerm_isSupportedOn hsupp L i)⟩

variable (S k)

omit [DecidableEq V] in
/-- The sum of the extended terms is the extension of the sum. -/
theorem sum_energyTerms [DecidableEq V] [Fintype I] (L : ℕ) (aux : Bool → ℕ) :
    ∑ i, (energyTerms S k L aux).term i =
      augmentOperator q aux (∑ i, truncatedEnergyTerm S k L i) :=
  (augmentOperator_sum q aux Finset.univ _).symm

/-- The energy on `m` copies is the mean over the copies of the extended sum. -/
theorem replicaEnergy_energyTerms [Fintype I] (L : ℕ) (aux : Bool → ℕ) (m : ℕ) :
    (energyTerms S k L aux).replicaEnergy m =
      copyMean (augmentedDims q aux) m
        (augmentOperator q aux (∑ i, truncatedEnergyTerm S k L i)) := by
  rw [← sum_energyTerms S k L aux]
  simp only [EnergyTerms.replicaEnergy, copyMean, siteOp_sum, Finset.smul_sum]
  rw [Finset.sum_comm]

/-! ### The case of one dimension and a finite-range Hamiltonian -/

section Uniform

variable {Λ : Finset (ℤ × ℤ)} {d R : ℕ} (T : CollarScan ↥Λ (AdmissibleSupport Λ R))
  (h : PlaneInteraction Λ d R) (Ω : EuclideanSpace ℂ (↥Λ → Fin d)) (J Δ : ℝ) (L : ℕ)

/-- The truncated term of TNLean is the one for the positive constraints of the interaction. -/
theorem truncatedEnergyTerm_eq (i : AdmissibleSupport Λ R) :
    T.truncatedEnergyTerm h Ω J Δ L i =
      truncatedEnergyTerm (q := fun _ ↦ d) T (h.positiveTerm 1 J Δ Ω) L i :=
  rfl

/-- The energy terms of TNLean are those for the positive constraints of the interaction. -/
theorem energyTerms_eq (aux : Bool → ℕ) :
    T.actualEnergyTerms h Ω J Δ L aux =
      energyTerms (q := fun _ ↦ d) T (h.positiveTerm 1 J Δ Ω) L aux :=
  rfl

end Uniform

end SiteDimensions

end LGT

end
