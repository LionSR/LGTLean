/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.EnergyTerms
import TNLean.PEPS.AreaLaw.Scanner.Rounds.AugmentedReplicaPrevectorProperties
import TNLean.PEPS.AreaLaw.Scanner.Rounds.AugmentedRootCompression

/-!
# Coordinates of the augmented system for sites of different dimensions

The physical sites `v : V` have dimensions `q v`; two auxiliary factors `C` and `R` have a common
dimension `d`. The augmented system has two descriptions. One adjoins two sites to `V`, with
labels in `Option (Option V)`; the replica prevector and the comparisons of norms use it. The other
has labels in `V ⊕ Bool`, with `C = false` and `R = true`; the scan and its energy use it. This file
passes from one to the other.

* `augmentedConfigurationEquiv`, `augmentedReplicaConfigurationEquiv`,
  `augmentedSumReplicaCopiesEquiv`: the bijections of configurations, of one copy and of `k` copies.
* `replicaMetric_submatrix_augmentedReplicaConfigurationEquiv`: the replica metrics agree.
* `star_dotProduct_copyMean_augmentOperator`: the expectations of the energy agree.
* `augmented_prevector_properties_of_global`: the prevector is nonzero, symmetric under the
  permutations of the copies, and an eigenvector of the mean energy in the new coordinates.
* `rootPath_augmented_compressed_bandProduct`: the root of the transport, compressed to the
  symmetric subspace, in the original coordinates.

The statements and proofs are those of TNLean for one dimension `q` at all sites
(`AugmentedEnergyCoordinates`, `AugmentedReplicaPrevectorProperties` and `AugmentedRootCompression`
in `TNLean/PEPS/AreaLaw/Scanner/Rounds/`), with `Fin (q v)` in place of `Fin q`. The file belongs in
TNLean, in place of them. The construction for one `q` is that of OpenAI, *A two-dimensional area
law from a global spectral gap*, `06-transport.tex` and `07-comparators.tex`, as cited there.
-/

noncomputable section

namespace LGT.SiteDimensions

open TNLean.PEPS.AreaLaw.Scan (augmentedSiteEquiv)

/-! ### The two descriptions of the augmented sites -/

section EnergyCoordinates

open TensorPower Entropy
open scoped Kronecker

variable {V : Type}

/-- The one-copy configuration equivalence for two auxiliary registers of
the same selected dimension d: reindex the sites along `augmentedSiteEquiv`,
which preserves the physical coordinate and places C before R, and identify
each fibre. No auxiliary basis is changed. -/
def augmentedConfigurationEquiv (q : V → ℕ) (d : ℕ) :
    ((s : Option (Option V)) →
      addedSiteSpace (addedSiteSpace (fun v : V => Fin (q v)) (Fin d)) (Fin d) s) ≃
      (∀ v, Fin ((augmentedDims q (fun _ => d)) v)) :=
  (Equiv.piCongrLeft' _ augmentedSiteEquiv).trans
    (Equiv.piCongrRight fun s =>
      match s with
      | Sum.inl v => Equiv.refl (Fin (q v))
      | Sum.inr false => Equiv.refl (Fin d)
      | Sum.inr true => Equiv.refl (Fin d))

/-- Apply the same one-copy identification independently on every replica.
The physical coordinates, C and R are retained at every copy, also when k=0. -/
def augmentedReplicaConfigurationEquiv (q : V → ℕ) (d k : ℕ) :
    Config k
      (addedSiteSpace (addedSiteSpace (fun v : V => Fin (q v)) (Fin d)) (Fin d)) ≃
      Config k (fun s => Fin (augmentedDims q (fun _ => d) s)) :=
  Equiv.arrowCongr (Equiv.refl (Fin k)) (augmentedConfigurationEquiv q d)

/-- The physical coordinate is retained. -/
theorem augmentedConfigurationEquiv_apply_physical (q : V → ℕ) (d : ℕ)
    (x : (s : Option (Option V)) →
      addedSiteSpace (addedSiteSpace (fun v : V => Fin (q v)) (Fin d)) (Fin d) s)
    (v : V) : augmentedConfigurationEquiv q d x (Sum.inl v) = x (some (some v)) := by
  rfl

/-- The C coordinate is the false auxiliary site. -/
theorem augmentedConfigurationEquiv_apply_C (q : V → ℕ) (d : ℕ)
    (x : (s : Option (Option V)) →
      addedSiteSpace (addedSiteSpace (fun v : V => Fin (q v)) (Fin d)) (Fin d) s) :
    augmentedConfigurationEquiv q d x (Sum.inr false) = x (some none) := by
  rfl

/-- The R coordinate is the true auxiliary site. -/
theorem augmentedConfigurationEquiv_apply_R (q : V → ℕ) (d : ℕ)
    (x : (s : Option (Option V)) →
      addedSiteSpace (addedSiteSpace (fun v : V => Fin (q v)) (Fin d)) (Fin d) s) :
    augmentedConfigurationEquiv q d x (Sum.inr true) = x none := by
  rfl

variable [Fintype V] [DecidableEq V]

/-- The sum-site configuration in the original physical,C,R copy order. -/
def augmentedSumReplicaCopiesEquiv (q : V → ℕ) (d k : ℕ) :
    Config k (fun s => Fin (augmentedDims q (fun _ => d) s)) ≃
      (Fin k → (∀ v : V, Fin (q v))) × ((Fin k → Fin d) × (Fin k → Fin d)) :=
  (augmentedReplicaConfigurationEquiv q d k).symm.trans
    (globalReplicaCopiesEquiv (fun v : V => Fin (q v)) (Fin d) (Fin d) k)

omit [DecidableEq V] in
/-- The physical replica mean extended by the identities on C and R,
expressed in the scanner coordinates. The equality also holds at k = 0,
where the normalized replica sum is zero. -/
theorem copyMean_augmentOperator_eq_replicaHamiltonian_kronecker
    (q : V → ℕ) (d k : ℕ) (H : Matrix (∀ v : V, Fin (q v)) (∀ v : V, Fin (q v)) ℂ) :
    copyMean (augmentedDims q (fun _ => d)) k
        (augmentOperator q (fun _ => d) H) =
      (((k : ℂ)⁻¹ • Matrix.replicaHamiltonian H k) ⊗ₖ
        (1 : Matrix ((Fin k → Fin d) × (Fin k → Fin d))
          ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)).submatrix
        (augmentedSumReplicaCopiesEquiv q d k)
        (augmentedSumReplicaCopiesEquiv q d k) := by
  simp only [copyMean, TensorPower.siteOp_eq_piKronecker]
  change (k : ℂ)⁻¹ • Matrix.replicaHamiltonian (augmentOperator q (fun _ => d) H) k = _
  rw [augmentOperator]
  let e : (∀ v, Fin ((augmentedDims q (fun _ => d)) v)) ≃
      (∀ v : V, Fin (q v)) × (Bool → Fin d) :=
    Equiv.sumPiEquivProdPi
      (fun v : V ⊕ Bool => Fin (augmentedDims q (fun _ => d) v))
  change (k : ℂ)⁻¹ • Matrix.replicaHamiltonian
    ((H ⊗ₖ (1 : Matrix (Bool → Fin d) (Bool → Fin d) ℂ)).submatrix e e) k = _
  have hcov := Matrix.replicaHamiltonian_submatrix_equiv
    (H ⊗ₖ (1 : Matrix (Bool → Fin d) (Bool → Fin d) ℂ)) e.symm k
  simp only [Equiv.symm_symm] at hcov
  rw [hcov]
  have hmean := TensorPower.replicaMean_kronecker_one (B := Bool → Fin d) H k
  simp only [TensorPower.siteOp_eq_piKronecker] at hmean
  change (k : ℂ)⁻¹ • Matrix.replicaHamiltonian
      (H ⊗ₖ (1 : Matrix (Bool → Fin d) (Bool → Fin d) ℂ)) k =
    (((k : ℂ)⁻¹ • Matrix.replicaHamiltonian H k) ⊗ₖ
      (1 : Matrix (Fin k → Bool → Fin d) (Fin k → Bool → Fin d) ℂ)).submatrix
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => ∀ v : V, Fin (q v))
          (fun _ => Bool → Fin d))
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => ∀ v : V, Fin (q v))
          (fun _ => Bool → Fin d)) at hmean
  change ((k : ℂ)⁻¹ • Matrix.replicaHamiltonian
    (H ⊗ₖ (1 : Matrix (Bool → Fin d) (Bool → Fin d) ℂ)) k).submatrix
      ((Equiv.refl (Fin k)).arrowCongr e.symm).symm
      ((Equiv.refl (Fin k)).arrowCongr e.symm).symm = _
  rw [hmean]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  change ((k : ℂ)⁻¹ • Matrix.replicaHamiltonian H k)
      (fun j v => x j (Sum.inl v)) (fun j v => y j (Sum.inl v)) *
      (if (fun j b => x j (Sum.inr b)) = (fun j b => y j (Sum.inr b)) then 1 else 0) =
    ((k : ℂ)⁻¹ • Matrix.replicaHamiltonian H k)
      (fun j v => x j (Sum.inl v)) (fun j v => y j (Sum.inl v)) *
      (if ((fun j => x j (Sum.inr false)), (fun j => x j (Sum.inr true))) =
        ((fun j => y j (Sum.inr false)), (fun j => y j (Sum.inr true))) then 1 else 0)
  simp only [Prod.mk.injEq, funext_iff, Bool.forall_bool, forall_and]

end EnergyCoordinates

/-! ### Permutations and replica metrics -/

section MetricCoordinates

open TensorPower PermutationRepresentation Matrix

variable {V : Type} [DecidableEq V]

local notation "ιO" q:max d:max =>
  addedSiteSpace (addedSiteSpace (fun v : V => Fin (q v)) (Fin d)) (Fin d)
local notation "ιS" q:max d:max =>
  fun s : V ⊕ Bool => Fin (augmentedDims q (fun _ => d) s)

/-- The same one-copy coordinate identification transports permutations of
any subsystem. The near auxiliary site is C=false and the far auxiliary
site is R=true. -/
theorem augmentedReplicaConfigurationEquiv_subsystemPerm
    (q : V → ℕ) (d k : ℕ) (Q : Finset (Option (Option V)))
    (σ : Equiv.Perm (Fin k)) (x : Config k (ιO q d)) :
    augmentedReplicaConfigurationEquiv q d k
        (subsystemPerm k (ιO q d) Q σ x) =
      subsystemPerm k (ιS q d) (Q.image augmentedSiteEquiv) σ
        (augmentedReplicaConfigurationEquiv q d k x) := by
  classical
  funext j s
  simp only [augmentedReplicaConfigurationEquiv, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply, subsystemPerm_apply]
  rcases s with v | (_ | _)
  · simp only [augmentedConfigurationEquiv_apply_physical, subsystemPerm_apply,
      (show Sum.inl v ∈ Q.image augmentedSiteEquiv ↔ some (some v) ∈ Q from
        (augmentedSiteEquiv (V := V)).injective.mem_finset_image
          (s := Q) (a := some (some v)))]
    rfl
  all_goals
    simp only [augmentedConfigurationEquiv_apply_C, augmentedConfigurationEquiv_apply_R,
      subsystemPerm_apply,
      (show Sum.inr false ∈ Q.image augmentedSiteEquiv ↔ some none ∈ Q from
        (augmentedSiteEquiv (V := V)).injective.mem_finset_image
          (s := Q) (a := some none)),
      (show Sum.inr true ∈ Q.image augmentedSiteEquiv ↔ none ∈ Q from
        (augmentedSiteEquiv (V := V)).injective.mem_finset_image
          (s := Q) (a := none))]
    rfl

variable [Fintype V]

/-- Changing the names of the physical and auxiliary sites preserves the
replica metric with its original full-system dimension. The scalar parameter
is arbitrary, and no nonempty-coordinate assumption is required. -/
theorem replicaMetric_submatrix_augmentedReplicaConfigurationEquiv
    (q : V → ℕ) (d k : ℕ) (t : ℝ) (Q : Finset (Option (Option V))) :
    replicaMetric (ιS q d) t k (Q.image augmentedSiteEquiv) =
      (replicaMetric (ιO q d) t k Q).submatrix
        (augmentedReplicaConfigurationEquiv q d k).symm
        (augmentedReplicaConfigurationEquiv q d k).symm := by
  classical
  -- The two one-copy descriptions have the same dimension `d`, so the common
  -- label weight is unchanged.
  have hdim : replicaDim (ιS q d) = replicaDim (ιO q d) :=
    Fintype.card_congr (augmentedConfigurationEquiv q d).symm
  have hw : replicaLabelWeight (ιS q d) t (k := k) =
      replicaLabelWeight (ιO q d) t (k := k) := by
    funext l
    simp only [replicaLabelWeight]
    rw [hdim]
  -- The coordinate equivalence intertwines the two subsystem permutations, so
  -- it reindexes every label projector.
  have key : ∀ l : IrrepLabel (Equiv.Perm (Fin k)),
      labelProj (subsystemPerm k (ιS q d) (Q.image augmentedSiteEquiv)) l =
        reindex (augmentedReplicaConfigurationEquiv q d k)
          (augmentedReplicaConfigurationEquiv q d k)
          (labelProj (subsystemPerm k (ιO q d) Q) l) := fun l =>
    labelProj_of_intertwine (augmentedReplicaConfigurationEquiv q d k)
      (fun σ x => (augmentedReplicaConfigurationEquiv_subsystemPerm q d k Q σ x).symm) l
  simp only [replicaMetric, labelObservable, hw]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [key l, reindex_apply, Matrix.submatrix_apply]

end MetricCoordinates

/-! ### The global replica energy -/

section EnergyExpectation

open TensorPower TensorPower.ReplicaTransport
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The scanner energy is the original global replica mean under the same
copywise configuration identification. The statement includes zero replicas
and requires no positivity or gap assumption. -/
theorem copyMean_augmentOperator_eq_globalReplicaMeanHamiltonian
    (q : V → ℕ) (d k : ℕ) (H : Matrix (∀ v : V, Fin (q v)) (∀ v : V, Fin (q v)) ℂ) :
    copyMean (augmentedDims q (fun _ => d)) k
        (augmentOperator q (fun _ => d) H) =
      (Matrix.globalReplicaMeanHamiltonian (fun v : V => Fin (q v)) (Fin d) (Fin d) H k).submatrix
        (augmentedReplicaConfigurationEquiv q d k).symm
        (augmentedReplicaConfigurationEquiv q d k).symm := by
  rw [copyMean_augmentOperator_eq_replicaHamiltonian_kronecker]
  ext x y
  simp only [Matrix.globalReplicaMeanHamiltonian, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, augmentedSumReplicaCopiesEquiv,
    Equiv.trans_apply]

/-- The exact complex energy expectation of a supplied scanner vector equals
that of the same vector in the successive physical,C,R coordinates.
No normalization, nonzero-vector or spectral hypothesis is imposed. -/
theorem star_dotProduct_copyMean_augmentOperator
    (q : V → ℕ) (d k : ℕ) (H : Matrix (∀ v : V, Fin (q v)) (∀ v : V, Fin (q v)) ℂ)
    (w : Config k (fun s => Fin (augmentedDims q (fun _ => d) s)) → ℂ) :
    star w ⬝ᵥ (copyMean (augmentedDims q (fun _ => d)) k
        (augmentOperator q (fun _ => d) H) *ᵥ w) =
      star (w ∘ augmentedReplicaConfigurationEquiv q d k) ⬝ᵥ
        (Matrix.globalReplicaMeanHamiltonian (fun v : V => Fin (q v)) (Fin d) (Fin d) H k *ᵥ
          (w ∘ augmentedReplicaConfigurationEquiv q d k)) := by
  simpa only [copyMean_augmentOperator_eq_globalReplicaMeanHamiltonian] using
    Matrix.star_dotProduct_submatrix_equiv
      (Matrix.globalReplicaMeanHamiltonian (fun v : V => Fin (q v)) (Fin d) (Fin d) H k)
      (augmentedReplicaConfigurationEquiv q d k) w

end EnergyExpectation

/-! ### The prevector in the augmented coordinates -/

section Prevector

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation
open scoped Matrix Kronecker

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- The literal augmented initial vector is fixed by full copy symmetry. -/
theorem symProj_mulVec_augmentedReplicaPrevector
    (q : V → ℕ) (d k : ℕ) (Ω : (∀ v : V, Fin (q v)) → ℂ)
    (ell : IrrepLabel (Equiv.Perm (Fin k))) :
    let n := augmentedDims q (fun _ ↦ d)
    let pre : Config k (fun v ↦ Fin (n v)) → ℂ :=
      replicaPrevector Ω d k ell ∘ augmentedSumReplicaCopiesEquiv q d k
    symProj (copyPerm ((v : V ⊕ Bool) → Fin (n v)) k) *ᵥ pre = pre := by
  classical
  intro n pre
  have hproduct :
      symProj (replicaJointCopyPerm (∀ v : V, Fin (q v)) (Fin d) (Fin d) k) *ᵥ
        replicaPrevector Ω d k ell = replicaPrevector Ω d k ell :=
    symProj_mulVec_of_mem _ (fun σ ↦ by
      rw [permOp_replicaJointCopyPerm]
      exact replicaPrevector_copyPerm_fixed Ω d k ell σ)
  have hcov := symProj_of_intertwine (augmentedSumReplicaCopiesEquiv (V := V) q d k)
    (φ := copyPerm ((v : V ⊕ Bool) → Fin (n v)) k)
    (ψ := replicaJointCopyPerm (∀ v : V, Fin (q v)) (Fin d) (Fin d) k)
    (fun σ x ↦ rfl)
  simpa only [hcov, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, pre] using
    congrArg (fun v ↦ v ∘ augmentedSumReplicaCopiesEquiv (V := V) q d k) hproduct

open Classical in
/-- Each original auxiliary site of the literal augmented initial vector
has the same supplied label. C is false and R is true. -/
theorem labelProj_auxiliary_mulVec_augmentedReplicaPrevector
    (q : V → ℕ) (d k : ℕ) (Ω : (∀ v : V, Fin (q v)) → ℂ)
    (ell : IrrepLabel (Equiv.Perm (Fin k))) (b : Bool) :
    let n := augmentedDims q (fun _ ↦ d)
    let pre : Config k (fun v ↦ Fin (n v)) → ℂ :=
      replicaPrevector Ω d k ell ∘ augmentedSumReplicaCopiesEquiv q d k
    labelProj (subsystemPerm k (fun v ↦ Fin (n v)) {Sum.inr b}) ell *ᵥ pre = pre := by
  classical
  intro n pre
  have hcov (Q : Finset (Option (Option V))) :=
    labelProj_of_intertwine (augmentedReplicaConfigurationEquiv (V := V) q d k)
      (fun σ x ↦ (augmentedReplicaConfigurationEquiv_subsystemPerm q d k Q σ x).symm) ell
  have haux := labelProj_globalReplicaCopiesEquiv_auxiliary
    (fun v : V ↦ Fin (q v)) (Fin d) (Fin d) k ell ell
  have hfixed := replicaPrevector_auxiliary_label_fixed Ω d k ell
  cases b
  · have hC :
        labelProj (subsystemPerm k (fun v ↦ Fin (n v)) {Sum.inr false}) ell =
          (1 ⊗ₖ (labelProj (copyPerm (Fin d) k) ell ⊗ₖ 1)).submatrix
            (augmentedSumReplicaCopiesEquiv q d k)
            (augmentedSumReplicaCopiesEquiv q d k) := by
      simpa only [Finset.image_singleton, Matrix.reindex_apply, ← haux.1,
        Matrix.submatrix_submatrix, n,
        show augmentedSiteEquiv (some none : Option (Option V)) = Sum.inr false from rfl,
        augmentedSumReplicaCopiesEquiv, Equiv.coe_trans] using hcov {some none}
    simpa only [hC, pre, Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id] using
      congrArg (fun v ↦ v ∘ augmentedSumReplicaCopiesEquiv (V := V) q d k) hfixed.1
  · have hR :
        labelProj (subsystemPerm k (fun v ↦ Fin (n v)) {Sum.inr true}) ell =
          (1 ⊗ₖ (1 ⊗ₖ labelProj (copyPerm (Fin d) k) ell)).submatrix
            (augmentedSumReplicaCopiesEquiv q d k)
            (augmentedSumReplicaCopiesEquiv q d k) := by
      simpa only [Finset.image_singleton, Matrix.reindex_apply, ← haux.2,
        Matrix.submatrix_submatrix, n,
        show augmentedSiteEquiv (none : Option (Option V)) = Sum.inr true from rfl,
        augmentedSumReplicaCopiesEquiv, Equiv.coe_trans] using hcov {none}
    simpa only [hR, pre, Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id] using
      congrArg (fun v ↦ v ∘ augmentedSumReplicaCopiesEquiv (V := V) q d k) hfixed.2

/-- Reindexing the physical and auxiliary sites preserves the Euclidean norm
of the replica prevector. -/
theorem norm_augmentedReplicaPrevector_eq_global
    {V : Type} [Fintype V] [DecidableEq V] (q : V → ℕ) (d k : ℕ)
    (Ω : (∀ v : V, Fin (q v)) → ℂ) (ell : IrrepLabel (Equiv.Perm (Fin k))) :
    ‖WithLp.toLp 2
      (replicaPrevector Ω d k ell ∘ augmentedSumReplicaCopiesEquiv q d k)‖ =
      ‖WithLp.toLp 2 (replicaPrevector Ω d k ell ∘
        globalReplicaCopiesEquiv (fun v : V ↦ Fin (q v)) (Fin d) (Fin d) k)‖ := by
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (augmentedReplicaConfigurationEquiv (V := V) q d k)).norm_map
      (WithLp.toLp 2 (replicaPrevector Ω d k ell ∘
        globalReplicaCopiesEquiv (fun v : V ↦ Fin (q v)) (Fin d) (Fin d) k))

/-- The replica prevector is nonzero in the augmented site coordinates exactly
when it is nonzero in the original physical and auxiliary coordinates. -/
theorem augmentedReplicaPrevector_ne_zero_iff_global
    {V : Type} [Fintype V] [DecidableEq V] (q : V → ℕ) (d k : ℕ)
    (Ω : (∀ v : V, Fin (q v)) → ℂ) (ell : IrrepLabel (Equiv.Perm (Fin k))) :
    replicaPrevector Ω d k ell ∘ augmentedSumReplicaCopiesEquiv q d k ≠ 0 ↔
      WithLp.toLp 2 (replicaPrevector Ω d k ell ∘
        globalReplicaCopiesEquiv (fun v : V ↦ Fin (q v)) (Fin d) (Fin d) k) ≠ 0 := by
  simpa only [ne_eq, norm_eq_zero, WithLp.toLp_eq_zero] using
    (iff_of_eq (congrArg (fun r : ℝ ↦ r ≠ 0)
      (norm_augmentedReplicaPrevector_eq_global q d k Ω ell)))

/-- Nonvanishing, copy symmetry and the mean-energy eigen-equation are preserved
in the augmented scanner coordinates. -/
theorem augmented_prevector_properties_of_global
    {V : Type} [Fintype V] [DecidableEq V] (q : V → ℕ) (d k : ℕ)
    (Ω : (∀ v : V, Fin (q v)) → ℂ) (ell : IrrepLabel (Equiv.Perm (Fin k)))
    (H : Matrix (∀ v : V, Fin (q v)) (∀ v : V, Fin (q v)) ℂ) (e : ℝ)
    (hne : WithLp.toLp 2 (replicaPrevector Ω d k ell ∘
      globalReplicaCopiesEquiv (fun v : V ↦ Fin (q v)) (Fin d) (Fin d) k) ≠ 0)
    (heigen : Matrix.globalReplicaMeanHamiltonian (fun v : V ↦ Fin (q v)) (Fin d) (Fin d) H k *ᵥ
        (replicaPrevector Ω d k ell ∘
          globalReplicaCopiesEquiv (fun v : V ↦ Fin (q v)) (Fin d) (Fin d) k) =
      (e : ℂ) • (replicaPrevector Ω d k ell ∘
        globalReplicaCopiesEquiv (fun v : V ↦ Fin (q v)) (Fin d) (Fin d) k)) :
    let dims := augmentedDims q (fun _ ↦ d)
    let pre := replicaPrevector Ω d k ell ∘ augmentedSumReplicaCopiesEquiv q d k
    pre ≠ 0 ∧ pre ∈ symmetricSubspace k (fun v ↦ Fin (dims v)) ∧
      copyMean dims k (augmentOperator q (fun _ ↦ d) H) *ᵥ pre = (e : ℂ) • pre := by
  classical
  intro dims pre
  let ecoord := augmentedReplicaConfigurationEquiv (V := V) q d k
  have hpreEq : pre ∘ ecoord = replicaPrevector Ω d k ell ∘
      globalReplicaCopiesEquiv (fun v : V ↦ Fin (q v)) (Fin d) (Fin d) k := by
    simp only [pre, augmentedSumReplicaCopiesEquiv, Equiv.coe_trans,
      Function.comp_assoc, ecoord, Equiv.symm_comp_self, Function.comp_id]
  refine ⟨?_, ?_, ?_⟩
  · exact (augmentedReplicaPrevector_ne_zero_iff_global q d k Ω ell).mpr hne
  · have hfixed : symProj (copyPerm ((v : V ⊕ Bool) → Fin (dims v)) k) *ᵥ pre = pre :=
      symProj_mulVec_augmentedReplicaPrevector q d k Ω ell
    rw [← hfixed]
    exact symProj_mulVec_mem _ _
  · have hglobal : Matrix.globalReplicaMeanHamiltonian (fun v : V ↦ Fin (q v))
        (Fin d) (Fin d) H k *ᵥ (pre ∘ ecoord) = (e : ℂ) • (pre ∘ ecoord) := by
      rw [hpreEq]
      exact heigen
    rw [copyMean_augmentOperator_eq_globalReplicaMeanHamiltonian]
    ext x
    simpa only [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
      Function.comp_apply, ecoord, Equiv.apply_symm_apply, Pi.smul_apply] using
      congrFun hglobal (ecoord.symm x)

end Prevector

/-! ### The root of the transport in the original coordinates -/

section RootCompression

open Matrix PermutationRepresentation Entropy
open TensorPower TensorPower.ReplicaTransport
open scoped Matrix ComplexOrder MatrixOrder unitInterval

variable {V : Type} [Fintype V] [DecidableEq V]

local notation "ιO" q:max d:max =>
  addedSiteSpace (addedSiteSpace (fun v : V => Fin (q v)) (Fin d)) (Fin d)
local notation "nS" q:max d:max => augmentedDims q (fun _ => d)
local notation "ιS" q:max d:max => fun s => Fin ((nS q d) s)

local instance augmentedRootOriginalConfigDecidableEq (q : V → ℕ) (d k : ℕ) :
    DecidableEq (Config k (ιO q d)) := Fintype.decidablePiFintype

local instance augmentedRootScannerConfigDecidableEq (q : V → ℕ) (d k : ℕ) :
    DecidableEq (Config k (ιS q d)) := Fintype.decidablePiFintype

/-- The actual band matrix in the original site coordinates. The inverse
images retain all three regions and the original full-system weights.
No partition or positivity premise is needed for this equality. -/
theorem bandMetric_submatrix_augmentedReplicaConfigurationEquiv
    (q : V → ℕ) (d k : ℕ) (t : ℝ) (π : PYF (V ⊕ Bool)) :
    bandMetric (nS q d) t k π =
      (((replicaMetric (ιO q d) t k (π.P.image augmentedSiteEquiv.symm))⁻¹ *
        (replicaMetric (ιO q d) t k (π.F.image augmentedSiteEquiv.symm))⁻¹ *
          replicaMetric (ιO q d) t k (π.Y.image augmentedSiteEquiv.symm)) ^ 2).submatrix
            (augmentedReplicaConfigurationEquiv q d k).symm
            (augmentedReplicaConfigurationEquiv q d k).symm := by
  classical
  have hmetric (Q : Finset (V ⊕ Bool)) :
      replicaMetric (ιS q d) t k Q =
        (replicaMetric (ιO q d) t k (Q.image augmentedSiteEquiv.symm)).submatrix
          (augmentedReplicaConfigurationEquiv q d k).symm
          (augmentedReplicaConfigurationEquiv q d k).symm := by
    exact (congrArg (replicaMetric (ιS q d) t k)
      (show Q = (Q.image augmentedSiteEquiv.symm).image augmentedSiteEquiv from by
        simp only [Finset.image_image, Equiv.self_comp_symm, Finset.image_id])).trans
      (replicaMetric_submatrix_augmentedReplicaConfigurationEquiv q d k t
        (Q.image augmentedSiteEquiv.symm))
  simp only [bandMetric, leafMetric, leafRoot, hmetric, Matrix.inv_submatrix_equiv,
    pow_two, Matrix.submatrix_mul_equiv]

/-- The same actual root and supplied symmetric coordinates give the
ordered product of original-coordinate compressed band means. Real powers
and the normalized filtering formula retain the same vector, including
the zero-vector case. The interpolation parameter is arbitrary. -/
theorem rootPath_augmented_compressed_bandProduct
    (q : V → ℕ) (d : ℕ) [∀ v, NeZero (q v)] [NeZero d]
    {K : ℕ} {H : Type*} [DecidableEq H] {C : H → Type*}
    [∀ h, DecidableEq (C h)]
    (D : TransportData (V ⊕ Bool) K H C) (hD : D.IsAdmissible)
    {t : ℝ} (ht : 0 ≤ t) (k N : ℕ)
    (hcomm : D.CrossBandCommute (nS q d) t k)
    (ZS : Matrix (Config k (ιS q d)) (Fin N) ℂ)
    (hZ : ZSᴴ * ZS = 1)
    (hZZ : ZS * ZSᴴ = symProj (copyPerm (∀ v, Fin ((nS q d) v)) k))
    (preS : Config k (ιS q d) → ℂ)
    (hsym : symProj (copyPerm (∀ v, Fin ((nS q d) v)) k) *ᵥ preS = preS)
    (p : ℝ) :
    let e := augmentedReplicaConfigurationEquiv (V := V) q d k
    let ZO := ZS.submatrix e id
    let vO := preS ∘ e
    let T := D.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)
    let AO := fun (j : Σ h, Option (C h)) (g : Fin K) =>
      ((replicaMetric (ιO q d) t k
          ((D.leafPart j g).P.image augmentedSiteEquiv.symm))⁻¹ *
        (replicaMetric (ιO q d) t k
          ((D.leafPart j g).F.image augmentedSiteEquiv.symm))⁻¹ *
        replicaMetric (ιO q d) t k
          ((D.leafPart j g).Y.image augmentedSiteEquiv.symm)) ^ 2
    let B := fun j g => ZOᴴ * AO j g * ZO
    let M := (List.ofFn fun g : Fin K => T.eval (B · g)).prod
    let w := Matrix.toEuclideanLin (M ^ (-(1 / 4) : ℝ))
      (WithLp.toLp 2 (ZOᴴ *ᵥ vO))
    M.PosDef ∧
      D.rootPath (nS q d) t k p * ZS = ZS * M ∧
      (∀ r : ℝ, D.rootPath (nS q d) t k p ^ r * ZS = ZS * M ^ r) ∧
      Transport.filteredNormSq (D.rootPath (nS q d) t k p) preS = ‖w‖ ^ 2 ∧
      Transport.filteredVector (D.rootPath (nS q d) t k p) preS =
        ZS *ᵥ ((‖w‖⁻¹ : ℂ) • w).ofLp := by
  classical
  intro e ZO vO T AO B M w
  have hroot := TransportData.rootPath_compressed_bandProduct
    (nS q d) D hD ht k N hcomm ZS hZ hZZ p
  have hrecover : ZO.submatrix e.symm (id : Fin N → Fin N) = ZS := by
    simp only [ZO, Matrix.submatrix_submatrix, Function.comp_id, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  have hA (j : Σ h, Option (C h)) (g : Fin K) :
      bandMetric (nS q d) t k (D.leafPart j g) =
        (AO j g).submatrix e.symm e.symm :=
    bandMetric_submatrix_augmentedReplicaConfigurationEquiv q d k t (D.leafPart j g)
  have hB (j : Σ h, Option (C h)) (g : Fin K) :
      ZSᴴ * bandMetric (nS q d) t k (D.leafPart j g) * ZS = B j g := by
    simp only [B, hA, ← hrecover, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hroot' : M.PosDef ∧ D.rootPath (nS q d) t k p * ZS = ZS * M := by
    simpa only [M, T, hB] using hroot
  refine ⟨hroot'.1, hroot'.2, fun r =>
    (MeanTree.posDef_eval (D.posDef_input hD ht hcomm) T).posSemidef.rpow_intertwine
      hroot'.1.posSemidef ZS hroot'.2 r, ?_⟩
  have hpre : ZS *ᵥ (ZOᴴ *ᵥ vO) = preS := by
    simpa only [ZO, vO, Matrix.conjTranspose_submatrix, Matrix.submatrix_mulVec_equiv,
      Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      Matrix.mulVec_mulVec, hZZ] using hsym
  have hnorm : Transport.filteredNormSq M (ZOᴴ *ᵥ vO) = ‖w‖ ^ 2 :=
    Matrix.re_star_dotProduct_self_eq_norm_sq _
  simpa only [hpre, Transport.filteredVector, hnorm, Real.sqrt_sq_eq_abs, abs_norm,
    WithLp.ofLp_smul, Transport.filteredRaw, w, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, TransportData.rootPath, T] using And.intro
      (Transport.filteredNormSq_intertwine
        (MeanTree.posDef_eval (D.posDef_input hD ht hcomm) T).posSemidef
        hroot'.1.posSemidef ZS hroot'.2 hZ (ZOᴴ *ᵥ vO))
      (Transport.filteredVector_intertwine
        (MeanTree.posDef_eval (D.posDef_input hD ht hcomm) T).posSemidef
        hroot'.1.posSemidef ZS hroot'.2 hZ (ZOᴴ *ᵥ vO))

end RootCompression

end LGT.SiteDimensions

end
