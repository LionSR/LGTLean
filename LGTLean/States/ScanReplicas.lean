/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.ChargeSelection
import LGTLean.States.PEPS.SiteDimensions.RoughLowerPrevector
import LGTLean.States.PEPS.SiteDimensions.SchmidtBellPrevector
import LGTLean.States.ScanStatement

/-!
# The replicas in the scan of a collar

`LGT.AreaLawInterface.ScanStatement` does not mention replicas. Its proof uses, for `k` copies of
the state `Ψ`, a vector with two auxiliary sites, the family of all local terms as an energy on the
copies, and a stage `s` and a parameter `p` of the scan. This file fixes these objects, so that the
three parts (a), (b), (c) of the conclusion are proved for the same ones.

* `LGT.AreaLawInterface.LocalTerms.total` — the sum `H` of all terms.
* `LGT.AreaLawInterface.LocalTerms.nearEnergy`, `LGT.AreaLawInterface.LocalTerms.farEnergy`,
  `LGT.AreaLawInterface.LocalTerms.energy` — the terms with the identity on the auxiliary sites.
* `LGT.AreaLawInterface.replicaVector` — the vector on `k` copies, for a sequence of labels.
* `LGT.AreaLawInterface.IsLabelSequence` — the properties of the labels.
* `LGT.AreaLawInterface.chargeTree` — the tree on the terminal partitions at a charge.
* `LGT.AreaLawInterface.chargeExcess` — the number `δ`: the excess of the mean energy at a charge,
  in units of the gap.

## Main results

* `LGT.AreaLawInterface.LocalTerms.sum_energy_term` — the sum of the energy terms is `H ⊗ 1`.
* `LGT.AreaLawInterface.LocalTerms.nearEnergy_spec`,
  `LGT.AreaLawInterface.LocalTerms.farEnergy_spec` — the terms are between `0` and `1` and act on
  their supports; these are the designated supports of a scan with the same anchors, respectively
  sets that avoid the truncation set.
* `LGT.AreaLawInterface.exists_isLabelSequence` — **the labels exist, and the vectors are
  eigenvectors of the energy**.
-/

open Matrix ManyBody TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan
open TNLean.PEPS.AreaLaw.Scan.CollarScan TNLean.PEPS.AreaLaw.Scan.CollarScan.ActualTerminals
open scoped BigOperators Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AreaLawInterface

/-! ### The energy -/

section Energy

variable {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))}
  {S₀ : Finset ↥Λ} {r₀ : ℕ} {κ κ' : Type} [Fintype κ] [Fintype κ'] {e g : ℝ}
  (t : LocalTerms Ψ S₀ r₀ κ κ' e g) (d : ℕ)

namespace LocalTerms

/-- The sum of all terms. -/
def total : Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ := ∑ i, t.near i + ∑ j, t.far j

/-- The terms near `S₀`, with the identity on two auxiliary sites of dimension `d` and with the
designated supports of a scan. -/
def nearEnergy : EnergyTerms (↥Λ ⊕ Bool) (SiteDimensions.augmentedDims q fun _ ↦ d) κ where
  term i := SiteDimensions.augmentOperator q (fun _ ↦ d) (t.near i)
  support i := (designatedSupport (planeDomainGraph Λ) S₀ r₀ (t.anchor i)).map
    ⟨Sum.inl, Sum.inl_injective⟩

/-- The other terms, with the identity on the auxiliary sites. -/
def farEnergy : EnergyTerms (↥Λ ⊕ Bool) (SiteDimensions.augmentedDims q fun _ ↦ d) κ' where
  term j := SiteDimensions.augmentOperator q (fun _ ↦ d) (t.far j)
  support _ := S₀ᶜ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- The energy of all terms. -/
def energy : EnergyTerms (↥Λ ⊕ Bool) (SiteDimensions.augmentedDims q fun _ ↦ d) (κ ⊕ κ') :=
  sumTerms (t.nearEnergy d) (t.farEnergy d)

/-- The sum of the energy terms is `H ⊗ 1`. -/
theorem sum_energy_term :
    ∑ i, (t.energy d).term i = SiteDimensions.augmentOperator q (fun _ ↦ d) t.total := by
  rw [Fintype.sum_sum_type]
  change ∑ i, SiteDimensions.augmentOperator q (fun _ ↦ d) (t.near i) +
    ∑ j, SiteDimensions.augmentOperator q (fun _ ↦ d) (t.far j) = _
  rw [← SiteDimensions.augmentOperator_sum, ← SiteDimensions.augmentOperator_sum]
  ext σ τ
  simp only [total, SiteDimensions.augmentOperator, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.add_apply, add_mul]

/-- The designated support of a near term is the ball of radius `r₀` about its anchor. -/
theorem designatedSupport_anchor (i : κ) :
    designatedSupport (planeDomainGraph Λ) S₀ r₀ (t.anchor i) =
      graphBall (planeDomainGraph Λ) (t.anchor i) r₀ := by
  obtain ⟨y, hy, hd⟩ := t.exists_edist_le i
  have h : setEdist (planeDomainGraph Λ) S₀ (t.anchor i) ≤ r₀ := (setEdist_le_edist hy).trans hd
  have htop : setEdist (planeDomainGraph Λ) S₀ (t.anchor i) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top r₀) h
  have hn : (setEdist (planeDomainGraph Λ) S₀ (t.anchor i)).toNat ≤ r₀ :=
    ENat.toNat_le_of_le_natCast h
  rw [designatedSupport, ite_eq_right htop, truncationRadius, max_eq_left (by omega)]

/-- A near term acts on its designated support. -/
theorem near_isSupportedOn (i : κ) :
    IsSupportedOn (X := fun v ↦ Fin (q v)) (t.near i)
      (designatedSupport (planeDomainGraph Λ) S₀ r₀ (t.anchor i)) := by
  rw [designatedSupport_anchor]
  exact t.near_mem i

/-- The near energy terms are between `0` and `1` and act on their supports. -/
theorem nearEnergy_spec : (∀ i, 0 ≤ (t.nearEnergy d).term i) ∧ (∀ i, (t.nearEnergy d).term i ≤ 1) ∧
    ∀ i, IsSupportedOn ((t.nearEnergy d).term i) ((t.nearEnergy d).support i) :=
  ⟨fun i ↦ (SiteDimensions.augmentOperator_mem_Icc q _ (t.near_nonneg i) (t.near_le_one i)).1,
    fun i ↦ (SiteDimensions.augmentOperator_mem_Icc q _ (t.near_nonneg i) (t.near_le_one i)).2,
    fun i ↦ SiteDimensions.augmentOperator_isSupportedOn q _ (t.near_isSupportedOn i)⟩

/-- The far energy terms are between `0` and `1` and act on their supports. -/
theorem farEnergy_spec : (∀ j, 0 ≤ (t.farEnergy d).term j) ∧ (∀ j, (t.farEnergy d).term j ≤ 1) ∧
    ∀ j, IsSupportedOn ((t.farEnergy d).term j) ((t.farEnergy d).support j) :=
  ⟨fun j ↦ (SiteDimensions.augmentOperator_mem_Icc q _ (t.far_nonneg j) (t.far_le_one j)).1,
    fun j ↦ (SiteDimensions.augmentOperator_mem_Icc q _ (t.far_nonneg j) (t.far_le_one j)).2,
    fun j ↦ SiteDimensions.augmentOperator_isSupportedOn q _ (t.far_mem j)⟩

/-- The support of a far energy term avoids `S₀`. -/
theorem farEnergy_support (j : κ') : ∃ B : Finset ↥Λ,
    (t.farEnergy d).support j = B.map ⟨Sum.inl, Sum.inl_injective⟩ ∧ Disjoint B S₀ :=
  ⟨S₀ᶜ, rfl, disjoint_compl_left⟩

/-- The energy on `k` copies is the mean over the copies of `H ⊗ 1`. -/
theorem replicaEnergy_energy (k : ℕ) :
    (t.energy d).replicaEnergy k = copyMean (SiteDimensions.augmentedDims q fun _ ↦ d) k
      (SiteDimensions.augmentOperator q (fun _ ↦ d) t.total) :=
  SiteDimensions.replicaEnergy_eq_copyMean _ _ (t.sum_energy_term d) k

end LocalTerms

end Energy

/-! ### The vectors on the copies -/

section Labels

variable {V : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}

/-- **The vector on `k` copies** of the sites and two auxiliary sites of dimension `d`, in the
coordinates of the scan: the replica prevector of `Ψ` with the label `ell k`. -/
def replicaVector (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))) (d : ℕ)
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (k : ℕ) :
    Config k (fun v ↦ Fin (SiteDimensions.augmentedDims q (fun _ ↦ d) v)) → ℂ :=
  replicaPrevector Ψ d k (ell k) ∘ SiteDimensions.augmentedSumReplicaCopiesEquiv q d k

/-- **The labels** `ell k` for the state `Ψ` and the set `E` of eigenvectors on `X`: the prevectors
are nonzero with norm at most one, the typical vector has an overlap that is at least the inverse of
a power of `k`, and `log dim (ell k) = k S_ent + o(k)`. -/
structure IsLabelSequence (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))) (X : Finset V)
    (E : Finset (RegionConfig (fun v ↦ Fin (q v)) X))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) : Prop where
  /-- The prevectors are nonzero with norm at most one. -/
  unit : ∀ k : ℕ, 0 < k →
    let ξ := WithLp.toLp 2 (replicaPrevector Ψ E.card k (ell k) ∘
      globalReplicaCopiesEquiv (fun v ↦ Fin (q v)) (Fin E.card) (Fin E.card) k)
    ξ ≠ 0 ∧ ‖ξ‖ ≤ 1
  /-- The overlap with the copies of the typical vector. -/
  mass : let ΨX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv (fun v ↦ Fin (q v)) X) Ψ
    let ψ : ComplConfig (fun v ↦ Fin (q v)) X × Fin E.card → ℂ := fun x ↦
      compressedTypicalPureState ΨX E ((Finset.equivFin E).symm x.2, x.1)
    ∀ᶠ k : ℕ in atTop, (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
      ‖WithLp.toLp 2
        (((1 : Matrix (Fin k → ComplConfig (fun v ↦ Fin (q v)) X)
          (Fin k → ComplConfig (fun v ↦ Fin (q v)) X) ℂ) ⊗ₖ
          labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
          (fun x : (Fin k → ComplConfig (fun v ↦ Fin (q v)) X) ×
            (Fin k → Fin E.card) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2
  /-- The growth of the dimensions of the labels. -/
  dim : Asymptotics.IsLittleO atTop
    (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * selectedEntropy Ψ X E) (fun k : ℕ ↦ (k : ℝ))

end Labels

section Existence

variable {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} [∀ v, NeZero (q v)]
  {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))}
  {S₀ : Finset ↥Λ} {r₀ : ℕ} {κ κ' : Type} [Fintype κ] [Fintype κ'] {e g : ℝ}
  (t : LocalTerms Ψ S₀ r₀ κ κ' e g)

/-- **The labels exist**, for a set `E` of eigenvectors with positive weight, and the vectors on the
copies are nonzero, symmetric under the permutations of the copies and eigenvectors of the energy
with eigenvalue `e`. -/
theorem exists_isLabelSequence (hΨ : ‖Ψ‖ = 1) (X : Finset ↥Λ)
    (E : Finset (RegionConfig (fun v ↦ Fin (q v)) X))
    (hz : 0 < (regionState_isHermitian (X := fun v ↦ Fin (q v)) X Ψ).spectralRestrictionMass E) :
    ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)), IsLabelSequence Ψ X E ell ∧
      ∀ k : ℕ, 0 < k → replicaVector Ψ E.card ell k ≠ 0 ∧
        replicaVector Ψ E.card ell k ∈ symmetricSubspace k
          (fun v ↦ Fin (SiteDimensions.augmentedDims q (fun _ ↦ E.card) v)) ∧
        (t.energy E.card).replicaEnergy k *ᵥ replicaVector Ψ E.card ell k =
          (e : ℂ) • replicaVector Ψ E.card ell k := by
  obtain ⟨ell, hpre, hmass, hdim⟩ :=
    SiteDimensions.exists_schmidtBellPrevector_sites t.total Ψ e hΨ t.mulVec_eq X E hz
  refine ⟨ell, ⟨fun k hk ↦ ⟨(hpre k hk).1, (hpre k hk).2.1⟩, hmass, hdim⟩, fun k hk ↦ ?_⟩
  rw [t.replicaEnergy_energy]
  exact SiteDimensions.augmented_prevector_properties_of_global q E.card k Ψ (ell k) t.total e
    (hpre k hk).1 (hpre k hk).2.2.1

end Existence

/-! ### A charge of the scan -/

section Charge

variable {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} [∀ v, NeZero (q v)]
  {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))}
  {S₀ : Finset ↥Λ} {r₀ : ℕ} {κ κ' : Type} [Fintype κ] [LinearOrder κ] [Fintype κ'] {e g : ℝ}

/-- **The tree of a charge**: the weights of the terminal partitions at the stage `s` and the
parameter `p`. -/
def chargeTree (S : CollarScan ↥Λ κ) (hm : 0 < S.m) (hM : 0 < S.M) (s : Fin (S.n * S.m)) (p : ℝ) :
    MeanTree (terminalFamily S.K S.m S.M (S.n * S.m)) :=
  ((S.actualChargeData hm hM s.val).tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
    (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)

/-- **The excess of the energy at a charge**, in units of the gap `g`: `δ = (μ - e) / g`, where `μ`
is the mean energy per copy of the filtered vector at the stage `s` and the parameter `p`, for the
weight `W` and `k` copies. -/
def chargeExcess (S : CollarScan ↥Λ κ) (hm : 0 < S.m) (hM : 0 < S.M)
    (t : LocalTerms Ψ S₀ r₀ κ κ' e g) (d : ℕ) [NeZero d]
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (W : ℝ) (k : ℕ) (s : Fin (S.n * S.m))
    (p : ℝ) : ℝ :=
  let v := Matrix.Transport.filteredVector ((S.actualChargeData hm hM s.val).rootPath
    (SiteDimensions.augmentedDims q fun _ ↦ d) (W / (S.K : ℝ) / 2) k p) (replicaVector Ψ d ell k)
  ((star v ⬝ᵥ ((t.energy d).replicaEnergy k *ᵥ v)).re - e) / g

end Charge

end AreaLawInterface

end LGT

end
