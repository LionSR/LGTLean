/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Models.PureFlux.Defs
import LGTLean.Models.SU2Lattice.Untruncated
import LGTLean.Realization.SU2ClebschGordan

/-!
# Truncation of the spin of the links in `SU(2)` lattice gauge theory

The untruncated Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on an arbitrary
finite lattice without links from a vertex to itself
(`LGT.SU2Lattice.Untruncated.hamiltonian`), with real electric coupling and masses
and with every loop and hopping term accompanied by its adjoint, generates one unitary group on the
square-summable functions of the states `|j m n⟩` of the links and the occupations of the vertices.
With

`χ_e = 2 |t_e| + 4 ∑_{p ∋ e} |β_p|`,

the spin of the link `e` leaks within time `T` from `2j ≤ k` to `2j > k + m` with amplitude at most
`(χ_e |T|)^{m+1} / (m+1)!`, and truncating all links at `2j ≤ k + m` changes the evolution by at
most `√|E| (χ|T|)^{m+1}/(m+1)! + |E| (χ|T|)^{m+2}/(m+2)!`.

These are the statements of `LGTLean.Gauge.FluxTruncation` for `n = 2`; the present file checks
their hypotheses: in the basis of the states `|j m n⟩` and the occupations the link variables are
unitary, the fermions canonical, and a link variable changes `2j` by one.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
662–672 and 954–971, for `SU(2)`. The source takes `χ = 16 |g_B| + 8 |g_GM|` on the square lattice,
where a link is in two plaquettes, bounding the four matrix elements of the link variable one by
one; since they form a unitary matrix, and since the two parts of a hopping term are bilinear in
anticommuting fermions, `χ = 8 |g_B| + 2 |g_GM|` suffices.

**Scope restriction (normalization and basis):** the link variable is that of
`LGT.SU2Lattice.Untruncated`; see `docs/paper-gaps/su2_monomial_coupling.tex`.

## Main results

* `LGT.SU2Lattice.Untruncated.isUnitary`, `LGT.SU2Lattice.Untruncated.isFluxHeight`.
* `LGT.SU2Lattice.Untruncated.existsUnique_isGeneratedBy`,
  `LGT.SU2Lattice.Untruncated.leakage`, `LGT.SU2Lattice.Untruncated.truncation`.
-/

open Matrix ManyBody
open scoped TensorProduct lp Nat

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

/-! ### One link and one site -/

/-- The label of a link state `|j m n⟩`: the number `2j` and the two magnetic indices. -/
abbrev LinkLabel : Type := Σ k : ℕ, Fin (k + 1) × Fin (k + 1)

/-- The label of an occupation state of a site of two-colour fermions. -/
abbrev SiteLabel : Type := Unit ⊕ Fin 2 ⊕ Unit

section Link

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- **The reverse link variable is the adjoint of the link variable** in the basis `|j m n⟩`. -/
theorem isAdjoint_U (i j : Fin 2) :
    IsAdjoint linkBasis ((normCoupling D hD).U i j) ((normCoupling D hD).Urev j i) :=
  IsAdjoint.symm fun x y ↦ by
    rw [← linkInnerHom_eq_basisInner, ← linkInnerHom_eq_basisInner, linkInnerHom_Urev]

/-- The operators coupling the neighbouring blocks map the block `2j` to the blocks `2j ± 1`. -/
theorem fst_mem_of_repr_blockOp (a : ∀ J K : ℕ, Matrix (Fin (K + 1)) (Fin (J + 1)) ℂ)
    (b : ∀ J K : ℕ, Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ) {k j : LinkLabel}
    (hj : linkBasis.repr (LGT.RepBasis.blockOp (normCoupling D hD).nbr a b (linkBasis k)) j ≠ 0) :
    j.1 ∈ ({k.1 - 1, k.1 + 1} : Finset ℕ) := by
  rw [linkBasis_apply] at hj
  have h : LGT.RepBasis.blockOp (normCoupling D hD).nbr a b (DFinsupp.single k.1
      (Matrix.single k.2.1 k.2.2
        ((monoNorm k.1 k.2.1 / monoNorm k.1 k.2.2 : ℝ) : ℂ))) j.1 ≠ 0 := fun h ↦ hj (by
    change (blockBasis j.1).repr _ j.2 = 0
    rw [h, map_zero]; rfl)
  rw [LGT.RepBasis.blockOp_single_apply, normCoupling_nbr] at h
  by_contra h2
  exact h (ite_eq_right h2)

/-- **The operators coupling the neighbouring blocks change `2j` by at most one.** -/
theorem raisesBy_blockOp (a : ∀ J K : ℕ, Matrix (Fin (K + 1)) (Fin (J + 1)) ℂ)
    (b : ∀ J K : ℕ, Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ) :
    RaisesBy linkBasis Sigma.fst 1 (LGT.RepBasis.blockOp (normCoupling D hD).nbr a b) :=
  fun k j hj ↦ by
    have h1 := fst_mem_of_repr_blockOp hD a b hj
    rw [Finset.mem_insert, Finset.mem_singleton] at h1
    omega

/-- The electric energy on the states `|j m n⟩`. -/
theorem electric_linkBasis (f : ℕ → ℂ) (k : LinkLabel) :
    LGT.RepBasis.electric f (linkBasis k) = f k.1 • linkBasis k := by
  rw [linkBasis_apply, LGT.RepBasis.electric_single, DFinsupp.single_smul]

end Link

/-- The creation operators are the adjoints of the annihilation operators in the occupation
basis. -/
theorem isAdjoint_c (a : Fin 2) : IsAdjoint SU2Fermion.siteBasis (SU2Fermion.c a)
    (SU2Fermion.cdag a) := by
  refine basisInner_apply_of_basis fun k j ↦ ?_
  rw [← star_basisInner, basisInner_basis_left, basisInner_basis_left]
  fin_cases a <;> rcases k with k | k | k <;> rcases j with j | j | j <;>
    fin_cases k <;> fin_cases j <;>
    simp [SU2Fermion.siteBasis, SU2Half.ε, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem isAdjoint_parity :
    IsAdjoint SU2Fermion.siteBasis SU2Fermion.parity SU2Fermion.parity := by
  refine basisInner_apply_of_basis fun k j ↦ ?_
  rw [← star_basisInner, basisInner_basis_left, basisInner_basis_left]
  rcases k with k | k | k <;> rcases j with j | j | j <;>
    fin_cases k <;> fin_cases j <;>
    simp [SU2Fermion.siteBasis]

/-- The number of fermions of an occupation state. -/
def occupation : SiteLabel → ℝ := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) fun _ ↦ 2)

theorem siteNumber_siteBasis (k : SiteLabel) :
    siteNumber (SU2Fermion.siteBasis k) = (occupation k : ℂ) • SU2Fermion.siteBasis k := by
  rcases k with k | k | k <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [SU2Fermion.siteBasis, siteNumber, occupation]

/-! ### The lattice -/

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E)

section Finite

variable [DecidableEq V] [Finite V] [Finite E]

variable (V E) in
/-- **The orthonormal basis of the untruncated state space**: the products of the occupation
states of the sites and the states `|j m n⟩` of the links. -/
abbrev configBasis : Module.Basis ((V → SiteLabel) × (E → LinkLabel)) ℂ
    (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  GaugeSystem.productBasis (fun _ ↦ SU2Fermion.siteBasis) fun _ ↦ linkBasis

/-- **The untruncated `SU(2)` theory has unitary links and canonical fermions.** -/
theorem isUnitary : (RepBasis.system D (normCoupling D hD) Λ).IsUnitary
    (fun _ ↦ SU2Fermion.parity) (configBasis V E) :=
  GaugeSystem.isUnitary_tensor Λ _ _ _ _ (fun _ ↦ isAdjoint_U hD)
    (fun _ ↦ normCoupling_isInvertible hD) (fun _ ↦ normCoupling_transpose_isInvertible hD)
    (fun _ ↦ isAdjoint_c) (fun _ ↦ isAdjoint_parity)
    (fun _ ↦ SU2Fermion.isJWString_parity D) fun _ ↦ SU2Fermion.isCAR D

/-- **Twice the spin of a link is its flux.** -/
theorem isFluxHeight : (RepBasis.system D (normCoupling D hD) Λ).IsFluxHeight (configBasis V E)
    fun e q ↦ (q.2 e).1 :=
  GaugeSystem.isFluxHeight_tensor Λ _ _ _ _ (f := fun _ ↦ Sigma.fst)
    (fun _ _ _ ↦ raisesBy_blockOp hD _ _) fun _ _ _ ↦ raisesBy_blockOp hD _ _

end Finite

/-! ### The Hamiltonian -/

variable [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) (m : V → ℝ) (t : E → ℂ)

/-- **The Hermitian Kogut–Susskind Hamiltonian of `SU(2)` with fermions**: the Hamiltonian
`LGT.SU2Lattice.Untruncated.hamiltonian` with real electric coupling and masses, both orientations
of every closed path with conjugate couplings, and conjugate amplitudes along and against every
link. -/
abbrev hermitianHamiltonian :
    Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  hamiltonian D hD Λ (PureFlux.withReverse Λ plaq) (Sum.elim β fun p ↦ star (β p)) (g2 : ℂ)
    (fun v ↦ (m v : ℂ)) t fun e ↦ star (t e)

/-- The one-link paths, along which the fermions hop. -/
def linkPath (e : E) : Σ x y : V, Λ.Path x y :=
  ⟨Λ.src e, Λ.dst e, .forward e (.nil (Λ.dst e))⟩

/-- The electric and mass terms. -/
def diagTerm : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  ∑ e, (RepBasis.system D (normCoupling D hD) Λ).linkEmb e
      (LGT.RepBasis.electric (casimir (g2 : ℂ))) +
    ∑ v, (RepBasis.system D (normCoupling D hD) Λ).matterEmb v ((m v : ℂ) • siteNumber)

/-- The electric energy `(g²/2) j (j + 1)` of the state `|j m n⟩`. -/
def spinEnergy (k : LinkLabel) : ℝ :=
  g2 / 2 * ((k.1 : ℝ) / 2 * ((k.1 : ℝ) / 2 + 1))

/-- The energy of a configuration in the electric and mass terms,
`∑_e (g²/2) j_e (j_e + 1) + ∑_v m_v n_v`. -/
def diagEnergy (q : (V → SiteLabel) × (E → LinkLabel)) : ℝ :=
  ∑ e, spinEnergy g2 (q.2 e) + ∑ v, m v * occupation (q.1 v)

theorem electric_casimir_linkBasis (k : LinkLabel) :
    LGT.RepBasis.electric (casimir (g2 : ℂ)) (linkBasis k) =
      (spinEnergy g2 k : ℂ) • linkBasis k := by
  rw [electric_linkBasis, casimir, spinEnergy]
  push_cast
  rfl

omit [LinearOrder V] [Fintype V] in
theorem mass_siteBasis (v : V) (k : SiteLabel) :
    ((m v : ℂ) • siteNumber : Module.End ℂ SU2Fermion.Site) (SU2Fermion.siteBasis k) =
      ((m v * occupation k : ℝ) : ℂ) • SU2Fermion.siteBasis k := by
  rw [LinearMap.smul_apply, siteNumber_siteBasis, smul_smul, Complex.ofReal_mul]

theorem diagTerm_configBasis (q : (V → SiteLabel) × (E → LinkLabel)) :
    diagTerm D hD Λ g2 m (configBasis V E q) = (diagEnergy g2 m q : ℂ) • configBasis V E q :=
  GaugeSystem.sum_linkEmb_add_sum_matterEmb_apply Λ
    (fun _ ↦ (normCoupling D hD).gaugeLink) (fun _ ↦ SU2Fermion.matter D)
    (fun _ ↦ SU2Fermion.siteBasis) (fun _ ↦ linkBasis)
    (A := fun _ ↦ LGT.RepBasis.electric (casimir (g2 : ℂ))) (a := fun _ ↦ spinEnergy g2)
    (B := fun v ↦ (m v : ℂ) • siteNumber) (c := fun v k ↦ m v * occupation k)
    (fun _ ↦ electric_casimir_linkBasis g2) (mass_siteBasis m) q

/-- **The Hamiltonian is the electric and mass energy plus the loop and hopping terms with their
adjoints.** -/
theorem hermitianHamiltonian_eq :
    hermitianHamiltonian D hD Λ plaq β g2 m t = diagTerm D hD Λ g2 m +
      ∑ a, GaugeSystem.fluxTerms (RepBasis.system D (normCoupling D hD) Λ)
        (fun _ ↦ SU2Fermion.parity) plaq β (linkPath Λ) t a := by
  rw [hermitianHamiltonian, hamiltonian, RepBasis.hamiltonian_eq]
  simp only [Fintype.sum_sum_type, PureFlux.withReverse, Sum.elim_inl, Sum.elim_inr,
    GaugeSystem.fluxTerms, Finset.sum_add_distrib, diagTerm]
  simp only [add_assoc]
  rfl

omit [LinearOrder V] [Fintype V] in
/-- **The constant of a link** in the `SU(2)` theory: `2 |t_e| + 4 ∑_{p ∋ e} |β_p|`. -/
theorem fluxConstant_eq (e : E) :
    GaugeSystem.fluxConstant (Fin 2) plaq β (linkPath Λ) t e =
      2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ := by
  have h : ∑ e' with e ∈ (linkPath Λ e').2.2.linkList, ‖t e'‖ = ‖t e‖ := by
    rw [Finset.sum_filter, Finset.sum_eq_single e] <;> simp [linkPath, eq_comm]
  rw [GaugeSystem.fluxConstant, h, Fintype.card_fin]
  push_cast; ring

/-- **`SU(2)` lattice gauge theory with fermions and all spins generates exactly one unitary
group.** -/
theorem existsUnique_isGeneratedBy :
    ∃! U, IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t) := by
  rw [hermitianHamiltonian_eq]
  exact (isUnitary D hD Λ).existsUnique_isGeneratedBy plaq β (linkPath Λ) t
    (diagTerm_configBasis D hD Λ g2 m)

variable {U U' : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
  (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))

include hplaq hloop hU

/-- **Leakage of the spin of a link.** For a state `x` with `2j_e ≤ k` on the link `e`, the part of
`e^{-iTH} x` with `2j_e > k + r` has norm at most `(χ_e|T|)^{r+1} / (r+1)! ‖x‖`, where
`χ_e = 2 |t_e| + 4 ∑_{p ∋ e} |β_p|`. -/
theorem leakage (e : E) {k : ℕ} {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hx : x ∈ cutoffSpace fun q ↦ (q.2 e).1 ≤ k) (r : ℕ) (T : ℝ) :
    ‖U T x - (cutoffSpace fun q ↦ (q.2 e).1 ≤ k + r).starProjection (U T x)‖ ≤
      ((2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖) * |T|) ^ (r + 1) / (r + 1)! *
        ‖x‖ := by
  rw [← fluxConstant_eq]
  rw [hermitianHamiltonian_eq] at hU
  exact (isUnitary D hD Λ).leakage plaq β (linkPath Λ) t (diagTerm_configBasis D hD Λ g2 m)
    (isFluxHeight D hD Λ) hplaq (fun _ ↦ List.nodup_singleton _) hloop hU e hx r T

/-- **Truncation of the spins of all links.** Let `P` be the projection onto `2j_e ≤ k + r` for all
links and `U'` the unitary group generated by `P H P`. If `2 |t_e| + 4 ∑_{p ∋ e} |β_p| ≤ χ` for
every link and `x` has `2j_e ≤ k` on every link, then for all times `T`
`‖e^{-iTH} x - U'(T) x‖ ≤ (√|E| (χ|T|)^{r+1} / (r+1)! + |E| (χ|T|)^{r+2} / (r+2)!) ‖x‖`. -/
theorem truncation {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ) {k r : ℕ}
    (hU' : IsGeneratedBy (configBasis V E) U'
      (cutoffEnd (configBasis V E) (fun q ↦ ∀ e, (q.2 e).1 ≤ k + r) *
        hermitianHamiltonian D hD Λ plaq β g2 m t *
        cutoffEnd (configBasis V E) fun q ↦ ∀ e, (q.2 e).1 ≤ k + r))
    {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).1 ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤ (√(Fintype.card E) * ((χ * |T|) ^ (r + 1) / (r + 1)!) +
      Fintype.card E * ((χ * |T|) ^ (r + 2) / (r + 2)!)) * ‖x‖ := by
  rw [hermitianHamiltonian_eq] at hU hU'
  exact (isUnitary D hD Λ).truncation plaq β (linkPath Λ) t (diagTerm_configBasis D hD Λ g2 m)
    (isFluxHeight D hD Λ) hplaq (fun _ ↦ List.nodup_singleton _) hloop hU hχ0
    (fun e ↦ (fluxConstant_eq Λ plaq β t e).trans_le (hχ e)) hU' hx T

end Untruncated

end SU2Lattice

end LGT

end
