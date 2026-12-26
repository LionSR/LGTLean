/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.OpenChain
import LGTLean.Models.YangMills.StaticFermions

/-!
# The `SU(N)` lattice gauge theory with fermions on an open chain

The Kogut–Susskind Hamiltonian of `SU(N)` with one flavour of fermions in the defining
representation on an open chain with `L + 1` sites, without a cutoff of the electric field:

`H = Σ_e κ_e E_e² + Σ_v m_v ψ†_v ψ_v + Σ_e (ε_e ψ†_e U_e ψ_{e+1} + h.c.)`

(`LGT.FermionChain.hamiltonian`). The gauge-invariant states are the dressed states
`LGT.FermionChain.dressed` of the gauge-invariant states of the matter
(`LGT.FermionChain.exists_dressed_eq`), on which the electric energy of a link is the square of the
colour charge to its left (`LGT.FermionChain.hamiltonian_dressed`).
-/

open Matrix ManyBody
open scoped TensorProduct ComplexConjugate ComplexOrder

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace FermionChain

open RepFunctions YangMills
open Schwinger (chain chainTree mem_links_chainTree)

variable {L N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t : ι → lieAlgebra (specialUnitaryHom (Fin N))}

/-! ### The matter -/

/-- The sites of the chain, numbered by the natural numbers. -/
def site (L k : ℕ) : Fin (L + 1) := Fin.ofNat (L + 1) k

theorem site_val (v : Fin (L + 1)) : site L v = v := Fin.ofNat_val_eq_self v

theorem val_site {k : ℕ} (hk : k < L + 1) : (site L k : ℕ) = k := Nat.mod_eq_of_lt hk

theorem injOn_site : Set.InjOn (site L) (Set.Iio (L + 1)) := fun i hi j hj h ↦ by
  rw [← val_site (L := L) hi, h, val_site hj]

theorem exists_site (v : Fin (L + 1)) : ∃ k < L + 1, site L k = v := ⟨v, v.is_lt, site_val v⟩

theorem sum_site {A : Type*} [AddCommMonoid A] (f : Fin (L + 1) → A) :
    ∑ v, f v = ∑ k ∈ Finset.range (L + 1), f (site L k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (site L k))]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [site_val]

theorem sum_site_le {A : Type*} [AddCommMonoid A] (f : Fin (L + 1) → A) (e : Fin L) :
    ∑ v with v ≤ e.castSucc, f v = ∑ k ∈ Finset.range ((e : ℕ) + 1), f (site L k) := by
  refine Finset.sum_bij' (fun v _ ↦ (v : ℕ)) (fun k _ ↦ site L k) (fun v hv ↦ ?_) (fun k hk ↦ ?_)
    (fun v _ ↦ site_val v) (fun k hk ↦ ?_) fun v _ ↦ by rw [site_val]
  · have h1 : (v : ℕ) ≤ e := (Finset.mem_filter.1 hv).2
    exact Finset.mem_range.2 (by omega)
  · have h1 := Finset.mem_range.1 hk
    have h2 := e.is_lt
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Fin.le_def, val_site (by omega), Fin.val_castSucc]
    omega
  · have h1 := Finset.mem_range.1 hk
    have h2 := e.is_lt
    exact val_site (by omega)

/-- The number of fermions of the site `v` as an operator of the matter. -/
def numberAt (v : Fin (L + 1)) :
    Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) :=
  siteEnd v (FermionFock.oneBody 1)

/-! ### The Hamiltonian -/

/-- The couplings: the electric energies `κ_e E_e²` of the links, the masses `m_v` and the hopping
terms with the amplitudes `ε_e` and their conjugates. -/
def couplings (ht : IsColourBasis t) (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ) (ε : Fin L → ℂ) :
    (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).KogutSusskind
      (Empty ⊕ Empty) (Fin L ⊕ Fin L) :=
  { fermionCouplings (chain L) ht 0 Empty.elim (fun v ↦ (m v : ℂ)) (neighbourHops L)
      (Sum.elim ε fun e ↦ conj (ε e)) with
    electric := fun e ↦ (κ e : ℂ) • RepFunctions.casimir t
    electric_mem := fun _ ↦ Subalgebra.smul_mem _ (casimir_mem_invariants ht) _ }

/-- **The Kogut–Susskind Hamiltonian of `SU(2)` with fermions on the open chain**, without a
cutoff. -/
def hamiltonian (ht : IsColourBasis t) (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ) (ε : Fin L → ℂ) :
    Module.End ℂ ((⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin N)))) :=
  (couplings ht κ m ε).fermionicHamiltonian fun _ ↦ FermionFock.parity

/-- With the same coupling at all links it is `LGT.YangMills.fermionHamiltonian`. -/
theorem hamiltonian_const (ht : IsColourBasis t) (g2 : ℝ) (m : Fin (L + 1) → ℝ) (ε : Fin L → ℂ) :
    hamiltonian ht (fun _ ↦ g2 / 2) m ε =
      fermionHamiltonian (chain L) ht (g2 : ℂ) (P := Empty) Empty.elim (fun v ↦ (m v : ℂ))
        (neighbourHops L) (Sum.elim ε fun e ↦ conj (ε e)) := by
  rw [hamiltonian, fermionHamiltonian, GaugeSystem.KogutSusskind.fermionicHamiltonian_eq,
    GaugeSystem.KogutSusskind.fermionicHamiltonian_eq]
  simp only [couplings, fermionCouplings, Fintype.sum_sum_type, Finset.univ_eq_empty,
    Finset.sum_empty, Complex.ofReal_div, Complex.ofReal_ofNat]

/-- The amplitudes of the hops, numbered by the natural numbers. -/
def amplitude (ε : Fin L → ℂ) (k : ℕ) : ℂ := if h : k < L then ε ⟨k, h⟩ else 0

/-- The hopping terms of the matter after the elimination of the gauge field. -/
def matterHops (N : ℕ) (ε : Fin L → ℂ) :
    Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) :=
  ∑ e : Fin L,
    (ε e • ((matterSystem (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).jwCreation
      (fun _ ↦ FermionFock.parity) e.castSucc ⬝ᵥ
        (matterSystem (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).jwAnnihilation
          (fun _ ↦ FermionFock.parity) e.succ) +
    conj (ε e) • ((matterSystem (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).jwCreation
      (fun _ ↦ FermionFock.parity) e.succ ⬝ᵥ
        (matterSystem (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).jwAnnihilation
          (fun _ ↦ FermionFock.parity) e.castSucc))

/-- The square of the colour charge to the left of the link `e`. -/
def leftChargeSquare (t : ι → lieAlgebra (specialUnitaryHom (Fin N))) (e : Fin L) :
    Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) :=
  ∑ a, ((∑ v with v ≤ e.castSucc,
      siteEnd v (colourCharge (Fin (L + 1)) (specialUnitaryHom (Fin N)) v (t a))) *
    ∑ v with v ≤ e.castSucc,
      siteEnd v (colourCharge (Fin (L + 1)) (specialUnitaryHom (Fin N)) v (t a)))

/-- **The Hamiltonian of the matter** after the elimination of the gauge field. -/
def matterHamiltonian (t : ι → lieAlgebra (specialUnitaryHom (Fin N))) (κ : Fin L → ℝ)
    (m : Fin (L + 1) → ℝ) (ε : Fin L → ℂ) :
    Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) :=
  ∑ e, (κ e : ℂ) • leftChargeSquare t e + ∑ v, (m v : ℂ) • numberAt v + matterHops N ε

/-! ### The gauge-invariant states -/

/-- The gauge-invariant state that a state of the matter without total charge determines, with the
electric flux that the Gauss law requires. -/
def dressed (L : ℕ) : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) →ₗ[ℂ]
    (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin N))) :=
  (removal (chainTree L) fun v ↦
    (isCharge_fermions (D := specialUnitaryHom (Fin N)) v).isRegularRep).symm.toLinearMap ∘ₗ
      constant

theorem dressed_injective : Function.Injective (dressed (N := N) L) := fun χ χ' h ↦ by
  have h1 : ∀ χ, value 1 (dressed L χ) = χ := value_one_removal_symm_constant (chainTree L) fun v ↦
    (isCharge_fermions (D := specialUnitaryHom (Fin N)) v).isRegularRep
  rw [← h1 χ, h, h1]

/-- Every gauge-invariant state is the dressed state of a gauge-invariant state of the matter. -/
theorem exists_dressed_eq {Ψ : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin N)))}
    (g1 : Ψ ∈ (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).physical) :
    ∃ χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N))),
      dressed L χ = Ψ := by
  set Φ := physicalEquivOfTree (chainTree L) (fun v ↦
    (isCharge_fermions (D := specialUnitaryHom (Fin N)) v).isRegularRep)
      mem_links_chainTree with hΦ
  refine ⟨_, (Φ ⟨Ψ, g1⟩).property, ?_⟩
  have g3 : dressed L (Φ ⟨Ψ, g1⟩).val = Ψ := by
    have g4 := coe_physicalEquivOfTree_symm (chainTree L) (fun v ↦
      (isCharge_fermions (D := specialUnitaryHom (Fin N)) v).isRegularRep) mem_links_chainTree
      (Φ ⟨Ψ, g1⟩)
    rw [← hΦ, LinearEquiv.symm_apply_apply] at g4
    exact g4.symm
  exact g3

/-- **The Hamiltonian on the gauge-invariant states** after the elimination of the gauge field. -/
theorem hamiltonian_dressed (ht : IsColourBasis t) (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ)
    (ε : Fin L → ℂ) {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)}
    (hχ : χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))) :
    hamiltonian ht κ m ε (dressed L χ) = dressed L (matterHamiltonian t κ m ε χ) := by
  have h1 : (couplings ht κ m ε).fermionicHamiltonian (fun _ ↦ FermionFock.parity)
      ((removal (chainTree L) fun v ↦ (isCharge_fermions v).isRegularRep).symm (constant χ)) =
      (removal (chainTree L) fun v ↦ (isCharge_fermions v).isRegularRep).symm (constant
        (treeHamiltonian (chainTree L) (couplings ht κ m ε) (fun _ ↦ FermionFock.parity)
          (colourCharge _ (specialUnitaryHom (Fin N))) (fun e ↦ (κ e : ℂ)) t χ)) :=
    fermionicHamiltonian_removal_symm_constant (chainTree L) _ isCharge_fermions ht
      (fun _ ↦ rfl) (fun _ ↦ FermionFock.parity_mem_invariants _) mem_links_chainTree χ
  refine h1.trans ?_
  refine congrArg (fun x ↦ (removal (chainTree L) _).symm (constant x)) ?_
  have h2 : treeElectric (chainTree L) (colourCharge _ (specialUnitaryHom (Fin N)))
      (fun e ↦ (κ e : ℂ)) t χ = (∑ e : Fin L, (κ e : ℂ) • leftChargeSquare t e) χ := by
    rw [treeElectric_chainTree isCharge_fermions t hχ, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [LinearMap.smul_apply, leftChargeSquare, LinearMap.sum_apply]
  rw [treeHamiltonian, LinearMap.add_apply, h2, matterHamiltonian, matterHops]
  simp only [numberAt, couplings, fermionCouplings, neighbourHops, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_smul, zero_add, map_smul,
    LinearMap.add_apply, Finset.sum_add_distrib, Sum.elim_inl, Sum.elim_inr, add_assoc]

/-- The gauge-invariant states with `K` fermions and with `ν v` fermions at the sites `v` outside
the interval from `l` to `r`. -/
def physicalSector (L l r K : ℕ) (ν : ℕ → ℕ) :
    Submodule ℂ ((⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin N)))) where
  carrier := {Ψ | Ψ ∈ (system (chain L)
      (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).physical ∧
    ∑ v, (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).matterEmb v
      (FermionFock.oneBody 1) Ψ = (K : ℂ) • Ψ ∧
    ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
      (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).matterEmb v
        (FermionFock.oneBody 1) Ψ = (ν v : ℂ) • Ψ}
  zero_mem' := by simp
  add_mem' := by
    rintro Ψ Ψ' ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    refine ⟨add_mem h1 g1, ?_, fun v hv ↦ by rw [map_add, h3 v hv, g3 v hv, smul_add]⟩
    simp only [map_add, Finset.sum_add_distrib, h2, g2, smul_add]
  smul_mem' := by
    rintro z Ψ ⟨h1, h2, h3⟩
    refine ⟨Submodule.smul_mem _ _ h1, ?_, fun v hv ↦ by rw [map_smul, h3 v hv, smul_comm]⟩
    simp only [map_smul, ← Finset.smul_sum, h2]
    rw [smul_comm]

/-- The number of fermions of a site on a dressed state. -/
theorem number_dressed (v : Fin (L + 1)) (χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) :
    (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).matterEmb v
      (FermionFock.oneBody 1) (dressed L χ) = dressed L (numberAt v χ) := by
  have h2 := matterEmb_embed (chainTree L) (fun v ↦
    (isCharge_fermions (D := specialUnitaryHom (Fin N)) v).isRegularRep)
    (FermionFock.oneBody_one_mem_invariants (specialUnitaryHom (Fin N))) (v := v) (constant χ)
  rw [matterEmb_constant, embed_constant, embed_constant] at h2
  exact h2

/-- **The gauge-invariant states of the sector** are the dressed states of the matter. -/
theorem mem_physicalSector {l r K : ℕ} {ν : ℕ → ℕ}
    {Ψ : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin N)))} :
    Ψ ∈ physicalSector L l r K ν ↔ ∃ χ,
      (χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N))) ∧
      ∑ v, numberAt v χ = (K : ℂ) • χ ∧ ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
        numberAt v χ = (ν v : ℂ) • χ) ∧ dressed L χ = Ψ := by
  have h3 : ∀ χ, (∑ v, (system (chain L) (fermions (Fin (L + 1))
      (specialUnitaryHom (Fin N)))).matterEmb v (FermionFock.oneBody 1) (dressed L χ) =
        (K : ℂ) • dressed L χ ∧ ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
          (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).matterEmb v
            (FermionFock.oneBody 1) (dressed L χ) = (ν v : ℂ) • dressed L χ) ↔
      (∑ v, numberAt v χ = (K : ℂ) • χ ∧ ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
        numberAt v χ = (ν v : ℂ) • χ) := fun χ ↦ by
    simp only [number_dressed, ← map_sum, ← map_smul, dressed_injective.eq_iff]
  constructor
  · rintro ⟨g1, g2⟩
    obtain ⟨χ, hχ, g3⟩ := exists_dressed_eq g1
    refine ⟨_, ⟨hχ, ?_⟩, g3⟩
    rw [← h3, g3]
    exact g2
  · rintro ⟨χ, ⟨g1, g2⟩, rfl⟩
    refine ⟨?_, (h3 χ).2 g2⟩
    exact ((physicalEquivOfTree (chainTree L) (fun v ↦
      (isCharge_fermions (D := specialUnitaryHom (Fin N)) v).isRegularRep)
      mem_links_chainTree).symm ⟨χ, g1⟩).property

end FermionChain

end LGT

end
