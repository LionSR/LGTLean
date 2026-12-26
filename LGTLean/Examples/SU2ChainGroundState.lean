/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.OpenChain
import LGTLean.Models.YangMills.SpinHalfFermions

/-!
# The ground state of the `SU(2)` lattice gauge theory with fermions on an open chain is unique

The Kogut–Susskind Hamiltonian of the group `SU(2)` with one flavour of fermions in the defining
representation, on the open chain with the sites `0, …, L`, without a cutoff of the electric field:

`H = Σ_e κ_e E_e² + Σ_v m_v ψ†_v ψ_v + Σ_e (ε_e ψ†_e U_e ψ_{e+1} + h.c.)`

(`LGT.SU2OpenChain.hamiltonian`). In every sector of the gauge-invariant states with a given number
`K` of fermions the lowest eigenvalue is simple and is separated by a gap from the others
(`LGT.SU2OpenChain.exists_unique_groundState`). The real numbers `κ_e` and `m_v` are arbitrary, and
the `ε_e` are arbitrary complex numbers different from zero: there is no assumption of a strong
coupling. The gap depends on the length `L`; there is no statement about it.

Static charges at the ends are included: a site at an end whose link has the amplitude `ε_e = 0`
keeps its number of fermions. With one fermion it is a static charge in the defining representation.

After the elimination of the gauge field (`LGT.YangMills.physicalEquivOfTree`) the proof uses the
basis in which the vertices are added one after the other to multiplets of the group. It is labelled
by the numbers of the fermions and by the electric fluxes. In this basis the hopping terms have
nonnegative elements, `LGT.SpinHalfChain.hop_pathState`, so that the theorem of Perron and
Frobenius applies.

The proof is for `SU(2)`, one flavour and one dimension.
-/

open Matrix ManyBody
open scoped TensorProduct ComplexConjugate ComplexOrder

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace SU2OpenChain

open RepFunctions YangMills SpinHalfChain
open Schwinger (chain chainTree mem_links_chainTree)

variable {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t : ι → lieAlgebra (specialUnitaryHom (Fin 2))}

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
    Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) :=
  siteEnd v (FermionFock.oneBody 1)

theorem siteNumber_eq (v : Fin (L + 1)) :
    siteNumber (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
      (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) v = numberAt v :=
  siteNumber_jw v

/-- The states of the matter without total charge, with `K` fermions and with `ν v` fermions at the
sites `v` outside the interval from `l` to `r`. -/
def matterSector (L l r K : ℕ) (ν : ℕ → ℕ) :
    Submodule ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) :=
  chargeSector (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
    (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L) (L + 1) l r K ν

/-- The gauge-invariant states of the matter have no total charge. -/
theorem partialSum_apply_eq_zero {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)}
    (g1 : χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2)))) :
    partialSum (site L) (raise (fun v ↦ jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)) v 0)
        fun v ↦ jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2)) v 1) (L + 1) χ = 0 ∧
      partialSum (site L) (lower (fun v ↦ jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)) v 1)
        fun v ↦ jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2)) v 0) (L + 1) χ = 0 ∧
      partialSum (site L) (SpinHalfChain.weight
        (fun v ↦ jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)) v 0)
        (fun v ↦ jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)) v 1)
        (fun v ↦ jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2)) v 0)
        fun v ↦ jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2)) v 1) (L + 1) χ = 0 := by
  have h1 : ∀ i j : Fin 2, (∑ v, siteEnd v (FermionFock.cdag i * FermionFock.c j)) =
      ∑ k ∈ Finset.range (L + 1), jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)) (site L k) i *
        jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2)) (site L k) j := fun i j ↦ by
    simp only [jwCd_mul_jwC]
    exact sum_site _
  have g6 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 →
      (∑ v : Fin (L + 1), siteEnd v (FermionFock.oneBody X)) χ = 0 := fun X hX ↦
    sum_charge_apply_eq_zero isCharge_fermions g1 ⟨X, (mem_lieAlgebra_specialUnitary X).2 hX⟩
  refine ⟨?_, ?_, ?_⟩
  · have h4 := g6 (Matrix.single 0 1 1) (by simp)
    simp only [FermionFock.oneBody_apply, Fin.sum_univ_two] at h4
    simp only [Matrix.single_apply, map_add, map_smul] at h4
    simp only [zero_ne_one, one_ne_zero, and_false, false_and, and_self, ite_true, ite_false,
      zero_smul, one_smul, add_zero, zero_add] at h4
    rw [h1] at h4
    exact h4
  · have h4 := g6 (Matrix.single 1 0 1) (by simp)
    simp only [FermionFock.oneBody_apply, Fin.sum_univ_two] at h4
    simp only [Matrix.single_apply, map_add, map_smul] at h4
    simp only [zero_ne_one, one_ne_zero, and_false, false_and, and_self, ite_true, ite_false,
      zero_smul, one_smul, add_zero, zero_add] at h4
    rw [h1] at h4
    exact h4
  · have h4 := g6 (Matrix.diagonal ![1, -1]) (by simp)
    simp only [FermionFock.oneBody_apply, Fin.sum_univ_two] at h4
    simp only [Matrix.diagonal_apply, map_add, map_smul] at h4
    simp only [zero_ne_one, one_ne_zero, ite_true, ite_false, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_smul, one_smul, add_zero, zero_add, Finset.sum_add_distrib,
      h1] at h4
    rw [← Finset.smul_sum, h1, neg_one_smul] at h4
    simp only [partialSum, SpinHalfChain.weight, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg]
    exact h4

/-- **The states of the matter without total charge are the gauge-invariant ones.** -/
theorem mem_matterSector {l r K : ℕ} {ν : ℕ → ℕ}
    {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)} :
    χ ∈ matterSector L l r K ν ↔
      χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2))) ∧
        ∑ v, numberAt v χ = (K : ℂ) • χ ∧
        ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
          numberAt v χ = (ν v : ℂ) • χ := by
  have h1 : ∀ i j : Fin 2, (∑ v, siteEnd v (FermionFock.cdag i * FermionFock.c j)) =
      ∑ k ∈ Finset.range (L + 1), jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)) (site L k) i *
        jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2)) (site L k) j := fun i j ↦ by
    simp only [jwCd_mul_jwC]
    exact sum_site _
  have h2 : ∑ v, numberAt v χ = ∑ k ∈ Finset.range (L + 1),
      siteNumber (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
        (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L k) χ := by
    simp only [siteNumber_eq]
    exact sum_site fun v ↦ numberAt v χ
  have h3 : (∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
      numberAt v χ = (ν v : ℂ) • χ) ↔ ∀ k < L + 1, k < l ∨ r < k →
        siteNumber (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
          (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L k) χ = (ν k : ℂ) • χ := by
    simp only [siteNumber_eq]
    refine ⟨fun h k hk hk' ↦ ?_, fun h v hv ↦ ?_⟩
    · have := h (site L k) (by rwa [val_site hk])
      rwa [val_site hk] at this
    · have := h v v.is_lt hv
      rwa [site_val] at this
  rw [h2, h3]
  constructor
  · rintro ⟨g1, g2, g3, g4, g5⟩
    refine ⟨mem_matterInvariants_of_charge (fun g ↦ SU2Irreps.det_specialUnitaryHom g) ?_ ?_,
      g4, g5⟩
    · rw [h1]
      exact g1
    · rw [h1]
      exact g2
  · rintro ⟨g1, g4, g5⟩
    obtain ⟨g6, g7, g8⟩ := partialSum_apply_eq_zero g1
    exact ⟨g6, g7, g8, g4, g5⟩

/-! ### The Hamiltonian -/

/-- The couplings: the electric energies `κ_e E_e²` of the links, the masses `m_v` and the hopping
terms with the amplitudes `ε_e` and their conjugates. -/
def couplings (ht : IsColourBasis t) (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ) (ε : Fin L → ℂ) :
    (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2)))).KogutSusskind
      (Empty ⊕ Empty) (Fin L ⊕ Fin L) :=
  { fermionCouplings (chain L) ht 0 Empty.elim (fun v ↦ (m v : ℂ)) (neighbourHops L)
      (Sum.elim ε fun e ↦ conj (ε e)) with
    electric := fun e ↦ (κ e : ℂ) • RepFunctions.casimir t
    electric_mem := fun _ ↦ Subalgebra.smul_mem _ (casimir_mem_invariants ht) _ }

/-- **The Kogut–Susskind Hamiltonian of `SU(2)` with fermions on the open chain**, without a
cutoff. -/
def hamiltonian (ht : IsColourBasis t) (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ) (ε : Fin L → ℂ) :
    Module.End ℂ ((⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin 2)))) :=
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

/-- The electric energies and the masses as operators of the matter. -/
def diagonalPart (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ) :
    Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) :=
  ∑ e : Fin L, (κ e : ℂ) • chargeSquare (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
      (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L) ((e : ℕ) + 1) +
    ∑ v, (m v : ℂ) • siteNumber (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
      (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) v

/-- **The Hamiltonian on the gauge-invariant states** after the elimination of the gauge field. -/
theorem hamiltonian_apply (ht : IsColourBasis t) (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ)
    (ε : Fin L → ℂ) {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)}
    (hχ : χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2)))) :
    hamiltonian ht κ m ε
        ((removal (chainTree L) fun v ↦ (isCharge_fermions v).isRegularRep).symm (constant χ)) =
      (removal (chainTree L) fun v ↦ (isCharge_fermions v).isRegularRep).symm (constant
        ((diagonalPart κ m + hopping (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
          (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L) (L + 1) (amplitude ε)) χ)) := by
  have h1 : (couplings ht κ m ε).fermionicHamiltonian (fun _ ↦ FermionFock.parity)
      ((removal (chainTree L) fun v ↦ (isCharge_fermions v).isRegularRep).symm (constant χ)) =
      (removal (chainTree L) fun v ↦ (isCharge_fermions v).isRegularRep).symm (constant
        (treeHamiltonian (chainTree L) (couplings ht κ m ε) (fun _ ↦ FermionFock.parity)
          (colourCharge _ (specialUnitaryHom (Fin 2))) (fun e ↦ (κ e : ℂ)) t χ)) :=
    fermionicHamiltonian_removal_symm_constant (chainTree L) _ isCharge_fermions ht
      (fun _ ↦ rfl) (fun _ ↦ FermionFock.parity_mem_invariants _) mem_links_chainTree χ
  rw [hamiltonian, h1]
  refine congrArg (fun x ↦ (removal (chainTree L) _).symm (constant x)) ?_
  have h2 : treeElectric (chainTree L) (colourCharge _ (specialUnitaryHom (Fin 2)))
      (fun e ↦ (κ e : ℂ)) t χ = (∑ e : Fin L, (κ e : ℂ) • chargeSquare
        (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
        (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L) ((e : ℕ) + 1)) χ := by
    rw [treeElectric_chainTree isCharge_fermions t hχ, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [LinearMap.smul_apply, ← sum_colourCharge_sq ht fun A ↦ sum_site_le A e, LinearMap.sum_apply]
  have h3 : ∑ e : Fin L, (ε e • (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)) e.castSucc ⬝ᵥ
        jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2)) e.succ) +
      conj (ε e) • (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)) e.succ ⬝ᵥ
        jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2)) e.castSucc)) =
      hopping (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
        (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L) (L + 1) (amplitude ε) := by
    rw [hopping, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range (fun k ↦
      amplitude ε k • fermionHop (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
        (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L k) (site L (k + 1)) +
      conj (amplitude ε k) • fermionHop (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
        (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L (k + 1)) (site L k))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have g1 : amplitude ε e = ε e := by rw [amplitude, dite_eq_left e.is_lt]
    have g2 : site L e = e.castSucc := site_val e.castSucc
    have g3 : site L ((e : ℕ) + 1) = e.succ := site_val e.succ
    rw [g1, g2, g3, fermionHop, fermionHop, dotProduct, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_two]
  rw [treeHamiltonian, LinearMap.add_apply, h2, diagonalPart, ← h3]
  simp only [siteNumber_eq, couplings, fermionCouplings, neighbourHops, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_smul, zero_add, map_smul,
    LinearMap.add_apply, Finset.sum_add_distrib, Sum.elim_inl, Sum.elim_inr, add_assoc]
  rfl

/-! ### The ground state -/

/-- **The state of the matter for a path of spins** `s`: at the site `v` there are no fermions, one
fermion that raises or lowers the spin, or two fermions; the electric flux of the link `e` is
`LGT.SpinHalfChain.spin s (e + 1) / 2`. -/
def fluxState (L : ℕ) (s : ℕ → Site) : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2) :=
  pathState (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (emptyState (Fin (L + 1))) (site L)
    (L + 1) s

/-- The electric energies and the masses are diagonal in the states of the paths. -/
theorem diagonalPart_fluxState (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ) (s : ℕ → Site) :
    diagonalPart κ m (fluxState L s) =
      (∑ e : Fin L, (κ e : ℂ) * ((spin s (e + 1) : ℂ) / 2 * (spin s (e + 1) / 2 + 1)) +
        ∑ v : Fin (L + 1), (m v : ℂ) * (s v).number) • fluxState L s := by
  rw [diagonalPart, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, add_smul,
    Finset.sum_smul, Finset.sum_smul]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 := casimir_pathState (isFermion_jw (D := specialUnitaryHom (Fin 2))) injOn_site s
      (N := L + 1) (n := e + 1) (by omega)
    rw [LinearMap.smul_apply, mul_smul]
    exact congrArg _ h1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 := siteNumber_pathState (isFermion_jw (D := specialUnitaryHom (Fin 2))) injOn_site s
      (N := L + 1) (k := v) v.is_lt
    rw [site_val] at h1
    rw [LinearMap.smul_apply, mul_smul]
    exact congrArg _ h1

theorem isAdjoint_diagonalPart (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ) :
    IsAdjoint (occupationBasis (Fin (L + 1))) (diagonalPart κ m) (diagonalPart κ m) := by
  refine (IsAdjoint.sum _ fun e _ ↦ ?_).add (IsAdjoint.sum _ fun v _ ↦ ?_)
  · have h1 := (isAdjoint_chargeSquare (e := site L) (isAdjoint_jw (V := Fin (L + 1))
      (D := specialUnitaryHom (Fin 2))) ((e : ℕ) + 1)).smul (κ e : ℂ)
    rwa [Complex.star_def, Complex.conj_ofReal] at h1
  · have h1 := (isAdjoint_siteNumber (isAdjoint_jw (V := Fin (L + 1))
      (D := specialUnitaryHom (Fin 2))) v).smul (m v : ℂ)
    rwa [Complex.star_def, Complex.conj_ofReal] at h1

/-- The gauge-invariant states with `K` fermions and with `ν v` fermions at the sites `v` outside
the interval from `l` to `r`. -/
def physicalSector (L l r K : ℕ) (ν : ℕ → ℕ) :
    Submodule ℂ ((⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin 2)))) where
  carrier := {Ψ | Ψ ∈ (system (chain L)
      (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2)))).physical ∧
    ∑ v, (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2)))).matterEmb v
      (FermionFock.oneBody 1) Ψ = (K : ℂ) • Ψ ∧
    ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
      (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2)))).matterEmb v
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

/-- The gauge-invariant state that a state of the matter without total charge determines, with the
electric flux that the Gauss law requires. -/
def dressed (L : ℕ) : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) →ₗ[ℂ]
    (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin 2))) :=
  (removal (chainTree L) fun v ↦
    (isCharge_fermions (D := specialUnitaryHom (Fin 2)) v).isRegularRep).symm.toLinearMap ∘ₗ
      constant

theorem dressed_injective : Function.Injective (dressed L) := fun χ χ' h ↦ by
  have h1 : ∀ χ, value 1 (dressed L χ) = χ := value_one_removal_symm_constant (chainTree L) fun v ↦
    (isCharge_fermions (D := specialUnitaryHom (Fin 2)) v).isRegularRep
  rw [← h1 χ, h, h1]

/-- Every gauge-invariant state is the dressed state of a gauge-invariant state of the matter. -/
theorem exists_dressed_eq {Ψ : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin 2)))}
    (g1 : Ψ ∈ (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2)))).physical) :
    ∃ χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2))),
      dressed L χ = Ψ := by
  set Φ := physicalEquivOfTree (chainTree L) (fun v ↦
    (isCharge_fermions (D := specialUnitaryHom (Fin 2)) v).isRegularRep)
      mem_links_chainTree with hΦ
  refine ⟨_, (Φ ⟨Ψ, g1⟩).property, ?_⟩
  have g3 : dressed L (Φ ⟨Ψ, g1⟩).val = Ψ := by
    have g4 := coe_physicalEquivOfTree_symm (chainTree L) (fun v ↦
      (isCharge_fermions (D := specialUnitaryHom (Fin 2)) v).isRegularRep) mem_links_chainTree
      (Φ ⟨Ψ, g1⟩)
    rw [← hΦ, LinearEquiv.symm_apply_apply] at g4
    exact g4.symm
  exact g3

/-- **The gauge-invariant states of the sector** are the dressed states of the matter. -/
theorem mem_physicalSector {l r K : ℕ} {ν : ℕ → ℕ}
    {Ψ : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin 2)))} :
    Ψ ∈ physicalSector L l r K ν ↔ ∃ χ ∈ matterSector L l r K ν, dressed L χ = Ψ := by
  have h1 : ∀ v χ, (system (chain L) (fermions (Fin (L + 1))
      (specialUnitaryHom (Fin 2)))).matterEmb v (FermionFock.oneBody 1) (dressed L χ) =
        dressed L (numberAt v χ) := fun v χ ↦ by
    have h2 := matterEmb_embed (chainTree L) (fun v ↦
      (isCharge_fermions (D := specialUnitaryHom (Fin 2)) v).isRegularRep)
      (FermionFock.oneBody_one_mem_invariants (specialUnitaryHom (Fin 2))) (v := v) (constant χ)
    rw [matterEmb_constant, embed_constant, embed_constant] at h2
    exact h2
  have h3 : ∀ χ, (∑ v, (system (chain L) (fermions (Fin (L + 1))
      (specialUnitaryHom (Fin 2)))).matterEmb v (FermionFock.oneBody 1) (dressed L χ) =
        (K : ℂ) • dressed L χ ∧ ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
          (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2)))).matterEmb v
            (FermionFock.oneBody 1) (dressed L χ) = (ν v : ℂ) • dressed L χ) ↔
      (∑ v, numberAt v χ = (K : ℂ) • χ ∧ ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
        numberAt v χ = (ν v : ℂ) • χ) := fun χ ↦ by
    simp only [h1, ← map_sum, ← map_smul, dressed_injective.eq_iff]
  constructor
  · rintro ⟨g1, g2⟩
    obtain ⟨χ, hχ, g3⟩ := exists_dressed_eq g1
    refine ⟨_, mem_matterSector.2 ⟨hχ, ?_⟩, g3⟩
    rw [← h3, g3]
    exact g2
  · rintro ⟨χ, hχ, rfl⟩
    obtain ⟨g1, g2⟩ := mem_matterSector.1 hχ
    refine ⟨?_, (h3 χ).2 g2⟩
    exact ((physicalEquivOfTree (chainTree L) (fun v ↦
      (isCharge_fermions (D := specialUnitaryHom (Fin 2)) v).isRegularRep)
      mem_links_chainTree).symm ⟨χ, g1⟩).property

/-- **The ground state of the `SU(2)` lattice gauge theory on an open chain is unique**, in every
sector of the gauge-invariant states with a given number of fermions, without a cutoff of the
electric field and for all couplings.

The amplitudes `ε_e` are different from zero on the links from `l` to `r` and vanish on the others,
of which there is at most one at each end. A site outside the interval has a conserved number `ν v`
of fermions; with one fermion it is a static charge. For `l = 0` and `r = L` there are no such
sites. The `κ_e` and `m_v` are arbitrary real numbers. If the sector is not zero, its lowest
eigenvalue `E` is simple, all other eigenvalues are at least `E + Δ` with a `Δ > 0`, and the ground
state has a nonzero overlap with the states `LGT.SU2OpenChain.fluxState` of all paths of electric
fluxes in the sector. -/
theorem exists_unique_groundState (ht : IsColourBasis t) (κ : Fin L → ℝ) (m : Fin (L + 1) → ℝ)
    {ε : Fin L → ℂ} {l r K : ℕ} {ν : ℕ → ℕ} (hl : l ≤ 1) (hr : r ≤ L) (hr' : L ≤ r + 1)
    (hε : ∀ e : Fin L, l ≤ e → (e : ℕ) < r → ε e ≠ 0)
    (hε0 : ∀ e : Fin L, (e : ℕ) < l ∨ r ≤ e → ε e = 0) (hne : physicalSector L l r K ν ≠ ⊥) :
    ∃ (E Δ : ℝ) (χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)), 0 < Δ ∧
      dressed L χ ∈ physicalSector L l r K ν ∧ dressed L χ ≠ 0 ∧
      hamiltonian ht κ m ε (dressed L χ) = (E : ℂ) • dressed L χ ∧
      (∀ s ∈ sectorPaths (L + 1) l r K ν,
        basisInner (occupationBasis (Fin (L + 1))) (fluxState L s) χ ≠ 0) ∧
      ∀ Ψ ∈ physicalSector L l r K ν, ∀ μ : ℂ, Ψ ≠ 0 → hamiltonian ht κ m ε Ψ = μ • Ψ →
        (μ = E ∧ Ψ ∈ Submodule.span ℂ {dressed L χ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  have hH : ∀ χ ∈ matterSector L l r K ν, hamiltonian ht κ m ε (dressed L χ) = dressed L
      ((diagonalPart κ m + hopping (jwCd (Fin (L + 1)) (specialUnitaryHom (Fin 2)))
        (jwC (Fin (L + 1)) (specialUnitaryHom (Fin 2))) (site L) (L + 1) (amplitude ε)) χ) :=
    fun χ hχ ↦ hamiltonian_apply ht κ m ε (mem_matterSector.1 hχ).1
  have hne' : matterSector L l r K ν ≠ ⊥ := fun h ↦ hne <| (Submodule.eq_bot_iff _).2 fun Ψ hΨ ↦ by
    obtain ⟨χ, hχ, rfl⟩ := mem_physicalSector.1 hΨ
    rw [h, Submodule.mem_bot] at hχ
    rw [hχ, map_zero]
  obtain ⟨E, Δ, χ, h1, h2, h3, h4, h5, h6⟩ := SpinHalfChain.exists_unique_groundState
    (isAdjoint_jw (V := Fin (L + 1)) (D := specialUnitaryHom (Fin 2))) isFermion_jw injOn_site
    exists_site hl (by omega : r < L + 1) (by omega) (t := amplitude ε)
    (fun k hk hk' ↦ by
      rw [amplitude, dite_eq_left (by omega)]
      exact hε ⟨k, by omega⟩ hk hk')
    (fun k hk ↦ by
      rw [amplitude]
      split_ifs with h
      · exact hε0 ⟨k, h⟩ hk
      · rfl)
    (isAdjoint_diagonalPart κ m) (fun s _ ↦ ⟨_, diagonalPart_fluxState κ m s⟩) hne'
  refine ⟨E, Δ, χ, h1, mem_physicalSector.2 ⟨χ, h2, rfl⟩, fun h ↦ h3 (dressed_injective
    (h.trans (map_zero _).symm)), ?_, fun s hs ↦ right_ne_zero_of_mul (h5 s hs).ne',
      fun Ψ hΨ μ hΨ0 hμ ↦ ?_⟩
  · rw [hH χ h2, h4, map_smul]
  · obtain ⟨χ', hχ', rfl⟩ := mem_physicalSector.1 hΨ
    rw [hH χ' hχ', ← map_smul, dressed_injective.eq_iff] at hμ
    refine (h6 χ' hχ' μ (fun h ↦ hΨ0 (by rw [h, map_zero])) hμ).imp_left fun ⟨g1, g2⟩ ↦ ⟨g1, ?_⟩
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 g2
    exact Submodule.mem_span_singleton.2 ⟨z, (map_smul _ _ _).symm⟩

/-- A path of electric fluxes in the sector shows that the sector is not zero. -/
theorem physicalSector_ne_bot {l r K : ℕ} {ν : ℕ → ℕ} {s : ℕ → Site}
    (hs : s ∈ sectorPaths (L + 1) l r K ν) : physicalSector L l r K ν ≠ ⊥ := fun h ↦ by
  have h1 : dressed L (fluxState L s) ∈ physicalSector L l r K ν := mem_physicalSector.2 ⟨_,
    pathState_mem_sector (isFermion_jw (D := specialUnitaryHom (Fin 2))) injOn_site hs, rfl⟩
  rw [h, Submodule.mem_bot] at h1
  exact pathState_ne_zero (isFermion_jw (D := specialUnitaryHom (Fin 2))) injOn_site hs.1.last
    hs.1.nonneg (dressed_injective (h1.trans (map_zero _).symm))

/-- **Without static charges**: for every even number `2 k` of fermions, at most the number of all
states, the ground state among the gauge-invariant states is unique. -/
theorem exists_unique_groundState_even (ht : IsColourBasis t) (κ : Fin L → ℝ)
    (m : Fin (L + 1) → ℝ) {ε : Fin L → ℂ} (hε : ∀ e, ε e ≠ 0) {k : ℕ} (hk : k ≤ L + 1) :
    ∃ (E Δ : ℝ) (χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)), 0 < Δ ∧
      dressed L χ ∈ physicalSector L 0 L (2 * k) 0 ∧ dressed L χ ≠ 0 ∧
      hamiltonian ht κ m ε (dressed L χ) = (E : ℂ) • dressed L χ ∧
      ∀ Ψ ∈ physicalSector L 0 L (2 * k) 0, ∀ μ : ℂ, Ψ ≠ 0 → hamiltonian ht κ m ε Ψ = μ • Ψ →
        (μ = E ∧ Ψ ∈ Submodule.span ℂ {dressed L χ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  have h0 : ∀ j, spin (fun j ↦ if j < k then .full else .empty) j = 0 := fun j ↦
    Finset.sum_eq_zero fun i _ ↦ by
      dsimp only
      split_ifs <;> rfl
  have hs : (fun j ↦ if j < k then .full else .empty) ∈ sectorPaths (L + 1) 0 L (2 * k) 0 := by
    refine ⟨⟨fun v hv ↦ ite_eq_right (by omega), fun j _ ↦ (h0 j).ge, h0 _⟩, ?_,
      fun j hj hj' ↦ by omega⟩
    have h1 : ∀ j, (if j < k then Site.full else .empty).number =
        if j < k then 2 else 0 := fun j ↦ by
      split_ifs <;> rfl
    simp only [total, h1]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have h2 : {j ∈ Finset.range (L + 1) | j < k} = Finset.range k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [h2, Finset.card_range]
  obtain ⟨E, Δ, χ, h1, h2, h3, h4, -, h5⟩ := exists_unique_groundState ht κ m (ε := ε)
    (by omega : 0 ≤ 1) le_rfl (by omega) (fun e _ _ ↦ hε e) (fun e he ↦ by
      have := e.is_lt
      omega) (physicalSector_ne_bot hs)
  exact ⟨E, Δ, χ, h1, h2, h3, h4, h5⟩

/-- **With a static charge at each end**: the first and the last site have one fermion and do not
hop, and `2 k` fermions move on the sites between them. The ground state of this sector, the
string between the two charges with all its breakings, is unique. -/
theorem exists_unique_groundState_string (ht : IsColourBasis t) (κ : Fin L → ℝ)
    (m : Fin (L + 1) → ℝ) {ε : Fin L → ℂ} (hL : 1 ≤ L)
    (hε : ∀ e : Fin L, 1 ≤ (e : ℕ) → (e : ℕ) < L - 1 → ε e ≠ 0)
    (hε0 : ∀ e : Fin L, (e : ℕ) = 0 ∨ (e : ℕ) = L - 1 → ε e = 0) {k : ℕ} (hk : k ≤ L - 1) :
    ∃ (E Δ : ℝ) (χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)), 0 < Δ ∧
      dressed L χ ∈ physicalSector L 1 (L - 1) (2 * k + 2) 1 ∧ dressed L χ ≠ 0 ∧
      hamiltonian ht κ m ε (dressed L χ) = (E : ℂ) • dressed L χ ∧
      (∀ s ∈ sectorPaths (L + 1) 1 (L - 1) (2 * k + 2) 1,
        basisInner (occupationBasis (Fin (L + 1))) (fluxState L s) χ ≠ 0) ∧
      ∀ Ψ ∈ physicalSector L 1 (L - 1) (2 * k + 2) 1, ∀ μ : ℂ, Ψ ≠ 0 →
        hamiltonian ht κ m ε Ψ = μ • Ψ →
          (μ = E ∧ Ψ ∈ Submodule.span ℂ {dressed L χ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hε hε0 hk ⊢
  set s : ℕ → Site := fun j ↦ if j = 0 then .up else if j = M + 1 then .down else
    if j < k + 1 then .full else .empty with hsdef
  have hzero : s 0 = .up := rfl
  have hlast : s (M + 1) = .down := by simp [hsdef]
  have hmid : ∀ j < M, s (j + 1) = if j < k then .full else .empty := fun j hj ↦ by
    simp only [hsdef, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_right_cancel_iff,
      hj.ne, Nat.add_lt_add_iff_right]
  have hspin : ∀ j ≤ M, spin s (j + 1) = 1 := fun j ↦ by
    induction j with
    | zero =>
      intro _
      rw [spin_succ, hzero]
      rfl
    | succ j ih =>
      intro hj
      rw [spin_succ, ih (by omega), hmid j (by omega)]
      split_ifs <;> rfl
  have hend : spin s (M + 1 + 1) = 0 := by
    rw [spin_succ, hspin M le_rfl, hlast]
    rfl
  have hs : s ∈ sectorPaths (M + 1 + 1) 1 M (2 * k + 2) 1 := by
    refine ⟨⟨fun v hv ↦ ?_, fun j hj ↦ ?_, hend⟩, ?_, fun j hj hj' ↦ ?_⟩
    · simp only [hsdef]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rcases j with _ | j
      · exact le_of_eq (by simp [spin])
      · rcases Nat.lt_or_ge M j with h1 | h1
        · obtain rfl : j = M + 1 := by omega
          exact hend.ge
        · rw [hspin j h1]
          exact zero_le_one
    · rw [total, Finset.sum_range_succ, Finset.sum_range_succ', hzero, hlast]
      have h1 : ∀ j ∈ Finset.range M, (s (j + 1)).number = if j < k then 2 else 0 := fun j hj ↦ by
        rw [hmid j (Finset.mem_range.1 hj)]
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have h2 : {j ∈ Finset.range M | j < k} = Finset.range k := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [h2, Finset.card_range]
      simp only [Site.number]
      ring
    · rcases hj' with h1 | h1
      · obtain rfl : j = 0 := by omega
        rfl
      · obtain rfl : j = M + 1 := by omega
        rw [hlast]
        rfl
  exact exists_unique_groundState ht κ m le_rfl (by omega) le_rfl hε
    (fun e he ↦ hε0 e (by
      have := e.is_lt
      omega)) (physicalSector_ne_bot hs)

end SU2OpenChain

end LGT

end
