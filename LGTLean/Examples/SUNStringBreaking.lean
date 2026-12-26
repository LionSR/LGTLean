/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SUNChainGroundState
import LGTLean.Models.YangMills.EliminationUnitary
import LGTLean.Models.YangMills.StaticFermionsUnitary
import LGTLean.Net.CurveEvolution
import LGTLean.Reduction.StripStringBreaking

/-!
# The breaking of a string in the `SU(N)` lattice gauge theory in one dimension

The Kogut–Susskind Hamiltonian with staggered fermions in the defining representation of `SU(N)`,
`N ≥ 2`, on an open chain with the sites `0, …, 2 m + 3`. The first site carries one fermion and the
last one `N - 1` fermions: they are static charges in the defining representation and in its
conjugate, because nothing hops on the first and on the last link. Between them, on the sites
`1, …, 2 m + 2`, the chain is half filled; the odd sites have the mass `-M` and are full without
quarks, the even sites have the mass `M` and are empty without quarks. The `2 m + 1 ≥ 3` links
between these sites carry the electric energy `a E²`. There is no cutoff of the electric field.

* The string (`LGT.FermionChain.IsString`) has no quarks, and all links carry the flux of the
  defining representation or of its conjugate, with the energy `(2 m + 1) a C_F`,
  `C_F = (N² - 1) / (2 N)`.
* The broken string (`LGT.FermionChain.IsBrokenString`) has one quark next to each static charge:
  the site `1` has lost one fermion, the site `2 m + 2` has gained it, and no link between them
  carries flux. Its energy is `2 M` above that of the vacuum of the masses.

Both states exist (`LGT.FermionChain.exists_isString`, `LGT.FermionChain.exists_isBrokenString`),
are unique up to a phase, and the Schrödinger equation has a solution in the gauge-invariant states
of the sector that starts in the string (`LGT.FermionChain.exists_isSchroedingerCurve`).

* `LGT.FermionChain.exists_string_breaking`: for hopping amplitudes that are small against `a C_F`,
  uniformly in the length, there are a mass close to the resonance `2 M = (2 m + 1) a C_F` and a
  time, bounded above by the inverse of an amplitude of the order `2 m + 1`, at which the state is
  the broken string up to an error of the second order.
* `LGT.FermionChain.string_survival_ge`: at a distance `Δ` from the resonance the string stays for
  all times, up to an error of the second order divided by `Δ`.

The proof passes to the matter (`LGT.FermionChain.hamiltonian_dressed`) and to the orthonormal basis
of chains of Young diagrams, in which `LGT.StripString.exists_breaking` and
`LGT.StripString.survival_ge` hold.

**The other staggering.** For `N ≥ 3` the order of the masses matters. If the site next to the
charge in the defining representation is empty without quarks, one fermion of the medium cannot
screen this charge: a state without flux on all inner links needs `N - 1` fermions on this site.
The broken string with two quarks does not exist, and this case is not treated. For `N = 2` both
orders are covered by `LGT.SU2OpenChain.exists_string_breaking`.

**What is not covered**: more than one flavour, dimensions above one, masses with
`2 M < (2 m + 1) a C_F - a C_F / 4`, and the value of the mass of the resonance, for which only the
bound of its distance to `(2 m + 1) a C_F / 2` is proved.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct ComplexConjugate ComplexOrder

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace FermionChain

open RepFunctions YangMills ColourChain StripString
open Schwinger (chain chainTree)

variable {N m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t : ι → lieAlgebra (specialUnitaryHom (Fin N))} {a M : ℝ} {ε : Fin (2 * m + 3) → ℂ}

/-- The states of the chain with `2 m + 4` sites. -/
abbrev StringSpace (N m : ℕ) : Type :=
  (⨂[ℂ] _ : Fin (2 * m + 3 + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
    (⨂[ℂ] _ : Fin (2 * m + 3), Space (specialUnitaryHom (Fin N)))

/-- The electric coupling: `a` on the links between the sites `1, …, 2 m + 2`. -/
def innerCoupling (m : ℕ) (a : ℝ) (e : Fin (2 * m + 3)) : ℝ :=
  if 1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 2 * m + 1 then a else 0

/-- The staggered mass on the sites `1, …, 2 m + 2`: `-M` on the odd sites, which are full, and `M`
on the even ones, which are empty. -/
def staggeredMass (m : ℕ) (M : ℝ) (v : Fin (2 * m + 3 + 1)) : ℝ :=
  if 1 ≤ (v : ℕ) ∧ (v : ℕ) ≤ 2 * m + 2 then (if (v : ℕ) % 2 = 1 then -M else M) else 0

/-- **The Hamiltonian of the chain between two static charges.** -/
def stringHamiltonian (ht : IsColourBasis t) (a M : ℝ) (ε : Fin (2 * m + 3) → ℂ) :
    Module.End ℂ (StringSpace N m) :=
  hamiltonian ht (innerCoupling m a) (staggeredMass m M) ε

/-- **The sector of the string**: the gauge-invariant states with one fermion on the first site, a
charge in the defining representation, `N - 1` fermions on the last site, a charge in the conjugate
representation, and half filling between them. -/
def stringSector (N m : ℕ) : Submodule ℂ (StringSpace N m) :=
  physicalSector (2 * m + 3) 1 (2 * m + 2) (N * (m + 2)) fun v ↦ if v = 0 then 1 else N - 1

/-- The number of fermions of a site. -/
def latticeNumber (v : Fin (2 * m + 3 + 1)) : Module.End ℂ (StringSpace N m) :=
  (system (chain (2 * m + 3)) (fermions (Fin (2 * m + 3 + 1))
    (specialUnitaryHom (Fin N)))).matterEmb v (FermionFock.oneBody 1)

/-- The electric energy of the link `e`, the quadratic Casimir operator of the link. -/
def linkElectric (ht : IsColourBasis t) (e : Fin (2 * m + 3)) : Module.End ℂ (StringSpace N m) :=
  hamiltonian ht (Pi.single e 1) 0 0

/-- **The string**: a unit vector of the sector without quarks, that is with `N` fermions on the odd
sites and none on the even sites between the static charges. -/
structure IsString (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) (Ψ : StringSpace N m) : Prop where
  mem : Ψ ∈ stringSector N m
  norm : latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ Ψ Ψ = 1
  number : ∀ v : Fin (2 * m + 3 + 1), 1 ≤ (v : ℕ) → (v : ℕ) ≤ 2 * m + 2 →
    latticeNumber v Ψ = ((if (v : ℕ) % 2 = 1 then N else 0 : ℕ) : ℂ) • Ψ

/-- **The broken string**: a unit vector of the sector with one quark next to each static charge,
that is with `N - 1` fermions on the site `1`, one fermion on the site `2 m + 2`, no quarks on the
other sites, and no flux on the links between the sites `1, …, 2 m + 2`. -/
structure IsBrokenString (ht : IsColourBasis t) (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    (Ψ : StringSpace N m) : Prop where
  mem : Ψ ∈ stringSector N m
  norm : latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ Ψ Ψ = 1
  number : ∀ v : Fin (2 * m + 3 + 1), 1 ≤ (v : ℕ) → (v : ℕ) ≤ 2 * m + 2 →
    latticeNumber v Ψ = ((if (v : ℕ) = 1 then N - 1 else if (v : ℕ) = 2 * m + 2 then 1 else
      if (v : ℕ) % 2 = 1 then N else 0 : ℕ) : ℂ) • Ψ
  flux : ∀ e : Fin (2 * m + 3), 1 ≤ (e : ℕ) → (e : ℕ) ≤ 2 * m + 1 → linkElectric ht e Ψ = 0

/-! ### The basis of the matter -/

/-- The matter of the chain. -/
abbrev MatterSpace (N m : ℕ) : Type := ⨂[ℂ] _ : Fin (2 * m + 3 + 1), FermionFock.Fock (Fin N)

/-- The hopping operators to the left. -/
abbrev leftHop (N m : ℕ) : ℕ → Module.End ℂ (MatterSpace N m) :=
  left (chainCd (2 * m + 3) N) (chainC (2 * m + 3) N) (site (2 * m + 3))

/-- The hopping operators to the right. -/
abbrev rightHop (N m : ℕ) : ℕ → Module.End ℂ (MatterSpace N m) :=
  right (chainCd (2 * m + 3) N) (chainC (2 * m + 3) N) (site (2 * m + 3))

/-- The numbers of the sites. -/
abbrev siteCount (N m : ℕ) : ℕ → Module.End ℂ (MatterSpace N m) :=
  ColourChain.number (chainCd (2 * m + 3) N) (chainC (2 * m + 3) N) (site (2 * m + 3)) (2 * m + 4)

/-- The basis of chains of diagrams for the matter, with the energies of the flux. -/
structure IsMatterBasis (t : ι → lieAlgebra (specialUnitaryHom (Fin N)))
    (φ : Chains N m → MatterSpace N m) : Prop where
  basis : StripPaths.IsChainBasis (occupationBasis (Fin (2 * m + 3 + 1))) (leftHop N m)
    (rightHop N m) (siteCount N m) φ
  span : Submodule.span ℂ (Set.range φ) = chargeSpace (chainCd (2 * m + 3) N)
    (chainC (2 * m + 3) N) (site (2 * m + 3)) (2 * m + 4) (m + 2)
  electric : ∀ (e : Fin (2 * m + 3)) x, leftChargeSquare t e (φ x) =
    (linkEnergy N (StripPaths.count x.val (e + 1)) : ℂ) • φ x

theorem exists_isMatterBasis [NeZero N] (ht : IsColourBasis t) :
    ∃ φ : Chains N m → MatterSpace N m, IsMatterBasis t φ := by
  obtain ⟨φ, hφ, hspan, hsq⟩ := exists_chainBasis_of_card
    (isAdjoint_jw (V := Fin (2 * m + 3 + 1)) (D := specialUnitaryHom (Fin N))) isFermion_jw
    (injOn_site (L := 2 * m + 3)) (Fintype.card_fin N) (by omega : m + 2 ≤ 2 * m + 3 + 1)
    (isOccupation (m + 2)) (isFull (m + 2))
  refine ⟨φ, hφ, hspan, fun e x ↦ ?_⟩
  have he := e.is_lt
  have hz := hsq (e + 1) (by omega) x
  have h2 : (∑ i, partialCharge (chainCd (2 * m + 3) N) (chainC (2 * m + 3) N)
      (site (2 * m + 3)) (e + 1) i i) (φ x) =
        ((∑ r, StripPaths.count x.val (e + 1) r : ℤ) : ℂ) • φ x := by
    rw [sum_partialCharge_self, LinearMap.sum_apply, sum_count, Int.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp := Finset.mem_range.1 hp
    have h3 := hφ.number p x
    rw [ColourChain.number, ite_eq_left (by omega)] at h3
    rw [h3]
    rfl
  rw [leftChargeSquare_eq ht, LinearMap.smul_apply, LinearMap.sub_apply, hz,
    LinearMap.smul_apply, mul_apply_eq_comp, h2, map_smul, h2, linkEnergy, rowValue]
  push_cast
  module

variable {φ : Chains N m → MatterSpace N m}

omit [DecidableEq ι] in
theorem IsMatterBasis.numberAt (hφ : IsMatterBasis t φ) (v : Fin (2 * m + 3 + 1))
    (x : Chains N m) : numberAt v (φ x) = ((x.val v).card : ℂ) • φ x := by
  have h1 := hφ.basis.number v x
  rwa [siteCount, ColourChain.number, ite_eq_left v.is_lt, site_val, ← numberAt_eq] at h1

/-- The chains of the sector have the numbers of the static charges at the ends. -/
theorem mem_sector_iff_card [NeZero N] {x : Chains N m} : x ∈ StripString.sector N m ↔
    x ∈ StripPaths.sectorChains N (2 * m + 4) (m + 2) 1 (2 * m + 2)
      fun v ↦ if v = 0 then 1 else N - 1 := by
  have h1 : ∀ x ∈ StripString.sector N m,
      x ∈ StripPaths.sectorChains N (2 * m + 4) (m + 2) 1 (2 * m + 2) fun v ↦
        if v = 0 then 1 else N - 1 := fun x hx v hv hv' ↦ by
    rcases hv' with h | h
    · obtain rfl : v = 0 := by omega
      rw [hx.1, Finset.card_singleton]
      rfl
    · obtain rfl : v = 2 * m + 3 := by omega
      rw [hx.2, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      exact (ite_eq_right (by omega)).symm
  refine ⟨h1 x, fun hx ↦ StripString.mem_sector_iff.2 (StripPaths.eq_of_card x.property
    (step N m 0).property le_rfl (by omega) fun v hv ↦ ?_)⟩
  rcases Nat.lt_or_ge v (2 * m + 4) with h | h
  · rw [hx v h hv, h1 _ (step_mem 0) v h hv]
  · rw [x.property.empty v h, (step N m 0).property.empty v h]

omit [DecidableEq ι] in
/-- **The sector in the space of the matter** is spanned by the chains of the sector. -/
theorem IsMatterBasis.mem_stringSector [NeZero N] (hφ : IsMatterBasis t φ)
    {Ψ : StringSpace N m} : Ψ ∈ stringSector N m ↔
      ∃ χ ∈ Submodule.span ℂ (φ '' StripString.sector N m), dressed (2 * m + 3) χ = Ψ := by
  have hS : StripString.sector N m = StripPaths.sectorChains N (2 * m + 4) (m + 2) 1 (2 * m + 2)
      fun v ↦ if v = 0 then 1 else N - 1 := Set.ext fun x ↦ mem_sector_iff_card
  rw [stringSector, mem_physicalSector]
  refine exists_congr fun χ ↦ and_congr_left fun _ ↦ ?_
  have h1 : ∀ χ : MatterSpace N m, (∀ v < 2 * m + 4, v < 1 ∨ 2 * m + 2 < v → siteCount N m v χ =
      ((if v = 0 then 1 else N - 1 : ℕ) : ℂ) • χ) ↔ ∀ v : Fin (2 * m + 3 + 1),
        (v : ℕ) < 1 ∨ 2 * m + 2 < (v : ℕ) → FermionChain.numberAt v χ =
          ((if (v : ℕ) = 0 then 1 else N - 1 : ℕ) : ℂ) • χ := fun χ ↦ by
    refine ⟨fun h v hv ↦ ?_, fun h v hv hv' ↦ ?_⟩
    · have h2 := h v v.is_lt hv
      rwa [siteCount, ColourChain.number, ite_eq_left v.is_lt, site_val, ← numberAt_eq] at h2
    · have h2 := h (site (2 * m + 3) v) (by rwa [val_site hv])
      rw [val_site hv] at h2
      rwa [siteCount, ColourChain.number, ite_eq_left hv, ← numberAt_eq]
  rw [hS]
  constructor
  · rintro ⟨g1, g2, g3⟩
    have h2 : χ ∈ Submodule.span ℂ (Set.range φ) := hφ.span ▸
      (mem_chargeSpace_iff (by omega)).2 ⟨g1, g2⟩
    exact (hφ.basis.mem_span_sector h2).2 ((h1 χ).2 g3)
  · intro h
    have h2 : χ ∈ Submodule.span ℂ (Set.range φ) :=
      Submodule.span_mono (Set.image_subset_range _ _) h
    have h3 := (mem_chargeSpace_iff (k := m + 2) (by omega)).1 (hφ.span ▸ h2)
    exact ⟨h3.1, h3.2, (h1 χ).1 ((hφ.basis.mem_span_sector h2).1 h)⟩

/-! ### The Hamiltonian in the basis -/

/-- The part of the Hamiltonian of the matter that is diagonal in the basis. -/
def matterDiagonal (t : ι → lieAlgebra (specialUnitaryHom (Fin N))) (a M : ℝ) :
    Module.End ℂ (MatterSpace N m) :=
  ∑ e, (innerCoupling m a e : ℂ) • leftChargeSquare t e +
    ∑ v, (staggeredMass m M v : ℂ) • FermionChain.numberAt v

omit [DecidableEq ι] in
theorem matterHamiltonian_eq : matterHamiltonian t (innerCoupling m a) (staggeredMass m M) ε =
    matterDiagonal t a M + StripPaths.hopTerms (leftHop N m) (rightHop N m) (2 * m + 4)
      (amplitude ε) := by
  rw [matterHamiltonian, matterHops_eq, matterDiagonal]

/-- The electric energy of a chain. -/
theorem sum_innerCoupling (f : ℕ → ℝ) : ∑ e : Fin (2 * m + 3), innerCoupling m a e * f (e + 1) =
    ∑ v ∈ Finset.Ico 2 (2 * m + 3), a * f v := by
  refine (Fin.sum_univ_eq_sum_range
    (fun e ↦ (if 1 ≤ e ∧ e ≤ 2 * m + 1 then a else 0) * f (e + 1)) _).trans ?_
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun e _ ↦ e + 1) (fun v _ ↦ v - 1) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  all_goals
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hv ⊢
    omega

/-- The mass of a chain, that of its quarks up to a constant. -/
theorem sum_staggeredMass (x : ℕ → Finset (Fin N)) :
    ∑ v : Fin (2 * m + 3 + 1), staggeredMass m M v * ((x v).card : ℝ) =
      M * quarkNumber m x - M * (N * (m + 1)) := by
  refine (Fin.sum_univ_eq_sum_range (fun v ↦ (if 1 ≤ v ∧ v ≤ 2 * m + 2 then
    (if v % 2 = 1 then -M else M) else 0) * ((x v).card : ℝ)) _).trans ?_
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have h1 : (Finset.range (2 * m + 3 + 1)).filter (fun v ↦ 1 ≤ v ∧ v ≤ 2 * m + 2) =
      Finset.Ico 1 (2 * m + 2 + 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have h2 : (∑ w ∈ Finset.Ico 1 (2 * m + 2 + 1), ((fill N w).card : ℝ)) = N * (m + 1) := by
    have h3 := sum_card_fill N (2 * m + 2)
    rw [show (2 * m + 2 + 1) / 2 = m + 1 by omega] at h3
    exact_mod_cast h3
  rw [h1, ← h2, quarkNumber, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [quarks, card_fill]
  split_ifs with h
  · rw [Nat.cast_sub (card_le x v)]
    ring
  · push_cast
    ring

omit [DecidableEq ι] in
theorem IsMatterBasis.matterDiagonal (hφ : IsMatterBasis t φ) (x : Chains N m) :
    matterDiagonal t a M (φ x) = ((StripString.electric m a x.val + M * quarkNumber m x.val +
      -(M * (N * (m + 1))) : ℝ) : ℂ) • φ x := by
  have h1 : StripString.electric m a x.val = ∑ e : Fin (2 * m + 3), innerCoupling m a e *
      linkEnergy N (StripPaths.count x.val (e + 1)) :=
    (sum_innerCoupling fun v ↦ linkEnergy N (StripPaths.count x.val v)).symm
  have h2 : StripString.electric m a x.val + M * quarkNumber m x.val + -(M * (N * (m + 1))) =
      ∑ e : Fin (2 * m + 3), innerCoupling m a e * linkEnergy N (StripPaths.count x.val (e + 1)) +
        ∑ v : Fin (2 * m + 3 + 1), staggeredMass m M v * ((x.val v).card : ℝ) := by
    rw [sum_staggeredMass, ← h1]
    ring
  rw [h2, FermionChain.matterDiagonal,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, Complex.ofReal_add, add_smul,
    Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_smul, Finset.sum_smul]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [LinearMap.smul_apply, hφ.electric, smul_smul, Complex.ofReal_mul]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [LinearMap.smul_apply, hφ.numberAt, smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- The vectors of the basis with the phases of the hopping amplitudes. -/
abbrev phasedState [NeZero N] (ε : Fin (2 * m + 3) → ℂ) (φ : Chains N m → MatterSpace N m) :
    StripString.sector N m → MatterSpace N m :=
  phased (amplitude ε) φ

theorem span_phasedState [NeZero N] : Submodule.span ℂ (Set.range (phasedState ε φ)) =
    Submodule.span ℂ (φ '' StripString.sector N m) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.val, x.property, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    have h2 : conj (StripPaths.chainPhase (amplitude ε) x) ≠ 0 :=
      (map_ne_zero _).2 (norm_ne_zero_iff.1 (by
        rw [StripPaths.norm_chainPhase]
        exact one_ne_zero))
    exact (Submodule.smul_mem_iff _ h2).1 (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)

theorem amplitude_eq_zero (hε0 : ∀ e : Fin (2 * m + 3),
    ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 2 * m + 1) → ε e = 0) (v : ℕ) (hv : v < 1 ∨ 2 * m + 2 ≤ v) :
    amplitude ε v = 0 := by
  rw [amplitude]
  split_ifs with h
  · exact hε0 ⟨v, h⟩ (by simp only; omega)
  · rfl

omit [DecidableEq ι] in
/-- The Hamiltonian of the matter does not leave the sector. -/
theorem IsMatterBasis.matterHamiltonian_mem [NeZero N] (hφ : IsMatterBasis t φ)
    (hε0 : ∀ e : Fin (2 * m + 3), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 2 * m + 1) → ε e = 0)
    (y : StripString.sector N m) :
    matterHamiltonian t (innerCoupling m a) (staggeredMass m M) ε (phasedState ε φ y) ∈
      Submodule.span ℂ (Set.range (phasedState ε φ)) := by
  have hmem : ∀ x ∈ StripString.sector N m, φ x ∈
      Submodule.span ℂ (φ '' StripString.sector N m) := fun x hx ↦
    Submodule.subset_span ⟨x, hx, rfl⟩
  rw [span_phasedState, phasedState, phased, map_smul, matterHamiltonian_eq, LinearMap.add_apply,
    hφ.matterDiagonal]
  refine Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (hmem _ y.property)) ?_)
  rw [StripPaths.hopTerms, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun v hv ↦ ?_
  have hv := Finset.mem_range.1 hv
  by_cases hv' : v < 1 ∨ 2 * m + 2 ≤ v
  · rw [amplitude_eq_zero hε0 v hv', map_zero, zero_smul, zero_smul, add_zero,
      LinearMap.zero_apply]
    exact zero_mem _
  · have key : ∀ x z : Chains N m, StripPaths.hopMatrix N (2 * m + 4) (m + 2) v x z ≠ 0 →
        (z ∈ StripString.sector N m ↔ x ∈ StripString.sector N m) := fun x z h ↦ by
      rw [mem_sector_iff_card, mem_sector_iff_card]
      exact StripPaths.mem_sectorChains_of_hopMatrix (by omega) (by omega) h
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      hφ.basis.hop v (by omega), hφ.basis.hop_reverse v (by omega)]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ ↦ ?_))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ ↦ ?_))
    · by_cases h : StripPaths.hopMatrix N (2 * m + 4) (m + 2) v x y.val = 0
      · rw [h, Complex.ofReal_zero, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (hmem _ ((key _ _ h).1 y.property))
    · by_cases h : StripPaths.hopMatrix N (2 * m + 4) (m + 2) v y.val x = 0
      · rw [h, Complex.ofReal_zero, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (hmem _ ((key _ _ h).2 y.property))

/-! ### The states -/

/-- The inner product of two gauge-invariant states is that of the states of the matter. -/
theorem latticeInner_dressed (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    (χ χ' : MatterSpace N m) :
    latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ (dressed (2 * m + 3) χ)
      (dressed (2 * m + 3) χ') = basisInner (occupationBasis _) χ χ' :=
  latticeInner_removal_symm_constant (bM := fun _ : Fin (2 * m + 3 + 1) ↦ FermionFock.basis (Fin N))
    (fun _ g ↦ FermionFock.isAdjoint_charge specialUnitaryHom_mem_unitaryGroup g)
    (chainTree (2 * m + 3))
      (fun v ↦ (isCharge_fermions (D := specialUnitaryHom (Fin N)) v).isRegularRep)
    continuous_specialUnitaryHom μ χ χ'

omit [DecidableEq ι] in
/-- A unit vector of the sector that only contains one vector of the basis. -/
theorem IsMatterBasis.exists_eq_smul [NeZero N] (hφ : IsMatterBasis t φ)
    (ε : Fin (2 * m + 3) → ℂ) (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    {χ : MatterSpace N m} (hχ : χ ∈ Submodule.span ℂ (φ '' StripString.sector N m))
    (h1 : latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ (dressed (2 * m + 3) χ)
      (dressed (2 * m + 3) χ) = 1) (y : StripString.sector N m)
    (hy : ∀ x ∈ StripString.sector N m,
      basisInner (occupationBasis (Fin (2 * m + 3 + 1))) (φ x) χ ≠ 0 → x = y.val) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ χ = z • phasedState ε φ y := by
  have h2 := eq_sum_basisInner (f := phasedState ε φ) (basisInner_phased hφ.basis (amplitude ε))
    (by rw [span_phasedState]; exact hχ)
  rw [Finset.sum_eq_single y (fun x _ hx ↦ ?_) fun h ↦ absurd (Finset.mem_univ _) h] at h2
  · refine ⟨_, ?_, h2⟩
    rw [latticeInner_dressed, h2, map_smul,
      map_smulₛₗ (basisInner (occupationBasis (Fin (2 * m + 3 + 1)))), LinearMap.smul_apply,
      basisInner_phased hφ.basis, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, mul_one,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, Complex.ofReal_inj] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  · have h3 : basisInner (occupationBasis (Fin (2 * m + 3 + 1))) (φ x.val) χ = 0 := by
      by_contra h
      exact hx (Subtype.ext (hy _ x.property h))
    rw [phasedState, phased, map_smulₛₗ (basisInner (occupationBasis (Fin (2 * m + 3 + 1)))),
      LinearMap.smul_apply, h3, smul_zero, zero_smul]

omit [DecidableEq ι] in
/-- The numbers of a vector determine those of the vectors of the basis that it contains. -/
theorem IsMatterBasis.card_eq (hφ : IsMatterBasis t φ) {χ : MatterSpace N m}
    (hχ : χ ∈ Submodule.span ℂ (Set.range φ)) {v : Fin (2 * m + 3 + 1)} {c : ℕ}
    (h : latticeNumber v (dressed (2 * m + 3) χ) = (c : ℂ) • dressed (2 * m + 3) χ)
    {x : Chains N m}
    (hx : basisInner (occupationBasis (Fin (2 * m + 3 + 1))) (φ x) χ ≠ 0) :
    (x.val v).card = c := by
  rw [latticeNumber, number_dressed, ← map_smul, dressed_injective.eq_iff] at h
  exact_mod_cast eq_of_basisInner_ne_zero hφ.basis (hφ.numberAt v) hχ h hx

omit [DecidableEq ι] in
theorem IsMatterBasis.string_eq [NeZero N] (hφ : IsMatterBasis t φ) (ε : Fin (2 * m + 3) → ℂ)
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] {Ψ : StringSpace N m}
    (hΨ : IsString μ Ψ) : ∃ z : ℂ, ‖z‖ = 1 ∧
      Ψ = dressed (2 * m + 3) (z • phasedState ε φ (sectorStep N m 0)) := by
  obtain ⟨χ, hχ, rfl⟩ := hφ.mem_stringSector.1 hΨ.mem
  obtain ⟨z, hz, h⟩ := hφ.exists_eq_smul ε μ hχ hΨ.norm (sectorStep N m 0) fun x hx hx0 ↦ by
    refine eq_string hx (Finset.sum_eq_zero fun v hv ↦ ?_)
    have hv := Finset.mem_Ico.1 hv
    have h1 : (x.val v).card = _ := hφ.card_eq
      (Submodule.span_mono (Set.image_subset_range _ _) hχ)
      (hΨ.number ⟨v, by omega⟩ hv.1 (by simp only; omega)) hx0
    rw [quarks, h1]
    simp only
    split_ifs <;> omega
  exact ⟨z, hz, congrArg _ h⟩

omit [DecidableEq ι] in
theorem hamiltonian_single (e : Fin (2 * m + 3)) :
    matterHamiltonian t (Pi.single e 1) 0 0 = (leftChargeSquare t e :
      Module.End ℂ (MatterSpace N m)) := by
  rw [matterHamiltonian, Finset.sum_eq_single e (fun e' _ h ↦ by
    rw [Pi.single_eq_of_ne h, Complex.ofReal_zero, zero_smul]) fun h ↦
      absurd (Finset.mem_univ _) h]
  simp [matterHops]

theorem IsMatterBasis.brokenString_eq [NeZero N] (hφ : IsMatterBasis t φ) (ht : IsColourBasis t)
    (hN : 2 ≤ N) (ε : Fin (2 * m + 3) → ℂ) {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
    [IsProbabilityMeasure μ] {Ψ : StringSpace N m} (hΨ : IsBrokenString ht μ Ψ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      Ψ = dressed (2 * m + 3) (z • phasedState ε φ (sectorStep N m (2 * m + 1))) := by
  obtain ⟨χ, hχ, rfl⟩ := hφ.mem_stringSector.1 hΨ.mem
  have hχ' := Submodule.span_mono (Set.image_subset_range _ _) hχ
  have hinv := ((mem_chargeSpace_iff (k := m + 2) (by omega)).1 (hφ.span ▸ hχ')).1
  obtain ⟨z, hz, h⟩ := hφ.exists_eq_smul ε μ hχ hΨ.norm (sectorStep N m (2 * m + 1))
      fun x hx hx0 ↦ by
    refine eq_broken hN hx ?_ fun v hv ↦ ?_
    · have h2 : ∀ v ∈ Finset.Ico 1 (2 * m + 3), quarks x.val v =
          (if v = 1 then 1 else 0) + if v = 2 * m + 2 then 1 else 0 := fun v hv ↦ by
        have hv := Finset.mem_Ico.1 hv
        have h1 : (x.val v).card = _ := hφ.card_eq hχ'
          (hΨ.number ⟨v, by omega⟩ hv.1 (by simp only; omega)) hx0
        rw [quarks, h1]
        simp only
        split_ifs <;> omega
      rw [quarkNumber, Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_Ico.2 (by omega)),
        ite_eq_left (Finset.mem_Ico.2 (by omega))]
    · have hv := Finset.mem_Ico.1 hv
      have h1 := hΨ.flux ⟨v - 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      rw [linkElectric, hamiltonian_dressed ht _ _ _ hinv, hamiltonian_single] at h1
      have h2 : leftChargeSquare t ⟨v - 1, by omega⟩ χ = (0 : ℂ) • χ := by
        rw [zero_smul]
        exact dressed_injective (h1.trans (map_zero _).symm)
      have h3 := eq_of_basisInner_ne_zero hφ.basis (hφ.electric _) hχ' h2 hx0
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ v)] at h3
      have h3 : linkEnergy N (StripPaths.count x.val v) = 0 := by exact_mod_cast h3
      by_contra h4
      push Not at h4
      have h5 := linkEnergy_ge (StripPaths.count_antitone (x.property.anti v)) h4
      linarith [boxEnergy_pos hN]
  exact ⟨z, hz, congrArg _ h⟩

/-! ### The time evolution -/

/-- **The transition amplitude** between two vectors of the basis, for every solution of the
Schrödinger equation in the sector. -/
theorem IsMatterBasis.norm_latticeInner_eq [NeZero N] (hφ : IsMatterBasis t φ)
    (ht : IsColourBasis t)
    (hε0 : ∀ e : Fin (2 * m + 3), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 2 * m + 1) → ε e = 0)
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    {Ψ : ℝ → StringSpace N m} (hΨ : IsSchroedingerCurve (stringHamiltonian ht a M ε) Ψ)
    (hs : ∀ τ, Ψ τ ∈ stringSector N m) {S x : StripString.sector N m} {z z' : ℂ} (hz : ‖z‖ = 1)
    (hz' : ‖z'‖ = 1) (hS : Ψ 0 = dressed (2 * m + 3) (z • phasedState ε φ S)) (τ : ℝ) :
    ‖latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ
      (dressed (2 * m + 3) (z' • phasedState ε φ x)) (Ψ τ)‖ =
      ‖NormedSpace.exp ((τ : ℂ) • (-Complex.I • (StringBreaking.ham
        (fun x : StripString.sector N m ↦ StripString.electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m fun v ↦ ‖amplitude ε v‖) M).map
            Complex.ofReal)) x S‖ := by
  choose χ hχ hχ' using fun τ ↦ hφ.mem_stringSector.1 (hs τ)
  have hinv : ∀ τ, χ τ ∈ matterInvariants (fermions (Fin (2 * m + 3 + 1))
      (specialUnitaryHom (Fin N))) := fun τ ↦ ((mem_chargeSpace_iff (k := m + 2) (by omega)).1
    (hφ.span ▸ Submodule.span_mono (Set.image_subset_range _ _) (hχ τ))).1
  have hval : ∀ χ : MatterSpace N m, value 1 (dressed (2 * m + 3) χ) = χ :=
    value_one_removal_symm_constant (chainTree (2 * m + 3)) fun v ↦
      (isCharge_fermions (D := specialUnitaryHom (Fin N)) v).isRegularRep
  set K := matterHamiltonian t (innerCoupling m a) (staggeredMass m M) ε with hK
  have h1 : IsSchroedingerCurve K χ := by
    have h1 := hΨ.map (value 1)
    have h2 : (fun τ ↦ value 1 (Ψ τ)) = χ := funext fun τ ↦ by rw [← hχ', hval]
    have h3 : (fun τ ↦ value 1 (-Complex.I • stringHamiltonian ht a M ε (Ψ τ))) =
        fun τ ↦ -Complex.I • K (χ τ) := funext fun τ ↦ by
      rw [map_smul, ← hχ', stringHamiltonian, hamiltonian_dressed ht _ _ ε (hinv τ), hval]
    rw [h2, h3] at h1
    exact h1
  have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))
  have h4 : z⁻¹ • χ 0 = phasedState ε φ S := by
    rw [dressed_injective ((hχ' 0).trans hS), smul_smul, hzz, one_smul]
  have h5 : IsSchroedingerCurve K fun τ ↦ z⁻¹ • χ τ := by
    have h6 := h1.map (z⁻¹ • LinearMap.id)
    refine (congrArg (HasCurveDeriv fun τ ↦ z⁻¹ • χ τ) (funext fun τ ↦ ?_)).mp h6
    change z⁻¹ • (-Complex.I • K (χ τ)) = _
    rw [map_smul, smul_comm]
  have h6 := h5.norm_basisInner_eq (basisInner_phased hφ.basis (amplitude ε))
    (fun τ ↦ by rw [span_phasedState]; exact Submodule.smul_mem _ _ (hχ τ))
    (fun x y ↦ by
      rw [hK, matterHamiltonian_eq]
      exact basisInner_ham hφ.basis (amplitude_eq_zero hε0)
        (fun x _ ↦ hφ.matterDiagonal (a := a) (M := M) x) x y) h4 τ x
  rw [← h6, ← hχ' τ, latticeInner_dressed]
  simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, norm_mul, norm_inv, hz,
    RCLike.norm_conj, hz', one_mul, inv_one]

omit [Fintype ι] in
/-- **The string exists**, and it is unique up to a phase (`IsMatterBasis.string_eq`). -/
theorem exists_isString [Finite ι] [NeZero N] (ht : IsColourBasis t)
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] :
    ∃ Ψ : StringSpace N m, IsString μ Ψ := by
  cases nonempty_fintype ι
  obtain ⟨φ, hφ⟩ := exists_isMatterBasis (N := N) (m := m) ht
  refine ⟨dressed (2 * m + 3) (φ (step N m 0)), hφ.mem_stringSector.2
    ⟨_, Submodule.subset_span ⟨_, step_mem 0, rfl⟩, rfl⟩, ?_, fun v hv hv' ↦ ?_⟩
  · rw [latticeInner_dressed, hφ.basis.inner_self]
  · rw [latticeNumber, number_dressed, hφ.numberAt, map_smul, ← card_fill,
      eq_fill (quarks_string hv (by omega))]

/-- **The broken string exists**, and it is unique up to a phase
(`IsMatterBasis.brokenString_eq`). -/
theorem exists_isBrokenString [NeZero N] (ht : IsColourBasis t) (hN : 2 ≤ N)
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] :
    ∃ Ψ : StringSpace N m, IsBrokenString ht μ Ψ := by
  obtain ⟨φ, hφ⟩ := exists_isMatterBasis (N := N) (m := m) ht
  set x := step N m (2 * m + 1) with hx
  have hinv := ((mem_chargeSpace_iff (N := N) (L := 2 * m + 3) (k := m + 2) (by omega)).1
    (hφ.span ▸ Submodule.subset_span ⟨x, rfl⟩ : φ x ∈ _)).1
  refine ⟨dressed (2 * m + 3) (φ x), hφ.mem_stringSector.2
    ⟨_, Submodule.subset_span ⟨_, step_mem _, rfl⟩, rfl⟩, ?_, fun v hv hv' ↦ ?_, fun e he he' ↦ ?_⟩
  · rw [latticeInner_dressed, hφ.basis.inner_self]
  · rw [latticeNumber, number_dressed, hφ.numberAt, map_smul]
    congr 2
    have h1 := quarks_step (N := N) (m := m) le_rfl hv (by omega)
    have h2 := card_le x.val v
    rw [quarks, ← hx] at h1
    revert h1
    split_ifs <;> intro h1 <;> omega
  · rw [linkElectric, hamiltonian_dressed ht _ _ _ hinv, hamiltonian_single, hφ.electric,
      hx, coe_step le_rfl, linkEnergy_of_const fun r s ↦ ?_, Complex.ofReal_zero, zero_smul,
      map_zero]
    rw [count_pathVal le_rfl (by omega) (by omega), count_pathVal le_rfl (by omega) (by omega)]
    have h3 : pathBox (2 * m + 1) ((e : ℕ) + 1) = 0 := by
      rw [pathBox, ite_eq_right (by omega)]
    simp [h3]

/-- **The time evolution exists**: the Schrödinger equation has a solution in the sector that starts
in a given string. -/
theorem exists_isSchroedingerCurve [NeZero N] (ht : IsColourBasis t)
    (hε0 : ∀ e : Fin (2 * m + 3), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 2 * m + 1) → ε e = 0)
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] {Ψ₀ : StringSpace N m}
    (h₀ : IsString μ Ψ₀) :
    ∃ Ψ, IsSchroedingerCurve (stringHamiltonian ht a M ε) Ψ ∧ Ψ 0 = Ψ₀ ∧
      ∀ τ, Ψ τ ∈ stringSector N m := by
  obtain ⟨φ, hφ⟩ := exists_isMatterBasis (N := N) (m := m) ht
  obtain ⟨z, -, rfl⟩ := hφ.string_eq ε h₀
  obtain ⟨χ, h1, h2, h3⟩ := LGT.exists_isSchroedingerCurve
    (basisInner_phased hφ.basis (amplitude ε)) (hφ.matterHamiltonian_mem (a := a) (M := M) hε0)
      (sectorStep N m 0)
  simp only [span_phasedState] at h3
  have hinv : ∀ τ, z • χ τ ∈ matterInvariants (fermions (Fin (2 * m + 3 + 1))
      (specialUnitaryHom (Fin N))) := fun τ ↦ ((mem_chargeSpace_iff (k := m + 2) (by omega)).1
    (hφ.span ▸ Submodule.span_mono (Set.image_subset_range _ _)
      (Submodule.smul_mem _ z (h3 τ)))).1
  refine ⟨fun τ ↦ dressed (2 * m + 3) (z • χ τ), ?_, by simp only [h2], fun τ ↦
    hφ.mem_stringSector.2 ⟨_, Submodule.smul_mem _ _ (h3 τ), rfl⟩⟩
  have h4 := h1.map (dressed (2 * m + 3) ∘ₗ (z • LinearMap.id))
  refine (congrArg (HasCurveDeriv _) (funext fun τ ↦ ?_)).mp h4
  change dressed (2 * m + 3) (z • (-Complex.I • matterHamiltonian t _ _ ε (χ τ))) = _
  rw [stringHamiltonian, hamiltonian_dressed ht _ _ ε (hinv τ),
    map_smul (matterHamiltonian t _ _ ε) z, smul_comm z, map_smul (dressed (2 * m + 3)) (-_)]

/-! ### The breaking of the string -/

theorem boxEnergy_eq (N : ℕ) : boxEnergy N = fundamentalCasimir (Fin N) := by
  rw [boxEnergy, fundamentalCasimir, Fintype.card_fin]

/-- **At resonance the string of the `SU(N)` lattice gauge theory breaks**, for `N ≥ 2`. Let the
hopping amplitudes on the `2 m + 1 ≥ 3` inner links satisfy `0 < θ₀ ≤ |ε_e| ≤ θ` and
`N θ ≤ a C_F / 20`, with `C_F = (N² - 1) / (2 N)`. There are a mass `M` with
`|2 M - (2 m + 1) a C_F| ≤ 40 N² θ² / (a C_F)` and a time

`0 < τ ≤ π (2 m + 1) / (θ₁ (θ₁ / (5 M)) ^ (2 m))`, `θ₁ = θ₀ / √N`,

such that for every solution `Ψ` of the Schrödinger equation in the gauge-invariant states of the
sector that starts in the string, the amplitude of the broken string at the time `τ` is at least
`1 - 228 N² θ² / (a C_F)²`. There is no cutoff of the electric field, and the condition on `θ` does
not depend on the length.

The site next to the static charge in the defining representation is a full one. For the other order
of the masses and `N ≥ 3` there is no broken string with two quarks, and the statement does not
apply; see the head of this file. -/
theorem exists_string_breaking [NeZero N] (ht : IsColourBasis t) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (ha : 0 < a) {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀)
    (hε : ∀ e : Fin (2 * m + 3), 1 ≤ (e : ℕ) → (e : ℕ) ≤ 2 * m + 1 → θ₀ ≤ ‖ε e‖ ∧ ‖ε e‖ ≤ θ)
    (hε0 : ∀ e : Fin (2 * m + 3), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 2 * m + 1) → ε e = 0)
    (hθ : N * θ ≤ a * fundamentalCasimir (Fin N) / 20)
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] :
    ∃ M τ : ℝ, |2 * M - (2 * m + 1 : ℕ) * (a * fundamentalCasimir (Fin N))| ≤
        40 * (N * θ) ^ 2 / (a * fundamentalCasimir (Fin N)) ∧ 0 < τ ∧
      τ ≤ Real.pi * (2 * m + 1 : ℕ) / (θ₀ / √N * (θ₀ / √N / (5 * M)) ^ (2 * m)) ∧
      ∀ Ψ Φ, IsSchroedingerCurve (stringHamiltonian ht a M ε) Ψ → IsString μ (Ψ 0) →
        (∀ s, Ψ s ∈ stringSector N m) → IsBrokenString ht μ Φ →
          1 - 228 * (N * θ / (a * fundamentalCasimir (Fin N))) ^ 2 ≤
            ‖latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ Φ (Ψ τ)‖ := by
  obtain ⟨φ, hφ⟩ := exists_isMatterBasis (N := N) (m := m) ht
  have hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → θ₀ ≤ ‖amplitude ε v‖ ∧ ‖amplitude ε v‖ ≤ θ :=
    fun v h1 h2 ↦ by
      rw [amplitude, dite_eq_left (by omega : v < 2 * m + 3)]
      exact hε ⟨v, by omega⟩ h1 h2
  have hB : HopBound N m := hopBound_of_card isAdjoint_jw isFermion_jw (Fintype.card_fin N) hφ.basis
  rw [← boxEnergy_eq] at hθ ⊢
  obtain ⟨M, τ, h1, h2, h3, h4⟩ := StripString.exists_breaking hN hm hB ha.le rfl
    (mul_pos ha (boxEnergy_pos hN)) hθ₀ (fun v h1 h2 ↦ (hw v h1 h2).1)
    (fun v h1 h2 ↦ (hw v h1 h2).2) hθ
  refine ⟨M, τ, h1, h2, h3, fun Ψ Φ hΨ hΨ0 hs hΦ ↦ ?_⟩
  obtain ⟨z, hz, h5⟩ := hφ.string_eq ε hΨ0
  obtain ⟨z', hz', rfl⟩ := hφ.brokenString_eq ht hN ε hΦ
  rw [hφ.norm_latticeInner_eq ht hε0 μ hΨ hs hz hz' h5]
  exact h4

/-- **Away from the resonance the string of the `SU(N)` lattice gauge theory stays for all times.**
Let `2 m + 1 ≥ 3`, `|ε_e| ≤ θ`, `0 < Δ ≤ a C_F / 4`, and `2 M ≥ (2 m + 1) a C_F + Δ` or
`(2 m + 1) a C_F - a C_F / 4 ≤ 2 M ≤ (2 m + 1) a C_F - Δ`. For every solution of the Schrödinger
equation in the gauge-invariant states of the sector that starts in the string, the amplitude of the
string is at least `1 - 72 N² θ² / (a C_F Δ)` at every time. -/
theorem string_survival_ge [NeZero N] (ht : IsColourBasis t) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (ha : 0 < a) {θ Δ : ℝ} (hθ : 0 < θ) (hε : ∀ e, ‖ε e‖ ≤ θ)
    (hε0 : ∀ e : Fin (2 * m + 3), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ 2 * m + 1) → ε e = 0) (hΔ : 0 < Δ)
    (hΔa : Δ ≤ a * fundamentalCasimir (Fin N) / 4)
    (hM : (2 * m + 1 : ℕ) * (a * fundamentalCasimir (Fin N)) + Δ ≤ 2 * M ∨
      (2 * m + 1 : ℕ) * (a * fundamentalCasimir (Fin N)) - a * fundamentalCasimir (Fin N) / 4 ≤
        2 * M ∧ 2 * M ≤ (2 * m + 1 : ℕ) * (a * fundamentalCasimir (Fin N)) - Δ)
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    {Ψ : ℝ → StringSpace N m} {Φ : StringSpace N m}
    (hΨ : IsSchroedingerCurve (stringHamiltonian ht a M ε) Ψ) (hΨ0 : IsString μ (Ψ 0))
    (hs : ∀ s, Ψ s ∈ stringSector N m) (hΦ : IsString μ Φ) (τ : ℝ) :
    1 - 72 * ((N * θ) ^ 2 / (a * fundamentalCasimir (Fin N) * Δ)) ≤
      ‖latticeInner (fun _ ↦ FermionFock.basis (Fin N)) μ Φ (Ψ τ)‖ := by
  obtain ⟨φ, hφ⟩ := exists_isMatterBasis (N := N) (m := m) ht
  have hB : HopBound N m := hopBound_of_card isAdjoint_jw isFermion_jw (Fintype.card_fin N) hφ.basis
  rw [← boxEnergy_eq] at hΔa hM ⊢
  obtain ⟨z, hz, h5⟩ := hφ.string_eq ε hΨ0
  obtain ⟨z', hz', rfl⟩ := hφ.string_eq ε hΦ
  rw [hφ.norm_latticeInner_eq ht hε0 μ hΨ hs hz hz' h5]
  refine StripString.survival_ge hN hm hB ha.le rfl (mul_pos ha (boxEnergy_pos hN)) hθ
    (fun v _ _ ↦ norm_nonneg _) (fun v h1 h2 ↦ ?_) hΔ hΔa hM τ
  rw [amplitude, dite_eq_left (by omega : v < 2 * m + 3)]
  exact hε _

end FermionChain

end LGT

end
