/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDIntegralGradient
import LGTLean.Examples.PairedSpectrum
import LGTLean.Examples.StrongCouplingU1Spectrum
import LGTLean.Gauge.HalfIntegralFlux
import LGTLean.Gauge.PlaquetteComponents

/-!
# Exact pairing in a static charge sector of compact QED

Let `w` be an integer gradient with divergence `2q`. On the sector
of charge `q` the map `l ↦ w - l` is an involution. It is an exact
symmetry of the Hamiltonian of arXiv:1503.02312v2, line 726, with the
Gauss law of lines 749–752. It interchanges the two directions of each
plaquette shift. For the electric term, `w - 2l` is divergence-free,
and hence orthogonal to `w`.

Suppose that an additive flux observable `χ` is unchanged by all
plaquette shifts and that `χ(w)` is not divisible by two. The symmetry
then exchanges the sectors of this observable in pairs, without a fixed
sector. Every variational level has even multiplicity. For nonzero
coupling this pairs the whole eigenbasis of the self-adjoint closure.

These statements are deductions for the untruncated Hamiltonian. No
thermodynamic limit or smallness assumption on the coupling is used.
-/

open Finset ManyBody

noncomputable section

namespace LGT.CompactQED

open Compression FluxTail ZNLimit StrongCoupling

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype P] {Λ : Lattice V E} {pl : P → Σ v, Λ.Path v v} {g : ℝ} {q φ : V → ℤ}
  {w : E → ℤ}

omit [Fintype V] [DecidableEq E] in
private theorem reflect_mem (hd : ∀ v, Λ.divergence w v = 2 * q v) (l : E → ℤ) :
    w - l ∈ fluxSector Λ q ↔ l ∈ fluxSector Λ q := by
  simp only [fluxSector, Set.mem_ofPred_eq, funext_iff, Lattice.divergence_sub, hd]
  exact forall_congr' fun v ↦ by omega

omit [Fintype P] [Fintype V] in
private theorem diag_reflect [Finite V] (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    (hd : ∀ v, Λ.divergence w v = 2 * q v)
    {l : E → ℤ} (hl : l ∈ fluxSector Λ q) :
    (hopData Λ pl g).diag (w - l) = (hopData Λ pl g).diag l := by
  have hh : ∀ v, Λ.divergence (w - (l + l)) v = 0 := by
    intro v
    rw [Lattice.divergence_sub, Lattice.divergence_add, hd, show Λ.divergence l = q from hl]
    ring
  have hz := sum_mul_gradient_eq_zero hw hh
  have he : ∑ e, (((w - l) e : ℤ) : ℝ) ^ 2 =
      (∑ e, (l e : ℝ) ^ 2) + ∑ e, (((w - (l + l)) e : ℤ) : ℝ) * w e := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_add, Int.cast_sub]
    ring
  change g ^ 2 / 2 * _ = g ^ 2 / 2 * _
  rw [he, hz, add_zero]

/-- Reflection in half an integral gradient commutes with the Hamiltonian
on the corresponding charge sector. -/
theorem hamiltonianKS_reflect (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    (hd : ∀ v, Λ.divergence w v = 2 * q v)
    (x : (E → ℤ) →₀ ℂ) (hx : ∀ l ∉ fluxSector Λ q, x l = 0) (l : E → ℤ) :
    hamiltonianKS Λ pl g (x.equivMapDomain (Equiv.subLeft w)) l =
      hamiltonianKS Λ pl g x (w - l) := by
  have hr (m : E → ℤ) : x.equivMapDomain (Equiv.subLeft w) m = x (w - m) :=
    congrArg x ((Equiv.subLeft w).symm_apply_eq.mpr (show m = w - (w - m) by abel))
  rw [hamiltonianKS_apply, hamiltonianKS_apply, HopData.act, HopData.act, hr]
  congr 1
  · by_cases hl : l ∈ fluxSector Λ q
    · rw [diag_reflect hw hd hl]
    · rw [hx _ (mt (reflect_mem hd l).mp hl), mul_zero, mul_zero]
  · refine sum_congr rfl fun p _ ↦ ?_
    simp only [hr, hopData, Complex.conj_ofReal, Equiv.coe_addRight, Equiv.addRight_symm]
    rw [add_comm]
    congr 2 <;> abel_nf

variable {G : Type*} [AddCommGroup G] (χ : (E → ℤ) →+ G)

private theorem preserves_test (hχ : ∀ p, χ (pl p).2.flow = 0) (D : Set G)
    (x : (E → ℤ) →₀ ℂ) (hx : ∀ l ∉ χ ⁻¹' D, x l = 0)
    (l : E → ℤ) (hl : l ∉ χ ⁻¹' D) : hamiltonianKS Λ pl g x l = 0 := by
  rw [hamiltonianKS_apply, HopData.act, hx l hl, mul_zero, zero_add]
  refine sum_eq_zero fun p _ ↦ ?_
  have hp : x (l + (pl p).2.flow) = 0 := hx _ (by simpa [hχ] using hl)
  have hm : x (l + -(pl p).2.flow) = 0 := hx _ (by simpa [hχ] using hl)
  simp only [hopData, Equiv.coe_addRight, Equiv.addRight_symm, hp, hm, mul_zero, add_zero]

/-- Any conserved additive flux which takes a value not divisible by
two on the gradient forces the equality of consecutive Rayleigh bounds,
beginning with indices zero and one. -/
theorem minMaxBounds_pair (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    (hd : ∀ v, Λ.divergence w v = 2 * q v)
    (hχ : ∀ p, χ (pl p).2.flow = 0) (ho : ∀ a : G, χ w ≠ a + a) (k : ℕ) :
    minMaxBounds (hamiltonianKS Λ pl g) (fluxSector Λ q) (2 * k) =
      minMaxBounds (hamiltonianKS Λ pl g) (fluxSector Λ q) (2 * k + 1) := by
  classical
  let _ : LinearOrder G := linearOrderOfSTO WellOrderingRel
  let D := {a : G | a < χ w - a}
  have ha (l : E → ℤ) : w - l ∈ χ ⁻¹' D ↔ l ∉ χ ⁻¹' D := by
    have hn : χ w - χ l ≠ χ l := fun h ↦ ho _ (sub_eq_iff_eq_add.mp h)
    simp only [D, Set.mem_preimage, Set.mem_ofPred_eq, map_sub, sub_sub_cancel, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left hn)
  have h := minMaxBounds_flip (isHermitianKernel_hamiltonianKS Λ pl g) (Equiv.subLeft w)
    (fun l ↦ by simp) (reflect_mem hd) ha (preserves_test χ hχ D) (hamiltonianKS_reflect hw hd)
  rw [h (2 * k), h (2 * k + 1), show 2 * k / 2 = (2 * k + 1) / 2 by omega]

omit [Fintype V] [DecidableEq E] [Fintype P] in
private theorem sector_infinite [Finite V] (hd : ∀ v, Λ.divergence w v = 2 * q v)
    (ho : ∀ a : G, χ w ≠ a + a) : (fluxSector Λ q).Infinite := by
  obtain ⟨l, hl⟩ := Λ.exists_flux_of_double hd
  let c := w - (l + l)
  have hc : c ≠ 0 := by
    intro h
    have he : w = l + l := sub_eq_zero.mp h
    exact ho (χ l) (by rw [he, map_add])
  have hd' (v : V) : Λ.divergence c v = 0 := by
    unfold c
    rw [Lattice.divergence_sub, Lattice.divergence_add, hd, hl]
    ring
  let f := fun n : ℤ ↦ l + n • c
  have hf : Function.Injective f := by
    intro a b hab
    have h : (a - b) • c = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hc)
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨n, rfl⟩
  change Λ.divergence (l + n • c) = q
  exact funext fun v ↦ by rw [Lattice.divergence_add, Lattice.divergence_zsmul, hd', hl,
    smul_zero, add_zero]

/-- Every min–max index occurs in a sector satisfying the parity obstruction.
In particular, the first pair represents two states. -/
theorem minMaxBounds_nonempty_of_odd (hd : ∀ v, Λ.divergence w v = 2 * q v)
    (ho : ∀ a : G, χ w ≠ a + a) (k : ℕ) :
    (minMaxBounds (hamiltonianKS Λ pl g) (fluxSector Λ q) k).Nonempty := by
  obtain ⟨s, hs, hk⟩ := (sector_infinite χ hd ho).exists_subset_card_eq (k + 1)
  exact minMaxBounds_nonempty _ hs hk.ge

/-- A complete paired eigenbasis of the self-adjoint charge-sector
Hamiltonian. The energies are the actual variational values. Every bounded
energy interval contains only finitely many of the basis vectors. -/
def HasPairedSpectrum (Λ : Lattice V E) (pl : P → Σ v, Λ.Path v v) (g : ℝ) (q : V → ℤ) : Prop :=
  let H := sectorOperator (preservesFluxes_fluxSector (Λ := Λ) (plaq := pl) (g := g) q)
  let μ := minMaxValue (hamiltonianKS Λ pl g) (fluxSector Λ q)
  IsGroundEnergy H (μ 0) ∧
  (∀ k, μ (2 * k) = μ (2 * k + 1)) ∧
  (∀ a, {k | μ k ≤ a}.Finite) ∧
  ∃ v : HilbertBasis ℕ ℂ
    (L2Closure (PureFlux.fluxBasis ℤ E) (Finsupp.supported ℂ ℂ (fluxSector Λ q))),
      ∀ k, (v k, (μ k : ℂ) • v k) ∈ H.graph

/-- A conserved additive flux which is odd on an integral gradient
forces even degeneracy of the entire spectrum in the sector of half
its divergence. This includes the actual ground level and holds for
every nonzero coupling. -/
theorem hasPairedSpectrum_of_odd (hg : g ≠ 0)
    (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    (hd : ∀ v, Λ.divergence w v = 2 * q v)
    (hχ : ∀ p, χ (pl p).2.flow = 0) (ho : ∀ a : G, χ w ≠ a + a) :
    HasPairedSpectrum Λ pl g q := by
  have hs := preservesFluxes_fluxSector (Λ := Λ) (plaq := pl) (g := g) q
  have hn := minMaxBounds_nonempty_of_odd (pl := pl) (g := g) χ hd ho
  obtain ⟨v, hv, hf⟩ := exists_hilbertBasis_minMaxValue hg hs
  let e := Equiv.subtypeUnivEquiv hn
  refine ⟨isGroundEnergy_sectorOperator hg hs (sector_infinite χ hd ho).nonempty,
    fun k ↦ congrArg sInf (minMaxBounds_pair (g := g) χ hw hd hχ ho k),
    fun a ↦ ?_, v.reindex e, fun k ↦ ?_⟩
  · exact (hf a).preimage e.symm.injective.injOn
  · rw [HilbertBasis.reindex_apply]
    exact hv (e.symm k)

/-- The intrinsic criterion. If the reflection fixes no component
of the charged sector under plaquette moves, all levels have even
multiplicity. It suffices to check this on the integral fluxes. -/
theorem hasPairedSpectrum_of_no_fixed (hg : g ≠ 0)
    (hd : ∀ v, Λ.divergence (Λ.intGradient φ) v = 2 * q v)
    (hf : ∀ l, Λ.divergence l = q →
      Lattice.plaquetteClass pl (Λ.intGradient φ - l) ≠ Lattice.plaquetteClass pl l) :
    HasPairedSpectrum Λ pl g q := by
  apply hasPairedSpectrum_of_odd (Lattice.plaquetteClass pl) hg (φ := φ)
    (fun _ ↦ rfl) hd (fun _ ↦ Lattice.plaquetteClass_flow _)
  intro a ha
  obtain ⟨l, hl, he⟩ := (Lattice.exists_fixed_iff (pl := pl) hd).mpr ⟨a, ha⟩
  exact hf l hl he

end LGT.CompactQED
