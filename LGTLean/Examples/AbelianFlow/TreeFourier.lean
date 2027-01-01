/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DecodedLabels
import QICLean.Analysis.Real.ComplexSqrt

/-!
# The joint Fourier basis on the spanning tree

First Fourier transform each tree site, leaving all other sites alone.
The adjoint of the decoder then transforms to physical link coordinates.
The resulting unitary has product-form entries in decoded variables.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields.FourierTree

open AbelianDuality AbelianPotts GroupElement QuantumDouble QuantumDouble.TreeRegisters
open QuantumDouble.TreeRegisters.Seam ManyBody.Reversible
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝒲" => TorusLink L L → G

/-- A unitary change of basis on one tree site. -/
def characterMatrix : Matrix G G ℂ :=
  of fun x i ↦ Complex.invSqrt (Fintype.card G) * chr (letter i) x

theorem characterMatrix_unitary : characterMatrix ∈ unitaryGroup G ℂ := by
  classical
  refine Matrix.mem_unitaryGroup_iff'.2 ?_
  ext i j
  let c := Complex.invSqrt (Fintype.card G)
  have hc : (starRingEnd ℂ) c = c := by simp [c, Complex.invSqrt]
  have he (x : G) :
      star (characterMatrix x i) * characterMatrix x j =
        c * c * chr ((letter i)⁻¹ * letter j) x := by
    change (starRingEnd ℂ) (c * chr (letter i) x) * (c * chr (letter j) x) = _
    rw [map_mul, hc, conj_chr, mul_chr, inv_chr]
    ring
  rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, he, ← Finset.mul_sum, sum_chr]
  have hcc : c * c = (Fintype.card G : ℂ)⁻¹ := by
    unfold c
    rw [Complex.invSqrt_mul_self (by positivity), Complex.ofReal_natCast]
  rw [hcc]
  by_cases h : i = j
  · subst j
    simp [Fintype.card_ne_zero]
  · have hne : (letter i)⁻¹ * letter j ≠ 1 :=
      fun h' ↦ h (letter.injective (inv_mul_eq_one.mp h'))
    simp [h, hne]

open scoped Classical in
/-- The local matrix is independent of the background and of both couplings. -/
def site (e : ℰ) : Matrix G G ℂ :=
  if e ∈ squareTorusTreeLinks then characterMatrix else 1

omit [NeZero L] in
theorem site_unitary (e : ℰ) : site e ∈ unitaryGroup G ℂ := by
  unfold site
  split
  · exact characterMatrix_unitary
  · exact one_mem _

/-- Parallel product of the Fourier matrices on the tree. -/
def initial : LinkMatrix G L := piKronecker (ι := fun _ : ℰ ↦ G) site

theorem initial_unitary : initial ∈ unitaryGroup (𝒲) ℂ :=
  piKronecker_mem_unitaryGroup site_unitary

/-- Columns are the eigenstates, indexed by configurations in the decoded basis. -/
def synthesis : LinkMatrix G L := of fun g z ↦ initial (decode g) z

theorem synthesis_eq {D : LinkMatrix G L} (hd : Implements D decode) :
    synthesis = Dᴴ * initial := by
  ext g z
  exact congrFun (hd (fun y ↦ initial y z)).symm g

theorem synthesis_unitary : synthesis ∈ unitaryGroup (𝒲) ℂ := by
  obtain ⟨c, -, -, hc⟩ := exists_decoder L G (r := 1) (t := 4) (by decide) (by decide)
  rw [synthesis_eq hc]
  exact mul_mem (Unitary.star_mem c.op_mem_unitaryGroup) initial_unitary

theorem synthesis_entry (g z : 𝒲) : synthesis g z = ∏ e, site e (decode g e) (z e) := by
  rw [synthesis, of_apply, initial, piKronecker_apply]

theorem synthesis_flux {g z : 𝒲} (h : synthesis g z ≠ 0) :
    flux (torusPlaquettes L L) g = magnetic z := by
  rw [synthesis_entry, prod_ne_zero_iff] at h
  refine flux_of_basis fun e he ↦ ?_
  have hn := h e (mem_univ _)
  rw [site, ite_eq_right he, Matrix.one_apply] at hn
  exact of_not_not fun h ↦ hn (ite_eq_right h)

open scoped Classical in
private theorem site_gauge (g z : 𝒲) (k : 𝒱 → G) (e : ℰ) :
    site e (decode (gaugeAct (Λ := squareTorus L) k g) e) (z e) =
      (if e ∈ squareTorusTreeLinks then
        chr (letter (z e)) (k ((squareTorus L).dst e) * (k 0)⁻¹) else 1) *
      site e (decode g e) (z e) := by
  by_cases he : e ∈ squareTorusTreeLinks
  · rw [decode_gauge_tree _ _ he, site, ite_eq_left he, ite_eq_left he,
      characterMatrix, of_apply, of_apply, chr_mul]
    ac_rfl
  · rw [decode_gauge_off _ _ he, ite_eq_right he, one_mul]

theorem synthesis_gauge (g z : 𝒲) (k : 𝒱 → G) :
    synthesis (gaugeAct (Λ := squareTorus L) k g) z =
      (∏ v, chr (electric z v) (k v)) * synthesis g z := by
  rw [synthesis_entry, synthesis_entry, ← gauge_phase, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ ↦ site_gauge g z k e

end LGT.AbelianFields.FourierTree

end
