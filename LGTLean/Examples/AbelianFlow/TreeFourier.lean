/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DecodedLabels
import QICLean.Analysis.Real.ComplexSqrt

/-!
# A basis of states with definite fluxes and charges

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Fix the spanning tree `squareTorusTreeLinks` of the torus, with root `0`: the horizontal
links except those based in the column `L - 1`, and the vertical links of the column `0` except the
last one. The map `decode` is a bijective change of variables on configurations. It stores the gauge
transformation to tree gauge on the links of the tree, and the remaining variables on the other
links; the two links based at the corner `(-1, -1)` (`controls L`) store the two windings.

Let `site e` be the matrix of the normalized characters of `G` if `e` is a link of the tree, and the
identity matrix otherwise. We define a unitary matrix on the link configurations by

    synthesis g z = ∏ e, site e (decode g e) (z e).

Its columns, labelled by configurations `z`, have definite fluxes and charges: `synthesis g z ≠ 0`
only if the fluxes of `g` are `magnetic z`, and under a gauge transformation by `k`

    synthesis (k · g) z = (∏ v, electric z v (k v)) synthesis g z.

If `D` is the permutation matrix of `decode`, then `synthesis = D* · initial`, where `initial` is
the tensor product of the matrices `site e`.

## Main definitions

* `LGT.AbelianFields.FourierTree.characterMatrix`, `LGT.AbelianFields.FourierTree.site`,
  `LGT.AbelianFields.FourierTree.initial`, `LGT.AbelianFields.FourierTree.synthesis`.

## Main results

* `LGT.AbelianFields.FourierTree.synthesis_unitary`: the columns are an orthonormal basis.
* `LGT.AbelianFields.FourierTree.synthesis_flux`, `LGT.AbelianFields.FourierTree.synthesis_gauge`:
  the fluxes and charges of the columns.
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

/-- The matrix with the entries `|G| ^ (-1 / 2) χ_i(x)`, where `χ_i` is the character numbered by
`i ∈ G`. -/
def characterMatrix : Matrix G G ℂ :=
  of fun x i ↦ Complex.invSqrt (Fintype.card G) * chr (letter i) x

/-- The matrix of the normalized characters is unitary. -/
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
/-- The matrix of the normalized characters on the links of the tree, and the identity matrix on the
other links. -/
def site (e : ℰ) : Matrix G G ℂ :=
  if e ∈ squareTorusTreeLinks then characterMatrix else 1

omit [NeZero L] in
theorem site_unitary (e : ℰ) : site e ∈ unitaryGroup G ℂ := by
  unfold site
  split
  · exact characterMatrix_unitary
  · exact one_mem _

/-- The tensor product over all links of the matrices `site e`. -/
def initial : LinkMatrix G L := piKronecker (ι := fun _ : ℰ ↦ G) site

theorem initial_unitary : initial ∈ unitaryGroup (𝒲) ℂ :=
  piKronecker_mem_unitaryGroup site_unitary

/-- The matrix with the entries `initial (decode g) z`. Its columns are the states with definite
fluxes and charges. -/
def synthesis : LinkMatrix G L := of fun g z ↦ initial (decode g) z

/-- For the permutation matrix `D` of `decode`, `synthesis = D* · initial`. -/
theorem synthesis_eq {D : LinkMatrix G L} (hd : Implements D decode) :
    synthesis = Dᴴ * initial := by
  ext g z
  exact congrFun (hd (fun y ↦ initial y z)).symm g

/-- The matrix `synthesis` is unitary. -/
theorem synthesis_unitary : synthesis ∈ unitaryGroup (𝒲) ℂ := by
  obtain ⟨c, -, -, hc⟩ := exists_decoder L G (r := 1) (t := 4) (by decide) (by decide)
  rw [synthesis_eq hc]
  exact mul_mem (Unitary.star_mem c.op_mem_unitaryGroup) initial_unitary

/-- The entries of `synthesis` are the products `∏ e, site e (decode g e) (z e)`. -/
theorem synthesis_entry (g z : 𝒲) : synthesis g z = ∏ e, site e (decode g e) (z e) := by
  rw [synthesis, of_apply, initial, piKronecker_apply]

/-- The column `z` of `synthesis` is supported on configurations with the fluxes `magnetic z`. -/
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

/-- A gauge transformation by `k` multiplies the column `z` of `synthesis` by
`∏ v, electric z v (k v)`. -/
theorem synthesis_gauge (g z : 𝒲) (k : 𝒱 → G) :
    synthesis (gaugeAct (Λ := squareTorus L) k g) z =
      (∏ v, chr (electric z v) (k v)) * synthesis g z := by
  rw [synthesis_entry, synthesis_entry, ← gauge_phase, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ ↦ site_gauge g z k e

end LGT.AbelianFields.FourierTree

end
