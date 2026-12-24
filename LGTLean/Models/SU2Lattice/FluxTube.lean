/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareRectangle
import LGTLean.Models.RepBasisLattice.StrongCoupling
import LGTLean.Models.SU2Lattice.Untruncated

/-!
# The strong-coupling flux tube of untruncated `SU(2)` lattice gauge theory

In the strong-coupling limit the Kogut–Susskind Hamiltonian reduces to its electric part
`H_E = (g²/2) Σ_e L²_e`. On the untruncated `SU(2)` link (`LGT.SU2Lattice.Untruncated`) the
electric term of a link is the function `(g²/2) j (j + 1)` of the spin `j = k/2` of the block
(`LGT.SU2Lattice.Untruncated.casimir`), a function of the representation (`LGT.RepBasis.electric`).
The link without flux is the singlet `|0⟩`, the matrix `1` in the block `k = 0`, and the
projection onto it is the function of the representation that is `1` on `k = 0` and `0`
elsewhere (`LGT.RepBasis.blockProj`).

The link variable `U_{mm'}` and its reverse `U'_{mm'}` send the singlet block into the block of
spin `½` only (`LGT.SU2Irreps.normCoupling_φ_zero_zero`), so `L² U |0⟩ = (3/4) U |0⟩`, and the
strong-coupling statements for a general gauge group of
`LGTLean/Models/RepBasisLattice/StrongCoupling.lean` hold with the electric energy
`c = (g²/2) · 3/4` of one flux quantum. On any lattice:

* the state `|Ω_φ⟩` with no flux on any link and a product state `φ` of the matter is annihilated
  by `H_E`;
* for a path `p` that follows no link twice, in either direction, every entry `W(p)_{ij} |Ω_φ⟩`
  of the Wilson line applied to it is an eigenvector of `H_E` with eigenvalue
  `(g²/2) · (3/4) · |p|`: the flux tube `|R_{0,mm'}⟩` of the source;
* with fermions, the gauge-invariant string `ψ†_x W(p) ψ_y |Ω_φ⟩` along a path followed forwards
  is an eigenvector of the mass and electric terms, with the energy of `|Ω_φ⟩` raised by
  `m_x - m_y + (g²/2) · (3/4) · |p|`;
* the Wilson loop of a closed path that follows no link twice, applied to `|Ω_φ⟩`, is gauge
  invariant when the matter state is, with eigenvalue `(g²/2) · (3/4) · |p|`; for a plaquette of
  the square lattice, `4 · (g²/2) · (3/4)`.

These are eigenvalue equations; that the string and loop states are nonzero, and hence
eigenvectors, is shown in `LGTLean/Models/SU2Lattice/FluxTubeNonzero.lean`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1086–1157: the strong-coupling vacuum
with `L² |0⟩ = 0`, `L² U |0⟩ = (3/4) U |0⟩` for the fundamental representation of `SU(2)`, the
flux tube `|R_{0,mm'}⟩ = (Π U)_{mm'} |Ω⟩` with `E₀ = (g²/2) C₂ R`, and in footnote lines
1141–1145 the string `ψ†_n Π U ψ_{n+R}`. The review restates Kogut and Susskind.

**Scope restriction (normalization and basis):** the link variable is that of
`LGT.SU2Irreps.normCoupling`, equal to that of the sources up to a nonzero factor on every pair
of blocks and a change of basis on every block. The statements here only use that `U` and `U'`
send the singlet block into the block of spin `½`, which is insensitive to both; see
`docs/paper-gaps/su2_monomial_coupling.tex`.

## Main definitions

* `LGT.SU2Lattice.Untruncated.linkVacuum` — the singlet `|0⟩` of a link.
* `LGT.SU2Lattice.Untruncated.vacuum` — no flux on every link, a product state of the matter.

## Main results

* `LGT.SU2Lattice.Untruncated.electric_U_linkVacuum` — `L² U_{mm'} |0⟩ = (3/4) U_{mm'} |0⟩`.
* `LGT.SU2Lattice.Untruncated.electric_mul_U_mul_blockProj`,
  `LGT.SU2Lattice.Untruncated.electric_mul_blockProj`,
  `LGT.SU2Lattice.Untruncated.commute_electric_blockProj` — the hypotheses of the abstract
  string-energy lemmas.
* `LGT.SU2Lattice.Untruncated.electric_wilsonLine_vacuum` — **the flux tube**.
* `LGT.SU2Lattice.Untruncated.strongCoupling_fermionHopping_vacuum` — the string with fermions.
* `LGT.SU2Lattice.Untruncated.gauge_wilsonLoop_vacuum`,
  `LGT.SU2Lattice.Untruncated.electric_wilsonLoop_vacuum`,
  `LGT.SU2Lattice.Untruncated.electric_rectanglePlaquette_vacuum` — the excited plaquette.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)

/-! ### One link -/

theorem casimir_zero (g2 : ℂ) : casimir g2 0 = 0 := by
  simp [casimir]

/-- The electric energy of spin `½`: `(g²/2) · (3/4)`. -/
theorem casimir_one (g2 : ℂ) : casimir g2 1 = g2 / 2 * (3 / 4) := by
  simp only [casimir, Nat.cast_one]
  ring

/-- The singlet `|0⟩` of a link: the matrix `1` in the block `k = 0`, no electric flux. Source:
arXiv:1503.02312v2, lines 1095–1104. -/
abbrev linkVacuum : LGT.RepBasis.Space (fun k : ℕ ↦ Fin (k + 1)) :=
  LGT.RepBasis.linkVacuum 0

/-- The link variable sends the singlet block only into the block `1` of spin `½`. -/
theorem φ_eq_zero_of_ne_one : ∀ K ∈ (normCoupling D hD).nbr 0, K ≠ 1 → ∀ m,
    (normCoupling D hD).φ m 0 K = 0 := fun K hK h1 m ↦ by
  rw [normCoupling_nbr, Finset.mem_insert, Finset.mem_singleton] at hK
  obtain rfl : K = 0 := by omega
  exact normCoupling_φ_zero_zero hD m

/-- The reverse link variable sends the singlet block only into the block `1` of spin `½`. -/
theorem φ'_eq_zero_of_ne_one : ∀ K ∈ (normCoupling D hD).nbr 0, K ≠ 1 → ∀ m,
    (normCoupling D hD).φ' m 0 K = 0 := fun K hK h1 m ↦ by
  rw [normCoupling_nbr, Finset.mem_insert, Finset.mem_singleton] at hK
  obtain rfl : K = 0 := by omega
  exact normCoupling_φ'_zero_zero hD m

/-- **`L² U P₀ = (3/4) U P₀`**, as an identity of operators on the untruncated link: the electric
term after the link variable on the singlet block. Source: arXiv:1503.02312v2, lines 1106–1127.
-/
theorem electric_mul_U_mul_blockProj (g2 : ℂ) (a b : Fin 2) :
    LGT.RepBasis.electric (casimir g2) * (normCoupling D hD).U a b *
        LGT.RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0 =
      (g2 / 2 * (3 / 4)) •
        ((normCoupling D hD).U a b * LGT.RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) := by
  rw [← casimir_one]
  exact LGT.RepBasis.electric_mul_blockOp_mul_blockProj _ _ _ _ fun K hK h1 ↦
    φ_eq_zero_of_ne_one D hD K hK h1 a

/-- **`L² U' P₀ = (3/4) U' P₀`** for the reverse link variable. -/
theorem electric_mul_Urev_mul_blockProj (g2 : ℂ) (a b : Fin 2) :
    LGT.RepBasis.electric (casimir g2) * (normCoupling D hD).Urev a b *
        LGT.RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0 =
      (g2 / 2 * (3 / 4)) •
        ((normCoupling D hD).Urev a b * LGT.RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) := by
  rw [← casimir_one]
  exact LGT.RepBasis.electric_mul_blockOp_mul_blockProj _ _ _ _ fun K hK h1 ↦
    φ'_eq_zero_of_ne_one D hD K hK h1 b

/-- `L² P₀ = 0`. -/
theorem electric_mul_blockProj (g2 : ℂ) :
    LGT.RepBasis.electric (casimir g2) * LGT.RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0 =
      0 :=
  LGT.RepBasis.electric_mul_blockProj (casimir_zero g2)

/-- `[L², P₀] = 0`. -/
theorem commute_electric_blockProj (g2 : ℂ) :
    Commute (LGT.RepBasis.electric (casimir g2))
      (LGT.RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) :=
  LGT.RepBasis.commute_electric _ _

/-- **`L² U_{mm'} |0⟩ = (3/4) U_{mm'} |0⟩`**: exciting a link by the link variable of the
fundamental representation costs the Casimir `C₂(½) = 3/4`. Source: arXiv:1503.02312v2,
lines 1118–1121. -/
theorem electric_U_linkVacuum (g2 : ℂ) (a b : Fin 2) :
    LGT.RepBasis.electric (casimir g2) ((normCoupling D hD).U a b linkVacuum) =
      (g2 / 2 * (3 / 4)) • (normCoupling D hD).U a b linkVacuum := by
  rw [← casimir_one]
  exact LGT.RepBasis.electric_U_linkVacuum (normCoupling D hD) (φ_eq_zero_of_ne_one D hD) a b

/-! ### The lattice -/

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- **The strong-coupling state without flux**: the singlet `|0⟩` on every link and the product
state `φ` of the matter. Source: arXiv:1503.02312v2, lines 1095–1104. -/
abbrev vacuum (φ : V → SU2Fermion.Site) : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E :=
  LGT.RepBasis.vacuum (fun k : ℕ ↦ Fin (k + 1)) E 0 φ

variable [Fintype E]

/-- **The flux tube.** On any lattice, for a path `p` that follows no link twice, in either
direction, every entry `W(p)_{ij} |Ω_φ⟩` of the Wilson line applied to the state without flux is
an eigenvector of the electric term with eigenvalue `(g²/2) · (3/4) · |p|`: each link of the
path carries one quantum of flux of spin `½`. Source: arXiv:1503.02312v2, lines 1131–1157,
`E₀ |R_{0,mm'}⟩ = H_E |R_{0,mm'}⟩ = (g²/2) C₂(r) R |R_{0,mm'}⟩` with `C₂(½) = 3/4`. -/
theorem electric_wilsonLine_vacuum (g2 : ℂ) {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) (i j : Fin 2) (φ : V → SU2Fermion.Site) :
    (RepBasis.system D (normCoupling D hD) Λ).electric
        (fun _ ↦ LGT.RepBasis.electric (casimir g2))
        ((RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i j (vacuum φ)) =
      (g2 / 2 * (3 / 4) * p.length) •
        (RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i j (vacuum φ) := by
  rw [← casimir_one]
  exact LGT.RepBasis.electric_wilsonLine_vacuum (normCoupling D hD) Λ
    (fun _ ↦ SU2Fermion.matter D) (casimir_zero g2) (φ_eq_zero_of_ne_one D hD)
    (φ'_eq_zero_of_ne_one D hD) rfl p hp i j φ

/-- **The energy of a Wilson loop.** For a closed path that follows no link twice, the Wilson loop
applied to the state without flux is an eigenvector of the electric term with eigenvalue
`(g²/2) · (3/4) · |p|`. Source: arXiv:1503.02312v2, lines 1127–1131: `N` links with a single
excitation have the energy `N (g²/2) C₂(r)`. -/
theorem electric_wilsonLoop_vacuum (g2 : ℂ) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) (φ : V → SU2Fermion.Site) :
    (RepBasis.system D (normCoupling D hD) Λ).electric
        (fun _ ↦ LGT.RepBasis.electric (casimir g2))
        ((RepBasis.system D (normCoupling D hD) Λ).wilsonLoop p (vacuum φ)) =
      (g2 / 2 * (3 / 4) * p.length) •
        (RepBasis.system D (normCoupling D hD) Λ).wilsonLoop p (vacuum φ) := by
  rw [← casimir_one]
  exact LGT.RepBasis.electric_wilsonLoop_vacuum (normCoupling D hD) Λ
    (fun _ ↦ SU2Fermion.matter D) (casimir_zero g2) (φ_eq_zero_of_ne_one D hD)
    (φ'_eq_zero_of_ne_one D hD) rfl p hp φ

variable [Fintype V]

/-- **The state without flux is gauge invariant** when the matter state of every vertex is. -/
theorem gauge_vacuum {φ : V → SU2Fermion.Site}
    (hφ : ∀ v g, SU2Fermion.secondQ (D g) (φ v) = φ v) (g : V → G) :
    ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) (vacuum φ) =
      vacuum φ :=
  LGT.RepBasis.gauge_vacuum (normCoupling D hD) Λ (fun _ ↦ SU2Fermion.matter D)
    (fun g ↦ by simp [irrep_apply, rep_zero]) hφ g

/-- **The excited loop is gauge invariant**: the Wilson loop of a closed path applied to the
state without flux is invariant under every gauge transformation when the matter state is.
Source: arXiv:1503.02312v2, lines 1131–1141 (gauge invariance of the strong-coupling states). -/
theorem gauge_wilsonLoop_vacuum {φ : V → SU2Fermion.Site}
    (hφ : ∀ v g, SU2Fermion.secondQ (D g) (φ v) = φ v) (g : V → G) {x : V} (p : Λ.Path x x) :
    ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
        ((RepBasis.system D (normCoupling D hD) Λ).wilsonLoop p (vacuum φ)) =
      (RepBasis.system D (normCoupling D hD) Λ).wilsonLoop p (vacuum φ) :=
  LGT.RepBasis.gauge_wilsonLoop_vacuum (normCoupling D hD) Λ (fun _ ↦ SU2Fermion.matter D)
    (fun g ↦ by simp [irrep_apply, rep_zero]) hφ g p

/-- **The excited plaquette of the square lattice.** On the square lattice of a rectangle, the
Wilson loop of a plaquette applied to the state without flux is an eigenvector of the electric
term with eigenvalue `4 · (g²/2) · (3/4)`, one quantum of flux on each of its four links; it is
gauge invariant when the matter state is (`LGT.SU2Lattice.Untruncated.gauge_wilsonLoop_vacuum`).
Source: arXiv:1503.02312v2, lines 1127–1131. -/
theorem electric_rectanglePlaquette_vacuum (g2 : ℂ) {m n : ℕ} (q : Fin m × Fin n)
    (φ : Fin (m + 1) × Fin (n + 1) → SU2Fermion.Site) :
    (RepBasis.system D (normCoupling D hD) (squareRectangle m n)).electric
        (fun _ ↦ LGT.RepBasis.electric (casimir g2))
        ((RepBasis.system D (normCoupling D hD) (squareRectangle m n)).wilsonLoop
          (rectanglePlaquette q) (vacuum φ)) =
      (4 * (g2 / 2 * (3 / 4))) •
        (RepBasis.system D (normCoupling D hD) (squareRectangle m n)).wilsonLoop
          (rectanglePlaquette q) (vacuum φ) := by
  rw [electric_wilsonLoop_vacuum D hD _ g2 _ (card_links_rectanglePlaquette q),
    length_rectanglePlaquette]
  push_cast
  ring_nf

variable [LinearOrder V]

/-- **The string with fermions.** Let the matter state `φ` consist of eigenvectors of the fermion
number, `n φ_v = k_v φ_v`. For a path from `x` to `y` that follows distinct links forwards, the
gauge-invariant string `ψ†_x W(p) ψ_y |Ω_φ⟩` is an eigenvector of the mass and electric terms
`Σ_v m_v n_v + H_E`, with the energy `Σ_v m_v k_v` of `|Ω_φ⟩` raised by `m_x - m_y` for the pair
and by `(g²/2) · (3/4)` for every link of the string. Source: arXiv:1503.02312v2, footnote lines
1141–1145, and lines 1150–1157. -/
theorem strongCoupling_fermionHopping_vacuum (g2 : ℂ) (m : V → ℂ) {x y : V} (p : Λ.Path x y)
    (hp : p.IsForwardSimple) {φ : V → SU2Fermion.Site} {k : V → ℂ}
    (hφ : ∀ v, siteNumber (φ v) = k v • φ v) :
    ((∑ v, m v • (RepBasis.system D (normCoupling D hD) Λ).matterEmb v siteNumber) +
        (RepBasis.system D (normCoupling D hD) Λ).electric
          (fun _ ↦ LGT.RepBasis.electric (casimir g2)))
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      ((∑ v, m v * k v) + (m x - m y) + g2 / 2 * (3 / 4) * p.length) •
        (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) := by
  have hm : ∀ v, (RepBasis.system D (normCoupling D hD) Λ).matterEmb v siteNumber
      (vacuum (E := E) φ) = k v • vacuum φ := fun v ↦
    GaugeSystem.tensor_matterEmb_tprod_of_eq_smul _ _ _ v _ _ _ (hφ v)
  refine (RepBasis.system D (normCoupling D hD) Λ).strongCoupling_fermionHopping τ
    (fun _ ↦ siteNumber) (fun _ ↦ LGT.RepBasis.electric (casimir g2))
    (fun _ ↦ LGT.RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) (g2 / 2 * (3 / 4)) m
    (fun _ ↦ commute_siteNumber_parity) (fun _ a ↦ siteNumber_mul_cdag a)
    (fun _ a ↦ siteNumber_mul_c a) (fun _ a b ↦ electric_mul_U_mul_blockProj D hD g2 a b)
    (fun _ ↦ electric_mul_blockProj g2) (fun _ ↦ commute_electric_blockProj g2) p hp
    (vacuum φ) _ ?_
    (LGT.RepBasis.fluxFree_vacuum (normCoupling D hD) Λ (fun _ ↦ SU2Fermion.matter D) φ _)
  have hE : (RepBasis.system D (normCoupling D hD) Λ).electric
      (fun _ ↦ LGT.RepBasis.electric (casimir g2)) (vacuum φ) = 0 :=
    LGT.RepBasis.electric_vacuum (normCoupling D hD) Λ (fun _ ↦ SU2Fermion.matter D)
      (casimir_zero g2) φ
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hm, hE, add_zero,
    smul_smul, Finset.sum_smul]

end Untruncated

end SU2Lattice

end LGT

end
