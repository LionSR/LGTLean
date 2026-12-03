/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SU2HalfGenerators
import LGTLean.Gauge.StringEnergy
import LGTLean.Models.SU2Chain.Defs

/-!
# The energy of a flux string in the `SU(2)` chain

The string operator `S_{nl} = ψ†_n U_n ⋯ U_{n+l-1} ψ_{n+l}` applied to the strong-coupling vacuum
creates a particle-antiparticle pair at the sites `n` and `n + l` connected by a flux tube of
length `l`. In the strong-coupling limit the state is an eigenvector of the electric and mass
terms with the energy of the vacuum raised by `2m` for the pair and `(3/8) g²` for every link
of the tube: the electric energy of one link is `(g²/2) J²` with `J² = j(j+1) = 3/4` at `j = ½`.

The sites are numbered from `0`, so the string starts at an odd site, which is empty in the
vacuum, and ends at the even site `n + l`, which is filled (see `LGT.SU2Chain.vacuum`).

Source: Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines 79–83.

## Main definitions

* `LGT.SU2Chain.straight` — the path from the site `i` to the site `i + k`.
* `LGT.SU2Chain.noFlux` — the projection of a link onto `j = 0`.

## Main results

* `LGT.SU2Chain.H0_string` — `H₀ S_{nl} |φ_SC⟩ = (E_vac + 2m + (3/8) g² l) S_{nl} |φ_SC⟩`.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace SU2Chain

open Schwinger (chain)
open SU2Lattice (siteNumber)

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {L : ℕ}

/-- The path of the chain from the site `i` to the site `i + k`, following the links forwards. -/
def straight (i : ℕ) : (k : ℕ) → (h : i + k ≤ L) →
    (chain L).Path ⟨i, by omega⟩ ⟨i + k, by omega⟩
  | 0, _ => .nil _
  | k + 1, h => (straight i k (by omega)).append (.forward (⟨i + k, by omega⟩ : Fin L) (.nil _))

theorem lt_of_mem_links_straight (i : ℕ) :
    ∀ (k : ℕ) (h : i + k ≤ L) (e : Fin L), e ∈ (straight i k h).links → (e : ℕ) < i + k
  | 0, _, e, he => by simp [straight, Lattice.Path.links] at he
  | k + 1, h, e, he => by
    rw [straight, Lattice.Path.links_append] at he
    simp only [Lattice.Path.links, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty,
      or_false] at he
    rcases he with he | rfl
    · have := lt_of_mem_links_straight i k (by omega) e he
      omega
    · simp

theorem isForwardSimple_straight (i : ℕ) :
    ∀ (k : ℕ) (h : i + k ≤ L), (straight i k h).IsForwardSimple
  | 0, _ => trivial
  | k + 1, h => by
    rw [straight]
    have hk : i + k ≤ L := by omega
    exact Lattice.Path.IsForwardSimple.append_forward (Λ := chain L)
      (e := (⟨i + k, by omega⟩ : Fin L)) (straight i k hk)
      (isForwardSimple_straight i k hk) fun he ↦ by
        have := lt_of_mem_links_straight i k hk _ he
        simp at this

theorem length_straight (i : ℕ) : ∀ (k : ℕ) (h : i + k ≤ L), (straight i k h).length = k
  | 0, _ => rfl
  | k + 1, h => by
    rw [straight, Lattice.Path.length_append, length_straight i k (by omega)]
    rfl

/-- The projection of a link onto the representation `j = 0`. -/
def noFlux : Module.End ℂ SU2Half.Space where
  toFun p := (p.1, 0)
  map_add' p q := by ext <;> simp
  map_smul' z p := by ext <;> simp

theorem casimir_mul_U_mul_noFlux (g2 : ℂ) (a b : Fin 2) :
    (g2 / 2) • SU2Half.casimirL * SU2Half.U a b * noFlux =
      (3 / 8 * g2) • (SU2Half.U a b * noFlux) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, SU2Half.casimirL_apply, noFlux,
    LinearMap.coe_mk, AddHom.coe_mk, SU2Half.U_apply]
  ext i j
  · simp
  · simp only [Prod.smul_snd, Matrix.smul_apply, smul_eq_mul]
    ring

theorem casimir_mul_noFlux (g2 : ℂ) : (g2 / 2) • SU2Half.casimirL * noFlux = 0 := by
  refine LinearMap.ext fun p ↦ ?_
  simp [SU2Half.casimirL_apply, noFlux]

theorem commute_casimir_noFlux (g2 : ℂ) : Commute ((g2 / 2) • SU2Half.casimirL) noFlux := by
  refine LinearMap.ext fun p ↦ ?_
  simp [SU2Half.casimirL_apply, noFlux]

theorem siteNumber_mul_cdag (a : Fin 2) :
    siteNumber * SU2Fermion.cdag a = SU2Fermion.cdag a * (siteNumber + 1) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, siteNumber,
    SU2Fermion.cdag, LinearMap.coe_mk, AddHom.coe_mk]
  ext <;> simp [Matrix.mulVec, dotProduct]
  ring

theorem siteNumber_mul_c (a : Fin 2) :
    siteNumber * SU2Fermion.c a = SU2Fermion.c a * (siteNumber - 1) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, siteNumber,
    SU2Fermion.c, LinearMap.coe_mk, AddHom.coe_mk]
  ext
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul, Prod.snd_sub, mul_eq_mul_right_iff]
    exact Or.inl (by ring)
  · simp

theorem commute_siteNumber_parity : Commute siteNumber SU2Fermion.parity := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [Module.End.mul_apply, siteNumber, SU2Fermion.parity, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- **The energy of the string.** For an odd site `n` and an odd length `l`, the string state
`S_{nl} |φ_SC⟩` is an eigenvector of the electric and mass terms with energy
`E_vac + 2m + (3/8) g² l`, where `E_vac = -2m · #{even sites}` is the energy of the vacuum.
Source: arXiv:1505.04441, lines 79–83. -/
theorem H0_string (m g2 : ℂ) {n l : ℕ} (hn : Odd n) (hl : Odd l) (h : n + l ≤ L) :
    ((∑ v : Fin (L + 1), (m * (-1) ^ ((v : ℕ) + 1)) • (system D hD L).matterEmb v siteNumber) +
      ∑ e : Fin L, (g2 / 2) • (system D hD L).linkEmb e SU2Half.casimirL)
        ((system D hD L).fermionHopping (τ L) (straight n l h) (vacuum L)) =
      (-2 * m * ((Finset.univ.filter fun v : Fin (L + 1) ↦ (v : ℕ) % 2 = 0).card : ℂ) +
        2 * m + 3 / 8 * g2 * l) •
        (system D hD L).fermionHopping (τ L) (straight n l h) (vacuum L) := by
  have hel : (∑ e : Fin L, (g2 / 2) • (system D hD L).linkEmb e SU2Half.casimirL) =
      (system D hD L).electric fun _ ↦ (g2 / 2) • SU2Half.casimirL := by
    simp only [GaugeSystem.electric, map_smul]
  have hvac := H0_vacuum D hD L m g2
  rw [hel] at hvac ⊢
  have key := (system D hD L).strongCoupling_fermionHopping (τ L) (fun _ ↦ siteNumber)
    (fun _ ↦ (g2 / 2) • SU2Half.casimirL) (fun _ ↦ noFlux) (3 / 8 * g2)
    (fun v : Fin (L + 1) ↦ m * (-1) ^ ((v : ℕ) + 1)) (fun _ ↦ commute_siteNumber_parity)
    (fun _ a ↦ siteNumber_mul_cdag a) (fun _ a ↦ siteNumber_mul_c a)
    (fun _ a b ↦ casimir_mul_U_mul_noFlux g2 a b) (fun _ ↦ casimir_mul_noFlux g2)
    (fun _ ↦ commute_casimir_noFlux g2) (straight n l h) (isForwardSimple_straight n l h)
    (vacuum L) _ hvac ?_
  · rw [key, length_straight]
    congr 1
    have h1 : (-1 : ℂ) ^ (n + 1) = 1 := (Odd.add_one hn).neg_one_pow
    have h2 : (-1 : ℂ) ^ (n + l + 1) = -1 := (Even.add_one (hn.add_odd hl)).neg_one_pow
    simp only [h1, h2]
    ring
  · unfold GaugeSystem.fluxFree vacuum
    erw [GaugeSystem.tensor_noncommProd_linkEmb_tprod]
    congr 2
    funext e
    split_ifs <;> rfl

end SU2Chain

end LGT

end
