/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Chain.Defs
import LGTLean.Models.SU2Lattice.DiracSea

/-!
# The strong-coupling vacuum of the `SU(2)` chain is the Dirac sea

On the open chain of `LGT.SU2Chain`, with the staggered mass `m (-1)^{n+1} n_n` written in the
convention of the source (sites numbered from `1` there, from `0` here), the Dirac sea of
`LGT.SU2Lattice.staggeredMass_eq_smul_iff` has the even sites (the odd sites of the source)
doubly occupied and the others empty. Its matter part is that of the strong-coupling vacuum
`|φ_SC⟩`, and for `m ≠ 0` the eigenspace of the mass term for the vacuum energy
`-2m #{n | n even}` consists of the states `|sea⟩ ⊗ φ`, `φ` any state of the links; the vacuum
is the one with no flux. That this state is the ground state of the whole Hamiltonian in the
strong-coupling limit, where the electric term dominates, is not formalized here: only the mass
term is treated.

Source: Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines 74–78 ("the ground state is
given by links carrying no flux, odd sites occupied with two fermions, and empty even sites …
The fermionic part of this state corresponds to the Dirac sea").

## Main definitions

* `LGT.SU2Chain.staggering` — the sign `(-1)^{n+1}`.

## Main results

* `LGT.SU2Chain.sum_matterEmb_mass` — the mass term of `LGT.SU2Chain.hamiltonian` is the
  staggered mass term.
* `LGT.SU2Chain.vacuum_eq` — the vacuum is the Dirac sea with no flux on the links.
* `LGT.SU2Chain.staggeredMass_eq_smul_iff` — **the ground space of the mass term**.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace SU2Chain

open DiracSea SU2Lattice
open SU2Fermion (siteBasis)

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  (L : ℕ)

/-- The staggering sign `(-1)^{n+1}` of the site `n`, the sign `(-1)^n` of the source for its
numbering from `1`. Source: arXiv:1505.04441, `KogutSusskindHamiltonian`, line 64. -/
def staggering (n : Fin (L + 1)) : ℤˣ :=
  (-1) ^ ((n : ℕ) + 1)

theorem staggering_eq_one_iff (n : Fin (L + 1)) : staggering L n = 1 ↔ (n : ℕ) % 2 = 1 := by
  rw [staggering, neg_one_pow_eq_one_iff_even (by decide), Nat.even_add_one, Nat.not_even_iff]

/-- The mass term of `LGT.SU2Chain.hamiltonian` is the staggered mass term. -/
theorem sum_matterEmb_mass (m : ℂ) :
    ∑ n : Fin (L + 1), (m * (-1) ^ ((n : ℕ) + 1)) • (system D hD L).matterEmb n siteNumber =
      (system D hD L).staggeredMass (staggering L) (fun _ ↦ siteNumber) m := by
  simp [GaugeSystem.staggeredMass, staggering]

/-- The Dirac sea holds two fermions on every even site. -/
theorem seaNumber_staggering :
    seaNumber (staggering L) (fun _ ↦ 2) = 2 * #{n : Fin (L + 1) | (n : ℕ) % 2 = 0} := by
  rw [seaNumber, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : (n : ℕ) % 2 = 1
  · simp [(staggering_eq_one_iff L n).mpr h, h]
  · have h0 : (n : ℕ) % 2 = 0 := by omega
    simp [mt (staggering_eq_one_iff L n).mp h, h0]

/-- The sites of the Dirac sea in the occupation basis: doubly occupied on the even sites,
empty on the odd ones. -/
theorem siteBasis_sea (n : Fin (L + 1)) :
    siteBasis (sea (staggering L) (fun _ ↦ siteEmpty) (fun _ ↦ siteFull) n) =
      if (n : ℕ) % 2 = 0 then full else empty := by
  by_cases h : (n : ℕ) % 2 = 1
  · have h0 : ¬ (n : ℕ) % 2 = 0 := by omega
    simp [sea, (staggering_eq_one_iff L n).mpr h, h0, siteBasis_siteEmpty, empty]
  · have h0 : (n : ℕ) % 2 = 0 := by omega
    simp [sea, mt (staggering_eq_one_iff L n).mp h, h0, siteBasis_siteFull, full]

/-- **The strong-coupling vacuum is the Dirac sea with no flux.** Source: arXiv:1505.04441,
lines 74–78. -/
theorem vacuum_eq :
    vacuum L = (PiTensorProduct.tprod ℂ fun n ↦
      siteBasis (sea (staggering L) (fun _ ↦ siteEmpty) (fun _ ↦ siteFull) n)) ⊗ₜ
        PiTensorProduct.tprod ℂ (fun _ : Fin L ↦ SU2Half.vacuum) := by
  simp only [siteBasis_sea, vacuum]

/-- **The ground space of the staggered mass term of the `SU(2)` chain**: for `m ≠ 0`, the states
of the vacuum energy `-2m #{n | n even}` are exactly `|sea⟩ ⊗ φ`, the even sites doubly
occupied and the odd ones empty; for `m > 0` every other eigenvalue is larger
(`LGT.GaugeSystem.tensor_staggeredMass_eigenvalue`). The strong-coupling vacuum is the state of
this space with no flux. Source: arXiv:1505.04441, lines 74–78. -/
theorem staggeredMass_eq_smul_iff {m : ℂ} (hm : m ≠ 0) (ψ : StateSpace L) :
    (system D hD L).staggeredMass (staggering L) (fun _ ↦ siteNumber) m ψ =
        (-2 * m * (#{n : Fin (L + 1) | (n : ℕ) % 2 = 0} : ℂ)) • ψ ↔
      ∃ φ, ψ = (PiTensorProduct.tprod ℂ fun n : Fin (L + 1) ↦
        if (n : ℕ) % 2 = 0 then full else empty) ⊗ₜ φ := by
  have h := SU2Lattice.staggeredMass_eq_smul_iff D hD (Schwinger.chain L) (staggering L) hm ψ
  simp only [seaNumber_staggering, siteBasis_sea] at h
  convert h using 3
  push_cast
  ring

end SU2Chain

end LGT

end
