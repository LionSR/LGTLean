/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Chain.Defs
import LGTLean.Models.SU2Lattice.FermionElimination

/-!
# Elimination of the fermions of `SU(2)` lattice gauge theory on an open chain

The fermion elimination of Zohar and Cirac for the `SU(2)` model of Kühn, Zohar, Cirac and
Bañuls on the open chain (`LGT.SU2Chain`), with links truncated at `j ≤ ½` and two-colour
staggered fermions. At every site the links are ordered right, then left
(`LGT.Schwinger.chainOrder`), the order `h, v, h', v'` of the square lattice of the source with
the vertical links left out. The sign factor of the link `e` from the site `e` to the site
`e + 1` is then `ξ_e = P_{e-1}`, the operator `P` of the link to the left of `e`, and `ξ_0 = 1`
(`LGT.Schwinger.chainOrder_xiLinks`).

The transformed Hamiltonian, projected onto the vacuum of the modes of type II, keeps the
electric energy and the staggered mass, and replaces the hopping `ε ψ†_n U_n ψ_{n+1}` by
`-i ε ξ_n η†_n U_n η_{n+1}` and `ε ψ†_{n+1} U_n† ψ_n` by `i ε ξ_n η†_{n+1} U_n† η_n`, with
`η = c ψ` hard-core bosons: the theory has no fermions left, and is local.

The source works in two space dimensions and says that the method generalizes to one
(arXiv:1805.05347, line 457); in one dimension the Jordan–Wigner transformation alone already
gives a local theory (line 45). The chain is the instance on `LGT.Schwinger.chain` of
`LGT.SU2Lattice.globalConj_hamiltonian`, an extension of the source.

**Scope restriction (truncation):** the links are truncated at `j ≤ ½`, as in the model of
arXiv:1505.04441; the statement for untruncated links on any lattice, the chain included, is
`LGT.SU2Lattice.RepBasis.globalConj_hamiltonian`. Recorded in
`docs/paper-gaps/zc18_bulk_sign_factors.tex`.

Source: Zohar and Cirac, arXiv:1805.05347, lines 154–171 (`P` for `SU(2)`), `Urtrans`
(lines 244–255), `etadef` (line 267), the transformed Hamiltonian (lines 275–302) and line 457;
Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines 61–67 (the model).

## Main definitions

* `LGT.Schwinger.chainRight`, `LGT.Schwinger.chainLeft` — the links at a site of the chain.
* `LGT.Schwinger.chainOrder` — the order right, left of the links at every site.

## Main results

* `LGT.Schwinger.chainOrder_xiLinks` — the sign factor `ξ_e = P_{e-1}`.
* `LGT.SU2Chain.globalConj_hamiltonian` — the transformed Hamiltonian on the chain.
-/

open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open FermionElimination

variable {L : ℕ}

/-- The link to the right of the site `x`, from `x` to `x + 1`, if `x < L`. -/
def chainRight (x : Fin (L + 1)) : Option (Fin L) :=
  if h : (x : ℕ) < L then some ⟨x, h⟩ else none

/-- The link to the left of the site `x`, from `x - 1` to `x`, if `0 < x`. -/
def chainLeft (x : Fin (L + 1)) : Option (Fin L) :=
  if h : 0 < (x : ℕ) then some ⟨x - 1, by have := x.isLt; omega⟩ else none

@[simp] theorem chainRight_castSucc (e : Fin L) : chainRight e.castSucc = some e := by
  simp [chainRight]

@[simp] theorem chainLeft_succ (e : Fin L) : chainLeft e.succ = some e := by
  simp [chainLeft]

theorem chainRight_succ (e : Fin L) :
    chainRight e.succ = if h : (e : ℕ) + 1 < L then some ⟨e + 1, h⟩ else none :=
  rfl

theorem chainLeft_castSucc (e : Fin L) :
    chainLeft e.castSucc = if h : 0 < (e : ℕ) then some ⟨e - 1, by omega⟩ else none :=
  rfl

/-- **The order right, left of the links at every site of the open chain**, the order
`h, v, h', v'` of the source without the vertical links; at the ends the missing link is left
out. Source: arXiv:1805.05347, `Ulocdef` and `VVdef` (lines 222–236), Fig. 2a, and line 457. -/
def chainOrder (L : ℕ) : LinkOrder (chain L) where
  links x := [chainRight x, chainLeft x].reduceOption
  mem_links_iff x e := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨e, he⟩ := e
    simp only [chainRight, chainLeft]
    split_ifs <;> simp [List.reduceOption, Fin.ext_iff, iff_def] <;> omega
  nodup_links x := by
    obtain ⟨x, hx⟩ := x
    simp only [chainRight, chainLeft]
    split_ifs <;> simp [List.reduceOption]
    omega
  src_ne_dst := chain_src_ne_dst

theorem chainOrder_links (x : Fin (L + 1)) :
    (chainOrder L).links x = [chainRight x, chainLeft x].reduceOption :=
  rfl

/-- **The sign factor of a link of the chain**: `ξ_e = P_{e-1}`, the link to the left of `e`,
and `ξ_0 = 1`. Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`, lines 244–255. -/
theorem chainOrder_xiLinks (e : Fin L) :
    (chainOrder L).xiLinks e = [chainLeft e.castSucc].reduceOption := by
  have hx : (chainOrder L).links e.castSucc = [] ++ e :: [chainLeft e.castSucc].reduceOption := by
    rw [chainOrder_links, chainRight_castSucc, List.reduceOption_cons_of_some]
    rfl
  have hy : (chainOrder L).links e.succ = [chainRight e.succ].reduceOption ++ e :: [] := by
    rw [chainOrder_links, chainLeft_succ,
      show ∀ r l : Option (Fin L), [r, l] = [r] ++ [l] from fun _ _ ↦ rfl,
      List.reduceOption_append]
    rfl
  rw [LinkOrder.xiLinks, (chainOrder L).after_eq hx, (chainOrder L).after_eq hy,
    List.append_nil]

/-- The sign factor of a link `e` with `0 < e`: `ξ_e = P_{e-1}`. -/
theorem chainOrder_xiLinks_of_pos {e : Fin L} (he : 0 < (e : ℕ)) :
    (chainOrder L).xiLinks e = [⟨e - 1, by omega⟩] := by
  rw [chainOrder_xiLinks, chainLeft_castSucc, dite_eq_left he]
  rfl

/-- The first link has no sign factor: `ξ_0 = 1`. -/
theorem chainOrder_xiLinks_of_eq_zero {e : Fin L} (he : (e : ℕ) = 0) :
    (chainOrder L).xiLinks e = [] := by
  rw [chainOrder_xiLinks, chainLeft_castSucc, dite_eq_right (by omega)]
  rfl

end Schwinger

namespace SU2Chain

open Schwinger (chain chainOrder chainLeft)
open SU2Lattice (siteNumber)
open FermionElimination

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  (L : ℕ)

/-- **The transformed Hamiltonian of `SU(2)` lattice gauge theory on the open chain.** For an
element `z` with `z² = 1` and `D(z) = -1`, such as `-1 ∈ SU(2)`, the order right, left of the
links and the vacuum projection `Ω` of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω` with
`H̃ = Σ_n (g²/2) J²_n + Σ_n m (-1)^{n+1} n_n
  + Σ_n (-i ε) ξ_n η†_n U_n η_{n+1} + Σ_n (i ε) ξ_n η†_{n+1} U_n† η_n`,
with `ξ_n = P_{n-1}` and `ξ_0 = 1`. Source: arXiv:1805.05347, lines 275–302 and line 457;
arXiv:1505.04441, lines 61–67. -/
theorem globalConj_hamiltonian {z : G} (hDz : D z = -1) (hz : z * z = 1) (ε m g2 : ℂ) :
    (SU2Lattice.eliminationSetup D hD (chain L) (chainOrder L) hz).globalConj
        (physEmb _ _ _ (hamiltonian D hD L ε m g2)) *
        (SU2Lattice.eliminationSetup D hD (chain L) (chainOrder L) hz).vacuum =
      (∑ e : Fin L, physEmb _ _ _ ((system D hD L).linkEmb e ((g2 / 2) • SU2Half.casimirL)) +
        (∑ n : Fin (L + 1), physEmb _ _ _ ((system D hD L).matterEmb n
            ((m * (-1) ^ ((n : ℕ) + 1)) • siteNumber)) +
          (∑ e : Fin L, (ε * -Complex.I) •
              (([chainLeft e.castSucc].reduceOption.map
                  (SU2Lattice.eliminationSetup D hD (chain L) (chainOrder L) hz).P).prod *
                (system D hD L).etaHopping (τ L)
                  (.forward e (.nil ((chain L).dst e)) :
                    (chain L).Path ((chain L).src e) ((chain L).dst e))) +
            ∑ e : Fin L, (ε * Complex.I) •
              (([chainLeft e.castSucc].reduceOption.map
                  (SU2Lattice.eliminationSetup D hD (chain L) (chainOrder L) hz).P).prod *
                (system D hD L).etaHopping (τ L)
                  (.backward e (.nil ((chain L).src e)) :
                    (chain L).Path ((chain L).dst e) ((chain L).src e)))))) *
        (SU2Lattice.eliminationSetup D hD (chain L) (chainOrder L) hz).vacuum := by
  rw [hamiltonian, SU2Lattice.globalConj_hamiltonian D hD (chain L) (chainOrder L) hDz hz]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Schwinger.chainOrder_xiLinks]

end SU2Chain

end LGT

end
