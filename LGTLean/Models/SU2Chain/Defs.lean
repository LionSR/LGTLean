/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorSystem
import LGTLean.Models.Schwinger.Defs
import LGTLean.Realization.SU2Fermion

/-!
# The `SU(2)` lattice gauge theory on an open chain, links truncated at `j ≤ ½`

The model of Kühn, Zohar, Cirac and Bañuls: two-colour staggered fermions on the sites of an
open chain, and on every link the `SU(2)` link truncated to the representations `j = 0, ½`
(five states, `LGT.SU2Half`). The Hamiltonian is
`H = ε Σ_n (ψ†_n U_n ψ_{n+1} + h.c.) + m Σ_n (-1)^n ψ†_n ψ_n + (g²/2) Σ_n J²_n`,
with the global fermions given by Jordan–Wigner strings of the site parities
(`LGT.GaugeSystem.jwCreation`).

This file proves:

* the Hamiltonian is gauge invariant, for every representation `D` with values of determinant
  one; in particular every first-order Taylor step `1 - i H Δt` is;
* the strong-coupling vacuum `|φ_SC⟩`, with the odd sites filled by two fermions, the even sites
  empty and no flux on the links, is invariant under every gauge transformation (the Gauss law
  with no static charges), and it is an eigenvector of the electric and mass terms with
  eigenvalue `-2m · #{odd sites}`.

Here the sites are numbered from `0`; the source numbers them from `1`, so its odd sites are the
even ones here and its mass term has the opposite sign of `(-1)^n`. The statements are
written with the source's staggering `(-1)^{n+1}`, so that the filled sites are those with
`(-1)^{n+1} = -1`.

Source: Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines 61–95 (`KogutSusskindHamiltonian`,
the Gauss law, the strong-coupling vacuum and the string operator).

## Main definitions

* `LGT.SU2Chain.system` — the gauge system.
* `LGT.SU2Chain.hamiltonian` — the Hamiltonian.
* `LGT.SU2Chain.vacuum` — the strong-coupling vacuum.

## Main results

* `LGT.SU2Chain.commute_gauge_hamiltonian` — gauge invariance.
* `LGT.SU2Chain.gauge_vacuum` — the vacuum satisfies the Gauss law.
* `LGT.SU2Chain.H0_vacuum` — the vacuum is an eigenvector of the electric and mass terms.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace SU2Chain

open Schwinger (chain)

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  (L : ℕ)

/-- The state space: a two-colour fermion site at every vertex and a truncated link at every
link. -/
abbrev StateSpace : Type :=
  (⨂[ℂ] _ : Fin (L + 1), SU2Fermion.Site) ⊗[ℂ] (⨂[ℂ] _ : Fin L, SU2Half.Space)

/-- The gauge system of the model. -/
def system :
    GaugeSystem (chain L) D (fun _ ↦ Module.End ℂ SU2Half.Space)
      (fun _ ↦ Module.End ℂ SU2Fermion.Site) (Module.End ℂ (StateSpace L)) :=
  GaugeSystem.tensor (chain L) (fun _ ↦ SU2Half.gaugeLink D hD) (fun _ ↦ SU2Fermion.matter D)

/-- The string elements: the parity of every site. -/
def τ : Fin (L + 1) → Module.End ℂ SU2Fermion.Site :=
  fun _ ↦ SU2Fermion.parity

/-- The fermion number of a site, `n = n_r + n_g`: `0`, `1` and `2` on the three sectors. -/
def siteNumber : Module.End ℂ SU2Fermion.Site where
  toFun p := (0, p.2.1, 2 * p.2.2)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' z p := by ext <;> simp; ring

theorem siteNumber_eq : siteNumber = ∑ a, SU2Fermion.number a := by
  refine LinearMap.ext fun p ↦ ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext i) <;> (try fin_cases i) <;>
    simp [siteNumber, SU2Fermion.number, SU2Half.ε, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  ring

theorem siteNumber_mem_invariants : siteNumber ∈ (SU2Fermion.matter D).invariants := by
  refine (Matter.mem_invariants_iff _).mpr fun g ↦ ?_
  refine LinearMap.ext fun p ↦ ?_
  change SU2Fermion.secondQ (D g) (siteNumber p) = siteNumber (SU2Fermion.secondQ (D g) p)
  ext <;> simp [siteNumber]; ring

include hD in
theorem casimir_mem_invariants : SU2Half.casimirL ∈ (SU2Half.gaugeLink D hD).invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
    refine LinearMap.ext fun p ↦ ?_ <;>
    simp only [Module.End.mul_apply, SU2Half.casimirL_apply] <;>
    ext <;> simp [SU2Half.gaugeLink]

/-- The Hamiltonian of the model: hopping `ε` in both directions along every link, the staggered
mass `m (-1)^{n+1} ψ†_n ψ_n` and the electric energy `(g²/2) J²` on every link.
Source: arXiv:1505.04441, `KogutSusskindHamiltonian`, lines 61–67. -/
def hamiltonian (ε m g2 : ℂ) : Module.End ℂ (StateSpace L) :=
  ∑ e : Fin L, ε • ((system D hD L).fermionHopping (τ L)
      (.forward e (.nil ((chain L).dst e)) : (chain L).Path ((chain L).src e) ((chain L).dst e)) +
    (system D hD L).fermionHopping (τ L)
      (.backward e (.nil ((chain L).src e)) : (chain L).Path ((chain L).dst e) ((chain L).src e))) +
  ∑ n : Fin (L + 1), (m * (-1) ^ ((n : ℕ) + 1)) • (system D hD L).matterEmb n siteNumber +
  ∑ e : Fin L, (g2 / 2) • (system D hD L).linkEmb e SU2Half.casimirL

/-- **The Hamiltonian is gauge invariant.** Source: arXiv:1505.04441, lines 68–72. -/
theorem commute_gauge_hamiltonian (ε m g2 : ℂ) (g : Fin (L + 1) → G) :
    Commute ((system D hD L).gauge g : Module.End ℂ (StateSpace L))
      (hamiltonian D hD L ε m g2) := by
  apply commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
  have hτ : ∀ v, τ L v ∈ ((system D hD L).matter v).invariants := fun _ ↦
    SU2Fermion.parity_mem_invariants D
  simp only [hamiltonian, map_add, map_sum, map_smul,
    (system D hD L).conj_gauge_fermionHopping hτ,
    (system D hD L).conj_gauge_matterEmb_of_mem_invariants g _ (siteNumber_mem_invariants D),
    (system D hD L).conj_gauge_linkEmb_of_mem_invariants g _ (casimir_mem_invariants D hD)]

/-! ### The strong-coupling vacuum -/

/-- The empty site. -/
def empty : SU2Fermion.Site :=
  (1, 0, 0)

/-- The site filled with two fermions. -/
def full : SU2Fermion.Site :=
  (0, 0, 1)

/-- The strong-coupling vacuum `|φ_SC⟩`: the sites with `(-1)^{n+1} = -1` filled, the others
empty, and no flux. Source: arXiv:1505.04441, lines 74–78. -/
def vacuum : StateSpace L :=
  PiTensorProduct.tprod ℂ (fun n : Fin (L + 1) ↦ if (n : ℕ) % 2 = 0 then full else empty) ⊗ₜ[ℂ]
    PiTensorProduct.tprod ℂ (fun _ : Fin L ↦ SU2Half.vacuum)

/-- **The vacuum satisfies the Gauss law**: it is invariant under every gauge transformation. The
filled sites are invariant because `det D(g) = 1`. Source: arXiv:1505.04441, line 76. -/
theorem gauge_vacuum (g : Fin (L + 1) → G) :
    ((system D hD L).gauge g : Module.End ℂ (StateSpace L)) (vacuum L) = vacuum L := by
  rw [system, vacuum, GaugeSystem.tensor_gauge_tprod]
  congr 2
  · funext n
    change SU2Fermion.secondQ (D (g n)) _ = _
    split_ifs <;> ext <;> simp [full, empty, hD]
  · funext e
    simp only [GaugeLink.leftRight_apply, Units.val_mul]
    change SU2Half.leftHom D _ (SU2Half.rightHom D _ SU2Half.vacuum) = SU2Half.vacuum
    ext <;> simp [SU2Half.vacuum]

/-- **The vacuum is an eigenvector of the electric and mass terms**, with eigenvalue
`-2m · #{n | n even}`: the filled sites contribute `2 m (-1)^{n+1} = -2m` each, the empty sites
and the links nothing. -/
theorem H0_vacuum (m g2 : ℂ) :
    ((∑ n : Fin (L + 1), (m * (-1) ^ ((n : ℕ) + 1)) • (system D hD L).matterEmb n siteNumber) +
      ∑ e : Fin L, (g2 / 2) • (system D hD L).linkEmb e SU2Half.casimirL) (vacuum L) =
      (-2 * m * ((Finset.univ.filter fun n : Fin (L + 1) ↦ (n : ℕ) % 2 = 0).card : ℂ)) •
        vacuum L := by
  have hm : ∀ n : Fin (L + 1), (system D hD L).matterEmb n siteNumber (vacuum L) =
      (if (n : ℕ) % 2 = 0 then (2 : ℂ) else 0) • vacuum L := by
    intro n
    refine GaugeSystem.tensor_matterEmb_tprod_of_eq_smul _ _ _ n _ _ _ ?_
    split_ifs <;> ext <;> simp [siteNumber, full, empty]
  have he : ∀ e : Fin L, (system D hD L).linkEmb e SU2Half.casimirL (vacuum L) = 0 := by
    intro e
    rw [show (0 : StateSpace L) = (0 : ℂ) • vacuum L from (zero_smul _ _).symm]
    refine GaugeSystem.tensor_linkEmb_tprod_of_eq_smul _ _ _ e _ _ _ ?_
    rw [SU2Half.casimirL_vacuum, zero_smul]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hm, he, smul_zero,
    Finset.sum_const_zero, add_zero, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with h
  · have : (-1 : ℂ) ^ ((n : ℕ) + 1) = -1 := by
      rw [pow_succ, Even.neg_one_pow (Nat.even_iff.mpr h)]
      ring
    rw [this]
    push_cast
    ring
  · simp

end SU2Chain

end LGT

end
