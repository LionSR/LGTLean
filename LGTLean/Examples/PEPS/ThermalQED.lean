/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredQEDStrongCoupling
import LGTLean.Models.Schwinger.StrongCoupling
import LGTLean.States.ThermalState.FluxMatter

/-!
# Thermal states of lattice QED as gauge-invariant tensor networks

Two examples of `LGTLean/States/ThermalState/FluxMatter.lean`, both at every coupling, every mass,
every temperature, and with no assumption on a gap.

**Staggered fermions in `d` dimensions**
(`LGT.StaggeredQED.exists_isMatterNetworkOperator_thermalState`). Kogut–Susskind lattice QED with
staggered fermions on the open hypercubic lattice `{0, …, L - 1}^d`, as in
`LGTLean/Examples/StaggeredQEDStrongCoupling.lean`, with the fluxes `|l_e| ≤ N`, `N ≥ 1`. The
thermal state `P e^{-βH} / Tr (P e^{-βH})` of the states that obey Gauss' law with the staggered
static charges is within `ε` in trace norm of a density matrix on the same states which is, up to
the signs that eliminate the fermions, a tensor network of bond dimension at most
`(C (1 + β) L^d / ε) ^ (C (1 + β))`, with `C` independent of `L`, `β` and `ε`: a projected entangled
pair operator for `d = 2`.

**The Schwinger model** (`LGT.Schwinger.exists_isMatterNetworkOperator_thermalState`). On the open
chain of `L + 1` sites there are no signs, and the density matrix itself is a matrix product
operator with one tensor for every site and the link to its right, of bond dimension at most
`(C (1 + β) (L + 1) / ε) ^ (C (1 + β))`. The masses and hopping amplitudes may depend on the
position. The thermal state is that of the theory with fluxes in a given finite set. Matrix product
operators for thermal states of the Schwinger model are studied numerically by M. C. Bañuls,
K. Cichy, J. I. Cirac, K. Jansen and H. Saito, arXiv:1505.00279.

The Hamiltonians are those of arXiv:1503.02312, lines 450–530 and 1960–2010, and of
arXiv:1305.3765. The theorems are the library's own; for the ideas that they use and for what is not
claimed see `LGTLean/States/ThermalState/FluxMatter.lean`.
-/

open Finset ManyBody Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

open FluxMatter FluxTail

namespace StaggeredQED

/-- **Thermal states of lattice QED with staggered fermions in `d` dimensions are gauge-invariant
tensor networks of polynomial bond dimension, at every coupling, mass and temperature**, for the
fluxes `|l_e| ≤ N` and up to the signs that eliminate the fermions. The constant `C` depends on the
dimension `d`, on `N`, `g` and `M` and on the bound `v` of the hopping amplitudes, but not on the
size `L` of the lattice, on the inverse temperature `β` or on the error `ε`. -/
theorem exists_isMatterNetworkOperator_thermalState (d : ℕ) {N : ℕ} (hN : 0 < N) (g M v : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∀ [LinearOrder (Fin d → Fin L)]
      {t : HypercubicOpenLink L d → ℂ} {r : HypercubicOpenLink L d → ℕ}, (∀ e, ‖t e‖ ≤ v) →
      Function.Injective r → ∀ β : ℝ, 0 ≤ β → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ρ : Matrix (((Fin d → Fin L) → Bool) × (HypercubicOpenLink L d → Icc (-(N : ℤ)) N))
          (((Fin d → Fin L) → Bool) × (HypercubicOpenLink L d → Icc (-(N : ℤ)) N)) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        gaussProjection (hypercubicOpen L d) vacuum (Icc (-(N : ℤ)) N) * ρ = ρ ∧
        ρ * gaussProjection (hypercubicOpen L d) vacuum (Icc (-(N : ℤ)) N) = ρ ∧
        rectangularTraceNorm (ρ - thermalState (hypercubicOpen L d) hypercubicOpenSquare g
          (mass M) t vacuum (Icc (-(N : ℤ)) N) β) ≤ ε ∧
        IsMatterNetworkOperator (hypercubicOpen L d)
          ((C * (1 + β) * (L : ℝ) ^ d / ε) ^ (C * (1 + β)))
          (Matrix.of fun c c' ↦ fluxSign (hypercubicOpen L d) r (lift c.2) * ρ c c' *
            fluxSign (hypercubicOpen L d) r (lift c'.2)) := by
  have : Fact ((0 : ℤ) ∈ Icc (-(N : ℤ)) N) := ⟨mem_Icc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨C, hC, h⟩ := exists_isMatterNetworkOperator_hypercubicOpen d (Icc (-(N : ℤ)) N)
    (mem_Icc.2 ⟨by omega, by omega⟩) g (abs_nonneg M) v
  refine ⟨C, hC, fun L hL _ t r ht hr ↦ h L hL (fun x ↦ ?_) ht hr⟩
  rw [mass]
  split_ifs
  exacts [(abs_neg M).le, le_rfl]

end StaggeredQED

namespace Schwinger

/-- **Thermal states of the lattice Schwinger model are gauge-invariant matrix product operators of
polynomial bond dimension, at every coupling and temperature.** Let the fluxes have the values `R`,
a finite set that contains zero and one, and let `μ ≥ 0` and `κ ≥ 0` be bounds of the masses and of
the hopping amplitudes. There is a constant `C` such that for every length `L` of the open chain,
for all such masses and hopping amplitudes, for all static charges `s_v ∈ {0, 1}`, for every inverse
temperature `β ≥ 0` and every `0 < ε ≤ 1` there is a density matrix that is supported on the states
that obey Gauss' law `n_v = x_v - x_{v-1} + s_v`, is within `ε` in trace norm of the thermal state
of the gauge theory, and is a tensor network on the chain of bond dimension at most
`(C (1 + β) (L + 1) / ε) ^ (C (1 + β))`. -/
theorem exists_isMatterNetworkOperator_thermalState (R : Finset ℤ) [Fact ((0 : ℤ) ∈ R)]
    (h1R : (1 : ℤ) ∈ R) (g : ℝ) {μ κ : ℝ} (hμ0 : 0 ≤ μ) (hκ0 : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (m : Fin (L + 1) → ℝ) (t : Fin L → ℂ) (s : Fin (L + 1) → Bool),
      (∀ v, |m v| ≤ μ) → (∀ l, ‖t l‖ ≤ κ) → ∀ β : ℝ, 0 ≤ β → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ρ : Matrix ((Fin (L + 1) → Bool) × (Fin L → R)) ((Fin (L + 1) → Bool) × (Fin L → R)) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        gaussProjection (chain L) s R * ρ = ρ ∧ ρ * gaussProjection (chain L) s R = ρ ∧
        rectangularTraceNorm
          (ρ - thermalState (chain L) (fun p : Empty ↦ p.elim) g m t s R β) ≤ ε ∧
        IsMatterNetworkOperator (chain L)
          ((C * (1 + β) * (L + 1) / ε) ^ (C * (1 + β))) ρ := by
  refine ⟨thermalFluxConst R g μ κ 2 0 0, thermalFluxConst_pos _ _ hμ0 hκ0 _ _ _,
    fun L m t s hμ hκ β hβ ε hε hε1 ↦ ?_⟩
  have hz (v : Fin (L + 1)) : #(FluxMatter.star (chain L) v) ≤ 2 := by
    rw [FluxMatter.star, filter_or]
    refine (card_union_le _ _).trans (add_le_add (b := 1) (d := 1) ?_ ?_)
    · exact card_le_one.2 fun e he e' he' ↦ Fin.castSucc_injective L
        ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm)
    · exact card_le_one.2 fun e he e' he' ↦ Fin.succ_injective L
        ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm)
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6⟩ := exists_isMatterNetworkOperator_of_isFluxSign (g := g)
    (m := m) (t := t) h1R chain_src_ne_dst (isFluxSign_chain (occNum s))
    (fun _ ↦ empty_subset _) hκ0 (fun p ↦ p.elim) hκ hμ0 hμ hz (q := 0) (fun x ↦ by simp) (b := 0)
    (fun p ↦ p.elim) hβ hε hε1
  refine ⟨ρ, h1, h2, h3, h4, h5, ?_⟩
  have h7 : (Matrix.of fun c c' ↦ 1 * ρ c c' * (starRingEnd ℂ) 1) = ρ := by
    ext c c'
    simp
  rw [h7] at h6
  simpa using h6

end Schwinger

end LGT
