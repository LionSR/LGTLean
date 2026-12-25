/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDPlanar
import LGTLean.States.PEPS.GappedPlanarGauge
import LGTLean.States.PEPS.SiteApproximation

/-!
# Projected entangled pair states on the links of the square lattice, without a cutoff

The case of `LGTLean/States/PEPS/SiteApproximation.lean` in which the sites are the links of the
`L × L` square lattice, two at every vertex. A state of the links is one of spins with `|s|²` states
on the vertices, for a finite set `s` of states of a link (`LGT.PlanarLinks.blockVector`).

`LGT.LocalCutoff.exists_hasNearbyPEPS`: a gapped ground state `Ω` of a planar Hamiltonian on the
links, with any set of states of a link, is within `3/(2L)` of a unit vector on the states with
heights of at most `⌈log (L + h₀)⌉` that is a multiple of a projected entangled pair state with bond
dimensions at most `A L^c`. **The gap is a hypothesis.** The constants do not depend on the size of
the lattice.

The statements mention no gauge theory.
-/

open ManyBody Matrix LGT.FluxTail LGT.ProductTerms LGT.PlanarLinks LGT.CompactQED
open TNLean.PEPS TNLean.PEPS.Approximation
open scoped lp

noncomputable section

namespace LGT

/-! ### The links of the square lattice -/

namespace PlanarLinks

variable {L : ℕ} {K : Type} [Fintype K]

/-- The states of the two links that begin at a vertex, labelled as in `pairEquiv`. -/
def linkLabel (K : Type) [Fintype K] (v : SquareLatticeVertex L L) :
    ({e : Link L // e.1 = v} → K) ↪ Fin (Fintype.card K ^ 2) where
  toFun c := pairEquiv K fun i ↦ c ⟨(v, i), rfl⟩
  inj' c c' h := by
    funext ⟨⟨w, i⟩, hw⟩
    subst hw
    exact congrFun ((pairEquiv K).injective h) i

/-- The vector on the vertices is `blockVector`. -/
theorem embedVector_linkLabel (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ K)) :
    embedVector (X := fun _ : Link L ↦ K) (linkLabel K) χ = blockVector χ := by
  refine (eq_embedVector _ (fun a ↦ ?_) fun x hx ↦ ?_).symm
  · exact congrArg (WithLp.ofLp χ) ((blockEquiv L K).symm_apply_apply a)
  · exact (hx ⟨(blockEquiv L K).symm x, (blockEquiv L K).apply_symm_apply x⟩).elim

theorem card_links_eq (v : SquareLatticeVertex L L) :
    Fintype.card {e : Link L // e.1 = v} = 2 := by
  rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· = v)) (β := Fin 2))]
  simp

end PlanarLinks

/-! ### The approximation -/

namespace LocalCutoff

/-- **A projected entangled pair state near a state without a cutoff**, on the links of the
`L × L` square lattice: there is a unit vector `χ` with states of a link in the finite set `s`,
within `ε` of `Ω`, that is a multiple of the vector of a projected entangled pair state on the
vertices, with the two outgoing links of a vertex as its physical space and with bond dimensions at
most `A L^c`. -/
abbrev HasNearbyPEPS {κ : Type} {L : ℕ} (s : Finset κ) (A c ε : ℝ)
    (Ω : ConfigL2 (Link L) κ) : Prop :=
  HasNearbySitePEPS (vtx := fun e : Link L ↦ e.1) (linkLabel ↥s) (fun _ _ ↦ True) A c ε Ω

/-- **Projected entangled pair states near a gapped ground state without a cutoff.** For all bounds
`D`, `J`, `N`, `C`, `a` and every `Δ > 0` there are `h₀`, `A` and `c` with the following property.
Let `Ω` be a normalized ground state with a gap `Δ` on all states of a planar Hamiltonian with the
bounds `D` on the links of the `L × L` square lattice, `L ≥ 2`, with any set `κ` of states of a
link. Let every term be a sum of at most `N` products of contractions of the links with
coefficients of at most `J`, and let the number of states with height at most `M` be at most
`C e^(a M)`. Then a unit vector within `3/(2 L)` of `Ω`, on states with heights of at most
`⌈log (L + h₀)⌉`, is a multiple of a projected entangled pair state with bond dimensions at most
`A L^c`.

**The gap `Δ` is a hypothesis.** The constants do not depend on `L`, on `κ` or on the
Hamiltonian. -/
theorem exists_hasNearbyPEPS (D : PlanarBounds) (hR : 1 ≤ D.R) (J : ℝ) (N : ℕ) {Δ : ℝ}
    (hΔ : 0 < Δ) (C : ℝ) (a : ℕ) :
    ∃ (h₀ : ℕ) (A c : ℝ), 0 < A ∧ 0 < c ∧ ∀ {κ : Type} [DecidableEq κ] {P : Type*} [Fintype P]
      {L : ℕ} {T : P → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ} {S : P → Finset (Link L)}
      {f : κ → ℕ} {u : Link L → κ → ℝ} {o : κ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ}, 2 ≤ L →
      IsPlanarHamiltonian D (linkPos (L := L)) T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      (∀ M : ℕ, ((states f M).card : ℝ) ≤ C * Real.exp (a * M)) →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      HasNearbyPEPS (states f (uniformHeight (L + h₀))) A c (3 / (2 * L)) Ω := by
  obtain ⟨h₀, A, c, hA, hc, H⟩ := exists_hasNearbySitePEPS D hR J N hΔ 2 C a
  refine ⟨h₀, A, c, hA, hc, fun {κ _ P _ L T S f u o Ω E₀} hL h hprod hcard hΩ ↦ ?_⟩
  have _ : Nonempty (Link L) := ⟨((⟨0, by omega⟩, ⟨0, by omega⟩), 0)⟩
  exact H hL (fun v ↦ (card_links_eq v).le) h hprod hcard hΩ _ (fun _ _ _ ↦ trivial) _

end LocalCutoff

end LGT

end
