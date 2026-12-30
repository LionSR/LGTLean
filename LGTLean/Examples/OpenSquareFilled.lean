/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SquareFilled
import LGTLean.Gauge.Lattices.HypercubicOpen

/-!
# The plaquettes of the open square fill every closed set of links

On the open `L × L` square with all links between neighbours every closed set of links, modulo two,
is a sum of plaquettes (`LGT.YangMills.MatterSites.isFilledBy_hypercubicOpen`).

The lattice is a part of `LGT.PlanarLinks.squareLinks L`, for which this is
`LGT.YangMills.MatterSites.isFilledBy_squareLinks`, and the two have the same plaquettes. A closed
set of links of a part is closed in the whole lattice, and the restriction to the part maps the
plaquettes to plaquettes (`LGT.YangMills.MatterSites.IsFilledBy.restrict`).
-/

open LGT.PlanarLinks

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

section Restrict

variable {V E P V' E' P' : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  [DecidableEq V'] [DecidableEq E'] [Fintype E'] {Λ : Lattice V E} {Λ' : Lattice V' E'}
  {plaq : P → Σ x : V, Λ.Path x x} {plaq' : P' → Σ x : V', Λ'.Path x x}

/-- **A part of a filled lattice is filled** if the restriction maps every plaquette of the lattice
to a plaquette of the part. -/
theorem IsFilledBy.restrict (hf : IsFilledBy Λ' plaq') {j : V → V'} (hj : Function.Injective j)
    {i : E → E'} (hi : Function.Injective i) (hsrc : ∀ e, Λ'.src (i e) = j (Λ.src e))
    (hdst : ∀ e, Λ'.dst (i e) = j (Λ.dst e))
    (hp : ∀ p', ∃ p, (fun e ↦ pathBits (plaq' p').2 (i e)) = pathBits (plaq p).2) :
    IsFilledBy Λ plaq := by
  intro φ hφ ε ζ hζ
  -- the extension of a set of links of the part
  let ext : (E → Bool) → E' → Bool := fun δ e' ↦ Function.extend i δ (fun _ ↦ false) e'
  have hext (δ : E → Bool) (e : E) : ext δ (i e) = δ e := hi.extend_apply _ _ _
  have hclosed (v' : V') : vertexSign Λ' (ext ζ) v' = 1 := by
    have h1 : vertexSign Λ' (ext ζ) v' = ∏ e, (if j (Λ.src e) = v' then bitSign (ζ e) else 1) *
        if j (Λ.dst e) = v' then bitSign (ζ e) else 1 := by
      refine (Fintype.prod_of_injective i hi _ _ (fun e' he' ↦ ?_) fun e ↦ ?_).symm
      · have h2 : ext ζ e' = false := Function.extend_apply' _ _ _ fun ⟨e, he⟩ ↦ he' ⟨e, he⟩
        simp [h2, bitSign]
      · rw [hext, hsrc, hdst]
    rw [h1]
    by_cases hv : ∃ v, j v = v'
    · obtain ⟨v, rfl⟩ := hv
      simp only [hj.eq_iff]
      exact hζ v
    · have h2 (v : V) : j v ≠ v' := fun h ↦ hv ⟨v, h⟩
      simp [h2]
  have h3 := hf (fun δ ↦ φ fun e ↦ δ (i e)) (fun p' δ ↦ by
    obtain ⟨p, h4⟩ := hp p'
    have h5 : (fun e ↦ addBits δ (pathBits (plaq' p').2) (i e)) =
        addBits (fun e ↦ δ (i e)) (pathBits (plaq p).2) := by
      rw [← h4]
      rfl
    change φ (fun e ↦ addBits δ (pathBits (plaq' p').2) (i e)) = _
    rw [h5, hφ]) (ext ε) (ext ζ) hclosed
  have h6 : (fun e ↦ addBits (ext ε) (ext ζ) (i e)) = addBits ε ζ := funext fun e ↦ by
    simp only [addBits, hext]
  have h7 : (fun e ↦ ext ε (i e)) = ε := funext (hext ε)
  change φ (fun e ↦ addBits (ext ε) (ext ζ) (i e)) = φ fun e ↦ ext ε (i e) at h3
  rwa [h6, h7] at h3

end Restrict

variable {L : ℕ}

/-- **Every closed set of links of the open square with all links between neighbours is a sum of
plaquettes.** -/
theorem isFilledBy_hypercubicOpen :
    IsFilledBy (hypercubicOpen L 2) (hypercubicOpenSquares L 2) := by
  have hi : Function.Injective
      (fun e : HypercubicOpenLink L 2 ↦ (((e.val.1 0, e.val.1 1), e.val.2) : Link L)) := by
    rintro ⟨⟨x, μ⟩, hx⟩ ⟨⟨y, ν⟩, hy⟩ h
    simp only [Prod.mk.injEq] at h
    refine Subtype.ext (Prod.ext (funext fun a ↦ ?_) h.2)
    fin_cases a
    exacts [h.1.1, h.1.2]
  refine IsFilledBy.restrict (isFilledBy_squareLinks (L := L))
    (j := fun x ↦ ((x 0).castSucc, (x 1).castSucc)) (fun x y h ↦ ?_) hi (fun _ ↦ rfl) ?_ ?_
  · simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
    funext a
    fin_cases a
    exacts [h.1, h.2]
  · rintro ⟨⟨x, μ⟩, hx⟩
    fin_cases μ <;> refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
      simp [squareLinks, hypercubicOpenStep]
  · rintro ⟨⟨a, b⟩, ha, hb⟩
    let p : HypercubicOpenPlaquetteIndex L 2 := ⟨(![a, b], ⟨(0, 1), by decide⟩), ha, hb⟩
    refine ⟨⟨p, show (0 : Fin 2) < 1 by decide⟩, ?_⟩
    have h1 (e : HypercubicOpenLink L 2) {e' : Link L}
        (he : e' = (((e.val.1 0, e.val.1 1), e.val.2) : Link L)) (e₁ : HypercubicOpenLink L 2) :
        oneBit e' (((e₁.val.1 0, e₁.val.1 1), e₁.val.2) : Link L) = oneBit e e₁ := by
      rw [he]
      exact decide_eq_decide.2 hi.eq_iff
    funext e₁
    simp only [hypercubicOpenSquares, hypercubicOpenPlaquette, plaquette, pathBits, pathBits_cast,
      addBits]
    rw [h1 p.link₁, h1 p.link₂, h1 p.link₃, h1 p.link₄]
    all_goals simp [p, hypercubicOpenStep, Corner.right, Corner.up]

end MatterSites

end YangMills

end LGT

end
