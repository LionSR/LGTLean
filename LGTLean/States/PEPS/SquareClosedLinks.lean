/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.StrongCouplingPEPS
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The closed sets of links of the square are sums of plaquettes

A set of links of the square lattice, a function `ζ` with values in a field `𝔽`, is closed if the
sum of `ζ` over the links that end at a vertex is that over the links that begin there, at every
vertex. On the square every closed `ζ` is a combination of the boundaries of the plaquettes
(`LGT.PlanarLinks.mem_span_plaquetteVector`).

*Proof.* Consider the space of the functions of the links modulo the boundaries of the plaquettes,
and in it the class `g_e` of the link `e`. The sum of `g` around every plaquette vanishes, so `g` is
the difference of a function `K` of the vertices (`LGT.PlanarLinks.exists_potential`), and
`Σ_e ζ_e g_e = Σ_e ζ_e (K(dst e) - K(src e)) = 0` for a closed `ζ`.

The file mentions no gauge theory and belongs in QICLean, with `LGT.PlanarLinks`.
-/

noncomputable section

namespace LGT

namespace PlanarLinks

open Finset ManyBody TNLean.PEPS.Approximation TNLean.PEPS

variable {L : ℕ}

/-- **A flat function of the links of the square is a difference of a function of the vertices.** -/
theorem exists_potential {A : Type*} [AddCommGroup A] (g : Link L → A)
    (hg : ∀ p : Corner L, g (p.val, 0) + g (p.right, 1) = g (p.val, 1) + g (p.up, 0)) :
    ∃ K : Fin (L + 1) × Fin (L + 1) → A,
      ∀ e, K ((squareLinks L).dst e) = K ((squareLinks L).src e) + g e := by
  -- the functions on all pairs of natural numbers
  let u : Fin 2 → ℕ → ℕ → A := fun a i j ↦ if h : i < L ∧ j < L then
    g ((⟨i, h.1⟩, ⟨j, h.2⟩), a) else 0
  have hu : ∀ (v : SquareLatticeVertex L L) a, u a v.1 v.2 = g (v, a) := fun v a ↦
    dite_eq_left ⟨v.1.isLt, v.2.isLt⟩
  have hflat : ∀ i j, i + 1 < L → j + 1 < L →
      u 0 i j + u 1 (i + 1) j = u 1 i j + u 0 i (j + 1) := fun i j hi hj ↦ by
    have h1 := hg ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hi, hj⟩
    rw [← hu, ← hu, ← hu, ← hu] at h1
    exact h1
  let K₀ : ℕ → ℕ → A := fun i j ↦ ∑ i' ∈ range i, u 0 i' 0 + ∑ j' ∈ range j, u 1 i j'
  have hv : ∀ i j, K₀ i (j + 1) = K₀ i j + u 1 i j := fun i j ↦ by
    simp only [K₀, sum_range_succ, add_assoc]
  have hh : ∀ i, i + 1 < L → ∀ j, j < L → K₀ (i + 1) j = K₀ i j + u 0 i j := fun i hi j ↦ by
    induction j with
    | zero => intro _; simp only [K₀, sum_range_succ, range_zero, sum_empty, add_zero]
    | succ j ih =>
      intro hj
      rw [hv, hv, ih (by omega)]
      exact (add_assoc _ _ _).trans ((congrArg _ (hflat i j hi hj)).trans (add_assoc _ _ _).symm)
  refine ⟨fun x ↦ if (x.1 : ℕ) = L then K₀ (L - 1) x.2 + u 0 (L - 1) x.2 else K₀ x.1 x.2,
    fun ⟨v, a⟩ ↦ ?_⟩
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  have hs : (if (((squareLinks L).src (v, a)).1 : ℕ) = L then
      K₀ (L - 1) ((squareLinks L).src (v, a)).2 + u 0 (L - 1) ((squareLinks L).src (v, a)).2 else
        K₀ ((squareLinks L).src (v, a)).1 ((squareLinks L).src (v, a)).2) = K₀ v.1 v.2 :=
    ite_eq_right h1.ne
  dsimp only
  rw [hs, ← hu]
  fin_cases a
  · change (if (((squareLinks L).dst (v, 0)).1 : ℕ) = L then _ else _) = _
    rw [squareLinks_dst_zero]
    simp only [Fin.val_succ]
    by_cases h3 : (v.1 : ℕ) + 1 = L
    · rw [ite_eq_left h3, show L - 1 = v.1 by omega]
      rfl
    · rw [ite_eq_right h3]
      exact hh v.1 (by omega) v.2 h2
  · change (if (((squareLinks L).dst (v, 1)).1 : ℕ) = L then _ else _) = _
    rw [squareLinks_dst_one]
    simp only [Fin.val_castSucc]
    rw [ite_eq_right h1.ne]
    exact hv _ _

variable (𝔽 : Type*) [Field 𝔽]

/-- The boundary of a plaquette as a function of the links. -/
def plaquetteVector (p : Corner L) : Link L → 𝔽 :=
  Pi.single (p.val, 0) 1 + Pi.single (p.right, 1) 1 - Pi.single (p.val, 1) 1 - Pi.single (p.up, 0) 1

variable {𝔽}

/-- **The closed functions of the links of the square are combinations of boundaries of
plaquettes.** -/
theorem mem_span_plaquetteVector {ζ : Link L → 𝔽}
    (hζ : ∀ x, ∑ e, (if (squareLinks L).dst e = x then ζ e else 0) =
      ∑ e, if (squareLinks L).src e = x then ζ e else 0) :
    ζ ∈ Submodule.span 𝔽 (Set.range (plaquetteVector (L := L) 𝔽)) := by
  classical
  set S := Submodule.span 𝔽 (Set.range (plaquetteVector (L := L) 𝔽)) with hS
  obtain ⟨K, hK⟩ := exists_potential (fun e ↦ S.mkQ (Pi.single e 1)) fun p ↦ by
    rw [← map_add, ← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h1 : plaquetteVector 𝔽 p ∈ S := Submodule.subset_span ⟨p, rfl⟩
    rwa [plaquetteVector, sub_sub] at h1
  have h1 : ζ = ∑ e, ζ e • (Pi.single e 1 : Link L → 𝔽) := by
    funext e
    simp [Finset.sum_apply, Pi.single_apply]
  have key : ∀ f : Link L → Fin (L + 1) × Fin (L + 1), ∑ e, ζ e • K (f e) =
      ∑ x, (∑ e, if f e = x then ζ e else 0) • K x := fun f ↦ by
    simp only [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, h1, map_sum]
  simp only [map_smul]
  have h2 : ∀ e, S.mkQ (Pi.single e 1) = K ((squareLinks L).dst e) - K ((squareLinks L).src e) :=
    fun e ↦ by rw [hK]; abel
  simp only [h2, smul_sub, Finset.sum_sub_distrib, key]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hζ]

end PlanarLinks

end LGT

end
