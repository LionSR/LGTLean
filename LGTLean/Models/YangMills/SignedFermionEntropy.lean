/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.EvenReordering
import LGTLean.Models.YangMills.FermionEntropy
import LGTLean.Reduction.ProductVacuum.FermionOperatorEntropy

/-!
# The entropy of a region with fermions and the net of the even operators

`LGT.YangMills.MatterSites.fermionEntropy_eq_signedEntropy`: the entropy of a region `A` of a
lattice gauge theory with fermions, defined by a change to an order in which the vertices of `A`
come first, is the entropy with the exchange sign of `LGT.ProductVacuum.signedEntropy` for the
links and vertices that are not in `A`. So the bounds for the entropy after a local even operator
of `LGTLean/Reduction/ProductVacuum/FermionOperatorEntropy.lean` hold for it.
-/

open ManyBody LGT.BoxEntropy LGT.ProductVacuum
open scoped lp ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {κ m V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {q : V → m → ℂ}

/-- **The entropy of a region with fermions is the entropy with the exchange sign.** -/
theorem fermionEntropy_eq_signedEntropy (Λ : Lattice V E) (hq : ∀ v ν, q v ν * q v ν = 1) (μ₀ : m)
    (r : V ↪ ℕ) (Ψ : ConfigL2 (E ⊕ V) (κ × m)) (A : Finset V) :
    fermionEntropy Λ q r Ψ A =
      signedEntropy (vertexParity (E := E) (κ := κ) q μ₀) (rankRel E r) Ψ (regionSites Λ A)ᶜ := by
  classical
  set S := regionSites Λ A with hS
  set P := vertexParity (E := E) (κ := κ) q μ₀ with hP
  obtain ⟨c, g, hc, hg⟩ := exists_orderValue_eq_sign (E := E) (κ := κ) hq μ₀ r (firstRank r A)
  let t (e e' : E ⊕ V) (x : E ⊕ V → κ × m) : ZMod 2 :=
    if rankRel E r e' e ∧ rankRel E (firstRank r A) e e' then P e (x e) * P e' (x e') else 0
  let a (B : Finset (E ⊕ V)) (x : E ⊕ V → κ × m) : ZMod 2 :=
    ∑ e ∈ B, ∑ e' ∈ B, t e e' x + ∑ e ∈ B, g e (x e)
  have ha : ∀ B, ∀ x x' : E ⊕ V → κ × m, (∀ e ∈ B, x e = x' e) → a B x = a B x' :=
    fun B x x' h ↦ congrArg₂ (· + ·) (Finset.sum_congr rfl fun e he ↦
      Finset.sum_congr rfl fun e' he' ↦ by simp only [t, h e he, h e' he'])
        (Finset.sum_congr rfl fun e he ↦ by rw [h e he])
  -- the pairs across the cut are those with a site outside before a site inside
  have h1 : ∀ x, ∑ e ∈ S, ∑ e' ∈ Sᶜ, t e e' x = cutExponent P (rankRel E r) Sᶜ x := fun x ↦ by
    rw [cutExponent, compl_compl, pairExponent]
    refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun e' he' ↦ ?_
    have he'S := Finset.mem_compl.1 he'
    rcases e with e | v
    · simp [t, P, vertexParity]
    rcases e' with e' | w
    · simp [t, P, vertexParity]
    have h2 : rankRel E (firstRank r A) (.inr v) (.inr w) :=
      firstRank_lt r A v (inr_mem_regionSites.1 he) w fun h ↦ he'S (inr_mem_regionSites.2 h)
    simp only [t, h2, and_true]
  have h2 : ∀ x, ∑ e ∈ Sᶜ, ∑ e' ∈ S, t e e' x = 0 := fun x ↦ by
    refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun e' he' ↦ ?_
    have heS := Finset.mem_compl.1 he
    rcases e with e | v
    · simp [t, P, vertexParity]
    rcases e' with e' | w
    · simp [t, P, vertexParity]
    have h3 : firstRank r A w < firstRank r A v :=
      firstRank_lt r A w (inr_mem_regionSites.1 he') v fun h ↦ heS (inr_mem_regionSites.2 h)
    refine ite_eq_right fun h4 ↦ ?_
    exact lt_asymm h3 h4.2
  have h3 : ∀ x, reorderExponent P (rankRel E r) (rankRel E (firstRank r A)) x + ∑ e, g e (x e) =
      a S x + a Sᶜ x + cutExponent P (rankRel E r) Sᶜ x := fun x ↦ by
    have h4 : reorderExponent P (rankRel E r) (rankRel E (firstRank r A)) x =
        ∑ e, ∑ e', t e e' x := rfl
    rw [h4, ← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S fun e ↦ g e (x e)]
    simp only [← Finset.sum_add_sum_compl S fun e' ↦ t _ e' x]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
    simp only [a]
    ring
  have hc1 : ‖c‖ = 1 := by
    have h4 := congrArg norm hc
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg c]
  rw [signedEntropy_eq, configEntropy_compl]
  refine configEntropy_eq_of_phases (u := fun k ↦ c * paritySign (a S k)) (w := fun k ↦
      paritySign (a Sᶜ k))
    (fun k ↦ by rw [norm_mul, hc1, norm_paritySign, one_mul]) (fun k ↦ norm_paritySign _)
    (fun k k' h ↦ by rw [ha S k k' h])
    (fun k k' h ↦ by rw [ha Sᶜ k k' fun e he ↦ h e (Finset.mem_compl.1 he)]) fun k ↦ ?_
  rw [hg, h3, paritySign_add, paritySign_add, signOp_apply]
  ring

end MatterSites

end YangMills

end LGT

end
