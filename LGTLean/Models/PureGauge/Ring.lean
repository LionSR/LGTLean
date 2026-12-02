/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauge
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Pure gauge theory on a ring

On a ring of `N + 1` sites, with the link `i` going from the site `i` to the site `i + 1` and the
last link closing the ring, a configuration of group elements on the links has a holonomy, the
ordered product around the ring. Two configurations are related by a gauge transformation exactly
when their holonomies are conjugate. With the link spaces in the group-element basis, a state is
therefore gauge invariant exactly when its wave function depends only on the conjugacy class of
the holonomy: the gauge-invariant states of a pure gauge theory on a ring are the class functions
of the holonomy, for every group.

Source: Zohar and Burrello, arXiv:1409.3085v2, line 397: the trace of the plaquette product is
gauge invariant, its eigenvalues corresponding to conjugacy classes; and lines 593–601, where the
gauge transformation acts on the plaquette holonomy by conjugation.

## Main definitions

* `LGT.Ring.ring` — the ring of `N + 1` sites.
* `LGT.Ring.holonomy` — the holonomy of a configuration around the ring.

## Main results

* `LGT.Ring.holonomy_gaugeAct` — a gauge transformation conjugates the holonomy.
* `LGT.Ring.exists_gaugeAct_eq_iff` — two configurations are gauge equivalent exactly when their
  holonomies are conjugate.
* `LGT.Ring.gauge_invariant_iff` — **a state is gauge invariant exactly when its wave function is
  a class function of the holonomy**.
-/

noncomputable section

open Fin.NatCast

namespace LGT

namespace Ring

variable {G : Type*} [Group G]

/-- Telescoping of a product of conjugated factors. -/
theorem prod_ofFn_telescope (a b : ℕ → G) : ∀ n : ℕ,
    (List.ofFn fun i : Fin n ↦ a i * b i * (a (i + 1))⁻¹).prod =
      a 0 * (List.ofFn fun i : Fin n ↦ b i).prod * (a n)⁻¹
  | 0 => by simp
  | n + 1 => by
    rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_ofFn_telescope a b n]
    group

/-- The ring of `N + 1` sites: the link `i` goes from the site `i` to the site `i + 1`, and the
last link from the last site to the first. -/
abbrev ring (N : ℕ) : Lattice (Fin (N + 1)) (Fin (N + 1)) where
  src := id
  dst := (· + 1)

variable {N : ℕ}

/-- The holonomy of a configuration of group elements around the ring, starting at the site
`0`: the ordered product of the group elements on the links. -/
def holonomy (g : Fin (N + 1) → G) : G :=
  (List.ofFn g).prod

theorem holonomy_eq (g : Fin (N + 1) → G) :
    holonomy g = (List.ofFn fun i : Fin (N + 1) ↦ g ((i : ℕ) : Fin (N + 1))).prod := by
  simp [holonomy]

theorem natCast_add_one (i : ℕ) : ((i : Fin (N + 1)) + 1) = ((i + 1 : ℕ) : Fin (N + 1)) := by
  simp

/-- **A gauge transformation conjugates the holonomy** by its value at the site `0`. -/
theorem holonomy_gaugeAct (k g : Fin (N + 1) → G) :
    holonomy (GroupElement.gaugeAct (Λ := ring N) k g) = k 0 * holonomy g * (k 0)⁻¹ := by
  have h := prod_ofFn_telescope (fun i : ℕ ↦ k i) (fun i : ℕ ↦ g i) (N + 1)
  simp only [Nat.cast_zero] at h
  have hlast : ((N + 1 : ℕ) : Fin (N + 1)) = 0 := by simp
  rw [hlast, ← holonomy_eq] at h
  rw [holonomy_eq, ← h]
  congr 1
  refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
  simp only [GroupElement.gaugeAct, id, natCast_add_one]

/-- The gauge transformation built from a conjugating element `c` and two configurations, link by
link along the ring. -/
def gaugeBuild (c : G) (g g' : Fin (N + 1) → G) : ℕ → G
  | 0 => c
  | i + 1 => (g' i)⁻¹ * gaugeBuild c g g' i * g i

theorem gaugeBuild_step (c : G) (g g' : Fin (N + 1) → G) (i : ℕ) :
    gaugeBuild c g g' i * g i * (gaugeBuild c g g' (i + 1))⁻¹ = g' i := by
  simp only [gaugeBuild]
  group

/-- **Two configurations on a ring are gauge equivalent exactly when their holonomies are
conjugate.** -/
theorem exists_gaugeAct_eq_iff (g g' : Fin (N + 1) → G) :
    (∃ k, GroupElement.gaugeAct (Λ := ring N) k g = g') ↔ IsConj (holonomy g) (holonomy g') := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [holonomy_gaugeAct]
    exact isConj_iff.mpr ⟨k 0, rfl⟩
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    set kk := gaugeBuild c g g'
    have htel := prod_ofFn_telescope kk (fun i : ℕ ↦ g i) (N + 1)
    have hlast : ((N + 1 : ℕ) : Fin (N + 1)) = 0 := by simp
    have hfac : (List.ofFn fun i : Fin (N + 1) ↦
        kk i * g ((i : ℕ) : Fin (N + 1)) * (kk (i + 1))⁻¹) =
        List.ofFn fun i : Fin (N + 1) ↦ g' ((i : ℕ) : Fin (N + 1)) :=
      List.ofFn_inj.mpr (funext fun i ↦ gaugeBuild_step c g g' i)
    rw [hfac, ← holonomy_eq, ← holonomy_eq] at htel
    have hkk0 : kk 0 = c := rfl
    have hend : kk (N + 1) = c := by
      rw [hkk0, ← hc] at htel
      have := congrArg (fun x ↦ x⁻¹ * c * holonomy g) htel
      simpa [mul_assoc] using this.symm
    refine ⟨fun v ↦ kk v, funext fun e ↦ ?_⟩
    simp only [GroupElement.gaugeAct, id]
    by_cases he : (e : ℕ) = N
    · have h0 : e + 1 = 0 := by
        rw [show e = Fin.last N from Fin.ext he, Fin.last_add_one]
      rw [h0, Fin.val_zero, hkk0, ← hend]
      have hN : kk (N + 1) = kk ((e : ℕ) + 1) := by rw [he]
      rw [hN]
      have := gaugeBuild_step c g g' e
      simpa using this
    · have hs : ((e + 1 : Fin (N + 1)) : ℕ) = (e : ℕ) + 1 := by
        rw [Fin.val_add_one]
        simp [Fin.ext_iff, he]
      rw [hs]
      have := gaugeBuild_step c g g' e
      simpa using this

variable {𝕜 : Type*} [CommRing 𝕜] {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n 𝕜)

open scoped TensorProduct

/-- **The gauge-invariant states of a pure gauge theory on a ring are the class functions of the
holonomy.** With the links in the group-element basis, a state is invariant under every gauge
transformation exactly when its wave function takes the same value on configurations whose
holonomies are conjugate. Source: arXiv:1409.3085v2, lines 397 and 593–601. -/
theorem gauge_invariant_iff
    (ψ : (⨂[𝕜] _ : Fin (N + 1), (Unit →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : Fin (N + 1), (G →₀ 𝕜))) :
    (∀ k : Fin (N + 1) → G,
        ((GroupElement.pureSystem (𝕜 := 𝕜) D (ring N)).gauge k : Module.End 𝕜 _) ψ = ψ) ↔
      ∀ (m : Fin (N + 1) → Unit) (g g' : Fin (N + 1) → G), IsConj (holonomy g) (holonomy g') →
        (tensorBasisBasis 𝕜 (fun _ ↦ Unit) (fun _ ↦ G)).repr ψ (m, g') =
          (tensorBasisBasis 𝕜 (fun _ ↦ Unit) (fun _ ↦ G)).repr ψ (m, g) := by
  rw [GroupElement.gauge_invariant_iff]
  constructor
  · intro h m g g' hconj
    obtain ⟨k, rfl⟩ := (exists_gaugeAct_eq_iff g g').mpr hconj
    exact h k (m, g)
  · intro h k p
    exact h p.1 p.2 _ ((exists_gaugeAct_eq_iff _ _).mp ⟨k, rfl⟩)

end Ring

end LGT

end
