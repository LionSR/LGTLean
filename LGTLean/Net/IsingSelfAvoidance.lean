/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingSimonLieb

/-!
# An Ising susceptibility with a set of allowed vertices

In the high-temperature expansion of the two-spin function, retain a set of links `F`
if it contains a connection from `x` to `z` inside `A`. The other links of `F` are
unrestricted. At `A = univ` this gives the ordinary two-spin function.

One can now remove the first vertex of the connection at every step. Indeed, apply
`exists_exit` from `z` to `x` inside `A.erase x`, to the connection alone. Erasing
the exit link from `F` leaves a connection to its other end. This gives
`restrictedSusceptibility_le` with the *same* partition function throughout.

This is a finite-graph estimate for Section 1 of `docs/conjectures/z2_phase_diagram.md`.
It belongs with `IsingSimonLieb` when the high-temperature expansion moves to QICLean.
-/

open Finset

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (src dst : E → V)

open scoped Classical in
/-- Sets with odd boundary `x + z` which contain a subset with the same boundary
inside `A`. Both marked vertices must belong to `A`, also when they coincide. -/
def connectingSets [Fintype V] [Fintype E] (A : Finset V) (x z : V) : Finset (Finset E) :=
  univ.filter fun F ↦ x ∈ A ∧ z ∈ A ∧ bdry src dst F = Pi.single x 1 + Pi.single z 1 ∧
    ∃ T ⊆ F, (∀ e ∈ T, Inside src dst A e) ∧ bdry src dst T = Pi.single x 1 + Pi.single z 1

variable {src dst}

/-- Deleting the first link and forbidding the first vertex preserves a connection. -/
theorem exists_erase_connectingSets [Fintype V] [Fintype E] {A : Finset V} {x z : V} (hxz : x ≠ z)
    {F : Finset E} (hF : F ∈ connectingSets src dst A x z) :
    ∃ e ∈ F, e ∈ leaving src dst {x} ∧
      F.erase e ∈ connectingSets src dst (A.erase x) (outEnd src dst {x} e) z := by
  classical
  obtain ⟨-, -, hz, hbd, T, hT, hinside, hb⟩ := mem_filter.mp hF
  have hz' : z ∈ A.erase x := mem_erase.mpr ⟨hxz.symm, hz⟩
  rw [add_comm] at hb
  obtain ⟨U, e, y, v, hU, hI, he, hL, hu⟩ := exists_exit hz' (notMem_erase x A) hb
  have hve : v ∈ A := by
    rcases hL.2.2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h ▸ (hinside e he).2
    · exact h ▸ (hinside e he).1
  have hv : v = x := Classical.byContradiction fun h ↦ hL.2.1 (mem_erase.mpr ⟨h, hve⟩)
  subst v
  have h' : Leaves src dst {x} e x y :=
    ⟨mem_singleton_self _, mt mem_singleton.mp (mem_erase.mp hL.1).1, hL.2.2.symm⟩
  have heF := hT he
  refine ⟨e, heF, h'.spec.1, ?_⟩
  rw [h'.spec.2.2]
  refine mem_filter.mpr ⟨mem_univ _, hL.1, hz', ?_, U, ?_, hI, (hu.trans (add_comm _ _))⟩
  · have h0 : ∀ a : V → ZMod 2, a + a = 0 := fun a ↦ funext fun i ↦ by
      rcases Hypercube.zmod_two_eq_zero_or_one (a i) with h | h <;>
        simp [h, show (1 : ZMod 2) + 1 = 0 by decide]
    have h1 : ends src dst e + bdry src dst (F.erase e) = bdry src dst F :=
      add_sum_erase _ _ heF
    rw [ends_eq (S := {x}), h'.spec.2.1, h'.spec.2.2, hbd, add_assoc,
      add_right_inj] at h1
    rw [← h1, ← add_assoc, h0, zero_add]
  · intro f hf
    exact mem_erase.mpr ⟨fun h ↦ not_inside_of_mem_leaving hL.spec.1
      (h ▸ hI f hf), hT (hU hf)⟩

variable [Fintype E] {t : E → ℝ}

/-- The first step in the expansion over sets of links. The inequality is due to the
possibility of more than one choice of the first link. -/
theorem sum_connectingSets_le [Fintype V] (ht : ∀ e, 0 ≤ t e) (A : Finset V)
    {x z : V} (hxz : x ≠ z) :
    ∑ F ∈ connectingSets src dst A x z, ∏ f ∈ F, t f ≤
      ∑ e ∈ leaving src dst {x}, t e *
        ∑ G ∈ connectingSets src dst (A.erase x) (outEnd src dst {x} e) z, ∏ f ∈ G, t f := by
  classical
  let I := connectingSets src dst A x z
  let J := (leaving src dst {x}).sigma fun e ↦
    connectingSets src dst (A.erase x) (outEnd src dst {x} e) z
  choose e he using fun F : I ↦ exists_erase_connectingSets hxz F.property
  let φ : I → Σ _ : E, Finset E := fun F ↦ ⟨e F, F.val.erase (e F)⟩
  have hi : Function.Injective φ := by
    intro F G h
    apply Subtype.ext
    have H := congrArg (fun p : Σ _ : E, Finset E ↦ insert p.1 p.2) h
    simpa only [φ, insert_erase (he F).1, insert_erase (he G).1] using H
  have hJ : ∑ p ∈ J, t p.1 * ∏ f ∈ p.2, t f =
      ∑ e ∈ leaving src dst {x}, t e *
        ∑ G ∈ connectingSets src dst (A.erase x) (outEnd src dst {x} e) z, ∏ f ∈ G, t f := by
    unfold J
    rw [sum_sigma]
    refine sum_congr rfl fun _ _ ↦ ?_
    rw [mul_sum]
  rw [← hJ, ← sum_attach I (fun F ↦ ∏ f ∈ F, t f)]
  exact sum_le_sum_of_injOn φ hi.injOn
    (image_subset_iff.mpr fun F _ ↦ mem_sigma.mpr (he F).2)
    (fun F _ ↦ (mul_prod_erase _ _ (he F).1).symm.le)
    (fun p _ _ ↦ mul_nonneg (ht _) (prod_nonneg fun f _ ↦ ht f))

variable (src dst t)

/-- The contribution to the susceptibility from sets having a connection within `A`.
The partition function is always that of the whole graph. -/
def restrictedSusceptibility [Fintype V] (A : Finset V) (x : V) : ℝ :=
  (∑ z, ∑ F ∈ connectingSets src dst A x z, ∏ e ∈ F, t e) / loopSum src dst t 0

variable {src dst t} [Fintype V]

theorem restrictedSusceptibility_nonneg (ht : ∀ e, 0 ≤ t e) (A : Finset V) (x : V) :
    0 ≤ restrictedSusceptibility src dst t A x :=
  div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ prod_nonneg fun e _ ↦ ht e)
    (loopSum_zero_pos ht).le

theorem restrictedSusceptibility_eq_zero {A : Finset V} {x : V} (hx : x ∉ A) :
    restrictedSusceptibility src dst t A x = 0 := by
  classical
  simp [restrictedSusceptibility, connectingSets, hx]

/-- Every set with two odd vertices contains a connection on the whole graph. -/
theorem restrictedSusceptibility_univ (x : V) :
    restrictedSusceptibility src dst t univ x =
      ∑ z, mean src dst t fun σ ↦ spin {x} σ * spin {z} σ := by
  classical
  unfold restrictedSusceptibility
  rw [sum_div]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [mean_pair, loopSum]
  congr 2
  ext F
  simp only [connectingSets, mem_filter, mem_univ, true_and]
  exact ⟨And.left, fun h ↦ ⟨h, F, Subset.rfl, fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩, h⟩⟩

/-- A one-step estimate on a finite graph, with all previously used vertices
excluded from the next connection. The term `1` is the diagonal spin correlation. -/
theorem restrictedSusceptibility_le (ht : ∀ e, 0 ≤ t e) (A : Finset V) (x : V) :
    restrictedSusceptibility src dst t A x ≤ 1 +
      ∑ e ∈ leaving src dst {x}, t e *
        restrictedSusceptibility src dst t (A.erase x) (outEnd src dst {x} e) := by
  classical
  let G (B : Finset V) (y z : V) := ∑ F ∈ connectingSets src dst B y z, ∏ f ∈ F, t f
  let Z := loopSum src dst t 0
  have h0 : 0 < Z := loopSum_zero_pos ht
  have hxx : G A x x ≤ Z := by
    refine sum_le_sum_of_subset_of_nonneg (fun F hF ↦ ?_) fun F _ _ ↦ prod_nonneg fun f _ ↦ ht f
    refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hF).2.2.2.1.trans ?_⟩
    rw [← Pi.single_add, show (1 : ZMod 2) + 1 = 0 by decide, Pi.single_zero]
  let y := outEnd src dst {x}
  let S := leaving src dst {x}
  have hz : ∀ z, G A x z ≤ (if z = x then Z else 0) +
      ∑ e ∈ S, t e * G (A.erase x) (y e) z := by
    intro z
    split_ifs with h
    · subst z
      exact hxx.trans (le_add_of_nonneg_right (sum_nonneg fun e _ ↦
        mul_nonneg (ht _) (sum_nonneg fun _ _ ↦ prod_nonneg fun f _ ↦ ht f)))
    · rw [zero_add]
      exact sum_connectingSets_le ht A (Ne.symm h)
  have hu := sum_le_sum (s := univ) (fun z _ ↦ hz z)
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ x), sum_comm (s := univ) (t := S)] at hu
  refine (div_le_div_of_nonneg_right hu h0.le).trans_eq ?_
  rw [add_div, div_self h0.ne', sum_div]
  refine congrArg (1 + ·) (sum_congr rfl fun e _ ↦ ?_)
  rw [← mul_sum, mul_div_assoc]
  rfl

end LGT.Ising
