/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Gauge.Lattices.SquareTorusWindings
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.LinearCombination

/-!
# The number of gauge-invariant states of a pure `ℤ_N` theory on the torus

arXiv:2208.04182, `main.tex`, line 476, states that a `ℤ₂` theory on a periodic `L × L` lattice has
"only `2^{L²}` physical states", and lines 484–490 label the states of a superselection sector by
the `N^{L²}` configurations `s` of a clock model, through `∏ᵢ Uᵢ^{sᵢ} |Ω⟩` with `Uᵢ` the plaquette
operators.

In the electric basis a gauge-invariant basis state is a flux without divergence, and `∏ᵢ Uᵢ^{sᵢ}`
adds `plaquetteFlux s`.

* `card_divergenceFree`: there are `N^{L² + 1}` such fluxes, so `2^{L² + 1}` for `N = 2`.
* `plaquetteFlux_eq_iff`: two clock configurations give the same state if and only if they differ
  by a constant, since the product of all plaquette operators is one. So every state is obtained
  `N` times.
* `card_range_plaquetteFlux_mul`: a sector has `N^{L² - 1}` states.

The algorithm of the source therefore generates every state of a sector `N` times on the torus. The
source notes this kind of redundancy ("an overcomplete basis is found") for another method. Fixing
one of the `sᵢ` removes it. The ladder has no such redundancy.
-/

open Finset

namespace LGT.ZNSectors

/-! ### Divergence-free fluxes on a connected lattice -/

section General

variable {V E X : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [AddCommGroup X]

/-- The divergence as a homomorphism. -/
def divergenceHom (Λ : Lattice V E) : (E → X) →+ (V → X) where
  toFun := Λ.divergence
  map_zero' := funext fun v ↦ Lattice.divergence_zero v
  map_add' l k := funext fun v ↦ Lattice.divergence_add l k v

/-- The sum over the vertices as a homomorphism. -/
def sumHom (V X : Type*) [Fintype V] [AddCommGroup X] : (V → X) →+ X where
  toFun q := ∑ v, q v
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

omit [DecidableEq E] in
lemma sum_divergence (Λ : Lattice V E) (l : E → X) : ∑ v, Λ.divergence l v = 0 := by
  simp only [Lattice.divergence, sum_sub_distrib]
  rw [sum_comm, sum_comm (f := fun v e ↦ if Λ.dst e = v then l e else 0)]
  simp

/-- On a connected lattice every distribution of charges with sum zero is a divergence. -/
lemma range_divergenceHom (Λ : Lattice V E) (h : ∀ x y, Nonempty (Λ.Path x y)) :
    (divergenceHom Λ : (E → X) →+ (V → X)).range = (sumHom V X).ker := by
  refine le_antisymm ?_ fun q hq ↦ ?_
  · rintro _ ⟨l, rfl⟩
    exact sum_divergence Λ l
  · rcases isEmpty_or_nonempty V with hV | ⟨⟨r⟩⟩
    · exact ⟨0, funext fun v ↦ (hV.false v).elim⟩
    choose p using fun v ↦ h v r
    refine ⟨∑ v, fun e ↦ (p v).flow e • q v, funext fun w ↦ ?_⟩
    change Λ.divergence (∑ v, fun e ↦ (p v).flow e • q v) w = q w
    have hq' : ∑ v, q v = 0 := hq
    rw [Lattice.divergence_sum]
    simp only [Lattice.divergence_zsmul_right, Lattice.Path.divergence_flow, sub_smul, ite_smul,
      one_smul, zero_smul, sum_sub_distrib]
    rw [sum_ite_eq' univ w q, ite_eq_left (mem_univ w)]
    split_ifs <;> simp [hq']

/-- The number of divergence-free fluxes on a connected lattice. -/
theorem card_ker_divergenceHom_mul [Finite X] [Nonempty V] (Λ : Lattice V E)
    (h : ∀ x y, Nonempty (Λ.Path x y)) :
    Nat.card (divergenceHom Λ : (E → X) →+ (V → X)).ker * Nat.card X ^ Fintype.card V =
      Nat.card X ^ (Fintype.card E + 1) := by
  have h1 := (divergenceHom Λ : (E → X) →+ (V → X)).ker.card_mul_index
  rw [AddSubgroup.index_ker, range_divergenceHom Λ h, Nat.card_fun, Nat.card_eq_fintype_card (α := E)]
    at h1
  have h2 := (sumHom V X).ker.card_mul_index
  have h3 : Nat.card (sumHom V X).range = Nat.card X := by
    have : (sumHom V X).range = ⊤ := AddMonoidHom.range_eq_top.2 fun x ↦
      ⟨Pi.single (Classical.arbitrary V) x, by simp [sumHom]⟩
    rw [this]; exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  rw [AddSubgroup.index_ker, h3, Nat.card_fun, Nat.card_eq_fintype_card (α := V)] at h2
  rw [← h2, ← mul_assoc, h1, pow_succ]

end General

/-! ### The torus -/

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The pure `ℤ_N` theory on the `L × L` torus has `N^{L² + 1}` gauge-invariant basis states.** -/
theorem card_divergenceFree : Nat.card {l : (ZMod L × ZMod L) × Bool → ZMod N //
    ∀ v, (squareTorus L).divergence l v = 0} = N ^ (L ^ 2 + 1) := by
  have h := card_ker_divergenceHom_mul (X := ZMod N) (squareTorus L) squareTorus_connected
  have hE : Fintype.card ((ZMod L × ZMod L) × Bool) = L ^ 2 + L ^ 2 := by
    simp [ZMod.card]; ring
  have hV : Fintype.card (ZMod L × ZMod L) = L ^ 2 := by simp [ZMod.card, sq]
  rw [hE, hV, Nat.card_zmod, show L ^ 2 + L ^ 2 + 1 = (L ^ 2 + 1) + L ^ 2 by ring, pow_add N (_ + 1)]
    at h
  have h' := Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos N) _) h
  rw [← h']
  refine Nat.card_congr (Equiv.subtypeEquivRight fun l ↦ ?_)
  rw [AddMonoidHom.mem_ker, funext_iff]; rfl

omit [NeZero N] in
/-- The flux added by `∏ᵢ Uᵢ^{sᵢ}`. -/
def plaquetteFlux : (ZMod L × ZMod L → ZMod N) →+ ((ZMod L × ZMod L) × Bool → ZMod N) where
  toFun s e := ∑ v, (squarePlaquette v).flow e • s v
  map_zero' := by funext e; simp
  map_add' s s' := by funext e; simp [sum_add_distrib]

lemma plaquetteFlux_apply (s : ZMod L × ZMod L → ZMod N) (x y : ZMod L) :
    plaquetteFlux s ((x, y), false) = s (x, y) - s (x, y - 1) ∧
      plaquetteFlux s ((x, y), true) = s (x - 1, y) - s (x, y) := by
  have h (v e) : (squarePlaquette (L := L) v).flow e =
      (if e = (v, false) then 1 else 0) + ((if e = ((v.1 + 1, v.2), true) then 1 else 0) +
        (-(if e = ((v.1, v.2 + 1), false) then 1 else 0) + -(if e = (v, true) then 1 else 0))) := by
    simp [squarePlaquette, Lattice.Path.flow, Pi.single_apply]
  change ∑ v, (squarePlaquette v).flow _ • s v = _ ∧ ∑ v, (squarePlaquette v).flow _ • s v = _
  simp only [h, add_smul, neg_smul, ite_smul, one_smul, zero_smul, sum_add_distrib, sum_neg_distrib,
    Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq, and_false, and_true, ite_false,
    sum_const_zero, neg_zero, add_zero, zero_add]
  have e1 : ∀ v : ZMod L × ZMod L, ((x = v.1 ∧ y = v.2 + 1) ↔ (x, y - 1) = v) := fun v ↦ by
    rw [Prod.ext_iff, sub_eq_iff_eq_add]
  have e2 : ∀ v : ZMod L × ZMod L, ((x = v.1 + 1 ∧ y = v.2) ↔ (x - 1, y) = v) := fun v ↦ by
    rw [Prod.ext_iff, sub_eq_iff_eq_add]
  simp only [e1, e2, sum_ite_eq, mem_univ, ite_true, sub_eq_add_neg, and_self]

/-- The states of a sector are gauge invariant. -/
lemma divergence_plaquetteFlux (s : ZMod L × ZMod L → ZMod N) (v : ZMod L × ZMod L) :
    (squareTorus L).divergence (plaquetteFlux s) v = 0 := by
  have : (plaquetteFlux s : _ → ZMod N) = ∑ w, fun e ↦ (squarePlaquette w).flow e • s w := by
    funext e; simp [plaquetteFlux]
  rw [this, Lattice.divergence_sum]
  simp only [Lattice.divergence_zsmul_right, Lattice.Path.divergence_flow_loop, zero_smul,
    sum_const_zero]

lemma eq_of_forall_add_one {X : Type*} {f : ZMod L → X} (h : ∀ x, f (x + 1) = f x) (x : ZMod L) :
    f x = f 0 := by
  have key (n : ℕ) : f n = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h, ih]
  rw [← ZMod.natCast_zmod_val x]; exact key _

/-- **Two clock configurations give the same state if and only if they differ by a constant.** -/
theorem plaquetteFlux_eq_iff (s s' : ZMod L × ZMod L → ZMod N) :
    plaquetteFlux s = plaquetteFlux s' ↔ ∃ c, ∀ v, s v = s' v + c := by
  constructor
  · intro h
    have h1 (x y : ZMod L) : s (x, y) - s (x, y - 1) = s' (x, y) - s' (x, y - 1) := by
      rw [← (plaquetteFlux_apply s x y).1, ← (plaquetteFlux_apply s' x y).1, h]
    have h2 (x y : ZMod L) : s (x - 1, y) - s (x, y) = s' (x - 1, y) - s' (x, y) := by
      rw [← (plaquetteFlux_apply s x y).2, ← (plaquetteFlux_apply s' x y).2, h]
    refine ⟨s (0, 0) - s' (0, 0), fun ⟨x, y⟩ ↦ ?_⟩
    have a := eq_of_forall_add_one (f := fun y ↦ s (x, y) - s' (x, y)) (fun y ↦ by
      have := h1 x (y + 1); rw [add_sub_cancel_right] at this; linear_combination this) y
    have b := eq_of_forall_add_one (f := fun x ↦ s (x, 0) - s' (x, 0)) (fun x ↦ by
      have := h2 (x + 1) 0; rw [add_sub_cancel_right] at this; linear_combination -this) x
    simp only at a b
    linear_combination a + b
  · rintro ⟨c, h⟩
    funext ⟨⟨x, y⟩, i⟩
    cases i
    · rw [(plaquetteFlux_apply s x y).1, (plaquetteFlux_apply s' x y).1, h, h]; ring
    · rw [(plaquetteFlux_apply s x y).2, (plaquetteFlux_apply s' x y).2, h, h]; ring

/-- **A sector has `N^{L² - 1}` states**: `N` times their number is the number of clock
configurations. -/
theorem card_range_plaquetteFlux_mul :
    Nat.card (Set.range (plaquetteFlux (L := L) (N := N))) * N = N ^ L ^ 2 := by
  have h := (plaquetteFlux (L := L) (N := N)).ker.card_mul_index
  have hk : Nat.card (plaquetteFlux (L := L) (N := N)).ker = N := by
    have e : ZMod N ≃ (plaquetteFlux (L := L) (N := N)).ker :=
      { toFun := fun c ↦ ⟨fun _ ↦ c, by
          rw [AddMonoidHom.mem_ker, ← map_zero (plaquetteFlux (L := L) (N := N)),
            plaquetteFlux_eq_iff]
          exact ⟨c, fun v ↦ by simp⟩⟩
        invFun := fun s ↦ s.1 (0, 0)
        left_inv := fun c ↦ rfl
        right_inv := fun ⟨s, hs⟩ ↦ by
          rw [AddMonoidHom.mem_ker, ← map_zero (plaquetteFlux (L := L) (N := N)),
            plaquetteFlux_eq_iff] at hs
          obtain ⟨c, hc⟩ := hs
          exact Subtype.ext (funext fun v ↦ by simp [hc]) }
    rw [← Nat.card_congr e, Nat.card_zmod]
  rw [AddSubgroup.index_ker, hk, Nat.card_fun, Nat.card_zmod, Nat.card_prod,
    Nat.card_zmod, ← sq] at h
  rw [mul_comm]; exact h

end LGT.ZNSectors
