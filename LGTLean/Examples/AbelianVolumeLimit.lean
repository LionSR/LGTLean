/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianLocalOrder
import LGTLean.Examples.AbelianPlane.PlaneState
import LGTLean.Net.InsertionVolume

/-!
# The means of local operators converge as the torus grows, in two fields

The Hamiltonian `H` of a finite abelian gauge theory in two fields
(`LGTLean/Examples/AbelianTwoFieldOrder.lean`) on the `L × L` torus, and `X = X(χ, w)`, a product
of characters `χ_e` times a translation by `w`, both trivial outside of a fixed square around the
origin of the plane. The torus is placed on the plane with its middle at the origin
(`LGT.GroupPlane.planeLink`).

* `LGT.AbelianFields.exists_volumeStability`: in the random clusters on the space-time torus the
  means of the insertion on two large tori are nearly equal, for infinitely many numbers of time
  steps, the same for both. The hypothesis is the decay of the clusters of the dual Potts model.
* `LGT.AbelianFields.exists_tendsto_twoPoint`: **so `Tr(X e^{-2LH}) / Tr e^{-2LH}` converges for
  `L → ∞`.**

*Proof.* A good shell around the operator makes the insertion a function of the elements inside of
the shell. Its mean depends little on the elements outside of a larger box, and with all of them
closed it is a mean in the box, the same for both tori
(`LGTLean/Net/InsertionVolume.lean`). The box is fixed before the tori.
-/

open LGT.AbelianPotts (linkPhase)
open LGT.Z2 (boxOrigin)
open Finset Filter Topology LGT.CubicCells LGT.SpinClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupPlane

open Z2 (boxSides boxCenter timeSides atTime)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ### One insertion in one box -/

section Box

variable {L : ℕ} [NeZero L] {n R m : ℕ}

local notation "𝓛" => CubicCells.TorusLink (timeSides L n)

/-- The value of a configuration of the plane at a link of the box in the middle slice, and `1` for
the other links. -/
def boxVal {X : Type*} [One X] (R m : ℕ) (w : 𝔼 → X) (l : BoxLink (boxSides R m)) : X :=
  if (l.val.1 2 : ℕ) = R * (m + 1) ∧ l.val.2 ≠ 2 then
    w ((((l.val.1 0 : ℕ) : ℤ) - R, ((l.val.1 1 : ℕ) : ℤ) - R), decide (l.val.2 = 1)) else 1

/-- The time of a vertex of the box. -/
theorem timeOf_place (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (v : ZMod L × ZMod L)
    (x : BoxVertex (boxSides R m)) :
    timeOf (place (boxOrigin R m v (0 : Fin (n + 1))) x) = 0 ↔ (x 2 : ℕ) = R * (m + 1) := by
  have h0 : 2 * R * (m + 1) + 1 ≤ n + 1 := hn 2
  have h1 : (x 2 : ℕ) ≤ 2 * R * (m + 1) := Nat.lt_succ_iff.1 (x 2).isLt
  have h2 : R * (m + 1) ≤ 2 * R * (m + 1) := by
    rw [mul_assoc 2]; omega
  change ((0 : ZMod (n + 1)) - ((R * (m + 1) : ℕ) : ZMod (n + 1)) + ((x 2 : ℕ) : ZMod (n + 1)) =
    0) ↔ _
  rw [zero_sub, neg_add_eq_zero, eq_comm, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The place on the plane of a link of the box. -/
theorem planeLink_place (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j)
    (x : BoxVertex (boxSides R m)) (d : Bool) :
    planeLink L ((place (boxOrigin R m (middle L) (0 : Fin (n + 1))) x 0,
      place (boxOrigin R m (middle L) (0 : Fin (n + 1))) x 1), d) =
        ((((x 0 : ℕ) : ℤ) - R, ((x 1 : ℕ) : ℤ) - R), d) := by
  have h0 : 2 * R + 1 ≤ L := hn 0
  have h1 : (x 0 : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 (x 0).isLt
  have h2 : (x 1 : ℕ) ≤ 2 * R := Nat.lt_succ_iff.1 (x 1).isLt
  rw [planeLink_apply]
  refine Prod.ext ?_ rfl
  have h3 := planeVertex_cast (L := L) (z := (((x 0 : ℕ) : ℤ) - R, ((x 1 : ℕ) : ℤ) - R))
    (by dsimp only; omega) (by dsimp only; omega)
  refine (congrArg (planeVertex L) (Prod.ext ?_ ?_)).trans h3
  · change (middle L).1 - ((R : ℕ) : ZMod L) + ((x 0 : ℕ) : ZMod L) = _
    push_cast
    ring
  · change (middle L).2 - ((R : ℕ) : ZMod L) + ((x 1 : ℕ) : ZMod L) = _
    push_cast
    ring

/-- The values of a slice on the box. -/
theorem sliceLift_place (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (w : 𝔼 → G)
    (l : BoxLink (boxSides R m)) :
    sliceLift (0 : Fin (n + 1)) (fun e ↦ w (planeLink L e))
      (linkPlace hn (boxOrigin R m (middle L) 0) l) = .ofMul (boxVal R m w l) := by
  obtain ⟨⟨x, i⟩, hi⟩ := l
  change sliceLift (0 : Fin (n + 1)) (fun e ↦ w (planeLink L e)) (place _ x, i) = _
  have ht := timeOf_place hn (middle L) x
  have hp := planeLink_place hn x
  unfold sliceLift boxVal
  by_cases h : (x 2 : ℕ) = R * (m + 1)
  · rw [ite_eq_left (ht.2 h)]
    fin_cases i
    · change Additive.ofMul (w (planeLink L _)) = _
      rw [hp, ite_eq_left ⟨h, (by decide : (0 : Fin 3) ≠ 2)⟩]
      rfl
    · change Additive.ofMul (w (planeLink L _)) = _
      rw [hp, ite_eq_left ⟨h, (by decide : (1 : Fin 3) ≠ 2)⟩]
      rfl
    · rw [ite_eq_right fun h1 ↦ h1.2 rfl]
      rfl
  · rw [ite_eq_right fun h1 ↦ h (ht.1 h1), ite_eq_right fun h1 ↦ h h1.1]
    rfl

/-- A link near the origin of the plane is near the middle of the torus. -/
theorem isNearLink_middle {r : ℕ} {e : TorusLink L L} (h1 : (planeLink L e).1.1.natAbs ≤ r)
    (h2 : (planeLink L e).1.2.natAbs ≤ r) : IsNearLink (middle L) r e := by
  obtain ⟨v, d⟩ := e
  rw [planeLink_apply] at h1 h2
  obtain ⟨h3, h4⟩ := cast_planeVertex v
  refine ⟨((planeVertex L v).1 + r).toNat, ((planeVertex L v).2 + r).toNat, ?_, ?_,
    Prod.ext ?_ ?_⟩
  · dsimp only at h1; omega
  · dsimp only at h2; omega
  · have h5 : ((((planeVertex L v).1 + r).toNat : ℕ) : ZMod L) =
        (((planeVertex L v).1 + r : ℤ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by dsimp only at h1; omega)]
    dsimp only
    rw [h5, ← h3]
    push_cast
    ring
  · have h5 : ((((planeVertex L v).2 + r).toNat : ℕ) : ZMod L) =
        (((planeVertex L v).2 + r : ℤ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by dsimp only at h2; omega)]
    dsimp only
    rw [h5, ← h4]
    push_cast
    ring

/-- **The character on the box.** -/
theorem pathChar_place (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) {r k : ℕ} (hk : r + 2 ≤ k)
    (hdeep : IsDeep 2 (m + 1) (boxCenter R m) k) {χ : 𝔼 → Dual G}
    (hχ : ∀ e, χ e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) (σ : 𝓛 → Additive G) :
    pathChar L n (Pi.mulSingle 0 fun e ↦ χ (planeLink L e)) σ =
      ∏ l, chr (boxVal R m χ l) (σ (linkPlace hn (boxOrigin R m (middle L) 0) l)).toMul := by
  classical
  set o := boxOrigin (n := n) R m (middle L) 0 with ho
  rw [pathChar_apply, prod_eq_single (0 : Fin (n + 1)) (fun z _ hz ↦ by
    rw [Pi.mulSingle_eq_of_ne fun h : (z : ℕ) = 0 ↦ hz (Fin.ext h), linkPhase_one])
    fun h ↦ (h (mem_univ _)).elim]
  have h0 : (Pi.mulSingle 0 (fun e ↦ χ (planeLink L e)) : ℕ → TorusLink L L → Dual G)
      ((0 : Fin (n + 1)) : ℕ) = fun e ↦ χ (planeLink L e) := Pi.mulSingle_eq_same _ _
  rw [h0, linkPhase]
  let S : Finset (BoxLink (boxSides R m)) :=
    univ.filter fun l ↦ (l.val.1 2 : ℕ) = R * (m + 1) ∧ l.val.2 ≠ 2
  let g : BoxLink (boxSides R m) → TorusLink L L := fun l ↦
    ((place o l.val.1 0, place o l.val.1 1), decide (l.val.2 = 1))
  have hg : ∀ l ∈ S, linkAt (g l) 0 = linkPlace hn o l := fun l hl ↦ by
    obtain ⟨h1, h2⟩ := (mem_filter.1 hl).2
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · fin_cases j
      · rfl
      · rfl
      · exact ((timeOf_place hn (middle L) l.val.1).2 h1).symm
    · have h3 : l.val.2 = 0 ∨ l.val.2 = 1 := by omega
      change (if decide (l.val.2 = 1) = true then (1 : Fin 3) else 0) = l.val.2
      rcases h3 with h3 | h3 <;> rw [h3] <;> rfl
  have hat : ∀ e e' : TorusLink L L, linkAt (n := n) e 0 = linkAt e' 0 → e = e' := fun e e' h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 : (if e.2 = true then (1 : Fin 3) else 0) = if e'.2 = true then 1 else 0 :=
      congrArg Prod.snd h
    refine Prod.ext (Prod.ext (congrFun h1 0) (congrFun h1 1)) ?_
    revert h2
    cases e.2 <;> cases e'.2 <;> simp
  symm
  rw [← prod_subset (subset_univ S) fun l _ hl ↦ by
    rw [boxVal, ite_eq_right fun h ↦ hl (mem_filter.2 ⟨mem_univ l, h⟩), one_chr]]
  refine prod_of_injOn g (fun l hl l' hl' h ↦ ?_) (fun _ _ ↦ mem_coe.2 (mem_univ _))
    (fun e _ he ↦ ?_) fun l hl ↦ ?_
  · exact (linkPlace hn o).injective ((hg l hl).symm.trans ((congrArg (linkAt · 0) h).trans
      (hg l' hl')))
  · by_contra h1
    have h2 : χ (planeLink L e) ≠ 1 := fun h2 ↦ h1 (by rw [h2, one_chr])
    obtain ⟨l, h3, -⟩ := exists_boxLink (z := 0) hn hk hdeep
      (isNearLink_middle (hχ _ h2).1 (hχ _ h2).2)
    have h4 : l ∈ S := by
      refine mem_filter.2 ⟨mem_univ l, (timeOf_place hn (middle L) l.val.1).1 ?_, fun h5 ↦ ?_⟩
      · exact congrArg (fun l : 𝓛 ↦ timeOf l.1) h3
      · have h6 : l.val.2 = if e.2 then 1 else 0 := congrArg Prod.snd h3
        rw [h5] at h6
        revert h6
        cases e.2 <;> decide
    exact he ⟨l, h4, hat _ _ ((hg l h4).trans h3)⟩
  · have h1 := (mem_filter.1 hl).2
    rw [boxVal, ite_eq_left h1, ← planeLink_place hn, ← hg l hl]
    rfl

/-- The changed conditions on the box do not depend on the torus. -/
theorem shiftCond_place {L' n' : ℕ} [NeZero L']
    (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j)
    (hn' : ∀ j, boxSides R m j + 1 ≤ timeSides L' n' j) (w : 𝔼 → G)
    (e : BoxPlaq (boxSides R m) ⊕ BoxLink (boxSides R m)) :
    shiftCond (Pi.mulSingle 0 fun e ↦ w (planeLink L e))
        (cellPlace hn (boxOrigin R m (middle L) (0 : Fin (n + 1))) e) =
      shiftCond (Pi.mulSingle 0 fun e ↦ w (planeLink L' e))
        (cellPlace hn' (boxOrigin R m (middle L') (0 : Fin (n' + 1))) e) := by
  have key : ∀ {L n : ℕ} [NeZero L] (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j),
      shiftCond (Pi.mulSingle 0 fun e ↦ w (planeLink L e))
        (cellPlace hn (boxOrigin R m (middle L) (0 : Fin (n + 1))) e) =
      if (cellCorner e 2 : ℕ) = R * (m + 1) then
        -torusHom (timeSides L n) (Additive G)
          (cellPlace hn (boxOrigin R m (middle L) (0 : Fin (n + 1))) e)
            (sliceLift 0 fun e ↦ w (planeLink L e)) else 0 := fun {L n} _ hn ↦ by
    have ht : cellTime (cellPlace hn (boxOrigin R m (middle L) (0 : Fin (n + 1))) e) =
        timeOf (place (boxOrigin R m (middle L) (0 : Fin (n + 1))) (cellCorner e)) := by
      rcases e with p | l <;> rfl
    have h1 := timeOf_place hn (middle L) (cellCorner e)
    rw [shiftCond, ht]
    by_cases h : (cellCorner e 2 : ℕ) = R * (m + 1)
    · rw [ite_eq_left h, h1.2 h]
      congr 3
    · rw [ite_eq_right h, Pi.mulSingle_eq_of_ne fun h2 : (_ : ℕ) = 0 ↦ h (h1.1 (Fin.ext h2)),
        sliceLift_one, map_zero, neg_zero]
  rw [key hn, key hn']
  split_ifs
  · congr 1
    refine torusHom_place hn _ hn' _ e _ _ (funext fun l ↦ ?_)
    exact (sliceLift_place hn w l).trans (sliceLift_place hn' w l).symm
  · rfl

end Box

/-! ### Two tori -/

open scoped Classical in
/-- **The mean of one operator is nearly the same on all large tori**, for infinitely many numbers
of time steps. -/
theorem exists_volumeStability {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ L₀ : ℕ,
      ∀ (L L' : ℕ) [NeZero L] [NeZero L'], L₀ ≤ L → L₀ ≤ L' →
      ∃ᶠ m : ℕ in atTop, ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀,
        ∀ (χ : 𝔼 → Dual G) (w : 𝔼 → G),
        (∀ e, χ e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) →
        (∀ e, w e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) →
        ‖GroupClusters.cmean (torusFactor (timeSides L (2 * L * (m + 1) - 1)) (Additive G))
            (torusProb (Fintype.card G) a b J h ((m : ℝ) + 1))
              (GroupClusters.ins (torusHom _ (Additive G))
                (shiftCond (Pi.mulSingle 0 fun e ↦ w (planeLink L e)))
                (pathChar L _ (Pi.mulSingle 0 fun e ↦ χ (planeLink L e)))) -
          GroupClusters.cmean (torusFactor (timeSides L' (2 * L' * (m + 1) - 1)) (Additive G))
            (torusProb (Fintype.card G) a b J h ((m : ℝ) + 1))
              (GroupClusters.ins (torusHom _ (Additive G))
                (shiftCond (Pi.mulSingle 0 fun e ↦ w (planeLink L' e)))
                (pathChar L' _ (Pi.mulSingle 0 fun e ↦ χ (planeLink L' e))))‖ ≤ ε := by
  obtain ⟨h₀, C, c, hh₀, hC, hc, hbounds⟩ := exists_boxBounds (B := Additive G) ha'.le hb hJ hκ
  have hfreq := frequently_torusDecay (B := Additive G) H
  refine ⟨h₀, hh₀, fun r ε hε ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := Z2.exists_pow_mul_exp_le (16 * C) (c := c) (ν := ε) hc hε
  set k := max L₁ (r + 2) with hk
  set R := 3 * k with hR
  have hk2 : r + 2 ≤ k := le_max_right _ _
  have hk0 : 0 < k := by omega
  have hkR : 2 * k < R := by omega
  have hkk : k ≤ 2 * k := by omega
  refine ⟨2 * R + 1, fun L L' _ _ hL hL' ↦ hfreq.mono fun m hm a ha h hh χ w hχ hw ↦ ?_⟩
  obtain ⟨hdeep2, hβ, hι⟩ := hbounds m hm a ha.1 ha.2 h hh R k hk0 hkR
  have hdeep1 : IsDeep 2 (m + 1) (boxCenter R m) k := isDeep_mono (by omega) hdeep2
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcard : Nat.card (Additive G) = Fintype.card G := Nat.card_eq_fintype_card.trans
    (Fintype.card_congr Additive.toMul)
  have hbox : ∀ j, 0 < ballLo 2 (m + 1) (boxCenter R m) (2 * k) j ∧
      ballHi 2 (m + 1) (boxCenter R m) (2 * k) j < boxSides R m j := fun j ↦ by
    have := hdeep2 j
    simp only [ballLo, ballHi]
    omega
  have hshell : ∀ j, ballLo 2 (m + 1) (boxCenter R m) (2 * k) j <
      ballLo 2 (m + 1) (boxCenter R m) k j ∧ ballHi 2 (m + 1) (boxCenter R m) k j <
        ballHi 2 (m + 1) (boxCenter R m) (2 * k) j := fun j ↦ by
    have h1 := hdeep2 j
    have h2 : blockSide 2 (m + 1) j * (2 * k) = 2 * (blockSide 2 (m + 1) j * k) := by ring
    have h3 := Nat.mul_pos (blockSide_pos (τ := 2) m.succ_pos j) hk0
    rw [h2] at h1
    simp only [ballLo, ballHi, h2]
    generalize blockSide 2 (m + 1) j * k = w at *
    omega
  have hRk : (R : ℝ) - 2 * k = k := by rw [hR]; push_cast; ring
  rw [hRk] at hι
  set β := C * k ^ 3 * Real.exp (-(c * k)) with hβd
  have hβ0 : 0 ≤ β := by positivity
  -- the box fits
  have hfit : ∀ (L : ℕ) [NeZero L], 2 * R + 1 ≤ L → ∀ j,
      boxSides R m j + 1 ≤ timeSides L (2 * L * (m + 1) - 1) j := fun L _ hL j ↦ by
    have hpos : 0 < 2 * L * (m + 1) := by have := NeZero.pos L; positivity
    fin_cases j
    · exact hL
    · exact hL
    · change 2 * R * (m + 1) + 1 ≤ 2 * L * (m + 1) - 1 + 1
      have h1 := Nat.mul_le_mul_right (m + 1) (show 2 * R + 1 ≤ 2 * L by omega)
      have h2 : 2 * R * (m + 1) + 1 ≤ (2 * R + 1) * (m + 1) := by
        rw [add_mul, one_mul]
        omega
      omega
  -- one torus and the box with free links
  have hone : ∀ (L : ℕ) [NeZero L] (hL : 2 * R + 1 ≤ L),
      ‖GroupClusters.cmean (torusFactor (timeSides L (2 * L * (m + 1) - 1)) (Additive G))
          (torusProb (Fintype.card G) a b J h ((m : ℝ) + 1))
            (GroupClusters.ins (torusHom _ (Additive G))
              (shiftCond (Pi.mulSingle 0 fun e ↦ w (planeLink L e)))
              (pathChar L _ (Pi.mulSingle 0 fun e ↦ χ (planeLink L e)))) -
        GroupClusters.cmean (torusFactor (timeSides L (2 * L * (m + 1) - 1)) (Additive G))
          (outerValues (univ.map (cellPlace (hfit L hL) (boxOrigin R m (middle L) 0)))
            (torusProb (Fintype.card G) a b J h ((m : ℝ) + 1)) ∅)
            (fun O ↦ GroupClusters.ins (torusHom _ (Additive G))
              (shiftCond (Pi.mulSingle 0 fun e ↦ w (planeLink L e)))
              (pathChar L _ (Pi.mulSingle 0 fun e ↦ χ (planeLink L e)))
              (O ∩ (ballCells 2 (m + 1) (boxCenter R m) (2 * k)).map
                (cellPlace (hfit L hL) (boxOrigin R m (middle L) 0))))‖ ≤ 8 * β :=
    fun L _ hL ↦ by
      set T := 2 * L * (m + 1) - 1 with hT
      have hn := hfit L hL
      set o := boxOrigin (n := T) R m (middle L) 0 with ho
      set p := torusProb (L := L) (n := T) (Fintype.card G) a b J h ((m : ℝ) + 1) with hp
      have hp0 : ∀ e, 0 ≤ p e := fun e ↦ (torusProb_mem hq ha.1 hb hJ hh.1 hr e).1
      have hp1 : ∀ e, p e ≤ 1 := fun e ↦ (torusProb_mem hq ha.1 hb hJ hh.1 hr e).2
      have hp₀ : ∀ e, p (cellPlace hn o e) =
          cellProb (boxSides R m) (Nat.card (Additive G)) a b J h (m + 1) e := fun e ↦ by
        rw [hcard]
        rcases e with e | l <;> simp only [cellProb, Nat.cast_add, Nat.cast_one] <;> rfl
      have hfac : GroupClusters.countFactor (GroupClusters.kernels
          (torusHom (timeSides L T) (Additive G))) = torusFactor (timeSides L T) (Additive G) := by
        rw [kernels_torusHom]; rfl
      have hbad := mean_not_hasCutoff_le (B := Additive G) hn o hp0 hp1 hp₀ hbox hshell hβ hι
      have hinf := fun η ↦ (sum_influence_le (B := Additive G) hn o hp0 hp1 hp₀
        (ballCells 2 (m + 1) (boxCenter R m) (2 * k)) η).trans hι
      have hχ' : ∀ e : TorusLink L L, χ (planeLink L e) ≠ 1 → IsNearLink (middle L) r e :=
        fun e he ↦ isNearLink_middle (hχ _ he).1 (hχ _ he).2
      have hw' : ∀ e : TorusLink L L, w (planeLink L e) ≠ 1 → IsNearLink (middle L) r e :=
        fun e he ↦ isNearLink_middle (hw _ he).1 (hw _ he).2
      have key := GroupClusters.norm_cmean_ins_sub_free_le
        (r := torusHom (timeSides L T) (Additive G)) (p := p) hp0 hp1 (β := β + β) (ι := β)
        (B' := univ.map (cellPlace hn o))
        (φ := shiftCond (Pi.mulSingle ((0 : Fin (T + 1)) : ℕ) fun e ↦ w (planeLink L e)))
        (χ := pathChar L T (Pi.mulSingle ((0 : Fin (T + 1)) : ℕ) fun e ↦ χ (planeLink L e)))
        (map_subset_map.2 (ballCells_mono _ hkk)) (torusHom_congr hn o)
        (fun e he ↦ shiftCond_eq_zero hn hk2 hdeep1 hw' he) (pathChar_congr hn hk2 hdeep1 hχ')
        (by rw [hfac]; exact hbad) (fun η ↦ by rw [hfac]; exact hinf η)
      rw [hfac] at key
      refine key.trans (le_of_eq ?_)
      ring
  have h1 := hone L hL
  have h2 := hone L' hL'
  rw [cmean_free_eq (hfit L hL) (boxOrigin R m (middle L) 0) (hfit L' hL')
    (boxOrigin R m (middle L') 0) (p' := torusProb (Fintype.card G) a b J h ((m : ℝ) + 1))
    (fun e ↦ by rcases e with e | l <;> rfl) (shiftCond_place (hfit L hL) (hfit L' hL') w)
    (χ' := pathChar L' _ (Pi.mulSingle 0 fun e ↦ χ (planeLink L' e))) (fun σ σ' hσ ↦ by
      rw [pathChar_place (hfit L hL) hk2 hdeep1 hχ, pathChar_place (hfit L' hL') hk2 hdeep1 hχ]
      exact prod_congr rfl fun l _ ↦ congrArg (fun x : Additive G ↦ chr _ x.toMul)
        (congrFun hσ l))] at h1
  rw [← norm_neg, neg_sub] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 := hL₁ k (le_max_left _ _)
  have h4 : Real.exp (-(c / 2 * k)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ c / 2 * (k : ℝ) := by positivity
    linarith)
  have h5 : 8 * β + 8 * β = 16 * C * k ^ 3 * Real.exp (-(c * k)) := by rw [hβd]; ring
  rw [h5]
  exact h3.trans (mul_le_of_le_one_right hε.le h4)

/-- **The means of a local operator converge** as the torus grows, for the Hamiltonian. -/
theorem exists_tendsto_twoPoint {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀,
      ∀ (r : ℕ) (χ : 𝔼 → Dual G) (w : 𝔼 → G),
      (∀ e, χ e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) →
      (∀ e, w e ≠ 1 → e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r) → ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)],
      Tendsto L atTop atTop → ∃ z : ℂ, Tendsto (fun n ↦ twoPoint a b J h
        (insMatrix (fun e ↦ χ (planeLink (L n) e)) fun e ↦ w (planeLink (L n) e)) 1)
          atTop (𝓝 z) := by
  obtain ⟨h₀, hh₀, key⟩ := exists_volumeStability H ha' hb hJ hκ
  refine ⟨h₀, hh₀, fun a ha h hh r χ w hχ hw L _ hL ↦
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)⟩
  obtain ⟨L₀, hL₀⟩ := key r (ε / 2) (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hL.eventually_ge_atTop L₀)
  refine ⟨n₀, fun n hn n' hn' ↦ ?_⟩
  have hlim : ∀ (L : ℕ) [NeZero L], _ := fun L _ ↦ tendsto_cmean_ins (L := L) ha.1 hb hJ hh.1
    (fun e ↦ χ (planeLink L e)) 1 (fun e ↦ w (planeLink L e)) 1
  simp only [insMatrix_one, mulSingle_mul_one] at hlim
  rw [dist_eq_norm]
  refine (le_of_tendsto_of_frequently ((hlim (L n)).sub (hlim (L n'))).norm
    ((hL₀ (L n) (L n') (hn₀ n hn) (hn₀ n' hn')).mono fun m hm ↦ hm a ha h hh χ w hχ hw)).trans_lt
      (half_lt_self hε)

end LGT.AbelianFields

end
