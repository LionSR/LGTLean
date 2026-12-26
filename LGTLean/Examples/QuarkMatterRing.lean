/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexCrystal
import LGTLean.Examples.FreeVertexUniform
import LGTLean.Examples.FreeVertexTorus

/-!
# The ring `ℤ/L` as a ring of free vertices

The torus of dimension one, `V = (ℤ/L)¹` with the links `v → v + 1`, with a colouring `s` that
changes along every link. For `4 ∣ L` it satisfies the conditions of
`LGT.YangMills.MatterSites.IsRing` with the translation by two sites
(`LGT.YangMills.isRing_torus`): the alternating filling `ν₀` is full at the free vertices with
`v ≡ 0, 1` modulo `4`.

If the energy of a filling with `K` full free vertices is `Φ₀ + κ₁ K + W ∑_z n_z (n_z - 1) / 2`,
`n_z` the number of the full neighbours of `z`, then with a chemical potential `ξ` and
`h = N ξ - κ₁` it is, up to a constant, the sum over the vertices `z` of the other sublattice of
`h / 2`, `0`, `W - h / 2` for `n_z = 0, 1, 2` (`LGT.YangMills.MatterSites.HasFillingEnergy.wall`),
because `2 K = ∑_z n_z` on a ring.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites

section Torus

variable {L : ℕ}

/-- The alternating filling of the ring `ℤ/L`, `4 ∣ L`: full at `v ≡ 0, 1` modulo `4`. -/
def ringFilling (hL : 4 ∣ L) (v : Fin 1 → ZMod L) : Bool :=
  decide (ZMod.castHom hL (ZMod 4) (v 0) = 0 ∨ ZMod.castHom hL (ZMod 4) (v 0) = 1)

/-- The two links of the ring at `v + 1`. -/
def ringLink (a : ZMod L) (v : Fin 1 → ZMod L) : (Fin 1 → ZMod L) × Fin 1 := (fun i ↦ v i + a, 0)

variable {s : (Fin 1 → ZMod L) → Bool}
  (hs : ∀ e, s ((hypercubicTorus L 1).dst e) = !s ((hypercubicTorus L 1).src e))

/-- A site of the ring is given by one number. -/
theorem funOne_ext {v v' : Fin 1 → ZMod L} (h : v 0 = v' 0) : v = v' :=
  funext fun i ↦ by rw [Subsingleton.elim i 0, h]

include hs

private theorem colour_step (v : Fin 1 → ZMod L) : s (fun i ↦ v i + 1) = !s v := by
  have h1 := hs (v, 0)
  have h2 : (hypercubicTorus L 1).dst (v, 0) = fun i ↦ v i + 1 := funOne_ext (by
    change v 0 + (Pi.single 0 1 : Fin 1 → ZMod L) 0 = _
    simp)
  rwa [h2] at h1

/-- The two sublattices alternate along the ring. -/
theorem colour_add_nat (v : Fin 1 → ZMod L) (k : ℕ) :
    s (fun i ↦ v i + k) = (s v ^^ decide (k % 2 = 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (fun i ↦ v i + ((k + 1 : ℕ) : ZMod L)) = fun i ↦ (fun i ↦ v i + (k : ZMod L)) i + 1 :=
      funext fun i ↦ by push_cast; ring
    rw [h1, colour_step hs, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h2 : (k + 1) % 2 = 1 := by omega
      simp [h, h2]
    · have h2 : (k + 1) % 2 = 0 := by omega
      simp [h, h2]

/-- **The ring `ℤ/L`, `L ≥ 3`**, with the translation by two sites. The colouring exists for even
`L` only. -/
theorem isWallRing_torus [NeZero L] (hL : 3 ≤ L) :
    IsWallRing (hypercubicTorus L 1) s (Equiv.addRight fun _ ↦ 2) (ringLink 0) (ringLink 1) := by
  have hsrc : ∀ (a : ZMod L) v, (hypercubicTorus L 1).src (ringLink a v) = fun i ↦ v i + a :=
    fun a v ↦ rfl
  have hdst : ∀ e : (Fin 1 → ZMod L) × Fin 1,
      (hypercubicTorus L 1).dst e = fun i ↦ e.1 i + 1 := fun e ↦ funOne_ext (by
    obtain ⟨v, j⟩ := e
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change v 0 + (Pi.single 0 1 : Fin 1 → ZMod L) 0 = _
    simp)
  have h0 : ∀ v : Fin 1 → ZMod L, (fun i ↦ v i + 0) = v := fun v ↦ funext fun i ↦ add_zero _
  have hF1 : ∀ v, s v = false →
      fullEnd (hypercubicTorus L 1) s (ringLink 0 v) = fun i ↦ v i + 1 := fun v hv ↦ by
    rw [fullEnd, hsrc, h0, hv, hdst]
    exact funOne_ext (by simp [ringLink])
  have hF2 : ∀ v, s v = false →
      fullEnd (hypercubicTorus L 1) s (ringLink 1 v) = fun i ↦ v i + 1 := fun v hv ↦ by
    rw [fullEnd, hsrc, colour_step hs, hv]
    rfl
  refine
    { freeEnd_one := fun v hv ↦ by rw [freeEnd, hsrc, h0, hv]; rfl
      freeEnd_two := fun v hv ↦ by
        rw [freeEnd, hsrc, colour_step hs, hv, hdst]
        refine funOne_ext ?_
        change v 0 + 1 + 1 = v 0 + 2
        ring
      fullEnd_two := fun v hv ↦ by rw [hF1 v hv, hF2 v hv]
      eq_or_eq := fun v hv e he ↦ ?_
      exists_eq := fun z hz ↦ ?_
      injective := fun v v' hv hv' h ↦ ?_
      sublattice := fun v ↦ ?_
      transitive := fun v v' hv hv' ↦ ?_
      apply_ne := fun v _ h ↦ ?_ }
  · rw [hF1 v hv, fullEnd] at he
    obtain ⟨x, j⟩ := e
    obtain rfl : j = 0 := Subsingleton.elim _ _
    split_ifs at he with hx
    · exact .inr (Prod.ext he rfl)
    · rw [hdst] at he
      refine .inl (Prod.ext (funOne_ext ?_) rfl)
      have h1 := congrFun he 0
      change x 0 = v 0 + 0
      rw [add_zero]
      exact add_right_cancel h1
  · have h1 : (fun i ↦ (fun i ↦ z i - 1) i + 1) = z := funext fun i ↦ sub_add_cancel _ _
    have h2 : s (fun i ↦ z i - 1) = false := by
      have h3 := colour_step hs fun i ↦ z i - 1
      rw [h1, hz] at h3
      cases h4 : s fun i ↦ z i - 1
      · rfl
      · rw [h4] at h3; exact absurd h3 (by decide)
    exact ⟨_, h2, (hF1 _ h2).trans h1⟩
  · rw [hF1 v hv, hF1 v' hv'] at h
    exact funOne_ext (add_right_cancel (congrFun h 0))
  · have h1 := colour_add_nat hs v 2
    rw [show ((2 : ℕ) : ZMod L) = 2 from rfl] at h1
    exact h1.trans (by simp)
  · set k := (v' 0 - v 0).val with hk
    have h1 : v' = fun i ↦ v i + k := funOne_ext (by
      rw [hk, ZMod.natCast_zmod_val]; ring)
    have h2 := colour_add_nat hs v k
    rw [← h1, hv, hv'] at h2
    have h3 : k % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · exact h
      · rw [h] at h2; exact absurd h2 (by decide)
    refine ⟨k / 2, ?_⟩
    have h4 : ∀ m : ℕ, (Equiv.addRight fun _ : Fin 1 ↦ (2 : ZMod L))^[m] v =
        fun i ↦ v i + ((2 * m : ℕ) : ZMod L) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        refine funOne_ext ?_
        change v 0 + ((2 * m : ℕ) : ZMod L) + 2 = v 0 + ((2 * (m + 1) : ℕ) : ZMod L)
        push_cast; ring
    rw [h4, h1, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)]
  · have h1 : v 0 + 2 = v 0 := congrFun h 0
    have h2 : ((2 : ℕ) : ZMod L) = 0 := by
      rw [add_eq_left] at h1
      exact h1
    have h3 := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
    omega

/-- **The ring `ℤ/L` with `4 ∣ L`** has the alternating filling. -/
theorem isRing_torus [NeZero L] (hL : 4 ∣ L) :
    IsRing (hypercubicTorus L 1) s (Equiv.addRight fun _ ↦ 2) (ringLink 0) (ringLink 1)
      (ringFilling hL) where
  toIsWallRing := isWallRing_torus hs (by have := Nat.le_of_dvd (NeZero.pos L) hL; omega)
  alternating v _ := by
    have h1 : ZMod.castHom hL (ZMod 4) (((Equiv.addRight fun _ : Fin 1 ↦ (2 : ZMod L)) v) 0) =
        ZMod.castHom hL (ZMod 4) (v 0) + 2 := by
      change ZMod.castHom hL (ZMod 4) (v 0 + 2) = _
      rw [map_add, map_ofNat]
    rw [ringFilling, ringFilling, h1]
    generalize ZMod.castHom hL (ZMod 4) (v 0) = x
    revert x
    decide

end Torus

namespace MatterSites

/-- Half of the free vertices are full in the alternating filling of a ring. -/
theorem IsRing.two_mul_freeNumber {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] {Λ : Lattice V E} {s : V → Bool} {σ : Equiv.Perm V} {e₁ e₂ : V → E} {ν₀ : V → Bool}
    (hR : IsRing Λ s σ e₁ e₂ ν₀) :
    2 * freeNumber s ν₀ = (Finset.univ.filter fun v ↦ s v = false).card := by
  have h1 := hR.fullNumber_xor true
  rw [fullNumber_eq, fullNumber_eq] at h1
  have h2 := freeNumber_not_add (s := s) ν₀
  simp only [Bool.xor_true] at h1
  omega

section Wall

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {Ji m₀ : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}
  [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {J : ℝ} {r : V ↪ ℕ}
  {hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J} [Fintype P] {κ₁ W : ℝ}

/-- **The energies of the fillings of a ring as energies of walls**, with `h = N ξ - κ₁`. -/
theorem HasFillingEnergy.wall (hE : HasFillingEnergy r hm b plaq β t κ₁ W)
    (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = 2)
    {σ : Equiv.Perm V} {e₁ e₂ : V → E} (hR : IsWallRing Λ s σ e₁ e₂) (ξ : ℝ)
    (ν : V → Bool) :
    fillingEnergy b plaq β t r hm ν - ξ * (Fintype.card n * fullNumber s ν) =
      fillingEnergy b plaq β t r hm (fun _ ↦ false) -
          ξ * (Fintype.card n * (Finset.univ.filter fun v ↦ s v = true).card) -
          (Fintype.card n * ξ - κ₁) / 2 * (Finset.univ.filter fun v ↦ s v = true).card +
        ∑ z, if s z = true then wallValue (Fintype.card n * ξ - κ₁) W (fullNeighbours Λ s ν z)
          else 0 := by
  have h1 : (((2 * freeNumber s ν : ℕ)) : ℝ) = ∑ z, (fullNeighbours Λ s ν z : ℝ) := by
    rw [← sum_fullNeighbours hm.bipartite hq ν]; push_cast; rfl
  set h := Fintype.card n * ξ - κ₁ with hh
  have h2 : ∀ z, (if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0) =
      h / 2 * (if s z = true then 1 else 0) - h / 2 * (fullNeighbours Λ s ν z : ℝ) +
        W * ((fullNeighbours Λ s ν z).choose 2 : ℝ) := fun z ↦ by
    by_cases hz : s z = true
    · have h3 := hR.fullNeighbours_le ν hz
      rw [ite_eq_left hz, ite_eq_left hz]
      generalize fullNeighbours Λ s ν z = k at h3
      interval_cases k <;> simp [wallValue]; ring
    · have h3 : fullNeighbours Λ s ν z = 0 := by
        rw [fullNeighbours, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro e - ⟨h4, -⟩
        exact hz (h4 ▸ s_fullEnd hm.bipartite e)
      rw [ite_eq_right hz, ite_eq_right hz, h3]
      simp
  have h3 : (((Finset.univ.filter fun v ↦ s v = true).card : ℕ) : ℝ) =
      ∑ v, if s v = true then (1 : ℝ) else 0 := by simp
  rw [hE.eq ν, fullNumber_eq, Finset.sum_congr rfl fun z _ ↦ h2 z, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← h1, ← h3]
  push_cast
  rw [hh]
  ring

end Wall

end MatterSites

end YangMills

end LGT

end
