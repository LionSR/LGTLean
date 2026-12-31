/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeDualEnergies
import LGTLean.Examples.SeamBox
import Mathlib.Algebra.CharP.Two

/-!
# The `ℤ₂` gauge theory in two dimensions as an Ising model in space and time

On the torus `(ℤ/L)²` every link is in two plaquettes, so the dual spins of
`LGTLean/Examples/IsingGaugeDuality.lean` are those of an Ising model on the torus
`(ℤ/L)² × ℤ/(n + 1)` (`LGT.Ising.Box`), with one coupling in space and one in time
(`LGT.GroupElement.dualSum_plane`). The links of a straight path are a seam of reversed signs
(`LGT.GroupElement.dualSum_straight`), and its boundary is the pair of its ends
(`LGT.GroupElement.linkBoundary_straight`).
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

open Ising

local notation "ℤ₂" => Multiplicative (ZMod 2)

/-- The sides of the torus in space and time. -/
def sides (L N : ℕ) : Option (Fin 2) → ℕ
  | none => N
  | some _ => L

instance (L N : ℕ) [NeZero L] [NeZero N] : ∀ i, NeZero (sides L N i)
  | none => ‹NeZero N›
  | some _ => ‹NeZero L›

variable {L : ℕ} [NeZero L]

/-- The plaquettes of the torus. -/
abbrev PlaneSquare (L : ℕ) : Type := (Fin 2 → ZMod L) × {μν : Fin 2 × Fin 2 // μν.1 < μν.2}

/-- The plane. -/
def thePlane : {μν : Fin 2 × Fin 2 // μν.1 < μν.2} := ⟨(0, 1), by decide⟩

theorem eq_thePlane (q : {μν : Fin 2 × Fin 2 // μν.1 < μν.2}) : q = thePlane := by
  revert q
  decide

/-- The links of a plaquette. -/
def squareLinks (L : ℕ) (p : PlaneSquare L) : Finset ((Fin 2 → ZMod L) × Fin 2) :=
  symmDiff (symmDiff {(p.1, 0)} {(p.1 + Pi.single 0 1, 1)})
    (symmDiff {(p.1 + Pi.single 1 1, 0)} {(p.1, 1)})

theorem sgn_holonomy_square (p : PlaneSquare L) (U : (Fin 2 → ZMod L) × Fin 2 → ℤ₂) :
    sgn ((QuantumDouble.hypercubicPlaquettes L 2 p).2.holonomy U) =
      spin (squareLinks L p) fun e ↦ signEquiv (U e) := by
  obtain ⟨v, q⟩ := p
  rw [eq_thePlane q, QuantumDouble.hypercubicPlaquettes, holonomy_hypercubicPlaquette, squareLinks,
    ← spin_mul_spin, ← spin_mul_spin, ← spin_mul_spin, thePlane, sgn_mul, sgn_mul, sgn_mul,
    sgn_inv, sgn_inv]
  simp only [spin, prod_singleton, sgn]
  ring

theorem linkBoundary_single {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Λ : Lattice V E) (e : E) :
    linkBoundary Λ (Pi.single e 1) = Pi.single (Λ.src e) 1 + Pi.single (Λ.dst e) 1 := by
  rw [linkBoundary, sum_eq_single e]
  · simp
  · intro e' _ h
    rw [Pi.single_eq_of_ne h, zero_smul]
  · exact fun h ↦ (h (mem_univ e)).elim

theorem linkBoundary_square (p : PlaneSquare L) :
    linkBoundary (hypercubicTorus L 2) (fun e ↦ incidence (squareLinks L) e p) = 0 := by
  have h1 : (fun e ↦ incidence (squareLinks L) e p) = indicatorTwo (squareLinks L p) := rfl
  rw [h1, squareLinks, indicatorTwo_symmDiff, indicatorTwo_symmDiff, indicatorTwo_symmDiff]
  simp only [indicatorTwo_singleton, linkBoundary_add, linkBoundary_single]
  simp only [add_right_comm p.1 (Pi.single 1 1) (Pi.single 0 1)]
  funext w
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize (Pi.single p.1 1 : (Fin 2 → ZMod L) → ZMod 2) w = a
  generalize (Pi.single (p.1 + Pi.single 0 1) 1 : (Fin 2 → ZMod L) → ZMod 2) w = b
  generalize (Pi.single (p.1 + Pi.single 1 1) 1 : (Fin 2 → ZMod L) → ZMod 2) w = c
  generalize (Pi.single (p.1 + Pi.single 0 1 + Pi.single 1 1) 1 :
    (Fin 2 → ZMod L) → ZMod 2) w = d
  revert a b c d
  decide

/-! ### The dual lattice -/

/-- The plaquettes at the different times are the vertices of a torus in three dimensions. -/
def boxEquiv (L n : ℕ) : PlaneSquare L × Fin (n + 1) ≃ Box (sides L (n + 1)) where
  toFun q := fun
    | none => q.2
    | some μ => q.1.1 μ
  invFun v := ((fun μ ↦ v (some μ), thePlane), v none)
  left_inv q := by
    obtain ⟨⟨v, q⟩, i⟩ := q
    rw [eq_thePlane q]
  right_inv v := by
    funext i
    rcases i with - | μ <;> rfl

/-- The links and the plaquettes at the different times are the links of this torus. -/
def boxLinkEquiv (L n : ℕ) : (((Fin 2 → ZMod L) × Fin 2) × Fin (n + 1)) ⊕
    (PlaneSquare L × Fin (n + 1)) ≃ Box (sides L (n + 1)) × Option (Fin 2) where
  toFun
    | .inl q => (boxEquiv L n ((q.1.1 - Pi.single (q.1.2 + 1) 1, thePlane), q.2), some (q.1.2 + 1))
    | .inr q => (boxEquiv L n (q.1, q.2 - 1), none)
  invFun
    | (v, none) => .inr (((boxEquiv L n).symm v).1, ((boxEquiv L n).symm v).2 + 1)
    | (v, some ν) => .inl ((((boxEquiv L n).symm v).1.1 + Pi.single ν 1, ν + 1),
        ((boxEquiv L n).symm v).2)
  left_inv := by
    have h : ∀ μ : Fin 2, μ + 1 + 1 = μ := by decide
    rintro (⟨⟨v, μ⟩, i⟩ | ⟨p, i⟩)
    · simp only [Equiv.symm_apply_apply, sub_add_cancel, h]
    · simp only [Equiv.symm_apply_apply, sub_add_cancel]
  right_inv := by
    have h : ∀ μ : Fin 2, μ + 1 + 1 = μ := by decide
    rintro ⟨v, - | ν⟩
    · simp only [add_sub_cancel_right, Prod.mk.eta, Equiv.apply_symm_apply]
    · simp only [h, add_sub_cancel_right]
      refine Prod.ext ?_ rfl
      funext j
      rcases j with - | μ <;> rfl

theorem boxEquiv_sub_single (n : ℕ) (v : Fin 2 → ZMod L) (i : Fin (n + 1)) (ν : Fin 2) :
    boxEquiv L n ((v - Pi.single ν 1, thePlane), i) + Pi.single (some ν) 1 =
      boxEquiv L n ((v, thePlane), i) := by
  funext j
  rcases j with - | μ
  · rw [Pi.add_apply, Pi.single_eq_of_ne (by simp), add_zero]
    rfl
  · rw [Pi.add_apply]
    change (v - Pi.single ν 1 : Fin 2 → ZMod L) μ + _ = v μ
    rw [Pi.sub_apply]
    by_cases h : μ = ν
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact sub_add_cancel (v μ) (1 : ZMod L)
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by simpa using h), sub_zero]
      exact add_zero (v μ)

theorem boxEquiv_time (n : ℕ) (p : PlaneSquare L) (i : Fin (n + 1)) :
    boxEquiv L n (p, i - 1) + Pi.single none 1 = boxEquiv L n (p, i) := by
  funext j
  rcases j with - | μ
  · rw [Pi.add_apply, Pi.single_eq_same]
    exact sub_add_cancel i 1
  · rw [Pi.add_apply, Pi.single_eq_of_ne (by simp), add_zero]
    rfl

/-- The dual sets are pairs of neighbours. -/
theorem spin_dualSets (n : ℕ) (σ : Box (sides L (n + 1)) → ℤˣ)
    (z : (((Fin 2 → ZMod L) × Fin 2) × Fin (n + 1)) ⊕ (PlaneSquare L × Fin (n + 1))) :
    spin (dualSets (squareLinks L) n z) (fun q ↦ σ (boxEquiv L n q)) =
      spin (symmDiff {bsrc _ (boxLinkEquiv L n z)} {bdst _ (boxLinkEquiv L n z)}) σ := by
  rw [← spin_mul_spin]
  rcases z with ⟨⟨v, μ⟩, i⟩ | ⟨p, i⟩
  · have h1 : dualSets (squareLinks L) n (.inl ((v, μ), i)) =
        symmDiff {((v - Pi.single (μ + 1) 1, thePlane), i)} {((v, thePlane), i)} := by
      ext ⟨⟨w, q⟩, j⟩
      rw [eq_thePlane q]
      have h2 : ∀ (u : Fin 2 → ZMod L) (ρ : Fin 2), v = u + Pi.single ρ 1 ↔
          u = v - Pi.single ρ 1 := fun u ρ ↦ ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
      fin_cases μ
      · simp only [dualSets, mem_filter, mem_univ, true_and, squareLinks, mem_symmDiff,
          mem_singleton, Prod.mk.injEq, and_true, h2, Fin.zero_eta, Fin.isValue, zero_ne_one,
          and_false, zero_add]
        rw [@eq_comm _ v w]
        generalize (w = v - Pi.single 1 1) = p₁
        tauto
      · simp only [dualSets, mem_filter, mem_univ, true_and, squareLinks, mem_symmDiff,
          mem_singleton, Prod.mk.injEq, and_true, h2, Fin.mk_one, Fin.isValue, one_ne_zero,
          and_false, show (1 : Fin 2) + 1 = 0 by decide]
        rw [@eq_comm _ v w]
        generalize (w = v - Pi.single 0 1) = p₁
        tauto
    rw [h1, ← spin_mul_spin]
    simp only [spin, prod_singleton]
    have h3 : bdst (sides L (n + 1)) (boxLinkEquiv L n (.inl ((v, μ), i))) =
        boxEquiv L n ((v, thePlane), i) := boxEquiv_sub_single n v i (μ + 1)
    rw [h3]
    rfl
  · rw [dualSets, ← spin_mul_spin, mul_comm]
    simp only [spin, prod_singleton]
    have h3 : bdst (sides L (n + 1)) (boxLinkEquiv L n (.inr (p, i))) = boxEquiv L n (p, i) :=
      boxEquiv_time n p i
    rw [h3]
    rfl

/-- The coupling `tanh(s)` of the dual spins in space, with `e^{-2s}` for the electric term. -/
def spaceCoupling (s : ℝ) : ℝ := (1 - Real.exp (-(2 * s))) / (1 + Real.exp (-(2 * s)))

/-- The coupling `e^{-2r}` of the dual spins in time, with `tanh(r)` for the magnetic term. -/
def timeCoupling (r : ℝ) : ℝ := (1 - Real.tanh r) / (1 + Real.tanh r)

/-- The couplings in space and time. -/
def planeCoupling (s r : ℝ) : Option (Fin 2) → ℝ
  | none => timeCoupling r
  | some _ => spaceCoupling s

/-- **The dual partition function in the plane** is that of an Ising model on a torus in three
dimensions. -/
theorem dualSum_plane (n : ℕ) (β₀ a β : ℝ) (h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2)
    {J : Box (sides L (n + 1)) × Option (Fin 2) → ℤˣ}
    (hJ : ∀ q, J (boxLinkEquiv L n (.inl q)) = signTwo (h q.1))
    (hJ' : ∀ q, J (boxLinkEquiv L n (.inr q)) = 1) :
    dualSum (squareLinks L) n (stepCouplings _ (PlaneSquare L) n β₀ a β) h 0 =
      ∑ σ, coupledWeight (fun e ↦ symmDiff {bsrc _ e} {bdst _ e})
        (fun e ↦ sgnR (J e) * dirCoupling (sides L (n + 1))
          (planeCoupling (((n + 1 : ℕ) : ℝ)⁻¹ * (β₀ * a))
            (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * -(β₀ * β)))) e) σ := by
  rw [dualSum, ← Equiv.sum_comp ((boxEquiv L n).arrowCongr (Equiv.refl ℤˣ)).symm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [coupledWeight, coupledWeight, ← Equiv.prod_comp (boxLinkEquiv L n)]
  refine prod_congr rfl fun z _ ↦ ?_
  have h1 := spin_dualSets n σ z
  have h2 : (((boxEquiv L n).arrowCongr (Equiv.refl ℤˣ)).symm σ) = fun q ↦ σ (boxEquiv L n q) := rfl
  rw [h2, h1]
  congr 2
  rcases z with q | q
  · rw [hJ]
    rfl
  · rw [hJ']
    have h3 : dualSign n h 0 (.inr q : (((Fin 2 → ZMod L) × Fin 2) × Fin (n + 1)) ⊕ _) = 1 := by
      simp [dualSign, signTwo]
    rw [h3]
    rfl

/-! ### Straight paths -/

/-- The links of the straight path of length `r` from `x` in the direction `μ`. -/
def straight (x : Fin 2 → ZMod L) (μ : Fin 2) (r : ℕ) (e : (Fin 2 → ZMod L) × Fin 2) : ZMod 2 :=
  if e.2 = μ ∧ e.1 (μ + 1) = x (μ + 1) ∧ (e.1 μ - x μ).val < r then 1 else 0

theorem straight_succ (x : Fin 2 → ZMod L) (μ : Fin 2) {r : ℕ} (hr : r < L) :
    straight x μ (r + 1) = straight x μ r + Pi.single (x + Pi.single μ (r : ZMod L), μ) 1 := by
  funext ⟨v, ρ⟩
  have hne : ∀ μ : Fin 2, μ + 1 ≠ μ := by decide
  have h1 : (v, ρ) = (x + Pi.single μ (r : ZMod L), μ) ↔
      ρ = μ ∧ v (μ + 1) = x (μ + 1) ∧ (v μ - x μ).val = r := by
    rw [Prod.mk.injEq, and_comm]
    refine and_congr_right fun _ ↦ ?_
    have h2 : v = x + Pi.single μ (r : ZMod L) ↔ v (μ + 1) = x (μ + 1) ∧ v μ = x μ + r := by
      constructor
      · rintro rfl
        rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hne μ), add_zero]
        exact ⟨rfl, rfl⟩
      · rintro ⟨h3, h4⟩
        funext j
        have h5 : ∀ j μ : Fin 2, j = μ ∨ j = μ + 1 := by decide
        rcases h5 j μ with rfl | rfl
        · rw [h4, Pi.add_apply, Pi.single_eq_same]
        · rw [h3, Pi.add_apply, Pi.single_eq_of_ne (hne μ), add_zero]
    rw [h2]
    refine and_congr_right fun _ ↦ ?_
    rw [← sub_eq_iff_eq_add']
    constructor
    · intro h
      rw [h, ZMod.val_natCast_of_lt hr]
    · intro h
      rw [← h, ZMod.natCast_zmod_val]
  rw [Pi.add_apply, Pi.single_apply]
  simp only [h1, straight]
  by_cases h3 : ρ = μ ∧ v (μ + 1) = x (μ + 1)
  · simp only [h3.1, h3.2, true_and]
    rcases Nat.lt_trichotomy (v μ - x μ).val r with h4 | h4 | h4
    · rw [ite_eq_left (by omega), ite_eq_left h4, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h4, zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right fun h ↦ h3 ⟨h.1, h.2.1⟩, ite_eq_right fun h ↦ h3 ⟨h.1, h.2.1⟩,
      ite_eq_right fun h ↦ h3 ⟨h.1, h.2.1⟩, add_zero]

/-- **The ends of a straight path.** -/
theorem linkBoundary_straight (x : Fin 2 → ZMod L) (μ : Fin 2) {r : ℕ} (hr : r ≤ L) :
    linkBoundary (hypercubicTorus L 2) (straight x μ r) =
      pairCharge x (x + Pi.single μ (r : ZMod L)) := by
  induction r with
  | zero =>
    have h1 : straight x μ 0 = 0 := by
      funext e
      simp [straight]
    rw [h1, Nat.cast_zero, Pi.single_zero, add_zero, pairCharge]
    funext v
    rw [Pi.add_apply, CharTwo.add_self_eq_zero]
    simp [linkBoundary]
  | succ r ih =>
    rw [straight_succ x μ hr, linkBoundary_add, ih (by omega), linkBoundary_single]
    have h1 : (hypercubicTorus L 2).dst (x + Pi.single μ (r : ZMod L), μ) =
        x + Pi.single μ ((r + 1 : ℕ) : ZMod L) := by
      change x + Pi.single μ (r : ZMod L) + Pi.single μ 1 = _
      rw [add_assoc, ← Pi.single_add]
      push_cast
      rfl
    have h2 : (hypercubicTorus L 2).src (x + Pi.single μ (r : ZMod L), μ) =
        x + Pi.single μ (r : ZMod L) := rfl
    rw [h1, h2, pairCharge, pairCharge]
    funext v
    simp only [Pi.add_apply]
    generalize (Pi.single x 1 : (Fin 2 → ZMod L) → ZMod 2) v = a
    generalize (Pi.single (x + Pi.single μ (r : ZMod L)) 1 : (Fin 2 → ZMod L) → ZMod 2) v = b
    generalize (Pi.single (x + Pi.single μ ((r + 1 : ℕ) : ZMod L)) 1 :
      (Fin 2 → ZMod L) → ZMod 2) v = c
    revert a b c
    decide

/-- **A straight path is a seam of the dual spins.** -/
theorem dualSum_straight (n : ℕ) (β₀ a β : ℝ) (x : Fin 2 → ZMod L) (μ : Fin 2) (r : ℕ) :
    dualSum (squareLinks L) n (stepCouplings _ (PlaneSquare L) n β₀ a β) (straight x μ r) 0 =
      ∑ σ, coupledWeight (fun e ↦ symmDiff {bsrc _ e} {bdst _ e})
        (fun e ↦ sgnR (seamSign (some μ) (some (μ + 1)) (boxEquiv L n ((x, thePlane), 0)) r e) *
          dirCoupling (sides L (n + 1)) (planeCoupling (((n + 1 : ℕ) : ℝ)⁻¹ * (β₀ * a))
            (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * -(β₀ * β)))) e) σ := by
  refine dualSum_plane n β₀ a β _ (fun ⟨⟨v, ρ⟩, i⟩ ↦ ?_) fun q ↦ ite_eq_right fun h ↦ by
    simp [boxLinkEquiv] at h
  have hinj : ∀ ρ μ : Fin 2, ρ + 1 = μ + 1 ↔ ρ = μ := by decide
  have hne : ∀ μ : Fin 2, μ ≠ μ + 1 := by decide
  have h1 : (some (ρ + 1) = some (μ + 1) ∧
      (v - Pi.single (ρ + 1) 1 : Fin 2 → ZMod L) (μ + 1) + 1 = x (μ + 1) ∧
        ((v - Pi.single (ρ + 1) 1 : Fin 2 → ZMod L) μ - x μ).val < r) ↔
      ρ = μ ∧ v (μ + 1) = x (μ + 1) ∧ (v μ - x μ).val < r := by
    rw [Option.some.injEq, hinj]
    refine and_congr_right fun h ↦ ?_
    subst h
    rw [Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hne ρ), sub_zero,
      sub_add_cancel]
  change (if (some (ρ + 1) = some (μ + 1) ∧
      (v - Pi.single (ρ + 1) 1 : Fin 2 → ZMod L) (μ + 1) + 1 = x (μ + 1) ∧
        ((v - Pi.single (ρ + 1) 1 : Fin 2 → ZMod L) μ - x μ).val < r) then (-1 : ℤˣ) else 1) =
    signTwo (if ρ = μ ∧ v (μ + 1) = x (μ + 1) ∧ (v μ - x μ).val < r then 1 else 0)
  by_cases h2 : ρ = μ ∧ v (μ + 1) = x (μ + 1) ∧ (v μ - x μ).val < r
  · rw [ite_eq_left (h1.2 h2), ite_eq_left h2]
    rfl
  · rw [ite_eq_right (mt h1.1 h2), ite_eq_right h2]
    rfl

/-- The dual partition function without reversed signs. -/
theorem dualSum_plane_zero (n : ℕ) (β₀ a β : ℝ) :
    dualSum (squareLinks L) n (stepCouplings _ (PlaneSquare L) n β₀ a β) 0 0 =
      ∑ σ, Ising.weight (bsrc _) (bdst _) (dirCoupling (sides L (n + 1))
        (planeCoupling (((n + 1 : ℕ) : ℝ)⁻¹ * (β₀ * a))
          (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * -(β₀ * β))))) σ := by
  rw [dualSum_plane n β₀ a β 0 (J := fun _ ↦ 1) (fun _ ↦ rfl) fun _ ↦ rfl]
  simp only [sgnR, Units.val_one, Int.cast_one, one_mul]
  rfl

end GroupElement

end LGT

end
