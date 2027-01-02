/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Winding.GaugeTower
import LGTLean.Examples.Z2Square.Winding.Translation

/-!
# Physical excitations with prescribed crystal momenta

The pair of characters refers to ordinary translations of the links.
We put a direction μ of negative boundary sign first. A mode odd under
global spin reversal gives even powers of the two characters. Successive
powers give a progression in momentum, with a quadratic upper bound on
the energy measured from the bottom of the same winding sector.
-/

open Matrix

noncomputable section

namespace LGT.Z2

open GroupElement Ising Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L m : ℕ} [NeZero L]
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

variable (L) in
/-- Each pair of characters occurs with a physical excitation at
most the specified height above the sector ground energy. -/
def RealizesMomenta (a b : ℝ) (s : ℤˣ × ℤˣ) (μ : Fin 2)
    (u : Fin m → ℝ) (z w : Fin m → ℂ) : Prop :=
  ∃ v : Fin m → 𝓗, IsSectorTower L a b s u v ∧
    ∀ j, translate (-axisStep L μ) (v j) = z j • v j ∧
      translate (-axisStep L (μ + 1)) (v j) = w j • v j

variable (L) in
/-- A lower bound for the number of distinct pairs of translation
characters represented in the given open-closed energy interval. -/
def HasSectorMomenta (a b : ℝ) (s : ℤˣ × ℤˣ) (k u : ℝ) : Prop :=
  ∃ (μ : Fin 2) (m : ℕ) (z w : Fin m → ℂ), (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1 ∧
    k ≤ m ∧ Function.Injective (fun j ↦ (z j, w j)) ∧ (∀ j, z j ≠ 1) ∧
    RealizesMomenta L a b s μ (fun _ ↦ u) z w

variable (L) in
/-- A single family with the k-th momentum equal to k times the
first, and an energy increment of at most A k², for 1 ≤ k ≤ m. -/
def IsSectorProgression (a b : ℝ) (s : ℤˣ × ℤˣ) (μ : Fin 2) (z w : ℂ) (m : ℕ) (A : ℝ) : Prop :=
  (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1 ∧
    ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z ^ L = -1 ∧ (m : ℝ) * ‖z - 1‖ < 2 ∧
    Function.Injective (fun j : Fin m ↦ z ^ (2 * (j.val + 1))) ∧
    (∀ j : Fin m, z ^ (2 * (j.val + 1)) ≠ 1) ∧
    RealizesMomenta L a b s μ (fun j : Fin m ↦ A * (j.val + 1 : ℝ) ^ 2)
      (fun j ↦ z ^ (2 * (j.val + 1))) (fun j ↦ w ^ (2 * (j.val + 1)))

variable (L) in
/-- Existence of a progression, allowing its direction and step to depend
on the state and on the circumference. -/
def HasSectorProgression (a b : ℝ) (s : ℤˣ × ℤˣ) (m : ℕ) (A : ℝ) : Prop :=
  ∃ (μ : Fin 2) (z w : ℂ), IsSectorProgression L a b s μ z w m A

variable {a b k u A A' : ℝ} {s : ℤˣ × ℤˣ} {μ : Fin 2} {i : (Fin 2 → ZMod L) → ℤ₂}

theorem HasSectorMomenta.tower (h : HasSectorMomenta L a b s k u) :
    HasSectorTower L a b s k u := by
  obtain ⟨_, m, z, w, _, hm, _, _, v, hv, _⟩ := h
  exact ⟨m, v, hm, hv⟩

theorem HasSectorProgression.mono (h : HasSectorProgression L a b s m A) (hle : A ≤ A') :
    HasSectorProgression L a b s m A' := by
  obtain ⟨μ, z, w, hs, hz, hw, ht, hM, hi, hn, v, hv, hp⟩ := h
  exact ⟨μ, z, w, hs, hz, hw, ht, hM, hi, hn, v,
    hv.mono (fun _ ↦ mul_le_mul_of_nonneg_right hle (sq_nonneg _)), hp⟩

theorem HasSectorProgression.momenta (h : HasSectorProgression L a b s m A) (hA : 0 ≤ A) :
    HasSectorMomenta L a b s m (A * (m : ℝ) ^ 2) := by
  obtain ⟨μ, z, w, hs, _, _, _, _, hi, hn, v, hv, hp⟩ := h
  refine ⟨μ, m, fun j ↦ z ^ (2 * (j.val + 1)), fun j ↦ w ^ (2 * (j.val + 1)), hs, le_rfl,
    fun j l h ↦ hi (congrArg Prod.fst h), hn, v, hv.mono ?_, hp⟩
  intro j
  have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  gcongr

/-- Duality preserves both characters and all individual upper bounds. -/
theorem realizesMomenta_of_even (hb : 0 < b)
    (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    {v : Fin m → EuclideanSpace ℂ 𝒮} {e B : Fin m → ℝ} {z w : Fin m → ℂ}
    (ho : Orthonormal ℂ v)
    (hv : ∀ j, (∀ x, v j (flipAll x) = v j x) ∧
      -sectorEigenvalue a b ![s.2, s.1] i < e j ∧
      e j ≤ -sectorEigenvalue a b ![s.2, s.1] i + B j ∧
      toEuclideanLin (-((twistedMatrix (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ))) (v j) =
        (e j : ℂ) • v j)
    (ht : ∀ j x, v j (spinTranslation L ![s.2, s.1] μ x) = z j * v j x)
    (ht' : ∀ j x, v j (spinTranslation L ![s.2, s.1] (μ + 1) x) = w j * v j x) :
    RealizesMomenta L a b s μ B z w := by
  obtain ⟨c, hc⟩ := isSectorTower_of_even hb hi ho hv
  refine ⟨_, hc, fun j ↦ ?_⟩
  let y := dualFourierEquiv.symm (v j).ofLp
  have hy : dualFourier y = (v j).ofLp := dualFourierEquiv.apply_symm_apply _
  have h (ν : Fin 2) (r : ℂ) (hr : ∀ x, v j (spinTranslation L ![s.2, s.1] ν x) = r * v j x) :
      translate (-axisStep L ν) (c • torusDualityMap s y) = r • c • torusDualityMap s y := by
    rw [map_smul, translate_torusDualityMap s ν y (z := r) (by rw [hy]; exact hr), smul_comm]
  exact ⟨h μ _ (ht j), h (μ + 1) _ (ht' j)⟩

end LGT.Z2
