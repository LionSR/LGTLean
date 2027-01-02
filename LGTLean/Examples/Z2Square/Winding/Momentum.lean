/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Winding.GaugeTower
import LGTLean.Examples.Z2Square.Winding.Translation

/-!
# Excited levels with given momenta in the `ℤ₂` gauge theory

Consider the `ℤ₂` gauge theory `a Σ_e (1 - X_e) - b Σ_p W_p` on the gauge-invariant states of the
`L × L` torus, in the sector with the values `s = (s₁, s₂)` of the two 't Hooft loops. The
translations by one step in the two directions commute with the Hamiltonian and with the loops. We
define what it means that the sector contains excited states with given eigenvalues `z`, `w` of
the two translations and given upper bounds for the energy above the lowest energy of the sector,
and transfer such states from the dual Ising model.

In the dual model the couplings have the sign `-1` across a line for every nontrivial component of
`s`, and the translation in such a direction `μ` is combined with the reversal of the spins that
cross the line (`LGT.Ising.spinTranslation`). Its `L`-th power is the reversal of all spins. So an
odd eigenfunction has an eigenvalue `z` with `z^L = -1`. The gauge theory corresponds to the even
functions, and the even powers `z², z⁴, …` are the eigenvalues of the translation there.

## Main definitions

* `LGT.Z2.RealizesMomenta`: orthonormal excited states with given eigenvalues of the translations.
* `LGT.Z2.HasSectorMomenta`: a lower bound for the number of different pairs of eigenvalues of the
  translations in a window above the lowest energy.
* `LGT.Z2.IsSectorProgression`, `LGT.Z2.HasSectorProgression`: excited states with the momenta
  `p, 2p, …, m p` and energies of at most `A k²` above the lowest one for the momentum `k p`.

## Main results

* `LGT.Z2.realizesMomenta_of_even`: the transfer by duality.
* `LGT.Z2.HasSectorProgression.momenta`, `LGT.Z2.HasSectorMomenta.tower`: a progression gives `m`
  different momenta, and these give as many levels.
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
/-- There are orthonormal excited states `v_j` in the sector `s` such that the translation by one
step in the direction `μ` has the eigenvalue `z_j` and the one in the other direction the
eigenvalue `w_j` on `v_j`, and the energy of `v_j` exceeds the lowest energy of the sector by at
most `u_j`. -/
def RealizesMomenta (a b : ℝ) (s : ℤˣ × ℤˣ) (μ : Fin 2)
    (u : Fin m → ℝ) (z w : Fin m → ℂ) : Prop :=
  ∃ v : Fin m → 𝓗, IsSectorTower L a b s u v ∧
    ∀ j, translate (-axisStep L μ) (v j) = z j • v j ∧
      translate (-axisStep L (μ + 1)) (v j) = w j • v j

variable (L) in
/-- The sector `s` contains excited states with at least `k` different pairs of eigenvalues of the
two translations, with energies in `(E, E + u]`, `E` the lowest energy of the sector. The
eigenvalues of the translation in the direction `μ`, in which `s` is nontrivial, are different
from one. -/
def HasSectorMomenta (a b : ℝ) (s : ℤˣ × ℤˣ) (k u : ℝ) : Prop :=
  ∃ (μ : Fin 2) (m : ℕ) (z w : Fin m → ℂ), (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1 ∧
    k ≤ m ∧ Function.Injective (fun j ↦ (z j, w j)) ∧ (∀ j, z j ≠ 1) ∧
    RealizesMomenta L a b s μ (fun _ ↦ u) z w

variable (L) in
/-- The sector `s`, nontrivial in the direction `μ`, contains orthonormal excited states
`v_1, …, v_m` such that the two translations have the eigenvalues `z^{2k}` and `w^{2k}` on `v_k`,
and the energy of `v_k` exceeds the lowest one by at most `A k²`. Here `z^L = -1`,
`m |z - 1| < 2`, and the numbers `z^{2k}`, `1 ≤ k ≤ m`, are different from each other and from
one. -/
def IsSectorProgression (a b : ℝ) (s : ℤˣ × ℤˣ) (μ : Fin 2) (z w : ℂ) (m : ℕ) (A : ℝ) : Prop :=
  (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1 ∧
    ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z ^ L = -1 ∧ (m : ℝ) * ‖z - 1‖ < 2 ∧
    Function.Injective (fun j : Fin m ↦ z ^ (2 * (j.val + 1))) ∧
    (∀ j : Fin m, z ^ (2 * (j.val + 1)) ≠ 1) ∧
    RealizesMomenta L a b s μ (fun j : Fin m ↦ A * (j.val + 1 : ℝ) ^ 2)
      (fun j ↦ z ^ (2 * (j.val + 1))) (fun j ↦ w ^ (2 * (j.val + 1)))

variable (L) in
/-- There is a family as in `LGT.Z2.IsSectorProgression` for some direction `μ` and some `z` and
`w`, which may depend on `L`. -/
def HasSectorProgression (a b : ℝ) (s : ℤˣ × ℤˣ) (m : ℕ) (A : ℝ) : Prop :=
  ∃ (μ : Fin 2) (z w : ℂ), IsSectorProgression L a b s μ z w m A

variable {a b k u A A' : ℝ} {s : ℤˣ × ℤˣ} {μ : Fin 2} {i : (Fin 2 → ZMod L) → ℤ₂}

/-- States with `k` different pairs of momenta are `k` levels. -/
theorem HasSectorMomenta.tower (h : HasSectorMomenta L a b s k u) :
    HasSectorTower L a b s k u := by
  obtain ⟨_, m, z, w, _, hm, _, _, v, hv, _⟩ := h
  exact ⟨m, v, hm, hv⟩

/-- The constant `A` in the bounds of the energies may be increased. -/
theorem HasSectorProgression.mono (h : HasSectorProgression L a b s m A) (hle : A ≤ A') :
    HasSectorProgression L a b s m A' := by
  obtain ⟨μ, z, w, hs, hz, hw, ht, hM, hi, hn, v, hv, hp⟩ := h
  exact ⟨μ, z, w, hs, hz, hw, ht, hM, hi, hn, v,
    hv.mono (fun _ ↦ mul_le_mul_of_nonneg_right hle (sq_nonneg _)), hp⟩

/-- A progression of `m` momenta gives `m` different momenta in the window of width `A m²`. -/
theorem HasSectorProgression.momenta (h : HasSectorProgression L a b s m A) (hA : 0 ≤ A) :
    HasSectorMomenta L a b s m (A * (m : ℝ) ^ 2) := by
  obtain ⟨μ, z, w, hs, _, _, _, _, hi, hn, v, hv, hp⟩ := h
  refine ⟨μ, m, fun j ↦ z ^ (2 * (j.val + 1)), fun j ↦ w ^ (2 * (j.val + 1)), hs, le_rfl,
    fun j l h ↦ hi (congrArg Prod.fst h), hn, v, hv.mono ?_, hp⟩
  intro j
  have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  gcongr

/-- Orthonormal even eigenvectors of the dual model with the signs `s`, above its lowest energy by
more than zero and at most `B_j`, with the eigenvalues `z_j` and `w_j` of the two translations of
the spins, give orthonormal excited states of the sector `s` of the gauge theory with the same
bounds and the same eigenvalues of the translations of the links. -/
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
