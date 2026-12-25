/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.SecondOrderAmplitude

/-!
# The quantum link model on four sites

Reflections, the hopping and the occupation of the model of `LGTLean.Models.QuantumLink.Defs` on the
ring with four sites, and the configurations that violate Gauss's law but have the total charge
zero (`LGT.QuantumLink.isRest_cases`): either no assisted pair creation or annihilation acts on them,
or they belong to a triple `u, c, c'`, where `u` has no particles, `c` and `c'` have two, the hopping
connects `u` with `c` and `c'`, and a reflection fixes `u` and exchanges `c` and `c'`. This is used in
`LGTLean.Models.QuantumLink.IndefiniteProtection`.

## Main definitions

* `LGT.QuantumLink.reflect`, `LGT.QuantumLink.reflectMatrix`.
* `LGT.QuantumLink.hopTotal`, `LGT.QuantumLink.occupationMatrix`, `LGT.QuantumLink.neighbours`.

## Main results

* `LGT.QuantumLink.hamiltonian_four` — the Hamiltonian in terms of the hopping and the occupation.
* `LGT.QuantumLink.hopTotal_mulVec`, `LGT.QuantumLink.isRest_cases`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace QuantumLink

/-! ### Reflections of the ring -/

section Reflection

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- A sum of moves commutes with a map of the configurations that permutes the moves. -/
theorem commute_sum_moveMatrix {J : Type*} [Fintype J] {f : J → C → Option C} {g : C → C}
    (σ : Equiv.Perm J) (h : ∀ j c, f (σ j) (g c) = (f j c).map g) :
    Commute (moveMatrix fun c ↦ some (g c)) (∑ j, moveMatrix (f j)) := by
  rw [commute_iff_eq, mul_sum, sum_mul, ← Equiv.sum_comp σ fun j ↦ moveMatrix (f j) * _]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [moveMatrix_mul, moveMatrix_mul]
  refine congrArg _ (funext fun c ↦ ?_)
  rw [Option.bind_some, h]
  cases f j c <;> rfl

/-- A diagonal matrix commutes with a map of the configurations that keeps its values. -/
theorem commute_moveMatrix_diagonal {d : C → ℂ} {g : C → C} (h : ∀ c, d (g c) = d c) :
    Commute (moveMatrix fun c ↦ some (g c)) (diagonal d) := by
  rw [commute_iff_eq]
  ext a b
  rw [mul_diagonal, diagonal_mul, moveMatrix, of_apply]
  split_ifs with h1
  · rw [← Option.some.inj h1, h, mul_comm]
  · simp

end Reflection

/-- The reflection of the ring with four sites about the site `j`. -/
def reflect (j : Fin 4) (c : Config 4) : Config 4 :=
  (fun l ↦ c.1 (j + j - 1 - l), fun i ↦ c.2 (j + j - i))

/-- The reflection as a matrix. -/
def reflectMatrix (j : Fin 4) : Matrix (Config 4) (Config 4) ℂ :=
  moveMatrix fun c ↦ some (reflect j c)

theorem reflect_reflect : ∀ j c, reflect j (reflect j c) = c := by decide +kernel

theorem reflect_hopMove : ∀ (j i : Fin 4) (c : Config 4),
    hopMove (j + j - 1 - i) (reflect j c) = (hopMove i c).map (reflect j) := by decide +kernel

theorem reflect_hopBack : ∀ (j i : Fin 4) (c : Config 4),
    hopBack (j + j - 1 - i) (reflect j c) = (hopBack i c).map (reflect j) := by decide +kernel

theorem reflect_pairMove : ∀ (v : Bool) (j i : Fin 4) (c : Config 4),
    pairMove (j + j - 1 - i) v (reflect j c) = (pairMove i v c).map (reflect j) := by
  decide +kernel

theorem reflect_setLink : ∀ (v : Bool) (j i : Fin 4) (c : Config 4),
    setLink (j + j - 1 - i) v (reflect j c) = (setLink i v c).map (reflect j) := by
  decide +kernel

theorem totalCharge_reflect : ∀ j c, totalCharge (reflect j c) = totalCharge c := by
  decide +kernel

/-- The number of occupied sites. -/
def occupation (c : Config 4) : ℤ := ∑ j, ((c.2 j).toNat : ℤ)

theorem occupation_reflect : ∀ j c, occupation (reflect j c) = occupation c := by
  decide +kernel

theorem gauss_reflect : ∀ j c,
    (∀ i, charge i (reflect j c) = 0) ↔ ∀ i, charge i c = 0 := by decide +kernel

/-- The sum of the assisted pair creations and annihilations on four sites. -/
def hopTotal : Matrix (Config 4) (Config 4) ℂ := ∑ j : Fin 4, (pairHop j + (pairHop j)ᴴ)

/-- The occupation as a matrix. -/
def occupationMatrix : Matrix (Config 4) (Config 4) ℂ := diagonal fun c ↦ (occupation c : ℂ)

theorem commute_reflect_hopTotal (j : Fin 4) : Commute (reflectMatrix j) hopTotal := by
  rw [hopTotal, sum_add_distrib, sum_congr rfl fun j _ ↦ conjTranspose_pairHop j,
    sum_congr rfl fun j _ ↦ pairHop_eq j]
  exact (commute_sum_moveMatrix (Equiv.subLeft (j + j - 1)) fun i c ↦ reflect_hopMove j i c).add_right
    (commute_sum_moveMatrix (Equiv.subLeft (j + j - 1)) fun i c ↦ reflect_hopBack j i c)

theorem commute_reflect_occupation (j : Fin 4) :
    Commute (reflectMatrix j) occupationMatrix :=
  commute_moveMatrix_diagonal fun c ↦ by rw [occupation_reflect]

theorem commute_reflect_errorTerm (j : Fin 4) :
    Commute (reflectMatrix j) (errorTerm 4) := by
  have h : errorTerm 4 = (∑ i : Fin 4, moveMatrix (pairMove i true) +
      ((1 / spinNorm : ℝ) : ℂ) • ∑ i : Fin 4, moveMatrix (setLink i true)) +
        (∑ i : Fin 4, moveMatrix (pairMove i false) +
          ((1 / spinNorm : ℝ) : ℂ) • ∑ i : Fin 4, moveMatrix (setLink i false)) := by
    rw [errorTerm_eq, conjTranspose_errorRaise, errorRaise,
      sum_congr rfl fun j _ ↦ conjTranspose_raiseLocal j]
    simp only [raiseLocal, sum_add_distrib, ← smul_sum, matterMove_mul_matterMove, linkMove]
  have h1 : ∀ v, Commute (reflectMatrix j) (∑ i : Fin 4, moveMatrix (pairMove i v)) := fun v ↦
    commute_sum_moveMatrix (Equiv.subLeft (j + j - 1)) fun i c ↦ reflect_pairMove v j i c
  have h2 : ∀ v, Commute (reflectMatrix j) (∑ i : Fin 4, moveMatrix (setLink i v)) := fun v ↦
    commute_sum_moveMatrix (Equiv.subLeft (j + j - 1)) fun i c ↦ reflect_setLink v j i c
  rw [h]
  exact ((h1 _).add_right ((h2 _).smul_right _)).add_right ((h1 _).add_right ((h2 _).smul_right _))

theorem commute_reflect_protection (j : Fin 4) :
    Commute (reflectMatrix j) (diagonalReal fun b : Config 4 ↦ -(totalCharge b : ℝ)) :=
  commute_moveMatrix_diagonal fun c ↦
    congrArg (fun m : ℤ ↦ ((-(m : ℝ) : ℝ) : ℂ)) (totalCharge_reflect j c)

/-- `H₀ = κ T + μ n - 2 μ + g² a / 2` on four sites. -/
theorem hamiltonian_four (J a μ g : ℝ) : hamiltonian 4 J a μ g =
    ((-J / (2 * a * spinNorm) : ℝ) : ℂ) • hopTotal + (μ : ℂ) • occupationMatrix +
      ((-2 * μ + g ^ 2 * a / 2 : ℝ) : ℂ) • (1 : Matrix (Config 4) (Config 4) ℂ) := by
  have h1 : ∑ j : Fin 4, ((g ^ 2 * a / 2 : ℝ) : ℂ) • linkZ j ^ 2 =
      ((g ^ 2 * a / 2 : ℝ) : ℂ) • (1 : Matrix (Config 4) (Config 4) ℂ) := by
    rw [sum_congr rfl fun j _ ↦ by rw [linkZ_sq j, smul_smul], sum_const, card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    exact congrArg (· • (1 : Matrix (Config 4) (Config 4) ℂ)) (by push_cast; ring)
  have h2 : ∑ j : Fin 4, ((μ / 2 : ℝ) : ℂ) • matterZ j =
      (μ : ℂ) • occupationMatrix + ((-2 * μ : ℝ) : ℂ) • (1 : Matrix (Config 4) (Config 4) ℂ) := by
    ext b b'
    rw [Matrix.sum_apply]
    by_cases h : b = b'
    · subst h
      simp only [Matrix.smul_apply, matterZ, diagonal_apply_eq, Matrix.add_apply,
        occupationMatrix, occupation, Matrix.one_apply_eq, Fin.sum_univ_four, smul_eq_mul]
      cases b.2 0 <;> cases b.2 1 <;> cases b.2 2 <;> cases b.2 3 <;> simp <;> ring
    · simp [matterZ, occupationMatrix, h]
  simp only [hamiltonian, hamiltonianTerm]
  rw [sum_add_distrib, sum_add_distrib, ← smul_sum, h1, h2, hopTotal]
  push_cast
  module

/-! ### The neighbours of a configuration -/

/-- The configurations that a hop reaches from `c`. -/
def neighbours (c : Config 4) : List (Config 4) :=
  (List.finRange 4).flatMap fun j ↦ (hopBack j c).toList ++ (hopMove j c).toList

theorem hopTotal_mulVec (v : Config 4 → ℂ) (c : Config 4) :
    (hopTotal *ᵥ v) c = ((neighbours c).map v).sum := by
  have h1 : ∀ {f g : Config 4 → Option (Config 4)}, (∀ a b, f b = some a ↔ g a = some b) →
      (moveMatrix f *ᵥ v) c = ((g c).toList.map v).sum := fun {f g} h ↦ by
    rw [mulVec, dotProduct]
    have h2 : ∀ b, moveMatrix f c b * v b = if g c = some b then v b else 0 := fun b ↦ by
      rw [moveMatrix, of_apply]
      by_cases h' : f b = some c
      · rw [ite_eq_left h', ite_eq_left ((h c b).mp h'), one_mul]
      · rw [ite_eq_right h', ite_eq_right fun e ↦ h' ((h c b).mpr e), zero_mul]
    simp only [h2]
    cases g c with
    | none => simp
    | some d => simp
  have h3 : ∀ j : Fin 4, ∀ a b : Config 4, hopMove j b = some a ↔ hopBack j a = some b :=
    fun j a b ↦ by
    have h := congrFun (congrFun (conjTranspose_pairHop j) b) a
    rw [conjTranspose_apply, pairHop_eq, moveMatrix, moveMatrix, of_apply, of_apply] at h
    by_cases h1 : hopMove j b = some a <;> by_cases h2 : hopBack j a = some b <;> simp_all
  have h4 : ∀ j : Fin 4, ((pairHop j + (pairHop j)ᴴ) *ᵥ v) c =
      ((hopBack j c).toList.map v).sum + ((hopMove j c).toList.map v).sum := fun j ↦ by
    rw [add_mulVec, Pi.add_apply, conjTranspose_pairHop, pairHop_eq, h1 (h3 j),
      h1 fun a b ↦ (h3 j b a).symm]
  rw [hopTotal, sum_mulVec, Finset.sum_apply, sum_congr rfl fun j _ ↦ h4 j, Fin.sum_univ_four]
  simp only [neighbours, List.finRange, List.ofFn, List.map_append, List.sum_append,
    Fin.foldr_succ, Fin.foldr_zero, List.flatMap_cons, List.flatMap_nil]
  simp [add_assoc]

/-- The configurations with total charge zero that violate Gauss's law. -/
def IsRest (c : Config 4) : Prop := totalCharge c = 0 ∧ ¬∀ i, charge i c = 0

instance : DecidablePred IsRest := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

end QuantumLink

end LGT

end
