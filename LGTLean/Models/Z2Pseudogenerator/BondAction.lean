/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Pseudogenerator.Defs

/-!
# The action of the bonds, and the level of the protection

In the model of `LGTLean/Models/Z2Pseudogenerator/Defs.lean` every term of `H₀ + λ H₁` that is not
diagonal acts on one bond `(l, l + 1)`: it flips the link `l`, or exchanges the occupations of the
two sites, or does both (`LGT.Z2Pseudogenerator.total_mulVec_apply`).

The sequence `c_j = (6 (-1)^j + 5) / 11` takes the values `1` and `-1/11` on neighbouring sites, and
a pseudogenerator has the values `-1`, `1` and `3`. Hence a term on one bond that does not change
the value of the protection changes none of the pseudogenerators
(`LGT.Z2Pseudogenerator.pseudoVal_eq_of_protectionVal_eq`).

## Main definitions

* `LGT.Z2Pseudogenerator.flipLink`, `LGT.Z2Pseudogenerator.swapSites`,
  `LGT.Z2Pseudogenerator.bond`.

## Main results

* `LGT.Z2Pseudogenerator.total_mulVec_apply`.
* `LGT.Z2Pseudogenerator.pseudoVal_eq_of_protectionVal_eq`.
-/

open Finset ManyBody Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Pseudogenerator

open QuantumLinkRing Z2Staircase

variable {L : ℕ}

/-- The configuration with the link `l` flipped. -/
def flipLink (l : Fin L) (b : Config L) : Config L := (Function.update b.1 l (!b.1 l), b.2)

variable [NeZero L]

/-- The configuration with the occupations of the sites `l` and `l + 1` reversed. If one of the two
sites is occupied, this moves the boson to the other. -/
def swapSites (l : Fin L) (b : Config L) : Config L :=
  (b.1, Function.update (Function.update b.2 l (!b.2 l)) (l + 1) (!b.2 (l + 1)))

/-- The number `1` for an occupied site and `0` for an empty one. -/
def occ (v : Bool) : ℝ := if v then 1 else 0

/-- The amplitude of the hop on the bond `l` that flips the link, at the final configuration. -/
def hopAmp (J α₁ α₂ lam : ℝ) (l : Fin L) (b : Config L) : ℝ :=
  J + lam * (α₁ - α₂) / 2 * (sgn (b.1 l) * sgn (!b.2 l))

/-- **The action of the bond `(l, l + 1)`** of `H₀ + λ H₁`. -/
def bond (J α₁ α₂ α₃ α₄ lam : ℝ) (l : Fin L) (ψ : Config L → ℂ) (b : Config L) : ℂ :=
  (if b.2 l = b.2 (l + 1) then 0 else
    (hopAmp J α₁ α₂ lam l b : ℂ) * ψ (flipLink l (swapSites l b)) +
      (lam * (α₁ + α₂) / 2 * sgn (b.1 l) : ℂ) * ψ (swapSites l b)) +
    ((lam * (α₃ * occ (b.2 l) - α₄ * occ (b.2 (l + 1))) : ℝ) : ℂ) * ψ (flipLink l b)

variable (J h α₁ α₂ α₃ α₄ lam : ℝ)

theorem val_add_one {l : Fin L} (hl : (l : ℕ) + 1 < L) : ((l + 1 : Fin L) : ℕ) = l + 1 := by
  have h1 : 1 < L := by omega
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hl]

theorem add_one_ne {l : Fin L} (hl : (l : ℕ) + 1 < L) : l + 1 ≠ l := fun e ↦ by
  have h1 := congrArg Fin.val e
  rw [val_add_one hl] at h1
  omega

private theorem pairAct_flipAct {l : Fin L} (hl : (l : ℕ) + 1 < L) (g : Config L → ℤ)
    (b : Config L) : pairAct l (flipAct l) (flipAct l) g b =
      if b.2 l = b.2 (l + 1) then 0 else g (flipLink l (swapSites l b)) := by
  have h1 := add_one_ne hl
  simp only [pairAct, matterAct, flipAct, flipLink, swapSites, Function.update_of_ne h1,
    Function.update_of_ne h1.symm]
  cases h2 : b.2 l <;> cases h3 : b.2 (l + 1) <;> simp [Function.update_comm h1]

private theorem pairAct_pmAct {l : Fin L} (hl : (l : ℕ) + 1 < L) (v v' : Bool)
    (g : Config L → ℤ) (b : Config L) : pairAct l (pmAct l v) (pmAct l v') g b =
      if b.2 l = b.2 (l + 1) then 0 else sgn (b.1 l) * g (swapSites l b) -
        sgn (if b.2 l then v else v') * sgn (b.1 l) * g (flipLink l (swapSites l b)) := by
  have h1 := add_one_ne hl
  have h4 : ∀ x : Bool, sgn (!x) = -sgn x := by decide
  simp only [pairAct, matterAct, pmAct, flipAct, flipLink, swapSites, Function.update_of_ne h1,
    Function.update_of_ne h1.symm, Function.update_self, h4]
  cases h2 : b.2 l <;> cases h3 : b.2 (l + 1) <;> simp [Function.update_comm h1] <;> ring

/-- The bonds and the diagonal part, on a wave function with integer values. -/
private theorem combine_eq (g : Config L → ℤ) (b : Config L) :
    (combine J h α₁ α₂ α₃ α₄ lam (partAct g b) : ℂ) =
      ((-h * ∑ j, (sgn (b.1 j) : ℝ) : ℝ) : ℂ) * toC g b +
        ∑ l : Fin L, if (l : ℕ) + 1 < L then bond J α₁ α₂ α₃ α₄ lam l (toC g) b else 0 := by
  have h1 : ∀ l : Fin L, (if (l : ℕ) + 1 < L then bond J α₁ α₂ α₃ α₄ lam l (toC g) b else 0) =
      J * ((if (l : ℕ) + 1 < L then pairAct l (flipAct l) (flipAct l) g b else 0 : ℤ) : ℂ) +
      lam * (α₁ / 2 * ((if (l : ℕ) + 1 < L then pairAct l (pmAct l true) (pmAct l false) g b
          else 0 : ℤ) : ℂ) +
        α₂ / 2 * ((if (l : ℕ) + 1 < L then pairAct l (pmAct l false) (pmAct l true) g b
          else 0 : ℤ) : ℂ) +
        α₃ * ((if (l : ℕ) + 1 < L ∧ b.2 l then flipAct l g b else 0 : ℤ) : ℂ) -
        α₄ * ((if (l : ℕ) + 1 < L ∧ b.2 (l + 1) then flipAct l g b else 0 : ℤ) : ℂ)) := fun l ↦ by
    by_cases hl : (l : ℕ) + 1 < L
    · simp only [hl, ite_true, true_and, pairAct_flipAct hl, pairAct_pmAct hl]
      rw [show flipAct l g b = g (flipLink l b) from rfl]
      cases h2 : b.2 l <;> cases h3 : b.2 (l + 1) <;>
        simp [bond, hopAmp, h2, h3, occ, toC, sgn] <;> ring
    · simp [hl]
  rw [sum_congr rfl fun l _ ↦ h1 l]
  have p0 : (∑ j : Fin L, if (j : ℕ) + 1 < L then pairAct j (flipAct j) (flipAct j) g b else 0) =
    partAct g b 0 := rfl
  have p1 : (∑ j : Fin L, sgn (b.1 j)) * g b = partAct g b 1 := rfl
  have p2 : (∑ j : Fin L, if (j : ℕ) + 1 < L then pairAct j (pmAct j true) (pmAct j false) g b
    else 0) = partAct g b 2 := rfl
  have p3 : (∑ j : Fin L, if (j : ℕ) + 1 < L then pairAct j (pmAct j false) (pmAct j true) g b
    else 0) = partAct g b 3 := rfl
  have p4 : (∑ j : Fin L, if (j : ℕ) + 1 < L ∧ b.2 j then flipAct j g b else 0) =
    partAct g b 4 := rfl
  have p5 : (∑ j : Fin L, if (j : ℕ) + 1 < L ∧ b.2 (j + 1) then flipAct j g b else 0) =
    -partAct g b 5 := (neg_neg _).symm
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Int.cast_sum, combine, p0, p2, p3, p4,
    p5, toC, ← p1]
  push_cast
  ring

/-- **The action of `H₀ + λ H₁`**: the energy of the links, and the bonds. -/
theorem total_mulVec_apply (ψ : Config L → ℂ) (b : Config L) :
    ((hamiltonian L J h + (lam : ℂ) • errorTerm L α₁ α₂ α₃ α₄) *ᵥ ψ) b =
      ((-h * ∑ j, (sgn (b.1 j) : ℝ) : ℝ) : ℂ) * ψ b +
        ∑ l : Fin L, if (l : ℕ) + 1 < L then bond J α₁ α₂ α₃ α₄ lam l ψ b else 0 := by
  -- both sides are linear in `ψ`
  let F : (Config L → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ ((hamiltonian L J h + (lam : ℂ) • errorTerm L α₁ α₂ α₃ α₄) *ᵥ ψ) b
      map_add' := fun x y ↦ by rw [mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by rw [mulVec_smul, Pi.smul_apply, RingHom.id_apply] }
  let G : (Config L → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ ((-h * ∑ j, (sgn (b.1 j) : ℝ) : ℝ) : ℂ) * ψ b +
        ∑ l : Fin L, if (l : ℕ) + 1 < L then bond J α₁ α₂ α₃ α₄ lam l ψ b else 0
      map_add' := fun x y ↦ by
        have e : ∀ l : Fin L,
            (if (l : ℕ) + 1 < L then bond J α₁ α₂ α₃ α₄ lam l (x + y) b else 0) =
              (if (l : ℕ) + 1 < L then bond J α₁ α₂ α₃ α₄ lam l x b else 0) +
                if (l : ℕ) + 1 < L then bond J α₁ α₂ α₃ α₄ lam l y b else 0 := fun l ↦ by
          simp only [bond, Pi.add_apply]
          split_ifs <;> ring
        rw [sum_congr rfl fun l _ ↦ e l, sum_add_distrib, Pi.add_apply]
        ring
      map_smul' := fun c x ↦ by
        have e : ∀ l : Fin L,
            (if (l : ℕ) + 1 < L then bond J α₁ α₂ α₃ α₄ lam l (c • x) b else 0) =
              c * if (l : ℕ) + 1 < L then bond J α₁ α₂ α₃ α₄ lam l x b else 0 := fun l ↦ by
          simp only [bond, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
        rw [sum_congr rfl fun l _ ↦ e l, ← mul_sum, RingHom.id_apply, smul_eq_mul, Pi.smul_apply,
          smul_eq_mul]
        ring }
  change F ψ = G ψ
  suffices hFG : F = G by rw [hFG]
  refine (Pi.basisFun ℂ (Config L)).ext fun c ↦ ?_
  rw [Pi.basisFun_apply]
  have h1 : (Pi.single c 1 : Config L → ℂ) = toC fun a ↦ if a = c then 1 else 0 := by
    funext a
    simp [toC, Pi.single_apply]
  rw [h1]
  exact (total_mulVec J h α₁ α₂ α₃ α₄ lam _ b).trans (combine_eq J h α₁ α₂ α₃ α₄ lam _ b)

/-! ### The protection and the bonds -/

/-- The value of `τˣ` on the link before the site `j`, which is `1` for the first site. -/
def prevLink (j : Fin L) (b : Config L) : Bool := if (j : ℕ) = 0 then true else b.1 (j - 1)

theorem linkProduct_eq (j : Fin L) (b : Config L) :
    linkProduct j b = sgn (prevLink j b) * sgn (b.1 j) := by
  rw [linkProduct, prevLink]
  split_ifs <;> rfl

theorem gaussVal_eq (j : Fin L) (b : Config L) :
    gaussVal j b = sgn (!b.2 j) * (sgn (prevLink j b) * sgn (b.1 j)) := by
  rw [gaussVal, linkProduct_eq]

theorem pseudoVal_eq (j : Fin L) (b : Config L) :
    pseudoVal j b = sgn (prevLink j b) * sgn (b.1 j) + 2 * (b.2 j).toNat := by
  rw [pseudoVal, linkProduct_eq]

theorem pseudoVal_mem (j : Fin L) (b : Config L) :
    pseudoVal j b = -1 ∨ pseudoVal j b = 1 ∨ pseudoVal j b = 3 := by
  rw [pseudoVal_eq]
  cases prevLink j b <;> cases b.1 j <;> cases b.2 j <;> decide

omit [NeZero L] in
theorem sequence_eq (j : Fin L) : sequence j = if (j : ℕ) % 2 = 0 then -1 else 11 := by
  rw [sequence]
  split_ifs with hj
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
    norm_num
  · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
    norm_num

theorem protectionVal_sub (l : Fin L) (hl : (l : ℕ) + 1 < L) {b c : Config L}
    (hbc : ∀ j, j ≠ l → j ≠ l + 1 → pseudoVal j b = pseudoVal j c) :
    protectionVal b - protectionVal c = sequence l * (pseudoVal l b - pseudoVal l c) +
      sequence (l + 1) * (pseudoVal (l + 1) b - pseudoVal (l + 1) c) := by
  rw [protectionVal, protectionVal, ← sum_sub_distrib, ← sum_subset (subset_univ {l, l + 1})
    fun j _ hj ↦ ?_, sum_pair (add_one_ne hl).symm]
  · ring
  · simp only [mem_insert, mem_singleton, not_or] at hj
    rw [hbc j hj.1 hj.2]
    ring

/-- **A term on one bond that keeps the value of the protection keeps every pseudogenerator.** -/
theorem pseudoVal_eq_of_protectionVal_eq (l : Fin L) (hl : (l : ℕ) + 1 < L) {b c : Config L}
    (hbc : ∀ j, j ≠ l → j ≠ l + 1 → pseudoVal j b = pseudoVal j c)
    (hp : protectionVal b = protectionVal c) (j : Fin L) : pseudoVal j b = pseudoVal j c := by
  have h1 := protectionVal_sub l hl hbc
  rw [hp, sub_self, sequence_eq, sequence_eq, val_add_one hl] at h1
  have h2 := pseudoVal_mem l b
  have h3 := pseudoVal_mem l c
  have h4 := pseudoVal_mem (l + 1) b
  have h5 := pseudoVal_mem (l + 1) c
  have h6 : pseudoVal l b = pseudoVal l c ∧ pseudoVal (l + 1) b = pseudoVal (l + 1) c := by
    split_ifs at h1 <;> omega
  by_cases e1 : j = l
  · rw [e1, h6.1]
  by_cases e2 : j = l + 1
  · rw [e2, h6.2]
  exact hbc j e1 e2

end Z2Pseudogenerator

end LGT

end
