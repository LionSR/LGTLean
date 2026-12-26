/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Chain.Strings
import LGTLean.Net.PauliCircuit

/-!
# The variance of the gradient for the circuit GI at fixed depth: the open chain

For the gauge-invariant circuit GI of arXiv:2507.19203v4 with `L` layers, on the open chain with the
sites `0, …, m`, the variance of the derivative of the energy with respect to the angle of a hopping
gate on a bond in the interior is at least `μ² 4 ^ (-L)`, for every `m`
(`LGT.Z2Chain.variance_chain_ge`). The bound does not depend on the size of the chain. The case of
the ladder, the lattice of the source, is in `LGTLean/Models/Z2Ladder/GradientVariance.lean`.

**The setting.** The gates are `exp (-i θ P / 2)` for the terms `P` of the Hamiltonian
(`article.tex`, lines 347–348), a layer contains each of them once and is repeated `L` times (line
325), the links start in the state `|+⟩` (line 334) and the cost is the energy (line 386). The
theorem holds for every order of the gates in a layer and for every occupation of the sites in the
initial state. The source does not state the distribution of the angles; here they are independent
and uniform on `[0, 2 π]`, which is consistent with its data. The penalty terms of the source are
constant on a sector of the Gauss law, which GI preserves, and are left out.

The bond has to be in the interior: at an end of the chain the electric term and the mass term agree
on a sector of the Gauss law up to a sign, and their sum has the coefficient `μ ± M / 2`, which can
vanish.

The title of the source claims that the circuit is free of barren plateaus, and the evidence is
numerical and for the ladder. The bound proves this at every fixed depth for the angles named above.
It does not hold for deep circuits: see
`docs/conjectures/z2_circuit_variance.md`.
-/

open Matrix ManyBody ManyBody.PauliVector ManyBody.FormTwo ProbabilityTheory

noncomputable section

namespace LGT.Z2Chain

variable {m : ℕ}

/-- The gates in a layer of the circuit GI: two hopping gates for each bond, a gate for each site
and a gate for each link. -/
abbrev Gate (m : ℕ) : Type := (Fin m ⊕ Fin m) ⊕ (Fin (m + 1) ⊕ Fin m)

/-- The Pauli strings of the gates: `X Z Y` and `Y Z X` on the bonds, `Z` on the sites and `X` on
the links. -/
def gateString : Gate m → PauliVector (ChainQubit m)
  | .inl (.inl l) => bond pX pY l
  | .inl (.inr l) => bond pY pX l
  | .inr (.inl s) => onSite pZ s
  | .inr (.inr l) => linkX l

/-- The terms of the Hamiltonian. -/
abbrev Term (m : ℕ) : Type := Fin m ⊕ ((Fin m ⊕ Fin m) ⊕ (Fin (m + 1) ⊕ Fin (m + 1)))

/-- The strings of the terms. -/
def termString : Term m → PauliVector (ChainQubit m)
  | .inl l => linkX l
  | .inr (.inl (.inl l)) => bond pY pX l
  | .inr (.inl (.inr l)) => bond pX pY l
  | .inr (.inr (.inl s)) => onSite pZ s
  | .inr (.inr (.inr _)) => 0

/-- The coefficients of the terms. -/
def termCoef (t M μ : ℝ) : Term m → ℝ
  | .inl _ => -μ
  | .inr (.inl (.inl _)) => t / 2
  | .inr (.inl (.inr _)) => -(t / 2)
  | .inr (.inr (.inl s)) => (-1) ^ s.val * (M / 2)
  | .inr (.inr (.inr s)) => (-1) ^ s.val * (M / 2)

/-- **The Hamiltonian on the chain** (arXiv:2507.19203v4, `article.tex`, equations at lines 156 and
171), after the Jordan–Wigner transformation of line 215:
`-μ ∑ X + t ∑ (φ† Z φ + h.c.) + M ∑ (-1)ˢ φ† φ`, with `φ†ₗ Z φₗ₊₁ + h.c. = (Y Z X - X Z Y) / 2` and
`φ† φ = (1 + Z) / 2`. The parameters `t` and `M` are `J` and `m` in the source. -/
def hamiltonian (m : ℕ) (t M μ : ℝ) :
    Matrix (ChainQubit m → ZMod 2) (ChainQubit m → ZMod 2) ℂ :=
  ∑ i : Term m, (termCoef t M μ i : ℂ) • pauliString (termString i)

theorem hamiltonian_eq (t M μ : ℝ) : hamiltonian m t M μ =
    (-μ : ℂ) • ∑ l : Fin m, pauliString (linkX l) +
      (t / 2 : ℂ) • ∑ l : Fin m, (pauliString (bond pY pX l) - pauliString (bond pX pY l)) +
        (M / 2 : ℂ) • ∑ s : Fin (m + 1), ((-1 : ℂ) ^ s.val) • (1 + pauliString (onSite pZ s)) := by
  rw [hamiltonian]
  simp only [Fintype.sum_sum_type, termCoef, termString, Finset.smul_sum, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, pauliString_zero, smul_smul]
  push_cast
  simp only [neg_smul, Finset.sum_neg_distrib, mul_comm]
  abel

theorem B_linkX_gate (l : Fin m) (g : Gate m) : (chainForm m).B (linkX l) (gateString g) =
    if g = .inl (.inl l) ∨ g = .inl (.inr l) then 1 else 0 := by
  rcases g with (i | i) | (s | i)
  · rw [gateString, B_bond, linkX_site, linkX_site, linkX_link]
    by_cases h : i = l
    · subst h; simp [form₁]
    · simp [form₁, h, Fin.val_ne_of_ne h]
  · rw [gateString, B_bond, linkX_site, linkX_site, linkX_link]
    by_cases h : i = l
    · subst h; simp [form₁]
    · simp [form₁, h, Fin.val_ne_of_ne h]
  · rw [gateString, B_onSite, linkX_site]; simp [form₁]
  · rw [gateString, B_linkX, linkX_link]; split_ifs <;> simp_all

/-- The electric term on a link in the interior is distinguished from the other terms by the gates
with which it commutes. -/
theorem exists_gate {l : Fin m} (h0 : 0 < l.val) (h1 : l.val + 1 < m) (i : Term m)
    (hi : i ≠ .inl l) : ∃ g : Gate m, (chainForm m).B (termString i) (gateString g) ≠
      (chainForm m).B (linkX l) (gateString g) := by
  have hl : (chainForm m).B (linkX l) (gateString (.inl (.inl l))) = 1 := by
    rw [B_linkX_gate, ite_eq_left (Or.inl rfl)]
  have hX : ∀ i, (chainForm m).B (linkX l) (gateString (.inr (.inr i))) = 0 := fun i ↦ by
    rw [B_linkX_gate, ite_eq_right (by simp)]
  rcases i with i | (i | i) | (s | s)
  · have hne : l ≠ i := by rintro rfl; exact hi rfl
    refine ⟨.inl (.inl l), ?_⟩
    rw [hl, termString, B_linkX_gate, ite_eq_right (by simp [hne])]
    decide
  · refine ⟨.inr (.inr i), ?_⟩
    rw [hX, termString, gateString, B_linkX, bond_link, ite_eq_left rfl]
    decide
  · refine ⟨.inr (.inr i), ?_⟩
    rw [hX, termString, gateString, B_linkX, bond_link, ite_eq_left rfl]
    decide
  · -- a mass term is distinguished by a hopping gate
    have hb : ∀ j : Fin m, s.val = j.val ∨ s.val = j.val + 1 →
        (chainForm m).B (onSite pZ s) (gateString (.inl (.inl j))) = 1 := by
      intro j hj
      rw [gateString, B_bond, onSite_site, onSite_site, onSite_link, Fin.val_castSucc, Fin.val_succ]
      rcases hj with hj | hj
      · rw [ite_eq_left hj.symm, ite_eq_right (by lia)]; decide
      · rw [ite_eq_right (by lia), ite_eq_left hj.symm]; decide
    have hn : ∀ j : Fin m, j ≠ l →
        (chainForm m).B (linkX l) (gateString (.inl (.inl j))) = 0 := fun j hj ↦ by
      rw [B_linkX_gate, ite_eq_right (by simp [hj])]
    by_cases hs : s.val = l.val
    · refine ⟨.inl (.inl ⟨l.val - 1, by lia⟩), ?_⟩
      rw [termString, hb _ (Or.inr (by simp only; lia)),
        hn _ (Fin.ne_of_val_ne (by simp only; lia))]
      decide
    by_cases hs' : s.val = l.val + 1
    · refine ⟨.inl (.inl ⟨l.val + 1, h1⟩), ?_⟩
      rw [termString, hb _ (Or.inl hs'), hn _ (Fin.ne_of_val_ne (by simp))]
      decide
    · refine ⟨.inl (.inl l), ?_⟩
      rw [hl, termString, gateString, B_bond, onSite_site, onSite_site, onSite_link,
        ite_eq_right (by rw [Fin.val_castSucc]; exact Ne.symm hs),
        ite_eq_right (by rw [Fin.val_succ]; exact Ne.symm hs')]
      decide
  · refine ⟨.inl (.inl l), ?_⟩
    rw [hl, termString, FormTwo.zero_B]
    decide

/-- **No barren plateau at fixed depth for the hopping angles in the interior of the chain.** For
the circuit GI with any number of layers, each of which contains every gate once in any order, for
independent uniform angles, and for a hopping gate `k` on a bond `l` in the interior, the variance
of the derivative of the energy with respect to the angle of `k` is at least `μ² 4 ^ (-L)`, with
`L` the number of layers. -/
theorem variance_chain_ge (t M μ : ℝ) (σ : Fin (m + 1) → ZMod 2) (layers : List (List (Gate m)))
    (hl : ∀ l ∈ layers, l.Nodup ∧ ∀ x, x ∈ l) {l : Fin m} (h0 : 0 < l.val) (h1 : l.val + 1 < m)
    (k : Fin layers.flatten.length)
    (hk : layers.flatten.get k = .inl (.inl l) ∨ layers.flatten.get k = .inl (.inr l)) :
    μ ^ 2 * (1 / 4 : ℝ) ^ layers.length ≤
      Var[fun θ ↦ deriv (fun a ↦ cost (plusState (Fin m) σ) (hamiltonian m t M μ)
        (fun j ↦ gateString (layers.flatten.get j)) (Function.update θ k a)) (θ k);
        anglesMeasure layers.flatten.length] := by
  have h := variance_layers_ge (plusState (Fin m) σ) (termCoef t M μ) (termString (m := m))
    gateString layers hl k (.inl l) (n := 2)
    ((B_linkX_gate l _).trans (ite_eq_left hk)) (exists_gate h0 h1) (by
      have h2 : (Finset.univ.filter fun x : Gate m ↦
          (chainForm m).B (termString (.inl l)) (gateString x) = 1) =
            {.inl (.inl l), .inl (.inr l)} := by
        ext x
        rw [Finset.mem_filter, termString, B_linkX_gate]
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        split_ifs with h3 <;> simp_all
      exact (congrArg Finset.card h2).trans (Finset.card_pair (by simp)))
  refine le_trans (le_of_eq ?_) h
  have h3 : expect (plusState (Fin m) σ) (pauliString (termString (.inl l))) = 1 :=
    expect_plusState σ l
  rw [h3, termCoef, pow_mul]
  norm_num
  ring

end LGT.Z2Chain
