/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Pseudogenerator.DimerState

/-!
# The resonance of second order between the dimer state and a violation of Gauss's law

The protection `Σ_j c_j (W_j - 1)` of `LGTLean/Models/Z2Pseudogenerator/Defs.lean` splits
`H₀ + λ H₁` into the part that commutes with it and the part that does not. The dimer state and the
state with `G = -1` at the first and the third site
(`LGTLean/Models/Z2Pseudogenerator/DimerState.lean`) are eigenvectors of the first part with the
same eigenvalue `-h K`, where `L - K` is the number of bosons
(`LGT.Z2Pseudogenerator.blockPart_mulVec_dimerVec`,
`LGT.Z2Pseudogenerator.blockPart_mulVec_violatedVec`).

The second part `E` couples them in second order. One term of the error changes the generators of
two neighbouring sites, so that the violation at the sites `1` and `3` needs one term on the bond
`(1, 2)` and one on the bond `(2, 3)`. There are three intermediate configurations, with the values
`24/11`, `20/11` and `-24/11` of the protection, and the amplitude does not depend on the rest of
the chain (`LGT.Z2Pseudogenerator.secondOrder_mulVec_dimerVec`). Here the sites are counted from `1`
as in the source.

## Main definitions

* `LGT.Z2Pseudogenerator.blockPart`, `LGT.Z2Pseudogenerator.offPart`,
  `LGT.Z2Pseudogenerator.coupling`.

## Main results

* `LGT.Z2Pseudogenerator.blockPart_mulVec_dimerVec`,
  `LGT.Z2Pseudogenerator.blockPart_mulVec_violatedVec`.
* `LGT.Z2Pseudogenerator.secondOrder_mulVec_dimerVec`,
  `LGT.Z2Pseudogenerator.star_violatedVec_dotProduct_secondOrder`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Pseudogenerator

open QuantumLinkRing Z2Staircase

variable {L : ℕ} [NeZero L]

/-! ### The two parts of the Hamiltonian -/

section Parts

variable (L) (J h α₁ α₂ α₃ α₄ lam : ℝ)

/-- `H₀ + λ H₁`. -/
def total : Matrix (Config L) (Config L) ℂ :=
  hamiltonian L J h + (lam : ℂ) • errorTerm L α₁ α₂ α₃ α₄

/-- The part of `H₀ + λ H₁` that commutes with the protection. -/
def blockPart : Matrix (Config L) (Config L) ℂ :=
  levelPart protection (total L J h α₁ α₂ α₃ α₄ lam)

/-- The part of `H₀ + λ H₁` that changes the protection. -/
def offPart : Matrix (Config L) (Config L) ℂ :=
  total L J h α₁ α₂ α₃ α₄ lam - blockPart L J h α₁ α₂ α₃ α₄ lam

theorem isHermitian_total : (total L J h α₁ α₂ α₃ α₄ lam).IsHermitian := by
  refine (isHermitian_hamiltonian J h).add ?_
  rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_errorTerm α₁ α₂ α₃ α₄).eq,
    Complex.star_def, Complex.conj_ofReal]

theorem isHermitian_offPart : (offPart L J h α₁ α₂ α₃ α₄ lam).IsHermitian :=
  (isHermitian_total L J h α₁ α₂ α₃ α₄ lam).sub
    (isHermitian_levelPart (isHermitian_total L J h α₁ α₂ α₃ α₄ lam))

theorem levelPart_offPart : levelPart protection (offPart L J h α₁ α₂ α₃ α₄ lam) = 0 := by
  rw [offPart, levelPart_sub, blockPart, levelPart_of_commute (commute_levelPart _ _), sub_self]

theorem faulty_eq (V : ℝ) : faulty L J h α₁ α₂ α₃ α₄ lam V =
    blockPart L J h α₁ α₂ α₃ α₄ lam + offPart L J h α₁ α₂ α₃ α₄ lam +
      V • diagonalReal protection := by
  rw [offPart, add_sub_cancel]
  rfl

theorem isHermitian_faulty (V : ℝ) : (faulty L J h α₁ α₂ α₃ α₄ lam V).IsHermitian := by
  refine (isHermitian_total L J h α₁ α₂ α₃ α₄ lam).add ?_
  rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal _).eq, star_trivial]

end Parts

theorem protection_eq_iff {b c : Config L} :
    protection b = protection c ↔ protectionVal b = protectionVal c := by
  rw [protection, protection, div_left_inj₀ (by norm_num)]
  exact Int.cast_inj

variable {J h α₁ α₂ α₃ α₄ lam : ℝ} {ψ : Config L → ℂ}

/-- The two parts on a state on which the protection vanishes. -/
theorem blockPart_mulVec_apply (hψ : ∀ c, ψ c ≠ 0 → protectionVal c = 0) (b : Config L) :
    (blockPart L J h α₁ α₂ α₃ α₄ lam *ᵥ ψ) b =
      if protectionVal b = 0 then (total L J h α₁ α₂ α₃ α₄ lam *ᵥ ψ) b else 0 := by
  rw [mulVec, dotProduct, mulVec, dotProduct]
  simp only [blockPart, levelPart, of_apply, protection_eq_iff]
  by_cases hb : protectionVal b = 0
  · rw [ite_eq_left hb]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases hc : ψ c = 0
    · simp [hc]
    · rw [ite_eq_left (hb.trans (hψ c hc).symm)]
  · rw [ite_eq_right hb]
    refine sum_eq_zero fun c _ ↦ ?_
    by_cases hc : ψ c = 0
    · simp [hc]
    · rw [ite_eq_right (by rw [hψ c hc]; exact hb), zero_mul]

theorem offPart_mulVec_apply (hψ : ∀ c, ψ c ≠ 0 → protectionVal c = 0) (b : Config L) :
    (offPart L J h α₁ α₂ α₃ α₄ lam *ᵥ ψ) b =
      if protectionVal b = 0 then 0 else (total L J h α₁ α₂ α₃ α₄ lam *ᵥ ψ) b := by
  rw [offPart, sub_mulVec, Pi.sub_apply, blockPart_mulVec_apply hψ]
  split_ifs <;> simp

theorem levelPrimitive_offPart_mulVec_apply (hψ : ∀ c, ψ c ≠ 0 → protectionVal c = 0)
    (b : Config L) :
    (levelPrimitive protection (offPart L J h α₁ α₂ α₃ α₄ lam) *ᵥ ψ) b =
      if protectionVal b = 0 then 0 else
        ((-11 / protectionVal b : ℝ) : ℂ) * (total L J h α₁ α₂ α₃ α₄ lam *ᵥ ψ) b := by
  have h1 : (levelPrimitive protection (offPart L J h α₁ α₂ α₃ α₄ lam) *ᵥ ψ) b =
      ((-11 / protectionVal b : ℝ) : ℂ) * (offPart L J h α₁ α₂ α₃ α₄ lam *ᵥ ψ) b := by
    rw [mulVec, dotProduct, mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases hc : ψ c = 0
    · simp [hc]
    · rw [levelPrimitive, of_apply, protection, protection, hψ c hc, ← mul_assoc]
      congr 1
      rcases eq_or_ne (protectionVal b) 0 with hb | hb
      · simp [hb]
      · have hb' : (protectionVal b : ℂ) ≠ 0 := by exact_mod_cast hb
        push_cast
        field_simp
        ring
  rw [h1, offPart_mulVec_apply hψ]
  split_ifs <;> simp

/-! ### The eigenvectors -/

theorem protectionVal_of_dimer {r : ℝ} {K : ℤ} (c : Config L) (hc : dimerVec r K c ≠ 0) :
    protectionVal c = 0 := by
  rw [protectionVal]
  exact sum_eq_zero fun j _ ↦ by rw [pseudoVal_of_dimer c hc j, sub_self, mul_zero]

theorem sum_violatedVal (hL : 3 ≤ L) : ∑ j : Fin L, sequence j * (violatedVal j - 1) = 0 := by
  obtain ⟨v0, v1, v2⟩ := val_first hL
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  rw [← sum_subset (subset_univ {(0 : Fin L), 1 + 1}) fun j _ hj ↦ ?_, sum_pair n2.symm]
  · rw [sequence_eq, sequence_eq, v0, v2, violatedVal, violatedVal]
    simp [n2]
  · simp only [mem_insert, mem_singleton, not_or] at hj
    simp [violatedVal, hj.1, hj.2]

theorem protectionVal_of_violated (hL : 3 ≤ L) {r : ℝ} {K : ℤ} (c : Config L)
    (hc : violatedVec r K c ≠ 0) : protectionVal c = 0 := by
  rw [protectionVal, ← sum_violatedVal hL]
  exact sum_congr rfl fun j _ ↦ by rw [pseudoVal_of_violated hL c hc j]

omit [NeZero L] in
private theorem sgnSum_eq (b : Config L) : (∑ j, (sgn (b.1 j) : ℝ)) = (linkSum b : ℝ) := by
  rw [linkSum]
  push_cast
  rfl

/-- **The dimer state is an eigenvector** of the part that commutes with the protection. -/
theorem blockPart_mulVec_dimerVec (hL : 3 ≤ L) {r : ℝ} (hr : r ≠ 0)
    (hrat : J - lam * (α₁ - α₂) / 2 = r * (J + lam * (α₁ - α₂) / 2)) (K : ℤ) :
    blockPart L J h α₁ α₂ α₃ α₄ lam *ᵥ dimerVec r K = ((-h * K : ℝ) : ℂ) • dimerVec r K := by
  funext b
  rw [blockPart_mulVec_apply protectionVal_of_dimer, Pi.smul_apply, smul_eq_mul]
  split_ifs with hb
  · rw [total, total_mulVec_apply, sgnSum_eq, sum_congr rfl fun l _ ↦ ?_,
      sum_hop_dimerVec (by omega) hr hrat K b, add_zero]
    · by_cases hc : dimerVec r K b = 0
      · simp [hc]
      · rw [(isDimer_of_ne_zero hc).2]
    · split_ifs with hl
      · exact (bond_eq_hop (W := fun _ ↦ 1) (fun c hc ↦ pseudoVal_of_dimer c hc) hl
          (by simp [hb])).1
      · rfl
  · have hc : dimerVec r K b = 0 := by
      by_contra hc
      exact hb (protectionVal_of_dimer b hc)
    rw [hc, mul_zero]

/-- **The state that violates Gauss's law is an eigenvector with the same eigenvalue.** -/
theorem blockPart_mulVec_violatedVec (hL : 3 ≤ L) {r : ℝ} (hr : r ≠ 0)
    (hrat : J - lam * (α₁ - α₂) / 2 = r * (J + lam * (α₁ - α₂) / 2)) (K : ℤ) :
    blockPart L J h α₁ α₂ α₃ α₄ lam *ᵥ violatedVec r K =
      ((-h * K : ℝ) : ℂ) • violatedVec r K := by
  funext b
  rw [blockPart_mulVec_apply (protectionVal_of_violated hL), Pi.smul_apply, smul_eq_mul]
  split_ifs with hb
  · have hbond : ∀ l : Fin L, (l : ℕ) + 1 < L → _ := fun l hl ↦
      bond_eq_hop (J := J) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (α₄ := α₄) (lam := lam)
        (ψ := violatedVec r K) (W := violatedVal) (fun c hc ↦ pseudoVal_of_violated hL c hc) hl
          (b := b) (by rw [hb, sum_violatedVal hL])
    have hsum : ∑ l : Fin L, (if (l : ℕ) + 1 < L then
        bond J α₁ α₂ α₃ α₄ lam l (violatedVec r K) b else 0) = 0 := by
      by_cases hW : ∀ j, pseudoVal j b = violatedVal j
      · refine (sum_congr rfl fun l _ ↦ ?_).trans (sum_hop_violatedVec hL hr hrat K b hW)
        split_ifs with hl
        · exact (hbond l hl).1
        · rfl
      · push Not at hW
        refine sum_eq_zero fun l _ ↦ ?_
        split_ifs with hl
        · rw [(hbond l hl).1, (hbond l hl).2 hW]
        · rfl
    rw [total, total_mulVec_apply, sgnSum_eq, hsum, add_zero]
    by_cases hc : violatedVec r K b = 0
    · simp [hc]
    · rw [linkSum_of_violated hL hc]
  · have hc : violatedVec r K b = 0 := by
      by_contra hc
      exact hb (protectionVal_of_violated hL b hc)
    rw [hc, mul_zero]

/-! ### The generators and the bonds -/

theorem gaussVal_congr {j : Fin L} {b c : Config L} (h1 : c.2 j = b.2 j)
    (h2 : prevLink j c = prevLink j b) (h3 : c.1 j = b.1 j) : gaussVal j c = gaussVal j b := by
  rw [gaussVal_eq, gaussVal_eq, h1, h2, h3]

omit [NeZero L] in
private theorem sgn_not (x : Bool) : sgn (!x) = -sgn x := by cases x <;> rfl

/-- A bond changes the generators of its two sites only. -/
theorem gaussVal_bond {l : Fin L} (hl : (l : ℕ) + 1 < L) (b : Config L) :
    (∀ j, gaussVal j (hopBack l b) = gaussVal j b) ∧
    (∀ j, j ≠ l → j ≠ l + 1 → gaussVal j (flipLink l b) = gaussVal j b ∧
      gaussVal j (swapSites l b) = gaussVal j b) ∧
    (∀ j, j = l ∨ j = l + 1 → gaussVal j (flipLink l b) = -gaussVal j b ∧
      gaussVal j (swapSites l b) = -gaussVal j b) := by
  have hne := add_one_ne hl
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6, a7⟩ := hopBack_facts hl b
  have p1 : prevLink (l + 1) (flipLink l b) = !b.1 l :=
    (prevLink_add_one hl _).trans (flipLink_link_self l b)
  have p2 := prevLink_add_one hl b
  refine ⟨fun j ↦ ?_, fun j j1 j2 ↦ ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
  · by_cases j1 : j = l
    · rw [j1, gaussVal_eq, gaussVal_eq, a1, a7 l hne.symm, a4, sgn_not, sgn_not, sgn_not]
      ring
    by_cases j2 : j = l + 1
    · rw [j2, gaussVal_eq, gaussVal_eq, a2, a6, a5 _ hne, p2, sgn_not, sgn_not, sgn_not]
      ring
    exact gaussVal_congr (a3 j j1 j2) (a7 j j2) (a5 j j1)
  · exact gaussVal_congr rfl (prevLink_flipLink_of_ne j2 b) (flipLink_link_of_ne j1 b)
  · exact gaussVal_congr (swapSites_site_of_ne j1 j2 b) rfl rfl
  · rcases hj with rfl | rfl
    · constructor
      · rw [gaussVal_eq, gaussVal_eq, prevLink_flipLink_of_ne hne.symm, flipLink_link_self,
          sgn_not (b.1 j)]
        change sgn (!b.2 j) * (sgn (prevLink j b) * -sgn (b.1 j)) = _
        ring
      · rw [gaussVal_eq, gaussVal_eq, swapSites_site_self hl, prevLink_swapSites, sgn_not (!b.2 j)]
        change _ * (_ * sgn (b.1 j)) = _
        ring
    · constructor
      · rw [gaussVal_eq, gaussVal_eq, p1, flipLink_link_of_ne hne, p2, sgn_not (b.1 l)]
        change sgn (!b.2 (l + 1)) * _ = _
        ring
      · rw [gaussVal_eq, gaussVal_eq, swapSites_site_add_one, prevLink_swapSites,
          sgn_not (!b.2 (l + 1))]
        change _ * (_ * sgn (b.1 (l + 1))) = _
        ring

theorem dimerVec_eq_zero {r : ℝ} {K : ℤ} {b : Config L} {j : Fin L} (h : gaussVal j b ≠ 1) :
    dimerVec r K b = 0 := by
  by_contra hc
  exact h ((isDimer_of_ne_zero hc).1.1 j).1

/-- A bond does not reach a configuration with a violation outside of its two sites. -/
theorem bond_dimerVec_eq_zero {r : ℝ} {K : ℤ} {l : Fin L} (hl : (l : ℕ) + 1 < L) {b : Config L}
    {j : Fin L} (j1 : j ≠ l) (j2 : j ≠ l + 1) (h : gaussVal j b ≠ 1) :
    bond J α₁ α₂ α₃ α₄ lam l (dimerVec r K) b = 0 := by
  obtain ⟨g1, g2, -⟩ := gaussVal_bond hl b
  have h1 : dimerVec r K (flipLink l (swapSites l b)) = 0 :=
    dimerVec_eq_zero (j := j) (by rw [← hopBack, g1]; exact h)
  have h2 : dimerVec r K (swapSites l b) = 0 :=
    dimerVec_eq_zero (j := j) (by rw [(g2 j j1 j2).2]; exact h)
  have h3 : dimerVec r K (flipLink l b) = 0 :=
    dimerVec_eq_zero (j := j) (by rw [(g2 j j1 j2).1]; exact h)
  rw [bond, h1, h2, h3]
  simp

/-- At a violated configuration only the bonds that cover the violations act. -/
theorem total_mulVec_dimerVec {r : ℝ} {K : ℤ} {b : Config L} {j : Fin L} (hj : gaussVal j b ≠ 1)
    (l : Fin L) (hl : (l : ℕ) + 1 < L) (hc : ∀ l' : Fin L, (l' : ℕ) + 1 < L → l' ≠ l →
      ∃ i, i ≠ l' ∧ i ≠ l' + 1 ∧ gaussVal i b ≠ 1) :
    (total L J h α₁ α₂ α₃ α₄ lam *ᵥ dimerVec r K) b =
      bond J α₁ α₂ α₃ α₄ lam l (dimerVec r K) b := by
  rw [total, total_mulVec_apply, dimerVec_eq_zero hj, mul_zero, zero_add,
    sum_eq_single l, ite_eq_left hl]
  · intro l' _ hl'
    split_ifs with h1
    · obtain ⟨i, i1, i2, i3⟩ := hc l' h1 hl'
      exact bond_dimerVec_eq_zero h1 i1 i2 i3
    · rfl
  · simp

theorem swapSites_swapSites {l : Fin L} (hl : (l : ℕ) + 1 < L) (b : Config L) :
    swapSites l (swapSites l b) = b := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  by_cases j1 : j = l
  · rw [j1, swapSites_site_self hl, swapSites_site_self hl, Bool.not_not]
  by_cases j2 : j = l + 1
  · rw [j2, swapSites_site_add_one, swapSites_site_add_one, Bool.not_not]
  rw [swapSites_site_of_ne j1 j2, swapSites_site_of_ne j1 j2]

/-! ### The coupling of second order -/

section Coupling

variable {r : ℝ} {K : ℤ} {v : Config L}

private theorem not_isDimer_of_links {b : Config L} (hL : 3 ≤ L) (h0 : b.1 0 = false)
    (h1 : b.1 1 = false) : dimerVec r K b = 0 := by
  by_contra hc
  have h := (site_eq (isDimer_of_ne_zero hc).1 1).2
  have hp := prevLink_add_one (l := (0 : Fin L)) (by simp; omega) b
  rw [zero_add, h0] at hp
  rw [hp, h1] at h
  exact absurd h (by decide)

/-- The generators at a configuration of `violatedVec`. -/
theorem gaussVal_violated (hL : 3 ≤ L) (hv : violatedVec r K v ≠ 0) :
    gaussVal 0 v = -1 ∧ gaussVal 1 v = 1 ∧ gaussVal (1 + 1) v = -1 ∧
      ∀ j, j ≠ 0 → j ≠ 1 + 1 → gaussVal j v = 1 := by
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  have hp := pseudoVal_of_violated hL v hv
  obtain ⟨v0, v1, v2⟩ := val_first hL
  obtain ⟨⟨s1, s2, s3⟩, ⟨s4, s5, s6⟩, -⟩ := violated_facts hL hv
  have h1 : ∀ j, j ≠ 0 → j ≠ 1 + 1 → gaussVal j v = 1 := fun j j0 j2 ↦ by
    rw [← pseudoVal_eq_one_iff, hp, violatedVal, ite_eq_right j0, ite_eq_right j2]
  refine ⟨?_, h1 1 n1 n3.symm, ?_, h1⟩
  · rw [gaussVal_eq, s1, s4, prevLink, ite_eq_left v0]
    rfl
  · rw [gaussVal_eq, s3, s6, prevLink_add_one (by omega), s2]
    rfl

/-- **The three intermediate configurations**: the action of `H₀ + λ H₁` on the dimer state, at
them. -/
theorem total_mulVec_mid (hL : 3 ≤ L) (hr : r ≠ 0) (hv : violatedVec r K v ≠ 0) :
    (total L J h α₁ α₂ α₃ α₄ lam *ᵥ dimerVec r K) (flipLink 0 v) =
        ((lam * α₃ : ℝ) : ℂ) * violatedVec r K v ∧
      (total L J h α₁ α₂ α₃ α₄ lam *ᵥ dimerVec r K) (flipLink 1 v) =
        ((lam * (α₃ - α₄) : ℝ) : ℂ) * violatedVec r K v ∧
      (total L J h α₁ α₂ α₃ α₄ lam *ᵥ dimerVec r K) (swapSites 1 v) =
        ((lam * (α₁ + α₂) / 2 * -r : ℝ) : ℂ) * violatedVec r K v := by
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  obtain ⟨v0, v1, v2⟩ := val_first hL
  obtain ⟨⟨s1, s2, s3⟩, ⟨s4, s5, s6⟩, hd⟩ := violated_facts hL hv
  obtain ⟨g0, g1, g2, -⟩ := gaussVal_violated hL hv
  have l0 : ((0 : Fin L) : ℕ) + 1 < L := by omega
  have l1 : ((1 : Fin L) : ℕ) + 1 < L := by omega
  have hvv : violatedVec r K v = dimerVec r K (flipFirst v) := ite_eq_left ⟨s1, s2, s6⟩
  obtain ⟨-, b1, b2⟩ := gaussVal_bond l0 v
  obtain ⟨-, c1, c2⟩ := gaussVal_bond l1 v
  rw [zero_add] at b1 b2
  rw [hvv]
  refine ⟨?_, ?_, ?_⟩
  · have e1 : gaussVal 1 (flipLink 0 v) ≠ 1 := by
      rw [(b2 1 (Or.inr rfl)).1, g1]
      decide
    have e2 : gaussVal (1 + 1) (flipLink 0 v) ≠ 1 := by
      rw [(b1 _ n2 n3).1, g2]
      decide
    rw [total_mulVec_dimerVec e1 1 l1 fun l' h1 h2 ↦ ?_]
    · have z1 : dimerVec r K (flipLink 1 (swapSites 1 (flipLink 0 v))) = 0 :=
        dimerVec_eq_zero (j := 1) (by rw [← hopBack, (gaussVal_bond l1 _).1]; exact e1)
      have z2 : dimerVec r K (swapSites 1 (flipLink 0 v)) = 0 :=
        not_isDimer_of_links hL (by
          change (flipLink 0 v).1 0 = false
          rw [flipLink_link_self, s1]
          rfl) (by
          change (flipLink 0 v).1 1 = false
          rw [flipLink_link_of_ne n1, s2])
      have o1 : (flipLink 0 v).2 1 = true := s5
      have o2 : (flipLink 0 v).2 (1 + 1) = false := s6
      rw [bond, z1, z2, flipLink_comm n1, ← flipFirst, o1, o2]
      simp [occ]
    · by_cases h3 : l' = 0
      · exact ⟨1 + 1, h3 ▸ n2, by rw [h3, zero_add]; exact n3, e2⟩
      · refine ⟨1, h2.symm, fun e ↦ h3 ?_, e1⟩
        exact (add_eq_right.mp e.symm)
  · have e0 : gaussVal 0 (flipLink 1 v) ≠ 1 := by
      rw [(c1 0 n1.symm n2.symm).1, g0]
      decide
    rw [total_mulVec_dimerVec e0 0 l0 fun l' h1 h2 ↦
      ⟨0, h2.symm, fun e ↦ by
        have := congrArg Fin.val e
        rw [val_add_one h1] at this
        omega, e0⟩]
    have o1 : (flipLink 1 v).2 0 = true := s4
    have o2 : (flipLink 1 v).2 1 = true := s5
    rw [bond, zero_add, o1, o2, ← flipFirst]
    simp [occ]
  · have e0 : gaussVal 0 (swapSites 1 v) ≠ 1 := by
      rw [(c1 0 n1.symm n2.symm).2, g0]
      decide
    rw [total_mulVec_dimerVec e0 0 l0 fun l' h1 h2 ↦
      ⟨0, h2.symm, fun e ↦ by
        have := congrArg Fin.val e
        rw [val_add_one h1] at this
        omega, e0⟩]
    have o1 : (swapSites 1 v).2 0 = true := by
      rw [swapSites_site_of_ne n1.symm n2.symm, s4]
    have o2 : (swapSites 1 v).2 1 = false := by
      rw [swapSites_site_self l1, s5]
      rfl
    have z1 : dimerVec r K (flipLink 0 (swapSites 0 (swapSites 1 v))) = 0 :=
      dimerVec_eq_zero (j := 0) (by rw [← hopBack, (gaussVal_bond l0 _).1]; exact e0)
    have z2 : dimerVec r K (flipLink 0 (swapSites 1 v)) = 0 :=
      not_isDimer_of_links hL (by
        rw [flipLink_link_self]
        change (!v.1 0) = false
        rw [s1]
        rfl) (by
        rw [flipLink_link_of_ne n1]
        exact s2)
    -- the two dimer configurations with bosons on the first three sites
    have z3 : dimerVec r K (swapSites 0 (swapSites 1 v)) =
        ((-r : ℝ) : ℂ) * dimerVec r K (flipFirst v) := by
      have q := dimerVec_hopBack hr K (p := (0 : Fin L)) (by omega)
        (b := swapSites 1 (flipLink 0 v)) (by rw [swapSites_site_of_ne n1.symm n2.symm]; exact s4)
        (by rw [zero_add, swapSites_site_self l1]; exact congrArg _ s5)
        (by rw [zero_add, swapSites_site_add_one]; exact congrArg _ s6)
      rw [zero_add] at q
      have q1 : hopBack 0 (swapSites 1 (flipLink 0 v)) = swapSites 0 (swapSites 1 v) := by
        change flipLink 0 (flipLink 0 (swapSites 0 (swapSites 1 v))) = _
        rw [flipLink_flipLink]
      have q2 : hopBack 1 (swapSites 1 (flipLink 0 v)) = flipFirst v := by
        rw [hopBack, swapSites_swapSites l1, flipLink_comm n1]
        rfl
      rwa [q1, q2] at q
    have o3 : (swapSites 1 v).1 0 = true := s1
    rw [bond, zero_add, o1, o2, z1, z2, z3, o3]
    simp [sgn]
    ring

/-- The values of the protection at the three intermediate configurations. -/
theorem protectionVal_mid (hL : 3 ≤ L) (hv : violatedVec r K v ≠ 0) :
    protectionVal (flipLink 0 v) = 24 ∧ protectionVal (flipLink 1 v) = 20 ∧
      protectionVal (swapSites 1 v) = -24 := by
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  obtain ⟨v0, v1, v2⟩ := val_first hL
  obtain ⟨⟨s1, s2, s3⟩, ⟨s4, s5, s6⟩, hd⟩ := violated_facts hL hv
  have l0 : ((0 : Fin L) : ℕ) + 1 < L := by omega
  have l1 : ((1 : Fin L) : ℕ) + 1 < L := by omega
  have hp := protectionVal_of_violated hL v hv
  have hw := pseudoVal_of_violated hL v hv
  have w0 : pseudoVal 0 v = 3 := by rw [hw]; simp [violatedVal]
  have w1 : pseudoVal 1 v = 1 := by rw [hw]; simp [violatedVal, n1, n3.symm]
  have w2 : pseudoVal (1 + 1) v = -1 := by rw [hw]; simp [violatedVal, n2]
  have c0 : sequence (0 : Fin L) = -1 := by rw [sequence_eq, v0]; rfl
  have c1 : sequence (1 : Fin L) = 11 := by rw [sequence_eq, v1]; rfl
  have c2 : sequence (1 + 1 : Fin L) = -1 := by rw [sequence_eq, v2]; rfl
  have p0 : ∀ b : Config L, prevLink 0 b = true := fun b ↦ by simp [prevLink]
  have p1 : ∀ b : Config L, prevLink 1 b = b.1 0 := fun b ↦ by
    have h := prevLink_add_one l0 b
    rwa [zero_add] at h
  have p2 : ∀ b : Config L, prevLink (1 + 1) b = b.1 1 := prevLink_add_one l1
  refine ⟨?_, ?_, ?_⟩
  · have h := protectionVal_sub 0 l0 (b := flipLink 0 v) (c := v) fun j j0 j1 ↦ by
      rw [pseudoVal_eq, pseudoVal_eq, prevLink_flipLink_of_ne j1, flipLink_link_of_ne j0]
      rfl
    have e0 : pseudoVal 0 (flipLink 0 v) = 1 := by
      rw [pseudoVal_eq, p0, flipLink_link_self, s1]
      change _ + 2 * ((v.2 0).toNat : ℤ) = 1
      rw [s4]
      rfl
    have e1 : pseudoVal 1 (flipLink 0 v) = 3 := by
      rw [pseudoVal_eq, p1, flipLink_link_self, flipLink_link_of_ne n1, s1, s2]
      change _ + 2 * ((v.2 1).toNat : ℤ) = 3
      rw [s5]
      rfl
    rw [zero_add, hp, c0, c1, e0, e1, w0, w1] at h
    omega
  · have h := protectionVal_sub 1 l1 (b := flipLink 1 v) (c := v) fun j j0 j1 ↦ by
      rw [pseudoVal_eq, pseudoVal_eq, prevLink_flipLink_of_ne j1, flipLink_link_of_ne j0]
      rfl
    have e1 : pseudoVal 1 (flipLink 1 v) = 3 := by
      rw [pseudoVal_eq, p1, flipLink_link_self, flipLink_link_of_ne n1.symm, s1, s2]
      change _ + 2 * ((v.2 1).toNat : ℤ) = 3
      rw [s5]
      rfl
    have e2 : pseudoVal (1 + 1) (flipLink 1 v) = 1 := by
      rw [pseudoVal_eq, p2, flipLink_link_self, flipLink_link_of_ne n3, s2, s3]
      change _ + 2 * ((v.2 (1 + 1)).toNat : ℤ) = 1
      rw [s6]
      rfl
    rw [hp, c1, c2, e1, e2, w1, w2] at h
    omega
  · have h := protectionVal_sub 1 l1 (b := swapSites 1 v) (c := v) fun j j0 j1 ↦ by
      rw [pseudoVal_eq, pseudoVal_eq, prevLink_swapSites, swapSites_site_of_ne j0 j1]
      rfl
    have e1 : pseudoVal 1 (swapSites 1 v) = -1 := by
      rw [pseudoVal_eq, prevLink_swapSites, p1, swapSites_site_self l1, s1, s5]
      change sgn true * sgn (v.1 1) + _ = _
      rw [s2]
      rfl
    have e2 : pseudoVal (1 + 1) (swapSites 1 v) = 1 := by
      rw [pseudoVal_eq, prevLink_swapSites, p2, swapSites_site_add_one, s2, s6]
      change sgn false * sgn (v.1 (1 + 1)) + _ = _
      rw [s3]
      rfl
    rw [hp, c1, c2, e1, e2, w1, w2] at h
    omega

/-- The constant of the transition. -/
def coupling (α₁ α₂ α₃ α₄ r : ℝ) : ℝ :=
  44 * α₃ * (α₃ - α₄) - 5 * (α₁ + α₂) ^ 2 * r

/-- **The second order maps the dimer state to the violated state**, at the configurations of the
latter. -/
theorem secondOrder_mulVec_dimerVec (hL : 3 ≤ L) (hr : r ≠ 0) (hv : violatedVec r K v ≠ 0) :
    ((offPart L J h α₁ α₂ α₃ α₄ lam *
      levelPrimitive protection (offPart L J h α₁ α₂ α₃ α₄ lam)) *ᵥ dimerVec r K) v =
        ((-(11 / 480 * lam ^ 2 * coupling α₁ α₂ α₃ α₄ r) : ℝ) : ℂ) * violatedVec r K v := by
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  obtain ⟨v0, v1, v2⟩ := val_first hL
  obtain ⟨⟨s1, s2, s3⟩, ⟨s4, s5, s6⟩, hd⟩ := violated_facts hL hv
  obtain ⟨g0, g1, g2, g3⟩ := gaussVal_violated hL hv
  obtain ⟨t0, t1, t2⟩ := total_mulVec_mid (J := J) (h := h) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    (α₄ := α₄) (lam := lam) hL hr hv
  obtain ⟨q0, q1, q2⟩ := protectionVal_mid hL hv
  have hpv := protectionVal_of_violated hL v hv
  have l0 : ((0 : Fin L) : ℕ) + 1 < L := by omega
  have l1 : ((1 : Fin L) : ℕ) + 1 < L := by omega
  rw [← mulVec_mulVec]
  set x := levelPrimitive protection (offPart L J h α₁ α₂ α₃ α₄ lam) *ᵥ dimerVec r K with hx
  have hxb : ∀ b, x b = if protectionVal b = 0 then 0 else ((-11 / protectionVal b : ℝ) : ℂ) *
      (total L J h α₁ α₂ α₃ α₄ lam *ᵥ dimerVec r K) b := fun b ↦
    levelPrimitive_offPart_mulVec_apply protectionVal_of_dimer b
  have hx0 : ∀ b, protectionVal b = 0 → x b = 0 := fun b hb ↦ by rw [hxb, ite_eq_left hb]
  -- on the level of `v` only the part that changes the level acts on `x`
  have h1 : (offPart L J h α₁ α₂ α₃ α₄ lam *ᵥ x) v = (total L J h α₁ α₂ α₃ α₄ lam *ᵥ x) v := by
    rw [offPart, sub_mulVec, Pi.sub_apply, sub_eq_self, mulVec, dotProduct]
    refine sum_eq_zero fun b _ ↦ ?_
    rw [blockPart, levelPart, of_apply]
    split_ifs with hb
    · rw [hx0 b ((protection_eq_iff.mp hb).symm.trans hpv), mul_zero]
    · rw [zero_mul]
  -- violations at the first site and at a site after the second are not covered by one bond
  have far : ∀ b : Config L, gaussVal 0 b ≠ 1 → ∀ j : Fin L, 2 ≤ (j : ℕ) → gaussVal j b ≠ 1 →
      x b = 0 := fun b hb0 j hj hbj ↦ by
    rw [hxb]
    split_ifs with hb
    · rfl
    have hz : (total L J h α₁ α₂ α₃ α₄ lam *ᵥ dimerVec r K) b = 0 := by
      rw [total, total_mulVec_apply, dimerVec_eq_zero hb0, mul_zero, zero_add]
      refine sum_eq_zero fun l _ ↦ ?_
      split_ifs with hl
      · have hl' := val_add_one hl
        by_cases h0 : l = 0
        · refine bond_dimerVec_eq_zero hl (j := j) (fun e ↦ ?_) (fun e ↦ ?_) hbj
          · rw [e, h0] at hj
            omega
          · rw [e, hl', h0] at hj
            omega
        · refine bond_dimerVec_eq_zero hl (j := 0) (Ne.symm h0) (fun e ↦ ?_) hb0
          have := congrArg Fin.val e
          omega
      · rfl
    rw [hz, mul_zero]
  have hbonds : ∀ l : Fin L, (l : ℕ) + 1 < L → 2 ≤ (l : ℕ) →
      bond J α₁ α₂ α₃ α₄ lam l x v = 0 := fun l hl hl2 ↦ by
    obtain ⟨b1, b2, b3⟩ := gaussVal_bond hl v
    have hl' := val_add_one hl
    have m0 : (0 : Fin L) ≠ l := fun e ↦ by rw [← e] at hl2; omega
    have m1 : (0 : Fin L) ≠ l + 1 := fun e ↦ by
      have := congrArg Fin.val e
      omega
    have neg1 : ((-1 : ℤ) ≠ 1) := by decide
    have z1 : x (flipLink l (swapSites l v)) = 0 :=
      far _ (by rw [← hopBack, b1, g0]; exact neg1) (1 + 1) (by omega)
        (by rw [← hopBack, b1, g2]; exact neg1)
    have z2 : x (flipLink l v) = 0 ∧ x (swapSites l v) = 0 := by
      by_cases hl3 : l = 1 + 1
      · have m2 : l + 1 ≠ 0 := m1.symm
        have m3 : l + 1 ≠ 1 + 1 := fun e ↦ by
          have := congrArg Fin.val e
          rw [hl3] at this hl'
          omega
        obtain ⟨d1, d2⟩ := b3 (l + 1) (Or.inr rfl)
        rw [g3 _ m2 m3] at d1 d2
        exact ⟨far _ (by rw [(b2 0 m0 m1).1, g0]; exact neg1) (l + 1) (by omega)
          (by rw [d1]; exact neg1), far _ (by rw [(b2 0 m0 m1).2, g0]; exact neg1) (l + 1)
            (by omega) (by rw [d2]; exact neg1)⟩
      · have m4 : 1 + 1 ≠ l + 1 := fun e ↦ by
          have := congrArg Fin.val e
          omega
        obtain ⟨d1, d2⟩ := b2 (1 + 1) (Ne.symm hl3) m4
        exact ⟨far _ (by rw [(b2 0 m0 m1).1, g0]; exact neg1) (1 + 1) (by omega)
          (by rw [d1, g2]; exact neg1), far _ (by rw [(b2 0 m0 m1).2, g0]; exact neg1) (1 + 1)
            (by omega) (by rw [d2, g2]; exact neg1)⟩
    rw [bond, z1, z2.1, z2.2]
    simp
  have z3 : x (flipLink 1 (swapSites 1 v)) = 0 := by
    have hg := (gaussVal_bond l1 v).1
    exact far _ (by rw [← hopBack, hg, g0]; decide) (1 + 1) (by omega)
      (by rw [← hopBack, hg, g2]; decide)
  have y0 : x (flipLink 0 v) = ((-11 / 24 : ℝ) : ℂ) * (((lam * α₃ : ℝ) : ℂ) *
      violatedVec r K v) := by
    rw [hxb, q0, ite_eq_right (by decide), t0]
    norm_num
  have y1 : x (flipLink 1 v) = ((-11 / 20 : ℝ) : ℂ) * (((lam * (α₃ - α₄) : ℝ) : ℂ) *
      violatedVec r K v) := by
    rw [hxb, q1, ite_eq_right (by decide), t1]
    norm_num
  have y2 : x (swapSites 1 v) = ((11 / 24 : ℝ) : ℂ) * (((lam * (α₁ + α₂) / 2 * -r : ℝ) : ℂ) *
      violatedVec r K v) := by
    rw [hxb, q2, ite_eq_right (by decide), t2]
    norm_num
  rw [h1, total, total_mulVec_apply, hx0 v hpv, mul_zero, zero_add,
    ← sum_subset (subset_univ {(0 : Fin L), 1}) fun l _ hl ↦ ?_, sum_pair n1.symm, ite_eq_left l0,
    ite_eq_left l1, bond, bond, zero_add, s4, s5, s6, s2, z3, y0, y1, y2]
  · simp [occ, sgn, coupling]
    ring
  · simp only [mem_insert, mem_singleton, not_or] at hl
    split_ifs with h2
    · refine hbonds l h2 ?_
      have a0 : (l : ℕ) ≠ 0 := fun e ↦ hl.1 (Fin.ext (e.trans v0.symm))
      have a1 : (l : ℕ) ≠ 1 := fun e ↦ hl.2 (Fin.ext (e.trans v1.symm))
      omega
    · rfl

/-- **The amplitude of second order** between the dimer state and the violated state. -/
theorem star_violatedVec_dotProduct_secondOrder (hL : 3 ≤ L) (hr : r ≠ 0) (K : ℤ) :
    star (violatedVec r K : Config L → ℂ) ⬝ᵥ (offPart L J h α₁ α₂ α₃ α₄ lam *
      levelPrimitive protection (offPart L J h α₁ α₂ α₃ α₄ lam)) *ᵥ dimerVec r K =
        ((-(11 / 480 * lam ^ 2 * coupling α₁ α₂ α₃ α₄ r) : ℝ) : ℂ) *
          (star (violatedVec r K : Config L → ℂ) ⬝ᵥ violatedVec r K) := by
  rw [dotProduct, dotProduct, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases hv : violatedVec r K v = 0
  · simp [hv]
  · rw [secondOrder_mulVec_dimerVec hL hr hv]
    ring

end Coupling

end Z2Pseudogenerator

end LGT

end
