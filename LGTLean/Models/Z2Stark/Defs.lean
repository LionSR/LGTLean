/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Pseudogenerator.BondAction

/-!
# Stark gauge protection of the `ℤ₂` lattice gauge theory

The model of Lang, Hauke, Knolle, Grusdt and Halimeh, arXiv:2203.01338v3, `main.tex`, Section
`sec:Z2LGT`: hard-core bosons on the sites `1, …, L` of a ring and `ℤ₂` gauge fields on the links,
```
H₀ = Σ_j [ J (a†_j τᶻ_{j,j+1} a_{j+1} + h.c.) - h τˣ_{j,j+1} ],
G_j = (-1)^{n_j} τˣ_{j-1,j} τˣ_{j,j+1},
H₁ = Σ_j { [ a†_j a_{j+1} (α₁ τ⁺_{j,j+1} + α₂ τ⁻_{j,j+1} + 1) + h.c. ]
           + (α₃ n_j - α₄ n_{j+1} + 1) τᶻ_{j,j+1} },
W_j = τˣ_{j-1,j} τˣ_{j,j+1} + 2 n_j,
```
(`eq:Z2LGT`, `eq:Z2LGT_Gj`, `eq:Z2LGT_H1`, `eq:LPG` for the target value `1`). The faulty theory
with *Stark gauge protection* is `H₀ + λ H₁ + V Σ_j j (W_j - 1)` (`eq:Z2LGT_SGP`).

The terms on the bonds are summed over a set `B` of bonds. The ring of the source is the set of all
bonds (`LGT.Z2Stark.ringBonds`). Without the bond `(L, 1)` one has an open chain
(`LGT.Z2Stark.openBonds`), in which `τˣ_{L,1}` is conserved and is the boundary value on both sides.
The weights of the protection are arbitrary real numbers here, and the weights of the source are
`LGT.Z2Stark.starkWeight`.

The configurations are those of `LGT.QuantumLinkRing.Config`: the links are written in the
eigenbasis of `τˣ`, and `true` is the eigenvalue `1` or an occupied site. The site `j` of the source
is `j - 1` here, and the link `j` joins the sites `j` and `j + 1`.

**The leaving probability.** The source describes the state for large `V` by the projections `P_w`
onto the joint eigenspaces of the `W_j`, an emergent local symmetry (`eq:HQZE`). The quantity
`LGT.Z2Stark.leaving` is `Σ_w ‖(1 - P_w) e^{-itH} P_w ψ‖²`, the probability that a measurement of
all the `W_j` at the time `0` and another one at the time `t` have different results. It vanishes
for all times if the `W_j` are conserved.

## Main definitions

* `LGT.Z2Stark.Couplings`, `LGT.Z2Stark.hamiltonian`, `LGT.Z2Stark.errorTerm`,
  `LGT.Z2Stark.pseudoVal`, `LGT.Z2Stark.protection`, `LGT.Z2Stark.faulty`.
* `LGT.Z2Stark.leaving`, `LGT.Z2Stark.meanLeaving`.

## Main results

* `LGT.Z2Stark.total_apply` — the matrix elements of `H₀ + λ H₁`, bond by bond.
* `LGT.Z2Stark.le_leaving`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Stark

open QuantumLinkRing Z2Staircase Z2Pseudogenerator

/-- The parameters `J`, `h` of `H₀`, `α₁, …, α₄` of the error `H₁`, and its strength `λ`. -/
structure Couplings where
  /-- The hopping strength. -/
  J : ℝ
  /-- The electric field. -/
  h : ℝ
  /-- The coefficient of `τ⁺`. -/
  α₁ : ℝ
  /-- The coefficient of `τ⁻`. -/
  α₂ : ℝ
  /-- The coefficient of `n_j τᶻ`. -/
  α₃ : ℝ
  /-- The coefficient of `-n_{j+1} τᶻ`. -/
  α₄ : ℝ
  /-- The strength of the error. -/
  lam : ℝ

variable {L : ℕ} [NeZero L]

/-- All bonds of the ring. -/
def ringBonds (L : ℕ) : Finset (Fin L) := univ

/-- The bonds of the open chain. -/
def openBonds (L : ℕ) : Finset (Fin L) := univ.filter fun j ↦ (j : ℕ) + 1 < L

/-- **The Hamiltonian `H₀`** with the hopping on the bonds `B`. Source: arXiv:2203.01338v3,
`eq:Z2LGT`. -/
def hamiltonian (B : Finset (Fin L)) (J h : ℝ) : Matrix (Config L) (Config L) ℂ :=
  ∑ j ∈ B, (J : ℂ) • (hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ) - ∑ j, (h : ℂ) • tauX j

/-- **The gauge-breaking error `H₁`** on the bonds `B`. Source: arXiv:2203.01338v3,
`eq:Z2LGT_H1`. -/
def errorTerm (B : Finset (Fin L)) (α₁ α₂ α₃ α₄ : ℝ) : Matrix (Config L) (Config L) ℂ :=
  ∑ j ∈ B, ((errorHop α₁ α₂ j + hopWith j 1) + (errorHop α₁ α₂ j + hopWith j 1)ᴴ +
    ((α₃ : ℂ) • number j - (α₄ : ℂ) • number (j + 1) + 1) * tauZ j)

/-- `H₀ + λ H₁`. -/
def total (B : Finset (Fin L)) (p : Couplings) : Matrix (Config L) (Config L) ℂ :=
  hamiltonian B p.J p.h + (p.lam : ℂ) • errorTerm B p.α₁ p.α₂ p.α₃ p.α₄

/-- The value of `τˣ_{j-1,j} τˣ_{j,j+1}`. -/
def linkPair (j : Fin L) (b : Config L) : ℤ := sgn (b.1 (j - 1)) * sgn (b.1 j)

/-- **The eigenvalue of the generator `G_j`.** Source: arXiv:2203.01338v3, `eq:Z2LGT_Gj`. -/
def gaussVal (j : Fin L) (b : Config L) : ℤ := sgn (!b.2 j) * linkPair j b

/-- **The eigenvalue of the local pseudogenerator `W_j`** for the target value `1`. Source:
arXiv:2203.01338v3, `eq:LPG`. -/
def pseudoVal (j : Fin L) (b : Config L) : ℤ := linkPair j b + 2 * (b.2 j).toNat

/-- The value of the protection term `Σ_j c_j (W_j - 1)`. -/
def protection (c : Fin L → ℝ) (b : Config L) : ℝ := ∑ j, c j * ((pseudoVal j b : ℝ) - 1)

omit [NeZero L] in
/-- **The weights `c_j = j`** of the Stark gauge protection, for `j = 1, …, L`. Source:
arXiv:2203.01338v3, `eq:Z2LGT_SGP`. -/
def starkWeight (j : Fin L) : ℝ := (j : ℕ) + 1

/-- **The faulty theory with protection**, `H₀ + λ H₁ + V Σ_j c_j (W_j - 1)`. -/
def faulty (B : Finset (Fin L)) (c : Fin L → ℝ) (p : Couplings) (V : ℝ) :
    Matrix (Config L) (Config L) ℂ := total B p + V • diagonalReal (protection c)

/-! ### The leaving probability -/

/-- The part `P_w ψ` of a state in the sector with the eigenvalues `w` of the `W_j`. -/
def sectorPart (w : Fin L → ℤ) (ψ : Config L → ℂ) (b : Config L) : ℂ :=
  if (fun j ↦ pseudoVal j b) = w then ψ b else 0

/-- The projection `P_w` onto the sector with the eigenvalues `w`. -/
def sectorProj (w : Fin L → ℤ) : Matrix (Config L) (Config L) ℂ :=
  diagonal fun b ↦ if (fun j ↦ pseudoVal j b) = w then 1 else 0

theorem sectorProj_mulVec (w : Fin L → ℤ) (ψ : Config L → ℂ) :
    sectorProj w *ᵥ ψ = sectorPart w ψ := by
  funext b
  rw [sectorProj, mulVec_diagonal, sectorPart]
  split_ifs <;> simp

/-- **The leaving probability** `Σ_w ‖(1 - P_w) e^{-itH} P_w ψ‖²`. -/
def leaving (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) (t : ℝ) : ℝ :=
  ∑ w ∈ univ.image fun (b : Config L) j ↦ pseudoVal j b, ∑ b : Config L,
    if (fun j ↦ pseudoVal j b) = w then 0 else
      ‖(exp ((-t) • (Complex.I • H)) *ᵥ sectorPart w ψ) b‖ ^ 2

/-- The mean of the leaving probability over `[0, T]`. -/
def meanLeaving (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, leaving H ψ t

theorem leaving_nonneg (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) (t : ℝ) :
    0 ≤ leaving H ψ t :=
  sum_nonneg fun w _ ↦ sum_nonneg fun b _ ↦ by split_ifs <;> positivity

theorem continuous_leaving (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) :
    Continuous (leaving H ψ) := by
  have h1 : Continuous fun t : ℝ ↦ exp ((-t) • (Complex.I • H)) :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) t).continuousAt).comp continuous_neg
  unfold leaving
  refine continuous_finsetSum _ fun w _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
  split_ifs
  · exact continuous_const
  · exact Continuous.pow (Continuous.norm
      ((continuous_apply b).comp (h1.matrix_mulVec continuous_const))) 2

/-- **One pair of sectors bounds the leaving probability from below**: if `φ` vanishes on the sector
of `b₀`, then `|⟨φ, e^{-itH} P_w ψ⟩|² ≤ ‖φ‖²` times the leaving probability, for the sector `w` of
`b₀`. -/
theorem le_leaving (H : Matrix (Config L) (Config L) ℂ) (ψ φ : Config L → ℂ) (b₀ : Config L)
    (hφ : ∀ b, φ b ≠ 0 → ∃ j, pseudoVal j b ≠ pseudoVal j b₀) (t : ℝ) :
    ‖star φ ⬝ᵥ exp ((-t) • (Complex.I • H)) *ᵥ sectorPart (fun j ↦ pseudoVal j b₀) ψ‖ ^ 2 ≤
      ‖toLp 2 φ‖ ^ 2 * leaving H ψ t := by
  set w := fun j ↦ pseudoVal j b₀ with hw
  set χ := exp ((-t) • (Complex.I • H)) *ᵥ sectorPart w ψ with hχ
  let χ' : Config L → ℂ := fun b ↦ if (fun j ↦ pseudoVal j b) = w then 0 else χ b
  have h1 : star φ ⬝ᵥ χ = star φ ⬝ᵥ χ' := by
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : φ b = 0
    · simp [hb]
    · obtain ⟨j, hj⟩ := hφ b hb
      have h2 : ¬ (fun j ↦ pseudoVal j b) = w := fun e ↦ hj (congrFun e j)
      simp only [χ', h2, ite_false]
  have h2 : ‖toLp 2 χ'‖ ^ 2 ≤ leaving H ψ t := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun b _ ↦ sq_nonneg _), leaving]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun w ↦ ∑ b : Config L,
      if (fun j ↦ pseudoVal j b) = w then (0 : ℝ) else
        ‖(exp ((-t) • (Complex.I • H)) *ᵥ sectorPart w ψ) b‖ ^ 2)
      (fun w _ ↦ sum_nonneg fun b _ ↦ by split_ifs <;> positivity)
      (mem_image.mpr ⟨b₀, mem_univ _, hw.symm⟩))
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [χ']
    split_ifs <;> simp [hχ]
  rw [h1]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_star_dotProduct_le φ χ') 2).trans ?_
  rw [mul_pow]
  gcongr

/-! ### Hermiticity -/

theorem isHermitian_total (B : Finset (Fin L)) (p : Couplings) : (total B p).IsHermitian := by
  have hs : ∀ (x : ℝ) {A : Matrix (Config L) (Config L) ℂ}, A.IsHermitian →
      ((x : ℂ) • A).IsHermitian := fun x A hA ↦ by
    rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  have hsum : ∀ (S : Finset (Fin L)) (f : Fin L → Matrix (Config L) (Config L) ℂ),
      (∀ j, (f j).IsHermitian) → (∑ j ∈ S, f j).IsHermitian := fun S f hf ↦ by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun j _ ↦ hf j
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.sub
    (hsum _ _ fun j ↦ hs _ (Matrix.isHermitian_add_transpose_self _))
    (hsum _ _ fun j ↦ hs _ (isHermitian_tauX j))) (hs _ (hsum _ _ fun j ↦ ?_))
  refine (Matrix.isHermitian_add_transpose_self _).add ?_
  have h1 := ((hs p.α₃ (isHermitian_number j)).sub (hs p.α₄ (isHermitian_number (j + 1)))).add
    (Matrix.isHermitian_one (n := Config L) (α := ℂ))
  rw [Matrix.IsHermitian, conjTranspose_mul, h1.eq, (isHermitian_tauZ j).eq]
  exact ((((commute_number_tauZ j j).smul_left _).sub_left
    ((commute_number_tauZ (j + 1) j).smul_left _)).add_left (Commute.one_left _)).eq.symm

/-! ### The matrix elements -/

/-- The matrix element of `H₀ + λ H₁` between `b` and `c` from the bond `(l, l + 1)`: a hop that
flips the link, a hop that does not, and a flip of the link. -/
def entry (p : Couplings) (l : Fin L) (b c : Config L) : ℝ :=
  (if b.2 l = b.2 (l + 1) then 0 else
    hopAmp p.J p.α₁ p.α₂ p.lam l b * (if flipLink l (swapSites l b) = c then 1 else 0) +
      p.lam * ((p.α₁ + p.α₂) / 2 * sgn (b.1 l) + 1) * (if swapSites l b = c then 1 else 0)) +
    p.lam * (p.α₃ * occ (b.2 l) - p.α₄ * occ (b.2 (l + 1)) + 1) *
      (if flipLink l b = c then 1 else 0)

/-- The energy of the links. -/
def linkEnergy (p : Couplings) (b : Config L) : ℝ := -p.h * ∑ j, (sgn (b.1 j) : ℝ)

/-- The matrix elements of `H₀ + λ H₁`, which are real. -/
def amp (B : Finset (Fin L)) (p : Couplings) (b c : Config L) : ℝ :=
  (if b = c then linkEnergy p b else 0) + ∑ l ∈ B, entry p l b c

theorem add_one_ne_self (hL : 2 ≤ L) (l : Fin L) : l + 1 ≠ l := fun e ↦ by
  have h1 : (1 : Fin L) = 0 := by simpa using e
  have h2 := congrArg Fin.val h1
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at h2
  simp at h2

/-- **The matrix elements of `H₀ + λ H₁`, bond by bond.** -/
theorem total_apply (hL : 2 ≤ L) (B : Finset (Fin L)) (p : Couplings) (b c : Config L) :
    total B p b c = (amp B p b c : ℂ) := by
  let g : Config L → ℤ := fun a ↦ if a = c then 1 else 0
  have h0 : (Pi.single c 1 : Config L → ℂ) = toC g := by
    funext a
    simp [toC, g, Pi.single_apply]
  have h1 : total B p b c = (total B p *ᵥ toC g) b := by rw [← h0]; simp
  have hX : ∀ j : Fin L, (tauX j *ᵥ toC g) b = ((sgn (b.1 j) * g b : ℤ) : ℂ) := fun j ↦ by
    rw [tauX_mulVec]
    rfl
  have hZ : ∀ j : Fin L, ((hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ) *ᵥ toC g) b =
      ((if b.2 j = b.2 (j + 1) then 0 else g (flipLink j (swapSites j b)) : ℤ) : ℂ) := fun j ↦ by
    rw [hopWith_add_mulVec (tauZ_mulVec j) (by rw [(isHermitian_tauZ j).eq]; exact tauZ_mulVec j),
      toC, pairAct_flipAct (add_one_ne_self hL j)]
  have hI : ∀ j : Fin L, ((hopWith j 1 + (hopWith j 1)ᴴ) *ᵥ toC g) b =
      ((if b.2 j = b.2 (j + 1) then 0 else g (swapSites j b) : ℤ) : ℂ) := fun j ↦ by
    rw [hopWith_add_mulVec (X := id) (Y := id) (fun g ↦ by rw [one_mulVec]; rfl)
      (fun g ↦ by rw [conjTranspose_one, one_mulVec]; rfl), toC]
    congr 1
    have h2 := add_one_ne_self hL j
    simp only [pairAct, matterAct, swapSites, Function.update_of_ne h2,
      Function.update_of_ne h2.symm, id]
    cases h3 : b.2 j <;> cases h4 : b.2 (j + 1) <;> simp [Function.update_comm h2]
  have hH : (hamiltonian B p.J p.h *ᵥ toC g) b = (linkEnergy p b * g b : ℝ) +
      ∑ l ∈ B, p.J * ((if b.2 l = b.2 (l + 1) then 0 else
        g (flipLink l (swapSites l b)) : ℤ) : ℂ) := by
    rw [hamiltonian, sub_mulVec, sum_mulVec, sum_mulVec, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_apply]
    simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul, hZ, hX, linkEnergy]
    push_cast
    simp only [← mul_sum, ← sum_mul]
    ring
  have hE : (errorTerm B p.α₁ p.α₂ p.α₃ p.α₄ *ᵥ toC g) b = ∑ l ∈ B,
      ((p.α₁ / 2 * ((pairAct l (pmAct l true) (pmAct l false) g b : ℤ) : ℂ) +
        p.α₂ / 2 * ((pairAct l (pmAct l false) (pmAct l true) g b : ℤ) : ℂ) +
        ((if b.2 l = b.2 (l + 1) then 0 else g (swapSites l b) : ℤ) : ℂ)) +
        ((p.α₃ * occ (b.2 l) - p.α₄ * occ (b.2 (l + 1)) + 1 : ℝ) : ℂ) * g (flipLink l b)) := by
    rw [errorTerm, sum_mulVec, Finset.sum_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    have e : (errorHop p.α₁ p.α₂ j + hopWith j 1) + (errorHop p.α₁ p.α₂ j + hopWith j 1)ᴴ =
        (p.α₁ : ℂ) • (hopWith j (tauPM j true) + (hopWith j (tauPM j true))ᴴ) +
          (p.α₂ : ℂ) • (hopWith j (tauPM j false) + (hopWith j (tauPM j false))ᴴ) +
          (hopWith j 1 + (hopWith j 1)ᴴ) := by
      rw [errorHop, conjTranspose_add, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
      module
    rw [e, add_mulVec, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply, Pi.add_apply, hI,
      smul_mulVec, smul_mulVec, hopWith_tauPM_mulVec, hopWith_tauPM_mulVec, ← mulVec_mulVec,
      tauZ_mulVec, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, number, number, one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_diagonal, Pi.sub_apply, toC, smul_eq_mul,
      Bool.not_true, Bool.not_false, occ, flipAct, flipLink]
    split_ifs <;> push_cast <;> ring
  rw [h1, total, add_mulVec, Pi.add_apply, smul_mulVec, Pi.smul_apply, hH, hE, smul_eq_mul, amp,
    mul_sum, add_assoc, ← sum_add_distrib, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · simp only [g]
    split_ifs <;> simp
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [pairAct_pmAct (add_one_ne_self hL l), pairAct_pmAct (add_one_ne_self hL l), entry]
    have hg : ∀ a : Config L, (if a = c then 1 else 0 : ℝ) = (g a : ℝ) := fun a ↦ by
      simp only [g]
      split_ifs <;> simp
    simp only [hopAmp, hg]
    cases h2 : b.2 l <;> cases h3 : b.2 (l + 1) <;> simp [sgn] <;> ring

end Z2Stark

end LGT

end
