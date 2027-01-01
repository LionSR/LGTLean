/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Stark.PowerProtection
import LGTLean.Net.MatrixNet
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# The quantum link model of every link spin, protected for times of any power of `V`

The one-dimensional `U(1)` quantum link model of Van Damme, Lang, Hauke and Halimeh,
arXiv:2104.07040v1, `dynamics.tex`, with links of an arbitrary spin `S = n / 2`, on a ring:
```
H₀ = Σ_j [ -J / (2 a √(S(S+1))) (σ⁻_j s⁺_{j,j+1} σ⁻_{j+1} + h.c.) + (μ/2) σᶻ_j
           + (g² a / 2) (sᶻ_{j,j+1})² ],
G_j = ((-1)^j / 2) [ 2 (sᶻ_{j-1,j} + sᶻ_{j,j+1}) + σᶻ_j + 1 ],
H₁ = Σ_j [ σ⁻_j σ⁻_{j+1} + σ⁺_j σ⁺_{j+1} + 2 sˣ_{j,j+1} / √(S(S+1)) ]
```
(`eq:H0`, `eq:Gj`, `eq:error`). The source protects Gauss's law by `V Σ_j c_j G_j`
(`eq:LinearProtection`). It has a proof for times exponential in `V` for *compliant* sequences only,
which have to grow with the size of the system, and for the sequence `c_j = (-1)^{j+1}` it notes
that "no analytic proof of a renormalized gauge theory up to a timescale exponential in `V` exists"
(Section `sec:lin`). For `S = 1/2`, six sites and that sequence the symmetry is lost at times of the
order `V` for some gauge-invariant states (`LGT.QuantumLink.exists_le_gaugeViolation`).

This file proves that for every power `k` the bounded periodic sequence `c_j = (2 n + 2)^{j mod P}`,
for a multiple `L` of the period `P ≥ q k + 1`, conserves every `G_j` up to
`C (V^{1/q} / V + |t| / V^k)`, with `C` independent of `L`
(`LGT.QuantumLink.SpinS.exists_power_protection`), and that the gauge violation
`L⁻¹ Σ_j ⟨G_j²⟩` of **every** gauge-invariant state is at most the square of this. The time is any
power of `V`, not exponential in `V`, for a fixed sequence.

## Main definitions

* `LGT.QuantumLink.SpinS.hamiltonian`, `LGT.QuantumLink.SpinS.errorTerm`,
  `LGT.QuantumLink.SpinS.gaussOp`, `LGT.QuantumLink.SpinS.faulty`.

## Main results

* `LGT.QuantumLink.SpinS.exists_power_protection`.
-/

open Finset ManyBody ManyBody.Potential Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace QuantumLink

namespace SpinS

open QuantumLinkRing (gaussSupport termSupport)

/-! ### One spin -/

/-- `σ⁺` on one site; `true` is spin up. -/
def sigmaPlus : Matrix Bool Bool ℂ := of fun a b ↦ if a = true ∧ b = false then 1 else 0

/-- `σᶻ` on one site. -/
def sigmaZ : Matrix Bool Bool ℂ := diagonal fun a ↦ if a then 1 else -1

/-- The magnetic quantum number `m = b - S` of the basis state `b = 0, …, n` of a spin `S = n / 2`.
-/
def magnetic (n : ℕ) (b : Fin (n + 1)) : ℝ := (b : ℕ) - n / 2

/-- `S (S + 1)` for `S = n / 2`. -/
def casimir (n : ℕ) : ℝ := n / 2 * (n / 2 + 1)

/-- `s⁺` for the spin `S = n / 2`, `s⁺ |m⟩ = √(S(S+1) - m(m+1)) |m+1⟩`. -/
def spinPlus (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun a b ↦
  if (a : ℕ) = b + 1 then ((√(casimir n - magnetic n b * (magnetic n b + 1)) : ℝ) : ℂ) else 0

/-- `sᶻ` for the spin `S = n / 2`. -/
def spinZ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := diagonal fun b ↦ (magnetic n b : ℂ)

/-! ### The chain -/

/-- The basis of the sites, `Sum.inl j`, and of the links from `j` to `j + 1`, `Sum.inr j`. -/
abbrev Basis (n L : ℕ) : Fin L ⊕ Fin L → Type := Sum.elim (fun _ ↦ Bool) fun _ ↦ Fin (n + 1)

instance (n L : ℕ) (x : Fin L ⊕ Fin L) : Fintype (Basis n L x) := by
  cases x <;> simp only [Basis, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

instance (n L : ℕ) (x : Fin L ⊕ Fin L) : DecidableEq (Basis n L x) := by
  cases x <;> simp only [Basis, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- The configurations of the chain. -/
abbrev Conf (n L : ℕ) : Type := ManyBody.Config (Basis n L)

variable {n L : ℕ}

/-- An operator on the site `j`. -/
def onSite (j : Fin L) (A : Matrix Bool Bool ℂ) : Matrix (Conf n L) (Conf n L) ℂ :=
  placeAt (X := Basis n L) (.inl j) A

/-- An operator on the link from `j` to `j + 1`. -/
def onLink (j : Fin L) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Conf n L) (Conf n L) ℂ := placeAt (X := Basis n L) (.inr j) A

theorem onSite_mem {Z : Finset (Fin L ⊕ Fin L)} {j : Fin L} (h : .inl j ∈ Z)
    (A : Matrix Bool Bool ℂ) : (onSite j A : Matrix (Conf n L) (Conf n L) ℂ) ∈
      (matrixNet (Basis n L)).region Z :=
  (matrixNet (Basis n L)).mono (singleton_subset_iff.mpr h)
    (placeAt_mem_supportedOperators (X := Basis n L) (v := .inl j) (p := A))

theorem onLink_mem {Z : Finset (Fin L ⊕ Fin L)} {j : Fin L} (h : .inr j ∈ Z)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : onLink j A ∈ (matrixNet (Basis n L)).region Z :=
  (matrixNet (Basis n L)).mono (singleton_subset_iff.mpr h)
    (placeAt_mem_supportedOperators (X := Basis n L) (v := .inr j) (p := A))

theorem norm_onSite_le (j : Fin L) (A : Matrix Bool Bool ℂ) :
    ‖(onSite j A : Matrix (Conf n L) (Conf n L) ℂ)‖ ≤ ‖A‖ := norm_placeAt_le (X := Basis n L) _ _

theorem norm_onLink_le (j : Fin L) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ‖(onLink j A : Matrix (Conf n L) (Conf n L) ℂ)‖ ≤ ‖A‖ := norm_placeAt_le (X := Basis n L) _ _

theorem conjTranspose_onSite (j : Fin L) (A : Matrix Bool Bool ℂ) :
    (onSite j A : Matrix (Conf n L) (Conf n L) ℂ)ᴴ = onSite j Aᴴ :=
  (placeAt_conjTranspose (X := Basis n L) _ _).symm

theorem conjTranspose_onLink (j : Fin L) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (onLink j A : Matrix (Conf n L) (Conf n L) ℂ)ᴴ = onLink j Aᴴ :=
  (placeAt_conjTranspose (X := Basis n L) _ _).symm

/-! ### The model -/

section Model

variable [NeZero L]

/-- `σ⁻_j s⁺_{j,j+1} σ⁻_{j+1}`. -/
def pairHop (j : Fin L) : Matrix (Conf n L) (Conf n L) ℂ :=
  onSite j sigmaPlusᴴ * onLink j (spinPlus n) * onSite (j + 1) sigmaPlusᴴ

/-- The part of `H₀` that belongs to the site `j` and the link from `j` to `j + 1`. -/
def hamiltonianTerm (J a μ g : ℝ) (j : Fin L) : Matrix (Conf n L) (Conf n L) ℂ :=
  ((-J / (2 * a * √(casimir n)) : ℝ) : ℂ) • (pairHop j + (pairHop j)ᴴ) +
    ((μ / 2 : ℝ) : ℂ) • onSite j sigmaZ + ((g ^ 2 * a / 2 : ℝ) : ℂ) • onLink j (spinZ n ^ 2)

/-- **The Hamiltonian `H₀`** with links of the spin `S = n / 2`. Source: arXiv:2104.07040v1,
`eq:H0`. -/
def hamiltonian (n L : ℕ) [NeZero L] (J a μ g : ℝ) : Matrix (Conf n L) (Conf n L) ℂ :=
  ∑ j : Fin L, hamiltonianTerm J a μ g j

/-- **The generator `G_j` of Gauss's law.** Source: arXiv:2104.07040v1, `eq:Gj`. -/
def gaussOp (j : Fin L) : Matrix (Conf n L) (Conf n L) ℂ :=
  ((-1) ^ (j : ℕ) / 2 : ℂ) •
    ((2 : ℂ) • (onLink (j - 1) (spinZ n) + onLink j (spinZ n)) + onSite j sigmaZ + 1)

/-- The part of `H₁` that belongs to the site `j` and the link from `j` to `j + 1`, with
`2 sˣ = s⁺ + s⁻`. -/
def errorLocal (j : Fin L) : Matrix (Conf n L) (Conf n L) ℂ :=
  onSite j sigmaPlusᴴ * onSite (j + 1) sigmaPlusᴴ + onSite j sigmaPlus * onSite (j + 1) sigmaPlus +
    ((1 / √(casimir n) : ℝ) : ℂ) • onLink j (spinPlus n + (spinPlus n)ᴴ)

/-- **The gauge-breaking error `H₁`.** Source: arXiv:2104.07040v1, `eq:error`. -/
def errorTerm (n L : ℕ) [NeZero L] : Matrix (Conf n L) (Conf n L) ℂ := ∑ j : Fin L, errorLocal j

/-- **The faulty gauge theory with linear protection**, `H₀ + λ H₁ + V Σ_j c_j G_j`. Source:
arXiv:2104.07040v1, `eq:faulty`, `eq:LinearProtection`. -/
def faulty (c : Fin L → ℝ) (J a μ g lam V : ℝ) : Matrix (Conf n L) (Conf n L) ℂ :=
  hamiltonian n L J a μ g + (lam : ℂ) • errorTerm n L + V • ∑ j, c j • gaussOp j

/-- The gauge violation at the time `t`, `L⁻¹ Σ_j ⟨ψ| e^{iHt} G_j² e^{-iHt} |ψ⟩`. The source takes
its mean over the time (`eq:violation`). -/
def gaugeViolation (H : Matrix (Conf n L) (Conf n L) ℂ) (ψ : Conf n L → ℂ) (t : ℝ) : ℝ :=
  (1 / L) * ∑ j : Fin L, (star ψ ⬝ᵥ flow H t (gaussOp j * gaussOp j) *ᵥ ψ).re

omit [NeZero L] in
/-- The number `m + S` of the state of the link from `j` to `j + 1`. -/
def linkValue (j : Fin L) (b : Conf n L) : ℕ := Fin.val (n := n + 1) (b (.inr j))

omit [NeZero L] in
/-- The occupation of the site `j`. -/
def siteValue (j : Fin L) (b : Conf n L) : ℕ := Bool.toNat (b (.inl j))

omit [NeZero L] in
theorem linkValue_le (j : Fin L) (b : Conf n L) : linkValue j b ≤ n :=
  Nat.le_of_lt_succ (Fin.isLt (n := n + 1) (b (.inr j)))

omit [NeZero L] in
theorem siteValue_le (j : Fin L) (b : Conf n L) : siteValue j b ≤ 1 := Bool.toNat_le _

/-- The integer eigenvalue of `G_j`. -/
def charge (j : Fin L) (b : Conf n L) : ℤ :=
  (-1) ^ (j : ℕ) * (linkValue (j - 1) b + linkValue j b - n + siteValue j b)

theorem gaussOp_eq (j : Fin L) : (gaussOp j : Matrix (Conf n L) (Conf n L) ℂ) =
    intDiagonal (charge j) := by
  have h1 : ∀ j, (onLink j (spinZ n) : Matrix (Conf n L) (Conf n L) ℂ) =
      diagonal fun b ↦ ((linkValue j b - n / 2 : ℝ) : ℂ) := fun j ↦
    placeAt_diagonal (X := Basis n L) (.inr j) _
  have h0 : ∀ v : Bool, (if v then 1 else -1 : ℂ) = 2 * v.toNat - 1 := fun v ↦ by
    cases v <;> norm_num
  have h2 : (onSite j sigmaZ : Matrix (Conf n L) (Conf n L) ℂ) =
      diagonal fun b ↦ (2 * siteValue j b - 1 : ℂ) :=
    (placeAt_diagonal (X := Basis n L) (.inl j) _).trans
      (congrArg diagonal (funext fun b ↦ h0 (b (.inl j))))
  rw [gaussOp, h1, h1, h2, intDiagonal, ← diagonal_one, diagonal_add, ← diagonal_smul,
    diagonal_add, diagonal_add, ← diagonal_smul]
  congr 1
  funext b
  simp only [Pi.smul_apply, smul_eq_mul, charge]
  push_cast
  ring

theorem abs_charge_le (j : Fin L) (b : Conf n L) : |charge j b| ≤ n + 1 := by
  rw [charge, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
  have h1 := linkValue_le (j - 1) b
  have h2 := linkValue_le j b
  have h3 := siteValue_le j b
  constructor <;> omega

theorem abs_charge_sub_le (j : Fin L) (b b' : Conf n L) :
    |charge j b - charge j b'| ≤ 2 * n + 1 := by
  rw [charge, charge, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
  have h1 := linkValue_le (j - 1) b
  have h2 := linkValue_le j b
  have h3 := siteValue_le j b
  have h1' := linkValue_le (j - 1) b'
  have h2' := linkValue_le j b'
  have h3' := siteValue_le j b'
  constructor <;> omega

theorem gaussOp_mem (j : Fin L) : (gaussOp j : Matrix (Conf n L) (Conf n L) ℂ) ∈
    (matrixNet (Basis n L)).region (gaussSupport j) :=
  Subalgebra.smul_mem _ (add_mem (add_mem (Subalgebra.smul_mem _
    (add_mem (onLink_mem (by simp [gaussSupport]) _) (onLink_mem (by simp [gaussSupport]) _)) _)
      (onSite_mem (by simp [gaussSupport]) _)) (one_mem _)) _

/-- One term of `H₀ + λ H₁`. -/
def chainTerm (J a μ g lam : ℝ) (j : Fin L) : Matrix (Conf n L) (Conf n L) ℂ :=
  hamiltonianTerm J a μ g j + (lam : ℂ) • errorLocal j

theorem chainTerm_mem (J a μ g lam : ℝ) (j : Fin L) :
    (chainTerm J a μ g lam j : Matrix (Conf n L) (Conf n L) ℂ) ∈
      (matrixNet (Basis n L)).region (termSupport j) := by
  have h1 : ∀ A, (onSite j A : Matrix (Conf n L) (Conf n L) ℂ) ∈
      (matrixNet (Basis n L)).region (termSupport j) := onSite_mem (by simp [termSupport])
  have h2 : ∀ A, (onSite (j + 1) A : Matrix (Conf n L) (Conf n L) ℂ) ∈
      (matrixNet (Basis n L)).region (termSupport j) := onSite_mem (by simp [termSupport])
  have h3 : ∀ A, (onLink j A : Matrix (Conf n L) (Conf n L) ℂ) ∈
      (matrixNet (Basis n L)).region (termSupport j) := onLink_mem (by simp [termSupport])
  refine add_mem (add_mem (add_mem (Subalgebra.smul_mem _ (add_mem ?_ ?_) _)
    (Subalgebra.smul_mem _ (h1 _) _)) (Subalgebra.smul_mem _ (h3 _) _))
    (Subalgebra.smul_mem _ (add_mem (add_mem (mul_mem (h1 _) (h2 _)) (mul_mem (h1 _) (h2 _)))
      (Subalgebra.smul_mem _ (h3 _) _)) _)
  · exact mul_mem (mul_mem (h1 _) (h3 _)) (h2 _)
  · rw [pairHop, conjTranspose_mul, conjTranspose_mul, conjTranspose_onSite, conjTranspose_onSite,
      conjTranspose_onLink]
    exact mul_mem (h2 _) (mul_mem (h3 _) (h1 _))

theorem isSelfAdjoint_chainTerm (hL : 2 ≤ L) (J a μ g lam : ℝ) (j : Fin L) :
    IsSelfAdjoint (chainTerm J a μ g lam j : Matrix (Conf n L) (Conf n L) ℂ) := by
  have hs : ∀ (x : ℝ) {A : Matrix (Conf n L) (Conf n L) ℂ}, A.IsHermitian →
      ((x : ℂ) • A).IsHermitian := fun x A hA ↦ by
    rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  have hz : sigmaZ.IsHermitian := by
    rw [Matrix.IsHermitian, sigmaZ, diagonal_conjTranspose]
    congr 1
    funext b
    rw [Pi.star_apply]
    split_ifs <;> simp
  have hzz : (spinZ n ^ 2).IsHermitian := by
    have : (spinZ n).IsHermitian := by
      rw [Matrix.IsHermitian, spinZ, diagonal_conjTranspose]
      congr 1
    exact this.pow 2
  have hc : ∀ A B, Commute (onSite j A : Matrix (Conf n L) (Conf n L) ℂ) (onSite (j + 1) B) :=
    fun A B ↦ (matrixNet (Basis n L)).commute_of_disjoint
      (by simpa using (Z2Stark.add_one_ne_self hL j).symm)
      (onSite_mem (mem_singleton_self _) A) (onSite_mem (mem_singleton_self _) B)
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.add (Matrix.IsHermitian.add
    (hs _ (Matrix.isHermitian_add_transpose_self _)) (hs _ ?_)) (hs _ ?_)) (hs _
      (Matrix.IsHermitian.add ?_ (hs _ ?_)))
  · rw [Matrix.IsHermitian, conjTranspose_onSite, hz.eq]
  · rw [Matrix.IsHermitian, conjTranspose_onLink, hzz.eq]
  · rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_onSite, conjTranspose_onSite, conjTranspose_onSite, conjTranspose_onSite,
      conjTranspose_conjTranspose, (hc _ _).eq, (hc _ _).eq, add_comm]
  · rw [Matrix.IsHermitian, conjTranspose_onLink, conjTranspose_add, conjTranspose_conjTranspose,
      add_comm]

/-- A bound for the terms that depends on the spin and the couplings, but not on `L`. -/
def termBound (n : ℕ) (J a μ g lam : ℝ) : ℝ :=
  |-J / (2 * a * √(casimir n))| * (2 * (‖sigmaPlus‖ * ‖spinPlus n‖ * ‖sigmaPlus‖)) +
    |μ / 2| * ‖sigmaZ‖ + |g ^ 2 * a / 2| * ‖spinZ n ^ 2‖ +
    |lam| * (2 * (‖sigmaPlus‖ * ‖sigmaPlus‖) +
      |1 / √(casimir n)| * ‖spinPlus n + (spinPlus n)ᴴ‖)

theorem norm_chainTerm_le (J a μ g lam : ℝ) (j : Fin L) :
    ‖(chainTerm J a μ g lam j : Matrix (Conf n L) (Conf n L) ℂ)‖ ≤ termBound n J a μ g lam := by
  have hr : ∀ (x : ℝ) (A : Matrix (Conf n L) (Conf n L) ℂ), ‖(x : ℂ) • A‖ = |x| * ‖A‖ :=
    fun x A ↦ by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hσ : ‖sigmaPlusᴴ‖ = ‖sigmaPlus‖ := l2_opNorm_conjTranspose _
  have h1 : ‖(pairHop j : Matrix (Conf n L) (Conf n L) ℂ)‖ ≤
      ‖sigmaPlus‖ * ‖spinPlus n‖ * ‖sigmaPlus‖ := by
    rw [pairHop]
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul ?_ (norm_onLink_le _ _) (norm_nonneg _) (norm_nonneg _))) ?_ (norm_nonneg _)
        (by positivity))
    · exact (norm_onSite_le _ _).trans hσ.le
    · exact (norm_onSite_le _ _).trans hσ.le
  have h2 : ‖(pairHop j + (pairHop j)ᴴ : Matrix (Conf n L) (Conf n L) ℂ)‖ ≤
      2 * (‖sigmaPlus‖ * ‖spinPlus n‖ * ‖sigmaPlus‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    linarith
  have h3 : ∀ A B, ‖(onSite j A * onSite (j + 1) B : Matrix (Conf n L) (Conf n L) ℂ)‖ ≤
      ‖A‖ * ‖B‖ := fun A B ↦ (norm_mul_le _ _).trans
    (mul_le_mul (norm_onSite_le _ _) (norm_onSite_le _ _) (norm_nonneg _) (norm_nonneg _))
  rw [chainTerm, hamiltonianTerm, errorLocal, termBound]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [hr]
    gcongr
  · rw [hr]
    gcongr
    exact norm_onSite_le _ _
  · rw [hr]
    gcongr
    exact norm_onLink_le _ _
  · rw [hr]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · have h4 := h3 sigmaPlusᴴ sigmaPlusᴴ
      rw [hσ] at h4
      linarith [h3 sigmaPlus sigmaPlus]
    · rw [hr]
      gcongr
      exact norm_onLink_le _ _

theorem sum_chainTerm (J a μ g lam : ℝ) : ∑ j : Fin L, chainTerm J a μ g lam j =
    hamiltonian n L J a μ g + (lam : ℂ) • errorTerm n L := by
  simp only [chainTerm, sum_add_distrib, ← smul_sum]
  rfl

/-- **Protection for times of any power of `V`, for every link spin and uniformly in the length.**
Let `S = n / 2`, `k ≥ 1` and `q ≥ 2`. For all couplings there are `C` and `V₀` such that for the
bounded periodic sequence `c_j = (2 n + 2)^{j mod P}` with any period `P ≥ q k + 1`, on every ring
whose length `L ≥ 2` is a multiple of `P`, for all `V ≥ V₀` and all times `t`, under
`H₀ + λ H₁ + V Σ_j c_j G_j`:

* every generator satisfies `‖τ_t(G_j) - G_j‖ ≤ C (V^{1/q} / V + |t| / V^k)`,
* the gauge violation of every normalized state `ψ` with `G_j ψ = 0` for all `j` is at most the
  square of the right side.

The Hamiltonian, the error and the generators are those of arXiv:2104.07040v1, `eq:H0`, `eq:error`,
`eq:Gj`. -/
theorem exists_power_protection {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) (n : ℕ) (J a μ g lam : ℝ) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {P : ℕ}, q * k + 1 ≤ P → P ∣ L →
      ∀ V, V₀ ≤ V → ∀ t : ℝ,
      (∀ j : Fin L, ‖flow (faulty (fun j ↦ (2 * n + 2 : ℝ) ^ ((j : ℕ) % P)) J a μ g lam V) t
        (gaussOp j : Matrix (Conf n L) (Conf n L) ℂ) - gaussOp j‖ ≤
          C * (V ^ (1 / q : ℝ) / V + |t| / V ^ k)) ∧
      ∀ ψ : Conf n L → ℂ, ‖toLp 2 ψ‖ = 1 → (∀ j : Fin L, gaussOp j *ᵥ ψ = 0) →
        gaugeViolation (faulty (fun j ↦ (2 * n + 2 : ℝ) ^ ((j : ℕ) % P)) J a μ g lam V) ψ t ≤
          (C * (V ^ (1 / q : ℝ) / V + |t| / V ^ k)) ^ 2 := by
  have hM : 0 ≤ termBound n J a μ g lam := by
    rw [termBound]
    positivity
  obtain ⟨C, V₀, hC, hV₀, h⟩ := IsGaussFamily.exists_power_protection hk hq 2 hM
  refine ⟨C * (n + 1), V₀, by positivity, hV₀, ?_⟩
  intro L _ hL P hP hPL V hV t
  have hV0 : 0 < V := one_pos.trans_le (hV₀.trans hV)
  set H := faulty (n := n) (fun j : Fin L ↦ (2 * n + 2 : ℝ) ^ ((j : ℕ) % P)) J a μ g lam V with hHd
  have hmem : ∀ j : Fin L, intDiagonal (charge (n := n) j) ∈
      (matrixNet (Basis n L)).region (gaussSupport j) := fun j ↦ by
    rw [← gaussOp_eq]
    exact gaussOp_mem j
  have hWW : ∀ u u' : Fin L, Commute (intDiagonal (charge (n := n) u))
      (intDiagonal (charge u')) := fun u u' ↦ by
    rw [commute_iff_eq, intDiagonal, intDiagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  have hYY : ∀ i j : Fin L, Disjoint (Z2Stark.bondSites univ i) (Z2Stark.bondSites univ j) →
      Commute (chainTerm (n := n) J a μ g lam i) (chainTerm J a μ g lam j) := fun i j hd ↦ by
    refine (matrixNet (Basis n L)).commute_of_disjoint ?_ (chainTerm_mem J a μ g lam i)
      (chainTerm_mem J a μ g lam j)
    rw [disjoint_left] at hd ⊢
    exact fun x hx hx' ↦ hd (Z2Stark.site_mem_bondSites (B := univ) (by simpa using hx))
      (Z2Stark.site_mem_bondSites (B := univ) (by simpa using hx'))
  have hYW : ∀ j, ∀ u ∉ Z2Stark.bondSites univ j,
      Commute (chainTerm (n := n) J a μ g lam j) (intDiagonal (charge u)) := fun j u hu ↦ by
    simp only [Z2Stark.bondSites, mem_univ, ite_true, mem_insert, mem_singleton, not_or] at hu
    exact (matrixNet (Basis n L)).commute_of_disjoint (Z2Stark.disjoint_gaussSupport hu.1 hu.2)
      (chainTerm_mem J a μ g lam j) (hmem u)
  have hG := isGaussFamily_gaussNet (S := Z2Stark.bondSites univ) hWW hYY hYW
    (fun u ↦ isSelfAdjoint_intDiagonal _) fun u μ hμ ↦ by
      obtain ⟨b, hb⟩ := Z2Stark.exists_eq_of_mem_spectrum_intDiagonal hμ
      exact ⟨_, hb⟩
  have hHs : H.IsHermitian := by
    rw [hHd, faulty, ← sum_chainTerm]
    refine Matrix.IsHermitian.add ?_ ?_
    · rw [Matrix.IsHermitian, conjTranspose_sum]
      exact sum_congr rfl fun j _ ↦ isSelfAdjoint_chainTerm hL J a μ g lam j
    · rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_sum]
      refine congrArg (V • ·) ?_
      refine sum_congr rfl fun j _ ↦ ?_
      rw [conjTranspose_smul, star_trivial, gaussOp_eq]
      refine congrArg₂ HSMul.hSMul rfl ?_
      exact isSelfAdjoint_intDiagonal _
  have h1 : ∀ j : Fin L, ‖flow H t (gaussOp j) - gaussOp j‖ ≤
      C * (n + 1) * (V ^ (1 / q : ℝ) / V + |t| / V ^ k) := fun j ↦ by
    have h2 := h hG (T := Z2Stark.bondSites univ) (h := chainTerm J a μ g lam)
      (star_gather (Equiv.refl _) (fun _ ↦ rfl) fun j ↦
        (isSelfAdjoint_chainTerm hL J a μ g lam j).star_eq.symm)
      (mem_gaussNet hWW hYY hYW) Z2Stark.card_bondSites_le Z2Stark.card_mem_bondSites_le
      (norm_chainTerm_le J a μ g lam)
      (P := Z2Stark.IsInterval univ) (Z2Stark.isInterval_bondSites hL)
      (fun Z₁ Z₂ h1 h2 h3 ↦ h1.union h2 h3)
      (c := fun u ↦ (2 * n + 2) ^ ((u : ℕ) % P)) (v := j) (fun Z hZ hv hcard ↦ ?_)
      (hG.mem_region j) (fun X hX ↦ hX) V hV t
    · have h3 : V • ∑ u : Fin L, (((2 * n + 2) ^ ((u : ℕ) % P) : ℤ) : ℝ) • intDiagonal (charge u) +
          ∑ j, chainTerm J a μ g lam j = H := by
        rw [hHd, faulty, sum_chainTerm, add_comm]
        simp only [gaussOp_eq]
        push_cast
        rfl
      rw [h3, ← gaussOp_eq] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (by positivity))
      rw [gaussOp_eq, intDiagonal, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b ↦ ?_
      rw [Complex.norm_intCast]
      exact_mod_cast abs_charge_le j b
    · refine separates_pow hG.hasIntegerSpectrum
        (Z2Stark.injOn_mod hL (Or.inl hPL) hZ (hcard.trans hP)) ?_ hv
      intro u _ μ hμ ν hν
      obtain ⟨b, rfl⟩ := Z2Stark.exists_eq_of_mem_spectrum_intDiagonal hμ
      obtain ⟨b', rfl⟩ := Z2Stark.exists_eq_of_mem_spectrum_intDiagonal hν
      have h3 := abs_charge_sub_le u b b'
      have h4 : |charge u b - charge u b'| < 2 * n + 2 := by omega
      exact_mod_cast h4
  refine ⟨h1, fun ψ hψ hGψ ↦ ?_⟩
  set ε := C * (n + 1) * (V ^ (1 / q : ℝ) / V + |t| / V ^ k)
  have h2 : ∀ j : Fin L, (star ψ ⬝ᵥ flow H t (gaussOp j * gaussOp j) *ᵥ ψ).re ≤ ε ^ 2 := fun j ↦ by
    set F := flow H t (gaussOp j) with hF
    have hFs : F.IsHermitian := by
      rw [Matrix.IsHermitian, ← star_eq_conjTranspose, hF, star_flow _ _ hHs, gaussOp_eq]
      exact congrArg _ (isSelfAdjoint_intDiagonal _)
    have h3 : flow H t (gaussOp j * gaussOp j) = F * F := by
      let _ : NormedAlgebra ℚ (Matrix (Conf n L) (Conf n L) ℂ) :=
        NormedAlgebra.restrictScalars ℚ ℂ _
      have h4 := exp_smul_mul_exp_neg_smul (Complex.I • H) (-t)
      rw [neg_neg] at h4
      simp only [hF, flow]
      calc _ = exp (t • (Complex.I • H)) * gaussOp j * 1 * gaussOp j *
            exp ((-t) • (Complex.I • H)) := by simp only [mul_one, mul_assoc]
        _ = _ := by
          rw [← h4]
          simp only [mul_assoc]
    have h4 : F *ᵥ ψ = (F - gaussOp j) *ᵥ ψ := by rw [sub_mulVec, hGψ, sub_zero]
    have h5 : ‖toLp 2 (F *ᵥ ψ)‖ ≤ ε := by
      rw [h4]
      refine (norm_toLp_mulVec_le _ _).trans ?_
      rw [hψ, mul_one]
      exact h1 j
    rw [h3, ← mulVec_mulVec, star_dotProduct_mulVec_of_isHermitian hFs]
    refine (Complex.re_le_norm _).trans ((norm_star_dotProduct_le _ _).trans ?_)
    rw [sq]
    gcongr
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [gaugeViolation]
  calc (1 / (L : ℝ)) * ∑ j : Fin L, (star ψ ⬝ᵥ flow H t (gaussOp j * gaussOp j) *ᵥ ψ).re
      ≤ (1 / (L : ℝ)) * ∑ _j : Fin L, ε ^ 2 := by gcongr with j; exact h2 j
    _ = ε ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end Model

end SpinS

end QuantumLink

end LGT

end
