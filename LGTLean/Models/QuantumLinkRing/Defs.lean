/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.SecondOrderResonance

/-!
# The quantum link model with spin `1/2` on a ring, its gauge-breaking errors and the protection

This file writes down the model of Van Damme, Lang, Hauke and Halimeh, arXiv:2104.07040v1, for the
link spin `S = 1/2` and periodic boundary conditions, with the notation of the source: Pauli
matrices `σ_j` for the matter at the site `j`, spin matrices `s_{j,j+1}` on the link from `j` to
`j + 1`, and
```
H₀ = Σ_j [ -J / (2 a √(S(S+1))) (σ⁻_j s⁺_{j,j+1} σ⁻_{j+1} + h.c.)
        + (μ/2) σᶻ_j + (g² a / 2) (sᶻ_{j,j+1})² ],
G_j = ((-1)^j / 2) (2 (sᶻ_{j-1,j} + sᶻ_{j,j+1}) + σᶻ_j + 1),
H₁ = Σ_j [ σ⁻_j σ⁻_{j+1} + σ⁺_j σ⁺_{j+1} + 2 sˣ_{j,j+1} / √(S(S+1)) ],
H = H₀ + λ H₁ + V Σ_j c_j G_j,    c_j = (-1)^{j+1}.
```
These are the equations `eq:H0`, `eq:Gj`, `eq:error`, `eq:faulty` and `eq:LinearProtection` of
`dynamics.tex`. The gauge violation is that of `eq:violation`, a mean over the sites and the time.

The matrices are indexed by the configurations of the links and of the matter. The sites are
`0, …, L - 1`, where `0` is the site `L` of the source; the sign `(-1)^j` is well defined for even
`L`. The matter consists of spins, as in the source, and not of fermions. A particle–hole
transformation of every second site turns the pair creation `σ⁻ s⁺ σ⁻` into a hopping assisted by
the link; the model of `LGTLean.Models.TruncatedU1.Defs` is of this form, with fermions.

With `q_j = [n_j] + [m_{j-1}] + [m_j] - 1` for the occupations `n`, `m ∈ {0, 1}` of the sites and
links, `G_j = (-1)^j q_j`, so that the noncompliant protection is `Σ_j c_j G_j = -Σ_j q_j`: a
uniform field on all spins. It fixes the total `Σ_j q_j` only.

**Scope restriction (link spin 1/2):** the source has an arbitrary link spin `S`. See
`docs/paper-gaps/vlhh21_noncompliant_sequence.tex`.

## Main definitions

* `LGT.QuantumLinkRing.Config`, `LGT.QuantumLinkRing.moveMatrix`.
* `LGT.QuantumLinkRing.hamiltonian`, `LGT.QuantumLinkRing.gaussOp`, `LGT.QuantumLinkRing.errorTerm`,
  `LGT.QuantumLinkRing.protection`, `LGT.QuantumLinkRing.faultyHamiltonian`.
* `LGT.QuantumLinkRing.gaugeViolation`, `LGT.QuantumLinkRing.meanGaugeViolation`.

## Main results

* `LGT.QuantumLinkRing.gaussOp_eq`, `LGT.QuantumLinkRing.protection_eq` — `G_j` and `Σ_j c_j G_j` as
  diagonal matrices.
* `LGT.QuantumLinkRing.commute_hamiltonian_gaussOp` — the gauge invariance of `H₀`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace QuantumLinkRing

/-- The configurations of the links and of the matter on a ring with `L` sites; `true` is spin up.
The link `j` joins the sites `j` and `j + 1`. -/
abbrev Config (L : ℕ) : Type := (Fin L → Bool) × (Fin L → Bool)

/-! ### Matrices of partial maps -/

section Moves

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The matrix that sends the basis vector of `b` to that of `f b`, or to zero if `f b = none`. -/
def moveMatrix (f : C → Option C) : Matrix C C ℂ := of fun a b ↦ if f b = some a then 1 else 0

/-- The basis vector of a configuration, zero for `none`. -/
def ket : Option C → C → ℂ
  | none => 0
  | some c => Pi.single c 1

omit [Fintype C] in
theorem ket_apply (o : Option C) (a : C) : ket o a = if o = some a then 1 else 0 := by
  cases o with
  | none => simp [ket]
  | some c => simp [ket, Pi.single_apply, eq_comm]

theorem moveMatrix_mulVec_ket (f : C → Option C) (o : Option C) :
    moveMatrix f *ᵥ ket o = ket (o.bind f) := by
  cases o with
  | none => simp [ket]
  | some c =>
    ext a
    rw [ket, mulVec_single_one, Option.bind_some, ket_apply]
    rfl

theorem moveMatrix_mul (f g : C → Option C) :
    moveMatrix f * moveMatrix g = moveMatrix fun c ↦ (g c).bind f := by
  refine Matrix.ext_of_mulVec_single fun c ↦ ?_
  have h : (Pi.single c 1 : C → ℂ) = ket (some c) := rfl
  rw [h, ← mulVec_mulVec, moveMatrix_mulVec_ket, moveMatrix_mulVec_ket, moveMatrix_mulVec_ket]
  rfl

omit [Fintype C] in
theorem conjTranspose_moveMatrix {f g : C → Option C} (h : ∀ a b, f b = some a ↔ g a = some b) :
    (moveMatrix f)ᴴ = moveMatrix g := by
  ext a b
  rw [conjTranspose_apply, moveMatrix, moveMatrix, of_apply, of_apply]
  by_cases h' : f a = some b
  · rw [ite_eq_left h', ite_eq_left ((h b a).mp h'), star_one]
  · rw [ite_eq_right h', ite_eq_right fun e ↦ h' ((h b a).mpr e), star_zero]

/-- A diagonal matrix whose values change by `r` under the move has the commutator `r` times the
matrix of the move. -/
theorem diagonalReal_mul_moveMatrix_sub {f : C → Option C} {n : C → ℝ} {r : ℝ}
    (h : ∀ a b, f b = some a → n a = n b + r) :
    diagonalReal n * moveMatrix f - moveMatrix f * diagonalReal n = (r : ℂ) • moveMatrix f := by
  ext a b
  rw [Matrix.sub_apply, diagonalReal, diagonal_mul, mul_diagonal, Matrix.smul_apply, moveMatrix,
    of_apply]
  split_ifs with h'
  · rw [h a b h']
    push_cast
    simp
  · simp

/-! ### Superpositions with integer coefficients -/

/-- The superposition `Σ_k a_k |f k⟩` with integer coefficients. -/
def superpose {κ : Type*} [Fintype κ] (a : κ → ℤ) (f : κ → Option C) : C → ℂ :=
  ∑ k, (a k : ℂ) • ket (f k)

variable {κ κ' J : Type*} [Fintype κ] [Fintype κ'] [Fintype J]

theorem moveMatrix_mulVec_superpose (f : C → Option C) (a : κ → ℤ) (g : κ → Option C) :
    moveMatrix f *ᵥ superpose a g = superpose a fun k ↦ (g k).bind f := by
  simp only [superpose, mulVec_sum, mulVec_smul, moveMatrix_mulVec_ket]

/-- The action of a sum of moves. -/
theorem sum_moveMatrix_mulVec_superpose (f : J → C → Option C) (a : κ → ℤ) (g : κ → Option C) :
    (∑ j, moveMatrix (f j)) *ᵥ superpose a g =
      superpose (fun p : J × κ ↦ a p.2) fun p ↦ (g p.2).bind (f p.1) := by
  rw [sum_mulVec, sum_congr rfl fun j _ ↦ moveMatrix_mulVec_superpose (f j) a g]
  simp only [superpose, Fintype.sum_prod_type]

omit [Fintype C] in
/-- A superposition vanishes if the coefficients of every configuration add up to zero. -/
theorem superpose_eq_zero {a : κ → ℤ} {f : κ → Option C}
    (h : ∀ k, (f k).isSome → ∑ k', (if f k' = f k then a k' else 0) = 0) : superpose a f = 0 := by
  ext c
  have h1 : superpose a f c = ((∑ k, if f k = some c then a k else 0 : ℤ) : ℂ) := by
    simp only [superpose, Finset.sum_apply, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    push_cast
    rfl
  rw [h1, Pi.zero_apply, Int.cast_eq_zero]
  by_cases h2 : ∃ k, f k = some c
  · obtain ⟨k, hk⟩ := h2
    rw [← hk]
    exact h k (by rw [hk]; rfl)
  · push Not at h2
    exact sum_eq_zero fun k _ ↦ ite_eq_right (h2 k)

/-- The inner product of two superpositions is an integer that can be counted. -/
theorem star_superpose_dotProduct (a : κ → ℤ) (f : κ → Option C) (b : κ' → ℤ)
    (g : κ' → Option C) :
    star (superpose a f) ⬝ᵥ superpose b g =
      ((∑ k, ∑ l, if f k = g l ∧ (f k).isSome then a k * b l else 0 : ℤ) : ℂ) := by
  have h : ∀ o o' : Option C, star (ket o) ⬝ᵥ ket o' = if o = o' ∧ o.isSome then 1 else 0 := by
    intro o o'
    cases o with
    | none => simp [ket]
    | some c =>
      have h1 : star (ket (some c)) = Pi.single c 1 := by simp [ket]
      rw [h1, single_one_dotProduct, ket_apply]
      simp [eq_comm]
  rw [superpose, star_sum, sum_dotProduct]
  push_cast
  refine sum_congr rfl fun k _ ↦ ?_
  rw [superpose, dotProduct_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [star_smul, smul_dotProduct, dotProduct_smul, h]
  split_ifs <;> simp

/-- A diagonal matrix acts on a superposition of configurations with one value by that value. -/
theorem diagonal_mulVec_superpose {d : C → ℂ} {a : κ → ℤ} {f : κ → C} {z : ℂ}
    (h : ∀ k, d (f k) = z) :
    diagonal d *ᵥ superpose a (fun k ↦ some (f k)) = z • superpose a fun k ↦ some (f k) := by
  simp only [superpose, mulVec_sum, mulVec_smul, smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_comm z]
  congr 1
  ext c
  rw [mulVec_diagonal, Pi.smul_apply, ket_apply, smul_eq_mul]
  split_ifs with h1
  · rw [← Option.some.inj h1, h]
  · simp

end Moves

/-! ### The spins -/

variable {L : ℕ}

/-- The spin of the matter at `j` is set to `v`, if it is the opposite: the raising operator `σ⁺_j`
for `v = true` and the lowering operator `σ⁻_j` for `v = false`. -/
def setMatter (j : Fin L) (v : Bool) (b : Config L) : Option (Config L) :=
  if b.2 j = v then none else some (b.1, Function.update b.2 j v)

/-- The spin of the link `j` is set to `v`, if it is the opposite: `s⁺` and `s⁻`. -/
def setLink (j : Fin L) (v : Bool) (b : Config L) : Option (Config L) :=
  if b.1 j = v then none else some (Function.update b.1 j v, b.2)

private theorem update_not {f : Fin L → Bool} {j : Fin L} {v : Bool} (h : ¬f j = v) :
    Function.update (Function.update f j v) j (!v) = f := by
  rw [Function.update_idem]
  have h1 : (!v) = f j := by cases v <;> cases h' : f j <;> simp_all
  rw [h1, Function.update_eq_self]

theorem setMatter_eq_some_iff (j : Fin L) (v : Bool) (a b : Config L) :
    setMatter j v b = some a ↔ setMatter j (!v) a = some b := by
  have h : ∀ (v : Bool) (a b : Config L), setMatter j v b = some a →
      setMatter j (!v) a = some b := fun v a b h ↦ by
    rw [setMatter] at h
    split_ifs at h with h1
    obtain rfl := Option.some.inj h
    simp [setMatter, update_not h1]
  exact ⟨h v a b, fun h' ↦ by simpa using h (!v) b a h'⟩

theorem setLink_eq_some_iff (j : Fin L) (v : Bool) (a b : Config L) :
    setLink j v b = some a ↔ setLink j (!v) a = some b := by
  have h : ∀ (v : Bool) (a b : Config L), setLink j v b = some a →
      setLink j (!v) a = some b := fun v a b h ↦ by
    rw [setLink] at h
    split_ifs at h with h1
    obtain rfl := Option.some.inj h
    simp [setLink, update_not h1]
  exact ⟨h v a b, fun h' ↦ by simpa using h (!v) b a h'⟩

/-- `σ⁺_j` and `σ⁻_j`. -/
def matterMove (j : Fin L) (v : Bool) : Matrix (Config L) (Config L) ℂ := moveMatrix (setMatter j v)

/-- `s⁺` and `s⁻` on the link `j`, for the spin `1/2`. -/
def linkMove (j : Fin L) (v : Bool) : Matrix (Config L) (Config L) ℂ := moveMatrix (setLink j v)

/-- `σᶻ_j`. -/
def matterZ (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  diagonal fun b ↦ if b.2 j then 1 else -1

/-- `sᶻ` on the link `j`, for the spin `1/2`. -/
def linkZ (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  diagonal fun b ↦ if b.1 j then 1 / 2 else -1 / 2

/-- `sˣ = (s⁺ + s⁻) / 2` on the link `j`. -/
def linkX (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  (1 / 2 : ℂ) • (linkMove j true + linkMove j false)

/-- `(sᶻ)² = 1 / 4` for the spin `1/2`: the electric energy is a constant. -/
theorem linkZ_sq (j : Fin L) : linkZ j ^ 2 = (1 / 4 : ℂ) • 1 := by
  rw [linkZ, pow_two, diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst h
    simp only [diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    split_ifs <;> norm_num
  · simp [h]

theorem conjTranspose_matterMove (j : Fin L) (v : Bool) :
    (matterMove j v)ᴴ = matterMove j (!v) :=
  conjTranspose_moveMatrix fun a b ↦ setMatter_eq_some_iff j v a b

theorem conjTranspose_linkMove (j : Fin L) (v : Bool) : (linkMove j v)ᴴ = linkMove j (!v) :=
  conjTranspose_moveMatrix fun a b ↦ setLink_eq_some_iff j v a b

/-! ### The Hamiltonian, the generators, the error and the protection -/

variable [NeZero L]

/-- `√(S(S+1))` for `S = 1/2`. -/
def spinNorm : ℝ := √(1 / 2 * (1 / 2 + 1))

/-- **The assisted pair creation** `σ⁻_j s⁺_{j,j+1} σ⁻_{j+1}` of `eq:H0`. -/
def pairHop (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  matterMove j false * linkMove j true * matterMove (j + 1) false

/-- The part of `H₀` that belongs to the site `j` and the link from `j` to `j + 1`. -/
def hamiltonianTerm (J a μ g : ℝ) (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  ((-J / (2 * a * spinNorm) : ℝ) : ℂ) • (pairHop j + (pairHop j)ᴴ) +
    ((μ / 2 : ℝ) : ℂ) • matterZ j + ((g ^ 2 * a / 2 : ℝ) : ℂ) • linkZ j ^ 2

/-- **The Hamiltonian `H₀`** of the quantum link model with spin `1/2`. Source:
arXiv:2104.07040v1, `eq:H0`. -/
def hamiltonian (L : ℕ) [NeZero L] (J a μ g : ℝ) : Matrix (Config L) (Config L) ℂ :=
  ∑ j : Fin L, hamiltonianTerm J a μ g j

/-- **The generator `G_j` of Gauss's law.** Source: arXiv:2104.07040v1, `eq:Gj`. -/
def gaussOp (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  ((-1) ^ (j : ℕ) / 2 : ℂ) • ((2 : ℂ) • (linkZ (j - 1) + linkZ j) + matterZ j + 1)

/-- The part of the error `H₁` that belongs to the site `j` and the link from `j` to `j + 1`. -/
def errorLocal (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  matterMove j false * matterMove (j + 1) false + matterMove j true * matterMove (j + 1) true +
    ((2 / spinNorm : ℝ) : ℂ) • linkX j

/-- **The gauge-breaking error `H₁`**: unassisted creation and annihilation of pairs and flips of
the links. Source: arXiv:2104.07040v1, `eq:error`. -/
def errorTerm (L : ℕ) [NeZero L] : Matrix (Config L) (Config L) ℂ :=
  ∑ j : Fin L, errorLocal j

/-- **The linear protection with the noncompliant sequence**, `Σ_j (-1)^{j+1} G_j`. Source:
arXiv:2104.07040v1, `eq:LinearProtection` with `c_j = (-1)^{j+1}`. -/
def protection (L : ℕ) [NeZero L] : Matrix (Config L) (Config L) ℂ :=
  ∑ j : Fin L, ((-1) ^ ((j : ℕ) + 1) : ℂ) • gaussOp j

/-- **The faulty gauge theory** `H = H₀ + λ H₁ + V Σ_j (-1)^{j+1} G_j`. Source:
arXiv:2104.07040v1, `eq:faulty`. -/
def faultyHamiltonian (L : ℕ) [NeZero L] (J a μ g lam V : ℝ) : Matrix (Config L) (Config L) ℂ :=
  hamiltonian L J a μ g + (lam : ℂ) • errorTerm L + V • protection L

/-- The gauge violation at the time `t`, `L⁻¹ Σ_j ⟨ψ| e^{iHt} G_j² e^{-iHt} |ψ⟩`. -/
def gaugeViolation (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) (t : ℝ) : ℝ :=
  (1 / L) * ∑ j : Fin L, (star ψ ⬝ᵥ flow H t (gaussOp j * gaussOp j) *ᵥ ψ).re

/-- **The gauge violation `ε(t)` of the source**, the mean over the times up to `t`. Source:
arXiv:2104.07040v1, `eq:violation`. -/
def meanGaugeViolation (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) (t : ℝ) : ℝ :=
  (1 / t) * ∫ s in (0 : ℝ)..t, gaugeViolation H ψ s

/-! ### The charges -/

/-- The integer `q_j = [n_j] + [m_{j-1}] + [m_j] - 1` with `G_j = (-1)^j q_j`. -/
def charge (j : Fin L) (b : Config L) : ℤ :=
  (b.2 j).toNat + (b.1 (j - 1)).toNat + (b.1 j).toNat - 1

/-- `Σ_j q_j`. -/
def totalCharge (b : Config L) : ℤ := ∑ j, charge j b

theorem gaussOp_eq (j : Fin L) :
    gaussOp j = diagonal fun b ↦ ((-1) ^ (j : ℕ) * charge j b : ℂ) := by
  ext a b
  by_cases h : a = b
  · subst h
    simp only [gaussOp, linkZ, matterZ, charge, Matrix.smul_apply, Matrix.add_apply,
      diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
    cases a.2 j <;> cases a.1 (j - 1) <;> cases a.1 j <;> simp <;> ring
  · simp [gaussOp, linkZ, matterZ, h]

/-- **The noncompliant protection is minus the total charge**: it separates the values of `Σ_j q_j`
only. -/
theorem protection_eq (L : ℕ) [NeZero L] :
    protection L = diagonalReal fun b ↦ -(totalCharge b : ℝ) := by
  ext a b
  rw [protection, Matrix.sum_apply]
  simp only [gaussOp_eq, Matrix.smul_apply, smul_eq_mul, diagonalReal]
  by_cases h : a = b
  · subst h
    simp only [diagonal_apply_eq, totalCharge]
    push_cast
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← pow_add, Odd.neg_one_pow ⟨j, by ring⟩]
    ring
  · simp [h]

theorem gaussOp_eq_smul (j : Fin L) :
    gaussOp j = ((-1) ^ (j : ℕ) : ℂ) • diagonalReal fun b : Config L ↦ (charge j b : ℝ) := by
  rw [gaussOp_eq, diagonalReal, ← diagonal_smul]
  congr 1

theorem isHermitian_gaussOp (j : Fin L) : (gaussOp j).IsHermitian := by
  rw [Matrix.IsHermitian, gaussOp_eq_smul, conjTranspose_smul, (isHermitian_diagonalReal _).eq]
  simp

/-! ### Gauge invariance -/

/-- The move of the assisted pair creation. -/
def hopMove (j : Fin L) (b : Config L) : Option (Config L) :=
  ((setMatter (j + 1) false b).bind (setLink j true)).bind (setMatter j false)

theorem pairHop_eq (j : Fin L) : pairHop j = moveMatrix (hopMove j) := by
  rw [pairHop, matterMove, linkMove, matterMove, mul_assoc, moveMatrix_mul, moveMatrix_mul]
  rfl

/-- The assisted pair creation does not change any charge `q_k`. -/
theorem charge_hopMove {j : Fin L} {a b : Config L} (h : hopMove j b = some a) (k : Fin L) :
    charge k a = charge k b := by
  obtain ⟨d, h, h3⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp h
  rw [setMatter] at h1 h3
  rw [setLink] at h2
  split_ifs at h1 h2 h3 with h1' h2' h3'
  obtain rfl := Option.some.inj h1
  obtain rfl := Option.some.inj h2
  obtain rfl := Option.some.inj h3
  clear h h1 h2 h3
  dsimp only at h2' h3' ⊢
  rename' h1' => h1, h2' => h2, h3' => h3
  have h4 : j ≠ j + 1 := fun e ↦ h3 (by rw [← e, Function.update_self])
  rw [Function.update_of_ne h4] at h3
  simp only [Bool.not_eq_false, Bool.not_eq_true] at h1 h2 h3
  have h5 : ∀ k : Fin L, k - 1 = j ↔ k = j + 1 := fun k ↦ sub_eq_iff_eq_add
  unfold charge
  by_cases hk : k = j
  · subst hk
    have h6 : k - 1 ≠ k := fun e ↦ h4 ((h5 k).mp e)
    simp [Function.update_of_ne h6, h2, h3]
  · by_cases hk' : k = j + 1
    · subst hk'
      simp [h1, h2, Function.update_of_ne hk]
    · have h6 : k - 1 ≠ j := fun e ↦ hk' ((h5 k).mp e)
      simp [Function.update_of_ne hk, Function.update_of_ne hk', Function.update_of_ne h6]

/-- Every term of `H₀` is gauge invariant. -/
theorem commute_hamiltonianTerm_gaussOp (J a μ g : ℝ) (j k : Fin L) :
    Commute (hamiltonianTerm J a μ g j) (gaussOp k) := by
  rw [gaussOp_eq_smul]
  refine Commute.smul_right ?_ _
  set D := diagonalReal fun b : Config L ↦ (charge k b : ℝ)
  have h1 : ∀ j, Commute (pairHop j) D := fun j ↦ by
    have h := diagonalReal_mul_moveMatrix_sub (f := hopMove j)
      (n := fun b : Config L ↦ (charge k b : ℝ)) (r := 0)
      fun a b h ↦ by rw [charge_hopMove h, add_zero]
    rw [Complex.ofReal_zero, zero_smul, sub_eq_zero] at h
    rw [pairHop_eq]
    exact h.symm
  have h2 : ∀ j, Commute (pairHop j)ᴴ D := fun j ↦ by
    have h := (h1 j).star_star
    rwa [star_eq_conjTranspose, star_eq_conjTranspose, (isHermitian_diagonalReal _).eq] at h
  have h3 : ∀ d : Config L → ℂ, Commute (diagonal d) D := fun d ↦ by
    rw [commute_iff_eq]
    simp only [D, diagonalReal, diagonal_mul_diagonal, mul_comm]
  exact ((((h1 j).add_left (h2 j)).smul_left _).add_left ((h3 _).smul_left _)).add_left
    (((h3 _).pow_left 2).smul_left _)

/-- **The gauge invariance of `H₀`**, `[H₀, G_k] = 0`. Source: arXiv:2104.07040v1, after `eq:Gj`. -/
theorem commute_hamiltonian_gaussOp (J a μ g : ℝ) (k : Fin L) :
    Commute (hamiltonian L J a μ g) (gaussOp k) :=
  Commute.sum_left _ _ _ fun j _ ↦ commute_hamiltonianTerm_gaussOp J a μ g j k

theorem isHermitian_hamiltonianTerm (J a μ g : ℝ) (j : Fin L) :
    (hamiltonianTerm J a μ g j).IsHermitian := by
  have h1 : ∀ d : Config L → ℂ, (∀ b, star (d b) = d b) → (diagonal d)ᴴ = diagonal d :=
    fun d h ↦ by
      rw [diagonal_conjTranspose]
      exact congrArg _ (funext h)
  have hz : ∀ j : Fin L, (matterZ j)ᴴ = matterZ j := fun j ↦ h1 _ fun b ↦ by split_ifs <;> simp
  have hl : ∀ j : Fin L, (linkZ j)ᴴ = linkZ j := fun j ↦ h1 _ fun b ↦ by split_ifs <;> simp
  rw [Matrix.IsHermitian, hamiltonianTerm]
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_pow, conjTranspose_conjTranspose,
    hz, hl, RCLike.star_def, Complex.conj_ofReal]
  rw [add_comm (pairHop j)ᴴ]

theorem isHermitian_hamiltonian (J a μ g : ℝ) : (hamiltonian L J a μ g).IsHermitian := by
  rw [Matrix.IsHermitian, hamiltonian, conjTranspose_sum]
  exact sum_congr rfl fun j _ ↦ isHermitian_hamiltonianTerm J a μ g j

/-! ### The change of the total charge by the error -/

theorem totalCharge_eq (b : Config L) :
    totalCharge b = ∑ j, ((b.2 j).toNat : ℤ) + 2 * ∑ j, ((b.1 j).toNat : ℤ) - L := by
  have h : ∑ j : Fin L, ((b.1 (j - 1)).toNat : ℤ) = ∑ j, ((b.1 j).toNat : ℤ) :=
    Equiv.sum_comp (Equiv.subRight 1) fun j ↦ ((b.1 j).toNat : ℤ)
  simp only [totalCharge, charge, sum_sub_distrib, sum_add_distrib, h]
  simp
  ring

omit [NeZero L] in
private theorem sum_update_toNat {f : Fin L → Bool} {j : Fin L} {v : Bool} (h : ¬f j = v) :
    ∑ k, ((Function.update f j v k).toNat : ℤ) =
      ∑ k, ((f k).toNat : ℤ) + if v then 1 else -1 := by
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun k ↦ ((f k).toNat : ℤ))
    (mem_univ j), Function.update_self]
  have h1 : ∑ k ∈ univ.erase j, ((Function.update f j v k).toNat : ℤ) =
      ∑ k ∈ univ.erase j, ((f k).toNat : ℤ) :=
    sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [h1]
  cases v <;> cases h' : f j <;> simp_all <;> ring

theorem totalCharge_setMatter {j : Fin L} {v : Bool} {a b : Config L}
    (h : setMatter j v b = some a) : totalCharge a = totalCharge b + if v then 1 else -1 := by
  rw [setMatter] at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  rw [totalCharge_eq, totalCharge_eq, sum_update_toNat h1]
  ring

theorem totalCharge_setLink {j : Fin L} {v : Bool} {a b : Config L}
    (h : setLink j v b = some a) : totalCharge a = totalCharge b + 2 * if v then 1 else -1 := by
  rw [setLink] at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  rw [totalCharge_eq, totalCharge_eq, sum_update_toNat h1]
  ring

/-- The part of an error term that raises the total charge by two. -/
def raiseLocal (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  matterMove j true * matterMove (j + 1) true + ((1 / spinNorm : ℝ) : ℂ) • linkMove j true

/-- The part of the error that raises the total charge by two. -/
def errorRaise (L : ℕ) [NeZero L] : Matrix (Config L) (Config L) ℂ := ∑ j : Fin L, raiseLocal j

omit [NeZero L] in
theorem commute_matterMove (j k : Fin L) (v : Bool) :
    Commute (matterMove j v) (matterMove k v) := by
  rcases eq_or_ne j k with rfl | h
  · exact Commute.refl _
  · rw [commute_iff_eq, matterMove, matterMove, moveMatrix_mul, moveMatrix_mul]
    congr 1
    funext b
    simp only [setMatter]
    by_cases h1 : b.2 j = v <;> by_cases h2 : b.2 k = v <;>
      simp [h1, h2, setMatter, Function.update_of_ne h, Function.update_of_ne h.symm,
        Function.update_comm h]

theorem conjTranspose_raiseLocal (j : Fin L) :
    (raiseLocal j)ᴴ = matterMove j false * matterMove (j + 1) false +
      ((1 / spinNorm : ℝ) : ℂ) • linkMove j false := by
  rw [raiseLocal, conjTranspose_add, conjTranspose_mul, conjTranspose_matterMove,
    conjTranspose_matterMove, conjTranspose_smul, conjTranspose_linkMove, RCLike.star_def,
    Complex.conj_ofReal, Bool.not_true, (commute_matterMove (j + 1) j false).eq]

theorem conjTranspose_errorRaise (L : ℕ) [NeZero L] :
    (errorRaise L)ᴴ = ∑ j : Fin L, (raiseLocal j)ᴴ := by
  rw [errorRaise, conjTranspose_sum]

theorem errorLocal_eq (j : Fin L) : errorLocal j = raiseLocal j + (raiseLocal j)ᴴ := by
  have h : ((2 / spinNorm : ℝ) : ℂ) * (1 / 2) = ((1 / spinNorm : ℝ) : ℂ) := by
    push_cast
    ring
  rw [conjTranspose_raiseLocal, errorLocal, raiseLocal, linkX, smul_smul, h, smul_add]
  abel

theorem errorTerm_eq (L : ℕ) [NeZero L] : errorTerm L = errorRaise L + (errorRaise L)ᴴ := by
  rw [errorTerm, conjTranspose_errorRaise, errorRaise, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ errorLocal_eq j

theorem isHermitian_errorLocal (j : Fin L) : (errorLocal j).IsHermitian := by
  rw [errorLocal_eq, Matrix.IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

theorem isHermitian_errorTerm (L : ℕ) [NeZero L] : (errorTerm L).IsHermitian := by
  rw [errorTerm_eq, Matrix.IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

/-- The unassisted creation or annihilation of a pair, as a move. -/
def pairMove (j : Fin L) (v : Bool) (b : Config L) : Option (Config L) :=
  (setMatter (j + 1) v b).bind (setMatter j v)

theorem matterMove_mul_matterMove (j : Fin L) (v : Bool) :
    matterMove j v * matterMove (j + 1) v = moveMatrix (pairMove j v) := by
  rw [matterMove, matterMove, moveMatrix_mul]
  rfl

/-- The adjoint of the assisted pair creation, as a move. -/
def hopBack (j : Fin L) (b : Config L) : Option (Config L) :=
  ((setMatter j true b).bind (setLink j false)).bind (setMatter (j + 1) true)

theorem conjTranspose_pairHop (j : Fin L) : (pairHop j)ᴴ = moveMatrix (hopBack j) := by
  rw [pairHop, conjTranspose_mul, conjTranspose_mul, conjTranspose_matterMove,
    conjTranspose_matterMove, conjTranspose_linkMove, Bool.not_true, Bool.not_false, matterMove,
    linkMove, matterMove, moveMatrix_mul, moveMatrix_mul]
  rfl

/-- **The noncompliant protection gives every error term the energy `2 V` or `-2 V`**:
`[Σ_j c_j G_j, h⁺] = -2 h⁺`. -/
theorem diagonalReal_mul_raiseLocal_sub (j : Fin L) :
    (diagonalReal fun b : Config L ↦ -(totalCharge b : ℝ)) * raiseLocal j -
      raiseLocal j * (diagonalReal fun b : Config L ↦ -(totalCharge b : ℝ)) =
        ((-2 : ℝ) : ℂ) • raiseLocal j := by
  have h1 := diagonalReal_mul_moveMatrix_sub (f := pairMove j true)
    (n := fun b ↦ -(totalCharge b : ℝ)) (r := -2) fun a b h ↦ by
      obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.mp h
      rw [totalCharge_setMatter h4, totalCharge_setMatter h3]
      push_cast
      simp
      ring
  have h2 := diagonalReal_mul_moveMatrix_sub (f := setLink j true)
    (n := fun b ↦ -(totalCharge b : ℝ)) (r := -2) fun a b h ↦ by
      rw [totalCharge_setLink h]
      push_cast
      simp
      ring
  rw [raiseLocal, matterMove_mul_matterMove, linkMove, mul_add, add_mul, add_sub_add_comm, h1,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, h2, smul_add, smul_comm]

/-- `[Σ_j c_j G_j, h⁻] = 2 h⁻`. -/
theorem diagonalReal_mul_conjTranspose_raiseLocal_sub (j : Fin L) :
    (diagonalReal fun b : Config L ↦ -(totalCharge b : ℝ)) * (raiseLocal j)ᴴ -
      (raiseLocal j)ᴴ * (diagonalReal fun b : Config L ↦ -(totalCharge b : ℝ)) =
        ((2 : ℝ) : ℂ) • (raiseLocal j)ᴴ := by
  have h := congrArg conjTranspose (diagonalReal_mul_raiseLocal_sub j)
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    (isHermitian_diagonalReal _).eq, conjTranspose_smul] at h
  rw [← neg_sub, h, ← neg_smul]
  simp

/-- An error term has no matrix element between equal values of `Σ_j c_j G_j`: there is no resonance
of first order. -/
theorem levelPart_errorLocal (j : Fin L) :
    levelPart (fun b : Config L ↦ -(totalCharge b : ℝ)) (errorLocal j) = 0 := by
  rw [errorLocal_eq, levelPart_add,
    levelPart_of_shift (by norm_num) (diagonalReal_mul_raiseLocal_sub j),
    levelPart_of_shift (by norm_num) (diagonalReal_mul_conjTranspose_raiseLocal_sub j), add_zero]

theorem levelPart_errorTerm (L : ℕ) [NeZero L] :
    levelPart (fun b : Config L ↦ -(totalCharge b : ℝ)) (errorTerm L) = 0 := by
  rw [errorTerm, levelPart_sum]
  exact sum_eq_zero fun j _ ↦ levelPart_errorLocal j

theorem levelPrimitive_errorTerm (L : ℕ) [NeZero L] :
    levelPrimitive (fun b : Config L ↦ -(totalCharge b : ℝ)) (errorTerm L) =
      (1 / 2 : ℂ) • errorRaise L - (1 / 2 : ℂ) • (errorRaise L)ᴴ := by
  have h1 : levelPrimitive (fun b : Config L ↦ -(totalCharge b : ℝ)) (errorRaise L) =
      (1 / 2 : ℂ) • errorRaise L := by
    rw [levelPrimitive_of_shift (r := -2) (by
      rw [errorRaise, mul_sum, sum_mul, ← sum_sub_distrib, smul_sum]
      exact sum_congr rfl fun j _ ↦ diagonalReal_mul_raiseLocal_sub j)]
    norm_num
  have h2 : levelPrimitive (fun b : Config L ↦ -(totalCharge b : ℝ)) (errorRaise L)ᴴ =
      -((1 / 2 : ℂ) • (errorRaise L)ᴴ) := by
    rw [levelPrimitive_of_shift (r := 2) (by
      rw [conjTranspose_errorRaise, mul_sum, sum_mul, ← sum_sub_distrib, smul_sum]
      exact sum_congr rfl fun j _ ↦ diagonalReal_mul_conjTranspose_raiseLocal_sub j), ← neg_smul]
    norm_num
  rw [errorTerm_eq, levelPrimitive_add, h1, h2, sub_eq_add_neg]

/-- The Hamiltonian commutes with the protection. -/
theorem commute_protection_hamiltonian (J a μ g : ℝ) :
    Commute (protection L) (hamiltonian L J a μ g) :=
  Commute.sum_left _ _ _ fun j _ ↦ ((commute_hamiltonian_gaussOp J a μ g j).symm).smul_left _

theorem isHermitian_faultyHamiltonian (J a μ g lam V : ℝ) :
    (faultyHamiltonian L J a μ g lam V).IsHermitian := by
  have h : (protection L).IsHermitian := by
    rw [protection_eq]
    exact isHermitian_diagonalReal _
  rw [Matrix.IsHermitian, faultyHamiltonian, conjTranspose_add, conjTranspose_add,
    conjTranspose_smul, conjTranspose_smul, (isHermitian_hamiltonian J a μ g).eq,
    (isHermitian_errorTerm L).eq, h.eq, star_trivial V, Complex.star_def, Complex.conj_ofReal]

/-! ### The gauge violation -/

/-- The mean over `[0, t]` of a continuous nonnegative function is at least half of a lower bound
that holds on `[t / 2, t]`. -/
theorem half_le_mean {F : ℝ → ℝ} (hc : Continuous F) (h0 : ∀ s, 0 ≤ F s) {t c : ℝ} (ht : 0 < t)
    (h : ∀ s ∈ Set.Icc (t / 2) t, c ≤ F s) : c / 2 ≤ (1 / t) * ∫ s in (0 : ℝ)..t, F s := by
  have h1 : c * (t / 2) ≤ ∫ s in (t / 2)..t, F s := by
    have h2 := intervalIntegral.integral_mono_on (by linarith : t / 2 ≤ t)
      (intervalIntegrable_const (c := c)) (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..(t / 2), F s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ h0 s
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (t / 2)) (hc.intervalIntegrable (t / 2) t)
  rw [← h3, one_div, ← div_eq_inv_mul, le_div_iff₀ ht]
  linarith

section Violation

variable {H : Matrix (Config L) (Config L) ℂ} (hH : H.IsHermitian) (ψ : Config L → ℂ)
include hH

/-- The gauge violation as a sum of squared lengths. -/
theorem gaugeViolation_eq (t : ℝ) :
    gaugeViolation H ψ t = (1 / L) * ∑ j : Fin L,
      ‖WithLp.toLp 2 (gaussOp j *ᵥ (exp ((-t) • (Complex.I • H)) *ᵥ ψ))‖ ^ 2 := by
  let _ : NormedAlgebra ℚ (Matrix (Config L) (Config L) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [gaugeViolation]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  have h1 : exp (t • (Complex.I • H)) = (exp ((-t) • (Complex.I • H)))ᴴ := by
    rw [← star_eq_conjTranspose, star_exp, star_smul, star_smul, star_eq_conjTranspose H, hH.eq,
      Complex.star_def, Complex.conj_I, star_trivial (-t), neg_smul, neg_smul, smul_neg, neg_neg]
  set v := exp ((-t) • (Complex.I • H)) *ᵥ ψ with hv
  have h2 : star ψ ⬝ᵥ flow H t (gaussOp j * gaussOp j) *ᵥ ψ =
      star (gaussOp j *ᵥ v) ⬝ᵥ gaussOp j *ᵥ v := by
    rw [flow, ← mulVec_mulVec, ← mulVec_mulVec, ← hv, ← mulVec_mulVec, h1, dotProduct_mulVec,
      ← star_mulVec, ← hv, star_dotProduct_mulVec_of_isHermitian (isHermitian_gaussOp j)]
  rw [h2, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem gaugeViolation_nonneg (t : ℝ) : 0 ≤ gaugeViolation H ψ t := by
  rw [gaugeViolation_eq hH]
  positivity

/-- **A component in another gauge sector is a gauge violation**: if `G_j φ = z φ`, then
`ε ≥ |z|² |⟨φ, ψ(t)⟩|² / (L ‖φ‖²)`. -/
theorem le_gaugeViolation {j : Fin L} {φ : Config L → ℂ} {z : ℂ}
    (hφ : gaussOp j *ᵥ φ = z • φ) (t : ℝ) :
    ‖z‖ ^ 2 * ‖star φ ⬝ᵥ exp ((-t) • (Complex.I • H)) *ᵥ ψ‖ ^ 2 ≤
      L * ‖WithLp.toLp 2 φ‖ ^ 2 * gaugeViolation H ψ t := by
  set v := exp ((-t) • (Complex.I • H)) *ᵥ ψ with hv
  have h1 : ‖z‖ * ‖star φ ⬝ᵥ v‖ ≤ ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 (gaussOp j *ᵥ v)‖ := by
    have h := norm_star_dotProduct_le φ (gaussOp j *ᵥ v)
    rwa [star_dotProduct_mulVec_of_isHermitian (isHermitian_gaussOp j), hφ, star_smul,
      smul_dotProduct, norm_smul, norm_star] at h
  have h2 : ‖WithLp.toLp 2 (gaussOp j *ᵥ v)‖ ^ 2 ≤ L * gaugeViolation H ψ t := by
    rw [gaugeViolation_eq hH, ← mul_assoc, mul_one_div_cancel (by exact_mod_cast NeZero.ne L),
      one_mul]
    exact single_le_sum (f := fun j ↦ ‖WithLp.toLp 2 (gaussOp j *ᵥ v)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ j)
  calc _ = (‖z‖ * ‖star φ ⬝ᵥ v‖) ^ 2 := by ring
    _ ≤ (‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 (gaussOp j *ᵥ v)‖) ^ 2 := by gcongr
    _ = ‖WithLp.toLp 2 φ‖ ^ 2 * ‖WithLp.toLp 2 (gaussOp j *ᵥ v)‖ ^ 2 := by ring
    _ ≤ ‖WithLp.toLp 2 φ‖ ^ 2 * (L * gaugeViolation H ψ t) := by gcongr
    _ = _ := by ring

omit hH in
theorem continuous_gaugeViolation : Continuous (gaugeViolation H ψ) := by
  unfold gaugeViolation
  refine continuous_const.mul (continuous_finsetSum univ (f := fun j t ↦
    (star ψ ⬝ᵥ flow H t (gaussOp j * gaussOp j) *ᵥ ψ).re) fun j _ ↦ Complex.continuous_re.comp ?_)
  exact continuous_const.dotProduct ((continuous_flow H _).matrix_mulVec continuous_const)

end Violation

end QuantumLinkRing

end LGT

end
