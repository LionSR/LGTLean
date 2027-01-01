/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.ZNFourier
import LGTLean.Reduction.Digital.ZNGaugeMatter

/-!
# The `ℤ_N` gauge–matter step through the P-stator

For the `ℤ_3` simulation the source realizes the gauge–matter step of a link without letting the
link interact with the matter (lines 1290–1353): a P-stator `S_P = Ṽ_D S_Q` of the link and a
control is created, the control interacts with the fermion at the start of the link, giving
`𝒰̃_W† = e^{ψ†ψ log P̃}` (`Eq:Z3AuxiliaryFermionInteraction`) and a phase `V_{W'}(θ) = e^{-iθψ†ψ}`,
the fermions tunnel by `𝒰_t`, the levels of the control are flipped by `Ṽ_F`, the control
interacts again, giving `Ṽ_F 𝒰̃_W† Ṽ_F† = 𝒰̃_W`, and
`V_{W'} 𝒰̃_W 𝒰_t 𝒰̃_W† V_{W'} S_P = S_P V_{W'} 𝒰_W 𝒰_t 𝒰_W† V_{W'}` (lines 1346–1349).

The P-stator is diagonal in the eigenbasis of `P̃`: for `Q^N = 1` and the normalization
`N^{-1/2}` of `|in⟩`, `S_P = Σ_k Π_k ⊗ |k̃⟩` with the spectral projections
`Π_k = N⁻¹ Σ_m e^{2πikm/N} Q^m` of `Q` (`LGT.Digital.pStator_eq_ketSum`), complete orthogonal
idempotents (`LGT.Digital.isCompl_zmodProj`) with `Π_k Q = e^{-2πik/N} Π_k`
(`LGT.Digital.zmodProj_mul_self`). Hence every operator
`Σ_k F_k ⊗ |k̃⟩⟨k̃|` of the system controlled by the `P̃`-eigenbasis of the control, with `F_k`
commuting with `Q`, acts on the P-stator as `Σ_k Π_k F_k` on the system
(`LGT.Digital.ctrlSum_mul_pStator`), and so does every operator of the system commuting with `Q`.
For `F_k = 1 + (e^{2πik/N} - 1) n`, `n = ψ†ψ`, the controlled operator is
`𝒰̃_W† = e^{n log P̃}`, and the operator it induces on the system is
`Σ_k Π_k (1 + (e^{2πik/N} - 1) n) = e^{log Q† · n}` (`LGT.Digital.exp_log_zmodProj_mul`), the
inverse of the interaction `e^{log Q ψ†ψ}` of `LGTLean.Reduction.Digital.ZNGaugeMatter`. The
flip `Ṽ_F |k̃⟩ = |-k̃⟩` turns `𝒰̃_W†` into its inverse `𝒰̃_W`.

For `ℤ_3` the source gives the Hamiltonian `H_D` with `V_D = e^{-i H_D π/(2√3)}` (lines
1263–1274); `LGT.Digital.exp_fourierHamiltonian` checks it: `H_D = -√3 P₁ - 2√3 P₂` for two
orthogonal projections, and the exponential is the Fourier transform `zmodFourier 3`.

The system `b` is the link and the matter together, with `Q` an operator of the system; the
matter operators enter only through their commutation with `Q`, and the matter need not be a
tensor factor.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the P-stator
(lines 916–923), the interaction of the control with the fermion
`Eq:Z3AuxiliaryFermionInteraction` and `V_{W'}(θ)` (lines 1296–1333), the flip (lines
1336–1341), the sequence on the P-stator (lines 1343–1349), and steps 1(a)–1(f) of the
complete sequence (lines 1379–1397).

**Scope restriction (finite dimensions):** as in `LGTLean.Reduction.Digital.Stator`. The source
states the sequence for `ℤ_3`; it is stated here for every `N`. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.zmodProj` — the spectral projection `Π_k = N⁻¹ Σ_m e^{2πikm/N} Q^m`.
* `LGT.Digital.ctrlSum` — `Σ_k F_k ⊗ |k̃⟩⟨k̃|`, the system controlled by the control.
* `LGT.Digital.zmodFlip` — the flip `Ṽ_F |k̃⟩ = |-k̃⟩` of the control.
* `LGT.Digital.pStator` — the P-stator `S_P = Ṽ_D S_Q`.
* `LGT.Digital.fourierHamiltonian` — the Hamiltonian `H_D` of the `ℤ_3` Fourier transform.

## Main results

* `LGT.Digital.pStator_eq_ketSum` — `S_P = Σ_k Π_k ⊗ |k̃⟩`.
* `LGT.Digital.isCompl_zmodProj` — the `Π_k` are complete orthogonal idempotents.
* `LGT.Digital.sum_stdAddChar_smul_zmodProj` — `Σ_k e^{2πik/N} Π_k = Q^{N-1}`, which is `Q†` for a
  unitary `Q`.
* `LGT.Digital.ctrlSum_mul_pStator` — `(Σ_k F_k ⊗ |k̃⟩⟨k̃|) S_P = S_P Σ_k Π_k F_k`.
* `LGT.Digital.exp_kronecker_log_zmodClock` — `𝒰̃_W† = e^{n log P̃}` is a controlled operator.
* `LGT.Digital.flip_ctrlSum` — `Ṽ_F 𝒰̃_W† Ṽ_F† = 𝒰̃_W`.
* `LGT.Digital.pStator_gaugeMatter_sequence` — the sequence of lines 1343–1349 on the P-stator.
* `LGT.Digital.pStator_gaugeMatter_step` — steps 1(a)–1(f): creating the P-stator, the
  sequence, and undoing the stator act on `|ψ⟩|in⟩` as `V_{W'} 𝒰_W 𝒰_t 𝒰_W† V_{W'}` on the
  system and return the control to `|in⟩`.
* `LGT.Digital.exp_fourierHamiltonian` — `e^{-i H_D π/(2√3)} = V_D` for `ℤ_3`.
-/

open Matrix NormedSpace ZMod
open scoped Kronecker

noncomputable section

namespace LGT

namespace Digital

/-! ### Operators controlled by a basis of the control -/

section CtrlSum

variable {b K : Type*} [Fintype b] [DecidableEq b] [Fintype K] [DecidableEq K]

/-- **The system controlled by the basis of the control**: `Σ_k F_k ⊗ |k⟩⟨k|`, acting as `F_k`
on the system when the control is in `|k⟩`. -/
def ctrlSum (F : K → Matrix b b ℂ) : Matrix (b × K) (b × K) ℂ :=
  ∑ k, F k ⊗ₖ diagonal (Pi.single k 1)

/-- **A stator diagonal in the basis of the control**: `Σ_k P_k ⊗ |k⟩`. -/
def ketSum (P : K → Matrix b b ℂ) : Matrix (b × K) b ℂ :=
  ∑ k, attachKet (Pi.single k (1 : ℂ)) * P k

omit [DecidableEq K] in
theorem kronecker_mul_attachKet (F : Matrix b b ℂ) (B : Matrix K K ℂ) (v : K → ℂ) :
    (F ⊗ₖ B) * attachKet v = attachKet (B *ᵥ v) * F := by
  classical
  rw [← Matrix.mul_one F, ← Matrix.one_mul B, mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc, one_kronecker_mul_attachKet, kronecker_one_mul_attachKet]

omit [Fintype b] in
theorem diagonal_single_mul_diagonal_single (k j : K) :
    diagonal (Pi.single k (1 : ℂ)) * diagonal (Pi.single j 1) =
      if k = j then diagonal (Pi.single k 1) else 0 := by
  rw [diagonal_mul_diagonal]
  split_ifs with h
  · subst h
    congr 1
    funext x
    by_cases hx : x = k
    · subst hx
      simp
    · simp [hx]
  · rw [← diagonal_zero]
    congr 1
    funext x
    by_cases hx : x = k
    · subst hx
      simp [Ne.symm h]
    · simp [Pi.single_apply, hx]

omit [Fintype b] [Fintype K] [DecidableEq K] in
theorem attachKet_zero : (attachKet (0 : K → ℂ) : Matrix (b × K) b ℂ) = 0 := by
  ext p i
  simp [attachKet_apply]

/-- A controlled operator on a basis state of the control: `(Σ_k F_k ⊗ |k⟩⟨k|) |ψ⟩|j⟩ =
(F_j |ψ⟩)|j⟩`. -/
theorem ctrlSum_mul_attachKet_single (F : K → Matrix b b ℂ) (j : K) :
    ctrlSum F * attachKet (Pi.single j (1 : ℂ)) = attachKet (Pi.single j (1 : ℂ)) * F j := by
  have h : ∀ k, diagonal (Pi.single k (1 : ℂ)) *ᵥ Pi.single j 1 =
      if k = j then Pi.single j 1 else 0 := fun k ↦ by
    funext x
    rw [mulVec_diagonal]
    by_cases hx : x = k
    · subst hx
      by_cases hj : x = j
      · subst hj
        simp
      · simp [hj]
    · by_cases hk : k = j
      · subst hk
        simp [hx]
      · simp [Pi.single_apply, hx, hk]
  rw [ctrlSum, Matrix.sum_mul, Finset.sum_eq_single j]
  · rw [kronecker_mul_attachKet, h, ite_eq_left rfl]
  · intro k _ hk
    rw [kronecker_mul_attachKet, h, ite_eq_right hk, attachKet_zero, Matrix.zero_mul]
  · simp

/-- **A controlled operator on a stator diagonal in the basis of the control**: for
`S = Σ_k P_k ⊗ |k⟩` with orthogonal idempotents `P_k`, and `F_k` commuting with every `P_j`,
`(Σ_k F_k ⊗ |k⟩⟨k|) S = S Σ_k P_k F_k`. -/
theorem ctrlSum_mul_ketSum {P F : K → Matrix b b ℂ} (hP : OrthogonalIdempotents P)
    (hF : ∀ k j, Commute (F k) (P j)) :
    ctrlSum F * ketSum P = ketSum P * ∑ k, P k * F k := by
  rw [ketSum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.mul_assoc, ctrlSum_mul_attachKet_single, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_sum, Finset.sum_eq_single k, ← Matrix.mul_assoc (P k), (hP.idem k).eq,
    (hF k k).eq]
  · intro j _ hj
    rw [← Matrix.mul_assoc, hP.ortho (Ne.symm hj), Matrix.zero_mul]
  · simp

/-- An operator of the system commuting with the `P_k` passes through `S = Σ_k P_k ⊗ |k⟩`. -/
theorem kronecker_one_mul_ketSum {P : K → Matrix b b ℂ} {R : Matrix b b ℂ}
    (hR : ∀ k, Commute R (P k)) :
    (R ⊗ₖ (1 : Matrix K K ℂ)) * ketSum P = ketSum P * R := by
  rw [ketSum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.mul_assoc, kronecker_one_mul_attachKet, Matrix.mul_assoc, (hR k).eq,
    Matrix.mul_assoc]

omit [DecidableEq b] in
/-- Controlled operators multiply as their operators. -/
theorem ctrlSum_mul (F F' : K → Matrix b b ℂ) :
    ctrlSum F * ctrlSum F' = ctrlSum (F * F') := by
  rw [ctrlSum, ctrlSum, ctrlSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single k, ← mul_kronecker_mul,
    diagonal_single_mul_diagonal_single, ite_eq_left rfl, Pi.mul_apply]
  · intro j _ hj
    rw [← mul_kronecker_mul, diagonal_single_mul_diagonal_single, ite_eq_right (Ne.symm hj),
      kronecker_zero]
  · simp

omit [Fintype b] [DecidableEq b] [DecidableEq K] in
theorem kronecker_finsetSum {m n p q : Type*} (A : Matrix m n ℂ) (B : K → Matrix p q ℂ) :
    A ⊗ₖ ∑ k, B k = ∑ k, A ⊗ₖ B k := by
  ext i j
  simp [Matrix.sum_apply, Finset.mul_sum]

omit [Fintype b] [DecidableEq b] in
theorem sum_diagonal_single : ∑ k : K, diagonal (Pi.single k (1 : ℂ)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.sum_apply, Pi.single_apply]
  · simp [Matrix.sum_apply, h]

omit [Fintype b] in
theorem ctrlSum_one : ctrlSum (1 : K → Matrix b b ℂ) = 1 := by
  rw [ctrlSum]
  simp only [Pi.one_apply]
  rw [← kronecker_finsetSum, sum_diagonal_single, one_kronecker_one]

end CtrlSum

/-! ### The spectral projections of a `ℤ_N` link operator -/

variable (N : ℕ) [NeZero N] {b : Type*} [Fintype b] [DecidableEq b]

/-- **The spectral projection** `Π_k = N⁻¹ Σ_m e^{2πikm/N} Q^m` of an operator with `Q^N = 1`,
onto the eigenvalue `e^{-2πik/N}` of `Q`. -/
def zmodProj (Q : Matrix b b ℂ) (k : ZMod N) : Matrix b b ℂ :=
  (N : ℂ)⁻¹ • ∑ m : ZMod N, (stdAddChar (k * m) : ℂ) • Q ^ m.val

/-- **The P-stator is diagonal in the eigenbasis of `P̃`**: `S_P = Ṽ_D S_Q = Σ_k Π_k ⊗ |k̃⟩` for
the initial state `|in⟩ = N^{-1/2} Σ_m |m̃⟩`. Source: arXiv:1607.08121, lines 916–923. -/
theorem pStator_eq_ketSum (Q : Matrix b b ℂ) :
    ((1 : Matrix b b ℂ) ⊗ₖ zmodFourier N) * stator (ctrlPow Q) (fun _ ↦ Complex.invSqrt N) =
      ketSum (zmodProj N Q) := by
  rw [ketSum, ← sum_attachKet_single_mul_statorKraus (((1 : Matrix b b ℂ) ⊗ₖ zmodFourier N) * _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ext i j
  rw [statorKraus_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i
    (fun i' _ hi' ↦ Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hi']) (by simp)]
  simp only [kroneckerMap_apply, one_apply_eq, one_mul, stator_ctrlPow_apply, zmodProj,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, zmodFourier, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h := Complex.invSqrt_mul_self (Nat.cast_nonneg (α := ℝ) N)
  push_cast at h
  rw [← h]
  ring

variable {N}

omit [Fintype b] [DecidableEq b] in
theorem pow_val_add_one {M : Type*} [Monoid M] {Q : M} (hQ : Q ^ N = 1) (m : ZMod N) :
    Q ^ (m + 1).val = Q ^ m.val * Q := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hQ, pow_add, ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod _ hQ, pow_one]

/-- `Π_k Q = e^{-2πik/N} Π_k`. -/
theorem zmodProj_mul_self {Q : Matrix b b ℂ} (hQ : Q ^ N = 1) (k : ZMod N) :
    zmodProj N Q k * Q = (stdAddChar (-k) : ℂ) • zmodProj N Q k := by
  have h : ∑ m : ZMod N, (stdAddChar (k * m) : ℂ) • Q ^ (m + 1).val =
      ∑ m : ZMod N, (stdAddChar (k * (m - 1)) : ℂ) • Q ^ m.val :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun m ↦ by simp
  rw [zmodProj, smul_mul_assoc, Finset.sum_mul]
  simp only [smul_mul_assoc, ← pow_val_add_one hQ]
  rw [h, smul_comm (stdAddChar (-k) : ℂ)]
  refine congrArg (fun M : Matrix b b ℂ ↦ (N : ℂ)⁻¹ • M) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem zmodProj_mul_pow_val {Q : Matrix b b ℂ} (hQ : Q ^ N = 1) (k m : ZMod N) :
    zmodProj N Q k * Q ^ m.val = (stdAddChar (-(k * m)) : ℂ) • zmodProj N Q k := by
  suffices h : ∀ j : ℕ,
      zmodProj N Q k * Q ^ j = (stdAddChar (-(k * (j : ZMod N))) : ℂ) • zmodProj N Q k by
    rw [h, ZMod.natCast_zmod_val]
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, smul_mul_assoc, zmodProj_mul_self hQ, smul_smul,
      ← AddChar.map_add_eq_mul]
    congr 2
    push_cast
    ring

theorem commute_zmodProj {Q R : Matrix b b ℂ} (h : Commute R Q) (k : ZMod N) :
    Commute R (zmodProj N Q k) :=
  by
    unfold zmodProj
    apply Commute.smul_right
    exact Commute.sum_right _ _ _ fun m _ ↦ (h.pow_right m.val).smul_right _

/-- **The spectral projections are complete orthogonal idempotents.** -/
theorem isCompl_zmodProj {Q : Matrix b b ℂ} (hQ : Q ^ N = 1) :
    CompleteOrthogonalIdempotents (zmodProj N Q) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hprod : ∀ k j, zmodProj N Q k * zmodProj N Q j =
      if k = j then zmodProj N Q k else 0 := fun k j ↦ by
    nth_rewrite 2 [zmodProj]
    rw [Matrix.mul_smul, Finset.mul_sum]
    simp only [Matrix.mul_smul, zmodProj_mul_pow_val hQ, smul_smul, ← Finset.sum_smul]
    have hs : ∑ m : ZMod N, (stdAddChar (j * m) : ℂ) * stdAddChar (-(k * m)) =
        ∑ m : ZMod N, stdAddChar (m * (j - k)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hs, AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), ZMod.card]
    by_cases hkj : k = j
    · subst hkj
      simp [hN]
    · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hkj)), ite_eq_right hkj, Nat.cast_zero,
        mul_zero, zero_smul]
  refine ⟨⟨fun k ↦ ?_, fun k j hkj ↦ ?_⟩, ?_⟩
  · rw [IsIdempotentElem, hprod, ite_eq_left rfl]
  · change _ * _ = 0
    rw [hprod, ite_eq_right hkj]
  · simp only [zmodProj, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hs : ∀ m : ZMod N, ∑ k : ZMod N, (stdAddChar (k * m) : ℂ) =
        if m = 0 then (N : ℂ) else 0 := fun m ↦ by
      rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), ZMod.card]
      split_ifs <;> simp
    simp only [hs, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ZMod.val_zero, pow_zero, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- **The spectral decomposition of `Q^{N-1}`**: `Σ_k e^{2πik/N} Π_k = Q^{N-1}`, which is `Q†` for
a unitary `Q` (`LGT.Digital.conjTranspose_eq_pow_pred`): `P̃` and `Q†` have the same eigenvalue
`e^{2πik/N}` on `|k̃⟩` and on the range of `Π_k`. Source: arXiv:1607.08121, lines 916–923. -/
theorem sum_stdAddChar_smul_zmodProj {Q : Matrix b b ℂ} (hQ : Q ^ N = 1) :
    ∑ k, (stdAddChar k : ℂ) • zmodProj N Q k = Q ^ (N - 1) := by
  have h := congrArg (· * Q ^ ((-1 : ZMod N)).val) (isCompl_zmodProj hQ).complete
  simp only [Finset.sum_mul, zmodProj_mul_pow_val hQ, mul_neg, mul_one, neg_neg,
    Matrix.one_mul] at h
  have h1 := pow_val_sub_one hQ (0 : ZMod N)
  rw [zero_sub, ZMod.val_zero, pow_zero, one_mul] at h1
  rw [h, h1]

/-! ### The interaction of the control with the matter -/

/-- **The flip of the control**, `Ṽ_F |k̃⟩ = |-k̃⟩`, which reverses the levels `m̃_F`.
Source: arXiv:1607.08121, lines 1336–1341. -/
def zmodFlip : Matrix (ZMod N) (ZMod N) ℂ :=
  of fun k m ↦ if k = -m then 1 else 0

theorem zmodFlip_mul_apply (A : Matrix (ZMod N) (ZMod N) ℂ) (i j : ZMod N) :
    (zmodFlip * A : Matrix (ZMod N) (ZMod N) ℂ) i j = A (-i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-i)]
  · simp [zmodFlip]
  · intro x _ hx
    have : ¬i = -x := fun h ↦ hx (by rw [h, neg_neg])
    simp [zmodFlip, this]
  · simp

theorem mul_zmodFlip_apply (A : Matrix (ZMod N) (ZMod N) ℂ) (i j : ZMod N) :
    (A * zmodFlip : Matrix (ZMod N) (ZMod N) ℂ) i j = A i (-j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-j)]
  · simp [zmodFlip]
  · intro x _ hx
    simp [zmodFlip, hx]
  · simp

theorem zmodFlip_mul_diagonal_single_mul_zmodFlip (k : ZMod N) :
    zmodFlip * diagonal (Pi.single k (1 : ℂ)) * zmodFlip = diagonal (Pi.single (-k) 1) := by
  ext i j
  rw [mul_zmodFlip_apply, zmodFlip_mul_apply, diagonal_apply, diagonal_apply]
  simp only [neg_inj]
  by_cases hij : i = j
  · subst hij
    simp [Pi.single_apply, neg_eq_iff_eq_neg]
  · simp [hij]

theorem zmodFlip_mul_self : (zmodFlip : Matrix (ZMod N) (ZMod N) ℂ) * zmodFlip = 1 := by
  ext i j
  rw [zmodFlip_mul_apply, Matrix.one_apply]
  simp [zmodFlip, neg_eq_iff_eq_neg]

omit [NeZero N] in
theorem conjTranspose_zmodFlip : (zmodFlip : Matrix (ZMod N) (ZMod N) ℂ)ᴴ = zmodFlip := by
  ext i j
  have : j = -i ↔ i = -j := by rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]
  simp only [conjTranspose_apply, zmodFlip, of_apply, this]
  split_ifs <;> simp

/-- **The flip conjugates a controlled operator** into the operator controlled by the opposite
level: `Ṽ_F (Σ_k F_k ⊗ |k̃⟩⟨k̃|) Ṽ_F† = Σ_k F_{-k} ⊗ |k̃⟩⟨k̃|`. Source: arXiv:1607.08121,
lines 1336–1341. -/
theorem flip_ctrlSum (F : ZMod N → Matrix b b ℂ) :
    ((1 : Matrix b b ℂ) ⊗ₖ zmodFlip) * ctrlSum F * ((1 : Matrix b b ℂ) ⊗ₖ zmodFlip)ᴴ =
      ctrlSum fun k ↦ F (-k) := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_zmodFlip, ctrlSum, ctrlSum,
    Finset.mul_sum, Finset.sum_mul]
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    zmodFlip_mul_diagonal_single_mul_zmodFlip]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k ↦ by simp

/-- The levels of the interaction: `1 + (e^{2πik/N} - 1) n`, which is `e^{n log e^{2πik/N}}`. -/
def ctrlLevel (num : Matrix b b ℂ) (k : ZMod N) : Matrix b b ℂ :=
  1 + ((stdAddChar k : ℂ) - 1) • num

theorem ctrlLevel_neg_mul_ctrlLevel {num : Matrix b b ℂ} (hnum : IsIdempotentElem num)
    (k : ZMod N) : ctrlLevel num (-k) * ctrlLevel num k = 1 := by
  have h : (stdAddChar (-k) : ℂ) * stdAddChar k = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hc : ((stdAddChar (-k) : ℂ) - 1) + ((stdAddChar k : ℂ) - 1) +
      ((stdAddChar (-k) : ℂ) - 1) * ((stdAddChar k : ℂ) - 1) = 0 := by
    linear_combination h
  have e : ∀ x y : ℂ, (1 + x • num) * (1 + y • num) = 1 + (x + y + x * y) • num := fun x y ↦ by
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul, hnum.eq, add_smul, add_smul]
    abel
  rw [ctrlLevel, ctrlLevel, e, hc, zero_smul, add_zero]

theorem stdAddChar_ne_zero (k : ZMod N) : (stdAddChar k : ℂ) ≠ 0 := by
  rw [stdAddChar_apply]
  exact Circle.coe_ne_zero _

omit [NeZero N] [DecidableEq b] in
/-- `LGT.Digital.exp_sum_smul_of_orthogonal` for complex matrices. -/
theorem matrix_exp_sum_smul_of_orthogonal {c ι : Type*} [Fintype c] [DecidableEq c]
    {q : ι → Matrix c c ℂ} (hq : OrthogonalIdempotents q) (z : ι → ℂ) (s : Finset ι) :
    exp (∑ i ∈ s, z i • q i) = 1 + ∑ i ∈ s, (Complex.exp (z i) - 1) • q i := by
  let _ : NormedRing (Matrix c c ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix c c ℂ) := Matrix.linftyOpNormedAlgebra
  exact exp_sum_smul_of_orthogonal hq z s

/-- **The interaction of the control with the fermion**: `𝒰̃_W† = e^{n log P̃}` with
`log P̃ = Σ_k log e^{2πik/N} |k̃⟩⟨k̃|` is the operator `1 + (e^{2πik/N} - 1) n` of the system
controlled by the level `|k̃⟩` of the control. Source: arXiv:1607.08121,
`Eq:Z3AuxiliaryFermionInteraction`, lines 1311–1326. -/
theorem exp_kronecker_log_zmodClock {num : Matrix b b ℂ} (hnum : IsIdempotentElem num) :
    exp (num ⊗ₖ diagonal fun k : ZMod N ↦ Complex.log (stdAddChar k)) =
      ctrlSum (ctrlLevel num) := by
  have hq : OrthogonalIdempotents fun k : ZMod N ↦ num ⊗ₖ diagonal (Pi.single k (1 : ℂ)) := by
    refine ⟨fun k ↦ ?_, fun k j hkj ↦ ?_⟩
    · rw [IsIdempotentElem, ← mul_kronecker_mul, hnum.eq, diagonal_single_mul_diagonal_single,
        ite_eq_left rfl]
    · change _ * _ = 0
      rw [← mul_kronecker_mul, diagonal_single_mul_diagonal_single, ite_eq_right hkj,
        kronecker_zero]
  have hd : (diagonal fun k : ZMod N ↦ Complex.log (stdAddChar k)) =
      ∑ k, Complex.log (stdAddChar k) • diagonal (Pi.single k (1 : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.sum_apply, Pi.single_apply]
    · simp [Matrix.sum_apply, h]
  rw [hd, kronecker_finsetSum]
  simp only [kronecker_smul]
  rw [matrix_exp_sum_smul_of_orthogonal hq]
  simp only [Complex.exp_log (stdAddChar_ne_zero _)]
  rw [ctrlSum]
  simp only [ctrlLevel, add_kronecker, smul_kronecker, Finset.sum_add_distrib]
  rw [← kronecker_finsetSum, sum_diagonal_single, one_kronecker_one]

/-- **The flip turns `𝒰̃_W†` into its inverse `𝒰̃_W`**. Source: arXiv:1607.08121,
lines 1336–1341. -/
theorem flip_ctrlSum_ctrlLevel_mul {num : Matrix b b ℂ} (hnum : IsIdempotentElem num) :
    ((1 : Matrix b b ℂ) ⊗ₖ zmodFlip) * ctrlSum (ctrlLevel (N := N) num) *
        ((1 : Matrix b b ℂ) ⊗ₖ zmodFlip)ᴴ * ctrlSum (ctrlLevel num) = 1 := by
  rw [flip_ctrlSum, ctrlSum_mul, ← ctrlSum_one]
  congr 1
  funext k
  exact ctrlLevel_neg_mul_ctrlLevel hnum k

/-- **The operator of the system induced by `𝒰̃_W†`**: `Σ_k Π_k (1 + (e^{2πik/N} - 1) n) =
e^{log Q† · n}` with `log Q† = Σ_k log e^{2πik/N} Π_k`, the interaction `𝒰_W†` of the link and
the matter, for `n` idempotent and commuting with `Q`. Source: arXiv:1607.08121, lines 854–857
and 1343–1349. -/
theorem exp_log_zmodProj_mul {Q num : Matrix b b ℂ} (hQ : Q ^ N = 1)
    (hnum : IsIdempotentElem num) (hc : Commute num Q) :
    exp ((∑ k, Complex.log (stdAddChar k) • zmodProj N Q k) * num) =
      ∑ k, zmodProj N Q k * ctrlLevel num k := by
  have hP := isCompl_zmodProj hQ
  have hc' : ∀ k, Commute num (zmodProj N Q k) := commute_zmodProj hc
  have hq : OrthogonalIdempotents fun k ↦ zmodProj N Q k * num := by
    refine ⟨fun k ↦ ?_, fun k j hkj ↦ ?_⟩
    · rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc num, (hc' k).eq,
        Matrix.mul_assoc, hnum.eq, ← Matrix.mul_assoc, (hP.idem k).eq]
    · change _ * _ = 0
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc num, (hc' j).eq, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hP.ortho hkj, Matrix.zero_mul, Matrix.zero_mul]
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc]
  rw [matrix_exp_sum_smul_of_orthogonal hq]
  simp only [Complex.exp_log (stdAddChar_ne_zero _), ctrlLevel, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, Finset.sum_add_distrib, hP.complete]

/-! ### The sequence on the P-stator -/

variable (N) in
/-- **The P-stator** `S_P = Ṽ_D 𝒰_i |in⟩` of a link operator `Q`, with the Fourier transform
`Ṽ_D` of the control and the uniform initial state `|in⟩ = N^{-1/2} Σ_m |m̃⟩`.
Source: arXiv:1607.08121, lines 840–849 and 916–923. -/
def pStator (Q : Matrix b b ℂ) : Matrix (b × ZMod N) b ℂ :=
  ((1 : Matrix b b ℂ) ⊗ₖ zmodFourier N) * stator (ctrlPow Q) fun _ ↦ Complex.invSqrt N

/-- **A controlled operator acts on the P-stator as an operator of the system**: for `F_k`
commuting with `Q`, `(Σ_k F_k ⊗ |k̃⟩⟨k̃|) S_P = S_P Σ_k Π_k F_k`. Source: arXiv:1607.08121,
lines 1343–1349. -/
theorem ctrlSum_mul_pStator {Q : Matrix b b ℂ} (hQ : Q ^ N = 1) {F : ZMod N → Matrix b b ℂ}
    (hF : ∀ k, Commute (F k) Q) :
    ctrlSum F * pStator N Q = pStator N Q * ∑ k, zmodProj N Q k * F k := by
  rw [pStator, pStator_eq_ketSum]
  exact ctrlSum_mul_ketSum (isCompl_zmodProj hQ).toOrthogonalIdempotents
    fun k j ↦ commute_zmodProj (hF k) j

/-- An operator of the system commuting with `Q` passes through the P-stator. -/
theorem kronecker_one_mul_pStator {Q R : Matrix b b ℂ} (hR : Commute R Q) :
    (R ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) * pStator N Q = pStator N Q * R := by
  rw [pStator, pStator_eq_ketSum]
  exact kronecker_one_mul_ketSum fun k ↦ commute_zmodProj hR k

/-- **The gauge–matter sequence on the P-stator** (arXiv:1607.08121, lines 1343–1349):
`V_{W'} 𝒰̃_W 𝒰_t 𝒰̃_W† V_{W'} S_P = S_P V_{W'} 𝒰_W 𝒰_t 𝒰_W† V_{W'}`, for operators `R`, `R'`
(the phases `V_{W'}`) and `T` (the tunnelling `𝒰_t`) of the system and controlled operators
`Σ_k F_k ⊗ |k̃⟩⟨k̃|` and `Σ_k F'_k ⊗ |k̃⟩⟨k̃|` (`𝒰̃_W†` and `𝒰̃_W`), all commuting with `Q`;
on the system `𝒰_W† = Σ_k Π_k F_k` and `𝒰_W = Σ_k Π_k F'_k`. -/
theorem pStator_gaugeMatter_sequence {Q : Matrix b b ℂ} (hQ : Q ^ N = 1)
    {R R' T : Matrix b b ℂ} {F F' : ZMod N → Matrix b b ℂ} (hR : Commute R Q)
    (hR' : Commute R' Q) (hT : Commute T Q) (hF : ∀ k, Commute (F k) Q)
    (hF' : ∀ k, Commute (F' k) Q) :
    (R ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) * ctrlSum F' *
        (T ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) * ctrlSum F *
        (R' ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) * pStator N Q =
      pStator N Q *
        (R * (∑ k, zmodProj N Q k * F' k) * T * (∑ k, zmodProj N Q k * F k) * R') := by
  simp only [Matrix.mul_assoc]
  rw [kronecker_one_mul_pStator hR', ← Matrix.mul_assoc (ctrlSum F),
    ctrlSum_mul_pStator hQ hF, Matrix.mul_assoc, ← Matrix.mul_assoc (T ⊗ₖ _),
    kronecker_one_mul_pStator hT, Matrix.mul_assoc, ← Matrix.mul_assoc (ctrlSum F'),
    ctrlSum_mul_pStator hQ hF', Matrix.mul_assoc, ← Matrix.mul_assoc (R ⊗ₖ _),
    kronecker_one_mul_pStator hR, Matrix.mul_assoc]

/-- `𝒰_i† 𝒰_i = 1` for a unitary `Q`. -/
theorem conjTranspose_ctrlPow_mul_self {Q : Matrix b b ℂ} (hU : Qᴴ * Q = 1) :
    (ctrlPow (N := N) Q)ᴴ * ctrlPow Q = 1 := by
  have hk : ∀ j : ℕ, (Q ^ j)ᴴ * Q ^ j = 1 := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Q ^ j), ih,
        Matrix.one_mul, hU]
  ext ⟨i, m⟩ ⟨j, m'⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, ctrlPow, of_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_comm, Finset.sum_eq_single m]
  · by_cases hm : m = m'
    · subst hm
      have := congrFun (congrFun (hk m.val) i) j
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, RCLike.star_def] at this
      simpa using this
    · simp [hm]
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ ↦ by simp [hk]
  · simp

/-- **The gauge–matter step through the P-stator is exact** (steps 1(a)–1(f) of
arXiv:1607.08121, lines 1379–1397, with the sequence of lines 1343–1349): creating the Q-stator
with `𝒰_i`, turning it into the P-stator with `Ṽ_D`, applying
`V_{W'} 𝒰̃_W 𝒰_t 𝒰̃_W† V_{W'}`, turning the stator back with `Ṽ_D†` and undoing it with `𝒰_i†` acts
on `|ψ⟩|in⟩` as `V_{W'} 𝒰_W 𝒰_t 𝒰_W† V_{W'}` on the system and returns the control to `|in⟩`. -/
theorem pStator_gaugeMatter_step {Q : Matrix b b ℂ} (hU : Qᴴ * Q = 1) (hQ : Q ^ N = 1)
    {R R' T : Matrix b b ℂ} {F F' : ZMod N → Matrix b b ℂ} (hR : Commute R Q)
    (hR' : Commute R' Q) (hT : Commute T Q) (hF : ∀ k, Commute (F k) Q)
    (hF' : ∀ k, Commute (F' k) Q) :
    (ctrlPow Q)ᴴ * ((1 : Matrix b b ℂ) ⊗ₖ zmodFourier N)ᴴ *
        ((R ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) * ctrlSum F' *
          (T ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) * ctrlSum F *
          (R' ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ))) *
        ((1 : Matrix b b ℂ) ⊗ₖ zmodFourier N) * ctrlPow Q *
        attachKet (fun _ ↦ Complex.invSqrt N) =
      attachKet (fun _ ↦ Complex.invSqrt N) *
        (R * (∑ k, zmodProj N Q k * F' k) * T * (∑ k, zmodProj N Q k * F k) * R') := by
  have h := pStator_gaugeMatter_sequence hQ hR hR' hT hF hF'
  have hV : ((1 : Matrix b b ℂ) ⊗ₖ zmodFourier N)ᴴ * ((1 : Matrix b b ℂ) ⊗ₖ zmodFourier N) =
      1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      zmodFourier_conjTranspose_mul_self, one_kronecker_one]
  rw [pStator, stator] at h
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (ctrlPow Q)ᴴ, hV, Matrix.mul_one, conjTranspose_ctrlPow_mul_self hU,
    Matrix.one_mul]

/-! ### The Hamiltonian `H_D` of the Fourier transform for `ℤ_3` -/

/-- `e^{2πi/3} = -1/2 + (√3/2) i`. -/
theorem stdAddChar_three_one :
    (stdAddChar (1 : ZMod 3) : ℂ) = -1 / 2 + (√3 / 2 : ℝ) * Complex.I := by
  have h := stdAddChar_coe (N := 3) 1
  push_cast at h
  rw [h, show 2 * (Real.pi : ℂ) * Complex.I * 1 / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

/-- `e^{4πi/3} = -1/2 - (√3/2) i`. -/
theorem stdAddChar_three_two :
    (stdAddChar (2 : ZMod 3) : ℂ) = -1 / 2 - (√3 / 2 : ℝ) * Complex.I := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2, ← conj_stdAddChar, stdAddChar_three_one, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_div₀, map_neg, map_one, map_ofNat]
  ring

/-- The `ℤ_3` Fourier transform `V_D`, indexed by `Fin 3`. -/
def zmodFourierFin : Matrix (Fin 3) (Fin 3) ℂ := zmodFourier 3

theorem zmodFourierFin_apply (k m : Fin 3) :
    zmodFourierFin k m =
      Complex.invSqrt 3 * stdAddChar ((k.val * m.val % 3 : ℕ) : ZMod 3) := by
  rw [ZMod.natCast_mod]
  refine (show zmodFourier 3 (show ZMod 3 from k) (show ZMod 3 from m) =
    Complex.invSqrt 3 * stdAddChar ((show ZMod 3 from k) * (show ZMod 3 from m)) from rfl).trans ?_
  rw [Nat.cast_mul]
  have hk := ZMod.natCast_zmod_val (n := 3) (show ZMod 3 from k)
  have hm := ZMod.natCast_zmod_val (n := 3) (show ZMod 3 from m)
  exact congrArg (fun x ↦ Complex.invSqrt 3 * stdAddChar x) (congrArg₂ (· * ·) hk hm) |>.symm

theorem ofReal_sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The spectral projection of `H_D` for the eigenvalue `-√3`. -/
def fourierProjOne : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; 0, 1 / 2, -1 / 2; 0, -1 / 2, 1 / 2]

/-- The spectral projection of `H_D` for the eigenvalue `-2√3`. -/
def fourierProjTwo : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(3 - √3) / 6, -√3 / 6, -√3 / 6; -√3 / 6, (3 + √3) / 12, (3 + √3) / 12;
    -√3 / 6, (3 + √3) / 12, (3 + √3) / 12]

/-- The Hamiltonian `H_D`, indexed by `Fin 3`. -/
def fourierHamiltonianFin : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 - √3, 1, 1; 1, -(1 + 2 * √3) / 2, -1 / 2; 1, -1 / 2, -(1 + 2 * √3) / 2]

theorem fourierHamiltonianFin_eq :
    fourierHamiltonianFin = (-(√3 : ℂ)) • fourierProjOne + (-(2 * √3 : ℂ)) • fourierProjTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourierHamiltonianFin, fourierProjOne, fourierProjTwo] <;> ring_nf <;>
    simp [ofReal_sqrt_three_sq] <;>
    ring

theorem zmodFourierFin_eq :
    zmodFourierFin = 1 + (Complex.I - 1) • fourierProjOne + (-2 : ℂ) • fourierProjTwo := by
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i j
  rw [zmodFourierFin_apply]
  fin_cases i <;> fin_cases j <;>
    simp [fourierProjOne, fourierProjTwo, Complex.invSqrt, stdAddChar_three_one,
      stdAddChar_three_two] <;>
    field_simp <;> ring_nf <;> simp [ofReal_sqrt_three_sq] <;> ring

theorem fourierProjOne_mul_self : fourierProjOne * fourierProjOne = fourierProjOne := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourierProjOne, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem fourierProjTwo_mul_self : fourierProjTwo * fourierProjTwo = fourierProjTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourierProjTwo, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;>
    simp [ofReal_sqrt_three_sq] <;> ring

theorem fourierProjOne_mul_fourierProjTwo : fourierProjOne * fourierProjTwo = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourierProjOne, fourierProjTwo, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf

theorem fourierProjTwo_mul_fourierProjOne : fourierProjTwo * fourierProjOne = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourierProjOne, fourierProjTwo, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf

theorem exp_fourierHamiltonianFin :
    exp ((-Complex.I * (Real.pi / (2 * √3) : ℝ)) • fourierHamiltonianFin) =
      1 + (Complex.I - 1) • fourierProjOne + (-2 : ℂ) • fourierProjTwo := by
  have hq : OrthogonalIdempotents ![fourierProjOne, fourierProjTwo] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact fourierProjOne_mul_self
      · exact fourierProjTwo_mul_self
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact fourierProjOne_mul_fourierProjTwo
      · exact fourierProjTwo_mul_fourierProjOne
      · exact absurd rfl hij
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h := matrix_exp_sum_smul_of_orthogonal hq
    ![(-Complex.I * (Real.pi / (2 * √3) : ℝ)) * (-(√3 : ℂ)),
      (-Complex.I * (Real.pi / (2 * √3) : ℝ)) * (-(2 * √3 : ℂ))] Finset.univ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e1 : (-Complex.I * (Real.pi / (2 * √3) : ℝ)) * (-(√3 : ℂ)) =
      (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast
    field_simp
  have e2 : (-Complex.I * (Real.pi / (2 * √3) : ℝ)) * (-(2 * √3 : ℂ)) =
      (Real.pi : ℝ) * Complex.I := by
    push_cast
    field_simp
  rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi, Real.sin_pi] at h
  rw [fourierHamiltonianFin_eq, smul_add, smul_smul, smul_smul, e1, e2]
  refine h.trans ?_
  push_cast
  norm_num [add_assoc]

/-- **The Hamiltonian `H_D` of `V_D`** (arXiv:1607.08121, `Eq:Z3VD`, lines 1265–1273), on one
link in the basis `a_0, a_1, a_{-1}` of the levels `0, 1, 2 = -1` of `ℤ_3`: the diagonal
`1 - √3, -(1 + 2√3)/2, -(1 + 2√3)/2`, the hopping `a_{±1}† a_0 + H.c.` with amplitude `1`, and
`-a_1† a_{-1}/2 + H.c.`. -/
def fourierHamiltonian : Matrix (ZMod 3) (ZMod 3) ℂ := fourierHamiltonianFin

/-- **`V_D = e^{-i H_D π/(2√3)}`**: the Hamiltonian `H_D` of the source generates the Fourier
transform `(V_D)_{km} = 3^{-1/2} e^{2πikm/3}`, the transformation with `Q = V_D† P V_D` of
`LGTLean.Reduction.Digital.ZNFourier`. Source: arXiv:1607.08121, lines 1263–1274. -/
theorem exp_fourierHamiltonian :
    exp ((-Complex.I * (Real.pi / (2 * √3) : ℝ)) • fourierHamiltonian) = zmodFourier 3 :=
  exp_fourierHamiltonianFin.trans zmodFourierFin_eq.symm

end Digital

end LGT
