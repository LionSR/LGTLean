/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkRing.SecondOrderAmplitude

/-!
# The initial state of the source is not protected at mass zero

The numerical results of Van Damme, Lang, Hauke and Halimeh, arXiv:2104.07040v1, on the noncompliant
sequence `c_j = (-1)^{j+1}` start from one product state, without particles and with alternating
links. This file proves that on the ring with ten sites, link spin `1/2`, at the mass `μ = 0`, this
state violates the gauge symmetry by a constant at the time `s V / λ²`
(`LGT.QuantumLinkRing.exists_le_gaugeViolation_sourceConfig`).

At mass zero `H₀` is, up to a constant, the sum `T` of the assisted pair creations and
annihilations, and has many eigenvectors with the energy zero. The proof is a certificate with
integers, invariant under the symmetries of the initial state `ψ₀`:
```
1470 ψ₀ = χ + T y,    T χ = 0,    T φ = 0,    ⟨φ, W χ⟩ = 9,
```
where `φ` is a sum of eight configurations with the charges `q_0 = 1`, `q_2 = -1` and `W` is the
operator of second order. The vectors `χ` and `y` are given by their values on the configurations of
the links (`LGT.QuantumLinkRing.zeroTable`, `LGT.QuantumLinkRing.primitiveTable`), and the equations
are evaluated by the kernel. The criterion of `LGTLean.Models.QuantumLinkRing.SecondOrderAmplitude`
gives the violation. The constant `c` is small, since `⟨φ, W χ⟩ / 1470 = 3 / 490`.

**Scope restriction (link spin 1/2):** the source has an arbitrary link spin `S`. See
`docs/paper-gaps/vlhh21_noncompliant_sequence.tex`.

## Main results

* `LGT.QuantumLinkRing.zeroVec_add`,
  `LGT.QuantumLinkRing.star_chargedVecTen_dotProduct_secondOrderOn`.
* `LGT.QuantumLinkRing.exists_le_gaugeViolation_sourceConfig`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace QuantumLinkRing

/-! ### Integer vectors -/

section IntVec

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
/-- An integer function of the configurations as a vector. -/
def intVec (v : C → ℤ) : C → ℂ := fun c ↦ (v c : ℂ)

/-- The value at the configuration `o`, zero for `none`. -/
theorem ket_dotProduct_intVec (o : Option C) (v : C → ℤ) :
    star (ket o) ⬝ᵥ intVec v = ((o.elim 0 v : ℤ) : ℂ) := by
  cases o with
  | none => simp [ket]
  | some c =>
    have h1 : star (ket (some c)) = Pi.single c 1 := by simp [ket]
    rw [h1, single_one_dotProduct]
    rfl

theorem moveMatrix_mulVec_intVec {f g : C → Option C} (h : ∀ a b, f b = some a ↔ g a = some b)
    (v : C → ℤ) (a : C) : (moveMatrix f *ᵥ intVec v) a = (((g a).elim 0 v : ℤ) : ℂ) := by
  rw [mulVec, dotProduct]
  have h1 : ∀ b, moveMatrix f a b * intVec v b = if g a = some b then (v b : ℂ) else 0 := fun b ↦ by
    rw [moveMatrix, of_apply, intVec]
    by_cases h' : f b = some a
    · rw [ite_eq_left h', ite_eq_left ((h a b).mp h'), one_mul]
    · rw [ite_eq_right h', ite_eq_right fun e ↦ h' ((h a b).mpr e), zero_mul]
  simp only [h1]
  cases g a with
  | none => simp
  | some c => simp

/-- The pairing of a superposition with an integer vector. -/
theorem star_superpose_dotProduct_intVec {κ : Type*} [Fintype κ] (a : κ → ℤ) (f : κ → Option C)
    (v : C → ℤ) :
    star (superpose a f) ⬝ᵥ intVec v = ((∑ k, a k * (f k).elim 0 v : ℤ) : ℂ) := by
  rw [superpose, star_sum, sum_dotProduct]
  push_cast
  refine sum_congr rfl fun k _ ↦ ?_
  rw [star_smul, smul_dotProduct, ket_dotProduct_intVec]
  simp

end IntVec

/-! ### Vectors that satisfy Gauss's law -/

variable {L : ℕ} [NeZero L]

/-- A function of the links on the configurations that satisfy Gauss's law, zero on the others. -/
def gaussVec (f : (Fin L → Bool) → ℤ) (c : Config L) : ℤ := if ∀ j, charge j c = 0 then f c.1 else 0

/-- The sum of the assisted pair creations and annihilations, acting on an integer function. -/
def hopSum (v : Config L → ℤ) (a : Config L) : ℤ :=
  ∑ j, ((hopBack j a).elim 0 v + (hopMove j a).elim 0 v)

theorem hopMove_eq_some_iff (j : Fin L) (a b : Config L) :
    hopMove j b = some a ↔ hopBack j a = some b := by
  have h := congrFun (congrFun (conjTranspose_pairHop j) b) a
  rw [conjTranspose_apply, pairHop_eq, moveMatrix, moveMatrix, of_apply, of_apply] at h
  by_cases h1 : hopMove j b = some a <;> by_cases h2 : hopBack j a = some b <;> simp_all

theorem sum_pairHop_mulVec_intVec (v : Config L → ℤ) :
    (∑ j : Fin L, (pairHop j + (pairHop j)ᴴ)) *ᵥ intVec v = intVec (hopSum v) := by
  ext a
  rw [sum_mulVec, Finset.sum_apply, intVec, hopSum]
  push_cast
  refine sum_congr rfl fun j _ ↦ ?_
  rw [add_mulVec, Pi.add_apply, conjTranspose_pairHop, pairHop_eq,
    moveMatrix_mulVec_intVec (hopMove_eq_some_iff j),
    moveMatrix_mulVec_intVec fun a b ↦ (hopMove_eq_some_iff j b a).symm]

/-- The sum over the hops vanishes on the configurations that violate Gauss's law. -/
theorem hopSum_gaussVec_of_not {f : (Fin L → Bool) → ℤ} {a : Config L}
    (h : ¬∀ j, charge j a = 0) : hopSum (gaussVec f) a = 0 := by
  have h1 : ∀ {b : Config L}, (∀ k, charge k b = charge k a) → gaussVec f b = 0 := fun hb ↦ by
    rw [gaussVec, ite_eq_right]
    simpa only [hb] using h
  refine sum_eq_zero fun j _ ↦ ?_
  have h2 : (hopBack j a).elim 0 (gaussVec f) = 0 := by
    cases hb : hopBack j a with
    | none => rfl
    | some b => exact h1 fun k ↦ (charge_hopMove ((hopMove_eq_some_iff j a b).mpr hb) k).symm
  have h3 : (hopMove j a).elim 0 (gaussVec f) = 0 := by
    cases hb : hopMove j a with
    | none => rfl
    | some b => exact h1 fun k ↦ charge_hopMove hb k
  rw [h2, h3, add_zero]

/-- The occupation that Gauss's law assigns to a configuration of the links. -/
def matterOf (m : Fin L → Bool) : Fin L → Bool := fun j ↦ !(m (j - 1) || m j)

theorem snd_eq_matterOf {a : Config L} (h : ∀ j, charge j a = 0) : a.2 = matterOf a.1 := by
  funext j
  have h1 := h j
  rw [charge] at h1
  rw [matterOf]
  cases h2 : a.2 j <;> cases h3 : a.1 (j - 1) <;> cases h4 : a.1 j <;> simp_all

/-! ### The states on ten sites -/

/-- The configuration of the links with the bits of `n`. -/
def linksOf (n : ℕ) : Fin 10 → Bool := fun j ↦ n.testBit j

/-- An integer function of the links given by a table. -/
def ofTable (T : List (ℕ × ℤ)) (m : Fin 10 → Bool) : ℤ := (T.lookup (Nat.ofBits m)).getD 0

/-- The component of the initial state with the energy zero, times `1470`. -/
def zeroTable : List (ℕ × ℤ) :=
  [(1, -102), (2, 102), (4, -102), (8, 102), (16, -102), (21, 87), (32, 102), (37, -24),
   (41, 24), (42, -87), (64, -102), (69, 78), (73, -39), (74, 24), (81, 78), (82, -24),
   (84, 87), (128, 102), (133, -24), (137, 39), (138, -78), (145, -39), (146, 39), (148, -24),
   (161, 24), (162, -78), (164, 24), (168, -87), (256, -102), (261, 87), (265, -24),
   (266, 24), (273, 78), (274, -39), (276, 78), (289, -24), (290, 39), (292, -39), (296, 24),
   (321, 87), (322, -24), (324, 78), (328, -24), (336, 87), (341, -330), (512, 102),
   (522, -87), (530, 24), (532, -24), (546, -78), (548, 39), (552, -78), (578, 24),
   (580, -39), (584, 39), (592, -24), (642, -87), (644, 24), (648, -78), (656, 24),
   (672, -87), (682, 330)]

/-- A vector `y` that gives the rest of the initial state as `H₀ y`. -/
def primitiveTable : List (ℕ × ℤ) :=
  [(0, 235), (5, -76), (9, 53), (10, -112), (17, -67), (18, 53), (20, -76), (33, 47),
   (34, -133), (36, 53), (40, -112), (65, -67), (66, 47), (68, -67), (72, 53), (80, -76),
   (85, 66), (129, 53), (130, -133), (132, 47), (136, -133), (144, 53), (160, -112),
   (169, -12), (170, 228), (257, -76), (258, 53), (260, -67), (264, 47), (272, -67),
   (277, 66), (288, 53), (298, -12), (320, -76), (325, 66), (337, 66), (340, 66), (514, -112),
   (516, 53), (520, -133), (528, 47), (544, -133), (554, 228), (576, 53), (586, -12),
   (640, -112), (650, 228), (658, -12), (674, 228), (676, -12), (680, 228)]

/-- The configurations of the state with the charges `q_0 = 1` and `q_2 = -1`. -/
def chargedConfigTen : Fin 8 → Config 10 :=
  ![(![false, false, false, false, false, true, false, true, false, true],
      ![true, true, false, true, true, false, false, false, false, false]),
    (![false, false, false, true, false, true, false, false, false, true],
      ![true, true, false, false, false, false, false, true, true, false]),
    (![true, false, false, false, false, false, false, true, false, true],
      ![false, false, false, true, true, true, true, false, false, false]),
    (![true, false, false, false, false, false, true, false, true, false],
      ![true, false, false, true, true, true, false, false, false, false]),
    (![true, false, false, false, true, false, false, false, true, false],
      ![true, false, false, true, false, false, true, true, false, false]),
    (![true, false, false, false, true, false, false, true, false, false],
      ![true, false, false, true, false, false, true, false, false, true]),
    (![true, false, false, true, false, false, false, false, false, true],
      ![false, false, false, false, false, true, true, true, true, false]),
    (![true, false, false, true, false, false, true, false, false, false],
      ![true, false, false, false, false, true, false, false, true, true])]

/-- The signs of the charged state. -/
def chargedSignTen : Fin 8 → ℤ := ![1, -1, -1, 1, -1, 1, 1, -1]

/-- **The initial state of the source**: no particles, and alternating links with
`sᶻ_{j,j+1} = (-1)^{j+1} / 2`. Source: arXiv:2104.07040v1, caption of `fig:illustration`. -/
def sourceConfig (L : ℕ) : Config L := (fun j ↦ (j : ℕ).testBit 0, fun _ ↦ false)

private theorem exists_linksOf (m : Fin 10 → Bool) : ∃ n : Fin 1024, m = linksOf n := by
  refine ⟨⟨Nat.ofBits m, Nat.ofBits_lt_two_pow m⟩, funext fun j ↦ ?_⟩
  rw [linksOf, Nat.testBit_ofBits_lt _ _ j.isLt]

/-- On a configuration that satisfies Gauss's law the sum over the hops stays in this sector. -/
theorem hopSum_gaussVec {f : (Fin L → Bool) → ℤ} {a : Config L} (h : ∀ j, charge j a = 0) :
    hopSum (gaussVec f) a = hopSum (fun c ↦ f c.1) a := by
  have h1 : ∀ {b : Config L}, (∀ k, charge k b = charge k a) → gaussVec f b = f b.1 := fun hb ↦ by
    rw [gaussVec, ite_eq_left]
    simpa only [hb] using h
  refine sum_congr rfl fun j _ ↦ congrArg₂ _ ?_ ?_
  · cases hb : hopBack j a with
    | none => rfl
    | some b => exact h1 fun k ↦ (charge_hopMove ((hopMove_eq_some_iff j a b).mpr hb) k).symm
  · cases hb : hopMove j a with
    | none => rfl
    | some b => exact h1 fun k ↦ charge_hopMove hb k

private theorem table_check : ∀ n : Fin 1024,
    (∀ j, charge j (linksOf n, matterOf (linksOf n)) = 0) →
      hopSum (fun c ↦ ofTable zeroTable c.1) (linksOf n, matterOf (linksOf n)) = 0 ∧
      ofTable zeroTable (linksOf n) +
        hopSum (fun c ↦ ofTable primitiveTable c.1) (linksOf n, matterOf (linksOf n)) =
          if (linksOf n, matterOf (linksOf n)) = sourceConfig 10 then 1470 else 0 := by
  decide +kernel

/-! ### The eigenvectors -/

/-- The component of the initial state with the energy zero, times `1470`. -/
def zeroVec : Config 10 → ℂ := intVec (gaussVec (ofTable zeroTable))

/-- The primitive of the rest. -/
def primitiveVec : Config 10 → ℂ := intVec (gaussVec (ofTable primitiveTable))

/-- The state with the charges `q_0 = 1` and `q_2 = -1`, not normalized. -/
def chargedVecTen : Config 10 → ℂ := superpose chargedSignTen fun i ↦ some (chargedConfigTen i)

private theorem table_check' {a : Config 10} (h : ∀ j, charge j a = 0) :
    hopSum (gaussVec (ofTable zeroTable)) a = 0 ∧
      gaussVec (ofTable zeroTable) a + hopSum (gaussVec (ofTable primitiveTable)) a =
        if a = sourceConfig 10 then 1470 else 0 := by
  obtain ⟨n, hn⟩ := exists_linksOf a.1
  have ha : a = (linksOf n, matterOf (linksOf n)) := by
    rw [← hn, ← snd_eq_matterOf h]
  rw [hopSum_gaussVec h, hopSum_gaussVec h, gaussVec, ite_eq_left h]
  subst ha
  exact table_check n h

private theorem charge_sourceConfig : ∀ j, charge j (sourceConfig 10) = 0 := by decide +kernel

theorem sum_pairHop_mulVec_zeroVec :
    (∑ j : Fin 10, (pairHop j + (pairHop j)ᴴ)) *ᵥ zeroVec = 0 := by
  rw [zeroVec, sum_pairHop_mulVec_intVec]
  ext a
  by_cases h : ∀ j, charge j a = 0
  · rw [intVec, (table_check' h).1, Int.cast_zero, Pi.zero_apply]
  · rw [intVec, hopSum_gaussVec_of_not h, Int.cast_zero, Pi.zero_apply]

/-- The initial state is the sum of its component of the energy zero and of a vector in the range of
the hopping. -/
theorem zeroVec_add : zeroVec + (∑ j : Fin 10, (pairHop j + (pairHop j)ᴴ)) *ᵥ primitiveVec =
    (1470 : ℂ) • ket (some (sourceConfig 10)) := by
  rw [primitiveVec, sum_pairHop_mulVec_intVec, zeroVec]
  ext a
  rw [Pi.add_apply, intVec, intVec, Pi.smul_apply, ket_apply, ← Int.cast_add]
  by_cases h : ∀ j, charge j a = 0
  · rw [(table_check' h).2]
    by_cases h' : a = sourceConfig 10
    · simp [h']
    · have h2 : some (sourceConfig 10) ≠ some a := fun e ↦ h' (Option.some.inj e).symm
      simp [h', h2]
  · have h' : some (sourceConfig 10) ≠ some a := fun e ↦
      h (Option.some.inj e ▸ charge_sourceConfig)
    rw [gaussVec, ite_eq_right h, hopSum_gaussVec_of_not h, ite_eq_right h']
    simp

private theorem hop_charged : ∀ p : Fin 10 × Fin 8,
    ((some (chargedConfigTen p.2)).bind (hopMove p.1)).isSome →
    ∑ p' : Fin 10 × Fin 8, (if (some (chargedConfigTen p'.2)).bind (hopMove p'.1) =
      (some (chargedConfigTen p.2)).bind (hopMove p.1) then chargedSignTen p'.2 else 0) = 0 := by
  decide +kernel

private theorem hopBack_charged : ∀ p : Fin 10 × Fin 8,
    ((some (chargedConfigTen p.2)).bind (hopBack p.1)).isSome →
    ∑ p' : Fin 10 × Fin 8, (if (some (chargedConfigTen p'.2)).bind (hopBack p'.1) =
      (some (chargedConfigTen p.2)).bind (hopBack p.1) then chargedSignTen p'.2 else 0) = 0 := by
  decide +kernel

theorem sum_pairHop_mulVec_chargedVecTen :
    (∑ j : Fin 10, (pairHop j + (pairHop j)ᴴ)) *ᵥ chargedVecTen = 0 := by
  rw [sum_add_distrib, add_mulVec, sum_congr rfl fun j _ ↦ conjTranspose_pairHop j,
    sum_congr rfl fun j _ ↦ pairHop_eq j]
  rw [chargedVecTen, sum_moveMatrix_mulVec_superpose, sum_moveMatrix_mulVec_superpose,
    superpose_eq_zero hop_charged, superpose_eq_zero hopBack_charged, add_zero]

/-- At mass zero `H₀` is a multiple of the hopping plus a constant. -/
theorem hamiltonian_mass_zero (J a g : ℝ) : hamiltonian 10 J a 0 g =
    ((-J / (2 * a * spinNorm) : ℝ) : ℂ) • ∑ j : Fin 10, (pairHop j + (pairHop j)ᴴ) +
      ((5 / 4 * (g ^ 2 * a) : ℝ) : ℂ) • (1 : Matrix (Config 10) (Config 10) ℂ) := by
  have h1 : ∑ j : Fin 10, ((g ^ 2 * a / 2 : ℝ) : ℂ) • linkZ j ^ 2 =
      ((5 / 4 * (g ^ 2 * a) : ℝ) : ℂ) • (1 : Matrix (Config 10) (Config 10) ℂ) := by
    rw [sum_congr rfl fun j _ ↦ by rw [linkZ_sq j, smul_smul], sum_const, card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    exact congrArg (· • (1 : Matrix (Config 10) (Config 10) ℂ)) (by push_cast; ring)
  simp only [hamiltonian, hamiltonianTerm, zero_div, Complex.ofReal_zero, zero_smul, add_zero]
  rw [sum_add_distrib, ← smul_sum, h1]

/-! ### The second-order matrix element -/

/-- An error process: the creation or annihilation of a pair, or the flip of a link. -/
def errorMove (pair v : Bool) (j : Fin 10) : Config 10 → Option (Config 10) :=
  if pair then pairMove j v else setLink j v

/-- The number of ways, with signs and amplitudes, from the charged state to the component of the
initial state by two error processes. -/
def pathSum (p v p' v' : Bool) : ℤ := ∑ q : Fin 10 × Fin 10 × Fin 8,
  chargedSignTen q.2.2 * ((((some (chargedConfigTen q.2.2)).bind (errorMove p' v' q.2.1)).bind
    (errorMove p v q.1)).elim 0 (gaussVec (ofTable zeroTable)))

private theorem pathSum_pair_pair : ∀ v v' : Bool,
    pathSum true v true v' = if v = v' then 0 else if v then -9 else 9 := by decide +kernel

private theorem pathSum_link_link : ∀ v v' : Bool,
    pathSum false v false v' = if v = v' then 0 else 30 := by decide +kernel

private theorem pathSum_pair_link : ∀ v v' : Bool, pathSum true v false v' = 0 := by
  decide +kernel

private theorem pathSum_link_pair : ∀ v v' : Bool, pathSum false v true v' = 0 := by
  decide +kernel

private theorem star_mul_mulVec_dotProduct (p v p' v' : Bool) :
    star ((∑ j, moveMatrix (errorMove p v j)) *ᵥ ((∑ j, moveMatrix (errorMove p' v' j)) *ᵥ
      chargedVecTen)) ⬝ᵥ zeroVec = (pathSum p v p' v' : ℂ) := by
  rw [chargedVecTen, sum_moveMatrix_mulVec_superpose, sum_moveMatrix_mulVec_superpose, zeroVec,
    star_superpose_dotProduct_intVec]
  rfl

/-- The raising part of the error for `v = true` and the lowering part for `v = false`. -/
def errorPart (v : Bool) : Matrix (Config 10) (Config 10) ℂ :=
  ∑ j, moveMatrix (errorMove true v j) +
    ((1 / spinNorm : ℝ) : ℂ) • ∑ j, moveMatrix (errorMove false v j)

private theorem errorRaise_eq_part : errorRaise 10 = errorPart true := by
  simp only [errorRaise, raiseLocal]
  rw [sum_add_distrib, ← smul_sum]
  simp only [matterMove_mul_matterMove, linkMove]
  rfl

private theorem conjTranspose_errorRaise_eq_part : (errorRaise 10)ᴴ = errorPart false := by
  simp only [conjTranspose_errorRaise, conjTranspose_raiseLocal]
  rw [sum_add_distrib, ← smul_sum]
  simp only [matterMove_mul_matterMove, linkMove]
  rfl

private theorem star_part_mul_part (v v' : Bool) :
    star (errorPart v *ᵥ (errorPart v' *ᵥ chargedVecTen)) ⬝ᵥ zeroVec =
      if v = v' then 0 else (if v then -9 else 9) + ((1 / spinNorm : ℝ) : ℂ) ^ 2 * 30 := by
  simp only [errorPart, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, star_add, star_smul,
    add_dotProduct, smul_dotProduct, star_mul_mulVec_dotProduct, pathSum_pair_pair,
    pathSum_link_link, pathSum_pair_link, pathSum_link_pair, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul]
  cases v <;> cases v' <;> simp <;> ring

/-- **The initial state of the source is resonant**: the matrix element of second order between the
charged state and `1470` times the component of the energy zero is `9`. -/
theorem star_chargedVecTen_dotProduct_secondOrderOn :
    star chargedVecTen ⬝ᵥ secondOrderOn 10 *ᵥ zeroVec = 9 := by
  have h1 : ∀ x : Config 10 → ℂ, star x ⬝ᵥ errorRaise 10 *ᵥ zeroVec =
      star (errorPart false *ᵥ x) ⬝ᵥ zeroVec := fun x ↦ by
    rw [← conjTranspose_errorRaise_eq_part, star_mulVec, conjTranspose_conjTranspose,
      dotProduct_mulVec]
  have h2 : ∀ x : Config 10 → ℂ, star x ⬝ᵥ (errorRaise 10)ᴴ *ᵥ zeroVec =
      star (errorPart true *ᵥ x) ⬝ᵥ zeroVec := fun x ↦ by
    rw [← errorRaise_eq_part, star_mulVec, dotProduct_mulVec]
  rw [secondOrderOn, levelPrimitive_errorTerm, ← mulVec_mulVec,
    star_dotProduct_mulVec_of_isHermitian (isHermitian_errorTerm 10), errorTerm_eq, sub_mulVec,
    smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, h1, h2,
    errorRaise_eq_part, ← errorRaise_eq_part, conjTranspose_errorRaise_eq_part, errorRaise_eq_part]
  simp only [add_mulVec, mulVec_add, star_add, add_dotProduct, star_part_mul_part]
  simp
  ring

/-! ### The violation -/

private theorem totalCharge_chargedConfigTen : ∀ i, totalCharge (chargedConfigTen i) = 0 := by
  decide +kernel

private theorem charge_chargedConfigTen : ∀ i, charge 0 (chargedConfigTen i) = 1 := by
  decide +kernel

theorem gaussOp_mulVec_chargedVecTen :
    gaussOp (0 : Fin 10) *ᵥ chargedVecTen = (1 : ℂ) • chargedVecTen := by
  rw [gaussOp_eq, chargedVecTen, diagonal_mulVec_superpose (z := 1) fun k ↦ by
    rw [charge_chargedConfigTen]
    simp]

private theorem protection_mulVec_chargedVecTen : protection 10 *ᵥ chargedVecTen = 0 := by
  rw [protection_eq, diagonalReal, chargedVecTen, diagonal_mulVec_superpose (z := 0) fun k ↦ by
    simp [totalCharge_chargedConfigTen], zero_smul]

private theorem diagonal_mulVec_zeroVec {d : Config 10 → ℂ}
    (hd : ∀ c, (∀ j, charge j c = 0) → d c = 0) : diagonal d *ᵥ zeroVec = 0 := by
  ext c
  rw [mulVec_diagonal, zeroVec, intVec, gaussVec, Pi.zero_apply]
  split_ifs with h
  · rw [hd c h, zero_mul]
  · simp

private theorem protection_mulVec_zeroVec : protection 10 *ᵥ zeroVec = 0 := by
  rw [protection_eq, diagonalReal]
  exact diagonal_mulVec_zeroVec fun c hc ↦ by simp [totalCharge, hc]

private theorem star_chargedVecTen_dotProduct_zeroVec : star chargedVecTen ⬝ᵥ zeroVec = 0 := by
  have h1 : gaussOp (0 : Fin 10) *ᵥ zeroVec = 0 := by
    rw [gaussOp_eq]
    exact diagonal_mulVec_zeroVec fun c hc ↦ by simp [hc]
  have h2 := star_dotProduct_mulVec_of_isHermitian (isHermitian_gaussOp (0 : Fin 10))
    chargedVecTen zeroVec
  rw [h1, gaussOp_mulVec_chargedVecTen, one_smul, dotProduct_zero] at h2
  exact h2.symm

theorem isGaugeInvariant_sourceConfig : IsGaugeInvariant (ket (some (sourceConfig 10))) :=
  fun j ↦ by
  have h := diagonal_mulVec_superpose (d := fun b : Config 10 ↦ ((-1) ^ (j : ℕ) * charge j b : ℂ))
    (a := fun _ : Unit ↦ 1) (f := fun _ ↦ sourceConfig 10) (z := 0) fun _ ↦ by
      rw [charge_sourceConfig, Int.cast_zero, mul_zero]
  simpa [superpose, gaussOp_eq] using h

/-- **At mass zero the initial state of the source violates the gauge symmetry after a time of order
`V`.** Let `H = H₀ + λ H₁ + V Σ_j (-1)^{j+1} G_j` be the faulty gauge theory of arXiv:2104.07040v1
with link spin `1/2` on the ring with ten sites, with `μ = 0`, and let the initial state be that of
the source, without particles and with alternating links. There are absolute constants `s, c > 0`
such that for all `g` and all `J, a, λ ≠ 0` there is a `V₀` such that for `V ≥ V₀` the gauge
violation is at least `c` at all times between `s V / (2 λ²)` and `s V / λ²`, and the mean violation
`ε(t)` of `eq:violation` is at least `c / 2` at `t = s V / λ²`.

So the suppression of the violation by `λ² / V²` for all times, which the source finds numerically
for `μ = 0.1 J` and which arXiv:2007.00668 finds for `μ = 0.5 J`, does not hold for `μ = 0`. -/
theorem exists_le_gaugeViolation_sourceConfig : ∃ s c : ℝ, 0 < s ∧ 0 < c ∧
    ∀ J a g lam : ℝ, J ≠ 0 → a ≠ 0 → lam ≠ 0 → ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
      (∀ t ∈ Set.Icc (s * V / lam ^ 2 / 2) (s * V / lam ^ 2),
        c ≤ gaugeViolation (faultyHamiltonian 10 J a 0 g lam V) (ket (some (sourceConfig 10))) t) ∧
      c / 2 ≤ meanGaugeViolation (faultyHamiltonian 10 J a 0 g lam V)
        (ket (some (sourceConfig 10))) (s * V / lam ^ 2) := by
  obtain ⟨s, hs, h⟩ := exists_le_norm_amplitude_of_component (w := 9) (by norm_num)
    (by rw [star_chargedVecTen_dotProduct_secondOrderOn]; norm_num)
    star_chargedVecTen_dotProduct_zeroVec protection_mulVec_chargedVecTen protection_mulVec_zeroVec
  set P := ‖toLp 2 chargedVecTen‖ ^ 2 with hP
  have hP0 : 0 < P := by
    have h1 : chargedVecTen ≠ 0 := fun h0 ↦ by
      have h2 := star_chargedVecTen_dotProduct_secondOrderOn
      rw [h0, star_zero, zero_dotProduct] at h2
      norm_num at h2
    have h2 : toLp 2 chargedVecTen ≠ 0 := fun h0 ↦ h1 (by simpa using h0)
    positivity
  refine ⟨s, (s * 9 / 16 / 1470) ^ 2 / (10 * P), hs, by positivity, fun J a g lam hJ ha hlam ↦ ?_⟩
  set κ : ℝ := -J / (2 * a * spinNorm) with hκ
  have hsn : spinNorm ≠ 0 := by
    rw [spinNorm]
    positivity
  have hκ0 : (κ : ℂ) ≠ 0 := by
    rw [hκ, Complex.ofReal_ne_zero]
    exact div_ne_zero (neg_ne_zero.mpr hJ) (by positivity)
  set e : ℝ := 5 / 4 * (g ^ 2 * a)
  have hH : ∀ x : Config 10 → ℂ, hamiltonian 10 J a 0 g *ᵥ x =
      (κ : ℂ) • ((∑ j : Fin 10, (pairHop j + (pairHop j)ᴴ)) *ᵥ x) + (e : ℂ) • x := fun x ↦ by
    rw [hamiltonian_mass_zero, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  obtain ⟨V₀, hV₀, h1⟩ := h J a 0 g lam hlam e
    (by rw [hH, sum_pairHop_mulVec_chargedVecTen, smul_zero, zero_add])
    (by rw [hH, sum_pairHop_mulVec_zeroVec, smul_zero, zero_add]) ((κ : ℂ)⁻¹ • primitiveVec)
  have h2 : zeroVec + (hamiltonian 10 J a 0 g *ᵥ ((κ : ℂ)⁻¹ • primitiveVec) -
      (e : ℂ) • ((κ : ℂ)⁻¹ • primitiveVec)) = (1470 : ℂ) • ket (some (sourceConfig 10)) := by
    rw [hH, add_sub_cancel_right, mulVec_smul, smul_smul, mul_inv_cancel₀ hκ0, one_smul,
      zeroVec_add]
  rw [h2] at h1
  refine ⟨V₀, hV₀, fun V hV ↦ ?_⟩
  have hV0 : 0 < V := one_pos.trans_le (hV₀.trans hV)
  have hherm := isHermitian_faultyHamiltonian (L := 10) J a 0 g lam V
  have h3 : ∀ t ∈ Set.Icc (s * V / lam ^ 2 / 2) (s * V / lam ^ 2),
      (s * 9 / 16 / 1470) ^ 2 / (10 * P) ≤
        gaugeViolation (faultyHamiltonian 10 J a 0 g lam V) (ket (some (sourceConfig 10))) t :=
    fun t ht ↦ by
    have h4 := h1 V hV t ht
    rw [mulVec_smul, dotProduct_smul, norm_smul, show ‖(1470 : ℂ)‖ = 1470 by norm_num] at h4
    have h5 := le_gaugeViolation hherm (ket (some (sourceConfig 10))) gaussOp_mulVec_chargedVecTen t
    rw [norm_one, one_pow, one_mul, ← hP] at h5
    have h6 : s * 9 / 16 / 1470 ≤ ‖star chargedVecTen ⬝ᵥ
        exp ((-t) • (Complex.I • faultyHamiltonian 10 J a 0 g lam V)) *ᵥ
          ket (some (sourceConfig 10))‖ := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have h7 := pow_le_pow_left₀ (by positivity) h6 2
    rw [div_le_iff₀ (by positivity)]
    push_cast at h5
    linarith
  exact ⟨h3, half_le_mean (continuous_gaugeViolation _) (gaugeViolation_nonneg hherm _)
    (by positivity) h3⟩

end QuantumLinkRing

end LGT

end
