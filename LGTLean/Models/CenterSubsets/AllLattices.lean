/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CenterSubsets.FreeWeight
import LGTLean.Models.CenterSubsets.Neighborhood
import LGTLean.Models.CenterSubsets.TimeSlices

/-!
# Negative subset weights on all lattices with spatial extents two

The counterexample of `LGTLean/Models/CenterSubsets/Counterexample.lean` extends to every even time extent
`Nt ≥ 4` and every number `2 + e ≥ 2` of spatial directions of extent two: the spatial links of the
`4 × 2 × 2` lattice are placed on the first four time slices of one plane, and all other links are
`1`. The weight at mass zero is (`subsetWeight_planeLink`)

`w(ν) ((20 + e^{12 ν} + e^{-12 ν})⁴)^{2^e - 1}`,  `ν = Nt μ / 4`,

with the weight `w` of the `4 × 2 × 2` lattice. It is negative for `e^ν = 3/2`, and by continuity
also for small masses (`exists_subsetWeight_neg_of_even`). For `Nt = 2` the source proves that the
weights are positive.

*Proof.* On a direction of extent two the hopping with links `1` cancels, so the planes decouple and
the average over the center factorizes. In each plane the time slices without spatial hopping are
eliminated in pairs.
-/

open Finset Matrix

namespace LGT.CenterSubsets

/-- The sites of a plane of the lattice at a fixed time. -/
abbrev Plane : Type := Fin 2 → Fin 2

/-! ### One plane -/

section Plane

/-- The spatial hopping on a time slice of a plane, zero from the fourth slice on. -/
noncomputable def hopMat (E : Fin 2 → S422 → ℕ) (t : ℕ) : Matrix Plane Plane ℂ := fun p p' ↦
  if h : t < 4 then
    ∑ l : Fin 2, (stagger l ((⟨t, h⟩, p) : S422) : ℂ) *
      ((if p' = Function.update p l (p l + 1) then cubeRoot ^ E l (⟨t, h⟩, p) else 0) -
        (if p = Function.update p' l (p' l + 1) then star (cubeRoot ^ E l (⟨t, h⟩, p')) else 0))
  else 0

/-- The temporal hopping in a plane. -/
noncomputable def timeHop (n : ℕ) (μ : ℝ) (k : Fin n × Plane → Fin 3) (t : ℕ) (p : Plane) : ℂ :=
  if h : t < n then
    Complex.exp μ * ((if t + 1 = n then -1 else 1 : ℤ) : ℂ) * cubeRoot ^ (k (⟨t, h⟩, p) : ℕ)
  else 1

theorem timeHop_of_lt {n : ℕ} (μ : ℝ) (k : Fin n × Plane → Fin 3) {t : ℕ} (h : t < n) (p : Plane) :
    timeHop n μ k t p =
      Complex.exp μ * ((if t + 1 = n then -1 else 1 : ℤ) : ℂ) * cubeRoot ^ (k (⟨t, h⟩, p) : ℕ) :=
  dite_eq_left h

theorem timeHop_ne_zero (n : ℕ) (μ : ℝ) (k : Fin n × Plane → Fin 3) (t : ℕ) (p : Plane) :
    timeHop n μ k t p ≠ 0 := by
  unfold timeHop
  split_ifs <;> simp [cubeRoot_ne_zero]

theorem inv_timeHop {n : ℕ} (μ : ℝ) (k : Fin n × Plane → Fin 3) (t : Fin n) (p : Plane) :
    (timeHop n μ k t p)⁻¹ = Complex.exp (-μ) * ((if t.val + 1 = n then -1 else 1 : ℤ) : ℂ) *
      star (cubeRoot ^ (k (t, p) : ℕ)) := by
  rw [timeHop, dite_eq_left t.isLt, star_pow, star_cubeRoot, inv_pow, Complex.exp_neg]
  split_ifs <;> simp [mul_comm]

/-- The next site in time. -/
theorem isNext_iff {n : ℕ} [NeZero n] (t t' : Fin n) : IsNext n t t' ↔ t' = t + 1 := by
  have ht := t.isLt
  have ht' := t'.isLt
  rw [Fin.ext_iff, Fin.val_add, IsNext]
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Fin.val_one', Nat.mod_eq_of_lt h]
    rcases Nat.lt_or_ge (t.val + 1) n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [show t.val + 1 = n by omega, Nat.mod_self]; omega
  · have : n = 1 := by omega
    subst this
    simp

/-- The Dirac matrix of the `4 × 2 × 2` lattice as a hopping matrix. -/
theorem scalarDirac_eq_chainMat (E : Fin 2 → S422 → ℕ) (μ : ℝ) (k : S422 → Fin 3) :
    scalarDirac E μ k = chainMat 4 (hopMat E) (timeHop 4 μ k) := by
  ext ⟨t, p⟩ ⟨t', p'⟩
  have h1 : ((t', p') = timeShift ((t, p) : S422)) ↔ IsNext 4 t t' ∧ p = p' := by
    rw [timeShift, Prod.mk.injEq, isNext_iff, eq_comm (a := p)]
  have h2 : ((t, p) = timeShift ((t', p') : S422)) ↔ IsNext 4 t' t ∧ p = p' := by
    rw [timeShift, Prod.mk.injEq, isNext_iff]
  simp only [scalarDirac, chainMat, h1, h2, inv_timeHop]
  congr 1
  · congr 1
    rw [timeHop, dite_eq_left t.isLt]
    rfl
  · rw [hopMat, dite_eq_left t.isLt]
    by_cases h : t = t'
    · subst h
      simp only [spaceShift, Prod.mk.injEq, true_and, ite_true]
    · simp only [spaceShift, Prod.mk.injEq, Ne.symm h, h, false_and, ite_false, sub_zero, mul_zero,
        sum_const_zero]

theorem lt_of_mem_range {m s : ℕ} (hs : s ∈ range (2 * m + 1)) : 3 + s < 4 + 2 * m := by
  have := mem_range.mp hs
  omega

/-- The sum of the center elements over the slices from the fourth on. -/
def mergeCenter (m : ℕ) : (Fin (4 + 2 * m) × Plane → Fin 3) →+ (S422 → Fin 3) where
  toFun k x := if x.1.val = 3 then
      ∑ s ∈ (range (2 * m + 1)).attach, k (⟨3 + s, lt_of_mem_range s.2⟩, x.2)
    else k (⟨x.1.val, by omega⟩, x.2)
  map_zero' := by
    funext x
    simp
  map_add' k k' := by
    funext x
    simp only [Pi.add_apply]
    split_ifs
    · rw [sum_add_distrib]
    · rfl

theorem mergeCenter_surjective (m : ℕ) : Function.Surjective (mergeCenter m) := by
  intro k
  refine ⟨fun x ↦ if h : x.1.val < 4 then k (⟨x.1.val, h⟩, x.2) else 0, ?_⟩
  funext ⟨t, p⟩
  have ht := t.isLt
  simp only [mergeCenter, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs with h
  · rw [sum_eq_single (⟨0, by simp⟩ : { s // s ∈ range (2 * m + 1) })]
    · rw [dite_eq_left (by norm_num)]
      congr 2
      exact Fin.ext h.symm
    · intro s _ hs
      have : s.val ≠ 0 := fun h0 ↦ hs (Subtype.ext h0)
      rw [dite_eq_right (by omega)]
    · simp
  · rfl

theorem cubeRoot_pow_add (a b : Fin 3) :
    cubeRoot ^ ((a + b : Fin 3) : ℕ) = cubeRoot ^ (a : ℕ) * cubeRoot ^ (b : ℕ) := by
  rw [← pow_add, Fin.val_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 3]
  rw [pow_add, pow_mul, cubeRoot_pow_three, one_pow, mul_one]

theorem cubeRoot_pow_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 3) :
    cubeRoot ^ ((∑ i ∈ s, f i : Fin 3) : ℕ) = ∏ i ∈ s, cubeRoot ^ (f i : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, cubeRoot_pow_add, ih]

theorem lastSign_eq (m s : ℕ) : ((if 3 + s + 1 = 4 + 2 * m then -1 else 1 : ℤ) : ℂ) =
    if s = 2 * m then -1 else 1 := by
  have h : 3 + s + 1 = 4 + 2 * m ↔ s = 2 * m := by omega
  simp only [h]
  split_ifs <;> simp

theorem mergeAll_timeHop (m : ℕ) (μ : ℝ) (k : Fin (4 + 2 * m) × Plane → Fin 3) (p : Plane) :
    mergeAll m (timeHop (4 + 2 * m) μ k) 3 p =
      Complex.exp ((2 * m + 1 : ℕ) * μ) * (-1) * cubeRoot ^ (mergeCenter m k (3, p) : ℕ) := by
  have h1 : (mergeCenter m k (3, p) : Fin 3) = ∑ s ∈ (range (2 * m + 1)).attach,
      k (⟨3 + s, lt_of_mem_range s.2⟩, p) := rfl
  rw [mergeAll, ite_eq_left (Eq.refl 3), h1, cubeRoot_pow_sum, ← prod_attach]
  have h2 (s : { s // s ∈ range (2 * m + 1) }) : timeHop (4 + 2 * m) μ k (3 + s) p =
      Complex.exp μ * (if s.val = 2 * m then -1 else 1) *
        cubeRoot ^ (k (⟨3 + s, lt_of_mem_range s.2⟩, p) : ℕ) := by
    rw [timeHop_of_lt μ k (lt_of_mem_range s.2) p, lastSign_eq]
  simp only [h2, prod_mul_distrib, prod_const, card_attach, card_range]
  rw [← Complex.exp_nat_mul,
    prod_attach (range (2 * m + 1)) fun s ↦ (if s = 2 * m then (-1 : ℂ) else 1),
    prod_ite_eq' , ite_eq_left (mem_range.mpr (by omega))]

/-- **Reduction of a plane to the `4 × 2 × 2` lattice.** -/
theorem det_plane (m : ℕ) (E : Fin 2 → S422 → ℕ) (μ : ℝ) (k : Fin (4 + 2 * m) × Plane → Fin 3) :
    (chainMat (4 + 2 * m) (hopMat E) (timeHop (4 + 2 * m) μ k)).det =
      (scalarDirac E ((4 + 2 * m : ℕ) * μ / 4) (mergeCenter m k)).det := by
  have hH : ∀ t, 4 ≤ t → hopMat E t = 0 := fun t ht ↦ by
    ext p p'
    rw [hopMat, dite_eq_right (by omega), Matrix.zero_apply]
  rw [det_chainMat m _ _ hH (timeHop_ne_zero _ _ _), scalarDirac_eq_chainMat]
  set ν : ℝ := (4 + 2 * m : ℕ) * μ / 4 with hν
  refine det_chainMat_rescale 4 _ _ _ (fun t ↦ Complex.exp (t * (ν - μ)))
    (fun t ↦ Complex.exp_ne_zero _) fun t ht t' ht' p hn ↦ ?_
  have hprod := mergeAll_timeHop m μ k p
  have hexp (a b c : ℂ) : Complex.exp a * Complex.exp b * (Complex.exp c)⁻¹ =
      Complex.exp (a + b - c) := by rw [Complex.exp_sub, Complex.exp_add]; ring
  have hνc : (ν : ℂ) = (4 + 2 * m) * μ / 4 := by rw [hν]; push_cast; ring
  rcases hn with hn | ⟨hn, hn'⟩
  · have ht3 : t < 3 := by omega
    rw [mergeAll, ite_eq_right (by omega), timeHop, timeHop, dite_eq_left (by omega),
      dite_eq_left ht,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    have h1 : mergeCenter m k (⟨t, ht⟩, p) = k (⟨t, by omega⟩, p) := by
      simp only [mergeCenter, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [ite_eq_right (by omega)]
    have h2 := hexp (t * (ν - μ)) ν (t' * (ν - μ))
    have h3 : (t * (ν - μ) + ν - t' * (ν - μ) : ℂ) = μ := by rw [hn]; push_cast; ring
    rw [h3] at h2
    rw [h1, ← h2]
    ring
  · have ht3 : t = 3 := by omega
    subst ht3 hn'
    rw [hprod, timeHop, dite_eq_left ht, ite_eq_left rfl]
    have h2 := hexp ((3 : ℕ) * (ν - μ)) ν ((0 : ℕ) * (ν - μ))
    have h3 : (((3 : ℕ) : ℂ) * (ν - μ) + ν - ((0 : ℕ) : ℂ) * (ν - μ)) = (2 * m + 1 : ℕ) * μ := by
      rw [hνc]; push_cast; ring
    rw [h3] at h2
    rw [← h2, Int.cast_neg, Int.cast_one]
    have h4 : (⟨3, ht⟩ : Fin 4) = 3 := rfl
    rw [h4]
    ring

/-- The sum over the center elements in a plane. -/
theorem sum_det_plane (m : ℕ) (E : Fin 2 → S422 → ℕ) (μ : ℝ) (w : ℝ)
    (hw : ∑ k : S422 → Fin 3, (scalarDirac E ((4 + 2 * m : ℕ) * μ / 4) k).det ^ 3 =
      3 ^ 16 * (w : ℂ)) :
    ∑ k : Fin (4 + 2 * m) × Plane → Fin 3,
      (chainMat (4 + 2 * m) (hopMat E) (timeHop (4 + 2 * m) μ k)).det ^ 3 =
        3 ^ ((4 + 2 * m) * 4) * (w : ℂ) := by
  have h := card_mul_sum_comp (mergeCenter m) (mergeCenter_surjective m)
    fun k ↦ (scalarDirac E ((4 + 2 * m : ℕ) * μ / 4) k).det ^ 3
  rw [hw] at h
  simp only [det_plane]
  have h1 : Fintype.card (S422 → Fin 3) = 3 ^ 16 := by
    rw [Fintype.card_fun, card_S422, Fintype.card_fin]
  have h2 : Fintype.card (Fin (4 + 2 * m) × Plane → Fin 3) = 3 ^ ((4 + 2 * m) * 4) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rfl
  rw [h1, h2] at h
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  have h3 : (3 : ℂ) ^ 16 ≠ 0 := pow_ne_zero _ (by norm_num)
  refine mul_left_cancel₀ h3 ?_
  linear_combination h

end Plane

/-! ### The whole lattice -/

section Lattice

variable {n e : ℕ}

/-- The spatial extents, all equal to two. -/
abbrev twos (d : ℕ) : Fin d → ℕ := fun _ ↦ 2

/-- The exponents in the plane `c`: those of the counterexample in the plane `0`, and zero in the
others. -/
def planeExp (c : Fin e → Fin 2) : Fin 2 → S422 → ℕ := if c = 0 then spatialExp else fun _ _ ↦ 0

/-- The exponents of the spatial links on the lattice `n × 2 × ⋯ × 2`. -/
def latticeExp (i : Fin (2 + e)) (x : Site n (twos (2 + e))) : ℕ :=
  Fin.addCases (motive := fun _ ↦ ℕ) (fun l ↦ if h : x.1.val < 4 then
    planeExp (fun j ↦ x.2 (Fin.natAdd 2 j)) l (⟨x.1.val, h⟩, fun l ↦ x.2 (Fin.castAdd e l)) else 0)
    (fun _ ↦ 0) i

/-- The spatial links of the counterexample on the lattice `n × 2 × ⋯ × 2`. -/
noncomputable def planeLink (i : Fin (2 + e)) (x : Site n (twos (2 + e))) : SU3 :=
  centerElement (latticeExp i x)

/-- A site as a site of a plane and the coordinates of the plane. -/
def siteSplit (n e : ℕ) : (Fin n × Plane) × (Fin e → Fin 2) ≃ Site n (twos (2 + e)) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv 2 e))

theorem siteSplit_apply (t : Fin n) (p : Plane) (c : Fin e → Fin 2) :
    siteSplit n e ((t, p), c) = (t, Fin.append p c) := rfl

theorem append_eq_iff (p p' : Plane) (c c' : Fin e → Fin 2) :
    Fin.append p c = Fin.append p' c' ↔ p = p' ∧ c = c' := by
  have h := (Fin.appendEquiv (α := Fin 2) 2 e).injective.eq_iff (a := (p, c)) (b := (p', c'))
  rw [Prod.mk.injEq] at h
  exact h

theorem update_append (p : Plane) (c : Fin e → Fin 2) (l : Fin 2) (a : Fin 2) :
    Function.update (Fin.append p c) (Fin.castAdd e l) a =
      Fin.append (Function.update p l a) c := by
  funext j
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · rw [Fin.append_left]
    by_cases h : j = l
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne (by simpa using h), Fin.append_left]
  · rw [Fin.append_right, Function.update_of_ne, Fin.append_right]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega

theorem spaceShift_comm {d : ℕ} (i : Fin d) (x y : Site n (twos d)) :
    y = spaceShift i x ↔ x = spaceShift i y := by
  have h (x : Site n (twos d)) : spaceShift i (spaceShift i x) = x := by
    have h2 : ∀ a : Fin 2, a + 1 + 1 = a := by decide
    rw [spaceShift, spaceShift]
    refine Prod.ext rfl ?_
    simp only [Function.update_self, Function.update_idem]
    rw [h2 (x.2 i), Function.update_eq_self]
  constructor <;> (rintro rfl; rw [h])

theorem latticeExp_natAdd (j : Fin e) (x : Site n (twos (2 + e))) :
    latticeExp (Fin.natAdd 2 j) x = 0 := by
  rw [latticeExp, Fin.addCases_right]

theorem latticeExp_castAdd (l : Fin 2) (t : Fin n) (p : Plane) (c : Fin e → Fin 2) :
    latticeExp (Fin.castAdd e l) (t, Fin.append p c) =
      if h : t.val < 4 then planeExp c l (⟨t.val, h⟩, p) else 0 := by
  rw [latticeExp, Fin.addCases_left]
  simp only [Fin.append_left, Fin.append_right]

theorem stagger_castAdd (l : Fin 2) (t : Fin n) (h : t.val < 4) (p : Plane) (c : Fin e → Fin 2) :
    stagger (Fin.castAdd e l) ((t, Fin.append p c) : Site n (twos (2 + e))) =
      stagger l ((⟨t.val, h⟩, p) : S422) := by
  rw [stagger, stagger, Fin.sum_univ_add]
  have h1 (j : Fin e) : ¬ (Fin.natAdd 2 j < Fin.castAdd e l) := by
    rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
  have h2 (j : Fin 2) : (Fin.castAdd e j < Fin.castAdd e l) ↔ j < l := by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
  simp only [h1, h2, ite_false, sum_const_zero, add_zero, Fin.append_left]

/-- A term of the spatial hopping with links `1` cancels. -/
theorem hop_cancel {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    ((if p then cubeRoot ^ 0 else 0) - if q then star (cubeRoot ^ 0) else 0) = 0 := by
  simp [h]

variable [NeZero n]

/-- The planes decouple. -/
theorem scalarDirac_latticeExp (μ : ℝ) (k : Site n (twos (2 + e)) → Fin 3)
    (x y : Fin n × Plane) (c c' : Fin e → Fin 2) :
    scalarDirac latticeExp μ k (siteSplit n e (x, c)) (siteSplit n e (y, c')) =
      if c = c' then chainMat n (hopMat (planeExp c))
        (timeHop n μ fun z ↦ k (siteSplit n e (z, c))) x y else 0 := by
  obtain ⟨t, p⟩ := x
  obtain ⟨t', p'⟩ := y
  have h1 : (siteSplit n e ((t', p'), c') = timeShift (siteSplit n e ((t, p), c))) ↔
      (IsNext n t t' ∧ p = p') ∧ c = c' := by
    rw [siteSplit_apply, siteSplit_apply, timeShift, Prod.mk.injEq, isNext_iff, append_eq_iff,
      eq_comm (a := p), eq_comm (a := c), and_assoc]
  have h2 : (siteSplit n e ((t, p), c) = timeShift (siteSplit n e ((t', p'), c'))) ↔
      (IsNext n t' t ∧ p = p') ∧ c = c' := by
    rw [siteSplit_apply, siteSplit_apply, timeShift, Prod.mk.injEq, isNext_iff, append_eq_iff,
      and_assoc]
  have h3 : ∑ i, (stagger i (siteSplit n e ((t, p), c)) : ℂ) *
      ((if siteSplit n e ((t', p'), c') = spaceShift i (siteSplit n e ((t, p), c)) then
          cubeRoot ^ latticeExp i (siteSplit n e ((t, p), c)) else 0) -
        (if siteSplit n e ((t, p), c) = spaceShift i (siteSplit n e ((t', p'), c')) then
          star (cubeRoot ^ latticeExp i (siteSplit n e ((t', p'), c'))) else 0)) =
      if c = c' then (if t = t' then hopMat (planeExp c) t p p' else 0) else 0 := by
    rw [Fin.sum_univ_add]
    have h4 (j : Fin e) := hop_cancel
      (spaceShift_comm (Fin.natAdd 2 j) (siteSplit n e ((t, p), c)) (siteSplit n e ((t', p'), c')))
    simp only [latticeExp_natAdd, h4, mul_zero, sum_const_zero, add_zero]
    have h5 (l : Fin 2) (t t' : Fin n) (p p' : Plane) (c c' : Fin e → Fin 2) :
        (siteSplit n e ((t', p'), c') =
          spaceShift (Fin.castAdd e l) (siteSplit n e ((t, p), c))) ↔
          t' = t ∧ p' = Function.update p l (p l + 1) ∧ c' = c := by
      rw [siteSplit_apply, siteSplit_apply, spaceShift, Prod.mk.injEq]
      simp only [Fin.append_left]
      rw [update_append, append_eq_iff]
    by_cases ht : t.val < 4
    · by_cases hc : c = c'
      · subst hc
        by_cases htt : t = t'
        · subst htt
          rw [ite_eq_left rfl, ite_eq_left rfl, hopMat, dite_eq_left ht]
          refine sum_congr rfl fun l _ ↦ ?_
          simp only [h5, true_and, and_true]
          rw [siteSplit_apply, siteSplit_apply, stagger_castAdd l t ht, latticeExp_castAdd,
            latticeExp_castAdd, dite_eq_left ht, dite_eq_left ht]
        · simp only [h5, htt, Ne.symm htt, false_and, ite_false, sub_zero, mul_zero,
            sum_const_zero, ite_true]
      · simp only [h5, hc, Ne.symm hc, and_false, ite_false, sub_zero, mul_zero, sum_const_zero]
    · rw [hopMat, dite_eq_right ht]
      simp only [ite_self]
      refine sum_eq_zero fun l _ ↦ ?_
      by_cases htt : t = t'
      · subst htt
        have h6 := hop_cancel (spaceShift_comm (Fin.castAdd e l) (siteSplit n e ((t, p), c))
          (siteSplit n e ((t, p'), c')))
        rw [siteSplit_apply, siteSplit_apply] at h6 ⊢
        rw [latticeExp_castAdd, latticeExp_castAdd, dite_eq_right ht, dite_eq_right ht, h6,
          mul_zero]
      · simp only [h5, htt, Ne.symm htt, false_and, ite_false, sub_zero, mul_zero]
  rw [scalarDirac, h3]
  simp only [h1, h2]
  by_cases hc : c = c'
  · subst hc
    simp only [and_true, ite_true, chainMat, inv_timeHop, timeHop_of_lt μ _ t.isLt]
    rfl
  · simp only [hc, and_false, ite_false, sub_zero, add_zero]

/-- The determinant is the product over the planes. -/
theorem det_scalarDirac_latticeExp (μ : ℝ) (k : Site n (twos (2 + e)) → Fin 3) :
    (scalarDirac latticeExp μ k).det = ∏ c : Fin e → Fin 2, (chainMat n (hopMat (planeExp c))
      (timeHop n μ fun z ↦ k (siteSplit n e (z, c)))).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (siteSplit n e)]
  congr 1
  ext ⟨x, c⟩ ⟨y, c'⟩
  rw [submatrix_apply, scalarDirac_latticeExp, blockDiagonal_apply]

/-- The configurations of center elements on the planes. -/
def centerSplit (n e : ℕ) : (Site n (twos (2 + e)) → Fin 3) ≃
    ((Fin e → Fin 2) → Fin n × Plane → Fin 3) where
  toFun k c z := k (siteSplit n e (z, c))
  invFun g x := g ((siteSplit n e).symm x).2 ((siteSplit n e).symm x).1
  left_inv k := by funext x; simp
  right_inv g := by funext c z; simp

end Lattice

/-! ### The weight on the whole lattice -/

/-- **The weight of the subset** on the lattice `(4 + 2 m) × 2 × ⋯ × 2` with `2 + e` spatial
directions, at mass zero. -/
theorem subsetWeight_planeLink (m e : ℕ) [NeZero (4 + 2 * m)] (μ : ℝ) :
    subsetWeight (fun _ : Site (4 + 2 * m) (twos (2 + e)) ↦ 1) planeLink μ 0 =
      ((weightReal ((4 + 2 * m : ℕ) * μ / 4) *
        freeReal ((4 + 2 * m : ℕ) * μ / 4) ^ (2 ^ e - 1) : ℝ) : ℂ) := by
  set ν : ℝ := (4 + 2 * m : ℕ) * μ / 4 with hν
  have h1 (k : Site (4 + 2 * m) (twos (2 + e)) → Fin 3) :=
    det_dirac_center (latticeExp (n := 4 + 2 * m) (e := e)) μ k
  have h2 (c : Fin e → Fin 2) := sum_det_plane m (planeExp c) μ
    (if c = 0 then weightReal ν else freeReal ν) (by
      unfold planeExp
      split_ifs
      · exact sum_det_scalarDirac_spatialExp _
      · exact sum_det_scalarDirac_zero _)
  have hsum : ∑ k : Site (4 + 2 * m) (twos (2 + e)) → Fin 3,
      (scalarDirac latticeExp μ k).det ^ 3 =
        ∏ c : Fin e → Fin 2, (3 ^ ((4 + 2 * m) * 4) *
          ((if c = 0 then weightReal ν else freeReal ν : ℝ) : ℂ)) := by
    simp only [← h2]
    rw [Fintype.prod_sum, ← (centerSplit (4 + 2 * m) e).sum_comp]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [det_scalarDirac_latticeExp, prod_pow]
    rfl
  have hcard : Fintype.card (Site (4 + 2 * m) (twos (2 + e))) =
      (4 + 2 * m) * 4 * Fintype.card (Fin e → Fin 2) := by
    rw [← Fintype.card_congr (siteSplit (4 + 2 * m) e), Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin]
    rfl
  have hprod : ∏ c : Fin e → Fin 2, ((if c = 0 then weightReal ν else freeReal ν : ℝ) : ℂ) =
      ((weightReal ν * freeReal ν ^ (2 ^ e - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← mul_prod_erase univ _ (mem_univ (0 : Fin e → Fin 2)),
      ite_eq_left rfl,
      prod_congr rfl fun c hc ↦ ite_eq_right (ne_of_mem_erase hc), prod_const,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  unfold subsetWeight planeLink
  simp only [h1]
  rw [hsum, prod_mul_distrib, prod_const, card_univ, ← pow_mul, ← hcard, hprod, ← mul_assoc,
    one_div, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]

/-- The weight is continuous in the mass. -/
theorem continuous_subsetWeight_mass {Nt d : ℕ} [NeZero Nt] {N : Fin d → ℕ} [∀ i, NeZero (N i)]
    (U₀ : Site Nt N → SU3) (U : Fin d → Site Nt N → SU3) (μ : ℝ) :
    Continuous fun M : ℝ ↦ subsetWeight U₀ U μ M := by
  unfold subsetWeight
  refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
  have h : Continuous fun M : ℝ ↦ dirac (fun x ↦ centerElement (k x) * U₀ x) U μ M := by
    refine continuous_matrix fun x y ↦ ?_
    simp only [dirac]
    refine continuous_const.add ?_
    split_ifs
    · exact continuous_const.mul Complex.continuous_ofReal
    · exact continuous_const
  exact h.matrix_det

/-- **Negative subset weights** on every lattice with an even time extent `Nt ≥ 4` and `2 + e`
spatial directions of extent two: for one chemical potential and all sufficiently small masses. -/
theorem exists_subsetWeight_neg_of_even (Nt e : ℕ) [NeZero Nt] (h4 : 4 ≤ Nt) (hN : Even Nt) :
    ∃ (U : Fin (2 + e) → Site Nt (twos (2 + e)) → SU3) (μ m₀ : ℝ), 0 < μ ∧ 0 < m₀ ∧
      ∀ m, |m| < m₀ → (subsetWeight (fun _ ↦ 1) U μ m).re < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, Nt = 4 + 2 * m := by
    obtain ⟨r, hr⟩ := hN
    exact ⟨r - 2, by omega⟩
  have hpos : (0 : ℝ) < (4 + 2 * m : ℕ) := by positivity
  set μ : ℝ := 4 * Real.log (3 / 2) / (4 + 2 * m : ℕ) with hμ
  have hν : (4 + 2 * m : ℕ) * μ / 4 = Real.log (3 / 2) := by rw [hμ]; field_simp
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h0 : (subsetWeight (fun _ : Site (4 + 2 * m) (twos (2 + e)) ↦ 1) planeLink μ 0).re < 0 := by
    rw [subsetWeight_planeLink, hν, Complex.ofReal_re]
    exact mul_neg_of_neg_of_pos weightReal_neg (pow_pos (freeReal_pos _) _)
  have hc := (Complex.continuous_re.comp (continuous_subsetWeight_mass
    (fun _ : Site (4 + 2 * m) (twos (2 + e)) ↦ 1) planeLink μ)).continuousAt (x := (0 : ℝ))
  obtain ⟨m₀, hm₀, h⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_lt continuousAt_const h0)
  refine ⟨planeLink, μ, m₀, by positivity, hm₀, fun M hM ↦ h ?_⟩
  rwa [Real.dist_eq, sub_zero]

end LGT.CenterSubsets
