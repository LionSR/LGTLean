/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.SpecialUnitaryHaar
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Traces of the hopping matrix averaged over `SU(N)`

`hopping G u` is the matrix `A = ∑_l (U_l + U_l†)` for a finite set of links without loops and
multiple links, in which `r` links end at every site (`LinkSet`). For independent links in the Haar
measure of `SU(N)`, `N ≥ 2`,

* `Tr A = 0` and `Tr A² = r N |V|` for every configuration (`trace_hopping`, `trace_hopping_sq`),
* `⟨Tr A³⟩ = 0` (`integral_trace_cube`) and
* `⟨Tr A⁴⟩ = (2 r² - r) N |V|` (`integral_trace_fourth`).

A closed path of four links contributes only if it runs back on itself. Otherwise one link occurs
once, and the average over it vanishes, by a translation with an element of the center.
-/

open Matrix Kronecker MeasureTheory Finset LGT.DualWeights

namespace LGT.HeavyDense

/-- A finite set `E` of links between sites `V`, without loops and with at most one link between two
sites, such that `r` links end at every site. -/
structure LinkSet (V E : Type*) [Fintype E] [DecidableEq V] (r : ℕ) where
  /-- The first site of a link. -/
  src : E → V
  /-- The second site of a link. -/
  tgt : E → V
  /-- There are no loops. -/
  ne : ∀ e, src e ≠ tgt e
  /-- The oriented links are determined by their end points. -/
  inj : ∀ d d' : E × Bool, cond d.2 (src d.1) (tgt d.1) = cond d'.2 (src d'.1) (tgt d'.1) →
    cond d.2 (tgt d.1) (src d.1) = cond d'.2 (tgt d'.1) (src d'.1) → d = d'
  /-- Every site has `r` oriented links that start at it. -/
  regular : ∀ x, #{d : E × Bool | cond d.2 (src d.1) (tgt d.1) = x} = r

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {r N : ℕ}

namespace LinkSet

variable (G : LinkSet V E r)

/-- The first site of an oriented link. -/
def start (d : E × Bool) : V := cond d.2 (G.src d.1) (G.tgt d.1)

/-- The last site of an oriented link. -/
def stop (d : E × Bool) : V := cond d.2 (G.tgt d.1) (G.src d.1)

/-- The oriented link in the other direction. -/
def rev (d : E × Bool) : E × Bool := (d.1, !d.2)

omit [Fintype V] [DecidableEq E]

theorem start_rev (d : E × Bool) : G.start (rev d) = G.stop d := by
  rcases d with ⟨e, _ | _⟩ <;> rfl

theorem stop_rev (d : E × Bool) : G.stop (rev d) = G.start d := by
  rcases d with ⟨e, _ | _⟩ <;> rfl

omit [Fintype E] in
theorem rev_rev (d : E × Bool) : rev (rev d) = d := by simp [rev]

theorem eq_of (d d' : E × Bool) (h : G.start d = G.start d') (h' : G.stop d = G.stop d') : d = d' :=
  G.inj d d' h h'

theorem start_ne_stop (d : E × Bool) : G.start d ≠ G.stop d := by
  rcases d with ⟨e, _ | _⟩
  · exact (G.ne e).symm
  · exact G.ne e

theorem card_start (x : V) : #{d : E × Bool | G.start d = x} = r := G.regular x

omit [Fintype E] in
theorem eq_or_eq_rev {d d' : E × Bool} (h : d.1 = d'.1) : d' = d ∨ d' = rev d := by
  rcases d with ⟨e, b⟩; rcases d' with ⟨e', b'⟩
  obtain rfl : e = e' := h
  cases b <;> cases b' <;> simp [rev]

end LinkSet

/-! ### The hopping matrix -/

/-- The matrix of the oriented link `d`. -/
noncomputable def linkMatrix (u : E → SU N) (d : E × Bool) : Matrix (Fin N) (Fin N) ℂ :=
  cond d.2 (u d.1 : Matrix (Fin N) (Fin N) ℂ) (star (u d.1 : Matrix (Fin N) (Fin N) ℂ))

/-- **The hopping matrix** `A = ∑_l (U_l + U_l†)`. -/
noncomputable def hopping (G : LinkSet V E r) (u : E → SU N) :
    Matrix (V × Fin N) (V × Fin N) ℂ :=
  ∑ d : E × Bool, single (G.start d) (G.stop d) (1 : ℂ) ⊗ₖ linkMatrix u d

omit [Fintype E] [DecidableEq E] in
theorem linkMatrix_rev (u : E → SU N) (d : E × Bool) :
    linkMatrix u (LinkSet.rev d) = (linkMatrix u d)ᴴ := by
  rcases d with ⟨e, _ | _⟩ <;> simp [linkMatrix, LinkSet.rev, star_eq_conjTranspose]

omit [Fintype E] [DecidableEq E] in
theorem linkMatrix_mul_rev (u : E → SU N) (d : E × Bool) :
    linkMatrix u d * linkMatrix u (LinkSet.rev d) = 1 := by
  have h := (u d.1).2.1
  rcases d with ⟨e, _ | _⟩
  · exact mem_unitaryGroup_iff'.mp h
  · exact mem_unitaryGroup_iff.mp h

omit [Fintype V] [DecidableEq E] in
theorem hopping_isHermitian (G : LinkSet V E r) (u : E → SU N) : (hopping G u).IsHermitian := by
  rw [IsHermitian, hopping, conjTranspose_sum]
  refine Fintype.sum_equiv (Function.Involutive.toPerm LinkSet.rev LinkSet.rev_rev) _ _ fun d ↦ ?_
  change _ = single (G.start (LinkSet.rev d)) (G.stop (LinkSet.rev d)) (1 : ℂ) ⊗ₖ
    linkMatrix u (LinkSet.rev d)
  rw [conjTranspose_kronecker, linkMatrix_rev, G.start_rev, G.stop_rev, conjTranspose_single,
    star_one]

omit [Fintype E] [DecidableEq E] in
theorem continuous_linkMatrix (d : E × Bool) :
    Continuous fun u : E → SU N ↦ linkMatrix u d := by
  have h : Continuous fun u : E → SU N ↦ (u d.1 : Matrix (Fin N) (Fin N) ℂ) :=
    continuous_subtype_val.comp (continuous_apply _)
  rcases d with ⟨e, _ | _⟩
  · exact h.star
  · exact h

omit [Fintype V] [DecidableEq E] in
theorem continuous_hopping (G : LinkSet V E r) :
    Continuous fun u : E → SU N ↦ hopping G u := by
  refine continuous_matrix fun p q ↦ ?_
  simp only [hopping, Matrix.sum_apply, kroneckerMap_apply]
  exact continuous_finsetSum _ fun d _ ↦
    continuous_const.mul ((continuous_linkMatrix d).matrix_elem _ _)

/-! ### Averages that vanish -/

/-- The normalized Haar measure on the links. -/
noncomputable abbrev linkHaar (E : Type*) [Fintype E] (N : ℕ) : Measure (E → SU N) :=
  Measure.pi fun _ ↦ haar N

/-- A center element of `SU(N)` different from `1`. -/
theorem exists_center (hN : 2 ≤ N) : ∃ (z : ℂ) (g : SU N), z ≠ 1 ∧ star z ≠ 1 ∧
    (g : Matrix (Fin N) (Fin N) ℂ) = z • 1 := by
  have : NeZero N := ⟨by omega⟩
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N (by omega)
  have h1 : z ≠ 1 := hz.ne_one (by omega)
  have h2 : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz.norm'_eq_one (by omega)]
    norm_num
  refine ⟨z, ⟨z • 1, ?_⟩, h1, fun h ↦ h1 (by rw [h, mul_one] at h2; exact h2), rfl⟩
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [star_smul, star_one, smul_mul_smul_comm, h2, mul_one, one_smul]
  · rw [det_smul, det_one, Fintype.card_fin, hz.pow_eq_one, mul_one]

omit [DecidableEq E] in
/-- A function which is multiplied by `z ≠ 1` under a translation has the average zero. -/
theorem integral_eq_zero {F : (E → SU N) → ℂ} {z : ℂ} (hz : z ≠ 1) (g : E → SU N)
    (h : ∀ u, F (g * u) = z * F u) : ∫ u, F u ∂linkHaar E N = 0 := by
  have h1 : ∫ u, F (g * u) ∂linkHaar E N = ∫ u, F u ∂linkHaar E N :=
    integral_mul_left_eq_self F g
  simp only [h, integral_const_mul] at h1
  have h2 : (z - 1) * ∫ u, F u ∂linkHaar E N = 0 := by rw [sub_mul, h1]; ring
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hz)

/-- **The average over a link that occurs once vanishes.** -/
theorem integral_trace_eq_zero (hN : 2 ≤ N) (d : E × Bool)
    (M : (E → SU N) → Matrix (Fin N) (Fin N) ℂ)
    (hM : ∀ (g : SU N) u, M (Pi.mulSingle d.1 g * u) = M u) :
    ∫ u, (linkMatrix u d * M u).trace ∂linkHaar E N = 0 := by
  obtain ⟨z, g, h1, h2, hg⟩ := exists_center hN
  refine integral_eq_zero (z := cond d.2 z (star z)) (by cases d.2 <;> assumption)
    (Pi.mulSingle d.1 g) fun u ↦ ?_
  have : linkMatrix (Pi.mulSingle d.1 g * u) d = cond d.2 z (star z) • linkMatrix u d := by
    rcases d with ⟨e, _ | _⟩ <;> simp [linkMatrix, hg]
  rw [hM, this, smul_mul_assoc, trace_smul, smul_eq_mul]

omit [Fintype E] in
theorem linkMatrix_translate {e : E} {d : E × Bool} (h : e ≠ d.1) (g : SU N) (u : E → SU N) :
    linkMatrix (Pi.mulSingle e g * u) d = linkMatrix u d := by
  simp [linkMatrix, Pi.mulSingle_eq_of_ne h.symm]

/-! ### Traces of powers -/

theorem sum_pow_three {ι R : Type*} [Fintype ι] [Semiring R] (B : ι → R) :
    (∑ a, B a) ^ 3 = ∑ a, ∑ b, ∑ c, B a * B b * B c := by
  rw [pow_succ, pow_two, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun b _ ↦ mul_sum _ _ _

theorem sum_pow_four {ι R : Type*} [Fintype ι] [Semiring R] (B : ι → R) :
    (∑ a, B a) ^ 4 = ∑ a, ∑ b, ∑ c, ∑ d, B a * B b * B c * B d := by
  rw [pow_succ, sum_pow_three, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun c _ ↦ mul_sum _ _ _

instance : SecondCountableTopology (SU N) := by
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

section Traces

variable (G : LinkSet V E r)

theorem trace_single_mul₂ (a b c d : V) :
    (single a b (1 : ℂ) * single c d 1).trace = if b = c ∧ d = a then 1 else 0 := by
  by_cases h : b = c
  · subst h
    rw [single_mul_single_same]
    by_cases h' : d = a
    · subst h'; simp
    · simp [trace_single_eq_of_ne _ _ _ (Ne.symm h'), h']
  · simp [single_mul_single_of_ne _ _ _ _ h, h]

theorem trace_single_mul₃ (a b c d e f : V) :
    (single a b (1 : ℂ) * single c d 1 * single e f 1).trace =
      if b = c ∧ d = e ∧ f = a then 1 else 0 := by
  by_cases h : b = c
  · subst h
    rw [single_mul_single_same, mul_one, trace_single_mul₂]; simp
  · simp [single_mul_single_of_ne _ _ _ _ h, h]

theorem trace_single_mul₄ (a b c d e f g h : V) :
    (single a b (1 : ℂ) * single c d 1 * single e f 1 * single g h 1).trace =
      if b = c ∧ d = e ∧ f = g ∧ h = a then 1 else 0 := by
  by_cases h' : b = c
  · subst h'
    rw [single_mul_single_same, mul_one, trace_single_mul₃]; simp
  · simp [single_mul_single_of_ne _ _ _ _ h', h']

omit [DecidableEq E]

theorem trace_hopping (u : E → SU N) : (hopping G u).trace = 0 := by
  rw [hopping, trace_sum]
  refine sum_eq_zero fun d _ ↦ ?_
  rw [trace_kronecker, trace_single_eq_of_ne _ _ _ (G.start_ne_stop d), zero_mul]

theorem trace_hopping_sq_eq (u : E → SU N) : (hopping G u ^ 2).trace = ∑ d₁, ∑ d₂,
    (if G.stop d₁ = G.start d₂ ∧ G.stop d₂ = G.start d₁ then 1 else 0) *
      (linkMatrix u d₁ * linkMatrix u d₂).trace := by
  simp only [hopping, pow_two, sum_mul_sum, trace_sum, ← mul_kronecker_mul, trace_kronecker,
    trace_single_mul₂]

theorem trace_hopping_cube_eq (u : E → SU N) : (hopping G u ^ 3).trace = ∑ d₁, ∑ d₂, ∑ d₃,
    (if G.stop d₁ = G.start d₂ ∧ G.stop d₂ = G.start d₃ ∧ G.stop d₃ = G.start d₁ then 1 else 0) *
      (linkMatrix u d₁ * linkMatrix u d₂ * linkMatrix u d₃).trace := by
  simp only [hopping, sum_pow_three, trace_sum, ← mul_kronecker_mul, trace_kronecker,
    trace_single_mul₃]

theorem trace_hopping_fourth_eq (u : E → SU N) :
    (hopping G u ^ 4).trace = ∑ d₁, ∑ d₂, ∑ d₃, ∑ d₄,
    (if G.stop d₁ = G.start d₂ ∧ G.stop d₂ = G.start d₃ ∧ G.stop d₃ = G.start d₄ ∧
        G.stop d₄ = G.start d₁ then 1 else 0) *
      (linkMatrix u d₁ * linkMatrix u d₂ * linkMatrix u d₃ * linkMatrix u d₄).trace := by
  simp only [hopping, sum_pow_four, trace_sum, ← mul_kronecker_mul, trace_kronecker,
    trace_single_mul₄]

include G in
/-- The number of the oriented links. -/
theorem card_oriented : Fintype.card (E × Bool) = r * Fintype.card V := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (E × Bool))) (t := univ)
    (f := G.start) (fun _ _ ↦ mem_univ _)
  rw [card_univ] at h
  rw [h, sum_congr rfl fun x _ ↦ G.card_start x, sum_const, card_univ, smul_eq_mul, mul_comm]

variable [DecidableEq E]

/-- `Tr A² = r N |V|` for every configuration. -/
theorem trace_hopping_sq (u : E → SU N) :
    (hopping G u ^ 2).trace = r * Fintype.card V * N := by
  have h (d₁ d₂ : E × Bool) :
      (if G.stop d₁ = G.start d₂ ∧ G.stop d₂ = G.start d₁ then (1 : ℂ) else 0) *
        (linkMatrix u d₁ * linkMatrix u d₂).trace = if d₂ = LinkSet.rev d₁ then (N : ℂ) else 0 := by
    by_cases h : d₂ = LinkSet.rev d₁
    · subst h; simp [G.start_rev, G.stop_rev, linkMatrix_mul_rev]
    · rw [ite_eq_right h, ite_eq_right, zero_mul]
      rintro ⟨h1, h2⟩
      exact h (G.eq_of _ _ (by rw [G.start_rev, h1]) (by rw [G.stop_rev, h2]))
  rw [trace_hopping_sq_eq]
  simp only [h, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  rw [card_oriented G]
  push_cast; ring

omit [DecidableEq E] in
theorem integrable_of_continuous {F : (E → SU N) → ℂ} (hF : Continuous F) :
    Integrable F (linkHaar E N) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- `⟨Tr A³⟩ = 0`. -/
theorem integral_trace_cube (hN : 2 ≤ N) :
    ∫ u, (hopping G u ^ 3).trace ∂linkHaar E N = 0 := by
  have hc (d₁ d₂ d₃ : E × Bool) : Continuous fun u : E → SU N ↦
      (linkMatrix u d₁ * linkMatrix u d₂ * linkMatrix u d₃).trace :=
    (((continuous_linkMatrix d₁).matrix_mul (continuous_linkMatrix d₂)).matrix_mul
      (continuous_linkMatrix d₃)).matrix_trace
  simp only [trace_hopping_cube_eq]
  rw [integral_finsetSum _ fun d₁ _ ↦ integrable_of_continuous (by fun_prop)]
  refine sum_eq_zero fun d₁ _ ↦ ?_
  rw [integral_finsetSum _ fun d₂ _ ↦ integrable_of_continuous (by fun_prop)]
  refine sum_eq_zero fun d₂ _ ↦ ?_
  rw [integral_finsetSum _ fun d₃ _ ↦ integrable_of_continuous (by fun_prop)]
  refine sum_eq_zero fun d₃ _ ↦ ?_
  rw [integral_const_mul]
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    have e2 : d₁.1 ≠ d₂.1 := by
      intro h'
      rcases LinkSet.eq_or_eq_rev h' with rfl | rfl
      · exact G.start_ne_stop _ h1.symm
      · rw [G.stop_rev] at h2
        exact G.start_ne_stop d₃ (h2.symm.trans h3.symm)
    have e3 : d₁.1 ≠ d₃.1 := by
      intro h'
      rcases LinkSet.eq_or_eq_rev h' with rfl | rfl
      · exact G.start_ne_stop _ h3.symm
      · rw [G.start_rev] at h2
        exact G.start_ne_stop d₂ (h1.symm.trans h2.symm)
    simp only [mul_assoc]
    rw [integral_trace_eq_zero hN d₁ (fun u ↦ linkMatrix u d₂ * linkMatrix u d₃) fun g u ↦ by
      rw [linkMatrix_translate e2, linkMatrix_translate e3], mul_zero]
  · rw [zero_mul]

/-- The average of the trace over a closed path of four links. -/
theorem integral_trace_path (hN : 2 ≤ N) (d₁ d₂ d₃ d₄ : E × Bool) :
    (if G.stop d₁ = G.start d₂ ∧ G.stop d₂ = G.start d₃ ∧ G.stop d₃ = G.start d₄ ∧
        G.stop d₄ = G.start d₁ then (1 : ℂ) else 0) *
      ∫ u, (linkMatrix u d₁ * linkMatrix u d₂ * linkMatrix u d₃ * linkMatrix u d₄).trace
        ∂linkHaar E N =
    (if G.start d₃ = G.start d₁ ∧ d₂ = LinkSet.rev d₁ ∧ d₄ = LinkSet.rev d₃ then (N : ℂ) else 0) +
      (if G.start d₂ = G.stop d₁ ∧ d₃ = LinkSet.rev d₂ ∧ d₄ = LinkSet.rev d₁ then (N : ℂ) else 0) -
      if d₂ = LinkSet.rev d₁ ∧ d₃ = d₁ ∧ d₄ = LinkSet.rev d₁ then (N : ℂ) else 0 := by
  by_cases A : G.start d₃ = G.start d₁ ∧ d₂ = LinkSet.rev d₁ ∧ d₄ = LinkSet.rev d₃
  · obtain ⟨h1, rfl, rfl⟩ := A
    have ht (u : E → SU N) : (linkMatrix u d₁ * linkMatrix u (LinkSet.rev d₁) * linkMatrix u d₃ *
        linkMatrix u (LinkSet.rev d₃)).trace = N := by
      rw [mul_assoc, linkMatrix_mul_rev, linkMatrix_mul_rev]; simp
    simp only [ht, integral_const, probReal_univ, one_smul, G.start_rev, G.stop_rev, h1, true_and,
      and_true, ite_true, one_mul]
    by_cases h : d₃ = d₁
    · subst h; simp [LinkSet.rev_rev]
    · have h' : ¬ (d₃ = LinkSet.rev (LinkSet.rev d₁) ∧ LinkSet.rev d₃ = LinkSet.rev d₁) := by
        rw [LinkSet.rev_rev]; exact fun h2 ↦ h h2.1
      simp [h, h']
  · by_cases B : G.start d₂ = G.stop d₁ ∧ d₃ = LinkSet.rev d₂ ∧ d₄ = LinkSet.rev d₁
    · obtain ⟨h1, rfl, rfl⟩ := B
      have ht (u : E → SU N) : (linkMatrix u d₁ * linkMatrix u d₂ * linkMatrix u (LinkSet.rev d₂) *
          linkMatrix u (LinkSet.rev d₁)).trace = N := by
        rw [mul_assoc (linkMatrix u d₁), linkMatrix_mul_rev, mul_one, linkMatrix_mul_rev]; simp
      have h' : ¬ (d₂ = LinkSet.rev d₁ ∧ LinkSet.rev d₂ = d₁ ∧
          LinkSet.rev d₁ = LinkSet.rev d₁) := by
        rintro ⟨rfl, -⟩
        exact A ⟨by rw [G.start_rev, G.stop_rev], rfl, by rw [LinkSet.rev_rev]⟩
      rw [ite_eq_right A, ite_eq_right h']
      simp only [ht, integral_const, probReal_univ, one_smul, G.start_rev, G.stop_rev, h1, and_true,
        ite_true, one_mul]
      ring
    · have C : ¬ (d₂ = LinkSet.rev d₁ ∧ d₃ = d₁ ∧ d₄ = LinkSet.rev d₁) := by
        rintro ⟨rfl, rfl, rfl⟩; exact A ⟨rfl, rfl, rfl⟩
      rw [ite_eq_right A, ite_eq_right B, ite_eq_right C, add_zero, sub_zero]
      split_ifs with h
      · obtain ⟨h1, h2, h3, h4⟩ := h
        have hA : G.stop d₂ ≠ G.start d₁ := by
          intro h
          refine A ⟨h2.symm.trans h, G.eq_of _ _ (by rw [G.start_rev, h1]) (by rw [G.stop_rev, h]),
            G.eq_of _ _ (by rw [G.start_rev, h3]) ?_⟩
          rw [G.stop_rev, h4, ← h, h2]
        have hB : G.stop d₃ ≠ G.stop d₁ := by
          intro h
          refine B ⟨h1.symm, G.eq_of _ _ (by rw [G.start_rev, h2]) (by rw [G.stop_rev, h, h1]),
            G.eq_of _ _ (by rw [G.start_rev, ← h3, h]) (by rw [G.stop_rev, h4])⟩
        have e2 : d₁.1 ≠ d₂.1 := by
          intro h'
          rcases LinkSet.eq_or_eq_rev h' with rfl | rfl
          · exact G.start_ne_stop _ h1.symm
          · exact hA (G.stop_rev d₁)
        have e3 : d₁.1 ≠ d₃.1 := by
          intro h'
          rcases LinkSet.eq_or_eq_rev h' with rfl | rfl
          · exact hB rfl
          · rw [G.start_rev] at h2; exact G.start_ne_stop d₂ (h1.symm.trans h2.symm)
        have e4 : d₁.1 ≠ d₄.1 := by
          intro h'
          rcases LinkSet.eq_or_eq_rev h' with rfl | rfl
          · exact G.start_ne_stop _ h4.symm
          · rw [G.start_rev] at h3; exact hB h3
        simp only [mul_assoc]
        rw [integral_trace_eq_zero hN d₁
          (fun u ↦ linkMatrix u d₂ * (linkMatrix u d₃ * linkMatrix u d₄)) fun g u ↦ by
            rw [linkMatrix_translate e2, linkMatrix_translate e3, linkMatrix_translate e4]]
        simp
      · rw [zero_mul]

/-- **`⟨Tr A⁴⟩ = (2 r² - r) N |V|`**, exactly for every `N ≥ 2`. -/
theorem integral_trace_fourth (hN : 2 ≤ N) :
    ∫ u, (hopping G u ^ 4).trace ∂linkHaar E N = (2 * r ^ 2 - r) * Fintype.card V * N := by
  have hc (d₁ d₂ d₃ d₄ : E × Bool) : Continuous fun u : E → SU N ↦
      (linkMatrix u d₁ * linkMatrix u d₂ * linkMatrix u d₃ * linkMatrix u d₄).trace :=
    ((((continuous_linkMatrix d₁).matrix_mul (continuous_linkMatrix d₂)).matrix_mul
      (continuous_linkMatrix d₃)).matrix_mul (continuous_linkMatrix d₄)).matrix_trace
  simp only [trace_hopping_fourth_eq]
  rw [integral_finsetSum _ fun d₁ _ ↦ integrable_of_continuous (by fun_prop)]
  have hs : ∀ x : V, ∑ d : E × Bool, (if G.start d = x then (N : ℂ) else 0) = r * N := by
    intro x
    rw [← sum_filter, sum_const, G.card_start, nsmul_eq_mul]
  have h (d₁ : E × Bool) : ∫ u, ∑ d₂, ∑ d₃, ∑ d₄,
      (if G.stop d₁ = G.start d₂ ∧ G.stop d₂ = G.start d₃ ∧ G.stop d₃ = G.start d₄ ∧
        G.stop d₄ = G.start d₁ then (1 : ℂ) else 0) *
      (linkMatrix u d₁ * linkMatrix u d₂ * linkMatrix u d₃ * linkMatrix u d₄).trace
        ∂linkHaar E N = r * N + r * N - N := by
    rw [integral_finsetSum _ fun d₂ _ ↦ integrable_of_continuous (by fun_prop)]
    have h2 (d₂ : E × Bool) := integral_finsetSum (μ := linkHaar E N) univ
      (f := fun (d₃ : E × Bool) u ↦ ∑ d₄, (if G.stop d₁ = G.start d₂ ∧ G.stop d₂ = G.start d₃ ∧
        G.stop d₃ = G.start d₄ ∧ G.stop d₄ = G.start d₁ then (1 : ℂ) else 0) *
      (linkMatrix u d₁ * linkMatrix u d₂ * linkMatrix u d₃ * linkMatrix u d₄).trace)
      fun d₃ _ ↦ integrable_of_continuous (by fun_prop)
    have h3 (d₂ d₃ : E × Bool) := integral_finsetSum (μ := linkHaar E N) univ
      (f := fun (d₄ : E × Bool) u ↦ (if G.stop d₁ = G.start d₂ ∧ G.stop d₂ = G.start d₃ ∧
        G.stop d₃ = G.start d₄ ∧ G.stop d₄ = G.start d₁ then (1 : ℂ) else 0) *
      (linkMatrix u d₁ * linkMatrix u d₂ * linkMatrix u d₃ * linkMatrix u d₄).trace)
      fun d₄ _ ↦ integrable_of_continuous (by fun_prop)
    simp only [h2, h3, integral_const_mul, integral_trace_path G hN, sum_add_distrib,
      sum_sub_distrib]
    congr 1
    · congr 1
      · rw [← hs (G.start d₁)]
        rw [sum_eq_single (LinkSet.rev d₁) (by intro b _ hb; simp [hb]) (by simp)]
        refine sum_congr rfl fun d₃ _ ↦ ?_
        rw [sum_eq_single (LinkSet.rev d₃) (by intro b _ hb; simp [hb]) (by simp)]
        simp
      · rw [← hs (G.stop d₁)]
        refine sum_congr rfl fun d₂ _ ↦ ?_
        rw [sum_eq_single (LinkSet.rev d₂) (by intro b _ hb; simp [hb]) (by simp)]
        rw [sum_eq_single (LinkSet.rev d₁) (by intro b _ hb; simp [hb]) (by simp)]
        simp
    · rw [sum_eq_single (LinkSet.rev d₁) (by intro b _ hb; simp [hb]) (by simp),
        sum_eq_single d₁ (by intro b _ hb; simp [hb]) (by simp),
        sum_eq_single (LinkSet.rev d₁) (by intro b _ hb; simp [hb]) (by simp)]
      simp
  rw [sum_congr rfl fun d₁ _ ↦ h d₁, sum_const, card_univ, card_oriented G, nsmul_eq_mul]
  push_cast
  ring

end Traces

end LGT.HeavyDense
