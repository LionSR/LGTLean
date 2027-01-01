/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CornerSu
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.ZMod
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Sectors of commuting Pauli strings and Lie algebras of Pauli strings

Let `g` be an injective homomorphism from `(ℤ/2)^ι` to the Pauli strings whose strings multiply
without phases (`ManyBody.StringRep`). The strings `g c` are the products of `card ι` commuting
strings, and their joint eigenspaces are the *sectors*, labelled by the signs `χ : ι → ZMod 2`,
with the projections `R.sector χ`.

The strings of odd weight that commute with the `g c` and are not of the form `g c` span a Lie
algebra: the skew-Hermitian matrices that commute with the `g c` and with time reversal and have
trace zero on every sector (`ManyBody.StringRep.mem_span_iff`). Time reversal maps the sector `χ`
to the sector `χ + R.flip`.

* If time reversal exchanges the two signs of one of the strings, `R.flip i = 1`, then restriction
  to the sectors with `χ i = 0` is an isomorphism with the direct sum of the Lie algebras `su` of
  these sectors (`ManyBody.StringRep.nonempty_equiv_of_flip`).
* If every string of even weight that commutes with the `g c` is of the form `g c`, the condition
  on time reversal is empty and the Lie algebra is the direct sum over all sectors
  (`ManyBody.StringRep.nonempty_equiv_of_even`).

The file mentions no gauge theory and is to be moved to QICLean.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix ManyBody.PauliVector

noncomputable section

namespace ManyBody

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]

variable (J ι) in
/-- A homomorphism from `(ℤ/2)^ι` to the Pauli strings whose strings multiply without phases. -/
structure StringRep where
  /-- The strings. -/
  g : (ι → ZMod 2) →+ PauliVector J
  injective : Function.Injective g
  phase_eq : ∀ c d, phase (g c) (g d) = 1

/-- The product of Lie rings, with the componentwise bracket. -/
scoped instance piLieRing {T : Type*} (L : T → Type*) [∀ t, LieRing (L t)] :
    LieRing (∀ t, L t) where
  bracket x y := fun t ↦ ⁅x t, y t⁆
  add_lie _ _ _ := funext fun _ ↦ add_lie _ _ _
  lie_add _ _ _ := funext fun _ ↦ lie_add _ _ _
  lie_self _ := funext fun _ ↦ lie_self _
  leibniz_lie _ _ _ := funext fun _ ↦ leibniz_lie _ _ _

/-- The product of Lie algebras. -/
scoped instance piLieAlgebra {T : Type*} (L : T → Type*) [∀ t, LieRing (L t)]
    [∀ t, LieAlgebra ℝ (L t)] : LieAlgebra ℝ (∀ t, L t) where
  lie_smul _ _ _ := funext fun _ ↦ lie_smul _ _ _

/-- The character sum of `(ℤ/2)^ι`. -/
theorem sum_sign_dotProduct (χ : ι → ZMod 2) :
    ∑ c : ι → ZMod 2, sign (χ ⬝ᵥ c) = if χ = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  have h : ∀ a : ZMod 2, ∑ x : ZMod 2, sign (a * x) = if a = 0 then 2 else 0 := by
    intro a
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
    rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> norm_num [sign]
  simp only [dotProduct, sign_sum]
  rw [← Fintype.prod_sum fun i x ↦ sign (χ i * x)]
  simp only [h]
  split_ifs with hχ
  · subst hχ; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hχ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [Fintype ι] [DecidableEq ι] in
theorem add_eq_zero_iff_eq_fun (χ ψ : ι → ZMod 2) : χ + ψ = 0 ↔ χ = ψ := by
  constructor
  · intro h
    rw [← add_zero χ, ← ZModModule.add_self ψ, ← add_assoc, h, zero_add]
  · rintro rfl; exact ZModModule.add_self χ

namespace StringRep

variable (R : StringRep J ι)

/-- The product of strings labelled by `c`. -/
def U (c : ι → ZMod 2) : Matrix (J → ZMod 2) (J → ZMod 2) ℂ := pauliString (R.g c)

omit [Fintype ι] [DecidableEq ι] in
theorem U_mul (c d : ι → ZMod 2) : R.U c * R.U d = R.U (c + d) := by
  rw [U, U, U, pauliString_mul, R.phase_eq, one_smul, map_add]

omit [DecidableEq J] [Fintype ι] [DecidableEq ι] in
theorem U_zero : R.U 0 = 1 := by rw [U, map_zero, pauliString_zero]

omit [DecidableEq J] [Fintype ι] [DecidableEq ι] in
/-- The strings commute. -/
theorem B_eq_zero (c d : ι → ZMod 2) : (form J).B (R.g c) (R.g d) = 0 := by
  have h := phase_comm (R.g c) (R.g d)
  rw [R.phase_eq, R.phase_eq, mul_one] at h
  rcases Hypercube.zmod_two_eq_zero_or_one ((form J).B (R.g c) (R.g d)) with h1 | h1
  · exact h1
  · rw [h1, sign_one] at h
    norm_num at h

/-- **The projection on the sector** where the string `g c` has the value `(-1)^(χ ⬝ c)`. -/
def sector (χ : ι → ZMod 2) : Matrix (J → ZMod 2) (J → ZMod 2) ℂ :=
  ((2 : ℂ) ^ Fintype.card ι)⁻¹ • ∑ c, sign (χ ⬝ᵥ c) • R.U c

theorem U_mul_sector (d χ : ι → ZMod 2) :
    R.U d * R.sector χ = sign (χ ⬝ᵥ d) • R.sector χ := by
  rw [sector, Matrix.mul_smul, Matrix.mul_sum, smul_comm (sign _) _ (∑ c, _)]
  congr 1
  rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.addLeft d) fun c ↦ R.U d * sign (χ ⬝ᵥ c) • R.U c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Equiv.coe_addLeft, Matrix.mul_smul, R.U_mul, ← add_assoc, ZModModule.add_self, zero_add,
    dotProduct_add, sign_add, mul_comm, smul_smul, mul_comm]

/-- The projections on different sectors are orthogonal. -/
theorem sector_mul_sector (χ ψ : ι → ZMod 2) :
    R.sector χ * R.sector ψ = if χ = ψ then R.sector ψ else 0 := by
  have h2 : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
  conv_lhs => rw [sector]
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp only [Matrix.smul_mul, U_mul_sector, smul_smul, ← sign_add, ← add_dotProduct]
  rw [← Finset.sum_smul, sum_sign_dotProduct, smul_smul]
  by_cases h : χ = ψ
  · rw [ite_eq_left ((add_eq_zero_iff_eq_fun _ _).2 h), ite_eq_left h, inv_mul_cancel₀ h2, one_smul]
  · rw [ite_eq_right fun h' ↦ h ((add_eq_zero_iff_eq_fun _ _).1 h'), ite_eq_right h, mul_zero,
      zero_smul]

omit [DecidableEq J] in
theorem sum_sector : ∑ χ, R.sector χ = 1 := by
  have h2 : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [sector]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ c : ι → ZMod 2, ∑ χ : ι → ZMod 2, sign (χ ⬝ᵥ c) =
      if c = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := fun c ↦ by
    rw [← sum_sign_dotProduct c]
    exact Finset.sum_congr rfl fun χ _ ↦ by rw [dotProduct_comm]
  simp only [h]
  rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by rw [ite_eq_right hc, zero_smul]) (by simp),
    ite_eq_left rfl, smul_smul, inv_mul_cancel₀ h2, one_smul, U_zero]

theorem U_eq_sum (c : ι → ZMod 2) : R.U c = ∑ χ, sign (χ ⬝ᵥ c) • R.sector χ := by
  rw [← Matrix.mul_one (R.U c), ← R.sum_sector, Matrix.mul_sum]
  simp only [U_mul_sector]

omit [DecidableEq J] in
theorem conjTranspose_sector (χ : ι → ZMod 2) : (R.sector χ)ᴴ = R.sector χ := by
  rw [sector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, U, conjTranspose_pauliString, star_sign]
  simp

/-- **The sectors have the same dimension.** -/
theorem trace_sector (χ : ι → ZMod 2) :
    (R.sector χ).trace = (2 : ℂ) ^ Fintype.card J / (2 : ℂ) ^ Fintype.card ι := by
  rw [sector, Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single 0]
  · rw [U_zero, dotProduct_zero, sign_zero, one_smul, ← pauliString_zero, trace_pauliString,
      ite_eq_left rfl, smul_eq_mul, div_eq_inv_mul]
  · intro c _ hc
    rw [Matrix.trace_smul, U, trace_pauliString, ite_eq_right, smul_zero]
    intro h
    exact hc (R.injective (h.trans (map_zero _).symm))
  · simp

/-- The strings on which time reversal acts by a sign: `flip i = 1` if time reversal exchanges the
two eigenspaces of the string `i`. -/
def flip (i : ι) : ZMod 2 := (form J).Q (R.g (Pi.single i 1))

omit [DecidableEq J] in
theorem Q_g (c : ι → ZMod 2) : (form J).Q (R.g c) = R.flip ⬝ᵥ c := by
  let q : (ι → ZMod 2) →+ ZMod 2 :=
    { toFun := fun c ↦ (form J).Q (R.g c)
      map_zero' := by rw [map_zero, FormTwo.Q_zero]
      map_add' := fun c d ↦ by rw [map_add, FormTwo.Q_add, R.B_eq_zero, add_zero] }
  change q c = _
  have hc : c = ∑ i, Pi.single i (c i) := (Finset.univ_sum_single c).symm
  conv_lhs => rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Hypercube.zmod_two_eq_zero_or_one (c i) with h | h
  · rw [h, Pi.single_zero, map_zero, mul_zero]
  · rw [h, mul_one]; rfl

theorem timeRev_sum {κ : Type*} (S : Finset κ) (f : κ → Matrix (J → ZMod 2) (J → ZMod 2) ℂ) :
    timeRev (∑ k ∈ S, f k) = ∑ k ∈ S, timeRev (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, timeRev]
    simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, timeRev_add, ih]

/-- **Time reversal permutes the sectors.** -/
theorem timeRev_sector (χ : ι → ZMod 2) : timeRev (R.sector χ) = R.sector (χ + R.flip) := by
  rw [sector, sector, timeRev_smul, timeRev_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [timeRev_smul, star_sign, U, timeRev_pauliString, R.Q_g, smul_smul, add_dotProduct, sign_add]

/-! ### The Lie algebra -/

/-- The strings of odd weight that commute with the strings `g c` and are not among them. -/
def oddStrings : Set (PauliVector J) :=
  {v | (∀ c, (form J).B v (R.g c) = 0) ∧ (form J).Q v = 1 ∧ v ∉ Set.range R.g}

/-- **The span of these strings**: the skew-Hermitian matrices that commute with the strings `g c`
and with time reversal and have trace zero on every sector. -/
theorem mem_span_iff (A : Matrix (J → ZMod 2) (J → ZMod 2) ℂ) :
    A ∈ Submodule.span ℝ (iPauli '' R.oddStrings) ↔
      Aᴴ = -A ∧ (∀ c, R.U c * A = A * R.U c) ∧ timeRev A = A ∧
        ∀ χ, (R.sector χ * A).trace = 0 := by
  rw [mem_span_pauliString_iff]
  refine and_congr_right fun hA ↦ ⟨fun h ↦ ⟨fun c ↦ ?_, ?_, fun χ ↦ ?_⟩, ?_⟩
  · refine (commute_pauliString_iff _ _).2 fun v hv ↦ h v fun hvS ↦ ?_
    rw [hvS.1 c] at hv
    exact absurd hv (by decide)
  · refine (commute_reversal_iff hA).2 fun v hv ↦ h v fun hvS ↦ ?_
    rw [hvS.2.1] at hv
    exact absurd hv (by decide)
  · rw [sector, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum,
      Finset.sum_eq_zero, smul_zero]
    intro c _
    rw [Matrix.smul_mul, Matrix.trace_smul, U, h _ fun hvS ↦ hvS.2.2 ⟨c, rfl⟩, smul_zero]
  · rintro ⟨h1, h2, h3⟩ v hv
    by_cases hv1 : ∀ c, (form J).B v (R.g c) = 0
    · rcases Hypercube.zmod_two_eq_zero_or_one ((form J).Q v) with hQ | hQ
      · exact (commute_reversal_iff hA).1 h2 v hQ
      · obtain ⟨c, rfl⟩ : v ∈ Set.range R.g := by
          by_contra h
          exact hv ⟨hv1, hQ, h⟩
        change (R.U c * A).trace = 0
        rw [U_eq_sum, Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_eq_zero fun χ _ ↦ ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, h3, smul_zero]
    · push Not at hv1
      obtain ⟨c, hc⟩ := hv1
      exact (commute_pauliString_iff _ _).1 (h1 c) v ((Hypercube.zmod_two_eq_zero_or_one
        _).resolve_left hc)

theorem sector_comm {A : Matrix (J → ZMod 2) (J → ZMod 2) ℂ} (h : ∀ c, R.U c * A = A * R.U c)
    (χ : ι → ZMod 2) : R.sector χ * A = A * R.sector χ := by
  rw [sector, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, h]

variable (𝔤 : LieSubalgebra ℝ (Matrix (J → ZMod 2) (J → ZMod 2) ℂ))

theorem restrict_mem (h𝔤 : 𝔤.toSubmodule = Submodule.span ℝ (iPauli '' R.oddStrings))
    (A : 𝔤) (χ : ι → ZMod 2) : R.sector χ * A.1 ∈ cornerSu (R.sector χ) := by
  have hA : A.1 ∈ 𝔤.toSubmodule := A.2
  rw [h𝔤, mem_span_iff] at hA
  have h1 := R.sector_comm hA.2.1 χ
  have h2 := R.sector_mul_sector χ χ
  rw [ite_eq_left rfl] at h2
  refine ⟨⟨?_, hA.2.2.2 χ⟩, by rw [← Matrix.mul_assoc, h2], ?_⟩
  · rw [Matrix.conjTranspose_mul, R.conjTranspose_sector, hA.1, Matrix.neg_mul, h1]
  · rw [h1, Matrix.mul_assoc, h2]

/-- **Restriction to a set of sectors** as a homomorphism of Lie algebras. -/
def restrict (h𝔤 : 𝔤.toSubmodule = Submodule.span ℝ (iPauli '' R.oddStrings))
    (T : Set (ι → ZMod 2)) : 𝔤 →ₗ⁅ℝ⁆ ∀ χ : T, cornerSu (R.sector χ.1) where
  toFun A χ := ⟨R.sector χ.1 * A.1, R.restrict_mem 𝔤 h𝔤 A χ.1⟩
  map_add' A B := funext fun χ ↦ Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' r A := funext fun χ ↦ Subtype.ext (Matrix.mul_smul _ _ _)
  map_lie' {A B} := funext fun χ ↦ Subtype.ext (by
    have key : ∀ A B : 𝔤, R.sector χ.1 * (A.1 * B.1) =
        R.sector χ.1 * A.1 * (R.sector χ.1 * B.1) := by
      intro A B
      have h := (R.restrict_mem 𝔤 h𝔤 A χ.1).2.2
      rw [← Matrix.mul_assoc _ (R.sector χ.1), h, Matrix.mul_assoc]
    change R.sector χ.1 * (A.1 * B.1 - B.1 * A.1) =
      R.sector χ.1 * A.1 * (R.sector χ.1 * B.1) - R.sector χ.1 * B.1 * (R.sector χ.1 * A.1)
    rw [Matrix.mul_sub, key, key])

/-- A family of elements of the Lie algebras of the sectors, as one matrix. -/
theorem family {T : Set (ι → ZMod 2)} (X : ∀ χ : T, cornerSu (R.sector χ.1)) :
    ∃ B : Matrix (J → ZMod 2) (J → ZMod 2) ℂ, Bᴴ = -B ∧ (∀ c, R.U c * B = B * R.U c) ∧
      (∀ χ, (R.sector χ * B).trace = 0) ∧ (∀ χ : T, R.sector χ.1 * B = (X χ).1) ∧
        ∀ χ ∉ T, R.sector χ * B = 0 := by
  classical
  have h0 : ∀ (χ : ι → ZMod 2) (ψ : T), χ ≠ ψ.1 → R.sector χ * (X ψ).1 = 0 := by
    intro χ ψ h
    rw [← (X ψ).2.2.1, ← Matrix.mul_assoc, sector_mul_sector, ite_eq_right h, Matrix.zero_mul]
  have h1 : ∀ χ : T, R.sector χ.1 * ∑ ψ, (X ψ).1 = (X χ).1 := by
    intro χ
    rw [Matrix.mul_sum, Finset.sum_eq_single χ, (X χ).2.2.1]
    · intro ψ _ h
      exact h0 _ _ fun h' ↦ h (Subtype.ext h'.symm)
    · simp
  have h2 : ∀ χ ∉ T, R.sector χ * ∑ ψ, (X ψ).1 = 0 := by
    intro χ hχ
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun ψ _ ↦ h0 _ _ fun h ↦ hχ (h ▸ ψ.2)
  refine ⟨∑ χ, (X χ).1, ?_, fun c ↦ ?_, fun χ ↦ ?_, h1, h2⟩
  · rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ (X χ).2.1.1
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have h3 : R.sector χ.1 * R.U c = sign (χ.1 ⬝ᵥ c) • R.sector χ.1 := by
      have h := congrArg Matrix.conjTranspose (R.U_mul_sector c χ.1)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, conjTranspose_sector, star_sign, U,
        conjTranspose_pauliString] at h
      exact h
    have h4 : R.U c * (X χ).1 = sign (χ.1 ⬝ᵥ c) • (X χ).1 := by
      conv_lhs => rw [← (X χ).2.2.1, ← Matrix.mul_assoc, U_mul_sector, Matrix.smul_mul,
        (X χ).2.2.1]
    have h5 : (X χ).1 * R.U c = sign (χ.1 ⬝ᵥ c) • (X χ).1 := by
      conv_lhs => rw [← (X χ).2.2.2, Matrix.mul_assoc, h3, Matrix.mul_smul, (X χ).2.2.2]
    rw [h4, h5]
  · by_cases hχ : χ ∈ T
    · rw [h1 ⟨χ, hχ⟩]; exact (X ⟨χ, hχ⟩).2.1.2
    · rw [h2 χ hχ, Matrix.trace_zero]

theorem eq_zero_of_sectors {A : Matrix (J → ZMod 2) (J → ZMod 2) ℂ}
    (h : ∀ χ, R.sector χ * A = 0) : A = 0 := by
  rw [← Matrix.one_mul A, ← R.sum_sector, Matrix.sum_mul]
  exact Finset.sum_eq_zero fun χ _ ↦ h χ

/-- **The Lie algebra as a direct sum over half of the sectors**, if time reversal exchanges the
two signs of the string `i`: restriction to the sectors with sign `+1` is an isomorphism. -/
theorem restrict_bijective_of_flip
    (h𝔤 : 𝔤.toSubmodule = Submodule.span ℝ (iPauli '' R.oddStrings)) {i : ι}
    (hi : R.flip i = 1) : Function.Bijective (R.restrict 𝔤 h𝔤 {χ | χ i = 0}) := by
  have hT : ∀ χ : ι → ZMod 2, χ i ≠ 0 → (χ + R.flip) i = 0 := by
    intro χ h
    rw [Pi.add_apply, hi, (Hypercube.zmod_two_eq_zero_or_one _).resolve_left h]; decide
  constructor
  · rw [injective_iff_map_eq_zero]
    intro A hA
    have h1 : A.1 ∈ 𝔤.toSubmodule := A.2
    rw [h𝔤, mem_span_iff] at h1
    have h2 : ∀ χ : ι → ZMod 2, χ i = 0 → R.sector χ * A.1 = 0 := fun χ hχ ↦
      congrArg Subtype.val (congrFun hA ⟨χ, hχ⟩)
    refine Subtype.ext (R.eq_zero_of_sectors fun χ ↦ ?_)
    by_cases hχ : χ i = 0
    · exact h2 χ hχ
    · have h3 := congrArg timeRev (h2 _ (hT χ hχ))
      rw [timeRev_mul, timeRev_sector, h1.2.2.1, add_assoc, ZModModule.add_self, add_zero] at h3
      rw [h3, timeRev]
      simp
  · intro X
    obtain ⟨B, h1, h2, h3, h4, h5⟩ := R.family X
    have h6 : ∀ χ, R.sector χ * timeRev B = timeRev (R.sector (χ + R.flip) * B) := by
      intro χ
      rw [timeRev_mul, timeRev_sector, add_assoc, ZModModule.add_self, add_zero]
    have hA : B + timeRev B ∈ 𝔤.toSubmodule := by
      rw [h𝔤, mem_span_iff]
      refine ⟨?_, fun c ↦ ?_, ?_, fun χ ↦ ?_⟩
      · have h7 : timeRev (-B) = -timeRev B := by
          have h := timeRev_smul (-1) B
          simpa using h
        rw [Matrix.conjTranspose_add, conjTranspose_timeRev, h1, h7, neg_add]
      · have h7 := congrArg timeRev (h2 c)
        rw [timeRev_mul, timeRev_mul, U, timeRev_pauliString, Matrix.smul_mul,
          Matrix.mul_smul] at h7
        have h8 := congrArg (fun M ↦ sign ((form J).Q (R.g c)) • M) h7
        simp only [smul_smul, sign_mul_self, one_smul] at h8
        rw [Matrix.mul_add, Matrix.add_mul, h2 c, U, h8]
      · rw [timeRev_add, timeRev_timeRev, add_comm]
      · rw [Matrix.mul_add, Matrix.trace_add, h3, h6, trace_timeRev, h3, star_zero, add_zero]
    refine ⟨⟨B + timeRev B, hA⟩, funext fun χ ↦ Subtype.ext ?_⟩
    change R.sector χ.1 * (B + timeRev B) = (X χ).1
    have hχ : χ.1 i = 0 := χ.2
    rw [Matrix.mul_add, h4, h6, h5 _ (fun h ↦ ?_), timeRev]
    · simp
    · change (χ.1 + R.flip) i = 0 at h
      rw [Pi.add_apply, hχ, hi] at h
      exact absurd h (by decide)

/-- **The Lie algebra as a direct sum over all sectors**, if every string of even weight that
commutes with the strings `g c` is one of them. -/
theorem restrict_bijective_of_even
    (h𝔤 : 𝔤.toSubmodule = Submodule.span ℝ (iPauli '' R.oddStrings))
    (he : ∀ v, (∀ c, (form J).B v (R.g c) = 0) → (form J).Q v = 0 → v ∈ Set.range R.g) :
    Function.Bijective (R.restrict 𝔤 h𝔤 Set.univ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro A hA
    exact Subtype.ext (R.eq_zero_of_sectors fun χ ↦
      congrArg Subtype.val (congrFun hA ⟨χ, Set.mem_univ χ⟩))
  · intro X
    obtain ⟨B, h1, h2, h3, h4, -⟩ := R.family X
    have hA : B ∈ 𝔤.toSubmodule := by
      rw [h𝔤, mem_span_iff]
      refine ⟨h1, h2, (commute_reversal_iff h1).2 fun v hv ↦ ?_, h3⟩
      by_cases hv1 : ∀ c, (form J).B v (R.g c) = 0
      · obtain ⟨c, rfl⟩ := he v hv1 hv
        change (R.U c * B).trace = 0
        rw [U_eq_sum, Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_eq_zero fun χ _ ↦ ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, h3, smul_zero]
      · push Not at hv1
        obtain ⟨c, hc⟩ := hv1
        exact (commute_pauliString_iff _ _).1 (h2 c) v ((Hypercube.zmod_two_eq_zero_or_one
          _).resolve_left hc)
    exact ⟨⟨B, hA⟩, funext fun χ ↦ Subtype.ext (h4 χ)⟩

/-- The Lie algebra of a sector is `su (2 ^ k)`, with `k` the number of qubits minus the number of
strings. -/
theorem nonempty_sector_equiv {K : Type*} [Fintype K] [DecidableEq K]
    (hK : Fintype.card K + Fintype.card ι = Fintype.card J) (χ : ι → ZMod 2) :
    Nonempty (cornerSu (R.sector χ) ≃ₗ⁅ℝ⁆ suLie (K → ZMod 2)) := by
  refine nonempty_cornerSu_equiv (R.conjTranspose_sector χ)
    (by rw [sector_mul_sector, ite_eq_left rfl]) ?_
  rw [trace_sector, ← hK, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]
  simp [ZMod.card]

end StringRep

/-- The product of isomorphisms of Lie algebras. -/
theorem nonempty_pi_lieEquiv {T L' : Type*} {L : T → Type*} [∀ t, LieRing (L t)]
    [∀ t, LieAlgebra ℝ (L t)] [LieRing L'] [LieAlgebra ℝ L']
    (e : ∀ t, Nonempty (L t ≃ₗ⁅ℝ⁆ L')) : Nonempty ((∀ t, L t) ≃ₗ⁅ℝ⁆ (T → L')) := by
  let f := fun t ↦ Classical.choice (e t)
  exact ⟨{ toFun := fun x t ↦ f t (x t)
           invFun := fun y t ↦ (f t).symm (y t)
           map_add' := fun x y ↦ funext fun t ↦ map_add (f t) _ _
           map_smul' := fun r x ↦ funext fun t ↦ map_smul (f t) _ _
           map_lie' := fun {x y} ↦ funext fun t ↦ LieEquiv.map_lie (f t) _ _
           left_inv := fun x ↦ funext fun t ↦ (f t).symm_apply_apply _
           right_inv := fun y ↦ funext fun t ↦ (f t).apply_symm_apply _ }⟩

namespace StringRep

variable (R : StringRep J ι) (𝔤 : LieSubalgebra ℝ (Matrix (J → ZMod 2) (J → ZMod 2) ℂ))

/-- **A direct sum of copies of `su (2 ^ k)`, one for each sector with `χ i = 0`**, if time
reversal exchanges the two signs of the string `i`. -/
theorem nonempty_equiv_of_flip
    (h𝔤 : 𝔤.toSubmodule = Submodule.span ℝ (iPauli '' R.oddStrings)) {i : ι}
    (hi : R.flip i = 1) {K : Type*} [Fintype K] [DecidableEq K]
    (hK : Fintype.card K + Fintype.card ι = Fintype.card J) :
    Nonempty (𝔤 ≃ₗ⁅ℝ⁆ ({χ : ι → ZMod 2 | χ i = 0} → suLie (K → ZMod 2))) := by
  obtain ⟨e⟩ := nonempty_pi_lieEquiv fun χ : {χ : ι → ZMod 2 | χ i = 0} ↦
    R.nonempty_sector_equiv hK χ.1
  exact ⟨(LieEquiv.ofBijective _ (R.restrict_bijective_of_flip 𝔤 h𝔤 hi)).trans e⟩

/-- **A direct sum of copies of `su (2 ^ k)`, one for each sector**, if every string of even weight
that commutes with the strings `g c` is one of them. -/
theorem nonempty_equiv_of_even
    (h𝔤 : 𝔤.toSubmodule = Submodule.span ℝ (iPauli '' R.oddStrings))
    (he : ∀ v, (∀ c, (form J).B v (R.g c) = 0) → (form J).Q v = 0 → v ∈ Set.range R.g)
    {K : Type*} [Fintype K] [DecidableEq K]
    (hK : Fintype.card K + Fintype.card ι = Fintype.card J) :
    Nonempty (𝔤 ≃ₗ⁅ℝ⁆ (↥(Set.univ : Set (ι → ZMod 2)) → suLie (K → ZMod 2))) := by
  obtain ⟨e⟩ := nonempty_pi_lieEquiv fun χ : (Set.univ : Set (ι → ZMod 2)) ↦
    R.nonempty_sector_equiv hK χ.1
  exact ⟨(LieEquiv.ofBijective _ (R.restrict_bijective_of_even 𝔤 h𝔤 he)).trans e⟩

end StringRep

end ManyBody
