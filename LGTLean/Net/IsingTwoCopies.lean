/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FieldResponse
import LGTLean.Net.SignedIsing

/-!
# Comparing responses to longitudinal fields

Consider two quantum spin systems with the same transverse field. Fourier transform the
first configuration while keeping the relative signs fixed. A spin interaction with
respective coefficients `J, K` becomes a shift of the character with coefficient
`J + ε K`, where `ε` is the relative sign of the interaction. Each simultaneous
sum of the two single-spin flips has nonnegative coefficients in this representation.

This gives a variational form of the comparison of two copies behind the second
Griffiths inequality. Compare Miyao, arXiv:1507.05355, Theorem 4.2 and Section 4.3.
Here we compare Rayleigh quotients at two different fields in finite volume, allowing
arbitrary products of spins. The application is the upper bound on the critical ratio
of the square gauge model.

The comparison uses `LGT.FieldResponse.form` and `LGT.Ising.sgnR`. It belongs in
QICLean when these finite spin interfaces move there.
-/

open Matrix Finset LGT.FieldResponse

noncomputable section

namespace LGT.Ising.TwoCopies

variable {G : Type*} [CommGroup G]

private theorem sign_mul (x y : ℤˣ) : sgnR (x * y) = sgnR x * sgnR y := by
  simp [sgnR]

private theorem sign_neq {x y : ℤˣ} (h : x ≠ y) : sgnR x * sgnR y = -1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;> simp_all [sgnR]

private theorem sign_orthogonal {X : Type*} [CommGroup X] [Fintype X]
    (f g : X →* ℤˣ) [Decidable (f = g)] :
    ∑ x, sgnR (f x) * sgnR (g x) = if f = g then (Fintype.card X : ℝ) else 0 := by
  split_ifs with h
  · subst g
    simp [unit_sq, sgnR]
  · obtain ⟨y, hy⟩ : ∃ y, f y ≠ g y := by
      by_contra! h'
      exact h (MonoidHom.ext h')
    let a (x : X) := sgnR (f x) * sgnR (g x)
    have hm : ∀ x, a (y * x) = -a x := by
      intro x
      simp only [a, map_mul, sign_mul]
      rw [mul_mul_mul_comm, sign_neq hy]
      ring
    have hs := Equiv.sum_comp (Equiv.mulLeft y) a
    simp only [Equiv.coe_mulLeft, hm, sum_neg_distrib] at hs
    change ∑ x, a x = 0
    linarith

/-- The characters distinguish configurations. -/
def Separates (G : Type*) [CommGroup G] : Prop :=
  ∀ x y : G, x ≠ y → ∃ χ : G →* ℤˣ, χ x ≠ χ y

variable [Fintype G]

local instance : Fintype (G →* ℤˣ) := Fintype.ofFinite _

private def coeff (F : G → G → ℝ) (χ : G →* ℤˣ) (z : G) : ℝ :=
  ∑ x, sgnR (χ x) * F x (x * z)

private theorem dual_orthogonal (hs : Separates G) (x y : G) [Decidable (x = y)] :
    ∑ χ : G →* ℤˣ, sgnR (χ x) * sgnR (χ y) =
      if x = y then (Fintype.card (G →* ℤˣ) : ℝ) else 0 := by
  classical
  let ev (x : G) : (G →* ℤˣ) →* ℤˣ := ⟨⟨fun χ ↦ χ x, rfl⟩, fun _ _ ↦ rfl⟩
  have he : ev x = ev y ↔ x = y := by
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg ev h⟩
    by_contra hn
    obtain ⟨χ, hχ⟩ := hs x y hn
    exact hχ (DFunLike.congr_fun h χ)
  refine (sign_orthogonal (ev x) (ev y)).trans ?_
  by_cases h : x = y
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt he.mp h), ite_eq_right h]

private theorem parseval (hs : Separates G) (F H : G → G → ℝ) :
    ∑ z, ∑ χ, coeff F χ z * coeff H χ z =
      Fintype.card (G →* ℤˣ) * ∑ x, ∑ y, F x y * H x y := by
  classical
  calc
    _ = ∑ z, ∑ x, ∑ y, (∑ χ : G →* ℤˣ, sgnR (χ x) * sgnR (χ y)) *
        (F x (x * z) * H y (y * z)) := by
      refine sum_congr rfl fun z _ ↦ ?_
      simp only [coeff, Fintype.sum_mul_sum]
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ sum_congr rfl fun χ _ ↦ mul_mul_mul_comm _ _ _ _
    _ = _ := by
      simp only [dual_orthogonal hs, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
      rw [sum_comm]
      simp only [mul_sum]
      exact sum_congr rfl fun x _ ↦ Equiv.sum_comp (Equiv.mulLeft x)
        (fun y ↦ (Fintype.card (G →* ℤˣ) : ℝ) * (F x y * H x y))

private theorem exists_abs (F : G → G → ℝ) :
    ∃ B : G → G → ℝ, ∀ χ z, coeff B χ z = |coeff F χ z| := by
  classical
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  refine ⟨fun x y ↦ (∑ ψ, sgnR (ψ x) * |coeff F ψ (x⁻¹ * y)|) / Fintype.card G, ?_⟩
  intro χ z
  simp only [coeff, inv_mul_cancel_left, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [div_eq_iff hn, sum_comm]
  change ∑ ψ, ∑ x, sgnR (χ x) * (sgnR (ψ x) * |coeff F ψ z|) = _
  simp only [← mul_assoc, ← sum_mul, sign_orthogonal, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte]
  exact mul_comm _ _

private theorem flip_coeff {d : G} (hd : d * d = 1) (F : G → G → ℝ)
    (χ : G →* ℤˣ) (z : G) :
    (∑ x, sgnR (χ x) * (F (x*d) (x*z) + F x (x*z*d))) =
      (sgnR (χ d) + 1) * coeff F χ (z*d) := by
  simp only [mul_add, sum_add_distrib, add_mul, one_mul, coeff]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.mulRight d) (fun x ↦ sgnR (χ x) * F (x*d) (x*z)), mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.coe_mulRight, map_mul, sign_mul, mul_assoc x d d, hd, mul_one]
    rw [mul_right_comm x d z, mul_assoc x z d]
    ring
  · simp only [mul_assoc]

private theorem bond_coeff (F : G → G → ℝ) (χ ψ : G →* ℤˣ) (z : G) (a b : ℝ) :
    (∑ x, sgnR (χ x) * ((a * sgnR (ψ x) + b * sgnR (ψ (x*z))) * F x (x*z))) =
      (a + sgnR (ψ z) * b) * coeff F (χ * ψ) z := by
  rw [coeff, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [map_mul, sign_mul, MonoidHom.mul_apply]
  ring

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A matrix for a transverse field acting by flips `dᵢ` and an interaction
diagonal in sign characters `ψⱼ`. We work with minus the Hamiltonian. -/
def HasAction (M : Matrix G G ℝ) (d : I → G) (b : I → ℝ) (ψ : J → G →* ℤˣ)
    (A : J → ℝ) (c : ℝ) : Prop :=
  ∀ (f : G → ℝ) x, (M *ᵥ f) x = c * f x + (∑ i, b i * f (x * d i)) +
    ∑ j, A j * sgnR (ψ j x) * f x

private def two (M N : Matrix G G ℝ) (F : G → G → ℝ) (x y : G) : ℝ :=
  (M *ᵥ fun v ↦ F v y) x + (N *ᵥ F x) y

variable {M N M' N' : Matrix G G ℝ} {d : I → G} {b : I → ℝ} {ψ : J → G →* ℤˣ}
  {A B A' B' : J → ℝ} {c c' : ℝ}

private theorem transform (hM : HasAction M d b ψ A c) (hN : HasAction N d b ψ B c')
    (hd : ∀ i, d i * d i = 1) (F : G → G → ℝ) (χ : G →* ℤˣ) (z : G) :
    coeff (two M N F) χ z =
      (c + c') * coeff F χ z +
        (∑ i, b i * (sgnR (χ (d i)) + 1) * coeff F χ (z * d i)) +
        ∑ j, (A j + sgnR (ψ j z) * B j) * coeff F (χ * ψ j) z := by
  have he (x : G) :
      two M N F x (x*z) = (c + c') * F x (x*z) +
        (∑ i, b i * (F (x*d i) (x*z) + F x (x*z*d i))) +
        ∑ j, (A j * sgnR (ψ j x) + B j * sgnR (ψ j (x*z))) * F x (x*z) := by
    rw [two, hM, hN]
    simp only [mul_add, add_mul, sum_add_distrib]
    ring
  rw [coeff]
  calc
    _ = (∑ x, sgnR (χ x) * ((c + c') * F x (x*z))) +
        (∑ x, ∑ i, sgnR (χ x) * (b i * (F (x*d i) (x*z) + F x (x*z*d i)))) +
        ∑ x, ∑ j, sgnR (χ x) *
          ((A j * sgnR (ψ j x) + B j * sgnR (ψ j (x*z))) * F x (x*z)) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [he, mul_add, mul_add, mul_sum, mul_sum]
    _ = _ := by
      congr 1
      · congr 1
        · rw [coeff, mul_sum]
          exact sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, ← flip_coeff (hd i), mul_sum]
        exact sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
      · rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ bond_coeff F χ (ψ j) z (A j) (B j)

private theorem term_le {a b : ℝ} (hab : |a| ≤ b) (x y : ℝ) :
    x * (a * y) ≤ |x| * (b * |y|) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

private theorem coeff_bound
    (hM : HasAction M d b ψ A c) (hN : HasAction N d b ψ B c')
    (hM' : HasAction M' d b ψ A' c) (hN' : HasAction N' d b ψ B' c')
    (hd : ∀ i, d i * d i = 1) (hb : ∀ i, 0 ≤ b i)
    (hj : ∀ j (ε : ℤˣ), |A j + sgnR ε * B j| ≤ A' j + sgnR ε * B' j)
    {F H : G → G → ℝ} (h : ∀ χ z, coeff H χ z = |coeff F χ z|)
    (χ : G →* ℤˣ) (z : G) :
    coeff F χ z * coeff (two M N F) χ z ≤
      coeff H χ z * coeff (two M' N' H) χ z := by
  rw [transform hM hN hd, transform hM' hN' hd]
  simp only [h, mul_add, mul_sum]
  refine add_le_add (add_le_add ?_ (sum_le_sum fun i _ ↦ ?_)) (sum_le_sum fun j _ ↦ ?_)
  · rw [mul_left_comm, mul_left_comm |coeff F χ z|, ← sq, ← sq, sq_abs]
  · apply term_le
    rw [← mul_add, abs_of_nonneg]
    exact mul_nonneg (hb i) (by rcases sgnR_eq (χ (d i)) with he | he <;> rw [he] <;> norm_num)
  · exact term_le (hj j (ψ j z)) _ _

omit [CommGroup G] in
private theorem sum_bound (M N : Matrix G G ℝ) {a b : ℝ}
    (hM : ∀ f, form M f ≤ a * ∑ x, f x ^ 2)
    (hN : ∀ g, form N g ≤ b * ∑ y, g y ^ 2) (H : G → G → ℝ) :
    ∑ x, ∑ y, H x y * two M N H x y ≤ (a + b) * ∑ x, ∑ y, H x y ^ 2 := by
  simp only [two, mul_add, sum_add_distrib, add_mul, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun x _ ↦ ?_)
  · rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun y _ ↦ ?_
    rw [← mul_sum]
    exact hM (fun x ↦ H x y)
  · rw [← mul_sum]
    exact hN (H x)

/-- A bound for the sum of two energies on arbitrary real vectors. The hypothesis on
the interactions compares their coefficients in the two-copy basis for every relative sign.
The common flip coefficients must be nonnegative. This is the finite variational comparison
used here in place of differentiating the quantum correlations of arXiv:1507.05355,
Theorem 4.2. -/
theorem form_two_le (hs : Separates G)
    (hM : HasAction M d b ψ A c) (hN : HasAction N d b ψ B c')
    (hM' : HasAction M' d b ψ A' c) (hN' : HasAction N' d b ψ B' c')
    (hd : ∀ i, d i * d i = 1) (hb : ∀ i, 0 ≤ b i)
    (hj : ∀ j (ε : ℤˣ), |A j + sgnR ε * B j| ≤ A' j + sgnR ε * B' j)
    {u v : ℝ} (hu : ∀ f, form M' f ≤ u * ∑ x, f x ^ 2)
    (hv : ∀ g, form N' g ≤ v * ∑ y, g y ^ 2)
    (F : G → G → ℝ) :
    ∑ x, ∑ y, F x y * ((M *ᵥ fun w ↦ F w y) x + (N *ᵥ F x) y) ≤
      (u + v) * ∑ x, ∑ y, F x y ^ 2 := by
  obtain ⟨H, h⟩ := exists_abs F
  have hn : (0 : ℝ) < Fintype.card (G →* ℤˣ) := by positivity
  have he : ∑ x, ∑ y, H x y ^ 2 = ∑ x, ∑ y, F x y ^ 2 := by
    apply mul_left_cancel₀ hn.ne'
    simp only [sq, ← parseval hs, h]
    simp only [← sq, sq_abs]
  have hs' := sum_le_sum (s := univ) (fun z _ ↦ sum_le_sum (s := univ)
    (fun χ _ ↦ coeff_bound hM hN hM' hN' hd hb hj h χ z))
  rw [parseval hs, parseval hs] at hs'
  rw [← he]
  exact (le_of_mul_le_mul_left hs' hn).trans (sum_bound M' N' hu hv H)

omit [CommGroup G] in
private theorem form_tensor (M N : Matrix G G ℝ) (f g : G → ℝ) :
    (∑ x, ∑ y, f x * g y * ((M *ᵥ fun w ↦ f w * g y) x + (N *ᵥ fun w ↦ f x * g w) y)) =
      form M f * (∑ y, g y ^ 2) + (∑ x, f x ^ 2) * form N g := by
  rw [form, form, Fintype.sum_mul_sum, Fintype.sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  have h : (fun w ↦ f w * g y) = g y • f := funext fun _ ↦ mul_comm _ _
  rw [h, show (fun w ↦ f x * g w) = f x • g by rfl, mulVec_smul, mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- If the sum of two systems dominates another pair in the relative-sign basis,
a variational bound transfers from the first system to the second. In the application,
`M'` has a uniform longitudinal field, `N` has a field at a single site, and `N'`
is obtained by deleting bonds in `M`. -/
theorem response_le (hs : Separates G)
    (hM : HasAction M d b ψ A c) (hN : HasAction N d b ψ B c')
    (hM' : HasAction M' d b ψ A' c) (hN' : HasAction N' d b ψ B' c')
    (hd : ∀ i, d i * d i = 1) (hb : ∀ i, 0 ≤ b i)
    (hj : ∀ j (ε : ℤˣ), |A j + sgnR ε * B j| ≤ A' j + sgnR ε * B' j)
    {u v Δ : ℝ} {f : G → ℝ} (hf : ∑ x, f x ^ 2 = 1) (he : form M f = u)
    (hu : ∀ f, form M' f ≤ (u + Δ) * ∑ x, f x ^ 2)
    (hv : ∀ g, form N' g ≤ v * ∑ y, g y ^ 2)
    (g : G → ℝ) :
    form N g ≤ (v + Δ) * ∑ y, g y ^ 2 := by
  have hh := form_two_le hs hM hN hM' hN' hd hb hj hu hv (fun x y ↦ f x * g y)
  have hn : ∑ x, ∑ y, (f x * g y)^2 = (∑ x, f x ^ 2) * ∑ y, g y ^ 2 := by
    rw [Fintype.sum_mul_sum]
    simp only [mul_pow]
  rw [form_tensor, hn, hf, he] at hh
  linarith

end LGT.Ising.TwoCopies
