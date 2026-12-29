/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FieldResponse
import LGTLean.Net.SignedIsing

/-!
# Comparing field responses and the cost of imposing a charge

Consider two independent quantum spin systems. Fourier transform the first configuration
while keeping the relative signs fixed. A spin interaction with
respective coefficients `J, K` becomes a shift of the character with coefficient
`J + ε K`, where `ε` is the relative sign of the interaction. A pair of flips
with weights `b, t` gives the coefficient `ε b + t` in the relative variable.
Its sign is controlled when `|b| ≤ t`.

This gives a variational form of the comparison of two copies behind the second
Griffiths inequality. Compare Miyao, arXiv:1507.05355, Theorem 4.2 and Section 4.3.
Here we compare Rayleigh quotients at two different fields in finite volume, allowing
arbitrary products of spins. The application is the upper bound on the critical ratio
of the square gauge model.

For prescribed symmetry sectors `sector_transfer` keeps the product of the
signs. It gives a comparison of the cost of imposing a charge, even in a
frustrated system.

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

private def modulus (F : G → G → ℝ) (x y : G) : ℝ :=
  (∑ ψ, sgnR (ψ x) * |coeff F ψ (x⁻¹ * y)|) / Fintype.card G

private theorem coeff_modulus (F : G → G → ℝ) (χ : G →* ℤˣ) (z : G) :
    coeff (modulus F) χ z = |coeff F χ z| := by
  classical
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [modulus, coeff, inv_mul_cancel_left, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [div_eq_iff hn, sum_comm]
  change ∑ ψ, ∑ x, sgnR (χ x) * (sgnR (ψ x) * |coeff F ψ z|) = _
  simp only [← mul_assoc, ← sum_mul, sign_orthogonal, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte]
  exact mul_comm _ _

private theorem flip_coeff {d : G} (hd : d * d = 1) (F : G → G → ℝ)
    (χ : G →* ℤˣ) (z : G) (b t : ℝ) :
    (∑ x, sgnR (χ x) * (b * F (x*d) (x*z) + t * F x (x*z*d))) =
      (sgnR (χ d) * b + t) * coeff F χ (z*d) := by
  simp only [mul_add, sum_add_distrib, add_mul, coeff]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.mulRight d) (fun x ↦ sgnR (χ x) * (b * F (x*d) (x*z))), mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.coe_mulRight, map_mul, sign_mul, mul_assoc x d d, hd, mul_one]
    rw [mul_right_comm x d z, mul_assoc x z d]
    ring
  · rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [mul_assoc x z d, mul_left_comm]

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

variable {M N M' N' : Matrix G G ℝ} {d : I → G} {b t b' t' : I → ℝ} {ψ : J → G →* ℤˣ}
  {A B A' B' : J → ℝ} {c c' : ℝ}

private theorem transform (hM : HasAction M d b ψ A c) (hN : HasAction N d t ψ B c')
    (hd : ∀ i, d i * d i = 1) (F : G → G → ℝ) (χ : G →* ℤˣ) (z : G) :
    coeff (two M N F) χ z =
      (c + c') * coeff F χ z +
        (∑ i, (sgnR (χ (d i)) * b i + t i) * coeff F χ (z * d i)) +
        ∑ j, (A j + sgnR (ψ j z) * B j) * coeff F (χ * ψ j) z := by
  have he (x : G) :
      two M N F x (x*z) = (c + c') * F x (x*z) +
        (∑ i, (b i * F (x*d i) (x*z) + t i * F x (x*z*d i))) +
        ∑ j, (A j * sgnR (ψ j x) + B j * sgnR (ψ j (x*z))) * F x (x*z) := by
    rw [two, hM, hN]
    simp only [add_mul, sum_add_distrib]
    ring
  rw [coeff]
  calc
    _ = (∑ x, sgnR (χ x) * ((c + c') * F x (x*z))) +
        (∑ x, ∑ i, sgnR (χ x) * ((b i * F (x*d i) (x*z) + t i * F x (x*z*d i)))) +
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
        exact flip_coeff (hd i) _ _ _ _ _
      · rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ bond_coeff F χ (ψ j) z (A j) (B j)

private theorem term_le {a b : ℝ} (hab : |a| ≤ b) (x y : ℝ) :
    x * (a * y) ≤ |x| * (b * |y|) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

private theorem coeff_bound
    (hM : HasAction M d b ψ A c) (hN : HasAction N d t ψ B c')
    (hM' : HasAction M' d b' ψ A' c) (hN' : HasAction N' d t' ψ B' c')
    (hd : ∀ i, d i * d i = 1)
    (hb : ∀ i (ε : ℤˣ), |sgnR ε * b i + t i| ≤ sgnR ε * b' i + t' i)
    (hj : ∀ j (ε : ℤˣ), |A j + sgnR ε * B j| ≤ A' j + sgnR ε * B' j)
    {F H : G → G → ℝ} (h : ∀ χ z, coeff H χ z = |coeff F χ z|)
    (χ : G →* ℤˣ) (z : G) :
    coeff F χ z * coeff (two M N F) χ z ≤
      coeff H χ z * coeff (two M' N' H) χ z := by
  rw [transform hM hN hd, transform hM' hN' hd]
  simp only [h, mul_add, mul_sum]
  refine add_le_add (add_le_add ?_ (sum_le_sum fun i _ ↦ ?_)) (sum_le_sum fun j _ ↦ ?_)
  · rw [mul_left_comm, mul_left_comm |coeff F χ z|, ← sq, ← sq, sq_abs]
  · exact term_le (hb i (χ (d i))) _ _
  · exact term_le (hj j (ψ j z)) _ _

omit [CommGroup G] in
private theorem sum_bound (M N : Matrix G G ℝ) {a b : ℝ}
    (H : G → G → ℝ) (hM : ∀ y, form M (fun x ↦ H x y) ≤ a * ∑ x, H x y ^ 2)
    (hN : ∀ g, form N g ≤ b * ∑ y, g y ^ 2) :
    ∑ x, ∑ y, H x y * two M N H x y ≤ (a + b) * ∑ x, ∑ y, H x y ^ 2 := by
  simp only [two, mul_add, sum_add_distrib, add_mul, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun x _ ↦ ?_)
  · rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun y _ ↦ ?_
    rw [← mul_sum]
    exact hM y
  · rw [← mul_sum]
    exact hN (H x)

private theorem form_bound (hs : Separates G)
    (hM : HasAction M d b ψ A c) (hN : HasAction N d t ψ B c')
    (hM' : HasAction M' d b' ψ A' c) (hN' : HasAction N' d t' ψ B' c')
    (hd : ∀ i, d i * d i = 1)
    (hb : ∀ i (ε : ℤˣ), |sgnR ε * b i + t i| ≤ sgnR ε * b' i + t' i)
    (hj : ∀ j (ε : ℤˣ), |A j + sgnR ε * B j| ≤ A' j + sgnR ε * B' j)
    {u v : ℝ} (F : G → G → ℝ)
    (hu : ∀ y, form M' (fun x ↦ modulus F x y) ≤ u * ∑ x, modulus F x y ^ 2)
    (hv : ∀ g, form N' g ≤ v * ∑ y, g y ^ 2) :
    ∑ x, ∑ y, F x y * ((M *ᵥ fun w ↦ F w y) x + (N *ᵥ F x) y) ≤
      (u + v) * ∑ x, ∑ y, F x y ^ 2 := by
  let H := modulus F
  have h : ∀ χ z, coeff H χ z = |coeff F χ z| := coeff_modulus F
  have hn : (0 : ℝ) < Fintype.card (G →* ℤˣ) := by positivity
  have he : ∑ x, ∑ y, H x y ^ 2 = ∑ x, ∑ y, F x y ^ 2 := by
    apply mul_left_cancel₀ hn.ne'
    simp only [sq, ← parseval hs, h]
    simp only [← sq, sq_abs]
  have hs' := sum_le_sum (s := univ) (fun z _ ↦ sum_le_sum (s := univ)
    (fun χ _ ↦ coeff_bound hM hN hM' hN' hd hb hj h χ z))
  rw [parseval hs, parseval hs] at hs'
  rw [← he]
  exact (le_of_mul_le_mul_left hs' hn).trans (sum_bound M' N' H hu hv)

private theorem positive_pair {a b : ℝ} (h : |a| ≤ b) (z : ℤˣ) :
    |sgnR z * a + b| ≤ sgnR z * a + b := by
  have := abs_le.mp h
  apply le_of_eq
  apply abs_of_nonneg
  rcases sgnR_eq z with he | he <;> rw [he] <;> linarith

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
  exact form_bound hs hM hN hM' hN' hd (fun i ↦ positive_pair (abs_of_nonneg (hb i)).le)
    hj F (fun _ ↦ hu _) hv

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

private theorem coeff_symmetry {f g : G → ℝ} {w : G} {ε η : ℝ}
    (hf : ∀ x, f (x * w) = ε * f x) (hg : ∀ y, g (y * w) = η * g y)
    (χ : G →* ℤˣ) (z : G) :
    sgnR (χ w) * |coeff (fun x y ↦ f x * g y) χ z| =
      ε * η * |coeff (fun x y ↦ f x * g y) χ z| := by
  let F (x y : G) := f x * g y
  have he : coeff F χ z = sgnR (χ w) * ε * η * coeff F χ z := by
    conv_lhs => rw [coeff, ← Equiv.sum_comp (Equiv.mulRight w)]
    rw [coeff, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.coe_mulRight, F, map_mul, sign_mul, mul_right_comm x w z, hf, hg]
    ring
  by_cases hz : coeff F χ z = 0
  · change sgnR (χ w) * |coeff F χ z| = ε * η * |coeff F χ z|
    simp [hz]
  congr 1
  have ht := mul_right_cancel₀ hz ((one_mul (coeff F χ z)).trans he)
  rcases sgnR_eq (χ w) with hs | hs <;> rw [hs] at ht ⊢ <;> linarith

private theorem modulus_symmetry {f g : G → ℝ} {w : G} {ε η : ℝ}
    (hf : ∀ x, f (x * w) = ε * f x) (hg : ∀ y, g (y * w) = η * g y) (hη : |η| = 1)
    (x y : G) :
    modulus (fun v z ↦ f v * g z) (x * w) y =
      ε * η * modulus (fun v z ↦ f v * g z) x y := by
  have hm (χ : G →* ℤˣ) :
      |coeff (fun v z ↦ f v * g z) χ ((x * w)⁻¹ * y)| =
        |coeff (fun v z ↦ f v * g z) χ (x⁻¹ * y)| := by
    have hc : coeff (fun v z ↦ f v * g z) χ (x⁻¹ * y) =
        η * coeff (fun v z ↦ f v * g z) χ ((x * w)⁻¹ * y) := by
      simp only [coeff, mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [show v * (x⁻¹ * y) = v * ((x * w)⁻¹ * y) * w by
        rw [mul_assoc v _ w, mul_right_comm _ y w, mul_inv, mul_assoc x⁻¹, inv_mul_cancel,
          mul_one], hg]
      ring
    rw [hc, abs_mul, hη, one_mul]
  rw [modulus, modulus, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [map_mul, sign_mul, hm, mul_assoc, coeff_symmetry hf hg]
  ring

/-- **Transfer of symmetry sectors.** If the coefficients in the transformed
basis are dominated by those of a second pair, the sum of two Rayleigh
quotients can be bounded with all the translation signs in the first
member of the second pair. The signs multiply because taking the modulus
retains the simultaneous translation character and removes the relative one. -/
theorem sector_transfer (hs : Separates G)
    (hM : HasAction M d b ψ A c) (hN : HasAction N d t ψ B c')
    (hM' : HasAction M' d b' ψ A' c) (hN' : HasAction N' d t' ψ B' c')
    (hd : ∀ i, d i * d i = 1)
    (hb : ∀ i (ε : ℤˣ), |sgnR ε * b i + t i| ≤ sgnR ε * b' i + t' i)
    (hj : ∀ j (ε : ℤˣ), |A j + sgnR ε * B j| ≤ A' j + sgnR ε * B' j)
    {K : Type*} (r : K → G) {ε η : K → ℝ} (hη : ∀ i, |η i| = 1)
    {f g : G → ℝ} (hf : ∀ i x, f (x * r i) = ε i * f x)
    (hg : ∀ i y, g (y * r i) = η i * g y)
    {u v : ℝ} (hu : ∀ a, (∀ i x, a (x * r i) = ε i * η i * a x) →
      form M' a ≤ u * ∑ x, a x ^ 2)
    (hv : ∀ a, form N' a ≤ v * ∑ y, a y ^ 2) :
    form M f * (∑ y, g y ^ 2) + (∑ x, f x ^ 2) * form N g ≤
      (u + v) * (∑ x, f x ^ 2) * ∑ y, g y ^ 2 := by
  have hm := form_bound hs hM hN hM' hN' hd hb hj (fun x y ↦ f x * g y)
    (fun y ↦ hu _ fun i x ↦ modulus_symmetry (hf i) (hg i) (hη i) x y) hv
  rw [form_tensor] at hm
  rw [mul_assoc, Fintype.sum_mul_sum]
  simpa only [mul_pow] using hm

/-- **Combining symmetry sectors.** Suppose each diagonal interaction in `M`
dominates in absolute value the corresponding one in `N`, and conversely for the flip coefficients.
Under translations `r i`, let `f` have signs `ε i` in `M` and `g` have signs `η i`
in `N`. Then one may bound the sum of their energies by placing the product
signs in `M` and leaving `N` unrestricted.

The case of trivial `ε` compares the cost of the same charge in two different
systems. The case `M = N` gives subadditivity of the cost of combining charges.
The convention here is minus the Hamiltonian. -/
theorem sector_le (hs : Separates G)
    (hM : HasAction M d b ψ A c) (hN : HasAction N d t ψ B c')
    (hd : ∀ i, d i * d i = 1) (hb : ∀ i, |b i| ≤ t i) (hj : ∀ j, |B j| ≤ A j)
    {K : Type*} (r : K → G) {ε η : K → ℝ} (hη : ∀ i, |η i| = 1)
    {f g : G → ℝ} (hf : ∀ i x, f (x * r i) = ε i * f x)
    (hg : ∀ i y, g (y * r i) = η i * g y)
    {u v : ℝ} (hu : ∀ a, (∀ i x, a (x * r i) = ε i * η i * a x) →
      form M a ≤ u * ∑ x, a x ^ 2)
    (hv : ∀ a, form N a ≤ v * ∑ y, a y ^ 2) :
    form M f * (∑ y, g y ^ 2) + (∑ x, f x ^ 2) * form N g ≤
      (u + v) * (∑ x, f x ^ 2) * ∑ y, g y ^ 2 := by
  refine sector_transfer hs hM hN hM hN hd (fun i ↦ positive_pair (hb i)) ?_ r hη hf hg hu hv
  intro j z
  rw [add_comm]
  exact positive_pair (hj j) z

end LGT.Ising.TwoCopies
