/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.DifferenceSigns
import LGTLean.Net.InversePositive.NextLevel

/-!
# A local test for a simple second level of a product

Normalize the two blocks on the positive ground ray and its image.
The mixed inequalities give irreducible Z-matrices on both quotient
chains. They can therefore be used without computing the ground vector
or testing minors of growing size.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- Sign and root conditions on the two factors. -/
structure Pair (A B : Matrix (Fin n) (Fin n) ℝ) : Prop where
  left : FiveZ A
  right : FiveZ B
  left_pos : PositiveRoots A
  right_pos : PositiveRoots B

theorem Pair.bottom [Nonempty (Fin n)] (h : Pair A B) (pf : PerronFor (Fin n)) :
    ∃ l v, IsBottom (A * B) l v :=
  h.left.connected.product h.right.connected h.left_pos h.right_pos pf

theorem Pair.middle [Nonempty (Fin n)] (h : Pair A B) (pf : PerronFor (Fin n))
    {l : ℝ} {v : Fin n → ℝ} (hg : IsBottom (A * B) l v) : ∀ i, 0 < (B *ᵥ v) i := by
  have hn : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    exact fun e ↦ (hg.strict i).ne' (congrFun e i)
  have he : B *ᵥ v = l • (A⁻¹ *ᵥ v) := by
    rw [← mulVec_smul, ← hg.eigen, ← mulVec_mulVec, mulVec_mulVec,
      nonsing_inv_mul _ h.left_pos.unit, one_mulVec]
  intro i
  rw [he, Pi.smul_apply, smul_eq_mul]
  exact mul_pos hg.pos (mulVec_pos (h.left.connected.inv_pos h.left_pos pf)
    (fun j ↦ (hg.strict j).le) hn i)

theorem normalize_mul (A B : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) (v w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) :
    normalize (A * B) l v v = normalize A l v w * normalize B 1 w v := by
  ext i j
  simp only [normalize, Matrix.of_apply, Matrix.mul_apply, div_eq_mul_inv, sum_mul, one_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := (hw k).ne'
  field_simp

section Reduction

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}
variable {l : ℝ} {v : Fin (n + 1) → ℝ}

/-- The pair in which each factor has row sums one. -/
theorem Pair.deflate (h : Pair A B) (pf : PerronFor (Fin (n + 1)))
    (hg : IsBottom (A * B) l v) (h₁ : Cross A B) (h₂ : Cross B A) :
    let U := normalize A l v (B *ᵥ v)
    let V := normalize B 1 (B *ᵥ v) v
    Pair (derivative U) (derivative V) ∧
      Deflation (A * B) l v (derivative U * derivative V) := by
  intro U V
  have hw := h.middle pf hg
  have hu : U *ᵥ 1 = 1 :=
    normalize_one ((mulVec_mulVec _ _ _).trans hg.eigen) hg.pos hg.strict
  have hv : V *ᵥ 1 = 1 := normalize_one (one_smul ℝ _).symm one_pos hw
  have hU : FiveZ U := h.left.normalize hg.pos hg.strict hw
  have hV : FiveZ V := h.right.normalize one_pos hw hg.strict
  refine ⟨⟨(h₂.normalize one_pos hg.pos hw hg.strict).derivative hV hU hv hu,
    (h₁.normalize hg.pos one_pos hg.strict hw).derivative hU hV hu hv,
    hU.connected.derivative_roots hu, hV.connected.derivative_roots hv⟩, hg, ?_, ?_⟩
  · rw [normalize_mul A B l v _ hw, derivative_mul hu]
  · intro z hz he
    apply hU.connected.no_resonance hV.connected hu hv hz (r := 1) _ rfl
    rw [derivative_mul hu, one_smul, he]

/-- The first two real positive levels are simple. -/
theorem Pair.second [Nonempty (Fin n)] (h : Pair A B) (pf : PerronFor (Fin (n + 1)))
    (pf' : PerronFor (Fin n)) (hg : IsBottom (A * B) l v)
    (h₁ : Cross A B) (h₂ : Cross B A) :
    ∃ r x, IsNext (A * B) l r x ∧ StrictMono (x / v) := by
  obtain ⟨h', hd⟩ := h.deflate pf hg h₁ h₂
  obtain ⟨r, y, hy⟩ := h'.bottom pf'
  obtain ⟨x, _, hx⟩ := hd.second hy
  exact ⟨r * l, x, hx⟩

end Reduction

end ManyBody.InversePositive

end
