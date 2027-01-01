/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ReducedStaggered.QuaternionicPfaffian

/-!
# Reduced staggered fermions in the fundamental representation of `SU(2)`: one sign of the Pfaffian

One reduced staggered field `χ(x)` in the doublet of `SU(2)`, on a lattice of even extent. The
action is

  `S = ∑_{x,μ} r_μ(x) χ^T(x) 𝒰_μ(x) χ(x+μ) + m ∑_x ε(x) χ^a(x) χ^b(x) ε_{ab}`

with `𝒰_μ(x) = U_μ(x)` on even sites and `U_μ(x)*` on odd sites, and real coefficients `r_μ(x)`
and `m`. Two actions of the literature are of this form.

* S. Catterall and N. Butt, arXiv:1810.00853v1, `SU2.tex`: `r_μ(x) = ½ η_μ(x)`, with the site mass
  `O_S = m ∑ ε(x) ψ^a ψ^b ε_{ab}`, and with the one-link mass `O_L`, which adds `½ m₁ ξ_μ(x) ε(x)`
  to `r_μ(x)`. The source says (lines 180–184) that the structure of the spectrum "ensures that
  the Pfaffian is positive definite", with the footnote "An exception to this can occur if the
  fermion operator develops a purely real eigenvalue which is then unpaired. We have seen no sign
  of such eigenvalues in our simulations."
* S. Catterall, R. Galvez, J. Hubisz, D. Mehta and A. Veernala, arXiv:1112.1855v2,
  `4fermiPRD.tex`, `finalS-latt`: `r_μ(x) = η_μ(x) + G φ_μ(x) ε(x) ξ_μ(x)` and `m = 0`, for a real
  scalar field `φ_μ` (there an average over a hypercube) and real `G`. A footnote (line 367) says:
  "In practice we observe that the Pfaffian is in fact not only real but also always positive
  definite". The simulations of that source have four flavours and the weight `Pf²`, so they do not
  depend on this.

`LGT.ReducedStaggered.exists_pfaffian_doublet_eq`: for every link field in `SU(2)`, all real
`r_μ(x)` and `m`, the Pfaffian is a nonnegative multiple of a constant that depends only on the
lattice and the order of the variables. So there is no exception, and "positive" has to be read as
"not negative": the Pfaffian vanishes for example for `r = 0`, `m = 0`.
-/

open Matrix ComplexConjugate

noncomputable section

namespace LGT

namespace ReducedStaggered

variable {d L : ℕ} [NeZero L]

/-- The site parity `ε(x) = (-1)^{x_1 + … + x_d}`. -/
def siteParity (x : TorusSite d L) : ℤ :=
  (-1) ^ ∑ i, (x i).val

/-- The link field `𝒰_μ(x)`: `U` on even and `U*` on odd sites. Source:
arXiv:1810.00853v1, `eq:x`. -/
def reducedLink (U : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ) (x : TorusSite d L)
    (μ : Fin d) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if siteParity x = 1 then U x μ else (U x μ).map conj

/-- **The antisymmetric fermion matrix** of one reduced staggered doublet, `S = χ^T M χ`. -/
def doubletMatrix (r : TorusSite d L → Fin d → ℝ) (m : ℝ)
    (U : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (TorusSite d L × Fin 2) (TorusSite d L × Fin 2) ℂ :=
  of fun p q ↦ ∑ μ, (1 / 2 : ℂ) *
      ((if q.1 = shift p.1 μ then (r p.1 μ : ℂ) * reducedLink U p.1 μ p.2 q.2 else 0) -
        if p.1 = shift q.1 μ then (r q.1 μ : ℂ) * reducedLink U q.1 μ q.2 p.2 else 0) +
    if p.1 = q.1 then (m : ℂ) * siteParity p.1 * (Complex.I • SpinCover.pauli 1) p.2 q.2 else 0

omit [NeZero L] in
theorem siteParity_eq_or (x : TorusSite d L) : siteParity x = 1 ∨ siteParity x = -1 :=
  neg_one_pow_eq_or ℤ _

/-- On a lattice of even extent a step changes the parity. -/
theorem siteParity_shift (hL : Even L) (x : TorusSite d L) (μ : Fin d) :
    siteParity (shift x μ) = -siteParity x := by
  have h1 : ∀ a : ZMod L, ((-1 : ℤ)) ^ (a + 1).val = -(-1) ^ a.val := fun a ↦ by
    have h2 : (a + 1).val % 2 = (a.val + 1) % 2 := by
      have hL1 : 1 < L := by
        obtain ⟨k, hk⟩ := hL
        have := NeZero.ne L
        omega
      have : Fact (1 < L) := ⟨hL1⟩
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ hL.two_dvd]
    rw [neg_one_pow_eq_pow_mod_two, h2, ← neg_one_pow_eq_pow_mod_two, pow_succ]
    ring
  rw [siteParity, siteParity, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ), ← Finset.mul_prod_erase _ _
      (Finset.mem_univ μ), ← neg_mul]
  congr 1
  · rw [shift, Pi.add_apply, Pi.single_eq_same, h1]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [shift, Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

/-- The even sites. -/
abbrev EvenSite (d L : ℕ) : Type := {x : TorusSite d L // siteParity x = 1}

/-- The decomposition into even sites and their neighbours in a fixed direction. -/
def paritySplit (hL : Even L) (μ₀ : Fin d) : TorusSite d L ≃ EvenSite d L ⊕ EvenSite d L where
  toFun x := if h : siteParity x = 1 then .inl ⟨x, h⟩ else
    .inr ⟨x - Pi.single μ₀ 1, by
      have h1 := siteParity_shift hL (x - Pi.single μ₀ 1) μ₀
      rw [shift, sub_add_cancel, (siteParity_eq_or x).resolve_left h] at h1
      linarith⟩
  invFun := Sum.elim (fun x ↦ x.val) fun x ↦ shift x.val μ₀
  left_inv x := by
    by_cases h : siteParity x = 1 <;> simp [h, shift]
  right_inv p := by
    rcases p with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp [hx]
    · have h : siteParity (shift x μ₀) ≠ 1 := by
        rw [siteParity_shift hL, hx]
        norm_num
      change (if h : siteParity (shift x μ₀) = 1 then _ else _) = _
      rw [dite_eq_right h]
      simp [shift]

/-- The same with the colour index. -/
def doubletSplit (hL : Even L) (μ₀ : Fin d) :
    TorusSite d L × Fin 2 ≃ EvenSite d L × Fin 2 ⊕ EvenSite d L × Fin 2 :=
  ((paritySplit hL μ₀).prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)

/-- The block of the fermion matrix between even and odd sites. -/
def doubletBlock (μ₀ : Fin d) (r : TorusSite d L → Fin d → ℝ) (m : ℝ)
    (U : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (EvenSite d L × Fin 2) (EvenSite d L × Fin 2) ℂ :=
  of fun p q ↦ doubletMatrix r m U (p.1.val, p.2) (shift q.1.val μ₀, q.2)

omit [NeZero L] in
theorem doubletMatrix_transpose (r : TorusSite d L → Fin d → ℝ) (m : ℝ)
    (U : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ) :
    (doubletMatrix r m U)ᵀ = -doubletMatrix r m U := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [transpose_apply, Matrix.neg_apply, doubletMatrix, of_apply]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun μ _ ↦ by ring
  · by_cases h : x = y
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]

variable {r : TorusSite d L → Fin d → ℝ} {m : ℝ} {U : TorusSite d L → Fin d
    → Matrix (Fin 2) (Fin 2) ℂ}

theorem doubletMatrix_submatrix (hL : Even L) (μ₀ : Fin d) :
    doubletMatrix r m U = (fromBlocks ((m : ℂ) • siteEps (EvenSite d L)) (doubletBlock μ₀ r m U)
      (-(doubletBlock μ₀ r m U)ᵀ) (-((m : ℂ) • siteEps (EvenSite d L)))).submatrix
        (doubletSplit hL μ₀) (doubletSplit hL μ₀) := by
  have hstep : ∀ (x y : TorusSite d L) (μ : Fin d), siteParity x = siteParity y → x ≠ shift y μ :=
    fun x y μ h h' ↦ by
      have h1 := siteParity_shift hL y μ
      rw [← h', h] at h1
      rcases siteParity_eq_or y with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  have hinj : ∀ x y : TorusSite d L, shift x μ₀ = shift y μ₀ ↔ x = y := fun x y ↦ by
    simp [shift]
  have h1 : (doubletMatrix r m U).submatrix (doubletSplit hL μ₀).symm (doubletSplit hL μ₀).symm =
      fromBlocks ((m : ℂ) • siteEps (EvenSite d L)) (doubletBlock μ₀ r m U)
      (-(doubletBlock μ₀ r m U)ᵀ) (-((m : ℂ) • siteEps (EvenSite d L))) := by
    ext p q
    rcases p with ⟨⟨x, hx⟩, a⟩ | ⟨⟨x, hx⟩, a⟩ <;> rcases q with ⟨⟨y, hy⟩, b⟩ | ⟨⟨y, hy⟩, b⟩
    · change doubletMatrix r m U (x, a) (y, b) = _
      simp only [doubletMatrix, of_apply, hstep y x _ (hy.trans hx.symm),
        hstep x y _ (hx.trans hy.symm), ite_false, sub_zero, mul_zero, Finset.sum_const_zero,
        zero_add, hx]
      by_cases h : x = y <;>
        simp [siteEps, siteTwo, kroneckerMap_apply, h]
    · rfl
    · exact congrFun (congrFun (doubletMatrix_transpose r m U) (y, b)) (shift x μ₀, a)
    · have hx' : siteParity (shift x μ₀) = -1 := by rw [siteParity_shift hL, hx]
      have hy' : siteParity (shift y μ₀) = -1 := by rw [siteParity_shift hL, hy]
      change doubletMatrix r m U (shift x μ₀, a) (shift y μ₀, b) = _
      simp only [doubletMatrix, of_apply, hstep _ _ _ (hy'.trans hx'.symm),
        hstep _ _ _ (hx'.trans hy'.symm), ite_false, sub_zero, mul_zero, Finset.sum_const_zero,
        zero_add, hx', hinj]
      by_cases h : x = y <;>
        simp [siteEps, siteTwo, kroneckerMap_apply, h]
  rw [← h1, submatrix_submatrix]
  simp

/-- The block between even and odd sites has quaternion entries. -/
theorem quatConj_doubletBlock (hL : Even L) (μ₀ : Fin d) (hU : ∀ x μ, IsQuaternion (U x μ)) :
    quatConj (EvenSite d L) (doubletBlock μ₀ r m U) = doubletBlock μ₀ r m U := by
  have key : ∀ x y : EvenSite d L,
      IsQuaternion (of fun a b ↦ doubletBlock μ₀ r m U (x, a) (y, b)) := fun x y ↦ by
    have hy : siteParity (shift y.val μ₀) = -1 := by rw [siteParity_shift hL, y.property]
    have hne : x.val ≠ shift y.val μ₀ := fun h ↦ by
      have := x.property
      rw [h, hy] at this
      norm_num at this
    have h1 : (of fun a b ↦ doubletBlock μ₀ r m U (x, a) (y, b)) =
        ∑ μ, (1 / 2 : ℂ) • ((if shift y.val μ₀ = shift x.val μ then
          (r x.val μ : ℂ) • U x.val μ else 0) -
            if x.val = shift (shift y.val μ₀) μ then
              (r (shift y.val μ₀) μ : ℂ) • (U (shift y.val μ₀) μ)ᴴ else 0) := by
      ext a b
      rw [Matrix.sum_apply]
      simp only [of_apply, doubletBlock, doubletMatrix, hne, ite_false, add_zero]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have e1 : reducedLink U x.val μ = U x.val μ := by
        rw [reducedLink, ite_eq_left x.property]
      have e2 : reducedLink U (shift y.val μ₀) μ = (U (shift y.val μ₀) μ).map conj := by
        rw [reducedLink, hy, ite_eq_right (by norm_num)]
      rw [e1, e2]
      split_ifs <;> simp
    rw [h1]
    refine isQuaternion_sum _ fun μ _ ↦ IsQuaternion.smul (IsQuaternion.sub ?_ ?_) (by
      rw [map_div₀, map_one, Complex.conj_ofNat])
    · split_ifs
      · exact (hU _ μ).smul (Complex.conj_ofReal _)
      · exact isQuaternion_zero
    · split_ifs
      · exact (hU _ μ).conjTranspose.smul (Complex.conj_ofReal _)
      · exact isQuaternion_zero
  have h2 : (doubletBlock μ₀ r m U).map conj =
      siteTwo _ * doubletBlock μ₀ r m U * siteTwo _ := by
    ext ⟨x, a⟩ ⟨y, b⟩
    rw [siteTwo_conj_apply]
    exact congrFun (congrFun (key x y) a) b
  rw [quatConj_apply, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, siteTwo_mul_self,
    Matrix.one_mul, Matrix.mul_assoc, siteTwo_mul_self, Matrix.mul_one]

/-- **The Pfaffian of one reduced staggered doublet of `SU(2)` has one sign.** On every lattice
`(ℤ/L)^d` with `L` even and `d ≥ 1`, and for every order `l` of the variables, there is a constant
`c ≠ 0` such that for all link fields `U` in `SU(2)`, all real hopping coefficients `r_μ(x)` and
all real masses `m` the Pfaffian is `c · s` with `s ≥ 0`. This covers arXiv:1810.00853v1 with both
mass terms, and arXiv:1112.1855v2 with a real scalar field; the boundary condition is
part of `r`. -/
theorem exists_pfaffian_doublet_eq (hL : Even L) (μ₀ : Fin d) {l : List (TorusSite d L × Fin 2)}
    (hn : l.Nodup) (hall : ∀ i, i ∈ l) : ∃ c : ℂ, c ≠ 0 ∧
      ∀ (r : TorusSite d L → Fin d → ℝ) (m : ℝ) (U : TorusSite d L → Fin d
          → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ x μ, U x μ ∈ specialUnitaryGroup (Fin 2) ℂ) →
          ∃ s : ℝ, 0 ≤ s ∧ pfaffianList (doubletMatrix r m U) l = c * s := by
  obtain ⟨c, hc, h⟩ := exists_pfaffian_massive_eq (doubletSplit hL μ₀) hn hall
  refine ⟨c, hc, fun r m U hU ↦ ?_⟩
  rw [doubletMatrix_submatrix hL μ₀]
  exact h m _ (quatConj_doubletBlock hL μ₀ fun x μ ↦ isQuaternion_of_mem (hU x μ))

end ReducedStaggered

end LGT

end
