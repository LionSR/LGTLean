/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonColumnSum
import LGTLean.Models.SU2Lattice.Untruncated
import LGTLean.Realization.RepresentationBasisSpinNetwork
import LGTLean.Realization.SU2ClebschGordan
import QICLean.ManyBody.Sites.Support

/-!
# Column sums of the `SU(2)` link variable and of the plaquette, uniform in the cutoff

In the orthonormal representation basis `|j m n⟩` of the link space
(`LGT.SU2Irreps.linkBasis`) the link variable of `SU(2)` is given by Clebsch–Gordan coefficients:
`U_{ab} |J i l⟩` is a combination of at most one vector of spin `J + ½` and one of spin `J - ½`.
This file proves:

* the matrix entries (`LGT.SU2Irreps.repr_normCoupling_U`), that every column has at most two
  nonzero entries (`LGT.SU2Irreps.card_support_repr_normCoupling_U_le`), and that **the absolute
  sum of every column is at most `5/4`**, for all spins
  (`LGT.SU2Irreps.isColumnBounded_normCoupling_U`), and the same for the reverse link variable;
* the same bound for the link variable truncated at `j ≤ N/2`, for every cutoff `N`
  (`LGT.SU2Lattice.Untruncated.isColumnBounded_truncatedCoupling_U`);
* hence the Wilson loop of a closed path with `k ≥ 1` links has column sums at most `(5/2)^k` in
  the product basis, in particular **`625/16 < 40` for a plaquette**, independently of the lattice,
  of the matter and of the cutoff
  (`LGT.SU2Lattice.Untruncated.isColumnBounded_wilsonLoop_normCoupling`,
  `LGT.SU2Lattice.Untruncated.isColumnBounded_wilsonLoop_truncatedCoupling`);
* for the truncated pure theory, the matrix of the Wilson loop on the finitely many configurations
  with `j_e ≤ N/2` (`LGT.SU2Lattice.Untruncated.truncatedLoop`): it represents the loop, it is
  supported on the links of the path, and its column sums are at most `(5/2)^k`.

The last item is the form of the magnetic term used for a gap uniform in the volume and in the
cutoff.

Sources: the link variable in the representation basis is arXiv:1503.02312v2, `USum`,
lines 2235–2244, and arXiv:1409.3085v2, Proposition 3, lines 458–483. The bounds are ours.

## Main definitions

* `LGT.SU2Lattice.Untruncated.truncatedLoop` — the matrix of a Wilson loop on the truncated
  configurations.
-/

open Matrix ManyBody TauCeti.SU2
open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ} (C : Coupling D Dj)
  (S : ι → ι → Prop) [∀ J K, Decidable (S J K)] (c : ι → ι → ℂ)

/-- A restricted link variable has the blocks of the link variable between the allowed pairs of
representations, weighted. -/
theorem restrict_U_single_apply (m m' : n) (J : ι) (X : Matrix (d J) (d J) ℂ) (K : ι) :
    (C.restrict S c).U m m' (DFinsupp.single J X) K =
      if S J K then c J K • C.U m m' (DFinsupp.single J X) K else 0 := by
  rw [Coupling.U, Coupling.U, blockOp_single_apply, blockOp_single_apply]
  by_cases hK : K ∈ C.nbr J
  · rw [ite_eq_left (show K ∈ (C.restrict S c).nbr J from hK), ite_eq_left hK]
    simp only [Coupling.restrict]
    split_ifs <;> simp
  · rw [ite_eq_right (show K ∉ (C.restrict S c).nbr J from hK), ite_eq_right hK,
      smul_zero, ite_self]

theorem restrict_Urev_single_apply (m m' : n) (J : ι) (X : Matrix (d J) (d J) ℂ) (K : ι) :
    (C.restrict S c).Urev m m' (DFinsupp.single J X) K =
      if S J K then c J K • C.Urev m m' (DFinsupp.single J X) K else 0 := by
  rw [Coupling.Urev, Coupling.Urev, blockOp_single_apply, blockOp_single_apply]
  by_cases hK : K ∈ C.nbr J
  · rw [ite_eq_left (show K ∈ (C.restrict S c).nbr J from hK), ite_eq_left hK]
    simp only [Coupling.restrict]
    split_ifs <;> simp
  · rw [ite_eq_right (show K ∉ (C.restrict S c).nbr J from hK), ite_eq_right hK,
      smul_zero, ite_self]

end RepBasis

namespace SU2Irreps

/-! ### The column sums of the Clebsch–Gordan coefficients -/

/-- `J + 1` times the square of the coefficient of `|J a⟩ ⊗ |½ m⟩` on spin `J + ½`: the number
`J + 1 - a` for `m = 0` and `a + 1` for `m = 1`. -/
def cgWeight (J a : ℕ) (m : Fin 2) : ℕ :=
  if m = 0 then J + 1 - a else a + 1

theorem one_le_cgWeight {J a : ℕ} (ha : a ≤ J) (m : Fin 2) : 1 ≤ cgWeight J a m := by
  unfold cgWeight
  split_ifs <;> omega

theorem cgWeight_le {J a : ℕ} (ha : a ≤ J) (m : Fin 2) : cgWeight J a m ≤ J + 1 := by
  unfold cgWeight
  split_ifs <;> omega

/-- The coefficients `(J a; ½ m | K b)` for `K = J + 1` have the absolute sum `√(x/(J+1))` over
`b`, with `x = LGT.SU2Irreps.cgWeight J a m`. -/
theorem sum_abs_clebschGordan_succ_le {J a : ℕ} (ha : a ≤ J) (m : Fin 2) :
    ∑ b : Fin (J + 1 + 1), |clebschGordan J 1 (J + 1) a m b| ≤
      √((cgWeight J a m : ℝ) / (J + 1)) := by
  obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
  · rw [Finset.sum_eq_single ⟨a, by omega⟩]
    · rw [Fin.val_zero, clebschGordan_one_zero ha, ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (by omega), add_zero, abs_of_nonneg (Real.sqrt_nonneg _), cgWeight,
        ite_eq_left rfl]
    · intro b _ hb
      have hb' : (b : ℕ) ≠ a := fun h ↦ hb (Fin.ext h)
      rw [Fin.val_zero, clebschGordan_one_zero ha]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    · simp
  · rw [Finset.sum_eq_single ⟨a + 1, by omega⟩]
    · rw [Fin.val_one, clebschGordan_one_one ha, ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (by omega), sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), cgWeight,
        ite_eq_right (by decide)]
    · intro b _ hb
      have hb' : (b : ℕ) ≠ a + 1 := fun h ↦ hb (Fin.ext h)
      rw [Fin.val_one, clebschGordan_one_one ha]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    · simp

/-- The coefficients `(J a; ½ m | K b)` for `J = K + 1` have absolute sum at most `√(x'/(J+1))`
over `b`, with `x' = J + 1 - x` and `x = LGT.SU2Irreps.cgWeight J a m`. -/
theorem sum_abs_clebschGordan_pred_le {K a : ℕ} (ha : a ≤ K + 1) (m : Fin 2) :
    ∑ b : Fin (K + 1), |clebschGordan (K + 1) 1 K a m b| ≤
      √(((K + 2 : ℝ) - cgWeight (K + 1) a m) / (K + 2)) := by
  have hcast : ((K + 1 : ℕ) : ℝ) + 1 = K + 2 := by push_cast; ring
  obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
  · have hw : (K + 2 : ℝ) - cgWeight (K + 1) a 0 = a := by
      rw [cgWeight, ite_eq_left rfl, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hw]
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · refine (Finset.sum_eq_zero fun b _ ↦ ?_).trans_le (Real.sqrt_nonneg _)
      rw [Fin.val_zero, clebschGordan_one_zero ha, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      simp
    · rw [Finset.sum_eq_single ⟨a - 1, by omega⟩]
      · rw [Fin.val_zero, clebschGordan_one_zero ha, ite_eq_right (by omega),
          ite_eq_left ⟨rfl, by simp only; omega⟩, hcast, zero_add,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      · intro b _ hb
        have hb' : a ≠ b + 1 := fun h ↦ hb (Fin.ext (by simp only; omega))
        rw [Fin.val_zero, clebschGordan_one_zero ha]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      · simp
  · have hw : (K + 2 : ℝ) - cgWeight (K + 1) a 1 = ((K + 1 - a : ℕ) : ℝ) := by
      rw [cgWeight, ite_eq_right (by decide), Nat.cast_sub ha]
      push_cast
      ring
    rw [hw]
    rcases Nat.lt_or_ge a (K + 1) with h0 | h0
    · rw [Finset.sum_eq_single ⟨a, h0⟩]
      · rw [Fin.val_one, clebschGordan_one_one ha, ite_eq_right (by omega),
          ite_eq_left ⟨rfl, rfl⟩, hcast, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      · intro b _ hb
        have hb' : (b : ℕ) ≠ a := fun h ↦ hb (Fin.ext h)
        rw [Fin.val_one, clebschGordan_one_one ha]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      · simp
    · refine (Finset.sum_eq_zero fun b _ ↦ ?_).trans_le (Real.sqrt_nonneg _)
      have hb' : (b : ℕ) ≠ a := by omega
      rw [Fin.val_one, clebschGordan_one_one ha]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp

private theorem mul_sqrt_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : √x * √y ≤ (x + y) / 2 := by
  nlinarith [sq_nonneg (√x - √y), Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The transition to spin `J + ½`: with `s = x/(J+1)` and `t = y/(J+1)`,
`√((J+1)/(J+2)) √s √t ≤ (s + t)/2`. -/
theorem up_le {J a a' : ℕ} (m m' : Fin 2) :
    √(((J : ℝ) + 1) / (((J + 1 : ℕ) : ℝ) + 1)) * √((cgWeight J a m : ℝ) / (J + 1)) *
        √((cgWeight J a' m' : ℝ) / (J + 1)) ≤
      ((cgWeight J a m : ℝ) / (J + 1) + (cgWeight J a' m' : ℝ) / (J + 1)) / 2 := by
  refine le_trans ?_ (mul_sqrt_le _ _ (by positivity) (by positivity))
  rw [mul_assoc]
  refine mul_le_of_le_one_left (by positivity) (Real.sqrt_le_one.mpr ?_)
  rw [div_le_one (by positivity)]
  push_cast
  linarith

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-! ### The matrix of the link variable -/

theorem linkBasis_repr_apply (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) (K : ℕ)
    (k : Fin (K + 1) × Fin (K + 1)) :
    linkBasis.repr Ψ ⟨K, k⟩ = toOrthonormal K K (Ψ K) k.1 k.2 := by
  rw [← blockBasis_repr_apply]
  simp [linkBasis, DFinsupp.basis]

theorem toOrthonormal_blockBasis (J : ℕ) (i l M M' : Fin (J + 1)) :
    toOrthonormal J J (blockBasis J (i, l)) M M' = if i = M ∧ l = M' then 1 else 0 := by
  have h := blockBasis_repr_apply J (blockBasis J (i, l)) (M, M')
  rw [Module.Basis.repr_self, Finsupp.single_apply] at h
  rw [← h]
  simp only [Prod.mk.injEq, eq_comm]

/-- **The matrix of the link variable in the orthonormal representation basis**:
`⟨K p q| U_{mm'} |J i l⟩ = √((J+1)/(K+1)) (J i; ½ m | K p) (J l; ½ m' | K q)`. Source:
arXiv:1503.02312v2, `USum`, lines 2235–2244. -/
theorem repr_normCoupling_U (m m' : Fin 2) (J K : ℕ) (i l : Fin (J + 1)) (p q : Fin (K + 1)) :
    linkBasis.repr ((normCoupling D hD).U m m' (linkBasis ⟨J, (i, l)⟩)) ⟨K, (p, q)⟩ =
      ((√(((J : ℝ) + 1) / ((K : ℝ) + 1)) * clebschGordan J 1 K i m p *
        clebschGordan J 1 K l m' q : ℝ) : ℂ) := by
  rw [linkBasis_repr_apply, linkBasis, dfinsuppBasis_apply, toOrthonormal_normCoupling_U_single]
  simp only [toOrthonormal_blockBasis]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single l]
  · simp
  · intro M _ hM
    simp [hM.symm]
  · simp
  · intro M _ hM
    simp [hM.symm]
  · simp

/-- **Every column of the link variable has at most two nonzero entries**: one on spin `J + ½` and
one on spin `J - ½`. -/
theorem card_support_repr_normCoupling_U_le (m m' : Fin 2)
    (k : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    (linkBasis.repr ((normCoupling D hD).U m m' (linkBasis k))).support.card ≤ 2 := by
  obtain ⟨J, i, l⟩ := k
  -- an entry on `|K p q⟩` determines `p` and `q` from `K`, and `K` is `J + 1` or `J - 1`
  have key : ∀ (m : Fin 2) (i : Fin (J + 1)) (K : ℕ) (p : Fin (K + 1)),
      clebschGordan J 1 K i m p ≠ 0 →
        (K = J + 1 ∧ (p : ℕ) = i + m) ∨ (J = K + 1 ∧ (p : ℕ) + 1 = i + m) := by
    intro m i K p h
    have hi : (i : ℕ) ≤ J := by omega
    obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    · rw [Fin.val_zero, clebschGordan_one_zero hi] at h
      by_contra! hc
      simp only [Fin.val_zero, add_zero] at hc
      rw [ite_eq_right fun h ↦ hc.1 h.1 h.2, ite_eq_right fun h ↦ hc.2 h.1 h.2.symm] at h
      simp at h
    · rw [Fin.val_one, clebschGordan_one_one hi] at h
      by_contra! hc
      simp only [Fin.val_one] at hc
      rw [ite_eq_right fun h ↦ hc.1 h.1 h.2, ite_eq_right fun h ↦ hc.2 h.1 (by omega)] at h
      simp at h
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool))
    (fun k ↦ decide (k.1 = J + 1)) (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq rfl
  rintro ⟨K, p, q⟩ h ⟨K', p', q'⟩ h' hK
  rw [Finset.mem_coe, Finsupp.mem_support_iff, repr_normCoupling_U] at h h'
  simp only [ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at h h'
  have h1 := key m i K p h.1.2
  have h2 := key m' l K q h.2
  have h1' := key m i K' p' h'.1.2
  have h2' := key m' l K' q' h'.2
  simp only [decide_eq_decide] at hK
  obtain rfl : K = K' := by omega
  obtain rfl : p = p' := Fin.ext (by omega)
  obtain rfl : q = q' := Fin.ext (by omega)
  rfl

/-- The absolute sum of the entries of a column on the block `K`. -/
theorem sum_norm_repr_block (m m' : Fin 2) (J K : ℕ) (i l : Fin (J + 1)) :
    ∑ r : Fin (K + 1) × Fin (K + 1),
        ‖linkBasis.repr ((normCoupling D hD).U m m' (linkBasis ⟨J, (i, l)⟩)) ⟨K, r⟩‖ =
      √(((J : ℝ) + 1) / ((K : ℝ) + 1)) * (∑ p : Fin (K + 1), |clebschGordan J 1 K i m p|) *
        ∑ q : Fin (K + 1), |clebschGordan J 1 K l m' q| := by
  rw [Fintype.sum_prod_type, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [repr_normCoupling_U, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]

/-- **The column sums of the `SU(2)` link variable are at most `5/4`**, in the orthonormal
representation basis and for all spins. The two entries of a column are `√(xy/((J+1)(J+2)))` and
`√(x'y'/(J(J+1)))` with `x + x' = y + y' = J + 1`. -/
theorem isColumnBounded_normCoupling_U (m m' : Fin 2) :
    IsColumnBounded linkBasis ((normCoupling D hD).U m m') (5 / 4) := by
  refine .of_basis fun ⟨J, i, l⟩ ↦ ?_
  have hi : (i : ℕ) ≤ J := by omega
  have hl : (l : ℕ) ≤ J := by omega
  have hs : (linkBasis.repr ((normCoupling D hD).U m m' (linkBasis ⟨J, (i, l)⟩))).support ⊆
      ((Finset.range (J + 2)).filter fun K ↦ K = J + 1 ∨ J = K + 1).sigma
        fun K ↦ (Finset.univ : Finset (Fin (K + 1) × Fin (K + 1))) := by
    rintro ⟨K, p, q⟩ h
    rw [Finsupp.mem_support_iff, repr_normCoupling_U] at h
    have hK : K = J + 1 ∨ J = K + 1 := by
      by_contra hK
      rw [clebschGordan_eq_zero_of_not_isTriad (by rwa [isTriad_one_iff])] at h
      simp at h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, and_true]
    exact ⟨by omega, hK⟩
  rw [coeffNorm_eq_sum _ hs, Finset.sum_sigma]
  simp only [sum_norm_repr_block]
  -- the transition to spin `J + ½`
  have hup : √(((J : ℝ) + 1) / (((J + 1 : ℕ) : ℝ) + 1)) *
      (∑ p : Fin (J + 1 + 1), |clebschGordan J 1 (J + 1) i m p|) *
        ∑ q : Fin (J + 1 + 1), |clebschGordan J 1 (J + 1) l m' q| ≤
        ((cgWeight J i m : ℝ) / (J + 1) + (cgWeight J l m' : ℝ) / (J + 1)) / 2 := by
    refine le_trans ?_ (up_le (J := J) (a := i) (a' := l) m m')
    gcongr
    · exact sum_abs_clebschGordan_succ_le hi m
    · exact sum_abs_clebschGordan_succ_le hl m'
  have hx := cgWeight_le hi m
  have hy := cgWeight_le hl m'
  have hy1 := one_le_cgWeight hl m'
  rcases J with _ | J
  · -- spin zero has only the transition to spin one half
    rw [show (Finset.range (0 + 2)).filter (fun K ↦ K = 0 + 1 ∨ 0 = K + 1) = {0 + 1} by decide,
      Finset.sum_singleton]
    refine hup.trans ?_
    have h1 : (cgWeight 0 i m : ℝ) ≤ 1 := by exact_mod_cast hx
    have h2 : (cgWeight 0 l m' : ℝ) ≤ 1 := by exact_mod_cast hy
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  · rw [show (Finset.range (J + 1 + 2)).filter (fun K ↦ K = J + 1 + 1 ∨ J + 1 = K + 1) =
        {J + 1 + 1, J} by ext K; simp only [Finset.mem_filter, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton]; omega,
      Finset.sum_pair (by omega)]
    set x : ℝ := (cgWeight (J + 1) i m : ℝ) with hxdef
    set y : ℝ := (cgWeight (J + 1) l m' : ℝ) with hydef
    have hx' : x ≤ J + 2 := by rw [hxdef]; exact_mod_cast hx
    have hy' : y ≤ J + 2 := by rw [hydef]; exact_mod_cast hy
    have hy1' : 1 ≤ y := by rw [hydef]; exact_mod_cast hy1
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hcast : ((J + 1 : ℕ) : ℝ) + 1 = J + 2 := by push_cast; ring
    rw [hcast] at hup ⊢
    -- the transition to spin `J - ½`
    have hdown : √(((J : ℝ) + 2) / ((J : ℝ) + 1)) *
        (∑ p : Fin (J + 1), |clebschGordan (J + 1) 1 J i m p|) *
          ∑ q : Fin (J + 1), |clebschGordan (J + 1) 1 J l m' q| ≤
          ((J + 2 - x) / (J + 2) + (J + 2 - y) / (J + 1)) / 2 := by
      have h1 : 0 ≤ (J + 2 - x) / (J + 2) := div_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (J + 2 - y) / (J + 1) := div_nonneg (by linarith) (by linarith)
      refine le_trans ?_ (mul_sqrt_le _ _ h1 h2)
      calc _ ≤ √(((J : ℝ) + 2) / ((J : ℝ) + 1)) * √((J + 2 - x) / (J + 2)) *
              √((J + 2 - y) / (J + 2)) := by
            gcongr
            · exact sum_abs_clebschGordan_pred_le hi m
            · exact sum_abs_clebschGordan_pred_le hl m'
        _ = √((J + 2 - x) / (J + 2)) * √((J + 2 - y) / (J + 1)) := by
            rw [mul_right_comm, ← Real.sqrt_mul (by positivity), mul_comm]
            congr 2
            field_simp
    refine (add_le_add hup hdown).trans ?_
    have h3 : (J + 2 - y) / (J + 1) ≤ (J + 2 - y) / (J + 2) + 1 / 2 := by
      rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : x / (J + 2) + (J + 2 - x) / (J + 2) = 1 := by field_simp; ring
    have h5 : y / (J + 2) + (J + 2 - y) / (J + 2) = 1 := by field_simp; ring
    linarith

/-- **The column sums of the reverse link variable are at most `5/4`**: its entries are, up to a
sign, entries of the link variable. -/
theorem isColumnBounded_normCoupling_Urev (m m' : Fin 2) :
    IsColumnBounded linkBasis ((normCoupling D hD).Urev m m') (5 / 4) := by
  rw [normCoupling_Urev]
  refine (IsColumnBounded.sum _ fun j _ ↦ IsColumnBounded.sum _ fun l _ ↦
    (isColumnBounded_normCoupling_U hD j l).smul _).mono (le_of_eq ?_)
  fin_cases m <;> fin_cases m' <;>
    simp [Fin.sum_univ_two, eps_apply_zero_zero, eps_apply_zero_one, eps_apply_one_zero,
      eps_apply_one_one]

end SU2Irreps

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)

/-! ### The truncated link variable -/

/-- A vector with smaller coefficients has the smaller coefficient norm. -/
private theorem coeffNorm_le_of_norm_le {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {x y : M} (h : ∀ k, ‖b.repr x k‖ ≤ ‖b.repr y k‖) :
    coeffNorm b x ≤ coeffNorm b y := by
  rw [coeffNorm_eq_sum b subset_rfl]
  exact (Finset.sum_le_sum fun k _ ↦ h k).trans (sum_norm_repr_le b y _)

/-- The truncated link variable has the entries of the link variable between spins `≤ N/2`, and
zero otherwise. -/
theorem repr_truncatedCoupling_U (N : ℕ) (m m' : Fin 2)
    (k r : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    linkBasis.repr ((truncatedCoupling D hD N).U m m' (linkBasis k)) r =
      if k.1 ≤ N ∧ r.1 ≤ N then linkBasis.repr ((normCoupling D hD).U m m' (linkBasis k)) r
      else 0 := by
  obtain ⟨K, r⟩ := r
  rw [linkBasis_repr_apply, linkBasis_repr_apply, linkBasis_apply, truncatedCoupling,
    RepBasis.restrict_U_single_apply]
  split_ifs
  · rw [one_smul]
  · rw [toOrthonormal_zero, Matrix.zero_apply]

theorem repr_truncatedCoupling_Urev (N : ℕ) (m m' : Fin 2)
    (k r : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    linkBasis.repr ((truncatedCoupling D hD N).Urev m m' (linkBasis k)) r =
      if k.1 ≤ N ∧ r.1 ≤ N then linkBasis.repr ((normCoupling D hD).Urev m m' (linkBasis k)) r
      else 0 := by
  obtain ⟨K, r⟩ := r
  rw [linkBasis_repr_apply, linkBasis_repr_apply, linkBasis_apply, truncatedCoupling,
    RepBasis.restrict_Urev_single_apply]
  split_ifs
  · rw [one_smul]
  · rw [toOrthonormal_zero, Matrix.zero_apply]

/-- **The column sums of the truncated `SU(2)` link variable are at most `5/4`**, for every
cutoff. -/
theorem isColumnBounded_truncatedCoupling_U (N : ℕ) (m m' : Fin 2) :
    IsColumnBounded linkBasis ((truncatedCoupling D hD N).U m m') (5 / 4) :=
  .of_basis fun k ↦ (coeffNorm_le_of_norm_le fun r ↦ by
    rw [repr_truncatedCoupling_U]
    split_ifs <;> simp).trans ((isColumnBounded_normCoupling_U hD m m').coeffNorm_le k)

theorem isColumnBounded_truncatedCoupling_Urev (N : ℕ) (m m' : Fin 2) :
    IsColumnBounded linkBasis ((truncatedCoupling D hD N).Urev m m') (5 / 4) :=
  .of_basis fun k ↦ (coeffNorm_le_of_norm_le fun r ↦ by
    rw [repr_truncatedCoupling_Urev]
    split_ifs <;> simp).trans ((isColumnBounded_normCoupling_Urev hD m m').coeffNorm_le k)

/-! ### Wilson loops -/

section Matter

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Finite V] [Finite E] {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type*}
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- **The column sums of an `SU(2)` Wilson loop**, for a coupling of the links whose link variables
have column sums at most `5/4`, and any matter: at most `(5/2)^k` for a closed path of `k ≥ 1`
links, on every lattice. -/
theorem isColumnBounded_wilsonLoop
    {C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D}
    (hU : ∀ m m', IsColumnBounded linkBasis (C.U m m') (5 / 4))
    (hUrev : ∀ m m', IsColumnBounded linkBasis (C.Urev m m') (5 / 4))
    {x : V} (p : Λ.Path x x) (h0 : p.length ≠ 0) :
    IsColumnBounded (productBasis bM fun _ : E ↦ linkBasis)
      ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).wilsonLoop p) ((5 / 2) ^ p.length) := by
  have h := GaugeSystem.isColumnBounded_wilsonLoop (matter := matter) (bM := bM)
    (bL := fun _ : E ↦ linkBasis) (link := fun _ ↦ C.gaugeLink)
    (by norm_num : (0 : ℝ) ≤ 5 / 4) (fun _ ↦ hU) (fun _ ↦ hUrev) p h0
  refine h.mono (le_of_eq ?_)
  rw [Fintype.card_fin]
  norm_num

/-- **The column sums of an `SU(2)` Wilson loop**, with all spins on the links and any matter: at
most `(5/2)^k` for a closed path of `k ≥ 1` links, on every lattice. -/
theorem isColumnBounded_wilsonLoop_normCoupling {x : V} (p : Λ.Path x x) (h0 : p.length ≠ 0) :
    IsColumnBounded (productBasis bM fun _ : E ↦ linkBasis)
      ((GaugeSystem.tensor Λ (fun _ ↦ (normCoupling D hD).gaugeLink) matter).wilsonLoop p)
      ((5 / 2) ^ p.length) :=
  isColumnBounded_wilsonLoop D bM (isColumnBounded_normCoupling_U hD)
    (isColumnBounded_normCoupling_Urev hD) p h0

/-- **The column sums of a truncated `SU(2)` Wilson loop**: at most `(5/2)^k` for a closed path of
`k ≥ 1` links, on every lattice and for every cutoff. -/
theorem isColumnBounded_wilsonLoop_truncatedCoupling (N : ℕ) {x : V} (p : Λ.Path x x)
    (h0 : p.length ≠ 0) :
    IsColumnBounded (productBasis bM fun _ : E ↦ linkBasis)
      ((GaugeSystem.tensor Λ (fun _ ↦ (truncatedCoupling D hD N).gaugeLink) matter).wilsonLoop p)
      ((5 / 2) ^ p.length) :=
  isColumnBounded_wilsonLoop D bM (isColumnBounded_truncatedCoupling_U D hD N)
    (isColumnBounded_truncatedCoupling_Urev D hD N) p h0

end Matter

/-! ### The matrix of a Wilson loop on the truncated configurations -/

/-- The states `|j m n⟩` of a link with `j ≤ N/2`. -/
abbrev TruncatedLabel (N : ℕ) : Type :=
  Σ K : Fin (N + 1), Fin (K + 1) × Fin (K + 1)

/-- The states of the truncated link among those of the link with all spins. -/
def TruncatedLabel.toLabel {N : ℕ} (k : TruncatedLabel N) :
    Σ K : ℕ, Fin (K + 1) × Fin (K + 1) :=
  ⟨k.1, k.2⟩

theorem TruncatedLabel.toLabel_injective {N : ℕ} :
    Function.Injective (TruncatedLabel.toLabel (N := N)) := by
  rintro ⟨⟨K, hK⟩, k⟩ ⟨⟨K', hK'⟩, k'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl : K = K' := h1
  exact Sigma.ext rfl h2

theorem TruncatedLabel.exists_toLabel_eq_iff {N : ℕ} {k : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)} :
    (∃ r : TruncatedLabel N, r.toLabel = k) ↔ k.1 ≤ N :=
  ⟨by rintro ⟨r, rfl⟩; exact Nat.lt_succ_iff.mp r.1.isLt,
    fun h ↦ ⟨⟨⟨k.1, Nat.lt_succ_of_le h⟩, k.2⟩, rfl⟩⟩

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

variable (V E) in
/-- **The orthonormal product basis** of the pure theory with all spins: a state `|j m n⟩` on every
link. -/
def pureBasis : Module.Basis ((V → Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) ℂ
    (RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  productBasis (fun _ ↦ Finsupp.basisSingleOne) fun _ ↦ linkBasis

variable (V) in
/-- The index of a truncated configuration in the product basis with all spins. -/
def truncatedIndex {N : ℕ} (y : E → TruncatedLabel N) :
    (V → Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :=
  (fun _ ↦ (), fun e ↦ (y e).toLabel)

omit [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype E] in
theorem truncatedIndex_injective {N : ℕ} :
    Function.Injective (truncatedIndex V (E := E) (N := N)) := fun _ _ h ↦
  funext fun e ↦ TruncatedLabel.toLabel_injective (congrFun (Prod.ext_iff.mp h).2 e)

/-- The electric energy is diagonal in the orthonormal product basis. Source:
arXiv:1503.02312v2, lines 1090–1092. -/
theorem electric_pureBasis (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D)
    (f : ℕ → ℂ) (p : (V → Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    (RepBasis.pureSystem C Λ).electric (fun _ ↦ RepBasis.electric f) (pureBasis V E p) =
      (∑ e, f (p.2 e).1) • pureBasis V E p := by
  rw [GaugeSystem.electric, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pureBasis, productBasis_apply]
  refine GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ _ _ e _ _ _ ?_
  rw [linkBasis_apply, RepBasis.electric_single, DFinsupp.single_smul]

/-- **The matrix of a Wilson loop on the finitely many configurations with `j_e ≤ N/2`** on every
link, in the orthonormal basis, for any coupling of the links. For the coupling cut off at spin
`N/2` the Wilson loop preserves these configurations
(`LGT.SU2Lattice.Untruncated.wilsonLoop_pureBasis_truncatedIndex`); for the coupling with all spins
this is the compression of the Wilson loop to them. -/
def loopMatrix (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (N : ℕ) {x : V}
    (p : Λ.Path x x) :
    Matrix (Config fun _ : E ↦ TruncatedLabel N) (Config fun _ : E ↦ TruncatedLabel N) ℂ :=
  Matrix.of fun z y ↦ (pureBasis V E).repr
    ((RepBasis.pureSystem C Λ).wilsonLoop p (pureBasis V E (truncatedIndex V y)))
      (truncatedIndex V z)

/-- **The matrix of a truncated Wilson loop** on the configurations with `j_e ≤ N/2`. -/
abbrev truncatedLoop (N : ℕ) {x : V} (p : Λ.Path x x) :
    Matrix (Config fun _ : E ↦ TruncatedLabel N) (Config fun _ : E ↦ TruncatedLabel N) ℂ :=
  loopMatrix D Λ (truncatedCoupling D hD N) N p

/-- **The column sums of the matrix of a Wilson loop are at most `(5/2)^k`**, for a closed path of
`k ≥ 1` links, independently of the lattice and of the cutoff. -/
theorem sum_norm_loopMatrix_le
    {C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D}
    (hU : ∀ m m', IsColumnBounded linkBasis (C.U m m') (5 / 4))
    (hUrev : ∀ m m', IsColumnBounded linkBasis (C.Urev m m') (5 / 4)) (N : ℕ)
    {x : V} (p : Λ.Path x x) (h0 : p.length ≠ 0) (y : Config fun _ : E ↦ TruncatedLabel N) :
    ∑ z, ‖loopMatrix D Λ C N p z y‖ ≤ (5 / 2) ^ p.length := by
  have h := (isColumnBounded_wilsonLoop D (Λ := Λ) (matter := fun _ ↦ Matter.trivial D _)
    (fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)) hU hUrev p
    h0).sum_norm_repr_le (truncatedIndex V y)
    (Finset.univ.map ⟨truncatedIndex V (N := N), truncatedIndex_injective⟩)
  rw [Finset.sum_map] at h
  exact h

/-- **The column sums of the truncated Wilson loop are at most `(5/2)^k`**, for a closed path of
`k ≥ 1` links, independently of the lattice and of the cutoff. -/
theorem sum_norm_truncatedLoop_le (N : ℕ) {x : V} (p : Λ.Path x x) (h0 : p.length ≠ 0)
    (y : Config fun _ : E ↦ TruncatedLabel N) :
    ∑ z, ‖truncatedLoop D hD Λ N p z y‖ ≤ (5 / 2) ^ p.length :=
  sum_norm_loopMatrix_le D Λ (isColumnBounded_truncatedCoupling_U D hD N)
    (isColumnBounded_truncatedCoupling_Urev D hD N) N p h0 y

/-- **The truncated Wilson loop of a plaquette has column sums at most `625/16`**, on every
lattice and for every cutoff. -/
theorem sum_norm_truncatedLoop_plaquette_le (N : ℕ) {x : V} (p : Λ.Path x x) (h4 : p.length = 4)
    (y : Config fun _ : E ↦ TruncatedLabel N) :
    ∑ z, ‖truncatedLoop D hD Λ N p z y‖ ≤ 625 / 16 := by
  refine (sum_norm_truncatedLoop_le D hD Λ N p (by omega) y).trans_eq ?_
  rw [h4]
  norm_num

/-- **The matrix of a Wilson loop acts on the links of its path only**: it is supported on
them. -/
theorem loopMatrix_mem_supportedOperators
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (N : ℕ) {x : V}
    (p : Λ.Path x x) :
    loopMatrix D Λ C N p ∈ supportedOperators (fun _ : E ↦ TruncatedLabel N) p.links := by
  rw [mem_supportedOperators_iff]
  constructor
  · rintro z y ⟨e, he, hne⟩
    exact GaugeSystem.repr_wilsonLoop_eq_zero _ _ p he fun h ↦
      hne (TruncatedLabel.toLabel_injective h).symm
  · intro z y z' y' hz hy h h'
    exact GaugeSystem.repr_wilsonLoop_congr _ _ p _ _
      (fun e he ↦ congrArg TruncatedLabel.toLabel (hy e he))
      (fun e he ↦ congrArg TruncatedLabel.toLabel (hz e he))
      (fun e he ↦ congrArg TruncatedLabel.toLabel (h e he).symm)
      (fun e he ↦ congrArg TruncatedLabel.toLabel (h' e he).symm)

/-- The span of the configurations with `j_e ≤ N/2`. -/
def truncatedSpan (N : ℕ) : Submodule ℂ (RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  Submodule.span ℂ (pureBasis V E '' Set.range (truncatedIndex V (N := N)))

omit [DecidableEq V] [DecidableEq E] in
theorem pureBasis_mem_truncatedSpan {N : ℕ} {m : V → Unit}
    {y : E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)} (h : ∀ e, (y e).1 ≤ N) :
    pureBasis V E (m, y) ∈ truncatedSpan (V := V) (E := E) N := by
  choose r hr using fun e ↦ TruncatedLabel.exists_toLabel_eq_iff.mpr (h e)
  exact Submodule.subset_span ⟨truncatedIndex V r, ⟨r, rfl⟩,
    congrArg (pureBasis V E) (Prod.ext (Subsingleton.elim _ _) (funext hr))⟩

/-- An operator of one link with outputs of spin `≤ N/2` preserves the truncated span. -/
theorem linkEmb_apply_mem_truncatedSpan {N : ℕ} {e : E}
    {K : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (hK : ∀ k r, linkBasis.repr (K (linkBasis k)) r ≠ 0 → r.1 ≤ N)
    {ψ : RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E} (hψ : ψ ∈ truncatedSpan N) :
    (RepBasis.pureSystem (truncatedCoupling D hD N) Λ).linkEmb e K ψ ∈ truncatedSpan N := by
  have hle : truncatedSpan (V := V) (E := E) N ≤ (truncatedSpan N).comap
      ((RepBasis.pureSystem (truncatedCoupling D hD N) Λ).linkEmb e K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    have h := GaugeSystem.linkEmb_productBasis (Λ := Λ)
      (link := fun _ ↦ (truncatedCoupling D hD N).gaugeLink)
      (matter := fun _ ↦ Matter.trivial D _) (fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit))
      (fun _ : E ↦ linkBasis) e K (fun _ ↦ ()) fun e ↦ (y e).toLabel
    refine (Submodule.mem_comap).mpr (h ▸ ?_)
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (pureBasis_mem_truncatedSpan fun e' ↦ ?_)
    by_cases he : e' = e
    · subst he
      rw [Function.update_self]
      exact hK _ _ (Finsupp.mem_support_iff.mp hk)
    · rw [Function.update_of_ne he]
      exact TruncatedLabel.exists_toLabel_eq_iff.mp ⟨y e', rfl⟩
  exact hle hψ

/-- **The truncated Wilson loop is represented by its matrix**: on the configurations with
`j_e ≤ N/2`, which it preserves, `Tr W(p) |y⟩ = Σ_z ⟨z| Tr W(p) |y⟩ |z⟩`. -/
theorem wilsonLoop_pureBasis_truncatedIndex (N : ℕ) {x : V} (p : Λ.Path x x)
    (y : Config fun _ : E ↦ TruncatedLabel N) :
    (RepBasis.pureSystem (truncatedCoupling D hD N) Λ).wilsonLoop p
        (pureBasis V E (truncatedIndex V y)) =
      ∑ z, truncatedLoop D hD Λ N p z y • pureBasis V E (truncatedIndex V z) := by
  set ψ := (RepBasis.pureSystem (truncatedCoupling D hD N) Λ).wilsonLoop p
    (pureBasis V E (truncatedIndex V y)) with hψ
  have hmem : ψ ∈ truncatedSpan (V := V) (E := E) N := by
    rw [hψ, GaugeSystem.wilsonLoop, Matrix.trace, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ GaugeSystem.wilsonLine_apply_mem _
      (fun e a b φ hφ ↦ linkEmb_apply_mem_truncatedSpan D hD Λ (fun k r hr ↦ ?_) hφ)
      (fun e a b φ hφ ↦ linkEmb_apply_mem_truncatedSpan D hD Λ (fun k r hr ↦ ?_) hφ) p i i _
      (Submodule.subset_span ⟨_, ⟨y, rfl⟩, rfl⟩)
    · by_contra hc
      exact hr ((repr_truncatedCoupling_U D hD N a b k r).trans (ite_eq_right fun h ↦ hc h.2))
    · by_contra hc
      exact hr ((repr_truncatedCoupling_Urev D hD N a b k r).trans (ite_eq_right fun h ↦ hc h.2))
  have hsupp := (Module.Basis.mem_span_image _).mp hmem
  refine (pureBasis V E).ext_elem fun r ↦ ?_
  simp only [map_sum, map_smul, Module.Basis.repr_self, _root_.sum_apply,
    _root_.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hr : r ∈ Set.range (truncatedIndex V (E := E) (N := N))
  · obtain ⟨z, rfl⟩ := hr
    simp only [truncatedIndex_injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  · rw [Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun h ↦ hr ⟨z, h.symm⟩]
    by_contra h
    exact hr (hsupp (Finsupp.mem_support_iff.mpr h))

end Untruncated

end SU2Lattice

end LGT

end
