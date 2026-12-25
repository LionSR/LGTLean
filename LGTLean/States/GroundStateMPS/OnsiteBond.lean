/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Batteries.Tactic.OpenPrivate
import TNLean.MPS.AreaLaw.Approximation.MPSApproximation

/-!
# Matrix product states for chains with large on-site terms

Let `H = Σ_v a_v + Σ_l b_l` on the open chain of `L + 1` sites with local dimension `q`, with
Hermitian on-site terms `a_v` of arbitrary norm and Hermitian terms `b_l` on the bonds `{l, l + 1}`,
`‖b_l‖ ≤ J`. If `H` has a unique ground state `Ω` with a gap `Δ`, then for every `0 < ε ≤ 1` there
is a normalized matrix product state within `ε` of `Ω`, of bond dimension

`⌊exp(C(q) (1 + J/Δ) + 64 √((1 + J/Δ) B(q)) log(2 (L + 1) c / ε))⌋`

(`LGT.GroundStateMPS.exists_isOpenMPS_of_onsite_add_bond`), with the constants
`C(q) = windowAreaLawConst q 1`, `B(q) = windowBudgetConst q 1 = 1 + 2 log²(e q²)` and
`c = tailPrefactorRoot` of TNLean. **The norms of the on-site terms do not appear.**

This is TNLean's theorem on finite-range chains
(`TNLean.MPS.AreaLaw.exists_isOpenMPS_norm_sub_le_of_error_of_consecutive_terms`), where `J` bounds
all the terms, in a form that suits lattice gauge theory: the energy `g² x² / 2` of the electric
field on a link is an on-site term, of norm proportional to the square of the cutoff, and only the
hopping terms couple neighbouring sites. The proof is that of TNLean applied to another
decomposition of the same Hamiltonian: an on-site term is the sum of `n` copies of `a_v / n`, of
norm at most `J` for large `n`. These copies cross no cut, and the constants of the area law count
only the terms that cross a cut.

The norm of the terms on the bonds enters through `J/Δ` only. For `ε → 0` or `L → ∞` at fixed `q`
and `J/Δ` the bond dimension is polynomial in `L/ε`.

The statement mentions no gauge theory; it moves to TNLean, where the private lemmas on families of
interactions that it uses are proved.

## Main definitions

* `LGT.GroundStateMPS.areaLawBondDim` — the bond dimension.

## Main results

* `LGT.GroundStateMPS.exists_isOpenMPS_of_onsite_add_bond` — **matrix product states for chains with
  large on-site terms**.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

open private regionEntropy_interval_le_of_family_budget from TNLean.MPS.AreaLaw.Entropy.AreaLaw

open private surprisalTail_region_le_of_family_budget exists_isOpenMPS_norm_sub_le_of_prefix_bounds
  from TNLean.MPS.AreaLaw.Approximation.MPSApproximation

namespace LGT

namespace GroundStateMPS

open TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-- **The bond dimension of the area law**,
`⌊exp(C(q) (1 + θ) + 64 √((1 + θ) B(q)) log(2 N c / ε))⌋`, for a chain of `N` sites with local
dimension `q`, the ratio `θ` of the norm of the terms on the bonds to the gap, and the accuracy
`ε`, with TNLean's constants `C(q) = windowAreaLawConst q 1`,
`B(q) = windowBudgetConst q 1 = 1 + 2 log²(e q²)` and `c = tailPrefactorRoot = √(2 e^{e/2})`. -/
noncomputable def areaLawBondDim (N q : ℕ) (θ ε : ℝ) : ℕ :=
  ⌊Real.exp (windowAreaLawConst q 1 * (1 + θ) + 64 * √((1 + θ) * windowBudgetConst q 1) *
    Real.log (2 * (N : ℝ) * tailPrefactorRoot / ε))⌋₊

/-- The support `{v}` of an on-site term. -/
private def siteSupport (v : Fin (L + 1)) : ChainSupport (L + 1) 1 :=
  ⟨{v}, Finset.singleton_nonempty v, fun x hx y hy ↦ by
    rw [Finset.mem_singleton] at hx hy
    subst hx hy
    omega⟩

/-- The support `{l, l + 1}` of a term on a bond. -/
private def bondSupport (l : Fin L) : ChainSupport (L + 1) 1 :=
  ⟨{l.castSucc, l.succ}, Finset.insert_nonempty _ _, fun x hx y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp only [Fin.val_castSucc, Fin.val_succ] <;> omega⟩

/-- The supports of the family formed by `n` copies of every site and the bonds. -/
private def splitSupport (L n : ℕ) :
    (Fin (L + 1) × Fin n) ⊕ Fin L → ChainSupport (L + 1) 1 :=
  Sum.elim (fun p ↦ siteSupport p.1) bondSupport

/-- At most two bonds, and no site, cross an interval. -/
private theorem card_crossingTerms_splitSupport_le (L n a b : ℕ) :
    (crossingTerms (fun i ↦ (splitSupport L n i).1) (interval (L + 1) a b)).card ≤ 2 := by
  classical
  have hsub : crossingTerms (fun i ↦ (splitSupport L n i).1) (interval (L + 1) a b) ⊆
      ((Finset.univ : Finset (Fin L)).filter fun l ↦ l.val + 1 = a ∨ l.val + 1 = b).image
        Sum.inr := by
    intro i hi
    obtain ⟨⟨x, hx, hxa⟩, y, hy, hya⟩ := mem_crossingTerms.1 hi
    obtain p | l := i
    · have hx' : x = p.1 := Finset.mem_singleton.1 hx
      have hy' : y = p.1 := Finset.mem_singleton.1 hy
      rw [hx'] at hxa
      rw [hy'] at hya
      exact absurd hxa hya
    · refine Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hx' : x = l.castSucc ∨ x = l.succ := by simpa [splitSupport, bondSupport] using hx
      have hy' : y = l.castSucc ∨ y = l.succ := by simpa [splitSupport, bondSupport] using hy
      rw [mem_interval] at hxa hya
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
        simp only [Fin.val_castSucc, Fin.val_succ] at hxa hya <;> omega
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [← Finset.card_map Fin.valEmbedding]
  refine (Finset.card_le_card (t := {a - 1, b - 1}) fun x hx ↦ ?_).trans Finset.card_le_two
  obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hx
  have hl' := (Finset.mem_filter.1 hl).2
  simp only [Fin.valEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem cutLogBudget_splitSupport_le (hq : 1 ≤ q) (L n a b : ℕ) :
    Entropy.cutLogBudget
      (crossingTerms (fun i ↦ (splitSupport L n i).1) (interval (L + 1) a b))
      (Entropy.supportDim (fun _ : Fin (L + 1) ↦ q) ∘ fun i ↦ (splitSupport L n i).1) ≤
      windowBudgetConst q 1 := by
  rw [Entropy.cutLogBudget, windowBudgetConst]
  refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
    ChainSupport.log_sq_supportDim_le hq (splitSupport L n i)).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast card_crossingTerms_splitSupport_le L n a b

/-- **Matrix product states for chains with large on-site terms.** Let
`H = Σ_v a_v + Σ_l b_l` on the open chain of `L + 1` sites with local dimension `q`, where the
Hermitian matrix `a_v` acts on the site `v` and the Hermitian matrix `b_l`, `‖b_l‖ ≤ J`, acts on the
sites `l` and `l + 1`. If the ground space of `H` is the line through the unit vector `Ω` and the
gap is at least `Δ`, then for every `0 < ε ≤ 1` there is a normalized matrix product state within
`ε` of `Ω`, whose bond dimension depends on `L`, `ε`, `q` and `J/Δ` only, not on the norms of the
on-site terms.

The library's own statement: TNLean's theorem
`TNLean.MPS.AreaLaw.exists_isOpenMPS_norm_sub_le_of_error_of_consecutive_terms` with the on-site
terms removed from the bound `J`. -/
theorem exists_isOpenMPS_of_onsite_add_bond (hq : 1 ≤ q) {J Δ E₀ : ℝ} (hJ : 0 < J) (hΔ : 0 < Δ)
    {a : Fin (L + 1) → Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ}
    (ha : ∀ v, IsSupportedOn (X := fun _ ↦ Fin q) (a v) {v}) (haH : ∀ v, (a v).IsHermitian)
    {b : Fin L → Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ}
    (hb : ∀ l, IsSupportedOn (X := fun _ ↦ Fin q) (b l) {l.castSucc, l.succ})
    (hbH : ∀ l, (b l).IsHermitian) (hbJ : ∀ l, ‖b l‖ ≤ J)
    {Ω : EuclideanSpace ℂ (Fin (L + 1) → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped (∑ v, a v + ∑ l, b l) E₀ Δ)
    (hspan : groundSpace (∑ v, a v + ∑ l, b l) E₀ = Submodule.span ℂ {Ω})
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Φ : EuclideanSpace ℂ (Fin (L + 1) → Fin q), ‖Φ‖ = 1 ∧
      IsOpenMPS (L + 1) q (areaLawBondDim (L + 1) q (J / Δ) ε) (fun x ↦ Φ x) ∧ ‖Φ - Ω‖ ≤ ε := by
  classical
  -- `n` copies of `a_v / n`, of norm at most `J`
  obtain ⟨n, hn⟩ := exists_nat_ge ((∑ v, ‖a v‖) / J)
  set n' : ℕ := n + 1 with hn'
  have hn0 : (0 : ℝ) < (n' : ℝ) := by positivity
  have hsmall (v : Fin (L + 1)) : ‖((n' : ℝ)⁻¹ : ℂ) • a v‖ ≤ J := by
    have h1 : ‖a v‖ ≤ ∑ v, ‖a v‖ :=
      Finset.single_le_sum (f := fun v ↦ ‖a v‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ v)
    have h2 : ∑ v, ‖a v‖ ≤ n' * J := by
      rw [div_le_iff₀ hJ] at hn
      refine hn.trans (mul_le_mul_of_nonneg_right ?_ hJ.le)
      exact_mod_cast Nat.le_succ n
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn0.le,
      inv_mul_le_iff₀ hn0]
    exact h1.trans h2
  set g : (Fin (L + 1) × Fin n') ⊕ Fin L →
      Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ :=
    Sum.elim (fun p ↦ ((n' : ℝ)⁻¹ : ℂ) • a p.1) b with hg
  have hsum : ∑ i, g i = ∑ v, a v + ∑ l, b l := by
    rw [Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [hg, Sum.elim_inl, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have : (n' : ℂ) * ((n' : ℝ)⁻¹ : ℂ) = 1 := by
      push_cast
      exact mul_inv_cancel₀ (by exact_mod_cast hn0.ne')
    rw [this, one_smul]
  have hsupp (i) : IsSupportedOn (X := fun _ ↦ Fin q) (g i) (splitSupport L n' i).1 := by
    obtain p | l := i
    · exact (supportedOperators (fun _ : Fin (L + 1) ↦ Fin q) {p.1}).smul_mem (ha p.1) _
    · exact hb l
  have hherm (i) : (g i).IsHermitian := by
    obtain p | l := i
    · refine (haH p.1).smul ?_
      rw [← Complex.ofReal_inv]
      exact Complex.conj_ofReal _
    · exact hbH l
  have hnorm (i) : ‖g i‖ ≤ J := by
    obtain p | l := i
    · exact hsmall p.1
    · exact hbJ l
  rw [← hsum] at hgap hspan
  have hB := one_le_windowBudgetConst q 1
  have hϑ : 0 ≤ J / Δ := div_nonneg hJ.le hΔ.le
  have hs : 0 < √((1 + J / Δ) * windowBudgetConst q 1) := Real.sqrt_pos.2 (by nlinarith)
  refine exists_isOpenMPS_norm_sub_le_of_prefix_bounds
    (mul_nonneg (cutAreaLawConst_nonneg _ q 1) (by linarith)) hs (Nat.le_add_left 1 L) hΩ hε hε1
    (fun k ↦ ?_) (fun hw k _ ↦ ?_)
  · exact regionEntropy_interval_le_of_family_budget hq hJ.le hΔ g (splitSupport L n') hsupp hherm
      hnorm (2 * 1) hB (card_crossingTerms_splitSupport_le L n')
      (cutLogBudget_splitSupport_le hq L n') hΩ hgap hspan 0 k
  · exact surprisalTail_region_le_of_family_budget g (fun i ↦ (splitSupport L n' i).1) hsupp hherm
      hJ.le hnorm hΔ hΩ hgap hspan (interval (L + 1) 0 k)
      (cutLogBudget_splitSupport_le hq L n' 0 k) _ hw

end GroundStateMPS

end LGT
