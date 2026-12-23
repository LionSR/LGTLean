/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterSharpNested

/-!
# The first-order Trotter error for every order of the factors

The first-order bound of arXiv:1804.02082 (`Firstorder`, line 536) is
`‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) Σ_{j<k} ‖[H_j, H_k]‖`. The sum runs over the pairs of parts, and
`‖[H_j, H_k]‖ = ‖[H_k, H_j]‖`, so that it does not depend on the order in which the parts are
applied (`ProductFormula.commSum_perm`). The source uses two orders, that of the time step
`sequence` (line 520) and that of `Trott` (line 560), and the same bound applies to both.

The commutators of the electric and the mass Hamiltonian with the gauge–matter parts, and those of
the gauge–matter parts among themselves, are bounded with the constants of lines 1120, 1136 and
1143 (`LGT.GaugeSystem.KogutSusskind.sum_norm_lie_gaugeMatter_le_unitaryBond`), as in
`LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond`, but as a statement
on the commutators and not on one product formula.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, lines 520–573 and
1099–1152. The deviations of the constants are documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `ProductFormula.commSum_perm`, `ProductFormula.commSum_append`.
* `ProductFormula.norm_exp_sub_list_prod_pow_le` — `Firstorder` for a list of parts.
* `LGT.GaugeSystem.KogutSusskind.sum_norm_lie_gaugeMatter_le_unitaryBond` — the commutators with
  the gauge–matter parts.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_perm_le_unitaryBond` — the first-order error
  in every order of the parts.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ProductFormula

section CommSum

variable {𝔸 κ : Type*} [NormedRing 𝔸] (A : κ → 𝔸)

/-- **The sum of the commutators does not depend on the order of the parts.** -/
theorem commSum_perm {l l' : List κ} (h : l.Perm l') : commSum A l = commSum A l' := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [commSum_cons, commSum_cons, ih, (h.map _).sum_eq]
  | swap a b l =>
    simp only [commSum_cons, List.map_cons, List.sum_cons]
    rw [norm_sub_rev]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The sum of the commutators of two lists of parts taken together. -/
theorem commSum_append (l l' : List κ) :
    commSum A (l ++ l') = commSum A l + commSum A l' +
      (l.map fun a ↦ (l'.map fun b ↦ ‖A a * A b - A b * A a‖).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, commSum_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    ring

/-- Commuting parts do not contribute. -/
theorem commSum_eq_zero {l : List κ} (h : ∀ a b, a ∈ l → b ∈ l → Commute (A a) (A b)) :
    commSum A l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [commSum_cons, ih fun a' b' ha hb ↦ h a' b' (List.mem_cons_of_mem _ ha)
      (List.mem_cons_of_mem _ hb), add_zero]
    refine List.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    rw [(h a b List.mem_cons_self (List.mem_cons_of_mem _ hb)).eq, sub_self, norm_zero]

end CommSum

/-- **First-order Trotter error for a list of parts**, the leftmost factor first: for Hermitian
parts, `‖e^{-it Σ_k H_k} - (∏_k e^{-i H_k t/N})^N‖ ≤ t²/(2N) Σ_{j<k} ‖[H_j, H_k]‖`.
arXiv:1804.02082, `Firstorder`, line 536. -/
theorem norm_exp_sub_list_prod_pow_le {n κ : Type*} [Fintype n] [DecidableEq n]
    {H : κ → Matrix n n ℂ} (hH : ∀ k, (H k).IsHermitian) (l : List κ) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • gen H l) -
        (l.map fun k ↦ exp ((-Complex.I * (t / N : ℝ)) • H k)).prod ^ N‖ ≤
      t ^ 2 / (2 * N) * commSum H l := by
  have h := norm_lieEvolution_sub_le hH l.reverse t hN
  have hprod : lieEvolution H l.reverse t N =
      (l.map fun k ↦ exp ((-Complex.I * (t / N : ℝ)) • H k)).prod ^ N := by
    rw [lieEvolution_eq, List.map_reverse, List.reverse_reverse]
    simp only [exp_neg_I_mul_smul, neg_div]
  have hgen : gen H l.reverse = gen H l := by
    rw [gen, gen, ((List.reverse_perm l).map H).sum_eq]
  rw [hprod, hgen, commSum_perm H (List.reverse_perm l), norm_sub_rev, ← exp_neg_I_mul_smul] at h
  exact h

end ProductFormula

namespace LGT

namespace GaugeSystem

namespace KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  [Fintype H] [Fintype E] [DecidableEq E] {L : Type*} {grp : H → L} [DecidableEq L]
  [Fintype L] {A : StarSubalgebra ℂ (Matrix m m ℂ)} {q : ℕ} (cls : L → Fin q)

/-- **The commutators with the gauge–matter parts**, for bonds that are unitary bonds with
couplings at most `λ_{GM}` and pairwise different end points, and masses `μ_v N_v` with
`|μ_v| ≤ M`:
`Σ_i ‖[H_E, H_{GM,i}]‖ + Σ_i ‖[H_M, H_{GM,i}]‖ + Σ_{i<j} ‖[H_{GM,i}, H_{GM,j}]‖` is at most
`2 λ_{GM} d_U ε #(bond, link) + 2 M λ_{GM} d_U #bonds + λ_{GM}² d_U #(meeting pairs of classes
i < j)`, the constants of arXiv:1804.02082, lines 1143, 1136 and 1120. -/
theorem sum_norm_lie_gaugeMatter_le_unitaryBond
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) (bond : L → UnitaryBond V n A)
    (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
    (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l')
    {μ : V → ℂ} (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) {ε M lam : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε) (hμ : ∀ v, ‖μ v‖ ≤ M)
    (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) :
    ∑ i, ‖S.electric K.electric * K.gaugeMatter τ grp cls i -
          K.gaugeMatter τ grp cls i * S.electric K.electric‖ +
        ∑ i, ‖(∑ v, S.matterEmb v (K.mass v)) * K.gaugeMatter τ grp cls i -
          K.gaugeMatter τ grp cls i * ∑ v, S.matterEmb v (K.mass v)‖ +
        ∑ i, ∑ j with i < j, ‖K.gaugeMatter τ grp cls i * K.gaugeMatter τ grp cls j -
          K.gaugeMatter τ grp cls j * K.gaugeMatter τ grp cls i‖ ≤
      2 * (lam * Fintype.card n) * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) +
        2 * M * lam * Fintype.card n * Fintype.card L +
        lam ^ 2 * Fintype.card n * ∑ i, ∑ j with i < j, ∑ l with cls l = i,
          ((Finset.univ.filter fun l' ↦ cls l' = j ∧
            (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
              ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ) := by
  have hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ lam * Fintype.card n := fun l ↦ by
    rw [hbond]
    exact (norm_unitaryBondTerm_le hτ hc hstar hA _).trans
      (mul_le_mul_of_nonneg_right (hlam l) (Nat.cast_nonneg _))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_fiberwise Finset.univ cls])
    rw [norm_sub_rev]
    exact norm_gaugeMatter_mul_electric_sub_le cls hE hη i
  · refine ((Finset.sum_le_sum fun i _ ↦
      norm_mass_mul_gaugeMatter_sub_le_sum cls hτ hc hmass i).trans_eq
        (Finset.sum_fiberwise Finset.univ cls _)).trans ?_
    refine (Finset.sum_le_sum fun l _ ↦ norm_weightedBondTerm_hopShift_le hτ hc hstar hA
      (hbond l) hmass hμ (hlam l)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    refine (ProductFormula.norm_sum_mul_sum_sub_le_sum_norm _ _ _ _ (fun l l' ↦
      ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
        ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l')) fun l _ l' _ h ↦ ?_).trans ?_
    · rw [not_or, not_not, not_not] at h
      exact commute_bondTerm_bondTerm hτ h.1 h.2
    · simp only [Finset.filter_filter]
      rw [← Finset.mul_sum]
      exact ProductFormula.sum_sum_filter_le_mul_sum_card _ _ _ _ fun l _ l' _ _ ↦
        norm_bondTerm_mul_bondTerm_sub_le hτ hc hstar hA bond hbond hsimple hlam l l'

variable [Fintype P]

variable (K τ grp) in
/-- **The parts of the splitting `H = H_B + H_E + H_M + Σ_i H_{GM,i}`** of arXiv:1804.02082,
line 242: `0`, `1`, `2` are the magnetic, the electric and the mass Hamiltonian. -/
def splitPart : Fin 3 ⊕ Fin q → Matrix m m ℂ :=
  Sum.elim ![∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2, S.electric K.electric,
    ∑ v, S.matterEmb v (K.mass v)] (K.gaugeMatter τ grp cls)

/-- The order `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}` of `Trott`, arXiv:1804.02082, line 560. -/
def splitOrder (q : ℕ) : List (Fin 3 ⊕ Fin q) :=
  .inl 0 :: .inl 1 :: .inl 2 :: List.ofFn Sum.inr

omit [DecidableEq E] in
/-- The parts add up to the Hamiltonian. -/
theorem gen_splitPart {o : List (Fin 3 ⊕ Fin q)} (ho : o.Perm (splitOrder q)) :
    ProductFormula.gen (K.splitPart τ grp cls) o = K.fermionicHamiltonian τ := by
  rw [ProductFormula.gen, (ho.map _).sum_eq, fermionicHamiltonian_eq,
    ← K.sum_gaugeMatter τ grp cls, ← List.sum_ofFn]
  simp only [splitOrder, List.map_cons, List.map_ofFn, List.sum_cons]
  change _ + (S.electric K.electric + (_ + (List.ofFn (K.gaugeMatter τ grp cls)).sum)) = _
  rw [GaugeSystem.electric]
  simp only [splitPart, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val]
  abel

/-- **The first-order Trotter error of the fermionic Kogut–Susskind Hamiltonian in every order
of the parts.** The constants are those of
`LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond`; the order `o` is any
arrangement of `H_B`, `H_E`, `H_M`, `H_{GM,1}, …, H_{GM,q}`, such as that of the time step
`sequence` of arXiv:1804.02082, line 520. -/
theorem norm_exp_sub_trotter_perm_le_unitaryBond
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) (bond : L → UnitaryBond V n A)
    (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
    (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l')
    {μ : V → ℂ} (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian) {β ε M lam : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam)
    {o : List (Fin 3 ⊕ Fin q)} (ho : o.Perm (splitOrder q)) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        (o.map fun k ↦ exp ((-Complex.I * (t / N : ℝ)) • K.splitPart τ grp cls k)).prod ^ N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) +
          (2 * (lam * Fintype.card n) * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) +
          2 * M * lam * Fintype.card n * Fintype.card L +
          lam ^ 2 * Fintype.card n * ∑ i, ∑ j with i < j, ∑ l with cls l = i,
            ((Finset.univ.filter fun l' ↦ cls l' = j ∧
              (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
                ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ))) := by
  have hH : ∀ k, (K.splitPart τ grp cls k).IsHermitian := by
    rintro (k | i)
    · fin_cases k
      exacts [hHB, hHE, hHM]
    · change (K.gaugeMatter τ grp cls i).IsHermitian
      rw [Matrix.isHermitian_iff_isSelfAdjoint, gaugeMatter]
      exact isSelfAdjoint_sum _ fun l _ ↦ by
        rw [hbond]; exact isSelfAdjoint_unitaryBondTerm hstar hA _
  have h := ProductFormula.norm_exp_sub_list_prod_pow_le hH o t hN
  rw [gen_splitPart cls ho] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [ProductFormula.commSum_perm _ ho, splitOrder, ProductFormula.commSum_cons,
    ProductFormula.commSum_cons, ProductFormula.commSum_cons, ProductFormula.commSum_ofFn]
  simp only [List.map_cons, List.map_ofFn, List.sum_cons, List.sum_ofFn, Function.comp_def]
  set HB := ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2 with hHBdef
  set HM := ∑ v, S.matterEmb v (K.mass v) with hHMdef
  have hBM : Commute HB HM :=
    Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_right _ _ _ fun v _ ↦ Commute.smul_left (by
      unfold wilsonLoop Matrix.trace
      exact Commute.sum_left _ _ _ fun i _ ↦ (S.commute_matterEmb_wilsonLine v _ _ i i).symm) _
  have hEM : Commute (S.electric K.electric) HM :=
    Commute.sum_left _ _ _ fun e _ ↦
      Commute.sum_right _ _ _ fun v _ ↦ S.link_matter_commute e v _ _
  have hBG : ∀ i, Commute HB (K.gaugeMatter τ grp cls i) := commute_magnetic_gaugeMatter hU cls
  have e₀ : K.splitPart τ grp cls (.inl 0) = HB := rfl
  have e₁ : K.splitPart τ grp cls (.inl 1) = S.electric K.electric := rfl
  have e₂ : K.splitPart τ grp cls (.inl 2) = HM := rfl
  have e₃ : ∀ i, K.splitPart τ grp cls (.inr i) = K.gaugeMatter τ grp cls i := fun _ ↦ rfl
  simp only [e₀, e₁, e₂, e₃, hBM.eq, hEM.eq, fun i ↦ (hBG i).eq, sub_self, norm_zero,
    Finset.sum_const_zero, zero_add, add_zero]
  have k₁ := K.norm_electric_mul_magnetic_sub_le hE hB
  rw [norm_sub_rev] at k₁
  have k₂ := sum_norm_lie_gaugeMatter_le_unitaryBond (K := K) (grp := grp) cls hτ hc hstar hA bond
    hbond hsimple hmass hE hμ hlam
  linarith

end KogutSusskind

end GaugeSystem

end LGT
