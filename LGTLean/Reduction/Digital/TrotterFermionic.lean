/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathVertices
import LGTLean.Reduction.Digital.Hermitian
import LGTLean.Reduction.Digital.LinkEntries
import LGTLean.Reduction.Digital.TrotterCount
import LGTLean.Reduction.Digital.UnitaryBond

/-!
# The Trotter error of the fermionic Kogut–Susskind Hamiltonian

Let `H = H_B + H_E + H_M + Σ_i H_{GM,i}` be the fermionic Kogut–Susskind Hamiltonian, with the
gauge–matter terms grouped into bonds and the bonds split into `q` classes. This file assumes that
every bond is a unitary bond `t ψ†_x W ψ_y + h.c.`, that different bonds have different end
points, that the mass terms are `μ_v N_v`, and that the link entries commute, as in the
group-element basis (`KogutSusskind.HasUnitaryBonds`). Local terms then commute unless they are
related by `ProductFormula.SplitInteract`, and the commutators and nested commutators of related
terms are at most `ProductFormula.commutatorWeight` and `ProductFormula.nestedWeight`: the
constants of arXiv:1804.02082, Appendix `App:error`, in which every fermionic commutator is one
tunnelling term of norm `d_U`. The first- and second-order errors follow from
`norm_exp_sub_trotter_fermionic_le` and `norm_exp_sub_symmetricTrotter_fermionic_le`, with no norm
hypothesis beyond `‖E_e‖ ≤ ε`, `‖B_p‖ ≤ β`, `|μ_v| ≤ M` and `|t_l| ≤ λ_{GM}`.

When the bonds are the links of a lattice with square plaquettes and the classes are matchings,
the counts of `TrotterCount.lean` give closed forms in the numbers `#P` of plaquettes and `#E` of
links: these are `firstordertrott` and `secondordertrott` for every such lattice.

**Local fix (number of components, omitted triples):** the source's `d_U` is the number `card n`
of colour components at a vertex, and its constants are reproduced with this `d_U`; the triples
`[[H_E, H_{GM}], H_M]` and `[[H_B, H_E], H_{GM}]`, which the source omits, enter with
`2 ε M λ_{GM} d_U` and `4 β ε λ_{GM} d_U`. See `docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `Trott` (line 560),
`firstordertrott` (lines 567–573), `secondordertrott` (lines 579–586) and Appendix `App:error`
(lines 1099–1182).

## Main definitions

* `LGT.GaugeSystem.KogutSusskind.HasUnitaryBonds` — the bonds of the Hamiltonian are unitary bonds.
* `LGT.GaugeSystem.KogutSusskind.electricNorm`, `LGT.GaugeSystem.KogutSusskind.magneticNorm` — the
  largest norms `ε` and `β` of the electric and magnetic terms.

## Main results

* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond`,
  `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_unitaryBond` — the
  first- and second-order errors for unitary bonds.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le_closedForm`,
  `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_closedForm` — the
  closed forms for bonds on the links of a lattice.
* `LGT.GaugeSystem.KogutSusskind.hasUnitaryBonds_linkHopping` — hopping along the links of a
  lattice in the group-element basis has unitary bonds.
-/

open Matrix NormedSpace ProductFormula
open scoped Matrix.Norms.L2Operator

namespace LGT

namespace GaugeSystem

namespace KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {P H : Type*} [LinearOrder V] [Fintype V] {L : Type*} [DecidableEq L]
  {A : StarSubalgebra ℂ 𝒜} [Fintype H]

/-- **The bonds of a Kogut–Susskind Hamiltonian are unitary bonds.** The fermions satisfy the
canonical anticommutation relations with `ψ_{x a}† = ψ†_{x a}`; the algebra `A` is an algebra of
coefficients; the terms of every bond `l` add up to the unitary bond
`t_l ψ†_x W_l ψ_y + h.c.` with coefficients in `A`, and different bonds have different end points;
the mass terms are `μ_v N_v`; and the link entries commute. These hold for the Hamiltonian of
arXiv:1804.02082 (lines 395–401) in the group-element basis. -/
structure HasUnitaryBonds (K : S.KogutSusskind P H) (τ : ∀ v, AM v) (grp : H → L)
    (bond : L → UnitaryBond V n A) (μ : V → ℂ) : Prop where
  /-- The string elements make the global fermions anticommute. -/
  isJWString : ∀ v, (S.matter v).IsJWString (τ v)
  /-- The matter operators of every site satisfy the canonical anticommutation relations. -/
  isCAR : ∀ v, (S.matter v).IsCAR
  /-- The creation operators are the adjoints of the annihilation operators. -/
  star_jwAnnihilation : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a
  /-- The coefficients commute with one another and with the fermions. -/
  isCoefficientAlgebra : S.IsCoefficientAlgebra τ A.toSubalgebra
  /-- Every bond is a unitary bond. -/
  bondTerm_eq : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l)
  /-- Different bonds have different end points. -/
  verts_injective : Function.Injective fun l ↦ (bond l).verts
  /-- The mass terms are multiples of the number operators. -/
  mass_eq : ∀ v, K.mass v = μ v • (S.matter v).number
  /-- The link entries commute. -/
  linkEntriesCommute : S.LinkEntriesCommute

omit [Fintype V] in
/-- The coefficient `μ_v (δ_{vx} - δ_{vy})` of the commutator of a mass term with a bond has norm
at most `M` for `|μ_v| ≤ M`. -/
theorem norm_massCoeff_le {μ : V → ℂ} {M : ℝ} (hμ : ∀ v, ‖μ v‖ ≤ M) (b : UnitaryBond V n A)
    (v : V) :
    ‖μ v * ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0) : ℂ)‖ ≤ M := by
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hμ v)
  by_cases h : v = b.src
  · simp [h, b.src_ne_dst]
  · split_ifs <;> simp

section Bonds

variable {K : S.KogutSusskind P H} {τ : ∀ v, AM v} {grp : H → L} {bond : L → UnitaryBond V n A}
  {μ : V → ℂ} (hb : K.HasUnitaryBonds τ grp bond μ)

namespace HasUnitaryBonds

include hb

/-- **The mass term of a vertex and a unitary bond**: for `M_v = μ_v N_v`,
`[M_v, h_l] = μ_v (δ_{vx} - δ_{vy}) j_l`. arXiv:1804.02082, lines 1125–1133. -/
theorem lie_mass_unitaryBondTerm (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (K.mass v), S.unitaryBondTerm τ b⁆ =
      (μ v * ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0))) •
        S.unitaryBondCurrent τ b := by
  rw [hb.mass_eq, map_smul, ring_smul_lie, lie_matterEmb_number_unitaryBondTerm hb.isJWString
    hb.isCAR hb.isCoefficientAlgebra, smul_smul]

/-- **The mass term of a vertex and the current of a unitary bond**: for `M_v = μ_v N_v`,
`[M_v, j_l] = μ_v (δ_{vx} - δ_{vy}) h_l`. -/
theorem lie_mass_unitaryBondCurrent (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (K.mass v), S.unitaryBondCurrent τ b⁆ =
      (μ v * ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0))) •
        S.unitaryBondTerm τ b := by
  rw [hb.mass_eq, map_smul, ring_smul_lie, lie_matterEmb_number_unitaryBondCurrent hb.isJWString
    hb.isCAR hb.isCoefficientAlgebra, smul_smul]

/-- **Local terms that do not interact commute**: a magnetic term commutes with every magnetic and
every gauge–matter term, a mass term with the bonds not ending at its vertex, and bonds with
no common end point with each other. arXiv:1804.02082, lines 1099–1182. -/
theorem commute_splitTerm [DecidableEq E] {a b : P ⊕ E ⊕ V ⊕ L}
    (h : ¬SplitInteract (fun p ↦ (K.plaquette p).2.links) (K.bondLinks grp)
      (fun l ↦ (bond l).verts) a b) :
    Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b) := by
  have hM : ∀ v, Commute (K.mass v) (τ v) := fun v ↦ by
    rw [hb.mass_eq]; exact (hb.isJWString v).commute_number.smul_left _
  have hvl : ∀ {v l}, v ∉ (bond l).verts →
      Commute (S.matterEmb v (K.mass v)) (K.bondTerm τ grp l) := fun {v l} hv ↦ by
    simp only [UnitaryBond.verts, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    refine sub_eq_zero.mp ?_
    rw [← Ring.lie_def, hb.bondTerm_eq, hb.lie_mass_unitaryBondTerm, ite_eq_right hv.1,
      ite_eq_right hv.2, sub_self, mul_zero, zero_smul]
  by_cases hm : K.TermsMeet grp a b
  swap
  · exact K.commute_splitTerm τ grp hb.isJWString hM hm
  rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
    simp only [SplitInteract, TermsMeet, splitVertices, splitLinks, Finset.disjoint_empty_left,
      Finset.disjoint_empty_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right,
      Finset.notMem_empty, not_true_eq_false, not_not, false_or, or_false,
      Finset.mem_singleton] at h hm
  · exact ((hb.linkEntriesCommute.commute_wilsonLoop _ _).smul_left _).smul_right _
  · exact absurd hm h
  · exact commute_magnetic_bondTerm hb.linkEntriesCommute p l'
  · exact absurd hm h
  · exact hm ▸ Commute.refl _
  · exact absurd hm h
  · exact hm ▸ Commute.refl _
  · exact hvl h
  · exact (commute_magnetic_bondTerm hb.linkEntriesCommute p' l).symm
  · exact absurd hm h
  · exact (hvl h).symm
  · refine sub_eq_zero.mp ?_
    rw [← Ring.lie_def]
    simp only [splitTerm, hb.bondTerm_eq]
    exact (lie_unitaryBond_eq_zero hb.isJWString hb.isCAR hb.isCoefficientAlgebra h).1

/-- The parts of the splitting are self-adjoint, the gauge–matter parts because unitary bonds
are. -/
theorem isSelfAdjoint_fermionicParts [Fintype P] [Fintype E] [Fintype L] {q : ℕ} (cls : L → Fin q)
    (hHB : IsSelfAdjoint (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2))
    (hHE : IsSelfAdjoint (S.electric K.electric))
    (hHM : IsSelfAdjoint (∑ v, S.matterEmb v (K.mass v))) (k : Fin (q + 3)) :
    IsSelfAdjoint (K.fermionicParts τ grp cls k) :=
  forall_splitParts (Q := IsSelfAdjoint) hHB hHE hHM (fun i ↦ by
    rw [gaugeMatter]
    exact isSelfAdjoint_sum _ fun l _ ↦ by
      rw [hb.bondTerm_eq]
      exact isSelfAdjoint_unitaryBondTerm hb.star_jwAnnihilation hb.isCoefficientAlgebra _) k

variable {β ε M lam : ℝ} (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
  (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
  (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam)
include hE hB hμ hlam

/-- **The local commutators** of the interacting pairs, the first term in an earlier part than the
second, are at most `commutatorWeight`: the constants of arXiv:1804.02082, lines 1120, 1136, 1143
and 1150. -/
theorem norm_lie_splitTerm_le {q : ℕ} (cls : L → Fin q) [DecidableEq E] (a b : P ⊕ E ⊕ V ⊕ L)
    (hab : splitGroup cls a < splitGroup cls b)
    (hr : SplitInteract (fun p ↦ (K.plaquette p).2.links) (K.bondLinks grp)
      (fun l ↦ (bond l).verts) a b) :
    ‖⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆‖ ≤
      commutatorWeight β ε M lam (Fintype.card n) a b := by
  have hd0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ lam * Fintype.card n := fun l ↦ by
    rw [hb.bondTerm_eq]
    exact (norm_unitaryBondTerm_le hb.isJWString hb.isCAR hb.star_jwAnnihilation
      hb.isCoefficientAlgebra _).trans (mul_le_mul_of_nonneg_right (hlam l) hd0)
  rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
    try first
      | exact hr.elim
      | (simp only [splitGroup, Fin.lt_def, Fin.val_succ, Fin.val_zero] at hab
         omega)
  · exact norm_lie_le_of_le (hB p) (hE e')
  · exact norm_lie_le_of_le (hE e) (hη l')
  · simp only [splitTerm, commutatorWeight, hb.bondTerm_eq, hb.lie_mass_unitaryBondTerm, norm_smul]
    exact mul_le_mul (norm_massCoeff_le hμ _ v) ((norm_unitaryBondCurrent_le hb.isJWString
      hb.isCAR hb.star_jwAnnihilation hb.isCoefficientAlgebra _).trans
        (mul_le_mul_of_nonneg_right (hlam l') hd0)) (norm_nonneg _) ((norm_nonneg _).trans (hμ v))
  · simp only [splitTerm, commutatorWeight, hb.bondTerm_eq]
    refine (norm_lie_unitaryBondTerm_le hb.isJWString hb.isCAR hb.star_jwAnnihilation
      hb.isCoefficientAlgebra fun h ↦ hab.ne (by rw [hb.verts_injective h])).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hlam l) (hlam l') (norm_nonneg _)
      ((norm_nonneg _).trans (hlam l))) hd0

/-- **The local nested commutators** of the triples of the second-order formula are at most
`nestedWeight`, when three pairwise meeting bonds share a vertex: the constants of
arXiv:1804.02082, lines 1157–1171. The nested commutator of three bonds vanishes when the third
has no end point in the symmetric difference of the first two. -/
theorem norm_lie_lie_splitTerm_le {q : ℕ} (cls : L → Fin q) [DecidableEq E]
    (htri : ∀ l l' l'', ¬Disjoint (bond l).verts (bond l').verts →
      ¬Disjoint (bond l).verts (bond l'').verts → ¬Disjoint (bond l').verts (bond l'').verts →
        ((bond l).verts ∩ (bond l').verts ∩ (bond l'').verts).Nonempty) (a b c : P ⊕ E ⊕ V ⊕ L)
    (hab : splitGroup cls a < splitGroup cls b) (hac : splitGroup cls a ≤ splitGroup cls c)
    (hr : SplitInteract (fun p ↦ (K.plaquette p).2.links) (K.bondLinks grp)
      (fun l ↦ (bond l).verts) a b)
    (hs : SplitInteract (fun p ↦ (K.plaquette p).2.links) (K.bondLinks grp)
        (fun l ↦ (bond l).verts) a c ∨
      SplitInteract (fun p ↦ (K.plaquette p).2.links) (K.bondLinks grp)
        (fun l ↦ (bond l).verts) b c) :
    ‖⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c⁆‖ ≤
      nestedWeight (fun l ↦ (bond l).verts) β ε M lam (Fintype.card n) a b c := by
  set d : ℝ := (Fintype.card n : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hlam0 : ∀ l, 0 ≤ lam := fun l ↦ (norm_nonneg _).trans (hlam l)
  have hM0 : ∀ v : V, 0 ≤ M := fun v ↦ (norm_nonneg _).trans (hμ v)
  obtain ⟨hτ, hc, hstar, hA, hbond, hinj, -, -⟩ := id hb
  have hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ lam * d := fun l ↦ by
    rw [hbond]
    exact (norm_unitaryBondTerm_le hτ hc hstar hA _).trans
      (mul_le_mul_of_nonneg_right (hlam l) hd0)
  have hcur : ∀ l, ‖S.unitaryBondCurrent τ (bond l)‖ ≤ lam * d := fun l ↦
    (norm_unitaryBondCurrent_le hτ hc hstar hA _).trans
      (mul_le_mul_of_nonneg_right (hlam l) hd0)
  have hterm : ∀ l, ‖S.unitaryBondTerm τ (bond l)‖ ≤ lam * d := fun l ↦ hbond l ▸ hη l
  have kEGM : ∀ e l v, ‖⁅⁅S.linkEmb e (K.electric e), K.bondTerm τ grp l⁆,
      S.matterEmb v (K.mass v)⁆‖ ≤ 2 * ε * M * lam * d := by
    intro e l v
    rw [ring_lie_lie_of_commute (S.link_matter_commute e v _ _),
      ring_lie_comm (S.matterEmb v (K.mass v)), hbond,
      hb.lie_mass_unitaryBondTerm]
    refine (norm_lie_le_of_le (hE e) (b := M * (lam * d)) ?_).trans_eq (by ring)
    rw [norm_neg, norm_smul]
    exact mul_le_mul (norm_massCoeff_le hμ _ v) (hcur l) (norm_nonneg _) (hM0 v)
  have kMGM : ∀ v l w, ‖⁅⁅S.matterEmb v (K.mass v), K.bondTerm τ grp l⁆,
      S.matterEmb w (K.mass w)⁆‖ ≤ M ^ 2 * lam * d := by
    intro v l w
    rw [hbond, hb.lie_mass_unitaryBondTerm, ring_smul_lie,
      ring_lie_comm (S.matterEmb w (K.mass w)), hb.lie_mass_unitaryBondCurrent,
      norm_smul, norm_neg, norm_smul]
    calc _ ≤ M * (M * (lam * d)) :=
          mul_le_mul (norm_massCoeff_le hμ _ v) (mul_le_mul
            (norm_massCoeff_le hμ _ w) (hterm l) (norm_nonneg _) (hM0 v))
            (by positivity) (hM0 v)
      _ = M ^ 2 * lam * d := by ring
  have kMGG : ∀ v l l', ‖⁅⁅S.matterEmb v (K.mass v), K.bondTerm τ grp l⁆,
      K.bondTerm τ grp l'⁆‖ ≤ (if l = l' then 2 else 1) * M * lam ^ 2 * d := by
    intro v l l'
    rw [hbond, hbond, hb.lie_mass_unitaryBondTerm, ring_smul_lie, norm_smul]
    have hl : ‖⁅S.unitaryBondCurrent τ (bond l), S.unitaryBondTerm τ (bond l')⁆‖ ≤
        (if l = l' then 2 else 1) * lam ^ 2 * d := by
      split_ifs with h
      · subst h
        refine (norm_lie_unitaryBondCurrent_self_le hτ hc hstar hA _).trans ?_
        have := pow_le_pow_left₀ (norm_nonneg _) (hlam l) 2
        nlinarith
      · refine (norm_lie_unitaryBondCurrent_le hτ hc hstar hA
          fun h' ↦ h (hinj h')).trans ?_
        have := mul_le_mul (hlam l) (hlam l') (norm_nonneg _) (hlam0 l)
        nlinarith
    calc _ ≤ M * ((if l = l' then 2 else 1) * lam ^ 2 * d) :=
          mul_le_mul (norm_massCoeff_le hμ _ v) hl (norm_nonneg _) (hM0 v)
      _ = _ := by ring
  have kGGG : ∀ l l' l'', l ≠ l' → ‖⁅⁅K.bondTerm τ grp l, K.bondTerm τ grp l'⁆,
      K.bondTerm τ grp l''⁆‖ ≤ lam ^ 3 * d := by
    intro l l' l'' hne
    rw [hbond, hbond, hbond]
    refine (norm_lie_lie_unitaryBondTerm_le hτ hc hstar hA (fun h' ↦ hne (hinj h'))
      (htri l l' l'')).trans ?_
    have h1 := mul_le_mul (hlam l) (hlam l') (norm_nonneg _) (hlam0 l)
    have h2 := mul_le_mul h1 (hlam l'') (norm_nonneg _) (mul_nonneg (hlam0 l) (hlam0 l))
    calc _ ≤ lam * lam * lam * d := mul_le_mul_of_nonneg_right h2 hd0
      _ = lam ^ 3 * d := by ring
  rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
    rcases c with p'' | e'' | v'' | l'' <;>
    try first
      | exact hr.elim
      | exact (hs.elim id id).elim
      | (simp only [splitGroup, Fin.lt_def, Fin.val_succ, Fin.val_zero] at hab
         omega)
      | (simp only [splitGroup, Fin.le_def, Fin.val_succ, Fin.val_zero] at hac
         omega)
  · exact norm_lie_lie_le_of_le (hB p) (hE e') (hB p'')
  · exact norm_lie_lie_le_of_le (hB p) (hE e') (hE e'')
  · exact norm_lie_lie_le_of_le (hB p) (hE e') (hη l'')
  · exact norm_lie_lie_le_of_le (hE e) (hη l') (hE e'')
  · exact kEGM e l' v''
  · exact norm_lie_lie_le_of_le (hE e) (hη l') (hη l'')
  · exact kMGM v l' v''
  · exact kMGG v l' l''
  · have hne : l ≠ l' := fun h ↦ hab.ne (h ▸ rfl)
    simp only [nestedWeight, splitTerm]
    split_ifs with h
    · rw [hbond, hbond, hbond, lie_lie_unitaryBondTerm_eq_zero hτ hc hA (fun h' ↦ hne (hinj h')) h,
        norm_zero]
    · exact kGGG l l' l'' hne

end HasUnitaryBonds

variable [Fintype P] [Fintype E] [Fintype L] [DecidableEq E]
  (hHB : IsSelfAdjoint (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2))
  (hHE : IsSelfAdjoint (S.electric K.electric))
  (hHM : IsSelfAdjoint (∑ v, S.matterEmb v (K.mass v)))
  {β ε M lam : ℝ} (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
  (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
  (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam)
include hb hHB hHE hHM hE hB hμ hlam

/-- **The first-order Trotter error of the fermionic Kogut–Susskind Hamiltonian with unitary
bonds**: `‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) (2 β ε Σ_p #p + 2 ε λ d_U Σ_l #l + 2 M λ d_U #L +
λ² d_U #{(l, l') : l' in a later class than l and meeting it})`, with `#p` and `#l` the numbers of
links of a plaquette and of a bond, for the parts applied in any order `σ`. The constants are those
of arXiv:1804.02082, lines 1120, 1136, 1143 and 1150. -/
theorem norm_exp_sub_trotter_fermionic_le_unitaryBond {q : ℕ} (cls : L → Fin q)
    (σ : Equiv.Perm (Fin (q + 3))) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        trotter (K.fermionicParts τ grp cls ∘ σ) t N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * β * ε * ∑ p, ((K.plaquette p).2.links.card : ℝ) +
          2 * ε * (lam * Fintype.card n) * ∑ l, ((K.bondLinks grp l).card : ℝ) +
          2 * M * lam * Fintype.card n * Fintype.card L +
          lam ^ 2 * Fintype.card n * ∑ l, ((Finset.univ.filter fun l' ↦ cls l < cls l' ∧
            ¬Disjoint (bond l).verts (bond l').verts).card : ℝ)) := by
  refine (K.norm_exp_sub_trotter_fermionic_le τ grp cls _ (fun _ _ ↦ hb.commute_splitTerm)
    (fun k ↦ norm_exp_neg_I_smul_le_one (hb.isSelfAdjoint_fermionicParts cls hHB hHE hHM k))
    (hb.norm_lie_splitTerm_le hE hB hμ hlam cls) σ t hN).trans_eq ?_
  have h2 : ∀ l, (bond l).verts.card = 2 := fun l ↦ Finset.card_pair (bond l).src_ne_dst
  rw [sum_commutatorWeight]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- **The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian with unitary
bonds.** If moreover three pairwise meeting bonds share a vertex (`htri`, as on a bipartite
graph), the symmetric product formula satisfies
`‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) Σ_{(a,b,c)} ν(a,b,c)`, the sum over the triples of
`nestedCommutatorSum` for `SplitInteract` with the weights `nestedWeight`: `λ_{GM}³ d_U` for three
bonds (arXiv:1804.02082, line 1171), `M λ_{GM}² d_U` and `2 M λ_{GM}² d_U` for a mass and two bonds
(line 1163), `M² λ_{GM} d_U` for two masses and a bond (line 1164), and four times the product of
the norms for the triples with an electric term (lines 1157–1162). -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_unitaryBond {q : ℕ} (cls : L → Fin q)
    (htri : ∀ l l' l'', ¬Disjoint (bond l).verts (bond l').verts →
      ¬Disjoint (bond l).verts (bond l'').verts → ¬Disjoint (bond l').verts (bond l'').verts →
        ((bond l).verts ∩ (bond l').verts ∩ (bond l'').verts).Nonempty)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        symmetricTrotter (K.fermionicParts τ grp cls) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * nestedCommutatorSum (splitGroup cls)
        (SplitInteract (fun p ↦ (K.plaquette p).2.links) (K.bondLinks grp)
          (fun l ↦ (bond l).verts))
        (nestedWeight (fun l ↦ (bond l).verts) β ε M lam (Fintype.card n)) :=
  K.norm_exp_sub_symmetricTrotter_fermionic_le τ grp cls _ (fun _ _ ↦ hb.commute_splitTerm)
    (fun k ↦ norm_exp_neg_I_smul_le_one (hb.isSelfAdjoint_fermionicParts cls hHB hHE hHM k))
    (hb.norm_lie_lie_splitTerm_le hE hB hμ hlam cls htri) t hN

end Bonds

/-! ### Hopping along the links of a lattice -/

section TermNorm

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  (K : S.KogutSusskind P H)

omit [LinearOrder V] [Fintype V] [Fintype H] in
/-- **The largest norm `ε` of an electric term**, `λ_E max_j |f(j)|` in arXiv:1804.02082,
line 1120. -/
noncomputable def electricNorm : ℝ :=
  ⨆ e, ‖S.linkEmb e (K.electric e)‖

omit [LinearOrder V] [Fintype V] [Fintype H] in
/-- **The largest norm `β` of a magnetic term**, `λ_B d_U` in arXiv:1804.02082, line 1120. -/
noncomputable def magneticNorm : ℝ :=
  ⨆ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖

omit [LinearOrder V] [Fintype V] [Fintype H] in
/-- Every electric term is bounded by the largest of them. -/
theorem norm_electric_le [Finite E] (e : E) : ‖S.linkEmb e (K.electric e)‖ ≤ K.electricNorm :=
  le_ciSup (f := fun e ↦ ‖S.linkEmb e (K.electric e)‖) (Set.finite_range _).bddAbove e

omit [LinearOrder V] [Fintype V] [Fintype H] in
/-- Every magnetic term is bounded by the largest of them. -/
theorem norm_magnetic_le [Finite P] (p : P) :
    ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ K.magneticNorm :=
  le_ciSup (f := fun p ↦ ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖)
    (Set.finite_range _).bddAbove p

omit [LinearOrder V] [Fintype V] [Fintype H] in
/-- `0 ≤ ε`. -/
theorem electricNorm_nonneg : 0 ≤ K.electricNorm :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

omit [LinearOrder V] [Fintype V] [Fintype H] in
/-- `0 ≤ β`. -/
theorem magneticNorm_nonneg : 0 ≤ K.magneticNorm :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

end TermNorm

section GroupElement

open Digital

variable [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {Q : ∀ e, G → AL e} {τ : ∀ v, AM v} (electric : ∀ e, AL e)
  (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
  (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (plaquette : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) (t : E → ℂ)

omit [LinearOrder V] [Fintype V] in
/-- The link of the bond of a link is the link itself, arXiv:1804.02082, `H_GM` (line 186). -/
theorem bondLinks_linkHopping (t' : E → ℂ) (e : E) :
    (linkHopping S electric electric_mem mass mass_mem plaquette β t t').bondLinks Prod.fst e =
      {e} := by
  ext e'
  simp [bondLinks, linkHopping, Lattice.Path.links]

omit [Fintype V] in
/-- The end points of the bond of a link are the ends of the link, arXiv:1804.02082, `H_GM`
(line 186). -/
theorem bondVertices_linkHopping (t' : E → ℂ) (e : E) :
    (linkHopping S electric electric_mem mass mass_mem plaquette β t t').bondVertices Prod.fst e =
      Λ.linkEnds e := by
  ext v
  simp only [bondVertices, linkHopping, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists, Bool.exists_bool, Lattice.linkEnds, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨?_, fun h ↦ ⟨e, .inl ⟨rfl, h⟩⟩⟩
  rintro ⟨_, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  exacts [h, h.symm]

/-- **Hopping along the links has unitary bonds** in the group-element basis, for a unitary
representation, fermions with `(ψ_a)† = ψ†_a` and a self-adjoint string, mass terms `μ_v N_v`, and
a lattice in which different links have different pairs of end points. arXiv:1804.02082,
lines 395–401. -/
theorem hasUnitaryBonds_linkHopping (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e))
    (hdiag : IsLinkDiagonal S Q) (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (hs : IsSelfAdjointString S τ) (ha : IsAdjointMatter S) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hinj : Function.Injective fun e ↦ ({Λ.src e, Λ.dst e} : Finset V)) {μ : V → ℂ}
    (hμ : ∀ v, mass v = μ v • (S.matter v).number) :
    (linkHopping S electric electric_mem mass mass_mem plaquette β t
      fun e ↦ star (t e)).HasUnitaryBonds τ Prod.fst (linkBond Λ hQ hdiag hD hloop t) μ where
  isJWString := hτ
  isCAR := hc
  star_jwAnnihilation := star_jwAnnihilation hs ha
  isCoefficientAlgebra := isCoefficientAlgebra_linkDiagonalAlgebra hdiag
  bondTerm_eq e := (bondTerm_linkHopping _ _ _ _ _ _ _ _ e).trans
    (gaugeMatterTerm_eq_unitaryBondTerm hQ hdiag hD hloop t e)
  verts_injective := hinj
  mass_eq := hμ
  linkEntriesCommute := S.linkEntriesCommute_of_isGroupElementBasis hQ

end GroupElement

/-! ### Closed forms for bonds on the links of a lattice -/

section Lattice

variable [Fintype P] [Fintype E] [DecidableEq E] {K : S.KogutSusskind P H} {τ : ∀ v, AM v}
  {grp : H → E} {bond : E → UnitaryBond V n A} {μ : V → ℂ}
  (hb : K.HasUnitaryBonds τ grp bond μ)
  (hHB : IsSelfAdjoint (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2))
  (hHE : IsSelfAdjoint (S.electric K.electric))
  (hHM : IsSelfAdjoint (∑ v, S.matterEmb v (K.mass v)))
  {β ε M lam : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hlam0 : 0 ≤ lam)
  (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
  (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
  (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam)
  (hbl : ∀ e, K.bondLinks grp e = {e}) (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) {d : ℕ}
  (hdeg : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ 4 * (d - 1))
  {cls : E → Fin (2 * d)} (hm : IsMatchingSplitting (fun e ↦ (bond e).verts) cls)
include hb hHB hHE hHM hβ hε hE hB hμ hlam hbl hlinks hdeg hm

/-- **`firstordertrott` with explicit constants**: let every bond be the gauge–matter term of one
link, every plaquette have four links, every link lie in at most `4(d - 1)` plaquette terms, and
the `2d` classes of links be matchings, as on a hypercubic lattice in `d` dimensions with periodic
or open boundary conditions. Then `‖𝒰(t) - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ ε d_U +
M λ d_U + (2d - 1)/2 λ² d_U)` with `𝒩_links` the number of links. arXiv:1804.02082,
lines 567–573, with the gauge–matter constant `(2d - 1)/2` in place of the printed
`(2d - 1)/4`. The parts may be applied in any order `σ`. -/
theorem norm_exp_sub_trotter_fermionic_le_closedForm (σ : Equiv.Perm (Fin (2 * d + 3))) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        trotter (K.fermionicParts τ grp cls ∘ σ) t N‖ ≤
      t ^ 2 * Fintype.card E / N *
        (4 * (d - 1) * ε * β + lam * ε * Fintype.card n + M * lam * Fintype.card n +
          (2 * d - 1) / 2 * lam ^ 2 * Fintype.card n) := by
  refine (norm_exp_sub_trotter_fermionic_le_unitaryBond hb hHB hHE hHM hE hB hμ hlam cls σ
    t hN).trans ?_
  simp only [hbl, hlinks, Finset.card_singleton, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 := mul_le_mul_of_nonneg_left
    (card_plaquettes_le (fun p ↦ (K.plaquette p).2.links) cls hlinks hdeg)
    (by positivity : 0 ≤ 8 * β * ε)
  have h2 := mul_le_mul_of_nonneg_left hm.sum_card_meet_lt_le
    (by positivity : 0 ≤ lam ^ 2 * Fintype.card n)
  push_cast at h2 ⊢
  rw [show t ^ 2 * Fintype.card E / N * (4 * (d - 1) * ε * β + lam * ε * Fintype.card n +
      M * lam * Fintype.card n + (2 * d - 1) / 2 * lam ^ 2 * Fintype.card n) =
    t ^ 2 / (2 * N) * (2 * Fintype.card E * (4 * (d - 1) * ε * β + lam * ε * Fintype.card n +
      M * lam * Fintype.card n + (2 * d - 1) / 2 * lam ^ 2 * Fintype.card n)) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

include hM hlam0 in
/-- **`secondordertrott` with explicit constants**: under the hypotheses of
`norm_exp_sub_trotter_fermionic_le_closedForm`, and if the `2d` classes have equally many links or
`d ≤ 1`, `‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ d_U +
16 (d - 1) β² ε) + 2 ε M λ d_U + 2(4d - 1) ε λ² d_U² + ε² λ d_U + 4d M λ² d_U + M² λ d_U +
(2d - 1)((4d - 1)/3 + 1/2) λ³ d_U)`. These are all coefficients of arXiv:1804.02082,
lines 579–586: `32(d - 1)` of `β ε²` and `16(d - 1)²` of `β² ε` (lines 1159–1160),
`2(2(2d - 1) + 1)` of `ε λ²` and `1` of `ε² λ` (lines 1161–1162), `4d` of `M λ²` and `1` of `M² λ`
(lines 1163–1164), `(2d - 1)((4d - 1)/3 + 1/2)` of `λ³` (lines 1171–1180), plus the two triples
`8(d - 1) β ε λ` and `2 ε M λ` that the source omits. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_closedForm
    (hq : (∀ k, 2 * d * (Finset.univ.filter fun e ↦ cls e = k).card = Fintype.card E) ∨ d ≤ 1)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        symmetricTrotter (K.fermionicParts τ grp cls) t N‖ ≤
      |t| ^ 3 * Fintype.card E / (6 * N ^ 2) *
        ((d - 1) * (32 * β * ε ^ 2 + 8 * β * ε * lam * Fintype.card n +
            16 * (d - 1) * β ^ 2 * ε) +
          2 * ε * M * lam * Fintype.card n + 2 * (4 * d - 1) * ε * lam ^ 2 * Fintype.card n ^ 2 +
          ε ^ 2 * lam * Fintype.card n + 4 * d * M * lam ^ 2 * Fintype.card n +
          M ^ 2 * lam * Fintype.card n +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * lam ^ 3 * Fintype.card n) := by
  refine (norm_exp_sub_symmetricTrotter_fermionic_le_unitaryBond hb hHB hHE hHM hE hB hμ hlam cls
    hm.triangle t hN).trans ?_
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show K.bondLinks grp = fun e ↦ {e} from funext hbl]
  have h0 := nestedCommutatorSum_nestedWeight_le (fun p ↦ (K.plaquette p).2.links)
    (fun e ↦ (bond e).verts) cls hβ hε hM hlam0 (Nat.cast_nonneg (Fintype.card n)) hlinks hdeg hm
    (hq.imp id fun h ↦ by omega)
  have hP := card_plaquettes_le (fun p ↦ (K.plaquette p).2.links) cls hlinks hdeg
  have h1 := mul_le_mul_of_nonneg_left hP
    (by positivity : 0 ≤ 64 * β * ε ^ 2 + 16 * β * ε * lam * Fintype.card n)
  have h2 : (Fintype.card P : ℝ) * ((4 * (d - 1) : ℕ) : ℝ) ≤
      (d - 1) * Fintype.card E * (4 * (d - 1)) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : IsEmpty E := ⟨fun e ↦ (cls e).elim0⟩
      simp
    · push_cast [Nat.cast_sub hd]
      have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      exact mul_le_mul_of_nonneg_right hP (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * β ^ 2 * ε)
  rw [mul_div_right_comm, show |t| ^ 3 / (6 * N ^ 2) = |t| ^ 3 / (12 * N ^ 2) * 2 by ring,
    mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h0.trans ?_) (by positivity)
  push_cast at h3 ⊢
  linarith

end Lattice

end KogutSusskind

end GaugeSystem

end LGT
