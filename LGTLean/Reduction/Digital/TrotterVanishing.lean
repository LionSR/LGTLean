/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterSharpNested

/-!
# The vanishing nested commutators of the second-order Trotter error

The second-order bound
`KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_nestedCommutatorSum` counts every triple
`(a, b, c)` of local terms in which `a` meets `b` and `c` meets `a` or `b`.
Two families of these triples have vanishing nested commutators, and the count of
arXiv:1804.02082 (lines 1159–1180) leaves them out:

* **A plaquette, a link of it and a second plaquette** (line 1160). With commuting link entries
  the Wilson loops commute, and the Jacobi identity gives
  `[[B_p, E_e], B_{p'}] = [B_p, [E_e, B_{p'}]]`, which vanishes unless `e` lies on `p'`.
* **Three bonds** (line 1171). For bonds `l`, `l'` meeting at `u`, with other end points `x` and
  `y`, the commutator `[h_l, h_{l'}]` is the current of a bond between `x` and `y`
  (`exists_unitaryBondCurrent_eq_lie`), and `[[h_l, h_{l'}], h_c] = 0` for a bond `c` with no end
  point in `{x, y}` (`GaugeSystem.lie_lie_unitaryBondTerm_eq_zero`), such as a third bond at `u`.

The weights `KogutSusskind.vanishingNestedWeight` are those of `sharpNestedWeight` with zero on
these triples, and the second-order error is at most `|t|³/(12N²)` times their count
(`KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested`). The count is
evaluated on a regular lattice in `LGTLean.Reduction.Digital.TrotterCubic` and bounded on a
lattice with boundary in `LGTLean.Reduction.Digital.TrotterBoundary`; it gives the coefficients of
`secondordertrott` (lines 579–586).

**Local fix (omitted triples):** the count contains the triples `[[H_B, H_E], H_{GM}]` and
`[[H_E, H_{GM}], H_M]`, which the source omits and which do not vanish. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `secondordertrott`
(lines 579–586) and Appendix `App:error` (lines 1157–1182).

## Main definitions

* `LGT.GaugeSystem.KogutSusskind.IsVanishingTriple` — the triples left out by the source.
* `LGT.GaugeSystem.KogutSusskind.vanishingNestedWeight` — the sharp weights, zero on them.

## Main results

* `LGT.GaugeSystem.KogutSusskind.lie_lie_splitTerm_eq_zero` — their nested commutators vanish.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested` —
  the second-order error with these weights.
-/

open scoped Matrix.Norms.L2Operator

namespace LGT

namespace GaugeSystem

namespace KogutSusskind

/-! ### The weights -/

section Weight

variable {P E V L : Type*} [DecidableEq E] [DecidableEq V] (links : P → Finset E)
  (ends : L → Finset V)

/-- **The triples whose nested commutator vanishes**, left out by the count of
arXiv:1804.02082, lines 1159–1180: a plaquette `p`, a link `e` and a plaquette `p'` with `e` not
on `p'` (line 1160); three bonds `l`, `l'`, `l''` with no end point of `l''` in `l \ l'` or in
`l' \ l` (line 1171). Here `links p` are the links of the plaquette and `ends l` the end points
of the bond. -/
def IsVanishingTriple : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → Prop
  | .inl _, .inr (.inl e), .inl p' => e ∉ links p'
  | .inr (.inr (.inr l)), .inr (.inr (.inr l')), .inr (.inr (.inr l'')) =>
      Disjoint (ends l'') (ends l \ ends l') ∧ Disjoint (ends l'') (ends l' \ ends l)
  | _, _, _ => False

instance (a b c : P ⊕ E ⊕ V ⊕ L) : Decidable (IsVanishingTriple links ends a b c) := by
  rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;>
    rcases c with _ | _ | _ | _ <;> unfold IsVanishingTriple <;> infer_instance

variable [DecidableEq L] (β ε M lam d : ℝ)

/-- **The weights of the nested commutators, zero on the vanishing triples**: the weights
`sharpNestedWeight` of arXiv:1804.02082, lines 1157–1171, set to zero on the triples of
`IsVanishingTriple`, so that the count reproduces the sums of lines 1159–1180. -/
noncomputable def vanishingNestedWeight (a b c : P ⊕ E ⊕ V ⊕ L) : ℝ :=
  if IsVanishingTriple links ends a b c then 0 else sharpNestedWeight β ε M lam d a b c

end Weight

/-! ### The second-order error -/

section UnitaryBonds

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  {L : Type*} {grp : H → L} [DecidableEq L] {A : StarSubalgebra ℂ (Matrix m m ℂ)}
  [Fintype H] [DecidableEq E] {q : ℕ} (hτ : ∀ v, (S.matter v).IsJWString (τ v))
  (hc : ∀ v, (S.matter v).IsCAR)
  (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
  (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {μ : V → ℂ}
  (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (bond : L → UnitaryBond V n A)
  (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
  (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l') (cls : L → Fin q)
include hτ hc hA hbond hsimple

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The nested commutators of the vanishing triples vanish**: with commuting link entries,
`[[B_p, E_e], B_{p'}] = [B_p, [E_e, B_{p'}]] = 0` for `e` not on `p'` (arXiv:1804.02082,
line 1160), and `[[h_l, h_{l'}], h_{l''}] = 0` for unitary bonds `l`, `l'` of different classes
when `l''` has no end point in `l \ l'` or `l' \ l` (line 1171). -/
theorem lie_lie_splitTerm_eq_zero (hU : S.LinkEntriesCommute)
    (a b c : P ⊕ E ⊕ V ⊕ L) (hab : splitGroup cls a < splitGroup cls b)
    (h : IsVanishingTriple (fun p ↦ (K.plaquette p).2.links) (fun l ↦ (bond l).verts) a b c) :
    ⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c⁆ = 0 := by
  rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
    rcases c with p'' | e'' | v'' | l'' <;> simp only [IsVanishingTriple] at h
  · have hpp : Commute (K.splitTerm τ grp (.inl p)) (K.splitTerm τ grp (.inl p'')) :=
      ((hU.commute_wilsonLoop _ _).smul_left _).smul_right _
    have he : Commute (K.splitTerm τ grp (.inr (.inl e'))) (K.splitTerm τ grp (.inl p'')) :=
      K.commute_electric_magnetic h
    rw [lie_lie, hpp.lie_eq, he.lie_eq, lie_zero, lie_zero, sub_zero]
  · have hne : l ≠ l' := by
      rintro rfl
      exact lt_irrefl _ hab
    simp only [splitTerm, hbond]
    exact lie_lie_unitaryBondTerm_eq_zero hτ hc hA (fun h' ↦ hne (hsimple l l' h')) h.1 h.2

include hstar hmass

/-- **The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian, with the
nested commutators of the source.** Let every bond term be a unitary bond
`t_l ψ†_x W_l ψ_y + h.c.` with `|t_l| ≤ λ_{GM}` and coefficients in an algebra of coefficients;
let different bonds have different end points (`hsimple`) and three pairwise meeting bonds share
a vertex (`htri`, as on a bipartite graph; both hold for the links of the hypercubic lattice of
the source); let the mass terms be `μ_v N_v` with `|μ_v| ≤ M` and the link entries commute.
Then the symmetric product formula satisfies
`‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) Σ_{(a,b,c)} ν(a,b,c)`, the sum over the triples of
`ProductFormula.nestedCommutatorSum` for `TermsInteract`, with the weights
`vanishingNestedWeight`: `λ_{GM}³ d_U` for three bonds (arXiv:1804.02082, line 1171),
`M λ_{GM}² d_U` and `2 M λ_{GM}² d_U` for a mass and two bonds (line 1163), `M² λ_{GM} d_U` for two
masses and a bond (line 1164), `4 ε λ_{GM}² d_U²` and `4 ε² λ_{GM} d_U` for an electric term and two
bonds or a bond and two electric terms (lines 1160–1162), and zero on the triples of a plaquette, a
link and a second plaquette not containing the link (line 1160) and on the triples of bonds whose
third bond has no end point in the far end points of the first two (line 1171). The count of these
triples is that of lines 1159–1180. The only norm hypotheses are `‖E_e‖ ≤ ε`, `‖B_p‖ ≤ β`,
`|μ_v| ≤ M` and `|t_l| ≤ λ_{GM}`.

**Local fix (number of components, omitted triples):** the source's `d_U` is the number `card n`
of colour components at a vertex, and its constants are reproduced with this `d_U`; the triples
`[[H_E, H_{GM}], H_M]` and `[[H_B, H_E], H_{GM}]`, which the source omits, enter with
`2 ε M λ_{GM} d_U` and `4 β ε λ_{GM} d_U`. See `docs/paper-gaps/bzfc18_trotter_constants.tex`. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested [Fintype L] [Fintype E]
    [Fintype P] (htri : ∀ l l' l'', ¬Disjoint (bond l).verts (bond l').verts →
      ¬Disjoint (bond l).verts (bond l'').verts → ¬Disjoint (bond l').verts (bond l'').verts →
        ((bond l).verts ∩ (bond l').verts ∩ (bond l'').verts).Nonempty)
    (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian)
    {β ε M lam : ℝ} (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        ProductFormula.strangEvolution (K.splitting τ grp cls) (List.finRange _) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) *
        ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
          (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (fun l ↦ (bond l).verts)
            β ε M lam (Fintype.card n)) := by
  refine norm_exp_sub_symmetricTrotter_fermionic_le_nestedCommutatorSum cls _
    (fun a b ↦ K.commute_splitTerm_of_linkEntriesCommute τ grp hτ
      (fun v ↦ by rw [hmass]; exact (hτ v).commute_number.smul_left _) hU)
    (ProductFormula.forall_splitting.2
      ⟨hHB, hHE, hHM, isHermitian_gaugeMatter hstar hA bond hbond cls⟩)
    (fun a b c hab hac hr hs ↦ ?_) t hN
  rw [vanishingNestedWeight]
  split_ifs with h
  · rw [lie_lie_splitTerm_eq_zero hτ hc hA bond hbond hsimple cls hU a b c hab h, norm_zero]
  · exact norm_lie_lie_splitTerm_le_sharpNestedWeight hτ hc hstar hA hmass bond hbond hsimple cls
      htri hE hB hμ hlam a b c hab hac hr hs

end UnitaryBonds

end KogutSusskind

end GaugeSystem

end LGT
