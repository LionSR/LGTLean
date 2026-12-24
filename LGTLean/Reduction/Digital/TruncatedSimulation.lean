/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxCutoff
import LGTLean.Net.Leakage.DigitalSimulation
import LGTLean.Reduction.Digital.TrotterMatter

/-!
# The total error of a digital simulation of lattice gauge theory

Let `H = ∑_e H_E(e) + ∑_v H_M(v) + ∑_p (β_p tr W(p) + h.c.) + ∑_h (t_h ψ†_x W(h) ψ_y + h.c.)` be the
Hamiltonian of a lattice gauge theory with fermions on a finite lattice, with *all* values of the
flux: the gauge group is arbitrary, the electric energies are arbitrary functions of a charge `l_e ∈
ℤ` of the link (the flux for `U(1)`, twice the spin for `SU(2)`), the masses functions of the
occupations. A digital simulation makes two errors:

* the link variables are truncated at flux `Λ = k + m`;
* the evolution of the truncated Hamiltonian is replaced by `N` steps of a product formula `𝒮` of
  order `p` over parts of the Hamiltonian, each a sum of the terms above.

This file bounds their sum. Let every term act on at most `s` links and vertices, let the terms at
every link and at every vertex have total norm at most `χ` (`2 n |β_p|` for a loop, `n |t_h|` for a
hopping term, `n` the dimension of the representation), and let the electric energy of a link and
the mass energy of a vertex change by at most `d` when the charge changes by one *within the
cutoff*. For a state `x` of flux at most `k`

`‖e^{-iTH} x - 𝒮(T/N)^N x‖ ≤ (√|E| (χT)^{m+1}/(m+1)! + |E| (χT)^{m+2}/(m+2)! +
  γ^{p+1}/(p+1) T^{p+1}/N^p p! (2 s (χ + d))^p ∑_a c_a) ‖x‖`

(`LGT.GaugeSystem.IsUnitary.norm_sub_formula_pow_le`), and the error is at most `ε ‖x‖` for

`m + 1 ≥ e² χT`, `m + 1 ≥ log(4 |E| / ε)`, `N ≥ (2 C T^{p+1} / ε)^{1/p}`

(`LGT.GaugeSystem.IsUnitary.norm_sub_formula_pow_le_of_le`), with `C` the constant of the second
part. The electric energy `(g²/2) l²` has norm `(g²/2) Λ²`, but enters only through
`d = (g²/2)(2Λ - 1)`.

The two errors are bounded separately (`LGT.GaugeSystem.IsUnitary.truncation_links` and
`LGT.GaugeSystem.IsUnitary.norm_formula_pow_truncated_le`) and added by the triangle inequality; the
violation of the Gauss law by an approximate implementation of the parts can be added in the same
way.

**Scope restriction (paths):** closed paths and hopping paths use no link twice, and hopping paths
join different vertices, as do plaquettes and links of a lattice of length at least two in every
direction.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
954–971 (`thm:truncate_ham`) for the truncation, and lines 1187–1380 for the combination with
product formulas, there for bosons coupled to fermions and with asymptotic constants; for lattice
gauge theories the source uses another algorithm (lines 1095–1150). Childs, Su, Tran, Wiebe and Zhu,
arXiv:1912.08854, `theory.tex`, lines 268–291, for the product formula. The bound for lattice gauge
theories is in neither.

## Main definitions

* `LGT.GaugeSystem.IsSiteHeight` — functions of the basis states changed only by the matter of one
  vertex, such as occupation numbers.
* `LGT.GaugeSystem.termSites` — the links and vertices of a term.

## Main results

* `LGT.GaugeSystem.IsUnitary.integerCharges`, `LGT.GaugeSystem.IsUnitary.chargeTerms` — the terms
  of the Hamiltonian change charges by at most one, and terms without a common link or vertex
  commute.
* `LGT.GaugeSystem.IsUnitary.norm_formula_pow_truncated_le` — the error of the product formula.
* `LGT.GaugeSystem.IsUnitary.norm_sub_formula_pow_le` — the total error.
* `LGT.GaugeSystem.IsUnitary.norm_sub_formula_pow_le_of_le`,
  `LGT.GaugeSystem.IsUnitary.norm_sub_suzuki_pow_le_of_le` — the choice of parameters, for any
  formula and for Suzuki's formulas.
* `LGT.GaugeSystem.IsCutoffOf.existsUnique_isGeneratedBy_part` — the evolutions of the parts.
-/

open Matrix ManyBody ProductFormula
open scoped lp Nat

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL AL' : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ e, Ring (AL' e)] [∀ e, Algebra ℂ (AL' e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M]
  {S' : GaugeSystem Λ D AL' AM (Module.End ℂ M)} (S : GaugeSystem Λ D AL AM (Module.End ℂ M))
  (τ : ∀ v, AM v) (b : Module.Basis κ ℂ M)

/-! ### Charges of the vertices -/

/-- **A height of the vertices**: `f v` is raised by at most one by the creation and annihilation
operators at `v`, and not by the matter of other vertices, the strings and the links. -/
structure IsSiteHeight [DecidableEq V] (f : V → κ → ℕ) : Prop where
  /-- The link variables. -/
  link : ∀ v e i j, RaisesBy b (f v) 0 (S.U e i j)
  /-- The reverse link variables. -/
  link_rev : ∀ v e i j, RaisesBy b (f v) 0 (S.Urev e i j)
  /-- The creation operators. -/
  creation : ∀ v v' a, RaisesBy b (f v) (if v' = v then 1 else 0) (S.creation v' a)
  /-- The annihilation operators. -/
  annihilation : ∀ v v' a, RaisesBy b (f v) (if v' = v then 1 else 0) (S.annihilation v' a)
  /-- The strings. -/
  string : ∀ v v', RaisesBy b (f v) 0 (S.matterEmb v' (τ v'))

namespace IsSiteHeight

variable {S τ b} [DecidableEq V] {f : V → κ → ℕ} (hf : S.IsSiteHeight τ b f)

include hf

theorem raisesBy_wilsonLine (v : V) : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    RaisesBy b (f v) 0 (S.wilsonLine p i j)
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · exact RaisesBy.one
    · exact RaisesBy.zero
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward]
    exact RaisesBy.matrix_mul (hf.link v e) (raisesBy_wilsonLine v p) i j
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward]
    exact RaisesBy.matrix_mul (hf.link_rev v e) (raisesBy_wilsonLine v p) i j

/-- Loops do not change the matter. -/
theorem raisesBy_wilsonLoop (v : V) {x : V} (p : Λ.Path x x) :
    RaisesBy b (f v) 0 (S.wilsonLoop p) :=
  RaisesBy.sum _ fun i _ ↦ hf.raisesBy_wilsonLine v p i i

theorem raisesBy_jwStringOn (v : V) (s : Finset V) :
    RaisesBy b (f v) 0 (S.jwStringOn τ s) := by
  induction s using Finset.induction_on with
  | empty => rw [jwStringOn_empty]; exact RaisesBy.one
  | insert a s ha ih =>
    rw [Finset.insert_eq, S.jwStringOn_union τ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton]
    exact (hf.string v a).mul ih

/-- A hopping term changes the height of its two end points by at most one. -/
theorem raisesBy_fermionHopping [LinearOrder V] [Fintype V] (v : V) {x y : V}
    (p : Λ.Path x y) :
    RaisesBy b (f v) ((if x = v then 1 else 0) + if y = v then 1 else 0)
      (S.fermionHopping τ p) := by
  simp only [fermionHopping, dotProduct, mulVec]
  exact RaisesBy.sum _ fun i _ ↦ ((((hf.raisesBy_jwStringOn v _).mul (hf.creation v x i)).mul
    (RaisesBy.sum _ fun j _ ↦ (hf.raisesBy_wilsonLine v p i j).mul
      ((hf.raisesBy_jwStringOn v _).mul (hf.annihilation v y j))))).mono (by omega)

end IsSiteHeight

/-! ### The support of the terms -/

section Sites

variable [DecidableEq V] [DecidableEq E] {P H : Type*} (plaq : P → Σ x : V, Λ.Path x x)
  (hop : H → Σ x y : V, Λ.Path x y)

/-- **The links and vertices of a term**: the links of a loop; the links and the two ends of a
hopping path. -/
def termSites : P ⊕ H → Finset (E ⊕ V) :=
  Sum.elim (fun p ↦ (plaq p).2.links.disjSum ∅)
    fun h ↦ (hop h).2.2.links.disjSum {(hop h).1, (hop h).2.1}

variable [Fintype P] [Fintype H]

theorem mem_fluxTermsAt_iff {a : P ⊕ H} {e : E} :
    a ∈ fluxTermsAt plaq hop e ↔ Sum.inl e ∈ termSites plaq hop a := by
  rcases a with p | p <;> simp [fluxTermsAt, termSites, Lattice.Path.mem_links_iff]

/-- The total change of the energies under one term, if each changes by at most `δ` and the term
acts on at most `s` links and vertices. -/
theorem sum_energyChange_le [Fintype E] [Fintype V] [DecidableEq P] [DecidableEq H] {s : ℕ}
    (hs : ∀ a, (termSites plaq hop a).card ≤ s) {δ : ℝ} (hδ0 : 0 ≤ δ) (a : P ⊕ H) :
    ∑ i with a ∈ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a, δ ≤ s * δ := by
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (le_of_eq ?_) (hs a))) hδ0
  congr 1; ext i; simp

/-- The total norm of the terms sharing a link or a vertex with a given one, from the total norm of
the terms at every link and at every vertex. -/
theorem sum_not_disjoint_le {c : P ⊕ H → ℝ} (hc : ∀ a, 0 ≤ c a) {χ : ℝ}
    (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, c a ≤ χ) (hχ0 : 0 ≤ χ) {s : ℕ}
    (hs : ∀ a, (termSites plaq hop a).card ≤ s) (a : P ⊕ H) :
    ∑ a' with ¬Disjoint (termSites plaq hop a) (termSites plaq hop a'), c a' ≤ s * χ := by
  calc _ ≤ ∑ a', ∑ i ∈ termSites plaq hop a, if i ∈ termSites plaq hop a' then c a' else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun a' _ ↦ ?_
        by_cases h : Disjoint (termSites plaq hop a) (termSites plaq hop a')
        · rw [ite_eq_right (not_not.2 h)]
          refine Finset.sum_nonneg fun i _ ↦ ?_
          split_ifs
          exacts [hc a', le_rfl]
        · rw [ite_eq_left h]
          obtain ⟨i, h1, h2⟩ := Finset.not_disjoint_iff.1 h
          refine le_trans (by rw [ite_eq_left h2]) (Finset.single_le_sum
            (f := fun i ↦ if i ∈ termSites plaq hop a' then c a' else 0) (fun i _ ↦ ?_) h1)
          split_ifs
          exacts [hc a', le_rfl]
    _ = ∑ i ∈ termSites plaq hop a, ∑ a' with i ∈ termSites plaq hop a', c a' := by
        rw [Finset.sum_comm]; simp only [Finset.sum_filter]
    _ ≤ ∑ i ∈ termSites plaq hop a, χ := Finset.sum_le_sum fun i _ ↦ hχ i
    _ ≤ s * χ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hs a)) hχ0

variable [Fintype E] (β : P → ℂ) (t : E → ℂ)

omit [Fintype P] [Fintype E] in
/-- When the fermions hop along the links, the terms act on at most `s` links and vertices for
loops of at most `s ≥ 3` links. -/
theorem card_termSites_linkPath_le {s : ℕ} (hs : 3 ≤ s) (hlen : ∀ p, (plaq p).2.links.card ≤ s)
    (a : P ⊕ E) : (termSites plaq Λ.linkPath a).card ≤ s := by
  rcases a with p | e
  · simp only [termSites, Sum.elim_inl, Finset.card_disjSum, Finset.card_empty, add_zero]
    exact hlen p
  · simp only [termSites, Sum.elim_inr, Finset.card_disjSum]
    refine le_trans (Nat.add_le_add ?_ Finset.card_le_two) hs
    simp [Lattice.linkPath, Lattice.Path.links]

omit [DecidableEq n] in
/-- When the fermions hop along the links, the total norm of the terms is
`n (2 ∑_{p ∋ e} |β_p| + |t_e|)` at a link and `n ∑_{e ∋ v} |t_e|` at a vertex. -/
theorem sum_fluxTermBound_linkPath (i : E ⊕ V) :
    ∑ a with i ∈ termSites plaq Λ.linkPath a, fluxTermBound n β t a =
      Sum.elim (fun e ↦ Fintype.card n * (2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ + ‖t e‖))
        (fun v ↦ Fintype.card n * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖) i := by
  rcases i with e | v
  · refine Eq.trans ?_ (fluxConstant_linkPath plaq β t e)
    rw [← sum_fluxTermsAt]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp [mem_fluxTermsAt_iff]
  · rw [Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inr, Finset.mul_sum, Finset.sum_filter]
    simp [termSites, fluxTermBound, Lattice.linkPath, eq_comm]

omit [DecidableEq n] in
/-- A uniform bound for `LGT.GaugeSystem.sum_fluxTermBound_linkPath`. -/
theorem sum_fluxTermBound_linkPath_le {χ : ℝ}
    (hχE : ∀ e, Fintype.card n * (2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ + ‖t e‖) ≤ χ)
    (hχV : ∀ v, Fintype.card n * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) (i : E ⊕ V) :
    ∑ a with i ∈ termSites plaq Λ.linkPath a, fluxTermBound n β t a ≤ χ := by
  rw [sum_fluxTermBound_linkPath]
  rcases i with e | v
  exacts [hχE e, hχV v]

omit [DecidableEq V] [DecidableEq E] [DecidableEq n] in
theorem sum_fluxTermBound : ∑ a, fluxTermBound n β t a =
    Fintype.card n * (2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖) := by
  rw [Fintype.sum_sum_type, mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
    mul_comm (Fintype.card n : ℝ) 2]
  rfl

end Sites

/-! ### The terms of the Hamiltonian change charges by at most one -/

namespace IsUnitary

variable {S τ b} [LinearOrder V] [Fintype V] [DecidableEq E] {P H : Type*} [Fintype P] [Fintype H]
  (h : S.IsUnitary τ b) {f : E → κ → ℕ} (hf : S.IsFluxHeight b f) {qE : E → κ → ℤ}
  (hqE : ∀ c : ℤ, S.IsFluxHeight b fun e k ↦ (qE e k - c).natAbs) {qV : V → κ → ℤ}
  (hqV : ∀ c : ℤ, S.IsSiteHeight τ b fun v k ↦ (qV v k - c).natAbs)
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
  (hne : ∀ p, (hop p).1 ≠ (hop p).2.1)

omit h [Fintype P] [Fintype H] [DecidableEq E] in
/-- The terms change a height of the vertices only at their end points, and by at most one. -/
theorem raisesBy_fluxTerms_site [DecidableEq E] {g : V → κ → ℕ} (hg : S.IsSiteHeight τ b g)
    (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) (v : V) (a : P ⊕ H) :
    RaisesBy b (g v) (if Sum.inr v ∈ termSites plaq hop a then 1 else 0)
      (fluxTerms S τ plaq β hop t a) := by
  rcases a with p | p
  · refine (((hg.raisesBy_wilsonLoop v _).smul _).add
      ((hg.raisesBy_wilsonLoop v _).smul _)).mono (Nat.zero_le _)
  · refine (((hg.raisesBy_fermionHopping v _).mono ?_).smul _).add
      (((hg.raisesBy_fermionHopping v _).mono ?_).smul _) <;>
    · have := hne p
      simp only [termSites, Sum.elim_inr, Finset.inr_mem_disjSum, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs <;> simp_all

omit h [Fintype P] [Fintype H] in
/-- Terms without a common link or vertex commute. -/
theorem commute_fluxTerms (hτ : ∀ v, (S.matter v).IsJWString (τ v)) {a a' : P ⊕ H}
    (haa : Disjoint (termSites plaq hop a) (termSites plaq hop a')) :
    Commute (fluxTerms S τ plaq β hop t a) (fluxTerms S τ plaq β hop t a') := by
  have hr : ∀ {x y : V} (p : Λ.Path x y), p.reverse.links = p.links := fun p ↦ by
    ext e
    rw [Lattice.Path.mem_links_iff, Lattice.Path.mem_links_iff, Lattice.Path.linkList_reverse,
      List.mem_reverse]
  have hadd : ∀ {A B A' B' : Module.End ℂ M} (c d c' d' : ℂ), Commute A A' → Commute A B' →
      Commute B A' → Commute B B' → Commute (c • A + d • B) (c' • A' + d' • B') :=
    fun c d c' d' h1 h2 h3 h4 ↦
      (((h1.smul_right c').add_right (h2.smul_right d')).smul_left c).add_left
        (((h3.smul_right c').add_right (h4.smul_right d')).smul_left d)
  have hl : Disjoint (termSites plaq hop a).toLeft (termSites plaq hop a').toLeft := by
    rw [Finset.disjoint_left] at haa ⊢
    exact fun e h1 h2 ↦ haa (Finset.mem_toLeft.1 h1) (Finset.mem_toLeft.1 h2)
  have hv : Disjoint (termSites plaq hop a).toRight (termSites plaq hop a').toRight := by
    rw [Finset.disjoint_left] at haa ⊢
    exact fun e h1 h2 ↦ haa (Finset.mem_toRight.1 h1) (Finset.mem_toRight.1 h2)
  rcases a with p | p <;> rcases a' with q | q <;>
    simp only [termSites, Sum.elim_inl, Sum.elim_inr, Finset.toLeft_disjSum,
      Finset.toRight_disjSum] at hl hv
  · refine hadd _ _ _ _ ?_ ?_ ?_ ?_ <;>
      exact S.commute_wilsonLoop_wilsonLoop (by simpa only [hr] using hl)
  · refine hadd _ _ _ _ ?_ ?_ ?_ ?_ <;>
      exact S.commute_wilsonLoop_fermionHopping τ _ _ (by simpa only [hr] using hl)
  · refine hadd _ _ _ _ ?_ ?_ ?_ ?_ <;>
      exact (S.commute_wilsonLoop_fermionHopping τ _ _ (by simpa only [hr] using hl.symm)).symm
  · have hv' : Disjoint ({(hop p).2.1, (hop p).1} : Finset V) {(hop q).1, (hop q).2.1} := by
      rwa [Finset.pair_comm]
    refine hadd _ _ _ _ (S.commute_fermionHopping_fermionHopping τ hτ _ _ hv hl)
      (S.commute_fermionHopping_fermionHopping τ hτ _ _ ?_ (by simpa only [hr] using hl))
      (S.commute_fermionHopping_fermionHopping τ hτ _ _ hv' (by simpa only [hr] using hl))
      (S.commute_fermionHopping_fermionHopping τ hτ _ _ ?_ (by simpa only [hr] using hl))
    · rwa [Finset.pair_comm (hop q).2.1]
    · rwa [Finset.pair_comm (hop q).2.1]

include h hqE hqV hplaq hhop hne

omit h [Fintype P] [Fintype H] in
/-- **The charges of lattice gauge theory**: the loop and hopping terms change the charges of the
links and vertices on which they act by at most one and the other charges not at all. -/
theorem integerCharges [Fintype P] [Fintype H] (F : E ⊕ V → ℤ → ℝ) :
    IntegerCharges b (fluxTerms S τ plaq β hop t) (fun i k ↦ F i (Sum.elim qE qV i k))
      (Sum.elim qE qV) F (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) := by
  have key : ∀ (i : E ⊕ V) (c : ℤ) (a : P ⊕ H), RaisesBy b
      (fun k ↦ (Sum.elim qE qV i k - c).natAbs) (if i ∈ termSites plaq hop a then 1 else 0)
      (fluxTerms S τ plaq β hop t a) := by
    rintro (e | v) c a
    · have h1 := isHeight (τ := τ) plaq β hop t (hqE c) hplaq hhop e
      split_ifs with ha
      · exact h1.le_of_mem a ((mem_fluxTermsAt_iff plaq hop).2 ha)
      · exact fun k j hj ↦
          h1.le_of_notMem a (fun h2 ↦ ha ((mem_fluxTermsAt_iff plaq hop).1 h2)) k j hj
    · exact raisesBy_fluxTerms_site plaq β hop t (hqV c) hne v a
  exact
    { eq_charge := fun _ _ ↦ rfl
      charge_le := fun i a k j hj ↦ by
        have h1 := key i (Sum.elim qE qV i k) a k j hj
        have h2 : (if i ∈ termSites plaq hop a then 1 else 0) ≤ 1 := by split_ifs <;> simp
        simp only [sub_self, Int.natAbs_zero, zero_add] at h1
        have h3 := h1.trans h2
        rw [Int.abs_eq_natAbs]; exact_mod_cast h3
      charge_eq := fun i a ha k j hj ↦ by
        have h1 := key i (Sum.elim qE qV i k) a k j hj
        rw [ite_eq_right (by simpa using ha)] at h1
        simp only [sub_self, Int.natAbs_zero, zero_add, Nat.le_zero, Int.natAbs_eq_zero] at h1
        omega }

include hf

/-- **The terms of lattice gauge theory**: the loop and hopping terms, of norms `2 n |β_p|` and
`n |t_h|`, change only the energies of the links and vertices on which they act, and terms without a
common link or vertex commute. The energies are functions `F` of the charges. -/
theorem chargeTerms {D₀ : E ⊕ V → Module.End ℂ M} {F : E ⊕ V → ℤ → ℝ}
    (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k) :
    ChargeTerms b D₀ (fluxTerms S τ plaq β hop t) (fluxTermBound n β t)
      (fun i k ↦ F i (Sum.elim qE qV i k))
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) f (fluxTermsAt plaq hop)
      (fun a a' ↦ ¬Disjoint (termSites plaq hop a) (termSites plaq hop a')) := by
  have hdiag := h.isDiagonalAddTerms plaq β hop t (D₀ := 0) (ω := 0) (fun k ↦ by simp) hhop hne
  have hq := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  exact
    { diag := hD
      nonneg := hdiag.nonneg
      bounded := hdiag.bounded
      symm := hdiag.symm
      energy_eq := fun i a ha k j hj ↦ congrArg (F i) (hq.charge_eq i a ha k j hj)
      height := fun e ↦ isHeight plaq β hop t hf hplaq hhop e
      commute := fun a a' haa ↦ commute_fluxTerms plaq β hop t h.string (not_not.1 haa)
      notMem_energy := fun a a' haa i h1 h2 ↦
        Finset.disjoint_left.1 (not_not.1 haa) (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      notMem_height := fun a a' haa e h1 h2 ↦ Finset.disjoint_left.1 (not_not.1 haa)
        ((mem_fluxTermsAt_iff plaq hop).1 h1) ((mem_fluxTermsAt_iff plaq hop).1 h2) }

/-! ### The errors -/

variable {k m : ℕ} (hc : S'.IsCutoffOf S b f (k + m)) {D₀ : E ⊕ V → Module.End ℂ M}
  {F : E ⊕ V → ℤ → ℝ} (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k)
  [Fintype E] {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ) {s : ℕ}
  (hs : ∀ a, (termSites plaq hop a).card ≤ s) {d : ℝ} (hd0 : 0 ≤ d)
  (hd : ∀ i j j', (∀ e, f e j ≤ k + m) → (∀ e, f e j' ≤ k + m) →
    Sum.elim qE qV i j = Sum.elim qE qV i j' + 1 →
      |F i (Sum.elim qE qV i j) - F i (Sum.elim qE qV i j')| ≤ d)
  {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ H → K)
  {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D₀ i +
    ∑ a with grp a = κ, fluxTerms S' τ plaq β hop t a))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
include hc hD hχ0 hχ hs hd0 hd hW hγ hl hp hS

/-- **The error of a product formula for lattice gauge theory with truncated links.** Let `U'` be
the unitary group of the Hamiltonian with link variables truncated at flux `Λ = k + m`, and `𝒮` a
product formula of order `p ≥ 1` over any grouping of its terms, with `∑_{j : κ_j = κ} |a_j| ≤ γ`
for every group. If the terms at every link and at every vertex have total norm at most `χ`, every
term has at most `s` links and vertices, and the electric and mass energies change by at most `d`
when a charge changes by one within the cutoff, then for states `x` of flux at most `Λ`
`‖U'(T) x - 𝒮(T/N)^N x‖ ≤ γ^{p+1}/(p+1) |T|^{p+1}/N^p p! (2 s (χ + d))^p ∑_a c_a ‖x‖`,
with `c_a = 2 n |β_p|` for the loops and `n |t_h|` for the hopping terms. -/
theorem norm_formula_pow_truncated_le {U' : UnitaryFlow ℓ²(κ, ℂ)}
    (hU' : IsGeneratedBy b U' (∑ i, D₀ i + ∑ a, fluxTerms S' τ plaq β hop t a)) (T : ℝ) {N : ℕ}
    (hN : 0 < N) {x : ℓ²(κ, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k + m) :
    ‖U' T x - (UnitaryFlow.formula W l (T / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
        (p ! * (2 * (s * χ + s * d)) ^ p * ∑ a, fluxTermBound n β t a) * ‖x‖ := by
  classical
  have hT := h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD
  simp only [hc.fluxTerms_eq h hf plaq β hop t hplaq hhop] at hU' hW
  exact hT.norm_sub_formula_pow_le (d := fun _ ↦ d) (g := s * χ) (δ := s * d) (fun _ ↦ hd0)
    (fun i a _ j j' hj hj' h1 ↦ (integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne
      F).abs_sub_le (p := fun j ↦ ∀ e, f e j ≤ k + m) (fun _ ↦ hd0) hd i a hj hj' h1)
    (sum_not_disjoint_le plaq hop hT.nonneg hχ hχ0 hs) (sum_energyChange_le plaq hop hs hd0) grpD
    grp hW hU' hγ hl hp hS T hN hx

/-- **The total error of a digital simulation of lattice gauge theory.** Let `U` be the unitary
group of the Hamiltonian with all values of the flux. Cut the link variables off at flux `k + m` and
apply `N` steps of a product formula of order `p` over any grouping of the terms, under the
hypotheses of `LGT.GaugeSystem.IsUnitary.norm_formula_pow_truncated_le`. For a state `x` of flux at
most `k` on every link
`‖U(T) x - 𝒮(T/N)^N x‖ ≤ (√|E| (χ|T|)^{m+1}/(m+1)! + |E| (χ|T|)^{m+2}/(m+2)! +
  γ^{p+1}/(p+1) |T|^{p+1}/N^p p! (2 s (χ + d))^p ∑_a c_a) ‖x‖`. -/
theorem norm_sub_formula_pow_le {U : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a)) (T : ℝ) {N : ℕ}
    (hN : 0 < N) {x : ℓ²(κ, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) :
    ‖U T x - (UnitaryFlow.formula W l (T / N) ^ N) x‖ ≤
      (√(Fintype.card E) * ((χ * |T|) ^ (m + 1) / (m + 1)!) +
          Fintype.card E * ((χ * |T|) ^ (m + 2) / (m + 2)!) +
        γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
          (p ! * (2 * (s * χ + s * d)) ^ p * ∑ a, fluxTermBound n β t a)) * ‖x‖ := by
  have hdiag : ∀ k, (∑ i, D₀ i) (b k) =
      ((∑ i, F i (Sum.elim qE qV i k) : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [LinearMap.sum_apply, hD, Finset.sum_smul, Complex.ofReal_sum]
  obtain ⟨U', hU', -⟩ := hc.existsUnique_isGeneratedBy h hf plaq β hop t hplaq hhop hdiag
  have h1 := h.truncation_links hf hc plaq β hop t hplaq hhop hne hdiag hU hU' hχ0
    (fun e ↦ (sum_fluxTermsAt plaq β hop t e).symm.trans_le (le_of_eq_of_le
      (Finset.sum_congr (by ext a; simp [mem_fluxTermsAt_iff]) fun _ _ ↦ rfl) (hχ (.inl e)))) hx T
  have h2 := h.norm_formula_pow_truncated_le hf hqE hqV plaq β hop t hplaq hhop hne hc hD hχ0 hχ hs
    hd0 hd grpD grp hW hγ hl hp hS hU' T hN
    fun e ↦ monotone_cutoffSpace (f e) (Nat.le_add_right k m) (hx e)
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

/-- **The cost of a digital simulation of lattice gauge theory with error `ε`.** In the situation of
`LGT.GaugeSystem.IsUnitary.norm_sub_formula_pow_le`, let
`C = γ^{p+1}/(p+1) p! (2 s (χ + d))^p ∑_a c_a`. The error is at most `ε ‖x‖` if the cutoff is
`k + m` with `m + 1 ≥ e² χ|T|` and `m + 1 ≥ log(4 |E| / ε)`, and the number of steps satisfies
`N ≥ (2 C |T|^{p+1} / ε)^{1/p}`. -/
theorem norm_sub_formula_pow_le_of_le {U : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a)) {T ε : ℝ}
    (hε : 0 < ε) (hm : Real.exp 2 * (χ * |T|) ≤ m + 1)
    (hm' : Real.log (4 * Fintype.card E / ε) ≤ m + 1) {N : ℕ} (hN : 0 < N)
    (hN' : (2 * (γ ^ (p + 1) / (p + 1) *
      (p ! * (2 * (s * χ + s * d)) ^ p * ∑ a, fluxTermBound n β t a)) * |T| ^ (p + 1) / ε) ^
        (1 / (p : ℝ)) ≤ N) {x : ℓ²(κ, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) :
    ‖U T x - (UnitaryFlow.formula W l (T / N) ^ N) x‖ ≤ ε * ‖x‖ := by
  refine (h.norm_sub_formula_pow_le hf hqE hqV plaq β hop t hplaq hhop hne hc hD hχ0 hχ hs
    hd0 hd grpD grp hW hγ hl hp hS hU T hN hx).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  have hsum : 0 ≤ ∑ a, fluxTermBound n β t a := Finset.sum_nonneg fun a _ ↦
    (h.chargeTerms hf hqE hqV plaq β hop t hplaq hhop hne hD).nonneg a
  have h1 := truncation_bound_le (mul_nonneg hχ0 (abs_nonneg T)) hε (Fintype.card E) hm hm'
  have h2 := steps_bound_le hp (C := γ ^ (p + 1) / (p + 1) *
    (p ! * (2 * (s * χ + s * d)) ^ p * ∑ a, fluxTermBound n β t a)) (by positivity)
    (s := |T| ^ (p + 1)) (by positivity) hε hN hN'
  calc _ = √(Fintype.card E) * ((χ * |T|) ^ (m + 1) / (m + 1)!) +
          Fintype.card E * ((χ * |T|) ^ (m + 2) / (m + 2)!) +
        γ ^ (p + 1) / (p + 1) * (p ! * (2 * (s * χ + s * d)) ^ p * ∑ a, fluxTermBound n β t a) *
          (|T| ^ (p + 1) / N ^ p) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

omit hW hγ hl hp hS in
/-- **The cost of a digital simulation with Suzuki's formulas.** In the situation of
`LGT.GaugeSystem.IsUnitary.norm_sub_formula_pow_le`, let `𝒮` be Suzuki's formula of order `2j + 2`
over the parts, in any order of the parts, and
`C = (7/3)^{j(2j+3)}/(2j+3) (2j+2)! (2 s (χ + d))^{2j+2} ∑_a c_a`. The error is at most `ε ‖x‖` if
the cutoff is `k + m` with `m + 1 ≥ e² χ|T|` and `m + 1 ≥ log(4 |E| / ε)`, and
`N ≥ (2 C |T|^{2j+3} / ε)^{1/(2j+2)}`. -/
theorem norm_sub_suzuki_pow_le_of_le
    (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D₀ i +
      ∑ a with grp a = κ, fluxTerms S' τ plaq β hop t a)) {order : List K}
    (horder : order.Perm Finset.univ.toList) (j : ℕ) {U : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a)) {T ε : ℝ}
    (hε : 0 < ε) (hm : Real.exp 2 * (χ * |T|) ≤ m + 1)
    (hm' : Real.log (4 * Fintype.card E / ε) ≤ m + 1) {N : ℕ} (hN : 0 < N)
    (hN' : (2 * (((7 / 3 : ℝ) ^ j) ^ (2 * j + 3) / (2 * j + 3) *
      ((2 * j + 2)! * (2 * (s * χ + s * d)) ^ (2 * j + 2) * ∑ a, fluxTermBound n β t a)) *
        |T| ^ (2 * j + 3) / ε) ^ (1 / (2 * j + 2 : ℝ)) ≤ N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) :
    ‖U T x - (UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x‖ ≤ ε * ‖x‖ := by
  have hcount : ∀ i, order.count i = 1 := fun i ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ i))]
  refine h.norm_sub_formula_pow_le_of_le hf hqE hqV plaq β hop t hplaq hhop hne hc hD hχ0 hχ hs
    hd0 hd grpD grp hW (γ := (7 / 3) ^ j) (by positivity)
    (fun i ↦ by simpa [hcount i] using weight_suzukiList_le order j i) (p := 2 * j + 2) (by omega)
    (fun A ↦ by simpa only [gen_eq_sum A horder] using isOrder_suzukiList A order j) hU hε hm hm'
    hN ?_ hx
  push_cast
  simpa only [show 2 * j + 2 + 1 = 2 * j + 3 by ring,
    show (2 * (j : ℝ) + 2 + 1) = 2 * j + 3 by ring] using hN'

end IsUnitary

/-- **The parts of the Hamiltonian with truncated links generate unitary groups**, each exactly one,
for every grouping of the diagonal and the other terms. -/
theorem IsCutoffOf.existsUnique_isGeneratedBy_part {b : Module.Basis κ ℂ M} {τ : ∀ v, AM v}
    {S : GaugeSystem Λ D AL AM (Module.End ℂ M)} {f : E → κ → ℕ} {N : ℕ}
    (hc : S'.IsCutoffOf S b f N) [DecidableEq E] (h : S.IsUnitary τ b) (hf : S.IsFluxHeight b f)
    [LinearOrder V] [Fintype V] {P H : Type*} [Fintype P] [Fintype H]
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
    {I : Type*} [Fintype I] {D₀ : I → Module.End ℂ M} {ω : I → κ → ℝ}
    (hD : ∀ i k, D₀ i (b k) = (ω i k : ℂ) • b k) {K : Type*} [DecidableEq K] (grpD : I → K)
    (grp : P ⊕ H → K) (j : K) :
    ∃! U, IsGeneratedBy b U (∑ i with grpD i = j, D₀ i +
      ∑ a with grp a = j, fluxTerms S' τ plaq β hop t a) := by
  have h1 : ∑ a with grp a = j, fluxTerms S' τ plaq β hop t a =
      ∑ a, fluxTerms S' τ plaq (fun p ↦ if grp (.inl p) = j then β p else 0) hop
        (fun p ↦ if grp (.inr p) = j then t p else 0) a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases a with p | p <;> simp only [fluxTerms, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      simp
  rw [h1]
  exact hc.existsUnique_isGeneratedBy h hf plaq _ hop _ hplaq hhop
    (ω := fun k ↦ ∑ i with grpD i = j, ω i k) fun k ↦ by
      simp only [LinearMap.sum_apply, hD, Finset.sum_smul, Complex.ofReal_sum]

/-! ### Tensor products of link and matter spaces -/

section Tensor

open scoped TensorProduct

variable [DecidableEq V] [DecidableEq E] {ML : E → Type*} {MM : V → Type*}
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End ℂ (ML e)))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) [Finite V] [Finite E]
  {XL : E → Type*} {XM : V → Type*} (bM : ∀ v, Module.Basis (XM v) ℂ (MM v))
  (bL : ∀ e, Module.Basis (XL e) ℂ (ML e))

/-- **A height of the matter in a tensor product**: a function of the basis of every matter space
that the creation and annihilation operators raise by at most one and the string not at all. -/
theorem isSiteHeight_tensor {τ : ∀ v, Module.End ℂ (MM v)} {f : ∀ v, XM v → ℕ}
    (hψdag : ∀ v a, RaisesBy (bM v) (f v) 1 ((matter v).ψdag a))
    (hψ : ∀ v a, RaisesBy (bM v) (f v) 1 ((matter v).ψ a))
    (hτ : ∀ v, RaisesBy (bM v) (f v) 0 (τ v)) :
    (GaugeSystem.tensor Λ link matter).IsSiteHeight τ (productBasis bM bL)
      fun v q ↦ f v (q.1 v) where
  link v e i j := (isFactorAction_linkEmb Λ link matter bM bL e).raisesBy_zero (fun _ _ ↦ rfl) _
  link_rev v e i j :=
    (isFactorAction_linkEmb Λ link matter bM bL e).raisesBy_zero (fun _ _ ↦ rfl) _
  creation v v' a := by
    split_ifs with h
    · subst h
      exact (isFactorAction_matterEmb Λ link matter bM bL v').raisesBy (hψdag v' a)
    · exact (isFactorAction_matterEmb Λ link matter bM bL v').raisesBy_zero
        (fun q m ↦ by simp [Function.update_of_ne (Ne.symm h)]) _
  annihilation v v' a := by
    split_ifs with h
    · subst h
      exact (isFactorAction_matterEmb Λ link matter bM bL v').raisesBy (hψ v' a)
    · exact (isFactorAction_matterEmb Λ link matter bM bL v').raisesBy_zero
        (fun q m ↦ by simp [Function.update_of_ne (Ne.symm h)]) _
  string v v' := by
    by_cases h : v' = v
    · subst h
      exact (isFactorAction_matterEmb Λ link matter bM bL v').raisesBy (hτ v')
    · exact (isFactorAction_matterEmb Λ link matter bM bL v').raisesBy_zero
        (fun q m ↦ by simp [Function.update_of_ne (Ne.symm h)]) _

end Tensor

end GaugeSystem

end LGT
