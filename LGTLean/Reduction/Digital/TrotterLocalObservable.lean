/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.LightConeObservable
import LGTLean.Reduction.Digital.TrotterAnyOrder

/-!
# Trotter errors of local gauge-invariant observables

For the fermionic Kogut–Susskind Hamiltonian on a finite lattice, split into the parts
`H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}`, the error of a product formula for one observable in the
Heisenberg picture does not grow with the lattice: for a formula `𝒮` of order `p ≥ 1` with
`∑_{j : k_j = k} |a_j| ≤ c` for every part, `g` bounding the total norm of the terms that do not
commute with a given one, and `N ≥ 8 g c |t|`,

`‖𝒮(t/N)^{N*} O 𝒮(t/N)^N - e^{itH} O e^{-itH}‖ ≤
  2 c p! (2gc)^p |t|^{p+1}/N^p e^{8gc|t|} ‖O‖ ∑_{a ∈ s} ‖h_a‖`,

where `h_a`, `a ∈ s`, are the plaquette, link, mass and bond terms that do not commute with `O`. The
lattice, the gauge group and the link and matter algebras are arbitrary.

* If every local term lives on at most `k` vertices and links and the terms on every vertex and on
  every link have total norm at most `M`, then `g = k M`, and the last sum is at most `M` times the
  number of vertices and links of `O`. This applies to a Wilson loop, such as a plaquette, and to
  the meson string `ψ†_x W(p) ψ_y` along a path `p`.
* If the link entries commute, a Wilson loop commutes with every term except the electric terms of
  its links. On a lattice in `d` dimensions, for unitary bonds and terms of norm at most `J`, the
  error of `𝒮_{2k+2}` for a Wilson loop is proportional to the number of its links, with a constant
  that depends on `d`, `k`, `J` and `t` only.

For all these observables the factor `e^{8gc|t|}` can be replaced by the volume of a light cone,
which is polynomial in time if the balls in the graph of the terms grow polynomially. The
exponential is smaller for short times, up to a time of the order of the logarithm of the volume of
the light cone divided by `g c`, and larger for long times. For Wilson loops and meson strings on
the hypercubic lattices the minimum of the two, with explicit constants, is in
`LGTLean.Reduction.Digital.TrotterLatticeObservable`.

Sources: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, `Trott` (line 560) for the
splitting; Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `local-observable.tex`, for the
simulation of local observables, treated there by another method (see
`LGTLean.Net.ProductFormula.LocalObservable`). Neither source states the bound for a lattice gauge
theory.

## Main results

* `LGT.GaugeSystem.KogutSusskind.norm_heisenberg_fermionic_le` — any observable.
* `LGT.GaugeSystem.KogutSusskind.norm_heisenberg_fermionic_le_of_ballGrowth` — any observable, with
  an error proportional to the volume of its light cone and polynomial in time.
* `LGT.GaugeSystem.KogutSusskind.norm_heisenberg_fermionic_le_of_supports` — an observable on a set
  of vertices and links; `LGT.GaugeSystem.KogutSusskind.norm_heisenberg_wilsonLoop_le` and
  `LGT.GaugeSystem.KogutSusskind.norm_heisenberg_fermionHopping_le` for Wilson loops and mesons.
* `LGT.GaugeSystem.KogutSusskind.norm_heisenberg_suzuki_wilsonLoop_le_unitaryBond` — Suzuki's
  formulas and Wilson loops on a lattice in `d` dimensions.
-/

open NormedSpace ProductFormula
open scoped Nat

namespace LGT

namespace GaugeSystem

namespace KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}

section AnyOrder

variable (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v)
  [Fintype H] [Fintype E] [Fintype P] {L : Type*} (grp : H → L) [DecidableEq L]
  [Fintype L] {q : ℕ} (cls : L → Fin q)
  (hH : ∀ k, IsSelfAdjoint (K.fermionicParts τ grp cls k))
  {l : List (ℝ × Fin (q + 3))} {c : ℝ} (hc0 : 0 ≤ c) (hl : ∀ k, weight l k ≤ c) {p : ℕ}
  (hp : 1 ≤ p)
  (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l)
    ((-Complex.I) • K.fermionicHamiltonian τ) p)
include hH hc0 hl hp hS

/-- **The Trotter error of one observable for the fermionic Kogut–Susskind Hamiltonian.** For the
splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` (arXiv:1804.02082, `Trott`, line 560) into self-adjoint
parts, a symmetric relation `r` such that local terms that are not related commute, `g` bounding the
total norm of the terms related to a given one, a product formula of order `p ≥ 1` over the parts,
and an observable `O` that commutes with the local terms outside `s`, `N ≥ 8 g c |t|` steps have
error at most `2 c p! (2gc)^p |t|^{p+1}/N^p e^{8gc|t|} ‖O‖ Σ_{a ∈ s} ‖h_a‖` in the Heisenberg
picture. -/
theorem norm_heisenberg_fermionic_le (r : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → Prop)
    [DecidableRel r] (hr : ∀ a b, ¬r a b → Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b))
    (hsymm : ∀ a b, r a b → r b a) {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖K.splitTerm τ grp b‖ ≤ g)
    {t : ℝ} {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * c * |t| ≤ N) {O : 𝒜}
    {s : Finset (P ⊕ E ⊕ V ⊕ L)} (hO : ∀ a ∉ s, Commute (K.splitTerm τ grp a) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N) *
          O * productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • K.fermionicHamiltonian τ) * O *
          exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      2 * c * p ! * (2 * g * c) ^ p * (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * c * |t|) *
        (‖O‖ * ∑ a ∈ s, ‖K.splitTerm τ grp a‖) := by
  have h := norm_heisenberg_productFormula_pow_sub_le (h := K.splitTerm τ grp)
    (grp := splitGroup cls) (r := r) (l := l) (c := c) (p := p) (g := g) (t := t) (N := N) (O := O)
    (s := s)
  simp only [congrFun (K.sum_filter_splitTerm τ grp cls), K.sum_splitTerm τ grp cls] at h
  exact h hH hr hg hsymm hc0 hl hp hS hN0 hN hO

/-- **The Trotter error of one observable for the fermionic Kogut–Susskind Hamiltonian is polynomial
in time.** The terms, the parts and the formula are those of `norm_heisenberg_fermionic_le`. Let the
terms have norm at most `J`, let `Γ` be a graph on the terms in which related terms are neighbours,
where a term commutes with the terms not related to it and with their adjoints, and let at most
`C (1 + R)^d` terms be within distance `R` of each term of the set `s` outside which the terms and
their adjoints commute with `O`. Then `N ≥ 8 g c |t|` steps have error at most

`2 e c p! (2gc)^p |t|^{p+1}/N^p ‖O‖ J #s C d! (1 - e^{-μ})^{-(d+1)} (2 + 2e^μ g|t|/μ)^d`

for every `μ > 0`. The size of the lattice does not appear. -/
theorem norm_heisenberg_fermionic_le_of_ballGrowth (r : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → Prop)
    [DecidableRel r] (hr : ∀ a b, ¬r a b → Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b) ∧
      Commute (K.splitTerm τ grp a) (star (K.splitTerm τ grp b)))
    (hsymm : ∀ a b, r a b → r b a) {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖K.splitTerm τ grp b‖ ≤ g)
    {J : ℝ} (hJ : ∀ a, ‖K.splitTerm τ grp a‖ ≤ J) {Γ : SimpleGraph (P ⊕ E ⊕ V ⊕ L)}
    (hΓ : ∀ a b, r a b → b = a ∨ Γ.Adj a b) {μ : ℝ} (hμ : 0 < μ) {s : Finset (P ⊕ E ⊕ V ⊕ L)}
    {C : ℝ} {d : ℕ} (hball : ManyBody.HasBallGrowth Γ s C d) {t : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : 8 * g * c * |t| ≤ N) {O : 𝒜}
    (hO : ∀ a ∉ s, Commute (K.splitTerm τ grp a) O ∧ Commute (star (K.splitTerm τ grp a)) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N) *
          O * productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • K.fermionicHamiltonian τ) * O *
          exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      2 * Real.exp 1 * c * p ! * (2 * g * c) ^ p * (|t| ^ (p + 1) / N ^ p) *
        (‖O‖ * (J * (s.card * ManyBody.coneVolume C μ d (2 * (Real.exp μ * g) * |t| / μ)))) := by
  have h := norm_heisenberg_productFormula_pow_sub_le_of_termGraph (h := K.splitTerm τ grp)
    (grp := splitGroup cls) (r := r) (l := l) (γ := c) (p := p) (g := g) (t := t) (N := N) (O := O)
    (S₀ := s) (c₀ := J) (Γ := Γ) (μ := μ) (C := C) (n := d)
  simp only [congrFun (K.sum_filter_splitTerm τ grp cls), K.sum_splitTerm τ grp cls] at h
  exact h hH hr hsymm hg hJ hΓ hμ hball hc0 hl hp hS hN0 hN hO

/-- **The Trotter error of a local observable on any lattice.** If the string elements make the
fermions anticommute and commute with the mass operators, every local term lives on at most `k`
vertices and links, and the terms on every vertex and the terms on every link have total norm at
most `M`, then for an observable `O` that commutes with the local terms on none of the vertices `Vs`
and none of the links `Es`, `N ≥ 8 k M c |t|` steps have error at most
`2 c p! (2kMc)^p |t|^{p+1}/N^p e^{8kMc|t|} ‖O‖ (#Vs + #Es) M`. The size of the lattice does not
appear. -/
theorem norm_heisenberg_fermionic_le_of_supports [DecidableEq E]
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hmass : ∀ v, Commute (K.mass v) (τ v)) {k : ℕ}
    (hk : ∀ a, (K.splitVertices grp a).card + (K.splitLinks grp a).card ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hMV : ∀ v, ∑ b with v ∈ K.splitVertices grp b, ‖K.splitTerm τ grp b‖ ≤ M)
    (hME : ∀ e, ∑ b with e ∈ K.splitLinks grp b, ‖K.splitTerm τ grp b‖ ≤ M) {t : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hN : 8 * (k * M) * c * |t| ≤ N) {O : 𝒜} {Vs : Finset V} {Es : Finset E}
    (hO : ∀ a, Disjoint (K.splitVertices grp a) Vs → Disjoint (K.splitLinks grp a) Es →
      Commute (K.splitTerm τ grp a) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N) *
          O * productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • K.fermionicHamiltonian τ) * O *
          exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      2 * c * p ! * (2 * (k * M) * c) ^ p * (|t| ^ (p + 1) / N ^ p) *
        Real.exp (8 * (k * M) * c * |t|) * (‖O‖ * ((Vs.card + Es.card) * M)) := by
  let supp : P ⊕ E ⊕ V ⊕ L → Finset (V ⊕ E) := fun a ↦
    (K.splitVertices grp a).disjSum (K.splitLinks grp a)
  have hsupp : ∀ (a : P ⊕ E ⊕ V ⊕ L) (Vs : Finset V) (Es : Finset E),
      Disjoint (supp a) (Vs.disjSum Es) → Disjoint (K.splitVertices grp a) Vs ∧
        Disjoint (K.splitLinks grp a) Es := fun a Vs Es h ↦ by
    constructor <;> refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
    · exact Finset.disjoint_left.mp h (Finset.inl_mem_disjSum.mpr hx)
        (Finset.inl_mem_disjSum.mpr hx')
    · exact Finset.disjoint_left.mp h (Finset.inr_mem_disjSum.mpr hx)
        (Finset.inr_mem_disjSum.mpr hx')
  have hMx : ∀ x, ∑ b with x ∈ supp b, ‖K.splitTerm τ grp b‖ ≤ M := fun x ↦ by
    rcases x with v | e
    · simpa only [supp, Finset.inl_mem_disjSum] using hMV v
    · simpa only [supp, Finset.inr_mem_disjSum] using hME e
  refine (K.norm_heisenberg_fermionic_le τ grp cls hH hc0 hl hp hS
    (fun a b ↦ ¬Disjoint (supp a) (supp b)) (fun a b hab ↦ ?_)
    (fun a b hab h ↦ hab h.symm)
    (sum_norm_meets_le _ supp (fun a ↦ by simpa [supp] using hk a) hM hMx) hN0 hN (O := O)
    (s := Finset.univ.filter fun a ↦ ¬Disjoint (Vs.disjSum Es) (supp a)) fun a ha ↦ ?_).trans ?_
  · rw [not_not] at hab
    refine K.commute_splitTerm τ grp hτ hmass ?_
    rw [TermsMeet, not_or, not_not, not_not]
    exact hsupp a _ _ hab
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
    exact hO a (hsupp a _ _ ha.symm).1 (hsupp a _ _ ha.symm).2
  · gcongr
    refine (sum_norm_meets_finset_le _ supp hMx _).trans_eq ?_
    rw [Finset.card_disjSum]
    push_cast
    rfl

/-- **The Trotter error of a Wilson loop**, such as a plaquette: under the hypotheses of
`norm_heisenberg_fermionic_le_of_supports` the error is at most
`2 c p! (2kMc)^p |t|^{p+1}/N^p e^{8kMc|t|} ‖W(γ)‖ #γ M` for a loop `γ` with `#γ` links. -/
theorem norm_heisenberg_wilsonLoop_le [DecidableEq E]
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hmass : ∀ v, Commute (K.mass v) (τ v)) {k : ℕ}
    (hk : ∀ a, (K.splitVertices grp a).card + (K.splitLinks grp a).card ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hMV : ∀ v, ∑ b with v ∈ K.splitVertices grp b, ‖K.splitTerm τ grp b‖ ≤ M)
    (hME : ∀ e, ∑ b with e ∈ K.splitLinks grp b, ‖K.splitTerm τ grp b‖ ≤ M) {t : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hN : 8 * (k * M) * c * |t| ≤ N) {z : V} (γ : Λ.Path z z) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N) *
          S.wilsonLoop γ * productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l
            (t / N) ^ N -
        exp ((Complex.I * t) • K.fermionicHamiltonian τ) * S.wilsonLoop γ *
          exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      2 * c * p ! * (2 * (k * M) * c) ^ p * (|t| ^ (p + 1) / N ^ p) *
        Real.exp (8 * (k * M) * c * |t|) * (‖S.wilsonLoop γ‖ * (γ.links.card * M)) := by
  have h := K.norm_heisenberg_fermionic_le_of_supports τ grp cls hH hc0 hl hp hS hτ hmass hk hM
    hMV hME hN0 hN (O := S.wilsonLoop γ) (Vs := ∅) (Es := γ.links) fun a _ ha ↦ ?_
  · simpa only [Finset.card_empty, Nat.cast_zero, zero_add] using h
  rcases a with p | e | v | b
  · exact (S.commute_wilsonLoop_wilsonLoop ha).smul_left _
  · unfold wilsonLoop Matrix.trace
    exact Commute.sum_right _ _ _ fun i _ ↦ S.commute_linkEmb_wilsonLine_apply _
      (Finset.disjoint_singleton_left.mp ha) i i
  · unfold wilsonLoop Matrix.trace
    exact Commute.sum_right _ _ _ fun i _ ↦ S.commute_matterEmb_wilsonLine v _ _ i i
  · exact (commute_wilsonLoop_bondTerm γ ha.symm).symm

/-- **The Trotter error of a meson string** `ψ†_x W(γ) ψ_y` along a path `γ` from `x` to `y`: under
the hypotheses of `norm_heisenberg_fermionic_le_of_supports` the error is at most
`2 c p! (2kMc)^p |t|^{p+1}/N^p e^{8kMc|t|} ‖ψ†_x W(γ) ψ_y‖ (2 + #γ) M`. -/
theorem norm_heisenberg_fermionHopping_le [DecidableEq E]
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hmass : ∀ v, Commute (K.mass v) (τ v)) {k : ℕ}
    (hk : ∀ a, (K.splitVertices grp a).card + (K.splitLinks grp a).card ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hMV : ∀ v, ∑ b with v ∈ K.splitVertices grp b, ‖K.splitTerm τ grp b‖ ≤ M)
    (hME : ∀ e, ∑ b with e ∈ K.splitLinks grp b, ‖K.splitTerm τ grp b‖ ≤ M) {t : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hN : 8 * (k * M) * c * |t| ≤ N) {x y : V} (γ : Λ.Path x y) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N) *
          S.fermionHopping τ γ *
          productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • K.fermionicHamiltonian τ) * S.fermionHopping τ γ *
          exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      2 * c * p ! * (2 * (k * M) * c) ^ p * (|t| ^ (p + 1) / N ^ p) *
        Real.exp (8 * (k * M) * c * |t|) *
          (‖S.fermionHopping τ γ‖ * ((2 + γ.links.card) * M)) := by
  refine (K.norm_heisenberg_fermionic_le_of_supports τ grp cls hH hc0 hl hp hS hτ hmass hk hM
    hMV hME hN0 hN (O := S.fermionHopping τ γ) (Vs := {x, y}) (Es := γ.links)
    fun a haV haE ↦ ?_).trans ?_
  · rcases a with p | e | v | b
    · exact (S.commute_wilsonLoop_fermionHopping τ _ γ haE).smul_left _
    · exact S.commute_linkEmb_fermionHopping τ _ (Finset.disjoint_singleton_left.mp haE)
    · have hv : v ∉ ({x, y} : Finset V) := Finset.disjoint_singleton_left.mp haV
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact S.commute_matterEmb_fermionHopping τ hmass hv.1 hv.2 γ
    · refine (commute_bondTerm_of_forall fun h hh ↦ ?_).symm
      refine (S.commute_fermionHopping_fermionHopping τ hτ _ γ ?_ ?_).symm
      · refine Finset.disjoint_of_subset_left (fun v hv ↦ ?_) haV
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        exacts [mem_bondVertices_fst hh, mem_bondVertices_snd hh]
      · exact Finset.disjoint_of_subset_left (fun e he ↦ mem_bondLinks hh he) haE
  · gcongr
    exact_mod_cast Finset.card_le_two

end AnyOrder

/-! ### Wilson loops on a lattice in `d` dimensions -/

section Lattice

variable [LinearOrder V] [Fintype V] {A : StarSubalgebra ℂ 𝒜} [Fintype H] [Fintype P] [Fintype E]
  [DecidableEq E] {K : S.KogutSusskind P H} {τ : ∀ v, AM v} {grp : H → E}
  {bond : E → UnitaryBond V n A} {μ : V → ℂ}

/-- **Suzuki's formulas and Wilson loops for unitary bonds.** For the model of arXiv:1804.02082
(lines 395–401) on a lattice in `d` dimensions, with every local term of norm at most `J`,
`N ≥ 8 (4d + 2) J (7/3)^k |t|` steps of `𝒮_{2k+2}` over the parts
`H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}` in any order change the Heisenberg evolution of the Wilson
loop of a closed path `γ` by at most
`2 c (2k+2)! (2(4d + 2)Jc)^{2k+2} |t|^{2k+3}/N^{2k+2} e^{8(4d + 2)Jc|t|} ‖W(γ)‖ #γ J`, where
`c = (7/3)^k`.
The loop commutes with every local term except the electric terms of its links, so that the error is
proportional to the length of the loop and independent of the size of the lattice. -/
theorem norm_heisenberg_suzuki_wilsonLoop_le_unitaryBond (hb : K.HasUnitaryBonds τ grp bond μ)
    (hHB : IsSelfAdjoint (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2))
    (hHE : IsSelfAdjoint (S.electric K.electric))
    (hHM : IsSelfAdjoint (∑ v, S.matterEmb v (K.mass v))) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ a, ‖K.splitTerm τ grp a‖ ≤ J) (hbl : ∀ e, K.bondLinks grp e = {e})
    (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) {d : ℕ}
    (hdeg : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ 4 * (d - 1))
    {cls : E → Fin (2 * d)} (hm : IsMatchingSplitting (fun e ↦ (bond e).verts) cls)
    {order : List (Fin (2 * d + 3))} (horder : order.Perm Finset.univ.toList) (k : ℕ) {t : ℝ}
    {N : ℕ} (hN0 : 0 < N) (hN : 8 * ((4 * d + 2) * J) * (7 / 3) ^ k * |t| ≤ N) {z : V}
    (γ : Λ.Path z z) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k)
            (suzukiList order k) (t / N) ^ N) * S.wilsonLoop γ *
          productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k)
            (suzukiList order k) (t / N) ^ N -
        exp ((Complex.I * t) • K.fermionicHamiltonian τ) * S.wilsonLoop γ *
          exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      2 * (7 / 3) ^ k * (2 * k + 2)! * (2 * ((4 * d + 2) * J) * (7 / 3) ^ k) ^ (2 * k + 2) *
        (|t| ^ (2 * k + 3) / N ^ (2 * k + 2)) *
          Real.exp (8 * ((4 * d + 2) * J) * (7 / 3) ^ k * |t|) *
            (‖S.wilsonLoop γ‖ * (γ.links.card * J)) := by
  have hsum : ∑ k, K.fermionicParts τ grp cls k = K.fermionicHamiltonian τ := by
    rw [← K.sum_splitTerm τ grp cls, ← K.sum_filter_splitTerm τ grp cls]
    exact Finset.sum_fiberwise _ _ _
  have hS := isOrder_suzukiList (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) order k
  rw [gen_smul, gen_eq_sum _ horder, hsum] at hS
  have hsymm : ∀ a b, SplitInteract (fun p ↦ (K.plaquette p).2.links) (fun e ↦ {e})
      (fun e ↦ (bond e).verts) a b → SplitInteract (fun p ↦ (K.plaquette p).2.links)
        (fun e ↦ {e}) (fun e ↦ (bond e).verts) b a := fun a b h ↦ by
    rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
      first
      | exact h
      | exact fun h' ↦ h h'.symm
  refine (K.norm_heisenberg_fermionic_le τ grp cls
    (hb.isSelfAdjoint_fermionicParts cls hHB hHE hHM) (c := (7 / 3) ^ k) (by positivity)
    (fun j ↦ ?_) (by omega) hS _
    (fun a b h ↦ hb.commute_splitTerm (by rwa [show K.bondLinks grp = fun e ↦ {e} from funext hbl]))
    hsymm (g := (4 * d + 2) * J) (fun a ↦ ?_) hN0 hN (O := S.wilsonLoop γ)
    (s := γ.links.map ⟨fun e ↦ .inr (.inl e), fun _ _ h ↦ by simpa using h⟩) fun a ha ↦ ?_).trans ?_
  · have h := weight_suzukiList_le order k j
    rwa [horder.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ j)), Nat.cast_one, mul_one] at h
  · refine (Finset.sum_le_card_nsmul _ _ J fun b _ ↦ hJ b).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_splitInteract_le hlinks hdeg hm a) hJ0
  · rcases a with p | e | v | b
    · exact (hb.linkEntriesCommute.commute_wilsonLoop _ _).smul_left _
    · unfold wilsonLoop Matrix.trace
      exact Commute.sum_right _ _ _ fun i _ ↦ S.commute_linkEmb_wilsonLine_apply _
        (fun he ↦ ha (Finset.mem_map.mpr ⟨e, he, rfl⟩)) i i
    · unfold wilsonLoop Matrix.trace
      exact Commute.sum_right _ _ _ fun i _ ↦ S.commute_matterEmb_wilsonLine v _ _ i i
    · exact (commute_bondTerm_of_forall fun _ _ ↦
        hb.linkEntriesCommute.commute_wilsonLoop_fermionHopping τ γ _).symm
  · rw [Finset.sum_map]
    gcongr
    refine (Finset.sum_le_card_nsmul _ _ J fun e _ ↦ hJ _).trans_eq ?_
    rw [nsmul_eq_mul]

end Lattice

end KogutSusskind

end GaugeSystem

end LGT
