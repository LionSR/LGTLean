/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.LocalTerms
import LGTLean.Reduction.Digital.TrotterFermionic

/-!
# Trotter errors of any order for the fermionic Kogut–Susskind Hamiltonian

The fermionic Kogut–Susskind Hamiltonian on a finite lattice is split into the parts
`H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}`, as for the first- and second-order formulas of
arXiv:1804.02082. For a product formula of any order `p ≥ 1` over these parts, with
`∑_{j : k_j = k} |a_j| ≤ c` for every part, the bound with nested commutators of arXiv:1912.08854
gives

`‖𝒮(t/N)^N - e^{-itH}‖ ≤ c^{p+1}/(p+1) |t|^{p+1}/N^p p! (2g)^p ∑_a ‖h_a‖`,

where `h_a` are the plaquette, link, mass and bond terms and `g` bounds the total norm of the
terms that do not commute with a given one. The lattice, the gauge group, the link and matter
algebras and the number of classes of bonds are arbitrary.

* If every local term lives on at most `k` vertices and links and the terms on every vertex and on
  every link have total norm at most `M`, then `g = k M`.
* For unitary bonds on the links of a lattice in `d` dimensions, as in
  `LGTLean.Reduction.Digital.TrotterFermionic`, a term is related to at most `4d + 2` terms, and
  for terms of norm at most `J` the error of `N` steps of Suzuki's `𝒮_{2k+2}` is at most
  `(7/3)^{k(2k+3)}/(2k+3) |t|^{2k+3}/N^{2k+2} (2k+2)! (2(4d + 2)J)^{2k+2} J ((d + 1) #E + #V)`:
  extensive, with a constant that depends on `d` and `k` only.

These are upper bounds with simple constants; those of the first- and second-order formulas in
`TrotterFermionic` are sharper.

Sources: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, `Trott` (line 560) for the
splitting; Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `theory.tex`, lines 268–291, and
`local.tex` for the bound of order `p`. Neither source states the bound for a lattice gauge theory.

## Main results

* `LGT.GaugeSystem.KogutSusskind.norm_productFormula_fermionic_le` — any formula of order `p`.
* `LGT.GaugeSystem.KogutSusskind.norm_productFormula_fermionic_le_of_supports` — with the norms at
  a vertex and at a link.
* `LGT.GaugeSystem.KogutSusskind.norm_productFormula_fermionic_le_lattice`,
  `LGT.GaugeSystem.KogutSusskind.norm_suzuki_fermionic_le_lattice` — the extensive bounds on a
  lattice in `d` dimensions, for any formula of order `p` and for Suzuki's formulas.
* `LGT.GaugeSystem.KogutSusskind.norm_suzukiFour_fermionic_le_lattice`,
  `LGT.GaugeSystem.KogutSusskind.norm_suzukiFour_fermionic_le_unitaryBond` — the formula `𝒮₄`.
-/

open NormedSpace ProductFormula
open scoped Nat

namespace LGT

namespace GaugeSystem

namespace KogutSusskind

section AnyOrder

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {P H : Type*} (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v)
  [Fintype H] [Fintype E] [Fintype P] {L : Type*} (grp : H → L) [DecidableEq L]
  [Fintype L] {q : ℕ} (cls : L → Fin q)
  (hH : ∀ k (u : ℝ), ‖exp ((-Complex.I * u) • K.fermionicParts τ grp cls k)‖ ≤ 1)
  {l : List (ℝ × Fin (q + 3))} {c : ℝ} (hc0 : 0 ≤ c) (hl : ∀ k, weight l k ≤ c) {p : ℕ}
  (hp : 1 ≤ p)
  (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l)
    ((-Complex.I) • K.fermionicHamiltonian τ) p)
include hH hc0 hl hp hS

/-- **The Trotter error of order `p` of the fermionic Kogut–Susskind Hamiltonian.** For the
splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` (arXiv:1804.02082, `Trott`, line 560) into parts with
contractive exponentials `e^{-iuH_k}`, a relation `r` such that local terms that are not related
commute, `g` bounding the total norm of the terms related to a given one, and a product formula of
order `p ≥ 1` over the parts, `N` steps have error at most
`c^{p+1}/(p+1) |t|^{p+1}/N^p p! (2g)^p Σ_a ‖h_a‖`. -/
theorem norm_productFormula_fermionic_le (r : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → Prop)
    [DecidableRel r] (hr : ∀ a b, ¬r a b → Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b))
    {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖K.splitTerm τ grp b‖ ≤ g) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N -
        exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      c ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (p ! * (2 * g) ^ p * ∑ a, ‖K.splitTerm τ grp a‖) := by
  have hn : ∀ a, ‖(-Complex.I) • K.splitTerm τ grp a‖ = ‖K.splitTerm τ grp a‖ := fun a ↦ by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hparts : (fun k ↦ ∑ a with splitGroup cls a = k, (-Complex.I) • K.splitTerm τ grp a) =
      fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k := by
    funext k
    rw [← Finset.smul_sum, ← congrFun (K.sum_filter_splitTerm τ grp cls) k]
  have hsum : ∑ a, (-Complex.I) • K.splitTerm τ grp a =
      (-Complex.I) • K.fermionicHamiltonian τ := by
    rw [← Finset.smul_sum, K.sum_splitTerm τ grp cls]
  have h := norm_productFormula_pow_sub_exp_le_of_local
    (h := fun a ↦ (-Complex.I) • K.splitTerm τ grp a) (grp := splitGroup cls) (r := r)
    (fun a b hab ↦ ((hr a b hab).smul_left _).smul_right _) (g := g)
    (fun a ↦ by simpa only [hn] using hg a)
    (fun k ↦ expGrowth_zero_iff.mpr fun u ↦ by
      rw [congrFun hparts k, ← Complex.coe_smul, smul_smul, mul_comm]
      exact hH k u) hc0 hl hp (by rw [hparts, hsum]; exact hS) t hN
  simp only [hn] at h
  rwa [hparts, hsum, ← Complex.coe_smul, smul_smul, mul_comm (t : ℂ)] at h

/-- **The Trotter error of order `p` on any lattice.** If the string elements make the fermions
anticommute and commute with the mass operators, every local term lives on at most `k` vertices and
links, and the terms on every vertex and the terms on every link have total norm at most `M`, then
the bound holds with `g = k M`. This is the bound `O(|||H|||_1^p ‖H‖_1)` of arXiv:1912.08854,
`local.tex`, for the Kogut–Susskind Hamiltonian. -/
theorem norm_productFormula_fermionic_le_of_supports [DecidableEq E]
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hmass : ∀ v, Commute (K.mass v) (τ v)) {k : ℕ}
    (hk : ∀ a, (K.splitVertices grp a).card + (K.splitLinks grp a).card ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hMV : ∀ v, ∑ b with v ∈ K.splitVertices grp b, ‖K.splitTerm τ grp b‖ ≤ M)
    (hME : ∀ e, ∑ b with e ∈ K.splitLinks grp b, ‖K.splitTerm τ grp b‖ ≤ M) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N -
        exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      c ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (p ! * (2 * (k * M)) ^ p * ∑ a, ‖K.splitTerm τ grp a‖) := by
  let supp : P ⊕ E ⊕ V ⊕ L → Finset (V ⊕ E) := fun a ↦
    (K.splitVertices grp a).disjSum (K.splitLinks grp a)
  refine K.norm_productFormula_fermionic_le τ grp cls hH hc0 hl hp hS
    (fun a b ↦ ¬Disjoint (supp a) (supp b)) (fun a b hab ↦ ?_)
    (sum_norm_meets_le _ supp (fun a ↦ by simpa [supp] using hk a) hM fun x ↦ ?_) t hN
  · rw [not_not] at hab
    refine K.commute_splitTerm τ grp hτ hmass ?_
    rw [TermsMeet, not_or, not_not, not_not]
    constructor <;> refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
    · exact Finset.disjoint_left.mp hab (Finset.inl_mem_disjSum.mpr hx)
        (Finset.inl_mem_disjSum.mpr hx')
    · exact Finset.disjoint_left.mp hab (Finset.inr_mem_disjSum.mpr hx)
        (Finset.inr_mem_disjSum.mpr hx')
  · rcases x with v | e
    · simpa only [supp, Finset.inl_mem_disjSum] using hMV v
    · simpa only [supp, Finset.inr_mem_disjSum] using hME e

end AnyOrder

/-! ### Bonds on the links of a lattice -/

section Lattice

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {P H : Type*} (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v)
  [Fintype H] [Fintype E] [DecidableEq E] [Fintype P] (grp : H → E) {d : ℕ}
  (cls : E → Fin (2 * d))
  (hH : ∀ k (u : ℝ), ‖exp ((-Complex.I * u) • K.fermionicParts τ grp cls k)‖ ≤ 1)
  {ends : E → Finset V}
  (hcomm : ∀ a b, ¬SplitInteract (fun p ↦ (K.plaquette p).2.links) (fun e ↦ {e}) ends a b →
    Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b))
  (hlinks : ∀ p, (K.plaquette p).2.links.card = 4)
  (hdeg : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ 4 * (d - 1))
  (hm : IsMatchingSplitting ends cls) {J : ℝ} (hJ : ∀ a, ‖K.splitTerm τ grp a‖ ≤ J)
include hH hcomm hlinks hdeg hm hJ

/-- **The extensive Trotter error of order `p` on a lattice in `d` dimensions**: let the bonds be
the links, every plaquette have four links, every link lie in at most `4(d - 1)` plaquette terms,
the `2d` classes of links be matchings, only the pairs of `SplitInteract` fail to commute, and
every local term have norm at most `J`. Then `N` steps of a formula of order `p ≥ 1` have error at
most `c^{p+1}/(p+1) |t|^{p+1}/N^p p! (2(4d + 2)J)^p J ((d + 1) #E + #V)`: proportional to the size
of the lattice, with a constant depending only on `d`, `p`, `c` and `J`. -/
theorem norm_productFormula_fermionic_le_lattice {l : List (ℝ × Fin (2 * d + 3))} {c : ℝ}
    (hc0 : 0 ≤ c) (hl : ∀ k, weight l k ≤ c) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l)
      ((-Complex.I) • K.fermionicHamiltonian τ) p) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N -
        exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      c ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (p ! * (2 * ((4 * d + 2) * J)) ^ p *
          (J * ((d + 1) * Fintype.card E + Fintype.card V))) := by
  rcases isEmpty_or_nonempty (P ⊕ E ⊕ V ⊕ E) with hT | ⟨⟨a₀⟩⟩
  · have hV : IsEmpty V := ⟨fun v ↦ hT.elim (.inr (.inr (.inl v)))⟩
    have hE : IsEmpty E := ⟨fun e ↦ hT.elim (.inr (.inl e))⟩
    refine (K.norm_productFormula_fermionic_le τ grp cls hH hc0 hl hp hS (fun _ _ ↦ True)
      (fun a ↦ hT.elim a) (g := 0) (fun a ↦ hT.elim a) t hN).trans_eq ?_
    simp
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ a₀)
  refine (K.norm_productFormula_fermionic_le τ grp cls hH hc0 hl hp hS _ hcomm
    (g := (4 * d + 2) * J) (fun a ↦ ?_) t hN).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ J fun b _ ↦ hJ b).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_splitInteract_le hlinks hdeg hm a) hJ0
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    refine (Finset.sum_le_card_nsmul Finset.univ _ J fun b _ ↦ hJ b).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hJ0
    have h := card_plaquettes_le (fun p ↦ (K.plaquette p).2.links) cls hlinks hdeg
    simp only [Finset.card_univ, Fintype.card_sum]
    push_cast
    linarith

/-- **Suzuki's formulas `𝒮_{2k+2}` on a lattice in `d` dimensions**, over the parts
`H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}` in any order `order`: under the hypotheses of
`norm_productFormula_fermionic_le_lattice`, `N` steps have error at most
`(7/3)^{k(2k+3)}/(2k+3) |t|^{2k+3}/N^{2k+2} (2k+2)! (2(4d + 2)J)^{2k+2} J ((d + 1) #E + #V)`. -/
theorem norm_suzuki_fermionic_le_lattice {order : List (Fin (2 * d + 3))}
    (horder : order.Perm Finset.univ.toList) (k : ℕ) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) (suzukiList order k)
        (t / N) ^ N - exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      ((7 / 3) ^ k) ^ (2 * k + 3) / (2 * k + 3) * (|t| ^ (2 * k + 3) / N ^ (2 * k + 2)) *
        ((2 * k + 2)! * (2 * ((4 * d + 2) * J)) ^ (2 * k + 2) *
          (J * ((d + 1) * Fintype.card E + Fintype.card V))) := by
  have hsum : ∑ k, K.fermionicParts τ grp cls k = K.fermionicHamiltonian τ := by
    rw [← K.sum_splitTerm τ grp cls, ← K.sum_filter_splitTerm τ grp cls]
    exact Finset.sum_fiberwise _ _ _
  have hS := isOrder_suzukiList (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) order k
  rw [gen_smul, gen_eq_sum _ horder, hsum] at hS
  refine (K.norm_productFormula_fermionic_le_lattice τ grp cls hH hcomm hlinks hdeg hm hJ
    (c := (7 / 3) ^ k) (by positivity) (fun j ↦ ?_) (by omega) hS t hN).trans_eq ?_
  · have h := weight_suzukiList_le order k j
    rwa [horder.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ j)), Nat.cast_one, mul_one] at h
  · push_cast
    ring_nf

/-- **The fourth-order formula `𝒮₄` on a lattice in `d` dimensions**: the error of `N` steps is at
most `(24/5) (7/3)^5 |t|^5/N^4 (2(4d + 2)J)^4 J ((d + 1) #E + #V)`. -/
theorem norm_suzukiFour_fermionic_le_lattice {order : List (Fin (2 * d + 3))}
    (horder : order.Perm Finset.univ.toList) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) (suzukiList order 1)
        (t / N) ^ N - exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      24 / 5 * (7 / 3) ^ 5 * (|t| ^ 5 / N ^ 4) * (2 * ((4 * d + 2) * J)) ^ 4 *
        (J * ((d + 1) * Fintype.card E + Fintype.card V)) := by
  refine (K.norm_suzuki_fermionic_le_lattice τ grp cls hH hcomm hlinks hdeg hm hJ horder 1 t
    hN).trans_eq ?_
  norm_num [Nat.factorial]
  ring

end Lattice

/-! ### Unitary bonds -/

section UnitaryBond

open scoped Matrix.Norms.L2Operator

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} [LinearOrder V] [Fintype V] {A : StarSubalgebra ℂ (Matrix m m ℂ)} [Fintype H]
  [Fintype P] [Fintype E] [DecidableEq E] {K : S.KogutSusskind P H} {τ : ∀ v, AM v}
  {grp : H → E} {bond : E → UnitaryBond V n A} {μ : V → ℂ}

/-- **The formula `𝒮₄` for unitary bonds**: for the model of arXiv:1804.02082 (lines 395–401) on a
lattice in `d` dimensions, with electric and magnetic terms of norm at most `J` and
`|μ_v| d_U ≤ J`, `|t_l| d_U ≤ J` for the masses and the couplings, `N` steps of `𝒮₄` over the parts
`H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}` in any order have error at most
`(24/5) (7/3)^5 |t|^5/N^4 (2(4d + 2)J)^4 J ((d + 1) #E + #V)`. -/
theorem norm_suzukiFour_fermionic_le_unitaryBond (hb : K.HasUnitaryBonds τ grp bond μ)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian) {J : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ J)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ J)
    (hμ : ∀ v, ‖μ v‖ * Fintype.card n ≤ J)
    (hlam : ∀ l, ‖(bond l).coupling‖ * Fintype.card n ≤ J)
    (hbl : ∀ e, K.bondLinks grp e = {e}) (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) {d : ℕ}
    (hdeg : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ 4 * (d - 1))
    {cls : E → Fin (2 * d)} (hm : IsMatchingSplitting (fun e ↦ (bond e).verts) cls)
    {order : List (Fin (2 * d + 3))} (horder : order.Perm Finset.univ.toList) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) (suzukiList order 1)
        (t / N) ^ N - exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      24 / 5 * (7 / 3) ^ 5 * (|t| ^ 5 / N ^ 4) * (2 * ((4 * d + 2) * J)) ^ 4 *
        (J * ((d + 1) * Fintype.card E + Fintype.card V)) := by
  refine K.norm_suzukiFour_fermionic_le_lattice τ grp cls
    (fun k ↦ norm_exp_neg_I_smul_le_one (hb.isHermitian_fermionicParts cls hHB hHE hHM k))
    (fun a b h ↦ hb.commute_splitTerm (by rwa [show K.bondLinks grp = fun e ↦ {e} from funext hbl]))
    hlinks hdeg hm (fun a ↦ ?_) horder t hN
  rcases a with p | e | v | l
  · exact hB p
  · exact hE e
  · change ‖S.matterEmb v (K.mass v)‖ ≤ J
    rw [hb.mass_eq, map_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_matterEmb_number_le hb.isJWString hb.isCAR
      hb.star_jwAnnihilation v) (norm_nonneg _)).trans (hμ v)
  · change ‖K.bondTerm τ grp l‖ ≤ J
    rw [hb.bondTerm_eq]
    exact (norm_unitaryBondTerm_le hb.isJWString hb.isCAR hb.star_jwAnnihilation
      hb.isCoefficientAlgebra _).trans (hlam l)

end UnitaryBond

end KogutSusskind

end GaugeSystem

end LGT
