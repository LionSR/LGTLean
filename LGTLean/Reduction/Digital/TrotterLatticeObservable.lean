/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTermBalls
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Gauge.WilsonLineAdjoint
import LGTLean.Reduction.Digital.TrotterLocalObservable

/-!
# Trotter errors of Wilson loops and meson strings on a lattice in `d` dimensions

The fermionic Kogut–Susskind Hamiltonian with hopping along the links, unitary bonds and local
terms of norm at most `J`, on a lattice in `d` dimensions, is simulated with a product formula `𝒮`
of order `p ≥ 1` over the parts `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}`. Let
`∑_{j : k_j = k} |a_j| ≤ c` for every part, let `G = (4 d + 2) J`, and let `N ≥ 8 G c |t|`. The
error of an observable `O` in the Heisenberg picture is at most

`2 c p! (2 G c)^p |t|^{p+1}/N^p · min (e^{8 G c |t|}) (e v_d(G |t|)) · ‖O‖ J #s`,

`v_d(r) = (4 d² + 1) d! (8/5)^{d+1} (6 + 6 e r)^d` (`LGT.hypercubicConeVolume`),

where `s` contains the local terms that do not commute with `O`: the electric terms of the links of
a Wilson loop, and for a meson string `ψ†_x W(γ) ψ_y` also the mass terms and the bonds at `x` and
`y`, at most `#γ + 4 d + 2` terms. The bound does not depend on the size of the lattice.

Neither term of the minimum is better for all times. The first is `1` at `t = 0`; it is smaller as
long as `8 G c |t| ≤ 1 + ln v_d(0)`, and larger from a time on that is of the order of
`d ln d / (G c)`. For long times the error is of the order of `|t|^{p + d + 1} / N^p`, so that
`N = O(|t|^{1 + (d + 1)/p} / ε^{1/p})` steps suffice for an error `ε`.

The geometric input is the growth of the balls in the graph of the terms, in which two terms are
neighbours if they touch a common vertex; for the hypercubic lattices it is
`LGT.hasBallGrowth_termEnds_hypercubic` and `LGT.hasBallGrowth_termEnds_hypercubicOpen`.

Sources: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, lines 395–401 and `Trott`
(line 560), for the model and the splitting; Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854,
`local-observable.tex`, for the simulation of local observables, treated there by another method
(see `LGTLean.Net.ProductFormula.LocalObservable`). Neither source states the bound for a lattice
gauge theory.

## Main results

* `LGT.GaugeSystem.KogutSusskind.HasUnitaryBonds.norm_heisenberg_le_of_lattice` — any observable.
* `LGT.GaugeSystem.KogutSusskind.HasUnitaryBonds.norm_heisenberg_wilsonLoop_le_of_lattice` — a
  Wilson loop.
* `LGT.GaugeSystem.KogutSusskind.HasUnitaryBonds.norm_heisenberg_fermionHopping_le_of_lattice` — a
  meson string.
* `LGT.GaugeSystem.KogutSusskind.isOrder_suzuki_fermionicParts`, `ProductFormula.weight_suzuki_le` —
  Suzuki's formulas `𝒮_{2k+2}` satisfy the hypotheses with `p = 2 k + 2` and `c = (7/3)^k`.
-/

open NormedSpace ProductFormula
open scoped Nat

namespace ProductFormula

/-- **The weights of Suzuki's formulas**: over the parts in any order, `𝒮_{2k+2}` has
`∑_{j : k_j = i} |a_j| ≤ (7/3)^k` for every part `i`. -/
theorem weight_suzuki_le {κ : Type*} [Fintype κ] [DecidableEq κ] {order : List κ}
    (horder : order.Perm Finset.univ.toList) (k : ℕ) (i : κ) :
    weight (suzukiList order k) i ≤ (7 / 3) ^ k := by
  have h := weight_suzukiList_le order k i
  rwa [horder.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _)
    (Finset.mem_toList.mpr (Finset.mem_univ i)), Nat.cast_one, mul_one] at h

end ProductFormula

namespace LGT

namespace GaugeSystem

namespace KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  [LinearOrder V] [Fintype V] {A : StarSubalgebra ℂ 𝒜} [Fintype H]

/-- **Suzuki's formulas over the parts of the fermionic Kogut–Susskind Hamiltonian**, in any order,
have order `2 k + 2`. -/
theorem isOrder_suzuki_fermionicParts (K : S.KogutSusskind P H) (τ : ∀ v, AM v) [Fintype E]
    [Fintype P] {L : Type*} (grp : H → L) [DecidableEq L] [Fintype L] {q : ℕ} (cls : L → Fin q)
    {order : List (Fin (q + 3))} (horder : order.Perm Finset.univ.toList) (k : ℕ) :
    IsOrder (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k)
      (suzukiList order k)) ((-Complex.I) • K.fermionicHamiltonian τ) (2 * k + 2) := by
  have hsum : ∑ k, K.fermionicParts τ grp cls k = K.fermionicHamiltonian τ := by
    rw [← K.sum_splitTerm τ grp cls, ← K.sum_filter_splitTerm τ grp cls]
    exact Finset.sum_fiberwise _ _ _
  have hS := isOrder_suzukiList (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) order k
  rwa [gen_smul, gen_eq_sum _ horder, hsum] at hS

namespace HasUnitaryBonds

variable [DecidableEq E] {K : S.KogutSusskind P H} {τ : ∀ v, AM v} {grp : H → E}
  {bond : E → UnitaryBond V n A} {μ : V → ℂ} (hb : K.HasUnitaryBonds τ grp bond μ)
  (hU : S.IsAdjointLink) (hE : ∀ e, IsSelfAdjoint (S.linkEmb e (K.electric e)))
  (hM : ∀ v, IsSelfAdjoint (S.matterEmb v (K.mass v)))
include hb hU hE hM

/-- **The adjoints of the local terms**: the adjoint of a plaquette term is a multiple of the
Wilson loop of the reversed plaquette, and the other terms are self-adjoint. An operator that
commutes with the Wilson loop of the reversed plaquettes and with the other terms commutes with
the adjoints of all terms. -/
theorem commute_star_splitTerm {Z : 𝒜} (a : P ⊕ E ⊕ V ⊕ E)
    (h : Commute Z (K.splitTerm τ grp a))
    (hp : ∀ p, a = .inl p → Commute Z (S.wilsonLoop (K.plaquette p).2.reverse)) :
    Commute Z (star (K.splitTerm τ grp a)) := by
  rcases a with p | e | v | l
  · change Commute Z (star (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2))
    rw [star_smul, star_wilsonLoop hU]
    exact (hp p rfl).smul_right _
  · rwa [show star (K.splitTerm τ grp (.inr (.inl e))) = K.splitTerm τ grp (.inr (.inl e)) from
      hE e]
  · rwa [show star (K.splitTerm τ grp (.inr (.inr (.inl v)))) =
      K.splitTerm τ grp (.inr (.inr (.inl v))) from hM v]
  · rwa [show star (K.splitTerm τ grp (.inr (.inr (.inr l)))) =
      K.splitTerm τ grp (.inr (.inr (.inr l))) by
        change star (K.bondTerm τ grp l) = K.bondTerm τ grp l
        rw [hb.bondTerm_eq]
        exact isSelfAdjoint_unitaryBondTerm hb.star_jwAnnihilation hb.isCoefficientAlgebra _]

/-- **Local terms that do not interact commute with each other and with the adjoints.** -/
theorem commute_splitTerm_and_star {a b : P ⊕ E ⊕ V ⊕ E}
    (h : ¬SplitInteract (fun p ↦ (K.plaquette p).2.links) (K.bondLinks grp)
      (fun l ↦ (bond l).verts) a b) :
    Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b) ∧
      Commute (K.splitTerm τ grp a) (star (K.splitTerm τ grp b)) := by
  refine ⟨hb.commute_splitTerm h, hb.commute_star_splitTerm hU hE hM b (hb.commute_splitTerm h) ?_⟩
  rintro p rfl
  rcases a with p' | e | v | l
  · exact (hb.linkEntriesCommute.commute_wilsonLoop _ _).smul_left _
  · unfold wilsonLoop Matrix.trace
    exact Commute.sum_right _ _ _ fun i _ ↦ S.commute_linkEmb_wilsonLine_apply _
      (by rw [Lattice.Path.links_reverse]; exact h) i i
  · unfold wilsonLoop Matrix.trace
    exact Commute.sum_right _ _ _ fun i _ ↦ S.commute_matterEmb_wilsonLine v _ _ i i
  · exact (commute_bondTerm_of_forall fun _ _ ↦
      hb.linkEntriesCommute.commute_wilsonLoop_fermionHopping τ _ _).symm

variable [Fintype P] [Fintype E]
  (hHB : IsSelfAdjoint (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)) {J : ℝ}
  (hJ0 : 0 ≤ J) (hJ : ∀ a, ‖K.splitTerm τ grp a‖ ≤ J) (hbl : ∀ e, K.bondLinks grp e = {e})
  (hverts : ∀ e, (bond e).verts = Λ.linkEnds e)
  (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) {d : ℕ}
  (hdeg : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ 4 * (d - 1))
  {cls : E → Fin (2 * d)} (hm : IsMatchingSplitting Λ.linkEnds cls)
  (hball : ∀ s, ManyBody.HasBallGrowth (SimpleGraph.overlapGraph (Λ.termEnds K.plaquette)) s
    (3 ^ d * (4 * d ^ 2 + 1)) d)
  {l : List (ℝ × Fin (2 * d + 3))} {c : ℝ} (hc0 : 0 ≤ c) (hl : ∀ k, weight l k ≤ c) {p : ℕ}
  (hp : 1 ≤ p)
  (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l)
    ((-Complex.I) • K.fermionicHamiltonian τ) p)
include hHB hJ0 hJ hbl hverts hlinks hdeg hm hball hc0 hl hp hS

/-- **The Trotter error of an observable on a lattice in `d` dimensions.** For unitary bonds along
the links (arXiv:1804.02082, lines 395–401), self-adjoint electric and mass terms, local terms of
norm at most `J`, plaquettes of four links with at most `4 (d - 1)` of them at a link, `2 d` classes
of links that are matchings, and balls in the graph of the terms with at most
`3^d (4 d² + 1) (1 + r)^d` terms: if an observable `O` commutes with the local terms outside `s` and
with their adjoints, `N ≥ 8 G c |t|` steps of a product formula of order `p` over the parts, with
`G = (4 d + 2) J`, change its Heisenberg evolution by at most
`2 c p! (2 G c)^p |t|^{p+1}/N^p min (e^{8 G c |t|}) (e v_d(G |t|)) ‖O‖ J #s`. -/
theorem norm_heisenberg_le_of_lattice {t : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : 8 * ((4 * d + 2) * J) * c * |t| ≤ N) {O : 𝒜} {s : Finset (P ⊕ E ⊕ V ⊕ E)}
    (hO : ∀ a ∉ s, Commute (K.splitTerm τ grp a) O ∧ Commute (star (K.splitTerm τ grp a)) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N) *
          O * productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • K.fermionicHamiltonian τ) * O *
          exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      2 * c * p ! * (2 * ((4 * d + 2) * J) * c) ^ p * (|t| ^ (p + 1) / N ^ p) *
        min (Real.exp (8 * ((4 * d + 2) * J) * c * |t|))
          (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) *
            (‖O‖ * (s.card * J)) := by
  have hg0 : 0 ≤ (4 * d + 2) * J := by positivity
  have hH := hb.isSelfAdjoint_fermionicParts cls hHB
    (isSelfAdjoint_sum _ fun e _ ↦ hE e) (isSelfAdjoint_sum _ fun v _ ↦ hM v)
  have hverts' : (fun e ↦ (bond e).verts) = Λ.linkEnds := funext hverts
  have hbl' : K.bondLinks grp = fun e ↦ {e} := funext hbl
  have hr : ∀ a b, ¬SplitInteract (fun p ↦ (K.plaquette p).2.links) (fun e ↦ {e}) Λ.linkEnds a b →
      Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b) ∧
        Commute (K.splitTerm τ grp a) (star (K.splitTerm τ grp b)) := fun a b h ↦
    hb.commute_splitTerm_and_star hU hE hM (by rwa [hbl', hverts'])
  have hsymm : ∀ a b, SplitInteract (fun p ↦ (K.plaquette p).2.links) (fun e ↦ {e}) Λ.linkEnds a b →
      SplitInteract (fun p ↦ (K.plaquette p).2.links) (fun e ↦ {e}) Λ.linkEnds b a := fun a b h ↦ by
    rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
      first
      | exact h
      | exact fun h' ↦ h h'.symm
  have hg : ∀ a, ∑ b with SplitInteract (fun p ↦ (K.plaquette p).2.links) (fun e ↦ {e})
      Λ.linkEnds a b, ‖K.splitTerm τ grp b‖ ≤ (4 * d + 2) * J := fun a ↦ by
    refine (Finset.sum_le_card_nsmul _ _ J fun b _ ↦ hJ b).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_splitInteract_le hlinks hdeg hm a) hJ0
  have hΓ : ∀ a b, SplitInteract (fun p ↦ (K.plaquette p).2.links) (fun e ↦ {e}) Λ.linkEnds a b →
      b = a ∨ (SimpleGraph.overlapGraph (Λ.termEnds K.plaquette)).Adj a b := fun a b h ↦ by
    refine or_iff_not_imp_left.mpr fun hne ↦
      SimpleGraph.overlapGraph_adj_iff_not_disjoint.mpr ⟨Ne.symm hne, ?_⟩
    have hpe : ∀ {p e}, e ∈ (K.plaquette p).2.links →
        ¬Disjoint (K.plaquette p).2.vertices (Λ.linkEnds e) := fun {p e} he hd ↦
      Finset.disjoint_left.mp hd (Λ.linkEnds_subset_vertices _ he
        (Λ.mem_linkEnds.mpr (.inl rfl))) (Λ.mem_linkEnds.mpr (.inl rfl))
    have hee : ∀ {e e'}, e ∈ ({e'} : Finset E) → ¬Disjoint (Λ.linkEnds e) (Λ.linkEnds e') :=
      fun {e e'} he hd ↦ by
        obtain rfl := Finset.mem_singleton.mp he
        exact Finset.disjoint_left.mp hd (Λ.mem_linkEnds.mpr (.inl rfl))
          (Λ.mem_linkEnds.mpr (.inl rfl))
    rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
      first
      | exact h.elim
      | exact hpe h
      | exact fun hd ↦ hpe h hd.symm
      | exact hee h
      | exact fun hd ↦ hee h hd.symm
      | exact fun hd ↦ Finset.disjoint_singleton_left.mp hd h
      | exact fun hd ↦ Finset.disjoint_singleton_right.mp hd h
  have h1 := K.norm_heisenberg_fermionic_le τ grp cls hH hc0 hl hp hS _ (fun a b h ↦ (hr a b h).1)
    hsymm hg hN0 hN fun a ha ↦ (hO a ha).1
  have h2 := K.norm_heisenberg_fermionic_le_of_ballGrowth τ grp cls hH hc0 hl hp hS _ hr hsymm hg hJ
    hΓ one_pos (hball s) hN0 hN hO
  have hc : 0 ≤ 2 * c * p ! * (2 * ((4 * d + 2) * J) * c) ^ p * (|t| ^ (p + 1) / N ^ p) := by
    positivity
  have hsum : ∑ a ∈ s, ‖K.splitTerm τ grp a‖ ≤ s.card * J :=
    (Finset.sum_le_card_nsmul _ _ J fun a _ ↦ hJ a).trans_eq (nsmul_eq_mul _ _)
  rcases min_choice (Real.exp (8 * ((4 * d + 2) * J) * c * |t|))
    (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) with h | h <;> rw [h]
  · exact h1.trans (by gcongr)
  · have h3 := coneVolume_le_hypercubicConeVolume d (mul_nonneg hg0 (abs_nonneg t))
    rw [show 2 * Real.exp 1 * ((4 * d + 2) * J * |t|) =
      2 * (Real.exp 1 * ((4 * d + 2) * J)) * |t| / 1 by ring] at h3
    refine h2.trans ?_
    calc _ ≤ 2 * Real.exp 1 * c * p ! * (2 * ((4 * d + 2) * J) * c) ^ p *
          (|t| ^ (p + 1) / N ^ p) * (‖O‖ * (J * (s.card *
            hypercubicConeVolume d ((4 * d + 2) * J * |t|)))) := by gcongr
      _ = _ := by ring

/-- **The Trotter error of a Wilson loop on a lattice in `d` dimensions**: under the hypotheses of
`norm_heisenberg_le_of_lattice` the error is at most
`2 c p! (2 G c)^p |t|^{p+1}/N^p min (e^{8 G c |t|}) (e v_d(G |t|)) ‖W(γ)‖ #γ J` with
`G = (4 d + 2) J`, for a loop `γ` with `#γ` links. The loop commutes with every local term except
the electric terms of its links. -/
theorem norm_heisenberg_wilsonLoop_le_of_lattice {t : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : 8 * ((4 * d + 2) * J) * c * |t| ≤ N) {z : V} (γ : Λ.Path z z) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N) *
          S.wilsonLoop γ * productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l
            (t / N) ^ N -
        exp ((Complex.I * t) • K.fermionicHamiltonian τ) * S.wilsonLoop γ *
          exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      2 * c * p ! * (2 * ((4 * d + 2) * J) * c) ^ p * (|t| ^ (p + 1) / N ^ p) *
        min (Real.exp (8 * ((4 * d + 2) * J) * c * |t|))
          (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) *
            (‖S.wilsonLoop γ‖ * (γ.links.card * J)) := by
  refine (hb.norm_heisenberg_le_of_lattice hU hE hM hHB hJ0 hJ hbl hverts hlinks hdeg hm hball hc0
    hl hp hS hN0 hN (O := S.wilsonLoop γ)
    (s := γ.links.map ⟨fun e ↦ .inr (.inl e), fun _ _ h ↦ by simpa using h⟩) fun a ha ↦ ?_).trans_eq
    (by rw [Finset.card_map])
  have h1 : Commute (S.wilsonLoop γ) (K.splitTerm τ grp a) := by
    rcases a with p | e | v | b
    · exact (hb.linkEntriesCommute.commute_wilsonLoop _ _).smul_right _
    · unfold wilsonLoop Matrix.trace
      exact (Commute.sum_right _ _ _ fun i _ ↦ S.commute_linkEmb_wilsonLine_apply _
        (fun he ↦ ha (Finset.mem_map.mpr ⟨e, he, rfl⟩)) i i).symm
    · unfold wilsonLoop Matrix.trace
      exact (Commute.sum_right _ _ _ fun i _ ↦ S.commute_matterEmb_wilsonLine v _ _ i i).symm
    · exact commute_bondTerm_of_forall fun _ _ ↦
        hb.linkEntriesCommute.commute_wilsonLoop_fermionHopping τ γ _
  exact ⟨h1.symm, (hb.commute_star_splitTerm hU hE hM a h1 fun _ _ ↦
    hb.linkEntriesCommute.commute_wilsonLoop _ _).symm⟩

/-- **The Trotter error of a meson string** `ψ†_x W(γ) ψ_y` **on a lattice in `d` dimensions**,
along a path `γ` from `x` to `y`: under the hypotheses of `norm_heisenberg_le_of_lattice`, for hops
whose end points are those of their link, the error is at most
`2 c p! (2 G c)^p |t|^{p+1}/N^p min (e^{8 G c |t|}) (e v_d(G |t|)) ‖ψ†_x W(γ) ψ_y‖ (#γ + 4 d + 2) J`
with `G = (4 d + 2) J`. The string commutes with every local term except the electric terms of its
links and the mass terms and the at most `4 d` bonds at its end points. -/
theorem norm_heisenberg_fermionHopping_le_of_lattice
    (hbv : ∀ e, K.bondVertices grp e = Λ.linkEnds e) {t : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : 8 * ((4 * d + 2) * J) * c * |t| ≤ N) {x y : V} (γ : Λ.Path x y) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N) *
          S.fermionHopping τ γ *
          productFormula (fun k ↦ (-Complex.I) • K.fermionicParts τ grp cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • K.fermionicHamiltonian τ) * S.fermionHopping τ γ *
          exp ((-Complex.I * t) • K.fermionicHamiltonian τ)‖ ≤
      2 * c * p ! * (2 * ((4 * d + 2) * J) * c) ^ p * (|t| ^ (p + 1) / N ^ p) *
        min (Real.exp (8 * ((4 * d + 2) * J) * c * |t|))
          (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) *
            (‖S.fermionHopping τ γ‖ * ((γ.links.card + 4 * d + 2) * J)) := by
  have hstar : ∀ v, (Finset.univ.filter fun e ↦ v ∈ Λ.linkEnds e).card ≤ 2 * d := fun v ↦ by
    have h1 := hm.sum_star_le v (g := fun _ ↦ 1) fun _ ↦ zero_le_one
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  let B : Finset E := Finset.univ.filter (fun e ↦ x ∈ Λ.linkEnds e) ∪
    Finset.univ.filter fun e ↦ y ∈ Λ.linkEnds e
  let s : Finset (P ⊕ E ⊕ V ⊕ E) :=
    (∅ : Finset P).disjSum (γ.links.disjSum (({x, y} : Finset V).disjSum B))
  have hs : (s.card : ℝ) ≤ γ.links.card + 4 * d + 2 := by
    have h1 : B.card ≤ 2 * d + 2 * d :=
      (Finset.card_union_le _ _).trans (add_le_add (hstar x) (hstar y))
    have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
    have h3 : s.card ≤ γ.links.card + 4 * d + 2 := by
      simp only [s, Finset.card_disjSum, Finset.card_empty]
      omega
    exact_mod_cast h3
  refine (hb.norm_heisenberg_le_of_lattice hU hE hM hHB hJ0 hJ hbl hverts hlinks hdeg hm hball hc0
    hl hp hS hN0 hN (O := S.fermionHopping τ γ) (s := s) fun a ha ↦ ?_).trans ?_
  swap
  · have hv : 0 ≤ hypercubicConeVolume d ((4 * d + 2) * J * |t|) := by
      unfold hypercubicConeVolume
      positivity
    gcongr
  have h1 : Commute (S.fermionHopping τ γ) (K.splitTerm τ grp a) := by
    simp only [s, B] at ha
    rcases a with p | e | v | b
    · exact ((hb.linkEntriesCommute.commute_wilsonLoop_fermionHopping τ _ γ).smul_left _).symm
    · exact (S.commute_linkEmb_fermionHopping τ _ fun he ↦ ha (by simpa using he)).symm
    · have hv : v ≠ x ∧ v ≠ y := by simpa using ha
      refine (S.commute_matterEmb_fermionHopping τ (fun v ↦ ?_) hv.1 hv.2 γ).symm
      rw [hb.mass_eq]
      exact (hb.isJWString v).commute_number.smul_left _
    · have hB : x ∉ Λ.linkEnds b ∧ y ∉ Λ.linkEnds b := by simpa using ha
      refine commute_bondTerm_of_forall fun h hh ↦
        S.commute_fermionHopping_fermionHopping_of_wilsonLine τ hb.isJWString γ _ ?_
          (hb.linkEntriesCommute.commute_wilsonLine _ _)
      refine Finset.disjoint_of_subset_right (u := Λ.linkEnds b) (fun v hv ↦ ?_) ?_
      · rw [← hbv]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        exacts [mem_bondVertices_fst hh, mem_bondVertices_snd hh]
      · simpa using hB
  exact ⟨h1.symm, (hb.commute_star_splitTerm hU hE hM a h1 fun _ _ ↦
    (hb.linkEntriesCommute.commute_wilsonLoop_fermionHopping τ _ γ).symm).symm⟩

end HasUnitaryBonds

end KogutSusskind

end GaugeSystem

end LGT
