/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.TrotterHypercubic
import LGTLean.Reduction.Digital.HypercubicStep
import LGTLean.Reduction.Digital.TrotterAnyOrder

/-!
# The digital simulation of a finite gauge group with staggered fermions in three dimensions

The digital algorithm of arXiv:1804.02082 for the model of
`LGTLean.Models.FiniteGroupFermion.Hypercubic`: a finite gauge group with staggered fermions
charged under a character, on the periodic lattice `(ℤ_L)^d` with `L` even. The source treats
`d = 3`; the statements hold for every `d ≥ 1`. The controls, one in every even cube, start in
`|e, …, e⟩`.

* **One time step.** The circuits in the order of `sequence` (line 520) act on
  `|ψ⟩ ⊗ |e, …, e⟩` as `W_τ = W_M W_E W_{GM,do} ⋯ W_{GM,1o} W_{GM,de} ⋯ W_{GM,1e} W_B` with
  `W_B = e^{-iτH_B}` (`LGT.FiniteGroupFermion.sequence_mul_attachKet`); for `d = 3` there are six
  gauge–matter factors (`LGT.FiniteGroupFermion.sequence_three_mul_attachKet`).
* **Many time steps.** `N` steps `W_τ` differ from `e^{-iHt}` by at most the closed form of
  `firstordertrott` (`LGT.FiniteGroupFermion.norm_sequence_pow_mul_attachKet_sub_le`), and so do
  `N` steps in the order of `Trott`, line 560
  (`LGT.FiniteGroupFermion.norm_trott_pow_mul_attachKet_sub_le`). `N` steps of the symmetric
  formula differ from `e^{-iHt}` by at most that of `secondordertrott`
  (`LGT.FiniteGroupFermion.norm_symmetricTrott_pow_mul_attachKet_sub_le`). The bounds compare the
  state of links, matter and controls after the circuits with `e^{-iHt}|ψ⟩ ⊗ |e, …, e⟩`, in
  operator norm. No hypothesis on norms or commutators remains.
* **Gauge invariance** of the digitized evolution for every size of the time step
  (`LGT.FiniteGroupFermion.commute_gauge_prod_exp`, line 525).

The magnetic circuits may be taken in any order. All statements hold for the circuits in which the
links and the fermions interact directly and for those in which every interaction is mediated by
the controls (lines 501–515), chosen by `mediated`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, lines 236–624.

**Scope restriction (finite groups, one-dimensional representation, even hypercubic torus):** as
in `LGTLean.Models.FiniteGroupFermion.TrotterHypercubic`; the error bounds need `L > 2`.
**Local fix (Trotter constants):** the gauge–matter constant is `(2d - 1)/2`, not the printed
`(2d - 1)/4`, and the second-order bound contains two nested commutators that the source omits.
Both are documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.classPart` — the gauge–matter parts in the order of the source.
* `LGT.FiniteGroupFermion.digitalSequence` — a sequence of digital circuits for the model.
* `LGT.FiniteGroupFermion.sequenceOrder` — the order of `sequence`, line 520.
* `LGT.FiniteGroupFermion.trottOrder` — the order of `Trott`, line 560.

## Main results

* `LGT.FiniteGroupFermion.sequence_mul_attachKet`,
  `LGT.FiniteGroupFermion.sequence_three_mul_attachKet` — the time step `W_τ`.
* `LGT.FiniteGroupFermion.norm_sequence_pow_mul_attachKet_sub_le`,
  `LGT.FiniteGroupFermion.norm_trott_pow_mul_attachKet_sub_le`,
  `LGT.FiniteGroupFermion.norm_symmetricTrott_pow_mul_attachKet_sub_le` — the error of the digital
  simulation.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Digital

/-- **Repeated circuits**: if `W` acts on `|ψ⟩ ⊗ |v⟩` as `R` on the system and returns the ancilla
to `|v⟩`, then `W^N` acts as `R^N`. -/
theorem pow_mul_attachKet {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {W : Matrix (a × b) (a × b) ℂ} {R : Matrix a a ℂ} {v : b → ℂ}
    (h : W * attachKet v = attachKet v * R) (N : ℕ) :
    W ^ N * attachKet v = attachKet v * R ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_succ]

/-- Attaching the ancilla in the basis state `|e⟩` does not increase norms. -/
theorem norm_attachKet_single_mul_le {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (i : b) (X : Matrix a a ℂ) :
    ‖(attachKet (Pi.single i (1 : ℂ)) : Matrix (a × b) a ℂ) * X‖ ≤ ‖X‖ := by
  have hv : star (Pi.single i (1 : ℂ) : b → ℂ) ⬝ᵥ Pi.single i (1 : ℂ) = 1 := by simp
  have h := l2_opNorm_conjTranspose_mul_self
    ((attachKet (Pi.single i (1 : ℂ)) : Matrix (a × b) a ℂ) * X)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (attachKet _) X,
    conjTranspose_attachKet_mul_attachKet, hv, one_smul, Matrix.one_mul,
    l2_opNorm_conjTranspose_mul_self] at h
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr h.ge

/-- **The error of repeated circuits**: if `W` acts on `|ψ⟩ ⊗ |i⟩` as `R` and returns the ancilla to
the basis state `|i⟩`, then `W^N` approximates `X` on these states as well as `R^N` does on the
system. -/
theorem norm_pow_mul_attachKet_sub_le {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {W : Matrix (a × b) (a × b) ℂ} {R : Matrix a a ℂ} {i : b}
    (h : W * attachKet (Pi.single i (1 : ℂ)) = attachKet (Pi.single i (1 : ℂ)) * R)
    (X : Matrix a a ℂ) (N : ℕ) :
    ‖W ^ N * attachKet (Pi.single i (1 : ℂ)) - attachKet (Pi.single i (1 : ℂ)) * X‖ ≤
      ‖X - R ^ N‖ := by
  rw [pow_mul_attachKet h, ← Matrix.mul_sub, norm_sub_rev X]
  exact norm_attachKet_single_mul_le i _

end Digital

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L d : ℕ}

/-- **The gauge–matter parts in the order of the source**, `1e, 2e, …, de, 1o, 2o, …, do`: the part
`d π + μ` is that of the links of direction `μ` at the cubes of parity `π`, as in
`LGT.FiniteGroupFermion.hypercubicClass`. arXiv:1804.02082, lines 397–403 and 520–524. -/
def classPart (i : Fin (2 * d)) : CubePart d :=
  .gaugeMatter (finProdFinEquiv.symm i).2 ((finProdFinEquiv.symm i).1.val : ZMod 2)

/-- **The order of the time step `W_τ`** (`sequence`, line 520), the leftmost factor first:
`W_M W_E W_{GM,do} ⋯ W_{GM,1e} W_B`, with the magnetic parts in the order `l`. -/
def sequenceOrder (l : List (Plane d × ZMod 2)) : List (CubePart d) :=
  .mass :: .electric :: ((List.ofFn classPart).reverse ++ l.map fun q ↦ .magnetic q.1 q.2)

/-- **The order of the product formula** (`Trott`, line 560), the leftmost factor first:
`W_B W_E W_M W_{GM,1} ⋯ W_{GM,2d}`, with the magnetic parts in the order `l`. -/
def trottOrder (l : List (Plane d × ZMod 2)) : List (CubePart d) :=
  (l.map fun q ↦ .magnetic q.1 q.2) ++ .electric :: .mass :: List.ofFn classPart

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L] (hL : 2 ∣ L)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (Fin d → ZMod L)]

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => hypercubicModel (d := d) c hL elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => hypercubicSystem (d := d) c hL

/-- The parts of the Hamiltonian of the model. -/
local notation "ℍ" => cubePartHamiltonian hL (fun _ ↦ parity ℂ) 𝕂 (fun _ ↦ lamGM)
  (fun _ ↦ star lamGM)

/-- The controls in `|e, …, e⟩`, attached to a state of the links and the matter. -/
local notation "𝕔" => (attachKet (Pi.single (1 : EvenCube (d := d) hL → G) (1 : ℂ)) :
  Matrix (HypercubicConfig L d G (HypercubicMatterConfig L d) × (EvenCube (d := d) hL → G))
    (HypercubicConfig L d G (HypercubicMatterConfig L d)) ℂ)

/-- **The sum of the gauge–matter terms of a class** is a part of the Hamiltonian of the digital
algorithm. arXiv:1804.02082, lines 397–403. -/
theorem cubePartHamiltonian_classPart (i : Fin (2 * d)) :
    ℍ (classPart i) = (𝕂).gaugeMatter (fun _ ↦ parity ℂ) Prod.fst (hypercubicClass hL) i := by
  obtain ⟨⟨a, μ⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hcls : ∀ (x : Fin d → ZMod L) (ν : Fin d),
      hypercubicClass hL (x, ν) = finProdFinEquiv (a, μ) ↔
        hypercubicParity hL x = (a.val : ZMod 2) ∧ ν = μ := fun x ν ↦ by
    rw [hypercubicClass, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.ext_iff]
    refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, ZMod.natCast_zmod_val]
    · simp only [h, ZMod.val_natCast, Nat.mod_eq_of_lt a.2]
  simp only [classPart, Equiv.symm_apply_apply, cubePartHamiltonian, KogutSusskind.gaugeMatter]
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [hcls]
  rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν]) (by simp)]
  simp only [and_true]
  split_ifs
  · exact (KogutSusskind.bondTerm_linkHopping (S := 𝕊) _ _ _ _ _ _ (fun _ ↦ lamGM)
      (fun _ ↦ star lamGM) (x, μ)).symm
  · rfl

variable (κ : Fin d) (mediated : Bool)

/-- **A sequence of digital circuits for the model**, the leftmost circuit first, each for the
time `τ` with `s = -iτ`; the controls sit in the even cubes and are moved by `κ̂` for the odd
parts. -/
def digitalSequence (w : List (CubePart d)) (s : ℂ) :
    Matrix (HypercubicConfig L d G (HypercubicMatterConfig L d) × (EvenCube (d := d) hL → G))
      (HypercubicConfig L d G (HypercubicMatterConfig L d) × (EvenCube (d := d) hL → G)) ℂ :=
  (w.map fun k ↦ cubeCircuit hL κ (fun _ ↦ parity ℂ) 𝕂 (fun _ ↦ lamGM) (fun _ ↦ star lamGM)
    (isGroupElementBasis_hypercubic c hL) mediated k s).prod

/-- **Every sequence of digital circuits is exact on the model.** -/
theorem digitalSequence_mul_attachKet (w : List (CubePart d)) (s : ℂ) :
    digitalSequence c hL elec helec lamE lamB lamGM m κ mediated w s * 𝕔 =
      𝕔 * (w.map fun k ↦ exp (s • ℍ k)).prod :=
  list_prod_mul_attachKet (fun k ↦ cubeCircuit_mul_attachKet hL κ _ _ _ _
    (isGroupElementBasis_hypercubic c hL) (isLinkDiagonal_hypercubic c hL)
    (fun _ ↦ HardCoreBoson.parity_mem_invariants c _) mediated k s) w

variable {l : List (Plane d × ZMod 2)} (hl : l.Nodup) (hmem : ∀ q, q ∈ l)

include hl hmem in
/-- The magnetic circuits of the model combine to `e^{s H_B}`. -/
theorem prod_magnetic_hypercubicModel (s : ℂ) :
    (l.map fun q ↦ exp (s • ℍ (.magnetic q.1 q.2))).prod =
      exp (s • ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2) :=
  list_prod_exp_magnetic hL _ _ _ _ (isGroupElementBasis_hypercubic c hL)
    (isLinkDiagonal_hypercubic c hL) rfl hl hmem s

include hl hmem in
/-- **The time step of the digital algorithm** (`sequence`): the circuits act on
`|ψ⟩ ⊗ |e, …, e⟩` as
`W_τ = W_M W_E W_{GM,do} ⋯ W_{GM,1o} W_{GM,de} ⋯ W_{GM,1e} W_B`, `W_B = e^{-iτH_B}`, for
`s = -iτ`, and return the controls to `|e, …, e⟩`. arXiv:1804.02082, line 520. -/
theorem sequence_mul_attachKet (s : ℂ) :
    digitalSequence c hL elec helec lamE lamB lamGM m κ mediated (sequenceOrder l) s * 𝕔 =
      𝕔 * (exp (s • ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) * exp (s • (𝕊).electric (𝕂).electric) *
        (List.ofFn fun i : Fin (2 * d) ↦ exp (s • ℍ (classPart i))).reverse.prod *
        exp (s • ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2)) := by
  rw [digitalSequence_mul_attachKet,
    ← prod_magnetic_hypercubicModel c hL elec helec lamE lamB lamGM m hl hmem]
  simp only [sequenceOrder, List.map_cons, List.map_append, List.map_reverse, List.map_ofFn,
    List.map_map, List.prod_cons, List.prod_append, mul_assoc]
  rfl

/-- **The digitized evolution is gauge invariant**: every product of the evolutions of the parts,
in particular the time step `W_τ`, commutes with the gauge transformations, whatever the size of the
time step. arXiv:1804.02082, line 525. -/
theorem commute_gauge_prod_exp (g : (Fin d → ZMod L) → G) (w : List (CubePart d)) (s : ℂ) :
    Commute ((𝕊).gauge g : Matrix _ _ ℂ) (w.map fun k ↦ exp (s • ℍ k)).prod := by
  have h := commute_gauge_exp_cubePartHamiltonian hL (fun _ ↦ parity ℂ) 𝕂 (fun _ ↦ lamGM)
    (fun _ ↦ star lamGM) (fun _ ↦ HardCoreBoson.parity_mem_invariants c _) g
  induction w with
  | nil => exact Commute.one_right _
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons]
    exact (h k s).mul_right ih

/-! ### The error of the digital simulation -/

variable (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

variable [Fact (1 < L)]

include hlamE hm helecH in
/-- **The first-order Trotter error of the model in every order of the parts**, for `L > 2`: the
bound of `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubic` for any arrangement `o` of
`H_B`, `H_E`, `H_M` and the `2d` gauge–matter parts. arXiv:1804.02082, `firstordertrott`,
lines 567–573. -/
theorem norm_exp_sub_trotter_perm_le_hypercubic (hL2 : 2 < L) {o : List (Fin 3 ⊕ Fin (2 * d))}
    (ho : o.Perm (KogutSusskind.splitOrder (2 * d))) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        (o.map fun k ↦ exp ((-Complex.I * (t / N : ℝ)) •
          (𝕂).splitPart (fun _ ↦ parity ℂ) Prod.fst (hypercubicClass hL) k)).prod ^ N‖ ≤
      t ^ 2 * (d * L ^ d) / N *
        (4 * (d - 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) *
            (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) +
          ‖lamGM‖ * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) + ‖m‖ * ‖lamGM‖ +
          (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  have h := KogutSusskind.norm_exp_sub_trotter_perm_le_unitaryBond (K := 𝕂)
    (grp := Prod.fst) (hypercubicClass hL) (fun v ↦ isJWString_parity c _) (fun v ↦ isCAR c _)
    (star_jwAnnihilation (isSelfAdjointString_hypercubic c hL) (isAdjointMatter_hypercubic c hL))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal_hypercubic c hL))
    (hypercubicBond c hL lamGM) (bondTerm_hypercubicModel c hL elec helec lamE lamB lamGM m)
    (fun _ _ h ↦ eq_of_verts_hypercubicBond_eq c hL lamGM hL2 h)
    (mass_hypercubicModel c hL elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis_hypercubic c hL))
    (isHermitian_magnetic_hypercubic c hL elec helec lamE lamB lamGM m)
    (isHermitian_electric_hypercubic c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (isHermitian_mass_hypercubic c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (norm_electric_le_iSup_hypercubic c hL elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup_hypercubic c hL elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_hypercubicStaggeredSign_le hL m) (fun _ ↦ le_rfl)
    ho t hN
  have hcls := hypercubicClass_eq_iff (d := d) hL
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_unit, Nat.cast_one,
    KogutSusskind.sum_card_filter_mem_links (𝕂)
      (card_links_plaquette_hypercubicModel c hL elec helec lamE lamB lamGM m),
    KogutSusskind.sum_card_bondLinks (𝕂) Prod.fst
      (bondLinks_hypercubicModel c hL elec helec lamE lamB lamGM m),
    KogutSusskind.sum_card_meet_lt (𝕂) Prod.fst (hypercubicClass hL)
      (bondLinks_hypercubicModel c hL elec helec lamE lamB lamGM m)
      (by convert isMatchingSplitting_hypercubicModel c hL elec helec lamE lamB lamGM m hL2 hcls),
    card_links_hypercubic, card_vertices_hypercubic, card_plaquettes_hypercubic]
  push_cast
  field_simp
  ring

include hl hmem hlamE hm helecH in
/-- **The error of the digital simulation with the time step `sequence`**: `N` digital steps of
time `t/N` act on `|ψ⟩ ⊗ |e, …, e⟩` as `e^{-iHt}` up to
`t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²)` in operator norm, and return
the controls to `|e, …, e⟩` up to the same error. arXiv:1804.02082, `sequence` (line 520) and
`firstordertrott` (lines 567–573). -/
theorem norm_sequence_pow_mul_attachKet_sub_le (hL2 : 2 < L) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖digitalSequence c hL elec helec lamE lamB lamGM m κ mediated (sequenceOrder l)
            (-Complex.I * (t / N : ℝ)) ^ N * 𝕔 -
        𝕔 * exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
      t ^ 2 * (d * L ^ d) / N *
        (4 * (d - 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) *
            (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) +
          ‖lamGM‖ * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) + ‖m‖ * ‖lamGM‖ +
          (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  refine (norm_pow_mul_attachKet_sub_le (sequence_mul_attachKet c hL elec helec lamE lamB lamGM m
    κ mediated hl hmem _) _ N).trans ?_
  have ho : (.inl 2 :: .inl 1 :: ((List.ofFn (Sum.inr (α := Fin 3) (β := Fin (2 * d)))).reverse ++
      [.inl 0])).Perm (KogutSusskind.splitOrder (2 * d)) := by
    refine ((List.perm_append_comm.trans ((List.reverse_perm _).cons _)).cons _ |>.cons _).trans ?_
    refine (List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).trans ?_)
    exact List.Perm.swap _ _ _
  have h := norm_exp_sub_trotter_perm_le_hypercubic c hL elec helec lamE lamB lamGM m hlamE hm
    helecH hL2 ho t hN
  refine le_of_eq_of_le ?_ h
  congr 3
  simp only [cubePartHamiltonian_classPart, List.map_cons, List.map_append, List.map_reverse,
    List.map_ofFn, List.prod_cons, List.prod_append, List.map_nil, List.prod_nil, mul_one,
    mul_assoc]
  rfl

private theorem prod_map_trottOrder {R : Type*} [Monoid R] (f : CubePart d → R) :
    ((trottOrder l).map f).prod = (l.map fun q ↦ f (.magnetic q.1 q.2)).prod * f .electric *
      f .mass * (List.ofFn fun i ↦ f (classPart i)).prod := by
  simp only [trottOrder, List.map_cons, List.map_append, List.map_ofFn, List.map_map,
    List.prod_cons, List.prod_append, mul_assoc]
  rfl

private theorem prod_map_reverse_trottOrder {R : Type*} [Monoid R] (f : CubePart d → R) :
    ((trottOrder l).reverse.map f).prod = (List.ofFn fun i ↦ f (classPart i)).reverse.prod *
      f .mass * f .electric * (l.reverse.map fun q ↦ f (.magnetic q.1 q.2)).prod := by
  simp only [trottOrder, List.map_append, List.map_ofFn, List.map_map, List.map_reverse,
    List.reverse_append, List.reverse_cons, List.prod_append, List.map_cons, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one, mul_assoc]
  rfl

include hl hmem hlamE hm helecH in
/-- **The error of the digital simulation in the order of `Trott`**, with the bound of
`firstordertrott`. arXiv:1804.02082, lines 556–573. -/
theorem norm_trott_pow_mul_attachKet_sub_le (hL2 : 2 < L) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖digitalSequence c hL elec helec lamE lamB lamGM m κ mediated (trottOrder l)
            (-Complex.I * (t / N : ℝ)) ^ N * 𝕔 -
        𝕔 * exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
      t ^ 2 * (d * L ^ d) / N *
        (4 * (d - 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) *
            (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) +
          ‖lamGM‖ * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) + ‖m‖ * ‖lamGM‖ +
          (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  refine (norm_pow_mul_attachKet_sub_le (digitalSequence_mul_attachKet c hL elec helec lamE lamB
    lamGM m κ mediated _ _) _ N).trans ?_
  rw [prod_map_trottOrder, prod_magnetic_hypercubicModel c hL elec helec lamE lamB lamGM m hl hmem]
  simp only [cubePartHamiltonian_classPart]
  exact norm_exp_sub_trotter_le_hypercubic c hL elec helec lamE lamB lamGM m hlamE hm helecH hL2
    (hypercubicClass_eq_iff hL) t hN

include hl hmem hlamE hm helecH in
/-- **The error of the second-order digital simulation**: `N` symmetric digital steps, each the
circuits of `Trott` for the time `t/(2N)` followed by the same circuits in the reversed order, with
the bound of `secondordertrott`. arXiv:1804.02082, lines 543–560 and 579–586. -/
theorem norm_symmetricTrott_pow_mul_attachKet_sub_le (hL2 : 2 < L) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖digitalSequence c hL elec helec lamE lamB lamGM m κ mediated
            (trottOrder l ++ (trottOrder l).reverse) (-Complex.I * (t / (2 * N) : ℝ)) ^ N * 𝕔 -
        𝕔 * exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
      |t| ^ 3 * (d * L ^ d) / (6 * N ^ 2) *
        ((d - 1) * (32 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
              (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ^ 2 +
            8 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
              (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ +
            16 * (d - 1) *
              (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) ^ 2 *
              (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖)) +
          2 * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖m‖ * ‖lamGM‖ +
          2 * (4 * d - 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ ^ 2 +
          (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ^ 2 * ‖lamGM‖ +
          4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3) := by
  refine (norm_pow_mul_attachKet_sub_le (digitalSequence_mul_attachKet c hL elec helec lamE lamB
    lamGM m κ mediated _ _) _ N).trans ?_
  rw [List.map_append, List.prod_append, prod_map_trottOrder, prod_map_reverse_trottOrder,
    prod_magnetic_hypercubicModel c hL elec helec lamE lamB lamGM m hl hmem,
    prod_magnetic_hypercubicModel c hL elec helec lamE lamB lamGM m (List.nodup_reverse.mpr hl)
      fun q ↦ List.mem_reverse.mpr (hmem q)]
  simp only [cubePartHamiltonian_classPart]
  exact norm_exp_sub_symmetricTrotter_le_hypercubic c hL elec helec lamE lamB lamGM m hlamE hm
    helecH hL2 (hypercubicClass_eq_iff hL) t hN

/-! ### Three dimensions -/

section Three

variable {L : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L]
  (hL : 2 ∣ L) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (Fin 3 → ZMod L)] (κ : Fin 3) (mediated : Bool)

/-- The Kogut–Susskind structure of the model on the cubic lattice. -/
local notation "𝕂₃" => hypercubicModel (d := 3) c hL elec helec lamE lamB lamGM m

/-- The gauge system of the model on the cubic lattice. -/
local notation "𝕊₃" => hypercubicSystem (d := 3) c hL

/-- **The time step of the source on the cubic lattice**: with the directions `0, 1, 2` for the
source's `1, 2, 3`, the parities `0`, `1` for `e`, `o`, and `s = -iτ`, the circuits act on
`|ψ⟩ ⊗ |e, …, e⟩` as
`W_τ = W_M W_E W_{GM,3o} W_{GM,2o} W_{GM,1o} W_{GM,3e} W_{GM,2e} W_{GM,1e} W_B`.
arXiv:1804.02082, `sequence`, line 520. -/
theorem sequence_three_mul_attachKet {l : List (Plane 3 × ZMod 2)} (hl : l.Nodup)
    (hmem : ∀ q, q ∈ l) (s : ℂ) :
    let W := fun k ↦ exp (s • cubePartHamiltonian hL (fun _ ↦ parity ℂ) 𝕂₃ (fun _ ↦ lamGM)
      (fun _ ↦ star lamGM) k)
    digitalSequence c hL elec helec lamE lamB lamGM m κ mediated (sequenceOrder l) s *
        attachKet (Pi.single (1 : EvenCube (d := 3) hL → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : EvenCube (d := 3) hL → G) (1 : ℂ)) * (W .mass * W .electric *
        (W (.gaugeMatter 2 1) * W (.gaugeMatter 1 1) * W (.gaugeMatter 0 1) *
          W (.gaugeMatter 2 0) * W (.gaugeMatter 1 0) * W (.gaugeMatter 0 0)) *
        exp (s • ∑ p, (𝕂₃).plaquetteCoupling p • (𝕊₃).wilsonLoop ((𝕂₃).plaquette p).2)) := by
  have h : (List.ofFn (classPart (d := 3))) = [.gaugeMatter 0 0, .gaugeMatter 1 0,
      .gaugeMatter 2 0, .gaugeMatter 0 1, .gaugeMatter 1 1, .gaugeMatter 2 1] := rfl
  intro W
  rw [sequence_mul_attachKet c hL elec helec lamE lamB lamGM m κ mediated hl hmem]
  have h' : (List.ofFn fun i : Fin (2 * 3) ↦ W (classPart i)) =
      (List.ofFn (classPart (d := 3))).map W := by rw [List.map_ofFn]; rfl
  have h₃ := h'.trans (congrArg (List.map W) h)
  refine congrArg (attachKet (Pi.single (1 : EvenCube (d := 3) hL → G) (1 : ℂ)) * ·)
    (congrArg (· * _) (congrArg₂ (· * ·) rfl ((congrArg (fun L ↦ L.reverse.prod) h₃).trans ?_)))
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

end Three

end FiniteGroupFermion

end LGT
