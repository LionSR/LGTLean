/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexWords
import LGTLean.Reduction.Digital.TrotterMatter
import LGTLean.Reduction.EffectiveTwo
import LGTLean.Reduction.FermionScreening

/-!
# The repulsion of two filled vertices with a common neighbour

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`: a state without
energy has no flux, full vertices of `B`, and any filling of `A`. Consider two links from `z ∈ B` to
different vertices `x`, `x'` of `A`, each of them empty or full, with the hopping amplitudes `t`,
`t'`. Let `σ` be the energy of one flux quantum, `m₀` that of a fermion that is missing in `B`, and
`D = σ + m₀`. In the fourth order of the effective theory the interaction of the two links is
(`LGT.YangMills.MatterSites.linkInteraction`)

* `2 N |t|² |t'|² / D³` if `x` and `x'` are empty,
* `-N |t|² |t'|² / (2 σ D²)` if one of them is empty and one is full: a fermion goes from `z` to the
  empty vertex, and one from the full vertex fills the hole,
* zero if both are full.

So two full vertices with a common neighbour have the interaction energy

`W |t|² |t'|²`, `W = 2 N / D³ + N / (σ D²) > 0`

(`LGT.YangMills.MatterSites.IsFreeModel.linkInteraction_second_difference`): **they repel each
other.** The first two moments of the link variable are those of `SU(N)`, `N ≥ 3`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

/-! ### Hops that leave one vertex -/

namespace GaugeSystem

variable {𝕜 G n V E 𝒜 : Type*} [CommRing 𝕜] [Group G] [Fintype n] [DecidableEq n]
  [DecidableEq E] {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)]
  [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) {τ : ∀ v, AM v} [LinearOrder V]
  [Fintype V]

/-- **Two hopping terms commute** if no fermion that one of them creates can be annihilated by the
other one, for example if both remove a fermion at the same vertex. -/
theorem commute_fermionHopping_of_ne (hJ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {x y x' y' : V} (p : Λ.Path x y) (q : Λ.Path x' y')
    (hyx : y ≠ x') (hxy : x ≠ y') (hL : Disjoint p.links q.links) :
    Commute (S.fermionHopping τ p) (S.fermionHopping τ q) :=
  S.commute_fermionHopping_of_forall τ (S.commute_fermionHopping_jwCreation hJ hc hyx p)
    (fun a b ↦ (S.commute_fermionHopping_of_forall τ
      (fun c ↦ S.commute_wilsonLine_jwCreation τ q a b x c)
      (fun c d ↦ S.commute_wilsonLine_apply_of_disjoint hL.symm a b c d)
      fun c ↦ S.commute_wilsonLine_jwAnnihilation τ q a b y c).symm)
    (S.commute_fermionHopping_jwAnnihilation hJ hc hxy p)

end GaugeSystem

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji m₀ : ℝ}
  {s : V → Bool} {e e' : E} {x y ξ : E ⊕ V → κ × Finset n}

/-! ### The ends of a link -/

variable (Λ s) in
/-- The end of a link in the full sublattice. -/
def fullEnd (e : E) : V := if s (Λ.src e) then Λ.src e else Λ.dst e

variable (Λ s) in
/-- The end of a link in the free sublattice. -/
def freeEnd (e : E) : V := if s (Λ.src e) then Λ.dst e else Λ.src e

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem ends_cases (e : E) : (fullEnd Λ s e = Λ.src e ∧ freeEnd Λ s e = Λ.dst e) ∨
    (fullEnd Λ s e = Λ.dst e ∧ freeEnd Λ s e = Λ.src e) := by
  rw [fullEnd, freeEnd]
  split_ifs
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

variable (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))

include hs

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem s_fullEnd (e : E) : s (fullEnd Λ s e) = true := by
  rw [fullEnd]
  split_ifs with h
  exacts [h, by rw [hs]; simpa using h]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem s_freeEnd (e : E) : s (freeEnd Λ s e) = false := by
  rw [freeEnd]
  split_ifs with h
  exacts [by rw [hs, h]; rfl, by simpa using h]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem fullEnd_ne_freeEnd (e e' : E) : fullEnd Λ s e ≠ freeEnd Λ s e' := fun h ↦ by
  have h1 := s_fullEnd hs e
  rw [h, s_freeEnd hs e'] at h1
  exact Bool.false_ne_true h1

omit hs

omit [Fintype V] [Fintype E] in
theorem inr_mem_hopSites_iff (v : V) : (.inr v : E ⊕ V) ∈ hopSites Λ e ↔
    v = fullEnd Λ s e ∨ v = freeEnd Λ s e := by
  rw [inr_mem_hopSites]
  rcases ends_cases (Λ := Λ) (s := s) e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact or_comm

/-! ### One hop -/

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)

section Hop

include hs hU hUl

/-- **One fermion moves** from the full to the free sublattice or back. -/
theorem card_of_hop (h : quarkTerm b Λ plaq β t r (.inr e) (ketL2 ξ) x ≠ 0) :
    ((x (.inr (freeEnd Λ s e))).2.card = (ξ (.inr (freeEnd Λ s e))).2.card + 1 ∧
        (x (.inr (fullEnd Λ s e))).2.card + 1 = (ξ (.inr (fullEnd Λ s e))).2.card ∨
      (x (.inr (freeEnd Λ s e))).2.card + 1 = (ξ (.inr (freeEnd Λ s e))).2.card ∧
        (x (.inr (fullEnd Λ s e))).2.card = (ξ (.inr (fullEnd Λ s e))).2.card + 1) ∧
      ∀ v, v ≠ freeEnd Λ s e → v ≠ fullEnd Λ s e →
        (x (.inr v)).2.card = (ξ (.inr v)).2.card := by
  have hne : Λ.src e ≠ Λ.dst e := fun h ↦ by
    have := hs e
    rw [← h] at this
    simp at this
  have hc := card_of_quarkTerm_hop_ne_zero hU hUl r e h
  have hsd : ∀ v, v ≠ freeEnd Λ s e → v ≠ fullEnd Λ s e → Λ.src e ≠ v ∧ Λ.dst e ≠ v :=
    fun v h1 h2 ↦ by
      rcases ends_cases (Λ := Λ) (s := s) e with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        (rw [h3] at h2; rw [h4] at h1)
      exacts [⟨Ne.symm h2, Ne.symm h1⟩, ⟨Ne.symm h1, Ne.symm h2⟩]
  constructor
  · rcases hc with hc | hc <;> have h1 := hc (Λ.src e) <;> have h2 := hc (Λ.dst e) <;>
      simp only [ite_true, hne, hne.symm, ite_false, add_zero, zero_add] at h1 h2 <;>
      rcases ends_cases (Λ := Λ) (s := s) e with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
    · right
      constructor
      · have h5 : ((x (.inr (Λ.dst e))).2.card : ℝ) + 1 = (ξ (.inr (Λ.dst e))).2.card := by
          rw [h2]; ring
        exact_mod_cast h5
      · exact_mod_cast h1
    · left
      constructor
      · exact_mod_cast h1
      · have h5 : ((x (.inr (Λ.dst e))).2.card : ℝ) + 1 = (ξ (.inr (Λ.dst e))).2.card := by
          rw [h2]; ring
        exact_mod_cast h5
    · left
      constructor
      · exact_mod_cast h2
      · have h5 : ((x (.inr (Λ.src e))).2.card : ℝ) + 1 = (ξ (.inr (Λ.src e))).2.card := by
          rw [h1]; ring
        exact_mod_cast h5
    · right
      constructor
      · have h5 : ((x (.inr (Λ.src e))).2.card : ℝ) + 1 = (ξ (.inr (Λ.src e))).2.card := by
          rw [h1]; ring
        exact_mod_cast h5
      · exact_mod_cast h2
  · intro v hv1 hv2
    obtain ⟨h3, h4⟩ := hsd v hv1 hv2
    rcases hc with hc | hc <;> have h1 := hc v <;>
      simp only [h3, h4, ite_false, add_zero] at h1 <;> exact_mod_cast h1

end Hop

section Towards

include hs hU hUl

variable (Λ s plaq β t e) in
/-- **A hop from a full vertex to an empty one**: on the configurations with an empty end in `A` a
hopping term acts as its part that moves a fermion there. -/
theorem exists_hopTowards :
    letI := rankOrder r
    ∃ (z : ℂ) (p : Λ.Path (freeEnd Λ s e) (fullEnd Λ s e)), p.links = {e} ∧
      ∀ ξ : E ⊕ V → κ × Finset n, (ξ (.inr (freeEnd Λ s e))).2 = ∅ →
        quarkTerm b Λ plaq β t r (.inr e) (ketL2 ξ) =
          z • extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n))
            ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).fermionHopping
              (fun _ ↦ FermionFock.parity) p) (ketL2 ξ) := by
  let _ := rankOrder r
  have h := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hS := h.isUnitary (b := b) (Λ := Λ) hUl
  set Sy := siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D with hSy
  set Bs := configBasisL2 (E ⊕ V) (κ × Finset n) with hBs
  -- the two parts
  have h1 : IsL2Bounded Bs (Sy.fermionHopping (fun _ ↦ FermionFock.parity)
      (.forward e (.nil _) : Λ.Path (Λ.src e) (Λ.dst e))) (Fintype.card n) :=
    hS.isL2Bounded_fermionHopping _
  have h2 : IsL2Bounded Bs (Sy.fermionHopping (fun _ ↦ FermionFock.parity)
      (.backward e (.nil _) : Λ.Path (Λ.dst e) (Λ.src e))) (Fintype.card n) :=
    hS.isL2Bounded_fermionHopping _
  have h9 : quarkTerm b Λ plaq β t r (.inr e) =
      t e • extendL2 Bs (Sy.fermionHopping (fun _ ↦ FermionFock.parity)
          (.forward e (.nil _) : Λ.Path (Λ.src e) (Λ.dst e))) +
        star (t e) • extendL2 Bs (Sy.fermionHopping (fun _ ↦ FermionFock.parity)
          (.backward e (.nil _) : Λ.Path (Λ.dst e) (Λ.src e))) := by
    rw [quarkTerm, fermionCoupling, hermitianTerm, ← extendL2_smul h1, ← extendL2_smul h2,
      ← extendL2_add (h1.smul _) (h2.smul _)]
    rfl
  -- a fermion cannot leave an empty vertex
  have key : ∀ {v w : V} (p : Λ.Path v w), v ≠ w → IsL2Bounded Bs
      (Sy.fermionHopping (fun _ ↦ FermionFock.parity) p) (Fintype.card n) →
      ∀ ξ : E ⊕ V → κ × Finset n, (ξ (.inr w)).2 = ∅ →
        extendL2 Bs (Sy.fermionHopping (fun _ ↦ FermionFock.parity) p) (ketL2 ξ) = 0 :=
    fun {v w} p hvw hp ξ hξ ↦ by
      refine lp.ext (funext fun x ↦ ?_)
      rw [extendL2_ketL2_apply hp]
      by_contra h0
      have h3 := elementsIn_fermionHopping (b := b) (Λ := Λ) r p w x ξ h0
      beta_reduce at h3
      rw [hξ, ite_eq_right hvw, ite_eq_left rfl, Finset.card_empty] at h3
      have h4 : (((x (.inr w)).2.card + 1 : ℕ) : ℂ) = 0 := by push_cast at h3 ⊢; rw [h3]; ring
      exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _) h4
  have hne : Λ.src e ≠ Λ.dst e := fun h ↦ by
    have := hs e
    rw [← h] at this
    simp at this
  by_cases hse : s (Λ.src e) = true
  · rw [freeEnd, fullEnd, ite_eq_left hse, ite_eq_left hse]
    refine ⟨star (t e), .backward e (.nil _), by simp [Lattice.Path.links], fun ξ hξ ↦ ?_⟩
    rw [h9, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, key _ hne h1 ξ hξ, smul_zero,
      zero_add]
  · rw [freeEnd, fullEnd, ite_eq_right hse, ite_eq_right hse]
    refine ⟨t e, .forward e (.nil _), by simp [Lattice.Path.links], fun ξ hξ ↦ ?_⟩
    rw [h9, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, key _ hne.symm h2 ξ hξ,
      smul_zero, add_zero]

/-- **Two hops to different empty vertices commute.** -/
theorem hop_hop_comm {e e' : E} (hfr : freeEnd Λ s e ≠ freeEnd Λ s e') {y : E ⊕ V → κ × Finset n}
    (h1 : (y (.inr (freeEnd Λ s e))).2 = ∅) (h2 : (y (.inr (freeEnd Λ s e'))).2 = ∅) :
    quarkTerm b Λ plaq β t r (.inr e) (quarkTerm b Λ plaq β t r (.inr e') (ketL2 y)) =
      quarkTerm b Λ plaq β t r (.inr e') (quarkTerm b Λ plaq β t r (.inr e) (ketL2 y)) := by
  let _ := rankOrder r
  have h := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hS := h.isUnitary (b := b) (Λ := Λ) hUl
  have hee : e ≠ e' := fun h ↦ hfr (by rw [h])
  obtain ⟨z, p, hp, hz⟩ := exists_hopTowards (e := e) Λ plaq β t s hs hU hUl r
  obtain ⟨z', p', hp', hz'⟩ := exists_hopTowards (e := e') Λ plaq β t s hs hU hUl r
  have key : ∀ {e₁ e₂ : E} {z₁ : ℂ} {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)}, freeEnd Λ s e₁ ≠ freeEnd Λ s e₂ →
      (y (.inr (freeEnd Λ s e₁))).2 = ∅ → (∀ ξ : E ⊕ V → κ × Finset n,
        (ξ (.inr (freeEnd Λ s e₁))).2 = ∅ →
          quarkTerm b Λ plaq β t r (.inr e₁) (ketL2 ξ) = z₁ • A (ketL2 ξ)) →
      quarkTerm b Λ plaq β t r (.inr e₁) (quarkTerm b Λ plaq β t r (.inr e₂) (ketL2 y)) =
        z₁ • A (quarkTerm b Λ plaq β t r (.inr e₂) (ketL2 y)) := by
    intro e₁ e₂ z₁ A h12 hy1 hA
    refine lp.ext (funext fun x ↦ (hasSum_apply_ketL2 _ _ x).unique ?_)
    refine ((hasSum_apply_ketL2 (z₁ • A) _ x)).congr_fun fun w ↦ ?_
    by_cases hw : quarkTerm b Λ plaq β t r (.inr e₂) (ketL2 y) w = 0
    · rw [hw, zero_mul, zero_mul]
    · have h3 := (card_of_hop hs hU hUl r hw).2 _ h12 (Ne.symm (fullEnd_ne_freeEnd hs e₂ e₁))
      rw [hy1, Finset.card_empty, Finset.card_eq_zero] at h3
      rw [hA w h3]
      rfl
  rw [key hfr h1 hz, key (Ne.symm hfr) h2 hz', hz' y h2, hz y h1, map_smul, map_smul, smul_smul,
    smul_smul, mul_comm z]
  congr 1
  have hc : Commute ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦
      FermionFock.matter D).fermionHopping (fun _ ↦ FermionFock.parity) p)
      ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦
        FermionFock.matter D).fermionHopping (fun _ ↦ FermionFock.parity) p') :=
    GaugeSystem.commute_fermionHopping_of_ne _ h.string h.car p p' (fullEnd_ne_freeEnd hs e e')
      (Ne.symm (fullEnd_ne_freeEnd hs e' e)) (by
        rw [hp, hp']; exact Finset.disjoint_singleton.2 hee)
  have b1 := hS.isL2Bounded_fermionHopping p
  have b2 := hS.isL2Bounded_fermionHopping p'
  have h4 := extendL2_mul (Nat.cast_nonneg _) b1 b2
  have h5 := extendL2_mul (Nat.cast_nonneg _) b2 b1
  rw [hc.eq, h5] at h4
  exact (DFunLike.congr_fun h4 (ketL2 y)).symm

end Towards

/-! ### The energies of the configurations -/

/-- **A state without energy**: no flux, idle factors in the idle state, full vertices of `B`. -/
structure IsFreeVacuum (o : κ) (s : V → Bool) (y : E ⊕ V → κ × Finset n) : Prop where
  link : ∀ e, (y (.inl e)).1 = o
  idle : ∀ c, idleValue o ∅ c y = 1
  full : ∀ v, s v = true → (y (.inr v)).2 = Finset.univ

variable {a₀ C : ℝ} {ev : κ → ℝ}

omit [DecidableEq V] [DecidableEq E] [LinearOrder n] in
/-- The energy of a configuration. -/
theorem sum_freeEnergy (hadd : ∀ e k, u false e k + u true e k = a₀ * ev k) :
    ∑ i, freeEnergy o u s m₀ Ji i x = ∑ e, a₀ * ev (x (.inl e)).1 +
      ((∑ v, if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0) +
        ∑ c, if idleValue o ∅ c x = 1 then 0 else Ji) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_bool, ← hadd]
  exact add_comm _ _

omit [DecidableEq V] [DecidableEq E] [LinearOrder n] in
theorem IsFreeVacuum.freeEnergy_eq_zero (hy : IsFreeVacuum o s y) (hu : ∀ g e, u g e o = 0)
    (i : E × Bool ⊕ (V ⊕ (E ⊕ V))) : freeEnergy o u s m₀ Ji i y = 0 := by
  rcases i with ⟨e, g⟩ | v | c
  · change u g e _ = 0
    rw [hy.link, hu]
  · change (if s v then _ else _) = 0
    split_ifs with hv
    · rw [hy.full v hv, Finset.card_univ, sub_self, mul_zero]
    · rfl
  · change (if idleValue o ∅ c y = 1 then _ else _) = 0
    rw [ite_eq_left (hy.idle c)]

section Model

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c : ℝ}

variable (u s m₀ Ji o ev a₀ C) in
/-- **The conditions on the energies**: the two parts of the electric energy vanish without flux and
are at least `J > 0` otherwise, their sum is `a₀ E_e²`, one flux quantum has the energy
`σ = a₀ C > 0`, and a missing fermion and an idle factor that is not idle at least `J`. -/
structure IsFreeModel (n : Type*) [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    (T : ι → lieAlgebra D) (Λ : Lattice V E) (J : ℝ) : Prop where
  vacuum : ∀ g e, u g e o = 0
  pos : 0 < J
  le_electric : ∀ g e, ∀ k ≠ o, J ≤ u g e k
  add_eq : ∀ e k, u false e k + u true e k = a₀ * ev k
  casimir : ∑ i, (T i).val * (T i).val = (C : ℂ) • (1 : Matrix n n ℂ)
  flux_pos : 0 < C
  coupling_pos : 0 < a₀
  le_mass : J ≤ m₀
  le_idle : J ≤ Ji
  bipartite : ∀ e, s (Λ.dst e) = !s (Λ.src e)

variable {J : ℝ} (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
  (hb : IsLinkBasis μ hD hU T b ev o c) (hp : ∀ p, (plaq p).2.linkList.Nodup)

include hm in
omit [Fintype V] [Fintype E] [Nonempty n] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem IsFreeModel.eq_zero_or_le (i : E × Bool ⊕ (V ⊕ (E ⊕ V)))
    (x : E ⊕ V → κ × Finset n) :
    freeEnergy o u s m₀ Ji i x = 0 ∨ J ≤ freeEnergy o u s m₀ Ji i x :=
  freeEnergy_eq_zero_or_le hm.vacuum hm.le_electric hm.le_mass hm.pos hm.le_idle i x

include hm in
omit [Fintype V] [Fintype E] [Nonempty n] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem IsFreeModel.nonneg (i : E × Bool ⊕ (V ⊕ (E ⊕ V))) (x : E ⊕ V → κ × Finset n) :
    0 ≤ freeEnergy o u s m₀ Ji i x := by
  rcases hm.eq_zero_or_le i x with h | h
  exacts [h.ge, hm.pos.le.trans h]

include hm in
omit [Nonempty n] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- The energy of a configuration. -/
theorem IsFreeModel.labelEnergy_univ (x : E ⊕ V → κ × Finset n) :
    labelEnergy (energyLabel (freeEnergy o u s m₀ Ji) freeSupport Finset.univ x) =
      ∑ e, a₀ * ev (x (.inl e)).1 +
        ((∑ v, if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0) +
          ∑ c, if idleValue o ∅ c x = 1 then 0 else Ji) := by
  rw [labelEnergy_energyLabel hm.nonneg, ← sum_freeEnergy hm.add_eq]
  exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left (Finset.subset_univ _)

include hm in
omit [Fintype V] [Fintype E] [Nonempty n] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- A configuration without energy inside a set has no flux on its links. -/
theorem IsFreeModel.link_eq {X : Finset (E ⊕ V)}
    (hx : energyLabel (freeEnergy o u s m₀ Ji) freeSupport X x = 0) (he : .inl e ∈ X) :
    (x (.inl e)).1 = o := by
  by_contra h
  have h1 := energyLabel_eq_zero_iff.1 hx (.inl (e, true)) (Finset.singleton_subset_iff.2 he)
  change u true e _ = 0 at h1
  linarith [hm.le_electric true e _ h, hm.pos]

include hm in
omit [Fintype V] [Fintype E] [Nonempty n] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- A configuration without energy inside a set has full vertices of `B` in it. -/
theorem IsFreeModel.card_eq {X : Finset (E ⊕ V)} {v : V}
    (hx : energyLabel (freeEnergy o u s m₀ Ji) freeSupport X x = 0) (hv : .inr v ∈ X)
    (hsv : s v = true) : (x (.inr v)).2.card = Fintype.card n := by
  have h1 := energyLabel_eq_zero_iff.1 hx (.inr (.inl v)) (Finset.singleton_subset_iff.2 hv)
  change (if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0) = 0 at h1
  rw [ite_eq_left hsv] at h1
  have h2 : (0 : ℝ) < m₀ := hm.pos.trans_le hm.le_mass
  have h3 := (mul_eq_zero.1 h1).resolve_left h2.ne'
  have h4 : ((x (.inr v)).2.card : ℝ) = Fintype.card n := by linarith
  exact_mod_cast h4

include hm hb in
omit [Nonempty n] in
theorem IsFreeModel.ev_ne {k : κ} (hk : ev k = C) : k ≠ o := fun h ↦ by
  rw [h, hb.ev_vacuum] at hk
  exact hm.flux_pos.ne hk

include hm in
omit [Fintype V] [Fintype E] [Nonempty n] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- The conditions of the theorems on massless quarks. -/
theorem IsFreeModel.isQuarkModel (hp : HasSimplePlaquettes plaq) :
    IsQuarkModel n T plaq o ev (fun _ ↦ a₀) u C J where
  vacuum := hm.vacuum
  pos := hm.pos
  le_electric := hm.le_electric
  add_eq := hm.add_eq
  casimir := hm.casimir
  flux_pos := hm.flux_pos
  coupling_pos _ := hm.coupling_pos
  nodup := hp.nodup
  two_le p := le_trans (by norm_num) (hp.four_le p)
  injective p p' h := by
    by_contra h0
    have h1 := hp.inter p p' h0
    rw [← h, Finset.inter_self] at h1
    linarith [hp.four_le p]

variable (hsp : HasSimplePlaquettes plaq)

include hm hb hU hUl

section

include hsp

/-- **A coupling has no elements between the states without energy.** -/
theorem IsFreeModel.patternPart_quarkTerm (i : P ⊕ E) :
    patternPart (freeEnergy o u s m₀ Ji) freeSupport (fermionSites plaq i)
      (quarkTerm b Λ plaq β t r i) = 0 := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  obtain ⟨e, he⟩ : ∃ e, (.inl e : E ⊕ V) ∈ fermionSites plaq i := by
    rcases i with p | e
    · obtain ⟨e, he⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (hsp.four_le p))
      exact ⟨e, Finset.mem_map_of_mem _ he⟩
    · exact ⟨e, inl_mem_hopSites.2 rfl⟩
  have h1 := patternCut_mul_mul_patternCut_eq (h := freeEnergy (n := n) o u s m₀ Ji)
    (I := freeSupport) (X := fermionSites plaq i) (A := quarkTerm b Λ plaq β t r i) (A' := 0)
    fun x y hx hy ↦ by
      change _ = (0 : ℂ)
      by_contra h0
      exact hm.ev_ne hU hb (hF.energy_eq_of_ne_zero hUl r hb hsp.nodup hm.casimir he
        (hm.link_eq hy he) h0) (hm.link_eq hx he)
  rw [patternPart, h1, mul_zero, zero_mul]

/-- **The square of a hopping term** between configurations without flux on the link. -/
theorem IsFreeModel.hop_sq (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (e : E)
    (hx : (x (.inl e)).1 = o) (hξ : (ξ (.inl e)).1 = o) :
    quarkTerm b Λ plaq β t r (.inr e) (quarkTerm b Λ plaq β t r (.inr e) (ketL2 ξ)) x =
      (quarkSq (Λ := Λ) β t (.inr e) ξ : ℂ) * ketL2 ξ x := by
  refine (hm.isQuarkModel hsp).quarkTerm_sq hb hUl r hQ (fun e h ↦ ?_) (.inr e) (fun e' he' ↦ ?_)
    fun e' he' ↦ ?_
  · have h1 := hm.bipartite e
    rw [← h] at h1
    simp at h1
  · rw [inl_mem_hopSites.1 he', hx]
  · rw [inl_mem_hopSites.1 he', hξ]

/-- **The norm after a hop** on a link without flux, if the numbers of the fermions at its ends are
the same in all configurations. -/
theorem IsFreeModel.sq_norm_hop (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (e : E)
    {φ : ConfigL2 (E ⊕ V) (κ × Finset n)} {q : ℝ} (hφ : ∀ x, φ x ≠ 0 → (x (.inl e)).1 = o ∧
      quarkSq (Λ := Λ) β t (.inr e) x = q) :
    ‖quarkTerm b Λ plaq β t r (.inr e) φ‖ ^ 2 = q * ‖φ‖ ^ 2 := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hsa : star (quarkTerm b Λ plaq β t r (.inr e)) = quarkTerm b Λ plaq β t r (.inr e) :=
    (hF.isSelfAdjoint hUl r (.inr e)).star_eq
  have h1 := re_inner_eq_tsum_of_diagonal
    (O := quarkTerm b Λ plaq β t r (.inr e) * quarkTerm b Λ plaq β t r (.inr e)) (ψ := φ)
    fun x y hx hy hxy ↦ by
      change quarkTerm b Λ plaq β t r (.inr e) (quarkTerm b Λ plaq β t r (.inr e) (ketL2 y)) x = 0
      rw [hm.hop_sq hU hUl r hb hsp hQ e (hφ x hx).1 (hφ y hy).1, ketL2_apply, ite_eq_right hxy,
        mul_zero]
  have h2 : (⟪φ, (quarkTerm b Λ plaq β t r (.inr e) * quarkTerm b Λ plaq β t r (.inr e)) φ⟫_ℂ).re =
      ‖quarkTerm b Λ plaq β t r (.inr e) φ‖ ^ 2 := by
    have h3 := inner_star_left (quarkTerm b Λ plaq β t r (.inr e)) φ
      (quarkTerm b Λ plaq β t r (.inr e) φ)
    rw [hsa] at h3
    change (⟪φ, quarkTerm b Λ plaq β t r (.inr e) (quarkTerm b Λ plaq β t r (.inr e) φ)⟫_ℂ).re = _
    rw [← h3, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rw [← h2, ← h1.tsum_eq, ← tsum_norm_sq φ, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : φ x = 0
  · rw [hx]; simp
  · congr 1
    change (quarkTerm b Λ plaq β t r (.inr e)
      (quarkTerm b Λ plaq β t r (.inr e) (ketL2 x)) x).re = q
    rw [hm.hop_sq hU hUl r hb hsp hQ e (hφ x hx).1 (hφ x hx).1, ketL2_apply, ite_eq_left rfl,
      mul_one, Complex.ofReal_re, (hφ x hx).2]

/-- **The sites after a hop** from a configuration without flux on the link: one flux quantum on the
link, and nothing changes on the other links and in the idle factors. -/
theorem IsFreeModel.links_of_hop (e : E) (hξ : (ξ (.inl e)).1 = o)
    (h : quarkTerm b Λ plaq β t r (.inr e) (ketL2 ξ) x ≠ 0) :
    ev (x (.inl e)).1 = C ∧ (∀ e' ≠ e, (x (.inl e')).1 = (ξ (.inl e')).1) ∧
      ∀ c, idleValue o ∅ c x = idleValue o ∅ c ξ := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  exact ⟨hF.energy_eq_of_ne_zero hUl r hb hsp.nodup hm.casimir (inl_mem_hopSites.2 rfl) hξ h,
    fun e' he' ↦ hF.link_eq_of_ne_zero hUl r (fun h1 ↦ he' (inl_mem_hopSites.1 h1)) h,
    fun c ↦ hF.idleValue_eq_of_ne_zero hUl r o ∅ c h⟩

end

omit hb hU hUl in
omit [Nonempty n] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- **The energy of a configuration with `k` flux quanta** and a hole of `k'` fermions at one vertex
of `B`. -/
theorem IsFreeModel.labelEnergy_eq {S : Finset E} (hS : ∀ e ∈ S, ev (x (.inl e)).1 = C)
    (hS' : ∀ e ∉ S, ev (x (.inl e)).1 = 0) (hi : ∀ c, idleValue o ∅ c x = 1) {z : V}
    (hz : s z = true) {k : ℝ} (hk : (Fintype.card n : ℝ) - (x (.inr z)).2.card = k)
    (hz' : ∀ v ≠ z, s v = true → (x (.inr v)).2.card = Fintype.card n) :
    labelEnergy (energyLabel (freeEnergy o u s m₀ Ji) freeSupport Finset.univ x) =
      S.card * (a₀ * C) + k * m₀ := by
  rw [hm.labelEnergy_univ]
  have h1 : ∑ e, a₀ * ev (x (.inl e)).1 = S.card * (a₀ * C) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun e _ he ↦ by rw [hS' e he, mul_zero],
      Finset.sum_congr rfl fun e he ↦ by rw [hS e he], Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ v, (if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0) =
      k * m₀ := by
    rw [Finset.sum_eq_single z (fun v _ hv ↦ ?_) (fun h ↦ absurd (Finset.mem_univ z) h),
      ite_eq_left hz, hk, mul_comm]
    split_ifs with hsv
    · rw [hz' v hv hsv, sub_self, mul_zero]
    · rfl
  have h3 : ∑ c, (if idleValue o ∅ c x = 1 then 0 else Ji) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ ite_eq_left (hi c)
  rw [h1, h2, h3, add_zero]

/-! ### One hop from a state without energy -/

section Star

variable [DecidableEq P]

include hsp

/-- **What a hop creates from a state without energy**: one flux quantum on its link, a missing
fermion at the end in `B` and one more at the end in `A`. -/
theorem IsFreeModel.of_hop (hy : IsFreeVacuum o s y)
    (h : quarkTerm b Λ plaq β t r (.inr e) (ketL2 y) x ≠ 0) :
    ev (x (.inl e)).1 = C ∧ (∀ e' ≠ e, (x (.inl e')).1 = o) ∧ (∀ c, idleValue o ∅ c x = 1) ∧
      (x (.inr (fullEnd Λ s e))).2.card + 1 = Fintype.card n ∧
      (x (.inr (freeEnd Λ s e))).2.card = (y (.inr (freeEnd Λ s e))).2.card + 1 ∧
      ∀ v, v ≠ freeEnd Λ s e → v ≠ fullEnd Λ s e →
        (x (.inr v)).2.card = (y (.inr v)).2.card := by
  obtain ⟨h1, h2, h3⟩ := hm.links_of_hop hU hUl r hb hsp e (hy.link e) h
  obtain ⟨h4, h5⟩ := card_of_hop hm.bipartite hU hUl r h
  have h6 : (y (.inr (fullEnd Λ s e))).2.card = Fintype.card n := by
    rw [hy.full _ (s_fullEnd hm.bipartite e), Finset.card_univ]
  refine ⟨h1, fun e' he' ↦ (h2 e' he').trans (hy.link e'), fun c ↦ (h3 c).trans (hy.idle c), ?_,
    ?_, h5⟩
  · rcases h4 with h4 | h4
    · rw [h4.2, h6]
    · exact absurd (Finset.card_le_univ (x (.inr (fullEnd Λ s e))).2) (by omega)
  · rcases h4 with h4 | h4
    · exact h4.1
    · exact absurd (Finset.card_le_univ (x (.inr (fullEnd Λ s e))).2) (by omega)

/-- **Hops from one vertex of `B` excite a common site**, in the sense of
`LGT.PatternGap.IsStar`. -/
theorem IsFreeModel.isStar (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hy : IsFreeVacuum o s y) {z : V} {S : Finset (P ⊕ E)}
    (hS : ∀ i ∈ S, ∃ e, i = .inr e ∧ fullEnd Λ s e = z) :
    IsStar (freeEnergy o u s m₀ Ji) freeSupport y S (quarkTerm b Λ plaq β t r)
      (fermionSites plaq) (fun i ↦ quarkSq (Λ := Λ) β t i y) (a₀ * C + m₀) := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hm₀ : 0 < m₀ := hm.pos.trans_le hm.le_mass
  have hD0 : 0 < a₀ * C + m₀ := add_pos (mul_pos hm.coupling_pos hm.flux_pos) hm₀
  refine
    { vacuum := hy.freeEnergy_eq_zero hm.vacuum
      isSelfAdjoint := fun i _ ↦ hF.isSelfAdjoint hUl r i
      pattern := fun i _ ↦ hm.patternPart_quarkTerm hU hUl r hb hsp i
      pos := hD0
      energy := fun i hi x hx ↦ ?_
      excited := fun i hi j hj x hx h0 ↦ ?_
      square := fun i hi ↦ ?_
      cross := fun i hi j hj hij x hx ↦ ?_ }
  · obtain ⟨e, rfl, -⟩ := hS i hi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.of_hop hU hUl r hb hsp hy hx
    rw [hm.labelEnergy_eq (S := {e}) (fun e' he' ↦ by rwa [Finset.mem_singleton.1 he'])
      (fun e' he' ↦ by rw [h2 e' (by simpa using he'), hb.ev_vacuum]) h3
      (s_fullEnd hm.bipartite e) (k := 1) (by rw [← h4]; push_cast; ring) fun v hv hsv ↦ ?_]
    · simp
    · rw [h6 v (fun h ↦ by rw [h, s_freeEnd hm.bipartite] at hsv; simp at hsv) hv, hy.full v hsv,
        Finset.card_univ]
  · obtain ⟨e, rfl, he⟩ := hS i hi
    obtain ⟨e', rfl, he'⟩ := hS j hj
    obtain ⟨-, -, -, h4, -⟩ := hm.of_hop hU hUl r hb hsp hy hx
    have h5 := hm.card_eq h0 ((inr_mem_hopSites_iff (s := s) (e := e') _).2 (.inl rfl))
      (s_fullEnd hm.bipartite e')
    rw [he', ← he] at h5
    omega
  · obtain ⟨e, rfl, -⟩ := hS i hi
    refine lp.ext (funext fun x ↦ ?_)
    rw [patternCut, labelCut_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with h0
    · exact hm.hop_sq hU hUl r hb hsp hQ e (hm.link_eq h0 (inl_mem_hopSites.2 rfl)) (hy.link e)
    · have h1 : x ≠ y := fun h1 ↦ h0 (by
        rw [h1]
        exact energyLabel_eq_zero_of_forall (hy.freeEnergy_eq_zero hm.vacuum) _)
      rw [ketL2_apply, ite_eq_right h1, mul_zero]
  · obtain ⟨e, rfl, -⟩ := hS i hi
    obtain ⟨e', rfl, -⟩ := hS j hj
    obtain ⟨-, h2, -⟩ := hm.of_hop hU hUl r hb hsp hy hx
    have h3 : (x (.inl e)).1 = o := h2 e fun h ↦ hij (by rw [h])
    refine lp.ext (funext fun x' ↦ ?_)
    rw [patternCut, labelCut_apply]
    split_ifs with h0
    · by_contra h4
      exact hm.ev_ne hU hb (hm.links_of_hop hU hUl r hb hsp e h3 h4).1
        (hm.link_eq h0 (inl_mem_hopSites.2 rfl))
    · rfl

/-- **Two hops have excitations of their own**: the fluxes on their links. -/
theorem IsFreeModel.hasOwnExcitations (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hy : IsFreeVacuum o s y) :
    HasOwnExcitations y (.inr e : P ⊕ E) (.inr e') (quarkTerm b Λ plaq β t r)
      (fun i ↦ quarkSq (Λ := Λ) β t i y)
      (Sum.elim (fun _ _ ↦ True) fun e x ↦ (x (.inl e)).1 ≠ o) := by
  have hmem : ∀ k ∈ ({.inr e, .inr e'} : Finset (P ⊕ E)), ∃ e₁, k = .inr e₁ := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    exacts [⟨e, rfl⟩, ⟨e', rfl⟩]
  refine ⟨fun k hk x hx ↦ ?_, fun k hk x hx ↦ ?_, fun k hk l hl hlk x hx ↦ ?_⟩
  · obtain ⟨e₁, rfl⟩ := hmem k hk
    obtain ⟨h1, h2, -⟩ := hm.of_hop hU hUl r hb hsp hy hx
    refine ⟨hm.ev_ne hU hb h1, fun l hl hlk ↦ ?_⟩
    obtain ⟨e₂, rfl⟩ := hmem l hl
    exact fun h ↦ h (h2 e₂ fun h ↦ hlk (by rw [h]))
  · obtain ⟨e₁, rfl⟩ := hmem k hk
    have h0 : ∀ e₂ ≠ e₁, (x (.inl e₂)).1 = o := fun e₂ he₂ ↦ by
      by_contra h1
      have hxy : x ≠ y := fun h ↦ h1 (by rw [h, hy.link])
      refine hx ?_
      change quarkTerm b Λ plaq β t r (.inr e₁) (quarkTerm b Λ plaq β t r (.inr e₁) (ketL2 y)) x -
        _ * ketL2 y x = 0
      have h2 : quarkTerm b Λ plaq β t r (.inr e₁)
          (quarkTerm b Λ plaq β t r (.inr e₁) (ketL2 y)) x = 0 := by
        refine (hasSum_apply_ketL2 _ _ x).unique ?_
        refine (hasSum_zero (α := ℂ) (β := E ⊕ V → κ × Finset n)).congr_fun fun w ↦ ?_
        by_contra h3
        have h4 := left_ne_zero_of_mul h3
        have h5 := right_ne_zero_of_mul h3
        have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
        have h6 : ∀ {x w : E ⊕ V → κ × Finset n},
            quarkTerm b Λ plaq β t r (.inr e₁) (ketL2 w) x ≠ 0 →
              (x (.inl e₂)).1 = (w (.inl e₂)).1 := fun h ↦
          hF.link_eq_of_ne_zero hUl r (fun h7 ↦ he₂ (inl_mem_hopSites.1 h7)) h
        exact h1 (by rw [h6 h5, h6 h4, hy.link])
      rw [h2, ketL2_apply, ite_eq_right hxy, mul_zero, sub_zero]
    refine ⟨fun h1 ↦ hx ?_, fun l hl hlk ↦ ?_⟩
    · change quarkTerm b Λ plaq β t r (.inr e₁) (quarkTerm b Λ plaq β t r (.inr e₁) (ketL2 y)) x -
        _ * ketL2 y x = 0
      rw [hm.hop_sq hU hUl r hb hsp hQ e₁ h1 (hy.link e₁), sub_self]
    · obtain ⟨e₂, rfl⟩ := hmem l hl
      exact fun h ↦ h (h0 e₂ fun h ↦ hlk (by rw [h]))
  · obtain ⟨e₁, rfl⟩ := hmem k hk
    obtain ⟨e₂, rfl⟩ := hmem l hl
    have he : e₁ ≠ e₂ := fun h ↦ hlk (by rw [h])
    by_contra h0
    refine hx ((hasSum_apply_ketL2 _ _ x).unique ?_)
    refine (hasSum_zero (α := ℂ) (β := E ⊕ V → κ × Finset n)).congr_fun fun w ↦ ?_
    by_contra h3
    obtain ⟨h4, h5, -⟩ := hm.of_hop hU hUl r hb hsp hy (left_ne_zero_of_mul h3)
    obtain ⟨h6, h7, -⟩ := hm.links_of_hop hU hUl r hb hsp e₁ (h5 e₁ he) (right_ne_zero_of_mul h3)
    exact h0 ⟨hm.ev_ne hU hb h6, fun h ↦ hm.ev_ne hU hb h4 (by rw [← h7 e₂ (Ne.symm he), h])⟩

omit hm hb hU hUl hsp [DecidableEq P] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- The square of the hopping term of a link with the numbers `k` and `k'` at its ends. -/
theorem quarkSq_hop (x : E ⊕ V → κ × Finset n) : quarkSq (Λ := Λ) β t (.inr e : P ⊕ E) x =
    ‖t e‖ ^ 2 * (((x (.inr (freeEnd Λ s e))).2.card *
      (Fintype.card n - (x (.inr (fullEnd Λ s e))).2.card) +
        (x (.inr (fullEnd Λ s e))).2.card *
          (Fintype.card n - (x (.inr (freeEnd Λ s e))).2.card)) / Fintype.card n) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change ‖t e‖ ^ 2 * Fintype.card n * (1 - (1 - _ / _)) = _
  rcases ends_cases (Λ := Λ) (s := s) e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
    field_simp <;> ring

/-- The norm after one hop from a state without energy. -/
theorem IsFreeModel.sq_norm_hop_ketL2 (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hy : IsFreeVacuum o s y) (e : E) :
    ‖quarkTerm b Λ plaq β t r (.inr e) (ketL2 y)‖ ^ 2 =
      quarkSq (Λ := Λ) β t (.inr e : P ⊕ E) y := by
  rw [hm.sq_norm_hop hU hUl r hb hsp hQ e (φ := ketL2 y)
    (q := quarkSq (Λ := Λ) β t (.inr e : P ⊕ E) y) fun x hx ↦ ?_, norm_ketL2_eq_one, one_pow,
    mul_one]
  have h1 : x = y := by
    by_contra h0
    exact hx (by rw [ketL2_apply, ite_eq_right h0])
  rw [h1]
  exact ⟨hy.link e, rfl⟩

omit hm hb hU hUl hsp in
/-- A configuration after two hops comes from one after the first. -/
theorem exists_of_two_hops {A A' : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
    ConfigL2 (E ⊕ V) (κ × Finset n)} (h : A (A' (ketL2 y)) x ≠ 0) :
    ∃ w, A' (ketL2 y) w ≠ 0 ∧ A (ketL2 w) x ≠ 0 := by
  by_contra! h0
  refine h ((hasSum_apply_ketL2 _ _ x).unique ?_)
  refine (hasSum_zero (α := ℂ) (β := E ⊕ V → κ × Finset n)).congr_fun fun w ↦ ?_
  by_cases hw : A' (ketL2 y) w = 0
  · rw [hw, zero_mul]
  · rw [h0 w hw, mul_zero]

/-- **The energy after hops on two links with a common vertex of `B`**: two flux quanta, and two
missing fermions if the end in `A` of the second link was empty, none if it was full. -/
theorem IsFreeModel.labelEnergy_two_hops (hy : IsFreeVacuum o s y) (hee : e ≠ e')
    (hff : fullEnd Λ s e = fullEnd Λ s e') (hfr : freeEnd Λ s e ≠ freeEnd Λ s e')
    (h : quarkTerm b Λ plaq β t r (.inr e) (quarkTerm b Λ plaq β t r (.inr e') (ketL2 y)) x ≠ 0) :
    ((y (.inr (freeEnd Λ s e))).2 = ∅ →
      labelEnergy (energyLabel (freeEnergy o u s m₀ Ji) freeSupport Finset.univ x) =
        2 * (a₀ * C) + 2 * m₀) ∧
    ((y (.inr (freeEnd Λ s e))).2 = Finset.univ →
      labelEnergy (energyLabel (freeEnergy o u s m₀ Ji) freeSupport Finset.univ x) =
        2 * (a₀ * C)) := by
  have hbi := hm.bipartite
  obtain ⟨w, hw, hx⟩ := exists_of_two_hops h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.of_hop hU hUl r hb hsp hy hw
  obtain ⟨g1, g2, g3⟩ := hm.links_of_hop hU hUl r hb hsp e (h2 e hee) hx
  obtain ⟨g4, g5⟩ := card_of_hop hbi hU hUl r hx
  have h7 : (w (.inr (freeEnd Λ s e))).2.card = (y (.inr (freeEnd Λ s e))).2.card :=
    h6 _ hfr (Ne.symm (fullEnd_ne_freeEnd hbi e' e))
  have hS : ({e, e'} : Finset E).card = 2 := Finset.card_pair hee
  have key : ∀ k : ℝ, (Fintype.card n : ℝ) - (x (.inr (fullEnd Λ s e))).2.card = k →
      labelEnergy (energyLabel (freeEnergy o u s m₀ Ji) freeSupport Finset.univ x) =
        2 * (a₀ * C) + k * m₀ := fun k hk ↦ by
    rw [hm.labelEnergy_eq (S := {e, e'}) (fun e₁ he₁ ↦ ?_) (fun e₁ he₁ ↦ ?_)
      (fun c ↦ (g3 c).trans (h3 c)) (s_fullEnd hbi e) hk fun v hv hsv ↦ ?_, hS]
    · push_cast; rfl
    · rcases Finset.mem_insert.1 he₁ with rfl | he₁
      · exact g1
      · rw [Finset.mem_singleton.1 he₁, g2 e' (Ne.symm hee)]; exact h1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he₁
      rw [g2 e₁ he₁.1, h2 e₁ he₁.2, hb.ev_vacuum]
    · have hv' : ∀ e₁, v ≠ freeEnd Λ s e₁ := fun e₁ h ↦ by
        rw [h, s_freeEnd hbi] at hsv; simp at hsv
      rw [g5 v (hv' e) hv, h6 v (hv' e') (hff ▸ hv), hy.full v hsv, Finset.card_univ]
  rw [← hff] at h4
  constructor
  · intro h0
    rw [h0, Finset.card_empty] at h7
    rcases g4 with g4 | g4
    · refine key 2 ?_
      have h8 : (((x (.inr (fullEnd Λ s e))).2.card + 1 + 1 : ℕ) : ℝ) = Fintype.card n := by
        exact_mod_cast (by omega : (x (.inr (fullEnd Λ s e))).2.card + 1 + 1 = Fintype.card n)
      push_cast at h8
      linarith
    · omega
  · intro h0
    rw [h0, Finset.card_univ] at h7
    rcases g4 with g4 | g4
    · exact absurd (Finset.card_le_univ (x (.inr (freeEnd Λ s e))).2) (by omega)
    · rw [key 0 ?_, zero_mul, add_zero]
      have h8 : ((x (.inr (fullEnd Λ s e))).2.card : ℝ) = Fintype.card n := by
        exact_mod_cast (by omega : (x (.inr (fullEnd Λ s e))).2.card = Fintype.card n)
      linarith

/-- **The norm after two hops.** -/
theorem IsFreeModel.sq_norm_two_hops (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hy : IsFreeVacuum o s y) (hee : e ≠ e')
    (hff : fullEnd Λ s e = fullEnd Λ s e') (hfr : freeEnd Λ s e ≠ freeEnd Λ s e') {k : ℝ}
    (hk : (y (.inr (freeEnd Λ s e))).2.card = k) :
    ‖quarkTerm b Λ plaq β t r (.inr e) (quarkTerm b Λ plaq β t r (.inr e') (ketL2 y))‖ ^ 2 =
      ‖t e‖ ^ 2 * ((k + (Fintype.card n - 1) * (Fintype.card n - k)) / Fintype.card n) *
        quarkSq (Λ := Λ) β t (.inr e' : P ⊕ E) y := by
  have hbi := hm.bipartite
  rw [← hm.sq_norm_hop_ketL2 hU hUl r hb hsp hQ hy e']
  refine hm.sq_norm_hop hU hUl r hb hsp hQ e fun w hw ↦ ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.of_hop hU hUl r hb hsp hy hw
  refine ⟨h2 e hee, ?_⟩
  have h7 : (w (.inr (freeEnd Λ s e))).2.card = (y (.inr (freeEnd Λ s e))).2.card :=
    h6 _ hfr (Ne.symm (fullEnd_ne_freeEnd hbi e' e))
  have h8 : ((w (.inr (fullEnd Λ s e))).2.card : ℝ) = Fintype.card n - 1 := by
    rw [hff, ← h4]; push_cast; ring
  rw [quarkSq_hop (s := s), h7, h8, hk]
  congr 2
  ring

end Star

/-! ### The interaction -/

section Interaction

variable [DecidableEq P] [μ.IsMulLeftInvariant]
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

variable (b Λ plaq β t) in
/-- **The energy of a configuration in the orders two to four** with the couplings in `S`. -/
def couplingEnergy (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (r : V ↪ ℕ) (S : Finset (P ⊕ E))
    (y : E ⊕ V → κ × Finset n) : ℝ :=
  expectation y (effectiveTerms freeSupport hm.pos hm.eq_zero_or_le
    (∑ i ∈ S, couplingFamily b Λ plaq β t r i))

variable (b plaq β t) in
/-- **The interaction of two links** in the orders two to four. -/
def linkInteraction (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (r : V ↪ ℕ) (e e' : E)
    (y : E ⊕ V → κ × Finset n) : ℝ :=
  couplingEnergy b Λ plaq β t hm r {.inr e, .inr e'} y -
    couplingEnergy b Λ plaq β t hm r {.inr e} y - couplingEnergy b Λ plaq β t hm r {.inr e'} y

include hsp htr

/-- The interaction of two links with a common vertex of `B`, by the vector after two hops. -/
theorem IsFreeModel.linkInteraction_eq (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hy : IsFreeVacuum o s y) (hee : e ≠ e') (hff : fullEnd Λ s e = fullEnd Λ s e') {Z : ℝ}
    (hZ : ∀ x, (quarkTerm b Λ plaq β t r (.inr e) (quarkTerm b Λ plaq β t r (.inr e') (ketL2 y)) +
      quarkTerm b Λ plaq β t r (.inr e') (quarkTerm b Λ plaq β t r (.inr e) (ketL2 y))) x ≠ 0 →
        labelEnergy (energyLabel (freeEnergy o u s m₀ Ji) freeSupport Finset.univ x) = Z) :
    linkInteraction b plaq β t hm r e e' y =
      2 * quarkSq (Λ := Λ) β t (.inr e : P ⊕ E) y * quarkSq (Λ := Λ) β t (.inr e' : P ⊕ E) y /
          (a₀ * C + m₀) ^ 3 -
        ‖quarkTerm b Λ plaq β t r (.inr e) (quarkTerm b Λ plaq β t r (.inr e') (ketL2 y)) +
          quarkTerm b Λ plaq β t r (.inr e') (quarkTerm b Λ plaq β t r (.inr e) (ketL2 y))‖ ^ 2 /
            ((a₀ * C + m₀) ^ 2 * Z) := by
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have : Nonempty κ := ⟨o⟩
  have hS := hm.isStar hU hUl r hb hsp (β := β) (t := t) hQ hy (z := fullEnd Λ s e)
    (S := {.inr e, .inr e'}) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      exacts [⟨e, rfl, rfl⟩, ⟨e', rfl, hff.symm⟩]
  have h1 := hS.expectation_pair (fun h ↦ hee (Sum.inr_injective h))
    (isPatternSpace_free hl hr hU r htr) hm.pos hm.eq_zero_or_le
    (fun k _ ↦ quarkTerm_mem_freeSpace hl hr hU r hUl k)
    (hm.hasOwnExcitations hU hUl r hb hsp hQ hy) (fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      exacts [hm.sq_norm_hop_ketL2 hU hUl r hb hsp hQ hy e,
        hm.sq_norm_hop_ketL2 hU hUl r hb hsp hQ hy e']) hZ
  have h2 : ∀ S : Finset (P ⊕ E), couplingEnergy b Λ plaq β t hm r S y =
      expectation y (effectiveTerms freeSupport hm.pos hm.eq_zero_or_le
        (starFamily (quarkTerm b Λ plaq β t r) (fermionSites plaq) S)) := fun S ↦ rfl
  rw [linkInteraction, h2, h2, h2, h1]
  ring

/-- **Two links from a full vertex to empty ones** have the interaction `2 N |t|² |t'|² / D³`. -/
theorem IsFreeModel.linkInteraction_empty (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hy : IsFreeVacuum o s y) (hee : e ≠ e') (hff : fullEnd Λ s e = fullEnd Λ s e')
    (hfr : freeEnd Λ s e ≠ freeEnd Λ s e') (h1 : (y (.inr (freeEnd Λ s e))).2 = ∅)
    (h2 : (y (.inr (freeEnd Λ s e'))).2 = ∅) :
    linkInteraction b plaq β t hm r e e' y =
      2 * Fintype.card n * (‖t e‖ ^ 2 * ‖t e'‖ ^ 2) / (a₀ * C + m₀) ^ 3 := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hD0 : 0 < a₀ * C + m₀ :=
    add_pos (mul_pos hm.coupling_pos hm.flux_pos) (hm.pos.trans_le hm.le_mass)
  have hq : ∀ e₁, (y (.inr (freeEnd Λ s e₁))).2 = ∅ →
      quarkSq (Λ := Λ) β t (.inr e₁ : P ⊕ E) y = ‖t e₁‖ ^ 2 * Fintype.card n := fun e₁ h ↦ by
    rw [quarkSq_hop (s := s), h, hy.full _ (s_fullEnd hm.bipartite e₁), Finset.card_univ,
      Finset.card_empty]
    push_cast
    field_simp
    ring
  have hc := hop_hop_comm (β := β) (t := t) (plaq := plaq) (b := b) hm.bipartite hU hUl r hfr h1 h2
  rw [hm.linkInteraction_eq hU hUl r hb hsp htr hQ hy hee hff (Z := 2 * (a₀ * C) + 2 * m₀)
    fun x hx ↦ ?_, ← hc, ← two_smul ℂ, norm_smul, mul_pow,
    hm.sq_norm_two_hops hU hUl r hb hsp hQ hy hee hff hfr (k := 0) (by rw [h1]; simp), hq e h1,
    hq e' h2]
  · rw [Complex.norm_ofNat]
    field_simp
    ring
  · rw [← hc, ← two_smul ℂ] at hx
    refine (hm.labelEnergy_two_hops (β := β) (t := t) hU hUl r hb hsp hy hee hff hfr
      fun h ↦ hx ?_).1 h1
    rw [lp.coeFn_smul, Pi.smul_apply, h, smul_zero]

/-- **Two links from a full vertex to a full and an empty one** have the interaction
`-N |t|² |t'|² / (2 σ D²)`. -/
theorem IsFreeModel.linkInteraction_full_empty (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hy : IsFreeVacuum o s y) (hee : e ≠ e') (hff : fullEnd Λ s e = fullEnd Λ s e')
    (hfr : freeEnd Λ s e ≠ freeEnd Λ s e') (h1 : (y (.inr (freeEnd Λ s e))).2 = Finset.univ)
    (h2 : (y (.inr (freeEnd Λ s e'))).2 = ∅) :
    linkInteraction b plaq β t hm r e e' y =
      -(Fintype.card n * (‖t e‖ ^ 2 * ‖t e'‖ ^ 2) / (2 * (a₀ * C) * (a₀ * C + m₀) ^ 2)) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hσ : 0 < a₀ * C := mul_pos hm.coupling_pos hm.flux_pos
  have hD0 : 0 < a₀ * C + m₀ := add_pos hσ (hm.pos.trans_le hm.le_mass)
  have hqe : quarkSq (Λ := Λ) β t (.inr e : P ⊕ E) y = 0 := by
    rw [quarkSq_hop (s := s), h1, hy.full _ (s_fullEnd hm.bipartite e), Finset.card_univ]
    simp
  have hqe' : quarkSq (Λ := Λ) β t (.inr e' : P ⊕ E) y = ‖t e'‖ ^ 2 * Fintype.card n := by
    rw [quarkSq_hop (s := s), h2, hy.full _ (s_fullEnd hm.bipartite e'), Finset.card_univ,
      Finset.card_empty]
    push_cast
    field_simp
    ring
  have h0 : quarkTerm b Λ plaq β t r (.inr e) (ketL2 y) = 0 := by
    have h3 := hm.sq_norm_hop_ketL2 hU hUl r hb hsp (β := β) (t := t) hQ hy e
    rw [hqe] at h3
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  rw [hm.linkInteraction_eq hU hUl r hb hsp htr hQ hy hee hff (Z := 2 * (a₀ * C)) fun x hx ↦ ?_,
    h0, map_zero, add_zero, hqe, hm.sq_norm_two_hops hU hUl r hb hsp hQ hy hee hff hfr
      (k := Fintype.card n) (by rw [h1, Finset.card_univ]), hqe']
  · field_simp
    ring
  · rw [h0, map_zero, add_zero] at hx
    exact (hm.labelEnergy_two_hops (β := β) (t := t) hU hUl r hb hsp hy hee hff hfr hx).2 h1

/-- **Two links between full vertices** do not interact. -/
theorem IsFreeModel.linkInteraction_full (hQ : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hy : IsFreeVacuum o s y) (hee : e ≠ e') (hff : fullEnd Λ s e = fullEnd Λ s e')
    (h1 : (y (.inr (freeEnd Λ s e))).2 = Finset.univ)
    (h2 : (y (.inr (freeEnd Λ s e'))).2 = Finset.univ) :
    linkInteraction b plaq β t hm r e e' y = 0 := by
  have hq : ∀ e₁, (y (.inr (freeEnd Λ s e₁))).2 = Finset.univ →
      quarkTerm b Λ plaq β t r (.inr e₁) (ketL2 y) = 0 ∧
        quarkSq (Λ := Λ) β t (.inr e₁ : P ⊕ E) y = 0 := fun e₁ h ↦ by
    have h4 : quarkSq (Λ := Λ) β t (.inr e₁ : P ⊕ E) y = 0 := by
      rw [quarkSq_hop (s := s), h, hy.full _ (s_fullEnd hm.bipartite e₁), Finset.card_univ]
      simp
    have h3 := hm.sq_norm_hop_ketL2 hU hUl r hb hsp (β := β) (t := t) hQ hy e₁
    rw [h4] at h3
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3), h4⟩
  rw [hm.linkInteraction_eq hU hUl r hb hsp htr hQ hy hee hff (Z := 0) fun x hx ↦ ?_,
    (hq e h1).1, (hq e' h2).1, (hq e h1).2, map_zero, map_zero, add_zero]
  · simp
  · rw [(hq e h1).1, (hq e' h2).1, map_zero, map_zero, add_zero] at hx
    exact absurd rfl hx

omit hm hb hU hUl hsp htr [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
theorem linkInteraction_comm (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (e e' : E)
    (y : E ⊕ V → κ × Finset n) :
    linkInteraction b plaq β t hm r e e' y = linkInteraction b plaq β t hm r e' e y := by
  rw [linkInteraction, linkInteraction, Finset.pair_comm]
  ring

omit [LinearOrder n] [Nonempty n] hm hb hU hUl hsp htr [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] [DecidableEq P] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
variable (n) in
/-- **The repulsion of two full vertices of `A` with a common neighbour**, for hopping amplitudes
`1`: `W = 2 N / D³ + N / (σ D²)`, `D = σ + m₀`. -/
def repulsion (σ m₀ : ℝ) : ℝ :=
  2 * Fintype.card n / (σ + m₀) ^ 3 + Fintype.card n / (σ * (σ + m₀) ^ 2)

/-- **Two full vertices with a common neighbour repel each other.** For two links from a vertex of
`B` to different vertices of `A` and configurations that are empty (`0`) or full (`1`) at the ends
in `A`, the interaction satisfies `w₁₁ + w₀₀ - w₁₀ - w₀₁ = W |t|² |t'|²`. -/
theorem IsFreeModel.linkInteraction_second_difference
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (hee : e ≠ e')
    (hff : fullEnd Λ s e = fullEnd Λ s e') (hfr : freeEnd Λ s e ≠ freeEnd Λ s e')
    {y : Bool → Bool → E ⊕ V → κ × Finset n} (hy : ∀ i j, IsFreeVacuum o s (y i j))
    (h1 : ∀ i j, (y i j (.inr (freeEnd Λ s e))).2 = fill n i)
    (h2 : ∀ i j, (y i j (.inr (freeEnd Λ s e'))).2 = fill n j) :
    linkInteraction b plaq β t hm r e e' (y true true) +
        linkInteraction b plaq β t hm r e e' (y false false) -
        linkInteraction b plaq β t hm r e e' (y true false) -
        linkInteraction b plaq β t hm r e e' (y false true) =
      repulsion n (a₀ * C) m₀ * (‖t e‖ ^ 2 * ‖t e'‖ ^ 2) := by
  have hσ : 0 < a₀ * C := mul_pos hm.coupling_pos hm.flux_pos
  have hD0 : 0 < a₀ * C + m₀ := add_pos hσ (hm.pos.trans_le hm.le_mass)
  rw [hm.linkInteraction_full hU hUl r hb hsp htr hQ (hy _ _) hee hff (h1 _ _) (h2 _ _),
    hm.linkInteraction_empty hU hUl r hb hsp htr hQ (hy _ _) hee hff hfr (h1 _ _) (h2 _ _),
    hm.linkInteraction_full_empty hU hUl r hb hsp htr hQ (hy _ _) hee hff hfr (h1 _ _) (h2 _ _),
    linkInteraction_comm r hm, hm.linkInteraction_full_empty hU hUl r hb hsp htr hQ (hy _ _)
      (Ne.symm hee) hff.symm (Ne.symm hfr) (h2 _ _) (h1 _ _), repulsion]
  field_simp
  ring

end Interaction

end Model

end MatterSites

end YangMills

end LGT

end
