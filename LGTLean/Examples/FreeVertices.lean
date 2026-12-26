/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HoppingNumbers
import LGTLean.Examples.MassiveVacuum
import LGTLean.Examples.PatternCreators
import LGTLean.Examples.PatternWalls
import LGTLean.Reduction.EffectiveVacua

/-!
# Fermions with a free sublattice: energies, local operators and the size of the couplings

Consider a lattice gauge theory with one species of fermions on a lattice with two sublattices `A`
and `B`, at the chemical potential at which a fermion at a vertex of `A` costs no energy, and one
that is missing at a vertex of `B` costs `m₀ > 0`. This is the staggered mass `M` with `m₀ = 2 M`
and the chemical potential `M`. The energies are those of the single sites
(`LGT.YangMills.MatterSites.freeEnergy`):

* `a_e E_e²` for a link, in two parts, as in `LGTLean/Models/YangMills/PatternEnergy.lean`,
* `m₀ (N - n_v)` for `v ∈ B`,
* an energy that keeps the idle factors of the sites in the idle state.

The states without energy have no flux, full vertices of `B` and an arbitrary filling of `A`. This
file puts the model in the form of `LGTLean/Reduction/FluxTwoSteps.lean`:

* the even local operators that commute with the gauge transformations are a pattern space
  (`LGT.YangMills.MatterSites.isPatternSpace_free`);
* the couplings `t_i`, the plaquettes and hopping terms, are families in it
  (`LGT.YangMills.MatterSites.couplingFamily`, `LGT.YangMills.MatterSites.isBoundedFamily_free`),
  of a size that does not depend on the lattice, without elements between the states without energy
  (`LGT.YangMills.MatterSites.patternPart_couplingFamily`).

The set `B` is given by a function `s : V → Bool`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {J Ji Je m₀ : ℝ}
  {s : V → Bool}

/-! ### The energies -/

/-- **The energies with a free sublattice**: the two parts of the electric energy of a link, the
energy of the missing fermions at the vertices with `s = true`, and the energy of the idle
factors. -/
def freeEnergy (o : κ) (u : Bool → E → κ → ℝ) (s : V → Bool) (m₀ Ji : ℝ) :
    E × Bool ⊕ (V ⊕ (E ⊕ V)) → (E ⊕ V → κ × Finset n) → ℝ
  | .inl (e, g), x => u g e (x (.inl e)).1
  | .inr (.inl v), x => if s v then m₀ * (Fintype.card n - (x (.inr v)).2.card) else 0
  | .inr (.inr c), x => if idleValue o ∅ c x = 1 then 0 else Ji

/-- The site on which an energy depends. -/
def freeSite : E × Bool ⊕ (V ⊕ (E ⊕ V)) → E ⊕ V :=
  Sum.elim (fun e ↦ .inl e.1) (Sum.elim Sum.inr id)

/-- The supports of the energies: single sites. -/
def freeSupport (i : E × Bool ⊕ (V ⊕ (E ⊕ V))) : Finset (E ⊕ V) := {freeSite i}

omit [DecidableEq V] [DecidableEq E] [LinearOrder n] in
theorem freeSupport_nonempty (i : E × Bool ⊕ (V ⊕ (E ⊕ V))) : (freeSupport i).Nonempty :=
  Finset.singleton_nonempty _

omit [LinearOrder n] in
/-- The energies are functions of one site. -/
theorem freeEnergy_congr (i : E × Bool ⊕ (V ⊕ (E ⊕ V))) {x y : E ⊕ V → κ × Finset n}
    (h : x (freeSite i) = y (freeSite i)) :
    freeEnergy o u s m₀ Ji i x = freeEnergy o u s m₀ Ji i y := by
  rcases i with ⟨e, g⟩ | v | c
  · change u g e (x (.inl e)).1 = u g e (y (.inl e)).1
    rw [show x (.inl e) = y (.inl e) from h]
  · change (if s v then _ else _) = if s v then _ else _
    rw [show x (.inr v) = y (.inr v) from h]
  · change (if idleValue o ∅ c x = 1 then 0 else Ji) = if idleValue o ∅ c y = 1 then 0 else Ji
    have h1 : idleValue o ∅ c x = idleValue o ∅ c y := by
      have h2 : x c = y c := h
      rcases c with e | v
      · change @ite ℂ ((x (.inl e)).2 = ∅) (Classical.propDecidable _) 1 (-1) =
          @ite ℂ ((y (.inl e)).2 = ∅) (Classical.propDecidable _) 1 (-1)
        rw [h2]
      · change @ite ℂ ((x (.inr v)).1 = o) (Classical.propDecidable _) 1 (-1) =
          @ite ℂ ((y (.inr v)).1 = o) (Classical.propDecidable _) 1 (-1)
        rw [h2]
    rw [h1]

omit [LinearOrder n] in
/-- The energies vanish or are at least `J`. -/
theorem freeEnergy_eq_zero_or_le (hu : ∀ g e, u g e o = 0) (hle : ∀ g e, ∀ k ≠ o, J ≤ u g e k)
    (hm : J ≤ m₀) (hJ : 0 < J) (hJi : J ≤ Ji) (i : E × Bool ⊕ (V ⊕ (E ⊕ V)))
    (x : E ⊕ V → κ × Finset n) :
    freeEnergy o u s m₀ Ji i x = 0 ∨ J ≤ freeEnergy o u s m₀ Ji i x := by
  rcases i with ⟨e, g⟩ | v | c
  · by_cases h : (x (.inl e)).1 = o
    · exact .inl (by change u g e _ = 0; rw [h, hu])
    · exact .inr (hle g e _ h)
  · change (if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0) = 0 ∨
      J ≤ if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0
    split_ifs
    · rcases (Finset.card_le_univ (x (.inr v)).2).eq_or_lt with h | h
      · exact .inl (by rw [h, sub_self, mul_zero])
      · right
        have h1 : (1 : ℝ) ≤ Fintype.card n - ((x (.inr v)).2.card : ℝ) := by
          have h2 : (x (.inr v)).2.card + 1 ≤ Fintype.card n := h
          have h3 : (((x (.inr v)).2.card + 1 : ℕ) : ℝ) ≤ Fintype.card n := by exact_mod_cast h2
          push_cast at h3
          linarith
        nlinarith
    · exact .inl rfl
  · change (if idleValue o ∅ c x = 1 then 0 else Ji) = 0 ∨
      J ≤ if idleValue o ∅ c x = 1 then 0 else Ji
    split_ifs
    exacts [.inl rfl, .inr hJi]

/-- A symmetry that preserves the numbers of the fermions preserves the energies. -/
theorem IsNumberSymmetry.freeEnergy_eq
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hU : IsNumberSymmetry o u U) (i : E × Bool ⊕ (V ⊕ (E ⊕ V))) {x y : E ⊕ V → κ × Finset n}
    (hxy : U (ketL2 y) x ≠ 0) :
    freeEnergy o u s m₀ Ji i x = freeEnergy o u s m₀ Ji i y := by
  rcases i with ⟨e, g⟩ | v | c
  · exact hU.electric x y hxy g e
  · simp only [freeEnergy, hU.card_eq x y hxy v]
  · simp only [freeEnergy, hU.idle x y hxy c]

variable [Fintype V] [Fintype E]

/-! ### The local operators -/

variable (b Λ o u s m₀ Ji) in
/-- **The even local operators that commute with the gauge transformations** and with the signs of
the idle factors. -/
def freeSpace (r : V ↪ ℕ) : Finset (E ⊕ V) →
    Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  letI := rankOrder r
  symmetricSpace (freeEnergy o u s m₀ Ji) freeSupport
    (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel Set.univ (energySymmetries b Λ o 1)

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (r : V ↪ ℕ)

/-- An operator on the sites of `X` does not change the energies of the other sites. -/
theorem isAdmissible_of_mem_fermionRegion {X : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} :
    letI := rankOrder r
    A ∈ fermionRegion (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel X →
      IsAdmissible (freeEnergy o u s m₀ Ji) freeSupport X A := by
  let _ := rankOrder r
  intro hA i hi x y hxy
  refine freeEnergy_congr i ?_
  by_contra h0
  exact hxy (apply_eq_zero_of_mem_fermionRegion hA
    ⟨freeSite i, fun h ↦ hi (Finset.singleton_subset_iff.2 h), h0⟩)

include hl hr hU

/-- **The spaces satisfy the hypotheses of the effective theory.** -/
theorem isPatternSpace_free
    (hu : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
      Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) :
    IsPatternSpace (freeEnergy (n := n) o u s m₀ Ji) freeSupport
      (freeSpace b Λ o u Ji m₀ s r) 0 := by
  let _ := rankOrder r
  have hsym := isNumberSymmetry_of_mem (Λ := Λ) (o := o) hl hr hU hu
  exact isPatternSpace_symmetricSpace_zero (isOddOrder_vertexParity _ ∅)
    (fun _ _ _ _ _ ↦ Set.mem_univ _) (fun U hU' ↦ (hsym U hU').mem_unitary)
    (fun X hX A hA ↦ ((mem_symmetricSpace hX).1 hA).2.1)
    (fun i x y h ↦ freeEnergy_congr i (h _ (Finset.mem_singleton_self _)))
    fun U hU' i x y hxy ↦ (hsym U hU').freeEnergy_eq i hxy

omit hl hr hU in
theorem mem_freeSpace {X : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} :
    letI := rankOrder r
    A ∈ freeSpace b Λ o u Ji m₀ s r X ↔
      A ∈ fermionRegion (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel X ∧
        ∀ U ∈ energySymmetries b Λ o 1, Commute U A := by
  let _ := rankOrder r
  exact (mem_symmetricSpace (Set.mem_univ X)).trans
    ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, isAdmissible_of_mem_fermionRegion r h.1, h.2⟩⟩

/-- The local operators preserve the gauge-invariant states. -/
theorem freeSpace_apply_mem_physicalSubspace {X : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ freeSpace b Λ o u Ji m₀ s r X) {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) :
    A ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ :=
  apply_mem_physicalSubspace (C := 1) hl hr hU ((mem_freeSpace r).1 hA).2 hψ

/-! ### The couplings -/

/-- **The couplings are local operators.** -/
theorem quarkTerm_mem_freeSpace [Nonempty κ]
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (i : P ⊕ E) :
    quarkTerm b Λ plaq β t r i ∈ freeSpace b Λ o u Ji m₀ s r (fermionSites plaq i) := by
  let _ := rankOrder r
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  refine (mem_freeSpace r).2 ⟨hF.fermionCoupling_mem_evenNet r hUl i, ?_⟩
  rintro _ (rfl | ⟨g, rfl⟩ | ⟨c, rfl⟩)
  exacts [Commute.one_left _, hF.commute_gaugeL2 hUl r hl hr g i, hF.commute_idleSign hUl r o ∅ c i]

variable (b Λ plaq β t) in
/-- **The family of a coupling**: the plaquette or the hopping term on its sites. -/
def couplingFamily (r : V ↪ ℕ) (i : P ⊕ E) : OpFamily (E ⊕ V) (κ × Finset n) := fun X ↦
  if fermionSites plaq i = X then quarkTerm b Λ plaq β t r i else 0

omit hl hr hU in
theorem sum_couplingFamily_apply (S : Finset (P ⊕ E)) :
    ∑ X, (∑ i ∈ S, couplingFamily b Λ plaq β t r i) X = ∑ i ∈ S, quarkTerm b Λ plaq β t r i := by
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [couplingFamily]

omit hl hr hU in
theorem isSupportedIn_couplingFamily (i : P ⊕ E) :
    IsSupportedIn (fermionSites plaq i) (couplingFamily b Λ plaq β t r i) := fun _ hX ↦
  ite_eq_right fun h ↦ hX h.symm.le

theorem couplingFamily_mem [Nonempty κ] (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (S : Finset (P ⊕ E)) (X : Finset (E ⊕ V)) :
    (∑ i ∈ S, couplingFamily b Λ plaq β t r i) X ∈ freeSpace b Λ o u Ji m₀ s r X := by
  rw [Finset.sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [couplingFamily]
  split_ifs with h
  · exact h ▸ quarkTerm_mem_freeSpace hl hr hU r hUl i
  · exact Submodule.zero_mem _

omit hl hr in
theorem isSelfAdjoint_couplingFamily (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (S : Finset (P ⊕ E)) (X : Finset (E ⊕ V)) :
    IsSelfAdjoint ((∑ i ∈ S, couplingFamily b Λ plaq β t r i) X) := by
  rw [Finset.sum_apply]
  refine isSelfAdjoint_sum _ fun i _ ↦ ?_
  rw [couplingFamily]
  split_ifs
  · exact (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).isSelfAdjoint hUl r i
  · exact IsSelfAdjoint.zero _

omit [LinearOrder n] [Fintype V] [Fintype E] hl hr hU in
/-- The number of the energies inside a set. -/
theorem card_freeSupport_subset_le (X : Finset (E ⊕ V)) :
    Nat.card {i : E × Bool ⊕ (V ⊕ (E ⊕ V)) // freeSupport i ⊆ X} ≤ 4 * X.card := by
  let φ : {i : E × Bool ⊕ (V ⊕ (E ⊕ V)) // freeSupport i ⊆ X} → Fin 4 × X := fun i ↦ match i with
    | ⟨.inl (e, false), h⟩ => (0, ⟨.inl e, h (Finset.mem_singleton_self _)⟩)
    | ⟨.inl (e, true), h⟩ => (1, ⟨.inl e, h (Finset.mem_singleton_self _)⟩)
    | ⟨.inr (.inl v), h⟩ => (2, ⟨.inr v, h (Finset.mem_singleton_self _)⟩)
    | ⟨.inr (.inr c), h⟩ => (3, ⟨c, h (Finset.mem_singleton_self c)⟩)
  have hφ : Function.Injective φ := by
    rintro ⟨⟨e, _ | _⟩ | v | c, h⟩ ⟨⟨e', _ | _⟩ | v' | c', h'⟩ hbb <;>
      simp_all [φ]
  calc _ ≤ Nat.card (Fin 4 × X) := Nat.card_le_card_of_injective φ hφ
    _ = 4 * X.card := by simp

omit hl hr in
/-- **The column bound of a coupling**: it reaches at most `(M + 1)⁴` values of every energy. -/
theorem hasColumn_quarkTerm_free (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) {ev : κ → ℝ}
    {c : ℝ} {M : ℕ} {u₀ : κ → ℝ} {a : E → ℝ} (hu : IsFluxLabel b ev o c M u₀) (ha : ∀ e, a e ≠ 0)
    (hut : ∀ e k, u true e k = a e * u₀ k) (hadd : ∀ e k, u false e k + u true e k = a e * ev k)
    (hp : ∀ p, (plaq p).2.steps.length = 4) (hM : 1 ≤ M) {C : ℝ} {k : ℕ} (i : P ⊕ E)
    (hC : ‖quarkTerm b Λ plaq β t r i‖ ≤ C) (hk : (fermionSites plaq i).card ≤ k) :
    HasColumn (energyLabel (freeEnergy o u s m₀ Ji) freeSupport (fermionSites plaq i)) 1
      (quarkTerm b Λ plaq β t r i) fun _ ↦ (((M + 1) ^ 4 : ℕ) : ℝ) ^ (4 * k) * C := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hM16 : 16 ≤ (M + 1) ^ 4 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (M + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ k, ev k = φ (u₀ k) := by
    refine ⟨fun r ↦ if h : ∃ k, u₀ k = r then ev h.choose else 0, fun k ↦ ?_⟩
    have h : ∃ k', u₀ k' = u₀ k := ⟨k, rfl⟩
    simp only [dite_eq_left h]
    exact hu.energy_eq _ _ h.choose_spec.symm
  choose S hS hSr using fun w ↦ hF.exists_finset_label (Λ := Λ) (plaq := plaq) (β := β) (t := t)
    hUl r hu hp w
  refine hasColumn_energyLabel_of_reach hC (one_le_pow₀ (by omega))
    ((card_freeSupport_subset_le _).trans (Nat.mul_le_mul_left 4 hk)) fun l ↦ ?_
  let w : E → ℝ := fun e ↦ l (.inl (e, true)) / a e
  refine ⟨Sum.elim (fun e ↦ if e.2 then (S (w e.1)).image (a e.1 * ·) else
      (S (w e.1)).image fun r ↦ a e.1 * (φ r - r)) (Sum.elim
        (fun v ↦ {l (.inr (.inl v)), l (.inr (.inl v)) + m₀, l (.inr (.inl v)) - m₀, 0})
          fun _ ↦ {0, Ji}), fun b' ↦ ?_, fun x y hy hxy b' hb' ↦ ?_⟩
  · rcases b' with ⟨e, _ | _⟩ | v | c'
    · exact Finset.card_image_le.trans (hS _)
    · exact Finset.card_image_le.trans (hS _)
    · exact Finset.card_le_four.trans (by omega)
    · exact Finset.card_le_two.trans (by omega)
  · rcases b' with ⟨e, g⟩ | v | c'
    · have h1 : u₀ (y (.inl e)).1 = w e := by
        have h2 : l (.inl (e, true)) = a e * u₀ (y (.inl e)).1 := by
          rw [← hy, ← hut]
          exact ite_eq_left hb'
        change _ = l (.inl (e, true)) / a e
        rw [h2, mul_div_cancel_left₀ _ (ha e)]
      have h3 := hSr (w e) i x y (.inl e) h1 hxy
      cases g
      · refine Finset.mem_image.2 ⟨_, h3, ?_⟩
        change _ = u false e _
        have h4 := hadd e (x (.inl e)).1
        rw [hut, hφ] at h4
        linear_combination -h4
      · exact Finset.mem_image.2 ⟨_, h3, (hut _ _).symm⟩
    · have h2 : l (.inr (.inl v)) = freeEnergy o u s m₀ Ji (.inr (.inl v)) y := by
        rw [← hy]; exact ite_eq_left hb'
      change freeEnergy o u s m₀ Ji (.inr (.inl v)) x ∈
        ({l (.inr (.inl v)), l (.inr (.inl v)) + m₀, l (.inr (.inl v)) - m₀, 0} : Finset ℝ)
      rw [h2]
      change (if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0) ∈
        ({if s v then m₀ * (Fintype.card n - ((y (.inr v)).2.card : ℝ)) else 0,
          (if s v then m₀ * (Fintype.card n - ((y (.inr v)).2.card : ℝ)) else 0) + m₀,
          (if s v then m₀ * (Fintype.card n - ((y (.inr v)).2.card : ℝ)) else 0) - m₀, 0} :
            Finset ℝ)
      split_ifs with hv
      · have h3 : ((x (.inr v)).2.card : ℝ) = (y (.inr v)).2.card ∨
            ((x (.inr v)).2.card : ℝ) = (y (.inr v)).2.card + 1 ∨
              ((x (.inr v)).2.card : ℝ) = (y (.inr v)).2.card - 1 := by
          rcases i with p | e
          · exact .inl (by rw [card_of_quarkTerm_plaquette_ne_zero hU hUl r p hxy v])
          · rcases card_of_quarkTerm_hop_ne_zero hU hUl r e hxy with h | h <;>
            · rw [h v]
              split_ifs
              · exact .inl (by ring)
              · exact .inr (.inl (by ring))
              · exact .inr (.inr (by ring))
              · exact .inl (by ring)
        simp only [Finset.mem_insert]
        rcases h3 with h | h | h <;> rw [h]
        · exact .inl rfl
        · exact .inr (.inr (.inl (by ring)))
        · exact .inr (.inl (by ring))
      · simp
    · change (if idleValue o ∅ c' x = 1 then 0 else Ji) ∈ ({0, Ji} : Finset ℝ)
      split_ifs <;> simp

/-- **The couplings are a bounded family** with an exponential weight, of a size that does not
depend on the lattice. -/
theorem isBoundedFamily_free [Nonempty κ] [Fintype P]
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) {ev : κ → ℝ}
    {c : ℝ} {M : ℕ} {u₀ : κ → ℝ} {a : E → ℝ} (hu : IsFluxLabel b ev o c M u₀) (ha : ∀ e, a e ≠ 0)
    (hut : ∀ e k, u true e k = a e * u₀ k) (hadd : ∀ e k, u false e k + u true e k = a e * ev k)
    (hp : ∀ p, (plaq p).2.steps.length = 4) (hM : 1 ≤ M) (hJ : 0 < J) {θ : ℝ} (hθ : 0 ≤ θ)
    (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ) {k d : ℕ}
    (hk : ∀ i, (fermionSites (Λ := Λ) plaq i).card ≤ k)
    (hd : ∀ c, (Finset.univ.filter fun i ↦ c ∈ fermionSites (Λ := Λ) plaq i).card ≤ d) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) :
    ∃ τ : Finset (E ⊕ V) → ℝ, IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J
        (freeSpace b Λ o u Ji m₀ s r) (∑ i, couplingFamily b Λ plaq β t r i) τ ∧
      HasWeight c₀ τ (d * Real.exp (c₀ * k) *
        ((((M + 1) ^ 4 : ℕ) : ℝ) ^ (4 * k) * (2 * Fintype.card n * θ) / J)) := by
  classical
  set B := (((M + 1) ^ 4 : ℕ) : ℝ) ^ (4 * k) * (2 * Fintype.card n * θ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hτ0 : 0 ≤ B / J := div_nonneg hB0 hJ.le
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  refine ⟨fun X ↦ ∑ i with fermionSites plaq i = X, B / J,
    ⟨couplingFamily_mem hl hr hU r hUl _, fun X ↦ Finset.sum_nonneg fun _ _ ↦ hτ0, fun X ↦ ?_⟩,
    hasWeight_termFamily hk hd hc₀ hτ0⟩
  have h1 : ∀ S : Finset (P ⊕ E),
      HasColumn (energyLabel (freeEnergy o u s m₀ Ji) freeSupport X) 1
        ((∑ i ∈ S, couplingFamily b Λ plaq β t r i) X)
          fun _ ↦ ∑ i ∈ S, if fermionSites plaq i = X then B else 0 := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      intro l F
      simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Pi.add_apply]
      have h2 : HasColumn (energyLabel (freeEnergy o u s m₀ Ji) freeSupport X) 1
          (couplingFamily b Λ plaq β t r i X) fun _ ↦ if fermionSites plaq i = X then B else 0 := by
        rw [couplingFamily]
        split_ifs with h3
        · subst h3
          exact hasColumn_quarkTerm_free hU r hUl hu ha hut hadd hp hM i
            (hF.norm_fermionCoupling_le' hUl r hβ ht i) (hk i)
        · intro l F
          simp
      refine (h2.add ih fun _ ↦ zero_le_one).mono fun _ ↦ ?_
      rw [Finset.sum_insert hi]
  have h3 := hasEnergyColumn_of_const hJ
    (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hB0, le_rfl]) (h1 Finset.univ)
  rwa [← Finset.sum_filter, Finset.sum_div] at h3

end MatterSites

end YangMills

end LGT

end
