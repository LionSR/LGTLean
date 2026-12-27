/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexScaleSpace
import LGTLean.Reduction.ConnectedLinks
import LGTLean.Reduction.SilentBand

/-!
# Staggered quarks as a local interaction above one state

Staggered quarks of the mass `M` on a lattice with two sublattices: a quark at a vertex of the
sublattice `A` and a hole, a quark that is missing, at a vertex of `B` cost the energy `M` each. The
only state without energy has no flux, empty vertices of `A` and full vertices of `B`. The energies
(`LGT.YangMills.MatterSites.quarkHoleEnergy`) are those of
`LGT.YangMills.MatterSites.freeEnergy`, with `M` for a hole, and `M n_v` for `v ∈ A`.

`LGT.YangMills.MatterSites.IsFreeModel.exists_isLocalInteraction`: with these energies the
plaquettes and the hopping terms are a local interaction in the sense of
`LGT.PatternGap.IsLocalInteraction`, on the gauge-invariant states with as many quarks as in the
state without energy. The local operators are the even operators that commute with the gauge
transformations and preserve the number of the quarks, on sets of links and vertices that are
connected in a graph `Γ` on the vertices.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### Connected sets of links and vertices -/

section Class

variable {V E P : Type*} [DecidableEq V] [DecidableEq E]

/-- The links and the vertices of a lattice as links that begin at a vertex. -/
def siteLattice (Λ : Lattice V E) : Lattice V (E ⊕ V) where
  src := Sum.elim Λ.src id
  dst := Sum.elim Λ.dst id

/-- **The connected sets of links and vertices**: the vertices in the set and the initial vertices
of its links are connected in the graph `Γ`. -/
def siteClass (Λ : Lattice V E) (Γ : SimpleGraph V) : Set (Finset (E ⊕ V)) :=
  connectedLinks (siteLattice Λ) Γ

theorem fermionSites_mem_siteClass {Λ : Lattice V E} {Γ : SimpleGraph V}
    {plaq : P → Σ x : V, Λ.Path x x} (hplaq : ∀ p, (plaq p).2.links ∈ connectedLinks Λ Γ)
    (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) (i : P ⊕ E) :
    fermionSites plaq i ∈ siteClass Λ Γ := by
  rcases i with p | e
  · have h1 := hplaq p
    change IsConnectedIn Γ (Finset.image _ _) at h1 ⊢
    change IsConnectedIn Γ (((plaq p).2.links.map Function.Embedding.inl).image
      (Sum.elim Λ.src id))
    rwa [Finset.map_eq_image, Finset.image_image]
  · have h1 : (hopSites Λ e).image (Sum.elim Λ.src id) = {Λ.src e, Λ.dst e} := by
      ext v
      simp only [Finset.mem_image, Sum.exists, inl_mem_hopSites, inr_mem_hopSites, Sum.elim_inl,
        Sum.elim_inr, id, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨e', rfl, rfl⟩ | ⟨w, h, rfl⟩)
        exacts [.inl rfl, h]
      · rintro (rfl | rfl)
        exacts [.inl ⟨e, rfl, rfl⟩, .inr ⟨_, .inr rfl, rfl⟩]
    change IsConnectedIn Γ ((hopSites Λ e).image (Sum.elim Λ.src id))
    rw [h1]
    exact isConnectedIn_pair (hΓ e)

end Class

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji M : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ} {x y : E ⊕ V → κ × Finset n}

/-! ### The energies -/

/-- The energy `M` of every quark at a vertex of `A`. -/
def addedEnergy (s : V → Bool) (M : ℝ) (v : V) (x : E ⊕ V → κ × Finset n) : ℝ :=
  if s v then 0 else M * (x (.inr v)).2.card

/-- **The energies of quarks and holes**: the two parts of the electric energy of a link, the energy
`M` of every hole at the vertices of `B` and of every quark at those of `A`, and the energy of the
idle factors. -/
def quarkHoleEnergy (o : κ) (u : Bool → E → κ → ℝ) (s : V → Bool) (M Ji : ℝ) :
    (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ V → (E ⊕ V → κ × Finset n) → ℝ :=
  Sum.elim (freeEnergy o u s M Ji) (addedEnergy s M)

/-- The supports of the energies: single sites. -/
def quarkHoleSupport : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ V → Finset (E ⊕ V) :=
  Sum.elim freeSupport fun v ↦ {.inr v}

omit [DecidableEq V] [DecidableEq E] in
theorem quarkHoleSupport_nonempty (i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ V) :
    (quarkHoleSupport i).Nonempty := by
  rcases i with i | v
  exacts [freeSupport_nonempty i, Finset.singleton_nonempty _]

omit [LinearOrder n] in
theorem quarkHoleEnergy_congr (i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ V)
    (h : ∀ c ∈ quarkHoleSupport i, x c = y c) :
    quarkHoleEnergy o u s M Ji i x = quarkHoleEnergy o u s M Ji i y := by
  rcases i with i | v
  · exact freeEnergy_congr i (h _ (Finset.mem_singleton_self _))
  · change addedEnergy s M v x = addedEnergy s M v y
    rw [addedEnergy, addedEnergy, h (.inr v) (Finset.mem_singleton_self _)]

theorem IsNumberSymmetry.quarkHoleEnergy_eq [Fintype V] [Fintype E]
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hU : IsNumberSymmetry o u U) (i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ V)
    (hxy : U (ketL2 y) x ≠ 0) :
    quarkHoleEnergy o u s M Ji i x = quarkHoleEnergy o u s M Ji i y := by
  rcases i with i | v
  · exact hU.freeEnergy_eq i hxy
  · change addedEnergy s M v x = addedEnergy s M v y
    rw [addedEnergy, addedEnergy, hU.card_eq x y hxy v]

variable [Fintype V] [Fintype E]

/-- **The state without energy**: no flux, empty vertices of `A` and full vertices of `B`. -/
abbrev staggeredVacuum (n E : Type*) [Fintype n] (o : κ) (s : V → Bool) : E ⊕ V → κ × Finset n :=
  uniformState n E o s false

/-- The number of the quarks in the state without energy. -/
def vacuumQuarks (n : Type*) [Fintype n] (s : V → Bool) : ℕ :=
  Fintype.card n * fullNumber s fun _ ↦ false

variable (b Λ o) in
/-- **The gauge-invariant states with as many quarks as holes.** -/
def neutralSubspace (s : V → Bool) : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
    numberSubspace κ V E Finset.card (vacuumQuarks n s)

variable (b Λ o u s M Ji) in
/-- **The local operators** on the connected sets of links and vertices. -/
def quarkHoleSpace (Γ : SimpleGraph V) (r : V ↪ ℕ) : Finset (E ⊕ V) →
    Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  letI := rankOrder r
  symmetricSpace (quarkHoleEnergy o u s M Ji) quarkHoleSupport
    (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (siteClass Λ Γ)
      (freeSymmetries b Λ o)

theorem mem_quarkHoleSpace {Γ : SimpleGraph V} (r : V ↪ ℕ) {X : Finset (E ⊕ V)}
    (hX : X ∈ siteClass Λ Γ)
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} :
    A ∈ quarkHoleSpace b Λ o u Ji M s Γ r X ↔ A ∈ freeSpace b Λ o u Ji M s r X := by
  let _ := rankOrder r
  refine (mem_symmetricSpace hX).trans (Iff.trans ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
    (mem_freeSpace r).symm)
  intro i hi x y hxy
  refine quarkHoleEnergy_congr i fun c hc ↦ ?_
  by_contra h0
  refine hxy (apply_eq_zero_of_mem_fermionRegion h.1 ⟨c, fun h1 ↦ hi ?_, h0⟩)
  rcases i with i | v
  · rw [show c = freeSite i from Finset.mem_singleton.1 hc] at h1
    exact Finset.singleton_subset_iff.2 h1
  · rw [show c = .inr v from Finset.mem_singleton.1 hc] at h1
    exact Finset.singleton_subset_iff.2 h1

theorem quarkHoleSpace_le {Γ : SimpleGraph V} (r : V ↪ ℕ) (X : Finset (E ⊕ V)) :
    quarkHoleSpace (n := n) b Λ o u Ji M s Γ r X ≤ freeSpace b Λ o u Ji M s r X := fun A hA ↦ by
  let _ := rankOrder r
  by_cases hX : X ∈ siteClass Λ Γ
  · exact (mem_quarkHoleSpace r hX).1 hA
  · rw [eq_zero_of_mem_symmetricSpace hX hA]
    exact Submodule.zero_mem _

section Model

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : MeasureTheory.Measure G}
  [MeasureTheory.IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji M s a₀ C ev n T Λ J)

include hm

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G]

/-- The energies vanish or are at least `J`. -/
theorem IsFreeModel.quarkHoleEnergy_eq_zero_or_le (i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ V)
    (x : E ⊕ V → κ × Finset n) :
    quarkHoleEnergy o u s M Ji i x = 0 ∨ J ≤ quarkHoleEnergy o u s M Ji i x := by
  rcases i with i | v
  · exact hm.eq_zero_or_le i x
  · change addedEnergy s M v x = 0 ∨ J ≤ addedEnergy s M v x
    rw [addedEnergy]
    split_ifs
    · exact .inl rfl
    · rcases Nat.eq_zero_or_pos (x (.inr v)).2.card with h | h
      · exact .inl (by rw [h, Nat.cast_zero, mul_zero])
      · right
        have h1 : (1 : ℝ) ≤ (x (.inr v)).2.card := by exact_mod_cast h
        nlinarith [hm.pos, hm.le_mass]

/-- The state without energy has no energy. -/
theorem IsFreeModel.quarkHoleEnergy_vacuum (i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ V) :
    quarkHoleEnergy (n := n) o u s M Ji i (staggeredVacuum n E o s) = 0 := by
  rcases i with i | v
  · exact (isFreeVacuum_fillingState _).freeEnergy_eq_zero hm.vacuum i
  · change (if s v then (0 : ℝ) else M * (fill n (s v || false)).card) = 0
    split_ifs with h
    · rfl
    · rw [Bool.not_eq_true] at h
      rw [h, Bool.false_or, card_fill]
      simp

/-- **A configuration without energy** in a set agrees there with the state without energy. -/
theorem IsFreeModel.eq_staggeredVacuum (X : Finset (E ⊕ V)) (x : E ⊕ V → κ × Finset n)
    (hx : ∀ i, quarkHoleSupport i ⊆ X → quarkHoleEnergy o u s M Ji i x = 0) :
    ∀ c ∈ X, x c = staggeredVacuum n E o s c := by
  have hM : 0 < M := hm.pos.trans_le hm.le_mass
  have h0 : energyLabel (freeEnergy o u s M Ji) freeSupport X x = 0 :=
    energyLabel_eq_zero_iff.2 fun i hi ↦ hx (.inl i) hi
  have hidle : ∀ c ∈ X, idleValue o ∅ c x = 1 := fun c hc ↦ by
    have h1 := hx (.inl (.inr (.inr c))) (Finset.singleton_subset_iff.2 hc)
    by_contra h2
    change (if idleValue o ∅ c x = 1 then 0 else Ji) = 0 at h1
    rw [ite_eq_right h2] at h1
    linarith [hm.pos, hm.le_idle]
  rintro (e | v) hc
  · exact Prod.ext (hm.link_eq h0 hc) (idleValue_inl_eq_one.1 (hidle _ hc))
  · refine Prod.ext (idleValue_inr_eq_one.1 (hidle _ hc)) ?_
    change (x (.inr v)).2 = fill n (s v || false)
    by_cases hv : s v = true
    · rw [hv, Bool.true_or]
      exact Finset.eq_univ_of_card _ (hm.card_eq h0 hc hv)
    · have h1 := hx (.inr v) (Finset.singleton_subset_iff.2 hc)
      change (if s v then (0 : ℝ) else M * (x (.inr v)).2.card) = 0 at h1
      rw [ite_eq_right hv] at h1
      rw [Bool.not_eq_true] at hv
      rw [hv, Bool.false_or]
      exact Finset.card_eq_zero.1 (by exact_mod_cast (mul_eq_zero.1 h1).resolve_left hM.ne')

end Model

/-! ### The couplings -/

section Couplings

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : MeasureTheory.Measure G}
  [MeasureTheory.IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji M s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

/-- The size of the couplings `θ` relative to the energies, for `N` colours, supports of at most
`k` sites, a site in at most `d` of them, and the constant `m₁` of the labels of the flux. -/
def quarkHoleSize (N m₁ k d : ℕ) : ℝ :=
  (d + 1) * Real.exp k * ((((m₁ + 1) ^ 4 : ℕ) : ℝ) ^ (5 * k) * (2 * N))

omit [LinearOrder n] [Fintype V] [Fintype E] [Nonempty n] [DecidableEq V] [DecidableEq E] in
theorem card_quarkHoleSupport_subset_le (X : Finset (E ⊕ V)) :
    Nat.card {i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ V // quarkHoleSupport i ⊆ X} ≤ 5 * X.card := by
  classical
  let φ : {i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ V // quarkHoleSupport i ⊆ X} →
      {i : E × Bool ⊕ (V ⊕ (E ⊕ V)) // freeSupport i ⊆ X} ⊕ X := fun i ↦ match i with
    | ⟨.inl i, h⟩ => .inl ⟨i, h⟩
    | ⟨.inr v, h⟩ => .inr ⟨.inr v, h (Finset.mem_singleton_self _)⟩
  have hφ : Function.Injective φ := by
    rintro ⟨i | v, h⟩ ⟨i' | v', h'⟩ hbb
    · obtain rfl : i = i' := congrArg Subtype.val (Sum.inl_injective hbb)
      rfl
    · exact (Sum.inl_ne_inr hbb).elim
    · exact (Sum.inr_ne_inl hbb).elim
    · obtain rfl : v = v' := Sum.inr_injective (congrArg Subtype.val (Sum.inr_injective hbb))
      rfl
  have : Finite {i : E × Bool ⊕ (V ⊕ (E ⊕ V)) // freeSupport i ⊆ X} := by
    refine Finite.of_injective (β := {c // c ∈ X} × Fin 4) (fun i ↦ match i with
      | ⟨.inl (e, false), h⟩ => (⟨.inl e, h (Finset.mem_singleton_self _)⟩, 0)
      | ⟨.inl (e, true), h⟩ => (⟨.inl e, h (Finset.mem_singleton_self _)⟩, 1)
      | ⟨.inr (.inl v), h⟩ => (⟨.inr v, h (Finset.mem_singleton_self _)⟩, 2)
      | ⟨.inr (.inr c), h⟩ => (⟨c, h (Finset.mem_singleton_self c)⟩, 3)) ?_
    rintro ⟨⟨e, _ | _⟩ | v | c, h⟩ ⟨⟨e', _ | _⟩ | v' | c', h'⟩ hbb <;> simp_all
  calc _ ≤ Nat.card ({i : E × Bool ⊕ (V ⊕ (E ⊕ V)) // freeSupport i ⊆ X} ⊕ X) :=
        Nat.card_le_card_of_injective φ hφ
    _ ≤ 4 * X.card + X.card := by
        rw [Nat.card_sum, Nat.card_eq_fintype_card (α := X), Fintype.card_coe]
        exact Nat.add_le_add_right (card_freeSupport_subset_le X) _
    _ = 5 * X.card := by ring

include hU hUl

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The column bound of a coupling** for the energies of quarks and holes. -/
theorem hasColumn_quarkTerm_quarkHole {m₁ : ℕ} {u₀ : κ → ℝ} {a : E → ℝ}
    (hu : IsFluxLabel b ev o c m₁ u₀) (ha : ∀ e, a e ≠ 0)
    (hut : ∀ e k, u true e k = a e * u₀ k) (hadd : ∀ e k, u false e k + u true e k = a e * ev k)
    (hp : ∀ p, (plaq p).2.steps.length = 4) (hM : 1 ≤ m₁) {C : ℝ} {k : ℕ} (i : P ⊕ E)
    (hC : ‖quarkTerm b Λ plaq β t r i‖ ≤ C) (hk : (fermionSites plaq i).card ≤ k) :
    HasColumn (energyLabel (quarkHoleEnergy o u s M Ji) quarkHoleSupport (fermionSites plaq i)) 1
      (quarkTerm b Λ plaq β t r i) fun _ ↦ (((m₁ + 1) ^ 4 : ℕ) : ℝ) ^ (5 * k) * C := by
  classical
  have hM16 : 16 ≤ (m₁ + 1) ^ 4 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (m₁ + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  refine hasColumn_energyLabel_of_reach hC (one_le_pow₀ (by omega))
    ((card_quarkHoleSupport_subset_le _).trans (Nat.mul_le_mul_left 5 hk)) fun l ↦ ?_
  obtain ⟨S, hS, hS'⟩ := exists_finset_freeEnergy (Ji := Ji) (m₀ := M) (s := s) (β := β) (t := t)
    hU r hUl hu ha hut hadd hp hM i (l ∘ Sum.inl)
  refine ⟨Sum.elim S fun v ↦ {l (.inr v), l (.inr v) + M, l (.inr v) - M, 0}, fun b' ↦ ?_,
    fun x y hy hxy b' hb' ↦ ?_⟩
  · rcases b' with b' | v
    exacts [hS b', Finset.card_le_four.trans (by omega)]
  · rcases b' with b' | v
    · exact hS' x y (funext fun i ↦ congrFun hy (.inl i)) hxy b' hb'
    · have h2 : l (.inr v) = addedEnergy s M v y := by
        rw [← hy]; exact ite_eq_left hb'
      change addedEnergy s M v x ∈ ({l (.inr v), l (.inr v) + M, l (.inr v) - M, 0} : Finset ℝ)
      rw [h2, addedEnergy, addedEnergy]
      split_ifs with hv
      · simp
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
        · exact .inr (.inl (by ring))
        · exact .inr (.inr (.inl (by ring)))

include hm hb htr

/-- **Staggered quarks are a local interaction above one state**, on the gauge-invariant states with
as many quarks as holes. The size is `quarkHoleSize · θ / J`, for couplings of at most `θ`. -/
theorem IsFreeModel.exists_isLocalInteraction [Fintype P]
    {m₁ : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c m₁ u₀) (hut : ∀ e k, u true e k = a₀ * u₀ k)
    (hp : ∀ p, (plaq p).2.steps.length = 4) (hm₁ : 1 ≤ m₁) {θ : ℝ} (hθ : 0 < θ)
    (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ) {k d : ℕ}
    (hk : ∀ i, (fermionSites (Λ := Λ) plaq i).card ≤ k)
    (hd : ∀ c, (Finset.univ.filter fun i ↦ c ∈ fermionSites (Λ := Λ) plaq i).card ≤ d)
    {Γ : SimpleGraph V} (hplaq : ∀ p, (plaq p).2.links ∈ connectedLinks Λ Γ)
    (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) :
    ∃ v : Finset (E ⊕ V) → ℝ, IsLocalInteraction (quarkHoleEnergy o u s M Ji) quarkHoleSupport J
      (siteClass Λ Γ) (quarkHoleSpace b Λ o u Ji M s Γ r)
        (∑ i, couplingFamily b Λ plaq β t r i) v 1
          (quarkHoleSize (Fintype.card n) m₁ k d * (θ / J)) (staggeredVacuum n E o s)
            (neutralSubspace b Λ o s) := by
  classical
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hJ := hm.pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hclass := fermionSites_mem_siteClass hplaq hΓ
  have hsym := fun U hU' ↦ isNumberSymmetry_of_mem_freeSymmetries (Λ := Λ) (o := o) (u := u) hU hb
    htr (U := U) hU'
  set B := (((m₁ + 1) ^ 4 : ℕ) : ℝ) ^ (5 * k) * (2 * Fintype.card n * θ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hτ0 : 0 ≤ B / J := div_nonneg hB0 hJ.le
  have hmem : ∀ i, quarkTerm b Λ plaq β t r i ∈
      quarkHoleSpace b Λ o u Ji M s Γ r (fermionSites plaq i) := fun i ↦
    (mem_quarkHoleSpace r (hclass i)).2 (quarkTerm_mem_freeSpace hl hr hU r hUl i)
  -- the column bounds of the family
  have h1 : ∀ (X : Finset (E ⊕ V)) (S : Finset (P ⊕ E)),
      HasColumn (energyLabel (quarkHoleEnergy o u s M Ji) quarkHoleSupport X) 1
        ((∑ i ∈ S, couplingFamily b Λ plaq β t r i) X)
          fun _ ↦ ∑ i ∈ S, if fermionSites plaq i = X then B else 0 := fun X S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      intro l F
      simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Pi.add_apply]
      have h2 : HasColumn (energyLabel (quarkHoleEnergy o u s M Ji) quarkHoleSupport X) 1
          (couplingFamily b Λ plaq β t r i X) fun _ ↦ if fermionSites plaq i = X then B else 0 := by
        rw [couplingFamily]
        split_ifs with h3
        · subst h3
          exact hasColumn_quarkTerm_quarkHole r hU hUl hu (fun _ ↦ hm.coupling_pos.ne') hut
            hm.add_eq hp hm₁ i (hF.norm_fermionCoupling_le' hUl r hβ ht i) (hk i)
        · intro l F
          simp
      refine (h2.add ih fun _ ↦ zero_le_one).mono fun _ ↦ ?_
      rw [Finset.sum_insert hi]
  refine ⟨fun X ↦ ∑ i with fermionSites plaq i = X, B / J,
    { pos := hJ
      eq_zero_or_le := hm.quarkHoleEnergy_eq_zero_or_le
      nonempty := quarkHoleSupport_nonempty
      congr := fun i _ _ h ↦ quarkHoleEnergy_congr i h
      isPatternSpace := fun n₀ ↦ ?_
      local_mem := fun X A hA x y hxy ↦
        apply_eq_zero_of_mem_fermionRegion ((mem_freeSpace r).1 (quarkHoleSpace_le r X hA)).1 hxy
      union_mem := union_mem_connectedLinks
      mem_class := fun X A hA h0 ↦ ?_
      bounded := ⟨fun X ↦ ?_, fun X ↦ Finset.sum_nonneg fun _ _ ↦ hτ0, fun X ↦ ?_⟩
      isSelfAdjoint := isSelfAdjoint_couplingFamily hU r hUl _
      weight := ?_
      size_pos := ?_
      vacuum := hm.quarkHoleEnergy_vacuum
      isClosed := isClosed_physicalSubspace.inter (isClosed_numberSubspace _)
      apply_mem := fun X A hA ψ hψ ↦
        ⟨freeSpace_apply_mem_physicalSubspace hl hr hU r (quarkHoleSpace_le r X hA) hψ.1,
          freeSpace_apply_mem_numberSubspace hl r (quarkHoleSpace_le r X hA) hψ.2⟩
      mulOp_mem := fun g m hg ψ hψ ↦ ⟨?_, fun x hx ↦ ?_⟩ }⟩
  · let _ := rankOrder r
    exact isPatternSpace_of_single_of_class (h := quarkHoleEnergy (n := n) o u s M Ji)
      (I := quarkHoleSupport) (𝒲 := freeSymmetries (n := n) b Λ o) (p := staggeredVacuum n E o s)
      union_mem_connectedLinks (isOddOrder_vertexParity (fockSign V n) ∅)
      (fun U hU' ↦ (hsym U hU').mem_unitary) (fun i _ _ h ↦ quarkHoleEnergy_congr i h)
        (fun U hU' i x y hxy ↦ (hsym U hU').quarkHoleEnergy_eq i hxy)
          (fun X _ x hx ↦ hm.eq_staggeredVacuum X x hx) n₀
  · by_contra hX
    let _ := rankOrder r
    exact h0 (eq_zero_of_mem_symmetricSpace hX hA)
  · rw [Finset.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [couplingFamily]
    split_ifs with h
    · exact h ▸ hmem i
    · exact Submodule.zero_mem _
  · have h3 := hasEnergyColumn_of_const hJ
      (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hB0, le_rfl]) (h1 X Finset.univ)
    rwa [← Finset.sum_filter, Finset.sum_div] at h3
  · refine (hasWeight_termFamily hk hd zero_le_one hτ0).mono
      (fun X ↦ Finset.sum_nonneg fun _ _ ↦ hτ0) le_rfl ?_
    have h2 : quarkHoleSize (Fintype.card n) m₁ k d * (θ / J) =
        (d + 1) * Real.exp (1 * k) * (B / J) := by
      rw [quarkHoleSize, hB, one_mul]; ring
    rw [h2]
    gcongr
    linarith
  · rw [quarkHoleSize]
    positivity
  · refine mul_mem_physicalSubspace (mulOp_apply _ m hg) (fun g x y hxy ↦ ?_) hψ.1
    rw [Finset.sum_congr rfl fun i _ ↦ (hsym _ (.inl (.inr (.inl ⟨g, rfl⟩)))).quarkHoleEnergy_eq i
      hxy]
  · rw [mulOp_apply, hψ.2 x hx, mul_zero]

end Couplings

end MatterSites

end YangMills

end LGT

end
