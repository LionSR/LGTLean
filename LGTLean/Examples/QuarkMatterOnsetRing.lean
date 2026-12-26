/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexEmbedding
import LGTLean.Examples.QuarkMatterRing
import LGTLean.Examples.QuarkMatterStaircase

/-!
# The onset of quark matter does not depend on the length of the ring

`SU(N)`, `N ≥ 3`, with staggered quarks of mass `M` on the ring `ℤ/L`, without truncation of the
links, as in `LGTLean/Examples/QuarkMatterStaircase.lean`. There the onset is `μ_c = M + κ₁ / N`,
where `κ₁` is the energy of one full vertex of the empty sublattice in the orders two to four of
the hopping. A vertex has two links, each of them has a common end with one more link, and disjoint
links do not interact in these orders. So `κ₁` is the energy of the middle vertex of a chain of five
vertices (`LGT.YangMills.chainFive`), for every ring with at least five sites
(`LGT.YangMills.MatterSites.fillingEnergy_oneFilled_sub_map`).

`LGT.YangMills.IsQuarkLinkBasis.exists_onset`: **there is a function `K` of `a₀`, `M` and `τ` with
`κ₁ = K a₀ M τ` on all rings with `L ≥ 5`**, for all orders of the vertices and all phases of the
hopping amplitudes of modulus `τ`. `LGT.YangMills.quarkOnset` is the onset `M + κ₁ / N` as a
function of `a₀`, `M` and `τ`, and `LGT.YangMills.abs_quarkOnset_sub_le` its value to the second
order. The theorems on the crystal and on the wall are stated with this one number.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

/-! ### The chain -/

/-- **The chain with five vertices** and four links. -/
def chainFive : Lattice (Fin 5) (Fin 4) where
  src := Fin.castSucc
  dst := Fin.succ

/-- The two sublattices of the chain; the ends and the middle vertex are in the free sublattice. -/
def chainColour (i : Fin 5) : Bool := decide (i.val % 2 = 1)

/-- There are no plaquettes on a chain. -/
def noPlaquettes : Empty → Σ x : Fin 5, chainFive.Path x x := fun p ↦ p.elim

section Ring

variable {L : ℕ}

/-- The chain in the ring, from the site `y`. -/
def chainVertex (hL : 5 ≤ L) (y : ZMod L) : Fin 5 ↪ (Fin 1 → ZMod L) :=
  ⟨fun i _ ↦ y + (i.val : ZMod L), fun i j h ↦ by
    have h1 : ((i.val : ℕ) : ZMod L) = (j.val : ℕ) := add_left_cancel (congrFun h 0)
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [Nat.mod_eq_of_lt (i.isLt.trans_le hL), Nat.mod_eq_of_lt (j.isLt.trans_le hL)] at h1
    exact Fin.ext h1⟩

/-- The links of the chain in the ring. -/
def chainLink (hL : 5 ≤ L) (y : ZMod L) : Fin 4 ↪ (Fin 1 → ZMod L) × Fin 1 :=
  ⟨fun i ↦ (chainVertex hL y i.castSucc, 0), fun _ _ h ↦
    Fin.castSucc_injective _ ((chainVertex hL y).injective (Prod.ext_iff.1 h).1)⟩

theorem ring_dst (e : (Fin 1 → ZMod L) × Fin 1) :
    (hypercubicTorus L 1).dst e = fun i ↦ e.1 i + 1 := funOne_ext (by
  obtain ⟨v, j⟩ := e
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change v 0 + (Pi.single 0 1 : Fin 1 → ZMod L) 0 = _
  simp)

theorem isSublattice_chain (hL : 5 ≤ L) (y : ZMod L) :
    IsSublattice (hypercubicTorus L 1) chainFive (chainVertex hL y) (chainLink hL y) where
  src _ := rfl
  dst i := by
    rw [ring_dst]
    refine funOne_ext ?_
    change y + (i.val : ZMod L) + 1 = y + ((i.val + 1 : ℕ) : ZMod L)
    push_cast; ring

/-- The links next to the middle vertex are in the chain. -/
theorem mem_range_chainLink (hL : 5 ≤ L) (y : ZMod L) {s : (Fin 1 → ZMod L) → Bool}
    (e : (Fin 1 → ZMod L) × Fin 1)
    (he : freeEnd (hypercubicTorus L 1) s e = chainVertex hL y 2)
    (e' : (Fin 1 → ZMod L) × Fin 1)
    (h : ¬Disjoint (hopSites (hypercubicTorus L 1) e) (hopSites (hypercubicTorus L 1) e')) :
    e' ∈ Set.range (chainLink hL y) := by
  obtain ⟨v, j⟩ := e
  obtain ⟨v', j'⟩ := e'
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain rfl : j' = 0 := Subsingleton.elim _ _
  have h1 : v 0 = y + 2 ∨ v 0 + 1 = y + 2 := by
    rw [freeEnd] at he
    split_ifs at he
    · right
      rw [ring_dst] at he
      exact congrFun he 0
    · exact .inl (congrFun he 0)
  have h2 : v' 0 = v 0 ∨ v' 0 = v 0 + 1 ∨ v' 0 + 1 = v 0 := by
    obtain ⟨c, hc, hc'⟩ := Finset.not_disjoint_iff.1 h
    have h4 : ∀ {a b : Fin 1 → ZMod L},
        (.inr a : (Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) = .inr b → a 0 = b 0 :=
      fun h ↦ congrFun (Sum.inr.inj h) 0
    have h5 : ∀ a : Fin 1 → ZMod L, a + Pi.single 0 1 = fun i ↦ a i + 1 := fun a ↦ ring_dst (a, 0)
    simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at hc hc'
    rcases hc with rfl | rfl | rfl <;> rcases hc' with h3 | h3 | h3 <;>
      try first | exact absurd h3 Sum.inl_ne_inr | exact absurd h3 Sum.inr_ne_inl
    · exact .inl (h4 h3).symm
    · rw [h5] at h3
      exact .inr (.inr (h4 h3).symm)
    · exact .inl (congrFun (Prod.ext_iff.1 (Sum.inl.inj h3)).1 0).symm
    · rw [h5] at h3
      exact .inr (.inl (h4 h3).symm)
    · rw [h5, h5] at h3
      exact .inl (add_right_cancel (h4 h3)).symm
  have h3 : ∃ k : ℕ, k < 4 ∧ v' 0 = y + (k : ZMod L) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact ⟨2, by norm_num, by push_cast; linear_combination h2 + h1⟩
    · exact ⟨3, by norm_num, by push_cast; linear_combination h2 + h1⟩
    · exact ⟨1, by norm_num, by push_cast; linear_combination h2 + h1⟩
    · exact ⟨1, by norm_num, by push_cast; linear_combination h2 + h1⟩
    · exact ⟨2, by norm_num, by push_cast; linear_combination h2 + h1⟩
    · exact ⟨0, by norm_num, by push_cast; linear_combination h2 + h1⟩
  obtain ⟨k, hk4, hk⟩ := h3
  exact ⟨⟨k, hk4⟩, Prod.ext (funOne_ext hk.symm) rfl⟩

end Ring

/-! ### The energy of one full vertex -/

section Filling

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {Ji m₀ : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}
  [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {J : ℝ} {r : V ↪ ℕ}
  {hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J} [Fintype P] {κ₁ W : ℝ}

/-- The coefficient `κ₁` is the energy of one full vertex. -/
theorem _root_.LGT.YangMills.MatterSites.HasFillingEnergy.oneFilled_eq
    (hE : HasFillingEnergy r hm b plaq β t κ₁ W)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    {x : V} (hx : s x = false) :
    κ₁ = fillingEnergy b plaq β t r hm (oneFilled x) -
      fillingEnergy b plaq β t r hm fun _ ↦ false := by
  have h1 : freeNumber s (oneFilled x) = 1 := by
    rw [freeNumber, Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, oneFilled,
      decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hx, h⟩⟩
  have h2 : ∀ z, (fullNeighbours Λ s (oneFilled x) z).choose 2 = 0 := fun z ↦ by
    refine Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le (Finset.card_le_one.2 fun e he e' he' ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, oneFilled, decide_eq_true_eq]
      at he he'
    exact hΛ e e' (he.1.trans he'.1.symm) (he.2.trans he'.2.symm)
  rw [hE.eq (oneFilled x), h1]
  simp [h2]

end Filling

/-! ### The onset -/

/-- **The model on all rings with `L ≥ 5`**, with energies `w a₀` of a link and an energy
`κ₁ = K a₀ M τ` of one full vertex that do not depend on `L`. -/
def IsOnsetFunction {N : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → lieAlgebra (specialUnitaryHom (Fin N))) {κ : Type}
    (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
    (w : ℝ → Bool → κ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L], 5 ≤ L →
    ∀ (r : (Fin 1 → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
      {β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ}
      {t : (Fin 1 → ZMod L) × Fin 1 → ℂ}, 0 < a₀ → 0 < M → 0 < θ →
    IsStaggeredMass L 1 M m → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
    θ ≤ 1 / (1600 * couplingConstant N 1 4) * min (a₀ * fundamentalCasimir (Fin N)) M →
    ∃ s, IsTorusModel T b ev o r a₀ M θ τ m β t (fun g _ ↦ w a₀ g) s (K a₀ M τ)

/-- **The onset does not depend on the length of the ring**, `L ≥ 5`: there are energies `w a₀` of a
link and a function `K` such that the model on the ring `ℤ/L` with the hopping amplitudes
`|t_e| = τ` has `κ₁ = K a₀ M τ`. -/
theorem IsQuarkLinkBasis.exists_onset {N : ℕ}
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hN : 3 ≤ N) (hq : IsQuarkLinkBasis μ T b ev o) :
    ∃ (w : ℝ → Bool → κ → ℝ) (K : ℝ → ℝ → ℝ → ℝ), IsOnsetFunction T b ev o w K := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨w, hw⟩ := hq.exists_linkEnergy hN
  obtain ⟨u₀, hb, ⟨f, hUl⟩, -, -, -⟩ := hq
  have hU := specialUnitaryHom_mem_unitaryGroup (n := Fin N)
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by rw [Fintype.card_fin]; omega)
  have hζN : ζ ^ Fintype.card (Fin N) = 1 := hζ.pow_eq_one
  have hN0 : Fintype.card (Fin N) ≠ 0 := Fintype.card_ne_zero
  -- the energy on the chain
  let K : ℝ → ℝ → ℝ → ℝ := fun a₀ M τ ↦
    if h : IsFreeModel o (fun g (_ : Fin 4) ↦ w a₀ g) (min (a₀ * fundamentalCasimir (Fin N)) M / 4)
        (2 * M) chainColour a₀ (fundamentalCasimir (Fin N)) ev (Fin N) T chainFive
        (min (a₀ * fundamentalCasimir (Fin N)) M / 4) then
      fillingEnergy b noPlaquettes (fun _ ↦ 0) (fun _ ↦ (τ : ℂ)) Fin.valEmbedding h (oneFilled 2) -
        fillingEnergy b noPlaquettes (fun _ ↦ 0) (fun _ ↦ (τ : ℂ)) Fin.valEmbedding h
          fun _ ↦ false
    else 0
  refine ⟨w, K, ?_⟩
  intro L _ hL r a₀ M θ τ m β t ha₀ hM hθ hm ht hτ hle
  have hP : IsEmpty ((Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2}) :=
    ⟨fun p ↦ absurd p.2.property (by simp [Subsingleton.elim p.2.val.1 p.2.val.2])⟩
  obtain ⟨s, κ₁, hmod⟩ := hw (d := 1) le_rfl (by omega : 3 ≤ L) r (β := β) (t := t) ha₀ hM hθ hm
    (fun p ↦ isEmptyElim p) (fun p ↦ isEmptyElim p) ht hτ hle
  have hs := hmod.free.bipartite
  -- a chain around a vertex of the empty sublattice
  obtain ⟨y, hy⟩ : ∃ y : Fin 1 → ZMod L, s y = false := by
    by_cases h : s 0 = false
    · exact ⟨0, h⟩
    · refine ⟨_, (hs (0, 0)).trans ?_⟩
      change (!s 0) = false
      rw [Bool.not_eq_false] at h
      rw [h]; rfl
  have hcol : ∀ i, s (chainVertex hL (y 0) i) = chainColour i := fun i ↦ by
    have h1 := colour_add_nat hs y i.val
    rw [hy, Bool.false_xor] at h1
    rw [chainColour, ← h1]
    exact congrArg s (funOne_ext rfl)
  have hsub := isSublattice_chain hL (y 0)
  have hchain : IsFreeModel o (fun g (_ : Fin 4) ↦ w a₀ g)
      (min (a₀ * fundamentalCasimir (Fin N)) M / 4) (2 * M) chainColour a₀
      (fundamentalCasimir (Fin N)) ev (Fin N) T chainFive
      (min (a₀ * fundamentalCasimir (Fin N)) M / 4) :=
    { vacuum := fun g _ ↦ hmod.free.vacuum g (0, 0)
      pos := hmod.free.pos
      le_electric := fun g _ ↦ hmod.free.le_electric g (0, 0)
      add_eq := fun _ ↦ hmod.free.add_eq (0, 0)
      casimir := hmod.free.casimir
      flux_pos := hmod.free.flux_pos
      coupling_pos := hmod.free.coupling_pos
      le_mass := hmod.free.le_mass
      le_idle := hmod.free.le_idle
      bipartite := by decide }
  have hΛ := eq_of_ends_torus (s := s) (d := 1) (by omega : 3 ≤ L)
  have h1 : κ₁ = K a₀ M τ := by
    simp only [K]
    rw [dite_eq_left hchain,
      hmod.filling.oneFilled_eq hΛ (x := chainVertex hL (y 0) 2) (by rw [hcol]; rfl)]
    exact fillingEnergy_oneFilled_sub_map r hmod.free hchain hU hUl hb hmod.commute hsub hcol
      (fun _ _ ↦ rfl) hΛ Fin.valEmbedding (fun e ↦ by
        have hτ0 : 0 ≤ τ := by rw [← ht (0, 0)]; exact norm_nonneg _
        rw [ht, Complex.norm_real, Real.norm_of_nonneg hτ0]) hz₀ hN0 hζN hζ1
      (mem_range_chainLink hL (y 0))
  exact ⟨s, h1 ▸ hmod⟩

/-! ### The onset as a number -/

section Onset

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hN : 3 ≤ N) (hT : IsColourBasis T)
  (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]

include hN hT in
/-- The model exists on all rings with one function `K`. -/
theorem exists_onsetFunction : ∃ (K : ℝ → ℝ → ℝ → ℝ) (κ : Type)
    (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
    (w : ℝ → Bool → κ → ℝ), IsQuarkLinkBasis μ T b ev o ∧ IsOnsetFunction T b ev o w K := by
  obtain ⟨κ, b, ev, o, hq⟩ := exists_quarkModel_specialUnitary hN μ hT
  obtain ⟨w, K, h⟩ := hq.exists_onset hN
  exact ⟨K, κ, b, ev, o, w, hq, h⟩

/-- **The onset `μ_c = M + κ₁ / N` of quark matter on a ring**, as a function of `a₀`, `M` and the
modulus `τ` of the hopping amplitudes. It is defined for all values and has its meaning for
`τ ≤ min(a₀ C_F, M) / (1600 K)`, `K` the constant of the couplings. The number `κ₁` is the energy of
one full vertex in the orders two to four of the hopping, the same on all rings with at least five
sites. -/
def quarkOnset (a₀ M τ : ℝ) : ℝ :=
  M + Classical.choose (exists_onsetFunction hN hT μ) a₀ M τ / N

/-- The model that belongs to the onset. -/
theorem exists_quarkOnset_eq : ∃ (κ : Type)
    (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
    (w : ℝ → Bool → κ → ℝ) (K : ℝ → ℝ → ℝ → ℝ), IsQuarkLinkBasis μ T b ev o ∧
      IsOnsetFunction T b ev o w K ∧
      ∀ a₀ M τ, quarkOnset hN hT μ a₀ M τ = M + K a₀ M τ / N := by
  obtain ⟨κ, b, ev, o, w, hq, h⟩ := Classical.choose_spec (exists_onsetFunction hN hT μ)
  exact ⟨κ, b, ev, o, w, _, hq, h, fun _ _ _ ↦ rfl⟩

/-- **The onset to the second order**, up to an error of the fourth order. -/
theorem abs_quarkOnset_sub_le {a₀ M τ : ℝ} (ha₀ : 0 < a₀) (hM : 0 < M) (hτ : 0 < τ)
    (hle : τ ≤ 1 / (1600 * couplingConstant N 1 4) *
      min (a₀ * fundamentalCasimir (Fin N)) M) :
    |quarkOnset hN hT μ a₀ M τ -
        (M + 2 * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
      384 * 10 ^ 5 * couplingConstant N 1 4 ^ 4 * τ ^ 4 /
        min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, w, K, -, h, heq⟩ := exists_quarkOnset_eq hN hT μ
  obtain ⟨m, hm⟩ := exists_isStaggeredMass (L := 6) (d := 1) (by decide) hM.le
  obtain ⟨r, hr⟩ := exists_injective_nat (Fin 1 → ZMod 6)
  obtain ⟨s, hmod⟩ := h (L := 6) (by norm_num) ⟨r, hr⟩ (β := 0) (t := fun _ ↦ (τ : ℂ)) ha₀ hM hτ hm
    (fun _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]) le_rfl hle
  rw [heq]
  simpa using hmod.abs_onset_sub_le (by omega) ha₀ hM

end Onset

end YangMills

end LGT

end
