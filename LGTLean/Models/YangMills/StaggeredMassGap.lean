/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Models.PureFlux.Defs
import LGTLean.Models.YangMills.DynamicalMatter
import LGTLean.Realization.FermionFockInner
import LGTLean.Realization.FermionNumber
import LGTLean.Realization.SpecialUnitaryGap
import LGTLean.Realization.StaggeredFermion

/-!
# The mass gap at strong coupling with staggered fermions

Fermions in a unitary representation `D` of dimension `n` of a compact gauge group, one site
`Λ(ℂⁿ)` at every vertex of a lattice, with an on-site energy `m_v ψ†_v ψ_v` whose sign may depend on
the vertex, hopping terms along the links and the untruncated Kogut–Susskind Hamiltonian of the
links (`LGT.YangMills.massiveCouplings`). At a vertex with `m_v > 0` the lowest state is empty, at
one with `m_v < 0` it is filled, and the gap of the vertex is `|m_v|`
(`LGT.FermionFock.isGappedSite_massiveMatter`). The gauge action on a filled state is multiplied by
the inverse determinant, so that the lowest states are gauge invariant for every representation, as
in arXiv:1409.3085v2, Proposition 1 (lines 165–175); for `SU(N)` this changes nothing
(`LGT.FermionFock.massiveMatter_eq_matter`).

* `LGT.YangMills.massGap_massiveFermions` — a unique gauge-invariant ground state and a gap on every
  finite lattice of bounded degree, if the couplings are small in comparison with the link gap and
  the masses, by a factor that depends on the degree and the dimension of the representation, but
  not on the size of the lattice.
* `LGT.YangMills.massGap_staggered_hypercubicTorus`,
  `LGT.YangMills.massGap_staggered_specialUnitary` — the hypercubic torus of any dimension and
  size, and `SU(N)`, with explicit numbers.

The lattice is finite and its spacing is fixed. Nothing is claimed about the continuum theory, in
which the condition on the couplings fails.
-/

open Matrix ManyBody MeasureTheory Finset
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

namespace LGT

/-- Counting in a disjoint union. -/
theorem card_filter_sumType {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] : #{i | p i} = #{a | p (.inl a)} + #{b | p (.inr b)} := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]

namespace FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] (D : G →* Matrix n n ℂ)

/-! ### A vertex with a mass of either sign -/

/-- **A fermion site with a mass `m`**: for `m < 0` the filled state has the lowest energy, and the
gauge action contains the inverse of its determinant, as on the odd sublattice of staggered
fermions. -/
def massiveMatter (m : ℝ) : Matter D (Module.End ℂ (Fock n)) :=
  staggeredMatter D (if m < 0 then 1 else 0)

variable (n) in
/-- The lowest state of a site with a mass `m`: empty for `m ≥ 0` and filled for `m < 0`. -/
def massiveVacuum (m : ℝ) : Finset n :=
  if m < 0 then univ else ∅

/-- If the determinants are `1`, as for `SU(N)`, the gauge action does not depend on the sign of the
mass. -/
theorem massiveMatter_eq_matter (hD : ∀ g, (D g).det = 1) (m : ℝ) :
    massiveMatter D m = matter D := by
  have h : (detChar D)⁻¹ ^ (if m < 0 then 1 else 0) = 1 := by
    refine MonoidHom.ext fun g ↦ Units.ext ?_
    rw [MonoidHom.pow_apply, MonoidHom.inv_apply, ← map_inv, Units.val_pow_eq_pow_val, coe_detChar,
      hD, one_pow]
    rfl
  rw [massiveMatter, staggeredMatter, h]
  have h1 : ((matter D).twist 1).charge = (matter D).charge := by
    refine MonoidHom.ext fun g ↦ Units.ext ?_
    change algebraMap ℂ _ ((1 : ℂˣ) : ℂ) * ((matter D).charge g : Module.End ℂ (Fock n)) = _
    rw [Units.val_one, map_one, one_mul]
  have h2 : ∀ {m m' : Matter D (Module.End ℂ (Fock n))}, m.charge = m'.charge → m.ψ = m'.ψ →
      m.ψdag = m'.ψdag → m = m' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl rfl
    rfl
  exact h2 h1 rfl rfl

/-- A fermion site with a mass of any value is a site of canonical fermions with the energies
`m |s|` of the occupation basis. -/
theorem isFermionSite_massiveMatter (m : ℝ) :
    (massiveMatter D m).IsFermionSite (basis n) parity ((m : ℂ) • oneBody 1)
      fun s ↦ m * s.card where
  isAdjoint a u v := inner_c a u v
  isAdjoint_string := by
    refine isAdjoint_of_eigenbasis (ev := fun s ↦ (-1) ^ s.card) _ fun s ↦ ?_
    push_cast
    exact involute_basis s
  string :=
    { mul_self := parity_mul_self
      mem_invariants := Matter.mem_twist_invariants _ _ (parity_mem_invariants D)
      anticomm_ψ := (isJWString_parity D).anticomm_ψ
      anticomm_ψdag := (isJWString_parity D).anticomm_ψdag }
  car :=
    { ψ_ψ := (isCAR D).ψ_ψ
      ψdag_ψdag := (isCAR D).ψdag_ψdag
      ψ_ψdag := (isCAR D).ψ_ψdag }
  energy_apply s := by
    have h : (oneBody 1 : Module.End ℂ (Fock n)) = totalNumber n := by
      rw [oneBody_apply, totalNumber]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [Matrix.one_apply_ne hb.symm, zero_smul])
        fun h ↦ absurd (Finset.mem_univ a) h, Matrix.one_apply_eq, one_smul]
      rfl
    rw [LinearMap.smul_apply, h, totalNumber_basis, smul_smul]
    push_cast
    rfl

/-- The lowest state of a site with a mass is gauge invariant. -/
theorem massiveMatter_charge_vacuum (m : ℝ) (g : G) :
    ((massiveMatter D m).charge g : Module.End ℂ (Fock n)) (basis n (massiveVacuum n m)) =
      basis n (massiveVacuum n m) := by
  rcases lt_or_ge m 0 with h | h
  · rw [massiveVacuum, ite_eq_left h, massiveMatter, staggeredMatter_charge_basis_univ,
      ite_eq_left h, pow_one, ← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.det_one, one_smul]
  · rw [massiveVacuum, ite_eq_right h.not_gt, massiveMatter, basis_empty,
      staggeredMatter_charge_one, ite_eq_right h.not_gt, pow_zero, one_smul]

/-- **A fermion site with a mass has the gap `|m|`** above its empty or filled lowest state, which
is gauge invariant. -/
theorem isGappedSite_massiveMatter {m Δ : ℝ} (hΔ : 0 < Δ) (hm : Δ ≤ |m|) :
    (massiveMatter D m).IsGappedSite (basis n) parity ((m : ℂ) • oneBody 1) (massiveVacuum n m)
      (fun s ↦ (-1) ^ s.card) (fun s ↦ m * s.card) Δ where
  toIsFermionSite := isFermionSite_massiveMatter D m
  string_apply s := involute_basis s
  le_energy s hs := by
    rcases lt_or_ge m 0 with h | h
    · rw [massiveVacuum, ite_eq_left h] at hs ⊢
      rw [abs_of_neg h] at hm
      have h1 : s.card + 1 ≤ (univ : Finset n).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs)
      have h2 : (s.card : ℝ) + 1 ≤ ((univ : Finset n).card : ℝ) := by exact_mod_cast h1
      nlinarith
    · rw [massiveVacuum, ite_eq_right h.not_gt] at hs ⊢
      rw [abs_of_nonneg h] at hm
      have h1 : 1 ≤ s.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hs)
      have h2 : (1 : ℝ) ≤ s.card := by exact_mod_cast h1
      rw [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
      nlinarith
  charge_apply := massiveMatter_charge_vacuum D m

end FermionFock

namespace YangMills

open RepFunctions GaugeSystem FermionFock

/-! ### Fermions with a mass on every vertex and hopping terms along the links -/

section Model

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [DecidableEq E] (Λ : Lattice V E) {ι : Type*} [Fintype ι]
  [DecidableEq ι]
  {T : ι → lieAlgebra D} {P : Type*}

/-- **The couplings of fermions with the masses `m`**, on an arbitrary lattice: the electric
energies `a_e E_e²`, the masses `m_v ψ†_v ψ_v` of either sign, the terms `β_p Tr U_p + h.c.` of the
plaquettes, and the hopping terms `ε_e ψ†_x U_e ψ_y + h.c.` along every link `e` from `x` to `y`.
With `m_v = ± m` on the two sublattices of a bipartite lattice, and the staggered phases in `ε`
(`LGTLean/Examples/StaggeredPhases.lean`), these are staggered fermions. -/
def massiveCouplings (hT : IsColourBasis T) (a : E → ℝ) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (m : V → ℝ) (ε : E → ℂ) :
    (system Λ fun v ↦ massiveMatter D (m v)).KogutSusskind (P ⊕ P) (E ⊕ E) where
  electric e := (a e : ℂ) • casimir T
  electric_mem _ := Subalgebra.smul_mem _ (casimir_mem_invariants hT) _
  mass v := (m v : ℂ) • oneBody 1
  mass_mem _ := Subalgebra.smul_mem _
    (Matter.mem_twist_invariants _ _ (oneBody_one_mem_invariants D)) _
  plaquette := PureFlux.withReverse Λ plaq
  plaquetteCoupling := Sum.elim β fun p ↦ star (β p)
  hop := Sum.elim Λ.linkPath fun e ↦ ⟨Λ.dst e, Λ.src e, (Λ.linkPath e).2.2.reverse⟩
  hopCoupling := Sum.elim ε fun e ↦ star (ε e)

variable {Λ} {hT : IsColourBasis T} {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
  {m : V → ℝ} {ε : E → ℂ}

/-- The couplings are Hermitian. -/
theorem isHermitian_massiveCouplings : (massiveCouplings Λ hT a β plaq m ε).IsHermitian where
  exists_plaquette := by
    refine ⟨Equiv.sumComm P P, ?_⟩
    rintro (p | p)
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, (star_star _).symm⟩
      change plaq p = ⟨(plaq p).1, (plaq p).2.reverse.reverse⟩
      rw [Lattice.Path.reverse_reverse]
  exists_hop := by
    refine ⟨Equiv.sumComm E E, ?_⟩
    rintro (e | e)
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, (star_star _).symm⟩
      change Λ.linkPath e = ⟨_, _, (Λ.linkPath e).2.2.reverse.reverse⟩
      rw [Lattice.Path.reverse_reverse]

variable [Fintype V] [Fintype E] [Fintype P]

omit [Fintype V] in
/-- **The couplings are small on a lattice of bounded degree.** Let every plaquette have at most
four links and every link lie in at most `q` plaquettes, and let at most `z` links meet at a vertex.
With `q + 1 ≤ z`, `n |β_p| ≤ v` and `n |ε_e| ≤ v` the condition is `80 e z v ≤ Δ`. -/
theorem isWeak_massiveCouplings {Δ v : ℝ} {q z : ℕ} (hΔ : 0 < Δ) (hv : 0 ≤ v)
    (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v) (hε : ∀ e, Fintype.card n * ‖ε e‖ ≤ v)
    (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z) (hqz : q + 1 ≤ z)
    (hweak : 80 * Real.exp 1 * z * v ≤ Δ) :
    (massiveCouplings Λ hT a β plaq m ε).IsWeak Δ v 4 (2 * z) where
  gap_pos := hΔ
  nonneg := hv
  plaquette_le := by
    rintro (p | p)
    · exact hβ p
    · simpa [massiveCouplings] using hβ p
  hop_le := by
    rintro (e | e)
    · exact hε e
    · simpa [massiveCouplings] using hε e
  one_le := by norm_num
  card_support_le := by
    have h1 : ∀ {x y : V} (p : Λ.Path x y), p.length = 1 →
        (({x, y} : Finset V).disjSum p.links).card ≤ 4 := fun {x y} p hp ↦ by
      rw [Finset.card_disjSum]
      have h2 := p.card_links_le_length
      have h3 := Finset.card_le_two (a := x) (b := y)
      omega
    rintro ((p | p) | (e | e))
    · exact (Finset.card_disjSum _ _).trans_le
        ((zero_add _).trans_le ((plaq p).2.card_links_le_length.trans (hlen p)))
    · refine (Finset.card_disjSum _ _).trans_le ((zero_add _).trans_le ?_)
      change (plaq p).2.reverse.links.card ≤ 4
      rw [Lattice.Path.links_reverse]
      exact (plaq p).2.card_links_le_length.trans (hlen p)
    · exact h1 (Λ.linkPath e).2.2 rfl
    · exact h1 (Λ.linkPath e).2.2.reverse (Lattice.Path.length_reverse _)
  card_terms_le := by
    have hpl : ∀ (s : V ⊕ E) (p : P), s ∈ (∅ : Finset V).disjSum (plaq p).2.reverse.links ↔
        s ∈ (∅ : Finset V).disjSum (plaq p).2.links := fun s p ↦ by
      rw [Lattice.Path.links_reverse]
    have hlk : ∀ (s : V ⊕ E) (e : E),
        s ∈ ({Λ.dst e, Λ.src e} : Finset V).disjSum (Λ.linkPath e).2.2.reverse.links ↔
          s ∈ ({Λ.src e, Λ.dst e} : Finset V).disjSum {e} := fun s e ↦ by
      rw [Lattice.Path.links_reverse, Finset.pair_comm]
      rfl
    intro s
    classical
    have key : #{i : (P ⊕ P) ⊕ (E ⊕ E) |
        s ∈ (massiveCouplings Λ hT a β plaq m ε).support (.inr (.inr i))} =
        2 * #{p | s ∈ (∅ : Finset V).disjSum (plaq p).2.links} +
          2 * #{e | s ∈ ({Λ.src e, Λ.dst e} : Finset V).disjSum {e}} := by
      rw [card_filter_sumType, card_filter_sumType, card_filter_sumType, two_mul, two_mul]
      refine congr_arg₂ _ (congr_arg₂ _ rfl ?_) (congr_arg₂ _ rfl ?_)
      · exact congrArg Finset.card (Finset.filter_congr fun p _ ↦ hpl s p)
      · exact congrArg Finset.card (Finset.filter_congr fun e _ ↦ hlk s e)
    refine (le_of_eq (by convert key)).trans ?_
    rcases s with x | e
    · have h1 : #{p : P | (Sum.inl x : V ⊕ E) ∈ (∅ : Finset V).disjSum (plaq p).2.links} = 0 := by
        simp
      have h2 : #{e | (Sum.inl x : V ⊕ E) ∈ ({Λ.src e, Λ.dst e} : Finset V).disjSum {e}} ≤ z := by
        simpa using hz x
      omega
    · have h1 : #{p : P | (Sum.inr e : V ⊕ E) ∈ (∅ : Finset V).disjSum (plaq p).2.links} ≤ q := by
        simpa using hq e
      have h2 : #{e' | (Sum.inr e : V ⊕ E) ∈ ({Λ.src e', Λ.dst e'} : Finset V).disjSum {e'}} ≤
          1 := by
        simp only [Finset.inr_mem_disjSum, Finset.mem_singleton]
        exact Finset.card_le_one.2 (by simp)
      omega
  weak := by
    have h4 : √(2 : ℝ) ^ 4 = 4 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h4]
    push_cast
    linarith

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT) (β plaq ε)

/-- The Hamiltonian of fermions with the masses `m`, on the algebraic states. -/
abbrev massiveHamiltonian (a : E → ℝ) (m : V → ℝ) :
    Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (massiveCouplings Λ hT a β plaq m ε).fermionicHamiltonian fun _ ↦ parity

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The Hamiltonian preserves the gauge-invariant states. -/
theorem massiveHamiltonian_mem_physical (a : E → ℝ) (m : V → ℝ) :
    ∀ ψ ∈ (system Λ fun x ↦ massiveMatter D (m x)).physical,
      massiveHamiltonian hT β plaq ε a m ψ ∈
        (system Λ fun x ↦ massiveMatter D (m x)).physical :=
  fermionicHamiltonian_mem_physical (massiveCouplings Λ hT a β plaq m ε) fun _ ↦
    Matter.mem_twist_invariants _ _ (parity_mem_invariants D)

include hU in
/-- **The mass gap at strong coupling with dynamical fermions on a lattice of bounded degree.** Let
the gauge group be compact, with a continuous unitary representation of dimension `n` whose electric
energy has the gap `c`, let `Δ ≤ a_e c` and `Δ ≤ |m_v|`, and let every plaquette have at most four
links, every link lie in at most `q` plaquettes and at most `z ≥ q + 1` links meet at a vertex. If
`n |β_p| ≤ v`, `n |ε_e| ≤ v` and

  `80 e z v ≤ Δ`,

the self-adjoint Hamiltonian, without truncation of the links, has a unique ground state, which is
gauge invariant, and a gap of at least `Δ - 16 e z v ≥ (4/5) Δ` above it, both on all states and on
the gauge-invariant ones. No constant depends on the size of the lattice. -/
theorem massGap_massiveFermions {c Δ v : ℝ} (hc : HasLinkGap T c) (hΔ : 0 < Δ)
    {a : E → ℝ} (ha : ∀ e, Δ ≤ a e * c) {m : V → ℝ} (hm : ∀ x, Δ ≤ |m x|) (hv : 0 ≤ v)
    (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v) (hε : ∀ e, Fintype.card n * ‖ε e‖ ≤ v) {q z : ℕ}
    (hlen : ∀ p, (plaq p).2.length ≤ 4) (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z) (hqz : q + 1 ≤ z)
    (hweak : 80 * Real.exp 1 * z * v ≤ Δ) :
    4 / 5 * Δ ≤ Δ - 16 * Real.exp 1 * z * v ∧
      HasGappedVacuum (fun _ : V ↦ basis n) μ hD
        (massiveHamiltonian_mem_physical (Λ := Λ) hT β plaq ε a m)
          (Δ - 16 * Real.exp 1 * z * v) := by
  have hK : IsWeaklyCoupled (massiveCouplings Λ hT a β plaq m ε) T (fun _ ↦ basis n)
      (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x)) (fun _ s ↦ (-1) ^ s.card)
      (fun x s ↦ m x * s.card) a c Δ v 4 (2 * z) :=
    { link_gap := hc
      electric_eq := fun _ ↦ rfl
      le_link := ha
      site := fun x ↦ isGappedSite_massiveMatter D hΔ (hm x)
      isHermitian := isHermitian_massiveCouplings
      isWeak := isWeak_massiveCouplings hΔ hv hβ hε hlen hq hz hqz hweak }
  have hδ : linkGap Δ v 4 (2 * z) = Δ - 16 * Real.exp 1 * z * v := by
    have h4 : √(2 : ℝ) ^ 4 = 4 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [linkGap, h4]
    push_cast
    ring
  have h := hK.hasGappedVacuum μ hD hU hT
  rw [hδ] at h
  exact ⟨by linarith, h⟩

end Model

/-! ### The hypercubic torus -/

section Hypercubic

variable {L d : ℕ}

/-- At most `2 d` links meet at a vertex of the hypercubic torus. -/
theorem card_filter_incident_hypercubicTorus_le [NeZero L] (x : Fin d → ZMod L) :
    #{e | x = (hypercubicTorus L d).src e ∨ x = (hypercubicTorus L d).dst e} ≤ 2 * d := by
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have key : ∀ s : Finset ((Fin d → ZMod L) × Fin d),
      Set.InjOn Prod.snd (s : Set ((Fin d → ZMod L) × Fin d)) → s.card ≤ d := fun s hs ↦ by
    simpa using Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) hs
  have h1 := key {e | x = (hypercubicTorus L d).src e} fun e he e' he' h ↦ by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    exact Prod.ext (he.symm.trans he') h
  have h2 := key {e | x = (hypercubicTorus L d).dst e} fun e he e' he' h ↦ by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    refine Prod.ext ?_ h
    have h3 := he.symm.trans he'
    change e.1 + Pi.single e.2 1 = e'.1 + Pi.single e'.2 1 at h3
    rw [show e.2 = e'.2 from h] at h3
    exact add_right_cancel h3
  omega

variable [NeZero L] [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)] {n : Type*} [Fintype n]
  [LinearOrder n] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The mass gap at strong coupling with staggered fermions on the hypercubic torus** of any
dimension `d ≥ 1` and any side `L ≥ 2`, for a compact gauge group with the link gap `c` and a
continuous unitary representation of dimension `N`: the Hamiltonian

  `(g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + h.c.) + Σ_x m_x ψ†_x ψ_x
    + Σ_e (ε_e ψ†_x U_e ψ_y + h.c.)`

with masses `|m_x| ≥ m₀` of arbitrary signs, such as `m_x = (-1)^x m₀`, and hopping amplitudes
`|ε_e| ≤ t`. If

  `160 e N d max(1/(2g²), t) ≤ min((g²/2) c, m₀)`,

it has a unique ground state, which is gauge invariant, and a gap of at least
`min((g²/2) c, m₀) - 32 e N d max(1/(2g²), t) ≥ (4/5) min((g²/2) c, m₀)`, for every `L`. The links
are not truncated. The lattice spacing is fixed; this is not a statement about the continuum
theory. -/
theorem massGap_staggered_hypercubicTorus {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
    {D : G →* Matrix n n ℂ} (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c) (hd : 1 ≤ d)
    {g2 m₀ t : ℝ} (hg : 0 < g2) (hm₀ : 0 < m₀) {m : (Fin d → ZMod L) → ℝ} (hm : ∀ x, m₀ ≤ |m x|)
    {ε : (Fin d → ZMod L) × Fin d → ℂ} (hε : ∀ e, ‖ε e‖ ≤ t)
    (hstrong : 160 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t ≤
      min (g2 / 2 * c) m₀) :
    4 / 5 * min (g2 / 2 * c) m₀ ≤ min (g2 / 2 * c) m₀ -
        32 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t ∧
      HasGappedVacuum (fun _ : Fin d → ZMod L ↦ basis n) μ hD
        (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT
          (fun _ ↦ -((1 / (2 * g2) : ℝ) : ℂ)) (hypercubicSquares L d) ε (fun _ ↦ g2 / 2) m)
        (min (g2 / 2 * c) m₀ -
          32 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t) := by
  have hv : 0 ≤ max (1 / (2 * g2)) t := le_max_of_le_left (by positivity)
  have hδ : min (g2 / 2 * c) m₀ - 32 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t =
      min (g2 / 2 * c) m₀ - 16 * Real.exp 1 * ((2 * d : ℕ) : ℝ) *
        (Fintype.card n * max (1 / (2 * g2)) t) := by
    push_cast
    ring
  have hΔ : 0 < min (g2 / 2 * c) m₀ := lt_min (by have := hc.pos; positivity) hm₀
  have hβ : ∀ _ : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2},
      Fintype.card n * ‖-((1 / (2 * g2) : ℝ) : ℂ)‖ ≤
        Fintype.card n * max (1 / (2 * g2)) t := fun _ ↦ by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact le_max_left _ _
  have hε' : ∀ e, Fintype.card n * ‖ε e‖ ≤ Fintype.card n * max (1 / (2 * g2)) t := fun e ↦ by
    have := (hε e).trans (le_max_right (1 / (2 * g2)) t)
    gcongr
  have hlen : ∀ p, (hypercubicSquares L d p).2.length ≤ 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  have hweak : 80 * Real.exp 1 * ((2 * d : ℕ) : ℝ) *
      (Fintype.card n * max (1 / (2 * g2)) t) ≤ min (g2 / 2 * c) m₀ := by
    push_cast
    linarith
  have hq : ∀ e, #{p | e ∈ (hypercubicSquares L d p).2.links} ≤ 2 * (d - 1) := fun e ↦ by
    convert card_filter_mem_links_hypercubicSquares_le e
  have hz : ∀ x, #{e | x = (hypercubicTorus L d).src e ∨ x = (hypercubicTorus L d).dst e} ≤
      2 * d := fun x ↦ by
    convert card_filter_incident_hypercubicTorus_le x
  rw [hδ]
  exact massGap_massiveFermions (Λ := hypercubicTorus L d) hT _ (hypercubicSquares L d) ε μ hD hU
    hc hΔ (fun _ ↦ min_le_left _ _) (fun x ↦ (min_le_right _ _).trans (hm x))
    (mul_nonneg (Nat.cast_nonneg _) hv) hβ hε' hlen hq hz (by omega) hweak

/-- **`SU(N)` with staggered fermions at strong coupling** on the hypercubic torus, `N ≥ 2`, in the
defining representation: the statement of `LGT.YangMills.massGap_staggered_hypercubicTorus` with the
link gap `c = (N² - 1)/(2N)`. As the determinants are `1`, the gauge action on the fermions is the
usual one at every vertex (`LGT.FermionFock.massiveMatter_eq_matter`).

For `SU(3)` in three dimensions the condition is
`1440 e max(1/(2g²), t) ≤ min((2/3) g², m₀)` with `1440 e ≈ 3914`, and the gap is at least
`(4/5) min((2/3) g², m₀)`: for `t ≤ 1/(2g²)` it holds if `g⁴ ≥ 2936` and `g² m₀ ≥ 1958`. -/
theorem massGap_staggered_specialUnitary [Nontrivial n]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T) (hd : 1 ≤ d)
    (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {g2 m₀ t : ℝ} (hg : 0 < g2) (hm₀ : 0 < m₀)
    {m : (Fin d → ZMod L) → ℝ} (hm : ∀ x, m₀ ≤ |m x|)
    {ε : (Fin d → ZMod L) × Fin d → ℂ} (hε : ∀ e, ‖ε e‖ ≤ t)
    (hstrong : 160 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t ≤
      min (g2 / 2 * fundamentalCasimir n) m₀) :
    4 / 5 * min (g2 / 2 * fundamentalCasimir n) m₀ ≤ min (g2 / 2 * fundamentalCasimir n) m₀ -
        32 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t ∧
      HasGappedVacuum (fun _ : Fin d → ZMod L ↦ basis n) μ continuous_specialUnitaryHom
        (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT
          (fun _ ↦ -((1 / (2 * g2) : ℝ) : ℂ)) (hypercubicSquares L d) ε (fun _ ↦ g2 / 2) m)
        (min (g2 / 2 * fundamentalCasimir n) m₀ -
          32 * Real.exp 1 * Fintype.card n * d * max (1 / (2 * g2)) t) :=
  massGap_staggered_hypercubicTorus μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT) hd hg hm₀ hm hε hstrong

end Hypercubic

end YangMills

end LGT

end
