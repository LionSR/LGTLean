/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermions
import LGTLean.Examples.SquareFermionNetwork
import LGTLean.Models.YangMills.FermionGauss
import LGTLean.States.PEPS.Fermionic.OccupiedState
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Projected entangled pair states for fermions coupled to a compact gauge group

The ground state with fermions at strong coupling is `Ψ = W Ω`, with the ground state `Ω` of the
dressed Hamiltonian and the sign `W` of the interlaced pairs of links
(`LGT.YangMills.IsLinkBasis.exists_dressed_groundState`). The dressed Hamiltonian has commuting
matter and close terms, so that the theorem for commuting matter applies to `Ω`.

* `LGT.YangMills.IsLinkBasis.exists_dressed_hasGaussPEPS`: `Ω` is within `3/(2 (L + 1))` of a
  gauge-invariant vector that is a multiple of a projected entangled pair state with bond dimensions
  at most `A (L + 1)^w`, **without a hypothesis on the gap**, for `43264 e N B < Δ₀`.
* `LGT.YangMills.MatterSites.HasGaussPEPS.fermionic`: **the sign `W` turns a gauge-invariant
  projected entangled pair state into a fermionic one**, with virtual fermions on the edges and even
  tensors. The parity of the virtual fermions of a link is that of the link, and `W` is the sign of
  their contraction, up to signs at the single vertices.
* `LGT.YangMills.IsLinkBasis.exists_groundState_hasFermionicPEPS`: so the ground state `Ψ` with
  fermions is within `3/(2 (L + 1))` of a gauge-invariant fermionic projected entangled pair state,
  with bond spaces of dimension at most `A (L + 1)^w`.

**What is not claimed.** The exponent `w` is very large. The network is gauge invariant as a vector;
its tensors are even, but they are not shown to be symmetric under a group action on the bonds. The
condition is one of strong coupling and heavy fermions, uniform in the size of the lattice, and
nothing is said about a continuum limit.

The definition of a fermionic projected entangled pair state is that of the library
(`LGT.FermionicPEPS`), after Zohar and Cirac, arXiv:1710.11013, and Zohar, Burrello, Wahl and Cirac,
arXiv:1507.08837, with the trivial group: even operators of the physical and the virtual fermions at
every vertex, applied to the vacuum, and a projection of the virtual fermions of every link on an
even pair state.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open LGT.PEPS LGT.FermionicPEPS TNLean.PEPS TNLean.PEPS.Approximation
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

namespace MatterSites

/-- **The dressed ground state is near a gauge-invariant projected entangled pair state.** For the
couplings and the fermions of `LGT.YangMills.IsLinkBasis.exists_dressed_groundState` there are
`C > 0`, `h₀`, `A` and `w` such that for every `L ≥ 1` and every order `r` of the vertices the
ground state with fermions on the gauge-invariant states is `W Ω`, unique up to a factor and with a
gap of at least `(12/13) Δ₀` there, and `Ω` is within `3/(2 (L + 1))` of a vector as in
`LGT.YangMills.MatterSites.HasGaussPEPS`. The constants do not depend on `L` or on the order. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_dressed_hasGaussPEPS {G : Type*} [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) {z : G} {s : κ → ℂ}
    (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 < Δ₀)
    (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 43264 * Real.exp 1 * Fintype.card n * B < Δ₀) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {cτ : Vertex L → ℂ}, 1 ≤ L →
      IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ → IsFermionic bm matter τ z cτ →
      ∀ r : Vertex L ↪ ℕ, ∃ (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
        IsGappedGroundStateOn (gaugeInvariantL2 b bm (squareLinks L) matter)
          (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
          (orderSignL2 b bm (squareLinks L) matter z r Ω) E₀ (12 / 13 * Δ₀) ∧
        (∀ Ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter,
          (∀ k, ((∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) : ℝ) : ℂ) * Ψ k + (∑ p, couplingTerm
            (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p) Ψ k =
              E₀ * Ψ k) → ∃ y : ℂ, Ψ = y • orderSignL2 b bm (squareLinks L) matter z r Ω) ∧
        (∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω) ∧
        (∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) ∧
        ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
            ↥(states (fun x : κ × m ↦ casimirHeight C (ev x.1)) (uniformHeight (L + 1 + h₀)))) ↪
            Fin (Fintype.card (states (fun x : κ × m ↦ casimirHeight C (ev x.1))
              (uniformHeight (L + 1 + h₀))) ^ 3),
          HasGaussPEPS b bm matter o μ₀ j A w (3 / (2 * (L + 1 : ℕ))) Ω := by
  obtain ⟨C₀, -, H₀⟩ := hb.exists_dressed_groundState hT hTh bm μ₀ hs ha₀ ha₁ hB hΔ₀ hc hM₁ hstrong
  obtain ⟨C, hC, hf, H⟩ := hb.exists_hasGaussPEPS_closeTerms hT hTh bm μ₀
  obtain ⟨h₀, A, w, hA, hw, H⟩ := H (MatterLattice.loopProducts (Fintype.card n)) 12 13 (R := 6)
    (by norm_num) ha₀ ha₁ hB hΔ₀.le hM₁ (Δ := 12 / 13 * Δ₀) (by positivity)
  refine ⟨C, h₀, A, w, hC, hA, hw, fun {L matter a β t M τ cτ} hL h hF r ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h5, -, h2, h3, h4, -⟩ := H₀ h hF r
  have hP : RaisesBy b (fun k ↦ casimirHeight C (ev k)) 0 (leftHom D z) :=
    raisesBy_zero_of_eigen hs
  exact ⟨Ω, E₀, h1, h5, h3, h4, H hL h (isCloseTerms_dress hF hf hP
    (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2)
    h.unitary r) h2 h3 h4⟩

/-! ### The fermionic network -/

/-- **A gauge-invariant fermionic projected entangled pair state near a state with fermions, with
other labels of the states of the vertices.** This is `LGT.YangMills.MatterSites.HasFermionicPEPS`,
in which the network has the physical modes `n₁` at a vertex, and the state of the vertex `v` with
the occupied modes `S` is the state of the network with the occupied modes `x_v(S)`: for every
configuration `l` of the gauge field

`Σ_S χ (l, S) |x(S)⟩ = y (state of the network T l)`,

where `|x(S)⟩` is the state in which the modes `x_v(S_v)` are created in the order `r` of the
vertices. The tensors of the network are even. For example `n₁` may have a mode that is always
occupied at some vertices. -/
def HasLabelledFermionicPEPS {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
    {D : G →* Matrix n' n' ℂ} {κ : Type*} {n : Type*} [Fintype n] [LinearOrder n] {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ} {n₁ : Type*} [Fintype n₁] [LinearOrder n₁]
    (x : Vertex L → Finset n → Finset n₁) (b : Module.Basis κ ℂ (Space D))
    (bm : Module.Basis (Finset n) ℂ Mm) (matter : Vertex L → Matter D (Module.End ℂ Mm)) (o : κ)
    (μ₀ : Finset n) (st : Finset (κ × Finset n)) (r : Vertex L ↪ ℕ) (Dmax ε : ℝ)
    (Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)) : Prop :=
  letI := rankOrder r
  letI := squareBondOrder L
  ∃ (χ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)) (y : ℂ) (N : ℕ)
    (T : (Link L → κ) → FermionicNetwork (squareBonds L) (fun _ ↦ n₁) (Fin N)),
    ‖χ‖ = 1 ∧ ‖Ψ - χ‖ ≤ ε ∧ χ ∈ gaugeInvariantL2 b bm (squareLinks L) matter ∧
    (∀ k s, idleValue o μ₀ s k ≠ 1 → χ k = 0) ∧ (∀ k, χ k ≠ 0 → ∀ s, k s ∈ st) ∧
    (2 : ℝ) ^ N ≤ Dmax ∧
    (∀ l l' v, (∀ e, (squareLinks L).src e = v → l e = l' e) → (T l).A v = (T l').A v) ∧
    (∀ l l', (T l).ω = (T l').ω) ∧
    ∀ l, ∑ S : Vertex L → Finset n,
      χ (joinConfig o μ₀ l S) • occupiedState (SquareBond L) (Fin N) (fun v ↦ x v (S v)) =
        y • (T l).projectedState 1

/-- **A gauge-invariant fermionic projected entangled pair state near a state with fermions.** The
states of a vertex are the sets of occupied modes `n`, and `Ψ` is a vector in the ordered product of
the states of the vertices, in the order `r`. There is a unit vector `χ` with states of a site in
the finite set `st` that

* is within `ε` of `Ψ`, is fixed by all gauge transformations, and has all idle factors in their
  idle states;
* for every configuration `l` of the gauge field is a multiple, with one factor `y`, of the state of
  a **fermionic** projected entangled pair state `T l` on the `(L + 1) × (L + 1)` square of
  vertices, with virtual fermions on its edges and an even tensor at each vertex
  (`LGT.FermionicPEPS.FermionicNetwork`): the coefficient `χ (l, S)` is that of the state in which
  the modes `S` are created in the order `r` of the vertices (`LGT.FermionicPEPS.occupiedState`).

The tensor of a vertex depends on the states of its outgoing links only, so that a link is a
physical index of the vertex where it begins, and the pairing of the virtual modes does not depend
on `l`. The Fock space of the `N` virtual modes at an end of a link, the bond space, has the
dimension `2^N ≤ Dmax`. -/
def HasFermionicPEPS {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
    {D : G →* Matrix n' n' ℂ} {κ : Type*} {n : Type*} [Fintype n] [LinearOrder n] {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ} (b : Module.Basis κ ℂ (Space D))
    (bm : Module.Basis (Finset n) ℂ Mm) (matter : Vertex L → Matter D (Module.End ℂ Mm)) (o : κ)
    (μ₀ : Finset n) (st : Finset (κ × Finset n)) (r : Vertex L ↪ ℕ) (Dmax ε : ℝ)
    (Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)) : Prop :=
  HasLabelledFermionicPEPS (fun _ S ↦ S) b bm matter o μ₀ st r Dmax ε Ψ

section Transform

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
    {D : G →* Matrix n' n' ℂ} {κ : Type*} {n : Type*} [Fintype n] [LinearOrder n] {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ} {b : Module.Basis κ ℂ (Space D)}
    {bm : Module.Basis (Finset n) ℂ Mm} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {o : κ}
    {μ₀ : Finset n} {z : G} {s : κ → ℂ} {τ : Vertex L → Module.End ℂ Mm}
    {c : Vertex L → ℂ}

/-- **The sign turns a gauge-invariant network into a fermionic one.** If `Ω` is near a
gauge-invariant projected entangled pair state, `W Ω` is near a gauge-invariant fermionic projected
entangled pair state, within the same distance, with bond spaces of at most four times the
dimension. The states of a vertex are labelled by the occupied modes `x_v(S)` of the network in such
a way that `z` acts on them as `(-1)^{|x_v(S)|}`. -/
theorem HasGaussPEPS.labelledFermionic {n₁ : Type*} [Fintype n₁] [LinearOrder n₁]
    {x : Vertex L → Finset n → Finset n₁} (hx : ∀ v, Function.Injective (x v))
    {st : Finset (κ × Finset n)} {A w ε : ℝ}
    {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} (hL : 1 ≤ L)
    (H : ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} → ↥st) ↪
      Fin (Fintype.card ↥st ^ 3), HasGaussPEPS b bm matter o μ₀ j A w ε Ω)
    (h : IsFermionic bm matter τ z c) (hs : ∀ k, leftHom D z (b k) = s k • b k)
    (hq : ∀ v S, τ v (bm S) = (c v * (-1) ^ (x v S).card) • bm S)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r : Vertex L ↪ ℕ) :
    HasLabelledFermionicPEPS x b bm matter o μ₀ st r (4 * (A * ((L + 1 : ℕ) : ℝ) ^ w)) ε
      (orderSignL2 b bm (squareLinks L) matter z r Ω) := by
  classical
  have hj : ∀ v : SquareLatticeVertex (L + 1) (L + 1),
      Nonempty (({e : Link L ⊕ Vertex L // siteVertex e = v} → ↥st) ↪
        Fin (Fintype.card ↥st ^ 3)) := fun v ↦ by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    have h1 : 0 < Fintype.card {e : Link L ⊕ Vertex L // siteVertex e = v} :=
      Fintype.card_pos_iff.2 ⟨⟨.inr v, rfl⟩⟩
    rcases Nat.eq_zero_or_pos (Fintype.card ↥st) with h2 | h2
    · rw [h2, zero_pow h1.ne']
      exact Nat.zero_le _
    · exact Nat.pow_le_pow_right h2 (card_siteVertex_le v)
  obtain ⟨χ, P, y, h1, h2, h3, h4, h5, h6, h7⟩ := H fun v ↦ (hj v).some
  set Q := A * ((L + 1 : ℕ) : ℝ) ^ w with hQ
  -- the number of virtual modes
  have e₀ : SquareBond L := linkBond L ((⟨0, hL⟩, ⟨0, hL⟩), 0)
  have hQ1 : 1 ≤ ⌊Q⌋₊ := Nat.one_le_iff_ne_zero.2 (Nat.pos_of_ne_zero (by
    intro h0
    have h8 := (Nat.floor_eq_zero.1 h0)
    have h9 : (1 : ℝ) ≤ P.bondDim e₀ := by exact_mod_cast h5 e₀
    linarith [h6 e₀])).ne'
  set N := Nat.log 2 ⌊Q⌋₊ + 1 with hN
  have hN1 : ∀ e, P.bondDim e ≤ 2 ^ N := fun e ↦
    (Nat.le_floor (h6 e)).trans (Nat.lt_pow_succ_log_self one_lt_two _).le
  have hN2 : (2 : ℝ) ^ (N + 1) ≤ 4 * Q := by
    have h8 : (2 : ℝ) ^ Nat.log 2 ⌊Q⌋₊ ≤ ⌊Q⌋₊ := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.1 hQ1)
    have h9 : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le (by
      by_contra h10
      rw [Nat.floor_of_nonpos (not_le.1 h10).le] at hQ1
      omega)
    rw [hN, pow_succ, pow_succ]
    linarith
  -- the parities of the links
  have hsq : ∀ k, s k * s k = 1 := parity_mul_self h.mul_self hs
  let p : κ → ZMod 2 := fun k ↦ if s k = 1 then 0 else 1
  have hp : ∀ k, paritySign (p k) = s k := fun k ↦ by
    rcases mul_self_eq_one_iff.1 (hsq k) with h8 | h8
    · simp [p, h8]
    · have h9 : s k ≠ 1 := by rw [h8]; norm_num
      simp only [p, ite_eq_right h9, paritySign_one, h8]
  set φ := boxIncl (boxConfig fun _ : Link L ⊕ Vertex L ↦ st) χ with hφ
  have hcast : ∀ S : Finset n₁, paritySign (S.card : ZMod 2) = (-1) ^ S.card := fun S ↦
    FermionFock.paritySign_natCast _
  have hG : ∀ l S, φ (joinConfig o μ₀ l S) ≠ 0 →
      ∀ v, ((x v (S v)).card : ZMod 2) = ∑ e ∈ (squareLinks L).crossing {v}, p (l e) := by
    intro l S hk v
    have h8 := h.mul_prod_crossing_eq_one hs hq hl hr hM h7 hk v
    change c v * (c v * (-1) ^ (x v (S v)).card) *
      ∏ e ∈ (squareLinks L).crossing {v}, s (l e) = 1 at h8
    rw [← mul_assoc, h.sign_mul_self, one_mul, ← hcast,
      Finset.prod_congr rfl fun e _ ↦ (hp (l e)).symm, ← paritySign_sum,
      ← paritySign_add] at h8
    generalize (((x v (S v)).card : ℕ) : ZMod 2) = m₁ at h8 ⊢
    generalize ∑ e ∈ (squareLinks L).crossing {v}, p (l e) = m₂ at h8 ⊢
    rcases Hypercube.zmod_two_eq_zero_or_one m₁ with rfl | rfl <;> rcases
      Hypercube.zmod_two_eq_zero_or_one m₂ with rfl | rfl
    · rfl
    · norm_num at h8
    · norm_num at h8
    · rfl
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_fermionicNetwork hx h4 hN1 p hG r
  let _ := rankOrder r
  let _ := squareBondOrder L
  have hiso := signL2_isometry (bm := bm) (Λ := squareLinks L) (matter := matter) h.mul_self hs hl
  have hnorm : ∀ ψ, ‖orderSignL2 b bm (squareLinks L) matter z r ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
    exact congrArg (fun x : ℂ ↦ √(RCLike.re x)) (hiso ψ ψ)
  have hval : ∀ ψ k, orderSignL2 b bm (squareLinks L) matter z r ψ k =
      configSign (squareLinks L) s k * ψ k :=
    signL2_apply h.mul_self hs hl
  refine ⟨orderSignL2 b bm (squareLinks L) matter z r φ, y, N + 1, T, ?_, ?_, ?_,
    fun k s' hk ↦ ?_, fun k hk ↦ ?_, hN2, hT1, hT2, fun l ↦ ?_⟩
  · rw [hnorm, hφ, LinearIsometry.norm_map, h1]
  · rw [← map_sub, hnorm]
    exact h2
  · exact orderSignL2_mem_gaugeInvariantL2 h hl hr hM r h7
  · rw [hval]
    by_contra h8
    obtain ⟨k', rfl⟩ : k ∈ Set.range (boxConfig fun _ : Link L ⊕ Vertex L ↦ st) := by
      by_contra h9
      exact h8 (by rw [hφ, boxIncl_apply_of_notMem _ _ h9, mul_zero])
    have h9 : χ k' ≠ 0 := fun h9 ↦ h8 (by rw [hφ, boxIncl_apply_self, h9, mul_zero])
    exact hk (h3 k' h9 s')
  · rw [hval] at hk
    by_contra h8
    exact hk (by rw [hφ, boxIncl_apply_of_notMem _ _ (mt mem_range_boxConfig.1 h8), mul_zero])
  · rw [hT3 l]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hval]
    simp only [configSign, joinConfig, Sum.elim_inl, hp]
    rfl

/-- The sign turns a gauge-invariant network into a fermionic one
(`LGT.YangMills.MatterSites.HasGaussPEPS.labelledFermionic`) with the physical modes of the
vertices, if `z` acts on their states as `(-1)^{|S|}`. -/
theorem HasGaussPEPS.fermionic {st : Finset (κ × Finset n)} {A w ε : ℝ}
    {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} (hL : 1 ≤ L)
    (H : ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} → ↥st) ↪
      Fin (Fintype.card ↥st ^ 3), HasGaussPEPS b bm matter o μ₀ j A w ε Ω)
    (h : IsFermionic bm matter τ z c) (hs : ∀ k, leftHom D z (b k) = s k • b k)
    (hq : ∀ v S, τ v (bm S) = (c v * (-1) ^ S.card) • bm S)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r : Vertex L ↪ ℕ) :
    HasFermionicPEPS b bm matter o μ₀ st r (4 * (A * ((L + 1 : ℕ) : ℝ) ^ w)) ε
      (orderSignL2 b bm (squareLinks L) matter z r Ω) :=
  HasGaussPEPS.labelledFermionic (x := fun _ S ↦ S) (fun _ _ _ h ↦ h) hL H h hs hq hl hr hM r

end Transform

/-- **The ground state with fermions at strong coupling is near a gauge-invariant fermionic
projected entangled pair state.** For the couplings and the fermions of
`LGT.YangMills.IsLinkBasis.exists_dressed_groundState`, with the states of a vertex labelled by the
occupied modes `S` in such a way that `z` acts on them as `(-1)^{|S|}`, there are `C > 0`, `h₀`, `A`
and `w` such that for every `L ≥ 1` and every order `r` of the vertices there is a vector `Ψ` that

* is a normalized ground state of the Hamiltonian with fermions on the gauge-invariant states, with
  a gap of at least `(12/13) Δ₀` there, unique up to a factor;
* is within `3/(2 (L + 1))` of a vector as in `LGT.YangMills.MatterSites.HasFermionicPEPS`, on the
  states of the links with `E² ≤ C ⌈log (L + 1 + h₀)⌉²`, with bond spaces of dimension at most
  `A (L + 1)^w`.

The constants do not depend on `L`, on the order or on the couplings within the bounds. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_groundState_hasFermionicPEPS {G : Type*} [Group G]
    {n' : Type*} [Fintype n'] [DecidableEq n'] {D : G →* Matrix n' n' ℂ} {κ n : Type*} [Fintype n]
    [LinearOrder n] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n' ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis (Finset n) ℂ Mm) (μ₀ : Finset n) {z : G}
    {s : κ → ℂ} (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 < Δ₀)
    (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 43264 * Real.exp 1 * Fintype.card n' * B < Δ₀) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → Finset n → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {cτ : Vertex L → ℂ}, 1 ≤ L →
      IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ → IsFermionic bm matter τ z cτ →
      (∀ v S, τ v (bm S) = (cτ v * (-1) ^ S.card) • bm S) →
      ∀ r : Vertex L ↪ ℕ, ∃ (Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)) (E₀ : ℝ),
        IsGappedGroundStateOn (gaugeInvariantL2 b bm (squareLinks L) matter)
          (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
          Ψ E₀ (12 / 13 * Δ₀) ∧
        (∀ Φ ∈ gaugeInvariantL2 b bm (squareLinks L) matter,
          (∀ k, ((∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) : ℝ) : ℂ) * Φ k + (∑ p, couplingTerm
            (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p) Φ k =
              E₀ * Φ k) → ∃ y : ℂ, Φ = y • Ψ) ∧
        HasFermionicPEPS b bm matter o μ₀
          (states (fun x : κ × Finset n ↦ casimirHeight C (ev x.1)) (uniformHeight (L + 1 + h₀)))
          r (A * ((L + 1 : ℕ) : ℝ) ^ w) (3 / (2 * (L + 1 : ℕ))) Ψ := by
  obtain ⟨C, h₀, A, w, hC, hA, hw, H⟩ := hb.exists_dressed_hasGaussPEPS hT hTh bm μ₀ hs ha₀ ha₁ hB
    hΔ₀ hc hM₁ hstrong
  refine ⟨C, h₀, 4 * A, w, hC, by positivity, hw, fun {L matter a β t M τ cτ} hL h hF hq r ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, -, -, h3⟩ := H hL h hF r
  refine ⟨orderSignL2 b bm (squareLinks L) matter z r Ω, E₀, h1, h2, ?_⟩
  rw [mul_assoc]
  exact HasGaussPEPS.fermionic hL h3 hF hs hq (fun g ↦ (hb.isAdjoint_translations g).1)
    (fun g ↦ (hb.isAdjoint_translations g).2) h.unitary r

end MatterSites

end YangMills

end LGT

end
