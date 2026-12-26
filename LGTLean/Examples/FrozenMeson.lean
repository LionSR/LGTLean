/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonReference

/-!
# Confinement freezes long mesons on a chain

`SU(N)`, `N ≥ 2`, on an open chain with one species of heavy staggered quarks, without static
charges and without a cutoff of the electric field. A meson is a quark and a hole at the distance
`ℓ` with a string of flux between them. `LGT.YangMills.exists_frozen_meson_specialUnitary`: **for
`θ ≤ x₀ a C_F` there is a gauge-invariant state, close to the bare meson for local observables, in
which the quark, the hole and the string stay where they are up to times that are exponentially
long in `min (M / (a C_F), ℓ, a C_F / θ)`.**

The string does not break, since quarks cost the energy `M` each. The quarks do not move, although
they gain energy if they move inwards: every step changes the electric energy by at least `a C_F`,
and no local change takes this energy up. So the meson is neither the state of least energy nor a
local minimum of the energy. The length `ℓ` enters since a short meson can move as a whole.

In two and more space dimensions the statement is false for the bare straight meson: a quark can
move sideways without a change of the length of the string, see
`docs/conjectures/frozen_mesons.md`.

The bound is a lower bound of the time. A quench from the bare meson is not covered.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail LGT.UniformTrotter
  LGT.PatternGap
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {h : (Σ J, d J × d J) → ℕ} {o : Σ J, d J × d J}
  {A : ι} {L y₁ y₂ : ℕ} {f : Fin (L + 1) → Bool} {rk : Fin (L + 1) ↪ ℕ} {C : ι → ℝ}

theorem isChainInterval_hopSites (e : Fin L) : IsChainInterval (hopSites (chain L) e) := by
  have h1 : ∀ s ∈ hopSites (chain L) e, 2 * (e : ℕ) ≤ sitePosition s ∧
      sitePosition s ≤ 2 * e + 2 := fun s hs ↦ by
    rcases s with e' | v
    · obtain rfl := inl_mem_hopSites.1 hs
      simp only [sitePosition, Sum.elim_inl]
      omega
    · rcases inr_mem_hopSites.1 hs with h | h <;> subst h <;>
        simp only [sitePosition, Sum.elim_inr, Fin.val_castSucc, Fin.val_succ] <;> omega
  intro s hs u hu t h2 h3
  have h4 := h1 s hs
  have h5 := h1 u hu
  rcases t with e' | v
  · simp only [sitePosition, Sum.elim_inl] at h2 h3 h4 h5
    exact inl_mem_hopSites.2 (Fin.ext (by omega))
  · simp only [sitePosition, Sum.elim_inr] at h2 h3 h4 h5
    refine inr_mem_hopSites.2 ?_
    by_cases h6 : (v : ℕ) = e
    · exact .inl (Fin.ext h6)
    · exact .inr (Fin.ext (by change (v : ℕ) = e + 1; omega))

omit [Fintype n] [LinearOrder n] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- An interval with both ends of the meson has more sites than the string has links. -/
theorem length_le_card {X : Finset (Fin L ⊕ Fin (L + 1))} (hX : IsChainInterval X) (hyL : y₂ ≤ L)
    {v v' : Fin (L + 1)} (hv : (v : ℕ) = y₁) (hv' : (v' : ℕ) = y₂) (h1 : .inr v ∈ X)
    (h2 : .inr v' ∈ X) : y₂ - y₁ ≤ X.card := by
  rw [← Fintype.card_fin (y₂ - y₁), ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun k ↦ .inl ⟨y₁ + k, by omega⟩) (fun k _ ↦ ?_)
    fun k _ k' _ hkk ↦ ?_
  · refine hX _ h1 _ h2 _ ?_ ?_ <;> simp only [sitePosition, Sum.elim_inl, Sum.elim_inr] <;> omega
  · have h3 := congrArg Fin.val (Sum.inl_injective hkk)
    simp only at h3
    exact Fin.ext (by omega)

/-- The constant `2 e³ 2 N`: the strength of the hopping at a site is at most this number times the
largest amplitude. -/
def chainStrength (N : ℕ) : ℝ := (2 : ℕ) * Real.exp (3 : ℕ) * (2 * N)

/-! ### Probabilities -/

theorem abs_indicator_le {Z : Type*} (B : Set Z) (z : Z) : |B.indicator (1 : Z → ℝ) z| ≤ 1 := by
  by_cases h0 : z ∈ B
  · rw [Set.indicator_of_mem h0]; simp
  · rw [Set.indicator_of_notMem h0]; simp

theorem indicatorOp_apply_eq_zero {Z : Type*} {B : Set Z} {Ω : ℓ²(Z, ℂ)}
    (h : ∀ z, Ω z ≠ 0 → z ∉ B) : mulOp (B.indicator 1) 1 (abs_indicator_le B) Ω = 0 := by
  rw [mulOp_apply_eq_zero_iff]
  exact fun z hz ↦ by_contra fun h0 ↦ hz (Set.indicator_of_notMem (h z h0) _)

/-- The projection on the configurations in a set of sectors that depends on one site. -/
theorem indicatorOp_mem_numberNet (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hb : IsIrrepBasis R b) {u : Fin L ⊕ Fin (L + 1)}
    {B : Set (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n)}
    (hBS : ∀ z w, SameSector (quarkDefect f) z w → (z ∈ B ↔ w ∈ B))
    (hBu : ∀ z w : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n, z u = w u →
      (z ∈ B ↔ w ∈ B)) :
    mulOp (B.indicator 1) 1 (abs_indicator_le B) ∈ (numberNet b o (chain L) rk).region {u} := by
  have hcongr : ∀ z w : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n,
      (z ∈ B ↔ w ∈ B) → B.indicator (fun _ ↦ (1 : ℝ)) z = B.indicator (fun _ ↦ 1) w :=
    fun z w h ↦ by
      by_cases h0 : z ∈ B
      · rw [Set.indicator_of_mem h0, Set.indicator_of_mem (h.1 h0)]
      · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem fun h1 ↦ h0 (h.2 h1)]
  exact mulOp_mem_numberNet hU hl hr hb (f := f) _ (fun z w h ↦ hcongr z w (hBS z w h))
    fun z w hzw ↦ hcongr z w (hBu z w (hzw u (Finset.mem_singleton_self u)))

variable (b) in
/-- **A frozen meson** on the chain, with a quark at each of the vertices `y₁ < y₂` and flux in the
representation `A` between them. The state `Φ` is normalized, gauge invariant and in the domain of
the energy, and its idle factors are in their idle states. With `ℓ = y₂ - y₁`,
`X = e^{-c min(M / (a C(A)), ℓ, a C(A) / θ)}` and a speed `w`, for all times `s ≥ 0`

* the mean of a gauge-invariant even operator `B` on a set `Y` of links and vertices that conserves
  the number of the fermions changes by at most `K (|Y| + 1)² θ s (1 + w s) X ‖B‖`, and at the time
  zero it differs by at most `K (θ / (a C(A))) |Y| ‖B‖` from the mean in the bare meson `Ω`;
* the probability that a vertex has another number of quarks than in the bare meson, that is one at
  `y₁` and `y₂` and none elsewhere, is at most `K (θ / (a C(A)) + θ s (1 + w s) X)`;
* so is the probability that a link has another representation than in the bare meson. -/
structure IsFrozenMeson (C : ι → ℝ) (o : Σ J, d J × d J) (A : ι) (f : Fin (L + 1) → Bool)
    (rk : Fin (L + 1) ↪ ℕ) (y₁ y₂ : ℕ) (a M θ w c K : ℝ)
    {Hint : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)} (hHs : IsSelfAdjoint Hint)
    (Φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)) : Prop where
  norm_eq_one : ‖Φ‖ = 1
  domain : ∃ φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n),
    ∀ z, φ z = bareEnergy C f a M z * Φ z
  idle : ∀ z, Φ z ≠ 0 → ∀ u, z ∈ idleSet o (∅ : Finset n) u
  invariant : ∀ g, gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) g Φ = Φ
  near : ∃ Ω, ‖Ω‖ = 1 ∧ (∀ g, gaugeL2 b (FermionFock.basis n) (chain L)
      (fun _ ↦ FermionFock.matter D) g Ω = Ω) ∧
    (∀ z, Ω z ≠ 0 → IsMesonOn o A y₁ y₂ f Finset.univ z) ∧
    ∀ Y, ∀ B ∈ (numberNet b o (chain L) rk).region Y,
      ‖⟪Φ, B Φ⟫_ℂ - ⟪Ω, B Ω⟫_ℂ‖ ≤ K * (θ / (a * C A)) * Y.card * ‖B‖
  dynamics : ∀ Y, ∀ B ∈ (numberNet b o (chain L) rk).region Y, ∀ s : ℝ, 0 ≤ s →
    ‖⟪Φ, heisenberg (bareEnergy C f a M) hHs s B Φ⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤
      K * (Y.card + 1) ^ 2 * (θ * s) * (1 + w * s) *
        Real.exp (-(c * min (min (M / (a * C A)) (y₂ - y₁ : ℕ)) (a * C A / θ))) * ‖B‖
  quarks : ∀ s : ℝ, 0 ≤ s → ∀ v : Fin (L + 1),
    ∑' z, {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n | quarkDefect f v (z (.inr v)).2 ≠
        if (v : ℕ) = y₁ ∨ (v : ℕ) = y₂ then 1 else 0}.indicator 1 z *
      ‖propagator (bareEnergy C f a M) hHs s Φ z‖ ^ 2 ≤
        K * (θ / (a * C A) + θ * s * (1 + w * s) *
          Real.exp (-(c * min (min (M / (a * C A)) (y₂ - y₁ : ℕ)) (a * C A / θ))))
  flux : ∀ s : ℝ, 0 ≤ s → ∀ e : Fin L,
    ∑' z, {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n |
        (z (.inl e)).1.1 ≠ refLabel A o.1 y₁ y₂ e}.indicator 1 z *
      ‖propagator (bareEnergy C f a M) hHs s Φ z‖ ^ 2 ≤
        K * (θ / (a * C A) + θ * s * (1 + w * s) *
          Real.exp (-(c * min (min (M / (a * C A)) (y₂ - y₁ : ℕ)) (a * C A / θ))))

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1)
  (hD : (mulVecRepresentation D).IsIrreducible)
  (hUl : IsUnitaryLink b h (linkU D) (linkUrev D))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1) (hy : y₁ < y₂) (hyL : y₂ ≤ L)
  (hA₁ : ∀ v : Fin (L + 1), (v : ℕ) = y₁ →
    Nonempty ((mulVecRepresentation (conjRep (quarkRep D (f v)))).Equiv
      (mulVecRepresentation (R.rep A))))
  (hA₂ : ∀ v : Fin (L + 1), (v : ℕ) = y₂ →
    Nonempty ((mulVecRepresentation (R.rep A)).Equiv (mulVecRepresentation (quarkRep D (f v)))))
  (hCo : C o.1 = 0) (hCA : 0 < C A) (hC : ∀ J, 0 ≤ C J)
include hl hr hU hdet hD hUl hb hO hy hyL hA₁ hA₂ hCo hCA hC

/-- The time of a frozen meson, with a speed that contains the unit of the energies. -/
private theorem exists_isFrozenMeson_aux [Nonempty n] {t : Fin L → ℂ} {a M θ : ℝ} (ha : 0 < a)
    (hM : 0 ≤ M) (hθ : 0 < θ) (ht : ∀ e, ‖t e‖ ≤ θ)
    (hθa : 2400 * chainStrength (Fintype.card n) * θ ≤ a * C A) (rk : Fin (L + 1) ↪ ℕ)
    {Hint : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
    (hHint : Hint = ∑ e, stringHop b t rk e) (hHs : IsSelfAdjoint Hint) :
    ∃ Φ, IsFrozenMeson b C o A f rk y₁ y₂ a M θ
      (filterSpeed 2 3 (2 * Fintype.card n * θ)) (1 / (4800 * chainStrength (Fintype.card n)))
      (16 * chainStrength (Fintype.card n) + 648 * chainStrength (Fintype.card n) * (2 * 4) *
        (1 + 4 * (2 : ℕ) * shellSum 1)) hHs Φ := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU
  have hM' := hF.unitary
  have hac : 0 < a * C A := mul_pos ha hCA
  set N := Fintype.card n with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  set k := chainStrength N with hk
  have hk1 : 1 ≤ k := by
    rw [hk, chainStrength]
    have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ (3 : ℕ))
    push_cast at this ⊢
    nlinarith
  have hk0 : 0 < k := by linarith
  have hS := shellSum_nonneg 1
  -- the reference
  obtain ⟨Ω, hΩ, hΩg, hΩm⟩ := exists_mesonVector hl hr hU hdet hD hb hO hy hyL hA₁ hA₂
  obtain ⟨E, E₀, hR⟩ := isGappedReference_meson (rk := rk) (M := M) hl hr hU hdet hD hb hO hy hyL
    hA₁ hA₂ hΩ hΩg hΩm hCo hCA hC ha
  -- the interaction
  let Ψ : (numberNet (n := n) b o (chain L) rk).Interaction (hopSites (chain L)) :=
    ⟨stringHop b t rk, fun e ↦ quarkTerm_mem_numberNet hU hl hr hUl (.inr e)⟩
  have hUn : Ψ.IsUniform 2 3 (2 * N * θ) :=
    { isSelfAdjoint_term := fun i ↦ hF.isSelfAdjoint hUl rk _
      bound_nonneg := by positivity
      norm_term_le := fun i ↦ hF.norm_fermionCoupling_le' hUl rk (fun p ↦ p.elim) ht _
      finite_setOf_mem := fun _ ↦ Set.toFinite _
      ncard_le := fun v ↦ by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
        exact card_filter_mem_hopSites_chain_le v
      card_le := fun i ↦ Finset.card_le_three }
  have hJ₁ : ((2 : ℕ) : ℝ) * Real.exp (3 : ℕ) * (2 * N * θ) = k * θ := by
    rw [hk, chainStrength]; ring
  obtain ⟨Φ, hΦ, hΦd, hΦW, hclose, hdyn⟩ := hR.exists_metastable hUn (by positivity)
    (by positivity) (by rw [hJ₁]; linarith) (isOnSite_numberNet hU hl hr hb (f := f))
    (Cn := IsChainInterval) isChainInterval_hopSites (fun _ _ h h' ↦ h.union h')
    (m := min ⌊M / (a * C A)⌋₊ (y₂ - y₁)) fun Z hZ hZc ↦ by
      refine ⟨hZc, fun v v' hv hv' h1 h2 ↦ ?_, ?_⟩
      · have := length_le_card hZc hyL hv hv' h1 h2
        omega
      · have h1 : (Finset.univ.filter fun e ↦ (.inl e : Fin L ⊕ Fin (L + 1)) ∈ Z).card ≤ Z.card :=
          Finset.card_le_card_of_injOn .inl (fun e he ↦ (Finset.mem_filter.1 he).2)
            Sum.inl_injective.injOn
        have h2 : (((Finset.univ.filter fun e ↦ (.inl e : Fin L ⊕ Fin (L + 1)) ∈ Z).card + 1 : ℕ) :
            ℝ) ≤ M / (a * C A) :=
          (Nat.cast_le.2 (by omega : _ ≤ ⌊M / (a * C A)⌋₊)).trans (Nat.floor_le (by positivity))
        rw [le_div_iff₀ hac] at h2
        push_cast at h2
        linarith
  rw [hJ₁] at hclose hdyn
  set w := filterSpeed 2 3 (2 * N * θ) with hw
  have hw0 : 0 ≤ w := (filterSpeed_pos (by positivity) _ _).le
  set y := min (M / (a * C A)) (y₂ - y₁ : ℕ) with hydef
  have hy0 : 0 ≤ y := le_min (by positivity) (Nat.cast_nonneg _)
  set X := Real.exp (-(1 / (4800 * k) * min y (a * C A / θ))) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hε := exp_min_le (m := min ⌊M / (a * C A)⌋₊ (y₂ - y₁)) (g := a * C A) hy0 (by
    rcases min_choice ⌊M / (a * C A)⌋₊ (y₂ - y₁) with h1 | h1 <;> rw [h1]
    · exact (min_le_left _ _).trans (Nat.lt_floor_add_one _).le
    · exact (min_le_right _ _).trans (by linarith)) hθ hk1 rfl hac
  set K₁ : ℝ := 162 * k * (2 * 4) * (1 + 4 * (2 : ℕ) * shellSum 1) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hloc : localDynamics (bareEnergy (d := d) C f a M) hUn.isSelfAdjoint_term Finset.univ =
      heisenberg (bareEnergy C f a M) hHs := heisenberg_congr _ (by rw [hHint]; rfl) _ _
  -- the change of the means
  have hdyn' : ∀ Y, ∀ B ∈ (numberNet b o (chain L) rk).region Y, ∀ s : ℝ, 0 ≤ s →
      ‖⟪Φ, heisenberg (bareEnergy C f a M) hHs s B Φ⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤
        K₁ * (Y.card + 1) ^ 2 * (θ * s) * (1 + w * s) * X * ‖B‖ := fun Y B hB s hs ↦ by
    have h1 := hdyn Y B hB (Y.card * (((1 : ℕ) + 1) * 2 ^ 1)) 1 (by positivity)
      (fun r ↦ (card_union_ball_chain_le Y r).trans (le_of_eq (by push_cast; ring))) s hs
    rw [hloc] at h1
    refine h1.trans ((dynamics_sizes hk0.le hθ.le (Real.exp_pos _).le hε (Nat.cast_nonneg _) hw0 hs
      hS (Nat.cast_nonneg _) (norm_nonneg _)).trans (le_of_eq ?_))
    rw [hK₁]
    push_cast
    ring
  set K₂ : ℝ := 16 * k + 648 * k * (2 * 4) * (1 + 4 * (2 : ℕ) * shellSum 1) with hK₂
  have hK₂1 : K₂ = 16 * k + 4 * K₁ := by rw [hK₂, hK₁]; ring
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂1]; positivity
  -- the observables that vanish in the bare meson
  have hobs : ∀ (u : Fin L ⊕ Fin (L + 1))
      {B : Set (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n)},
      (∀ z w, SameSector (quarkDefect f) z w → (z ∈ B ↔ w ∈ B)) →
      (∀ z w : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n, z u = w u →
        (z ∈ B ↔ w ∈ B)) →
      (∀ z, IsMesonOn o A y₁ y₂ f Finset.univ z → z ∉ B) → ∀ s : ℝ, 0 ≤ s →
      ∑' z, B.indicator 1 z * ‖propagator (bareEnergy C f a M) hHs s Φ z‖ ^ 2 ≤
        K₂ * (θ / (a * C A) + θ * s * (1 + w * s) * X) := by
    intro u B hBS hBu hB0 s hs
    have hmem := indicatorOp_mem_numberNet (o := o) (rk := rk) hl hr hU hb hBS hBu
    have h1 := hclose _ _ hmem
    have h2 := hdyn' _ _ hmem s hs
    have h3 := norm_mulOp_le (B.indicator 1) 1 (abs_indicator_le B) zero_le_one
    rw [indicatorOp_apply_eq_zero fun z hz ↦ hB0 z (hΩm z hz), inner_zero_right, sub_zero,
      Finset.card_singleton, Nat.cast_one, mul_one] at h1
    rw [Finset.card_singleton, Nat.cast_one] at h2
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, tsum_propagator_eq hHs (abs_indicator_le B)]
    have hws : 0 ≤ w * s := mul_nonneg hw0 hs
    have h5 : K₁ * (1 + 1) ^ 2 * (θ * s) * (1 + w * s) * X *
        ‖mulOp (B.indicator 1) 1 (abs_indicator_le B)‖ ≤
        K₁ * (1 + 1) ^ 2 * (θ * s) * (1 + w * s) * X * 1 := by gcongr
    have h6 : 16 * (k * θ / (a * C A)) * ‖mulOp (B.indicator 1) 1 (abs_indicator_le B)‖ ≤
        16 * (k * θ / (a * C A)) * 1 := by gcongr
    refine ((norm_le_norm_sub_add _ _).trans (add_le_add (h2.trans h5) (h1.trans h6))).trans ?_
    have h7 : 0 ≤ θ / (a * C A) := by positivity
    have h8 : 0 ≤ θ * s * (1 + w * s) * X := by positivity
    rw [hK₂1]
    calc _ = 4 * K₁ * (θ * s * (1 + w * s) * X) + 16 * k * (θ / (a * C A)) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg hK₁0 h7, mul_nonneg hk0.le h8]
  -- the invariant states
  have hgauge : ∀ g, gaugeL2 b (FermionFock.basis n) (chain L)
      (fun _ ↦ FermionFock.matter D) g Ω = Ω :=
    gaugeL2_eq_of_vertex hl hr hM' fun v g ↦ by rw [gaugeL2_eq_partialL2]; exact hΩg v g
  let W : Submodule ℂ (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)) :=
    ⨅ g, LinearMap.ker (gaugeL2 b (FermionFock.basis n) (chain L)
      (fun _ ↦ FermionFock.matter D) g - 1 : _ →L[ℂ] _).toLinearMap
  have hWm : ∀ {ψ}, ψ ∈ W ↔ ∀ g, gaugeL2 b (FermionFock.basis n) (chain L)
      (fun _ ↦ FermionFock.matter D) g ψ = ψ := fun {ψ} ↦ by
    rw [Submodule.mem_iInf]
    exact forall_congr' fun g ↦ LinearMap.mem_ker.trans sub_eq_zero
  refine ⟨Φ, hΦ, hΦd, mem_idleSubmodule.1 (hΦW (idleSubmodule o ∅) isClosed_idleSubmodule
    (fun Z T hT ψ hψ ↦ apply_mem_idleSubmodule (mem_numberNet.1 hT).1 hψ)
    (mem_idleSubmodule.2 fun z hz u ↦ ?_)), hWm.1 (hΦW W ?_ (fun Z T hT ψ hψ ↦ hWm.2 fun g ↦ ?_)
    (hWm.2 hgauge)), ⟨Ω, hΩ, hgauge, hΩm, fun Y B hB ↦ (hclose Y B hB).trans ?_⟩,
    fun Y B hB s hs ↦ (hdyn' Y B hB s hs).trans ?_, fun s hs v ↦ ?_, fun s hs e ↦ ?_⟩
  · rcases u with e | v
    · exact (hΩm z hz).idle e (Finset.mem_univ _)
    · exact (hΩm z hz).site v (Finset.mem_univ _)
  · rw [Submodule.coe_iInf]
    exact isClosed_iInter fun g ↦ ContinuousLinearMap.isClosed_ker _
  · have h1 := (mem_gaugeEvenNet.1 (mem_numberNet.1 hT).1).2.1 g
    rw [← mul_apply_eq_comp, ← h1.eq, mul_apply_eq_comp, hWm.1 hψ g]
  · have h1 : 16 * k ≤ K₂ := by rw [hK₂1]; linarith
    rw [mul_div_assoc, ← mul_assoc 16 k]
    gcongr
  · have hws : 0 ≤ w * s := mul_nonneg hw0 hs
    have h1 : K₁ ≤ K₂ := by rw [hK₂1]; linarith [mul_nonneg hk0.le (by norm_num : (0 : ℝ) ≤ 16)]
    gcongr
  · refine hobs (.inr v) (fun z w h ↦ ?_) (fun z w h ↦ ?_) (fun z hz h ↦ ?_) s hs
    · simp only [Set.mem_ofPred_eq, h.matter v]
    · simp only [Set.mem_ofPred_eq, h]
    · exact h (hz.matter v (Finset.mem_univ _))
  · refine hobs (.inl e) (fun z w h ↦ ?_) (fun z w h ↦ ?_) (fun z hz h ↦ ?_) s hs
    · simp only [Set.mem_ofPred_eq, h.link e]
    · simp only [Set.mem_ofPred_eq, h]
    · exact h (hz.link e (Finset.mem_univ _))

/-- **Confinement freezes a long meson**, for a compact gauge group with irreducible matrices of
determinant one. The speed is a constant times `θ`. -/
theorem exists_isFrozenMeson [Nonempty n] {t : Fin L → ℂ} {a M θ : ℝ} (ha : 0 < a)
    (hM : 0 ≤ M) (hθ : 0 < θ) (ht : ∀ e, ‖t e‖ ≤ θ)
    (hθa : 2400 * chainStrength (Fintype.card n) * θ ≤ a * C A) (rk : Fin (L + 1) ↪ ℕ)
    (hHs : IsSelfAdjoint (∑ e, stringHop (n := n) b t rk e)) :
    ∃ Φ, IsFrozenMeson b C o A f rk y₁ y₂ a M θ
      (filterSpeed 2 3 (2 * Fintype.card n) * θ) (1 / (4800 * chainStrength (Fintype.card n)))
      (16 * chainStrength (Fintype.card n) + 648 * chainStrength (Fintype.card n) * (2 * 4) *
        (1 + 4 * (2 : ℕ) * shellSum 1)) hHs Φ := by
  classical
  have hθn := hθ.ne'
  have hsum : ∑ e, stringHop (n := n) b t rk e =
      (θ : ℂ) • ∑ e, stringHop b (fun e ↦ ((θ⁻¹ : ℝ) : ℂ) * t e) rk e := by
    simp only [stringHop_const_mul hU hUl]
    rw [← Finset.smul_sum, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hθn, Complex.ofReal_one,
      one_smul]
  have hHs' : IsSelfAdjoint (∑ e, stringHop (n := n) b (fun e ↦ ((θ⁻¹ : ℝ) : ℂ) * t e) rk e) :=
    isSelfAdjoint_sum _ fun e _ ↦
      (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).isSelfAdjoint hUl rk _
  have hd : ∀ z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n, bareEnergy (n := n) C f a M z =
      θ * bareEnergy C f (a / θ) (M / θ) z := fun z ↦ by
    simp only [MatterLattice.latticeEnergy, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by field_simp)
      (Finset.sum_congr rfl fun _ _ ↦ by field_simp)
  obtain ⟨Φ, H⟩ := exists_isFrozenMeson_aux hl hr hU hdet hD hUl hb hO hy hyL hA₁ hA₂ hCo hCA hC
    (div_pos ha hθ) (div_nonneg hM hθ.le) one_pos (fun e ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hθ).le, inv_mul_le_iff₀ hθ,
        mul_one]
      exact ht e) (by rw [div_mul_eq_mul_div, le_div_iff₀ hθ, mul_one]; exact hθa) rk rfl hHs'
  have h1 : M / θ / (a / θ * C A) = M / (a * C A) := by
    rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hθn]
  have h2 : a / θ * C A / 1 = a * C A / θ := by rw [div_one, div_mul_eq_mul_div]
  have h3 : 1 / (a / θ * C A) = θ / (a * C A) := by rw [div_mul_eq_mul_div, one_div_div]
  refine ⟨Φ, H.norm_eq_one, ?_, H.idle, H.invariant, ?_, fun Y B hB s hs ↦ ?_, fun s hs v ↦ ?_,
    fun s hs e ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := H.domain
    refine ⟨(θ : ℂ) • φ, fun z ↦ ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hφ, hd]
    push_cast
    ring
  · have h4 := H.near
    rwa [h3] at h4
  · have h4 := H.dynamics Y B hB (θ * s) (by positivity)
    rw [h1, h2, one_mul, mul_one, ← mul_assoc (filterSpeed _ _ _) θ s] at h4
    rwa [heisenberg_smul hd hsum hHs' hHs]
  · have h4 := H.quarks (θ * s) (by positivity) v
    rw [h1, h2, h3, one_mul, mul_one, ← mul_assoc (filterSpeed _ _ _) θ s] at h4
    simpa only [propagator_smul hd hsum hHs' hHs] using h4
  · have h4 := H.flux (θ * s) (by positivity) e
    rw [h1, h2, h3, one_mul, mul_one, ← mul_assoc (filterSpeed _ _ _) θ s] at h4
    simpa only [propagator_smul hd hsum hHs' hHs] using h4

end MatterSites

open MatterSites MeasureTheory RepFunctions GaugeSystem Schwinger

/-! ### The gauge group `SU(N)` -/

section Conjugate

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}

/-- The electric energy of a representation equivalent to the complex conjugate of the defining
one. -/
theorem casimir_eq_of_conjRep_equiv {κ : Type*} [Fintype κ] {T : κ → lieAlgebra D} {c₀ : ℂ}
    (hC : ∑ e, (T e).val * (T e).val = c₀ • 1) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hb : IsIrrepBasis R b) {A : ι}
    (φ : (mulVecRepresentation (conjRep D)).Equiv (mulVecRepresentation (R.rep A))) (a c : d A) :
    casimir T (b ⟨A, a, c⟩) = c₀ • b ⟨A, a, c⟩ := by
  set w := φ.toLinearEquiv.symm (Pi.single a 1) with hw
  have h1 : b ⟨A, a, c⟩ = ∑ i, ∑ j,
      (sqrtDim d A * φ.toLinearEquiv (Pi.single i 1) c * w j) • coeff D j i := by
    refine ext fun g ↦ ?_
    have h2 : star (R.rep A g a c) = R.rep A g⁻¹ c a := by
      rw [← R.star_rep_inv A g⁻¹ a c, inv_inv]
      rfl
    have h3 : R.rep A g⁻¹ c a = φ.toLinearEquiv (conjRep D g⁻¹ *ᵥ w) c := by
      have h4 := LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' g⁻¹) w
      change φ.toLinearEquiv (conjRep D g⁻¹ *ᵥ w) = R.rep A g⁻¹ *ᵥ φ.toLinearEquiv w at h4
      rw [h4, hw, LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one]
      rfl
    have h5 : conjRep D g⁻¹ *ᵥ w = ∑ i, (conjRep D g⁻¹ *ᵥ w) i • Pi.single i 1 := by
      simpa using (pi_eq_sum_univ' (conjRep D g⁻¹ *ᵥ w))
    rw [hb.val_eq, h2, h3, h5, map_sum, Finset.sum_apply, Finset.mul_sum, RepFunctions.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, RepFunctions.sum_smul_apply, Matrix.mulVec,
      dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_apply, conjRep_apply, map_inv_apply_eq_star _ (hU g), star_star]
    ring
  rw [h1]
  simp only [map_sum, map_smul, casimir_coeff_of_eq_smul hC, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

end Conjugate

theorem continuous_quarkRep {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} (hD : Continuous D) (full : Bool) :
    Continuous (quarkRep D full) := by
  cases full
  · exact hD
  · refine continuous_matrix fun i j ↦ ?_
    change Continuous fun g ↦ holeRep D g i j
    simp only [holeRep_apply]
    exact (continuous_const.mul (continuous_star.comp (hD.matrix_elem i j))).mul continuous_const

/-- **Confinement freezes the long mesons of `SU(N)`** on a chain. Let `N ≥ 2`, and let `R` be a
complete family of irreducible unitary representations of `SU(N)`. There are the representation
basis `b` of the states of a link, which diagonalizes the electric energy, labels `A_s` of the
representations of a fermion (`s = false`) and of a hole (`s = true`), that is of the fundamental
representation and its conjugate, and constants `x₀, c > 0` and `v, K ≥ 0`, with the following
property.

Consider the open chain with `L` links and one species of staggered fermions, with the Hamiltonian

`H = a ∑_e E_e² + M ∑_v n_v + ∑_e (t_e ψ†_e U_e ψ_{e+1} + h.c.)`,   `|t_e| ≤ θ`,

where `n_v` is the number of quarks at `v`: the vertices with `f v` are full in the state without
quarks and the others are empty. Let `v₁ < v₂` be a full and an empty vertex, or an empty and a full
one, at the distance `ℓ`. Let `0 < θ ≤ x₀ a C_F` and `M ≥ 0`. Then there is a gauge-invariant unit
vector `Φ` such that for all times `s ≥ 0`, with `X = e^{-c min(M / (a C_F), ℓ, a C_F / θ)}`

* `Φ` is close to the bare meson for local observables, up to `K θ / (a C_F)`: one quark at `v₁`,
  one at `v₂`, flux in the fundamental representation or its conjugate between them, and nothing
  else;
* the probability that a vertex has another number of quarks than in the bare meson, and the
  probability that a link has another representation, are at most
  `K (θ / (a C_F) + θ s (1 + v θ s) X)`;
* the mean of a gauge-invariant even operator `B` on a set `Y` of links and vertices that conserves
  the number of the fermions changes by at most `K (|Y| + 1)² θ s (1 + v θ s) X ‖B‖`.

So the meson does not break, shrink or move for a time that is exponentially long if the three
numbers in `X` are large. The constants do not depend on `ℓ` and `L`, and there is no cutoff of the
electric field. The energy of the meson is not a local minimum, since a quark that moves inwards
shortens the string.

**What is not covered**: a quench from the bare meson, the electric energy itself, which is not
bounded, an upper bound of the time, and several mesons.

The hypothesis `hHs` always holds, by
`LGT.YangMills.MatterSites.isSelfAdjoint_sum_stringHop`. -/
theorem exists_frozen_meson_specialUnitary {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (A : Bool → ι), IsIrrepBasis R b ∧
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
        (fun k ↦ C k.1) o (fundamentalCasimir (Fin N)) ∧
      (∀ s, Nonempty ((mulVecRepresentation (quarkRep (specialUnitaryHom (Fin N)) s)).Equiv
        (mulVecRepresentation (R.rep (A s))))) ∧ (∀ s, C (A s) = fundamentalCasimir (Fin N)) ∧
      ∃ x₀ c v K : ℝ, 0 < x₀ ∧ 0 < c ∧ 0 ≤ v ∧ 0 ≤ K ∧ ∀ {L : ℕ} {v₁ v₂ : Fin (L + 1)}
        {a M θ : ℝ} {t : Fin L → ℂ}, v₁ < v₂ → 0 < a → 0 ≤ M → 0 < θ →
        θ ≤ x₀ * (a * fundamentalCasimir (Fin N)) → (∀ e, ‖t e‖ ≤ θ) →
        ∀ f : Fin (L + 1) → Bool, f v₂ = !f v₁ → ∀ (rk : Fin (L + 1) ↪ ℕ)
          (hHs : IsSelfAdjoint (∑ e, stringHop (n := Fin N) b t rk e)),
          ∃ Φ, IsFrozenMeson b C o (A (f v₂)) f rk v₁ v₂ a M θ (v * θ) c K hHs Φ := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  classical
  have hgap := hasLinkGap_specialUnitary hT
  have hC := hT.sum_mul_self_eq_fundamentalCasimir
  have hU := specialUnitaryHom_mem_unitaryGroup (n := Fin N)
  have hD := isIrreducible_specialUnitaryHom (N := N)
  obtain ⟨b, C, l, o, hb, hlb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT hgap
  -- the representations of a quark and of a hole
  have hrep : ∀ s, ∃ J, Nonempty ((mulVecRepresentation (quarkRep (specialUnitaryHom (Fin N))
      s)).Equiv (mulVecRepresentation (R.rep J))) := fun s ↦
    R.complete N _ (continuous_quarkRep continuous_specialUnitaryHom s)
      (quarkRep_mem_unitaryGroup hU s) (isIrreducible_quarkRep hU hD s)
  choose A hA using hrep
  have hCA : ∀ s, C (A s) = fundamentalCasimir (Fin N) := fun s ↦ by
    obtain ⟨i⟩ := nonempty_of_isIrreducible _ (R.irreducible (A s))
    have h1 : casimir T (b ⟨A s, i, i⟩) = (fundamentalCasimir (Fin N) : ℂ) • b ⟨A s, i, i⟩ := by
      obtain ⟨φ⟩ := hA s
      cases s
      · exact casimir_eq_of_equiv hC hb φ i i
      · obtain ⟨χ⟩ := nonempty_equiv_conjRep_quarkRep hU hD false
        exact casimir_eq_of_conjRep_equiv hC hU hb (χ.trans φ) i i
    rw [hlb.casimir_eq] at h1
    exact_mod_cast smul_left_injective ℂ (b.ne_zero ⟨A s, i, i⟩) h1
  have hC0 : ∀ J, 0 ≤ C J := fun J ↦ by
    obtain ⟨i⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    by_cases h : (⟨J, i, i⟩ : Σ J, d J × d J) = o
    · have h1 := hlb.ev_vacuum
      rw [← h] at h1
      exact h1.ge
    · exact hgap.pos.le.trans (hlb.le_ev _ h)
  have hk : 0 < chainStrength N := by
    have h2 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [chainStrength]
    positivity
  have hS := shellSum_nonneg 1
  refine ⟨b, C, o, A, hb, hlb, hA, hCA, 1 / (2400 * chainStrength N),
    1 / (4800 * chainStrength N), filterSpeed 2 3 (2 * N),
    16 * chainStrength N + 648 * chainStrength N * (2 * 4) * (1 + 4 * (2 : ℕ) * shellSum 1),
    by positivity, by positivity, (filterSpeed_pos (by positivity) _ _).le, by positivity,
    fun {L v₁ v₂ a M θ t} hv ha hM hθ hθx ht f hf rk hHs ↦ ?_⟩
  have h1 := exists_isFrozenMeson (C := C) (A := A (f v₂)) (o := o) (y₁ := v₁) (y₂ := v₂) (f := f)
    (fun g ↦ (hlb.isAdjoint_translations g).1) (fun g ↦ (hlb.isAdjoint_translations g).2) hU
    (fun g ↦ (mem_specialUnitaryGroup_iff.1 g.property).2) hD
    (isUnitaryLink_linkU continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup μ hT
      hlb.haarInner_eq hgap.pos hlb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hC i j, coeffInv_mem_casimirCutoff hC i j⟩)
    hb (isTrivialIrrep_of_eq_algebraMap hb hlb.vacuum) hv (Nat.lt_succ_iff.1 v₂.isLt)
    (fun v h ↦ by
      obtain rfl := Fin.ext h
      obtain ⟨χ⟩ := nonempty_equiv_conjRep_quarkRep hU hD (f v)
      obtain ⟨φ⟩ := hA (f v₂)
      rw [← hf] at χ
      exact ⟨χ.trans φ⟩)
    (fun v h ↦ by
      obtain rfl := Fin.ext h
      obtain ⟨φ⟩ := hA (f v)
      exact ⟨φ.symm⟩)
    hlb.ev_vacuum (by rw [hCA]; exact hgap.pos) hC0 ha hM hθ ht (by
      rw [hCA, Fintype.card_fin]
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hθx
      linarith) rk hHs
  rwa [Fintype.card_fin] at h1

end YangMills

end LGT

end
