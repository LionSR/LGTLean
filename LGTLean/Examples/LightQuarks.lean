/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusHeavyQuarks
import LGTLean.Models.YangMills.FermionVacuumLink
import LGTLean.Reduction.TwoScaleGroundState

/-!
# The gap and the area law with quarks much lighter than the hopping amplitude

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact group of `N × N` matrices with canonical fermions at the vertices, without
a cutoff, on a finite lattice. Let every plaquette have four different links, let at most `d ≥ 1`
plaquettes and hopping terms involve a given link or vertex, let `Δ` be a lower bound of the
excitations of `M_v` and `Δ' ≥ Δ` one of the energy `a_e E²` of a link with flux, and let
`|β_p| ≤ B₁`, `|t_e| ≤ t₀`. If for some `ω ∈ (0, 1]`

`128 e d N t₀ (ω / Δ + ω⁻¹ / Δ') ≤ 1`, `128 e d N B₁ (ω / Δ + ω⁻⁴ / Δ') ≤ 1`, `e = exp 1`,

then `H` has a normalized gauge-invariant ground vector with the gap `(3/4) Δ` on all states and on
the gauge-invariant ones (`LGT.YangMills.IsLinkBasis.exists_groundVector_lightFermions`). **The
amplitude `t₀` may be much larger than the mass `Δ`, if the energy of a unit of flux is much larger
than both.** Without plaquettes the condition is `t₀² ≪ Δ Δ'`: the mass must be large compared with
the second order `t₀²/Δ'` of perturbation theory in the hopping. In the theorems of
`LGTLean/Examples/CompactGroupFermionExpansion.lean` `t₀` has to be small compared with the mass.

**`SU(N)` on the torus** (`LGT.YangMills.exists_fermionEntropy_le_torus_lightQuarks`): let
`M₀ ≤ |m_v| ≤ m₁` be the masses, of either sign, for example staggered, let `F = (g²/2) C_F`,
`C_F = (N² - 1)/(2 N)`, `K = 1024 e N max (1/(2 g²), t₀)`, `M₀ ≤ F`, and

`K² ≤ M₀ F`, `(1024 e N/(2 g²)) K⁴ ≤ M₀⁴ F`.

Then on every `L × L` torus there is a gauge-invariant ground state with the gap `(3/4) M₀`, and the
entropy of the fermions and the links of every `a' × b'` rectangle is at most `C (a' + b')`, with
`C` independent of `L`. **The gap is not a hypothesis.** For fixed `t₀` and large `g` the conditions
hold for `M₀ ≥ c/g`, with a constant `c` that depends on `N` and `t₀`: for every `δ > 0` the masses
`|m_v| ≥ δ t₀` are allowed if `g` is large enough
(`LGT.YangMills.exists_forall_hasTorusAreaLaw`). Masses below this bound, zero included, are not
covered.

*Proof.* A hop from a link without flux leaves flux
(`LGT.YangMills.MatterSites.fermionCoupling_apply_eq_zero`). So from the states without flux a term
leads only to states with the large energy `Δ'`, and the theorem on light and heavy sites applies
(`LGT.LocalCutoff.IsTwoScaleFor.exists_isGappedGroundState`), with the links as heavy sites. The
Gauss law is not used for the gap. The entropy bound is
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_isFermionMatter`.

**Scope.** Strong coupling at a fixed lattice spacing; the constants are not sharp. At a fixed
coupling the mass must not tend to zero: for massless quarks two ground states are expected, see
`docs/conjectures/massless_quarks_gap.md`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.TorusFolding
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem MatterLattice MatterSites

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {bm : Module.Basis m ℂ Mm}
  {μ₀ : m} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {M : V → m → ℝ} {β : P → ℂ} {t : E → ℂ}

open Classical in
/-- **The gap with light fermions at strong coupling, for a compact gauge group on any finite
lattice, without a cutoff.** Let the representation have no invariant vectors, let every plaquette
have four different links, let at most `d ≥ 1` plaquettes and hopping terms involve a given link or
vertex, let the energy `M_v` vanish on the gauge-invariant state `μ₀` and be at least `Δ > 0` on the
others, let `Δ' ≤ a_e c`, `Δ ≤ Δ'`, `|β_p| ≤ B₁`, `|t_e| ≤ t₀`, and for some `ω ∈ (0, 1]`

`128 e d N t₀ (ω / Δ + ω⁻¹ / Δ') ≤ 1`, `128 e d N B₁ (ω / Δ + ω⁻⁴ / Δ') ≤ 1`.

Then for every order `r` of the vertices there is a normalized ground vector `Ψ` with the gap
`(3/4) Δ` on all states, with or without static charges; it is gauge invariant, and so it is a
ground vector with this gap on the physical states. `t₀` may be much larger than `Δ`. -/
theorem IsLinkBasis.exists_groundVector_lightFermions
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hc : 0 < c)
    (hinv : ∀ v : n → ℂ, (∀ g, Matrix.mulVec (D g) v = v) → v = 0)
    (hF : IsFermionMatter bm matter τ q)
    (hp : ∀ p, (plaq p).2.linkList.Nodup) (h4 : ∀ p, (plaq p).2.links.card = 4) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : ∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites plaq p).card ≤ d)
    {Δ Δ' B₁ t₀ a₀ ω : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ Δ') (ha : ∀ e, Δ' ≤ a e * c) (ha₀ : Δ ≤ a₀ * c)
    (hMv : ∀ v, M v μ₀ = 0) (hM : ∀ v, ∀ ν ≠ μ₀, Δ ≤ M v ν)
    (hMg : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun ν ↦ (M v ν : ℂ)))
    (hμ : ∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀)
    (hβ : ∀ p, ‖β p‖ ≤ B₁) (ht : ∀ e, ‖t e‖ ≤ t₀) (hω : 0 < ω) (hω1 : ω ≤ 1)
    (hhop : 128 * Real.exp 1 * d * Fintype.card n * t₀ * (ω / Δ + ω⁻¹ / Δ') ≤ 1)
    (hplaq : 128 * Real.exp 1 * d * Fintype.card n * B₁ * (ω / Δ + (ω ^ 4)⁻¹ / Δ') ≤ 1)
    (r : V ↪ ℕ) : ∃ (Ψ : ConfigL2 (E ⊕ V) (κ × m)) (E₀ : ℝ),
      FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ' μ₀ M s (k s))
        (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) Ψ E₀ (3 / 4 * Δ) ∧
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) Ψ E₀ (3 / 4 * Δ) := by
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have hΔ'0 : 0 < Δ' := hΔ.trans_le hΔ'
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set η : ℝ := 1 / (16 * Real.exp 1 * d) with hη
  have hsq : √2 ^ 4 = (4 : ℝ) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt zero_le_two]
    norm_num
  have hweak : Real.exp 1 * η * d * (3 * (4 : ℕ) + 4) ≤ 1 := by
    refine le_of_eq ?_
    rw [hη]
    push_cast
    field_simp
    norm_num
  -- the size of a term with the bound `B` of its coupling
  have hsize {B y : ℝ} (h : 128 * Real.exp 1 * d * N * B * y ≤ 1) :
      √2 ^ 4 * (2 * B * N * y) ≤ η := by
    rw [hsq, hη, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h
    ring
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.le.trans (hb.le_ev k hk)
  -- the operators of the links
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  set heavy : Finset (E ⊕ V) := Finset.univ.map Function.Embedding.inl with hheavy
  have hmemh (e : E) : (.inl e : E ⊕ V) ∈ heavy :=
    Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ e)
  have hnoth (v : V) : (.inr v : E ⊕ V) ∉ heavy := fun h ↦ by
    obtain ⟨e, -, he⟩ := Finset.mem_map.1 h
    exact Sum.inl_ne_inr he
  have hw : IsTwoScaleFor (o, μ₀) (siteWeight ev a a₀ Δ' μ₀ M) (fermionSites plaq)
      (fermionCoupling b bm Λ matter τ r plaq β t) heavy Δ Δ'
      (fun p ↦ 2 * Sum.elim (fun _ ↦ B₁) (fun _ ↦ t₀) p * N) ω η 4 d :=
    { energy_vacuum := fun s ↦ by
        rcases s with e | v
        · simp [siteWeight, electricWeight, matterWeight, hb.ev_vacuum]
        · simp [siteWeight, electricWeight, matterWeight, hb.ev_vacuum, hMv]
      le_energy := fun s x hx ↦ by
        have hs : ∀ {δ w u : ℝ}, 0 < δ → δ ≤ w * c → 0 ≤ u → (x.2 ≠ μ₀ → δ ≤ u) →
            δ ≤ w * ev x.1 + u := fun {δ w u} hδ h1 h2 h3 ↦ by
          have hw1 : 0 ≤ w := (pos_of_mul_pos_left (hδ.trans_le h1) hc.le).le
          by_cases h5 : x.1 = o
          · exact (h3 fun h6 ↦ hx (Prod.ext h5 h6)).trans
              (le_add_of_nonneg_left (mul_nonneg hw1 (hev _)))
          · exact (h1.trans (mul_le_mul_of_nonneg_left (hb.le_ev _ h5) hw1)).trans
              (le_add_of_nonneg_right h2)
        rcases s with e | v
        · rw [ite_eq_left (hmemh e)]
          refine hs hΔ'0 (ha e) ?_ fun h ↦ (ite_eq_right h).ge
          by_cases h : x.2 = μ₀
          · exact (ite_eq_left h).ge
          · exact hΔ'0.le.trans (ite_eq_right h).ge
        · rw [ite_eq_right (hnoth v)]
          refine hs hΔ ha₀ ?_ fun h ↦ hM v _ h
          by_cases h : x.2 = μ₀
          · change 0 ≤ M v x.2
            rw [h, hMv]
          · exact hΔ.le.trans (hM v _ h)
      gap_pos := hΔ
      gap_le := hΔ'
      card_support_le := card_fermionSites_le h4
      one_le := by norm_num
      card_terms_le := fun s ↦ by convert hd s
      isSelfAdjoint := hF.isSelfAdjoint hf r
      norm_le := fun p ↦ by
        refine (norm_extendL2_le (by positivity) (hF.isL2Bounded_smul_add hf r _ p)).trans ?_
        have h1 : ‖(Sum.elim β t p : ℂ)‖ ≤ Sum.elim (fun _ ↦ B₁) (fun _ ↦ t₀) p := by
          rcases p with p | e
          exacts [hβ p, ht e]
        gcongr
      apply_eq_zero := fun p x y hx hy ↦
        fermionCoupling_apply_eq_zero hb hinv hF hf r hp (fun p h ↦ by
          have h1 := h4 p
          rw [Lattice.Path.links_eq_toFinset_linkList, h, List.toFinset_nil,
            Finset.card_empty] at h1
          omega) β t p (fun e he ↦ congrArg Prod.fst (hx _ he (hmemh e)))
          fun e he ↦ congrArg Prod.fst (hy _ he (hmemh e))
      weight_pos := hω
      weight_le := hω1
      size_le := fun p ↦ by
        have hmono {j l : ℕ} (h : j ≤ l) : (ω ^ j)⁻¹ / Δ' ≤ (ω ^ l)⁻¹ / Δ' := by
          refine div_le_div_of_nonneg_right (inv_anti₀ (by positivity) ?_) hΔ'0.le
          exact pow_le_pow_of_le_one hω.le hω1 h
        rcases p with p | e
        · have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans (hβ p)
          refine le_trans ?_ (hsize hplaq)
          have h1 := hmono ((Finset.card_le_card (Finset.inter_subset_left (s₂ := heavy))).trans
            (card_fermionSites_le h4 (.inl p)))
          change √2 ^ 4 * (2 * B₁ * N * _) ≤ _
          gcongr
        · have ht₀ : 0 ≤ t₀ := (norm_nonneg _).trans (ht e)
          refine le_trans ?_ (hsize hhop)
          have h2 : fermionSites plaq (.inr e : P ⊕ E) ∩ heavy ⊆ {.inl e} := fun s hs ↦ by
            obtain ⟨h3, h4⟩ := Finset.mem_inter.1 hs
            have h5 : s ∈ hopSites Λ e := h3
            simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at h5
            rcases h5 with rfl | rfl | rfl
            exacts [(hnoth _ h4).elim, Finset.mem_singleton_self _, (hnoth _ h4).elim]
          have h1 := hmono ((Finset.card_le_card h2).trans_eq (Finset.card_singleton _))
          rw [pow_one] at h1
          change √2 ^ 4 * (2 * t₀ * N * _) ≤ _
          gcongr
      size_nonneg := by positivity
      weak := hweak }
  have hloc := hF.isLocalFor (Λ := Λ) (plaq := plaq) (β := β) (t := t) hf r o μ₀
  obtain ⟨Ψ, E₀, hΨ⟩ := hw.exists_isGappedGroundState hloc
  have hgap : 3 / 4 * Δ ≤ (1 - 4 * Real.exp 1 * η * d) * Δ := by
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    push_cast at hweak
    linarith
  have hgauge (g : V → G) : MatterSites.gaugeL2 b bm Λ matter g Ψ = Ψ :=
    hw.map_eq hloc hΨ (MatterSites.gaugeL2_isometry hl hr hF.unitary g)
      (MatterSites.cut_gaugeL2 hl hr hF.unitary hT hb.casimir_eq (electricWeight a a₀)
        (matterWeight Δ' μ₀ M) hMg g)
      (.sum_right _ _ _ fun p _ ↦ hF.commute_gaugeL2 hf r hl hr g p)
      (MatterSites.gaugeL2_vacuum hl hr hF.unitary hb.vacuum hμ g)
  have hidle (k s) (hk : idleValue o μ₀ s k ≠ 1) : Ψ k = 0 := by
    obtain ⟨h1, h2, h3⟩ := idleSign_symmetry (b := b) (bm := bm) (V := V) (E := E) o μ₀ s
    exact eq_zero_of_idleSign (hw.map_eq hloc hΨ h1 (fun c ψ ↦ h2 _ ψ)
      (.sum_right _ _ _ fun p _ ↦ hF.commute_idleSign hf r o μ₀ s p) h3) hk
  have hΨ' : FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ' μ₀ M s (k s))
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) Ψ E₀ (3 / 4 * Δ) :=
    ⟨hΨ.norm_eq_one, hΨ.eigen, fun y hy hy0 ↦ (mul_le_mul_of_nonneg_right
      (by linarith) (sq_nonneg _)).trans (hΨ.gap y hy hy0)⟩
  refine ⟨Ψ, E₀, hΨ', ?_⟩
  set K := physicalSubspace b bm Λ matter o μ₀
  have hd : ∀ y ∈ K, ∀ x, y x ≠ 0 → ∑ s, siteWeight ev a a₀ Δ' μ₀ M s (x s) =
      latticeEnergy ev a M x := fun y hy x hx ↦
    sum_siteWeight_eq hb.ev_vacuum fun s ↦ by
      by_contra h0
      exact hx (hy.2 x s h0)
  have hK : Ψ ∈ K := ⟨hgauge, hidle⟩
  refine ⟨hK, hΨ'.norm_eq_one, fun x ↦ ?_, fun y hy hyf hyΨ ↦ ?_⟩
  · refine Eq.trans ?_ (hΨ'.eigen x)
    by_cases hx : Ψ x = 0
    · rw [hx, mul_zero, mul_zero]
    · rw [← hd Ψ hK x hx]
  · refine (hΨ'.gap y hyf hyΨ).trans_eq ?_
    congr 1
    refine tsum_congr fun x ↦ ?_
    by_cases hx : y x = 0
    · simp [hx]
    · rw [hd y hy x hx]

/-- The best weight: with `ω = Δ/z` the two conditions of
`LGT.YangMills.IsLinkBasis.exists_groundVector_lightFermions` follow from `z² ≤ Δ Δ'` and
`y z⁴ ≤ Δ⁴ Δ'`, for `x = 256 e d N t₀` and `y = 256 e d N B₁`, both at most `z`. -/
theorem exists_weight {Δ Δ' x y z : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ Δ') (hz : 0 < z) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxz : x ≤ z) (hyz : y ≤ z) (h1 : z ^ 2 ≤ Δ * Δ') (h2 : y * z ^ 4 ≤ Δ ^ 4 * Δ') :
    ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ x / 2 * (ω / Δ + ω⁻¹ / Δ') ≤ 1 ∧
      y / 2 * (ω / Δ + (ω ^ 4)⁻¹ / Δ') ≤ 1 := by
  have hΔ'0 := hΔ.trans_le hΔ'
  rcases le_total z Δ with h | h
  · have key {u : ℝ} (hu : 0 ≤ u) (huz : u ≤ z) : u / 2 * (1 / Δ + 1 / Δ') ≤ 1 := by
      have h3 : 1 / Δ' ≤ 1 / Δ := one_div_le_one_div_of_le hΔ hΔ'
      calc _ ≤ Δ / 2 * (1 / Δ + 1 / Δ) := by gcongr; exact huz.trans h
        _ = 1 := by field_simp; norm_num
    refine ⟨1, one_pos, le_rfl, ?_, ?_⟩
    · simpa using key hx hxz
    · simpa using key hy hyz
  · have key {u v : ℝ} (hu : u ≤ z) (hv : u * v ≤ Δ') : u / 2 * (Δ / z / Δ + v / Δ') ≤ 1 := by
      have h3 : u / z ≤ 1 := (div_le_one hz).2 hu
      have h4 : u * v / Δ' ≤ 1 := (div_le_one hΔ'0).2 hv
      have h5 : u / 2 * (Δ / z / Δ + v / Δ') = (u / z + u * v / Δ') / 2 := by field_simp
      rw [h5]
      linarith
    refine ⟨Δ / z, by positivity, (div_le_one hz).2 h, key hxz ?_, key hyz ?_⟩
    · rw [inv_div, mul_div_assoc', div_le_iff₀ hΔ]
      nlinarith [mul_le_mul_of_nonneg_right hxz hz.le]
    · rw [div_pow, inv_div, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith

end General

/-! ### `SU(N)` on the torus -/

/-- **The conclusion of the theorems on light quarks**, for `SU(N)` on the `L × L` tori, a coupling
`g`, a bound `t₀` of the hopping amplitudes, bounds `M₀ ≤ |m_v| ≤ m₁` of the masses, of either sign,
and a period `ℓ` of the masses and the amplitudes: there are an orthonormal basis `b` of the states
of a link, of eigenvectors of the electric energy, and `C ≥ 0`, such that for every multiple `L ≥ 2`
of `ℓ` and every order `r` of the vertices of the torus the Hamiltonian

`(g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`,

up to a constant, has a normalized gauge-invariant ground vector `Ψ`, with the gap `(3/4) M₀` on all
states, with or without static charges, and on the gauge-invariant ones, and the entropy of the
fermions and the links of every `a' × b'` rectangle is at most `C (a' + b')`. The states of a vertex
with a negative mass are labelled by the holes. `C` may depend on `g`, `t₀`, `M₀`, `m₁`, `ℓ` and
`N`, and not on `L`. -/
def HasTorusAreaLaw {n : Type*} [Fintype n] [LinearOrder n] [Nontrivial n]
    (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    (T : ι → lieAlgebra (specialUnitaryHom n)) (g t₀ M₀ m₁ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
    (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
    ∀ {L : ℕ} [NeZero L], 2 ≤ L → ℓ ∣ L →
      ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {m : ZMod L × ZMod L → ℝ},
      (∀ e, ‖t e‖ ≤ t₀) → (∀ v, M₀ ≤ |m v|) → (∀ v, |m v| ≤ m₁) →
      (∀ w v i, t (v + ℓ • w, i) = t (v, i)) → (∀ w v, m (v + ℓ • w) = m v) →
      ∀ r : ZMod L × ZMod L ↪ ℕ,
      let matter := fun v ↦ holeMatter (specialUnitaryHom n) (m v)
      let parity := fun v ↦ holeParity n (m v)
      let coupling := ∑ p, couplingTerm
        (fermionTerm b (FermionFock.basis n) (squareTorus L) matter parity r
          (squareTorusPlaquettes L))
        (fermionTermAdjoint b (FermionFock.basis n) (squareTorus L) matter parity r
          (squareTorusPlaquettes L))
        (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p
      ∃ (Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)) (E₀ : ℝ),
        FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev (fun _ ↦ g ^ 2 / 2) (g ^ 2 / 2)
          (g ^ 2 / 2 * fundamentalCasimir n) ∅ (fun v s ↦ |m v| * s.card) s (k s)) coupling Ψ E₀
            (3 / 4 * M₀) ∧
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis n) (squareTorus L) matter o ∅)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ |m v| * s.card) coupling Ψ E₀
            (3 / 4 * M₀) ∧
        ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
          fermionEntropy (squareTorus L)
            (fun v (s : Finset n) ↦ (-1) ^ ((holePerm (m v)).symm s).card) r Ψ
            (torusRectangle v a' b') ≤ ENNReal.ofReal (C * (a' + b'))

/-- **The gap and the area law for `SU(N)` with light quarks at strong coupling, on the torus**, for
every `N ≥ 2`. Let `M₀ ≤ |m_v| ≤ m₁`, with masses of either sign, let `|t_e| ≤ t₀`, let the masses
and the amplitudes have a period `ℓ`, for example `ℓ = 2` for staggered fermions, let
`F = (g²/2) C_F`, `C_F = (N² - 1)/(2 N)`, be the energy of a link with one unit of flux, let
`K = 1024 e N max (1/(2 g²), t₀)`, `0 < M₀ ≤ F` and

`K² ≤ M₀ F`, `(1024 e N/(2 g²)) K⁴ ≤ M₀⁴ F`.

Then on every `L × L` torus, `L` a multiple of `ℓ`, there is a gauge-invariant ground state with the
gap `(3/4) M₀`, whose entropy on every `a' × b'` rectangle is at most `C (a' + b')`, with `C`
independent of `L`; the precise statement is `LGT.YangMills.HasTorusAreaLaw`.

**There is no hypothesis on the gap.** The amplitudes `t₀` may be much larger than the masses: for
fixed `t₀` and large `g` the conditions allow masses of the order `1/g`. `C` depends on `g`, `t₀`,
`M₀`, `m₁`, `ℓ` and `N`. -/
theorem exists_fermionEntropy_le_torus_lightQuarks {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g t₀ M₀ : ℝ} (m₁ : ℝ) (hg : g ≠ 0) (hM₀ : 0 < M₀)
    (hMF : M₀ ≤ g ^ 2 / 2 * fundamentalCasimir n)
    (hK : (1024 * Real.exp 1 * Fintype.card n * max (1 / (2 * g ^ 2)) t₀) ^ 2 ≤
      M₀ * (g ^ 2 / 2 * fundamentalCasimir n))
    (hK' : 1024 * Real.exp 1 * Fintype.card n * (1 / (2 * g ^ 2)) *
      (1024 * Real.exp 1 * Fintype.card n * max (1 / (2 * g ^ 2)) t₀) ^ 4 ≤
        M₀ ^ 4 * (g ^ 2 / 2 * fundamentalCasimir n)) (ℓ : ℕ) :
    HasTorusAreaLaw μ T g t₀ M₀ m₁ ℓ := by
  classical
  have hC : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  set B := max (1 / (2 * g ^ 2)) t₀ with hBdef
  have hB : 0 < B := lt_max_of_lt_left (by positivity)
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  obtain ⟨C, hC0, H⟩ := hb.exists_fermionEntropy_le_torus_of_isFermionMatter hT hTh
    (FermionFock.basis n) ∅ (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB.le
    (show 0 < 3 / 4 * M₀ by positivity) ℓ
  refine ⟨κ, b, ev, o, hb, C, hC0, fun {L _} hL hℓ {t m} ht hm hm₁ htp hmp r ↦ ?_⟩
  intro matter parity coupling
  have ht₀ : 0 ≤ t₀ := (norm_nonneg _).trans (ht ((0, 0), false))
  obtain ⟨ω, hω, hω1, hω2, hω3⟩ := exists_weight
    (x := 1024 * Real.exp 1 * Fintype.card n * t₀)
    (y := 1024 * Real.exp 1 * Fintype.card n * (1 / (2 * g ^ 2)))
    (z := 1024 * Real.exp 1 * Fintype.card n * B) hM₀ hMF (by positivity) (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hK hK'
  have hsq := isSquareLattice_squareTorus hL
  have h4 : ∀ p, (squareTorusPlaquettes L p).2.links.card = 4 := fun p ↦ by
    have h1 : (squareTorusPlaquettes L p).2.linkList.Nodup := hsq.nodup p
    refine (congrArg Finset.card (Lattice.Path.links_eq_toFinset_linkList _)).trans ?_
    exact (List.toFinset_card_of_nodup h1).trans rfl
  have hF : IsFermionMatter (FermionFock.basis n) matter parity
      fun v (s : Finset n) ↦ (-1) ^ ((holePerm (m v)).symm s).card :=
    isFermionMatter_hole specialUnitaryHom_mem_unitaryGroup m
  have hmat : ∀ w v, matter (v + ℓ • w) = matter v := fun w v ↦ by simp only [matter, hmp]
  have hpar : ∀ w v, parity (v + ℓ • w) = parity v := fun w v ↦ by simp only [parity, hmp]
  have hmass : ∀ v, ∀ s ≠ (∅ : Finset n), M₀ ≤ |m v| * s.card := fun v s hs ↦ by
    have h1 : (1 : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hs)
    exact (hm v).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  have hmg : ∀ v g, Commute ((matter v).charge g).val
      (diagonalEnd (FermionFock.basis n) fun s ↦ ((|m v| * s.card : ℝ) : ℂ)) :=
    fun v ↦ commute_mass_hole (D := specialUnitaryHom n) (m v)
  have hvac : ∀ v g, ((matter v).charge g).val (FermionFock.basis n ∅) = FermionFock.basis n ∅ :=
    fun v ↦ charge_vacuum_hole (D := specialUnitaryHom n) (m v)
  have hβ : ∀ _ : ZMod L × ZMod L, ‖(-(1 / (2 * (g : ℂ) ^ 2)) : ℂ)‖ ≤ B := fun _ ↦
    (norm_magnetic_coupling g).trans_le (le_max_left _ _)
  have ht' : ∀ e, ‖t e‖ ≤ B := fun e ↦ (ht e).trans (le_max_right _ _)
  have hinv : ∀ v : n → ℂ, (∀ g, Matrix.mulVec (specialUnitaryHom n g) v = v) → v = 0 :=
    fun _ hv ↦ eq_zero_of_invariant_specialUnitary hv
  have hm0 : ∀ v : ZMod L × ZMod L, |m v| * ((∅ : Finset n).card : ℝ) = 0 := fun v ↦ by
    rw [Finset.card_empty, Nat.cast_zero, mul_zero]
  clear_value matter parity
  obtain ⟨Ψ, E₀, h1, h2⟩ := hb.exists_groundVector_lightFermions (Λ := squareTorus L)
    (plaq := squareTorusPlaquettes L) (matter := matter) (τ := parity) (t := t)
    (a := fun _ ↦ g ^ 2 / 2) (M := fun v s ↦ |m v| * s.card) (μ₀ := ∅) (a₀ := g ^ 2 / 2)
    (β := fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) (d := 4) hT hC
    hinv hF (fun p ↦ hsq.nodup p) h4
    (by norm_num) (fun s ↦ card_filter_fermionSites_squareTorus_le s) hM₀ hMF (fun _ ↦ le_rfl) hMF
    hm0 hmass
    hmg hvac (fun _ ↦ (norm_magnetic_coupling g).le) ht hω hω1
    (le_trans (le_of_eq (by push_cast; ring)) hω2)
    (le_trans (le_of_eq (by push_cast; ring)) hω3) r
  refine ⟨Ψ, E₀, h1, h2, ?_⟩
  refine H hL hℓ (χ := fun _ ↦ FermionFock.basis n ∅)
    { le_electric := fun _ ↦ le_rfl
      electric_le := fun _ ↦ le_rfl
      plaquette_le := hβ
      hopping_le := ht'
      mass_le := fun v s ↦ ?_
      unitary := hF.unitary
      mass_invariant := hmg }
    ⟨hmat, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, htp,
      fun w v ↦ by simp only [hmp]⟩
    hF hpar (fun _ ↦ (FermionFock.basis n).ne_zero _)
    hvac r h2
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul (hm₁ v) (by exact_mod_cast Finset.card_le_univ s) (Nat.cast_nonneg _)
    ((abs_nonneg _).trans (hm₁ v))

/-- **Quarks as light as one likes compared with the hopping amplitude, at sufficiently strong
coupling.** For every `N ≥ 2`, every bound `t₀ > 0` of the hopping amplitudes and every `δ > 0`
there is `g₀ > 0` such that for all `g ≥ g₀`, all masses with `δ t₀ ≤ |m_v| ≤ m₁` and every period
`ℓ` the gap and the area law on the torus hold (`LGT.YangMills.HasTorusAreaLaw`), with the gap
`(3/4) δ t₀`. `g₀` depends on `N`, `t₀` and `δ` only. -/
theorem exists_forall_hasTorusAreaLaw {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {t₀ δ : ℝ} (ht₀ : 0 < t₀) (hδ : 0 < δ) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g, g₀ ≤ g → ∀ (m₁ : ℝ) (ℓ : ℕ),
      HasTorusAreaLaw μ T g t₀ (δ * t₀) m₁ ℓ := by
  have hC : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set C := fundamentalCasimir n
  set M := δ * t₀ with hM
  have hM0 : 0 < M := by positivity
  set A : ℝ := 1024 * Real.exp 1 * Fintype.card n with hA
  have hA0 : 0 < A := by positivity
  set K := A * t₀ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨1 + 1 / (2 * t₀) + 2 * M / C + 2 * K ^ 2 / (M * C) + 2 * (A * K ^ 4) / (M ^ 4 * C),
    by positivity, fun g hg m₁ ℓ ↦ ?_⟩
  have p1 : 0 < 1 / (2 * t₀) := by positivity
  have p2 : 0 < 2 * M / C := by positivity
  have p3 : 0 < 2 * K ^ 2 / (M * C) := by positivity
  have p4 : 0 < 2 * (A * K ^ 4) / (M ^ 4 * C) := by positivity
  have g1 : 1 ≤ g := by linarith
  have g0 : 0 < g := by linarith
  have hgg : g ≤ g ^ 2 := by nlinarith
  have h1 : 1 / (2 * g ^ 2) ≤ t₀ := by
    have h : 1 / (2 * t₀) ≤ g ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h ⊢
    linarith
  have h2 : 1 / (2 * g ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have key {u v : ℝ} (hv : 0 < v) (h : 2 * u / (v * C) ≤ g ^ 2) : u ≤ v * (g ^ 2 / 2 * C) := by
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine exists_fermionEntropy_le_torus_lightQuarks μ hT hTh m₁ g0.ne' hM0 ?_ ?_ ?_ ℓ
  · have h3 := key (u := M) one_pos (by rw [one_mul]; linarith)
    rwa [one_mul] at h3
  · rw [max_eq_right h1]
    exact key hM0 (by linarith)
  · rw [max_eq_right h1]
    refine le_trans ?_ (key (u := A * K ^ 4) (by positivity) (by linarith))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA0.le h2) (by positivity)

end YangMills

end LGT

end
