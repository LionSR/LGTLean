/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupExpansionPEPS
import LGTLean.States.PEPS.CutoffTranslations
import LGTLean.States.PEPS.SymmetricTensors

/-!
# Networks of symmetric tensors at strong coupling in any dimension

The tensor networks of `LGTLean/Examples/CompactGroupExpansionPEPS.lean` have gauge-invariant
states. By `LGT.PEPS.exists_isSymmetric_of_gaugeOp_eq` such a state is that of a network whose
tensors satisfy the local conditions of Zohar and Burrello (`LGT.PEPS.IsSymmetric`), with the bond
dimension multiplied by the square of the number of the states of a link. The network at the order
`M` of the expansion lives on the states of degree at most `4 M` in the matrix elements, of which
there are at most `(4 M + 1)^(2 N²)`, and these are invariant under the translations. So the
additional factor `(4 M + 1)^(4 N²)` is a power of the logarithm of `K/ε`
(`LGT.YangMills.exists_groundVector_symmetricNetwork_specialUnitary`).

The theorem is about strong coupling at a fixed lattice spacing; see the file above.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions PEPS

universe u v

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] {κ : Type v} [DecidableEq κ] {V : Type*} {E : Type u} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **`Ω` is within `ε` of the state of a network of symmetric tensors of bond dimension at most
`χ`**: there is a vector `φ` on finitely many states `s` of the links, within `ε` of `Ω`, that is a
multiple of the state of tensors on the vertices and the links that satisfy the local conditions
`LGT.PEPS.IsSymmetric`, for the translations `Lk`, `Rk` of a link and continuous unitary
representations `Ut`, `Uh` of the group on the virtual spaces. -/
def HasSymmetricNetwork (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (χ ε : ℝ)
    (Ω : ConfigL2 E κ) : Prop :=
  ∃ (s : Finset κ) (φ : Config (fun _ : E ↦ s) → ℂ) (F : E → Type (max u v))
    (_ : ∀ e, Fintype (F e)) (_ : ∀ e, DecidableEq (F e))
    (A : (v : V) → TNLean.Network.DependentBondNetwork.LocalConfig Λ.src Λ.dst F v → Unit → ℂ)
    (B : (e : E) → s → Matrix (F e) (F e) ℂ) (w : ℂ) (Lk Rk : G →* Matrix s s ℂ)
    (Ut Uh : (e : E) → G →* Matrix (F e) (F e) ℂ),
    (∀ x, φ x = w * gpeps Λ F A B (fun _ ↦ ()) x) ∧
    (∀ e, (Fintype.card (F e) : ℝ) ≤ χ) ∧
    (∀ g, Lk g = cutoffMatrix b s (leftHom D g)) ∧
    (∀ g, Rk g = cutoffMatrix b s (rightHom D g)) ∧
    PEPS.IsSymmetric Λ A B (fun _ ↦ (1 : G →* Matrix Unit Unit ℂ)) (fun _ ↦ Lk) (fun _ ↦ Rk)
      Ut Uh ∧
    (∀ e, Continuous (Ut e) ∧ Continuous (Uh e) ∧
      ∀ g, Ut e g ∈ unitaryGroup (F e) ℂ ∧ Uh e g ∈ unitaryGroup (F e) ℂ) ∧
    ‖finiteL2 (linkStates E s) φ - Ω‖ ≤ ε

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {f : κ → ℕ} {Λ : Lattice V E}

omit [TopologicalSpace G] [DecidableEq κ] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The states of degree at most `H` are finitely many. -/
theorem IsLinkDegree.finite_le (hf : IsLinkDegree b o f) (H : ℕ) : {k | f k ≤ H}.Finite := by
  by_contra h
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq h
    ((H + 2 * Fintype.card n ^ 2).choose (2 * Fintype.card n ^ 2) + 1)
  have h1 := hf.card_le H t fun k hk ↦ ht hk
  omega

/-- The states of degree at most `H` are invariant under the translations. -/
theorem IsLinkDegree.isInvariantStates (hf : IsLinkDegree b o f) (H : ℕ) :
    IsInvariantStates b (hf.finite_le H).toFinset where
  left g j hj i hi := hf.left g j i (by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hj hi
    omega)
  right g j hj i hi := hf.right g j i (by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hj hi
    omega)

omit [DecidableEq V] [DecidableEq E] in
/-- **The restriction of a network to other states of the links**: with the tensors of the links set
to zero on the states that are not in `s`. -/
theorem gpeps_extend (Λ : Lattice V E) {F : E → Type*} (s s' : Finset κ)
    (A : (v : V) → TNLean.Network.DependentBondNetwork.LocalConfig Λ.src Λ.dst F v → Unit → ℂ)
    (B : (e : E) → s → Matrix (F e) (F e) ℂ) (x : E → s') :
    gpeps Λ F A (fun e (k : s') ↦ if h : k.val ∈ s then B e ⟨k.val, h⟩ else 0) (fun _ ↦ ()) x =
      if h : ∀ e, (x e).val ∈ s then gpeps Λ F A B (fun _ ↦ ()) fun e ↦ ⟨(x e).val, h e⟩
        else 0 := by
  split_ifs with h
  · rw [gpeps, gpeps]
    congr 1
    funext e
    rw [dite_eq_left (h e)]
  · push Not at h
    obtain ⟨e, he⟩ := h
    rw [gpeps, contraction]
    refine finsum_eq_zero_of_forall_eq_zero fun β ↦ ?_
    rw [bondProd, Finset.prod_eq_zero (Finset.mem_univ e), zero_mul]
    rw [dite_eq_right he]
    rfl

/-- **The gauge-invariant networks on states of bounded degree have symmetric tensors**, with the
bond dimension multiplied by `(H + 1)^(4 N²)`. -/
theorem IsLinkBasis.hasSymmetricNetwork_of_hasHeightNetwork (hb : IsLinkBasis μ hD hU T b ev o c)
    (hf : IsLinkDegree b o f) {H : ℕ} {χ ε : ℝ} {Ω : ConfigL2 E κ} (hΩ : ‖Ω‖ = 1) (hε : ε < 1)
    (h : HasHeightNetwork b Λ f H χ ε Ω) :
    HasSymmetricNetwork b Λ (χ * ((H : ℝ) + 1) ^ (4 * Fintype.card n ^ 2)) ε Ω := by
  classical
  obtain ⟨s, φ, 𝓛, A, B, w, h1, h2, h3, h4, h5⟩ := h
  -- The states of degree at most `H`.
  set s' := (hf.finite_le H).toFinset with hs'
  have hs'mem : ∀ k, k ∈ s' ↔ f k ≤ H := fun k ↦ Set.Finite.mem_toFinset _
  set B' : (e : E) → s' → Matrix (ClusterBond 𝓛 e) (ClusterBond 𝓛 e) ℂ := fun e k ↦
    if h : k.val ∈ s then B e ⟨k.val, h⟩ else 0
  set φ' : Config (fun _ : E ↦ s') → ℂ := fun x ↦ w * gpeps Λ (ClusterBond 𝓛) A B' (fun _ ↦ ()) x
    with hφ'
  have hφφ : finiteL2 (linkStates E s') φ' = finiteL2 (linkStates E s) φ := by
    ext y
    by_cases hy : ∃ x, linkStates E s x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [finiteL2_apply]
      by_cases hy' : ∃ x', linkStates E s' x' = linkStates E s x
      · obtain ⟨x', hx'⟩ := hy'
        have h6 : ∀ e, (x' e).val = (x e).val := fun e ↦ congrFun hx' e
        have h7 : ∀ e, (x' e).val ∈ s := fun e ↦ h6 e ▸ (x e).property
        rw [← hx', finiteL2_apply, hφ']
        dsimp only
        rw [gpeps_extend, dite_eq_left h7, h1]
        congr 2
        exact funext fun e ↦ Subtype.ext (h6 e)
      · rw [finiteL2_apply_of_notMem _ _ fun x' hx' ↦ hy' ⟨x', hx'⟩]
        by_contra h6
        have h7 := h4 x (Ne.symm h6)
        exact hy' ⟨fun e ↦ ⟨(x e).val, (hs'mem _).2 (h7 e)⟩, rfl⟩
    · rw [finiteL2_apply_of_notMem _ _ fun x hx ↦ hy ⟨x, hx⟩]
      by_cases hy' : ∃ x', linkStates E s' x' = y
      · obtain ⟨x', rfl⟩ := hy'
        rw [finiteL2_apply, hφ']
        dsimp only
        rw [gpeps_extend, dite_eq_right fun h7 ↦ hy ⟨fun e ↦ ⟨(x' e).val, h7 e⟩, rfl⟩, mul_zero]
      · rw [finiteL2_apply_of_notMem _ _ fun x hx ↦ hy' ⟨x, hx⟩]
  have hw : w ≠ 0 := by
    rintro rfl
    have h6 : finiteL2 (linkStates E s) φ = 0 := by
      simp only [finiteL2, h1, zero_mul, zero_smul, Finset.sum_const_zero]
    rw [h6, zero_sub, norm_neg, hΩ] at h5
    linarith
  -- The state of the network is gauge invariant.
  have hinv' := hf.isInvariantStates H
  obtain ⟨Lk, Rk, hL1, hR1, hL2, hR2, hL3, hR3, hLR⟩ := hb.exists_cutoffTranslations hinv'
  have hbox : ∀ ψ : EuclideanSpace ℂ (Config fun _ : E ↦ s'),
      boxIncl (boxConfig fun _ : E ↦ s') ψ = finiteL2 (linkStates E s') ψ := fun ψ ↦ by
    ext y
    by_cases hy : y ∈ Set.range (boxConfig fun _ : E ↦ s')
    · obtain ⟨x, rfl⟩ := hy
      rw [boxIncl_apply_self]
      exact (finiteL2_apply (linkStates E s') _ x).symm
    · rw [boxIncl_apply_of_notMem _ ψ hy]
      exact (finiteL2_apply_of_notMem (linkStates E s') _ fun x hx ↦ hy ⟨x, hx⟩).symm
  have hinv (k : V → G) : PEPS.gaugeOp Λ (fun _ ↦ (1 : G →* Matrix Unit Unit ℂ))
      (fun _ ↦ Lk) (fun _ ↦ Rk) k (gpeps Λ (ClusterBond 𝓛) A B') =
      gpeps Λ (ClusterBond 𝓛) A B' := by
    have h6 : (fun _ x ↦ (WithLp.toLp 2 (w⁻¹ • φ') : EuclideanSpace ℂ _) x) =
        gpeps Λ (ClusterBond 𝓛) A B' := by
      funext σ x
      change w⁻¹ * (w * gpeps Λ (ClusterBond 𝓛) A B' (fun _ ↦ ()) x) = _
      rw [inv_mul_cancel_left₀ hw]
    rw [← h6]
    refine (hb.forall_gaugeOp_iff Λ hinv' hL1 hR1 (WithLp.toLp 2 (w⁻¹ • φ'))).2 (fun v g ↦ ?_) k
    have h7 : finiteL2 (linkStates E s') (w⁻¹ • φ') = w⁻¹ • finiteL2 (linkStates E s') φ' := by
      simp only [finiteL2, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    rw [hbox]
    change vertexGaugeL2 b Λ v g (finiteL2 (linkStates E s') (w⁻¹ • φ')) =
      finiteL2 (linkStates E s') (w⁻¹ • φ')
    rw [h7, map_smul, hφφ, h3]
  obtain ⟨A', B'', Ut, Uh, h10, h11, h12⟩ := PEPS.exists_isSymmetric_of_gaugeOp_eq Λ
    (Q := fun _ ↦ (1 : G →* Matrix Unit Unit ℂ)) (Lk := fun _ ↦ Lk) (Rk := fun _ ↦ Rk)
    (fun _ ↦ continuous_const) (fun _ ↦ hL2) (fun _ ↦ hR2) (fun _ ↦ hLR) (fun _ ↦ hL3)
    (fun _ ↦ hR3) hinv
  refine ⟨s', φ', SymBond (ClusterBond 𝓛) fun _ ↦ ↥s', fun _ ↦ instFintypeProd _ _,
    fun _ a b ↦ instDecidableEqProd a b, A', B'', w,
    Lk, Rk, Ut, Uh, fun x ↦ by rw [h10], fun e ↦ ?_, hL1, hR1, h11, h12, by rwa [hφφ]⟩
  have hcard : (Fintype.card ↥s' : ℝ) ≤ ((H : ℝ) + 1) ^ (2 * Fintype.card n ^ 2) := by
    rw [Fintype.card_coe]
    have h13 := (hf.card_le H s' fun k hk ↦ (hs'mem k).1 hk).trans
      (Nat.choose_add_le_add_one_pow _ _)
    exact_mod_cast h13
  have hχ : 0 ≤ χ := (Nat.cast_nonneg _).trans (h2 e)
  rw [Fintype.card_prod, Fintype.card_prod]
  push_cast
  calc _ ≤ χ * (((H : ℝ) + 1) ^ (2 * Fintype.card n ^ 2) *
        ((H : ℝ) + 1) ^ (2 * Fintype.card n ^ 2)) := by
        gcongr
        exact h2 e
    _ = _ := by
        rw [← pow_add]
        congr 2
        ring

/-- The maximal degree of the states of the links in the network for the accuracy `ε`, on a lattice
with `K` links: `4 (⌈log (K/ε) / log lam⌉ - 1)`. -/
def networkDegree (K : ℕ) (lam ε : ℝ) : ℕ := 4 * (⌈Real.log (K / ε) / Real.log lam⌉₊ - 1)

/-- **Networks of symmetric tensors for `SU(N)` at strong coupling on any finite lattice, to any
accuracy and without a cutoff.** Under the assumptions of
`LGT.YangMills.exists_groundVector_network_specialUnitary`, `400 e d (3 d + 1) N lam ≤ g⁴ C_F` with
`lam > 1`, there are a normalized gauge-invariant ground vector `Ω` with the gap `(2/5) g² C_F` and,
for every `0 < ε < 1`, a vector within `ε` of `Ω` that is a multiple of the state of a network of
**symmetric** tensors on the vertices and links of the lattice, of bond dimension at most

`(1 + 2 (K/ε)^w) (H + 1)^(4 N²)`, `w = log (64 e⁵ d (N² + 1)⁴) / log lam`,

with `K` the number of the links and `H = 4 (⌈log (K/ε) / log lam⌉ - 1)`. -/
theorem exists_groundVector_symmetricNetwork_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T) :
    ∃ (κ : Type) (_ : DecidableEq κ) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n)))
      (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
        {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {d : ℕ} {g lam : ℝ},
        (∀ p, (plaq p).2.linkList.Nodup) → (∀ p, (plaq p).2.links.card = 4) → 1 ≤ d →
        (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) → 1 < lam →
        400 * Real.exp 1 * d * (3 * d + 1) * Fintype.card n * lam ≤
          g ^ 4 * fundamentalCasimir n →
        ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), hb.IsNetworkGroundVector Λ (fun _ ↦ g ^ 2 / 2) plaq
          (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) (g ^ 2 / 2 * fundamentalCasimir n)
          (fun ε ↦ 1 + 2 * (Fintype.card E / ε) ^ networkExponent n d lam) Ω E₀ ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 → HasSymmetricNetwork b Λ
            ((1 + 2 * (Fintype.card E / ε) ^ networkExponent n d lam) *
              ((networkDegree (Fintype.card E) lam ε : ℝ) + 1) ^ (4 * Fintype.card n ^ 2)) ε Ω := by
  classical
  obtain ⟨κ, b, ev, o, f, hb, hf, H⟩ := exists_groundVector_heightNetwork_specialUnitary μ hT
  refine ⟨κ, inferInstance, b, ev, o, hb,
    fun {V E P} _ _ _ _ _ {Λ plaq d g lam} hp h4 hd1 hd hlam hg ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2⟩ := H hp h4 hd1 hd hlam hg
  exact ⟨Ω, E₀, h1, fun ε hε hε1 ↦
    hb.hasSymmetricNetwork_of_hasHeightNetwork hf h1.norm_eq_one hε1 (h2 ε hε hε1.le)⟩

/-- **Networks of symmetric tensors for `SU(N)` at strong coupling on the hypercubic lattices of
dimension `D ≥ 2`**, open for every `L` and periodic for `L ≥ 2`, if
`800 e (D - 1) (6 D - 5) N lam ≤ g⁴ C_F`, `lam > 1`. With `K` the number of the links, at most
`D L^D`, the bond dimension for the accuracy `ε` is at most `(1 + 2 (K/ε)^w) (H + 1)^(4 N²)`,
`w = log (128 e⁵ (D - 1) (N² + 1)⁴) / log lam` and `H = 4 (⌈log (K/ε) / log lam⌉ - 1)`. -/
theorem exists_groundVector_symmetricNetwork_hypercubic {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T) :
    ∃ (κ : Type) (_ : DecidableEq κ) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n)))
      (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {D : ℕ} {g lam : ℝ}, 2 ≤ D → 1 < lam →
        800 * Real.exp 1 * ((D : ℝ) - 1) * (6 * D - 5) * Fintype.card n * lam ≤
          g ^ 4 * fundamentalCasimir n →
        (∀ L : ℕ, ∃ (Ω : ConfigL2 (HypercubicOpenLink L D) κ) (E₀ : ℝ),
          hb.IsNetworkGroundVector (hypercubicOpen L D) (fun _ ↦ g ^ 2 / 2)
            (hypercubicOpenSquares L D) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
            (g ^ 2 / 2 * fundamentalCasimir n) (fun ε ↦ 1 + 2 *
              (Fintype.card (HypercubicOpenLink L D) / ε) ^ networkExponent n (2 * (D - 1)) lam)
            Ω E₀ ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 → HasSymmetricNetwork b (hypercubicOpen L D)
            ((1 + 2 * (Fintype.card (HypercubicOpenLink L D) / ε) ^
              networkExponent n (2 * (D - 1)) lam) *
              ((networkDegree (Fintype.card (HypercubicOpenLink L D)) lam ε : ℝ) + 1) ^
                (4 * Fintype.card n ^ 2)) ε Ω) ∧
        ∀ (L : ℕ) [NeZero L], 2 ≤ L →
          ∃ (Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (E₀ : ℝ),
            hb.IsNetworkGroundVector (hypercubicTorus L D) (fun _ ↦ g ^ 2 / 2)
              (hypercubicSquares L D) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
              (g ^ 2 / 2 * fundamentalCasimir n) (fun ε ↦ 1 + 2 *
                (Fintype.card ((Fin D → ZMod L) × Fin D) / ε) ^
                  networkExponent n (2 * (D - 1)) lam) Ω E₀ ∧
            ∀ ε : ℝ, 0 < ε → ε < 1 → HasSymmetricNetwork b (hypercubicTorus L D)
              ((1 + 2 * (Fintype.card ((Fin D → ZMod L) × Fin D) / ε) ^
                networkExponent n (2 * (D - 1)) lam) *
                ((networkDegree (Fintype.card ((Fin D → ZMod L) × Fin D)) lam ε : ℝ) + 1) ^
                  (4 * Fintype.card n ^ 2)) ε Ω := by
  obtain ⟨κ, i, b, ev, o, hb, H⟩ := exists_groundVector_symmetricNetwork_specialUnitary μ hT
  refine ⟨κ, i, b, ev, o, hb, fun {D g lam} hD hlam hg ↦ ?_⟩
  have hg' : 400 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * (3 * ((2 * (D - 1) : ℕ) : ℝ) + 1) *
      Fintype.card n * lam ≤ g ^ 4 * fundamentalCasimir n := by
    refine le_trans (le_of_eq ?_) hg
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  refine ⟨fun L ↦ ?_, fun L _ hL ↦ ?_⟩
  · exact H (Λ := hypercubicOpen L D) (plaq := hypercubicOpenSquares L D)
      (fun p ↦ Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicOpenPlaquette p.val).trans
        (by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length])))
      (fun p ↦ card_links_hypercubicOpenPlaquette p.val) (by omega)
      card_filter_mem_links_hypercubicOpenSquares_le hlam hg'
  · have _ : Fact (1 < L) := ⟨hL⟩
    exact H (Λ := hypercubicTorus L D) (plaq := hypercubicSquares L D)
      (fun p ↦ Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicSquares p).trans
        (by simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length])))
      card_links_hypercubicSquares (by omega) card_filter_mem_links_hypercubicSquares_le hlam hg'

end YangMills

end LGT

end
