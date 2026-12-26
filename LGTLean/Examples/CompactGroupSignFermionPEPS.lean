/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionPEPS
import LGTLean.Examples.CompactGroupSignFermionPlanar
import LGTLean.Models.YangMills.SignCoisometry
import LGTLean.States.PEPS.Fermionic.SumNetwork

/-!
# Fermionic projected entangled pair states for groups without a parity element

`LGTLean/Examples/CompactGroupFermionPhysicalGapPEPS.lean` finds a gauge-invariant fermionic
projected entangled pair state near a ground state with a gap on the gauge-invariant states, for a
group with an element that acts as the parity of the fermions. `SU(3)` has none. This file proves
the theorem for the groups on which `(g, s) ↦ s` is a representative function of `G × ℤ₂`
(`LGT.RepFunctions.HasSign`), among them `SU(N)` with odd `N`, **in every parity sector**.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_sector_gap`). Let `Ψ` be a
gauge-invariant ground state in the parity sector of the signs `σ_v`, with a gap `Δ > 0` on the
gauge-invariant states of this sector, and let the electric energy of every link be larger than `ε`
with probability at most `1/4`. Let the states of a vertex `v` be labelled by sets `x_v(S)` of modes
such that the parity of the fermions is `σ_v (-1)^{|x_v(S)|}`. Then `Ψ` is within `3/(L + 1)` of a
gauge-invariant fermionic projected entangled pair state with the physical modes of the labels and
bond spaces of dimension at most `A (L + 1)^w`
(`LGT.YangMills.MatterSites.HasLabelledFermionicPEPS`).

**The even sector.** For the fermions of `LGT.FermionFock.matter` the parity is `(-1)^{|S|}`. With
`σ_v = 1` for all `v` the labels are the occupied modes `S`. The states of the sector have an even
number of fermions on every connected component of the lattice.

**The other sectors.** The networks have even tensors, so their states have an even number of
fermions. For an odd number let the vertices of a set `Q` carry **one more mode that is always
occupied** (`LGT.YangMills.MatterSites.addMode`), and let `σ_v = -1` for `v` in `Q`. Then the parity
of the fermions on a connected component is that of the number of the vertices of `Q` there, and
`Ψ` with the additional fermions is near a network with even tensors. For one baryon of `SU(3)` one
vertex is enough, and it can be any vertex. Without the additional mode, this is a network with an
odd tensor at each vertex of `Q`; this last reading is not formalized.

**Both properties of `Ψ` are hypotheses**, as for the area law in
`LGTLean/Examples/PlacedFermionAreaLaw.lean`. The exponent `w` is very large.

*Proof.* The state `W J Ψ` of the theory of `G × ℤ₂` without strings is a ground state of a planar
Hamiltonian with a gap on the functions that a planar symmetry fixes
(`LGT.YangMills.IsLinkBasis.exists_planar_of_sector_gap`). So it is near a projected entangled pair
state, which may be taken invariant under the gauge transformations of `G × ℤ₂`, and the sign `W`
turns it into a fermionic one near `J Ψ` (`LGT.YangMills.MatterSites.HasGaussPEPS.fermionic`). The
network need not be free of flux. The adjoint of `J` sums over the auxiliary field `ε`. A link is a
physical index of the vertex where it begins, so **the sum over `ε` is a sum over physical indices,
and it is again a fermionic network with the same virtual modes**, whose tensors are the sums of the
tensors (`LGT.FermionicPEPS.projectedState_sumNetwork`). It is normalized at the cost of a factor
two in the distance (`LGT.YangMills.MatterSites.HasLabelledFermionicPEPS.of_signIsometry`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open LGT.PEPS LGT.FermionicPEPS
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem MatterLattice

namespace MatterSites

section Transform

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  {D : G →* Matrix n' n' ℂ} {κ : Type*} {n : Type*} [Fintype n] [LinearOrder n] {Mm : Type*}
  [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ} {h : HasSign D} {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis (Finset n) ℂ Mm} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {o : κ}
  {μ₀ : Finset n} {τ : Vertex L → Module.End ℂ Mm} {q : Vertex L → Finset n → ℂ} {σ : Vertex L → ℂ}

omit [Fintype n] [LinearOrder n] in
theorem addSign_joinConfig (ε : Link L → Bool) (l : Link L → κ) (S : Vertex L → Finset n) :
    addSign ε (joinConfig o μ₀ l S) = joinConfig (o, false) μ₀ (fun e ↦ (l e, ε e)) S :=
  funext fun s ↦ by rcases s with e | v <;> rfl

omit [Fintype n] [LinearOrder n] in
theorem idleValue_addSign (ε : Link L → Bool) (k : Link L ⊕ Vertex L → κ × Finset n)
    (s : Link L ⊕ Vertex L) (hk : idleValue (o, false) μ₀ s (addSign ε k) = 1) :
    idleValue o μ₀ s k = 1 := by
  rw [idleValue_eq_one_iff] at hk ⊢
  rcases s with e | v
  · exact hk
  · exact congrArg Prod.fst hk

/-- **From a network of the theory of `G × ℤ₂` near `J Ψ` to one of the theory of `G` near `Ψ`.**
The sum over the auxiliary field is a sum over physical indices, so that the bond spaces are the
same. The distance is doubled by the normalization. -/
theorem HasLabelledFermionicPEPS.of_signIsometry {n₁ : Type*} [Fintype n₁] [LinearOrder n₁]
    {x : Vertex L → Finset n → Finset n₁} (hF : IsFermionMatter bm matter τ q)
    (hσ : ∀ v, σ v * σ v = 1) (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {st : Finset (κ × Finset n)}
    {st' : Finset ((κ × Bool) × Finset n)} (hst : ∀ y ∈ st', (y.1.1, y.2) ∈ st) {r : Vertex L ↪ ℕ}
    {Dmax ε : ℝ} (hε : ε < 1) {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} (hΨ : ‖Ψ‖ = 1)
    (hsec : Ψ ∈ paritySector κ (squareLinks L) σ q)
    (H : HasLabelledFermionicPEPS x (signBasis h b) bm (signMatter hF.string hσ) (o, false) μ₀ st' r
      Dmax ε
      (signIsometry κ (squareLinks L) σ q Ψ)) :
    HasLabelledFermionicPEPS x b bm matter o μ₀ st r Dmax (2 * ε) Ψ := by
  classical
  let _ := rankOrder r
  let _ := squareBondOrder L
  obtain ⟨χ, y, N, T, -, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hσr := star_eq_of_sign hσ
  set χ₀ := signCoisometry κ (squareLinks L) σ q χ with hχ₀
  set c : ℂ := (((√(closedCard (squareLinks L)))⁻¹ : ℝ) : ℂ) with hc
  have hval : ∀ k, χ₀ k = c * ∑ δ : Link L → Bool, χ (addSign δ k) :=
    signCoisometry_apply_of_invariant hF.string hσ hF.string_apply hF.isAdjoint_string hσr hl hr
      hF.unitary hq2 h3
  have hsupp : ∀ k, χ₀ k ≠ 0 → ∃ δ, χ (addSign δ k) ≠ 0 := fun k hk ↦ by
    rw [hval] at hk
    obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hk)
    exact ⟨δ, hδ⟩
  -- the distance and the norm
  have hdist : ‖Ψ - χ₀‖ ≤ ε := by
    have h10 : Ψ - χ₀ = signCoisometry κ (squareLinks L) σ q
        (signIsometry κ (squareLinks L) σ q Ψ - χ) := by
      rw [map_sub, signCoisometry_signIsometry hsec]
    rw [h10]
    exact (norm_signCoisometry_le _).trans h2
  have hnorm : |1 - ‖χ₀‖| ≤ ε := by
    rw [← hΨ]
    exact (abs_norm_sub_norm_le _ _).trans hdist
  have hpos : 0 < ‖χ₀‖ := by linarith [(abs_le.1 hnorm).2]
  set w₀ : ℂ := ((‖χ₀‖⁻¹ : ℝ) : ℂ) with hw
  have hx0 : ‖w₀‖ = ‖χ₀‖⁻¹ := by
    rw [hw, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have hxval : ∀ k, (w₀ • χ₀) k = w₀ * χ₀ k := fun k ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨w₀ • χ₀, w₀ * c * y, N,
    fun l ↦ sumNetwork (squareLinks L).src fun δ ↦ T fun e ↦ (l e, δ e),
    ?_, ?_, fun g ↦ ?_, fun k s hk ↦ ?_, fun k hk s ↦ ?_, h6, fun l l' v hv ↦ ?_, fun l l' ↦ ?_,
    fun l ↦ ?_⟩
  · rw [norm_smul, hx0, inv_mul_cancel₀ hpos.ne']
  · have h10 : ‖χ₀ - w₀ • χ₀‖ ≤ ε := by
      have h11 : χ₀ - w₀ • χ₀ = (1 - w₀) • χ₀ := by rw [sub_smul, one_smul]
      have h12 : ‖(1 : ℂ) - w₀‖ = |1 - ‖χ₀‖⁻¹| := by
        rw [hw, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [h11, norm_smul, h12]
      nth_rw 2 [← abs_of_pos hpos]
      rwa [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hpos.ne', abs_sub_comm]
    calc _ = ‖(Ψ - χ₀) + (χ₀ - w₀ • χ₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ε + ε := (norm_add_le _ _).trans (add_le_add hdist h10)
      _ = _ := (two_mul ε).symm
  · rw [map_smul, hχ₀, gaugeL2_signCoisometry (h := h) hF.string hσ hF.string_apply
      hF.isAdjoint_string hσr hl hr hF.unitary, h3]
  · rw [hxval]
    by_contra h10
    obtain ⟨δ, hδ⟩ := hsupp k (right_ne_zero_of_mul h10)
    refine hk (idleValue_addSign δ k s ?_)
    by_contra h11
    exact hδ (h4 _ s h11)
  · rw [hxval] at hk
    obtain ⟨δ, hδ⟩ := hsupp k (right_ne_zero_of_mul hk)
    exact hst _ (h5 _ hδ s)
  · refine Finset.sum_congr rfl fun δ _ ↦ h7 _ _ v fun e he ↦ ?_
    rw [hv e he]
  · exact h8 _ _
  · rw [projectedState_sumNetwork (fun δ δ' v hv ↦ h7 _ _ v fun e he ↦ by rw [hv e he])
      fun _ _ ↦ h8 _ _, Finset.smul_sum]
    have h10 : ∀ S : Vertex L → Finset n, (w₀ • χ₀) (joinConfig o μ₀ l S) =
        ∑ δ : Link L → Bool, w₀ * c * χ (joinConfig (o, false) μ₀ (fun e ↦ (l e, δ e)) S) := by
      intro S
      rw [hxval, hval, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun δ _ ↦ by rw [addSign_joinConfig]
    simp only [h10, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simp only [mul_smul, ← Finset.smul_sum]
    rw [h9]

end Transform

/-- **The occupied modes with one more mode at the vertices of `Q`**, the largest one, which is
always occupied there. -/
def addMode {V n : Type*} [DecidableEq V] [DecidableEq n] (Q : Finset V) (v : V) (S : Finset n) :
    Finset (WithTop n) :=
  if v ∈ Q then insert ⊤ (S.map Function.Embedding.coeWithTop) else
    S.map Function.Embedding.coeWithTop

theorem addMode_injective {V n : Type*} [DecidableEq V] [DecidableEq n] (Q : Finset V) (v : V) :
    Function.Injective (addMode (n := n) Q v) := fun S S' h ↦ by
  ext a
  have h1 : ∀ T : Finset n, (a : WithTop n) ∈ addMode Q v T ↔ a ∈ T := fun T ↦ by
    unfold addMode
    split_ifs <;> simp
  rw [← h1, h, h1]

theorem card_addMode {V n : Type*} [DecidableEq V] [DecidableEq n] (Q : Finset V) (v : V)
    (S : Finset n) : (addMode Q v S).card = S.card + if v ∈ Q then 1 else 0 := by
  unfold addMode
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  · rw [Finset.card_map, add_zero]

/-- The states of a site of the enlarged theory below a height give states of the theory of `G`. -/
theorem mem_states_of_enlarged {κ m : Type*} {f : κ → ℕ} {N : ℕ} {x : (κ × Bool) × m}
    (hx : x ∈ states (fun x : (κ × Bool) × m ↦ f x.1.1) N) :
    (x.1.1, x.2) ∈ states (fun x : κ × m ↦ f x.1) N := by
  have h1 := le_of_mem_states hx
  have h2 : {x : (κ × Bool) × m | f x.1.1 ≤ N}.Finite := by
    by_contra h0
    simp [states, h0] at hx
  have h3 : {x : κ × m | f x.1 ≤ N}.Finite :=
    (h2.image fun x : (κ × Bool) × m ↦ (x.1.1, x.2)).subset
      fun y hy ↦ ⟨((y.1, false), y.2), hy, rfl⟩
  simpa [states, h3] using h1

/-- **Ground states with fermions are near gauge-invariant fermionic projected entangled pair
states, for a group without a parity element, from a gap on the gauge-invariant states of one parity
sector.** Let the sign be a representative function of `G × ℤ₂` (`LGT.RepFunctions.HasSign`), as for
`SU(N)` with odd `N`, let `b` be an orthonormal basis of eigenvectors of the electric energy of a
link, and let the states of a vertex be labelled by the occupied modes `S`. For all bounds
`0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every `ε` there are `C > 0`, `K`, `h₀`, `A` and `w`
with the following property. Let `L ≥ 1`, let the couplings and the matter satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), let the matter be canonical fermions
(`LGT.YangMills.MatterSites.IsFermionMatter`) whose parity at the vertex `v` is
`σ_v (-1)^{|x_v(S)|}` with signs `σ_v` and injective maps `x_v` to sets of modes, and let `r` be any
order of the vertices. Let `Ψ` be a normalized eigenvector of
the Hamiltonian in the space of the physical states of the sector of the signs `σ_v`
(`LGT.YangMills.MatterSites.paritySector`), with

* a gap `Δ` **on the physical states of the sector**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then `Ψ` is within `3/(L + 1)` of a vector as in
`LGT.YangMills.MatterSites.HasLabelledFermionicPEPS`, on the states of the links with
`E² ≤ C ((K + 1) ⌈log (L + 1 + h₀)⌉ + K)²`, with bond spaces of
dimension at most `A (L + 1)^w`.

**Both properties of `Ψ` are hypotheses.** -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_sector_gap {G : Type*}
    [Group G] {n' : Type*} [Fintype n'] [DecidableEq n'] {D : G →* Matrix n' n' ℂ} {κ n : Type*}
    [Fintype n] [LinearOrder n] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n' ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (hsign : HasSign D) (bm : Module.Basis (Finset n) ℂ Mm)
    (μ₀ : Finset n) {n₁ : Type*} [Fintype n₁] [LinearOrder n₁]
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ (C : ℝ) (K h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → Finset n → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {q : Vertex L → Finset n → ℂ} {σ : Vertex L → ℂ} {x : Vertex L → Finset n → Finset n₁}
      {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} {E₀ : ℝ}, 1 ≤ L →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      (∀ v, σ v * σ v = 1) → (∀ v, Function.Injective (x v)) →
      (∀ v S, q v S = σ v * (-1) ^ (x v S).card) → ∀ r : Vertex L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀ ⊓
          paritySector κ (squareLinks L) σ q) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        Ψ E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × Finset n | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤
        1 / 4) →
      HasLabelledFermionicPEPS x b bm matter o μ₀
        (states (fun x : κ × Finset n ↦ casimirHeight C (ev x.1))
          ((K + 1) * uniformHeight (L + 1 + h₀) + K))
        r (A * ((L + 1 : ℕ) : ℝ) ^ w) (3 / (L + 1 : ℕ)) Ψ := by
  classical
  obtain ⟨C, hC, -, H₁⟩ := hb.exists_planar_of_sector_gap hT hTh hsign bm μ₀
  obtain ⟨𝔅, m₀, hR, H₁⟩ := H₁ (M₁ := M₁) ha₀ ha₁ hB ε
  -- the number of the states of a site of the enlarged theory
  obtain ⟨K₁, hK₁⟩ := hb.exists_card_states_le hT hC
  set d : ℕ := 4 * Fintype.card n' ^ 2 with hd
  set K₀ : ℝ := K₁ * 2 * Fintype.card (Finset n) with hK₀
  have hKs (N : ℕ) : ((states (fun x : (κ × Bool) × Finset n ↦ casimirHeight C (ev x.1.1)) N).card :
      ℝ) ≤ K₀ * Real.exp (d * N) := by
    have h1 := card_states_fst_le (m := Finset n) (M := N)
      (f := fun x : κ × Bool ↦ casimirHeight C (ev x.1))
    have h2 := card_states_fst_le (m := Bool) (M := N) (f := fun k ↦ casimirHeight C (ev k))
    rw [Fintype.card_bool] at h2
    have h3 : ((states (fun x : (κ × Bool) × Finset n ↦ casimirHeight C (ev x.1.1)) N).card : ℝ) ≤
        ((states (fun k ↦ casimirHeight C (ev k)) N).card : ℝ) * 2 * Fintype.card (Finset n) := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
    calc _ ≤ _ := h3
      _ ≤ K₁ * Real.exp (d * N) * 2 * Fintype.card (Finset n) := by
        gcongr
        exact hK₁ N
      _ = _ := by ring
  obtain ⟨K, h₀, A, w, hA, hw, H⟩ := exists_hasNearbySitePEPS_of_height_le 𝔅 (by omega) (max B M₁)
    (2 * max (loopProducts (Fintype.card n')) 1) hΔ m₀ 3 K₀ d
  set W : ℝ := max (K₀ * Real.exp (d * K)) 1 * (Real.exp 1 * (1 + h₀)) ^ (d * (K + 1)) with hW
  have hW0 : 0 < W := by positivity
  refine ⟨C, K, h₀, 4 * (W ^ 6 * A), 6 * (d * (K + 1) : ℕ) + w, hC, by positivity, by positivity,
    fun {L matter a β t M τ q σ x Ψ E₀} hL h hF hσ hx hqσ r hΨ hε ↦ ?_⟩
  obtain ⟨Tm, S, u, 𝒰, Sg, hP, hprod, hU', hgap, hcut, hphys⟩ := H₁ h hF hσ r r hΨ hε
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hl' := isAdjoint_leftHom_signBasis hsign hl
  have hr' := isAdjoint_rightHom_signBasis hsign hr
  have hs : ∀ k : κ × Bool, leftHom (z2Rep D) (1, -1) (signBasis hsign b k) =
      (if k.2 then (-1 : ℂ) else 1) • signBasis hsign b k :=
    fun k ↦ leftHom_signBasis hsign b k.1 k.2
  have hF' := isFermionic_enlarged hF hσ
  have hM' := (h.enlarge hF hσ).unitary
  set Ω := orderSignL2 (signBasis hsign b) bm (squareLinks L) (signMatter hF.string hσ) (1, -1) r
    (reorderL2 (signBasis hsign b) bm (squareLinks L) (signMatter hF.string hσ) τ r r
      (signIsometry κ (squareLinks L) σ q Ψ)) with hΩ
  have h1 : ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
      ↥(states (fun x : (κ × Bool) × Finset n ↦ casimirHeight C (ev x.1.1))
        ((K + 1) * uniformHeight (L + 1 + h₀) + K))) ↪
      Fin (Fintype.card (states (fun x : (κ × Bool) × Finset n ↦ casimirHeight C (ev x.1.1))
        ((K + 1) * uniformHeight (L + 1 + h₀) + K)) ^ 3),
      HasGaussPEPS (signBasis hsign b) bm (signMatter hF.string hσ) (o, false) μ₀ j (W ^ 6 * A)
        (6 * (d * (K + 1) : ℕ) + w) (3 / (2 * (L + 1 : ℕ))) Ω := fun j ↦ by
    have hnear := H (L := L + 1) (vtx := siteVertex) (by omega) card_siteVertex_le hP hprod hKs hU'
      hgap hcut (IsIdle (o, false) μ₀) (isIdle_of_ne_zero hphys.2) j
    refine hasGaussPEPS_of_nearby_of_translate (ev := fun x : κ × Bool ↦ ev x.1)
      (F := casimirHeight C) hl' hr' (eq_of_translate_signBasis hsign
        (eq_of_translate_ne_zero hT hb.casimir_eq)) hM' hL hA.le
      (card_le_of_card_states_le (by omega) ((hKs _).trans (le_of_eq ?_))) hgap.norm_eq_one
      hphys.1 hphys.2 hnear
    rw [mul_assoc K₀, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have h2 := HasGaussPEPS.labelledFermionic hx hL h1 hF' hs (fun v S ↦ by rw [hF.string_apply, hqσ])
    hl' hr'
    hM' r
  -- the order does not change
  have h3 : orderSignL2 (signBasis hsign b) bm (squareLinks L) (signMatter hF.string hσ) (1, -1) r Ω
      = signIsometry κ (squareLinks L) σ q Ψ := by
    let _ := rankOrder r
    have h4 : orderSignL2 (signBasis hsign b) bm (squareLinks L) (signMatter hF.string hσ) (1, -1)
        r Ω = reorderL2 (signBasis hsign b) bm (squareLinks L) (signMatter hF.string hσ) τ r r
          (signIsometry κ (squareLinks L) σ q Ψ) :=
      signL2_signL2 hF'.mul_self hs hl' _
    have h5 : invertedPairs r r = ∅ := by
      refine Finset.image_eq_empty.2 (Finset.filter_eq_empty_iff.2 fun p _ hp ↦ ?_)
      omega
    rw [h4]
    refine lp.ext (funext fun k ↦ ?_)
    rw [reorderL2_apply hF.string_apply (fun v ↦ (hF.string v).mul_self) hF.isAdjoint_string,
      orderValue, h5]
    simp [pairSignValue]
  rw [h3] at h2
  have hLR : (2 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hL
  have h6 := HasLabelledFermionicPEPS.of_signIsometry hF hσ hl hr
    (st := states (fun x : κ × Finset n ↦ casimirHeight C (ev x.1))
      ((K + 1) * uniformHeight (L + 1 + h₀) + K))
    (fun x hx ↦ mem_states_of_enlarged (f := fun k ↦ casimirHeight C (ev k)) hx)
    (by rw [div_lt_one (by positivity)]; linarith) hΨ.norm_eq_one hΨ.mem.2 h2
  have h7 : 2 * (3 / (2 * ((L + 1 : ℕ) : ℝ))) = 3 / ((L + 1 : ℕ) : ℝ) := by
    field_simp
  rwa [h7, ← mul_assoc] at h6

end MatterSites

end YangMills

end LGT

end
