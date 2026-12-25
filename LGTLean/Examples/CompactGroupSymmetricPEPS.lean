/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupPEPS
import LGTLean.States.PEPS.CutoffTranslations
import LGTLean.States.PEPS.LinkTensors
import LGTLean.States.PEPS.SymmetricTensors

/-!
# Gapped ground states of a compact gauge group have networks of symmetric tensors

`LGTLean/Examples/CompactGroupPEPS.lean` approximates the gapped ground states of the pure gauge
theory of a compact matrix group on the `L × L` square lattice by projected entangled pair states
whose *vector* is gauge invariant. Here **every tensor is symmetric**: the network has a tensor at
every vertex and on every link, with unitary representations of the group on the virtual legs, and
satisfies the local conditions of Zohar and Burrello (`LGT.PEPS.IsSymmetric`). A vertex tensor is an
invariant vector of the product of the representations on its legs, and the translations of a link
move to the two virtual legs of the link. This is the form of the networks of arXiv:1511.08426 for
the pure theory. The bond dimensions are at most a power of `L`.

* `LGT.YangMills.IsLinkBasis.hasSymmetricPEPS_of_hasInvariantPEPS`: a gauge-invariant network has
  symmetric tensors, with bond dimensions multiplied by `|s|³`, `s` the states of a link. No
  injectivity of the network is assumed.
* `LGT.YangMills.IsLinkBasis.forall_vertexGaugeL2_of_hasSymmetricPEPS`: conversely, the vector of
  symmetric tensors is gauge invariant.
* `LGT.YangMills.IsLinkBasis.exists_hasSymmetricPEPS_of_physical_gap`: the approximation, for a
  gauge-invariant ground vector with a gap on the gauge-invariant states. **The gap is a
  hypothesis.**
* `LGT.YangMills.exists_hasSymmetricPEPS_specialUnitary`: the same for `SU(N)` with
  `20 N ≤ g⁴ C_F`, without a hypothesis on the gap.

The lattice has the end points of the links that leave the square as vertices, with a tensor of one
leg each. The representations on the virtual legs are not decomposed into irreducible ones. The
statements are about a lattice at a fixed coupling, uniform in its size; the exponent of `L` is
very large, see `LGTLean/Examples/CompactGroupPEPS.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks
open Matrix (specialUnitaryGroup unitaryGroup)
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]

/-- **A network of symmetric tensors near a state without a cutoff.** There is a unit vector `χ` on
the links of the `L × L` square lattice with states in the finite set `s`, within `ε` of `Ω`, whose
coefficients are a multiple of those of a network with a tensor at every vertex and on every link,
with bond dimensions at most `A L^w`. **Every tensor is symmetric** (`LGT.PEPS.IsSymmetric`) for the
left and right translations of the group on the states in `s`, with continuous unitary
representations `Ut e` and `Uh e` of the group on the virtual legs of the link `e`. -/
def HasSymmetricPEPS [DecidableEq κ] (b : Module.Basis κ ℂ (Space D)) {L : ℕ} (s : Finset κ)
    (A w ε : ℝ) (Ω : ConfigL2 (Link L) κ) : Prop :=
  ∃ (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s)) (F : Link L → Type)
    (_ : ∀ e, Fintype (F e)) (_ : ∀ e, DecidableEq (F e))
    (Av : (v : Fin (L + 1) × Fin (L + 1)) →
      TNLean.Network.DependentBondNetwork.LocalConfig (squareLinks L).src (squareLinks L).dst F v →
        Unit → ℂ)
    (Be : (e : Link L) → ↥s → Matrix (F e) (F e) ℂ) (z : ℂ) (Lk Rk : G →* Matrix ↥s ↥s ℂ)
    (Ut Uh : (e : Link L) → G →* Matrix (F e) (F e) ℂ), ‖χ‖ = 1 ∧
    ‖Ω - boxIncl (boxConfig fun _ : Link L ↦ s) χ‖ ≤ ε ∧
    (∀ τ, χ τ = z * PEPS.gpeps (squareLinks L) F Av Be (fun _ ↦ ()) τ) ∧
    (∀ e, (Fintype.card (F e) : ℝ) ≤ A * (L : ℝ) ^ w) ∧
    (∀ g, Lk g = cutoffMatrix b s (leftHom D g)) ∧
    (∀ g, Rk g = cutoffMatrix b s (rightHom D g)) ∧
    PEPS.IsSymmetric (squareLinks L) Av Be (fun _ ↦ (1 : G →* Matrix Unit Unit ℂ)) (fun _ ↦ Lk)
      (fun _ ↦ Rk) Ut Uh ∧
    ∀ e, Continuous (Ut e) ∧ Continuous (Uh e) ∧
      ∀ g, Ut e g ∈ unitaryGroup (F e) ℂ ∧ Uh e g ∈ unitaryGroup (F e) ℂ

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The vector of a network of symmetric tensors is gauge invariant.** -/
theorem IsLinkBasis.forall_vertexGaugeL2_of_hasSymmetricPEPS [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) {L : ℕ} {s : Finset κ}
    (hs : ∀ k k', ev k = ev k' → k ∈ s → k' ∈ s) {A w ε : ℝ} {Ω : ConfigL2 (Link L) κ}
    (h : HasSymmetricPEPS b s A w ε Ω) :
    ∃ χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s), ‖χ‖ = 1 ∧
      ‖Ω - boxIncl (boxConfig fun _ : Link L ↦ s) χ‖ ≤ ε ∧
      ∀ v g, vertexGaugeL2 b (squareLinks L) v g (boxIncl (boxConfig fun _ : Link L ↦ s) χ) =
        boxIncl (boxConfig fun _ : Link L ↦ s) χ := by
  obtain ⟨χ, F, _, _, Av, Be, z, Lk, Rk, Ut, Uh, h1, h2, h3, -, h5, h6, h7, -⟩ := h
  refine ⟨χ, h1, h2, fun v g ↦ ?_⟩
  let ψ : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s) :=
    WithLp.toLp 2 fun τ ↦ PEPS.gpeps (squareLinks L) F Av Be (fun _ ↦ ()) τ
  have h8 : χ = z • ψ := by
    ext τ
    exact h3 τ
  have h9 := (hb.forall_gaugeOp_iff (squareLinks L) (hb.isInvariantStates hT hs) h5 h6 ψ).1
    (fun k ↦ h7.gaugeOp_gpeps _ k) v g
  rw [h8, map_smul, map_smul, h9]

/-- **A gauge-invariant projected entangled pair state has symmetric tensors**, with bond dimensions
multiplied by `|s|³`. -/
theorem IsLinkBasis.hasSymmetricPEPS_of_hasInvariantPEPS [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) {L : ℕ} (hL : 2 ≤ L) {s : Finset κ}
    (hs : ∀ k k', ev k = ev k' → k ∈ s → k' ∈ s) {A w ε : ℝ} {Ω : ConfigL2 (Link L) κ}
    (h : HasInvariantPEPS b s A w ε Ω) :
    HasSymmetricPEPS b s (A * (Fintype.card ↥s : ℝ) ^ 3) w ε Ω := by
  obtain ⟨χ, P, z, h1, h2, h3, h4, h5, h6⟩ := h
  have hA : 1 ≤ A * (L : ℝ) ^ w := by
    have h7 : (squareLatticeGraph L L).Adj (⟨0, by omega⟩, ⟨0, by omega⟩)
        (⟨0 + 1, by omega⟩, ⟨0, by omega⟩) :=
      squareLatticeGraph_adj_right (⟨0, by omega⟩ : Fin L) (⟨0, by omega⟩ : Fin L)
        (by simp only; omega)
    have h8 : (1 : ℝ) ≤ P.bondDim (Edge.ofAdj h7) := by exact_mod_cast h4 _
    exact h8.trans (h5 _)
  obtain ⟨F, _, _, Av, Be, h7, h8⟩ := exists_gpeps_eq_pepsVector (K := ↥s) P
    (M := ⌊A * (L : ℝ) ^ w⌋₊) ((Nat.one_le_floor_iff _).2 hA) fun a ↦ Nat.le_floor (h5 a)
  obtain ⟨Lk, Rk, hL1, hR1, hL2, hR2, hL3, hR3, hLR⟩ := hb.exists_cutoffTranslations
    (hb.isInvariantStates hT hs)
  have h9 (τ) : χ τ = z * PEPS.gpeps (squareLinks L) F Av Be (fun _ ↦ ()) τ := by
    have h10 := congrArg (fun v ↦ v (blockEquiv L ↥s τ)) h3
    rw [h8]
    refine Eq.trans ?_ h10
    exact congrArg χ ((blockEquiv L ↥s).symm_apply_apply τ).symm
  have hz : z ≠ 0 := by
    rintro rfl
    have h10 : χ = 0 := by
      ext τ
      rw [h9, zero_mul]
      rfl
    rw [h10, norm_zero] at h1
    exact zero_ne_one h1
  -- the network itself is gauge invariant
  have hinv (k) : PEPS.gaugeOp (squareLinks L) (fun _ ↦ (1 : G →* Matrix Unit Unit ℂ))
      (fun _ ↦ Lk) (fun _ ↦ Rk) k (PEPS.gpeps (squareLinks L) F Av Be) =
      PEPS.gpeps (squareLinks L) F Av Be := by
    have h10 : (fun _ τ ↦ (z⁻¹ • χ) τ) = PEPS.gpeps (squareLinks L) F Av Be := by
      funext σ τ
      change z⁻¹ * χ τ = _
      rw [h9, inv_mul_cancel_left₀ hz]
    rw [← h10]
    refine (hb.forall_gaugeOp_iff (squareLinks L) (hb.isInvariantStates hT hs) hL1 hR1
      (z⁻¹ • χ)).2 (fun v g ↦ ?_) k
    rw [map_smul, map_smul, h6]
  obtain ⟨A', B', Ut, Uh, h10, h11, h12⟩ := PEPS.exists_isSymmetric_of_gaugeOp_eq (squareLinks L)
    (Q := fun _ ↦ (1 : G →* Matrix Unit Unit ℂ)) (Lk := fun _ ↦ Lk) (Rk := fun _ ↦ Rk)
    (fun _ ↦ continuous_const) (fun _ ↦ hL2) (fun _ ↦ hR2) (fun _ ↦ hLR) (fun _ ↦ hL3)
    (fun _ ↦ hR3) hinv
  refine ⟨χ, PEPS.SymBond F fun _ ↦ ↥s, inferInstance, inferInstance, A', B', z, Lk, Rk, Ut, Uh,
    h1, h2, fun τ ↦ by rw [h10, h9], fun e ↦ ?_, hL1, hR1, h11, h12⟩
  have h13 : (Fintype.card (F e) : ℝ) ≤ A * (L : ℝ) ^ w * Fintype.card ↥s := by
    have h14 : (Fintype.card (F e) : ℝ) ≤ (⌊A * (L : ℝ) ^ w⌋₊ : ℝ) * Fintype.card ↥s := by
      exact_mod_cast h7 e
    exact h14.trans (by gcongr; exact Nat.floor_le (zero_le_one.trans hA))
  rw [Fintype.card_prod, Fintype.card_prod]
  push_cast
  calc _ ≤ A * (L : ℝ) ^ w * Fintype.card ↥s * (Fintype.card ↥s * Fintype.card ↥s) := by gcongr
    _ = _ := by ring

/-- The number of states of a link up to the logarithmic height is at most a power of `L`, so that
the symmetric tensors have a polynomial bond dimension. -/
theorem IsLinkBasis.exists_forall_hasSymmetricPEPS [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) {C : ℝ} (hC : 0 < C) (h₀ : ℕ)
    {A w : ℝ} (hA : 0 < A) (hw : 0 < w) :
    ∃ A' w' : ℝ, 0 < A' ∧ 0 < w' ∧ ∀ {L : ℕ} {ε : ℝ} {Ω : ConfigL2 (Link L) κ}, 2 ≤ L →
      HasInvariantPEPS b (states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀)))
        A w ε Ω →
      HasSymmetricPEPS b (states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀)))
        A' w' ε Ω := by
  obtain ⟨K, hK⟩ := hb.exists_card_states_le hT hC
  set d := 4 * Fintype.card n ^ 2 with hd
  set W : ℝ := max K 1 * (Real.exp 1 * (1 + h₀)) ^ d with hW
  have hW0 : 0 < W := by positivity
  refine ⟨W ^ 3 * A, 3 * d + w, by positivity, by positivity, fun {L ε Ω} hL h ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨χ, F, i1, i2, Av, Be, z, Lk, Rk, Ut, Uh, h1, h2, h3, h4, h5⟩ :=
    hb.hasSymmetricPEPS_of_hasInvariantPEPS hT hL
      (fun k k' hk ↦ (mem_states_congr (by rw [hk])).1) h
  refine ⟨χ, F, i1, i2, Av, Be, z, Lk, Rk, Ut, Uh, h1, h2, h3, fun e ↦ (h4 e).trans ?_, h5⟩
  have h7 : (Fintype.card ↥(states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀))) :
      ℝ) ≤ W * (L : ℝ) ^ d :=
    card_le_of_card_states_le hL (by rw [Fintype.card_coe]; exact hK _)
  calc _ ≤ A * (W * (L : ℝ) ^ d) ^ 3 * (L : ℝ) ^ w := by gcongr
    _ = W ^ 3 * A * ((L : ℝ) ^ (3 * d) * (L : ℝ) ^ w) := by ring
    _ = _ := by
      rw [Real.rpow_add hL0]
      congr 2
      rw [← Real.rpow_natCast]
      push_cast
      rfl

/-- **Gapped ground states have networks of symmetric tensors of polynomial bond dimension.** For
all bounds `0 < a₀ ≤ a₁` and `B` of the couplings and every `Δ > 0` there are `C > 0`, `h₀`, `A` and
`w` with the following property. Let `L ≥ 2`, and let `Ω` be a normalized gauge-invariant vector
with `H Ω = E₀ Ω` and `E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩` for the gauge-invariant algebraic
states `y`. Then a unit vector within `3/(2 L)` of `Ω`, on the states of the links with
`E² ≤ C ⌈log (L + h₀)⌉²`, is a multiple of the vector of a network **of symmetric tensors** on the
vertices and links, with bond dimensions at most `A L^w`.

The constants do not depend on `L`, on the couplings within the bounds or on `Ω`. **The gap `Δ` is a
hypothesis.** -/
theorem IsLinkBasis.exists_hasSymmetricPEPS_of_physical_gap [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian)
    {a₀ a₁ B : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ}, 2 ≤ L →
      (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) → ‖Ω‖ = 1 →
      (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) →
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) →
      (∀ y ∈ (system (squareLinks L) (noMatter _ D)).physical,
        E₀ * ‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 +
          Δ * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
            ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
              (toL2 (configBasis b _ (Link L)) y)) →
      HasSymmetricPEPS b (states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀))) A w
        (3 / (2 * L)) Ω := by
  obtain ⟨C, h₀, A, w, hC, hA, hw, H⟩ :=
    hb.exists_hasInvariantPEPS_of_physical_gap hT hTh ha₀ ha₁ hB hΔ
  obtain ⟨A', w', hA', hw', H'⟩ := hb.exists_forall_hasSymmetricPEPS hT hC h₀ hA hw
  exact ⟨C, h₀, A', w', hC, hA', hw', fun hL ha ha' hβ h1 h2 h3 h4 ↦
    H' hL (H hL ha ha' hβ h1 h2 h3 h4)⟩

end General

/-- **Networks of symmetric tensors for `SU(N)` at strong coupling, without a cutoff and without a
hypothesis on the gap.** The statement of `LGT.YangMills.exists_hasInvariantPEPS_specialUnitary`
with symmetric tensors: for `N ≥ 2` and `20 N ≤ g⁴ C_F` the ground state of
`H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)` on the `L × L` square lattice, `L ≥ 2`, is
within `3/(2 L)` of a unit vector that is a multiple of the vector of a network of symmetric tensors
with bond dimensions at most `A L^w`. `C`, `h₀`, `A` and `w` depend on `N` and `g` and not on
`L`. -/
theorem exists_hasSymmetricPEPS_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g : ℝ}
    (hg : 20 * Fintype.card n ≤ g ^ 4 * fundamentalCasimir n) :
    ∃ (κ : Type) (_ : DecidableEq κ) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n)))
      (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ L : ℕ, 2 ≤ L → ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
        (∀ v h, vertexGaugeL2 b (squareLinks L) v h Ω = Ω) ∧
        (∀ k, ((∑ e, g ^ 2 / 2 * ev (k e) : ℝ) : ℂ) * Ω k +
          (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps) Ω k =
            E₀ * Ω k) ∧
        (∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
            (g ^ 2 / 2 * fundamentalCasimir n - 18 / 5 * (Fintype.card n / g ^ 2)) *
              (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
                ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, g ^ 2 / 2 * ev (k e))
            (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps)
              (toL2 (configBasis b _ (Link L)) y)) ∧
        HasSymmetricPEPS b (states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀))) A w
          (3 / (2 * L)) Ω := by
  obtain ⟨κ, _, b, ev, o, hb, C, h₀, A, w, hC, hA, hw, H⟩ :=
    exists_hasInvariantPEPS_specialUnitary μ hT hTh hg
  obtain ⟨A', w', hA', hw', H'⟩ := hb.exists_forall_hasSymmetricPEPS hT hC h₀ hA hw
  refine ⟨κ, inferInstance, b, ev, o, hb, C, h₀, A', w', hC, hA', hw', fun L hL ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, h3, h4, h5⟩ := H L hL
  exact ⟨Ω, E₀, h1, h2, h3, h4, H' hL h5⟩

end YangMills

end LGT

end
