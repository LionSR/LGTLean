/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.DeconfinedInformation
import LGTLean.Models.PureGauge.StrongCouplingGap
import LGTLean.Reduction.VariationalGap

/-!
# At strong coupling every charge is visible in every annulus

Let `H = Σ_e T_e - Σ_p v_p(hol_p)` be the Hamiltonian of a finite gauge group on a finite lattice,
with a unique gauge-invariant ground state `Ω` and a gap `δ` on the gauge-invariant states. Let `W`
be a set of vertices, let `A`, `B`, `C` be disjoint sets of links that contain the links between `W`
and its complement, and let `T_C(z)` be the part on `C` of the 't Hooft loop around `W`, for `z` in
the centre. It is an open 't Hooft line. It commutes with the electric term, and changes only the
plaquettes around which it has a nontrivial holonomy, those at its ends
(`LGT.GroupElement.lineEnds`).

So the energy of `T_C(z) Ω` is above the least one by at most `2 w k`, where `k` is the number of
these plaquettes and `|v_p| ≤ w`, and the gap gives

* `δ (1 - |⟨Ω, T_C(z) Ω⟩|²) ≤ 2 w k`;
* `|1 - ω| (1 - 2 w k / δ)^{1/2} ≤ δ₁ + δ₂` for every state `ψ` with the charge `ω` in `W`, with the
  trace norms `δ₁`, `δ₂` of the differences of the states of `Ω` and `ψ` on `A ∪ B` and on `B ∪ C`

(`LGT.GroupElement.exists_visible_charge_of_hasGroundStateGap`). **In general the gap is a
hypothesis.** The length of the line does not enter, nor does the size of the regions or of the
lattice. A gap is proved at strong coupling, on the torus of any size `L ≥ 4`
(`LGT.GroupElement.hasGroundStateGap_torus`); this is
`LGT.GroupElement.exists_visible_charge_torus`. For a compact group, without a cutoff, see
`LGTLean/Models/YangMills/CenterVisibleCharge.lean`.

The bound is empty if `δ ≤ 2 w k`. At the deconfined fixed point the expectation value of the line
is zero (`LGTLean/Models/PureGauge/DeconfinedInformation.lean`).
-/

open Matrix ManyBody Entropy
open scoped InnerProductSpace IsMulCommutative

noncomputable section

namespace LGT

namespace GroupElement

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] {G : Type*} [Group G]
  [Fintype G] [DecidableEq G] {Λ : Lattice V E}

/-! ### The Hamiltonian on the Hilbert space -/

/-- The Hamiltonian `Σ_e T_e - V` on the Hilbert space of the functions of the configuration. -/
def hilbertHamiltonian (c : G → ℂ) (U : (E → G) → ℂ) :
    Module.End ℂ (EuclideanSpace ℂ (Config fun _ : E ↦ G)) :=
  (WithLp.linearEquiv 2 ℂ ((E → G) → ℂ)).symm.conj (productHamiltonian c U)

omit [DecidableEq G] in
theorem hilbertHamiltonian_apply (c : G → ℂ) (U : (E → G) → ℂ)
    (ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)) (g : E → G) :
    hilbertHamiltonian c U ψ g = ∑ e, siteHop c e (WithLp.ofLp ψ) g - U g * ψ g :=
  rfl

omit [DecidableEq G] in
theorem isSymmetric_hilbertHamiltonian {c : G → ℂ} {U : (E → G) → ℂ}
    (hc : ∀ g, c g⁻¹ = star (c g)) (hr : ∀ x, star (U x) = U x) :
    (hilbertHamiltonian c U).IsSymmetric := fun ψ φ ↦ by
  have h := sum_star_mul_productHamiltonian hc hr (WithLp.ofLp ψ) (WithLp.ofLp φ)
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Eq.trans ?_ (h.symm.trans ?_) <;> refine Finset.sum_congr rfl fun g _ ↦ ?_
  · exact mul_comm _ _
  · exact mul_comm _ _

variable (G Λ) in
/-- The gauge-invariant vectors. -/
def gaugeInvariantVectors : Submodule ℂ (EuclideanSpace ℂ (Config fun _ : E ↦ G)) :=
  (invariantFunctions G E (gaugeTranslations G Λ)).comap
    (WithLp.linearEquiv 2 ℂ ((E → G) → ℂ)).toLinearMap

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem mem_gaugeInvariantVectors {ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)} :
    ψ ∈ gaugeInvariantVectors G Λ ↔
      ∀ (k : V → G) (g : E → G), ψ (gaugeAct (Λ := Λ) k g) = ψ g :=
  mem_invariantFunctions_gaugeTranslations_iff Λ (WithLp.ofLp ψ)

omit [DecidableEq V] [DecidableEq G] in
theorem hilbertHamiltonian_mem {c : G → ℂ} {U : (E → G) → ℂ} (hcc : ∀ g k, c (k * g * k⁻¹) = c g)
    (hU : ∀ (k : V → G) (g : E → G), U (gaugeAct (Λ := Λ) k g) = U g)
    {ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)} (hψ : ψ ∈ gaugeInvariantVectors G Λ) :
    hilbertHamiltonian c U ψ ∈ gaugeInvariantVectors G Λ := by
  rw [mem_gaugeInvariantVectors] at hψ ⊢
  intro k g
  rw [hilbertHamiltonian_apply, hilbertHamiltonian_apply, hU, hψ k g]
  refine congrArg (· - U g * ψ g) (Finset.sum_congr rfl fun e _ ↦ ?_)
  set s := k (Λ.src e) with hs
  refine Fintype.sum_equiv (MulAut.conj s⁻¹).toEquiv _ _ fun h ↦ ?_
  have h1 : (Pi.mulSingle e h⁻¹ : E → G) * gaugeAct (Λ := Λ) k g =
      gaugeAct (Λ := Λ) k (Pi.mulSingle e (s⁻¹ * h * s⁻¹⁻¹)⁻¹ * g) := by
    funext e'
    by_cases he : e' = e
    · subst he
      simp only [gaugeAct, Pi.mul_apply, Pi.mulSingle_eq_same, ← hs]
      group
    · simp [gaugeAct, he]
  change c h * ψ _ = c (s⁻¹ * h * s⁻¹⁻¹) * ψ (Pi.mulSingle e (s⁻¹ * h * s⁻¹⁻¹)⁻¹ * g)
  rw [hcc, h1, hψ]

/-! ### The open 't Hooft line -/

/-- The translation of the links by the part on `C` of the 't Hooft loop around `W`. -/
def lineConfig (Λ : Lattice V E) (W : Finset V) (C : Finset E) (z : Subgroup.center G) (e : E) :
    Subgroup.center G :=
  if e ∈ C then loopConfig Λ W z e else 1

omit [DecidableEq V] [DecidableEq G] in
/-- **The energy after a central translation**: the kinetic term does not change. -/
theorem inner_hilbertHamiltonian_translate (c : G → ℂ) (U : (E → G) → ℂ)
    (d : E → Subgroup.center G) {ψ φ : EuclideanSpace ℂ (Config fun _ : E ↦ G)}
    (h : ∀ g : E → G, φ g = ψ fun e ↦ ((d e)⁻¹ : Subgroup.center G) * g e) :
    ⟪φ, hilbertHamiltonian c U φ⟫_ℂ = ⟪ψ, hilbertHamiltonian c U ψ⟫_ℂ +
      ∑ g : E → G, (U g - U fun e ↦ (d e : G) * g e) * ((‖ψ g‖ ^ 2 : ℝ) : ℂ) := by
  let τ : (E → G) ≃ (E → G) := Equiv.mulLeft fun e ↦ (((d e)⁻¹ : Subgroup.center G) : G)
  have hτ (g : E → G) : φ g = ψ (τ g) := h g
  have hτ' (g : E → G) : (fun e ↦ (d e : G) * τ g e) = g := by
    funext e
    simp [τ]
  have hkin (g : E → G) (e : E) : siteHop c e (WithLp.ofLp φ) g =
      siteHop c e (WithLp.ofLp ψ) (τ g) := by
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k * ·) ?_
    refine (hτ _).trans (congrArg _ (funext fun e' ↦ ?_))
    have h1 := Subgroup.mem_center_iff.1 ((d e')⁻¹).property
      ((Pi.mulSingle e k⁻¹ : E → G) e')
    change (((d e')⁻¹ : Subgroup.center G) : G) * ((Pi.mulSingle e k⁻¹ : E → G) e' * g e') =
      (Pi.mulSingle e k⁻¹ : E → G) e' * ((((d e')⁻¹ : Subgroup.center G) : G) * g e')
    rw [← mul_assoc, ← h1, mul_assoc]
  have hsq (x : ℂ) : x * (starRingEnd ℂ) x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]; exact RCLike.mul_conj x
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← Finset.sum_add_distrib]
  refine Fintype.sum_equiv τ _ _ fun g ↦ ?_
  simp only [hilbertHamiltonian_apply, hkin, hτ, hτ', ← hsq]
  ring

section Line

variable {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)

/-- **The ends of an 't Hooft line**: the plaquettes around which the part on `C` of the 't Hooft
loop has a nontrivial holonomy. -/
def lineEnds (W : Finset V) (C : Finset E) (z : Subgroup.center G) : Finset P :=
  Finset.univ.filter fun p ↦ (plaq p).2.holonomy (lineConfig Λ W C z) ≠ 1

variable {A B C : Finset E} {W : Finset V}

/-- **Every charge is visible if there is a gap on the gauge-invariant states.** Let
`H = Σ_e T_e - Σ_p v_p(hol_p)`, with a bi-invariant Hermitian operator `T` of a link and real class
functions `|v_p| ≤ w`, have a unique gauge-invariant ground state with a gap `δ > 0`. There is a
gauge-invariant ground state `Ω`, such that `δ (1 - |⟨Ω, φ⟩|²)` is at most the energy of `φ` above
the ground state for gauge-invariant unit vectors `φ`, with the following property. Let `A`, `B`,
`C` be disjoint sets of links that contain the links between a set `W` of vertices and its
complement, and `z` in the centre of `G`, and let `k` be the number of the ends of the 't Hooft line
`T_C(z)`. Then `δ (1 - |⟨Ω, T_C(z) Ω⟩|²) ≤ 2 w k`, and every `ψ` with `ψ(g) = ω ψ(z_W g)`,
`|ω| ≤ 1`, that is, with the charge `ω` in `W`, satisfies `|1 - ω| (1 - 2 w k / δ)^{1/2} ≤ δ₁ + δ₂`,
with the trace norms of the differences of the states of `Ω` and `ψ` on `A ∪ B` and on `B ∪ C`. -/
theorem exists_visible_charge_of_hasGroundStateGap {c : G → ℂ} {v : P → G → ℂ} {w δ : ℝ}
    (hci : ∀ g, c g⁻¹ = star (c g)) (hcc : ∀ g k, c (k * g * k⁻¹) = c g)
    (hv : ∀ p h, star (v p h) = v p h) (hvc : ∀ p h u, v p (u * h * u⁻¹) = v p h)
    (hw : ∀ p h, ‖v p h‖ ≤ w) (hδ : 0 < δ)
    (h : HasGroundStateGap (productHamiltonian c fun g : E → G ↦ ∑ p, v p ((plaq p).2.holonomy g))
      (invariantFunctions G E (gaugeTranslations G Λ)) δ) :
    ∃ (Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)) (E₀ : ℝ), ‖Ω‖ = 1 ∧
      (∀ (k : V → G) (g : E → G), Ω (gaugeAct (Λ := Λ) k g) = Ω g) ∧
      hilbertHamiltonian c (fun g ↦ ∑ p, v p ((plaq p).2.holonomy g)) Ω = (E₀ : ℂ) • Ω ∧
      (∀ φ ∈ gaugeInvariantVectors G Λ, ‖φ‖ = 1 → ∀ η : ℝ,
        (⟪φ, hilbertHamiltonian c (fun g ↦ ∑ p, v p ((plaq p).2.holonomy g)) φ⟫_ℂ).re ≤ E₀ + η →
        δ * (1 - ‖⟪Ω, φ⟫_ℂ‖ ^ 2) ≤ η) ∧
      ∀ {A B C : Finset E} {W : Finset V}, Disjoint A B → Disjoint A C → Disjoint B C →
        Λ.crossing W ⊆ A ∪ B ∪ C → ∀ z : Subgroup.center G,
        δ * (1 - ‖⟪Ω, toEuclideanLin (place C
          (shiftMatrix C fun e ↦ (loopConfig Λ W z e : G))) Ω⟫_ℂ‖ ^ 2) ≤
            2 * w * (lineEnds plaq W C z).card ∧
        ∀ (ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)) (ω : ℂ), ‖ω‖ ≤ 1 →
          (∀ g : E → G, ψ g =
            ω * ψ (gaugeAct (Λ := Λ) (fun x ↦ if x ∈ W then (z : G) else 1) g)) →
          ‖1 - ω‖ * √(1 - 2 * w * (lineEnds plaq W C z).card / δ) ≤ annulusDistance A B C Ω ψ := by
  classical
  set U : (E → G) → ℂ := fun g ↦ ∑ p, v p ((plaq p).2.holonomy g) with hUdef
  have hUr (x) : star (U x) = U x := by simp only [hUdef, star_sum, hv]
  have hUg (k : V → G) (g : E → G) : U (gaugeAct (Λ := Λ) k g) = U g := by
    simp only [hUdef, holonomy_gaugeAct, hvc]
  have hH := isSymmetric_hilbertHamiltonian (c := c) hci hUr
  have hgap : HasGroundStateGap (hilbertHamiltonian c U) (gaugeInvariantVectors G Λ) δ :=
    h.of_equiv (WithLp.linearEquiv 2 ℂ ((E → G) → ℂ)) (fun _ ↦ rfl) fun _ ↦ Iff.rfl
  obtain ⟨E₀, Ω, hΩK, hΩ, hE, H⟩ := hgap.exists_groundVector hH
    (fun _ hψ ↦ hilbertHamiltonian_mem hcc hUg hψ)
  have hinv := mem_gaugeInvariantVectors.1 hΩK
  refine ⟨Ω, E₀, hΩ, hinv, hE, H, fun {A B C W} hAB hAC hBC hW z ↦ ?_⟩
  set φ := toEuclideanLin (place C (shiftMatrix C fun e ↦ (loopConfig Λ W z e : G))) Ω with hφ
  set d := lineConfig Λ W C z with hd
  have hφg (g : E → G) : φ g = Ω fun e ↦ ((d e)⁻¹ : Subgroup.center G) * g e := by
    rw [hφ, place_shiftMatrix_apply]
    refine congrArg _ (funext fun e ↦ ?_)
    by_cases he : e ∈ C <;> simp [shiftOn, hd, lineConfig, he]
  let τ : (E → G) ≃ (E → G) := Equiv.mulLeft fun e ↦ (((d e)⁻¹ : Subgroup.center G) : G)
  have hφ1 : ‖φ‖ = 1 := by
    rw [← hΩ, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv τ _ _ fun g ↦ by rw [hφg]; rfl
  have hφK : φ ∈ gaugeInvariantVectors G Λ := by
    rw [mem_gaugeInvariantVectors]
    intro k g
    rw [hφg, hφg]
    refine Eq.trans (congrArg _ (funext fun e ↦ ?_)) (hinv k _)
    have h1 := Subgroup.mem_center_iff.1 ((d e)⁻¹).property (k (Λ.src e))
    simp only [gaugeAct]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h1]
  -- the energy of the translated ground state
  have hen : (⟪φ, hilbertHamiltonian c U φ⟫_ℂ).re ≤ E₀ + 2 * w * (lineEnds plaq W C z).card := by
    rw [inner_hilbertHamiltonian_translate c U d hφg, hE, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hΩ, Complex.add_re]
    refine add_le_add (by simp) ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    have h1 (g : E → G) : ‖U g - U fun e ↦ (d e : G) * g e‖ ≤
        2 * w * (lineEnds plaq W C z).card := by
      rw [hUdef]
      simp only
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ p, if p ∈ lineEnds plaq W C z then 2 * w else 0 := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            split_ifs with hp
            · refine (norm_sub_le _ _).trans ((add_le_add (hw p _) (hw p _)).trans_eq ?_)
              ring
            · have h2 : (plaq p).2.holonomy d = 1 := by simpa [lineEnds] using hp
              rw [holonomy_center_mul, h2, OneMemClass.coe_one, one_mul, sub_self, norm_zero]
        _ = _ := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ g : E → G, ‖Ω g‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hΩ, one_pow]
    calc _ ≤ ∑ g : E → G, 2 * w * (lineEnds plaq W C z).card * ‖Ω g‖ ^ 2 := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right (h1 g) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, h2, mul_one]
  have hmain := H φ hφK hφ1 _ hen
  refine ⟨hmain, fun ψ ω hω hψ ↦ ?_⟩
  have h3 : √(1 - 2 * w * (lineEnds plaq W C z).card / δ) ≤ ‖⟪Ω, φ⟫_ℂ‖ := by
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    have h4 : 1 - ‖⟪Ω, φ⟫_ℂ‖ ^ 2 ≤ 2 * w * (lineEnds plaq W C z).card / δ := by
      rw [le_div_iff₀ hδ, mul_comm]; exact hmain
    linarith
  exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans
    (norm_one_sub_mul_norm_inner_le_of_centerCharge hAB hAC hBC hW (fun g ↦ hinv _ g) hω hψ)

omit [Fintype E] [Fintype G] in
/-- The ends of an 't Hooft line are plaquettes with a link in `C`. -/
theorem exists_mem_of_mem_lineEnds {W : Finset V} {C : Finset E} {z : Subgroup.center G} {p : P}
    (hp : p ∈ lineEnds plaq W C z) : ∃ e ∈ C, e ∈ (plaq p).2.links := by
  by_contra h
  push Not at h
  refine (Finset.mem_filter.1 hp).2 ?_
  rw [← Lattice.Path.holonomy_one (plaq p).2]
  refine (plaq p).2.holonomy_congr fun e he ↦ ite_eq_right fun h1 ↦ h e h1 ?_
  rw [Lattice.Path.links_eq_toFinset_linkList]
  exact List.mem_toFinset.2 he

end Line

/-! ### The torus at strong coupling -/

section Torus

variable {L : ℕ} [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {c : G → ℂ} {γ : ℝ}

omit [Fintype G] in
/-- An 't Hooft line of one link on the torus has at most two ends. -/
theorem card_lineEnds_singleton_le (W : Finset (ZMod L × ZMod L)) (e : (ZMod L × ZMod L) × Bool)
    (z : Subgroup.center G) : (lineEnds (squareTorusPlaquettes L) W {e} z).card ≤ 2 := by
  refine (Finset.card_le_card fun p hp ↦ Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩).trans
    (card_filter_mem_links_squarePlaquette_le e)
  obtain ⟨e', h1, h2⟩ := exists_mem_of_mem_lineEnds _ hp
  rwa [Finset.mem_singleton.1 h1] at h2

/-- **At strong coupling every charge is visible in every annulus, uniformly in the volume.** Let
`G` be a finite group with a unitary representation `D` of dimension `d`, and let
`H = Σ_e T_e - β Σ_p (W_p + W_p†)` on the `L × L` torus, `L ≥ 4`, with a gapped electric operator of
gap `γ` and `C₀ = Σ_{h ≠ 1} |c(h)|`. If `2 (γ + 8 C₀) |β| d³ ≤ γ²`, the gauge-invariant states have
the gap `δ = 4 (γ - 8 C₀ |β| d³ / γ)`, which is proved and not assumed
(`LGT.GroupElement.hasGroundStateGap_torus`). If `δ > 0`, the ground state `Ω` satisfies, for all
regions as in `LGT.GroupElement.exists_visible_charge_of_hasGroundStateGap`, with `k` the number of
ends of the 't Hooft line `T_C(z)`, `δ (1 - |⟨Ω, T_C(z) Ω⟩|²) ≤ 4 |β| d k`, and every state with the
charge `ω` in `W` differs from `Ω` on `A ∪ B` and `B ∪ C` by at least
`|1 - ω| (1 - 4 |β| d k / δ)^{1/2}` in the sum of the trace norms. The numbers `L`, the size of the
regions and the length of the line do not enter. -/
theorem exists_visible_charge_torus (hL : 4 ≤ L) (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hc : IsGappedKernel c γ) {β : ℝ}
    (hβ : 2 * (γ + 8 * ∑ h ∈ Finset.univ.erase 1, ‖c h‖) * (|β| * Fintype.card n ^ 3) ≤ γ ^ 2)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ = 4 * (γ - 8 * (∑ h ∈ Finset.univ.erase 1, ‖c h‖) * (|β| * Fintype.card n ^ 3) / γ)) :
    ∃ (Ω : EuclideanSpace ℂ (Config fun _ : (ZMod L × ZMod L) × Bool ↦ G)) (E₀ : ℝ), ‖Ω‖ = 1 ∧
      (∀ (k : ZMod L × ZMod L → G) (g : (ZMod L × ZMod L) × Bool → G),
        Ω (gaugeAct (Λ := squareTorus L) k g) = Ω g) ∧
      hilbertHamiltonian c (fun g ↦ ∑ p, (β : ℂ) *
        ((D ((squarePlaquette p).holonomy g)).trace +
          star (D ((squarePlaquette p).holonomy g)).trace)) Ω = (E₀ : ℂ) • Ω ∧
      (∀ φ ∈ gaugeInvariantVectors G (squareTorus L), ‖φ‖ = 1 → ∀ η : ℝ,
        (⟪φ, hilbertHamiltonian c (fun g ↦ ∑ p, (β : ℂ) *
          ((D ((squarePlaquette p).holonomy g)).trace +
            star (D ((squarePlaquette p).holonomy g)).trace)) φ⟫_ℂ).re ≤ E₀ + η →
        δ * (1 - ‖⟪Ω, φ⟫_ℂ‖ ^ 2) ≤ η) ∧
      ∀ {A B C : Finset ((ZMod L × ZMod L) × Bool)} {W : Finset (ZMod L × ZMod L)},
        Disjoint A B → Disjoint A C → Disjoint B C → (squareTorus L).crossing W ⊆ A ∪ B ∪ C →
        ∀ z : Subgroup.center G,
        δ * (1 - ‖⟪Ω, toEuclideanLin (place C
          (shiftMatrix C fun e ↦ (loopConfig (squareTorus L) W z e : G))) Ω⟫_ℂ‖ ^ 2) ≤
            2 * (2 * |β| * Fintype.card n) *
              (lineEnds (squareTorusPlaquettes L) W C z).card ∧
        ∀ (ψ : EuclideanSpace ℂ (Config fun _ : (ZMod L × ZMod L) × Bool ↦ G)) (ω : ℂ), ‖ω‖ ≤ 1 →
          (∀ g, ψ g = ω * ψ (gaugeAct (Λ := squareTorus L)
            (fun x ↦ if x ∈ W then (z : G) else 1) g)) →
          ‖1 - ω‖ * √(1 - 2 * (2 * |β| * Fintype.card n) *
            (lineEnds (squareTorusPlaquettes L) W C z).card / δ) ≤ annulusDistance A B C Ω ψ := by
  have h := hasGroundStateGap_torus (L := L) hL hD hc hβ
  rw [← hδ', hamiltonian_pureCouplings _ hc.conj β hD, magneticHamiltonian_eq_neg_sum_holonomyOp,
    ← sub_eq_add_neg] at h
  have htr (g : G) : ‖(D g).trace‖ ≤ Fintype.card n := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦
      entry_norm_bound_of_unitary (hD g) i i).trans (by simp))
  refine exists_visible_charge_of_hasGroundStateGap (Λ := squareTorus L) (squareTorusPlaquettes L)
    (v := fun _ h ↦ (β : ℂ) * ((D h).trace + star (D h).trace)) hc.inv hc.conj (fun p h ↦ ?_)
    (fun p h u ↦ ?_) (fun p h ↦ ?_) hδ ?_
  · simp [add_comm]
  · rw [map_mul, Matrix.trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
    rw [norm_star]
    linarith [htr h]
  · refine h.of_equiv waveFunction.symm (fun ψ ↦ ?_) fun ψ ↦ ?_
    · refine waveFunction.injective ?_
      rw [waveFunction_hamiltonian, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    · rw [mem_physical_iff_waveFunction, LinearEquiv.apply_symm_apply]

end Torus

end GroupElement

end LGT

end
