/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.CoarseHeight
import LGTLean.States.PlanarInitial
import LGTLean.States.PlanarScan

/-!
# The area law from a gap for planar Hamiltonians with infinitely many states of a link

Let `H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)` be a planar Hamiltonian
(`LGT.LocalCutoff.IsPlanarHamiltonian`): the links `e ∈ 𝔼` have positions in a finite region `Λ` of
the plane, the set `κ` of states of a link is any set, the terms `T_p` are bounded, act on links
near each other and change the height of a link by at most one, and the energy `u_e` grows with the
height, at most like a power, with a partition function that is finite at one temperature. Let `Λ`
be connected. Let `Ω` be a normalized eigenvector that is invariant under a local symmetry of `H`,
for example the gauge transformations, with a gap `Δ` **on the invariant functions**, and let the
heights of the links have exponential tails (`LGT.LocalCutoff.IsPlanarGroundState`). Nothing is
assumed about the energy of the functions that are not invariant.

**Then the entropy of `Ω` on the links with positions in `A` is at most `C |∂A|` for every set `A`
of sites**, with a constant `C` that depends on the bounds of the Hamiltonian and of the tails and
on `Δ` only, not on `Λ` or `A`, and without a cutoff. There are four statements.

* `LGT.LocalCutoff.exists_configEntropy_le_of_initial`: under the hypothesis that the entropy of `Ω`
  on rectangles of side `r` far from the boundary of `A` is at most `C₀ r^(1 + e₀)`, `e₀ < 1`.
* `LGT.LocalCutoff.exists_configEntropy_le_of_groundState`: if every term is a sum of at most `N`
  products of contractions of the links with coefficients of at most `J`
  (`ManyBody.HasSiteProducts`). **The number of products enters through the initial bound only.**
* `LGT.LocalCutoff.exists_configEntropy_le_of_height_le`: the tails follow from the gap on the
  invariant functions, if the height of every link is at most `m₀` with probability `3/4`.
* `LGT.LocalCutoff.exists_configEntropy_le`: the case of a gap `Δ` on all functions. The tails are
  then a theorem, and the symmetry is the one without members.

**The gap is a hypothesis.** For no Hamiltonian is a gap proved here. The theorems are about two
space dimensions and the Hamiltonian on a lattice, not about a continuum limit. They mention no
gauge theory; the entropy is that of a set of links, in the tensor product of the spaces of all
links.

*Proof.* The two bounds of the scan (`LGTLean.States.PlanarScan`) and the amplification
(`LGTLean.States.PlanarAmplification`) hold for the normalized restriction of `Ω` to every large
box, and `LGT.AreaLawInterface.exists_regionEntropy_le_of_scan` applies to it. The entropy of `Ω`
is the limit of these entropies.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, as formalized
  in TNLean. The manuscript was not consulted for this file. Its theorem is for spins with a fixed
  number of states and terms of bounded norm; the present Hamiltonians have neither.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.BoxEntropy LGT.AreaLawInterface
open TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped lp

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### The weight outside a box -/

/-- **Boxes with a small weight outside**, uniformly in the region: there is `n₀`, which depends on
the bounds, on the threshold `m` of the tails and on `Δ`, such that for `n ≥ n₀` the weight of `Ω`
outside every box that contains the heights `⌈log (n + d(e, c))⌉` is at most `1/4`. -/
theorem exists_norm_cut_compl_boxConfig_le (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ]
      [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
      {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      Nonempty 𝔼 → IsPlanarHamiltonian D pos T S f u o →
      IsPlanarGroundState D pos T f u 𝒰 Sg D.tailPower m Ω E₀ Δ →
      ∀ (c : ℤ × ℤ) (s : 𝔼 → Finset κ), (∀ e, states f (posHeight pos n c e) ⊆ s e) →
        ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2 := by
  classical
  obtain ⟨n₀, H⟩ := exists_isInvariantGroundState_posHeight D hΔ (s := 1) (p := D.tailPower)
    (by unfold PlanarBounds.tailPower; omega) m
  refine ⟨max n₀ 2, fun n hn {𝔼 κ P} _ _ _ _ {Λ pos T S f u o W} _ {𝒰 Sg Ω E₀} hne h hΩ c s
    hs ↦ ?_⟩
  obtain ⟨E, Φ, -, hd⟩ := H n ((le_max_left _ _).trans hn) hne h hΩ c
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  refine ((norm_cut_le_of_subset (Set.compl_subset_compl.2 (range_boxConfig_mono hs)) Ω).trans
    ((norm_cut_compl_le_norm_sub Ω Φ).trans hd)).trans ?_
  rw [pow_one, one_div]
  exact inv_anti₀ two_pos hn2

/-! ### The area law -/

/-- **The area law for planar Hamiltonians without a cutoff, from a gap and an initial bound.** For
all bounds `D`, every gap `Δ > 0`, every threshold `m` of the tails, all `C₀`, `e₀ ∈ (0, 1)` and
`D₀` there is `C ≥ 0` with the following property. Let `Ω` be a ground state of a planar Hamiltonian
with the bounds `D`, on links with positions in any finite connected region `Λ`, that is invariant
under a local symmetry, with the gap `Δ` on the invariant functions and with exponential tails of
the heights (`LGT.LocalCutoff.IsPlanarGroundState`). Let the
entropy of `Ω` on the links with positions in `A ∩ Q` be at most `C₀ r^(1 + e₀)`, for all sets `A`
of sites and all rectangles `Q` of side `r` at a distance of more than `D₀ r` from the boundary of
`A`. Then for every set `A` of sites the entropy of `Ω` on the links with positions in `A` is at
most `C |∂A|`, with `|∂A|` the number of edges between `A` and its complement in `Λ`.

`C` does not depend on `Λ`, on the Hamiltonian, on `Ω` or on `A`. **The gap `Δ` and the initial
bound are hypotheses.** -/
theorem exists_configEntropy_le_of_initial (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ)
    {C₀ e₀ : ℝ} (hC₀ : 0 ≤ C₀) (h0 : 0 < e₀) (h1 : e₀ < 1) {D₀ : ℕ} (hD₀ : 1 ≤ D₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
      {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      (planeDomainGraph Λ).Preconnected → IsPlanarHamiltonian D pos T S f u o →
      IsPlanarGroundState D pos T f u 𝒰 Sg D.tailPower m Ω E₀ Δ →
      (∀ (A : Finset ↥Λ) (Q : IntRect), IsSafe Λ A D₀ Q →
        configEntropy Ω (sitesOver pos (rectRegion A Q)) ≤
          ENNReal.ofReal (C₀ * (Q.size : ℝ) ^ (1 + e₀))) →
      ∀ A : Finset ↥Λ, configEntropy Ω (sitesOver pos A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ) A).card) := by
  classical
  obtain ⟨-, -, hℓ, hℓ1, -⟩ := Scan.BootstrapParameters.parameter_bounds h0 h1
  obtain ⟨N₁, H₁⟩ := exists_roughScanBound D hΔ m h0 h1
  obtain ⟨N₂, H₂⟩ := exists_sharpScanBound D hΔ m
  choose N₃ H₃ using exists_amplification D hΔ m
  obtain ⟨n₀, hn₀⟩ := exists_norm_cut_compl_boxConfig_le D hΔ m
  have h4C : 0 ≤ 4 * C₀ := by positivity
  obtain ⟨C, hC, H⟩ := AreaLawInterface.exists_regionEntropy_le_of_scan h4C h4C h0 h1 hℓ hℓ1
    (sub_pos.2 hℓ1) (sub_lt_self 1 hℓ) (by norm_num : (0 : ℝ) ≤ 77) hD₀ N₁ (fun _ ↦ 2) N₂
    (fun _ ↦ 1) N₃
  refine ⟨C, hC, fun {𝔼 κ P} _ _ _ _ {Λ pos T S f u o W} _ {𝒰 Sg Ω E₀} hΛ h hΩ hinit A ↦ ?_⟩
  have hΩ1 := hΩ.ground.norm_eq_one
  rcases isEmpty_or_nonempty 𝔼 with hE | hne
  · rw [Finset.eq_empty_of_isEmpty (sitesOver pos A), configEntropy_empty hΩ1]
    exact zero_le
  obtain ⟨k, g, E₁, hS, h', hΩ'⟩ := hΩ.exists_nonempty_terms h
  refine configEntropy_le_of_eventually hΩ1 ?_
  filter_upwards [eventually_ge_atTop fun e ↦ states f (posHeight pos n₀ (0, 0) e),
    eventually_ge_atTop fun _ ↦ states f (sufficientHeight Λ)] with s hs hs'
  have hcut := hn₀ n₀ le_rfl hne h' hΩ' (0, 0) s hs
  have hunit : ‖groupVector pos (boxState Ω s)‖ = 1 :=
    (norm_groupVector _).trans (norm_boxState hΩ1 hcut)
  have hbox (A : Finset ↥Λ) : SafeBoxBound (groupVector pos (boxState Ω s)) A D₀ e₀ (4 * C₀) :=
    fun Q hQ ↦ by
      rw [regionEntropy_groupVector, mul_assoc]
      exact regionEntropy_boxState_le hΩ1 hcut (by positivity) (hinit A Q hQ)
  have hsite (x : ↥Λ) : regionEntropy (groupVector pos (boxState Ω s)) {x} ≤ 4 * C₀ := by
    let Q : IntRect := ⟨x.val.1, x.val.1, x.val.2, x.val.2, le_rfl, le_rfl⟩
    have hx : rectRegion Finset.univ Q = {x} := by
      ext v
      simp only [mem_rectRegion, Finset.mem_univ, true_and, IntRect.mem_toFinset,
        Finset.mem_singleton, Q]
      constructor
      · rintro h
        exact Subtype.ext (Prod.ext (by omega) (by omega))
      · rintro rfl
        omega
    have h2 := hbox Finset.univ Q fun e he ↦ by simp [edgeBoundary] at he
    have hs : Q.size = 1 := by simp [IntRect.size, Q]
    rwa [hx, hs, Nat.cast_one, Real.one_rpow, mul_one] at h2
  rw [← regionEntropy_groupVector]
  exact H Λ hΛ _ _ hunit hsite A (hbox A) (H₁ hne hΛ hS h' hΩ' s hs' hcut A)
    (H₂ hne hΛ hS h' hΩ' s hs' hcut A) fun C₁ ↦ H₃ C₁ hne hΛ hS h' hΩ' s hs' hcut A

/-- **The area law for planar Hamiltonians without a cutoff, from a gap on the invariant
functions.** For all bounds `D`, every `J`, `N`, every gap `Δ > 0` and every threshold `m` of the
tails there is `C ≥ 0` with the following property. Let `Ω` be a normalized eigenvector of a planar
Hamiltonian with the bounds `D`, on links with positions in any finite connected region `Λ` of the
plane, with any set of states of a link. Let `Ω` be invariant under a local symmetry of the
Hamiltonian, with the gap `Δ` **on the invariant functions**, and let the part of `Ω` on heights
above `M` at a link have norm at most `e^{-p M}`, `p = D.tailPower`, for `M ≥ m`
(`LGT.LocalCutoff.IsPlanarGroundState`). Let every term be a sum of at most `N` products of
contractions of the links with coefficients of at most `J`. Then for every set `A` of sites the
entropy of `Ω` on the links with positions in `A` is at most `C |∂A|`, with `|∂A|` the number of
edges between `A` and its complement in `Λ`.

`C` does not depend on `Λ`, on the Hamiltonian, on the symmetry, on `Ω` or on `A`. **The gap and the
tails are hypotheses.** Nothing is assumed about the energy of the functions that are not
invariant. -/
theorem exists_configEntropy_le_of_groundState (D : PlanarBounds) (J : ℝ) (N : ℕ) {Δ : ℝ}
    (hΔ : 0 < Δ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
      {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      (planeDomainGraph Λ).Preconnected → IsPlanarHamiltonian D pos T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      IsPlanarGroundState D pos T f u 𝒰 Sg D.tailPower m Ω E₀ Δ →
      ∀ A : Finset ↥Λ, configEntropy Ω (sitesOver pos A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ) A).card) := by
  obtain ⟨C₀, e₀, hC₀, h0, h1, H₀⟩ := exists_configEntropy_le_rpow_of_groundState D J N hΔ m
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_initial D hΔ m hC₀ h0 h1
    (by omega : 1 ≤ 2 * D.R + 11)
  exact ⟨C, hC, fun hΛ h hprod hΩ A ↦ H hΛ h hΩ (H₀ h hΩ hprod) A⟩

/-- **The area law from a gap on the invariant functions, with bounded heights.** The tails of
`LGT.LocalCutoff.exists_configEntropy_le_of_groundState` follow from the gap `Δ` on the invariant
functions if the height of every link is larger than `m₀` with probability at most `1/4`
(`LGT.LocalCutoff.exists_isPlanarGroundState_of_height_le`). `C` depends on `m₀`, not on the energy
of a function that is not invariant.

**The bound of the heights is a hypothesis on `Ω`**, next to the gap. It is not a consequence of
the gap on the invariant functions. -/
theorem exists_configEntropy_le_of_height_le (D : PlanarBounds) (J : ℝ) (N : ℕ) {Δ : ℝ}
    (hΔ : 0 < Δ) (m₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
      {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}
      [Nonempty 𝔼],
      (planeDomainGraph Λ).Preconnected → IsPlanarHamiltonian D pos T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) → IsPlanarSymmetry D pos T f u 𝒰 Sg →
      IsGappedGroundStateOn (invariantSubspace f 𝒰) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      (∀ e, ‖cut {k : 𝔼 → κ | m₀ < f (k e)} Ω‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥Λ, configEntropy Ω (sitesOver pos A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ) A).card) := by
  obtain ⟨K, m, Hm⟩ := exists_isPlanarGroundState_of_height_le D hΔ m₀ D.tailPower
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_groundState (D.coarsen K) J N hΔ m
  exact ⟨C, hC, fun hΛ h hprod hU hΩ h0 A ↦ H hΛ (h.coarsen K) hprod (Hm h hU hΩ h0) A⟩

/-- **The area law for planar Hamiltonians without a cutoff, from a gap on all functions.** For all
bounds `D`, every `J`, `N` and every gap `Δ > 0` there is `C ≥ 0` with the following property. Let
`Ω` be a normalized ground state with a gap `Δ` on all states of a planar Hamiltonian with the
bounds `D`, on links with positions in any finite connected region `Λ` of the plane, with any set of
states of a link. Let every term be a sum of at most `N` products of contractions of the links with
coefficients of at most `J`. Then for every set `A` of sites the entropy of `Ω` on the links with
positions in `A` is at most `C |∂A|`, with `|∂A|` the number of edges between `A` and its complement
in `Λ`.

`C` does not depend on `Λ`, on the Hamiltonian, on `Ω` or on `A`. **The gap `Δ` is a hypothesis.**
The number `N` and `J` are used for the initial bound `C₀ r^(1 + e₀)` only
(`LGT.LocalCutoff.exists_configEntropy_le_rpow`); see
`LGT.LocalCutoff.exists_configEntropy_le_of_initial` for the theorem with this bound as a
hypothesis. -/
theorem exists_configEntropy_le (D : PlanarBounds) (J : ℝ) (N : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      (planeDomainGraph Λ).Preconnected → IsPlanarHamiltonian D pos T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ A : Finset ↥Λ, configEntropy Ω (sitesOver pos A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ) A).card) := by
  classical
  obtain ⟨m, Hm⟩ := exists_isPlanarGroundState D D.tailPower
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_groundState D J N hΔ m
  exact ⟨C, hC, fun hΛ h hprod hΩ A ↦ H hΛ h hprod (Hm h hΔ.le hΩ) A⟩

end LocalCutoff

end LGT

end
