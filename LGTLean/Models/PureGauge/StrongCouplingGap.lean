/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Lattices.OpenBridgeless
import LGTLean.Gauge.Lattices.SquareTorusBridgeless
import LGTLean.Gauge.Leafless
import LGTLean.Models.PureGauge.ElectricEnergies
import LGTLean.Models.PureGauge.LoopNorm
import LGTLean.Realization.GroupElementLinkFourier
import LGTLean.Reduction.ProductGroundGap

/-!
# The gap of a gauge theory with a finite gauge group at strong coupling

The pure gauge theory of a finite group `G` on the gauge-invariant states, with the Hamiltonian
`H = Σ_e T_e - β Σ_p (W_p + W_p†)` of Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390)
and `electricp` (lines 403–407). Here `W_p` is the trace of the holonomy of the plaquette `p` in a
unitary representation `D` of dimension `d`, and `T` is any electric operator of a link that is
invariant under the left and the right translations, vanishes on the trivial representation and is
at least `γ > 0` on the others: `T = Σ_j E(j) Π_j` with real `E(j)`, not necessarily equal. In the
group-element basis it is `Σ_h c(h) Θ_h` with a class function `c`; let `C = Σ_{h ≠ 1} |c(h)|`.

At `β = 0` the ground state is the state without electric flux. This file proves that it stays
unique, and the gap stays open, for small `β`, with constants that do not depend on the size of the
lattice: if `2 (γ + 8 C) |β| d³ ≤ γ²`, the gap above the unique gauge-invariant ground state is at
least `4 (γ - 8 C |β| d³ / γ)` on the `L × L` torus for every `L ≥ 4` and on every open rectangle.
On the open hypercubic lattice in dimension `D₀` the same holds with `(D₀ - 1) |β|` in the place of
`|β|`. For the electric term that is `κ` on every nontrivial representation, `|β| d³ ≤ κ / 18`
suffices and the gap is at least `4 (κ - 8 |β| d³)`.

On an arbitrary lattice, and for plaquette terms `-v_p(hol_p)` with arbitrary real class functions
`v_p`, the constants depend on three numbers: the largest number `k` of plaquettes at a link, the
smallest number `m` of links of a nonempty bridgeless set, that is the length of the shortest
closed loop, and a bound `w` for the Fourier algebra norm of `v_p(hol_p)`
(`LGT.GroupElement.hasGroundStateGap_strongCoupling`). For any `v_p` the norm is at most
`|G|^{ℓ-1} Σ_h |v_p(h)|` for a plaquette of `ℓ` links
(`LGT.GroupElement.fourierNorm_comp_holonomy_le`).

## The proof

In the group-element basis a state is a function on the configurations `E → G`, and `H` is the
Hamiltonian of independent sites with a diagonal perturbation, to which
`ManyBody.hasGroundStateGap_productHamiltonian` applies: the ground state is `e^φ`, with `φ` found
by the method of Kirkwood and Thomas. The gauge-invariant states are the functions invariant under
two-sided translations. The energy of the components of such a function is where the factor `4`
comes from: the links that carry a nontrivial representation form a leafless set, because at a
vertex touched by one such link only there is no invariant vector
(`LGT.GroupElement.isLeafless_of_comp_ne_zero`), and a nonempty leafless set contains a closed loop
(`LGT.Lattice.IsLeafless.exists_isBridgeless_subset`), hence at least four links on the square
lattice. For a nonabelian group the links that carry flux need not form a bridgeless set.

The stability of the gap at strong coupling is not stated in arXiv:1409.3085, which gives the
Hamiltonian. The method and the general theorem on relatively bounded perturbations of gapped
classical systems, D. A. Yarotsky, arXiv:math-ph/0412040, are discussed in
`LGTLean/Reduction/ProductGroundGap.lean`; the theorem of Yarotsky is not formalized here.

**Scope restriction (finite groups):** the source states the Hamiltonian for finite and compact
groups. The constants here involve `Σ_{h ≠ 1} |c(h)|`, and for a compact Lie group the electric
operator is not bounded, so the theorems do not extend to it by a limit. Recorded in
`docs/paper-gaps/zb14_strong_coupling_gap_finite.tex`.

## Main definitions

* `LGT.GroupElement.pureCouplings` — the couplings of the pure Kogut–Susskind Hamiltonian.
* `LGT.GroupElement.gaugeTranslations` — the gauge transformations as two-sided translations.

## Main results

* `LGT.GroupElement.waveFunction_hamiltonian` — the Hamiltonian on wave functions.
* `LGT.GroupElement.isLeafless_of_comp_ne_zero` — the links that carry flux in a gauge-invariant
  state form a leafless set.
* `LGT.GroupElement.hasGroundStateGap_strongCoupling` — the gap on an arbitrary lattice, for
  arbitrary real class functions of the plaquette holonomies.
* `LGT.GroupElement.hasGroundStateGap_pureCouplings` — the same for the Kogut–Susskind Hamiltonian.
* `LGT.GroupElement.hasGroundStateGap_torus`, `LGT.GroupElement.hasGroundStateGap_torus_all`,
  `LGT.GroupElement.hasGroundStateGap_rectangle`,
  `LGT.GroupElement.hasGroundStateGap_hypercubicOpen` — the gap on the torus, the rectangle and the
  open hypercubic lattice, uniformly in the size.
* `LGT.GroupElement.hasGroundStateGap_torus_energies`,
  `LGT.GroupElement.hasGroundStateGap_torus_average` — the electric term with an energy for every
  irreducible representation, and with the same energy for all nontrivial ones.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace GroupElement

variable {G : Type*} [Group G] [Fintype G] {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The Hamiltonian on wave functions -/

section WaveFunction

variable {Λ : Lattice V E} (D : G →* Matrix n n ℂ)

omit [Fintype G] [Fintype V] [Fintype E] in
/-- The left translation of a link by `h` acts on the group-element basis by left multiplication of
the group element of the link. -/
theorem linkEmb_leftHom_tensorBasis (e : E) (h : G) (m : V → Unit) (g : E → G) :
    (pureSystem (𝕜 := ℂ) D Λ).linkEmb e (leftHom ℂ G h) (tensorBasis ℂ m g) =
      tensorBasis ℂ m (Pi.mulSingle e h * g) := by
  rw [GaugeSystem.tensor_linkEmb_tensorBasis Λ _ _ e _ m g (h * g e) 1
    (by rw [leftHom_single]), one_smul]
  congr 1
  funext e'
  by_cases he : e' = e
  · subst he
    simp
  · simp [he]

/-- The left translation of a link on wave functions. -/
theorem waveFunction_linkEmb_leftHom (e : E) (h : G) (ψ : PureState ℂ G V E) (g : E → G) :
    waveFunction ((pureSystem (𝕜 := ℂ) D Λ).linkEmb e (leftHom ℂ G h) ψ) g =
      waveFunction ψ (Pi.mulSingle e h⁻¹ * g) := by
  let σ : (V → Unit) × (E → G) ≃ (V → Unit) × (E → G) :=
    (Equiv.refl _).prodCongr (Equiv.mulLeft (Pi.mulSingle e h))
  have h1 := (pureBasis ℂ G V E).repr_apply_eq_of_apply_eq_basis
    ((pureSystem (𝕜 := ℂ) D Λ).linkEmb e (leftHom ℂ G h)) σ (fun q ↦ by
      rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
      exact linkEmb_leftHom_tensorBasis D e h q.1 q.2) ψ (default, Pi.mulSingle e h⁻¹ * g)
  rw [show σ (default, Pi.mulSingle e h⁻¹ * g) = (default, g) by
    simp only [σ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_mulLeft,
      ← mul_assoc, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one, one_mul]] at h1
  exact h1

/-- **The electric operator of a link on wave functions.** -/
theorem waveFunction_linkEmb_electric (c : G → ℂ) (e : E) (ψ : PureState ℂ G V E) :
    waveFunction ((pureSystem (𝕜 := ℂ) D Λ).linkEmb e (electric ℂ c) ψ) =
      siteHop c e (waveFunction ψ) := by
  funext g
  simp only [electric, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, waveFunction_linkEmb_leftHom, smul_eq_mul, siteHop]

omit [DecidableEq V] [DecidableEq E] in
/-- The operator of a function of the holonomy on wave functions. -/
theorem waveFunction_holonomyOp {x : V} (ℓ : Λ.Path x x) (v : G → ℂ) (ψ : PureState ℂ G V E)
    (g : E → G) :
    waveFunction (holonomyOp ℓ v ψ) g = v (ℓ.holonomy g) * waveFunction ψ g :=
  repr_holonomyOp ℓ v ψ (default, g)

variable {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)

/-- **The Hamiltonian on wave functions**: the electric term is the sum of the operators of the
links and the plaquette term is the multiplication by a function of the configuration. -/
theorem waveFunction_hamiltonian (c : G → ℂ) (v : P → G → ℂ) (ψ : PureState ℂ G V E) :
    waveFunction ((∑ e, (pureSystem (𝕜 := ℂ) D Λ).linkEmb e (electric ℂ c) -
        ∑ p, holonomyOp (plaq p).2 (v p) : Module.End ℂ (PureState ℂ G V E)) ψ) =
      productHamiltonian c (fun g ↦ ∑ p, v p ((plaq p).2.holonomy g)) (waveFunction ψ) := by
  funext g
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum, Pi.sub_apply,
    Finset.sum_apply, waveFunction_linkEmb_electric, waveFunction_holonomyOp,
    productHamiltonian_apply, sum_mul]

end WaveFunction

/-! ### Gauge invariance -/

section Invariance

variable (Λ : Lattice V E)

variable (G) in
/-- The two-sided translations of the configurations by gauge transformations,
`g_e ↦ k(s(e)) g_e k(t(e))⁻¹`. -/
def gaugeTranslations : Set ((E → G) × (E → G)) :=
  Set.range fun k : V → G ↦ (fun e ↦ k (Λ.src e), fun e ↦ (k (Λ.dst e))⁻¹)

omit [Fintype G] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem mem_invariantFunctions_gaugeTranslations_iff (F : (E → G) → ℂ) :
    F ∈ invariantFunctions G E (gaugeTranslations G Λ) ↔
      ∀ (k : V → G) (g : E → G), F (gaugeAct (Λ := Λ) k g) = F g :=
  ⟨fun h k g ↦ h _ ⟨k, rfl⟩ g, by rintro h _ ⟨k, rfl⟩ g; exact h k g⟩

/-- A state is gauge invariant exactly when its wave function is invariant under the translations
by gauge transformations. -/
theorem mem_physical_iff_waveFunction (D : G →* Matrix n n ℂ) (ψ : PureState ℂ G V E) :
    ψ ∈ (pureSystem (𝕜 := ℂ) D Λ).physical ↔
      waveFunction ψ ∈ invariantFunctions G E (gaugeTranslations G Λ) := by
  rw [mem_invariantFunctions_gaugeTranslations_iff, ← mem_invariants_gaugeRep_iff,
    ← map_waveFunction_physical Λ D, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

variable [DecidableEq G] {L : Type*} [Fintype L] {c : G → ℂ} {γ : ℝ}
  (R : SiteResolution L c γ)

omit [Fintype V] [DecidableEq V] in
/-- **The links that carry flux in a gauge-invariant wave function form a leafless set**: if the
component `F_J` of a gauge-invariant function is not zero, the links `e` with `J(e)` different from
the label of the constants form a leafless set. Otherwise a gauge transformation at a vertex would
translate the only link there that carries flux, and `F_J` would not depend on that link. -/
theorem isLeafless_of_comp_ne_zero (hγ : 0 < γ) (hc : ∑ h, c h = 0) {F : (E → G) → ℂ}
    (hF : F ∈ invariantFunctions G E (gaugeTranslations G Λ)) {J : E → L} (hJ : R.comp J F ≠ 0) :
    Λ.IsLeafless fun e ↦ J e ≠ R.zero := by
  classical
  intro v e he hv
  by_contra! hcon
  refine hJ ?_
  have hinv := (mem_invariantFunctions_gaugeTranslations_iff Λ _).mp
    (R.comp_mem_invariantFunctions hF J)
  rw [← R.comp_comp_self]
  refine R.comp_eq_zero hγ hc (e := e) (fun h x ↦ ?_) he
  -- a gauge transformation at `v` that translates `x_e` by `h`
  obtain ⟨u, hu⟩ : ∃ u : G, gaugeAct (Λ := Λ) (Pi.mulSingle v u) x e = h * x e := by
    by_cases hs : Λ.src e = v
    · have hd : Λ.dst e ≠ v := by tauto
      exact ⟨h, by simp [gaugeAct, hs, hd]⟩
    · have hd : Λ.dst e = v := by tauto
      refine ⟨(x e)⁻¹ * h⁻¹ * x e, ?_⟩
      simp only [gaugeAct, Pi.mulSingle_eq_of_ne hs, hd, Pi.mulSingle_eq_same]
      group
  rw [← hinv (Pi.mulSingle v u) x]
  refine R.comp_congr fun e' he' ↦ ?_
  by_cases h' : e' = e
  · subst h'
    rw [hu, Pi.mul_apply, Pi.mulSingle_eq_same]
  · obtain ⟨h1, h2⟩ := hcon e' h' he'
    simp [gaugeAct, h', h1, h2]

omit [Fintype V] [DecidableEq V] in
/-- **The electric energy of a gauge-invariant component**: if every nonempty bridgeless set of
links has at least `m` links, the energy of a component of a gauge-invariant function other than
the constant one is at least `m γ`. -/
theorem le_weight_of_comp_ne_zero (hγ : 0 < γ) (hc : ∑ h, c h = 0) {m : ℕ}
    (hmin : ∀ X : Finset E, Λ.IsBridgeless (· ∈ X) → X.Nonempty → m ≤ #X) {J : E → L}
    (hJ : J ≠ fun _ ↦ R.zero) {F : (E → G) → ℂ}
    (hF : F ∈ invariantFunctions G E (gaugeTranslations G Λ)) (hJF : R.comp J F ≠ 0) :
    m * γ ≤ R.weight J := by
  classical
  have h1 := isLeafless_of_comp_ne_zero Λ R hγ hc hF hJF
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hJ
  obtain ⟨Y, hY, hYne, hYb⟩ := Lattice.IsLeafless.exists_isBridgeless_subset
    (X := {e | J e ≠ R.zero}) (by simpa using h1) ⟨a, by simpa using ha⟩
  have h2 : m ≤ #{e | J e ≠ R.zero} := (hmin Y hYb hYne).trans (card_le_card hY)
  calc (m : ℝ) * γ ≤ #{e | J e ≠ R.zero} * γ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hγ.le
    _ = ∑ e with J e ≠ R.zero, γ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ e with J e ≠ R.zero, R.energy (J e) :=
        sum_le_sum fun e he ↦ R.le_energy _ (mem_filter.mp he).2
    _ ≤ R.weight J :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ R.energy_nonneg hγ _

omit [Fintype G] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq G] in
variable {Λ} in
/-- The holonomy of a path does not depend on the links that the path does not follow. -/
theorem holonomy_mulSingle_mul {a : E} (h : G) (g : E → G) : ∀ {x y : V} (q : Λ.Path x y),
    a ∉ q.links → q.holonomy (Pi.mulSingle a h * g) = q.holonomy g
  | _, _, .nil _, _ => rfl
  | _, _, .forward e q, ha => by
    rw [Lattice.Path.links, mem_insert, not_or] at ha
    simp [Lattice.Path.holonomy, holonomy_mulSingle_mul h g q ha.2, Ne.symm ha.1]
  | _, _, .backward e q, ha => by
    rw [Lattice.Path.links, mem_insert, not_or] at ha
    simp [Lattice.Path.holonomy, holonomy_mulSingle_mul h g q ha.2, Ne.symm ha.1]

end Invariance

/-! ### The gap on an arbitrary lattice -/

section Lattice

variable {Λ : Lattice V E} (D : G →* Matrix n n ℂ) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) {c : G → ℂ} {γ : ℝ} {v : P → G → ℂ} {m k : ℕ} {w : ℝ}

/-- **The gap at strong coupling on an arbitrary lattice, for an arbitrary finite gauge group.** Let
the electric operator of a link be that of a class function `c`, zero on the constants and at least
`γ > 0` on the functions of mean zero, and let the plaquette term of `p` be a real class function
`v p` of the holonomy. Let every nonempty bridgeless set of links have at least `m > 0` links, every
link lie on at most `k` plaquettes, `‖v p(hol_p)‖ ≤ w` in the Fourier algebra norm, and
`2 Σ_{h ≠ 1} |c(h)| ≤ ρ γ`. If `k w (2 + t) ≤ m γ t (1 - ρ t)` with `0 ≤ t` and `ρ t ≤ 1`, then
`Σ_e T_e - Σ_p v_p(hol_p)` has a unique gauge-invariant ground state, and every other
gauge-invariant energy is at least `m γ (1 - ρ t)` above it. -/
theorem hasGroundStateGap_strongCoupling_param [DecidableEq G] {ρ t : ℝ} (hc : IsGappedKernel c γ)
    (hm : 0 < m) (hmin : ∀ X : Finset E, Λ.IsBridgeless (· ∈ X) → X.Nonempty → m ≤ #X)
    (hk : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ k)
    (hv : ∀ p h, star (v p h) = v p h) (hvc : ∀ p h u, v p (u * h * u⁻¹) = v p h) (hw0 : 0 ≤ w)
    (hw : ∀ p, fourierNorm (fun g : E → G ↦ v p ((plaq p).2.holonomy g)) ≤ w)
    (hρ0 : 0 ≤ ρ) (hρ : 2 * ∑ h ∈ univ.erase 1, ‖c h‖ ≤ ρ * γ) (ht : 0 ≤ t) (hρt : ρ * t ≤ 1)
    (hβ : k * w * (2 + t) ≤ m * γ * t * (1 - ρ * t)) :
    HasGroundStateGap
      (∑ e, (pureSystem (𝕜 := ℂ) D Λ).linkEmb e (electric ℂ c) -
        ∑ p, holonomyOp (plaq p).2 (v p) : Module.End ℂ (PureState ℂ G V E))
      (pureSystem (𝕜 := ℂ) D Λ).physical (m * γ * (1 - ρ * t)) := by
  obtain ⟨L, _, _, ⟨R⟩⟩ := hc.exists_siteResolution
  have hΛ : 0 < m * γ := mul_pos (by exact_mod_cast hm) hc.pos
  refine HasGroundStateGap.of_equiv waveFunction (waveFunction_hamiltonian D plaq c v)
    (mem_physical_iff_waveFunction Λ D) ?_
  refine hasGroundStateGap_productHamiltonian R (B := k * w) hc hΛ
    (fun J hJ F hF hJF ↦ le_weight_of_comp_ne_zero Λ R hc.pos hc.sum_eq_zero hmin hJ hF hJF)
    (fun x ↦ by simp only [star_sum, hv]) ?_ (fun a ↦ ?_) hρ0 hρ ht hρt hβ
  · rw [mem_invariantFunctions_gaugeTranslations_iff]
    intro u g
    simp only [holonomy_gaugeAct, hvc]
  · have h1 : (fun g : E → G ↦ ∑ p, v p ((plaq p).2.holonomy g)) =
        ∑ p, fun g ↦ v p ((plaq p).2.holonomy g) := by
      funext g
      simp
    rw [h1]
    refine (R.siteNorm_sum_le a _ _).trans ?_
    calc _ ≤ ∑ p, if a ∈ (plaq p).2.links then w else 0 := by
          refine sum_le_sum fun p _ ↦ ?_
          split_ifs with ha
          · exact (R.siteNorm_le_fourierNorm a _).trans (hw p)
          · refine (R.siteNorm_eq_zero hc.pos hc.sum_eq_zero fun h x ↦ ?_).le
            rw [holonomy_mulSingle_mul h x _ ha]
      _ = #{p | a ∈ (plaq p).2.links} * w := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ k * w := mul_le_mul_of_nonneg_right (by exact_mod_cast hk a) hw0

/-- **The gap at strong coupling on an arbitrary lattice, with explicit constants**: in the setting
of `LGT.GroupElement.hasGroundStateGap_strongCoupling_param`, with `C = Σ_{h ≠ 1} |c(h)|`, if
`2 (γ + 8 C) k w ≤ m γ²`, the gap above the unique gauge-invariant ground state is at least
`m γ - 8 C k w / γ`. -/
theorem hasGroundStateGap_strongCoupling [DecidableEq G] (hc : IsGappedKernel c γ)
    (hm : 0 < m) (hmin : ∀ X : Finset E, Λ.IsBridgeless (· ∈ X) → X.Nonempty → m ≤ #X)
    (hk : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ k)
    (hv : ∀ p h, star (v p h) = v p h) (hvc : ∀ p h u, v p (u * h * u⁻¹) = v p h) (hw0 : 0 ≤ w)
    (hw : ∀ p, fourierNorm (fun g : E → G ↦ v p ((plaq p).2.holonomy g)) ≤ w)
    (hβ : 2 * (γ + 8 * ∑ h ∈ univ.erase 1, ‖c h‖) * (k * w) ≤ m * γ ^ 2) :
    HasGroundStateGap
      (∑ e, (pureSystem (𝕜 := ℂ) D Λ).linkEmb e (electric ℂ c) -
        ∑ p, holonomyOp (plaq p).2 (v p) : Module.End ℂ (PureState ℂ G V E))
      (pureSystem (𝕜 := ℂ) D Λ).physical
      (m * γ - 8 * (∑ h ∈ univ.erase 1, ‖c h‖) * (k * w) / γ) := by
  set C := ∑ h ∈ univ.erase 1, ‖c h‖
  have hγ := hc.pos
  have hC : 0 ≤ C := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hργ : 2 * C / γ * γ = 2 * C := div_mul_cancel₀ _ hγ.ne'
  obtain ⟨t, ht, hρt, hBt, hgap⟩ := exists_gap_parameter (Λ := m * γ) (B := k * w)
    (ρ := 2 * C / γ) (mul_pos (by exact_mod_cast hm) hγ) (by positivity) (by
      refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (hβ.trans (le_of_eq ?_))) hγ
      · linear_combination 8 * (k * w) * hργ
      · ring)
  have h := hasGroundStateGap_strongCoupling_param D plaq hc hm hmin hk hv hvc hw0 hw
    (by positivity) hργ.ge ht hρt hBt
  rw [hgap] at h
  convert h using 1
  field_simp
  ring

end Lattice

/-! ### The Kogut–Susskind Hamiltonian -/

section KogutSusskind

variable {Λ : Lattice V E} (D : G →* Matrix n n ℂ) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) {c : G → ℂ} (hcc : ∀ g u, c (u * g * u⁻¹) = c g) (β : ℝ)

/-- **The couplings of the pure Kogut–Susskind Hamiltonian** of a finite gauge group: the electric
operator of the class function `c` on every link, and the Wilson loops of `D` around every
plaquette in both directions with the coupling `-β`, that is
`H = Σ_e T_e - β Σ_p (W_p + W_p†)`. Source: arXiv:1409.3085v2, `mag` (lines 387–390) and
`electricp` (lines 403–407). -/
def pureCouplings : (pureSystem (𝕜 := ℂ) D Λ).KogutSusskind (P ⊕ P) Empty where
  electric _ := electric ℂ c
  electric_mem _ := electric_mem_invariants D c hcc
  mass _ := 0
  mass_mem _ := zero_mem _
  plaquette := Sum.elim plaq fun p ↦ ⟨(plaq p).1, (plaq p).2.reverse⟩
  plaquetteCoupling _ := -(β : ℂ)
  hop := Empty.elim
  hopCoupling := Empty.elim

variable {D} in
/-- The Hamiltonian of `LGT.GroupElement.pureCouplings` is the electric term plus the magnetic
Hamiltonian. -/
theorem hamiltonian_pureCouplings (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    (pureCouplings D plaq hcc β).interaction.hamiltonian =
      ∑ e, (pureSystem (𝕜 := ℂ) D Λ).linkEmb e (electric ℂ c) +
        magneticHamiltonian plaq D β := by
  rw [magneticHamiltonian_eq_wilsonLoop_reverse plaq β hD]
  simp only [LocalNet.Interaction.hamiltonian, GaugeSystem.KogutSusskind.interaction,
    Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term, pureCouplings, map_zero,
    sum_const_zero, univ_eq_empty, sum_empty, add_zero, zero_add, Sum.elim_inl, Sum.elim_inr,
    ← smul_sum, ← sum_add_distrib]

omit [Fintype G] [Fintype V] [Fintype E] in
/-- The magnetic Hamiltonian is a sum of operators of the real class function
`β (χ_D(h) + χ_D(h)*)` of the holonomies. -/
theorem magneticHamiltonian_eq_neg_sum_holonomyOp [Finite V] [Finite E] :
    magneticHamiltonian plaq D β =
      -∑ p, holonomyOp (plaq p).2 fun h ↦ (β : ℂ) * ((D h).trace + star (D h).trace) := by
  refine (pureBasis ℂ G V E).ext fun q ↦ ?_
  simp only [magneticHamiltonian, wilsonLoop_eq_holonomyOp, LinearMap.smul_apply,
    LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.add_apply, holonomyOp_pureBasis,
    ← add_smul, ← sum_smul, smul_smul, ← neg_smul, ← mul_sum, neg_mul]

variable {γ : ℝ} {m k : ℕ} {s : ℝ}

variable {D} in
/-- **The gap of the Kogut–Susskind Hamiltonian at strong coupling on an arbitrary lattice.** Let
the characters of the holonomy of every plaquette and of its inverse have norm at most `s`. In the
setting of `LGT.GroupElement.hasGroundStateGap_strongCoupling`, for
`2 (γ + 8 C) k (2 |β| s) ≤ m γ²`, the Hamiltonian `Σ_e T_e - β Σ_p (W_p + W_p†)` has a unique
gauge-invariant ground state with a gap at least `m γ - 8 C k (2 |β| s) / γ`. -/
theorem hasGroundStateGap_pureCouplings [DecidableEq G] (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hc : IsGappedKernel c γ)
    (hm : 0 < m) (hmin : ∀ X : Finset E, Λ.IsBridgeless (· ∈ X) → X.Nonempty → m ≤ #X)
    (hk : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ k) (hs0 : 0 ≤ s)
    (hs : ∀ p, fourierNorm (fun g : E → G ↦ (D ((plaq p).2.holonomy g)).trace) ≤ s)
    (hs' : ∀ p, fourierNorm (fun g : E → G ↦ (D ((plaq p).2.holonomy g)⁻¹).trace) ≤ s)
    (hβ : 2 * (γ + 8 * ∑ h ∈ univ.erase 1, ‖c h‖) * (k * (2 * |β| * s)) ≤ m * γ ^ 2) :
    HasGroundStateGap (pureCouplings D plaq hc.conj β).interaction.hamiltonian
      (pureSystem (𝕜 := ℂ) D Λ).physical
      (m * γ - 8 * (∑ h ∈ univ.erase 1, ‖c h‖) * (k * (2 * |β| * s)) / γ) := by
  rw [hamiltonian_pureCouplings plaq hc.conj β hD, magneticHamiltonian_eq_neg_sum_holonomyOp,
    ← sub_eq_add_neg]
  refine hasGroundStateGap_strongCoupling D plaq hc hm hmin hk (fun p h ↦ ?_) (fun p h u ↦ ?_)
    (by positivity) (fun p ↦ ?_) hβ
  · simp [add_comm]
  · rw [map_mul, Matrix.trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  · simp only [star_trace_eq_trace_inv hD]
    refine (fourierNorm_smul (β : ℂ)
      ((fun g : E → G ↦ (D ((plaq p).2.holonomy g)).trace) +
        fun g : E → G ↦ (D ((plaq p).2.holonomy g)⁻¹).trace)).le.trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |β| * (s + s) := mul_le_mul_of_nonneg_left
          ((fourierNorm_add_le _ _).trans (add_le_add (hs p) (hs' p))) (abs_nonneg _)
      _ = _ := by ring

variable {D} in
/-- **The gap when every plaquette is a square**, `g₁ g₂ g₃⁻¹ g₄⁻¹` as in arXiv:1409.3085v2, `mag`,
for a unitary representation `D` of dimension `d`: with at most `2 r` plaquettes at a link, if
`8 (γ + 8 C) r |β| d³ ≤ m γ²`, the gap is at least `m γ - 32 C r |β| d³ / γ`. -/
theorem hasGroundStateGap_pureCouplings_square [DecidableEq G]
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hc : IsGappedKernel c γ)
    (hm : 0 < m) (hmin : ∀ X : Finset E, Λ.IsBridgeless (· ∈ X) → X.Nonempty → m ≤ #X) {r : ℕ}
    (hk : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ 2 * r)
    (hsq : ∀ p, ∃ e₁ e₂ e₃ e₄, ∀ g : E → G,
      (plaq p).2.holonomy g = g e₁ * g e₂ * (g e₃)⁻¹ * (g e₄)⁻¹)
    (hβ : 8 * (γ + 8 * ∑ h ∈ univ.erase 1, ‖c h‖) * (r * |β| * Fintype.card n ^ 3) ≤ m * γ ^ 2) :
    HasGroundStateGap (pureCouplings D plaq hc.conj β).interaction.hamiltonian
      (pureSystem (𝕜 := ℂ) D Λ).physical
      (m * γ - 32 * (∑ h ∈ univ.erase 1, ‖c h‖) * (r * |β| * Fintype.card n ^ 3) / γ) := by
  have h := hasGroundStateGap_pureCouplings plaq β (k := 2 * r) (s := (Fintype.card n : ℝ) ^ 3) hD
    hc hm hmin hk (by positivity)
    (fun p ↦ by
      obtain ⟨e₁, e₂, e₃, e₄, h⟩ := hsq p
      simp only [h]
      exact fourierNorm_trace_square_le hD e₁ e₂ e₃ e₄)
    (fun p ↦ by
      obtain ⟨e₁, e₂, e₃, e₄, h⟩ := hsq p
      have h1 : ∀ g : E → G, ((plaq p).2.holonomy g)⁻¹ = g e₄ * g e₃ * (g e₂)⁻¹ * (g e₁)⁻¹ :=
        fun g ↦ by rw [h]; group
      simp only [h1]
      exact fourierNorm_trace_square_le hD e₄ e₃ e₂ e₁)
    (le_trans (le_of_eq (by push_cast; ring)) hβ)
  convert h using 1
  push_cast
  ring

end KogutSusskind

/-! ### The square lattice and the hypercubic lattice -/

section Torus

variable {L : ℕ} [NeZero L] {D : G →* Matrix n n ℂ} {c : G → ℂ} {γ : ℝ}

omit [Fintype G] in
/-- Every link of the torus lies on at most two plaquettes. -/
theorem _root_.LGT.card_filter_mem_links_squarePlaquette_le (e : (ZMod L × ZMod L) × Bool) :
    #{v : ZMod L × ZMod L | e ∈ (squarePlaquette v).links} ≤ 2 := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  refine (card_le_card (t := {(x, y), if b then (x - 1, y) else (x, y - 1)})
    fun v hv ↦ ?_).trans card_le_two
  have h := (mem_filter.mp hv).2
  simp only [squarePlaquette, Lattice.Path.links, mem_insert, Prod.mk.injEq] at h
  obtain ⟨v₁, v₂⟩ := v
  cases b <;> simp_all [eq_sub_iff_add_eq]
  all_goals tauto

/-- **The gap on the torus at strong coupling, for every finite gauge group and uniformly in the
size.** For `L ≥ 4` and `2 (γ + 8 C) |β| d³ ≤ γ²`, with `C = Σ_{h ≠ 1} |c(h)|` and `d` the dimension
of the unitary representation `D`, the Hamiltonian `Σ_e T_e - β Σ_p (W_p + W_p†)` on the `L × L`
torus has a unique gauge-invariant ground state, and every other gauge-invariant energy is at least
`4 (γ - 8 C |β| d³ / γ)` above it. -/
theorem hasGroundStateGap_torus [DecidableEq G] (hL : 4 ≤ L)
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hc : IsGappedKernel c γ) {β : ℝ}
    (hβ : 2 * (γ + 8 * ∑ h ∈ univ.erase 1, ‖c h‖) * (|β| * Fintype.card n ^ 3) ≤ γ ^ 2) :
    HasGroundStateGap
      (pureCouplings D (squareTorusPlaquettes L) hc.conj β).interaction.hamiltonian
      (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical
      (4 * (γ - 8 * (∑ h ∈ univ.erase 1, ‖c h‖) * (|β| * Fintype.card n ^ 3) / γ)) := by
  have h := hasGroundStateGap_pureCouplings_square (squareTorusPlaquettes L) β (m := 4) (r := 1)
    hD hc (by norm_num)
    (fun X hX ⟨e, he⟩ ↦ by simpa using four_le_card_of_isBridgeless hL hX ⟨e, he⟩)
    card_filter_mem_links_squarePlaquette_le
    (fun v ↦ ⟨_, _, _, _, fun g ↦ holonomy_squarePlaquette g v⟩) (by push_cast; linarith)
  convert h using 1
  push_cast
  ring

/-- **The gap on the torus of any size.** On a torus with `L ≤ 3` the shortest closed loop winds
around the torus and has fewer than four links. With no use of the length of the loops, the gap is
at least `γ - 32 C |β| d³ / γ` for every `L ≥ 1` and `8 (γ + 8 C) |β| d³ ≤ γ²`. -/
theorem hasGroundStateGap_torus_all [DecidableEq G]
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hc : IsGappedKernel c γ) {β : ℝ}
    (hβ : 8 * (γ + 8 * ∑ h ∈ univ.erase 1, ‖c h‖) * (|β| * Fintype.card n ^ 3) ≤ γ ^ 2) :
    HasGroundStateGap
      (pureCouplings D (squareTorusPlaquettes L) hc.conj β).interaction.hamiltonian
      (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical
      (γ - 32 * (∑ h ∈ univ.erase 1, ‖c h‖) * (|β| * Fintype.card n ^ 3) / γ) := by
  have h := hasGroundStateGap_pureCouplings_square (squareTorusPlaquettes L) β (m := 1) (r := 1)
    hD hc one_pos (fun X _ hX ↦ hX.card_pos) card_filter_mem_links_squarePlaquette_le
    (fun v ↦ ⟨_, _, _, _, fun g ↦ holonomy_squarePlaquette g v⟩) (by push_cast; linarith)
  convert h using 1
  push_cast
  ring

/-- **The gap on the torus for the electric term of arXiv:1409.3085v2, `electricp`** (lines
403–407), `Σ_e Σ_j E(j) Π_j` with the energies `E(j)` zero for the trivial representation `J₀` and
at least `γ > 0` for the others, and the magnetic term `mag` (lines 387–390) in a unitary
representation `D` of dimension `d`: a special case of `LGT.GroupElement.hasGroundStateGap_torus`,
with `c(h) = |G|⁻¹ Σ_j E(j) dim(j) χ_j(h)`. -/
theorem hasGroundStateGap_torus_energies [DecidableEq G] (hL : 4 ≤ L)
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ}
    (hU : ∀ J g, DJ J g ∈ Matrix.unitaryGroup (d J) ℂ)
    (hDJ : Function.Bijective (FiniteFourier.groupAlgebraMap DJ)) {J₀ : ι} [Nonempty (d J₀)]
    (hJ₀ : ∀ g, DJ J₀ g = 1) {f : ι → ℝ} (hγ : 0 < γ) (hf₀ : f J₀ = 0) (hf : ∀ J ≠ J₀, γ ≤ f J)
    {β : ℝ} (hβ : 2 * (γ + 8 * ∑ h ∈ univ.erase 1, ‖energyKernel DJ f h‖) *
      (|β| * Fintype.card n ^ 3) ≤ γ ^ 2) :
    HasGroundStateGap
      (pureCouplings D (squareTorusPlaquettes L)
        (isGappedKernel_energyKernel hU hDJ hJ₀ hγ hf₀ hf).conj β).interaction.hamiltonian
      (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical
      (4 * (γ - 8 * (∑ h ∈ univ.erase 1, ‖energyKernel DJ f h‖) *
        (|β| * Fintype.card n ^ 3) / γ)) :=
  hasGroundStateGap_torus hL hD (isGappedKernel_energyKernel hU hDJ hJ₀ hγ hf₀ hf) hβ

/-- **The gap on the torus with the same energy for all nontrivial representations.** For the
electric term `κ Σ_e (1 - |G|⁻¹ Σ_g Θ_g)`, equal to `κ` on every link that carries flux, and
`|β| d³ ≤ κ / 18`, the gap on the `L × L` torus with `L ≥ 4` is at least `4 (κ - 8 |β| d³)`, for
every finite group `G` and every unitary representation `D` of dimension `d`. -/
theorem hasGroundStateGap_torus_average [DecidableEq G] (hL : 4 ≤ L)
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {κ β : ℝ} (hκ : 0 < κ)
    (hβ : |β| * Fintype.card n ^ 3 ≤ κ / 18) :
    HasGroundStateGap
      (pureCouplings D (squareTorusPlaquettes L)
        ((isGappedKernel_averageKernel (G := G)).smul hκ).conj β).interaction.hamiltonian
      (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical
      (4 * (κ - 8 * (|β| * Fintype.card n ^ 3))) := by
  have hC : ∑ h ∈ univ.erase 1, ‖((κ : ℂ) • averageKernel G) h‖ ≤ κ := by
    simp only [Pi.smul_apply, norm_smul, ← mul_sum, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    exact mul_le_of_le_one_right hκ.le sum_norm_averageKernel_le
  set C := ∑ h ∈ univ.erase 1, ‖((κ : ℂ) • averageKernel G) h‖
  have hb : 0 ≤ |β| * (Fintype.card n : ℝ) ^ 3 := by positivity
  have h1 : (κ + 8 * C) * (|β| * Fintype.card n ^ 3) ≤ (9 * κ) * (κ / 18) :=
    mul_le_mul (by linarith) hβ hb (by positivity)
  refine (hasGroundStateGap_torus hL hD ((isGappedKernel_averageKernel (G := G)).smul hκ)
    (by rw [mul_one]; linarith)).mono ?_
  rw [mul_one]
  have h2 : 8 * C * (|β| * Fintype.card n ^ 3) / κ ≤ 8 * (|β| * Fintype.card n ^ 3) := by
    rw [div_le_iff₀ hκ]
    have := mul_le_mul_of_nonneg_right hC hb
    linarith
  linarith

end Torus

section Rectangle

variable {D : G →* Matrix n n ℂ} {c : G → ℂ} {γ : ℝ}

/-- Every link of the rectangle lies on at most two plaquettes. -/
theorem _root_.LGT.card_filter_mem_links_rectanglePlaquette_le {a b : ℕ}
    (e : (Fin a × Fin (b + 1)) ⊕ (Fin (a + 1) × Fin b)) :
    #{p : Fin a × Fin b | e ∈ (rectanglePlaquette p).links} ≤ 2 := by
  have key : ∀ (f : Fin a × Fin b → Bool), (∀ p q, f p = f q →
      e ∈ (rectanglePlaquette p).links → e ∈ (rectanglePlaquette q).links → p = q) →
      #{p : Fin a × Fin b | e ∈ (rectanglePlaquette p).links} ≤ 2 :=
    fun f hf ↦ (card_le_card_of_injOn f (t := univ) (fun _ _ ↦ mem_univ _)
      fun p hp q hq h ↦ hf p q h (by simpa using hp) (by simpa using hq)).trans (by simp)
  simp only [rectanglePlaquette, Lattice.Path.links, mem_insert, notMem_empty, or_false] at key ⊢
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · refine key (fun p ↦ decide (j = p.2.castSucc)) fun p q h hp hq ↦ ?_
    simp only [Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_or, or_false,
      decide_eq_decide] at h hp hq
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h hp hq ⊢
    omega
  · refine key (fun p ↦ decide (i = p.1.castSucc)) fun p q h hp hq ↦ ?_
    simp only [Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_or,
      decide_eq_decide] at h hp hq
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h hp hq ⊢
    omega

/-- **The gap on the open rectangle at strong coupling, for every finite gauge group and uniformly
in the size**: for `2 (γ + 8 C) |β| d³ ≤ γ²`, on every `a × b` rectangle, the gauge-invariant ground
state of `Σ_e T_e - β Σ_p (W_p + W_p†)` is unique and every other gauge-invariant energy is at least
`4 (γ - 8 C |β| d³ / γ)` above it. -/
theorem hasGroundStateGap_rectangle [DecidableEq G] (a b : ℕ)
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hc : IsGappedKernel c γ) {β : ℝ}
    (hβ : 2 * (γ + 8 * ∑ h ∈ univ.erase 1, ‖c h‖) * (|β| * Fintype.card n ^ 3) ≤ γ ^ 2) :
    HasGroundStateGap
      (pureCouplings D (Λ := squareRectangle a b)
        (fun p : Fin a × Fin b ↦ ⟨_, rectanglePlaquette p⟩) hc.conj β).interaction.hamiltonian
      (pureSystem (𝕜 := ℂ) D (squareRectangle a b)).physical
      (4 * (γ - 8 * (∑ h ∈ univ.erase 1, ‖c h‖) * (|β| * Fintype.card n ^ 3) / γ)) := by
  have h := hasGroundStateGap_pureCouplings_square (Λ := squareRectangle a b)
    (fun p : Fin a × Fin b ↦ ⟨_, rectanglePlaquette p⟩) β (m := 4) (r := 1) hD hc (by norm_num)
    (fun X hX ⟨e, he⟩ ↦ by simpa using four_le_card_rectangle hX ⟨e, he⟩)
    card_filter_mem_links_rectanglePlaquette_le
    (fun p ↦ ⟨_, _, _, _, fun g ↦ holonomy_rectanglePlaquette g p⟩) (by push_cast; linarith)
  convert h using 1
  push_cast
  ring

end Rectangle

section Hypercubic

variable {D : G →* Matrix n n ℂ} {c : G → ℂ} {γ : ℝ}

/-- **The gap on the open hypercubic lattice at strong coupling, for every finite gauge group, in
every dimension and uniformly in the size.** The plaquettes `(x, μ, ν)` with `μ ≠ ν` list every
square twice, once for each orientation, so the coupling of a square is `β` when each term has the
coupling `β / 2`. In dimension `D₀`, for `2 (γ + 8 C) (D₀ - 1) |β| d³ ≤ γ²`, the gauge-invariant
ground state is unique and every other gauge-invariant energy is at least
`4 (γ - 8 C (D₀ - 1) |β| d³ / γ)` above it. -/
theorem hasGroundStateGap_hypercubicOpen [DecidableEq G] (D₀ L : ℕ)
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hc : IsGappedKernel c γ) {β : ℝ}
    (hβ : 2 * (γ + 8 * ∑ h ∈ univ.erase 1, ‖c h‖) *
      ((D₀ - 1 : ℕ) * |β| * Fintype.card n ^ 3) ≤ γ ^ 2) :
    HasGroundStateGap
      (pureCouplings D (Λ := hypercubicOpen L D₀)
        (fun p : HypercubicOpenPlaquetteIndex L D₀ ↦ ⟨_, hypercubicOpenPlaquette p⟩) hc.conj
        (β / 2)).interaction.hamiltonian
      (pureSystem (𝕜 := ℂ) D (hypercubicOpen L D₀)).physical
      (4 * (γ - 8 * (∑ h ∈ univ.erase 1, ‖c h‖) *
        ((D₀ - 1 : ℕ) * |β| * Fintype.card n ^ 3) / γ)) := by
  have hs : ((2 * (D₀ - 1) : ℕ) : ℝ) * |β / 2| = (D₀ - 1 : ℕ) * |β| := by
    rw [abs_div, abs_two]
    push_cast
    ring
  have h := hasGroundStateGap_pureCouplings_square (Λ := hypercubicOpen L D₀)
    (fun p : HypercubicOpenPlaquetteIndex L D₀ ↦ ⟨_, hypercubicOpenPlaquette p⟩) (β / 2)
    (m := 4) (r := 2 * (D₀ - 1)) hD hc (by norm_num)
    (fun X hX ⟨e, he⟩ ↦ by simpa using four_le_card_hypercubicOpen hX ⟨e, he⟩)
    (fun e ↦ (card_filter_mem_links_hypercubicOpenPlaquette_le e).trans (by omega))
    (fun p ↦ ⟨_, _, _, _, fun g ↦ holonomy_hypercubicOpenPlaquette g p⟩)
    (by rw [hs]; push_cast; linarith)
  rw [hs] at h
  convert h using 1
  push_cast
  ring

end Hypercubic

end GroupElement

end LGT

end
