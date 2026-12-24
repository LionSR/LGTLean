/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TruncatedU1.Defs
import LGTLean.Reduction.GaussPenaltyLinkHopping

/-!
# The protection of the Gauss law of a truncated `U(1)` theory on any lattice

Let
```
H₀ = Σ_e h_e(E_e) + Σ_v m_v n_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)
```
be the Hamiltonian of a `U(1)` lattice gauge theory on any finite lattice, with links of finitely
many fluxes, `|E_e| ≤ f`, and link variables of norm at most one: the truncation of the
Kogut–Susskind Hamiltonian, for which `h_e(E) = (g²/2) E²`, or a quantum link model. For an
arbitrary perturbation `Σ_j W_j` by self-adjoint terms localized in sets `T_j` of vertices, with
`Q_v = n_v - s_v - div_v E` the Gauss law at `v`:

* **Penalty.** Under `λ Σ_v Q_v² + H₀ + Σ_j W_j` the sum `Σ_v Q_v²` changes by at most
  `2 |V| J(0) / λ` at all times (`penalty`).
* **Linear protection.** Under `λ Σ_v c_v Q_v + H₀ + Σ_j W_j`, with integer coefficients
  `1 ≤ c_v ≤ (2 g f + 2)^{N - 1}` that do not depend on the number of vertices, every `Q_v` is
  conserved up to `2 ‖Q_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ' (R + 1)})`
  (`exists_linear_protection`, `exists_linear_protection_of_degree`).

Here `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')` and `J(κ)` is `LGT.couplingStrength` with `u = 1`:
```
J(κ) = g e^{2 κ} (ε + 2 t) + e^κ μ + p e^{s κ} β + b e^{r κ} δ
```
if at most `g` links end at a vertex, at most `p` plaquettes with at most `s` vertices pass through
it, and it lies in at most `b` of the sets `T_j`, which have at most `r` vertices, and `ε`, `μ`,
`β`, `t`, `δ` bound `|h_e|`, `|m_v|`, `|β_p|`, `|t_e|` and `‖W_j‖`. The cutoff `f` enters only
through `ε`, the coefficients `c_v` and `‖Q_v‖ ≤ g f + |s_v| + 1`
(`LGT.TruncatedU1.norm_gaussOp_le`).

**Scope restriction (truncation):** the flux takes finitely many values on every link. For the
untruncated link of `U(1)` the generators `Q_v` and the electric terms are unbounded and these
estimates, which are in operator norm, do not apply; the protection of states of bounded flux in the
untruncated theory is in `LGTLean.Models.FluxMatter.GaussProtection`. The example of the source has
links with two states, `K = {0, 1}` in `LGT.FluxLink.weighted`, and is written there after a
particle–hole transformation of every second vertex. See
`docs/paper-gaps/truncated_u1_protection.tex`.

Source: Halimeh, Lang, Mildenberger, Jiang and Hauke, arXiv:2007.00668, lines 60–254. The
Hamiltonian is that of Zohar and Burrello, arXiv:1409.3085v2, with the truncation of
lines 569–573.

## Main results

* `LGT.TruncatedU1.penalty`.
* `LGT.TruncatedU1.exists_linear_protection`,
  `LGT.TruncatedU1.exists_linear_protection_of_degree`.
-/

open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace TruncatedU1

open ManyBody ManyBody.Potential PeriodicAverage GaugeSystem HardCoreBoson

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] (Λ : Lattice V E) {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
  (F : ∀ e, FluxLink ℂ (X e)) (s : V → ℤ)

/-! ### The adjoints and the norms of the terms -/

theorem isSelfAdjointString : IsSelfAdjointString (system c Λ F s) fun _ ↦ parity ℂ := fun v ↦
  conjTranspose_configurationSystem_matterEmb _ _ _ v fun o o' ↦ by
    cases o <;> cases o' <;> simp [parity_single]

theorem isAdjointMatter : IsAdjointMatter (system c Λ F s) := fun v _ ↦
  conjTranspose_configurationSystem_matterEmb _ _ _ v create_single_apply_eq_star

theorem isAdjointLink : (system c Λ F s).IsAdjointLink := fun e _ _ ↦
  conjTranspose_configurationSystem_linkEmb _ _ _ e (F e).lower_eq_star

variable {F} in
theorem norm_linkEmb_diagEnd_le (e : E) {φ : X e → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖φ x‖ ≤ C) : ‖(system c Λ F s).linkEmb e (diagEnd φ)‖ ≤ C := by
  rw [configurationSystem_linkEmb_diagEnd, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).mpr fun q ↦ h (q.1 e)

variable {F} in
theorem norm_U_le_one (hF : ∀ e, (F e).IsContractive) (e : E) :
    ‖(system c Λ F s).U e () ()‖ ≤ 1 := by
  obtain ⟨w, hw, h⟩ := hF e
  have h1 : star ((system c Λ F s).U e () ()) * (system c Λ F s).U e () () =
      (system c Λ F s).linkEmb e (diagEnd w) := by
    rw [isAdjointLink c Λ F s e () ()]
    exact (map_mul ((system c Λ F s).linkEmb e) (F e).lower (F e).raise).symm.trans
      (congrArg _ h)
  have h2 : ‖(system c Λ F s).U e () ()‖ * ‖(system c Λ F s).U e () ()‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h1]
    exact norm_linkEmb_diagEnd_le c Λ s e zero_le_one hw
  nlinarith [norm_nonneg ((system c Λ F s).U e () ())]

theorem norm_ψ_le_one (v : V) :
    ‖(system c Λ F s).matterEmb v (((system c Λ F s).matter v).ψ ())‖ ≤ 1 := by
  have h1 : star ((system c Λ F s).matterEmb v (((system c Λ F s).matter v).ψ ())) *
      (system c Λ F s).matterEmb v (((system c Λ F s).matter v).ψ ()) =
      (system c Λ F s).matterEmb v (number ℂ) := by
    rw [isAdjointMatter c Λ F s v ()]
    refine (map_mul _ _ _).symm.trans (congrArg _ (ext_site fun o ↦ ?_))
    change create ℂ (annihilate ℂ _) = _
    cases o <;> simp
  have h2 : ‖(system c Λ F s).matterEmb v (number ℂ)‖ ≤ 1 := by
    rw [number, configurationSystem_matterEmb_diagEnd, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q ↦ ?_
    split_ifs <;> simp
  rw [← h1, CStarRing.norm_star_mul_self] at h2
  nlinarith [norm_nonneg ((system c Λ F s).matterEmb v (((system c Λ F s).matter v).ψ ()))]

private theorem one_le_width (g f : ℕ) : (1 : ℤ) ≤ 2 * g * f + 2 := by
  have : (0 : ℤ) ≤ 2 * g * f := by positivity
  lia

/-- The values of `Q_v` lie in an interval of length `2 g f + 1`. -/
theorem abs_sub_lt_width (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {f : ℕ}
    (hf : ∀ e x, |(F e).flux x| ≤ f) {g : ℕ} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (v : V)
    (μ : ℝ) (hμ : μ ∈ spectrum ℝ (gaussOp c Λ F s v)) (ν : ℝ)
    (hν : ν ∈ spectrum ℝ (gaussOp c Λ F s v)) : |μ - ν| < (2 * g * f + 2 : ℤ) := by
  obtain ⟨q, rfl⟩ := exists_gaussValue_of_mem_spectrum c Λ F s hμ
  obtain ⟨q', rfl⟩ := exists_gaussValue_of_mem_spectrum c Λ F s hν
  have h1 := abs_gaussValue_sub_le Λ F s hloop hf (hg v) q q'
  exact_mod_cast h1.trans_lt (by lia)

/-! ### The Hamiltonian -/

section Hamiltonian

variable {P : Type*} (h : ∀ e, X e → ℝ) (m : V → ℝ) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (t : E → ℂ)

/-- **The Hamiltonian of the truncated theory**: a real function `h_e` of the flux on every link, a
mass `m_v` at every vertex, the plaquettes `plaq` with couplings `β`, and the hopping
`t_e ψ†_x U_e ψ_y + h.c.` along every link. Source: arXiv:1409.3085v2, `Hint` (lines 343–351),
`mag` (lines 387–390), with the truncation of lines 569–573. -/
def model : (system c Λ F s).KogutSusskind P (E × Bool) :=
  KogutSusskind.linkHopping (system c Λ F s) (fun e ↦ diagEnd fun x ↦ (h e x : ℂ))
    (fun e ↦ (F e).diagEnd_mem_invariants c _) (fun v ↦ (m v : ℂ) • number ℂ)
    (fun v ↦ Subalgebra.smul_mem _ (number_mem_invariants c (s v)) _) plaq β t fun e ↦ star (t e)

/-- The vertices of a hop along a link are the ends of the link. -/
theorem vertices_hop_model (i : E × Bool) :
    ((model c Λ F s h m plaq β t).hop i).2.2.vertices = Λ.linkEnds i.1 := by
  obtain ⟨e, _ | _⟩ := i
  · rfl
  · exact pair_comm _ _

/-- **The plaquettes are listed in both orientations**: `ρ` exchanges the orientations, with
conjugate couplings, the same vertices, and the Wilson loop of the reversed path. For links that are
not invertible the last condition concerns the Wilson loops of the given theory; a condition on the
holonomies of a group would not see `U U†` along a link that is passed back and forth. -/
structure IsOrientationReversal (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (ρ : P → P) :
    Prop where
  /-- Reversing the orientation twice changes nothing. -/
  involutive : Function.Involutive ρ
  /-- The two orientations have conjugate couplings. -/
  coupling : ∀ p, β (ρ p) = star (β p)
  /-- The two orientations have the same vertices. -/
  vertices : ∀ p, (plaq (ρ p)).2.vertices = (plaq p).2.vertices
  /-- The Wilson loop of the reversed plaquette is that of the reversed path. -/
  wilsonLoop : ∀ p, (system c Λ F s).wilsonLoop (plaq (ρ p)).2 =
    (system c Λ F s).wilsonLoop (plaq p).2.reverse

theorem isSelfAdjoint_electric (e : E) :
    IsSelfAdjoint ((system c Λ F s).linkEmb e (diagEnd fun x ↦ (h e x : ℂ))) :=
  conjTranspose_configurationSystem_linkEmb _ _ _ e fun x y ↦ by
    rw [diagEnd_single, diagEnd_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [hxy, Ne.symm hxy]

theorem isSelfAdjoint_mass (v : V) :
    IsSelfAdjoint ((system c Λ F s).matterEmb v ((m v : ℂ) • number ℂ)) :=
  conjTranspose_configurationSystem_matterEmb _ _ _ v fun o o' ↦ by
    cases o <;> cases o' <;> simp [number]

end Hamiltonian

/-! ### Self-adjointness -/

section Swap

variable {G : Type*} [Group G] {c : G →* ℂˣ} {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
  {F : ∀ e, FluxLink ℂ (X e)} {s : V → ℤ} {P : Type*} {h : ∀ e, X e → ℝ} {m : V → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ρ : P → P}
  (hρ : IsOrientationReversal c Λ F s plaq β ρ)
include hρ

/-- **Every term of the Hamiltonian is sent to its adjoint** by the exchange of the two directions
of every link and of the two orientations of every plaquette. -/
theorem fermionicTerm_model_swap (i : E ⊕ V ⊕ P ⊕ (E × Bool)) :
    (model c Λ F s h m plaq β t).fermionicTerm (fun _ ↦ parity ℂ)
        (KogutSusskind.linkHoppingSwap ρ i) =
      star ((model c Λ F s h m plaq β t).fermionicTerm (fun _ ↦ parity ℂ) i) :=
  KogutSusskind.fermionicTerm_linkHoppingSwap _ _ _ _ _ _ _ _ _
    (isSelfAdjoint_electric c Λ F s h) (isSelfAdjoint_mass c Λ F s m)
    hρ.coupling (fun q ↦ (hρ.wilsonLoop q).trans (star_wilsonLoop (isAdjointLink c Λ F s) _).symm)
    (fun _ ↦ rfl)
    (fun _ ↦ star_fermionHopping (isSelfAdjointString c Λ F s) (isAdjointMatter c Λ F s) _ _
      fun a b ↦ star_wilsonLine (isAdjointLink c Λ F s) _ a b) i

/-- The potential of the Hamiltonian is self-adjoint. -/
theorem star_gather_model [Fintype P] :
    star (gather (model c Λ F s h m plaq β t).vertexSupport
        ((model c Λ F s h m plaq β t).fermionicTerm fun _ ↦ parity ℂ)) =
      gather (model c Λ F s h m plaq β t).vertexSupport
        ((model c Λ F s h m plaq β t).fermionicTerm fun _ ↦ parity ℂ) :=
  KogutSusskind.star_gather_linkHopping hρ.involutive hρ.vertices (fermionicTerm_model_swap hρ)

end Swap

/-! ### The protection -/

section Protection

variable {G : Type*} [Group G] {c : G →* ℂˣ} {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
  {F : ∀ e, FluxLink ℂ (X e)} {s : V → ℤ} {P : Type*} [Fintype P] {h : ∀ e, X e → ℝ} {m : V → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ρ : P → P}
  (hρ : IsOrientationReversal c Λ F s plaq β ρ) (hF : ∀ e, (F e).IsContractive)
  {J : Type*} [Fintype J] {T : J → Finset V}
  {W : J → Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ}
  (hW : ∀ j, IsSelfAdjoint (W j)) {g p l b r : ℕ} {ε μ β₀ t₀ δ : ℝ≥0}
  (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p)
  (hsz : ∀ q, #(plaq q).2.vertices ≤ l) (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r)
  (hε : ∀ e x, |h e x| ≤ ε) (hμ : ∀ v, |m v| ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
  (hδ : ∀ j, ‖W j‖ ≤ δ)

variable (c Λ F s h m plaq β t T W) in
include hF hg hp hsz hb hr hε hμ hβ ht hδ in
/-- **The numbers and the strengths of the terms** of the Hamiltonian. -/
def termBounds : (model c Λ F s h m plaq β t).TermBounds
    ((model c Λ F s h m plaq β t).fermionicTerm fun _ ↦ parity ℂ) T W :=
  KogutSusskind.linkHoppingTermBounds (u := 1) (fun _ ↦ parity ℂ) _ _ _ _ plaq β t _ T W hg hp
    hsz hb hr
    (fun e ↦ norm_linkEmb_diagEnd_le c Λ s e ε.coe_nonneg fun x ↦ by simpa using hε e x)
    (fun v ↦ by
      rw [map_smul, norm_smul, number, configurationSystem_matterEmb_diagEnd, l2_opNorm_diagonal,
        Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (hμ v) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q ↦ ?_)
        (norm_nonneg _) μ.coe_nonneg).trans_eq (mul_one _)
      split_ifs <;> simp)
    hβ ht (fun e ↦ (norm_star _).trans_le (ht e)) hδ
    (fun _ ↦ (norm_wilsonLoop_le_one (isAdjointLink c Λ F s) (norm_U_le_one c Λ s hF)
      _).trans_eq Nat.cast_one.symm)
    (fun _ ↦ (norm_fermionHopping_le_one (isAdjointLink c Λ F s) (norm_U_le_one c Λ s hF)
      (fun _ ↦ parity_mul_self) (isSelfAdjointString c Λ F s) (norm_ψ_le_one c Λ F s)
      (isAdjointMatter c Λ F s) _).trans_eq Nat.cast_one.symm)
    fun _ ↦ (norm_fermionHopping_le_one (isAdjointLink c Λ F s) (norm_U_le_one c Λ s hF)
      (fun _ ↦ parity_mul_self) (isSelfAdjointString c Λ F s) (norm_ψ_le_one c Λ F s)
      (isAdjointMatter c Λ F s) _).trans_eq Nat.cast_one.symm

theorem strength_termBounds (κ : ℝ) :
    (termBounds c Λ F s h m plaq β t hF T W hg hp hsz hb hr hε hμ hβ ht hδ).strength κ =
      couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ :=
  KogutSusskind.strength_linkHoppingTermBounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ

variable (c Λ F s) in
/-- **The net over the vertices**, in which the Gauss law `Q_v` is localized at `v`. -/
abbrev net : LocalNet ℂ V (Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ) :=
  (system c Λ F s).vertexNet (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ F s)

include hρ hF hW hg hp hsz hb hr hε hμ hβ ht hδ

/-- **The penalty `λ Σ_v Q_v²` of a truncated `U(1)` theory**: for every self-adjoint perturbation
`Σ_j W_j` whose terms belong to nonempty sets `T_j` of vertices,
`‖τ_x(Σ_v Q_v²) - Σ_v Q_v²‖ ≤ 2 |V| J(0) / λ` for all times under
`λ Σ_v Q_v² + H₀ + Σ_j W_j`, with `J(0) = g (ε + 2 t) + μ + p β + b δ`. -/
theorem penalty (hT : ∀ j, (T j).Nonempty) {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    ‖flow (lam • ∑ v, gaussOp c Λ F s v * gaussOp c Λ F s v +
          ((model c Λ F s h m plaq β t).fermionicHamiltonian (fun _ ↦ parity ℂ) + ∑ j, W j)) x
        (∑ v, gaussOp c Λ F s v * gaussOp c Λ F s v) -
        ∑ v, gaussOp c Λ F s v * gaussOp c Λ F s v‖ ≤
      Fintype.card V * (2 * couplingStrength g p l b r 1 ε μ β₀ t₀ δ 0 / lam) := by
  have h1 := KogutSusskind.penalty
    (termBounds c Λ F s h m plaq β t hF T W hg hp hsz hb hr hε hμ hβ ht hδ)
    (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ F s) (isSelfAdjoint_gaussOp c Λ F s)
    (hasIntegerSpectrum_gaussOp c Λ F s) (star_gather_model hρ) hW hT hl x
  rw [strength_termBounds] at h1
  exact h1

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {f : ℕ} (hf : ∀ e x, |(F e).flux x| ≤ f)
include hloop hf

/-- **The linear protection of a truncated `U(1)` theory with coefficients that do not depend on the
volume.** Let `Γ` be a graph on the vertices whose balls of radius `R - 1` have at most `N` vertices
and in which the ends of every link are adjacent and the plaquettes and the sets `T_j` are
connected. There are integers `1 ≤ c_v ≤ (2 g f + 2)^{N - 1}` such that, for `ln 2 / 2 ≤ κ' < κ₀`
and `λ ≥ κ' (R + 1) λ₁ / ln 2`, `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`, under
`λ Σ_v c_v Q_v + H₀ + Σ_j W_j`
`‖τ_x(Q_v) - Q_v‖ ≤ 2 ‖Q_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |x| J(κ₀) e^{-κ' (R + 1)})`
at every vertex and for all times. -/
theorem exists_linear_protection (hWT : ∀ j, W j ∈ (net c Λ F s).region (T j))
    (Γ : SimpleGraph V) (hΓl : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e))
    (hΓp : ∀ q, IsConnectedIn Γ (plaq q).2.vertices) (hΓT : ∀ j, IsConnectedIn Γ (T j)) {R N : ℕ}
    (hR : 1 ≤ R) (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * f + 2) ^ (N - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 *
          energyScale (couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : V) (x : ℝ),
        ‖flow (lam • ∑ u, (a u : ℝ) • gaussOp c Λ F s u +
            ((model c Λ F s h m plaq β t).fermionicHamiltonian (fun _ ↦ parity ℂ) + ∑ j, W j)) x
            (gaussOp c Λ F s v) - gaussOp c Λ F s v‖ ≤
          2 * ‖gaussOp c Λ F s v‖ *
            (energyScale (couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ₀) κ₀ κ' / lam *
              Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ₀ *
              Real.exp (-(κ' * (R + 1)))) := by
  have h1 := KogutSusskind.exists_linear_protection
    (termBounds c Λ F s h m plaq β t hF T W hg hp hsz hb hr hε hμ hβ ht hδ)
    (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ F s) (isSelfAdjoint_gaussOp c Λ F s)
    (hasIntegerSpectrum_gaussOp c Λ F s) (one_le_width g f)
    (abs_sub_lt_width c Λ F s hloop hf hg) (star_gather_model hρ) hW
    (KogutSusskind.fermionicTerm_mem_vertexNet _ (fun v ↦ isJWString_parity c (s v))
      (fun v ↦ (commute_parity_number (𝕜 := ℂ)).smul_right _) (isGaussLaw_gaussOp c Λ F s)) hWT Γ
    (by
      rintro (e | v | q | i)
      · exact isConnectedIn_pair (hΓl e)
      · exact isConnectedIn_singleton Γ v
      · exact hΓp q
      · change IsConnectedIn Γ ((model c Λ F s h m plaq β t).hop i).2.2.vertices
        rw [vertices_hop_model]
        exact isConnectedIn_pair (hΓl i.1)) hΓT hR hN
  simp only [strength_termBounds] at h1
  exact h1

/-- **The protection time of a truncated `U(1)` theory as a function of the largest coefficient**,
on any lattice: with `z ≥ 1` a bound on the number `g + p (l - 1) + 2 g + b (r - 1)` of neighbours
of a vertex, for every `N ≥ 1` there are integers `1 ≤ c_v ≤ (2 g f + 2)^{N - 1}` such that, for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (2 + ln N / ln (z + 1)) λ₁ / ln 2`,
`‖τ_x(Q_v) - Q_v‖ ≤`
`2 ‖Q_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |x| J(κ₀) e^{-κ'} N^{-κ' / ln (z + 1)})`. -/
theorem exists_linear_protection_of_degree (hWT : ∀ j, W j ∈ (net c Λ F s).region (T j)) {z N : ℕ}
    (hz : 1 ≤ z) (hB : g + p * (l - 1) + g * 2 + b * (r - 1) ≤ z) (hN : 1 ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * f + 2) ^ (N - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (2 + Real.log N / Real.log (z + 1)) / Real.log 2 *
          energyScale (couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : V) (x : ℝ),
        ‖flow (lam • ∑ u, (a u : ℝ) • gaussOp c Λ F s u +
            ((model c Λ F s h m plaq β t).fermionicHamiltonian (fun _ ↦ parity ℂ) + ∑ j, W j)) x
            (gaussOp c Λ F s v) - gaussOp c Λ F s v‖ ≤
          2 * ‖gaussOp c Λ F s v‖ *
            (energyScale (couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ₀) κ₀ κ' / lam *
              Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ₀ *
              (Real.exp (-κ') * (N : ℝ) ^ (-(κ' / Real.log (z + 1))))) := by
  have h1 := KogutSusskind.exists_linear_protection_of_degree
    (termBounds c Λ F s h m plaq β t hF T W hg hp hsz hb hr hε hμ hβ ht hδ)
    (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ F s) (isSelfAdjoint_gaussOp c Λ F s)
    (hasIntegerSpectrum_gaussOp c Λ F s) (one_le_width g f)
    (abs_sub_lt_width c Λ F s hloop hf hg) (star_gather_model hρ) hW
    (KogutSusskind.fermionicTerm_mem_vertexNet _ (fun v ↦ isJWString_parity c (s v))
      (fun v ↦ (commute_parity_number (𝕜 := ℂ)).smul_right _) (isGaussLaw_gaussOp c Λ F s)) hWT hz
    ((KogutSusskind.neighbours_linkHoppingTermBounds _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans_le hB) hN
  simp only [strength_termBounds] at h1
  exact h1

end Protection

end TruncatedU1

end LGT
