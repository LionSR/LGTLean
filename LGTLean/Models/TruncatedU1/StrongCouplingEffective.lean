/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Models.TruncatedU1.GaussProtectionHypercubic
import LGTLean.Reduction.GaussPenaltyEffective

/-!
# The effective Hamiltonian of a truncated `U(1)` theory at strong coupling

Consider the Hamiltonian of a `U(1)` lattice gauge theory with fermionic matter on any finite
lattice,
```
H = λ Σ_e E_e² + Σ_v m_v n_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.) + Σ_j W_j,
```
`λ = e²/2`, with links of finitely many integer fluxes, link variables of norm at most one, and
arbitrary further local terms `W_j` (`LGT.TruncatedU1.model`). The electric energy `N = Σ_e E_e²`
has integer spectrum, so that the local Schrieffer–Wolff transformation for a single charge applies,
and gives an effective Hamiltonian `Y H Y* = λ N + D̂ + V̂` of every order `1 ≤ n ≤ λ / λ₁`
(`LGT.TruncatedU1.exists_isEffectiveHamiltonian_electric`), with `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`
and the strength at a vertex
```
J = 2 g e^{2 κ₀} t + e^{κ₀} μ + p e^{s κ₀} β + b e^{r κ₀} δ.
```
Neither the cutoff of the flux nor the volume enters these constants: they do not contain the
norm of `E_e²`.

**The leading term.** Up to `(λ₁ / λ) J` per vertex, `D̂` is the sum of the parts of the terms that
conserve `Σ_e E_e²`:

* the mass terms are kept (`LGT.TruncatedU1.resonantPart_mass`);
* a hop along a link changes `E²` on this link by an odd number, and has no such part
  (`LGT.TruncatedU1.resonantPart_hop`): charges move, at this order, only by the `W_j`;
* a plaquette `p` that follows no link twice, with the flow `σ_e(p) = ±1` along its links, keeps
  the matrix elements from the configurations with `2 Σ_e σ_e(p) E_e + |p| = 0`, the length of the
  path (`LGT.TruncatedU1.resonantPart_plaquette`). For a square this is `Σ_e σ_e(p) E_e = -2`: the
  circulation of the electric field around the plaquette is reversed. The electric vacuum has no
  such plaquette.

On the hypercubic torus `J = 4 d e^{2 κ₀} t + e^{κ₀} μ + 4 d (d - 1) e^{4 κ₀} |λ_B| + b e^{r κ₀} δ`
(`LGT.TruncatedU1.exists_isEffectiveHamiltonian_electric_hypercubic`).

**Scope restriction (truncation):** the flux takes finitely many values on every link. The constants
do not depend on the cutoff. See `docs/paper-gaps/truncated_u1_protection.tex`.

Source of the Hamiltonian: arXiv:1409.3085v2, `Hint` (lines 343–351), `mag` (lines 387–390),
`electricp` (lines 403–406), with the truncation of lines 569–573. The effective Hamiltonian is an
application of `LGTLean/Net/LocalSchriefferWolff/LocalTerms.lean` and is ours.

## Main definitions

* `LGT.TruncatedU1.electricSquare` — the integer `Σ_e E_e²` of a configuration.
* `LGT.TruncatedU1.ShiftsFlux` — a matrix that changes the flux of every link by a fixed amount.

## Main results

* `LGT.TruncatedU1.ShiftsFlux.wilsonLoop`, `LGT.TruncatedU1.ShiftsFlux.fermionHopping`.
* `LGT.TruncatedU1.resonantPart_plaquette`, `LGT.TruncatedU1.resonantPart_hop`,
  `LGT.TruncatedU1.resonantPart_mass`.
* `LGT.TruncatedU1.exists_isEffectiveHamiltonian_electric`,
  `LGT.TruncatedU1.exists_isEffectiveHamiltonian_electric_hypercubic`.
-/

open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace TruncatedU1

open ManyBody ManyBody.Potential PeriodicAverage GaugeSystem HardCoreBoson

/-! ### Matrices that change the fluxes by a fixed amount -/

section Shift

variable {V E : Type*} {X : E → Type*} (F : ∀ e, FluxLink ℂ (X e))

/-- **A matrix that changes the flux of every link by a fixed amount** `a_e`: it has matrix elements
only from a configuration with fluxes `l` to those with fluxes `l + a`. -/
def ShiftsFlux (a : E → ℤ) (K : Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ) :
    Prop :=
  ∀ q q', K q q' ≠ 0 → ∀ e, (F e).flux (q.1 e) = (F e).flux (q'.1 e) + a e

/-- **The electric energy** `Σ_e E_e²` of a configuration, an integer. -/
def electricSquare [Fintype E] (q : (∀ e, X e) × (V → Bool)) : ℤ :=
  ∑ e, (F e).flux (q.1 e) ^ 2

namespace ShiftsFlux

variable {F} {a b : E → ℤ} {K K' : Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ}

theorem smul (h : ShiftsFlux F a K) (c : ℂ) : ShiftsFlux F a (c • K) := fun q q' hq ↦
  h q q' (right_ne_zero_of_smul (show c • K q q' ≠ 0 from hq))

theorem mul [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] [∀ e, Fintype (X e)]
    (h : ShiftsFlux F a K) (h' : ShiftsFlux F b K') : ShiftsFlux F (a + b) (K * K') :=
  fun q q' hq e ↦ by
    rw [Matrix.mul_apply] at hq
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero hq
    rw [h q r (left_ne_zero_of_mul hr) e, h' r q' (right_ne_zero_of_mul hr) e, Pi.add_apply]
    ring

theorem one [Fintype E] [Fintype V] [∀ e, DecidableEq (X e)] :
    ShiftsFlux F 0
      (1 : Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ) := fun q q' hq e ↦ by
  by_cases h : q = q'
  · rw [h, Pi.zero_apply, add_zero]
  · exact absurd (Matrix.one_apply_ne h) hq

variable [Fintype E]

/-- **The change of the electric energy** by a matrix that changes the fluxes by `a`:
`Σ_e E_e²` changes by `2 Σ_e a_e E_e + Σ_e a_e²`. The resonant part keeps the configurations for
which this vanishes. -/
theorem resonantPart_apply (h : ShiftsFlux F a K) (q q' : (∀ e, X e) × (V → Bool)) :
    resonantPart (electricSquare F) K q q' =
      if 2 * ∑ e, a e * (F e).flux (q'.1 e) + ∑ e, a e ^ 2 = 0 then K q q' else 0 := by
  rw [ManyBody.resonantPart_apply]
  by_cases hK : K q q' = 0
  · rw [hK, ite_self, ite_self]
  · refine if_congr ?_ rfl rfl
    have h1 : electricSquare F q = electricSquare F q' +
        (2 * ∑ e, a e * (F e).flux (q'.1 e) + ∑ e, a e ^ 2) := by
      rw [electricSquare, electricSquare, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [h q q' hK e]
      ring
    rw [h1, add_eq_left]

/-- A matrix that does not change the fluxes is equal to its resonant part. -/
theorem resonantPart_eq (h : ShiftsFlux F 0 K) : resonantPart (electricSquare F) K = K := by
  ext q q'
  rw [h.resonantPart_apply]
  simp

/-- A matrix that changes the fluxes by an odd number of units in all has no resonant part. -/
theorem resonantPart_eq_zero (h : ShiftsFlux F a K) (ha : Odd (∑ e, a e ^ 2)) :
    resonantPart (electricSquare F) K = 0 := by
  ext q q'
  rw [h.resonantPart_apply, ite_eq_right, Matrix.zero_apply]
  intro h0
  obtain ⟨r, hr⟩ := ha
  omega

end ShiftsFlux

end Shift

variable {G : Type*} [Group G] {c : G →* ℂˣ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
  {F : ∀ e, FluxLink ℂ (X e)} {s : V → ℤ}

namespace ShiftsFlux

omit [DecidableEq E] in
variable (c Λ F s) in
theorem matterEmb [DecidableEq E] (v : V) (K : Module.End ℂ (Bool →₀ ℂ)) :
    ShiftsFlux F 0 ((system c Λ F s).matterEmb v K) := fun q q' hq e ↦ by
  rw [configurationSystem_matterEmb_apply] at hq
  rw [(ite_ne_right_iff.mp hq).1.1, Pi.zero_apply, add_zero]

/-- An operator of a link that changes the flux by `r` changes the fluxes by `r` on this link. -/
theorem linkEmb {e : E} {K : Module.End ℂ (X e →₀ ℂ)} {r : ℤ}
    (h : ∀ x y, K (Finsupp.single x 1) y ≠ 0 → (F e).flux y = (F e).flux x + r) :
    ShiftsFlux F (Pi.single e r) ((system c Λ F s).linkEmb e K) := fun q q' hq f ↦ by
  rw [configurationSystem_linkEmb_apply] at hq
  obtain ⟨⟨-, h2⟩, h3⟩ := ite_ne_right_iff.mp hq
  by_cases hf : f = e
  · subst hf
    rw [Pi.single_eq_same]
    exact h _ _ h3
  · rw [Pi.single_eq_of_ne hf, h2 f hf, add_zero]

/-- **The Wilson line along a path changes the fluxes by the flow of the path.** -/
theorem wilsonLine : ∀ {x y : V} (p : Λ.Path x y),
    ShiftsFlux F p.flow ((system c Λ F s).wilsonLine p () ())
  | _, _, .nil _ => by
    rw [wilsonLine_nil, Matrix.one_apply_eq]
    exact .one
  | _, _, .forward e p => by
    rw [wilsonLine_forward, Matrix.mul_apply, univ_unique, sum_singleton]
    exact (linkEmb (K := (F e).raise) (r := 1) (F e).flux_raise).mul (wilsonLine p)
  | _, _, .backward e p => by
    rw [wilsonLine_backward, Matrix.mul_apply, univ_unique, sum_singleton]
    have h := (linkEmb (c := c) (Λ := Λ) (s := s) (K := (F e).lower) (r := -1) fun x y h ↦ by
      rw [(F e).flux_lower h]; ring).mul (wilsonLine p)
    rwa [Pi.single_neg] at h

/-- The Wilson loop of a closed path changes the fluxes by the flow of the path. -/
theorem wilsonLoop {x : V} (p : Λ.Path x x) :
    ShiftsFlux F p.flow ((system c Λ F s).wilsonLoop p) := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, univ_unique, sum_singleton]
  exact wilsonLine p

theorem jwString [LinearOrder V] (y : V) :
    ShiftsFlux F 0 ((system c Λ F s).jwString (fun _ ↦ parity ℂ) y) :=
  noncommProd_induction _ _
    (fun _ _ _ _ h ↦ (system c Λ F s).matter_commute h _ _) (ShiftsFlux F 0)
    (fun _ _ h h' ↦ by simpa using h.mul h') .one
    fun v _ ↦ matterEmb c Λ F s v _

/-- The fermionic hopping term along a path changes the fluxes by the flow of the path. -/
theorem fermionHopping [LinearOrder V] {x y : V} (p : Λ.Path x y) :
    ShiftsFlux F p.flow ((system c Λ F s).fermionHopping (fun _ ↦ parity ℂ) p) := by
  rw [GaugeSystem.fermionHopping, dotProduct, univ_unique, sum_singleton, Matrix.mulVec,
    dotProduct, univ_unique, sum_singleton]
  have hj (v : V) := jwString (G := G) (c := c) (Λ := Λ) (F := F) (s := s) v
  have h := ((hj x).mul (matterEmb c Λ F s x ((system c Λ F s).matter x |>.ψdag ()))).mul
    ((wilsonLine (G := G) (c := c) (F := F) (s := s) p).mul
      ((hj y).mul (matterEmb c Λ F s y ((system c Λ F s).matter y |>.ψ ()))))
  simp only [add_zero, zero_add] at h
  exact h

end ShiftsFlux

/-! ### The electric energy as the leading term -/

theorem intDiagonal_electricSquare :
    (intDiagonal (electricSquare F) :
      Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ) =
      ∑ e, (system c Λ F s).linkEmb e (diagEnd fun x ↦ ((F e).flux x : ℂ) ^ 2) := by
  simp only [configurationSystem_linkEmb_diagEnd]
  ext q q'
  rw [Matrix.sum_apply, intDiagonal]
  by_cases h : q = q'
  · subst h
    simp [electricSquare]
  · simp [diagonal_apply_ne _ h]

section Hamiltonian

variable {P : Type*} {h : ∀ e, X e → ℝ} {m : V → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {t : E → ℂ}

section Linear

variable {V : Type*} [Fintype V] [LinearOrder V] {Λ : Lattice V E} {s : V → ℤ} {m : V → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x}

variable (c Λ F s) in
/-- The electric energy acts on every region of the net over the vertices through the electric
energy of the links in the region. -/
theorem isLocallyGenerated_electricSquare :
    IsLocallyGenerated (net c Λ F s) (intDiagonal (electricSquare F)) := fun Z ↦ by
  rw [intDiagonal_electricSquare (c := c) (Λ := Λ) (s := s),
    ← sum_filter_add_sum_filter_not univ fun e ↦ Λ.linkEnds e ⊆ Z]
  refine ⟨∑ e with Λ.linkEnds e ⊆ Z,
    (system c Λ F s).linkEmb e (diagEnd fun x ↦ ((F e).flux x : ℂ) ^ 2),
    sum_mem fun e he ↦ linkEmb_mem_vertexNet (fun _ ↦ parity_mul_self)
    (isGaussLaw_gaussOp c Λ F s) (mem_filter.mp he).2
    (diagEnd fun x ↦ ((F e).flux x : ℂ) ^ 2), fun K hK ↦ ?_⟩
  rw [add_sub_cancel_left]
  refine Commute.sum_right _ _ _ fun e he ↦
    commute_linkEmb_of_mem_vertexNet (fun _ ↦ parity_mul_self)
      (isGaussLaw_gaussOp c Λ F s) hK (mem_filter.mp he).2 fun v ↦ ?_
  rw [configurationSystem_linkEmb_diagEnd, gaussOp_eq_diagonal]
  exact Matrix.commute_diagonal _ _

/-- **The mass terms conserve the electric energy.** -/
theorem resonantPart_mass (v : V) :
    resonantPart (electricSquare F)
        ((model c Λ F s h m plaq β t).fermionicTerm (fun _ ↦ parity ℂ) (.inr (.inl v))) =
      (model c Λ F s h m plaq β t).fermionicTerm (fun _ ↦ parity ℂ) (.inr (.inl v)) :=
  (ShiftsFlux.matterEmb c Λ F s v _).resonantPart_eq

/-- **The resonant part of a plaquette** that follows no link twice: the matrix elements of
`β_p W(p)` from the configurations with `2 Σ_e σ_e(p) E_e + |p| = 0`, where `σ(p)` is the flow of
the path and `|p|` its length. -/
theorem resonantPart_plaquette {p : P} (hp : (plaq p).2.links.card = (plaq p).2.length)
    (q q' : (∀ e, X e) × (V → Bool)) :
    resonantPart (electricSquare F)
        ((model c Λ F s h m plaq β t).fermionicTerm (fun _ ↦ parity ℂ) (.inr (.inr (.inl p))))
          q q' =
      if 2 * ∑ e, (plaq p).2.flow e * (F e).flux (q'.1 e) + (plaq p).2.length = 0 then
        β p * (system c Λ F s).wilsonLoop (plaq p).2 q q' else 0 := by
  rw [← Lattice.Path.sum_flow_sq_eq_length _ hp]
  exact ((ShiftsFlux.wilsonLoop (plaq p).2).smul (β p)).resonantPart_apply q q'

/-- **A hop along a link has no resonant part**: it changes `E_e²` by an odd number. -/
theorem resonantPart_hop (i : E × Bool) :
    resonantPart (electricSquare F)
      ((model c Λ F s h m plaq β t).fermionicTerm (fun _ ↦ parity ℂ) (.inr (.inr (.inr i)))) =
      0 := by
  refine ((ShiftsFlux.fermionHopping _).smul _).resonantPart_eq_zero ?_
  rw [Lattice.Path.sum_flow_sq_eq_length]
  · obtain ⟨e, _ | _⟩ := i <;> exact ⟨0, rfl⟩
  · obtain ⟨e, _ | _⟩ := i <;> rfl

/-- **The Hamiltonian with the electric energy as the leading term**: with `h_e(E) = λ E²`
`H₀ = λ Σ_e E_e² + ` the Hamiltonian without the electric term. -/
theorem fermionicHamiltonian_eq_smul_add [Fintype P] (lam : ℝ) :
    (model c Λ F s (fun e x ↦ lam * ((F e).flux x : ℝ) ^ 2) m plaq β t).fermionicHamiltonian
        (fun _ ↦ parity ℂ) =
      lam • intDiagonal (electricSquare F) +
        (model c Λ F s (fun _ _ ↦ 0) m plaq β t).fermionicHamiltonian (fun _ ↦ parity ℂ) := by
  rw [KogutSusskind.fermionicHamiltonian_eq, KogutSusskind.fermionicHamiltonian_eq,
    ← add_assoc (lam • _)]
  refine congrArg₂ (· + ·) ?_ rfl
  change ∑ e, (system c Λ F s).linkEmb e (diagEnd _) =
    _ + ∑ e, (system c Λ F s).linkEmb e (diagEnd _)
  rw [intDiagonal_electricSquare (c := c) (Λ := Λ) (s := s), smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [configurationSystem_linkEmb_diagEnd]
  ext q q'
  rw [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, diagonal_apply, diagonal_apply]
  split_ifs
  · rw [Complex.real_smul]
    push_cast
    ring
  · simp

end Linear

end Hamiltonian

/-! ### The effective Hamiltonian -/

section Effective

variable {V : Type*} [Fintype V] [LinearOrder V] {Λ : Lattice V E} {s : V → ℤ}
  {P : Type*} [Fintype P] {m : V → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
  {ρ : P → P} (hρ : (system c Λ F s).IsOrientationReversal plaq β ρ) (hF : ∀ e, (F e).IsContractive)
  {J : Type*} [Fintype J] {T : J → Finset V}
  {W : J → Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ}
  (hW : ∀ j, IsSelfAdjoint (W j)) {g p l b r : ℕ} {μ β₀ t₀ δ : ℝ≥0}
  (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p)
  (hsz : ∀ q, #(plaq q).2.vertices ≤ l) (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r)
  (hμ : ∀ v, |m v| ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)
  (hT : ∀ j, (T j).Nonempty) (hWT : ∀ j, W j ∈ (net c Λ F s).region (T j))
include hρ hF hW hg hp hsz hb hr hμ hβ ht hδ hT hWT

/-- **The effective Hamiltonian of a truncated `U(1)` theory at strong coupling on any finite
lattice**, with the leading term `λ Σ_e E_e²`, `λ = e²/2`, the masses, the plaquettes, the hops and
arbitrary self-adjoint terms `W_j` in nonempty sets `T_j` of vertices as perturbation. For
`0 ≤ κ' < κ₀`, `n ≥ 1` and `λ ≥ n λ₁`, `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, with
`J = 2 g e^{2 κ₀} t + e^{κ₀} μ + p e^{l κ₀} β + b e^{r κ₀} δ`, there is an effective Hamiltonian of
order `n`. The cutoff of the flux does not enter. -/
theorem exists_isEffectiveHamiltonian_electric {κ₀ κ' lam : ℝ} {n : ℕ} (hl : 0 < lam)
    (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
    (hlam : n * energyScale (couplingStrength g p l b r 1 0 μ β₀ t₀ δ κ₀) κ₀ κ' ≤ lam) :
    ∃ Y D' V' K₂, IsSecondOrderEffectiveHamiltonian (net c Λ F s) (intDiagonal (electricSquare F))
      (Sum.elim (model c Λ F s (fun _ _ ↦ 0) m plaq β t).vertexSupport T)
      (Sum.elim ((model c Λ F s (fun _ _ ↦ 0) m plaq β t).fermionicTerm fun _ ↦ parity ℂ) W)
      lam κ₀ κ' (couplingStrength g p l b r 1 0 μ β₀ t₀ δ κ₀) n Y D' V' K₂ := by
  have hB := strength_termBounds (c := c) (Λ := Λ) (F := F) (s := s) (h := fun _ _ ↦ 0) (ε := 0)
    hF (W := W) hg hp hsz hb hr (fun _ _ ↦ by simp) hμ hβ ht hδ κ₀
  have h1 := KogutSusskind.exists_isEffectiveHamiltonian (m := n)
    (termBounds c Λ F s (fun _ _ ↦ 0) m plaq β t (ε := 0) hF T W hg hp hsz hb hr
      (fun _ _ ↦ by simp) hμ hβ ht hδ)
    (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ F s) (star_gather_model hρ) hW
    (KogutSusskind.fermionicTerm_mem_vertexNet _ (fun v ↦ isJWString_parity c (s v))
      (fun v ↦ (commute_parity_number (𝕜 := ℂ)).smul_right _) (isGaussLaw_gaussOp c Λ F s)) hWT
    hT hl hκ' hκ hn (by rwa [hB]) (isSelfAdjoint_intDiagonal (electricSquare F))
    (exp_intDiagonal _) (isLocallyGenerated_electricSquare c F Λ s).closure
  rwa [hB] at h1

end Effective

/-! ### The hypercubic torus -/

section Hypercubic

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

open FiniteGroupFermion

/-- **The effective Hamiltonian of a truncated `U(1)` theory at strong coupling on the hypercubic
torus** `(ℤ/L)^d`, `L ≥ 2`, with
`J = 4 d e^{2 κ₀} t + e^{κ₀} μ + 4 d (d - 1) e^{4 κ₀} |λ_B| + b e^{r κ₀} δ`. The constants depend
neither on `L` nor on the cutoff of the flux. -/
theorem exists_isEffectiveHamiltonian_electric_hypercubic {L d : ℕ} [NeZero L] [Fact (1 < L)]
    [LinearOrder (Fin d → ZMod L)] {X : (Fin d → ZMod L) × Fin d → Type*} [∀ e, Fintype (X e)]
    [∀ e, DecidableEq (X e)] {F : ∀ e, FluxLink ℂ (X e)} {s : (Fin d → ZMod L) → ℤ}
    {J : Type*} [Fintype J] {T : J → Finset (Fin d → ZMod L)} {b r : ℕ}
    {m : (Fin d → ZMod L) → ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ}
    (hF : ∀ e, (F e).IsContractive)
    {W : J → Matrix ((∀ e, X e) × ((Fin d → ZMod L) → Bool)) ((∀ e, X e) ×
      ((Fin d → ZMod L) → Bool)) ℂ}
    (hW : ∀ j, IsSelfAdjoint (W j)) {μ t₀ δ : ℝ≥0} (lamB : ℂ) (hb : ∀ x, #{j | x ∈ T j} ≤ b)
    (hr : ∀ j, #(T j) ≤ r) (hμ : ∀ v, |m v| ≤ μ) (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)
    (hT : ∀ j, (T j).Nonempty)
    (hWT : ∀ j, W j ∈ (net c (hypercubicTorus L d) F s).region (T j)) {κ₀ κ' lam : ℝ} {n : ℕ}
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
    (hlam : n * energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1 0 μ ‖lamB‖₊ t₀ δ
      κ₀) κ₀ κ' ≤ lam) :
    ∃ Y D' V' K₂, IsSecondOrderEffectiveHamiltonian (net c (hypercubicTorus L d) F s)
      (intDiagonal (electricSquare F))
      (Sum.elim (hypercubicModel c F s (fun _ _ ↦ 0) m t lamB).vertexSupport T)
      (Sum.elim ((hypercubicModel c F s (fun _ _ ↦ 0) m t lamB).fermionicTerm fun _ ↦ parity ℂ) W)
      lam κ₀ κ' (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1 0 μ ‖lamB‖₊ t₀ δ κ₀) n
      Y D' V' K₂ :=
  exists_isEffectiveHamiltonian_electric
    (isOrientationReversal_hypercubic (system c (hypercubicTorus L d) F s) lamB) hF hW
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hb hr hμ (norm_hypercubicCoupling lamB) ht hδ hT hWT hl hκ' hκ hn hlam

end Hypercubic

end TruncatedU1

end LGT
