/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Models.TruncatedU1.GaussProtectionHypercubic
import LGTLean.Reduction.GaussPenaltyEffective
import LGTLean.Reduction.TruncatedLinkSystem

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

**Several components.** All of this needs only that the link variables are `U_{ab} = δ_{ab} U`, with
an operator `U` that raises the integer flux by one and has norm at most one, and that the vertices
carry canonical fermions in an orthonormal basis (`LGT.TruncatedU1.IsFluxFermionSystem`). For
fermions with `N_c` components, or flavours, in the same representation the strength is
`J = 2 g e^{2 κ₀} N_c t + e^{κ₀} μ + p e^{l κ₀} N_c β + b e^{r κ₀} δ`, since a plaquette is the
trace over the components
(`LGT.TruncatedU1.IsFluxFermionSystem.exists_isEffectiveHamiltonian_electric`).
The model with one mode at every vertex is an instance
(`LGT.TruncatedU1.isFluxFermionSystem_one`).

Source of the Hamiltonian: arXiv:1409.3085v2, `Hint` (lines 343–351), `mag` (lines 387–390),
`electricp` (lines 403–406), with the truncation of lines 569–573. The effective Hamiltonian is an
application of `LGTLean/Net/LocalSchriefferWolff/LocalTerms.lean` and is ours.

## Main definitions

* `LGT.TruncatedU1.electricSquare` — the integer `Σ_e E_e²` of a configuration.
* `LGT.TruncatedU1.ShiftsFlux` — a matrix that changes the flux of every link by a fixed amount.
* `LGT.TruncatedU1.IsLinkVariable`, `LGT.TruncatedU1.IsFluxFermionSystem` — fermions with any number
  of components and integer electric flux; `LGT.TruncatedU1.IsFluxFermionSystem.hamiltonian`.

## Main results

* `LGT.TruncatedU1.ShiftsFlux.wilsonLoop`, `LGT.TruncatedU1.ShiftsFlux.fermionHopping`.
* `LGT.TruncatedU1.resonantPart_plaquette`, `LGT.TruncatedU1.resonantPart_hop`,
  `LGT.TruncatedU1.resonantPart_mass`.
* `LGT.TruncatedU1.IsFluxFermionSystem.exists_isEffectiveHamiltonian_electric` — for fermions with
  any number of components.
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

variable {E M : Type*} {X : E → Type*} (F : ∀ e, FluxLink ℂ (X e))

/-- **A matrix that changes the flux of every link by a fixed amount** `a_e`: it has matrix elements
only from a configuration with fluxes `l` to those with fluxes `l + a`. -/
def ShiftsFlux (a : E → ℤ) (K : Matrix ((∀ e, X e) × M) ((∀ e, X e) × M) ℂ) :
    Prop :=
  ∀ q q', K q q' ≠ 0 → ∀ e, (F e).flux (q.1 e) = (F e).flux (q'.1 e) + a e

/-- **The electric energy** `Σ_e E_e²` of a configuration, an integer. -/
def electricSquare [Fintype E] (q : (∀ e, X e) × M) : ℤ :=
  ∑ e, (F e).flux (q.1 e) ^ 2

namespace ShiftsFlux

variable {F} {a b : E → ℤ} {K K' : Matrix ((∀ e, X e) × M) ((∀ e, X e) × M) ℂ}

theorem smul (h : ShiftsFlux F a K) (c : ℂ) : ShiftsFlux F a (c • K) := fun q q' hq ↦
  h q q' (right_ne_zero_of_smul (show c • K q q' ≠ 0 from hq))

theorem zero : ShiftsFlux F a (0 : Matrix ((∀ e, X e) × M) ((∀ e, X e) × M) ℂ) :=
  fun _ _ h ↦ absurd rfl h

theorem add (h : ShiftsFlux F a K) (h' : ShiftsFlux F a K') : ShiftsFlux F a (K + K') :=
  fun q q' hq ↦ by
    by_cases h0 : K q q' = 0
    · exact h' q q' (by rwa [Matrix.add_apply, h0, zero_add] at hq)
    · exact h q q' h0

theorem sum {ι : Type*} {t : Finset ι} {K : ι → Matrix ((∀ e, X e) × M) ((∀ e, X e) × M) ℂ}
    (h : ∀ i ∈ t, ShiftsFlux F a (K i)) : ShiftsFlux F a (∑ i ∈ t, K i) := fun q q' hq ↦ by
  rw [Matrix.sum_apply] at hq
  obtain ⟨i, hi, h'⟩ := exists_ne_zero_of_sum_ne_zero hq
  exact h i hi q q' h'

theorem mul [Fintype E] [Fintype M] [DecidableEq E] [∀ e, Fintype (X e)]
    (h : ShiftsFlux F a K) (h' : ShiftsFlux F b K') : ShiftsFlux F (a + b) (K * K') :=
  fun q q' hq e ↦ by
    rw [Matrix.mul_apply] at hq
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero hq
    rw [h q r (left_ne_zero_of_mul hr) e, h' r q' (right_ne_zero_of_mul hr) e, Pi.add_apply]
    ring

theorem one [Fintype E] [DecidableEq M] [∀ e, DecidableEq (X e)] :
    ShiftsFlux F 0
      (1 : Matrix ((∀ e, X e) × M) ((∀ e, X e) × M) ℂ) := fun q q' hq e ↦ by
  by_cases h : q = q'
  · rw [h, Pi.zero_apply, add_zero]
  · exact absurd (Matrix.one_apply_ne h) hq

variable [Fintype E]

/-- **The change of the electric energy** by a matrix that changes the fluxes by `a`:
`Σ_e E_e²` changes by `2 Σ_e a_e E_e + Σ_e a_e²`. The resonant part keeps the configurations for
which this vanishes. -/
theorem resonantPart_apply (h : ShiftsFlux F a K) (q q' : (∀ e, X e) × M) :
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

/-! ### Links of a multiplet with integer flux -/

/-- **The link variable of a multiplet with integer flux**: `U_{ab} = δ_{ab} U` with the operator
`U` that raises the flux by one, and the functions of the flux are invariant. -/
structure IsLinkVariable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {X : Type*} (F : FluxLink ℂ X)
    (ℓ : GaugeLink D (Module.End ℂ (X →₀ ℂ))) : Prop where
  U : ∀ a b, ℓ.U a b = if a = b then F.raise else 0
  Urev : ∀ a b, ℓ.Urev a b = if a = b then F.lower else 0
  diagEnd_mem : ∀ φ : X → ℂ, diagEnd φ ∈ ℓ.invariants

theorem isLinkVariable_gaugeLink {G : Type*} [Group G] (c : G →* ℂˣ) {X : Type*}
    (F : FluxLink ℂ X) : IsLinkVariable F (F.gaugeLink c) where
  U _ _ := (ite_eq_left rfl).symm
  Urev _ _ := (ite_eq_left rfl).symm
  diagEnd_mem φ := F.diagEnd_mem_invariants c φ

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] {XM : V → Type*}
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] {F : ∀ e, FluxLink ℂ (X e)}
  {link : ∀ e, GaugeLink D (Module.End ℂ (X e →₀ ℂ))}
  {matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ))}

namespace ShiftsFlux

theorem matterEmb (v : V) (K : Module.End ℂ (XM v →₀ ℂ)) :
    ShiftsFlux F 0 ((configurationSystem Λ link matter).matterEmb v K) := fun q q' hq e ↦ by
  rw [configurationSystem_matterEmb_apply] at hq
  rw [(ite_ne_right_iff.mp hq).1.1, Pi.zero_apply, add_zero]

/-- An operator of a link that changes the flux by `r` changes the fluxes by `r` on this link. -/
theorem linkEmb {e : E} {K : Module.End ℂ (X e →₀ ℂ)} {r : ℤ}
    (h : ∀ x y, K (Finsupp.single x 1) y ≠ 0 → (F e).flux y = (F e).flux x + r) :
    ShiftsFlux F (Pi.single e r) ((configurationSystem Λ link matter).linkEmb e K) :=
  fun q q' hq f ↦ by
    rw [configurationSystem_linkEmb_apply] at hq
    obtain ⟨⟨-, h2⟩, h3⟩ := ite_ne_right_iff.mp hq
    by_cases hf : f = e
    · subst hf
      rw [Pi.single_eq_same]
      exact h _ _ h3
    · rw [Pi.single_eq_of_ne hf, h2 f hf, add_zero]

variable (hl : ∀ e, IsLinkVariable (F e) (link e))
include hl

/-- **The Wilson line along a path changes the fluxes by the flow of the path.** -/
theorem wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (a b : n),
    ShiftsFlux F p.flow ((configurationSystem Λ link matter).wilsonLine p a b)
  | _, _, .nil _, a, b => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [.one, .zero]
  | _, _, .forward e p, a, b => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    refine .sum fun k _ ↦ mul (a := Pi.single e 1) ?_ (wilsonLine p k b)
    change ShiftsFlux F _ ((configurationSystem Λ link matter).linkEmb e ((link e).U a k))
    rw [(hl e).U]
    split_ifs
    · exact linkEmb (F e).flux_raise
    · rw [map_zero]
      exact .zero
  | _, _, .backward e p, a, b => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    refine .sum fun k _ ↦ ?_
    have h : ShiftsFlux F (Pi.single e (-1)) ((configurationSystem Λ link matter).linkEmb e
        ((link e).Urev a k)) := by
      rw [(hl e).Urev]
      split_ifs
      · exact linkEmb fun x y h ↦ by rw [(F e).flux_lower h]; ring
      · rw [map_zero]
        exact .zero
    have h' := h.mul (wilsonLine p k b)
    rwa [Pi.single_neg] at h'

/-- The Wilson loop of a closed path changes the fluxes by the flow of the path. -/
theorem wilsonLoop {x : V} (p : Λ.Path x x) :
    ShiftsFlux F p.flow ((configurationSystem Λ link matter).wilsonLoop p) :=
  .sum fun a _ ↦ wilsonLine hl p a a

omit hl

theorem jwString [LinearOrder V] (τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)) (y : V) :
    ShiftsFlux F 0 ((configurationSystem Λ link matter).jwString τ y) :=
  noncommProd_induction _ _
    (fun _ _ _ _ h ↦ (configurationSystem Λ link matter).matter_commute h _ _) (ShiftsFlux F 0)
    (fun _ _ h h' ↦ by simpa using h.mul h') .one
    fun v _ ↦ matterEmb v _

include hl

/-- The fermionic hopping term along a path changes the fluxes by the flow of the path. -/
theorem fermionHopping [LinearOrder V] (τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)) {x y : V}
    (p : Λ.Path x y) :
    ShiftsFlux F p.flow ((configurationSystem Λ link matter).fermionHopping τ p) := by
  refine .sum fun a _ ↦ ?_
  have h1 : ShiftsFlux F (0 + 0) ((configurationSystem Λ link matter).jwCreation τ x a) :=
    (jwString τ x).mul (matterEmb x ((matter x).ψdag a))
  have h2 : ShiftsFlux F p.flow (((configurationSystem Λ link matter).wilsonLine p *ᵥ
      (configurationSystem Λ link matter).jwAnnihilation τ y) a) := by
    refine .sum fun b _ ↦ ?_
    have h3 : ShiftsFlux F (0 + 0) ((configurationSystem Λ link matter).jwAnnihilation τ y b) :=
      (jwString τ y).mul (matterEmb y ((matter y).ψ b))
    simpa using (wilsonLine hl p a b).mul h3
  simpa using h1.mul h2

end ShiftsFlux

/-! ### The electric energy as the leading term -/

variable (Λ link matter) in
theorem intDiagonal_electricSquare :
    (intDiagonal (electricSquare F) :
      Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ) =
      ∑ e, (configurationSystem Λ link matter).linkEmb e
        (diagEnd fun x ↦ ((F e).flux x : ℂ) ^ 2) := by
  simp only [configurationSystem_linkEmb_diagEnd]
  ext q q'
  rw [Matrix.sum_apply, intDiagonal]
  by_cases h : q = q'
  · subst h
    simp [electricSquare]
  · simp [diagonal_apply_ne _ h]

end General

section LocallyGenerated

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] {XM : V → Type*}
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] {F : ∀ e, FluxLink ℂ (X e)}
  {link : ∀ e, GaugeLink D (Module.End ℂ (X e →₀ ℂ))}
  {matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ))} {τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)}

/-- **The Hamiltonian with the electric energy as the leading term**: with the electric operators
`λ E_e²` on the links it is `λ Σ_e E_e²` plus the Hamiltonian without the electric term. -/
theorem fermionicHamiltonian_linkHopping_eq_smul_add
    (hd : ∀ e (φ : X e → ℂ), diagEnd φ ∈ (link e).invariants) {P : Type*} [Fintype P]
    {M : ∀ v, Module.End ℂ (XM v →₀ ℂ)} (hM : ∀ v, M v ∈ (matter v).invariants)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t t' : E → ℂ) (lam : ℝ) :
    (KogutSusskind.linkHopping (configurationSystem Λ link matter)
        (fun e ↦ diagEnd fun x ↦ ((lam * ((F e).flux x : ℝ) ^ 2 : ℝ) : ℂ)) (fun e ↦ hd e _) M hM
        plaq β t t').fermionicHamiltonian τ =
      lam • intDiagonal (electricSquare F) +
        (KogutSusskind.linkHopping (configurationSystem Λ link matter)
          (fun _ ↦ diagEnd fun _ ↦ ((0 : ℝ) : ℂ)) (fun e ↦ hd e _) M hM
          plaq β t t').fermionicHamiltonian τ := by
  rw [KogutSusskind.fermionicHamiltonian_eq, KogutSusskind.fermionicHamiltonian_eq,
    ← add_assoc (lam • _)]
  refine congrArg₂ (· + ·) ?_ rfl
  change ∑ e, (configurationSystem Λ link matter).linkEmb e (diagEnd _) =
    _ + ∑ e, (configurationSystem Λ link matter).linkEmb e (diagEnd _)
  rw [intDiagonal_electricSquare Λ link matter, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [configurationSystem_linkEmb_diagEnd]
  ext q q'
  rw [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, diagonal_apply, diagonal_apply]
  split_ifs
  · rw [Complex.real_smul]
    push_cast
    ring
  · simp

variable (hτ : ∀ v, τ v * τ v = 1)
  {Q : V → Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ}
  (hQ : (configurationSystem Λ link matter).IsGaussLaw τ Q)

/-- The electric energy acts on every region of the net over the vertices through the electric
energy of the links in the region, if the electric fields commute with the Gauss laws. -/
theorem isLocallyGenerated_electricSquare_of (hQd : ∀ e (φ : X e → ℂ) v,
    Commute ((configurationSystem Λ link matter).linkEmb e (diagEnd φ)) (Q v)) :
    IsLocallyGenerated ((configurationSystem Λ link matter).vertexNet hτ hQ)
      (intDiagonal (electricSquare F)) := fun Z ↦ by
  rw [intDiagonal_electricSquare Λ link matter,
    ← sum_filter_add_sum_filter_not univ fun e ↦ Λ.linkEnds e ⊆ Z]
  refine ⟨∑ e with Λ.linkEnds e ⊆ Z,
    (configurationSystem Λ link matter).linkEmb e (diagEnd fun x ↦ ((F e).flux x : ℂ) ^ 2),
    sum_mem fun e he ↦ linkEmb_mem_vertexNet hτ hQ (mem_filter.mp he).2
    (diagEnd fun x ↦ ((F e).flux x : ℂ) ^ 2), fun K hK ↦ ?_⟩
  rw [add_sub_cancel_left]
  exact Commute.sum_right _ _ _ fun e he ↦
    commute_linkEmb_of_mem_vertexNet hτ hQ hK (mem_filter.mp he).2 fun v ↦ hQd e _ v

end LocallyGenerated

/-! ### One mode of matter at every vertex -/

variable {G : Type*} [Group G] {c : G →* ℂˣ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
  {F : ∀ e, FluxLink ℂ (X e)} {s : V → ℤ}

section Hamiltonian

variable {P : Type*} {h : ∀ e, X e → ℝ} {m : V → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {t : E → ℂ}

section Linear

variable {V : Type*} [Fintype V] [LinearOrder V] {Λ : Lattice V E} {s : V → ℤ} {m : V → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x}

variable (c Λ F s) in
theorem commute_linkEmb_diagEnd_gaussOp (e : E) (φ : X e → ℂ) (v : V) :
    Commute ((system c Λ F s).linkEmb e (diagEnd φ)) (gaussOp c Λ F s v) := by
  rw [configurationSystem_linkEmb_diagEnd, gaussOp_eq_diagonal]
  exact Matrix.commute_diagonal _ _

variable (c Λ F s) in
/-- The electric energy acts on every region of the net over the vertices through the electric
energy of the links in the region. -/
theorem isLocallyGenerated_electricSquare :
    IsLocallyGenerated (net c Λ F s) (intDiagonal (electricSquare F)) :=
  isLocallyGenerated_electricSquare_of _ _ (commute_linkEmb_diagEnd_gaussOp c F Λ s)

/-- **The mass terms conserve the electric energy.** -/
theorem resonantPart_mass (v : V) :
    resonantPart (electricSquare F)
        ((model c Λ F s h m plaq β t).fermionicTerm (fun _ ↦ parity ℂ) (.inr (.inl v))) =
      (model c Λ F s h m plaq β t).fermionicTerm (fun _ ↦ parity ℂ) (.inr (.inl v)) :=
  (ShiftsFlux.matterEmb v _).resonantPart_eq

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
  exact ((ShiftsFlux.wilsonLoop (fun e ↦ isLinkVariable_gaugeLink c (F e)) (plaq p).2).smul
    (β p)).resonantPart_apply q q'

/-- **A hop along a link has no resonant part**: it changes `E_e²` by an odd number. -/
theorem resonantPart_hop (i : E × Bool) :
    resonantPart (electricSquare F)
      ((model c Λ F s h m plaq β t).fermionicTerm (fun _ ↦ parity ℂ) (.inr (.inr (.inr i)))) =
      0 := by
  refine ((ShiftsFlux.fermionHopping (fun e ↦ isLinkVariable_gaugeLink c (F e)) _ _).smul
    _).resonantPart_eq_zero ?_
  rw [Lattice.Path.sum_flow_sq_eq_length]
  · obtain ⟨e, _ | _⟩ := i <;> exact ⟨0, rfl⟩
  · obtain ⟨e, _ | _⟩ := i <;> rfl

/-- **The Hamiltonian with the electric energy as the leading term**: with `h_e(E) = λ E²`
`H₀ = λ Σ_e E_e² + ` the Hamiltonian without the electric term. -/
theorem fermionicHamiltonian_eq_smul_add [Fintype P] (lam : ℝ) :
    (model c Λ F s (fun e x ↦ lam * ((F e).flux x : ℝ) ^ 2) m plaq β t).fermionicHamiltonian
        (fun _ ↦ parity ℂ) =
      lam • intDiagonal (electricSquare F) +
        (model c Λ F s (fun _ _ ↦ 0) m plaq β t).fermionicHamiltonian (fun _ ↦ parity ℂ) :=
  fermionicHamiltonian_linkHopping_eq_smul_add (fun e ↦ (F e).diagEnd_mem_invariants c) _ plaq β t
    (fun e ↦ star (t e)) lam

end Linear

end Hamiltonian

/-! ### Fermions with any number of components -/

section FluxFermion

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} {X : E → Type*} {XM : V → Type*}

/-- **Fermions with integer electric flux**: the link variables are those of a multiplet and have
norm at most one, and the vertices carry canonical fermions in an orthonormal basis, with
Hermitian string elements `τ_v`. The gauge group need not act unitarily. -/
structure IsFluxFermionSystem (F : ∀ e, FluxLink ℂ (X e))
    (link : ∀ e, GaugeLink D (Module.End ℂ (X e →₀ ℂ)))
    (matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ))) (τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)) :
    Prop where
  isLinkVariable : ∀ e, IsLinkVariable (F e) (link e)
  isContractive : ∀ e, (F e).IsContractive
  isJWString : ∀ v, (matter v).IsJWString (τ v)
  isCAR : ∀ v, (matter v).IsCAR
  string : ∀ v o o', τ v (Finsupp.single o' 1) o = star (τ v (Finsupp.single o 1) o')
  ψdag : ∀ v a o o', (matter v).ψdag a (Finsupp.single o' 1) o =
    star ((matter v).ψ a (Finsupp.single o 1) o')

namespace IsFluxFermionSystem

section System

variable [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)]
  {F : ∀ e, FluxLink ℂ (X e)} {link : ∀ e, GaugeLink D (Module.End ℂ (X e →₀ ℂ))}
  {matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ))} {τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)}
  (hS : IsFluxFermionSystem F link matter τ)

/-- The gauge system on the matrices of the configurations. -/
local notation "𝕊" => configurationSystem Λ link matter

include hS

theorem isAdjointLink : (𝕊).IsAdjointLink := fun e a b ↦
  conjTranspose_configurationSystem_linkEmb _ _ _ e fun x y ↦ by
    change (link e).Urev b a _ _ = star ((link e).U a b _ _)
    rw [(hS.isLinkVariable e).Urev, (hS.isLinkVariable e).U]
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left h.symm, (F e).lower_eq_star]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      simp

theorem norm_raise_le_one (e : E) : ‖(𝕊).linkEmb e (F e).raise‖ ≤ 1 := by
  obtain ⟨w, hw, h⟩ := hS.isContractive e
  have h1 : star ((𝕊).linkEmb e (F e).raise) * (𝕊).linkEmb e (F e).raise =
      (𝕊).linkEmb e (diagEnd w) := by
    rw [show star ((𝕊).linkEmb e (F e).raise) = (𝕊).linkEmb e (F e).lower from
      conjTranspose_configurationSystem_linkEmb _ _ _ e (F e).lower_eq_star, ← map_mul, h]
  have h2 : ‖(𝕊).linkEmb e (F e).raise‖ * ‖(𝕊).linkEmb e (F e).raise‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h1, configurationSystem_linkEmb_diagEnd,
      l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q ↦ hw (q.1 e)
  nlinarith [norm_nonneg ((𝕊).linkEmb e (F e).raise)]

/-- **The observables satisfy the hypotheses of the estimates**: the links are contractions and the
matter operators have norm at most one. -/
theorem isContractiveFermionSystem : (𝕊).IsContractiveFermionSystem τ where
  isAdjointLink := hS.isAdjointLink Λ
  isContraction_U e := by
    have h : (𝕊).U e = Matrix.diagonal fun _ ↦ (𝕊).linkEmb e (F e).raise := by
      ext a b : 1
      refine (congrArg ((𝕊).linkEmb e) ((hS.isLinkVariable e).U a b)).trans ?_
      rw [Matrix.diagonal_apply, apply_ite ((𝕊).linkEmb e), map_zero]
    rw [h]
    exact .diagonal fun _ ↦ hS.norm_raise_le_one Λ e
  isJWString := hS.isJWString
  isSelfAdjointString v := conjTranspose_configurationSystem_matterEmb _ _ _ v (hS.string v)
  isAdjointMatter v a := conjTranspose_configurationSystem_matterEmb _ _ _ v (hS.ψdag v a)
  norm_ψ_le_one v := norm_matterEmb_ψ_le_one (hS.isCAR v) (hS.ψdag v)

omit hS in
theorem isSelfAdjoint_electric (h : ∀ e, X e → ℝ) (e : E) :
    IsSelfAdjoint ((𝕊).linkEmb e (diagEnd fun x ↦ (h e x : ℂ))) := by
  rw [configurationSystem_linkEmb_diagEnd, IsSelfAdjoint, star_eq_conjTranspose,
    diagonal_conjTranspose]
  congr 1
  funext q
  simp

variable {P : Type*} (h : ∀ e, X e → ℝ) (M : ∀ v, Module.End ℂ (XM v →₀ ℂ))
  (hM : ∀ v, M v ∈ (matter v).invariants) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)

/-- **The Hamiltonian** `Σ_e h_e(E_e) + Σ_v M_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`: a
real function `h_e` of the flux on every link, a gauge-invariant operator `M_v` of the matter at
every vertex, such as masses or chemical potentials of the components, the plaquettes `plaq` with
couplings `β`, and the hopping along every link, summed over the components. Source:
arXiv:1409.3085v2, `Hint` (lines 343–351), `mag` (lines 387–390) and `electricp` (lines 403–406),
with the truncation of lines 569–573. -/
def hamiltonian : (𝕊).KogutSusskind P (E × Bool) :=
  KogutSusskind.linkHopping (𝕊) (fun e ↦ diagEnd fun x ↦ (h e x : ℂ))
    (fun e ↦ (hS.isLinkVariable e).diagEnd_mem _) M hM plaq β t fun e ↦ star (t e)

/-- **The Hamiltonian with the electric energy as the leading term**: with `h_e(E) = λ E²`
`H₀ = λ Σ_e E_e² + ` the Hamiltonian without the electric term. -/
theorem fermionicHamiltonian_eq_smul_add [Fintype P] (lam : ℝ) :
    (hS.hamiltonian Λ (fun e x ↦ lam * ((F e).flux x : ℝ) ^ 2) M hM plaq β t).fermionicHamiltonian
        τ = lam • intDiagonal (electricSquare F) +
        (hS.hamiltonian Λ (fun _ _ ↦ 0) M hM plaq β t).fermionicHamiltonian τ :=
  fermionicHamiltonian_linkHopping_eq_smul_add (fun e ↦ (hS.isLinkVariable e).diagEnd_mem) hM plaq β
    t (fun e ↦ star (t e)) lam

end System

section Effective

variable [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)]
  {F : ∀ e, FluxLink ℂ (X e)} {link : ∀ e, GaugeLink D (Module.End ℂ (X e →₀ ℂ))}
  {matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ))} {τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)}
  (hS : IsFluxFermionSystem F link matter τ)

set_option hygiene false in
/-- The gauge system on the matrices of the configurations. -/
local notation "𝕊" => configurationSystem Λ link matter

variable {P : Type*} [Fintype P] {M : ∀ v, Module.End ℂ (XM v →₀ ℂ)}
  (hM : ∀ v, M v ∈ (matter v).invariants) {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
  {ρ : P → P} (hρ : (𝕊).IsOrientationReversal plaq β ρ)
  (hMτ : ∀ v, Commute (τ v) (M v)) (hMs : ∀ v, IsSelfAdjoint ((𝕊).matterEmb v (M v)))
  {Q : V → Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ}
  (hQ : (𝕊).IsGaussLaw τ Q)
  (hQd : ∀ e (φ : X e → ℂ) v, Commute ((𝕊).linkEmb e (diagEnd φ)) (Q v))
  {J : Type*} [Fintype J] {T : J → Finset V}
  {W : J → Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ}
  (hW : ∀ j, IsSelfAdjoint (W j)) {g p l b r : ℕ} {μ β₀ t₀ δ : ℝ≥0}
  (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p)
  (hsz : ∀ q, #(plaq q).2.vertices ≤ l) (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r)
  (hμ : ∀ v, ‖(𝕊).matterEmb v (M v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
  (hδ : ∀ j, ‖W j‖ ≤ δ) (hT : ∀ j, (T j).Nonempty)
  (hWT : ∀ j, W j ∈ ((𝕊).vertexNet (fun v ↦ (hS.isJWString v).mul_self) hQ).region (T j))
include hρ hMτ hMs hQd hW hg hp hsz hb hr hμ hβ ht hδ hT hWT

/-- **The effective Hamiltonian of fermions with integer electric flux at strong coupling on any
finite lattice**, with the leading term `λ Σ_e E_e²`. For `0 ≤ κ' < κ₀`, `n ≥ 1` and `λ ≥ n λ₁`,
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, with `N_c` components of the fermions and
`J = 2 g e^{2 κ₀} N_c t + e^{κ₀} μ + p e^{l κ₀} N_c β + b e^{r κ₀} δ`, there is an effective
Hamiltonian of order `n`. The cutoff of the flux does not enter. The Gauss laws `Q_v` are any that
commute with the electric fields; they enter only through the net. -/
theorem exists_isEffectiveHamiltonian_electric {κ₀ κ' lam : ℝ} {m : ℕ} (hl : 0 < lam)
    (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
    (hlam : m * energyScale (couplingStrength g p l b r (Fintype.card n) 0 μ β₀ t₀ δ κ₀) κ₀ κ' ≤
      lam) :
    ∃ Y D' V' K₂, IsSecondOrderEffectiveHamiltonian ((𝕊).vertexNet
        (fun v ↦ (hS.isJWString v).mul_self) hQ) (intDiagonal (electricSquare F))
      (Sum.elim (hS.hamiltonian Λ (fun _ _ ↦ 0) M hM plaq β t).vertexSupport T)
      (Sum.elim ((hS.hamiltonian Λ (fun _ _ ↦ 0) M hM plaq β t).fermionicTerm τ) W)
      lam κ₀ κ' (couplingStrength g p l b r (Fintype.card n) 0 μ β₀ t₀ δ κ₀) m Y D' V' K₂ := by
  have hC := hS.isContractiveFermionSystem Λ
  have hε : ∀ e, ‖(𝕊).linkEmb e (diagEnd fun _ : X e ↦ ((0 : ℝ) : ℂ))‖ ≤ (0 : ℝ≥0) := fun e ↦ by
    rw [configurationSystem_linkEmb_diagEnd, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg le_rfl).mpr fun q ↦ by simp
  have hB := IsContractiveFermionSystem.strength_termBounds hC
    (helec := fun e ↦ (hS.isLinkVariable e).diagEnd_mem _) (hmass := hM) hg hp hsz hb hr hε hμ hβ
    ht hδ κ₀
  have h1 := KogutSusskind.exists_isEffectiveHamiltonian (m := m)
    (IsContractiveFermionSystem.termBounds hC _ (fun e ↦ (hS.isLinkVariable e).diagEnd_mem _) M hM
      plaq β t T W hg hp hsz hb hr hε hμ hβ ht hδ)
    (fun v ↦ (hS.isJWString v).mul_self) hQ
    (hC.star_gather_linkHopping (isSelfAdjoint_electric Λ fun _ _ ↦ 0) hMs hρ) hW
    (KogutSusskind.fermionicTerm_mem_vertexNet _ hS.isJWString hMτ hQ) hWT
    hT hl hκ' hκ hm (by rwa [hB]) (isSelfAdjoint_intDiagonal (electricSquare F))
    (exp_intDiagonal _) (isLocallyGenerated_electricSquare_of _ hQ hQd).closure
  rwa [hB] at h1

end Effective

end IsFluxFermionSystem

end FluxFermion

/-! ### The effective Hamiltonian -/

section Effective

variable {V : Type*} [Fintype V] [LinearOrder V] {Λ : Lattice V E} {s : V → ℤ}

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] [Fintype V]
  [LinearOrder V] in
/-- One mode of matter at every vertex, coupled to links with integer flux. -/
theorem isFluxFermionSystem_one (hF : ∀ e, (F e).IsContractive) :
    IsFluxFermionSystem F (fun e ↦ (F e).gaugeLink c) (fun v ↦ matter c (s v))
      fun _ ↦ parity ℂ where
  isLinkVariable e := isLinkVariable_gaugeLink c (F e)
  isContractive := hF
  isJWString v := isJWString_parity c (s v)
  isCAR v := HardCoreBoson.isCAR c (s v)
  string _ o o' := by cases o <;> cases o' <;> simp [parity_single]
  ψdag _ _ := create_single_apply_eq_star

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
  exact (isFluxFermionSystem_one hF).exists_isEffectiveHamiltonian_electric
    (fun v ↦ Subalgebra.smul_mem _ (number_mem_invariants c (s v)) _) hρ
    (fun v ↦ (commute_parity_number (𝕜 := ℂ)).smul_right _) (isSelfAdjoint_mass c Λ F s m)
    (isGaussLaw_gaussOp c Λ F s) (commute_linkEmb_diagEnd_gaussOp c F Λ s) hW hg hp hsz hb hr
    (norm_mass_le c Λ F s hμ) hβ ht hδ hT hWT hl hκ' hκ hn hlam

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
