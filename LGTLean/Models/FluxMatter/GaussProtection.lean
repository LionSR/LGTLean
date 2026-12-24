/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VertexNet
import LGTLean.Models.FluxMatter.GaussLaw
import LGTLean.Models.FluxMatter.Leakage
import LGTLean.Reduction.GaussPenaltyWindow

/-!
# The protection of the Gauss law of `U(1)` with unbounded flux

Let `H₀` be the Kogut–Susskind Hamiltonian of `U(1)` with staggered fermions on any finite lattice,
```
H₀ = Σ_e f_e(E_e) + Σ_v m_v n_v + Σ_p (β_p W_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.),
```
with links of arbitrary integer flux, for example `f_e(E) = (g²/2) E²`, and let
`Q_v = div_v E + s_v - n_v` be the generators of the Gauss law. Let `Σ_j W_j` be an arbitrary
perturbation by symmetric terms with `‖W_j‖ ≤ δ_j`, localized in sets `T_j` of vertices, that change
the flux of a link by at most `r`. This file proves that the linear protection
`λ Σ_v a_v Q_v`, with integers `a_v` that do not depend on the number of vertices, conserves the
Gauss law for states of bounded flux, without a truncation of the theory.

Let `ℓ_e` be integers, a background flux, and let the state `x` have fluxes
`|E_e - ℓ_e| ≤ r k`. Let the energies `f_e` differ on the fluxes `|l - ℓ_e| ≤ r (k + m)` from a
constant by at most `ε_e`, and let the strength of the terms at every vertex be at most `S`
(`LGT.FluxMatter.IsProtectable`). If at most `g` links end at a vertex and every ball of radius
`R - 1` has at most `N` vertices, there are integers `1 ≤ a_v ≤ (2 g r (k + m) + 2)^{N - 1}`, which
do not depend on `H₀` and on the perturbation, such that for `λ ≥ κ' (R + 1) λ₁ / ln 2`,
`λ₁ = 60 π e^{-κ'} S / (κ₀ - κ')`,
```
‖h(Q_v) e^{-itH} x - e^{-itH} h(Q_v) x‖
  ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| S e^{-κ' (R + 1)} + ε_m(t)) ‖x‖,
H = λ Σ_v a_v Q_v + H₀ + Σ_j W_j,
```
for all functions `|h| ≤ 1` and all times (`exists_linear_protection`). If the Gauss law `Q_v = n`
holds in the state `x`, then the part of `e^{-itH} x` that violates it is at most
`2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| S e^{-κ' (R + 1)} + ε) ‖x‖` as long as
`m + 1 ≥ e² χ |t|` and `m + 1 ≥ ln (2 |E| / ε)`, where `χ` bounds
`|t_e| + 2 Σ_{p ∋ e} |β_p| + Σ_{j : e ⊆ T_j} δ_j` for every link (`exists_gaussLaw_violation_le`).
The number of links enters only through this logarithm.

*Dependence on the flux.* For `f_e(E) = (g²/2) E²` one can take
`ε_e = (g²/2) (2 |ℓ_e| w + w²)`, `w = r (k + m)` (`abs_electric_sub_background_le`): the strength
grows linearly with the background flux. This is necessary: the energy differences
`f_e(l + 1) - f_e(l)` can be compensated by those of `λ Σ_v a_v Q_v`
(`LGTLean.Models.FluxMatter.GaussProtectionResonance`). See also
`docs/paper-gaps/truncated_u1_protection.tex`.

Source: Halimeh, Lang, Mildenberger, Jiang and Hauke, arXiv:2007.00668, lines 148–280, for links
with finitely many states. The Hamiltonian is that of Zohar and Burrello, arXiv:1409.3085v2, `Hint`
(lines 343–351), `mag` (lines 387–390) and `electricp` (lines 403–406). The truncation bound is
that of Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, lines 954–971.

## Main definitions

* `LGT.FluxMatter.gaussValue`, `LGT.FluxMatter.gaussNet` — the values of `Q_v`, and the net in which
  `Q_v` is localized at `v`.
* `LGT.FluxMatter.fluxHeight` — the distance of a flux from the background, in units of `r`.
* `LGT.FluxMatter.IsPerturbation`, `LGT.FluxMatter.IsProtectable` — the hypotheses.

## Main results

* `LGT.FluxMatter.isLocalHeight_flux`.
* `LGT.FluxMatter.IsProtectable.existsUnique_isGeneratedBy` — the evolution is defined.
* `LGT.FluxMatter.exists_linear_protection`, `LGT.FluxMatter.exists_gaussLaw_violation_le`.
-/

open Finset ManyBody
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson GaugeSystem

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [LinearOrder V] [Fintype E]
  [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-! ### The Gauss laws and their net -/

/-- The gauge system of the `U(1)` theory. -/
local notation "𝕊" => system (integerPairing c) 1 (integerPairing_one c) Λ s

/-- The value of `Q_v` in a configuration: the Gauss charge minus the occupation. -/
def gaussValue (v : V) (q : Config ℤ V E) : ℤ :=
  gaussCharge Λ s q.2 v - if q.1 v then 1 else 0

theorem gaussOp_configBasis [Finite V] (v : V) (q : Config ℤ V E) :
    gaussOp c Λ s v (configBasis ℤ V E q) = (gaussValue Λ s v q : ℂ) • configBasis ℤ V E q := by
  rw [configBasis_apply, gaussOp_tensorBasis]
  rfl

theorem gaussOp_eq_vertexCharge :
    gaussOp c Λ s = (𝕊).vertexCharge (fun v ↦ (s v : ℂ) • 1 - number ℂ)
      (fun _ ↦ fluxOperator fun l : ℤ ↦ (l : ℂ)) fun _ ↦ -fluxOperator fun l : ℤ ↦ (l : ℂ) := by
  funext v
  rw [gaussOp, vertexCharge]
  simp only [map_sub, map_smul, map_one, map_neg, sum_neg_distrib, sum_filter]
  abel

/-- **The generators are Gauss laws localized at the vertices.** -/
theorem isGaussLaw_gaussOp : (𝕊).IsGaussLaw (fun _ ↦ parity ℂ) (gaussOp c Λ s) := by
  rw [gaussOp_eq_vertexCharge]
  exact isGaussLaw_vertexCharge (fun _ ↦ (Commute.refl _).neg_right) fun _ ↦
    ((Commute.one_right _).smul_right _).sub_right (commute_parity_number (𝕜 := ℂ))

variable [Fintype V]

/-- **The net over the vertices** of the theory with unbounded flux, in which `Q_v` is localized at
`v`. -/
abbrev gaussNet : LocalNet ℂ V (Module.End ℂ (StateSpace ℂ ℤ V E)) :=
  (𝕊).vertexNet (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s)

/-- **The operators of a region change only the fluxes of the links in the region.** -/
theorem flux_eq_of_not_subset {Z : Finset V} {X : Module.End ℂ (StateSpace ℂ ℤ V E)}
    (hX : X ∈ (gaussNet c Λ s).region Z) {e : E} (he : ¬Λ.linkEnds e ⊆ Z) {q j : Config ℤ V E}
    (hj : (configBasis ℤ V E).repr (X (configBasis ℤ V E q)) j ≠ 0) : j.2 e = q.2 e := by
  have hD : ∀ k : Config ℤ V E, (𝕊).linkEmb e (fluxOperator fun l : ℤ ↦ (l : ℂ))
      (configBasis ℤ V E k) = (k.2 e : ℂ) • configBasis ℤ V E k := fun k ↦ by
    rw [configBasis_apply, fluxOperator_tensorBasis]
  have h1 := commute_linkEmb_of_mem_vertexNet _ _ hX he
    (a := fluxOperator fun l : ℤ ↦ (l : ℂ)) fun v ↦ (configBasis ℤ V E).ext fun k ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, gaussOp_configBasis, map_smul, hD, map_smul,
        gaussOp_configBasis, smul_comm]
  exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero hD h1 hj

/-! ### The distance of the flux from a background -/

/-- **The distance of the flux `l` from the background `a`** in units of `r`, rounded up. -/
def fluxHeight (r : ℕ) (a l : ℤ) : ℕ := ((l - a).natAbs + (r - 1)) / r

theorem fluxHeight_le_iff {r : ℕ} (hr : 0 < r) {a l : ℤ} {n : ℕ} :
    fluxHeight r a l ≤ n ↔ |l - a| ≤ r * n := by
  have h1 : (|l - a| ≤ r * n) ↔ (l - a).natAbs ≤ r * n := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Iff.rfl
  rw [h1, fluxHeight, Nat.div_le_iff_le_mul hr, mul_comm n r]
  omega

/-- A change of the flux by at most `r` raises the height by at most one. -/
theorem fluxHeight_le_add_one {r : ℕ} (hr : 0 < r) {a l l' : ℤ} (h : |l' - l| ≤ r) :
    fluxHeight r a l' ≤ fluxHeight r a l + 1 := by
  rw [fluxHeight_le_iff hr]
  have h1 := (fluxHeight_le_iff hr (a := a) (l := l)).mp le_rfl
  have h2 := abs_add_le (l' - l) (l - a)
  rw [sub_add_sub_cancel] at h2
  push_cast
  linarith

/-- **The fluxes of the links are localized** in the ends of the links. -/
theorem isLocalHeight_flux (r : ℕ) (ℓ : E → ℤ) :
    (gaussNet c Λ s).IsLocalHeight (configBasis ℤ V E) (fun e q ↦ fluxHeight r (ℓ e) (q.2 e))
      Λ.linkEnds where
  nonempty e := ⟨_, mem_insert_self _ _⟩
  eq_of_not_subset hX e he q j hj := by rw [flux_eq_of_not_subset c Λ s hX he hj]

omit [Fintype V] [DecidableEq E] in
/-- The values of `Q_v` in two configurations of fluxes at a distance of at most `w` from a
background differ by at most `2 g w + 1`. -/
theorem abs_gaussValue_sub_le (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {ℓ : E → ℤ} {w g : ℕ}
    {v : V} (hg : #{e | v ∈ Λ.linkEnds e} ≤ g) {q q' : Config ℤ V E} (hq : ∀ e, |q.2 e - ℓ e| ≤ w)
    (hq' : ∀ e, |q'.2 e - ℓ e| ≤ w) :
    |gaussValue Λ s v q - gaussValue Λ s v q'| ≤ 2 * g * w + 1 := by
  have h1 := Λ.abs_divergence_le hloop hq hg
  have h2 := Λ.abs_divergence_le hloop hq' hg
  have h3 : ∀ l : E → ℤ, Λ.divergence (fun e ↦ l e - ℓ e) v = Λ.divergence l v - Λ.divergence ℓ v :=
    fun l ↦ Λ.divergence_sub l ℓ v
  rw [h3, abs_le] at h1 h2
  rw [gaussValue, gaussValue, gaussCharge, gaussCharge, abs_le]
  constructor <;> split_ifs <;> linarith

/-! ### The hypotheses -/

/-- **A local perturbation that need not be gauge invariant**: symmetric terms `W j` with
`‖W j‖ ≤ δ j`, localized in the sets `T j` of vertices, that change the flux of every link by at
most `r`. -/
structure IsPerturbation {J : Type*} (T : J → Finset V)
    (W : J → Module.End ℂ (StateSpace ℂ ℤ V E)) (δ : J → ℝ) (r : ℕ) : Prop where
  /-- The terms are localized. -/
  mem : ∀ j, W j ∈ (gaussNet c Λ s).region (T j)
  /-- The bounds are nonnegative. -/
  nonneg : ∀ j, 0 ≤ δ j
  /-- The terms are bounded. -/
  bounded : ∀ j, IsL2Bounded (configBasis ℤ V E) (W j) (δ j)
  /-- The terms are symmetric. -/
  symm : ∀ j x y,
    basisInner (configBasis ℤ V E) (W j x) y = basisInner (configBasis ℤ V E) x (W j y)
  /-- The terms change the flux of a link by at most `r`. -/
  flux_le : ∀ j e q q', (configBasis ℤ V E).repr (W j (configBasis ℤ V E q)) q' ≠ 0 →
    |q'.2 e - q.2 e| ≤ r

/-- **The hypotheses of the protection of the Gauss law**, with a graph `Γ` on the vertices, a
background flux `ℓ` and the bound `w` of the distance of the fluxes from it. -/
structure IsProtectable (Γ : SimpleGraph V) {P J : Type*} [Fintype P] [Fintype J]
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → ℤ → ℝ) (m : V → ℝ) (t : E → ℂ)
    (T : J → Finset V) (W : J → Module.End ℂ (StateSpace ℂ ℤ V E)) (δ : J → ℝ) (r : ℕ)
    (ℓ : E → ℤ) (w : ℕ) (ε : E → ℝ) (κ₀ S χ : ℝ) : Prop where
  /-- Every plaquette passes at most once through every link. -/
  flow_le : ∀ p e, |(plaq p).2.flow e| ≤ 1
  /-- The perturbation is local. -/
  perturbation : IsPerturbation c Λ s T W δ r
  /-- The supports of the perturbation are connected. -/
  connected : ∀ j, IsConnectedIn Γ (T j)
  /-- The bounds of the electric energies are nonnegative. -/
  electric_nonneg : ∀ e, 0 ≤ ε e
  /-- The electric energy of the link `e` differs from a constant by at most `ε e` on the fluxes at
  a distance of at most `w` from the background. -/
  electric_le : ∀ e, ∃ e₀ : ℝ, ∀ l : ℤ, |l - ℓ e| ≤ w → |f e l - e₀| ≤ ε e
  /-- The strength of the terms at a vertex is at most `S`. -/
  strength_le : ∀ x, ∑ e with x ∈ Λ.linkEnds e, Real.exp (κ₀ * 2) * (ε e + ‖t e‖) +
    Real.exp κ₀ * |m x| +
    ∑ p with x ∈ (plaq p).2.vertices, Real.exp (κ₀ * #(plaq p).2.vertices) * (2 * ‖β p‖) +
    ∑ j with x ∈ T j, Real.exp (κ₀ * #(T j)) * δ j ≤ S
  /-- The strength of the terms that change the flux of a link is at most `χ`. -/
  change_le : ∀ e, ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ +
    ∑ j with Λ.linkEnds e ⊆ T j, δ j ≤ χ

/-- **The electric energy near a background flux**: for `|l - ℓ| ≤ w` the energy `(g²/2) l²` differs
from `(g²/2) ℓ²` by at most `(g²/2) (2 |ℓ| w + w²)`, which is linear in the background. -/
theorem abs_electric_sub_background_le {a : ℝ} (ha : 0 ≤ a) {ℓ l : ℤ} {w : ℕ} (h : |l - ℓ| ≤ w) :
    |a * (l : ℝ) ^ 2 - a * (ℓ : ℝ) ^ 2| ≤ a * (2 * |(ℓ : ℝ)| * w + (w : ℝ) ^ 2) := by
  have h1 : |(l : ℝ) - ℓ| ≤ w := by exact_mod_cast h
  have h2 : a * (l : ℝ) ^ 2 - a * (ℓ : ℝ) ^ 2 = a * (2 * ℓ * (l - ℓ) + (l - ℓ) ^ 2) := by ring
  rw [h2, abs_mul, abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ha
  · rw [abs_mul, abs_mul, abs_two]
    gcongr
  · rw [abs_pow]
    gcongr

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- The vertices of a path are connected if the ends of every link are adjacent. -/
theorem _root_.LGT.Lattice.Path.isConnectedIn_vertices {Λ : Lattice V E} {Γ : SimpleGraph V}
    (h : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) : ∀ {x y : V} (p : Λ.Path x y), IsConnectedIn Γ p.vertices
  | _, _, .nil v => isConnectedIn_singleton Γ v
  | _, _, .forward e p => by
    have h1 := (isConnectedIn_pair (h e)).union (p.isConnectedIn_vertices h)
      (not_disjoint_iff.mpr ⟨_, by simp, p.fst_mem_vertices⟩)
    rwa [insert_union, singleton_union, insert_eq_of_mem p.fst_mem_vertices] at h1
  | _, _, .backward e p => by
    have h1 := (isConnectedIn_pair (h e).symm).union (p.isConnectedIn_vertices h)
      (not_disjoint_iff.mpr ⟨_, by simp, p.fst_mem_vertices⟩)
    rwa [insert_union, singleton_union, insert_eq_of_mem p.fst_mem_vertices] at h1

omit [Fintype E] [Fintype V] in
/-- A path that crosses a link in total a nonzero number of times visits its ends. -/
theorem _root_.LGT.Lattice.Path.linkEnds_subset_vertices {Λ : Lattice V E} {e : E} :
    ∀ {x y : V} (p : Λ.Path x y), p.flow e ≠ 0 → Λ.linkEnds e ⊆ p.vertices
  | _, _, .nil v, h => (h (by simp [Lattice.Path.flow])).elim
  | _, _, .forward e' p, h => by
    rcases eq_or_ne e' e with rfl | he
    · exact insert_subset (mem_insert_self _ _)
        (singleton_subset_iff.2 (mem_insert_of_mem p.fst_mem_vertices))
    · exact (p.linkEnds_subset_vertices (by simpa [Lattice.Path.flow, he, he.symm] using h)).trans
        (subset_insert _ _)
  | _, _, .backward e' p, h => by
    rcases eq_or_ne e' e with rfl | he
    · exact insert_subset (mem_insert_of_mem p.fst_mem_vertices)
        (singleton_subset_iff.2 (mem_insert_self _ _))
    · exact (p.linkEnds_subset_vertices (by simpa [Lattice.Path.flow, he, he.symm] using h)).trans
        (subset_insert _ _)

/-! ### The terms of the Hamiltonian -/

section Terms

variable {P J : Type*} [Fintype P] [Fintype J]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {f : E → ℤ → ℝ} {m : V → ℝ} {t : E → ℂ}
  {T : J → Finset V} {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ} {r : ℕ}

variable (plaq β t) in
/-- The terms that change the flux: the hopping terms and the plaquettes, with their adjoints. -/
abbrev hopLoopTerms : E ⊕ P → Module.End ℂ (StateSpace ℂ ℤ V E) :=
  flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t
    (fermionHops (integerPairing c) 1 (integerPairing_one c) Λ s).1
    (fermionHops (integerPairing c) 1 (integerPairing_one c) Λ s).2

/-- The electric and the mass terms. -/
abbrev siteTerms (f : E → ℤ → ℝ) (m : V → ℝ) : E ⊕ V → Module.End ℂ (StateSpace ℂ ℤ V E) :=
  Sum.elim (fun e ↦ (𝕊).linkEmb e (fluxOperator fun l ↦ (f e l : ℂ)))
    fun v ↦ (𝕊).matterEmb v ((m v : ℂ) • number ℂ)

/-- The Hamiltonian as the sum of its local terms. -/
theorem hermitianFermionicHamiltonian_eq_sum :
    hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t =
      ∑ d, siteTerms c Λ s f m d + ∑ i, hopLoopTerms c Λ s plaq β t i := by
  simp only [fermionicHamiltonian_eq, Fintype.sum_sum_type, PureFlux.withReverse, Sum.elim_inl,
    Sum.elim_inr, flowTerms, Finset.sum_add_distrib]
  abel

omit [Fintype P] in
/-- The hopping terms and the plaquettes are localized. -/
theorem hopLoopTerms_mem (i : E ⊕ P) : hopLoopTerms c Λ s plaq β t i ∈
    (gaussNet c Λ s).region (Sum.elim Λ.linkEnds (fun p ↦ (plaq p).2.vertices) i) := by
  have hJ : ∀ v, ((𝕊).matter v).IsJWString (parity ℂ) := fun v ↦ isJWString_parity c (s v)
  rcases i with e | p
  · have h1 := fermionHopping_mem_vertexNet (S := 𝕊) (fun _ ↦ parity_mul_self)
      (isGaussLaw_gaussOp c Λ s) (Z := Λ.linkEnds e) hJ
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) (subset_of_eq rfl)
    have h2 := fermionHopping_mem_vertexNet (S := 𝕊) (fun _ ↦ parity_mul_self)
      (isGaussLaw_gaussOp c Λ s) (Z := Λ.linkEnds e) hJ
      (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) (subset_of_eq (pair_comm _ _))
    exact add_mem (Subalgebra.smul_mem _ h1 _) (Subalgebra.smul_mem _ h2 _)
  · have h1 := wilsonLoop_mem_vertexNet (S := 𝕊) (fun _ ↦ parity_mul_self)
      (isGaussLaw_gaussOp c Λ s) (plaq p).2 subset_rfl
    have h2 := wilsonLoop_mem_vertexNet (S := 𝕊) (fun _ ↦ parity_mul_self)
      (isGaussLaw_gaussOp c Λ s) (plaq p).2.reverse
      (subset_of_eq (Lattice.Path.vertices_reverse (plaq p).2))
    exact add_mem (Subalgebra.smul_mem _ h1 _) (Subalgebra.smul_mem _ h2 _)

variable {c Λ s} in
private theorem hterms (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    IsDiagonalAddTerms (configBasis ℤ V E) (hermitianFermionicHamiltonian (integerPairing c) 1
        (integerPairing_one c) Λ s plaq β (fun _ _ ↦ 0) (fun _ ↦ 0) t)
      (diagEnergy (fun _ _ ↦ 0) fun _ ↦ 0)
      (hopLoopTerms c Λ s plaq β t) (termBound β t) :=
  isDiagonalAddTerms_fermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β
    (fun _ _ ↦ 0) (fun _ ↦ 0) t hloop

variable {Γ : SimpleGraph V} {ℓ : E → ℤ} {w : ℕ} {ε : E → ℝ} {κ₀ S χ : ℝ}

variable {c Λ s} in
/-- **The Hamiltonian consists of local terms that are bounded on the window.** -/
theorem IsProtectable.windowTerms (h : IsProtectable c Λ s Γ plaq β f m t T W δ r ℓ w ε κ₀ S χ)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {p : Config ℤ V E → Prop} (hp : ∀ q, p q → ∀ e,
      |q.2 e - ℓ e| ≤ w) :
    WindowTerms (gaussNet c Λ s) (configBasis ℤ V E) p (Sum.elim Λ.linkEnds fun v ↦ {v})
      (siteTerms c Λ s f m)
      (Sum.elim (fun e q ↦ f e (q.2 e)) fun v q ↦ if q.1 v then m v else 0)
      (Sum.elim ε fun v ↦ |m v|)
      (Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T)
      (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (Sum.elim (termBound β t) δ) where
  diag_mem := by
    rintro (e | v)
    · exact linkEmb_mem_vertexNet (S := 𝕊) (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s)
        (e := e) subset_rfl _
    · exact matterEmb_mem_vertexNet (S := 𝕊) (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s)
        (mem_singleton_self v) ((commute_parity_number (𝕜 := ℂ)).smul_right _)
  diag_basis := by
    rintro (e | v) q
    · rw [configBasis_apply]
      exact fluxOperator_tensorBasis _ _ _ Λ s e _ q.1 q.2
    · rw [configBasis_apply]
      change (𝕊).matterEmb v ((m v : ℂ) • number ℂ) _ = _
      rw [map_smul, LinearMap.smul_apply, number_tensorBasis, smul_smul]
      congr 1
      change _ = ((if q.1 v then m v else 0 : ℝ) : ℂ)
      split_ifs <;> simp
  diag_nonneg := by
    rintro (e | v)
    exacts [h.electric_nonneg e, abs_nonneg _]
  diag_bound := by
    rintro (e | v)
    · obtain ⟨e₀, he⟩ := h.electric_le e
      exact ⟨e₀, fun q hq ↦ he _ (hp q hq e)⟩
    · refine ⟨0, fun q _ ↦ ?_⟩
      change |(if q.1 v then m v else 0) - 0| ≤ |m v|
      split_ifs <;> simp
  mem := by
    rintro (i | j)
    exacts [hopLoopTerms_mem c Λ s i, h.perturbation.mem j]
  nonneg := by
    rintro (i | j)
    exacts [(hterms (c := c) (s := s) (plaq := plaq) hloop).nonneg i,
      h.perturbation.nonneg j]
  bounded := by
    rintro (i | j)
    exacts [(hterms (c := c) (s := s) (plaq := plaq) hloop).bounded i,
      h.perturbation.bounded j]
  symm := by
    rintro (i | j)
    exacts [(hterms (c := c) (s := s) (plaq := plaq) hloop).symm i,
      h.perturbation.symm j]

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- The supports of the electric and the mass terms are connected. -/
theorem isConnectedIn_siteSupport (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) :
    ∀ d, IsConnectedIn Γ ((Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) d) := by
  rintro (e | v)
  exacts [isConnectedIn_pair (hΓ e), isConnectedIn_singleton Γ v]

variable {c Λ s} in
/-- The supports of the other terms are connected. -/
theorem IsProtectable.isConnectedIn (hH : IsProtectable c Λ s Γ plaq β f m t T W δ r ℓ w ε κ₀ S χ)
    (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) :
    ∀ i, IsConnectedIn Γ (Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T i) := by
  rintro ((e | p) | j)
  exacts [isConnectedIn_pair (hΓ e), (plaq p).2.isConnectedIn_vertices hΓ, hH.connected j]

variable {c Λ s} in
/-- The strength of all terms at a vertex. -/
theorem IsProtectable.sum_strength_le
    (hH : IsProtectable c Λ s Γ plaq β f m t T W δ r ℓ w ε κ₀ S χ)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (x : V) :
    ∑ d with x ∈ (Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) d,
        Real.exp (κ₀ * #((Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) d)) *
          (Sum.elim ε fun v ↦ |m v| : E ⊕ V → ℝ) d +
      ∑ i with x ∈ Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T i,
        Real.exp (κ₀ * #(Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T i)) *
          Sum.elim (termBound β t) δ i ≤ S := by
  have hc : ∀ e, #(Λ.linkEnds e) = 2 := fun e ↦ card_pair (hloop e)
  have h1 : ∑ v, (if x ∈ ({v} : Finset V) then
      Real.exp (κ₀ * #({v} : Finset V)) * |m v| else 0) = Real.exp κ₀ * |m x| := by simp
  refine le_of_eq_of_le ?_ (hH.strength_le x)
  simp only [sum_filter, Fintype.sum_sum_type]
  refine Eq.trans (b := (∑ e, (if x ∈ Λ.linkEnds e then
    Real.exp (κ₀ * #(Λ.linkEnds e)) * ε e else 0) + _) + (∑ e, (if x ∈ Λ.linkEnds e then
    Real.exp (κ₀ * #(Λ.linkEnds e)) * ‖t e‖ else 0) + ∑ p, (if x ∈ (plaq p).2.vertices then
    Real.exp (κ₀ * #(plaq p).2.vertices) * (2 * ‖β p‖) else 0) + ∑ j, if x ∈ T j then
    Real.exp (κ₀ * #(T j)) * δ j else 0)) rfl ?_
  refine (congrArg (fun z ↦ _ + z + _) h1).trans ?_
  simp only [hc, mul_add, ite_add_zero, sum_add_distrib, Nat.cast_ofNat]
  ring

variable {c Λ s} in
/-- The strength of the terms that change the flux of a link. -/
theorem IsProtectable.sum_change_le [DecidableEq P]
    (hH : IsProtectable c Λ s Γ plaq β f m t T W δ r ℓ w ε κ₀ S χ) (e : E) :
    ∑ i ∈ (termsAt Λ plaq e).disjSum {j | Λ.linkEnds e ⊆ T j}, Sum.elim (termBound β t) δ i ≤
      χ := by
  rw [sum_disjSum]
  exact (congrArg (· + _) (sum_termsAt Λ plaq β t e)).trans_le (hH.change_le e)

variable {c Λ s} in
/-- **The Hamiltonian generates exactly one unitary group** on the square-summable functions of the
configurations. -/
theorem IsProtectable.existsUnique_isGeneratedBy
    (h : IsProtectable c Λ s Γ plaq β f m t T W δ r ℓ w ε κ₀ S χ)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (lam : ℝ) (a : V → ℤ) :
    ∃! U, IsGeneratedBy (configBasis ℤ V E) U (lam • ∑ v, (a v : ℝ) • gaussOp c Λ s v +
      (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
        plaq β f m t + ∑ j, W j)) := by
  have h1 := ((h.windowTerms hloop (p := fun _ ↦ False) fun _ h ↦ h.elim).isDiagonalAddTerms
    (gaussOp_configBasis c Λ s) lam a).existsUnique_isGeneratedBy
  have h2 : ∑ i, Sum.elim (hopLoopTerms c Λ s plaq β t) W i =
      ∑ i, hopLoopTerms c Λ s plaq β t i + ∑ j, W j := Fintype.sum_sum_type _
  rwa [h2, ← add_assoc (∑ d, siteTerms c Λ s f m d), ← hermitianFermionicHamiltonian_eq_sum] at h1

variable {c Λ s} in
/-- **The distance of the flux of a link from the background is a height** for the terms of the
Hamiltonian and the perturbation. -/
theorem IsPerturbation.isHeight [DecidableEq P] (h : IsPerturbation c Λ s T W δ r)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hr : 0 < r)
    (ℓ : E → ℤ) (e : E) :
    IsHeight (configBasis ℤ V E) (Sum.elim (hopLoopTerms c Λ s plaq β t) W)
      (fun q ↦ fluxHeight r (ℓ e) (q.2 e))
      ((termsAt Λ plaq e).disjSum {j | Λ.linkEnds e ⊆ T j}) := by
  have hr' : 1 ≤ r := hr
  have h1 := isHeight_flux (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t
    (fun e ↦ isAdjointPair_hopping_fermion _ 1 (integerPairing_one c) Λ s e (hloop e))
    (η := fluxHeight r (ℓ e))
    (fun l ↦ fluxHeight_le_add_one hr (by simpa using hr'))
    (fun l ↦ fluxHeight_le_add_one hr (by simpa using hr')) hflow e
  constructor
  · rintro (i | j) hi q q' hq
    · exact h1.le_of_notMem i (fun hi' ↦ hi (inl_mem_disjSum.mpr hi')) q q' hq
    · have h2 : ¬Λ.linkEnds e ⊆ T j := fun h3 ↦ hi (inr_mem_disjSum.mpr (by simpa using h3))
      exact ((isLocalHeight_flux c Λ s r ℓ).eq_of_not_subset (h.mem j) h2 hq).le
  · rintro (i | j) hi q q' hq
    · exact h1.le_of_mem i (inl_mem_disjSum.mp hi) q q' hq
    · exact fluxHeight_le_add_one hr (h.flux_le j e q q' hq)

/-- **The linear protection of the Gauss law of `U(1)` with unbounded flux.** Let the ends of every
link be adjacent in the graph `Γ`, let its balls of radius `R - 1` have at most `N` vertices,
`R ≥ 1`, and let at most `g` links end at a vertex. For a background flux `ℓ`, numbers `r ≥ 1`, `k`
and `m` there are integers `1 ≤ a_v ≤ (2 g r (k + m) + 2)^{N - 1}` with the following property. Let
`H = λ Σ_v a_v Q_v + H₀ + Σ_j W_j` satisfy `LGT.FluxMatter.IsProtectable` for the distance
`r (k + m)` of the fluxes from the background, `ln 2 / 2 ≤ κ' < κ₀` and
`λ ≥ κ' (R + 1) λ₁ / ln 2`, `λ₁ = 60 π e^{-κ'} S / (κ₀ - κ')`. Then for every state `x` with
`|E_e - ℓ_e| ≤ r k` on every link, every vertex, every function `|h| ≤ 1` and all times
`‖h(Q_v) e^{-iτH} x - e^{-iτH} h(Q_v) x‖ ≤`
`(2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |τ| S e^{-κ' (R + 1)}) + 2 ε_m(τ)) ‖x‖`, where
`ε_m(τ) = √|E| (χ|τ|)^{m+1} / (m+1)! + |E| (χ|τ|)^{m+2} / (m+2)!`. -/
theorem exists_linear_protection (Γ : SimpleGraph V) (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e))
    {R N g : ℕ} (hR : 1 ≤ R) (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N)
    (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (ℓ : E → ℤ) {r : ℕ} (hr : 0 < r) (k m : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * (r * (k + m) : ℕ) + 2) ^ (N - 1)) ∧
      ∀ {P J : Type*} [Fintype P] [Fintype J] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
        {f : E → ℤ → ℝ} {μ : V → ℝ} {t : E → ℂ} {T : J → Finset V}
        {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ} {ε : E → ℝ}
        {κ₀ κ' lam S χ : ℝ} {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)},
        IsProtectable c Λ s Γ plaq β f μ t T W δ r ℓ (r * (k + m)) ε κ₀ S χ →
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ S → 0 ≤ χ →
        κ' * (R + 1) / Real.log 2 * energyScale S κ₀ κ' ≤ lam →
        IsGeneratedBy (configBasis ℤ V E) U (lam • ∑ v, (a v : ℝ) • gaussOp c Λ s v +
          (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
            plaq β f μ t + ∑ j, W j)) →
        ∀ (v : V) {h : ℤ → ℂ}, (∀ n, ‖h n‖ ≤ 1) → ∀ {x : ℓ²(Config ℤ V E, ℂ)},
        (∀ e, x ∈ cutoffSpace fun q ↦ |q.2 e - ℓ e| ≤ r * k) → ∀ τ : ℝ,
        ‖diagonalL2 (fun q ↦ h (gaussValue Λ s v q)) (U τ x) -
            U τ (diagonalL2 (fun q ↦ h (gaussValue Λ s v q)) x)‖ ≤
          (2 * (energyScale S κ₀ κ' / lam * Real.exp (κ₀ - κ') +
              10 * |τ| * S * Real.exp (-(κ' * (R + 1)))) +
            2 * truncationError (Fintype.card E) χ m τ) * ‖x‖ := by
  classical
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e ↦ (hΓ e).ne
  have hwin : ∀ q : Config ℤ V E, (∀ e, fluxHeight r (ℓ e) (q.2 e) ≤ k + m) → ∀ e,
      |q.2 e - ℓ e| ≤ (r * (k + m) : ℕ) := fun q hq e ↦ by
    have := (fluxHeight_le_iff hr).mp (hq e)
    exact_mod_cast this
  obtain ⟨a, ha, key⟩ := WindowTerms.exists_linear_protection (isLocalHeight_flux c Λ s r ℓ)
    (fun v ↦ gaussLaw_mem_vertexNet (S := 𝕊) (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
    (gaussOp_configBasis c Λ s) (k := k) (m := m) (w := 2 * g * (r * (k + m) : ℕ) + 2)
    (fun v q q' hq hq' ↦
      (abs_gaussValue_sub_le Λ s hloop (hg v) (hwin q hq) (hwin q' hq')).trans_lt (by lia))
    (by linarith [show (0 : ℤ) ≤ 2 * g * (r * (k + m) : ℕ) by positivity]) Γ hR hN
  refine ⟨a, ha, fun {P J _ _ plaq β f μ t T W δ ε κ₀ κ' lam S χ U} hH hl hκ' hκ hS hχ hlam hU
    v h hh x hx τ ↦ ?_⟩
  refine key (hH.windowTerms hloop hwin) (isConnectedIn_siteSupport Λ hΓ) (hH.isConnectedIn hΓ) hl
    hκ' hκ hS (hH.sum_strength_le hloop) hlam (hH.perturbation.isHeight hloop hH.flow_le hr ℓ) hχ
    hH.sum_change_le ?_ v hh (fun e q hq ↦ ?_) τ
  · rw [hermitianFermionicHamiltonian_eq_sum] at hU
    have h1 : ∑ i, Sum.elim (hopLoopTerms c Λ s plaq β t) W i =
        ∑ i, hopLoopTerms c Λ s plaq β t i + ∑ j, W j := Fintype.sum_sum_type _
    rwa [h1, ← add_assoc (∑ d, siteTerms c Λ s f μ d)]
  · exact hx e q fun h0 ↦ hq ((fluxHeight_le_iff hr).mpr h0)

/-- **The violation of the Gauss law of `U(1)` with unbounded flux.** In the setting of
`LGT.FluxMatter.exists_linear_protection` let `Q_v = n` hold in the state `x`, let `η > 0`, and let
`m + 1 ≥ e² χ |τ|` and `m + 1 ≥ ln (2 |E| / η)`. Then the part of `e^{-iτH} x` with `Q_v ≠ n` has
norm at most `2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |τ| S e^{-κ' (R + 1)} + η) ‖x‖`. -/
theorem exists_gaussLaw_violation_le (Γ : SimpleGraph V) (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e))
    {R N g : ℕ} (hR : 1 ≤ R) (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N)
    (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (ℓ : E → ℤ) {r : ℕ} (hr : 0 < r) (k m : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * (r * (k + m) : ℕ) + 2) ^ (N - 1)) ∧
      ∀ {P J : Type*} [Fintype P] [Fintype J] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
        {f : E → ℤ → ℝ} {μ : V → ℝ} {t : E → ℂ} {T : J → Finset V}
        {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ} {ε : E → ℝ}
        {κ₀ κ' lam S χ : ℝ} {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)},
        IsProtectable c Λ s Γ plaq β f μ t T W δ r ℓ (r * (k + m)) ε κ₀ S χ →
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ S → 0 ≤ χ →
        κ' * (R + 1) / Real.log 2 * energyScale S κ₀ κ' ≤ lam →
        IsGeneratedBy (configBasis ℤ V E) U (lam • ∑ v, (a v : ℝ) • gaussOp c Λ s v +
          (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
            plaq β f μ t + ∑ j, W j)) →
        ∀ (v : V) {n : ℤ} {x : ℓ²(Config ℤ V E, ℂ)},
        (∀ e, x ∈ cutoffSpace fun q ↦ |q.2 e - ℓ e| ≤ r * k) →
        x ∈ cutoffSpace (fun q ↦ gaussValue Λ s v q = n) → ∀ {τ η : ℝ}, 0 < η →
        Real.exp 2 * (χ * |τ|) ≤ m + 1 → Real.log (2 * Fintype.card E / η) ≤ m + 1 →
        ‖U τ x - (cutoffSpace fun q ↦ gaussValue Λ s v q = n).starProjection (U τ x)‖ ≤
          2 * (energyScale S κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |τ| * S * Real.exp (-(κ' * (R + 1))) + η) * ‖x‖ := by
  obtain ⟨a, ha, h⟩ := exists_linear_protection c Λ s Γ hΓ hR hN hg ℓ hr k m
  refine ⟨a, ha, fun hH hl hκ' hκ hS hχ hlam hU v n x hx hxn τ η hη h1 h2 ↦
    norm_sub_starProjection_le_of_commutator hxn fun g hg ↦
      (h hH hl hκ' hκ hS hχ hlam hU v hg hx τ).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h3 := truncationError_le (N := Fintype.card E) hχ hη h1 h2
  linarith

end Terms

end FluxMatter

end LGT

end
