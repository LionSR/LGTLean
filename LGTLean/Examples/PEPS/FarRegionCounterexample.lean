/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugeNecessityVertex
import LGTLean.States.PEPS.Transport
import Mathlib.Tactic.LinearCombination

/-!
# `thm:1` and `thm:2` fail when the far region contains links at the transformed end

Theorem `thm:1` of Blanik, Garre-Rubio, Molnár, Pérez-García, Zohar and Cirac
(arXiv:2410.18947, lines 853–870) says that if a link `e₀` has invertible neighbourhoods
(`def:inj-nbhd`, lines 836–852) and the state is invariant under the gauge transformation at the
target of `e₀`, then that transformation of `e₀` moves onto the virtual leg of `e₀` at the
target. Its proof (lines 872–876) first removes from the far region `Ro`, the injective region
around the source, every link at the target "without loss of generality". This file shows that
the reduction is not available: with such a link in `Ro`, `thm:1` and `thm:2` (lines 955–971)
are false, even for injective (hence left and right injective, `def:lri`, lines 201–229) link
tensors as in the proof (lines 945–950).

## The example

Two vertices `0` and `1`, joined by two links `0` and `1` from `0` to `1`; every virtual leg is
`ℂ²` and every physical space is `ℂ² ⊗ ℂ²`. The gauge group is the Klein four-group `ℤ₂ × ℤ₂`,
with the projective representation `σ(a, b) = X^a Z^b` on `ℂ²`.

* The link tensors are the matrix units `B(i, j) = |i⟩⟨j|`, so they are injective.
* The vertex tensor at `1` records its two labels on the matter, `A_1(η, s) = [s = η]`.
* The vertex tensor at `0` puts the matter in `(0, 0)` and asks the two labels to be equal.
* The matter at `1` and each link at its target transform by `σ(g) ⊗ σ(g)`; nothing transforms
  at the vertex `0`. The state is gauge invariant because `σ(g)ᵀ σ(g) = 1` and the vertex tensor
  at `0` pairs the two source labels.

The state `Ψ(s₀, s₁, k₀, k₁) = [s₀ = (0, 0)] [s₁ = (k₀.1, k₁.1)] [k₀.2 = k₁.2]` is nonzero. The
link `0` has invertible neighbourhoods `Rt = {1}` and `Ro = {0, link 1}`: the region `{0}` alone
is not injective, but adding the link `1` carries its labels to the physical level. Since `Ψ`
entangles the source legs of the two links, the transformation `X ⊗ X` of the link `0` at its
target acts as `X |0⟩⟨0| X = |1⟩⟨1|`, which is not `W |0⟩⟨0|` for any `W`. At the vertex `1` the
matter transforms by `σ ⊗ σ`, and no pair of linear representations of `ℤ₂ × ℤ₂` has this tensor
product, so `eq:13` fails as well.

## The orientation of the links

`thm:1` concerns both ends of a link, `L_e(g) B_e = V_{e^t}(g)⁻¹ B_e` at the target and
`R_e(g) B_e = B_e V_{e^o}(g)` at the source, and `thm:2` a vertex whose links enter or leave it.
The orientation is a convention, so one example refutes all of them. Every lattice with two
vertices and two links that are not loops is isomorphic to the one above by an isomorphism that
carries a given vertex `v₀` to the vertex `1` and reverses the links that leave `v₀`
(`LGT.PEPS.FarRegion.toLat`), and the state, its invariance, the injective regions and the
conclusions pull back along it (`LGTLean.States.PEPS.Transport`). The two theorems below are
therefore stated for every such lattice and either vertex `v₀`.

## Deviations from the source

**Corrected (false-source, far region):** the source claims `thm:1` and `thm:2` for every
invertible neighbourhood (lines 836–876 and 955–971). The corrected statements are
`LGT.PEPS.exists_mul_linkTensor_of_gaugeOp_eq_of_lri`,
`LGT.PEPS.exists_linkTensor_mul_of_gaugeOp_eq_of_lri` and
`LGT.PEPS.exists_gaugeAction_vertexTensor_of_gaugeOp_eq`, which assume that the far regions contain
no link at the transformed end. See `docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`.

## Main results

* `LGT.PEPS.FarRegion.gauge_invariant`, `LGT.PEPS.FarRegion.gpeps_ne_zero` — the state is
  nonzero and gauge invariant.
* `LGT.PEPS.FarRegion.isInjectiveRegion_near`, `LGT.PEPS.FarRegion.isInjectiveRegion_far` — the
  invertible neighbourhoods.
* `LGT.PEPS.FarRegion.not_forall_exists_linkTensor` — `thm:1`, at either end of a link, is false
  without the far-region hypothesis.
* `LGT.PEPS.FarRegion.not_forall_exists_gaugeAction` — `thm:2` (the vertex relation `eq:13`)
  is false without the far-region hypothesis, for every orientation of the links at the vertex.
-/

open TNLean.Network.DependentBondNetwork Matrix

namespace LGT

namespace PEPS

namespace FarRegion

/-! ### The group and its representation -/

/-- The Klein four-group `ℤ₂ × ℤ₂`. -/
abbrev G := Multiplicative (Fin 2 × Fin 2)

/-- The integer matrices `X^a Z^b` of the element `(a, b)`. -/
def pauliZ (g : G) : Matrix (Fin 2) (Fin 2) ℤ :=
  of fun k i ↦ if k = i + (Multiplicative.toAdd g).1 then
    (if (Multiplicative.toAdd g).2 = 1 ∧ i = 1 then -1 else 1) else 0

/-- The integer matrices `X^a Z^b ⊗ X^a Z^b`. -/
def pauliPairZ (g : G) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  of fun x y ↦ pauliZ g x.1 y.1 * pauliZ g x.2 y.2

theorem pauliPairZ_mul (g h : G) : pauliPairZ (g * h) = pauliPairZ g * pauliPairZ h := by
  revert g h
  change ∀ a b : Fin 2 × Fin 2,
    pauliPairZ (.ofAdd a * .ofAdd b) = pauliPairZ (.ofAdd a) * pauliPairZ (.ofAdd b)
  decide

theorem pauliPairZ_one : pauliPairZ 1 = 1 := by decide

theorem pauliZ_mul_transpose (g : G) : pauliZ g * (pauliZ g)ᵀ = 1 := by
  revert g
  change ∀ a : Fin 2 × Fin 2, pauliZ (.ofAdd a) * (pauliZ (.ofAdd a))ᵀ = 1
  decide

theorem pauliZ_transpose_mul (g : G) : (pauliZ g)ᵀ * pauliZ g = 1 := by
  revert g
  change ∀ a : Fin 2 × Fin 2, (pauliZ (.ofAdd a))ᵀ * pauliZ (.ofAdd a) = 1
  decide

/-- The complex matrices `σ(a, b) = X^a Z^b`, a projective representation of `G`. -/
def pauli (g : G) : Matrix (Fin 2) (Fin 2) ℂ := (pauliZ g).map (Int.castRingHom ℂ)

theorem pauli_mul_transpose (g : G) : pauli g * (pauli g)ᵀ = 1 := by
  rw [pauli, ← transpose_map, ← Matrix.map_mul, pauliZ_mul_transpose, Matrix.map_one _ (map_zero _)
    (map_one _)]

theorem pauli_transpose_mul (g : G) : (pauli g)ᵀ * pauli g = 1 := by
  rw [pauli, ← transpose_map, ← Matrix.map_mul, pauliZ_transpose_mul, Matrix.map_one _ (map_zero _)
    (map_one _)]

/-- The representation `g ↦ σ(g) ⊗ σ(g)` of `G` on `ℂ² ⊗ ℂ²`. -/
def pauliPair : G →* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun g := (pauliPairZ g).map (Int.castRingHom ℂ)
  map_one' := by rw [pauliPairZ_one, Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' g h := by rw [pauliPairZ_mul, Matrix.map_mul]

theorem pauliPair_apply (g : G) (x y : Fin 2 × Fin 2) :
    pauliPair g x y = pauli g x.1 y.1 * pauli g x.2 y.2 := by
  simp [pauliPair, pauliPairZ, pauli]

/-! ### The lattice and the tensors -/

/-- Two vertices `0` and `1` and two links `0` and `1`, both from `0` to `1`. -/
def lat : Lattice (Fin 2) (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ 1⟩

/-- Every virtual leg is `ℂ²`. -/
abbrev bond : Fin 2 → Type := fun _ ↦ Fin 2

/-- Every physical space, at a vertex or a link, is `ℂ² ⊗ ℂ²`. -/
abbrev pair : Fin 2 → Type := fun _ ↦ Fin 2 × Fin 2

/-- The vertex tensors. At `0`, the two legs carry equal labels and the matter is in `(0, 0)`;
at `1`, the matter records the two labels. -/
def vtx (v : Fin 2) (η : LocalConfig lat.src lat.dst bond v) (s : pair v) : ℂ :=
  if v = 0 then (if s = (0, 0) ∧ ∀ p q, η p = η q then 1 else 0)
  else if ∀ p, η p = (if p.val.1 = 0 then s.1 else s.2) then 1 else 0

/-- The link tensors: the matrix units `B(i, j) = |i⟩⟨j|`. -/
def lnk (e : Fin 2) (k : pair e) : Matrix (bond e) (bond e) ℂ := single k.1 k.2 1

/-- The matter transforms at the vertex `1` only. -/
def matterRep (v : Fin 2) : G →* Matrix (pair v) (pair v) ℂ := if v = 1 then pauliPair else 1

/-- The transformation of a link at its source is trivial. -/
def srcRep (e : Fin 2) : G →* Matrix (pair e) (pair e) ℂ := 1

/-- The transformation of a link at its target is `σ(g) ⊗ σ(g)`. -/
def dstRep (e : Fin 2) : G →* Matrix (pair e) (pair e) ℂ := pauliPair


/-! ### Local configurations -/

/-- The end of the link `e` at the vertex `v`. -/
def ept (v e : Fin 2) : IncidentEndpoint lat.src lat.dst v :=
  ⟨(e, decide (v = 1)), by fin_cases v <;> rfl⟩

@[simp]
theorem ept_val (v e : Fin 2) : (ept v e).val.1 = e := rfl

@[simp]
theorem ept_coe (v e : Fin 2) : (ept v e).val = (e, decide (v = 1)) := rfl

theorem ept_fst {v : Fin 2} (p : IncidentEndpoint lat.src lat.dst v) : ept v p.val.1 = p := by
  rcases p with ⟨⟨e, b⟩, h⟩
  refine Subtype.ext (Prod.ext rfl ?_)
  simp only [endpointVertex, lat] at h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.isValue] at h <;> subst h <;> rfl

/-- The ends at a vertex are indexed by the links. -/
def eptEquiv (v : Fin 2) : Fin 2 ≃ IncidentEndpoint lat.src lat.dst v where
  toFun := ept v
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv := ept_fst

theorem prod_incident (v : Fin 2) (F : IncidentEndpoint lat.src lat.dst v → ℂ) :
    ∏ p, F p = F (ept v 0) * F (ept v 1) := by
  rw [← (eptEquiv v).prod_comp, Fin.prod_univ_two]
  rfl

/-- The local configuration at a vertex with labels `x.1` on link `0` and `x.2` on link `1`. -/
def cfgEquiv (v : Fin 2) : Fin 2 × Fin 2 ≃ LocalConfig lat.src lat.dst bond v where
  toFun x p := if p.val.1 = 0 then x.1 else x.2
  invFun η := (η (ept v 0), η (ept v 1))
  left_inv x := by simp [ept]
  right_inv η := by
    funext p
    rw [← ept_fst p]
    generalize p.val.1 = e
    fin_cases e <;> simp [ept]

theorem cfgEquiv_ept (v : Fin 2) (x : Fin 2 × Fin 2) (e : Fin 2) :
    cfgEquiv v x (ept v e) = if e = 0 then x.1 else x.2 := rfl

theorem vtx_zero (x s : Fin 2 × Fin 2) :
    vtx 0 (cfgEquiv 0 x) s = if s = (0, 0) ∧ x.1 = x.2 then 1 else 0 := by
  rw [vtx, ite_eq_left rfl]
  refine if_congr (and_congr_right' ⟨fun h ↦ ?_, fun h p q ↦ ?_⟩) rfl rfl
  · simpa [cfgEquiv_ept] using h (ept 0 0) (ept 0 1)
  · rw [← ept_fst p, ← ept_fst q, cfgEquiv_ept, cfgEquiv_ept]
    split_ifs <;> simp [h]

theorem vtx_one (x s : Fin 2 × Fin 2) :
    vtx 1 (cfgEquiv 1 x) s = if x = s then 1 else 0 := by
  rw [vtx, ite_eq_right (by decide)]
  refine if_congr ⟨fun h ↦ ?_, fun h p ↦ ?_⟩ rfl rfl
  · exact Prod.ext (by simpa [cfgEquiv_ept] using h (ept 1 0))
      (by simpa [cfgEquiv_ept] using h (ept 1 1))
  · subst h
    rfl

theorem endpointAction_zero (Yh Yt : (e : Fin 2) → Matrix (bond e) (bond e) ℂ)
    (x x' : Fin 2 × Fin 2) :
    endpointAction lat bond Yh Yt 0 (cfgEquiv 0 x) (cfgEquiv 0 x') =
      Yt 0 x.1 x'.1 * Yt 1 x.2 x'.2 := by
  rw [endpointAction, prod_incident]
  rfl

theorem endpointAction_one' (Yh Yt : (e : Fin 2) → Matrix (bond e) (bond e) ℂ)
    (x x' : Fin 2 × Fin 2) :
    endpointAction lat bond Yh Yt 1 (cfgEquiv 1 x) (cfgEquiv 1 x') =
      Yh 0 x'.1 x.1 * Yh 1 x'.2 x.2 := by
  rw [endpointAction, prod_incident]
  rfl

/-! ### Gauge invariance -/

theorem sum_smul_lnk (e : Fin 2) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (τ : Fin 2 × Fin 2) (x y : Fin 2) : (∑ τ', M τ τ' • lnk e τ') x y = M τ (x, y) := by
  rw [Matrix.sum_apply, Finset.sum_eq_single (x, y)]
  · simp [lnk]
  · intro τ' _ h
    simp only [lnk, Matrix.smul_apply, smul_eq_mul]
    rw [single_apply_of_ne _ _ _ _ _ fun h' ↦ h (Prod.ext h'.1 h'.2), mul_zero]
  · simp

theorem transpose_mul_single_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) (a b x y : Fin 2) :
    (Mᵀ * single a b (1 : ℂ) * N : Matrix (Fin 2) (Fin 2) ℂ) x y = M a x * N b y := by
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, single, Fin.sum_univ_two]

/-- The link relation: `σ(h) ⊗ σ(h)` on a link is `σ(h)ᵀ B σ(h)`. -/
theorem link_relation (h : G) (e : Fin 2) (τ : Fin 2 × Fin 2) :
    ∑ τ', pauliPair h τ τ' • lnk e τ' = (pauli h)ᵀ * lnk e τ * pauli h := by
  ext x y
  rw [sum_smul_lnk, lnk, transpose_mul_single_mul, pauliPair_apply]

/-- The vertex tensor at `0` is invariant under `Y ⊗ Y` on its labels for orthogonal `Y`. -/
theorem vertex_relation_zero (Y : Matrix (Fin 2) (Fin 2) ℂ) (hY : Yᵀ * Y = 1)
    (η : LocalConfig lat.src lat.dst bond 0) (s : Fin 2 × Fin 2) :
    ∑ s', (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) s s' * vtx 0 η s' =
      ∑ η', endpointAction lat bond (fun _ ↦ Y) (fun _ ↦ Yᵀ) 0 η η' * vtx 0 η' s := by
  obtain ⟨x, rfl⟩ := (cfgEquiv 0).surjective η
  rw [← (cfgEquiv 0).sum_comp]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, endpointAction_zero, vtx_zero]
  by_cases hs : s = (0, 0)
  · have h := congrFun (congrFun hY x.1) x.2
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at h
    simp only [hs, true_and, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, transpose_apply]
    exact h.symm
  · simp [hs]

/-- The vertex relation at `1`: the labels and the matter transform together. -/
theorem vertex_relation_one (h : G) (η : LocalConfig lat.src lat.dst bond 1)
    (s : Fin 2 × Fin 2) :
    ∑ s', pauliPair h s s' * vtx 1 η s' =
      ∑ η', endpointAction lat bond (fun _ ↦ pauli h) (fun _ ↦ (pauli h)ᵀ) 1 η η' *
        vtx 1 η' s := by
  obtain ⟨x, rfl⟩ := (cfgEquiv 1).surjective η
  rw [← (cfgEquiv 1).sum_comp]
  simp only [vtx_one, endpointAction_one', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, pauliPair_apply]

/-- **The state is gauge invariant** under every gauge transformation. -/
theorem gauge_invariant (k : Fin 2 → G) :
    gaugeOp lat matterRep srcRep dstRep k (gpeps lat bond vtx lnk) = gpeps lat bond vtx lnk := by
  rw [gaugeOp_eq_applyProduct]
  refine applyProduct_gpeps lat bond vtx lnk _ _ (Xh := fun _ ↦ (pauli (k 1))ᵀ)
    (Yh := fun _ ↦ pauli (k 1)) (Xt := fun _ ↦ pauli (k 1)) (Yt := fun _ ↦ (pauli (k 1))ᵀ)
    (fun _ ↦ pauli_mul_transpose _) (fun _ ↦ pauli_mul_transpose _) (fun e τ ↦ ?_)
    (fun v η s ↦ ?_)
  · rw [show srcRep e (k (lat.src e)) * dstRep e (k (lat.dst e)) = pauliPair (k 1) by
      simp [srcRep, dstRep, lat]]
    exact link_relation (k 1) e τ
  · fin_cases v
    · simpa [matterRep] using vertex_relation_zero (pauli (k 1)) (pauli_transpose_mul _) η s
    · simpa [matterRep] using vertex_relation_one (k 1) η s

/-! ### The state is nonzero -/

theorem gpeps_zero : gpeps lat bond vtx lnk (fun _ ↦ (0, 0)) (fun _ ↦ (0, 0)) = 1 := by
  rw [gpeps_eq_network]
  unfold network bondWeight
  rw [Finset.sum_eq_single (fun _ ↦ 0)]
  · simp [lnk, vtx]
  · intro β _ hβ
    obtain ⟨⟨e, b⟩, hp⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ e), zero_mul]
    cases b
    · exact single_apply_of_col_ne _ _ (Ne.symm hp) _
    · exact single_apply_of_row_ne (Ne.symm hp) _ _ _
  · simp

/-- **The state is nonzero.** -/
theorem gpeps_ne_zero : gpeps lat bond vtx lnk ≠ 0 := fun h ↦ by
  simpa [gpeps_zero] using congrFun (congrFun h (fun _ ↦ (0, 0))) (fun _ ↦ (0, 0))

/-! ### Injective regions -/

/-- A region is injective if its blocked tensor, at suitable physical configurations, is the
indicator of the boundary labels. -/
theorem isInjectiveRegion_of_witness {R : Finset (Fin 2 ⊕ Fin 2)}
    (φ : BoundaryConfig lat bond R → RegionPhys pair pair R)
    (h : ∀ γ₀ γ, blocked lat bond vtx lnk R (φ γ₀) γ = if γ = γ₀ then 1 else 0) :
    IsInjectiveRegion lat bond vtx lnk R := by
  rw [isInjectiveRegion_iff]
  intro c hc
  funext γ₀
  simpa [h] using hc (φ γ₀)

/-- A product over a two-element finite set. -/
theorem prod_pair_subtype {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (g : {x // x ∈ ({a, b} : Finset α)} → ℂ) :
    ∏ x, g x = g ⟨a, by simp⟩ * g ⟨b, by simp⟩ := by
  let g' : α → ℂ := fun x ↦ if h : x ∈ ({a, b} : Finset α) then g ⟨x, h⟩ else 1
  calc ∏ x, g x = ∏ x : {x // x ∈ ({a, b} : Finset α)}, g' x.val :=
        Finset.prod_congr rfl fun x _ ↦ by simp only [g', dite_eq_left x.property]
    _ = ∏ x ∈ ({a, b} : Finset α), g' x := Finset.prod_coe_sort _ _
    _ = _ := by rw [Finset.prod_pair hab]; simp [g']

theorem glue_of_isBoundary {R : Finset (Fin 2 ⊕ Fin 2)} (γ : BoundaryConfig lat bond R)
    (ι : InnerConfig lat bond R) (p : Endpoint (Fin 2)) (hp : IsBoundary lat R p) (h) :
    glue γ ι ⟨p, h⟩ = γ ⟨p, hp⟩ := by
  simp only [glue]
  rw [dite_eq_right hp.2]

theorem glue_of_isInner {R : Finset (Fin 2 ⊕ Fin 2)} (γ : BoundaryConfig lat bond R)
    (ι : InnerConfig lat bond R) (p : Endpoint (Fin 2)) (hp : IsInner lat R p) (h) :
    glue γ ι ⟨p, h⟩ = ι ⟨p, hp⟩ := by
  simp only [glue]
  rw [dite_eq_left hp]

/-- The region `{1}` of the target vertex. -/
abbrev nearRegion : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1}

theorem isBoundary_near (e : Fin 2) : IsBoundary lat nearRegion (e, true) := by
  revert e
  decide

theorem isBoundary_near_iff (p : Endpoint (Fin 2)) : IsBoundary lat nearRegion p ↔ p.2 = true := by
  revert p
  decide

theorem boundary_near_ext {γ γ' : BoundaryConfig lat bond nearRegion}
    (h0 : γ ⟨(0, true), isBoundary_near 0⟩ = γ' ⟨(0, true), isBoundary_near 0⟩)
    (h1 : γ ⟨(1, true), isBoundary_near 1⟩ = γ' ⟨(1, true), isBoundary_near 1⟩) : γ = γ' := by
  funext ⟨⟨e, b⟩, hp⟩
  obtain rfl : b = true := (isBoundary_near_iff _).1 hp
  fin_cases e
  exacts [h0, h1]

/-- The region of the target vertex is injective: its blocked tensor is the vertex tensor, which
records the labels on its two legs. -/
theorem isInjectiveRegion_near : IsInjectiveRegion lat bond vtx lnk nearRegion := by
  refine isInjectiveRegion_of_witness (fun γ₀ x ↦ match x with
    | ⟨.inl _, _⟩ => (γ₀ ⟨(0, true), isBoundary_near 0⟩, γ₀ ⟨(1, true), isBoundary_near 1⟩)
    | ⟨.inr _, _⟩ => (0, 0)) fun γ₀ γ ↦ ?_
  rw [blocked_singleton_inl]
  obtain ⟨x, hx⟩ := (cfgEquiv 1).surjective
    (fun q : IncidentEndpoint lat.src lat.dst 1 ↦ γ ⟨q.val, Or.inr (by
      rw [endSite, q.property]; exact Finset.mem_singleton_self _), fun h ↦ by simp [IsInner] at h⟩)
  rw [← hx, vtx_one]
  have h0 := congrFun hx (ept 1 0)
  have h1 := congrFun hx (ept 1 1)
  simp only [cfgEquiv_ept, ept_coe] at h0 h1
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0 h1
  refine if_congr ⟨fun h ↦ boundary_near_ext ?_ ?_, fun h ↦ ?_⟩ rfl rfl
  · exact h0.symm.trans (Prod.ext_iff.1 h).1
  · exact h1.symm.trans (Prod.ext_iff.1 h).2
  · subst h
    exact Prod.ext h0 h1

/-- The far region `{0, f}`: the source vertex with the link `f`, whose target is the
transformed vertex `1`. -/
abbrev farRegion (f : Fin 2) : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr f}

theorem mem_far_src (f : Fin 2) : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ∈ farRegion f :=
  Finset.mem_insert_self _ _

theorem mem_far_link (f : Fin 2) : (Sum.inr f : Fin 2 ⊕ Fin 2) ∈ farRegion f :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The matter configuration at the source vertex in a configuration of the far region. -/
def farMatter {f : Fin 2} (φ : RegionPhys pair pair (farRegion f)) : Fin 2 × Fin 2 :=
  φ ⟨.inl 0, mem_far_src f⟩

/-- The configuration of the link `f` in a configuration of the far region. -/
def farLink {f : Fin 2} (φ : RegionPhys pair pair (farRegion f)) : Fin 2 × Fin 2 :=
  φ ⟨.inr f, mem_far_link f⟩

theorem isInner_far_iff (f : Fin 2) (p : Endpoint (Fin 2)) :
    IsInner lat (farRegion f) p ↔ p = (f, false) := by
  revert f p
  decide

theorem isBoundary_far_iff (f : Fin 2) (p : Endpoint (Fin 2)) :
    IsBoundary lat (farRegion f) p ↔ p = (f, true) ∨ p = (f + 1, false) := by
  revert f p
  decide

theorem isBoundary_far_dst (f : Fin 2) : IsBoundary lat (farRegion f) (f, true) :=
  (isBoundary_far_iff f _).2 (.inl rfl)

theorem isBoundary_far_src (f : Fin 2) : IsBoundary lat (farRegion f) (f + 1, false) :=
  (isBoundary_far_iff f _).2 (.inr rfl)

theorem boundary_far_ext {f : Fin 2} {γ γ' : BoundaryConfig lat bond (farRegion f)}
    (ht : γ ⟨(f, true), isBoundary_far_dst f⟩ = γ' ⟨(f, true), isBoundary_far_dst f⟩)
    (hs : γ ⟨(f + 1, false), isBoundary_far_src f⟩ = γ' ⟨(f + 1, false), isBoundary_far_src f⟩) :
    γ = γ' := by
  funext ⟨p, hp⟩
  rcases (isBoundary_far_iff f p).1 hp with rfl | rfl
  exacts [ht, hs]

theorem touches_far_vertex (f : Fin 2) (q : IncidentEndpoint lat.src lat.dst 0) :
    Touches lat (farRegion f) q.val :=
  Or.inr (by rw [endSite, q.property]; exact mem_far_src f)

theorem touches_far_link (f : Fin 2) (b : Bool) : Touches lat (farRegion f) (f, b) :=
  Or.inl (mem_far_link f)

theorem siteFactor_far_src (f : Fin 2) (φ : RegionPhys pair pair (farRegion f))
    (c : TouchConfig lat bond (farRegion f)) :
    siteFactor lat bond vtx lnk (farRegion f) ⟨.inl 0, mem_far_src f⟩ (φ ⟨.inl 0, mem_far_src f⟩)
      c = vtx 0 (fun q ↦ c ⟨q.val, touches_far_vertex f q⟩) (farMatter φ) := rfl

theorem siteFactor_far_link (f : Fin 2) (φ : RegionPhys pair pair (farRegion f))
    (c : TouchConfig lat bond (farRegion f)) :
    siteFactor lat bond vtx lnk (farRegion f) ⟨.inr f, mem_far_link f⟩
        (φ ⟨.inr f, mem_far_link f⟩) c =
      lnk f (farLink φ) (c ⟨(f, true), touches_far_link f true⟩)
        (c ⟨(f, false), touches_far_link f false⟩) :=
  rfl

theorem vtx_zero_of (f : Fin 2) (η : LocalConfig lat.src lat.dst bond 0) (s : Fin 2 × Fin 2) :
    vtx 0 η s = if s = (0, 0) ∧ η (ept 0 f) = η (ept 0 (f + 1)) then 1 else 0 := by
  obtain ⟨x, rfl⟩ := (cfgEquiv 0).surjective η
  rw [vtx_zero]
  fin_cases f
  exacts [rfl, if_congr (and_congr_right' eq_comm) rfl rfl]

/-- The blocked tensor of the far region: the matter at the source vertex is in `(0, 0)` and the
link `f` is in the state `(i, j)` of its labels at the target vertex and at the other link. -/
theorem blocked_far (f : Fin 2) (φ : RegionPhys pair pair (farRegion f))
    (γ : BoundaryConfig lat bond (farRegion f)) :
    blocked lat bond vtx lnk (farRegion f) φ γ =
      if farMatter φ = (0, 0) ∧ farLink φ =
        (γ ⟨(f, true), isBoundary_far_dst f⟩, γ ⟨(f + 1, false), isBoundary_far_src f⟩)
      then 1 else 0 := by
  set ι := (Labels.singleEquiv (D := bond) (f, false) (isInner_far_iff f)).symm
  set γt := γ ⟨(f, true), isBoundary_far_dst f⟩
  set γs := γ ⟨(f + 1, false), isBoundary_far_src f⟩
  unfold blocked
  rw [← ι.sum_comp]
  have key : ∀ y : Fin 2, ∏ x, siteFactor lat bond vtx lnk (farRegion f) x (φ x)
      (glue γ (ι y)) = if y = γs then (if farMatter φ = (0, 0) ∧
        farLink φ = (γt, γs) then 1 else 0) else 0 := by
    intro y
    rw [prod_pair_subtype (by simp)]
    erw [siteFactor_far_src, siteFactor_far_link]
    rw [vtx_zero_of f]
    rw [glue_of_isInner γ (ι y) (ept 0 f).val ((isInner_far_iff f _).2 rfl),
      glue_of_isBoundary γ (ι y) (ept 0 (f + 1)).val
        (isBoundary_far_src f : IsBoundary lat (farRegion f) (ept 0 (f + 1)).val),
      glue_of_isBoundary γ (ι y) (f, true) (isBoundary_far_dst f),
      glue_of_isInner γ (ι y) (f, false) ((isInner_far_iff f _).2 rfl)]
    change (if _ ∧ y = γs then (1 : ℂ) else 0) * single _ _ 1 γt y = _
    simp only [single, of_apply]
    by_cases hy : y = γs
    · subst hy
      have e1 : ((farLink φ).1 = γt ∧ (farLink φ).2 = γs) ↔ farLink φ = (γt, γs) := by
        rw [Prod.ext_iff]
      simp only [e1]
      by_cases h0 : farMatter φ = (0, 0) <;> by_cases h1 : farLink φ = (γt, γs) <;>
        simp [h0, h1]
    · simp [hy]
  rw [Fintype.sum_congr _ _ key, Finset.sum_ite_eq']
  simp

/-- The far region is injective, although the source vertex alone is not: the link `f` carries
the labels of the region to the physical level. -/
theorem isInjectiveRegion_far (f : Fin 2) : IsInjectiveRegion lat bond vtx lnk (farRegion f) := by
  refine isInjectiveRegion_of_witness (fun γ₀ x ↦ match x with
    | ⟨.inl _, _⟩ => (0, 0)
    | ⟨.inr _, _⟩ => (γ₀ ⟨(f, true), isBoundary_far_dst f⟩,
        γ₀ ⟨(f + 1, false), isBoundary_far_src f⟩)) fun γ₀ γ ↦ ?_
  rw [blocked_far]
  refine if_congr ⟨fun h ↦ boundary_far_ext ?_ ?_, fun h ↦ ?_⟩ rfl rfl
  · exact ((Prod.ext_iff.1 h.2).1).symm
  · exact ((Prod.ext_iff.1 h.2).2).symm
  · subst h
    exact ⟨rfl, rfl⟩

/-! ### The link tensors are injective -/

/-- The link tensors are left injective. -/
theorem lnk_isLeftInjective (e : Fin 2) : IsLeftInjective (lnk e) := by
  intro v hv
  funext j
  simpa [lnk, single_mulVec] using congrFun (hv (0, j)) 0

/-- The link tensors are right injective. -/
theorem lnk_isRightInjective (e : Fin 2) : IsRightInjective (lnk e) := by
  intro v hv
  funext i
  simpa [lnk, vecMul, dotProduct, single] using congrFun (hv (i, 0)) 0

/-! ### Failure of `thm:1` and of `eq:13` -/

/-- The element `(1, 0)`, acting by `X`. -/
abbrev gX : G := .ofAdd (1, 0)

/-- The element `(0, 1)`, acting by `Z`. -/
abbrev gZ : G := .ofAdd (0, 1)

theorem pauli_gX (a b : Fin 2) : pauli gX a b = if a = b + 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli, pauliZ]

theorem pauli_gZ (a b : Fin 2) : pauli gZ a b = if a = b then (if a = 1 then -1 else 1) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli, pauliZ]

/-- **`thm:1` fails at every link of `lat`.** The transformation `X ⊗ X` of a link at its target
does not move to its virtual leg at the target. -/
theorem not_exists_mul_lnk (e : Fin 2) :
    ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℂ, ∀ t, ∑ t', dstRep e gX t t' • lnk e t' = W * lnk e t := by
  rintro ⟨W, hW⟩
  have h := congrFun (congrFun (hW (0, 0)) 1) 1
  rw [dstRep, link_relation] at h
  have h1 : ((pauli gX)ᵀ * single 0 0 (1 : ℂ) * pauli gX : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
    rw [transpose_mul_single_mul, pauli_gX]
    simp
  have h2 : (W * single 0 0 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    simp [Matrix.mul_apply, single]
  exact one_ne_zero (h1.symm.trans (h.trans h2))

/-- The vertex relation at the vertex `1`, read on the labels. -/
theorem pauli_mul_pauli_of_vertexRelation (ρt ρo : (e : Fin 2) → G →* Matrix (bond e) (bond e) ℂ)
    (h : ∀ g η s, ∑ s', matterRep 1 g s s' * vtx 1 η s' =
      ∑ η', gaugeAction lat bond (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g 1 η η' * vtx 1 η' s)
    (g : G) (a b c d : Fin 2) : pauli g a c * pauli g b d = ρt 0 g a c * ρt 1 g b d := by
  have h' := h g (cfgEquiv 1 (c, d)) (a, b)
  rw [← (cfgEquiv 1).sum_comp] at h'
  simp only [gaugeAction, endpointAction_one', vtx_one, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  simpa [matterRep, pauliPair_apply] using h'

/-- **`eq:13` fails at the vertex `1` for every choice of representations.** The matter
transforms by `σ(g) ⊗ σ(g)`, a product of the projective representation `σ(a, b) = X^a Z^b` with
itself, and no pair of linear representations of the Klein four-group has this product: the
factors at `(1, 0)` and `(0, 1)` would be multiples of `X` and of `Z`, which anticommute. -/
theorem not_exists_vertexRelation :
    ¬ ∃ ρt ρo : (e : Fin 2) → G →* Matrix (bond e) (bond e) ℂ, ∀ g η s,
      ∑ s', matterRep 1 g s s' * vtx 1 η s' =
        ∑ η', gaugeAction lat bond (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g 1 η η' *
          vtx 1 η' s := by
  rintro ⟨ρt, ρo, h⟩
  have H := pauli_mul_pauli_of_vertexRelation ρt ρo h
  have e1 := H gX 0 0 1 1
  have e2 := H gX 0 0 0 1
  have e4 := H gZ 0 0 0 0
  have e5 := H gZ 0 0 1 0
  have e6 := H gZ 1 0 1 0
  simp only [pauli_gX, pauli_gZ] at e1 e2 e4 e5 e6
  norm_num at e1 e2 e4 e5 e6
  have hB : ρt 1 gX 0 1 ≠ 0 := fun h0 ↦ by simp [h0] at e1
  have hD : ρt 1 gZ 0 0 ≠ 0 := fun h0 ↦ by simp [h0] at e4
  have hA00 := e2.resolve_right hB
  have hC01 := e5.resolve_right hD
  have hc : ρt 0 gX * ρt 0 gZ = ρt 0 gZ * ρt 0 gX := by
    rw [← (ρt 0).map_mul, ← (ρt 0).map_mul, mul_comm gX gZ]
  have comm := congrFun (congrFun hc 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at comm
  have : (-2 : ℂ) = 0 := by
    linear_combination (ρt 1 gX 0 1 * ρt 1 gZ 0 0) * comm
      - (ρt 0 gZ 0 1 * ρt 1 gX 0 1 * ρt 1 gZ 0 0) * hA00
      + (ρt 0 gX 1 1 * ρt 1 gX 0 1 * ρt 1 gZ 0 0) * hC01 + e6
      + (ρt 0 gZ 1 1 * ρt 1 gZ 0 0) * e1 - e4 - (ρt 0 gZ 0 0 * ρt 1 gZ 0 0) * e1
  norm_num at this

/-! ### The source statements are false, for every orientation of the two links -/

section Orientation

variable {Λ : Lattice (Fin 2) (Fin 2)}

/-- The isomorphism onto `lat` of a lattice with two vertices and two links that are not loops:
it carries `v₀` to the vertex `1`, the target of both links of `lat`, and reverses the links
that leave `v₀`. -/
def toLat (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (v₀ : Fin 2) : Λ.Iso lat where
  vertex := Equiv.swap v₀ 1
  link := Equiv.refl _
  rev e := decide (Λ.src e = v₀)
  src_link e := by
    change (0 : Fin 2) = _
    have h := hΛ e
    generalize Λ.src e = a, Λ.dst e = b at h ⊢
    revert a b v₀
    decide
  dst_link e := by
    change (1 : Fin 2) = _
    have h := hΛ e
    generalize Λ.src e = a, Λ.dst e = b at h ⊢
    revert a b v₀
    decide

variable (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (v₀ : Fin 2)

theorem inl_mem_pull_near : Sum.inl v₀ ∈ (toLat hΛ v₀).pullRegion nearRegion := by
  rw [Lattice.Iso.mem_pullRegion]
  simp [Lattice.Iso.siteEquiv, toLat]

theorem inl_mem_pull_far (f : Fin 2) (v : Fin 2) (hv : v ≠ v₀) :
    Sum.inl v ∈ (toLat hΛ v₀).pullRegion (farRegion f) := by
  rw [Lattice.Iso.mem_pullRegion]
  change Sum.inl (Equiv.swap v₀ 1 v) ∈ farRegion f
  revert v₀ v f
  decide

theorem inr_notMem_pull_near (e : Fin 2) :
    Sum.inr e ∉ (toLat hΛ v₀).pullRegion nearRegion := by
  rw [Lattice.Iso.mem_pullRegion]
  simp [Lattice.Iso.siteEquiv]

theorem inr_notMem_pull_far (e : Fin 2) :
    Sum.inr e ∉ (toLat hΛ v₀).pullRegion (farRegion (e + 1)) := by
  rw [Lattice.Iso.mem_pullRegion]
  change Sum.inr e ∉ farRegion (e + 1)
  revert e
  decide

theorem disjoint_pull (f : Fin 2) :
    Disjoint ((toLat hΛ v₀).pullRegion nearRegion)
      ((toLat hΛ v₀).pullRegion (farRegion f)) := by
  rw [Lattice.Iso.pullRegion, Lattice.Iso.pullRegion, Finset.disjoint_map]
  revert f
  decide

theorem gauge_invariant_pull (k : Fin 2 → G) :
    gaugeOp Λ (fun v ↦ matterRep ((toLat hΛ v₀).vertex v)) ((toLat hΛ v₀).pullSrcRep srcRep dstRep)
        ((toLat hΛ v₀).pullDstRep srcRep dstRep) k
        (gpeps Λ bond ((toLat hΛ v₀).pullVertexTensor vtx) ((toLat hΛ v₀).pullLinkTensor lnk)) =
      gpeps Λ bond ((toLat hΛ v₀).pullVertexTensor vtx) ((toLat hΛ v₀).pullLinkTensor lnk) :=
  (toLat hΛ v₀).gaugeOp_pull_of_forall vtx lnk matterRep srcRep dstRep
    (fun _ _ _ _ ↦ by simp [srcRep]) gauge_invariant k

include hΛ in
/-- **`thm:1` is false when the far region contains a link at the transformed end**, for every
orientation of the two links between the two vertices, every link `e₀` and either end `v₀` of
it. The statements of `LGT.PEPS.exists_mul_linkTensor_of_gaugeOp_eq_of_lri` (`v₀` the target of
`e₀`) and `LGT.PEPS.exists_linkTensor_mul_of_gaugeOp_eq_of_lri` (`v₀` the source) without their
hypothesis that the far region contains no link at `v₀` fail: the near region is `{v₀}`, the far
region consists of the other vertex and the other link, every hypothesis of `def:inj-nbhd`
holds, the link tensors are injective (hence left and right injective), and the state is nonzero
and gauge invariant. Source: arXiv:2410.18947, `thm:1` (lines 853–870), the relations at both
ends, with `def:inj-nbhd` (lines 836–852) and the left and right injective links of lines
945–950. -/
theorem not_forall_exists_linkTensor (e₀ : Fin 2) :
    ¬ ∀ (A : (v : Fin 2) → LocalConfig Λ.src Λ.dst bond v → pair v → ℂ)
      (B : (e : Fin 2) → pair e → Matrix (bond e) (bond e) ℂ)
      (Q : (v : Fin 2) → G →* Matrix (pair v) (pair v) ℂ)
      (Lk Rk : (e : Fin 2) → G →* Matrix (pair e) (pair e) ℂ)
      (Rn Rf : Finset (Fin 2 ⊕ Fin 2)),
      Disjoint Rn Rf → Sum.inr e₀ ∉ Rn → Sum.inr e₀ ∉ Rf →
      Sum.inl v₀ ∈ Rn → (∀ v ≠ v₀, Sum.inl v ∈ Rf) →
      (∀ e, IsLeftInjective (B e) ∧ IsRightInjective (B e)) →
      IsInjectiveRegion Λ bond A B Rn → IsInjectiveRegion Λ bond A B Rf →
      gpeps Λ bond A B ≠ 0 → ∀ g : G,
      gaugeOp Λ Q Lk Rk (Pi.mulSingle v₀ g) (gpeps Λ bond A B) = gpeps Λ bond A B →
      (Λ.dst e₀ = v₀ →
        ∃ W : Matrix (bond e₀) (bond e₀) ℂ, ∀ t, ∑ t', Rk e₀ g t t' • B e₀ t' = W * B e₀ t) ∧
      (Λ.src e₀ = v₀ →
        ∃ W : Matrix (bond e₀) (bond e₀) ℂ, ∀ t, ∑ t', Lk e₀ g t t' • B e₀ t' = B e₀ t * W) := by
  intro h
  set Φ := toLat hΛ v₀ with hΦ
  obtain ⟨ht, hs⟩ := h (Φ.pullVertexTensor vtx) (Φ.pullLinkTensor lnk)
    (fun v ↦ matterRep (Φ.vertex v)) (Φ.pullSrcRep srcRep dstRep) (Φ.pullDstRep srcRep dstRep)
    (Φ.pullRegion nearRegion) (Φ.pullRegion (farRegion (e₀ + 1))) (disjoint_pull hΛ v₀ _)
    (inr_notMem_pull_near hΛ v₀ _) (inr_notMem_pull_far hΛ v₀ _) (inl_mem_pull_near hΛ v₀)
    (inl_mem_pull_far hΛ v₀ _)
    (fun e ↦ Φ.isLeftInjective_pullLinkTensor ⟨lnk_isLeftInjective e, lnk_isRightInjective e⟩)
    (Φ.isInjectiveRegion_pull isInjectiveRegion_near)
    (Φ.isInjectiveRegion_pull (isInjectiveRegion_far _))
    ((Φ.gpeps_pull_ne_zero_iff vtx lnk).2 gpeps_ne_zero) gX (gauge_invariant_pull hΛ v₀ _)
  apply not_exists_mul_lnk e₀
  by_cases hv : Λ.src e₀ = v₀
  · exact (Φ.exists_linkTensor_mul_pull_iff srcRep dstRep lnk (e := e₀)
      (by simpa [hΦ, toLat] using hv) gX).1 (hs hv)
  · have hd : Λ.dst e₀ = v₀ := by
      have := hΛ e₀
      omega
    have hr : Φ.rev e₀ = false := by simpa [hΦ, toLat] using hv
    have ht := ht hd
    simp only [Lattice.Iso.pullDstRep, Lattice.Iso.pullLinkTensor, hr, Bool.false_eq_true,
      ↓reduceIte] at ht
    exact ht

include hΛ in
/-- **`thm:2` is false when the far regions contain links at the vertex**, for every orientation
of the two links and either vertex `v₀`: both links may enter `v₀`, both may leave it, or one of
each. The vertex relation `eq:13` of `LGT.PEPS.exists_gaugeAction_vertexTensor_of_gaugeOp_eq`,
without its hypotheses that the far regions contain no link at `v₀`, fails for every choice of
representations on the virtual legs: the far region of each link is the other vertex with the
other link, and all the other hypotheses hold. Source: arXiv:2410.18947, `thm:2` (lines
955–971), `eq:13`, with `def:inj-nbhd` (lines 836–852). -/
theorem not_forall_exists_gaugeAction :
    ¬ ∀ (A : (v : Fin 2) → LocalConfig Λ.src Λ.dst bond v → pair v → ℂ)
      (B : (e : Fin 2) → pair e → Matrix (bond e) (bond e) ℂ)
      (Q : (v : Fin 2) → G →* Matrix (pair v) (pair v) ℂ)
      (Lk Rk : (e : Fin 2) → G →* Matrix (pair e) (pair e) ℂ)
      (Rn Rf : Fin 2 → Finset (Fin 2 ⊕ Fin 2)),
      (∀ e, Disjoint (Rn e) (Rf e)) → (∀ e, Sum.inr e ∉ Rn e) → (∀ e, Sum.inr e ∉ Rf e) →
      (∀ e, Sum.inl v₀ ∈ Rn e) → (∀ e, ∀ v ≠ v₀, Sum.inl v ∈ Rf e) →
      (∀ e, IsInjectiveRegion Λ bond A B (Rn e)) → (∀ e, IsInjectiveRegion Λ bond A B (Rf e)) →
      (∀ e, IsLeftInjective (B e) ∧ IsRightInjective (B e)) →
      gpeps Λ bond A B ≠ 0 →
      (∀ g : G, gaugeOp Λ Q Lk Rk (Pi.mulSingle v₀ g) (gpeps Λ bond A B) = gpeps Λ bond A B) →
      ∃ ρt ρo : (e : Fin 2) → G →* Matrix (bond e) (bond e) ℂ, ∀ g η s,
        ∑ s', Q v₀ g s s' * A v₀ η s' =
          ∑ η', gaugeAction Λ bond (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v₀ η η' *
            A v₀ η' s := by
  intro h
  set Φ := toLat hΛ v₀ with hΦ
  have h' := (Φ.exists_gaugeAction_pull_iff vtx v₀ (matterRep (Φ.vertex v₀))).1
    (h (Φ.pullVertexTensor vtx) (Φ.pullLinkTensor lnk)
      (fun v ↦ matterRep (Φ.vertex v)) (Φ.pullSrcRep srcRep dstRep) (Φ.pullDstRep srcRep dstRep)
      (fun _ ↦ Φ.pullRegion nearRegion) (fun e ↦ Φ.pullRegion (farRegion (e + 1)))
      (fun _ ↦ disjoint_pull hΛ v₀ _) (inr_notMem_pull_near hΛ v₀) (inr_notMem_pull_far hΛ v₀)
      (fun _ ↦ inl_mem_pull_near hΛ v₀) (fun _ ↦ inl_mem_pull_far hΛ v₀ _)
      (fun _ ↦ Φ.isInjectiveRegion_pull isInjectiveRegion_near)
      (fun _ ↦ Φ.isInjectiveRegion_pull (isInjectiveRegion_far _))
      (fun e ↦ Φ.isLeftInjective_pullLinkTensor ⟨lnk_isLeftInjective e, lnk_isRightInjective e⟩)
      ((Φ.gpeps_pull_ne_zero_iff vtx lnk).2 gpeps_ne_zero) (fun _ ↦ gauge_invariant_pull hΛ v₀ _))
  rw [show Φ.vertex v₀ = 1 by simp [hΦ, toLat]] at h'
  exact not_exists_vertexRelation h'

end Orientation

end FarRegion

end PEPS

end LGT
