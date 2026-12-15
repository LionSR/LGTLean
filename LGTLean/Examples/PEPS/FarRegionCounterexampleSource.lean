/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.FarRegionCounterexample

/-!
# `thm:1` at the source of a link fails when the far region contains links at the source

Theorem `thm:1` of Blanik, Garre-Rubio, Molnár, Pérez-García, Zohar and Cirac
(arXiv:2410.18947, lines 853–870) has a second half: if a link `e₀` has invertible
neighbourhoods (`def:inj-nbhd`, lines 836–852) and the state is invariant under the gauge
transformation at the source of `e₀`, then that transformation of `e₀` moves onto the virtual
leg of `e₀` at the source, `R_e(g) B_e = B_e V_{e^o}(g)`. The proof (lines 872–876) removes
from the far region `Rt`, the injective region around the target, every link at the source
"without loss of generality". This file is the mirror image of
`LGTLean.Examples.PEPS.FarRegionCounterexample`: with such a link in `Rt` the source half of
`thm:1`, and `eq:13` of `thm:2` (lines 955–971) at a vertex whose links all leave it, are
false, for injective (hence left and right injective, `def:lri`, lines 201–229) link tensors as
in the proof (lines 945–950).

## The example

The lattice, the virtual and physical spaces, the link tensors `B(i, j) = |i⟩⟨j|` and the group
`ℤ₂ × ℤ₂` with `σ(a, b) = X^a Z^b` are those of `LGT.PEPS.FarRegion`: two vertices `0` and `1`
joined by two links `0` and `1` from `0` to `1`. The roles of the vertices are exchanged.

* The vertex tensor at `0` records its two labels on the matter, `A_0(η, s) = [s = η]`.
* The vertex tensor at `1` puts the matter in `(0, 0)` and asks the two labels to be equal.
* The matter at `0` and each link at its source transform by `σ(g) ⊗ σ(g)`; nothing transforms
  at the vertex `1`.

This is the example of `LGT.PEPS.FarRegion` with both links reversed, the vertices renamed, and
the link tensors transposed (the transpose of `|i⟩⟨j|` is `|j⟩⟨i|`, the tensor here after the
physical labels of the links are swapped). The state
`Ψ(s₀, s₁, k₀, k₁) = [s₁ = (0, 0)] [s₀ = (k₀.2, k₁.2)] [k₀.1 = k₁.1]` is nonzero and gauge
invariant. The link `0` has invertible neighbourhoods `Ro = {0}` and `Rt = {1, link 1}`, and the
far region `Rt` contains the link `1` at the source of the link `0`. The transformation `X ⊗ X`
of the link `0` at its source acts as `X |0⟩⟨0| X = |1⟩⟨1|`, which is not `|0⟩⟨0| W` for any
`W`; at the vertex `0` the matter transforms by `σ ⊗ σ`, and `eq:13` fails as at the target.

## Deviations from the source

**Corrected (false-source, far region):** the source claims `thm:1` and `thm:2` for every
invertible neighbourhood (lines 836–876 and 955–971). The corrected statements are
`LGT.PEPS.exists_linkTensor_mul_of_gaugeOp_eq_of_lri` and
`LGT.PEPS.exists_gaugeAction_vertexTensor_of_gaugeOp_eq`, which assume that the far regions contain
no link at the transformed end. See `docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`.

## Main results

* `LGT.PEPS.FarRegion.Source.gauge_invariant`, `LGT.PEPS.FarRegion.Source.gpeps_ne_zero` — the
  state is nonzero and gauge invariant.
* `LGT.PEPS.FarRegion.Source.isInjectiveRegion_near`,
  `LGT.PEPS.FarRegion.Source.isInjectiveRegion_far` — the invertible neighbourhoods.
* `LGT.PEPS.FarRegion.Source.not_forall_exists_linkTensor_mul` — `thm:1` at the source of a link
  without the far-region hypothesis is false.
* `LGT.PEPS.FarRegion.Source.not_forall_exists_gaugeAction` — `eq:13` of `thm:2` at a vertex
  whose links leave it is false without the far-region hypothesis.
-/

open TNLean.Network.DependentBondNetwork Matrix

namespace LGT

namespace PEPS

namespace FarRegion

namespace Source

/-! ### The tensors and the representations -/

/-- The vertex tensors of the mirror example (arXiv:2410.18947, `thm:1`, lines 853–870). At `1`,
the two legs carry equal labels and the matter is in `(0, 0)`; at `0`, the matter records the two
labels. -/
def vtx (v : Fin 2) (η : LocalConfig lat.src lat.dst bond v) (s : pair v) : ℂ :=
  if v = 1 then (if s = (0, 0) ∧ ∀ p q, η p = η q then 1 else 0)
  else if ∀ p, η p = (if p.1.1 = 0 then s.1 else s.2) then 1 else 0

/-- The matter transforms at the vertex `0` only, by `σ(g) ⊗ σ(g)` (the operators `U_v` of
arXiv:2410.18947, lines 325–333). -/
def matterRep (v : Fin 2) : G →* Matrix (pair v) (pair v) ℂ := if v = 0 then pauliPair else 1

/-- The transformation of a link at its source is `σ(g) ⊗ σ(g)` (the paper's `R_e`,
arXiv:2410.18947, lines 325–333). -/
def srcRep (e : Fin 2) : G →* Matrix (pair e) (pair e) ℂ := pauliPair

/-- The transformation of a link at its target is trivial (the paper's `L_e`, arXiv:2410.18947,
lines 325–333). -/
def dstRep (e : Fin 2) : G →* Matrix (pair e) (pair e) ℂ := 1

/-- The vertex tensor at `0` on a configuration of its two labels (arXiv:2410.18947, `thm:1`). -/
theorem vtx_zero (x s : Fin 2 × Fin 2) :
    vtx 0 (cfgEquiv 0 x) s = if x = s then 1 else 0 := by
  rw [vtx, ite_eq_right (by decide)]
  refine if_congr ⟨fun h ↦ ?_, fun h p ↦ ?_⟩ rfl rfl
  · exact Prod.ext (by simpa [cfgEquiv_ept] using h (ept 0 0))
      (by simpa [cfgEquiv_ept] using h (ept 0 1))
  · subst h
    rfl

/-- The vertex tensor at `1` on a configuration of its two labels (arXiv:2410.18947, `thm:1`). -/
theorem vtx_one (x s : Fin 2 × Fin 2) :
    vtx 1 (cfgEquiv 1 x) s = if s = (0, 0) ∧ x.1 = x.2 then 1 else 0 := by
  rw [vtx, ite_eq_left rfl]
  refine if_congr (and_congr_right' ⟨fun h ↦ ?_, fun h p q ↦ ?_⟩) rfl rfl
  · simpa [cfgEquiv_ept] using h (ept 1 0) (ept 1 1)
  · rw [← ept_fst p, ← ept_fst q, cfgEquiv_ept, cfgEquiv_ept]
    split_ifs <;> simp [h]

/-! ### Gauge invariance -/

/-- The vertex relation at `0`: the labels and the matter transform together
(arXiv:2410.18947, `eq:13`, lines 447–486). -/
theorem vertex_relation_zero (h : G) (η : LocalConfig lat.src lat.dst bond 0)
    (s : Fin 2 × Fin 2) :
    ∑ s', pauliPair h s s' * vtx 0 η s' =
      ∑ η', endpointAction lat bond (fun _ ↦ pauli h) (fun _ ↦ (pauli h)ᵀ) 0 η η' *
        vtx 0 η' s := by
  obtain ⟨x, rfl⟩ := (cfgEquiv 0).surjective η
  rw [← (cfgEquiv 0).sum_comp]
  simp only [vtx_zero, endpointAction_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, pauliPair_apply, transpose_apply]

/-- The vertex tensor at `1` is invariant under `Y ⊗ Y` on its labels for orthogonal `Y`
(arXiv:2410.18947, `eq:13`, lines 447–486). -/
theorem vertex_relation_one (Y : Matrix (Fin 2) (Fin 2) ℂ) (hY : Yᵀ * Y = 1)
    (η : LocalConfig lat.src lat.dst bond 1) (s : Fin 2 × Fin 2) :
    ∑ s', (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) s s' * vtx 1 η s' =
      ∑ η', endpointAction lat bond (fun _ ↦ Y) (fun _ ↦ Yᵀ) 1 η η' * vtx 1 η' s := by
  obtain ⟨x, rfl⟩ := (cfgEquiv 1).surjective η
  rw [← (cfgEquiv 1).sum_comp]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, endpointAction_one', vtx_one]
  by_cases hs : s = (0, 0)
  · have h := congrFun (congrFun hY x.1) x.2
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at h
    simp only [hs, true_and, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact h.symm
  · simp [hs]

/-- **The state is gauge invariant** under every gauge transformation (arXiv:2410.18947,
`thm:1`, lines 853–870, whose hypothesis is invariance at one vertex). -/
theorem gauge_invariant (k : Fin 2 → G) :
    gaugeOp lat matterRep srcRep dstRep k (gpeps lat bond vtx lnk) = gpeps lat bond vtx lnk := by
  refine applyProduct_gpeps lat bond vtx lnk _ _ (Xh := fun _ ↦ (pauli (k 0))ᵀ)
    (Yh := fun _ ↦ pauli (k 0)) (Xt := fun _ ↦ pauli (k 0)) (Yt := fun _ ↦ (pauli (k 0))ᵀ)
    (fun _ ↦ pauli_mul_transpose _) (fun _ ↦ pauli_mul_transpose _) (fun e τ ↦ ?_)
    (fun v η s ↦ ?_)
  · rw [show srcRep e (k (lat.src e)) * dstRep e (k (lat.dst e)) = pauliPair (k 0) by
      simp [srcRep, dstRep, lat]]
    exact link_relation (k 0) e τ
  · fin_cases v
    · simpa [matterRep] using vertex_relation_zero (k 0) η s
    · simpa [matterRep] using vertex_relation_one (pauli (k 0)) (pauli_transpose_mul _) η s

/-! ### The state is nonzero -/

/-- The coefficient of the state at the zero configuration is `1` (arXiv:2410.18947, `thm:1`). -/
theorem gpeps_zero : gpeps lat bond vtx lnk (fun _ ↦ (0, 0)) (fun _ ↦ (0, 0)) = 1 := by
  unfold gpeps network bondWeight
  rw [Finset.sum_eq_single (fun _ ↦ 0)]
  · simp [lnk, vtx]
  · intro β _ hβ
    obtain ⟨⟨e, b⟩, hp⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ e), zero_mul]
    cases b
    · exact single_apply_of_col_ne _ _ (Ne.symm hp) _
    · exact single_apply_of_row_ne (Ne.symm hp) _ _ _
  · simp

/-- **The state is nonzero** (the nonzero state of arXiv:2410.18947, `thm:1`; see
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`). -/
theorem gpeps_ne_zero : gpeps lat bond vtx lnk ≠ 0 := fun h ↦ by
  simpa [gpeps_zero] using congrFun (congrFun h (fun _ ↦ (0, 0))) (fun _ ↦ (0, 0))

/-! ### Injective regions -/

/-- A region is injective (arXiv:2410.18947, `def:inj-nbhd`, lines 836–852) if its blocked
tensor, at suitable physical configurations, is the indicator of the boundary labels. -/
theorem isInjectiveRegion_of_witness {R : Finset (Fin 2 ⊕ Fin 2)}
    (φ : BoundaryConfig lat bond R → RegionPhys pair pair R)
    (h : ∀ γ₀ γ, blocked lat bond vtx lnk R (φ γ₀) γ = if γ = γ₀ then 1 else 0) :
    IsInjectiveRegion lat bond vtx lnk R := by
  rw [isInjectiveRegion_iff]
  intro c hc
  funext γ₀
  simpa [h] using hc (φ γ₀)

/-- The region `{0}` of the source vertex, the near region of `def:inj-nbhd`
(arXiv:2410.18947, lines 836–852). -/
abbrev nearRegion : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0}

/-- Both ends at the source vertex lie on the boundary of the near region (arXiv:2410.18947,
`def:inj-nbhd`). -/
theorem isBoundary_near (e : Fin 2) : IsBoundary lat nearRegion (e, false) := by
  revert e
  decide

/-- The boundary of the near region consists of the ends at the source vertex
(arXiv:2410.18947, `def:inj-nbhd`). -/
theorem isBoundary_near_iff (p : Endpoint (Fin 2)) :
    IsBoundary lat nearRegion p ↔ p.2 = false := by
  revert p
  decide

/-- A boundary configuration of the near region is determined by its two labels
(arXiv:2410.18947, `def:inj-nbhd`). -/
theorem boundary_near_ext {γ γ' : BoundaryConfig lat bond nearRegion}
    (h0 : γ ⟨(0, false), isBoundary_near 0⟩ = γ' ⟨(0, false), isBoundary_near 0⟩)
    (h1 : γ ⟨(1, false), isBoundary_near 1⟩ = γ' ⟨(1, false), isBoundary_near 1⟩) :
    γ = γ' := by
  funext ⟨⟨e, b⟩, hp⟩
  obtain rfl : b = false := (isBoundary_near_iff _).1 hp
  fin_cases e
  exacts [h0, h1]

/-- The region of the source vertex is injective (arXiv:2410.18947, `def:inj-nbhd`, lines
836–852): its blocked tensor is the vertex tensor, which records the labels on its two legs. -/
theorem isInjectiveRegion_near : IsInjectiveRegion lat bond vtx lnk nearRegion := by
  refine isInjectiveRegion_of_witness (fun γ₀ x ↦ match x with
    | ⟨.inl _, _⟩ => (γ₀ ⟨(0, false), isBoundary_near 0⟩, γ₀ ⟨(1, false), isBoundary_near 1⟩)
    | ⟨.inr _, _⟩ => (0, 0)) fun γ₀ γ ↦ ?_
  rw [blocked_singleton_inl]
  obtain ⟨x, hx⟩ := (cfgEquiv 0).surjective
    (fun q : IncidentEndpoint lat.src lat.dst 0 ↦ γ ⟨q.1, Or.inr (by
      rw [endSite, q.2]; exact Finset.mem_singleton_self _), fun h ↦ by simp [IsInner] at h⟩)
  rw [← hx, vtx_zero]
  have h0 := congrFun hx (ept 0 0)
  have h1 := congrFun hx (ept 0 1)
  simp only [cfgEquiv_ept, ept_coe] at h0 h1
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0 h1
  refine if_congr ⟨fun h ↦ boundary_near_ext ?_ ?_, fun h ↦ ?_⟩ rfl rfl
  · exact h0.symm.trans (Prod.ext_iff.1 h).1
  · exact h1.symm.trans (Prod.ext_iff.1 h).2
  · subst h
    exact Prod.ext h0 h1

/-- The far region `{1, f}` of `def:inj-nbhd` (arXiv:2410.18947, lines 836–852): the target
vertex with the link `f`, whose source is the transformed vertex `0`. -/
abbrev farRegion (f : Fin 2) : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1, Sum.inr f}

/-- The target vertex lies in the far region (arXiv:2410.18947, `def:inj-nbhd`). -/
theorem mem_far_dst (f : Fin 2) : (Sum.inl 1 : Fin 2 ⊕ Fin 2) ∈ farRegion f :=
  Finset.mem_insert_self _ _

/-- The link `f` lies in the far region (arXiv:2410.18947, `def:inj-nbhd`). -/
theorem mem_far_link (f : Fin 2) : (Sum.inr f : Fin 2 ⊕ Fin 2) ∈ farRegion f :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The matter configuration at the target vertex in a configuration of the far region
(arXiv:2410.18947, `def:inj-nbhd`). -/
def farMatter {f : Fin 2} (φ : RegionPhys pair pair (farRegion f)) : Fin 2 × Fin 2 :=
  φ ⟨.inl 1, mem_far_dst f⟩

/-- The configuration of the link `f` in a configuration of the far region
(arXiv:2410.18947, `def:inj-nbhd`). -/
def farLink {f : Fin 2} (φ : RegionPhys pair pair (farRegion f)) : Fin 2 × Fin 2 :=
  φ ⟨.inr f, mem_far_link f⟩

/-- The only inner end of the far region is that of the link `f` at the target vertex
(arXiv:2410.18947, `def:inj-nbhd`). -/
theorem isInner_far_iff (f : Fin 2) (p : Endpoint (Fin 2)) :
    IsInner lat (farRegion f) p ↔ p = (f, true) := by
  revert f p
  decide

/-- The boundary of the far region: the end of `f` at the source and the end of the other link
at the target (arXiv:2410.18947, `def:inj-nbhd`). -/
theorem isBoundary_far_iff (f : Fin 2) (p : Endpoint (Fin 2)) :
    IsBoundary lat (farRegion f) p ↔ p = (f, false) ∨ p = (f + 1, true) := by
  revert f p
  decide

/-- The end of `f` at the source lies on the boundary of the far region (arXiv:2410.18947,
`def:inj-nbhd`). -/
theorem isBoundary_far_src (f : Fin 2) : IsBoundary lat (farRegion f) (f, false) :=
  (isBoundary_far_iff f _).2 (.inl rfl)

/-- The end of the other link at the target lies on the boundary of the far region
(arXiv:2410.18947, `def:inj-nbhd`). -/
theorem isBoundary_far_dst (f : Fin 2) : IsBoundary lat (farRegion f) (f + 1, true) :=
  (isBoundary_far_iff f _).2 (.inr rfl)

/-- A boundary configuration of the far region is determined by its two labels
(arXiv:2410.18947, `def:inj-nbhd`). -/
theorem boundary_far_ext {f : Fin 2} {γ γ' : BoundaryConfig lat bond (farRegion f)}
    (hs : γ ⟨(f, false), isBoundary_far_src f⟩ = γ' ⟨(f, false), isBoundary_far_src f⟩)
    (ht : γ ⟨(f + 1, true), isBoundary_far_dst f⟩ = γ' ⟨(f + 1, true), isBoundary_far_dst f⟩) :
    γ = γ' := by
  funext ⟨p, hp⟩
  rcases (isBoundary_far_iff f p).1 hp with rfl | rfl
  exacts [hs, ht]

/-- Every end at the target vertex touches the far region (arXiv:2410.18947, `def:inj-nbhd`). -/
theorem touches_far_vertex (f : Fin 2) (q : IncidentEndpoint lat.src lat.dst 1) :
    Touches lat (farRegion f) q.1 :=
  Or.inr (by rw [endSite, q.2]; exact mem_far_dst f)

/-- Both ends of the link `f` touch the far region (arXiv:2410.18947, `def:inj-nbhd`). -/
theorem touches_far_link (f : Fin 2) (b : Bool) : Touches lat (farRegion f) (f, b) :=
  Or.inl (mem_far_link f)

/-- The factor of the target vertex in the blocked tensor of the far region (arXiv:2410.18947,
`def:inj-nbhd`). -/
theorem siteFactor_far_dst (f : Fin 2) (φ : RegionPhys pair pair (farRegion f))
    (c : TouchConfig lat bond (farRegion f)) :
    siteFactor lat bond vtx lnk (farRegion f) ⟨.inl 1, mem_far_dst f⟩ (φ ⟨.inl 1, mem_far_dst f⟩)
      c = vtx 1 (fun q ↦ c ⟨q.1, touches_far_vertex f q⟩) (farMatter φ) := rfl

/-- The factor of the link `f` in the blocked tensor of the far region (arXiv:2410.18947,
`def:inj-nbhd`). -/
theorem siteFactor_far_link (f : Fin 2) (φ : RegionPhys pair pair (farRegion f))
    (c : TouchConfig lat bond (farRegion f)) :
    siteFactor lat bond vtx lnk (farRegion f) ⟨.inr f, mem_far_link f⟩
        (φ ⟨.inr f, mem_far_link f⟩) c =
      lnk f (farLink φ) (c ⟨(f, true), touches_far_link f true⟩)
        (c ⟨(f, false), touches_far_link f false⟩) :=
  rfl

/-- The equality of the two labels at the target vertex, read from the link `f`
(arXiv:2410.18947, `def:inj-nbhd`). -/
theorem incident_one_eq_iff (η : LocalConfig lat.src lat.dst bond 1) (f : Fin 2) :
    η (ept 1 0) = η (ept 1 1) ↔ η (ept 1 f) = η (ept 1 (f + 1)) := by
  fin_cases f
  · rfl
  · exact eq_comm

/-- The vertex tensor at `1` with its condition read from the link `f` (arXiv:2410.18947,
`def:inj-nbhd`). -/
theorem vtx_one_of (f : Fin 2) (η : LocalConfig lat.src lat.dst bond 1) (s : Fin 2 × Fin 2) :
    vtx 1 η s = if s = (0, 0) ∧ η (ept 1 f) = η (ept 1 (f + 1)) then 1 else 0 := by
  obtain ⟨x, rfl⟩ := (cfgEquiv 1).surjective η
  rw [vtx_one]
  exact if_congr (and_congr_right' (incident_one_eq_iff (cfgEquiv 1 x) f)) rfl rfl

/-- The blocked tensor of the far region (arXiv:2410.18947, `def:inj-nbhd`): the matter at the
target vertex is in `(0, 0)` and the link `f` is in the state `(i, j)` of its labels at the other
link and at the source vertex. -/
theorem blocked_far (f : Fin 2) (φ : RegionPhys pair pair (farRegion f))
    (γ : BoundaryConfig lat bond (farRegion f)) :
    blocked lat bond vtx lnk (farRegion f) φ γ =
      if farMatter φ = (0, 0) ∧ farLink φ =
        (γ ⟨(f + 1, true), isBoundary_far_dst f⟩, γ ⟨(f, false), isBoundary_far_src f⟩)
      then 1 else 0 := by
  set ι := (Labels.singleEquiv (D := bond) (f, true) (isInner_far_iff f)).symm
  set γt := γ ⟨(f + 1, true), isBoundary_far_dst f⟩
  set γs := γ ⟨(f, false), isBoundary_far_src f⟩
  unfold blocked
  rw [← ι.sum_comp]
  have key : ∀ y : Fin 2, ∏ x, siteFactor lat bond vtx lnk (farRegion f) x (φ x)
      (glue γ (ι y)) = if y = γt then (if farMatter φ = (0, 0) ∧
        farLink φ = (γt, γs) then 1 else 0) else 0 := by
    intro y
    rw [prod_pair_subtype (by simp)]
    erw [siteFactor_far_dst, siteFactor_far_link]
    rw [vtx_one_of f]
    rw [glue_of_isInner γ (ι y) (ept 1 f).1 ((isInner_far_iff f _).2 rfl),
      glue_of_isBoundary γ (ι y) (ept 1 (f + 1)).1
        (isBoundary_far_dst f : IsBoundary lat (farRegion f) (ept 1 (f + 1)).1),
      glue_of_isBoundary γ (ι y) (f, false) (isBoundary_far_src f),
      glue_of_isInner γ (ι y) (f, true) ((isInner_far_iff f _).2 rfl)]
    change (if _ ∧ y = γt then (1 : ℂ) else 0) * single _ _ 1 y γs = _
    simp only [single, of_apply]
    by_cases hy : y = γt
    · subst hy
      have e1 : ((farLink φ).1 = γt ∧ (farLink φ).2 = γs) ↔ farLink φ = (γt, γs) := by
        rw [Prod.ext_iff]
      simp only [e1]
      by_cases h0 : farMatter φ = (0, 0) <;> by_cases h1 : farLink φ = (γt, γs) <;>
        simp [h0, h1]
    · simp [hy]
  rw [Fintype.sum_congr _ _ key, Finset.sum_ite_eq']
  simp

/-- The far region is injective (arXiv:2410.18947, `def:inj-nbhd`, lines 836–852), although the
target vertex alone is not: the link `f` carries the labels of the region to the physical
level. -/
theorem isInjectiveRegion_far (f : Fin 2) :
    IsInjectiveRegion lat bond vtx lnk (farRegion f) := by
  refine isInjectiveRegion_of_witness (fun γ₀ x ↦ match x with
    | ⟨.inl _, _⟩ => (0, 0)
    | ⟨.inr _, _⟩ => (γ₀ ⟨(f + 1, true), isBoundary_far_dst f⟩,
        γ₀ ⟨(f, false), isBoundary_far_src f⟩)) fun γ₀ γ ↦ ?_
  rw [blocked_far]
  refine if_congr ⟨fun h ↦ boundary_far_ext ?_ ?_, fun h ↦ ?_⟩ rfl rfl
  · exact ((Prod.ext_iff.1 h.2).2).symm
  · exact ((Prod.ext_iff.1 h.2).1).symm
  · subst h
    exact ⟨rfl, rfl⟩

/-! ### Failure of `thm:1` at the source and of `eq:13` -/

/-- **`thm:1` fails at the source of the link `0`** (arXiv:2410.18947, `thm:1`, lines
853–870). The transformation `X ⊗ X` of the link `0` at its source does not move to its virtual
leg at the source. -/
theorem not_exists_lnk_mul :
    ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℂ, ∀ t, ∑ t', srcRep 0 gX t t' • lnk 0 t' = lnk 0 t * W := by
  rintro ⟨W, hW⟩
  have h := congrFun (congrFun (hW (0, 0)) 1) 1
  rw [srcRep, link_relation] at h
  have h1 : ((pauli gX)ᵀ * single 0 0 (1 : ℂ) * pauli gX : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
    rw [transpose_mul_single_mul, pauli_gX]
    simp
  have h2 : (single 0 0 (1 : ℂ) * W : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    simp [Matrix.mul_apply, single]
  exact one_ne_zero (h1.symm.trans (h.trans h2))

/-- The representation `g ↦ ρ(g⁻¹)ᵀ` contragredient to `ρ` (used to read `eq:13` of
arXiv:2410.18947, lines 447–486, at the source ends as at the target ends). -/
def contragredient {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ) :
    G →* Matrix n n ℂ where
  toFun g := (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by rw [mul_inv_rev, map_mul, transpose_mul]

/-- The vertex relation `eq:13` (arXiv:2410.18947, lines 447–486) at the source vertex `0`,
whose legs are all source ends, is the vertex relation at the target vertex `1` of the example
`LGT.PEPS.FarRegion` for the contragredient representations. -/
theorem vertexRelation_target_of_source (ρt ρo : (e : Fin 2) → G →* Matrix (bond e) (bond e) ℂ)
    (h : ∀ g η s, ∑ s', matterRep 0 g s s' * vtx 0 η s' =
      ∑ η', gaugeAction lat bond (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g 0 η η' * vtx 0 η' s)
    (g : G) (η : LocalConfig lat.src lat.dst bond 1) (s : Fin 2 × Fin 2) :
    ∑ s', FarRegion.matterRep 1 g s s' * FarRegion.vtx 1 η s' =
      ∑ η', gaugeAction lat bond (fun e g ↦ contragredient (ρo e) g) (fun _ _ ↦ 1) g 1 η η' *
        FarRegion.vtx 1 η' s := by
  obtain ⟨x, rfl⟩ := (cfgEquiv 1).surjective η
  have h' := h g (cfgEquiv 0 x) s
  rw [← (cfgEquiv 0).sum_comp] at h'
  rw [← (cfgEquiv 1).sum_comp]
  simp only [gaugeAction, endpointAction_zero, vtx_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  simp only [gaugeAction, endpointAction_one', FarRegion.vtx_one, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa [matterRep, FarRegion.matterRep, contragredient, pauliPair_apply] using h'

/-- **`eq:13` fails at the vertex `0` for every choice of representations** (arXiv:2410.18947,
`eq:13`, lines 447–486, the conclusion of `thm:2`, lines 955–971). Through the contragredient
representations it reduces to the failure at the target vertex,
`LGT.PEPS.FarRegion.not_exists_vertexRelation`. -/
theorem not_exists_vertexRelation :
    ¬ ∃ ρt ρo : (e : Fin 2) → G →* Matrix (bond e) (bond e) ℂ, ∀ g η s,
      ∑ s', matterRep 0 g s s' * vtx 0 η s' =
        ∑ η', gaugeAction lat bond (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g 0 η η' *
          vtx 0 η' s := by
  rintro ⟨ρt, ρo, h⟩
  refine FarRegion.not_exists_vertexRelation ⟨fun e ↦ contragredient (ρo e), fun _ ↦ 1, ?_⟩
  intro g η s
  simpa using vertexRelation_target_of_source ρt ρo h g η s

/-! ### The source statements are false -/

/-- **`thm:1` at the source of a link is false when the far region contains a link at the
source.** The statement of `LGT.PEPS.exists_linkTensor_mul_of_gaugeOp_eq_of_lri` without its
hypothesis that the far region `Rt` contains no link at the source of `e₀` fails: here `e₀ = 0`,
`Ro = {0}`, `Rt = {1, 1'}` with the link `1'` at the source of `e₀`, every hypothesis of
`def:inj-nbhd` holds, the link tensors are injective (hence left and right injective), and the
state is nonzero and gauge invariant. Source: arXiv:2410.18947, `thm:1` (lines 853–870), the
relation `R_e(g) B_e = B_e V_{e^o}(g)`, with `def:inj-nbhd` (lines 836–852) and the left and
right injective links of lines 945–950. -/
theorem not_forall_exists_linkTensor_mul :
    ¬ ∀ (A : (v : Fin 2) → LocalConfig lat.src lat.dst bond v → pair v → ℂ)
      (B : (e : Fin 2) → pair e → Matrix (bond e) (bond e) ℂ)
      (Q : (v : Fin 2) → G →* Matrix (pair v) (pair v) ℂ)
      (Lk Rk : (e : Fin 2) → G →* Matrix (pair e) (pair e) ℂ) (e₀ : Fin 2)
      (Ro Rt : Finset (Fin 2 ⊕ Fin 2)),
      Disjoint Ro Rt → Sum.inr e₀ ∉ Ro → Sum.inr e₀ ∉ Rt →
      Sum.inl (lat.src e₀) ∈ Ro → Sum.inl (lat.dst e₀) ∈ Rt →
      (∀ e, (lat.src e = lat.src e₀ ∨ lat.dst e = lat.src e₀) →
        IsLeftInjective (B e) ∧ IsRightInjective (B e)) →
      IsInjectiveRegion lat bond A B Ro → IsInjectiveRegion lat bond A B Rt →
      gpeps lat bond A B ≠ 0 → ∀ g : G,
      gaugeOp lat Q Lk Rk (Pi.mulSingle (lat.src e₀) g) (gpeps lat bond A B) =
        gpeps lat bond A B →
      ∃ W : Matrix (bond e₀) (bond e₀) ℂ, ∀ t, ∑ t', Lk e₀ g t t' • B e₀ t' = B e₀ t * W :=
  fun h ↦ not_exists_lnk_mul (h vtx lnk matterRep srcRep dstRep 0 nearRegion (farRegion 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun e _ ↦ ⟨lnk_isLeftInjective e, lnk_isRightInjective e⟩) isInjectiveRegion_near
    (isInjectiveRegion_far 1) gpeps_ne_zero gX (gauge_invariant _))

/-- **`thm:2` is false at a vertex whose links leave it, when the far regions contain links at
the vertex.** The vertex relation `eq:13` of
`LGT.PEPS.exists_gaugeAction_vertexTensor_of_gaugeOp_eq`, without its hypotheses that the far
regions contain no link at `v₀`, fails for every choice of representations on the virtual legs:
here `v₀ = 0`, both links start at `v₀`, the far region of each is the target vertex with the
other link, and all the other hypotheses hold. Source: arXiv:2410.18947, `thm:2` (lines
955–971), `eq:13`, with `def:inj-nbhd` (lines 836–852). -/
theorem not_forall_exists_gaugeAction :
    ¬ ∀ (A : (v : Fin 2) → LocalConfig lat.src lat.dst bond v → pair v → ℂ)
      (B : (e : Fin 2) → pair e → Matrix (bond e) (bond e) ℂ)
      (Q : (v : Fin 2) → G →* Matrix (pair v) (pair v) ℂ)
      (Lk Rk : (e : Fin 2) → G →* Matrix (pair e) (pair e) ℂ) (v₀ : Fin 2)
      (Rt Ro : Fin 2 → Finset (Fin 2 ⊕ Fin 2)),
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Disjoint (Rt e) (Ro e)) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Sum.inr e ∉ Rt e) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Sum.inr e ∉ Ro e) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Sum.inl (lat.dst e) ∈ Rt e) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Sum.inl (lat.src e) ∈ Ro e) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → IsInjectiveRegion lat bond A B (Rt e)) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → IsInjectiveRegion lat bond A B (Ro e)) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) →
        IsLeftInjective (B e) ∧ IsRightInjective (B e)) →
      gpeps lat bond A B ≠ 0 →
      (∀ g : G, gaugeOp lat Q Lk Rk (Pi.mulSingle v₀ g) (gpeps lat bond A B) =
        gpeps lat bond A B) →
      ∃ ρt ρo : (e : Fin 2) → G →* Matrix (bond e) (bond e) ℂ, ∀ g η s,
        ∑ s', Q v₀ g s s' * A v₀ η s' =
          ∑ η', gaugeAction lat bond (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v₀ η η' *
            A v₀ η' s :=
  fun h ↦ not_exists_vertexRelation (h vtx lnk matterRep srcRep dstRep 0
    (fun e ↦ farRegion (e + 1)) (fun _ ↦ nearRegion) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun e _ ↦ isInjectiveRegion_far (e + 1))
    (fun _ _ ↦ isInjectiveRegion_near)
    (fun e _ ↦ ⟨lnk_isLeftInjective e, lnk_isRightInjective e⟩) gpeps_ne_zero
    (fun _ ↦ gauge_invariant _))

end Source

end FarRegion

end PEPS

end LGT
