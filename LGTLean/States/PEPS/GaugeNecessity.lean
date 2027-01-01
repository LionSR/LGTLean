/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.MatrixRepresentation
import LGTLean.States.PEPS.RegionUnion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Necessity of the link conditions for gauge-invariant projected entangled pair states

If a nonzero gauge-invariant projected entangled pair state is invariant under the gauge
transformation at the target of a link `e₀`, and the link has *invertible neighbourhoods* —
injective regions around its two ends — then the gauge transformation on the link moves into a
matrix on the virtual leg at the target of the link: `Σ_τ' Θ(g)_{ττ'} B(τ') = W(g) B(τ)`. The same
holds at the source, with the matrix on the right. This is Theorem `thm:1` of Blanik, Garre-Rubio,
Molnár, Pérez-García, Zohar and Cirac, the converse of the sufficiency `LGT.PEPS.gaugeOp_gpeps`.

The proof is that of the source. The state is the contraction of the blocked tensors of four
parts: the region `Rg` at the end where the transformation acts, the region `Rs` at the other end,
the link `e₀`, and the rest. The transformation acts on `Rg` and on the link only. Inverting the
blocked tensor of `Rs` removes it; the remaining identity is linear in the column (or row) of the
link matrix, with coefficients that span every vector because the transformed blocked tensor of
`Rg` is injective and the rest of the state does not vanish (the Fundamental Lemma
`lem:fundamental`, lines 532–632). If the link matrices are injective on that leg, the matrix is
unique and the matrices form a representation (lines 456–459).

## Conventions

LGTLean's gauge transformation (`LGT.PEPS.gaugeOp`) acts on a link `e` by `Lk e` from its source
and `Rk e` from its target, and the rows of the link matrix are labelled by the virtual leg at the
target. The source acts by `L_e` from the target `t(e)` and by `R_e` from the origin `o(e)` (lines
822–828), with `B_e ∈ V_{e^t} ⊗ H_e ⊗ V_{e^o}^*`. So `Rk` here is `L_e` of the source and `Lk` is
`R_e`, and `eqB` reads `Σ Rk(g) B = V_t(g)⁻¹ B` and `Σ Lk(g) B = B V_o(g)`.

## Deviations from the source

**Scope restriction (link tensors at the ends of `e₀` inside the regions):** the source asks
only for disjoint injective regions containing the two ends of `e₀` (`def:inj-nbhd`, lines
836–852) and then assumes "without loss of generality" that each region contains all the other
links at its end (lines 872–876). That step needs the link tensors to be left and right injective,
which the statement omits. Here the region at the end where the transformation acts is required
to contain every other link at that end. See
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`.

**Local fix (nonzero state):** the source never assumes that the state is nonzero; for the zero
state the invariance holds trivially and says nothing about the link tensor. The theorems assume
`gpeps ≠ 0`. Uniqueness
of the matrices and their representation property use injectivity of the link tensor on the
relevant leg, the left or right injectivity of `def:lri` (lines 201–229) that the statement omits.
Same note.

## Main results

* `LGT.PEPS.exists_linkEntry_of_gpeps_eq` — the core statement: a change of the tensors on one
  injective region and one link that leaves the state unchanged acts on the link through a matrix
  on its virtual leg at that region.
* `LGT.PEPS.exists_linkEntry_of_gaugeOp_eq` — the same for a gauge transformation trivial outside
  the region and on the links outside it other than `e₀`.
* `LGT.PEPS.exists_mul_linkTensor_of_gaugeOp_eq` and
  `LGT.PEPS.exists_linkTensor_mul_of_gaugeOp_eq` — `thm:1` at the target and at the source. They
  use invariance under the transformation at one vertex only, which gauge invariance implies.
* `LGT.PEPS.exists_rep_mul_linkTensor_of_gaugeOp_eq` and
  `LGT.PEPS.exists_rep_linkTensor_mul_of_gaugeOp_eq` — the representations `V_{e^t}` and
  `V_{e^o}` of `thm:1`, for link tensors injective on the leg, from
  `LGT.PEPS.exists_monoidHom_of_mul_linkTensor` and `LGT.PEPS.exists_monoidHom_of_linkTensor_mul`.

`LGTLean.States.PEPS.GaugeNecessityVertex` derives `thm:1` for the regions of `def:inj-nbhd` and
left and right injective link tensors from these theorems, and proves the vertex relation `eq:13`
(Theorem `thm:2`, lines 955–997).
-/

open TNLean.Network.DependentBondNetwork

namespace LGT

namespace PEPS

universe u

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {D : E → Type*}
  {P : V → Type u} {K : E → Type u}

/-! ### Contractions with an injective tensor -/

section Contraction

/-- **Inverting an injective tensor.** If the contractions of `f` and `f'` with a tensor `T` that
reads the label `r γ`, injective as a map from these labels, agree, then `f` and `f'` have the
same sums over the labels with a given `r γ`. Source: arXiv:2410.18947, `eq:25` (lines
236–241). -/
theorem sum_fiber_eq_of_injective {Γ C Φ : Type*} [Fintype Γ] [Fintype C] [DecidableEq C]
    {T : Φ → C → ℂ} (hT : Function.Injective fun (c : C → ℂ) φ ↦ ∑ x, c x * T φ x) (r : Γ → C)
    {f f' : Γ → ℂ} (h : ∀ φ, ∑ γ, T φ (r γ) * f' γ = ∑ γ, T φ (r γ) * f γ) (x : C) :
    ∑ γ with r γ = x, f' γ = ∑ γ with r γ = x, f γ := by
  have e : ∀ (g : Γ → ℂ) φ, ∑ x, (∑ γ with r γ = x, g γ) * T φ x = ∑ γ, T φ (r γ) * g γ := by
    intro g φ
    rw [← Finset.sum_fiberwise Finset.univ r]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2, mul_comm]
  exact congrFun (hT (funext fun φ ↦ ((e f' φ).trans (h φ)).trans (e f φ).symm)) x

/-- **Two injective tensors around a link.** Let `T₁ T' R M'` and `T₁ T R M` be contractions over
the labels `γ` of a finite set of legs. Of the legs `i` and `j` at the two ends of `M`, only `i`
is a leg of `T` and `T'`, which read `r₀ γ`, only `j` is one of `T₁`, which reads `r₁ γ`, and
neither is one of `R`; the labels `r₀ γ` and `r₁ γ` determine `γ`. If `T₁` and `T'` are injective,
`R ≠ 0` and the two contractions agree, then `M' = W M` for one matrix `W` on the leg `i`. Source:
arXiv:2410.18947, `lem:fundamental` (lines 532–632). -/
theorem exists_matrix_of_contraction_eq {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] {C₀ C₁ Φ₀ Φ₁ κ : Type*} [Fintype C₀] [Fintype C₁] {i j : I} (hij : i ≠ j)
    {r₀ : (∀ i, X i) → C₀} {r₁ : (∀ i, X i) → C₁}
    (hr : ∀ γ γ', r₀ γ = r₀ γ' → r₁ γ = r₁ γ' → γ = γ')
    (hr₀ : ∀ γ y, r₀ (Function.update γ j y) = r₀ γ)
    (hr₁ : ∀ γ γ', r₁ γ = r₁ γ' → γ j = γ' j) (hr₁i : ∀ γ x, r₁ (Function.update γ i x) = r₁ γ)
    (hr₁j : ∀ γ γ' y, r₁ γ = r₁ γ' → r₁ (Function.update γ j y) = r₁ (Function.update γ' j y))
    {T₁ : Φ₁ → C₁ → ℂ} (hT₁ : Function.Injective fun (c : C₁ → ℂ) φ ↦ ∑ x, c x * T₁ φ x)
    {T T' : Φ₀ → C₀ → ℂ} (hT' : Function.Injective fun (c : C₀ → ℂ) φ ↦ ∑ x, c x * T' φ x)
    {R : (∀ i, X i) → ℂ} {γ₀ : ∀ i, X i} (hR : R γ₀ ≠ 0)
    (hRi : ∀ γ x, R (Function.update γ i x) = R γ) (hRj : ∀ γ y, R (Function.update γ j y) = R γ)
    {M M' : κ → X i → X j → ℂ}
    (h : ∀ k φ₀ φ₁, ∑ γ, T₁ φ₁ (r₁ γ) * (T' φ₀ (r₀ γ) * R γ * M' k (γ i) (γ j)) =
      ∑ γ, T₁ φ₁ (r₁ γ) * (T φ₀ (r₀ γ) * R γ * M k (γ i) (γ j))) :
    ∃ W : Matrix (X i) (X i) ℂ, ∀ k x y, M' k x y = ∑ z, W x z * M k z y := by
  classical
  -- the contraction with a vector on the leg `i`, at the labels of `γ₀` on the legs of `T₁`
  let L (T : Φ₀ → C₀ → ℂ) : (X i → ℂ) →ₗ[ℂ] Φ₀ → ℂ :=
    { toFun u φ := ∑ γ with r₁ γ = r₁ γ₀, T φ (r₀ γ) * R γ * u (γ i)
      map_add' u v := by ext φ; simp [mul_add, Finset.sum_add_distrib]
      map_smul' c u := by ext φ; simp [Finset.mul_sum, mul_left_comm] }
  -- it does not depend on the label on the leg `j`
  have hL : ∀ (T : Φ₀ → C₀ → ℂ) (m : X i → X j → ℂ) φ y,
      ∑ γ with r₁ γ = r₁ (Function.update γ₀ j y), T φ (r₀ γ) * R γ * m (γ i) (γ j) =
        L T (fun x ↦ m x y) φ := by
    intro T m φ y
    refine Finset.sum_nbij' (Function.update · j (γ₀ j)) (Function.update · j y) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_idem]
    · intro γ hγ
      simpa using hr₁j _ _ (γ₀ j) hγ
    · exact fun γ hγ ↦ hr₁j _ _ y hγ
    · intro γ hγ
      simpa using (congrArg (Function.update γ j) (hr₁ _ _ hγ)).symm
    · intro γ hγ
      rw [← hr₁ _ _ hγ, Function.update_eq_self]
    · intro γ hγ
      have hy := hr₁ _ _ hγ
      rw [Function.update_self] at hy
      rw [hr₀, hRj, Function.update_of_ne hij, hy]
  have hLM : ∀ k y, L T' (fun x ↦ M' k x y) = L T fun x ↦ M k x y := fun k y ↦ funext fun φ ↦ by
    rw [← hL, ← hL]
    exact sum_fiber_eq_of_injective hT₁ r₁ (h k φ) _
  -- it is injective for `T'`
  have hker : LinearMap.ker (L T') = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun u hu ↦ funext fun x ↦ ?_
    have h0 := sum_fiber_eq_of_injective hT' r₀ (f := 0)
      (f' := fun γ ↦ if r₁ γ = r₁ γ₀ then R γ * u (γ i) else 0)
      (fun φ ↦ by simpa [L, mul_assoc, Finset.sum_filter] using congrFun hu φ)
      (r₀ (Function.update γ₀ i x))
    rw [Finset.sum_eq_single (Function.update γ₀ i x)] at h0
    · simpa [hr₁i, hRi, hR] using h0
    · intro γ hγ hne
      exact ite_eq_right fun h1 ↦ hne (hr _ _ (Finset.mem_filter.mp hγ).2 (by rw [h1, hr₁i]))
    · simp
  obtain ⟨ℓ, hℓ⟩ := (L T').exists_leftInverse_of_injective hker
  refine ⟨LinearMap.toMatrix' (ℓ ∘ₗ L T), fun k x y ↦ ?_⟩
  have e := congrFun (LinearMap.toMatrix'_mulVec (ℓ ∘ₗ L T) fun x ↦ M k x y) x
  rw [LinearMap.comp_apply, ← hLM, ← LinearMap.comp_apply, hℓ] at e
  exact e.symm

end Contraction

section Parts

variable [Fintype E] [∀ e, Fintype (D e)] [Fintype V]

/-- **The state on independent configurations of the parts.** For a partition of the sites and a
physical configuration of every part, the state at the resulting configuration of all the sites is
the contraction of the blocked tensors of the parts. -/
theorem exists_gpeps_eq_sum_prod_blocked {ι : Type*} [Fintype ι] {R : ι → Finset (V ⊕ E)}
    (hR : ∀ x, ∃! i, x ∈ R i) (φ : ∀ i, RegionPhys P K (R i)) :
    ∃ σ τ, ∀ (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B : (e : E) → K e → Matrix (D e) (D e) ℂ), gpeps Λ D A B σ τ =
        ∑ γ : CutConfig Λ D R, ∏ i, blocked Λ D A B (R i) (φ i) (restrictCut hR γ i) := by
  choose idx hmem huniq using id hR
  let ω : (x : V ⊕ E) → SitePhys P K x := fun x ↦ φ (idx x) ⟨x, hmem x⟩
  have hω : ∀ i, (fun x : {x // x ∈ R i} ↦ ω x.val) = φ i := fun i ↦ funext fun ⟨x, hx⟩ ↦ by
    obtain rfl := huniq x i hx
    rfl
  exact ⟨_, _, fun A B ↦ (gpeps_eq_sum_prod_blocked Λ D R hR A B ω).trans (by simp only [hω])⟩

/-- At a configuration at which the state does not vanish, there are labels on the cut endpoints
at which no part vanishes. -/
theorem exists_blocked_ne_zero {ι : Type*} [Finite ι] {R : ι → Finset (V ⊕ E)}
    (hR : ∀ x, ∃! i, x ∈ R i) {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (hΨ : gpeps Λ D A B ≠ 0) :
    ∃ (φ : ∀ i, RegionPhys P K (R i)) (γ : CutConfig Λ D R),
      ∀ i, blocked Λ D A B (R i) (φ i) (restrictCut hR γ i) ≠ 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hΨ
  obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hσ
  let ω : (x : V ⊕ E) → SitePhys P K x := fun x ↦ Sum.rec (motive := SitePhys P K) σ τ x
  obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((gpeps_eq_sum_prod_blocked Λ D R hR A B ω).symm.trans_ne hτ)
  exact ⟨fun _ x ↦ ω x.val, γ, fun i ↦ Finset.prod_ne_zero_iff.mp hγ i (Finset.mem_univ i)⟩

end Parts

/-! ### The core statement -/

section Core

variable [Fintype V] [Fintype E]

/-- The partition of the sites into the region `Rg` around one end of the link `e₀`, the region
`Rs` around its other end, the remaining sites, and the link. -/
def parts (Rg Rs : Finset (V ⊕ E)) (e₀ : E) : Fin 4 → Finset (V ⊕ E) :=
  ![Rg, Rs, Finset.univ.filter (fun x ↦ x ∉ Rg ∧ x ∉ Rs ∧ x ≠ .inr e₀), {.inr e₀}]

theorem parts_partition {Rg Rs : Finset (V ⊕ E)} {e₀ : E} (hdisj : Disjoint Rg Rs)
    (hg : Sum.inr e₀ ∉ Rg) (hs : Sum.inr e₀ ∉ Rs) (x : V ⊕ E) :
    ∃! i, x ∈ parts Rg Rs e₀ i := by
  have : x ∈ Rg → x ∉ Rs := fun h ↦ Finset.disjoint_left.mp hdisj h
  by_cases h0 : x ∈ Rg <;> by_cases h1 : x ∈ Rs <;> by_cases h3 : x = .inr e₀ <;>
    simp_all [ExistsUnique, parts, Fin.forall_fin_succ]

/-- Every endpoint cut by the four parts lies on the boundary of `Rg` or of `Rs`. -/
theorem isBoundary_of_isCut_parts {Rg Rs : Finset (V ⊕ E)} {e₀ : E} {bg : Bool}
    (hgv : endSite Λ (e₀, bg) ∈ Rg) (hsv : endSite Λ (e₀, !bg) ∈ Rs) {p : Endpoint E}
    (hp : IsCut Λ (parts Rg Rs e₀) p) : IsBoundary Λ Rg p ∨ IsBoundary Λ Rs p := by
  by_contra! h
  have h2 := hp 2
  have hg : ¬ Touches Λ Rg p := fun ht ↦ h.1 ⟨ht, hp 0⟩
  have hs : ¬ Touches Λ Rs p := fun ht ↦ h.2 ⟨ht, hp 1⟩
  obtain ⟨e, b⟩ := p
  rcases eq_or_ne e e₀ with rfl | he
  · cases b <;> cases bg <;> simp_all [Touches]
  · simp_all [parts, IsInner, Touches, endSite]

variable [∀ e, Fintype (D e)]

private theorem contraction_eq_of_gpeps_eq
    {A A' : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B B' : (e : E) → K e → Matrix (D e) (D e) ℂ} {e₀ : E} {bg : Bool}
    {Rg Rs : Finset (V ⊕ E)} (hdisj : Disjoint Rg Rs) (hg : Sum.inr e₀ ∉ Rg)
    (hs : Sum.inr e₀ ∉ Rs) (hgv : endSite Λ (e₀, bg) ∈ Rg) (hsv : endSite Λ (e₀, !bg) ∈ Rs)
    (hA : ∀ v, Sum.inl v ∉ Rg → A' v = A v) (hB : ∀ e, e ≠ e₀ → Sum.inr e ∉ Rg → B' e = B e)
    (heq : gpeps Λ D A' B' = gpeps Λ D A B)
    (ρ2 : RegionPhys P K (parts Rg Rs e₀ 2)) (k : K e₀)
    (φ₀ : RegionPhys P K Rg) (φ₁ : RegionPhys P K Rs)
    [Fintype (∀ p : {p // IsCut Λ (parts Rg Rs e₀) p}, D p.val.1)] :
    let hR := parts_partition hdisj hg hs
    let pg : {p // IsCut Λ (parts Rg Rs e₀) p} :=
      ⟨(e₀, bg), isCut_of_isBoundary hR (i := 0) ⟨Or.inr hgv, fun h ↦ hg h.1⟩⟩
    let ps : {p // IsCut Λ (parts Rg Rs e₀) p} :=
      ⟨(e₀, !bg), isCut_of_isBoundary hR (i := 1) ⟨Or.inr hsv, fun h ↦ hs h.1⟩⟩
    ∑ γ : ∀ p : {p // IsCut Λ (parts Rg Rs e₀) p}, D p.val.1,
        blocked Λ D A B Rs φ₁ (restrictCut hR γ 1) *
        (blocked Λ D A' B' Rg φ₀ (restrictCut hR γ 0) *
          blocked Λ D A B (parts Rg Rs e₀ 2) ρ2 (restrictCut hR γ 2) *
          linkEntry bg (B' e₀ k) (γ pg) (γ ps)) =
      ∑ γ : ∀ p : {p // IsCut Λ (parts Rg Rs e₀) p}, D p.val.1,
        blocked Λ D A B Rs φ₁ (restrictCut hR γ 1) *
        (blocked Λ D A B Rg φ₀ (restrictCut hR γ 0) *
          blocked Λ D A B (parts Rg Rs e₀ 2) ρ2 (restrictCut hR γ 2) *
          linkEntry bg (B e₀ k) (γ pg) (γ ps)) := by
  intro hR pg ps
  have hmem2 : ∀ x, x ∈ parts Rg Rs e₀ 2 ↔ x ∉ Rg ∧ x ∉ Rs ∧ x ≠ .inr e₀ := fun x ↦ by
    simp [parts]
  let φ : ∀ i, RegionPhys P K (parts Rg Rs e₀ i)
    | 0 => φ₀ | 1 => φ₁ | 2 => ρ2 | 3 => linkPhys e₀ k
  obtain ⟨σ, τ, hστ⟩ := exists_gpeps_eq_sum_prod_blocked (Λ := Λ) (D := D) hR φ
  have hT1 : blocked Λ D A' B' (parts Rg Rs e₀ 1) = blocked Λ D A B (parts Rg Rs e₀ 1) :=
    blocked_congr Λ D (fun v hv ↦ hA v (Finset.disjoint_right.mp hdisj hv))
      fun e he ↦ hB e (fun h ↦ hs (h ▸ he)) (Finset.disjoint_right.mp hdisj he)
  have hT2 : blocked Λ D A' B' (parts Rg Rs e₀ 2) = blocked Λ D A B (parts Rg Rs e₀ 2) :=
    blocked_congr Λ D (fun v hv ↦ hA v ((hmem2 _).1 hv).1)
      fun e he ↦ hB e (fun h ↦ ((hmem2 _).1 he).2.2 (by rw [h])) ((hmem2 _).1 he).1
  have hT3 : ∀ (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B : (e : E) → K e → Matrix (D e) (D e) ℂ) γ, blocked Λ D A B (parts Rg Rs e₀ 3) (φ 3)
        (restrictCut hR γ 3) = linkEntry bg (B e₀ k) (γ pg) (γ ps) := fun A B γ ↦
    (blocked_singleton_inr_linkEntry e₀ bg _ _).trans
      (congrArg (fun t ↦ linkEntry bg (B e₀ t) _ _) (linkPhys_apply (P := P) e₀ k (by simp)))
  have hcomm : ∀ a b c d : ℂ, b * (a * c * d) = a * b * c * d := fun a b c d ↦ by ring
  have h := congrFun (congrFun heq σ) τ
  simp only [hστ, Fin.prod_univ_four, hT1, hT2, hT3] at h
  simp only [hcomm]
  convert h using 1 <;> (congr 1; ext; simp)

/-- **Core of `thm:1`.** Let `Rg` and `Rs` be disjoint regions containing the two ends of the link
`e₀` but not the link, and let `A', B'` agree with `A, B` outside `Rg` and `e₀`. If `Rs` is
injective for `A, B`, `Rg` is injective for `A', B'`, the state of `A, B` is nonzero, and the two
states agree, then the link matrices are related by one matrix `W` on the virtual leg of `e₀` at
`Rg`: `B'(k) = W B(k)` at the target (`bg = true`), `B'(k) = B(k) Wᵀ` at the source. Source:
arXiv:2410.18947, `lem:fundamental` (lines 532–632) and the proof of `thm:1` (lines 871–938). -/
theorem exists_linkEntry_of_gpeps_eq
    {A A' : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B B' : (e : E) → K e → Matrix (D e) (D e) ℂ} {e₀ : E} {bg : Bool}
    {Rg Rs : Finset (V ⊕ E)} (hdisj : Disjoint Rg Rs) (hg : Sum.inr e₀ ∉ Rg)
    (hs : Sum.inr e₀ ∉ Rs) (hgv : endSite Λ (e₀, bg) ∈ Rg) (hsv : endSite Λ (e₀, !bg) ∈ Rs)
    (hA : ∀ v, Sum.inl v ∉ Rg → A' v = A v) (hB : ∀ e, e ≠ e₀ → Sum.inr e ∉ Rg → B' e = B e)
    (hinjg : IsInjectiveRegion Λ D A' B' Rg) (hinjs : IsInjectiveRegion Λ D A B Rs)
    (hΨ : gpeps Λ D A B ≠ 0) (heq : gpeps Λ D A' B' = gpeps Λ D A B) :
    ∃ W : Matrix (D e₀) (D e₀) ℂ, ∀ k x y,
      linkEntry bg (B' e₀ k) x y = ∑ z, W x z * linkEntry bg (B e₀ k) z y := by
  classical
  have hR := parts_partition hdisj hg hs
  have hgRs : endSite Λ (e₀, bg) ∉ Rs := Finset.disjoint_left.mp hdisj hgv
  have hsRg : endSite Λ (e₀, !bg) ∉ Rg := Finset.disjoint_right.mp hdisj hsv
  let qg : {p // IsBoundary Λ (parts Rg Rs e₀ 0) p} := ⟨(e₀, bg), Or.inr hgv, fun h ↦ hg h.1⟩
  let qs : {p // IsBoundary Λ (parts Rg Rs e₀ 1) p} := ⟨(e₀, !bg), Or.inr hsv, fun h ↦ hs h.1⟩
  let pg : {p // IsCut Λ (parts Rg Rs e₀) p} := ⟨qg.val, isCut_of_isBoundary hR qg.property⟩
  let ps : {p // IsCut Λ (parts Rg Rs e₀) p} := ⟨qs.val, isCut_of_isBoundary hR qs.property⟩
  have hb : ∀ (b : Bool) (i : Fin 4), Sum.inr e₀ ∉ parts Rg Rs e₀ i →
      endSite Λ (e₀, b) ∉ parts Rg Rs e₀ i → ¬ IsBoundary Λ (parts Rg Rs e₀ i) (e₀, b) :=
    fun b i h1 h2 h ↦ h.1.elim h1 h2
  obtain ⟨ρ, γ₀, hγ₀⟩ := exists_blocked_ne_zero hR hΨ
  refine exists_matrix_of_contraction_eq (i := pg) (j := ps) (r₀ := (restrictCut hR · 0))
    (r₁ := (restrictCut hR · 1)) (R := fun γ ↦ blocked Λ D A B _ (ρ 2) (restrictCut hR γ 2))
    (M := fun k ↦ linkEntry bg (B e₀ k)) (M' := fun k ↦ linkEntry bg (B' e₀ k))
    (T := blocked Λ D A B Rg)
    (by simp [pg, ps, qg, qs]) (fun γ γ' h0 h1 ↦ funext fun p ↦ ?_)
    (fun γ y ↦ restrictCut_update_of_not hR γ ps y 0 (hb _ 0 hg hsRg)) (fun _ _ h ↦ congrFun h qs)
    (fun γ x ↦ restrictCut_update_of_not hR γ pg x 1 (hb _ 1 hs hgRs)) (fun γ γ' y h ↦ ?_)
    hinjs hinjg (hγ₀ 2)
    (fun γ x ↦ by rw [restrictCut_update_of_not hR γ pg x 2
      (hb _ 2 (by simp [parts]) (by simp [parts, hgv]))])
    (fun γ x ↦ by rw [restrictCut_update_of_not hR γ ps x 2
      (hb _ 2 (by simp [parts]) (by simp [parts, hsv]))])
    fun k φ₀ φ₁ ↦ ?_
  · exact (isBoundary_of_isCut_parts hgv hsv p.property).elim (fun hp ↦ congrFun h0 ⟨p.val, hp⟩)
      fun hp ↦ congrFun h1 ⟨p.val, hp⟩
  · exact (restrictCut_update hR γ 1 qs y).trans
      ((congrArg (Function.update · qs y) h).trans (restrictCut_update hR γ' 1 qs y).symm)
  · exact contraction_eq_of_gpeps_eq hdisj hg hs hgv hsv hA hB heq (ρ 2) k φ₀ φ₁

end Core

/-! ### Representations on the virtual legs -/

section Representation

variable {G : Type*} [Group G] {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

/-- A transformation `L` of the physical index of `B` that moves into a matrix on the right of
`B` for every group element moves into a representation, if `B` is injective on its right leg
(`∀ W, (∀ t, B t * W = 0) → W = 0`). Source: arXiv:2410.18947, lines 456–459 and `def:lri`
(lines 201–229). -/
theorem exists_monoidHom_of_linkTensor_mul (L : G →* Matrix κ κ ℂ) (B : κ → Matrix n n ℂ)
    (hleg : ∀ W : Matrix n n ℂ, (∀ t, B t * W = 0) → W = 0)
    (h : ∀ g, ∃ W : Matrix n n ℂ, ∀ t, ∑ t', L g t t' • B t' = B t * W) :
    ∃ ρ : G →* Matrix n n ℂ, ∀ g t, ∑ t', L g t t' • B t' = B t * ρ g := by
  choose W hW using h
  have uniq : ∀ X Y : Matrix n n ℂ, (∀ t, B t * X = B t * Y) → X = Y := fun X Y hXY ↦
    sub_eq_zero.mp (hleg _ fun t ↦ by rw [Matrix.mul_sub, hXY t, sub_self])
  have hone : W 1 = 1 := uniq _ _ fun t ↦ by
    rw [← hW, map_one, Matrix.mul_one]
    simp [Matrix.one_apply]
  have hmul : ∀ g g', W (g * g') = W g * W g' := fun g g' ↦ uniq _ _ fun t ↦ by
    rw [← hW, map_mul, ← Matrix.sum_smul_sum_smul]
    simp_rw [hW, ← Matrix.smul_mul, ← Finset.sum_mul, hW, Matrix.mul_assoc]
  exact ⟨{ toFun := W, map_one' := hone, map_mul' := hmul }, hW⟩

/-- A transformation `L` of the physical index of `B` that moves into a matrix on the left of `B`
for every group element moves into the inverse of a representation, if `B` is injective on its
left leg (`∀ W, (∀ t, W * B t = 0) → W = 0`). Source: arXiv:2410.18947, lines 456–459 and
`def:lri` (lines 201–229). -/
theorem exists_monoidHom_of_mul_linkTensor (L : G →* Matrix κ κ ℂ) (B : κ → Matrix n n ℂ)
    (hleg : ∀ W : Matrix n n ℂ, (∀ t, W * B t = 0) → W = 0)
    (h : ∀ g, ∃ W : Matrix n n ℂ, ∀ t, ∑ t', L g t t' • B t' = W * B t) :
    ∃ ρ : G →* Matrix n n ℂ, ∀ g t, ∑ t', L g t t' • B t' = ρ g⁻¹ * B t := by
  obtain ⟨ρ, hρ⟩ := exists_monoidHom_of_linkTensor_mul L (fun t ↦ (B t).transpose)
    (fun W hW ↦ Matrix.transpose_eq_zero.mp (hleg _ fun t ↦ Matrix.transpose_injective
      (by simpa using hW t)))
    fun g ↦ (h g).elim fun W hW ↦ ⟨W.transpose, fun t ↦ by
      simpa [Matrix.transpose_sum] using congrArg Matrix.transpose (hW t)⟩
  exact ⟨⟨⟨fun g ↦ (ρ g⁻¹).transpose, by simp⟩, fun g g' ↦ by simp⟩, fun g t ↦
    Matrix.transpose_injective (by simpa [Matrix.transpose_sum] using hρ g t)⟩

end Representation

/-! ### Gauge transformations at one end of a link -/

section Gauge

variable [Fintype V] [Fintype E] [∀ e, Fintype (D e)]
  [∀ v, Fintype (P v)] [∀ e, Fintype (K e)] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)]
  {G : Type*} [Group G]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [∀ e, Fintype (D e)] in
/-- The operators of a gauge transformation on the sites of the barycentric subdivision are
invertible: the inverse that `IsInjectiveRegion.transform` needs. -/
theorem siteOp_gauge_inv (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (k : V → G) (x : V ⊕ E) :
    siteOp (fun v ↦ Q v (k v)⁻¹) (fun e ↦ Rk e (k (Λ.dst e))⁻¹ * Lk e (k (Λ.src e))⁻¹) x *
      siteOp (fun v ↦ Q v (k v)) (fun e ↦ Lk e (k (Λ.src e)) * Rk e (k (Λ.dst e))) x = 1 := by
  cases x with
  | inl v =>
    change Q v (k v)⁻¹ * Q v (k v) = 1
    simp [← map_mul]
  | inr e =>
    change Rk e (k (Λ.dst e))⁻¹ * Lk e (k (Λ.src e))⁻¹ *
      (Lk e (k (Λ.src e)) * Rk e (k (Λ.dst e))) = 1
    rw [mul_assoc, ← mul_assoc (Lk e _), ← map_mul]
    simp [← map_mul]

/-- **The core statement for a gauge transformation.** Let `k` be a gauge transformation that is
trivial outside the region `Rg` and on every link outside `Rg` except `e₀`, and let `Rg` and `Rs`
be as in `exists_linkEntry_of_gpeps_eq`, both injective. If the state is nonzero and invariant
under `k`, then the transformation of the link `e₀` moves into one matrix on its virtual leg at
`Rg`. Source: arXiv:2410.18947, proof of `thm:1`, lines 871–938. -/
theorem exists_linkEntry_of_gaugeOp_eq {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {e₀ : E} {bg : Bool}
    {Rg Rs : Finset (V ⊕ E)} (hdisj : Disjoint Rg Rs) (hg : Sum.inr e₀ ∉ Rg)
    (hs : Sum.inr e₀ ∉ Rs) (hgv : endSite Λ (e₀, bg) ∈ Rg) (hsv : endSite Λ (e₀, !bg) ∈ Rs)
    (hinjg : IsInjectiveRegion Λ D A B Rg) (hinjs : IsInjectiveRegion Λ D A B Rs)
    (hΨ : gpeps Λ D A B ≠ 0) (k : V → G) (hk : ∀ v, Sum.inl v ∉ Rg → k v = 1)
    (hkl : ∀ e, e ≠ e₀ → Sum.inr e ∉ Rg → k (Λ.src e) = 1 ∧ k (Λ.dst e) = 1)
    (hinv : gaugeOp Λ Q Lk Rk k (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ W : Matrix (D e₀) (D e₀) ℂ, ∀ t x y,
      linkEntry bg (∑ t', (Lk e₀ (k (Λ.src e₀)) * Rk e₀ (k (Λ.dst e₀))) t t' • B e₀ t') x y =
        ∑ z, W x z * linkEntry bg (B e₀ t) z y := by
  refine exists_linkEntry_of_gpeps_eq hdisj hg hs hgv hsv (fun v hv ↦ ?_) (fun e he heg ↦ ?_)
    (IsInjectiveRegion.transform Λ D hinjg _ _ _ fun x _ ↦ siteOp_gauge_inv Q Lk Rk k x)
    hinjs hΨ ?_
  · funext η s
    simp [hk v hv, Matrix.one_apply]
  · funext t
    simp [(hkl e he heg).1, (hkl e he heg).2, Matrix.one_apply]
  · rw [← applyProduct_gpeps_eq, ← gaugeOp_eq_applyProduct]
    exact hinv

/-- **`thm:1` at the target of a link.** Let `Rt` and `Ro` be disjoint injective regions
containing the target and the source of `e₀` but not `e₀`, with `Rt` containing every other link
at the target of `e₀`. If the state is nonzero and invariant under the gauge transformation by
`g` at the target of `e₀`, then `Σ_τ' Rk(g)_{ττ'} B(τ') = W B(τ)` for one matrix `W`. Source:
arXiv:2410.18947, `thm:1` (lines 853–870) and its proof (lines 871–938), with `Rk` the
transformation `L_e` of the source. -/
theorem exists_mul_linkTensor_of_gaugeOp_eq
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {e₀ : E} {Rt Ro : Finset (V ⊕ E)}
    (hdisj : Disjoint Rt Ro) (ht : Sum.inr e₀ ∉ Rt) (ho : Sum.inr e₀ ∉ Ro)
    (htv : Sum.inl (Λ.dst e₀) ∈ Rt) (hov : Sum.inl (Λ.src e₀) ∈ Ro)
    (hnbhd : ∀ e, e ≠ e₀ → (Λ.src e = Λ.dst e₀ ∨ Λ.dst e = Λ.dst e₀) → Sum.inr e ∈ Rt)
    (hinjt : IsInjectiveRegion Λ D A B Rt) (hinjo : IsInjectiveRegion Λ D A B Ro)
    (hΨ : gpeps Λ D A B ≠ 0) (g : G)
    (hinv : gaugeOp Λ Q Lk Rk (Pi.mulSingle (Λ.dst e₀) g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ W : Matrix (D e₀) (D e₀) ℂ, ∀ t, ∑ t', Rk e₀ g t t' • B e₀ t' = W * B e₀ t := by
  have hne : Λ.src e₀ ≠ Λ.dst e₀ := fun h ↦
    Finset.disjoint_left.mp hdisj htv (by rw [← h]; exact hov)
  have hk : ∀ v, v ≠ Λ.dst e₀ → (Pi.mulSingle (Λ.dst e₀) g : V → G) v = 1 := fun _ h ↦
    Pi.mulSingle_eq_of_ne h _
  obtain ⟨W, hW⟩ := exists_linkEntry_of_gaugeOp_eq (bg := true) Q Lk Rk hdisj ht ho htv hov
    hinjt hinjo hΨ _ (fun v hv ↦ hk v fun h ↦ hv (by rwa [h]))
    (fun e he heg ↦ ⟨hk _ fun h ↦ heg (hnbhd e he (.inl h)),
      hk _ fun h ↦ heg (hnbhd e he (.inr h))⟩) hinv
  exact ⟨W, fun t ↦ Matrix.ext fun x y ↦ by
    rw [Matrix.mul_apply]; simpa [linkEntry, hne] using hW t x y⟩

/-- **`thm:1` at the source of a link.** Let `Ro` and `Rt` be disjoint injective regions
containing the source and the target of `e₀` but not `e₀`, with `Ro` containing every other link
at the source of `e₀`. If the state is nonzero and invariant under the gauge transformation by
`g` at the source of `e₀`, then `Σ_τ' Lk(g)_{ττ'} B(τ') = B(τ) W` for one matrix `W`. Source:
arXiv:2410.18947, `thm:1` (lines 853–870) and its proof (lines 871–938), with `Lk` the
transformation `R_e` of the source. -/
theorem exists_linkTensor_mul_of_gaugeOp_eq
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {e₀ : E} {Ro Rt : Finset (V ⊕ E)}
    (hdisj : Disjoint Ro Rt) (ho : Sum.inr e₀ ∉ Ro) (ht : Sum.inr e₀ ∉ Rt)
    (hov : Sum.inl (Λ.src e₀) ∈ Ro) (htv : Sum.inl (Λ.dst e₀) ∈ Rt)
    (hnbhd : ∀ e, e ≠ e₀ → (Λ.src e = Λ.src e₀ ∨ Λ.dst e = Λ.src e₀) → Sum.inr e ∈ Ro)
    (hinjo : IsInjectiveRegion Λ D A B Ro) (hinjt : IsInjectiveRegion Λ D A B Rt)
    (hΨ : gpeps Λ D A B ≠ 0) (g : G)
    (hinv : gaugeOp Λ Q Lk Rk (Pi.mulSingle (Λ.src e₀) g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ W : Matrix (D e₀) (D e₀) ℂ, ∀ t, ∑ t', Lk e₀ g t t' • B e₀ t' = B e₀ t * W := by
  have hne : Λ.dst e₀ ≠ Λ.src e₀ := fun h ↦
    Finset.disjoint_left.mp hdisj hov (by rw [← h]; exact htv)
  have hk : ∀ v, v ≠ Λ.src e₀ → (Pi.mulSingle (Λ.src e₀) g : V → G) v = 1 := fun _ h ↦
    Pi.mulSingle_eq_of_ne h _
  obtain ⟨W, hW⟩ := exists_linkEntry_of_gaugeOp_eq (bg := false) Q Lk Rk hdisj ho ht hov htv
    hinjo hinjt hΨ _ (fun v hv ↦ hk v fun h ↦ hv (by rwa [h]))
    (fun e he heg ↦ ⟨hk _ fun h ↦ heg (hnbhd e he (.inl h)),
      hk _ fun h ↦ heg (hnbhd e he (.inr h))⟩) hinv
  exact ⟨W.transpose, fun t ↦ Matrix.ext fun y x ↦ by
    rw [Matrix.mul_apply]; simpa [linkEntry, hne, mul_comm] using hW t x y⟩

/-- **The representation at the target of a link** (`thm:1` with `eqB`): under the hypotheses of
`exists_mul_linkTensor_of_gaugeOp_eq` for every group element, and if the link matrices of `e₀`
are injective on the leg at the target, `Σ_τ' Rk(g)_{ττ'} B(τ') = ρ(g)⁻¹ B(τ)` for a
representation `ρ`, the `V_{e^t}` of the source. Source: arXiv:2410.18947, `thm:1` and
`eqB` (lines 446–459), with leg injectivity from `def:lri` (lines 201–229). -/
theorem exists_rep_mul_linkTensor_of_gaugeOp_eq [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {e₀ : E} {Rt Ro : Finset (V ⊕ E)}
    (hdisj : Disjoint Rt Ro) (ht : Sum.inr e₀ ∉ Rt) (ho : Sum.inr e₀ ∉ Ro)
    (htv : Sum.inl (Λ.dst e₀) ∈ Rt) (hov : Sum.inl (Λ.src e₀) ∈ Ro)
    (hnbhd : ∀ e, e ≠ e₀ → (Λ.src e = Λ.dst e₀ ∨ Λ.dst e = Λ.dst e₀) → Sum.inr e ∈ Rt)
    (hinjt : IsInjectiveRegion Λ D A B Rt) (hinjo : IsInjectiveRegion Λ D A B Ro)
    (hΨ : gpeps Λ D A B ≠ 0)
    (hinv : ∀ g, gaugeOp Λ Q Lk Rk (Pi.mulSingle (Λ.dst e₀) g) (gpeps Λ D A B) = gpeps Λ D A B)
    (hleg : ∀ W : Matrix (D e₀) (D e₀) ℂ, (∀ t, W * B e₀ t = 0) → W = 0) :
    ∃ ρ : G →* Matrix (D e₀) (D e₀) ℂ, ∀ g t, ∑ t', Rk e₀ g t t' • B e₀ t' = ρ g⁻¹ * B e₀ t :=
  exists_monoidHom_of_mul_linkTensor (Rk e₀) (B e₀) hleg fun g ↦
    exists_mul_linkTensor_of_gaugeOp_eq Q Lk Rk hdisj ht ho htv hov hnbhd hinjt hinjo hΨ g
      (hinv g)

/-- **The representation at the source of a link** (`thm:1` with `eqB`): under the hypotheses of
`exists_linkTensor_mul_of_gaugeOp_eq` for every group element, and if the link matrices of `e₀`
are injective on the leg at the source, `Σ_τ' Lk(g)_{ττ'} B(τ') = B(τ) ρ(g)` for a
representation `ρ`, the `V_{e^o}` of the source. Source: arXiv:2410.18947, `thm:1` and
`eqB` (lines 446–459), with leg injectivity from `def:lri` (lines 201–229). -/
theorem exists_rep_linkTensor_mul_of_gaugeOp_eq [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {e₀ : E} {Ro Rt : Finset (V ⊕ E)}
    (hdisj : Disjoint Ro Rt) (ho : Sum.inr e₀ ∉ Ro) (ht : Sum.inr e₀ ∉ Rt)
    (hov : Sum.inl (Λ.src e₀) ∈ Ro) (htv : Sum.inl (Λ.dst e₀) ∈ Rt)
    (hnbhd : ∀ e, e ≠ e₀ → (Λ.src e = Λ.src e₀ ∨ Λ.dst e = Λ.src e₀) → Sum.inr e ∈ Ro)
    (hinjo : IsInjectiveRegion Λ D A B Ro) (hinjt : IsInjectiveRegion Λ D A B Rt)
    (hΨ : gpeps Λ D A B ≠ 0)
    (hinv : ∀ g, gaugeOp Λ Q Lk Rk (Pi.mulSingle (Λ.src e₀) g) (gpeps Λ D A B) = gpeps Λ D A B)
    (hleg : ∀ W : Matrix (D e₀) (D e₀) ℂ, (∀ t, B e₀ t * W = 0) → W = 0) :
    ∃ ρ : G →* Matrix (D e₀) (D e₀) ℂ, ∀ g t, ∑ t', Lk e₀ g t t' • B e₀ t' = B e₀ t * ρ g :=
  exists_monoidHom_of_linkTensor_mul (Lk e₀) (B e₀) hleg fun g ↦
    exists_linkTensor_mul_of_gaugeOp_eq Q Lk Rk hdisj ho ht hov htv hnbhd hinjo hinjt hΨ g
      (hinv g)

end Gauge

end PEPS

end LGT
