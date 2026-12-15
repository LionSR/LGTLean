/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.BlockedRegion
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

**Scope restriction (finite virtual and physical alphabets):** as in
`LGT.PEPS.gaugeOp_gpeps`; see `docs/paper-gaps/zb15_finite_alphabets.tex`.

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

The vertex relation `eq:13` (Theorem `thm:2`, lines 955–997) is not formalized here: its proof
needs the injectivity of unions of injective regions (`lem:union-injective`, cited without proof)
and left and right injective link tensors.
-/

open TNLean.Network.DependentBondNetwork

namespace LGT

namespace PEPS

universe u

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {D : E → Type*}
  {P : V → Type u} {K : E → Type u}

/-- A physical configuration of all the sites of the barycentric subdivision. -/
abbrev SiteConfig (P : V → Type u) (K : E → Type u) := (x : V ⊕ E) → SitePhys P K x

/-- The physical configuration `ω` with the configuration `φ` on the region `R`. -/
def override (ω : SiteConfig P K) (R : Finset (V ⊕ E))
    (φ : RegionPhys P K R) : SiteConfig P K :=
  fun x ↦ if h : x ∈ R then φ ⟨x, h⟩ else ω x

theorem restrict_override (ω : SiteConfig P K) (R : Finset (V ⊕ E)) (φ : RegionPhys P K R) :
    (fun x : {x // x ∈ R} ↦ override ω R φ x.1) = φ := by
  funext x
  simp [override, x.2]

theorem restrict_override_of_disjoint (ω : SiteConfig P K) {R R' : Finset (V ⊕ E)}
    (h : Disjoint R R') (φ : RegionPhys P K R) :
    (fun x : {x // x ∈ R'} ↦ override ω R φ x.1) = fun x : {x // x ∈ R'} ↦ ω x.1 := by
  funext x
  have hx : x.1 ∉ R := Finset.disjoint_right.mp h x.2
  simp [override, hx]

theorem override_apply_of_notMem (ω : SiteConfig P K) {R : Finset (V ⊕ E)} (φ : RegionPhys P K R)
    {x : V ⊕ E} (hx : x ∉ R) : override ω R φ x = ω x := by
  simp [override, hx]

section Finite

variable [Fintype V] [Fintype E]

omit [Fintype V] in
/-- **Inverting an injective region.** If two functions `C, C'` of the configuration outside an
injective region give the same contraction with its blocked tensor at every configuration, they
agree. Source: arXiv:2410.18947, `eq:25` (lines 236–241). -/
theorem eq_of_isInjectiveRegion [∀ e, Fintype (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} {R : Finset (V ⊕ E)}
    (hinj : IsInjectiveRegion Λ D A B R) {C C' : SiteConfig P K → BoundaryConfig Λ D R → ℂ}
    (hC : ∀ ω φ, C (override ω R φ) = C ω) (hC' : ∀ ω φ, C' (override ω R φ) = C' ω)
    (h : ∀ ω, ∑ γ, blocked Λ D A B R (fun x ↦ ω x.1) γ * C' ω γ =
      ∑ γ, blocked Λ D A B R (fun x ↦ ω x.1) γ * C ω γ) : C' = C := by
  funext ω
  refine hinj (funext fun φ ↦ ?_)
  have hφ := h (override ω R φ)
  rw [restrict_override, hC, hC'] at hφ
  simpa only [mul_comm] using hφ

/-! ### The four parts around a link -/

/-- The partition of the sites into the region `Rg` around one end of the link `e₀`, the region
`Rs` around its other end, the remaining sites, and the link. -/
def parts (Rg Rs : Finset (V ⊕ E)) (e₀ : E) : Fin 4 → Finset (V ⊕ E) :=
  ![Rg, Rs, Finset.univ.filter (fun x ↦ x ∉ Rg ∧ x ∉ Rs ∧ x ≠ .inr e₀), {.inr e₀}]

theorem parts_partition {Rg Rs : Finset (V ⊕ E)} {e₀ : E} (hdisj : Disjoint Rg Rs)
    (hg : Sum.inr e₀ ∉ Rg) (hs : Sum.inr e₀ ∉ Rs) (x : V ⊕ E) :
    ∃! i, x ∈ parts Rg Rs e₀ i := by
  by_cases h0 : x ∈ Rg
  · have h1 : x ∉ Rs := Finset.disjoint_left.mp hdisj h0
    refine ⟨0, h0, fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [parts]
  by_cases h1 : x ∈ Rs
  · refine ⟨1, h1, fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [parts]
  by_cases h3 : x = .inr e₀
  · subst h3
    refine ⟨3, by simp [parts], fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [parts]
  · refine ⟨2, by simp [parts, h0, h1, h3], fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [parts]

/-- Every endpoint cut by the four parts lies on the boundary of `Rg` or of `Rs`. -/
theorem isBoundary_of_isCut_parts {Rg Rs : Finset (V ⊕ E)} {e₀ : E} {bg : Bool}
    (hgv : endSite Λ (e₀, bg) ∈ Rg) (hsv : endSite Λ (e₀, !bg) ∈ Rs) {p : Endpoint E}
    (hp : IsCut Λ (parts Rg Rs e₀) p) : IsBoundary Λ Rg p ∨ IsBoundary Λ Rs p := by
  have h0 : ¬ IsInner Λ Rg p := hp 0
  have h1 : ¬ IsInner Λ Rs p := hp 1
  have h2 : ¬ IsInner Λ (parts Rg Rs e₀ 2) p := hp 2
  by_cases hg : Sum.inr p.1 ∈ Rg ∨ endSite Λ p ∈ Rg
  · exact .inl ⟨hg, h0⟩
  by_cases hs : Sum.inr p.1 ∈ Rs ∨ endSite Λ p ∈ Rs
  · exact .inr ⟨hs, h1⟩
  exfalso
  rw [not_or] at hg hs
  by_cases he : p.1 = e₀
  · obtain ⟨e, b⟩ := p
    simp only at he
    subst he
    cases b <;> cases bg <;> simp_all
  · apply h2
    refine ⟨?_, ?_⟩
    · simp [parts, hg.1, hs.1, he]
    · change endSite Λ p ∈ Finset.univ.filter _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hg.2, hs.2, by simp [endSite]⟩

end Finite

/-- The entry of a link matrix read from the end where a transformation acts: the row index at
the target (`true`) or the column index at the source (`false`) comes first. -/
def linkEntry {n : Type*} : Bool → Matrix n n ℂ → n → n → ℂ
  | true, M, a, b => M a b
  | false, M, a, b => M b a

/-- Splitting a sum over a filter according to the value of `g`. -/
theorem sum_filter_and_mul {Γ κ : Type*} [Fintype κ] [DecidableEq κ] (s : Finset Γ)
    (p : Γ → Prop) [DecidablePred p] (g : Γ → κ) (f : Γ → ℂ) (h : κ → ℂ) :
    ∑ x ∈ s.filter p, f x * h (g x) =
      ∑ j, (∑ x ∈ s.filter (fun x ↦ p x ∧ g x = j), f x) * h j := by
  rw [← Finset.sum_fiberwise (s.filter p) g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.filter_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(Finset.mem_filter.mp hx).2.2]

/-! ### The core statement -/

section Core

variable [Fintype V] [Fintype E] [∀ e, Fintype (D e)]

variable (Λ D) in
/-- The blocked tensor of the part `i` of `parts Rg Rs e₀`, at the physical configuration `ω`
and the cut labels `γ`. -/
noncomputable def partTensor (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) {Rg Rs : Finset (V ⊕ E)} {e₀ : E}
    (hR : ∀ x, ∃! i, x ∈ parts Rg Rs e₀ i) (i : Fin 4) (ω : SiteConfig P K)
    (γ : CutConfig Λ D (parts Rg Rs e₀)) : ℂ :=
  blocked Λ D A B (parts Rg Rs e₀ i) (fun x ↦ ω x.1) (restrictCut hR γ i)

theorem partTensor_three (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) {Rg Rs : Finset (V ⊕ E)} {e₀ : E} (bg : Bool)
    (hR : ∀ x, ∃! i, x ∈ parts Rg Rs e₀ i) (ω : SiteConfig P K)
    (γ : CutConfig Λ D (parts Rg Rs e₀)) (hcg : IsCut Λ (parts Rg Rs e₀) (e₀, bg))
    (hcs : IsCut Λ (parts Rg Rs e₀) (e₀, !bg)) :
    partTensor Λ D A B hR 3 ω γ =
      linkEntry bg (B e₀ (ω (.inr e₀))) (γ ⟨(e₀, bg), hcg⟩) (γ ⟨(e₀, !bg), hcs⟩) := by
  refine (blocked_singleton_inr Λ D A B e₀ _ _).trans ?_
  cases bg <;> rfl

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
  have hjg : endSite Λ (e₀, bg) ∉ parts Rg Rs e₀ 2 := by simp [parts, hgv]
  have hjs : endSite Λ (e₀, !bg) ∉ parts Rg Rs e₀ 2 := by simp [parts, hsv]
  have hje : (Sum.inr e₀ : V ⊕ E) ∉ parts Rg Rs e₀ 2 := by simp [parts]
  have hmem2 : ∀ x, x ∈ parts Rg Rs e₀ 2 ↔ x ∉ Rg ∧ x ∉ Rs ∧ x ≠ .inr e₀ := fun x ↦ by
    simp [parts]
  -- the labels of the link at its two ends
  let qg : {p // IsBoundary Λ (parts Rg Rs e₀ 0) p} := ⟨(e₀, bg), Or.inr hgv, fun h ↦ hg h.1⟩
  let qs : {p // IsBoundary Λ (parts Rg Rs e₀ 1) p} := ⟨(e₀, !bg), Or.inr hsv, fun h ↦ hs h.1⟩
  let pg : {p // IsCut Λ (parts Rg Rs e₀) p} := ⟨qg.1, isCut_of_isBoundary hR qg.2⟩
  let ps : {p // IsCut Λ (parts Rg Rs e₀) p} := ⟨qs.1, isCut_of_isBoundary hR qs.2⟩
  have hps : ps ≠ pg := fun h ↦ by
    have := congrArg (fun p : {p // IsCut Λ (parts Rg Rs e₀) p} ↦ p.1.2) h
    cases bg <;> simp [ps, pg, qs, qg] at this
  have hps0 : ¬ IsBoundary Λ (parts Rg Rs e₀ 0) ps.1 := fun h ↦ by
    rcases h.1 with h | h
    · exact hg h
    · exact hsRg h
  have hps2 : ¬ IsBoundary Λ (parts Rg Rs e₀ 2) ps.1 := fun h ↦ by
    rcases h.1 with h | h
    · exact hje h
    · exact hjs h
  have hpg2 : ¬ IsBoundary Λ (parts Rg Rs e₀ 2) pg.1 := fun h ↦ by
    rcases h.1 with h | h
    · exact hje h
    · exact hjg h
  -- the state as a contraction of the four parts
  have hglue : ∀ (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (ω : SiteConfig P K),
      gpeps Λ D A B (fun v ↦ ω (.inl v)) (fun e ↦ ω (.inr e)) =
        ∑ γ, partTensor Λ D A B hR 1 ω γ * (partTensor Λ D A B hR 0 ω γ *
          partTensor Λ D A B hR 2 ω γ * partTensor Λ D A B hR 3 ω γ) := by
    intro A B ω
    rw [gpeps_eq_sum_prod_blocked Λ D _ hR]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Fin.prod_univ_four]
    simp only [partTensor]
    ring
  have hT1 : partTensor Λ D A' B' hR 1 = partTensor Λ D A B hR 1 := by
    funext ω γ
    simp only [partTensor]
    rw [blocked_congr Λ D (R := parts Rg Rs e₀ 1)
      (fun v hv ↦ hA v (Finset.disjoint_right.mp hdisj hv))
      (fun e he ↦ hB e (fun h ↦ hs (h ▸ he)) (Finset.disjoint_right.mp hdisj he))]
  have hT2 : partTensor Λ D A' B' hR 2 = partTensor Λ D A B hR 2 := by
    funext ω γ
    simp only [partTensor]
    rw [blocked_congr Λ D (R := parts Rg Rs e₀ 2) (fun v hv ↦ hA v ((hmem2 _).1 hv).1)
      (fun e he ↦ hB e (fun h ↦ ((hmem2 _).1 he).2.2 (by rw [h])) ((hmem2 _).1 he).1)]
  have hT3 : ∀ (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B : (e : E) → K e → Matrix (D e) (D e) ℂ) ω γ,
      partTensor Λ D A B hR 3 ω γ = linkEntry bg (B e₀ (ω (.inr e₀))) (γ pg) (γ ps) :=
    fun A B ω γ ↦ partTensor_three A B bg hR ω γ _ _
  -- the transformation acts on neither `Rs`, nor the rest, nor `e₀` apart from its matrix
  have hov : ∀ (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (i : Fin 4) (R : Finset (V ⊕ E))
      (_ : Disjoint R (parts Rg Rs e₀ i)) (ω : SiteConfig P K) (φ : RegionPhys P K R),
      partTensor Λ D A B hR i (override ω R φ) = partTensor Λ D A B hR i ω := by
    intro A B i R hRi ω φ
    funext γ
    simp only [partTensor]
    rw [restrict_override_of_disjoint ω hRi φ]
  have hupd : ∀ (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (i : Fin 4)
      (_ : (Sum.inr e₀ : V ⊕ E) ∉ parts Rg Rs e₀ i) (ω : SiteConfig P K) (k : K e₀),
      partTensor Λ D A B hR i (Function.update ω (.inr e₀) k) = partTensor Λ D A B hR i ω := by
    intro A B i hi ω k
    funext γ
    simp only [partTensor]
    congr 1
    funext x
    exact Function.update_of_ne (fun h ↦ hi (by rw [← h]; exact x.2)) _ _
  have hd12 : Disjoint (parts Rg Rs e₀ 1) (parts Rg Rs e₀ 2) :=
    Finset.disjoint_left.mpr fun x hx h2 ↦ ((hmem2 x).1 h2).2.1 hx
  have hd02 : Disjoint (parts Rg Rs e₀ 0) (parts Rg Rs e₀ 2) :=
    Finset.disjoint_left.mpr fun x hx h2 ↦ ((hmem2 x).1 h2).1 hx
  have hd13 : Disjoint (parts Rg Rs e₀ 1) (parts Rg Rs e₀ 3) :=
    Finset.disjoint_singleton_right.mpr hs
  -- inverting the blocked tensor of `Rs`
  have hfib : ∀ (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (f : CutConfig Λ D (parts Rg Rs e₀) → ℂ)
      (ω : SiteConfig P K),
      ∑ γ, partTensor Λ D A B hR 1 ω γ * f γ =
        ∑ γ1, blocked Λ D A B (parts Rg Rs e₀ 1) (fun x ↦ ω x.1) γ1 *
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ restrictCut hR γ 1 = γ1), f γ := by
    intro A B f ω
    rw [← Finset.sum_fiberwise Finset.univ (fun γ ↦ restrictCut hR γ 1)]
    refine Finset.sum_congr rfl fun γ1 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    simp only [partTensor, (Finset.mem_filter.mp hγ).2]
  have hC : (fun ω γ1 ↦ ∑ γ ∈ Finset.univ.filter (fun γ ↦ restrictCut hR γ 1 = γ1),
        partTensor Λ D A' B' hR 0 ω γ * partTensor Λ D A B hR 2 ω γ *
          partTensor Λ D A' B' hR 3 ω γ) =
      (fun ω γ1 ↦ ∑ γ ∈ Finset.univ.filter (fun γ ↦ restrictCut hR γ 1 = γ1),
        partTensor Λ D A B hR 0 ω γ * partTensor Λ D A B hR 2 ω γ *
          partTensor Λ D A B hR 3 ω γ) := by
    refine eq_of_isInjectiveRegion (R := parts Rg Rs e₀ 1) hinjs (fun ω φ ↦ ?_) (fun ω φ ↦ ?_)
      fun ω ↦ ?_
    · simp only [hov A B 0 (parts Rg Rs e₀ 1) hdisj.symm, hov A B 2 _ hd12,
        hov A B 3 _ hd13]
    · simp only [hov A' B' 0 (parts Rg Rs e₀ 1) hdisj.symm, hov A B 2 _ hd12,
        hov A' B' 3 _ hd13]
    · have h := congrFun (congrFun heq (fun v ↦ ω (.inl v))) (fun e ↦ ω (.inr e))
      rw [hglue, hglue, hT1, hT2, hfib, hfib] at h
      exact h
  -- the remaining identity is linear in the column of the link matrix
  have hY : ∀ (T : SiteConfig P K → CutConfig Λ D (parts Rg Rs e₀) → ℂ)
      (Bm : K e₀ → Matrix (D e₀) (D e₀) ℂ) (ω : SiteConfig P K)
      (γ1 : BoundaryConfig Λ D (parts Rg Rs e₀ 1)),
      ∑ γ ∈ Finset.univ.filter (fun γ ↦ restrictCut hR γ 1 = γ1),
          T ω γ * linkEntry bg (Bm (ω (.inr e₀))) (γ pg) (γ ps) =
        ∑ a : D e₀, (∑ γ ∈ Finset.univ.filter
          (fun γ ↦ restrictCut hR γ 1 = γ1 ∧ (γ pg : D e₀) = a), T ω γ) *
            linkEntry bg (Bm (ω (.inr e₀))) a (γ1 qs) := by
    intro T Bm ω γ1
    have hc : ∀ γ ∈ Finset.univ.filter (fun γ ↦ restrictCut hR γ 1 = γ1),
        T ω γ * linkEntry bg (Bm (ω (.inr e₀))) (γ pg) (γ ps) =
          T ω γ * linkEntry bg (Bm (ω (.inr e₀))) (γ pg) (γ1 qs) := by
      intro γ hγ
      rw [← (Finset.mem_filter.mp hγ).2]
      rfl
    rw [Finset.sum_congr rfl hc]
    exact sum_filter_and_mul Finset.univ (fun γ ↦ restrictCut hR γ 1 = γ1)
      (fun γ ↦ (γ pg : D e₀)) (T ω) (fun a ↦ linkEntry bg (Bm (ω (.inr e₀))) a (γ1 qs))
  have hmain : ∀ ω γ1, ∑ a : D e₀, (∑ γ ∈ Finset.univ.filter
        (fun γ ↦ restrictCut hR γ 1 = γ1 ∧ (γ pg : D e₀) = a),
          partTensor Λ D A' B' hR 0 ω γ * partTensor Λ D A B hR 2 ω γ) *
            linkEntry bg (B' e₀ (ω (.inr e₀))) a (γ1 qs) =
      ∑ a : D e₀, (∑ γ ∈ Finset.univ.filter
        (fun γ ↦ restrictCut hR γ 1 = γ1 ∧ (γ pg : D e₀) = a),
          partTensor Λ D A B hR 0 ω γ * partTensor Λ D A B hR 2 ω γ) *
            linkEntry bg (B e₀ (ω (.inr e₀))) a (γ1 qs) := by
    intro ω γ1
    have h := congrFun (congrFun hC ω) γ1
    simp only [hT3] at h
    rw [hY (fun ω γ ↦ partTensor Λ D A' B' hR 0 ω γ * partTensor Λ D A B hR 2 ω γ),
      hY (fun ω γ ↦ partTensor Λ D A B hR 0 ω γ * partTensor Λ D A B hR 2 ω γ)] at h
    exact h
  -- the coefficients depend neither on the configuration of `e₀` nor on the label at `Rs`
  have hYk : ∀ (A₀ : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B₀ : (e : E) → K e → Matrix (D e) (D e) ℂ) (ω : SiteConfig P K) (k : K e₀)
      (γ1 : BoundaryConfig Λ D (parts Rg Rs e₀ 1)) (a : D e₀),
      ∑ γ ∈ Finset.univ.filter (fun γ ↦ restrictCut hR γ 1 = γ1 ∧ (γ pg : D e₀) = a),
        partTensor Λ D A₀ B₀ hR 0 (Function.update ω (.inr e₀) k) γ *
          partTensor Λ D A B hR 2 (Function.update ω (.inr e₀) k) γ =
      ∑ γ ∈ Finset.univ.filter (fun γ ↦ restrictCut hR γ 1 = γ1 ∧ (γ pg : D e₀) = a),
        partTensor Λ D A₀ B₀ hR 0 ω γ * partTensor Λ D A B hR 2 ω γ := by
    intro A₀ B₀ ω k γ1 a
    rw [hupd A₀ B₀ 0 hg, hupd A B 2 hje]
  have hTb : ∀ (A₀ : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B₀ : (e : E) → K e → Matrix (D e) (D e) ℂ) (i : Fin 4)
      (_ : ¬ IsBoundary Λ (parts Rg Rs e₀ i) ps.1) (ω : SiteConfig P K)
      (γ : CutConfig Λ D (parts Rg Rs e₀)) (b : D e₀),
      partTensor Λ D A₀ B₀ hR i ω (Function.update γ ps b) = partTensor Λ D A₀ B₀ hR i ω γ := by
    intro A₀ B₀ i hi ω γ b
    simp only [partTensor]
    rw [restrictCut_update_of_not hR γ ps b i hi]
  have hYb : ∀ (A₀ : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
      (B₀ : (e : E) → K e → Matrix (D e) (D e) ℂ) (ω : SiteConfig P K)
      (γ1 : BoundaryConfig Λ D (parts Rg Rs e₀ 1)) (b a : D e₀),
      ∑ γ ∈ Finset.univ.filter
          (fun γ ↦ restrictCut hR γ 1 = Function.update γ1 qs b ∧ (γ pg : D e₀) = a),
        partTensor Λ D A₀ B₀ hR 0 ω γ * partTensor Λ D A B hR 2 ω γ =
      ∑ γ ∈ Finset.univ.filter (fun γ ↦ restrictCut hR γ 1 = γ1 ∧ (γ pg : D e₀) = a),
        partTensor Λ D A₀ B₀ hR 0 ω γ * partTensor Λ D A B hR 2 ω γ := by
    intro A₀ B₀ ω γ1 b a
    have key : ∀ b b' : D e₀, ∑ γ ∈ Finset.univ.filter
          (fun γ ↦ restrictCut hR γ 1 = Function.update γ1 qs b ∧ (γ pg : D e₀) = a),
          partTensor Λ D A₀ B₀ hR 0 ω γ * partTensor Λ D A B hR 2 ω γ =
        ∑ γ ∈ Finset.univ.filter
          (fun γ ↦ restrictCut hR γ 1 = Function.update γ1 qs b' ∧ (γ pg : D e₀) = a),
          partTensor Λ D A₀ B₀ hR 0 ω γ * partTensor Λ D A B hR 2 ω γ := by
      intro b b'
      have hmove : ∀ b b' : D e₀, ∀ γ ∈ Finset.univ.filter
          (fun γ ↦ restrictCut hR γ 1 = Function.update γ1 qs b ∧ (γ pg : D e₀) = a),
          Function.update γ ps b' ∈ Finset.univ.filter
            (fun γ ↦ restrictCut hR γ 1 = Function.update γ1 qs b' ∧ (γ pg : D e₀) = a) := by
        intro b b' γ hγ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
        refine ⟨?_, ?_⟩
        · rw [restrictCut_update hR γ 1 qs b', hγ.1, Function.update_idem]
        · rw [Function.update_of_ne hps.symm]
          exact hγ.2
      have hback : ∀ b b' : D e₀, ∀ γ ∈ Finset.univ.filter
          (fun γ ↦ restrictCut hR γ 1 = Function.update γ1 qs b ∧ (γ pg : D e₀) = a),
          Function.update (Function.update γ ps b') ps b = γ := by
        intro b b' γ hγ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
        have hb : γ ps = b := by
          have := congrFun hγ.1 qs
          rw [Function.update_self] at this
          exact this
        rw [Function.update_idem, ← hb, Function.update_eq_self]
      refine Finset.sum_nbij' (fun γ ↦ Function.update γ ps b')
        (fun γ ↦ Function.update γ ps b) (hmove b b') (hmove b' b) (hback b b')
        (hback b' b) fun γ _ ↦ ?_
      rw [hTb A₀ B₀ 0 hps0, hTb A B 2 hps2]
    rw [key b (γ1 qs), Function.update_eq_self]
  -- the coefficients span every vector: injectivity of the transformed region and `Ψ ≠ 0`
  have hspan : ∀ c : D e₀ → ℂ, (∀ ω γ1, ∑ a : D e₀, (∑ γ ∈ Finset.univ.filter
        (fun γ ↦ restrictCut hR γ 1 = γ1 ∧ (γ pg : D e₀) = a),
          partTensor Λ D A' B' hR 0 ω γ * partTensor Λ D A B hR 2 ω γ) * c a = 0) →
      c = 0 := by
    intro c hc
    funext a
    obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hΨ
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hσ
    let ω₀ : SiteConfig P K := fun x ↦ Sum.rec (motive := fun x ↦ SitePhys P K x) σ τ x
    have hω₀ : gpeps Λ D A B (fun v ↦ ω₀ (.inl v)) (fun e ↦ ω₀ (.inr e)) ≠ 0 := hτ
    rw [hglue] at hω₀
    obtain ⟨γ₀, -, hγ₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hω₀
    have h2 : partTensor Λ D A B hR 2 ω₀ γ₀ ≠ 0 := fun h ↦ hγ₀ (by rw [h]; ring)
    have hd : (fun γg : BoundaryConfig Λ D (parts Rg Rs e₀ 0) ↦
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ restrictCut hR γ 1 =
            restrictCut hR (Function.update γ₀ pg a) 1 ∧ restrictCut hR γ 0 = γg),
          partTensor Λ D A B hR 2 ω₀ γ * c (γ pg)) = 0 := by
      have hinjg' : IsInjectiveRegion Λ D A' B' (parts Rg Rs e₀ 0) := hinjg
      refine hinjg' (funext fun φ ↦ ?_)
      beta_reduce
      have h := hc (override ω₀ (parts Rg Rs e₀ 0) φ) (restrictCut hR (Function.update γ₀ pg a) 1)
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      rw [← h, ← sum_filter_and_mul Finset.univ
          (fun γ ↦ restrictCut hR γ 1 = restrictCut hR (Function.update γ₀ pg a) 1)
          (fun γ ↦ restrictCut hR γ 0) (fun γ ↦ partTensor Λ D A B hR 2 ω₀ γ * c (γ pg))
          (blocked Λ D A' B' (parts Rg Rs e₀ 0) φ),
        ← sum_filter_and_mul Finset.univ
          (fun γ ↦ restrictCut hR γ 1 = restrictCut hR (Function.update γ₀ pg a) 1)
          (fun γ ↦ (γ pg : D e₀))
          (fun γ ↦ partTensor Λ D A' B' hR 0 (override ω₀ (parts Rg Rs e₀ 0) φ) γ *
            partTensor Λ D A B hR 2 (override ω₀ (parts Rg Rs e₀ 0) φ) γ) c]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [hov A B 2 (parts Rg Rs e₀ 0) hd02]
      simp only [partTensor, restrict_override]
      ring
    have hd' := congrFun hd (restrictCut hR (Function.update γ₀ pg a) 0)
    simp only [Pi.zero_apply] at hd'
    rw [Finset.sum_eq_single_of_mem (Function.update γ₀ pg a) (by simp) fun γ hγ hne ↦ ?_]
      at hd'
    · rw [Function.update_self] at hd'
      have h2' : partTensor Λ D A B hR 2 ω₀ (Function.update γ₀ pg a) =
          partTensor Λ D A B hR 2 ω₀ γ₀ := by
        simp only [partTensor]
        rw [restrictCut_update_of_not hR γ₀ pg a 2 hpg2]
      rw [h2'] at hd'
      exact (mul_eq_zero.mp hd').resolve_left h2
    · exfalso
      apply hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      funext p
      rcases isBoundary_of_isCut_parts hgv hsv p.2 with hp | hp
      · exact congrFun hγ.2 ⟨p.1, hp⟩
      · exact congrFun hγ.1 ⟨p.1, hp⟩
  -- every column of `B'` is one matrix applied to the same column of `B`
  let Y' : Matrix (SiteConfig P K × BoundaryConfig Λ D (parts Rg Rs e₀ 1)) (D e₀) ℂ :=
    fun ξ a ↦ ∑ γ ∈ Finset.univ.filter
      (fun γ ↦ restrictCut hR γ 1 = ξ.2 ∧ (γ pg : D e₀) = a),
        partTensor Λ D A' B' hR 0 ξ.1 γ * partTensor Λ D A B hR 2 ξ.1 γ
  let Y : Matrix (SiteConfig P K × BoundaryConfig Λ D (parts Rg Rs e₀ 1)) (D e₀) ℂ :=
    fun ξ a ↦ ∑ γ ∈ Finset.univ.filter
      (fun γ ↦ restrictCut hR γ 1 = ξ.2 ∧ (γ pg : D e₀) = a),
        partTensor Λ D A B hR 0 ξ.1 γ * partTensor Λ D A B hR 2 ξ.1 γ
  have hker : LinearMap.ker (Matrix.mulVecLin Y') = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    refine hspan c fun ω γ1 ↦ ?_
    exact congrFun hc (ω, γ1)
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨LinearMap.toMatrix' (ℓ ∘ₗ Matrix.mulVecLin Y), fun k x y ↦ ?_⟩
  have hcol : Matrix.mulVec Y' (fun a ↦ linkEntry bg (B' e₀ k) a y) =
      Matrix.mulVec Y (fun a ↦ linkEntry bg (B e₀ k) a y) := by
    funext ξ
    obtain ⟨ω, γ1⟩ := ξ
    have h := hmain (Function.update ω (.inr e₀) k) (Function.update γ1 qs y)
    have hk : Function.update ω (.inr e₀) k (.inr e₀) = k := Function.update_self _ _ _
    have hy : Function.update γ1 qs y qs = y := Function.update_self _ _ _
    simp only [hYk, hYb, hk, hy] at h
    simpa only [Matrix.mulVec, dotProduct, Y', Y] using h
  calc linkEntry bg (B' e₀ k) x y
      = (ℓ ∘ₗ Matrix.mulVecLin Y') (fun a ↦ linkEntry bg (B' e₀ k) a y) x := by rw [hℓ]; rfl
    _ = ℓ (Matrix.mulVec Y (fun a ↦ linkEntry bg (B e₀ k) a y)) x := by
      rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, hcol]
    _ = _ := by
      rw [← Matrix.mulVecLin_apply, ← LinearMap.comp_apply, ← LinearMap.toMatrix'_mulVec]
      rfl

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
    calc B t * W (g * g') = ∑ t', L (g * g') t t' • B t' := (hW _ t).symm
      _ = ∑ t'', L g t t'' • ∑ t', L g' t'' t' • B t' := by
        simp_rw [map_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      _ = B t * (W g * W g') := by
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
  choose W hW using h
  have uniq : ∀ X Y : Matrix n n ℂ, (∀ t, X * B t = Y * B t) → X = Y := fun X Y hXY ↦
    sub_eq_zero.mp (hleg _ fun t ↦ by rw [Matrix.sub_mul, hXY t, sub_self])
  have hone : W 1 = 1 := uniq _ _ fun t ↦ by
    rw [← hW, map_one, Matrix.one_mul]
    simp [Matrix.one_apply]
  have hmul : ∀ g g', W (g * g') = W g' * W g := fun g g' ↦ uniq _ _ fun t ↦ by
    calc W (g * g') * B t = ∑ t', L (g * g') t t' • B t' := (hW _ t).symm
      _ = ∑ t'', L g t t'' • ∑ t', L g' t'' t' • B t' := by
        simp_rw [map_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      _ = W g' * W g * B t := by
        simp_rw [hW, ← Matrix.mul_smul, ← Matrix.mul_sum, hW, Matrix.mul_assoc]
  refine ⟨⟨⟨fun g ↦ W g⁻¹, by simp [hone]⟩, fun g g' ↦ ?_⟩, fun g t ↦ ?_⟩
  · simp only [mul_inv_rev, hmul]
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, inv_inv]
    exact hW g t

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
    rw [← map_mul, inv_mul_cancel, map_one]
  | inr e =>
    change Rk e (k (Λ.dst e))⁻¹ * Lk e (k (Λ.src e))⁻¹ *
      (Lk e (k (Λ.src e)) * Rk e (k (Λ.dst e))) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Lk e _), ← map_mul, inv_mul_cancel, map_one,
      Matrix.one_mul, ← map_mul, inv_mul_cancel, map_one]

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
  · rw [← applyProduct_gpeps_eq]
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
  have hk1 : ∀ v, v ≠ Λ.dst e₀ → (Pi.mulSingle (Λ.dst e₀) g : V → G) v = 1 := fun v hv ↦ by
    simp [hv]
  obtain ⟨W, hW⟩ := exists_linkEntry_of_gaugeOp_eq (bg := true) Q Lk Rk hdisj ht ho htv hov
    hinjt hinjo hΨ (Pi.mulSingle (Λ.dst e₀) g)
    (fun v hv ↦ hk1 v fun h ↦ hv (by rw [h]; exact htv))
    (fun e he heg ↦ ⟨hk1 _ fun h ↦ heg (hnbhd e he (Or.inl h)),
      hk1 _ fun h ↦ heg (hnbhd e he (Or.inr h))⟩) hinv
  refine ⟨W, fun t ↦ ?_⟩
  ext x y
  have h := hW t x y
  simp only [linkEntry, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne, map_one,
    Matrix.one_mul] at h
  rw [Matrix.mul_apply, h]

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
  have hk1 : ∀ v, v ≠ Λ.src e₀ → (Pi.mulSingle (Λ.src e₀) g : V → G) v = 1 := fun v hv ↦ by
    simp [hv]
  obtain ⟨W, hW⟩ := exists_linkEntry_of_gaugeOp_eq (bg := false) Q Lk Rk hdisj ho ht hov htv
    hinjo hinjt hΨ (Pi.mulSingle (Λ.src e₀) g)
    (fun v hv ↦ hk1 v fun h ↦ hv (by rw [h]; exact hov))
    (fun e he heg ↦ ⟨hk1 _ fun h ↦ heg (hnbhd e he (Or.inl h)),
      hk1 _ fun h ↦ heg (hnbhd e he (Or.inr h))⟩) hinv
  refine ⟨W.transpose, fun t ↦ ?_⟩
  ext y x
  have h := hW t x y
  simp only [linkEntry, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne, map_one,
    Matrix.mul_one] at h
  rw [Matrix.mul_apply, h]
  exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _

/-- **The representation at the target of a link** (`thm:1` with `eqB`): under the hypotheses of
`exists_mul_linkTensor_of_gaugeOp_eq` for every group element, and if the link matrices of `e₀`
are injective on the leg at the target, `Σ_τ' Rk(g)_{ττ'} B(τ') = ρ(g)⁻¹ B(τ)` for a
representation `ρ`, the `V_{e^t}` of the source. Source: arXiv:2410.18947, `thm:1` and
`eqB` (lines 456–459), with leg injectivity from `def:lri` (lines 201–229). -/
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
`eqB` (lines 456–459), with leg injectivity from `def:lri` (lines 201–229). -/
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
