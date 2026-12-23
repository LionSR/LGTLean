/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugeNecessity
import LGTLean.States.PEPS.RegionUnion

/-!
# Necessity of the vertex relation for gauge-invariant projected entangled pair states

Theorems `thm:1` and `thm:2` of Blanik, Garre-Rubio, Molnár, Pérez-García, Zohar and Cirac
(arXiv:2410.18947) for link tensors that are left and right injective (`def:lri`, lines
201–229), the setting of the proof of `thm:1` (lines 945–950).

* **`thm:1` under invertible neighbourhoods.** `LGT.PEPS.exists_mul_linkTensor_of_gaugeOp_eq`
  asks the region at the transformed end of `e₀` to contain every other link at that end. Here
  the regions are only those of `def:inj-nbhd` (lines 836–852): the links at the transformed end
  are added to the near region by `lem:injective` (`LGT.PEPS.IsInjectiveRegion.union_links`).
* **`thm:2`.** If every link at a vertex `v₀` has invertible neighbourhoods, the union `Λ_{v₀}`
  of the far regions is injective by `lem:union-injective` (`LGT.PEPS.IsInjectiveRegion.biUnion`),
  and so is `Λ_{v₀}` with the links at `v₀`. The gauge transformation at `v₀` moves, by `thm:1`,
  onto the virtual legs at `v₀`; inverting the blocked tensor of that region
  (`LGT.PEPS.vertexTensor_eq_of_gpeps_eq`) leaves the vertex relation `eq:13`.

## Deviations from the source

**Corrected (false-source, far region):** the region at the far end of a link contains no link
at the transformed end. The source reduces to this case "without loss of generality" (lines
872–876) by removing such links from the far region; removing a link from an injective region
need not keep it injective, and without the hypothesis `thm:1` and `thm:2` are false.
`LGT.PEPS.FarRegion.not_forall_exists_mul_linkTensor` and
`LGT.PEPS.FarRegion.not_forall_exists_gaugeAction` (`LGTLean.Examples.PEPS.FarRegionCounterexample`)
give a nonzero gauge-invariant state of the Klein four-group on two vertices joined by two links,
with injective link tensors and invertible neighbourhoods, for which both conclusions fail. The
statements here, with the hypothesis, are the corrected ones. See
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`.

**Local fix (nonzero state):** as in `LGT.PEPS.exists_mul_linkTensor_of_gaugeOp_eq`, the state
is assumed nonzero. It also gives the nonempty virtual alphabets that `lem:union-injective`
needs (`LGT.PEPS.nonempty_of_gpeps_ne_zero`). Same note.

**Scope restriction (finite virtual and physical alphabets):** as in
`LGT.PEPS.gaugeOp_gpeps`; see `docs/paper-gaps/zb15_finite_alphabets.tex`.

## Main results

* `LGT.PEPS.vertexTensor_eq_of_gpeps_eq` — a vertex tensor is determined by the state when an
  injective region contains every link at the vertex but not the vertex.
* `LGT.PEPS.exists_mul_linkTensor_of_gaugeOp_eq_of_lri`,
  `LGT.PEPS.exists_linkTensor_mul_of_gaugeOp_eq_of_lri` — `thm:1` at the target and the source.
* `LGT.PEPS.exists_rep_mul_linkTensor_of_gaugeOp_eq_of_lri`,
  `LGT.PEPS.exists_rep_linkTensor_mul_of_gaugeOp_eq_of_lri` — the representations of `thm:1`.
* `LGT.PEPS.exists_gaugeAction_vertexTensor_of_gaugeOp_eq` — `thm:2`, the vertex relation
  `eq:13`.
-/

open TNLean.Network.DependentBondNetwork

namespace LGT

namespace PEPS

universe u

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {D : E → Type*}
  {P : V → Type u} {K : E → Type u}

/-! ### A vertex surrounded by an injective region -/

section Vertex

variable [Fintype V] [Fintype E]

/-- The partition of the sites into a vertex `v₀`, a region `S`, and the remaining sites. -/
def vertexParts (v₀ : V) (S : Finset (V ⊕ E)) : Fin 3 → Finset (V ⊕ E) :=
  ![{.inl v₀}, S, Finset.univ.filter (fun x ↦ x ∉ S ∧ x ≠ .inl v₀)]

/-- The sets `vertexParts v₀ S` partition the sites when `v₀ ∉ S`. -/
theorem vertexParts_partition {v₀ : V} {S : Finset (V ⊕ E)} (hv : Sum.inl v₀ ∉ S)
    (x : V ⊕ E) : ∃! i, x ∈ vertexParts v₀ S i := by
  by_cases h0 : x = .inl v₀
  · subst h0
    refine ⟨0, by simp [vertexParts], fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [vertexParts]
  by_cases h1 : x ∈ S
  · refine ⟨1, h1, fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [vertexParts]
  · refine ⟨2, by simp [vertexParts, h0, h1], fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [vertexParts]

variable [∀ e, Fintype (D e)]

/-- **A vertex surrounded by an injective region.** Let `S` be an injective region that does not
contain the vertex `v₀` but contains every link at `v₀`. If the vertex tensors `A'` agree with
`A` away from `v₀`, the state of `A` is nonzero and the two states agree, then `A' v₀ = A v₀`.
Source: arXiv:2410.18947, proof of `thm:2`, lines 975–990: inverting the blocked tensor of
`Λ_{v₀}` and tracing out the remaining degrees of freedom. -/
theorem vertexTensor_eq_of_gpeps_eq {A A' : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} {v₀ : V} {S : Finset (V ⊕ E)}
    (hv : Sum.inl v₀ ∉ S) (hlinks : ∀ p : Endpoint E, endSite Λ p = .inl v₀ → Sum.inr p.1 ∈ S)
    (hA : ∀ v, v ≠ v₀ → A' v = A v) (hinj : IsInjectiveRegion Λ D A B S)
    (hΨ : gpeps Λ D A B ≠ 0) (heq : gpeps Λ D A' B = gpeps Λ D A B) : A' v₀ = A v₀ := by
  classical
  have hR := vertexParts_partition hv
  have hmem2 : ∀ x, x ∈ vertexParts v₀ S 2 ↔ x ∉ S ∧ x ≠ .inl v₀ := fun x ↦ by
    simp [vertexParts]
  have hcut : ∀ p, IsCut Λ (vertexParts v₀ S) p → IsBoundary Λ (vertexParts v₀ S 1) p := by
    intro p hp
    change IsBoundary Λ S p
    refine ⟨?_, hp 1⟩
    by_cases h1 : Sum.inr p.1 ∈ S
    · exact Or.inl h1
    · right
      have h2 : Sum.inr p.1 ∈ vertexParts v₀ S 2 := (hmem2 _).2 ⟨h1, by simp⟩
      have h3 : endSite Λ p ∉ vertexParts v₀ S 2 := fun h ↦ hp 2 ⟨h2, h⟩
      rw [hmem2, not_and_or, not_not, not_not] at h3
      exact h3.resolve_right fun h ↦ h1 (hlinks p h)
  have hT : ∀ p, IsBoundary Λ (vertexParts v₀ S 2) p → endSite Λ p ≠ .inl v₀ := by
    intro p hp h
    rcases hp.1 with h' | h'
    · exact ((hmem2 _).1 h').1 (hlinks p h)
    · exact ((hmem2 _).1 h').2 h
  let eS : CutConfig Λ D (vertexParts v₀ S) ≃ BoundaryConfig Λ D (vertexParts v₀ S 1) :=
    { toFun γ := restrictCut hR γ 1
      invFun c p := c ⟨p.val, hcut p.val p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  -- the factor of the state outside `S`
  let F : ((v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ) → SiteConfig P K →
      BoundaryConfig Λ D (vertexParts v₀ S 1) → ℂ := fun A₀ ω c ↦
    blocked Λ D A₀ B (vertexParts v₀ S 0) (fun x ↦ ω x.val) (restrictCut hR (eS.symm c) 0) *
      blocked Λ D A B (vertexParts v₀ S 2) (fun x ↦ ω x.val) (restrictCut hR (eS.symm c) 2)
  have hglue : ∀ A₀ : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ,
      (∀ v, v ≠ v₀ → A₀ v = A v) → ∀ ω : SiteConfig P K,
      gpeps Λ D A₀ B (fun v ↦ ω (.inl v)) (fun e ↦ ω (.inr e)) =
        ∑ c, blocked Λ D A B (vertexParts v₀ S 1) (fun x ↦ ω x.val) c * F A₀ ω c := by
    intro A₀ hA₀ ω
    rw [gpeps_eq_sum_prod_blocked Λ D _ hR, ← eS.symm.sum_comp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fin.prod_univ_three]
    have hb1 : blocked Λ D A₀ B (vertexParts v₀ S 1) = blocked Λ D A B (vertexParts v₀ S 1) :=
      blocked_congr Λ D (fun v hv' ↦ hA₀ v fun h ↦ hv (h ▸ hv')) fun _ _ ↦ rfl
    have hb2 : blocked Λ D A₀ B (vertexParts v₀ S 2) = blocked Λ D A B (vertexParts v₀ S 2) :=
      blocked_congr Λ D (fun v hv' ↦ hA₀ v fun h ↦ ((hmem2 _).1 hv').2 (by rw [h]))
        fun _ _ ↦ rfl
    simp only [F, hb1, hb2]
    rw [show restrictCut hR (eS.symm c) 1 = c from eS.apply_symm_apply c]
    ring
  have hd01 : Disjoint (vertexParts v₀ S 1) (vertexParts v₀ S 0) :=
    Finset.disjoint_singleton_right.mpr hv
  have hd12 : Disjoint (vertexParts v₀ S 1) (vertexParts v₀ S 2) :=
    Finset.disjoint_left.mpr fun x hx h2 ↦ ((hmem2 x).1 h2).1 hx
  have hov : ∀ A₀ : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ,
      ∀ ω φ, F A₀ (override ω (vertexParts v₀ S 1) φ) = F A₀ ω := by
    intro A₀ ω φ
    funext c
    simp only [F, restrict_override_of_disjoint ω hd01, restrict_override_of_disjoint ω hd12]
  have hF : F A' = F A := by
    refine eq_of_isInjectiveRegion (R := vertexParts v₀ S 1) hinj (hov A) (hov A') fun ω ↦ ?_
    have h := congrFun (congrFun heq (fun v ↦ ω (.inl v))) (fun e ↦ ω (.inr e))
    rwa [hglue A' hA, hglue A fun _ _ ↦ rfl] at h
  -- a configuration at which the rest of the state does not vanish
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hΨ
  obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hσ
  let ω₀ : SiteConfig P K := fun x ↦ Sum.rec (motive := fun x ↦ SitePhys P K x) σ τ x
  have hω₀ : gpeps Λ D A B (fun v ↦ ω₀ (.inl v)) (fun e ↦ ω₀ (.inr e)) ≠ 0 := hτ
  rw [hglue A fun _ _ ↦ rfl] at hω₀
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hω₀
  have h2 : blocked Λ D A B (vertexParts v₀ S 2) (fun x ↦ ω₀ x.val)
      (restrictCut hR (eS.symm c₀) 2) ≠ 0 := fun h ↦ hc₀ (by simp only [F, h]; ring)
  funext η s
  let γ : CutConfig Λ D (vertexParts v₀ S) := fun p ↦
    if h : endSite Λ p.val = .inl v₀ then η ⟨p.val, Sum.inl_injective h⟩ else eS.symm c₀ p
  let ω : SiteConfig P K := Function.update ω₀ (.inl v₀) (s : SitePhys P K (.inl v₀))
  have hγ2 : restrictCut hR γ 2 = restrictCut hR (eS.symm c₀) 2 := by
    funext q
    simp only [restrictCut, γ, hT q.val q.property, ↓reduceDIte]
  have hω2 : (fun x : {x // x ∈ vertexParts v₀ S 2} ↦ ω x.val) =
      fun x : {x // x ∈ vertexParts v₀ S 2} ↦ ω₀ x.val := by
    funext x
    have hx : x.val ≠ .inl v₀ := ((hmem2 _).1 x.property).2
    exact Function.update_of_ne hx _ _
  have h0 : ∀ A₀ : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ,
      blocked Λ D A₀ B (vertexParts v₀ S 0) (fun x ↦ ω x.val) (restrictCut hR γ 0) =
        A₀ v₀ η s := by
    intro A₀
    refine (blocked_singleton_inl Λ D A₀ B v₀ _ _).trans ?_
    congr 1
    · funext q
      have hq : endSite Λ q.val = .inl v₀ := by rw [endSite, q.property]
      simp only [restrictCut, γ, hq, ↓reduceDIte]
    · exact Function.update_self _ _ _
  have h := congrFun (congrFun hF ω) (eS γ)
  simp only [F, Equiv.symm_apply_apply, h0, hγ2, hω2] at h
  exact mul_right_cancel₀ h2 h

end Vertex

/-! ### Matrices on the virtual legs -/

omit [DecidableEq E] in
/-- Identity matrices on every virtual leg at a vertex act as the identity. -/
theorem endpointAction_one [Fintype E] [∀ e, DecidableEq (D e)] (v : V) :
    endpointAction Λ D (fun _ ↦ 1) (fun _ ↦ 1) v = 1 := by
  ext η η'
  have h : ∀ p : IncidentEndpoint Λ.src Λ.dst v,
      (if p.val.2 then (1 : Matrix (D p.val.1) (D p.val.1) ℂ) (η' p) (η p) else
        (1 : Matrix (D p.val.1) (D p.val.1) ℂ) (η p) (η' p)) = if η p = η' p then 1 else 0 := by
    intro p
    split <;> simp only [Matrix.one_apply, @eq_comm _ (η' p)]
  unfold endpointAction
  rw [Finset.prod_congr rfl fun p _ ↦ h p, Finset.prod_boole, Matrix.one_apply]
  simp [funext_iff]

/-! ### `thm:1` under invertible neighbourhoods -/

section Gauge

variable [Fintype V] [Fintype E] [∀ e, Fintype (D e)]
  [∀ v, Fintype (P v)] [∀ e, Fintype (K e)] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)]
  {G : Type*} [Group G]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The end of a link at its target is the target vertex. -/
theorem endSite_true (e : E) : endSite Λ (e, true) = .inl (Λ.dst e) := rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The end of a link at its source is the source vertex. -/
theorem endSite_false (e : E) : endSite Λ (e, false) = .inl (Λ.src e) := rfl

omit [Fintype V] [∀ v, Fintype (P v)] [∀ e, Fintype (K e)] [∀ v, DecidableEq (P v)]
  [∀ e, DecidableEq (K e)] in
/-- An injective region containing a vertex stays injective when the links at the vertex that
have left and right injective tensors are added. -/
theorem IsInjectiveRegion.union_linksAt {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} [∀ e, Nonempty (D e)] {R : Finset (V ⊕ E)}
    {v : V} (hR : IsInjectiveRegion Λ D A B R) (hv : Sum.inl v ∈ R) (L : Finset E)
    (hL : ∀ e ∈ L, Λ.src e = v ∨ Λ.dst e = v)
    (hlri : ∀ e ∈ L, IsLeftInjective (B e) ∧ IsRightInjective (B e)) :
    IsInjectiveRegion Λ D A B (R ∪ L.image Sum.inr) :=
  hR.union_links L (fun e he ↦ (hL e he).symm.imp (fun h ↦ by rw [endSite_true, h]; exact hv)
    fun h ↦ by rw [endSite_false, h]; exact hv) hlri

/-- **`thm:1` at the target of a link, for invertible neighbourhoods.** Let `Rt` and `Ro` be
disjoint injective regions containing the target and the source of `e₀` but not `e₀`, as in
`def:inj-nbhd`, and let the links at the target of `e₀` other than `e₀` have left and right
injective tensors and lie outside `Ro`. If the state is nonzero and invariant under the gauge
transformation by `g` at the target of `e₀`, then `Σ_τ' Rk(g)_{ττ'} B(τ') = W B(τ)` for one matrix
`W`. Source: arXiv:2410.18947, `thm:1` (lines 853–870), `def:inj-nbhd` (lines 836–852), and the
proof (lines 871–938), where the links at the target are added to `Rt` by `lem:injective`.

**Corrected (false-source, far region):** `Ro` contains no link at the target of `e₀`. The
source removes such links from `Ro` "without loss of generality" (lines 872–876); without the
hypothesis the theorem is false (`LGT.PEPS.FarRegion.not_forall_exists_mul_linkTensor`). See
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`. -/
theorem exists_mul_linkTensor_of_gaugeOp_eq_of_lri
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {e₀ : E} {Rt Ro : Finset (V ⊕ E)}
    (hdisj : Disjoint Rt Ro) (ht : Sum.inr e₀ ∉ Rt) (ho : Sum.inr e₀ ∉ Ro)
    (htv : Sum.inl (Λ.dst e₀) ∈ Rt) (hov : Sum.inl (Λ.src e₀) ∈ Ro)
    (hRo : ∀ e, e ≠ e₀ → (Λ.src e = Λ.dst e₀ ∨ Λ.dst e = Λ.dst e₀) → Sum.inr e ∉ Ro)
    (hlri : ∀ e, e ≠ e₀ → (Λ.src e = Λ.dst e₀ ∨ Λ.dst e = Λ.dst e₀) →
      IsLeftInjective (B e) ∧ IsRightInjective (B e))
    (hinjt : IsInjectiveRegion Λ D A B Rt) (hinjo : IsInjectiveRegion Λ D A B Ro)
    (hΨ : gpeps Λ D A B ≠ 0) (g : G)
    (hinv : gaugeOp Λ Q Lk Rk (Pi.mulSingle (Λ.dst e₀) g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ W : Matrix (D e₀) (D e₀) ℂ, ∀ t, ∑ t', Rk e₀ g t t' • B e₀ t' = W * B e₀ t := by
  classical
  have : ∀ e, Nonempty (D e) := nonempty_of_gpeps_ne_zero hΨ
  let L := Finset.univ.filter fun e ↦ e ≠ e₀ ∧ (Λ.src e = Λ.dst e₀ ∨ Λ.dst e = Λ.dst e₀)
  have hL : ∀ e, e ∈ L ↔ e ≠ e₀ ∧ (Λ.src e = Λ.dst e₀ ∨ Λ.dst e = Λ.dst e₀) := fun e ↦ by
    simp [L]
  refine exists_mul_linkTensor_of_gaugeOp_eq Q Lk Rk (Rt := Rt ∪ L.image Sum.inr)
    (Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_left.mpr fun x hx hxo ↦ ?_⟩)
    (by simp [ht, hL]) ho (Finset.mem_union_left _ htv) hov
    (fun e he hat ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((hL e).2 ⟨he, hat⟩)))
    (hinjt.union_linksAt htv L (fun e he ↦ ((hL e).1 he).2)
      fun e he ↦ hlri e ((hL e).1 he).1 ((hL e).1 he).2) hinjo hΨ g hinv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  exact hRo e ((hL e).1 he).1 ((hL e).1 he).2 hxo

/-- **`thm:1` at the source of a link, for invertible neighbourhoods.** Let `Ro` and `Rt` be
disjoint injective regions containing the source and the target of `e₀` but not `e₀`, as in
`def:inj-nbhd`, and let the links at the source of `e₀` other than `e₀` have left and right
injective tensors and lie outside `Rt`. If the state is nonzero and invariant under the gauge
transformation by `g` at the source of `e₀`, then `Σ_τ' Lk(g)_{ττ'} B(τ') = B(τ) W` for one
matrix `W`. Source: arXiv:2410.18947, `thm:1` (lines 853–870), `def:inj-nbhd` (lines 836–852),
and the proof (lines 871–938), where the links at the source are added to `Ro` by
`lem:injective`.

**Corrected (false-source, far region):** `Rt` contains no link at the source of `e₀`; without
it the theorem fails by the mirror image of the counterexample to
`exists_mul_linkTensor_of_gaugeOp_eq_of_lri`
(`LGT.PEPS.FarRegion.Source.not_forall_exists_linkTensor_mul`). See
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`. -/
theorem exists_linkTensor_mul_of_gaugeOp_eq_of_lri
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {e₀ : E} {Ro Rt : Finset (V ⊕ E)}
    (hdisj : Disjoint Ro Rt) (ho : Sum.inr e₀ ∉ Ro) (ht : Sum.inr e₀ ∉ Rt)
    (hov : Sum.inl (Λ.src e₀) ∈ Ro) (htv : Sum.inl (Λ.dst e₀) ∈ Rt)
    (hRt : ∀ e, e ≠ e₀ → (Λ.src e = Λ.src e₀ ∨ Λ.dst e = Λ.src e₀) → Sum.inr e ∉ Rt)
    (hlri : ∀ e, e ≠ e₀ → (Λ.src e = Λ.src e₀ ∨ Λ.dst e = Λ.src e₀) →
      IsLeftInjective (B e) ∧ IsRightInjective (B e))
    (hinjo : IsInjectiveRegion Λ D A B Ro) (hinjt : IsInjectiveRegion Λ D A B Rt)
    (hΨ : gpeps Λ D A B ≠ 0) (g : G)
    (hinv : gaugeOp Λ Q Lk Rk (Pi.mulSingle (Λ.src e₀) g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ W : Matrix (D e₀) (D e₀) ℂ, ∀ t, ∑ t', Lk e₀ g t t' • B e₀ t' = B e₀ t * W := by
  classical
  have : ∀ e, Nonempty (D e) := nonempty_of_gpeps_ne_zero hΨ
  let L := Finset.univ.filter fun e ↦ e ≠ e₀ ∧ (Λ.src e = Λ.src e₀ ∨ Λ.dst e = Λ.src e₀)
  have hL : ∀ e, e ∈ L ↔ e ≠ e₀ ∧ (Λ.src e = Λ.src e₀ ∨ Λ.dst e = Λ.src e₀) := fun e ↦ by
    simp [L]
  refine exists_linkTensor_mul_of_gaugeOp_eq Q Lk Rk (Ro := Ro ∪ L.image Sum.inr)
    (Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_left.mpr fun x hx hxt ↦ ?_⟩)
    (by simp [ho, hL]) ht (Finset.mem_union_left _ hov) htv
    (fun e he hat ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((hL e).2 ⟨he, hat⟩)))
    (hinjo.union_linksAt hov L (fun e he ↦ ((hL e).1 he).2)
      fun e he ↦ hlri e ((hL e).1 he).1 ((hL e).1 he).2) hinjt hΨ g hinv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  exact hRt e ((hL e).1 he).1 ((hL e).1 he).2 hxt

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [∀ e, Fintype (D e)]
  [∀ v, Fintype (P v)] [∀ e, Fintype (K e)] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] in
/-- A right injective family of matrices cancels on the right. -/
theorem IsRightInjective.eq_zero_of_mul_eq_zero {κ n : Type*} [Fintype n] {M : κ → Matrix n n ℂ}
    (h : IsRightInjective M) (W : Matrix n n ℂ) (hW : ∀ t, W * M t = 0) : W = 0 := by
  ext i j
  have hi := h (fun j ↦ W i j) fun t ↦ funext fun k ↦ by
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (congrFun (hW t) i) k
  exact congrFun hi j

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [∀ e, Fintype (D e)]
  [∀ v, Fintype (P v)] [∀ e, Fintype (K e)] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] in
/-- A left injective family of matrices cancels on the left. -/
theorem IsLeftInjective.eq_zero_of_mul_eq_zero {κ n : Type*} [Fintype n] {M : κ → Matrix n n ℂ}
    (h : IsLeftInjective M) (W : Matrix n n ℂ) (hW : ∀ t, M t * W = 0) : W = 0 := by
  ext i j
  have hj := h (fun i ↦ W i j) fun t ↦ funext fun k ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun (hW t) k) j
  exact congrFun hj i

/-- **The representation at the target of a link** (`thm:1` with `eqB`), for invertible
neighbourhoods and left and right injective link tensors at the target:
`Σ_τ' Rk(g)_{ττ'} B(τ') = ρ(g)⁻¹ B(τ)` for a representation `ρ`, the `V_{e^t}` of the source.
Source: arXiv:2410.18947, `thm:1` (lines 853–938), `def:inj-nbhd` (lines 836–852), `eqB`
(lines 456–459), with the left and right injective (LRI) link tensors of the proof (lines
945–950).

**Corrected (false-source, far region):** as in `exists_mul_linkTensor_of_gaugeOp_eq_of_lri`. -/
theorem exists_rep_mul_linkTensor_of_gaugeOp_eq_of_lri [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {e₀ : E} {Rt Ro : Finset (V ⊕ E)}
    (hdisj : Disjoint Rt Ro) (ht : Sum.inr e₀ ∉ Rt) (ho : Sum.inr e₀ ∉ Ro)
    (htv : Sum.inl (Λ.dst e₀) ∈ Rt) (hov : Sum.inl (Λ.src e₀) ∈ Ro)
    (hRo : ∀ e, e ≠ e₀ → (Λ.src e = Λ.dst e₀ ∨ Λ.dst e = Λ.dst e₀) → Sum.inr e ∉ Ro)
    (hlri : ∀ e, (Λ.src e = Λ.dst e₀ ∨ Λ.dst e = Λ.dst e₀) →
      IsLeftInjective (B e) ∧ IsRightInjective (B e))
    (hinjt : IsInjectiveRegion Λ D A B Rt) (hinjo : IsInjectiveRegion Λ D A B Ro)
    (hΨ : gpeps Λ D A B ≠ 0)
    (hinv : ∀ g, gaugeOp Λ Q Lk Rk (Pi.mulSingle (Λ.dst e₀) g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ ρ : G →* Matrix (D e₀) (D e₀) ℂ, ∀ g t, ∑ t', Rk e₀ g t t' • B e₀ t' = ρ g⁻¹ * B e₀ t :=
  exists_monoidHom_of_mul_linkTensor (Rk e₀) (B e₀)
    ((hlri e₀ (Or.inr rfl)).2.eq_zero_of_mul_eq_zero) fun g ↦
    exists_mul_linkTensor_of_gaugeOp_eq_of_lri Q Lk Rk hdisj ht ho htv hov hRo
      (fun e _ hat ↦ hlri e hat) hinjt hinjo hΨ g (hinv g)

/-- **The representation at the source of a link** (`thm:1` with `eqB`), for invertible
neighbourhoods and left and right injective link tensors at the source:
`Σ_τ' Lk(g)_{ττ'} B(τ') = B(τ) ρ(g)` for a representation `ρ`, the `V_{e^o}` of the source.
Source: arXiv:2410.18947, `thm:1` (lines 853–938), `def:inj-nbhd` (lines 836–852), `eqB`
(lines 456–459), with the left and right injective link tensors of the proof (lines 945–950).

**Corrected (false-source, far region):** as in `exists_linkTensor_mul_of_gaugeOp_eq_of_lri`. -/
theorem exists_rep_linkTensor_mul_of_gaugeOp_eq_of_lri [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {e₀ : E} {Ro Rt : Finset (V ⊕ E)}
    (hdisj : Disjoint Ro Rt) (ho : Sum.inr e₀ ∉ Ro) (ht : Sum.inr e₀ ∉ Rt)
    (hov : Sum.inl (Λ.src e₀) ∈ Ro) (htv : Sum.inl (Λ.dst e₀) ∈ Rt)
    (hRt : ∀ e, e ≠ e₀ → (Λ.src e = Λ.src e₀ ∨ Λ.dst e = Λ.src e₀) → Sum.inr e ∉ Rt)
    (hlri : ∀ e, (Λ.src e = Λ.src e₀ ∨ Λ.dst e = Λ.src e₀) →
      IsLeftInjective (B e) ∧ IsRightInjective (B e))
    (hinjo : IsInjectiveRegion Λ D A B Ro) (hinjt : IsInjectiveRegion Λ D A B Rt)
    (hΨ : gpeps Λ D A B ≠ 0)
    (hinv : ∀ g, gaugeOp Λ Q Lk Rk (Pi.mulSingle (Λ.src e₀) g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ ρ : G →* Matrix (D e₀) (D e₀) ℂ, ∀ g t, ∑ t', Lk e₀ g t t' • B e₀ t' = B e₀ t * ρ g :=
  exists_monoidHom_of_linkTensor_mul (Lk e₀) (B e₀)
    ((hlri e₀ (Or.inl rfl)).1.eq_zero_of_mul_eq_zero) fun g ↦
    exists_linkTensor_mul_of_gaugeOp_eq_of_lri Q Lk Rk hdisj ho ht hov htv hRt
      (fun e _ hat ↦ hlri e hat) hinjo hinjt hΨ g (hinv g)

/-! ### `thm:2`: the vertex relation -/

/-- **`thm:2`: necessity of the vertex relation `eq:13`.** Let every link `e` at the vertex `v₀`
have invertible neighbourhoods: disjoint injective regions `Rt e` and `Ro e` containing the
target and the source of `e` but not `e` (`def:inj-nbhd`). Let the links at `v₀` have left and
right injective tensors, and let the far region of each link at `v₀` (`Ro e` for an incoming
link, `Rt e` for an outgoing one) contain no link at `v₀`. If the state is nonzero and invariant
under the gauge transformations at `v₀`, then there are representations `ρt e` on the target legs
of the incoming links and `ρo e` on the source legs of the outgoing links, given by `thm:1`, with

`Σ_s' Q(g)_{ss'} A_{v₀}(η, s') = Σ_η' (⊗_e ρt_e(g) ⊗ ⊗_f ρo_f(g)⁻¹)_{ηη'} A_{v₀}(η', s)`,

the relation `U_{v₀}(g) A_{v₀} = A_{v₀} ∘ (⊗ V_{f^o}(g)⁻¹ ⊗ ⊗ V_{e^t}(g))` of `eq:13`. This is
the converse of `LGT.PEPS.gaugeOp_gpeps` at one vertex. Source: arXiv:2410.18947, `thm:2` (lines
955–971) and its proof (lines 972–997), with `lem:union-injective` (lines 740–746) for the region
`Λ_{v₀}` and `lem:injective` (lines 245–269) for the links at `v₀`.

**Corrected (false-source, far region):** the far region of each link at `v₀` contains no link
at `v₀`, as in `exists_mul_linkTensor_of_gaugeOp_eq_of_lri`; without it `eq:13` can fail for
every choice of representations (`LGT.PEPS.FarRegion.not_forall_exists_gaugeAction`). See
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`.

**Local fix (nonzero state):** the state is assumed nonzero; for the zero state the invariance
says nothing about the tensors. Same note. -/
theorem exists_gaugeAction_vertexTensor_of_gaugeOp_eq [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {v₀ : V} (Rt Ro : E → Finset (V ⊕ E))
    (hdisj : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Disjoint (Rt e) (Ro e))
    (ht : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Sum.inr e ∉ Rt e)
    (ho : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Sum.inr e ∉ Ro e)
    (htv : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Sum.inl (Λ.dst e) ∈ Rt e)
    (hov : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Sum.inl (Λ.src e) ∈ Ro e)
    (hinjt : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → IsInjectiveRegion Λ D A B (Rt e))
    (hinjo : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → IsInjectiveRegion Λ D A B (Ro e))
    (hfart : ∀ e, Λ.dst e = v₀ → ∀ e', (Λ.src e' = v₀ ∨ Λ.dst e' = v₀) → Sum.inr e' ∉ Ro e)
    (hfaro : ∀ e, Λ.src e = v₀ → ∀ e', (Λ.src e' = v₀ ∨ Λ.dst e' = v₀) → Sum.inr e' ∉ Rt e)
    (hlri : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → IsLeftInjective (B e) ∧ IsRightInjective (B e))
    (hΨ : gpeps Λ D A B ≠ 0)
    (hinv : ∀ g, gaugeOp Λ Q Lk Rk (Pi.mulSingle v₀ g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ ρt ρo : (e : E) → G →* Matrix (D e) (D e) ℂ,
      (∀ e, Λ.dst e = v₀ → ∀ g t, ∑ t', Rk e g t t' • B e t' = ρt e g⁻¹ * B e t) ∧
      (∀ e, Λ.src e = v₀ → ∀ g t, ∑ t', Lk e g t t' • B e t' = B e t * ρo e g) ∧
      ∀ g η s, ∑ s', Q v₀ g s s' * A v₀ η s' =
        ∑ η', gaugeAction Λ D (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v₀ η η' * A v₀ η' s := by
  classical
  have : ∀ e, Nonempty (D e) := nonempty_of_gpeps_ne_zero hΨ
  -- the representations of `thm:1`
  have hρt : ∀ e, Λ.dst e = v₀ → ∃ ρ : G →* Matrix (D e) (D e) ℂ,
      ∀ g t, ∑ t', Rk e g t t' • B e t' = ρ g⁻¹ * B e t := by
    intro e he
    have hat : ∀ e', (Λ.src e' = Λ.dst e ∨ Λ.dst e' = Λ.dst e) →
        (Λ.src e' = v₀ ∨ Λ.dst e' = v₀) := fun e' h ↦ by rwa [he] at h
    exact exists_rep_mul_linkTensor_of_gaugeOp_eq_of_lri Q Lk Rk (hdisj e (.inr he))
      (ht e (.inr he)) (ho e (.inr he)) (htv e (.inr he)) (hov e (.inr he))
      (fun e' _ h ↦ hfart e he e' (hat e' h)) (fun e' h ↦ hlri e' (hat e' h))
      (hinjt e (.inr he)) (hinjo e (.inr he)) hΨ fun g ↦ by rw [he]; exact hinv g
  have hρo : ∀ e, Λ.src e = v₀ → ∃ ρ : G →* Matrix (D e) (D e) ℂ,
      ∀ g t, ∑ t', Lk e g t t' • B e t' = B e t * ρ g := by
    intro e he
    have hat : ∀ e', (Λ.src e' = Λ.src e ∨ Λ.dst e' = Λ.src e) →
        (Λ.src e' = v₀ ∨ Λ.dst e' = v₀) := fun e' h ↦ by rwa [he] at h
    exact exists_rep_linkTensor_mul_of_gaugeOp_eq_of_lri Q Lk Rk (hdisj e (.inl he)).symm
      (ho e (.inl he)) (ht e (.inl he)) (hov e (.inl he)) (htv e (.inl he))
      (fun e' _ h ↦ hfaro e he e' (hat e' h)) (fun e' h ↦ hlri e' (hat e' h))
      (hinjo e (.inl he)) (hinjt e (.inl he)) hΨ fun g ↦ by rw [he]; exact hinv g
  let ρt : (e : E) → G →* Matrix (D e) (D e) ℂ := fun e ↦
    if h : Λ.dst e = v₀ then (hρt e h).choose else 1
  let ρo : (e : E) → G →* Matrix (D e) (D e) ℂ := fun e ↦
    if h : Λ.src e = v₀ then (hρo e h).choose else 1
  have hρt' : ∀ e (h : Λ.dst e = v₀), ρt e = (hρt e h).choose := fun e h ↦ by
    simp only [ρt, h, ↓reduceDIte]
  have hρo' : ∀ e (h : Λ.src e = v₀), ρo e = (hρo e h).choose := fun e h ↦ by
    simp only [ρo, h, ↓reduceDIte]
  refine ⟨ρt, ρo, fun e he ↦ by rw [hρt' e he]; exact (hρt e he).choose_spec,
    fun e he ↦ by rw [hρo' e he]; exact (hρo e he).choose_spec, fun g ↦ ?_⟩
  -- the gauge transformation at `v₀` moves onto the virtual legs at `v₀`
  obtain ⟨k, hk⟩ : ∃ k : V → G, k = Pi.mulSingle v₀ g := ⟨_, rfl⟩
  have hR : ∀ e t, ∑ t', Rk e (k (Λ.dst e)) t t' • B e t' = ρt e (k (Λ.dst e))⁻¹ * B e t := by
    intro e t
    by_cases he : Λ.dst e = v₀
    · have hk' : k (Λ.dst e) = g := by rw [hk, he, Pi.mulSingle_eq_same]
      rw [hk', hρt' e he]
      exact (hρt e he).choose_spec g t
    · have hk' : k (Λ.dst e) = 1 := by simp [hk, he]
      rw [hk', inv_one, map_one, map_one, Matrix.one_mul]
      simp [Matrix.one_apply]
  have hL : ∀ e t, ∑ t', Lk e (k (Λ.src e)) t t' • B e t' = B e t * ρo e (k (Λ.src e)) := by
    intro e t
    by_cases he : Λ.src e = v₀
    · have hk' : k (Λ.src e) = g := by rw [hk, he, Pi.mulSingle_eq_same]
      rw [hk', hρo' e he]
      exact (hρo e he).choose_spec g t
    · have hk' : k (Λ.src e) = 1 := by simp [hk, he]
      rw [hk', map_one, map_one, Matrix.mul_one]
      simp [Matrix.one_apply]
  have hB : ∀ e t, ∑ t', (Lk e (k (Λ.src e)) * Rk e (k (Λ.dst e))) t t' • B e t' =
      ρt e (k (Λ.dst e))⁻¹ * B e t * ρo e (k (Λ.src e)) := by
    intro e t
    calc ∑ t', (Lk e (k (Λ.src e)) * Rk e (k (Λ.dst e))) t t' • B e t'
        = ∑ t'', Lk e (k (Λ.src e)) t t'' • ∑ t', Rk e (k (Λ.dst e)) t'' t' • B e t' := by
          simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
      _ = _ := by simp_rw [hR, ← Matrix.mul_smul, ← Matrix.mul_sum, hL, Matrix.mul_assoc]
  let A' : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ := fun v η s ↦
    ∑ η', endpointAction Λ D (fun e ↦ ρt e (k (Λ.dst e))⁻¹) (fun e ↦ ρo e (k (Λ.src e))) v η η' *
      ∑ s', Q v (k v) s s' * A v η' s'
  have hA' : gpeps Λ D A' B = gpeps Λ D A B := by
    have h := hinv g
    rw [gaugeOp_eq_applyProduct, applyProduct_gpeps_eq, ← hk] at h
    rw [← h]
    funext σ τ
    simp only [gpeps_eq_network, hB]
    exact (network_endpointAction Λ D (fun v η s ↦ ∑ s', Q v (k v) s s' * A v η s')
      (fun e ↦ B e (τ e)) (fun e ↦ ρt e (k (Λ.dst e))⁻¹) (fun e ↦ ρo e (k (Λ.src e))) σ)
  have hAk : ∀ v, A' v = fun η s ↦ ∑ η', gaugeAction Λ D (fun e g ↦ ρt e g⁻¹)
      (fun e g ↦ ρo e g) (k v) v η η' * ∑ s', Q v (k v) s s' * A v η' s' := by
    intro v
    simp only [A']
    rw [endpointAction_gauge Λ D (fun e g ↦ ρt e g⁻¹) (fun e g ↦ ρo e g) k v]
  have hAv : ∀ v, v ≠ v₀ → A' v = A v := by
    intro v hv
    rw [hAk, show k v = 1 by simp [hk, hv]]
    simp only [gaugeAction, inv_one, map_one, endpointAction_one]
    funext η s
    simp [Matrix.one_apply]
  -- the region `Λ_{v₀}` with the links at `v₀`
  let Lv := Finset.univ.filter fun e ↦ Λ.src e = v₀ ∨ Λ.dst e = v₀
  have hLv : ∀ e, e ∈ Lv ↔ (Λ.src e = v₀ ∨ Λ.dst e = v₀) := fun e ↦ by simp [Lv]
  let far : E → Finset (V ⊕ E) := fun e ↦ if Λ.dst e = v₀ then Ro e else Rt e
  have hfar_inj : ∀ e ∈ Lv, IsInjectiveRegion Λ D A B (far e) := by
    intro e he
    by_cases h : Λ.dst e = v₀
    · simpa only [far, h, ↓reduceIte] using hinjo e ((hLv e).1 he)
    · simpa only [far, h, ↓reduceIte] using hinjt e ((hLv e).1 he)
  have hend : ∀ e ∈ Lv, endSite Λ (e, true) ∈ Lv.biUnion far ∨
      endSite Λ (e, false) ∈ Lv.biUnion far := by
    intro e he
    by_cases h : Λ.dst e = v₀
    · refine .inr (Finset.mem_biUnion.mpr ⟨e, he, ?_⟩)
      simpa only [far, h, ↓reduceIte, endSite_false] using hov e ((hLv e).1 he)
    · refine .inl (Finset.mem_biUnion.mpr ⟨e, he, ?_⟩)
      simpa only [far, h, ↓reduceIte, endSite_true] using htv e ((hLv e).1 he)
  have hSinj := (IsInjectiveRegion.biUnion Lv far hfar_inj).union_links Lv hend
    fun e he ↦ hlri e ((hLv e).1 he)
  have hv : Sum.inl v₀ ∉ Lv.biUnion far ∪ Lv.image Sum.inr := by
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, reduceCtorEq, and_false,
      exists_false, or_false, not_exists, not_and]
    intro e he hx
    have he' := (hLv e).1 he
    by_cases h : Λ.dst e = v₀
    · simp only [far, h, ↓reduceIte] at hx
      exact Finset.disjoint_left.mp (hdisj e he') (h ▸ htv e he') hx
    · simp only [far, h, ↓reduceIte] at hx
      exact Finset.disjoint_left.mp (hdisj e he') hx (he'.resolve_right h ▸ hov e he')
  have hlinks : ∀ p : Endpoint E, endSite Λ p = .inl v₀ →
      Sum.inr p.1 ∈ Lv.biUnion far ∪ Lv.image Sum.inr := by
    rintro ⟨e, b⟩ hp
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((hLv e).2 ?_))
    cases b
    · exact .inl (Sum.inl_injective hp)
    · exact .inr (Sum.inl_injective hp)
  have hcore := vertexTensor_eq_of_gpeps_eq hv hlinks hAv hSinj hΨ hA'
  rw [hAk, show k v₀ = g by rw [hk, Pi.mulSingle_eq_same]] at hcore
  -- inverting the action on the virtual legs
  let M := gaugeAction Λ D (fun e g ↦ ρt e g⁻¹) (fun e g ↦ ρo e g) g v₀
  let N := gaugeAction Λ D (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v₀
  have hNM : N * M = 1 := by
    simp only [N, M, gaugeAction, endpointAction_mul, ← map_mul, inv_mul_cancel, map_one]
    exact endpointAction_one v₀
  intro η s
  let x : LocalConfig Λ.src Λ.dst D v₀ → ℂ := fun η ↦ ∑ s', Q v₀ g s s' * A v₀ η s'
  have hx : M.mulVec x = fun η ↦ A v₀ η s := funext fun η ↦ congrFun (congrFun hcore η) s
  calc x η = ((N * M).mulVec x) η := by rw [hNM, Matrix.one_mulVec]
    _ = (N.mulVec (M.mulVec x)) η := by rw [Matrix.mulVec_mulVec]
    _ = _ := by rw [hx]; rfl

end Gauge

end PEPS

end LGT
