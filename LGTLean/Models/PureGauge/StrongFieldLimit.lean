/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.StrongFieldExpectation

/-!
# Strong fields: local expectations converge as the lattice grows

The gauge theory in two fields `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) +
h Σ_e (1 - P'_e)` for a finite group `G` with `q` elements, abelian or not, on finite lattices that
look locally like one infinite lattice, such as the tori `(ℤ/L)^d` and `ℤ^d`.

A finite lattice with a map from the infinite one is a `LGT.GroupElement.FinitePatch`. It covers a
finite set `B` of links up to the distance `n` if the map is injective near `B` and every term at a
distance less than `n` from `B` comes from there (`LGT.GroupElement.FinitePatch.Covers`).

Let the plaquettes and the stars of the vertices have at most `k` links and every link be in at most
`D - 4` plaquettes, `C = 2 e √2^k D (k + 1)`, `δ(a, h) = √((a - h)² + 4 a h / q)`, and assume
`a, h ≥ 0`, `|b|, |J| ≤ v/2` and `C v ≤ δ(a, h)` (`LGT.GroupElement.IsStrongUpTo`). Let `K` be an
operator on `m` links and `B₀ = 8 · 2^{m/2} e^{m/k} ‖K‖`.

* `LGT.GroupElement.IsStrongUpTo.norm_mean_sub_mean_le`: **the expectations of `K` in the lowest
  states of two finite lattices that both cover its links up to the distance `n` differ by at most
  `B₀ 2^{-n}`.**
* `LGT.GroupElement.IsStrongUpTo.exists_isLimitMean`: so they converge for a family such as the
  tori.
* `LGT.GroupElement.IsStrongUpTo.norm_limitMean_sub_le`: **the limit is Lipschitz continuous in
  `(a, h)`**: it changes by at most `(B₀ / v) max(|a' - a|, |h' - h|)`.
* `LGT.GroupElement.IsStrongUpTo.norm_expectation_sub_le`,
  `LGT.GroupElement.IsStrongUpTo.abs_density_sub_le`: the same on every finite lattice, also in `b`
  and `J`, and for the densities of the plaquettes with nontrivial holonomy and of the links with
  `g_e ≠ 1`.

*Proof.* The general theorems are in `LGTLean/Reduction/ProductVacuum/SiteExpectation.lean`. The
terms near `B` are written out on the infinite lattice (`LGT.GroupElement.partTerms`), and every
finite lattice that covers `B` contains them (`LGT.GroupElement.FinitePatch.Embeds.isPart`).

**Limits.** The limits are those of the lowest states of the finite lattices. That every ground
state of the infinite lattice has these expectations is not claimed, and the limits are not shown to
be analytic. Operators that are not local, such as large Wilson loops, are not covered: the bound
grows exponentially with the number of links.
-/

open Finset Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace LGT.GroupElement

open ProductVacuum StrongFields

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-! ### Steps -/

/-- The product of the values of the links along a list of steps; the sign `true` is for a link that
is traversed backwards. -/
def stepsValue {E : Type*} (g : E → G) (l : List (E × Bool)) : G :=
  (l.map fun s ↦ bif s.2 then (g s.1)⁻¹ else g s.1).prod

omit [Fintype G] [DecidableEq G] in
theorem holonomy_eq_stepsValue {V E : Type*} {Λ : Lattice V E} (g : E → G) :
    ∀ {x y : V} (p : Λ.Path x y), p.holonomy g = stepsValue g p.steps
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    rw [Lattice.Path.holonomy, holonomy_eq_stepsValue g p]
    rfl
  | _, _, .backward e p => by
    rw [Lattice.Path.holonomy, holonomy_eq_stepsValue g p]
    rfl

omit [Fintype G] [DecidableEq G] in
theorem stepsValue_congr {E : Type*} {g g' : E → G} {l : List (E × Bool)}
    (h : ∀ s ∈ l, g s.1 = g' s.1) : stepsValue g l = stepsValue g' l := by
  rw [stepsValue, stepsValue]
  congr 1
  exact List.map_congr_left fun s hs ↦ by rw [h s hs]

omit [Fintype G] [DecidableEq G] in
theorem stepsValue_map {E F : Type*} (w : F → E) (g : E → G) (l : List (F × Bool)) :
    stepsValue g (l.map (Prod.map w id)) = stepsValue (fun f ↦ g (w f)) l := by
  rw [stepsValue, stepsValue, List.map_map]
  rfl

/-! ### The terms in a finite part of an infinite lattice -/

variable {𝕍 𝔼 ℙ : Type} [DecidableEq 𝕍] [DecidableEq 𝔼]

section PartTerms

variable (Λ₀ : Lattice 𝕍 𝔼) (sq : ℙ → List (𝔼 × Bool))

/-- The value of a link of the infinite lattice, one outside the part. -/
def partValue {F : Finset 𝔼} (y : ↥F → G) (e : 𝔼) : G := if h : e ∈ F then y ⟨e, h⟩ else 1

/-- The supports of the terms in a part with the vertices `S`, the plaquettes `T` and the links
`F`. -/
def partLinks (S : Finset 𝕍) (T : Finset ℙ) (F : Finset 𝔼) :
    (↥T ⊕ ↥S) ⊕ (↥F ⊕ ↥F) → Finset ↥F :=
  Sum.elim (Sum.elim (fun p ↦ univ.filter fun e ↦ ∃ s ∈ sq p.val, s.1 = e.val)
    fun x ↦ univ.filter fun e ↦ Λ₀.src e.val = x.val ∨ Λ₀.dst e.val = x.val)
    (Sum.elim (fun e ↦ {e}) fun e ↦ {e})

omit [Fintype G] [DecidableEq G] [DecidableEq 𝔼] in
theorem linkPerm_of_ne {x : 𝕍} {e : 𝔼} (h : ¬(Λ₀.src e = x ∨ Λ₀.dst e = x)) (c : G) :
    linkPerm Λ₀ x c e = 1 := by
  rw [not_or] at h
  ext g
  simp [linkPerm, Pi.mulSingle_eq_of_ne h.1, Pi.mulSingle_eq_of_ne h.2]

variable (G) in
/-- **The terms in a part of the infinite lattice.** -/
def partTerms (S : Finset 𝕍) (T : Finset ℙ) (F : Finset 𝔼) :
    Interaction (fun _ : ↥F ↦ G) (partLinks Λ₀ sq S T F) where
  term := Sum.elim (Sum.elim
      (fun p ↦ diagonal fun y ↦ if stepsValue (partValue y) (sq p.val) = 1 then 1 else 0)
      fun x ↦ (Fintype.card G : ℂ)⁻¹ • ∑ c : G, permMatrix fun e ↦ linkPerm Λ₀ x.val c e.val)
    (Sum.elim (fun e ↦ placeAt (X := fun _ : ↥F ↦ G) e (linkMeanMatrix G))
      fun e ↦ placeAt (X := fun _ : ↥F ↦ G) e (unitMatrix G))
  mem i := by
    rcases i with (p | x) | (e | e)
    · refine ManyBody.diagonal_mem_supportedOperators (X := fun _ : ↥F ↦ G)
        (f := fun y ↦ if stepsValue (partValue y) (sq p.val) = 1 then 1 else 0) fun y y' h ↦ ?_
      have h2 : stepsValue (partValue y) (sq p.val) = stepsValue (partValue y') (sq p.val) :=
        stepsValue_congr fun s hs ↦ by
          rw [partValue, partValue]
          split_ifs with he
          · exact h ⟨s.1, he⟩ (mem_filter.2 ⟨mem_univ _, s, hs, rfl⟩)
          · rfl
      rw [h2]
    · exact StarSubalgebra.smul_mem _ (sum_mem fun c _ ↦ permMatrix_mem_supported fun e he ↦
        linkPerm_of_ne Λ₀ (fun h ↦ he (mem_filter.2 ⟨mem_univ _, h⟩)) c) _
    · exact placeAt_mem_supportedOperators (X := fun _ : ↥F ↦ G) _ _
    · exact placeAt_mem_supportedOperators (X := fun _ : ↥F ↦ G) _ _

end PartTerms

section Embedding

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

omit [Group G] [Fintype G] [DecidableEq F] in
theorem placeAlong_permMatrix (σ : F ↪ E) {π : F → Equiv.Perm G} {π' : E → Equiv.Perm G}
    (h : ∀ f, π' (σ f) = π f) (h' : ∀ e, (∀ f, σ f ≠ e) → π' e = 1) :
    placeAlong (X := fun _ ↦ G) σ (permMatrix π) = permMatrix π' := by
  ext g g'
  rw [placeAlong_apply]
  simp only [permMatrix, of_apply]
  by_cases h1 : ∀ e, (∀ f, σ f ≠ e) → g e = g' e
  · rw [ite_eq_left h1]
    refine if_congr ⟨fun h2 ↦ funext fun e ↦ ?_, fun h2 ↦ funext fun f ↦ ?_⟩ rfl rfl
    · by_cases he : ∃ f, σ f = e
      · obtain ⟨f, rfl⟩ := he
        rw [h]
        exact congrFun h2 f
      · push Not at he
        rw [h' e he, Equiv.Perm.one_apply, h1 e he]
    · rw [← h]
      exact congrFun h2 (σ f)
  · rw [ite_eq_right h1]
    refine (ite_eq_right fun h2 ↦ h1 fun e he ↦ ?_).symm
    rw [h2]
    beta_reduce
    rw [h' e he, Equiv.Perm.one_apply]

omit [Group G] [Fintype G] in
theorem placeAlong_placeAt (σ : F ↪ E) (f : F) (M : Matrix G G ℂ) :
    placeAlong (X := fun _ ↦ G) σ (placeAt (X := fun _ : F ↦ G) f M) =
      placeAt (X := fun _ : E ↦ G) (σ f) M := by
  rw [placeAt_eq_piKronecker, placeAt_eq_piKronecker]
  refine placeAlong_piKronecker (X := fun _ : E ↦ G) σ _ _ (fun u ↦ ?_) fun e he ↦ ?_
  · by_cases hu : u = f
    · subst hu
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne fun h ↦ hu (σ.injective h)]
  · exact Function.update_of_ne (he f).symm _ _

end Embedding

/-! ### Finite lattices -/

/-- **A finite lattice that is locally a given infinite one**: the vertices, links and plaquettes of
the infinite lattice are mapped to those of the finite one, compatibly with the ends of the links
and the steps of the plaquettes. -/
structure FinitePatch (Λ₀ : Lattice 𝕍 𝔼) (sq : ℙ → List (𝔼 × Bool)) : Type 1 where
  /-- The vertices. -/
  V : Type
  /-- The links. -/
  E : Type
  /-- The plaquettes. -/
  P : Type
  /-- There are finitely many vertices. -/
  fintypeV : Fintype V
  /-- Equality of the vertices. -/
  decEqV : DecidableEq V
  /-- There are finitely many links. -/
  fintypeE : Fintype E
  /-- Equality of the links. -/
  decEqE : DecidableEq E
  /-- There are finitely many plaquettes. -/
  fintypeP : Fintype P
  /-- The finite lattice. -/
  Λ : Lattice V E
  /-- Its plaquettes. -/
  plaq : P → Σ x : V, Λ.Path x x
  /-- The image of a vertex. -/
  vertex : 𝕍 → V
  /-- The image of a link. -/
  link : 𝔼 → E
  /-- The image of a plaquette. -/
  plaquette : ℙ → P
  /-- The start of the image of a link. -/
  src_link : ∀ e, Λ.src (link e) = vertex (Λ₀.src e)
  /-- The end of the image of a link. -/
  dst_link : ∀ e, Λ.dst (link e) = vertex (Λ₀.dst e)
  /-- The steps of the image of a plaquette. -/
  steps_plaquette : ∀ p, (plaq (plaquette p)).2.steps = (sq p).map (Prod.map link id)

namespace FinitePatch

attribute [instance] fintypeV decEqV fintypeE decEqE fintypeP

variable {Λ₀ : Lattice 𝕍 𝔼} {sq : ℙ → List (𝔼 × Bool)} (Q : FinitePatch Λ₀ sq)

variable (G) in
/-- The Hamiltonian in two fields on the finite lattice. -/
abbrev hamiltonian (a b J h : ℝ) :
    EuclideanSpace ℂ (Q.E → G) →ₗ[ℂ] EuclideanSpace ℂ (Q.E → G) :=
  twoFieldHamiltonian Q.Λ Q.plaq a b J h

/-- The numbers of links of the plaquettes and of the vertices, and of plaquettes at a link, are
bounded. -/
structure IsBounded (k D : ℕ) : Prop where
  /-- A plaquette has at most `k` links. -/
  plaquette_le : ∀ p, (Q.plaq p).2.links.card ≤ k
  /-- A vertex has at most `k` links. -/
  star_le : ∀ v, (starLinks Q.Λ v).card ≤ k
  /-- A link is in at most `D - 4` plaquettes. -/
  link_le : ∀ e, (univ.filter fun p ↦ e ∈ (Q.plaq p).2.links).card + 4 ≤ D

/-- **A part of the infinite lattice embeds**: the vertices `S`, the plaquettes `T` and the links
`F` have different images, and all links at the vertices and of the plaquettes belong to the part.
-/
structure Embeds (S : Finset 𝕍) (T : Finset ℙ) (F : Finset 𝔼) : Prop where
  /-- The links of the part have different images. -/
  link_inj : Set.InjOn Q.link F
  /-- The vertices of the part have different images. -/
  vertex_inj : Set.InjOn Q.vertex S
  /-- The plaquettes of the part have different images. -/
  plaquette_inj : Set.InjOn Q.plaquette T
  /-- A link of the part starts at a vertex of the part if the images do. -/
  src_eq : ∀ e ∈ F, ∀ x ∈ S, Q.vertex (Λ₀.src e) = Q.vertex x → Λ₀.src e = x
  /-- A link of the part ends at a vertex of the part if the images do. -/
  dst_eq : ∀ e ∈ F, ∀ x ∈ S, Q.vertex (Λ₀.dst e) = Q.vertex x → Λ₀.dst e = x
  /-- The links of the plaquettes belong to the part. -/
  steps_mem : ∀ p ∈ T, ∀ s ∈ sq p, s.1 ∈ F
  /-- The links at the vertices belong to the part. -/
  star_mem : ∀ x ∈ S, ∀ e, Q.Λ.src e = Q.vertex x ∨ Q.Λ.dst e = Q.vertex x → ∃ f ∈ F, Q.link f = e

/-- **The finite lattice covers the links in `B` up to the distance `n`**, by a part of the infinite
lattice with the vertices `S`, the plaquettes `T` and the links `F`. -/
structure Covers (S : Finset 𝕍) (T : Finset ℙ) (F B : Finset 𝔼) (n : ℕ) : Prop
    extends Q.Embeds S T F where
  /-- The links in `B` belong to the part. -/
  subset : B ⊆ F
  /-- A distance from `B`: all terms at a distance less than `n` come from the part. -/
  level : ∃ lev : Q.E → ℕ, IsLevel (fieldLinks Q.Λ Q.plaq) lev ∧ (∀ f ∈ B, lev (Q.link f) = 0) ∧
    (∀ p, (∀ e ∈ (Q.plaq p).2.links, lev e < n) → ∃ p' ∈ T, Q.plaquette p' = p) ∧
    (∀ v, (∀ e ∈ starLinks Q.Λ v, lev e < n) → ∃ x ∈ S, Q.vertex x = v) ∧
    ∀ e, lev e < n → ∃ f ∈ F, Q.link f = e

/-- The image of an operator on the links in `B`: it acts on the images of these links. -/
def place {B : Finset 𝔼} (K : Matrix (↥B → G) (↥B → G) ℂ) : Matrix (Q.E → G) (Q.E → G) ℂ :=
  open scoped Classical in .of fun g g' ↦ if ∀ e, (∀ f : ↥B, Q.link f.val ≠ e) → g e = g' e then
    K (fun f ↦ g (Q.link f.val)) fun f ↦ g' (Q.link f.val) else 0

/-- The links of a part as links of the finite lattice. -/
def linkEmb {F : Finset 𝔼} (h : Set.InjOn Q.link F) : ↥F ↪ Q.E :=
  ⟨fun e ↦ Q.link e.val, fun e e' he ↦ Subtype.ext (h e.property e'.property he)⟩

omit [Group G] [Fintype G] in
omit [DecidableEq 𝕍] [DecidableEq 𝔼] in
theorem place_eq {B : Finset 𝔼} (h : Set.InjOn Q.link B) (K : Matrix (↥B → G) (↥B → G) ℂ) :
    Q.place K = placeAlong (X := fun _ : Q.E ↦ G) (Q.linkEmb h) K := by
  ext g g'
  rw [placeAlong_apply]
  exact if_congr Iff.rfl rfl rfl

/-- A part in a larger one. -/
def partEmb {B F : Finset 𝔼} (h : B ⊆ F) : ↥B ↪ ↥F :=
  Subtype.impEmbedding (· ∈ B) (· ∈ F) fun _ he ↦ h he

namespace Embeds

variable {Q} {S : Finset 𝕍} {T : Finset ℙ} {F : Finset 𝔼} (hQ : Q.Embeds S T F)
include hQ

/-- The terms of the finite lattice in the part. -/
def index : (↥T ⊕ ↥S) ⊕ (↥F ⊕ ↥F) ↪ (Q.P ⊕ Q.V) ⊕ (Q.E ⊕ Q.E) :=
  (Function.Embedding.sumMap
    ⟨fun p ↦ Q.plaquette p.val, fun p p' h ↦
      Subtype.ext (hQ.plaquette_inj p.property p'.property h)⟩
    ⟨fun x ↦ Q.vertex x.val, fun x x' h ↦
      Subtype.ext (hQ.vertex_inj x.property x'.property h)⟩).sumMap
    ((Q.linkEmb hQ.link_inj).sumMap (Q.linkEmb hQ.link_inj))

omit [DecidableEq 𝕍] [DecidableEq 𝔼] in
theorem mem_star_iff {x : 𝕍} (hx : x ∈ S) {e : 𝔼} (he : e ∈ F) :
    (Q.Λ.src (Q.link e) = Q.vertex x ∨ Q.Λ.dst (Q.link e) = Q.vertex x) ↔
      (Λ₀.src e = x ∨ Λ₀.dst e = x) := by
  rw [Q.src_link, Q.dst_link]
  exact or_congr ⟨hQ.src_eq e he x hx, fun h ↦ by rw [h]⟩
    ⟨hQ.dst_eq e he x hx, fun h ↦ by rw [h]⟩

omit [Fintype G] [DecidableEq G] in
omit [DecidableEq 𝔼] in
theorem linkPerm_link {x : 𝕍} (hx : x ∈ S) (c : G) {e : 𝔼} (he : e ∈ F) :
    linkPerm Q.Λ (Q.vertex x) c (Q.link e) = linkPerm Λ₀ x c e := by
  rw [linkPerm, linkPerm, Q.src_link, Q.dst_link]
  simp only [Pi.mulSingle_apply]
  congr 3
  · exact propext ⟨hQ.src_eq e he x hx, fun h ↦ by rw [h]⟩
  · congr 1
    exact propext ⟨hQ.dst_eq e he x hx, fun h ↦ by rw [h]⟩

/-- **The finite lattice contains the terms of the part.** -/
theorem isPart : IsPart (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj) hQ.index
    (fieldTerms G Q.Λ Q.plaq) (partTerms G Λ₀ sq S T F) where
  support j := by
    rcases j with (p | x) | (e | e)
    · ext e
      change e ∈ (Q.plaq (Q.plaquette p.val)).2.links ↔ _
      rw [Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset, Lattice.Path.linkList,
        Q.steps_plaquette, mem_map]
      simp only [List.map_map, List.mem_map, Function.comp_apply, Prod.map_fst]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨s.1, hQ.steps_mem p.val p.property s hs⟩,
          mem_filter.2 ⟨mem_univ _, s, hs, rfl⟩, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨s, hs, h⟩ := (mem_filter.1 hf).2
        exact ⟨s, hs, congrArg Q.link h⟩
    · ext e
      change e ∈ starLinks Q.Λ (Q.vertex x.val) ↔ _
      rw [starLinks, mem_filter, mem_map]
      constructor
      · rintro ⟨-, h⟩
        obtain ⟨f, hf, rfl⟩ := hQ.star_mem x.val x.property e h
        exact ⟨⟨f, hf⟩, mem_filter.2 ⟨mem_univ _, (hQ.mem_star_iff x.property hf).1 h⟩, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨mem_univ _, (hQ.mem_star_iff x.property f.property).2 (mem_filter.1 hf).2⟩
    · exact (map_singleton _ _).symm
    · exact (map_singleton _ _).symm
  term j := by
    rcases j with (p | x) | (e | e)
    · refine Eq.trans ?_ (placeAlong_diagonal (X := fun _ : Q.E ↦ G) _ _).symm
      change flatMatrix _ _ (Q.plaquette p.val) = _
      rw [flatMatrix]
      congr 1
      funext g
      refine if_congr (Eq.congr_left ?_) rfl rfl
      rw [holonomy_eq_stepsValue, Q.steps_plaquette, stepsValue_map]
      refine stepsValue_congr fun s hs ↦ ?_
      rw [partValue, dite_eq_left (hQ.steps_mem p.val p.property s hs)]
      rfl
    · change (Fintype.card G : ℂ)⁻¹ • ∑ c : G, permMatrix (linkPerm Q.Λ (Q.vertex x.val) c) =
        placeAlong _ ((Fintype.card G : ℂ)⁻¹ • ∑ c : G, permMatrix _)
      rw [placeAlong_smul, placeAlong_sum]
      congr 1
      refine sum_congr rfl fun c _ ↦ (placeAlong_permMatrix _
        (fun f ↦ hQ.linkPerm_link x.property c f.property) fun e he ↦ ?_).symm
      refine linkPerm_of_ne Q.Λ (fun h ↦ ?_) c
      obtain ⟨f, hf, h'⟩ := hQ.star_mem x.val x.property e h
      exact he ⟨f, hf⟩ h'
    · exact (placeAlong_placeAt (Q.linkEmb hQ.link_inj) e (linkMeanMatrix G)).symm
    · exact (placeAlong_placeAt (Q.linkEmb hQ.link_inj) e (unitMatrix G)).symm

end Embeds

namespace Covers

variable {Q} {S : Finset 𝕍} {T : Finset ℙ} {F B : Finset 𝔼} {n : ℕ} (hQ : Q.Covers S T F B n)
include hQ

omit [Group G] [Fintype G] in
omit [DecidableEq 𝕍] in
theorem place_eq (K : Matrix (↥B → G) (↥B → G) ℂ) : Q.place K =
    placeAlong (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj)
      (placeAlong (X := fun _ : ↥F ↦ G) (partEmb hQ.subset) K) :=
  (Q.place_eq (hQ.link_inj.mono hQ.subset) K).trans
    (placeAlong_placeAlong (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj)
      (partEmb hQ.subset) K).symm

omit [DecidableEq 𝕍] [DecidableEq 𝔼] in
theorem exists_index {lev : Q.E → ℕ}
    (h1 : ∀ p, (∀ e ∈ (Q.plaq p).2.links, lev e < n) → ∃ p' ∈ T, Q.plaquette p' = p)
    (h2 : ∀ v, (∀ e ∈ starLinks Q.Λ v, lev e < n) → ∃ x ∈ S, Q.vertex x = v)
    (h3 : ∀ e, lev e < n → ∃ f ∈ F, Q.link f = e) (i : (Q.P ⊕ Q.V) ⊕ (Q.E ⊕ Q.E))
    (hi : ∀ e ∈ fieldLinks Q.Λ Q.plaq i, lev e < n) : ∃ j, hQ.toEmbeds.index j = i := by
  rcases i with (p | v) | (e | e)
  · obtain ⟨p', hp, h⟩ := h1 p hi
    exact ⟨.inl (.inl ⟨p', hp⟩), congrArg (fun p ↦ Sum.inl (Sum.inl p)) h⟩
  · obtain ⟨x, hx, h⟩ := h2 v hi
    exact ⟨.inl (.inr ⟨x, hx⟩), congrArg (fun v ↦ Sum.inl (Sum.inr v)) h⟩
  · obtain ⟨f, hf, h⟩ := h3 e (hi e (mem_singleton_self e))
    exact ⟨.inr (.inl ⟨f, hf⟩), congrArg (fun e ↦ Sum.inr (Sum.inl e)) h⟩
  · obtain ⟨f, hf, h⟩ := h3 e (hi e (mem_singleton_self e))
    exact ⟨.inr (.inr ⟨f, hf⟩), congrArg (fun e ↦ Sum.inr (Sum.inr e)) h⟩

end Covers

end FinitePatch

/-! ### Strong fields -/

variable (G) in
/-- **Strong fields for all couplings up to `v/2`**: `a, h ≥ 0`, `|b|, |J| ≤ v/2` and
`C v ≤ δ(a, h)`. -/
structure IsStrongUpTo (C b J v : ℝ) (p : ℝ × ℝ) : Prop where
  /-- The first field. -/
  fst_nonneg : 0 ≤ p.1
  /-- The second field. -/
  snd_nonneg : 0 ≤ p.2
  /-- The constant is positive. -/
  const_pos : 0 < C
  /-- The bound is positive. -/
  pos : 0 < v
  /-- The coupling of the plaquettes. -/
  abs_b_le : |b| ≤ v / 2
  /-- The coupling of the vertices. -/
  abs_J_le : |J| ≤ v / 2
  /-- The gap of one link is large. -/
  le_gap : C * v ≤ linkGap (Fintype.card G) p.1 p.2

namespace IsStrongUpTo

variable {Λ₀ : Lattice 𝕍 𝔼} {sq : ℙ → List (𝔼 × Bool)}

omit [Group G] [DecidableEq G] in
theorem gap_pos {C b J v : ℝ} {p : ℝ × ℝ} (h : IsStrongUpTo G C b J v p) :
    0 < linkGap (Fintype.card G) p.1 p.2 :=
  (mul_pos h.const_pos h.pos).trans_le h.le_gap

variable {k D : ℕ} {b J v : ℝ} {p : ℝ × ℝ} (h : IsStrongUpTo G (expansionConstant k D) b J v p)
include h

omit [Group G] [DecidableEq G] in
theorem weak : 2 * Real.exp 1 * (√2 ^ k * v) * D * (k + 1) ≤
    linkGap (Fintype.card G) p.1 p.2 := by
  refine le_trans (le_of_eq ?_) h.le_gap
  rw [expansionConstant]
  ring

omit [DecidableEq 𝕍] [DecidableEq 𝔼] in
/-- **A lowest state exists.** -/
theorem exists_isLowest (hk : 1 ≤ k) {Q : FinitePatch Λ₀ sq} (hb : Q.IsBounded k D) :
    ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (Q.E → G)),
      IsLowestTwoField Q.Λ Q.plaq p.1 b J p.2 E₀ f := by
  have h0 : max |b| |J| ≤ v := (max_le h.abs_b_le h.abs_J_le).trans (by linarith [h.pos])
  obtain ⟨E₀, f, h1, h2, h3, -⟩ := (hasOneLevel_twoFieldHamiltonian Q.Λ Q.plaq hk hb.plaquette_le
    hb.star_le (D := D) (fun e ↦ by have := hb.link_le e; omega) h.fst_nonneg h.snd_nonneg
    h.gap_pos (b := b) (J := J) (le_trans (by
      calc _ = 2 * Real.exp 1 * (√2 ^ k * max |b| |J|) * D * (k + 1) := by ring
        _ ≤ _ := by gcongr) h.weak)).exists_le_inner (isSymmetric_twoFieldHamiltonian _ _ _ _ _ _)
          (mul_nonneg (by positivity) h.gap_pos.le)
  exact ⟨E₀, f, h1, h2, h3⟩

omit [DecidableEq 𝕍] [DecidableEq 𝔼] in
/-- **The expectations of a local operator are Lipschitz continuous in the couplings**, on every
finite lattice. -/
theorem norm_expectation_sub_le (hk : 1 ≤ k) {Q : FinitePatch Λ₀ sq} (hb : Q.IsBounded k D)
    {a' b' J' h' η : ℝ} (ha' : |a' - p.1| ≤ η) (hb' : |b' - b| ≤ η) (hJ' : |J' - J| ≤ η)
    (hh' : |h' - p.2| ≤ η) {E₀ E₀' : ℝ} {f f' : EuclideanSpace ℂ (Q.E → G)}
    (hf : IsLowestTwoField Q.Λ Q.plaq p.1 b J p.2 E₀ f)
    (hf' : IsLowestTwoField Q.Λ Q.plaq a' b' J' h' E₀' f')
    {O : Matrix (Q.E → G) (Q.E → G) ℂ} {s : Finset Q.E}
    (hO : O ∈ supportedOperators (fun _ : Q.E ↦ G) s) :
    ‖stateMean f' O - stateMean f O‖ ≤ 8 * localBound k s.card ‖O‖ * (η / v) :=
  GroupElement.norm_expectation_sub_le Q.Λ Q.plaq hk hb.plaquette_le hb.star_le hb.link_le
    h.fst_nonneg h.snd_nonneg h.gap_pos h.pos h.weak h.abs_b_le h.abs_J_le ha' hb' hJ' hh' hf hf' hO

/-- **The expectations on two finite lattices that cover the links of the operator are exponentially
close.** -/
theorem norm_mean_sub_mean_le (hk : 1 ≤ k) {Q₁ Q₂ : FinitePatch Λ₀ sq} (hb₁ : Q₁.IsBounded k D)
    (hb₂ : Q₂.IsBounded k D) {S : Finset 𝕍} {T : Finset ℙ} {F B : Finset 𝔼} {n : ℕ}
    (hQ₁ : Q₁.Covers S T F B n) (hQ₂ : Q₂.Covers S T F B n) {E₁ E₂ : ℝ}
    {f₁ : EuclideanSpace ℂ (Q₁.E → G)} {f₂ : EuclideanSpace ℂ (Q₂.E → G)}
    (hf₁ : IsLowestTwoField Q₁.Λ Q₁.plaq p.1 b J p.2 E₁ f₁)
    (hf₂ : IsLowestTwoField Q₂.Λ Q₂.plaq p.1 b J p.2 E₂ f₂)
    {K : Matrix (↥B → G) (↥B → G) ℂ} {s : Finset ↥B}
    (hK : K ∈ supportedOperators (fun _ : ↥B ↦ G) s) :
    ‖stateMean f₁ (Q₁.place K) - stateMean f₂ (Q₂.place K)‖ ≤
      8 * localBound k s.card ‖K‖ * (1 / 2) ^ n := by
  obtain ⟨Ω, h1, h2, h3⟩ := exists_link_gap (G := G) h.fst_nonneg h.snd_nonneg h.gap_pos
  have hΦ : ∀ {Q : FinitePatch Λ₀ sq}, Q.IsBounded k D → IsWeakUpTo
      (fieldTerms G Q.Λ Q.plaq) (linkGap (Fintype.card G) p.1 p.2) v k D := fun {Q} hb ↦
    isWeakUpTo_fieldTerms Q.Λ Q.plaq hk hb.plaquette_le hb.star_le hb.link_le h.gap_pos h.pos
      h.weak
  obtain ⟨lev₁, hl₁, hz₁, hp₁, hv₁, he₁⟩ := hQ₁.level
  obtain ⟨lev₂, hl₂, hz₂, hp₂, hv₂, he₂⟩ := hQ₂.level
  obtain ⟨r₁, hr₁⟩ := exists_couplingMatrix_mulVec (G := G) Q₁.Λ Q₁.plaq p.1 p.2 p.1 b J p.2
  obtain ⟨r₂, hr₂⟩ := exists_couplingMatrix_mulVec (G := G) Q₂.Λ Q₂.plaq p.1 p.2 p.1 b J p.2
  rw [sub_self, sub_self] at hr₁ hr₂
  rw [stateMean_eq hf₁.ne_zero, stateMean_eq hf₂.ne_zero, hQ₁.place_eq, hQ₂.place_eq]
  have h4 := norm_ground_sub_ground_le h1 h2 h3 (g' := fieldCouplings b J 0 0) (hΦ hb₁)
    (hQ₁.toEmbeds.isPart (G := G)) hl₁ (hΦ hb₂) (hQ₂.toEmbeds.isPart (G := G)) hl₂ (n := n)
    (hQ₁.exists_index hp₁ hv₁ he₁) (hQ₂.exists_index hp₂ hv₂ he₂) (ρ := 1 / 2) (by norm_num)
    (by norm_num) ((norm_fieldCouplings_le h.abs_b_le h.abs_J_le).trans_eq (by ring))
    (fun j ↦ by rcases j with (z | z) | (e | e) <;> rfl)
    ((norm_fieldCouplings_le h.abs_b_le h.abs_J_le).trans_eq (by ring))
    (fun j ↦ by rcases j with (z | z) | (e | e) <;> rfl)
    (isHermitian_of_mulVec (isSymmetric_twoFieldHamiltonian _ _ p.1 b J p.2) hr₁)
    (isHermitian_of_mulVec (isSymmetric_twoFieldHamiltonian _ _ p.1 b J p.2) hr₂)
    (isLowestVector_of_mulVec hf₁.ne_zero hf₁.energy hf₁.lowest hr₁)
    (isLowestVector_of_mulVec hf₂.ne_zero hf₂.energy hf₂.lowest hr₂)
    (placeAlong_mem_supportedOperators_map (X := fun _ : ↥F ↦ G)
      (FinitePatch.partEmb hQ₁.subset) hK)
    (fun f hf ↦ by
      obtain ⟨e, -, rfl⟩ := mem_map.1 hf
      exact hz₁ e.val e.property)
    (fun f hf ↦ by
      obtain ⟨e, -, rfl⟩ := mem_map.1 hf
      exact hz₂ e.val e.property)
  rwa [norm_placeAlong, card_map] at h4

end IsStrongUpTo

/-! ### The limit of a family of lattices -/

section Family

variable {Λ₀ : Lattice 𝕍 𝔼} {sq : ℙ → List (𝔼 × Bool)} (Q : ∀ (L : ℕ) [NeZero L], FinitePatch Λ₀ sq)
  (rad : Finset 𝔼 → ℕ)

/-- **A family of finite lattices that exhausts the infinite one**: if `L > 2 (n + rad B) + 2`, the
lattice with the number `L` covers the links in `B` up to the distance `n`. -/
structure Exhausts (k D : ℕ) : Prop where
  /-- The numbers of neighbours are bounded. -/
  bounded : ∀ (L : ℕ) [NeZero L], 2 ≤ L → (Q L).IsBounded k D
  /-- Large lattices cover a finite set. -/
  covers : ∀ (B : Finset 𝔼) (n : ℕ), ∃ S T F, ∀ (L : ℕ) [NeZero L], 2 * (n + rad B) + 2 < L →
    (Q L).Covers S T F B n

variable (G) in
/-- **The expectations of the local operators in the infinite lattice.** The numbers `ω B K`, for
the matrices `K` on the links in a finite set `B`, are the limits of the expectations in the lowest
states of the finite lattices, with the error `8 · 2^{m/2} e^{m/k} ‖K‖ 2^{-n}` for an operator on
`m` links of `B` and all lattices with `L > 2 (n + rad B) + 2`. -/
def IsLimitMean (k : ℕ) (b J : ℝ) (p : ℝ × ℝ)
    (ω : ∀ B : Finset 𝔼, Matrix (↥B → G) (↥B → G) ℂ → ℂ) : Prop :=
  ∀ (B : Finset 𝔼) (n L : ℕ) [NeZero L], 2 * (n + rad B) + 2 < L →
    ∀ (E₀ : ℝ) (f : EuclideanSpace ℂ ((Q L).E → G)),
      IsLowestTwoField (Q L).Λ (Q L).plaq p.1 b J p.2 E₀ f →
        ∀ (K : Matrix (↥B → G) (↥B → G) ℂ) (s : Finset ↥B),
          K ∈ supportedOperators (fun _ : ↥B ↦ G) s →
            ‖stateMean f ((Q L).place K) - ω B K‖ ≤ 8 * localBound k s.card ‖K‖ * (1 / 2) ^ n

theorem tendsto_half_pow (x : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ x * (1 / 2) ^ m) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul x

variable {Q rad} {k D : ℕ}

/-- **The expectations of all local operators converge**, exponentially fast. -/
theorem IsStrongUpTo.exists_isLimitMean (hQ : Exhausts Q rad k D) (hk : 1 ≤ k) {b J v : ℝ}
    {p : ℝ × ℝ} (h : IsStrongUpTo G (expansionConstant k D) b J v p) :
    ∃ ω, IsLimitMean G Q rad k b J p ω := by
  choose E₀ f hf using fun m : ℕ ↦ h.exists_isLowest hk (hQ.bounded (m + 2) (by omega))
  have hsub : ∀ (B : Finset 𝔼) (n i j : ℕ), n ≤ i → n ≤ j → ∀ (K : Matrix (↥B → G) (↥B → G) ℂ)
      (s : Finset ↥B), K ∈ supportedOperators (fun _ : ↥B ↦ G) s →
        ‖stateMean (f (2 * (i + rad B) + 1)) ((Q _).place K) -
          stateMean (f (2 * (j + rad B) + 1)) ((Q _).place K)‖ ≤
            8 * localBound k s.card ‖K‖ * (1 / 2) ^ n := fun B n i j hi hj K s hK ↦ by
    obtain ⟨S, T, F, hc⟩ := hQ.covers B n
    exact h.norm_mean_sub_mean_le hk (hQ.bounded _ (by omega)) (hQ.bounded _ (by omega))
      (hc _ (by omega))
      (hc _ (by omega)) (hf _) (hf _) hK
  have hlim : ∀ (B : Finset 𝔼) (K : Matrix (↥B → G) (↥B → G) ℂ), ∃ z : ℂ,
      Filter.Tendsto (fun i : ℕ ↦ stateMean (f (2 * (i + rad B) + 1)) ((Q _).place K)) Filter.atTop
        (nhds z) := fun B K ↦ by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0
      (fun m ↦ 8 * localBound k (univ : Finset ↥B).card ‖K‖ * (1 / 2) ^ m)
      (fun i j m hi hj ↦ ?_) (tendsto_half_pow _))
    rw [dist_eq_norm]
    exact hsub B m i j hi hj K univ (by rw [supportedOperators_univ]; trivial)
  choose ω hω using hlim
  refine ⟨ω, fun B n L _ hL E₁ f₁ hf₁ K s hK ↦ ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.sub (hω B K)).norm
    (Filter.eventually_atTop.2 ⟨n, fun i hi ↦ ?_⟩)
  obtain ⟨S, T, F, hc⟩ := hQ.covers B n
  exact h.norm_mean_sub_mean_le hk (hQ.bounded _ (by omega)) (hQ.bounded _ (by omega)) (hc _ hL)
    (hc _ (by omega)) hf₁ (hf _) hK

omit [DecidableEq 𝕍] in
/-- **The expectations in the infinite lattice are Lipschitz continuous in the fields.** -/
theorem IsStrongUpTo.norm_limitMean_sub_le (hQ : Exhausts Q rad k D) (hk : 1 ≤ k) {b J v v' : ℝ}
    {p p' : ℝ × ℝ} (h : IsStrongUpTo G (expansionConstant k D) b J v p)
    (h' : IsStrongUpTo G (expansionConstant k D) b J v' p')
    {ω ω' : ∀ B : Finset 𝔼, Matrix (↥B → G) (↥B → G) ℂ → ℂ} (hω : IsLimitMean G Q rad k b J p ω)
    (hω' : IsLimitMean G Q rad k b J p' ω') {B : Finset 𝔼} {K : Matrix (↥B → G) (↥B → G) ℂ}
    {s : Finset ↥B} (hK : K ∈ supportedOperators (fun _ : ↥B ↦ G) s) :
    ‖ω' B K - ω B K‖ ≤ 8 * localBound k s.card ‖K‖ * (dist p' p / v) := by
  set A := 8 * localBound k s.card ‖K‖ with hA
  have key : ∀ m : ℕ, ‖ω' B K - ω B K‖ ≤ A * (dist p' p / v) + 2 * A * (1 / 2) ^ m := fun m ↦ by
    obtain ⟨E₀, f, hf⟩ := h.exists_isLowest hk (hQ.bounded (2 * (m + rad B) + 3) (by omega))
    obtain ⟨E₀', f', hf'⟩ := h'.exists_isLowest hk (hQ.bounded (2 * (m + rad B) + 3) (by omega))
    have h1 := hω B m _ (by omega) E₀ f hf K s hK
    have h2 := hω' B m _ (by omega) E₀' f' hf' K s hK
    obtain ⟨S, T, F, hc⟩ := hQ.covers B m
    have hc' := hc (2 * (m + rad B) + 3) (by omega)
    have h3 := h.norm_expectation_sub_le hk (hQ.bounded _ (by omega)) (η := dist p' p)
      ((Real.dist_eq _ _).symm.trans_le (le_max_left _ _))
      (by rw [sub_self, abs_zero]; exact dist_nonneg)
      (by rw [sub_self, abs_zero]; exact dist_nonneg)
      ((Real.dist_eq _ _).symm.trans_le (le_max_right _ _)) hf hf'
      (placeAlong_mem_supportedOperators_map (X := fun _ ↦ G)
        ((Q (2 * (m + rad B) + 3)).linkEmb (hc'.link_inj.mono hc'.subset)) hK)
    rw [norm_placeAlong, card_map, ← FinitePatch.place_eq] at h3
    have h4 : ω' B K - ω B K = (stateMean f' ((Q _).place K) - stateMean f ((Q _).place K)) -
        (stateMean f' ((Q _).place K) - ω' B K) + (stateMean f ((Q _).place K) - ω B K) := by ring
    rw [h4]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) h1).trans ?_)
    linarith
  have h1 := (tendsto_half_pow (2 * A)).const_add (A * (dist p' p / v))
  rw [add_zero] at h1
  exact ge_of_tendsto' h1 key

end Family

/-! ### The densities -/

/-- Means of families of numbers that are close. -/
theorem abs_mean_sub_mean_le {ι : Type*} [Fintype ι] {x x' : ι → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, |x' i - x i| ≤ A) :
    |(∑ i, (1 - x' i)) / Fintype.card ι - (∑ i, (1 - x i)) / Fintype.card ι| ≤ A := by
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hA ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ A fun i _ ↦ ?_).trans_eq ?_))
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact h i
  · rw [card_univ, nsmul_eq_mul, mul_comm]

omit [DecidableEq 𝕍] [DecidableEq 𝔼] in
/-- **The densities of the nontrivial holonomies and of the links with a value other than one are
Lipschitz continuous**, with a constant that does not depend on the size of the lattice. -/
theorem IsStrongUpTo.abs_density_sub_le {Λ₀ : Lattice 𝕍 𝔼} {sq : ℙ → List (𝔼 × Bool)} {k D : ℕ}
    (hk : 1 ≤ k) {Q : FinitePatch Λ₀ sq} (hb : Q.IsBounded k D) {b J v : ℝ} {p p' : ℝ × ℝ}
    (h : IsStrongUpTo G (expansionConstant k D) b J v p) {E₀ E₀' : ℝ}
    {f f' : EuclideanSpace ℂ (Q.E → G)} (hf : IsLowestTwoField Q.Λ Q.plaq p.1 b J p.2 E₀ f)
    (hf' : IsLowestTwoField Q.Λ Q.plaq p'.1 b J p'.2 E₀' f') :
    |vortexMean Q.Λ Q.plaq f' - vortexMean Q.Λ Q.plaq f| ≤
        8 * localBound k k 1 * (dist p' p / v) ∧
      |fieldMean f' - fieldMean f| ≤ 8 * localBound k 1 1 * (dist p' p / v) := by
  have hpq : 0 ≤ dist p' p / v := div_nonneg dist_nonneg h.pos.le
  have hmean : ∀ {O : Matrix (Q.E → G) (Q.E → G) ℂ} {s : Finset Q.E} {m : ℕ},
      O ∈ supportedOperators (fun _ : Q.E ↦ G) s → ‖O‖ ≤ 1 → s.card ≤ m →
        ‖stateMean f' O - stateMean f O‖ ≤ 8 * localBound k m 1 * (dist p' p / v) :=
    fun {O s m} hO hO1 hm ↦ by
      refine (h.norm_expectation_sub_le hk hb (η := dist p' p)
        ((Real.dist_eq _ _).symm.trans_le (le_max_left _ _))
        (by rw [sub_self, abs_zero]; exact dist_nonneg)
        (by rw [sub_self, abs_zero]; exact dist_nonneg)
        ((Real.dist_eq _ _).symm.trans_le (le_max_right _ _)) hf hf' hO).trans ?_
      have h1 := localBound_mono k hm (norm_nonneg O) hO1
      gcongr
  have hB : ∀ m, 0 ≤ 8 * localBound k m 1 * (dist p' p / v) := fun m ↦ by
    have := zero_le_one.trans (le_localBound k m zero_le_one)
    positivity
  have hform : ∀ {ι : Type} [Fintype ι] {N : ℝ} (x : ι → ℝ), N ≠ 0 →
      (∑ i, (N - x i)) / (Fintype.card ι * N) = (∑ i, (1 - x i / N)) / Fintype.card ι :=
    fun {ι} _ {N} x hN ↦ by
      rw [mul_comm, ← div_div, sum_div]
      congr 1
      exact sum_congr rfl fun i _ ↦ by rw [sub_div, div_self hN]
  have hn : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hf.ne_zero)
  have hn' : ‖f'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hf'.ne_zero)
  constructor
  · rw [vortexMean, vortexMean, vortexForm, vortexForm, hform _ hn, hform _ hn']
    refine abs_mean_sub_mean_le (hB k) fun i ↦ ?_
    have h2 := hmean (flatMatrix_mem (G := G) Q.Λ Q.plaq i) (norm_flatMatrix_le _ _ i)
      (hb.plaquette_le i)
    rw [flatMatrix, stateMean_diagonal, stateMean_diagonal, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h2
    exact h2
  · rw [fieldMean, fieldMean, fieldForm, fieldForm, hform _ hn, hform _ hn']
    refine abs_mean_sub_mean_le (hB 1) fun e ↦ ?_
    have h2 := hmean (placeAt_mem_supportedOperators (X := fun _ : Q.E ↦ G) e (unitMatrix G))
      ((norm_placeAt_le (X := fun _ : Q.E ↦ G) e _).trans norm_unitMatrix_le)
      (card_singleton e).le
    rw [unitMatrix, placeAt_diagonal (X := fun _ : Q.E ↦ G),
      stateMean_diagonal (fun g : Q.E → G ↦ g e = 1),
      stateMean_diagonal (fun g : Q.E → G ↦ g e = 1), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h2
    exact h2

end LGT.GroupElement

end
