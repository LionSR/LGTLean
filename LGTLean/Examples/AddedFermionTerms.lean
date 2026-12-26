/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterClustering
import LGTLean.Examples.PlacedFermionTerms
import LGTLean.Models.YangMills.EvenReordering
import LGTLean.Models.YangMills.EvenTerms

/-!
# Additional terms of a gauge theory with fermions on a placed lattice

An additional interaction of a lattice gauge theory with fermions is a finite family of bounded,
self-adjoint, gauge-invariant operators, each in the net of the even operators of a set of links and
vertices of bounded size and diameter, that act on states of the links of bounded electric energy
only (`LGT.YangMills.MatterLattice.IsCutInteraction`). The terms need not be Wilson loops or
hopping terms.

Every term is a sum of parts, one for every even set of vertices whose parities it changes. For
every part there is an operator without strings that the field on the edges of the plane dresses
(`LGT.YangMills.MatterLattice.IsCutInteraction.exists_dressedPart`), within a bounded distance
from the sites of the term.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PositionParity LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

section Definition

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*}
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- **An additional interaction with a cutoff**: self-adjoint gauge-invariant operators `h_i` of
norm at most `J` in the regions `S_i` of a net `𝔄` of operators on the links and vertices. A region
has at most `N` sites and the diameter `R`, and a site belongs to at most `n₁` regions. A term
connects only configurations in which the sites of its region have electric energies of at most
`ε₁`. -/
structure IsCutInteraction (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm)) (o : κ) (μ₀ : m) (ev : κ → ℝ)
    (𝔄 : LocalNet ℂ (E ⊕ V) (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)))
    {Λ' : Finset (ℤ × ℤ)} (pos : E ⊕ V → ↥Λ') {I : Type*} [Fintype I]
    (h : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) (S : I → Finset (E ⊕ V))
    (J ε₁ : ℝ) (N n₁ R : ℕ) : Prop where
  /-- The term is an operator of its region. -/
  mem : ∀ i, h i ∈ 𝔄.region (S i)
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ i, IsSelfAdjoint (h i)
  /-- The norm of a term. -/
  norm_le : ∀ i, ‖h i‖ ≤ J
  /-- The terms are gauge invariant. -/
  physical : ∀ i, IsPhysicalOperator b bm Λ matter o μ₀ (h i)
  /-- The number of sites of a region. -/
  card_le : ∀ i, (S i).card ≤ N
  /-- The number of regions that contain a site. -/
  card_filter_le : ∀ s, (Finset.univ.filter fun i ↦ s ∈ S i).card ≤ n₁
  /-- The diameter of a region. -/
  edist_le : ∀ i, ∀ s ∈ S i, ∀ s' ∈ S i, (planeDomainGraph Λ').edist (pos s) (pos s') ≤ R
  /-- The electric energies of the configurations that a term connects. -/
  energy_le : ∀ i x y, h i (ketL2 y) x ≠ 0 → ∀ s ∈ S i, ev (x s).1 ≤ ε₁ ∧ ev (y s).1 ≤ ε₁

/-- **The additional interaction in another order of the vertices.** -/
theorem IsCutInteraction.reorder {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
    {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
    {q : V → m → ℂ} {o : κ} {μ₀ : m} {ev : κ → ℝ} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
    {I : Type*} [Fintype I]
    {h : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} {S : I → Finset (E ⊕ V)}
    {J ε₁ : ℝ} {N n₁ R : ℕ} {r : V ↪ ℕ}
    (H : IsCutInteraction b bm Λ matter o μ₀ ev (evenNet κ q μ₀ r) pos h S J ε₁ N n₁ R)
    (hF : IsFermionMatter bm matter τ q)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (r' : V ↪ ℕ) :
    IsCutInteraction b bm Λ matter o μ₀ ev (evenNet κ q μ₀ r') pos
      (fun i ↦ reorderL2 b bm Λ matter τ r r' * h i * reorderL2 b bm Λ matter τ r r') S
      J ε₁ N n₁ R := by
  obtain ⟨g, hg⟩ := exists_reorderL2_conj (b := b) (Λ := Λ) (E := E) hF μ₀ r r'
  exact
  { H with
    mem := fun i ↦ reorderL2_conj_mem_evenNet hF μ₀ r r' (H.mem i)
    isSelfAdjoint := fun i ↦ by
      rw [hg]
      have h1 : ∀ a : (E ⊕ V → κ × m) → ZMod 2, star (signOp a) = signOp a := fun a ↦
        (FluxTail.isSelfAdjoint_mulOp (fun x ↦ (-1 : ℝ) ^ (a x).val) 1
          fun _ ↦ abs_neg_one_pow_val _).star_eq
      rw [IsSelfAdjoint, star_mul, star_mul, h1, (H.isSelfAdjoint i).star_eq, mul_assoc]
    norm_le := fun i ↦ by
      rw [hg]
      refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (norm_signOp_le_one _)
        (norm_nonneg _) (by positivity)).trans ?_)
      rw [mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_signOp_le_one _)).trans (H.norm_le i)
    physical := fun i ↦
      { gauge := fun g ↦ by
          have h1 : Commute (MatterSites.gaugeL2 b bm Λ matter g)
              (reorderL2 b bm Λ matter τ r r') :=
            (commute_extendL2 (isL2Bounded_reorderSign (b := b) (Λ := Λ) (matter := matter)
              hF.mul_self hF.isAdjoint_string r r')
              (MatterSites.isL2Bounded_gauge hl hr hF.unitary g)
              ((siteSystem b bm Λ matter).commute_reorderSign_gauge hF.string r r' g)).symm
          exact (h1.mul_right ((H.physical i).gauge g)).mul_right h1
        idle := fun s ↦ by
          have h1 : Commute (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s))
              (reorderL2 b bm Λ matter τ r r') := by
            refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun k ↦ ?_)
            rw [mul_apply_eq_comp, mul_apply_eq_comp, extendL2_idleSign_apply,
              reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string,
              reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string,
              extendL2_idleSign_apply]
            ring
          exact (h1.mul_right ((H.physical i).idle s)).mul_right h1 }
    energy_le := fun i x y hxy ↦ by
      rw [hg, signOp_mul_mul_apply] at hxy
      exact H.energy_le i x y (right_ne_zero_of_mul hxy) }

end Definition

section EvenSets

variable {V E : Type*}

open Classical in
/-- The even sets of vertices of a region. -/
def evenSets (S : Finset (E ⊕ V)) : Finset (Finset (E ⊕ V)) :=
  S.powerset.filter fun Q ↦ (∀ s ∈ Q, ∃ v, s = .inr v) ∧ Even Q.card

theorem mem_evenSets {S Q : Finset (E ⊕ V)} :
    Q ∈ evenSets S ↔ Q ⊆ S ∧ (∀ s ∈ Q, ∃ v, s = .inr v) ∧ Even Q.card := by
  classical
  rw [evenSets, Finset.mem_filter, Finset.mem_powerset]

theorem card_evenSets_le (S : Finset (E ⊕ V)) : (evenSets S).card ≤ 2 ^ S.card := by
  classical
  rw [evenSets, ← Finset.card_powerset]
  exact Finset.card_filter_le _ _

end EvenSets

/-! ### Short paths -/

section Paths

variable {Λ' : Finset (ℤ × ℤ)} {P F Q : Type*} [DecidableEq P] [Fintype F] [Fintype Q]
  [DecidableEq F] {φ : P ≃ ↥Λ'} {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x}
  {ctr : Q → ↥Λ'} {d' : ℕ}

/-- A walk in the plane gives a path of edges whose ends are not farther from the last position than
the length of the walk. -/
theorem IsPlaneGraph.exists_path_of_walk (hΓ : IsPlaneGraph φ Γ plaq ctr d') {u v : ↥Λ'}
    (w : (planeDomainGraph Λ').Walk u v) : ∃ p : Γ.Path (φ.symm u) (φ.symm v),
      ∀ f ∈ p.links, (planeDomainGraph Λ').edist v (φ (Γ.src f)) ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil _, fun f hf ↦ absurd hf (Finset.notMem_empty f)⟩
  | @cons u v w h w' ih =>
    obtain ⟨p, hp⟩ := ih
    have h1 : ∀ f ∈ p.links, (planeDomainGraph Λ').edist w (φ (Γ.src f)) ≤
        (SimpleGraph.Walk.cons h w').length := fun f hf ↦
      (hp f hf).trans (by rw [SimpleGraph.Walk.length_cons]; exact_mod_cast Nat.le_succ _)
    have h2 : (planeDomainGraph Λ').edist w u ≤ (SimpleGraph.Walk.cons h w').length := by
      rw [SimpleGraph.edist_comm]
      exact (SimpleGraph.Walk.cons h w').edist_le
    have h3 : (planeDomainGraph Λ').edist w v ≤ (SimpleGraph.Walk.cons h w').length := by
      rw [SimpleGraph.edist_comm]
      exact w'.edist_le.trans (by rw [SimpleGraph.Walk.length_cons]; exact_mod_cast Nat.le_succ _)
    obtain ⟨f, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩ := hΓ.exists_edge (φ.symm u) (φ.symm v) (by simpa using h)
    · obtain ⟨p, hp⟩ : ∃ p : Γ.Path (Γ.dst f) (φ.symm w), ∀ f ∈ p.links,
          (planeDomainGraph Λ').edist w (φ (Γ.src f)) ≤ (SimpleGraph.Walk.cons h w').length := by
        rw [h5]; exact ⟨p, h1⟩
      rw [← h4]
      refine ⟨.forward f p, fun g hg ↦ ?_⟩
      rcases Finset.mem_insert.1 hg with rfl | hg
      · rw [h4, φ.apply_symm_apply]; exact h2
      · exact hp g hg
    · obtain ⟨p, hp⟩ : ∃ p : Γ.Path (Γ.src f) (φ.symm w), ∀ f ∈ p.links,
          (planeDomainGraph Λ').edist w (φ (Γ.src f)) ≤ (SimpleGraph.Walk.cons h w').length := by
        rw [h4]; exact ⟨p, h1⟩
      rw [← h5]
      refine ⟨.backward f p, fun g hg ↦ ?_⟩
      rcases Finset.mem_insert.1 hg with rfl | hg
      · rw [h4, φ.apply_symm_apply]; exact h3
      · exact hp g hg

/-- **Paths from the positions to a common one**: those from a set of positions of diameter `R` stay
within distance `R` of this set. -/
theorem IsPlaneGraph.exists_paths (hΓ : IsPlaneGraph φ Γ plaq ctr d')
    (hconn : (planeDomainGraph Λ').Preconnected) {𝔼 : Type*} [Nonempty 𝔼] {pos : 𝔼 → P}
    {S : Finset 𝔼} {R : ℕ}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, (planeDomainGraph Λ').edist (φ (pos s)) (φ (pos s')) ≤ R) :
    ∃ (x₀ : P) (path : ∀ s, Γ.Path (pos s) x₀), ∀ s ∈ S, ∀ f ∈ (path s).links,
      ∃ s' ∈ S, (planeDomainGraph Λ').edist (φ (pos s')) (φ (Γ.src f)) ≤ R := by
  classical
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : 𝔼, S.Nonempty → s₀ ∈ S := by
    rcases S.eq_empty_or_nonempty with h | ⟨s, hs⟩
    · exact ⟨Classical.arbitrary 𝔼, fun h' ↦ absurd h h'.ne_empty⟩
    · exact ⟨s, fun _ ↦ hs⟩
  have key : ∀ s, ∃ p : Γ.Path (pos s) (pos s₀), s ∈ S → ∀ f ∈ p.links,
      (planeDomainGraph Λ').edist (φ (pos s₀)) (φ (Γ.src f)) ≤ R := fun s ↦ by
    obtain ⟨w, hw⟩ := (hconn (φ (pos s)) (φ (pos s₀))).exists_walk_length_eq_edist
    have h1 := hΓ.exists_path_of_walk w
    rw [φ.symm_apply_apply, φ.symm_apply_apply] at h1
    obtain ⟨p, hp⟩ := h1
    exact ⟨p, fun hs f hf ↦ (hp f hf).trans (hw ▸ hS s hs s₀ (hs₀ ⟨s, hs⟩))⟩
  choose path hpath using key
  exact ⟨_, path, fun s hs f hf ↦ ⟨s₀, hs₀ ⟨s, hs⟩, hpath s hs f hf⟩⟩

end Paths

section Terms

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E P F : Type*}
  [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype F] [DecidableEq F]
  [LinearOrder P] [Fintype P] {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {o : κ} {μ₀ : m} {ev : κ → ℝ}

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐩" => vertexParity (E := E) (κ := κ) q μ₀

/-- A gauge-invariant operator commutes with the family of the symmetries. -/
theorem _root_.LGT.YangMills.MatterSites.IsPhysicalOperator.commute_symmetryFamily
    {O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hO : IsPhysicalOperator b bm Λ matter o μ₀ O) (i : V ⊕ (E ⊕ V)) :
    ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i, Commute (extendL2 𝐁 a.1) O := by
  intro a ha
  rcases i with v | s
  · obtain ⟨g, rfl⟩ := ha
    exact hO.gauge _
  · obtain rfl := ha
    exact hO.idle s

/-- The strings commute with the family of the symmetries. -/
theorem commute_jwStringOn_symmetryFamily (hF : IsFermionMatter bm matter τ q)
    (i : V ⊕ (E ⊕ V)) : ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i, ∀ A : Finset V,
      Commute ((𝐒).jwStringOn τ A) a.1 := by
  intro a ha A
  rcases i with v | s
  · obtain ⟨g, rfl⟩ := ha
    exact (commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
      ((𝐒).conj_gauge_jwStringOn (fun v ↦ (hF.string v).mem_invariants) _ A)).symm
  · obtain rfl := ha
    exact (Finset.noncommProd_commute _ _ _ _ fun v _ ↦
      (MatterSites.commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s).2 v _).symm

variable {I : Type*} [Fintype I] {Q' : Type*} [Fintype Q'] {Λ' : Finset (ℤ × ℤ)} {φ : P ≃ ↥Λ'}
  {pos : E ⊕ V → P} {Γ : Lattice P F} {plaq : Q' → Σ x : P, Γ.Path x x} {ctr : Q' → ↥Λ'} {d' : ℕ}
  {h : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} {S : I → Finset (E ⊕ V)}
  {J ε₁ : ℝ} {N n₁ R : ℕ}

/-- **The parts of the additional terms without strings.** For every even set `Q` of vertices of
`S_i` there are an operator that the field on the edges dresses, and a set of sites and edges within
distance `R + 2` of `S_i` on which it acts. -/
theorem IsCutInteraction.exists_dressedPart
    (H : IsCutInteraction b bm Λ matter o μ₀ ev
      (fermionNet (isOddOrder_vertexParity (E := E) (κ := κ) q μ₀)) (φ ∘ pos) h S J ε₁ N n₁ R)
    (hJ : 0 < J) (hF : IsFermionMatter bm matter τ q)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hΓ : IsPlaneGraph φ Γ plaq ctr d')
    (hconn : (planeDomainGraph Λ').Preconnected) [Nonempty V]
    (hpos : ∀ v w, pos (.inr v) < pos (.inr w) → v < w) {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1)
    {K : Finset (κ × m)} (hK : ∀ l : κ × m, ev l.1 ≤ ε₁ → l ∈ K) {f : κ × m → ℕ}
    (hf : ∀ l ∈ K, f l = 0) (i : I) (Q : ↥(evenSets (S i))) :
    ∃ (X Y Y' : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) (A : Finset (E ⊕ V)) (R' Z : Finset F),
      extendL2 𝐁 X = parityPart 𝐩 (S i) Q (((J⁻¹ : ℝ) : ℂ) • h i) ∧ IsL2Bounded 𝐁 X 1 ∧
      IsDressed Γ (positionParity κ σ pos q) R' Z X X Y Y' ∧
      IsSiteTerm f A Y Y' 1 ((K.card + 1) ^ (2 * N)) ∧ (∃ I', IsEdgeString Γ I' R' Z) ∧
      (∀ y ∈ A.map Function.Embedding.inl ∪ (R' ∪ Z).map Function.Embedding.inr, ∃ s ∈ S i,
        (planeDomainGraph Λ').edist (φ (pos s)) (fieldPos φ pos Γ y) ≤ (R + 2 : ℕ)) ∧
      ∀ j, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ j, Commute a.1 Y ∧ Commute a.1 Y' := by
  classical
  obtain ⟨hQ, hQv, hQe⟩ := mem_evenSets.1 Q.2
  obtain ⟨x₀, path, hpath⟩ := hΓ.exists_paths (pos := pos) hconn (H.edist_le i)
  have hmem : ((J⁻¹ : ℝ) : ℂ) • h i ∈ fermionRegion 𝐩 vertexRel (S i) :=
    Subalgebra.smul_mem _ (H.mem i) _
  have hnorm : ‖((J⁻¹ : ℝ) : ℂ) • h i‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hJ.le), inv_mul_le_iff₀ hJ,
      mul_one]
    exact H.norm_le i
  have hsa : IsSelfAdjoint (((J⁻¹ : ℝ) : ℂ) • h i) := by
    refine IsSelfAdjoint.smul ?_ (H.isSelfAdjoint i)
    exact Complex.conj_ofReal _
  have hfin : ∀ x y, (((J⁻¹ : ℝ) : ℂ) • h i) (ketL2 y) x ≠ 0 → ∀ s ∈ S i, x s ∈ K ∧ y s ∈ K := by
    intro x y hxy s hs
    have h1 := H.energy_le i x y (right_ne_zero_of_mul (show _ * h i (ketL2 y) x ≠ 0 from hxy)) s hs
    exact ⟨hK _ h1.1, hK _ h1.2⟩
  have h0 := exists_isDressed_parityPart (τ := τ) (μ₀ := μ₀) (b := b) (Λ := Λ) hF (Γ := Γ) hσ
    hpos hf hmem
      hnorm hsa hfin path hQ hQv hQe
  obtain ⟨I', R', Z, J', X, Y, Y', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h0
  refine ⟨X, Y, Y', _, R', Z, h1, h2, h3, h4.mono le_rfl ?_, ⟨I', h5⟩, ?_, fun j a ha ↦ ?_⟩
  · calc K.card ^ (2 * (S i).card) ≤ (K.card + 1) ^ (2 * (S i).card) :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left 2 (H.card_le i))
  · have hR : ((R : ℕ) : ℕ∞) ≤ (R + 2 : ℕ) := by exact_mod_cast Nat.le_add_right R 2
    have h0 : ∀ x : ↥Λ', (planeDomainGraph Λ').edist x x ≤ (R + 2 : ℕ) := fun x ↦ by
      rw [SimpleGraph.edist_self]; exact zero_le
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hy
      rcases Finset.mem_union.1 hs with hs | hs
      · exact ⟨s, hs, h0 _⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hs
        rcases h6 v hv with h10 | ⟨s, hs, h10⟩
        · exact ⟨_, h10, h0 _⟩
        · refine ⟨s, hQ hs, ?_⟩
          change (planeDomainGraph Λ').edist _ (φ (pos (.inr v))) ≤ _
          rw [h10]
          exact h0 _
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hy
      rcases Finset.mem_union.1 hg with hg | hg
      · obtain ⟨s, hs, hg⟩ := h7 g hg
        obtain ⟨s', hs', h10⟩ := hpath s (hQ hs) g hg
        exact ⟨s', hs', h10.trans hR⟩
      · obtain ⟨s, hs, g', hg', hg⟩ := h8 g hg
        obtain ⟨s', hs', h10⟩ := hpath s (hQ hs) g' hg'
        refine ⟨s', hs', SimpleGraph.edist_triangle.trans ((add_le_add h10
          (hΓ.edist_le_of_touches (Lattice.touches_of_mem_dressing hg))).trans ?_)⟩
        exact_mod_cast le_rfl
  · refine h9 a.1 (shiftsParity_symmetryFamily (Γ := Γ) (b := b) (Λ := Λ) (pos := pos) hF hσ hl hr
      o μ₀ j a ha).1 ?_ (commute_jwStringOn_symmetryFamily hF j a ha)
    exact ((H.physical i).commute_symmetryFamily j a ha).smul_right _

omit [LinearOrder P] [Fintype P] [LinearOrder V] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype V] [Fintype E] in
/-- **The number of parts at a site or edge.** -/
theorem card_filter_part_le [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    [DecidableEq F] {ps : E ⊕ V → ↥Λ'} {ps' : (E ⊕ V) ⊕ F → ↥Λ'} {b₀ r : ℕ}
    (hb₀ : ∀ v, (Finset.univ.filter fun s ↦ ps s = v).card ≤ b₀) (hN : ∀ i, (S i).card ≤ N)
    (hn : ∀ s, (Finset.univ.filter fun i ↦ s ∈ S i).card ≤ n₁)
    {A : (Σ i, ↥(evenSets (S i))) → Finset ((E ⊕ V) ⊕ F)}
    (hA : ∀ p, ∀ y ∈ A p, ∃ s ∈ S p.1, (planeDomainGraph Λ').edist (ps s) (ps' y) ≤ r)
    (y : (E ⊕ V) ⊕ F) : (Finset.univ.filter fun p ↦ y ∈ A p).card ≤
      2 * (r + 1) ^ 2 * (b₀ * n₁) * 2 ^ N := by
  classical
  let B : Finset I := (graphBall (planeDomainGraph Λ') (ps' y) r).biUnion fun x ↦
    (Finset.univ.filter fun s ↦ ps s = x).biUnion fun s ↦ Finset.univ.filter fun i ↦ s ∈ S i
  have hB : B.card ≤ 2 * (r + 1) ^ 2 * (b₀ * n₁) :=
    (Finset.card_biUnion_le_card_mul _ _ (b₀ * n₁) fun x _ ↦
      (Finset.card_biUnion_le_card_mul _ _ n₁ fun s _ ↦ hn s).trans
        (Nat.mul_le_mul_right n₁ (hb₀ x))).trans
      (Nat.mul_le_mul_right _ (by exact_mod_cast card_graphBall_planeDomainGraph_le (ps' y) r))
  have h1 : (Finset.univ.filter fun p ↦ y ∈ A p) ⊆ B.sigma fun _ ↦ Finset.univ := fun p hp ↦ by
    obtain ⟨s, hs, h2⟩ := hA p y (Finset.mem_filter.1 hp).2
    refine Finset.mem_sigma.2 ⟨Finset.mem_biUnion.2 ⟨ps s, ?_, Finset.mem_biUnion.2 ⟨s,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩⟩,
      Finset.mem_univ _⟩
    rw [SimpleGraph.edist_comm] at h2
    exact mem_graphBall.2 h2
  refine (Finset.card_le_card h1).trans ?_
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ N) fun i _ ↦ ?_).trans ?_
  · rw [Finset.card_univ, Fintype.card_coe]
    exact (card_evenSets_le _).trans (Nat.pow_le_pow_right two_pos (hN i))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hB

/-- **An even operator is the sum of its parts for the even sets of vertices.** -/
theorem sum_parityPart_evenSets {O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    {T : Finset (E ⊕ V)} (hO : O ∈ fermionRegion 𝐩 vertexRel T) :
    ∑ Q : ↥(evenSets T), parityPart 𝐩 T Q O = O := by
  classical
  conv_rhs => rw [← sum_parityPart (p := 𝐩) (S := T) (O := O)]
  rw [Finset.sum_coe_sort (evenSets T) fun Q ↦ parityPart 𝐩 T Q O]
  refine Finset.sum_subset (fun Q hQ ↦ Finset.mem_powerset.2 (mem_evenSets.1 hQ).1)
    fun Q hQ hQ' ↦ ?_
  have hQ := Finset.mem_powerset.1 hQ
  by_cases hv : ∀ s ∈ Q, ∃ v, s = .inr v
  · refine parityPart_eq_zero_of_odd hO hQ (Nat.not_even_iff_odd.1 fun he ↦ hQ' ?_)
    exact mem_evenSets.2 ⟨hQ, hv, he⟩
  · push Not at hv
    obtain ⟨s, hs, hv⟩ := hv
    refine ext_ketL2_apply fun x y ↦ by_contra fun h0 ↦ ?_
    have h1 := (apply_ne_zero_of_parityPart h0).2 s (hQ hs)
    rcases s with e | v
    · rw [ite_eq_left hs] at h1
      exact zero_ne_one (h1.trans (zero_add _))
    · exact hv v rfl

end Terms

end MatterLattice

end YangMills

end LGT

end
