/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FermionThermalNetwork
import LGTLean.Examples.StarBonds
import LGTLean.Reduction.EncodeRange
import LGTLean.Reduction.ThermalNetworkDecode

/-!
# Fermionic tensor networks for thermal states in any dimension
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.LocalCutoff LGT.PositionParity
  LGT.FluxTail
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

section Geometry

variable {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}

/-- A link is at the vertex where it begins. -/
def srcPos (Λ : Lattice V E) : E ⊕ V → V := Sum.elim Λ.src id

/-- The vertices of a term: the corners of a plaquette, the ends of a link, a vertex. -/
def termVertices (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) : (Pq ⊕ E) ⊕ V → Finset V :=
  Sum.elim (Sum.elim (fun p ↦ (pl p).2.links.biUnion (PEPS.linkEnds Λ))
    fun e ↦ {Λ.src e, Λ.dst e}) fun v ↦ {v}

/-- The vertex of a condition. -/
def conditionVertex (Λ : Lattice V E) :
    (V ⊕ (E ⊕ V)) ⊕ (((E ⊕ V) ⊕ E) ⊕ (V ⊕ Empty)) → V :=
  Sum.elim (Sum.elim id (srcPos Λ)) (Sum.elim (Sum.elim (srcPos Λ) Λ.src) (Sum.elim id Empty.elim))

/-- The flips of the terms: the link of a hopping term. -/
abbrev linkFlips (Λ : Lattice V E) (_ : Pq → Σ x : V, Λ.Path x x) : (Pq ⊕ E) ⊕ V → Finset E :=
  flipsOf fun e ↦ {e}

theorem isLinkConnected_termVertices (hpl : ∀ p, (pl p).2.links.Nonempty) (k : (Pq ⊕ E) ⊕ V) :
    IsLinkConnected Λ (termVertices Λ pl k) := by
  rcases k with (p | e) | v
  exacts [isLinkConnected_plaquette (hpl p), isLinkConnected_pair e, isLinkConnected_singleton v]

theorem termVertices_nonempty (hpl : ∀ p, (pl p).2.links.Nonempty) (k : (Pq ⊕ E) ⊕ V) :
    (termVertices Λ pl k).Nonempty := by
  rcases k with (p | e) | v
  · obtain ⟨e, he⟩ := hpl p
    exact ⟨Λ.src e, mem_biUnion.2 ⟨e, he, by simp [PEPS.linkEnds]⟩⟩
  · exact insert_nonempty _ _
  · exact singleton_nonempty v

theorem card_termVertices_le (hpl : ∀ p, #(pl p).2.links ≤ 4) (k : (Pq ⊕ E) ⊕ V) :
    #(termVertices Λ pl k) ≤ 8 := by
  rcases k with (p | e) | v
  · exact (card_biUnion_le_card_mul _ _ 2 fun e _ ↦ card_le_two).trans (by have := hpl p; omega)
  · exact card_le_two.trans (by norm_num)
  · exact (card_singleton v).trans_le (by norm_num)

/-- The sites of the dressed terms. -/
theorem dressedSites_subset_starSites (r : V ↪ ℕ) (k : (Pq ⊕ E) ⊕ V) :
    letI := rankOrder r
    (dressedVertexSites Λ pl (srcPos Λ) k).map Function.Embedding.inl ∪
      (linkFlips Λ pl k ∪ (linkFlips Λ pl k).biUnion Λ.dressing).map Function.Embedding.inr ⊆
      starSites Λ (termVertices Λ pl k) := by
  letI := rankOrder r
  intro y hy
  rcases mem_union.1 hy with hy | hy
  · obtain ⟨s, hs, rfl⟩ := mem_map.1 hy
    rcases k with (p | e) | v
    · obtain ⟨e, he, rfl⟩ := mem_map.1 hs
      exact mem_starSites.2 ⟨Λ.src e, mem_biUnion.2 ⟨e, he, by simp [PEPS.linkEnds]⟩, .inl rfl⟩
    · rcases mem_union.1 hs with hs | hs
      · simp only [hopSites, mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact mem_starSites.2 ⟨Λ.src e, by simp [termVertices], rfl⟩
        · exact mem_starSites.2 ⟨Λ.src e, by simp [termVertices], .inl rfl⟩
        · exact mem_starSites.2 ⟨Λ.dst e, by simp [termVertices], rfl⟩
      · obtain ⟨l, hl, rfl⟩ := mem_map.1 hs
        have h1 : l = Λ.src e ∨ l = Λ.dst e :=
          pos_eq_of_mem_hopString (pos := srcPos Λ) (fun _ _ h ↦ h) hl
        exact mem_starSites.2 ⟨l, by simpa [termVertices] using h1, rfl⟩
    · obtain rfl := mem_singleton.1 hs
      exact mem_starSites.2 ⟨v, mem_singleton_self v, rfl⟩
  · obtain ⟨g, hg, rfl⟩ := mem_map.1 hy
    rcases k with (p | e) | v
    · simp [flipsOf] at hg
    · have hg' : g = e ∨ g ∈ Λ.dressing e := by simpa [flipsOf] using hg
      have h2 : Λ.Touches e g := hg'.elim (fun h ↦ h ▸ Λ.touches_self g)
        Lattice.touches_of_mem_dressing
      rcases h2 with h | h | h | h
      · exact mem_starSites.2 ⟨Λ.src e, by simp [termVertices], .inl h.symm⟩
      · exact mem_starSites.2 ⟨Λ.src e, by simp [termVertices], .inr h.symm⟩
      · exact mem_starSites.2 ⟨Λ.dst e, by simp [termVertices], .inl h.symm⟩
      · exact mem_starSites.2 ⟨Λ.dst e, by simp [termVertices], .inr h.symm⟩
    · simp [flipsOf] at hg

/-- The sites of the conditions. -/
theorem enlargedSites_subset_starSites (r : V ↪ ℕ)
    (v : (V ⊕ (E ⊕ V)) ⊕ (((E ⊕ V) ⊕ E) ⊕ (V ⊕ Empty))) :
    letI := rankOrder r
    enlargedSites Λ (srcPos Λ) (Empty.elim : Empty → Σ x : V, Λ.Path x x) (symmetrySites Λ) v ⊆
      starSites Λ {conditionVertex Λ v} := by
  letI := rankOrder r
  have hs : ∀ s : E ⊕ V, IsEndOf Λ (.inl s) (srcPos Λ s) := by
    rintro (e | v)
    exacts [.inl rfl, rfl]
  intro y hy
  refine mem_starSites.2 ⟨_, mem_singleton_self _, ?_⟩
  rcases v with (v | s) | y' | x | p
  · obtain ⟨s, h, rfl⟩ := mem_map.1 hy
    rcases mem_insert.1 h with rfl | h
    · exact rfl
    · obtain ⟨e, he, rfl⟩ := mem_map.1 h
      exact (mem_filter.1 he).2
  · obtain ⟨s', h, rfl⟩ := mem_map.1 hy
    rw [mem_singleton.1 h]
    exact hs s
  · rw [mem_singleton.1 hy]
    rcases y' with s | e
    exacts [hs s, .inl rfl]
  · rcases y with s | e
    · have h1 : srcPos Λ s = x := (mem_filter.1 (inl_mem_disjSum.1 hy)).2
      exact h1 ▸ hs s
    · exact (mem_filter.1 (inr_mem_disjSum.1 hy)).2
  · exact p.elim

/-- The number of terms at a vertex. -/
theorem card_filter_termVertices_le [Fintype Pq] {d : ℕ}
    (hd : ∀ v, #{q : Pq ⊕ E | .inr v ∈ termRegion Λ pl q} ≤ d) (v : V) :
    #{k : (Pq ⊕ E) ⊕ V | v ∈ termVertices Λ pl k} ≤ d + 1 := by
  refine (card_le_card (t := (univ.filter fun q : Pq ⊕ E ↦ .inr v ∈ termRegion Λ pl q).disjSum
    {v}) fun k hk ↦ ?_).trans (by
      rw [card_disjSum, card_singleton]
      have := hd v
      omega)
  have h1 := (mem_filter.1 hk).2
  rcases k with (p | e) | w
  · exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, inr_mem_disjSum.2 h1⟩)
  · refine inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have h2 : v = Λ.src e ∨ v = Λ.dst e := by simpa [termVertices] using h1
    simpa [termRegion, hopSites] using h2
  · exact inr_mem_disjSum.2 (mem_singleton.2 (mem_singleton.1 h1).symm)

/-- The number of conditions at a vertex. -/
theorem card_filter_conditionVertex_le {d : ℕ}
    (hd : ∀ v, #{e : E | Λ.src e = v ∨ Λ.dst e = v} ≤ d) (v : V) :
    #{k | v = conditionVertex Λ k} ≤ 3 * d + 4 := by
  have hE : #{e : E | Λ.src e = v} ≤ d := (card_le_card fun e he ↦
    mem_filter.2 ⟨mem_univ _, .inl (mem_filter.1 he).2⟩).trans (hd v)
  have hS : #{s : E ⊕ V | srcPos Λ s = v} ≤ d + 1 := by
    refine (card_le_card (t := (univ.filter fun e ↦ Λ.src e = v).disjSum {v}) fun s hs ↦ ?_).trans
      (by rw [card_disjSum, card_singleton]; omega)
    have h1 := (mem_filter.1 hs).2
    rcases s with e | w
    exacts [inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1⟩),
      inr_mem_disjSum.2 (mem_singleton.2 h1)]
  refine (card_le_card (t := (({v} : Finset V).disjSum (univ.filter fun s ↦ srcPos Λ s = v)).disjSum
    (((univ.filter fun s ↦ srcPos Λ s = v).disjSum (univ.filter fun e ↦ Λ.src e = v)).disjSum
      (({v} : Finset V).disjSum (∅ : Finset Empty)))) fun k hk ↦ ?_).trans ?_
  · have h1 := (mem_filter.1 hk).2
    rcases k with (w | s) | (s | e) | w | p
    · exact inl_mem_disjSum.2 (inl_mem_disjSum.2 (mem_singleton.2 h1.symm))
    · exact inl_mem_disjSum.2 (inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1.symm⟩))
    · exact inr_mem_disjSum.2 (inl_mem_disjSum.2 (inl_mem_disjSum.2
        (mem_filter.2 ⟨mem_univ _, h1.symm⟩)))
    · exact inr_mem_disjSum.2 (inl_mem_disjSum.2 (inr_mem_disjSum.2
        (mem_filter.2 ⟨mem_univ _, h1.symm⟩)))
    · exact inr_mem_disjSum.2 (inr_mem_disjSum.2 (inl_mem_disjSum.2 (mem_singleton.2 h1.symm)))
    · exact p.elim
  · simp only [card_disjSum, card_singleton, card_empty]
    omega

end Geometry

/-! ### Networks with the signs of fermions -/

section Defs

universe u

variable {V E : Type*} {X : Type u}

/-- The states of the sites and edges: those that are kept, and a bit for every link. -/
def FieldState (s : E ⊕ V → Finset X) : (E ⊕ V) ⊕ E → Type u :=
  Sum.elim (fun e ↦ ↥(s e)) fun _ ↦ ULift.{u} Bool

/-- A configuration of the links and vertices with the bits of the links. -/
def joinField {s : E ⊕ V → Finset X} (k : ∀ e, s e) (ε : E → Bool) : ∀ y, FieldState s y :=
  Sum.rec k fun e ↦ ⟨ε e⟩

/-- **A fermionic tensor network** for a matrix `ρ` between finitely many states of the links and
vertices, in the order of the vertices: a tensor network of numbers `N` with a bit `ε_e` and a bit
`ε'_e` at every link and

`ρ(k, l) = Σ_{ε, ε'} W(ε) W(ε') N((k, ε), (l, ε'))`.

`W(ε)` is the sign `-1` for every pair of links that interlace in the order of the vertices and are
both occupied. The tensors are even: at every vertex but `x₀` the parity of the occupied links is
the parity `q` of the fermions. Then the parity at `x₀` is that of the number of all fermions. For
networks of fermionic modes the sum over the labels has this form, see
`LGT.FermionicPEPS.projectedState_ofTensors`. -/
def HasFermionicNetwork [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {m κ : Type*}
    (Λ : Lattice V E) (q : V → m → ℂ) (x₀ : V) (d : (E × Bool) × Bool → ℕ)
    {s : E ⊕ V → Finset (κ × m)} (ρ : Matrix (∀ e, s e) (∀ e, s e) ℂ) : Prop :=
  ∃ N : Matrix (∀ y, FieldState s y) (∀ y, FieldState s y) ℂ,
    HasOperatorNetwork (fieldBonds Λ) d N ∧
    (∀ k ε l ε', N (joinField k ε) (joinField l ε') ≠ 0 → ∀ v, v ≠ x₀ →
      vertexSign Λ ε v = q v (k (.inr v)).val.2 ∧ vertexSign Λ ε' v = q v (l (.inr v)).val.2) ∧
    ∀ k l, ρ k l = ∑ ε : E → Bool, ∑ ε' : E → Bool,
      edgeSign Λ ε * edgeSign Λ ε' * N (joinField k ε) (joinField l ε')

end Defs

section Decode

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {w : V → (E ⊕ V → κ × m) → ℂ} {o : κ × m} {s₀ : E ⊕ V → Finset (κ × m)}
  {s : (E ⊕ V) ⊕ E → Finset ((κ × m) × Bool)}

/-- The kept states of the encoded system, from those of the system. -/
def boxState (h₀ : ∀ e, ∀ x ∈ s₀ e, (x, false) ∈ s (.inl e)) (h₁ : ∀ f b, (o, b) ∈ s (.inr f)) :
    ∀ y, FieldState s₀ y → s y :=
  Sum.rec (fun e x ↦ ⟨(x.val, false), h₀ e _ x.property⟩) fun f b ↦ ⟨(o, b.down), h₁ f _⟩

variable (h₀ : ∀ e, ∀ x ∈ s₀ e, (x, false) ∈ s (.inl e)) (h₁ : ∀ f b, (o, b) ∈ s (.inr f))

omit [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] in
theorem boxConfig_boxState (k : ∀ e, s₀ e) (ε : E → Bool) :
    boxConfig s (fun y ↦ boxState h₀ h₁ y (joinField k ε y)) = addEdges o ε (boxConfig s₀ k) :=
  funext fun y ↦ by rcases y with e | f <;> rfl

/-- The sum over the encoded kept states with the matrix of the encoding. -/
theorem sum_rectMatrix_encode (l : ∀ e, s₀ e)
    (f : (∀ y, s y) → ℂ) (hf : ∀ ε, ¬IsSolution Λ w ε (boxConfig s₀ l) →
      f (fun y ↦ boxState h₀ h₁ y (joinField l ε y)) = 0) :
    ∑ K, rectMatrix (boxConfig s) (boxConfig s₀) (encode Λ w o) K l * f K =
      (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) * ∑ ε : E → Bool,
        edgeSign Λ ε * f fun y ↦ boxState h₀ h₁ y (joinField l ε y) := by
  classical
  have hinj : Function.Injective fun ε : E → Bool ↦
      fun y ↦ boxState h₀ h₁ y (joinField l ε y) := fun ε ε' h ↦ funext fun e ↦ by
    have h1 := congrArg (fun K ↦ (K (.inr e)).val.2) h
    exact h1
  rw [mul_sum]
  symm
  refine Fintype.sum_of_injective _ hinj _ _ (fun K hK ↦ ?_) fun ε ↦ ?_
  · refine mul_eq_zero_of_left ?_ _
    by_contra h2
    obtain ⟨ε, k, hK', -, hk⟩ := exists_of_encode_ne_zero h2
    have h3 : boxConfig s₀ l = k := by
      by_contra h4
      rw [ketL2_apply] at hk
      simp [Ne.symm h4] at hk
    refine hK ⟨ε, (boxConfig s).injective ?_⟩
    dsimp only
    rw [boxConfig_boxState, h3, ← hK']
  · by_cases h2 : IsSolution Λ w ε (boxConfig s₀ l)
    · have h3 : rectMatrix (boxConfig s) (boxConfig s₀) (encode Λ w o)
          (fun y ↦ boxState h₀ h₁ y (joinField l ε y)) l =
          edgeSign Λ ε * (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) := by
        change encode Λ w o (ketL2 (boxConfig s₀ l)) (boxConfig s _) = _
        rw [boxConfig_boxState, encode_addEdges, ite_eq_left h2, ketL2_apply]
        simp
      rw [h3]
      ring
    · rw [hf ε h2, mul_zero, mul_zero, mul_zero]

/-- The parity at a vertex. -/
theorem positionParity_srcPos (q : V → m → ℂ) (v : V) (k : E ⊕ V → κ × m) :
    positionParity κ (fun _ ↦ 1) (srcPos Λ) q v k = q v (k (.inr v)).2 := by
  rw [positionParity, PositionParity.siteParity, one_mul, Fintype.prod_eq_single (.inr v)]
  · simp [siteSign, srcPos]
  · rintro (e | w) h
    · simp [siteSign]
    · exact ite_eq_right fun h1 ↦ h (congrArg _ h1)

include h₀ h₁ in
/-- **The decoded matrix of a network is a fermionic network**, if the matrix obeys the Gauss laws
of the auxiliary field at the vertices except `x₀`. -/
theorem hasFermionicNetwork_decode {q : V → m → ℂ} {x₀ : V}
    (hw : w = freeParity x₀ (positionParity κ (fun _ ↦ 1) (srcPos Λ) q))
    {d : (E × Bool) × Bool → ℕ} {σ : Matrix (∀ y, s y) (∀ y, s y) ℂ} (hσ : σ.IsHermitian)
    (hG : ∀ K K', σ K K' ≠ 0 → ∀ v, v ≠ x₀ →
      gaussSign Λ w v (boxConfig s K) = 1) [Nonempty V]
    (hnet : HasOperatorNetwork (fieldBonds Λ) d σ) :
    HasFermionicNetwork Λ q x₀ d ((rectMatrix (boxConfig s) (boxConfig s₀) (encode Λ w o))ᴴ * σ *
      rectMatrix (boxConfig s) (boxConfig s₀) (encode Λ w o)) := by
  classical
  set c : ℂ := (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) with hc
  set J := rectMatrix (boxConfig s) (boxConfig s₀) (encode Λ w o) with hJ
  set b : ∀ (k : ∀ e, s₀ e) (ε : E → Bool), ∀ y, s y := fun k ε y ↦
    boxState h₀ h₁ y (joinField k ε y) with hb
  have hG' : ∀ k ε K', σ (b k ε) K' ≠ 0 → ∀ v, v ≠ x₀ →
      vertexSign Λ ε v = q v (k (.inr v)).val.2 := fun k ε K' h v hv ↦ by
    have h1 := hG _ _ h v hv
    have h2 : boxConfig s (b k ε) = addEdges o ε (boxConfig s₀ k) := boxConfig_boxState h₀ h₁ k ε
    rw [h2, gaussSign, edgeBits_addEdges, hw, freeParity_of_ne hv, positionParity_srcPos] at h1
    change q v (k (.inr v)).val.2 * vertexSign Λ ε v = 1 at h1
    linear_combination q v (k (.inr v)).val.2 * vertexSign_mul_self (Λ := Λ) ε v -
      vertexSign Λ ε v * h1
  have hsym : ∀ K K', σ K K' = star (σ K' K) := fun K K' ↦ (hσ.apply K K').symm
  have hsol : ∀ k ε K', ¬IsSolution Λ w ε (boxConfig s₀ k) → σ (b k ε) K' = 0 := by
    intro k ε K' h
    by_contra h1
    refine h ?_
    rw [hw]
    exact isSolution_freeParity_iff.2 fun v hv ↦ by
      rw [positionParity_srcPos]; exact hG' k ε K' h1 v hv
  have hsW : ∀ ε, star (edgeSign Λ ε) = edgeSign Λ ε := fun ε ↦ by
    rcases mul_self_eq_one_iff.1 (edgeSign_mul_self (Γ := Λ) ε) with h | h <;> rw [h] <;> simp
  have hsc : star c = c := Complex.conj_ofReal _
  refine ⟨(c * c) • σ.submatrix (fun u y ↦ boxState h₀ h₁ y (u y))
    fun u y ↦ boxState h₀ h₁ y (u y), ?_, fun k ε l ε' h v hv ↦ ?_, fun k l ↦ ?_⟩
  · exact (hnet.submatrix (boxState h₀ h₁) (boxState h₀ h₁)).smul _
  · have h1 : σ (b k ε) (b l ε') ≠ 0 := right_ne_zero_of_mul h
    refine ⟨hG' k ε _ h1 v hv, hG' l ε' (b k ε) (fun h2 ↦ h1 ?_) v hv⟩
    rw [hsym, h2, star_zero]
  · have h1 : ∀ K, ∑ K', σ K K' * J K' l =
        c * ∑ ε' : E → Bool, edgeSign Λ ε' * σ K (b l ε') := fun K ↦ by
      rw [← sum_rectMatrix_encode h₀ h₁ l (fun K' ↦ σ K K') fun ε hε ↦ by
        rw [hsym, hsol l ε K hε, star_zero]]
      exact sum_congr rfl fun K' _ ↦ mul_comm _ _
    have h2 : ∀ f : (∀ y, s y) → ℂ, (∀ ε, ¬IsSolution Λ w ε (boxConfig s₀ k) → f (b k ε) = 0) →
        ∑ K, star (J K k) * f K = c * ∑ ε : E → Bool, edgeSign Λ ε * f (b k ε) := fun f hf ↦ by
      have h3 := congrArg star (sum_rectMatrix_encode (Λ := Λ) (w := w) h₀ h₁ k (fun K ↦ star (f K))
        fun ε hε ↦ by rw [hf ε hε, star_zero])
      simp only [star_sum, star_mul', star_star, hsW] at h3
      rw [h3]
      exact congrArg (· * _) hsc
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, h1]
    rw [h2 _ fun ε hε ↦ by simp [hsol k ε _ hε], mul_sum]
    refine sum_congr rfl fun ε _ ↦ ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun ε' _ ↦ ?_
    rw [Matrix.smul_apply, submatrix_apply, smul_eq_mul]
    simp only [hb]
    ring

end Decode

/-! ### The theorem -/

/-- **A fermionic tensor network near a state** `ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` in trace norm: a density
matrix between finitely many states of every link and vertex, invariant under the symmetries `𝒰`,
with `|tr (ρ O) - tr (σ O)| ≤ ε ‖O‖` for all bounded operators `O`, that is a fermionic tensor
network (`LGT.YangMills.HasFermionicNetwork`) of bond dimension at most `χ`. -/
def HasFermionicApproximation {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    {κ m : Type*} (Λ : Lattice V E) (q : V → m → ℂ) (x₀ : V)
    (𝒰 : Set (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))) {η : Type*}
    (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (p : η → ℝ) (ε χ : ℝ) : Prop :=
  ∃ (s : E ⊕ V → Finset (κ × m)) (σ : Matrix (∀ e, s e) (∀ e, s e) ℂ)
    (d : (E × Bool) × Bool → ℕ), σ.PosSemidef ∧ σ.trace = 1 ∧
    (∀ U ∈ 𝒰, compressMatrix (boxConfig s) U * σ = σ) ∧ HasFermionicNetwork Λ q x₀ d σ ∧
    (∀ b, (d b : ℝ) ≤ χ) ∧
    ∀ (O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) {x : ℂ},
      HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x →
      ‖x - (σ * compressMatrix (boxConfig s) O).trace‖ ≤ ε * ‖O‖

section Main

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

theorem IsLinkBasis.exists_fermionic_thermal_network [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (d : ℕ)
    {a₀ B M₁ : ℝ} (ha₀ : 0 < a₀) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      [Fintype E] [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)}
      {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm}
      {q : V → m → ℂ} {a₁ : ℝ} {χ : V → Mm} {r : V ↪ ℕ} {x₀ : V},
      (∀ x y, Nonempty (Λ.Path x y)) → (∀ x, ∃ e, Λ.src e = x ∨ Λ.dst e = x) →
      MatterLattice.IsSquareLattice Λ pl → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsFermionMatter bm matter τ q → (∀ v, χ v ≠ 0) →
      (∀ v g, ((matter v).charge g).val (χ v) = χ v) →
      (∀ v, #{k : Pq ⊕ E | .inr v ∈ termRegion Λ pl k} ≤ d) → (∀ x, r x ≤ r x₀) →
      ∀ {β₀ : ℝ}, 0 < β₀ → ∀ {η : Type*} {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam p : η → ℝ}
        {z : ℝ}, IsFermionGibbsState b bm ev o μ₀ Λ matter τ r pl a M β t β₀ ψ lam p z →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        letI := rankOrder r
        HasFermionicApproximation Λ q x₀ (physicalSymmetries b bm Λ matter o μ₀) ψ p ε
          (Real.exp (C * (1 + β₀) * Real.log ((Fintype.card V + 2 * Fintype.card E +
            Fintype.card Pq) * (1 + β₀ + 1 / β₀) / ε) ^ 2)) := by
  classical
  obtain ⟨z₀, hz₀, hZ⟩ := hb.exists_partition_fieldEnergy_le (m := m) hT hc μ₀ ha₀
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  set N₁ : ℕ := max (Fintype.card n) 1 with hN₁
  obtain ⟨C, hC, key⟩ := exists_network_thermal_bound_of_loc
    (8 * (2 * d + 1) * (2 * (d + 1))) (8 * (2 * d + 1)) (2 * (3 * d + 4))
    (2 * Fintype.card n ^ 2) (J := 2 * N₁ * max B M₁) (e₀ := 0)
    (by positivity) hz₀ le_rfl
  refine ⟨C, hC, ?_⟩
  intro V E Pq _ _ _ _ _ _ Λ pl matter a β t M τ q a₁ χ r x₀ hconn hedge hΛ h hF hχ0 hχ hd hx₀ β₀
    hβ₀ η ψ lam p z hψ ε hε hε1
  letI : LinearOrder V := rankOrder r
  have _ : Nonempty m := ⟨μ₀⟩
  set pos : E ⊕ V → V := srcPos Λ with hpos
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hevt := eq_of_translate_ne_zero hT hb.casimir_eq
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hqs : ∀ s x, siteSign E κ q s x * siteSign E κ q s x = 1 := by
    rintro (e | v) x
    exacts [one_mul 1, hq2 v _]
  set w := freeParity x₀ (positionParity κ (fun _ ↦ (1 : ℂ)) pos q) with hw
  have hw2 := siteParity_mul_self (S := E ⊕ V) (α := κ × m) (σ := fun _ : V ↦ (1 : ℂ))
    (fun _ ↦ one_mul 1) hqs pos
  have hsec : ∀ y : ConfigL2 (E ⊕ V) (κ × m), y ∈ PositionParity.sector Λ w :=
    sector_freeParity hconn hw2
  have hedgeOf : ∀ e, IsEdgeOf Λ Λ pos e {e} := fun e ↦
    .inr ⟨e, rfl, hΛ.src_ne_dst e, .inl ⟨rfl, rfl⟩⟩
  -- the dressed terms
  have hterm := fun k ↦ exists_dressedTerm_freeParity (b := b) (r := r) hF hΛ hedgeOf h hf hx₀ o
    μ₀ k
  choose Y Y' hY hYs hYc using hterm
  set co : (Pq ⊕ E) ⊕ V → ℂ := Sum.elim (Sum.elim β t) fun _ ↦ ((M₁ / 2 : ℝ) : ℂ) with hco
  set T' : (Pq ⊕ E) ⊕ V → ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ]
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) := fun k ↦ hermitianTerm (co k)
    (liftEnd E (Y k) * edgeEnd (E ⊕ V) (κ × m) (linkFlips Λ pl k)
      ((linkFlips Λ pl k).biUnion Λ.dressing))
    (liftEnd E (Y' k) * edgeEndAdjoint (E ⊕ V) (κ × m) (linkFlips Λ pl k)
      ((linkFlips Λ pl k).biUnion Λ.dressing)) with hT'
  have hSd := fun k ↦ isSiteTerm_dressedEnd (F := E) (R := linkFlips Λ pl k)
    (Z := (linkFlips Λ pl k).biUnion Λ.dressing) (hYs k)
  have hflip : ∀ k : (Pq ⊕ E) ⊕ V, linkFlips Λ pl k = ∅ ∨ ∃ e, linkFlips Λ pl k = {e} := by
    rintro ((p | e) | v)
    exacts [.inl rfl, .inr ⟨e, rfl⟩, .inl rfl]
  obtain ⟨𝔅, Λ₁, ps, hfam⟩ := exists_isUnitaryProductFamily_encoded (a := a) (a₀ := a₀)
    (plaq := (Empty.elim : Empty → Σ x : V, Λ.Path x x)) r hF (fun p ↦ p.elim) hedge hl hr hevt hC₁
    hflip hY hYs hYc co
  set fam := enlargedFamily (b.tensorProduct bm) Λ w (o, μ₀) pos
    (Empty.elim : Empty → Σ x : V, Λ.Path x x) (symmetryFamily b bm Λ matter o μ₀) with hfamdef
  set J := encode Λ w (o, μ₀) with hJdef
  have hsym := shiftsParity_symmetryFamily_rank (b := b) (Λ := Λ) (Γ := Λ) (pos := pos) r hF
    hl hr o μ₀
  have hJi : ∀ y y', ⟪J y, J y'⟫_ℂ = ⟪y, y'⟫_ℂ := fun y y' ↦ inner_encode (hsec y) y'
  have hJ := adjoint_comp_self_of_inner hJi
  have hJJ : ∀ y, ContinuousLinearMap.adjoint J (J y) = y := fun y ↦ DFunLike.congr_fun hJ y
  -- the terms and the symmetries on the encoded functions
  have hTenc : ∀ k y, T' k (J y) = J (fermionFullTerm b bm Λ matter τ r pl M β t M₁ k y) :=
    fun k y ↦ by
      have hXb := isL2Bounded_fullTerm (Λ := Λ) (pl := pl) hF hf M M₁ k
      exact (hY k).hermitianTerm_dress_lift (hYs k) hXb.1 hXb.2 (co k) y
  have hUenc : ∀ i, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i, ∀ y,
      extendL2 (configBasisL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)) (liftEnd E a.1) (J y) =
        J (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) a.1 y) := fun i a ha y ↦ by
    have h1 := (hsym i a ha).1
    have h2 : extendL2 (configBasisL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)) (liftEnd E a.1)
        (lift Λ w (o, μ₀) y) =
          lift Λ w (o, μ₀) (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) a.1 y) := by
      refine lift_comm (hsym i a ha).2.freeParity (fun ε ψ ↦ ?_) y
      rw [addBits_zero, addEdges_eq_frameEmb]
      exact extendL2_liftEnd_embedL2 zero_le_one h1 _ ψ
    have h3 := DFunLike.congr_fun (commute_liftEnd_dress (Γ := Λ) zero_le_one h1).eq
      (lift Λ w (o, μ₀) y)
    exact h3.trans (congrArg _ h2)
  have hfixE : ∀ v, ∀ a ∈ fam (.inr v), ∀ y,
      extendL2 (configBasisL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)) a.1 (J y) = J y := by
    rintro (y' | x | p') a ha y
    · rw [ha.1]
      exact extendL2_idleEnd_encode y' y
    · rw [ha.1]
      exact extendL2_gaussEnd_encode (freeParity_mul_self hw2) x y
    · exact p'.elim
  have hmaps : ∀ v, ∀ U ∈ familyOperators fam v, ∀ y, ∃ y', U (J y) = J y' := by
    rintro (i | v) _ ⟨a, ha, rfl⟩ y
    · obtain ⟨a₀, ha₀, rfl⟩ := ha
      exact ⟨_, hUenc i a₀ ha₀ y⟩
    · exact ⟨y, hfixE v a ha y⟩
  set Jp := J ∘L ContinuousLinearMap.adjoint J with hJp
  have hJpP := isStarProjection_range hJ
  have hJpU : ∀ v, ∀ U ∈ familyOperators fam v, Commute Jp U := fun v U hU' ↦
    commute_range_of_maps hJ (hmaps v U hU') (hmaps v _ (hfam.star_mem_familyOperators v U hU'))
  have hTs : ∀ k, IsSelfAdjoint (T' k) := fun k ↦ (hSd k).isSelfAdjoint _
  have hJpT : ∀ k, Commute Jp (T' k) := fun k ↦
    commute_range_of_maps hJ (fun y ↦ ⟨_, hTenc k y⟩) fun y ↦ by
      rw [(hTs k).star_eq]; exact ⟨_, hTenc k y⟩
  have hphys : ∀ y : ConfigL2 (E ⊕ V) (κ × m), y ∈ physicalSubspace b bm Λ matter o μ₀ ↔
      ∀ i, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i,
        extendL2 (configBasisL2 (E ⊕ V) (κ × m)) a.1 y = y :=
    fun y ↦ mem_physicalSubspace_iff hl hr h.unitary o μ₀
  have hfixP : ∀ y ∈ physicalSubspace b bm Λ matter o μ₀, ∀ v, familyProjection fam v (J y) = J y := by
    rintro y hy (i | v) <;> refine familyProjection_apply_eq_self_iff.2 fun a ha ↦ ?_
    · obtain ⟨a₀, ha₀, rfl⟩ := ha
      exact (hUenc i a₀ ha₀ y).trans (congrArg J ((hphys y).1 hy i a₀ ha₀))
    · exact hfixE v a ha y
  -- the Gibbs state of the encoded system
  have hu0 : ∀ ε' (k : E ⊕ V → κ × m), ∑ y : (E ⊕ V) ⊕ E,
      fieldEnergy a a₀ ev y (addEdges (o, μ₀) ε' k y) =
        ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0) := fun ε' k ↦ by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ f : E, fieldEnergy (V := V) a a₀ ev (.inr f)
        (addEdges (S := E ⊕ V) (o, μ₀) ε' k (.inr f)) = 0 := Finset.sum_eq_zero fun f _ ↦ by
      rw [fieldEnergy_eq, addEdges_inr, hb.ev_vacuum, mul_zero]
    rw [h1, add_zero]
    rfl
  have hG := isThermalFamily_encode_family (Γ := Λ) (w := w) (o := (o, μ₀))
    (u' := fun K ↦ ∑ y, fieldEnergy a a₀ ev y (K y)) (T' := ∑ k, T' k) hu0 (fun y ↦ by
      rw [_root_.sum_apply, _root_.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hTenc k y)
    (hψ.isThermalFamily (a₀ := a₀) h.mass_le hb.ev_vacuum) fun k ↦ hsec _
  sorry

end Main

end YangMills

end LGT

end
