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

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact group of `N × N` matrices with canonical fermions at the vertices of a
connected finite lattice of any dimension, **without a cutoff of the electric field**, and let `ρ`
be its Gibbs state on the gauge-invariant states at the inverse temperature `β₀`.

**A fermionic tensor network** (`LGT.YangMills.HasFermionicNetwork`), for an order of the vertices,
is a matrix

`ρ(k, l) = Σ_{ε, ε'} W(ε) W(ε') N((k, ε), (l, ε'))`

with a tensor network `N` of numbers that has bits `ε_e` and `ε'_e` at every link, and with the sign
`W(ε)` of the pairs of links that interlace and are both occupied. The tensors are even: the parity
of the occupied links at a vertex is that of the fermions there. The contraction of tensors of
fermionic modes has this form (for states see `LGT.FermionicPEPS.projectedState_ofTensors`); that
`N` comes from a contraction of fermionic operators is not a statement of this file.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_fermionic_thermal_network`). For every `β₀ > 0`
and `0 < ε ≤ 1` there is a gauge-invariant density matrix `σ` on finitely many states of every link
and vertex with `|tr (ρ O) - tr (σ O)| ≤ ε ‖O‖` for all bounded operators `O`, that is
`‖ρ - σ‖₁ ≤ ε`, that is a fermionic tensor network with bonds between the links and their ends, of
dimensions at most `exp (C (1 + β₀) log² (K (1 + β₀ + 1/β₀)/ε))`, `K` the number of the vertices and
plaquettes and twice that of the links. `C` does not depend on the size of the lattice, on `β₀` or
on `ε`. The masses can have both signs.

In contrast to `LGTLean/Examples/FermionThermalNetwork.lean` the network is one for `ρ` itself and
not for an encoded state, and the lattice need not be placed in a plane.

*Proof.* The encoding `𝒥` in the system with a qubit at every link of the lattice makes the hopping
terms local, on every graph. The projection onto its range `𝒥 𝒥†` is not local, since it contains
the fluxes of the qubits through all closed paths. But it commutes with the Hamiltonian, and
`LGT.exists_network_thermal_bound_of_loc` needs only this: it gives a network `σ'` of the local
projections, with `𝒥 𝒥† σ'` close to `𝒥 ρ 𝒥†`. Then `σ = 𝒥† σ' 𝒥` is close to `ρ`
(`LGT.decode_state`), and the matrix elements of `𝒥` are the signs `W(ε)`.

**What is not proved.** The bound grows with `β₀`; nothing is said about ground states. No
purification of `σ` and no efficient contraction is claimed.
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

/-- The vertices of a term: the corners of a plaquette, the ends of a link, a vertex. -/
def termVertices (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) : (Pq ⊕ E) ⊕ V → Finset V :=
  Sum.elim (Sum.elim (fun p ↦ (pl p).2.links.biUnion (Λ.linkEnds))
    fun e ↦ {Λ.src e, Λ.dst e}) fun v ↦ {v}

/-- The vertex of a condition. -/
def conditionVertex (Λ : Lattice V E) :
    (V ⊕ (E ⊕ V)) ⊕ (((E ⊕ V) ⊕ E) ⊕ (V ⊕ Empty)) → V :=
  Sum.elim (Sum.elim id (siteVertex Λ)) (Sum.elim (Sum.elim (siteVertex Λ) Λ.src)
    (Sum.elim id Empty.elim))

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
    exact ⟨Λ.src e, mem_biUnion.2 ⟨e, he, by simp [Lattice.linkEnds]⟩⟩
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
    (dressedVertexSites Λ pl (siteVertex Λ) k).map Function.Embedding.inl ∪
      (linkFlips Λ pl k ∪ (linkFlips Λ pl k).biUnion Λ.dressing).map Function.Embedding.inr ⊆
      starSites Λ (termVertices Λ pl k) := by
  letI := rankOrder r
  intro y hy
  rcases mem_union.1 hy with hy | hy
  · obtain ⟨s, hs, rfl⟩ := mem_map.1 hy
    rcases k with (p | e) | v
    · obtain ⟨e, he, rfl⟩ := mem_map.1 hs
      exact mem_starSites.2 ⟨Λ.src e, mem_biUnion.2 ⟨e, he, by
        simp [Lattice.linkEnds]⟩, .inl rfl⟩
    · rcases mem_union.1 hs with hs | hs
      · simp only [hopSites, mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact mem_starSites.2 ⟨Λ.src e, by simp [termVertices], rfl⟩
        · exact mem_starSites.2 ⟨Λ.src e, by simp [termVertices], .inl rfl⟩
        · exact mem_starSites.2 ⟨Λ.dst e, by simp [termVertices], rfl⟩
      · obtain ⟨l, hl, rfl⟩ := mem_map.1 hs
        have h1 : l = Λ.src e ∨ l = Λ.dst e :=
          pos_eq_of_mem_hopString (pos := siteVertex Λ) (fun _ _ h ↦ h) hl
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
    enlargedSites Λ (siteVertex Λ) (Empty.elim : Empty → Σ x : V, Λ.Path x x) (symmetrySites Λ) v ⊆
      starSites Λ {conditionVertex Λ v} := by
  letI := rankOrder r
  have hs : ∀ s : E ⊕ V, IsEndOf Λ (.inl s) (siteVertex Λ s) := by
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
    · have h1 : siteVertex Λ s = x := (mem_filter.1 (inl_mem_disjSum.1 hy)).2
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
  have hS : #{s : E ⊕ V | siteVertex Λ s = v} ≤ d + 1 := by
    refine (card_le_card (t := (univ.filter fun e ↦ Λ.src e = v).disjSum {v}) fun s hs ↦ ?_).trans
      (by rw [card_disjSum, card_singleton]; omega)
    have h1 := (mem_filter.1 hs).2
    rcases s with e | w
    exacts [inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1⟩),
      inr_mem_disjSum.2 (mem_singleton.2 h1)]
  refine (card_le_card (t := (({v} : Finset V).disjSum (univ.filter fun s ↦
    siteVertex Λ s = v)).disjSum
    (((univ.filter fun s ↦ siteVertex Λ s = v).disjSum (univ.filter fun e ↦ Λ.src e = v)).disjSum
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
    positionParity κ (fun _ ↦ 1) (siteVertex Λ) q v k = q v (k (.inr v)).2 := by
  rw [positionParity, PositionParity.siteParity, one_mul, Fintype.prod_eq_single (.inr v)]
  · simp [siteSign, siteVertex]
  · rintro (e | w) h
    · simp [siteSign]
    · exact ite_eq_right fun h1 ↦ h (congrArg _ h1)

include h₀ h₁ in
/-- **The decoded matrix of a network is a fermionic network**, if the matrix obeys the Gauss laws
of the auxiliary field at the vertices except `x₀`. -/
theorem hasFermionicNetwork_decode {q : V → m → ℂ} {x₀ : V}
    (hw : w = freeParity x₀ (positionParity κ (fun _ ↦ 1) (siteVertex Λ) q))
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

/-- **From a network for the encoded state to a fermionic network for the state.** `σ` is the matrix
of `LGT.exists_network_thermal_bound_of_loc` for the encoded system, with commuting projections
`P_v` that act on few sites and the projection onto the range of the encoding, which is not local.
The matrix for the state itself is invariant under every `U` that corresponds to a `U'` with
`U' σ = σ`. -/
theorem exists_fermionicNetwork_of_encoded [Nonempty V] {q : V → m → ℂ} {x₀ : V}
    (hw : w = freeParity x₀ (positionParity κ (fun _ ↦ 1) (siteVertex Λ) q))
    (hsec : ∀ y : ConfigL2 (E ⊕ V) (κ × m), y ∈ PositionParity.sector Λ w)
    {u : (E ⊕ V) ⊕ E → (κ × m) × Bool → ℝ} (hu : ∀ y l b', u y (l.1, b') = u y l)
    (hu₀ : ∀ f l, u (.inr f) (o, false) ≤ u (.inr f) l) {ν : Type*}
    {PP : ν ⊕ Unit → ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ]
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)}
    (hPJ : PP (.inr ()) = encode Λ w o ∘L ContinuousLinearMap.adjoint (encode Λ w o))
    (hPPs : ∀ i, IsStarProjection (PP i)) (hPPc : ∀ i i', Commute (PP i) (PP i'))
    (hPPu : ∀ i x y, PP i (ketL2 y) x ≠ 0 → ∀ e, u e (x e) = u e (y e))
    (hlevel : ∀ e, ∀ x ∈ s e, ∀ y, u e y ≤ u e x → y ∈ s e)
    {σ Q : Matrix (∀ y, s y) (∀ y, s y) ℂ} {d : (E × Bool) × Bool → ℕ} (hσ : σ.PosSemidef)
    (hσ1 : (Q * σ).trace = 1)
    (hQ : IsFixedProjectionOf (fun i ↦ compressMatrix (boxConfig s) (PP i)) Q)
    (hPσ : ∀ v, compressMatrix (boxConfig s) (PP (.inl v)) * σ = σ)
    (hG : ∀ K K', σ K K' ≠ 0 → ∀ v, v ≠ x₀ → gaussSign Λ w v (boxConfig s K) = 1)
    (hnet : HasOperatorNetwork (fieldBonds Λ) d σ) {η : Type*}
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {p : η → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hO : ∀ (O : ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ]
        ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)) {x : ℂ},
      HasSum (fun k ↦ (p k : ℂ) * ⟪encode Λ w o (ψ k), O (encode Λ w o (ψ k))⟫_ℂ) x →
      ‖x - (Q * σ * compressMatrix (boxConfig s) O).trace‖ ≤ ε * ‖O‖) :
    ∃ (s₀ : E ⊕ V → Finset (κ × m)) (ρ : Matrix (∀ e, s₀ e) (∀ e, s₀ e) ℂ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ HasFermionicNetwork Λ q x₀ d ρ ∧
      (∀ (U : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))
        (U' : ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ]
          ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)),
        (∀ y, U' (encode Λ w o y) = encode Λ w o (U y)) → Commute (PP (.inr ())) U' →
        compressMatrix (boxConfig s) U' * σ = σ →
        (∀ x y e, u (.inl e) (x e, false) ≠ u (.inl e) (y e, false) → U (ketL2 y) x = 0) →
        compressMatrix (boxConfig s₀) U * ρ = ρ) ∧
      ∀ (O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) {x : ℂ},
        HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x →
        ‖x - (ρ * compressMatrix (boxConfig s₀) O).trace‖ ≤ ε * ‖O‖ := by
  classical
  set J := encode Λ w o with hJdef
  have hJi : ∀ y y', ⟪J y, J y'⟫_ℂ = ⟪y, y'⟫_ℂ := fun y y' ↦ inner_encode (hsec y) y'
  have hJ := adjoint_comp_self_of_inner hJi
  have hJJ : ∀ y, ContinuousLinearMap.adjoint J (J y) = y := fun y ↦ DFunLike.congr_fun hJ y
  have hne : ∀ y, ∃ l, l ∈ s y := by
    by_contra h0
    push Not at h0
    obtain ⟨y, hy⟩ := h0
    have h1 : IsEmpty (∀ y, s y) := ⟨fun K ↦ hy _ (K y).property⟩
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at hσ1
    exact zero_ne_one hσ1
  set s₀ : E ⊕ V → Finset (κ × m) := fun e ↦ (s (.inl e)).image Prod.fst with hs₀
  have hs₀m : ∀ e x b', (x, b') ∈ s (.inl e) ↔ x ∈ s₀ e := fun e x b' ↦ by
    refine ⟨fun hx ↦ mem_image.2 ⟨_, hx, rfl⟩, fun hx ↦ ?_⟩
    obtain ⟨⟨x', b''⟩, hx', rfl⟩ := mem_image.1 hx
    exact hlevel _ _ hx' _ (hu _ (x', b'') b').le
  have h₀ : ∀ e, ∀ x ∈ s₀ e, (x, false) ∈ s (.inl e) := fun e x hx ↦ (hs₀m e x false).2 hx
  have h₁ : ∀ f b', ((o, b') : (κ × m) × Bool) ∈ s (.inr f) := fun f b' ↦ by
    obtain ⟨l, hl'⟩ := hne (.inr f)
    exact hlevel _ l hl' _ ((hu _ (o, false) b').trans_le (hu₀ f l))
  have hJ₁ : ∀ k, ∀ K, (∀ K', boxConfig s K' ≠ K) → J (ketL2 (boxConfig s₀ k)) K = 0 := by
    intro k K hK
    by_contra h2
    obtain ⟨ε', k', hK', -, hk⟩ := exists_of_encode_ne_zero h2
    have h3 : boxConfig s₀ k = k' := by
      by_contra h4
      rw [ketL2_apply] at hk
      simp [Ne.symm h4] at hk
    refine hK (fun y ↦ boxState h₀ h₁ y (joinField k ε' y)) ?_
    rw [boxConfig_boxState, h3, ← hK']
  have hJ₂ : ∀ K, ∀ k, (∀ k', boxConfig s₀ k' ≠ k) → J (ketL2 k) (boxConfig s K) = 0 := by
    intro K k hk
    by_contra h2
    obtain ⟨ε', k', hK', -, hk'⟩ := exists_of_encode_ne_zero h2
    have h3 : k = k' := by
      by_contra h4
      rw [ketL2_apply] at hk'
      simp [Ne.symm h4] at hk'
    subst h3
    refine hk (fun e ↦ ⟨k e, ?_⟩) rfl
    have h5 := (K (.inl e)).property
    have h6 : (K (.inl e)).val = (k e, false) := congrFun hK' (.inl e)
    rw [h6] at h5
    exact (hs₀m e _ false).1 h5
  have hcons : ∀ i a, ∀ x, (∀ b, boxConfig s b ≠ x) → PP i (ketL2 x) (boxConfig s a) = 0 := by
    intro i a x hx
    by_contra h2
    have h3 := hPPu i _ x h2
    exact hx (fun e ↦ ⟨x e, hlevel e _ (a e).property _ (h3 e).ge⟩) rfl
  have hQJ : Q * σ = compressMatrix (boxConfig s) (J ∘L ContinuousLinearMap.adjoint J) * σ := by
    rw [← hPJ]
    refine fixedProjection_mul_eq (O := fun i ↦ compressMatrix (boxConfig s) (PP i)) hQ (.inr ())
      ?_ ?_ (fun i ↦ ?_) fun i hi ↦ ?_
    · rw [IsHermitian, conjTranspose_compressMatrix, (hPPs _).isSelfAdjoint.adjoint_eq]
    · rw [← compressMatrix_mul_of_conserve _ (hcons _), (hPPs _).isIdempotentElem.eq]
    · exact commute_compressMatrix_of_conserve _ (hcons i) (hPPs i).isSelfAdjoint
        (hPPs _).isSelfAdjoint (hPPc i _)
    · rcases i with v | u
      · exact hPσ v
      · exact absurd rfl hi
  obtain ⟨hρ, hρ1, hρO⟩ := decode_state (j := boxConfig s) (j₀ := boxConfig s₀) hJ hJ₁ hJ₂ hσ hQJ
    hσ1
  refine ⟨s₀, _, hρ, hρ1, hasFermionicNetwork_decode h₀ h₁ hw hσ.isHermitian hG hnet,
    fun U U' hUJ hUc hUσ hU₀ ↦ ?_, fun O x hx ↦ ?_⟩
  · rw [hPJ] at hUc
    have hcomp : U' ∘L J = J ∘L U := ContinuousLinearMap.ext hUJ
    refine decode_symmetry (j := boxConfig s) (j₀ := boxConfig s₀) (σ := σ)
      (U := U) (U' := U') hJ hJ₁ hcomp hUc (fun k z hz ↦ ?_) hUσ
    by_contra h2
    refine hz (fun e ↦ ⟨z e, (hs₀m e _ false).1 (hlevel _ _ (h₀ e _ (k e).property) _ ?_)⟩) rfl
    by_contra h3
    exact h2 (hU₀ _ _ e fun h4 ↦ h3 h4.ge)
  · rw [hρO]
    have h2 : ‖J ∘L O ∘L ContinuousLinearMap.adjoint J‖ ≤ ‖O‖ := by
      have h3 : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun y ↦ by
        rw [one_mul]; exact (norm_encode (hsec y)).le
      have h4 : ‖ContinuousLinearMap.adjoint J‖ ≤ 1 := by
        rwa [LinearIsometryEquiv.norm_map]
      calc _ ≤ ‖J‖ * (‖O‖ * ‖ContinuousLinearMap.adjoint J‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (‖O‖ * 1) := by gcongr
        _ = _ := by ring
    refine (hO (J ∘L O ∘L ContinuousLinearMap.adjoint J) (hx.congr_fun fun k ↦ ?_)).trans
      (mul_le_mul_of_nonneg_left h2 hε)
    change _ * ⟪J (ψ k), J (O (ContinuousLinearMap.adjoint J (J (ψ k))))⟫_ℂ = _
    rw [hJJ, hJi]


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

/-- The parts of `HasFermionicApproximation`. -/
theorem hasFermionicApproximation_of {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]
    [DecidableEq E] {κ m : Type*} {Λ : Lattice V E} {q : V → m → ℂ} {x₀ : V}
    {𝒰 : Set (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))} {η : Type*}
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {p : η → ℝ} {ε χ : ℝ} {s : E ⊕ V → Finset (κ × m)}
    {σ : Matrix (∀ e, s e) (∀ e, s e) ℂ} {d : (E × Bool) × Bool → ℕ} (h₁ : σ.PosSemidef)
    (h₂ : σ.trace = 1) (h₃ : ∀ U ∈ 𝒰, compressMatrix (boxConfig s) U * σ = σ)
    (h₄ : HasFermionicNetwork Λ q x₀ d σ) (h₅ : ∀ b, (d b : ℝ) ≤ χ)
    (h₆ : ∀ (O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) {x : ℂ},
      HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x →
      ‖x - (σ * compressMatrix (boxConfig s) O).trace‖ ≤ ε * ‖O‖) :
    HasFermionicApproximation Λ q x₀ 𝒰 ψ p ε χ := ⟨s, σ, d, h₁, h₂, h₃, h₄, h₅, h₆⟩

section Main

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- The symmetries do not change the electric energies. -/
theorem physicalSymmetries_conserve_electric (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {bm : Module.Basis m ℂ Mm} {μ₀ : m}
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) {a : E → ℝ} {a₀ : ℝ}
    {U : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hU' : U ∈ physicalSymmetries b bm Λ matter o μ₀) {x y : E ⊕ V → κ × m} (s : E ⊕ V)
    (hxy : electricWeight a a₀ s * ev (x s).1 ≠ electricWeight a a₀ s * ev (y s).1) :
    U (ketL2 y) x = 0 := by
  have hinv := siteWeight_eq_of_gaugeMatrices (Λ := Λ) (matter := matter) (a := a) (a₀ := a₀)
    (μ₀ := μ₀) (bm := bm) (M := fun _ _ ↦ 0) hT hb.casimir_eq fun x g ↦ by
      have h1 : diagonalEnd bm (fun _ ↦ ((0 : ℝ) : ℂ)) = 0 := bm.ext fun k ↦ by
        rw [diagonalEnd_basis]; simp
      rw [h1]
      exact Commute.zero_right _
  refine physicalSymmetries_conserve (fun g ↦ (hb.isAdjoint_translations g).1)
    (fun g ↦ (hb.isAdjoint_translations g).2) hM o μ₀ hinv U hU' x y s fun h ↦ hxy ?_
  rcases s with e | v <;> simpa [siteWeight, matterWeight] using h

/-- **The encoded system**: the terms `T'` and the local projections `PF` of a gauge theory with
fermions, in the system with a qubit at every link. -/
structure IsEncodedSystem {V E Pq : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (ev : κ → ℝ) (o : κ) (μ₀ : m)
    (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) (matter : V → Matter D (Module.End ℂ Mm))
    (a : E → ℝ) (a₀ J₀ : ℝ) (w : V → (E ⊕ V → κ × m) → ℂ) (x₀ : V)
    (H : (Pq ⊕ E) ⊕ V → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))
    (T' : (Pq ⊕ E) ⊕ V → ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ]
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool))
    (PF : (V ⊕ (E ⊕ V)) ⊕ (((E ⊕ V) ⊕ E) ⊕ (V ⊕ Empty)) →
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ] ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)) :
    Prop where
  /-- The terms are local. -/
  term_mem : ∀ k, T' k ∈ (configNet _ _).region (starSites Λ (termVertices Λ pl k))
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ k, IsSelfAdjoint (T' k)
  /-- The norms. -/
  norm_le : ∀ k, ‖T' k‖ ≤ J₀
  /-- The terms on the encoded functions. -/
  term_encode : ∀ k y, T' k (encode Λ w (o, μ₀) y) = encode Λ w (o, μ₀) (H k y)
  /-- The projections are local. -/
  proj_mem : ∀ v, PF v ∈ (configNet _ _).region (starSites Λ {conditionVertex Λ v})
  /-- They are projections. -/
  isStarProjection : ∀ v, IsStarProjection (PF v)
  /-- They commute. -/
  commute : ∀ v v', Commute (PF v) (PF v')
  /-- They commute with the terms. -/
  commute_term : ∀ v k, Commute (PF v) (T' k)
  /-- They do not change the energies. -/
  conserve : ∀ v x y, PF v (ketL2 y) x ≠ 0 →
    ∀ e, fieldEnergy a a₀ ev e (x e) = fieldEnergy a a₀ ev e (y e)
  /-- They commute with the projection onto the range of the encoding. -/
  commute_range : ∀ v, Commute (PF v)
    (encode Λ w (o, μ₀) ∘L ContinuousLinearMap.adjoint (encode Λ w (o, μ₀)))
  /-- So do the terms. -/
  commute_range_term : ∀ k, Commute
    (encode Λ w (o, μ₀) ∘L ContinuousLinearMap.adjoint (encode Λ w (o, μ₀))) (T' k)
  /-- They fix exactly the encoded physical functions. -/
  fix_iff : ∀ y, (∀ v, PF v (encode Λ w (o, μ₀) y) = encode Λ w (o, μ₀) y) ↔
    y ∈ physicalSubspace b bm Λ matter o μ₀
  /-- A matrix that they fix obeys the Gauss laws. -/
  gauss : ∀ {s : (E ⊕ V) ⊕ E → Finset ((κ × m) × Bool)}, (∀ e, ∀ x ∈ s e, ∀ y,
      fieldEnergy a a₀ ev e x = fieldEnergy a a₀ ev e y → y ∈ s e) →
    ∀ {σ : Matrix (∀ y, s y) (∀ y, s y) ℂ}, (∀ v, compressMatrix (boxConfig s) (PF v) * σ = σ) →
      ∀ K K', σ K K' ≠ 0 → ∀ v, v ≠ x₀ → gaussSign Λ w v (boxConfig s K) = 1
  /-- It is invariant under the symmetries. -/
  symmetry : ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀,
    ∃ U' : ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ] ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool),
      (∀ y, U' (encode Λ w (o, μ₀) y) = encode Λ w (o, μ₀) (U y)) ∧
      Commute (encode Λ w (o, μ₀) ∘L ContinuousLinearMap.adjoint (encode Λ w (o, μ₀))) U' ∧
      ∀ {s : (E ⊕ V) ⊕ E → Finset ((κ × m) × Bool)}, (∀ e, ∀ x ∈ s e, ∀ y,
          fieldEnergy a a₀ ev e x = fieldEnergy a a₀ ev e y → y ∈ s e) →
        ∀ {σ : Matrix (∀ y, s y) (∀ y, s y) ℂ},
          (∀ v, compressMatrix (boxConfig s) (PF v) * σ = σ) →
            compressMatrix (boxConfig s) U' * σ = σ

/-- **The encoded system exists** for canonical fermions on any connected lattice with square
plaquettes. -/
theorem IsLinkBasis.exists_isEncodedSystem (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) {bm : Module.Basis m ℂ Mm} {μ₀ : m}
    {a₀ a₁ B M₁ C₁ : ℝ} (hC₁ : 0 < C₁)
    (hf : IsUnitaryLink b (fun k ↦ casimirHeight C₁ (ev k)) (linkU D) (linkUrev D))
    {V E Pq : Type*} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)}
      {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm}
      {q : V → m → ℂ} (r : V ↪ ℕ) {x₀ : V}
      (hconn : ∀ x y, Nonempty (Λ.Path x y)) (hedge : ∀ x, ∃ e, Λ.src e = x ∨ Λ.dst e = x)
      (hΛ : MatterLattice.IsSquareLattice Λ pl)
      (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
      (hF : IsFermionMatter bm matter τ q) (hx₀ : ∀ x, r x ≤ r x₀) :
    letI := rankOrder r
    ∃ T' PF, IsEncodedSystem b bm ev o μ₀ Λ pl matter a a₀
      (2 * (max (Fintype.card n) 1 : ℕ) * max B M₁)
      (freeParity x₀ (positionParity κ (fun _ ↦ (1 : ℂ)) (siteVertex Λ) q)) x₀
      (fermionFullTerm b bm Λ matter τ r pl M β t M₁) T' PF := by
  classical
  letI : LinearOrder V := rankOrder r
  have _ : Nonempty m := ⟨μ₀⟩
  set pos : E ⊕ V → V := siteVertex Λ with hpos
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
  have hfixP : ∀ y ∈ physicalSubspace b bm Λ matter o μ₀, ∀ v,
      familyProjection fam v (J y) = J y := by
    rintro y hy (i | v) <;> refine familyProjection_apply_eq_self_iff.2 fun a ha ↦ ?_
    · obtain ⟨a₀, ha₀, rfl⟩ := ha
      exact (hUenc i a₀ ha₀ y).trans (congrArg J ((hphys y).1 hy i a₀ ha₀))
    · exact hfixE v a ha y
  refine ⟨T', familyProjection fam,
    { term_mem := fun k ↦ (configNet _ _).mono (dressedSites_subset_starSites r k)
        ((hSd k).hasSiteProducts _).mem_region
      isSelfAdjoint := hTs
      norm_le := fun k ↦ ((hSd k).norm_le _).trans (mul_le_mul_of_nonneg_left (h.norm_coupling_le k)
        (by positivity))
      term_encode := hTenc
      proj_mem := fun v ↦ (configNet _ _).mono (enlargedSites_subset_starSites r v)
        (hfam.familyProjection_mem v)
      isStarProjection := isStarProjection_familyProjection fam
      commute := hfam.commute_familyProjection_familyProjection
      commute_term := hfam.commute_familyProjection_term
      conserve := fun v x y hxy e ↦ hfam.familyProjection_conserve v hxy e
      commute_range := fun v ↦ hfam.commute_familyProjection (hJpU v)
      commute_range_term := hJpT
      fix_iff := fun y ↦ ⟨fun hy ↦ (hphys y).2 fun i a' ha' ↦ ?_, fun hy ↦ hfixP y hy⟩
      gauss := fun {s} hlevel' {σ} hσ K K' h2 v hv ↦ ?_
      symmetry := fun U hU' ↦ ?_ }⟩
  · have h3 := familyProjection_apply_eq_self_iff.1 (hy (.inl i)) _ ⟨a', ha', rfl⟩
    rw [← hJJ (extendL2 _ a'.1 _), ← hUenc i a' ha' y]
    exact (congrArg _ h3).trans (hJJ y)
  · obtain ⟨A, A', hA⟩ := exists_gaussFactors (Γ := Λ) (B := b.tensorProduct bm) (pos := pos)
      (σ := fun _ ↦ 1) (fun _ ↦ one_mul 1) hqs (hedge v).choose_spec
    have h3 : gaussEnd Λ w v = gaussEnd Λ (PositionParity.siteParity (fun _ ↦ 1) pos
        (siteSign E κ q)) v := gaussEnd_freeParity_of_ne hv
    have hmem : extendL2 (configBasisL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)) (gaussEnd Λ w v) ∈
        familyOperators fam (.inr (.inr (.inl v))) :=
      ⟨(gaussEnd Λ w v, A), ⟨rfl, A', by rw [h3]; exact hA⟩, rfl⟩
    exact eq_one_of_diagonalEnd_mul (gaussSign_mul_self (freeParity_mul_self hw2) v)
      (compressMatrix_fixedProjection_mul hlevel'
        (fun x y e hxy ↦ hfam.familyOperators_conserve hmem e x y hxy) hmem (hσ _)) h2
  · obtain ⟨i, a', ha', rfl⟩ : ∃ i, ∃ a' ∈ symmetryFamily b bm Λ matter o μ₀ i,
        extendL2 (configBasisL2 (E ⊕ V) (κ × m)) a'.1 = U := by
      rcases hU' with ⟨v, g, rfl⟩ | ⟨s', rfl⟩
      exacts [⟨.inl v, _, gauge_mem_symmetryFamily o μ₀ v g, rfl⟩, ⟨.inr s', _, rfl, rfl⟩]
    have hmem : extendL2 (configBasisL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)) (liftEnd E a'.1) ∈
        familyOperators fam (.inl i) := ⟨_, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨_, hUenc i a' ha', hJpU _ _ hmem, fun {s} hlevel' {σ} hσ ↦
      compressMatrix_fixedProjection_mul hlevel'
        (fun x y e hxy ↦ hfam.familyOperators_conserve hmem e x y hxy) hmem (hσ _)⟩

/-- The local projections, and the projection onto the range of the encoding. -/
def withRange {V E ν : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    (Λ : Lattice V E) (w : V → (E ⊕ V → κ × m) → ℂ) (o' : κ × m)
    (PF : ν → ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ]
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)) :
    ν ⊕ Unit → ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ]
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) :=
  Sum.elim PF fun _ ↦ encode Λ w o' ∘L ContinuousLinearMap.adjoint (encode Λ w o')

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The properties of all projections. -/
theorem IsEncodedSystem.projections {V E Pq : Type*} [Fintype V] [LinearOrder V] [Fintype E]
    [DecidableEq E] {bm : Module.Basis m ℂ Mm} {μ₀ : m} {Λ : Lattice V E}
    {pl : Pq → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ}
    {a₀ J₀ : ℝ} {w : V → (E ⊕ V → κ × m) → ℂ} {x₀ : V}
    {H : (Pq ⊕ E) ⊕ V → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    {T' : (Pq ⊕ E) ⊕ V → ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ]
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)}
    {PF : (V ⊕ (E ⊕ V)) ⊕ (((E ⊕ V) ⊕ E) ⊕ (V ⊕ Empty)) →
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ] ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)}
    (hS : IsEncodedSystem b bm ev o μ₀ Λ pl matter a a₀ J₀ w x₀ H T' PF)
    (hsec : ∀ y : ConfigL2 (E ⊕ V) (κ × m), y ∈ PositionParity.sector Λ w)
 :
    (∀ i, IsStarProjection (withRange Λ w (o, μ₀) PF i)) ∧
      (∀ i i', Commute (withRange Λ w (o, μ₀) PF i) (withRange Λ w (o, μ₀) PF i')) ∧
      (∀ i k, Commute (withRange Λ w (o, μ₀) PF i) (T' k)) ∧
      (∀ i x y, withRange Λ w (o, μ₀) PF i (ketL2 y) x ≠ 0 →
        ∀ e, fieldEnergy a a₀ ev e (x e) = fieldEnergy a a₀ ev e (y e)) ∧
      ∀ y ∈ physicalSubspace b bm Λ matter o μ₀, ∀ i,
        withRange Λ w (o, μ₀) PF i (encode Λ w (o, μ₀) y) = encode Λ w (o, μ₀) y := by
  have hJ := adjoint_comp_self_of_inner fun y y' ↦ inner_encode (o := (o, μ₀)) (hsec y) y'
  have hPPs : ∀ i, IsStarProjection (withRange Λ w (o, μ₀) PF i) := by
    rintro (v | u)
    exacts [hS.isStarProjection v, isStarProjection_range hJ]
  have hPPc : ∀ i i', Commute (withRange Λ w (o, μ₀) PF i) (withRange Λ w (o, μ₀) PF i') := by
    rintro (v | u) (v' | u')
    exacts [hS.commute v v', hS.commute_range v, (hS.commute_range v').symm, .refl _]
  have hPPT : ∀ i k, Commute (withRange Λ w (o, μ₀) PF i) (T' k) := by
    rintro (v | u) k
    exacts [hS.commute_term v k, hS.commute_range_term k]
  have hPPu : ∀ i x y, withRange Λ w (o, μ₀) PF i (ketL2 y) x ≠ 0 →
      ∀ e, fieldEnergy a a₀ ev e (x e) = fieldEnergy a a₀ ev e (y e) := by
    rintro (v | u) x y hxy e
    · exact hS.conserve v x y hxy e
    · obtain ⟨ε₁, ε₂, k, rfl, rfl⟩ := encode_range_apply_ne_zero hxy
      rcases e with e | e <;> rfl
  have hPPJ : ∀ y ∈ physicalSubspace b bm Λ matter o μ₀, ∀ i,
      withRange Λ w (o, μ₀) PF i (encode Λ w (o, μ₀) y) = encode Λ w (o, μ₀) y := by
    rintro y hy (v | u)
    exacts [(hS.fix_iff y).2 hy v, range_apply_self hJ y]
  exact ⟨hPPs, hPPc, hPPT, hPPu, hPPJ⟩

/-- **The encoded Gibbs state**: a thermal family on the functions that all projections fix, and a
function without electric energy among them. -/
theorem IsEncodedSystem.thermal (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c)
    {V E Pq : Type*} [Fintype V] [LinearOrder V] [Fintype E]
    [DecidableEq E] [Fintype Pq] {bm : Module.Basis m ℂ Mm} {μ₀ : m} {Λ : Lattice V E}
    {pl : Pq → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ}
    {a₀ J₀ : ℝ} {w : V → (E ⊕ V → κ × m) → ℂ} {x₀ : V}
    {H : (Pq ⊕ E) ⊕ V → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    {T' : (Pq ⊕ E) ⊕ V → ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ]
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)}
    {PF : (V ⊕ (E ⊕ V)) ⊕ (((E ⊕ V) ⊕ E) ⊕ (V ⊕ Empty)) →
      ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool) →L[ℂ] ConfigL2 ((E ⊕ V) ⊕ E) ((κ × m) × Bool)}
    (hS : IsEncodedSystem b bm ev o μ₀ Λ pl matter a a₀ J₀ w x₀ H T' PF)
    (hsec : ∀ y : ConfigL2 (E ⊕ V) (κ × m), y ∈ PositionParity.sector Λ w)
    (ha₀ : 0 < a₀) (ha : ∀ e, a₀ ≤ a e) (hM : ∀ v, IsUnitaryMatter bm (matter v)) {χ : V → Mm}
    (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v) {β₀ z : ℝ} {η : Type*}
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam p : η → ℝ}
    (hψ : IsThermalFamily (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0)) (∑ k, H k) β₀ ψ
      lam p z)
    (hcψ : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) :
    IsThermalFamily (fun K ↦ ∑ y, fieldEnergy a a₀ ev y (K y)) (∑ k, T' k) β₀
        (fun k ↦ encode Λ w (o, μ₀) (ψ k)) lam p z ∧
      (∀ x, (∀ i, withRange Λ w (o, μ₀) PF i x = x) →
        HasSum (fun k ↦ ‖⟪encode Λ w (o, μ₀) (ψ k), x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) ∧
      ∃ y ∈ physicalSubspace b bm Λ matter o μ₀, ‖encode Λ w (o, μ₀) y‖ = 1 ∧
        HasSum (fun K : (E ⊕ V) ⊕ E → (κ × m) × Bool ↦
          (∑ y, fieldEnergy a a₀ ev y (K y)) * ‖encode Λ w (o, μ₀) y K‖ ^ 2) 0 := by
  set J := encode Λ w (o, μ₀) with hJdef
  have hJi : ∀ y y', ⟪J y, J y'⟫_ℂ = ⟪y, y'⟫_ℂ := fun y y' ↦ inner_encode (hsec y) y'
  have hJ := adjoint_comp_self_of_inner hJi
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
      exact Finset.sum_congr rfl fun k _ ↦ hS.term_encode k y)
    hψ fun k ↦ hsec _
  -- a state with a small energy
  obtain ⟨y, hyP, hy1, hy0⟩ := hb.exists_vacuum_state (Λ := Λ) (μ₀ := μ₀) hc ha₀ ha
    hM hχ0 hχ
  have hyE : HasSum (fun K : (E ⊕ V) ⊕ E → (κ × m) × Bool ↦
      (∑ y, fieldEnergy a a₀ ev y (K y)) * ‖J y K‖ ^ 2) 0 := by
    refine hasSum_zero.congr_fun fun K ↦ ?_
    have h1 := encode_diag (Γ := Λ) (w := w) (o := (o, μ₀))
      (d' := fun K ↦ ∑ y, fieldEnergy a a₀ ev y (K y)) hu0 (ψ := y) (η := 0) (fun k ↦ by
        rcases mul_eq_zero.1 (hy0 k) with h2 | h2
        · rw [h2, Complex.ofReal_zero, zero_mul]; rfl
        · rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2), mul_zero]; rfl) K
    rw [map_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · rw [Complex.ofReal_eq_zero.1 h3, zero_mul]
    · rw [show J y K = 0 from h3, norm_zero]; ring
  have hcomp : ∀ x, (∀ i, withRange Λ w (o, μ₀) PF i x = x) →
      HasSum (fun k ↦ ‖⟪J (ψ k), x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := fun x hx ↦ by
    have h1 : J (ContinuousLinearMap.adjoint J x) = x := hx (.inr ())
    have h5 := hcψ _ ((hS.fix_iff (ContinuousLinearMap.adjoint J x)).1 fun v ↦ by
      have h2 : PF v x = x := hx (.inl v)
      rw [← h1] at h2
      exact h2)
    rw [← norm_encode (o := (o, μ₀)) (hsec _)] at h5
    change HasSum _ (‖J _‖ ^ 2) at h5
    rw [h1] at h5
    refine h5.congr_fun fun k ↦ ?_
    rw [← hJi, h1]
  exact ⟨hG, hcomp, y, hyP, (norm_encode (hsec y)).trans hy1, hyE⟩

/-- **Fermionic tensor networks for the thermal states of a compact lattice gauge theory with
fermions**, in any dimension, at every coupling and temperature and without a cutoff of the electric
field. Let the lattice be finite and connected, with plaquettes of four different links, a link at
every vertex and at most `d` plaquettes and links at a vertex. Let the matter be canonical fermions
with a gauge-invariant vector `χ_v ≠ 0` at every vertex, for example the empty state, and masses of
any sign. Let `r` be any order of the vertices in the Jordan–Wigner transformation, with the last
vertex `x₀`. Given bounds `a₀ > 0` of the electric couplings from below, `B` of the magnetic
couplings and the hopping amplitudes and `M₁` of the masses, there is `C` such that for every
inverse temperature `β₀ > 0`, every Gibbs state on the gauge-invariant states and every
`0 < ε ≤ 1` there is a gauge-invariant density matrix within `ε` of it in trace norm that is a
fermionic tensor network with bond dimensions at most

`exp (C (1 + β₀) log² (K (1 + β₀ + 1/β₀)/ε))`,

`K` the number of the vertices and plaquettes and twice that of the links. -/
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
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hqs : ∀ s x, siteSign E κ q s x * siteSign E κ q s x = 1 := by
    rintro (e | v) x
    exacts [one_mul 1, hq2 v _]
  obtain ⟨T', PF, hS⟩ := hb.exists_isEncodedSystem hT hC₁ hf (μ₀ := μ₀) r hconn hedge hΛ h hF hx₀
  set w := freeParity x₀ (positionParity κ (fun _ ↦ (1 : ℂ)) (siteVertex Λ) q) with hw
  have hsec : ∀ y : ConfigL2 (E ⊕ V) (κ × m), y ∈ PositionParity.sector Λ w :=
    sector_freeParity hconn (siteParity_mul_self (S := E ⊕ V) (α := κ × m)
      (σ := fun _ : V ↦ (1 : ℂ)) (fun _ ↦ one_mul 1) hqs (siteVertex Λ))
  obtain ⟨hPPs, hPPc, hPPT, hPPu, hPPJ⟩ := hS.projections hsec
  obtain ⟨hG, hcomp, y, hyP, hy1, hyE⟩ := hS.thermal hb hc hsec ha₀ h.le_electric h.unitary hχ0 hχ
    (hψ.isThermalFamily (a₀ := a₀) h.mass_le hb.ev_vacuum) hψ.complete
  -- the geometry
  have hlinks : ∀ q, (pl q).2.links.Nonempty ∧ #(pl q).2.links ≤ 4 := fun q ↦ by
    refine ⟨links_nonempty_of_length_ne_zero _ ?_,
      (Lattice.Path.card_links_le_length _).trans_eq (hΛ.length_eq q)⟩
    rw [hΛ.length_eq q]
    norm_num
  have hvert : ∀ v, #{e : E | Λ.src e = v ∨ Λ.dst e = v} ≤ d := fun v ↦ by
    refine le_trans (card_le_card_of_injOn (Sum.inr : E → Pq ⊕ E) (fun e he ↦ ?_)
      Sum.inr_injective.injOn) (hd v)
    have h4 := (mem_filter.1 (mem_coe.1 he)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    simpa [termRegion, hopSites, eq_comm] using h4
  have hw' : ∀ y : (E ⊕ V) ⊕ E, 0 ≤ Sum.elim (electricWeight a a₀) (fun _ ↦ a₀) y := by
    rintro ((e | v) | f)
    exacts [ha₀.le.trans (h.le_electric e), ha₀.le, ha₀.le]
  have hNr : (0 : ℝ) ≤ Fintype.card V ∧ (0 : ℝ) ≤ Fintype.card E ∧ (0 : ℝ) ≤ Fintype.card Pq :=
    ⟨by positivity, by positivity, by positivity⟩
  have hcardS : ∀ k, #(starSites Λ (termVertices Λ pl k)) ≤ 8 * (2 * d + 1) := fun k ↦
    (card_starSites_le hvert _).trans (Nat.mul_le_mul_right _
      (card_termVertices_le (fun p ↦ (hlinks p).2) k))
  have hdeg := SimpleGraph.degree_overlapGraph_le_mul
    (S := fun k : (Pq ⊕ E) ⊕ V ↦ starSites Λ (termVertices Λ pl k)) (d := 2 * (d + 1)) hcardS
    fun y ↦ by
      convert card_filter_starSites_le (Λ := Λ) (univ : Finset ((Pq ⊕ E) ⊕ V))
        (A := termVertices Λ pl) (card_filter_termVertices_le hd) y
  obtain ⟨s, σ, Q, D', hlevel, hσ, hσ1, hQσ, hQ, hPσ, hnet, hbond, hO⟩ := key
    (inc := fieldBonds Λ) (u := fieldEnergy a a₀ ev) (T := T')
    (S := fun k : (Pq ⊕ E) ⊕ V ↦ starSites Λ (termVertices Λ pl k)) (P := withRange Λ w (o, μ₀) PF)
    (R := Sum.elim (fun v ↦ starSites Λ {conditionVertex Λ v}) fun _ ↦ ∅)
    (loc := univ.map Function.Embedding.inl) (χ := encode Λ w (o, μ₀) y)
    (N := Fintype.card V + 2 * Fintype.card E + Fintype.card Pq) exists_fieldBonds
    (fun y l ↦ by rw [fieldEnergy_eq]; exact mul_nonneg (hw' y) (hb.ev_nonneg hc _))
    hS.term_mem hS.isSelfAdjoint hS.norm_le
    (fun k ↦ starSites_nonempty (termVertices_nonempty (fun p ↦ (hlinks p).1) k))
    (fun k ↦ isBondConnected_starSites (isLinkConnected_termVertices (fun p ↦ (hlinks p).1) k))
    hcardS hdeg
    (fun i hi ↦ by
      obtain ⟨v, -, rfl⟩ := mem_map.1 hi
      exact hS.proj_mem v)
    hPPs
    (fun i hi ↦ by
      obtain ⟨v, -, rfl⟩ := mem_map.1 hi
      exact starSites_nonempty (singleton_nonempty _))
    (fun i hi ↦ by
      obtain ⟨v, -, rfl⟩ := mem_map.1 hi
      exact isBondConnected_starSites (isLinkConnected_singleton _))
    (fun i hi ↦ by
      obtain ⟨v, -, rfl⟩ := mem_map.1 hi
      refine (card_starSites_le hvert _).trans ?_
      rw [card_singleton]
      omega)
    (fun y ↦ by
      rw [filter_map, card_map]
      convert card_filter_starSites_le (Λ := Λ) univ (A := fun v ↦ {conditionVertex Λ v})
        (N := 3 * d + 4) (fun v ↦ by
          simpa only [mem_singleton] using card_filter_conditionVertex_le hvert v) y
      exact Iff.rfl)
    hPPc hPPT hPPu (hZ h.le_electric)
    (by
      rw [Fintype.card_sum, Fintype.card_sum]
      push_cast
      linarith)
    (by
      rw [Fintype.card_sum, Fintype.card_sum]
      push_cast
      linarith)
    hy1 (hPPJ y hyP) hyE (by rw [zero_mul]) hβ₀ hG
    (fun k ↦ hPPJ _ (hψ.physical k)) hcomp hε hε1
  have hlevel' : ∀ e, ∀ x ∈ s e, ∀ y, fieldEnergy a a₀ ev e x = fieldEnergy a a₀ ev e y →
      y ∈ s e := fun e x hx y hxy ↦ hlevel e x hx y hxy.ge
  have hPσ' : ∀ v, compressMatrix (boxConfig s) (PF v) * σ = σ := fun v ↦
    hPσ (.inl v) (mem_map.2 ⟨v, mem_univ v, rfl⟩)
  obtain ⟨s₀, ρ, hρ, hρ1, hρn, hρU, hρO⟩ := exists_fermionicNetwork_of_encoded hw hsec
    (u := fieldEnergy a a₀ ev) (fun y l b' ↦ by rw [fieldEnergy_eq, fieldEnergy_eq])
    (fun f l ↦ by
      rw [fieldEnergy_eq, fieldEnergy_eq, hb.ev_vacuum, mul_zero]
      exact mul_nonneg ha₀.le (hb.ev_nonneg hc _)) (PP := withRange Λ w (o, μ₀) PF)
    rfl hPPs hPPc hPPu hlevel hσ hσ1 hQ
    hPσ' (hS.gauss hlevel' hPσ') hnet hε.le hO
  refine hasFermionicApproximation_of hρ hρ1 (fun U hU' ↦ ?_) hρn hbond hρO
  obtain ⟨U', h1, h2, h3⟩ := hS.symmetry U hU'
  refine hρU U U' h1 h2 (h3 hlevel' hPσ')
    fun x y e hxy ↦ physicalSymmetries_conserve_electric hb hT hF.unitary (a := a) (a₀ := a₀) hU' e
      fun h4 ↦ hxy ?_
  rw [fieldEnergy_eq, fieldEnergy_eq]
  exact h4

end Main

end YangMills

end LGT

end
