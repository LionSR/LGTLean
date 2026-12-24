/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CyclicCover
import LGTLean.Net.TensorNetwork.CyclicProduct
import LGTLean.Realization.FermionRing
import LGTLean.States.PEPS.Fermionic.Transfer

/-!
# Gauged fermionic projected entangled pair states repeated along a ring, and their row operator

Let `T_j`, for `j` modulo `N`, be fermionic projected entangled pair states on one lattice `Γ` with
the same representations, and let `C` be the set of links of `Γ` that cross a cut. They are joined
to one state on the cyclic cover of `Γ` (`LGT.Lattice.cyclicCover`), with the vertex operators and
the link operators of `T_j` in the layer `j` (`LGT.FermionicPEPS.unroll`). For `T_j = T` this is the
state on the torus invariant under translations by one layer; for `Γ` a row of the square lattice,
or several rows, it is the state on a torus or, with a product operator on the links of one seam, on
a finite cylinder of any width.

**The row operator** of a gauge field `𝒢` on the links of `Γ` is a linear map on the operators of
the modes of *one* row (`LGT.FermionicPEPS.rowTransfer`),

`𝒯(𝒢) Y = Σ_k ntr(X(𝒢) p_k(𝒢) Y) q_k(𝒢)`,

with `X(𝒢) = ∏_x O_x A(x) Ω(x) A(x)† ∏_{e ∉ C} 𝒰†ω†ω𝒰(e)` the vertices and the links inside of the
row, and `∏_{e ∈ C} 𝒰†ω†ω𝒰(e) = Σ_k q_k p_k` the links entering the row, decomposed into operators
`q_k` of the modes at their sources and `p_k` of those at their targets. The norm in the gauge field
`𝒢` is, up to the dimension of the Fock space, a supertrace of the product of the row operators
(`LGT.FermionicPEPS.fockInner_unroll`):

`⟨ψ(𝒢)| ∏ O |ψ(𝒢)⟩ = dim · Tr(Π 𝒯_0(𝒢_0) 𝒯_1(𝒢_1) ⋯ 𝒯_{N-1}(𝒢_{N-1}))`,

with `𝒢_j` the gauge field of the layer `j`, and `Π` the conjugation by the fermionic parity of the
row. In equal gauge fields the row operators are powers of one operator.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, `transfer` and
`contract-transfer`, lines 1210–1290. There the transfer matrix is written for the state with the
virtual modes projected onto their vacuum, after the integration over the gauge field, on the
gauge-invariant operators of a cylinder.

## Main definitions

* `LGT.FermionicPEPS.unroll`, `LGT.FermionicPEPS.rowTransfer`.

## Main results

* `LGT.FermionicPEPS.fockInner_unroll`.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

open scoped FermionFock

/-! ### Embeddings of the modes of a lattice -/

section ModeEmbedding

variable {V V' E E' : Type*} {n : V' → Type*} {r s : E' → Type*}

/-- The embedding of the modes given by maps of the vertices, of the sources and of the targets of
the links. -/
def modeEmb (v : V ↪ V') (a b : E ↪ E') :
    Mode (fun x ↦ n (v x)) (fun e ↦ r (a e)) (fun e ↦ s (b e)) ↪ Mode n r s :=
  .sumMap (.sigmaMap v fun _ ↦ .refl _)
    (.sumMap (.sigmaMap a fun _ ↦ .refl _) (.sigmaMap b fun _ ↦ .refl _))

@[simp]
theorem modeEmb_inl (v : V ↪ V') (a b : E ↪ E') (x : V) (i : n (v x)) :
    modeEmb (n := n) (r := r) (s := s) v a b (.inl ⟨x, i⟩) = .inl ⟨v x, i⟩ :=
  rfl

@[simp]
theorem modeEmb_inr_inl (v : V ↪ V') (a b : E ↪ E') (e : E) (i : r (a e)) :
    modeEmb (n := n) (r := r) (s := s) v a b (.inr (.inl ⟨e, i⟩)) = .inr (.inl ⟨a e, i⟩) :=
  rfl

@[simp]
theorem modeEmb_inr_inr (v : V ↪ V') (a b : E ↪ E') (e : E) (i : s (b e)) :
    modeEmb (n := n) (r := r) (s := s) v a b (.inr (.inr ⟨e, i⟩)) = .inr (.inr ⟨b e, i⟩) :=
  rfl

private theorem blockDiagonal'_comp {o o' : Type*} [DecidableEq o] [DecidableEq o'] {m : o' → Type*}
    (f : o ↪ o') (B : ∀ x, Matrix (m x) (m x) ℂ) (x y : o) (i : m (f x)) (j : m (f y)) :
    blockDiagonal' B ⟨f x, i⟩ ⟨f y, j⟩ =
      blockDiagonal' (m' := fun x ↦ m (f x)) (n' := fun x ↦ m (f x)) (fun x ↦ B (f x))
        ⟨x, i⟩ ⟨y, j⟩ := by
  by_cases h : x = y
  · subst h
    rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ (f.injective.ne h)]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype V'] [DecidableEq V']
  [Fintype E'] [DecidableEq E'] [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)]
  [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)]

/-- **The embedding of a transformation of the modes**: the transformation by matrices that are
trivial at the vertices and link ends outside of the image. -/
theorem embedModes_modeAct (v : V ↪ V') (a b : E ↪ E') (M : LocalMatrix n r s)
    (h1 : ∀ x ∉ Set.range v, M.1 x = 1) (h2 : ∀ e ∉ Set.range a, M.2.1 e = 1)
    (h3 : ∀ e ∉ Set.range b, M.2.2 e = 1) :
    embedModes (modeEmb v a b) (modeAct (fun x ↦ M.1 (v x), fun e ↦ M.2.1 (a e),
      fun e ↦ M.2.2 (b e))) = modeAct M := by
  refine embedModes_secondQ _ ?_ (isOneOn_localMatrix (fun x i hi ↦ h1 x ?_) (fun e i hi ↦ h2 e ?_)
    fun e i hi ↦ h3 e ?_)
  · rintro (⟨x, i⟩ | ⟨e, i⟩ | ⟨e, i⟩) (⟨y, j⟩ | ⟨y, j⟩ | ⟨y, j⟩)
    · exact blockDiagonal'_comp v M.1 x y i j
    · rfl
    · rfl
    · rfl
    · exact blockDiagonal'_comp a M.2.1 e y i j
    · rfl
    · rfl
    · rfl
    · exact blockDiagonal'_comp b M.2.2 e y i j
  · rintro ⟨x, rfl⟩
    exact hi ⟨.inl ⟨x, i⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact hi ⟨.inr (.inl ⟨x, i⟩), rfl⟩
  · rintro ⟨x, rfl⟩
    exact hi ⟨.inr (.inr ⟨x, i⟩), rfl⟩

end ModeEmbedding

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  {n : X → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {Γ : Lattice X E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  (C : Set E) [DecidablePred (· ∈ C)] {N : ℕ}

/-! ### The layers and the rows of the cyclic cover -/

/-- The elements `(y, j)` of the layer `j`. -/
def layerEmb (Y : Type*) (j : ZMod N) : Y ↪ Y × ZMod N :=
  ⟨fun y ↦ (y, j), fun _ _ h ↦ congrArg Prod.fst h⟩

/-- The links with their source in the layer `j`: a link of the cut that starts there belongs to the
next layer. -/
def sourceEmb (j : ZMod N) : E ↪ E × ZMod N :=
  ⟨fun e ↦ (e, if e ∈ C then j + 1 else j), fun _ _ h ↦ congrArg Prod.fst h⟩

/-- **The modes of the links of the layer `j`** and the physical modes of its vertices. -/
def layerModes (j : ZMod N) : Mode n r s ↪
    Mode (fun x : X × ZMod N ↦ n x.1) (fun e : E × ZMod N ↦ r e.1) (fun e : E × ZMod N ↦ s e.1) :=
  modeEmb (n := fun x : X × ZMod N ↦ n x.1) (r := fun e : E × ZMod N ↦ r e.1)
    (s := fun e : E × ZMod N ↦ s e.1) (layerEmb X j) (layerEmb E j) (layerEmb E j)

/-- **The modes of the vertices of the layer `j`**: the physical modes and the link ends there. -/
def rowModes (j : ZMod N) : Mode n r s ↪
    Mode (fun x : X × ZMod N ↦ n x.1) (fun e : E × ZMod N ↦ r e.1) (fun e : E × ZMod N ↦ s e.1) :=
  modeEmb (n := fun x : X × ZMod N ↦ n x.1) (r := fun e : E × ZMod N ↦ r e.1)
    (s := fun e : E × ZMod N ↦ s e.1) (layerEmb X j) (sourceEmb C j) (layerEmb E j)

/-- The modes at the sources of the links of the cut. -/
def cutSource : Set (Mode n r s) :=
  {i | ∃ e ∈ C, ∃ k : r e, i = .inr (.inl ⟨e, k⟩)}

/-- The modes at the targets of the links of the cut. -/
def cutTarget : Set (Mode n r s) :=
  {i | ∃ e ∈ C, ∃ k : s e, i = .inr (.inr ⟨e, k⟩)}

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [∀ x, Fintype (n x)]
  [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
  [∀ e, DecidableEq (s e)] [DecidablePred (· ∈ C)] in
theorem disjoint_cutSource_cutTarget :
    Disjoint (cutSource (n := n) (r := r) (s := s) C) (cutTarget C) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, -, k, rfl⟩ ⟨e', -, k', h⟩
  simp at h

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [∀ x, Fintype (n x)]
  [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
  [∀ e, DecidableEq (s e)] [DecidablePred (· ∈ C)] in
theorem linkModes_subset {e : E} (he : e ∈ C) :
    linkModes (n := n) (r := r) (s := s) e ⊆ cutSource C ∪ cutTarget C := by
  rintro (i | ⟨e', i⟩ | ⟨e', i⟩) h
  · simp [linkModes, modeLink] at h
  · obtain rfl : e' = e := Option.some_injective _ h
    exact .inl ⟨e', he, i, rfl⟩
  · obtain rfl : e' = e := Option.some_injective _ h
    exact .inr ⟨e', he, i, rfl⟩

section Images

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [∀ x, Fintype (n x)]
  [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
  [∀ e, DecidableEq (s e)]

/-- The modes at the vertex `(x, j)`. -/
theorem image_rowModes_vertexModes (Γ : Lattice X E) (x : X) (j : ZMod N) :
    rowModes (n := n) (r := r) (s := s) C j '' vertexModes Γ x =
      vertexModes (Γ.cyclicCover C N) (x, j) := by
  ext i
  constructor
  · rintro ⟨i | ⟨e, i⟩ | ⟨e, i⟩, h, rfl⟩
    · exact Prod.ext h rfl
    · refine Prod.ext h ?_
      change (if e ∈ C then (if e ∈ C then j + 1 else j) - 1 else (if e ∈ C then j + 1 else j)) = j
      split_ifs <;> simp
    · exact Prod.ext h rfl
  · obtain ⟨⟨y, k⟩, i⟩ | ⟨⟨e, k⟩, i⟩ | ⟨⟨e, k⟩, i⟩ := i
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (show (y, k) = (x, j) from h)
      exact ⟨.inl ⟨y, i⟩, rfl, rfl⟩
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp
        (show (Γ.src e, if e ∈ C then k - 1 else k) = (x, j) from h)
      refine ⟨.inr (.inl ⟨e, i⟩), h1, ?_⟩
      have hk : (if e ∈ C then j + 1 else j) = k := by
        simp only at h2
        rw [← h2]
        split_ifs <;> simp
      subst hk
      rfl
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (show (Γ.dst e, k) = (x, j) from h)
      obtain rfl : k = j := h2
      exact ⟨.inr (.inr ⟨e, i⟩), h1, rfl⟩

omit [DecidablePred (· ∈ C)] in
/-- The modes of the link `(e, j)`. -/
theorem image_layerModes_linkModes (e : E) (j : ZMod N) :
    layerModes (n := n) (r := r) (s := s) j '' linkModes e = linkModes (e, j) := by
  ext i
  constructor
  · rintro ⟨i | ⟨e', i⟩ | ⟨e', i⟩, h, rfl⟩
    · simp [linkModes, modeLink] at h
    · obtain rfl : e' = e := Option.some_injective _ h
      rfl
    · obtain rfl : e' = e := Option.some_injective _ h
      rfl
  · obtain i | ⟨⟨e', k⟩, i⟩ | ⟨⟨e', k⟩, i⟩ := i
    · intro h
      simp [linkModes, modeLink] at h
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some_injective _ h : (e', k) = (e, j))
      exact ⟨.inr (.inl ⟨e', i⟩), rfl, rfl⟩
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some_injective _ h : (e', k) = (e, j))
      exact ⟨.inr (.inr ⟨e', i⟩), rfl, rfl⟩

/-- On the modes of a link outside the cut the two embeddings agree. -/
theorem rowModes_eq_layerModes {e : E} (he : e ∉ C) (j : ZMod N) :
    ∀ i ∈ linkModes (n := n) (r := r) (s := s) e, rowModes C j i = layerModes j i := by
  rintro (i | ⟨e', i⟩ | ⟨e', i⟩) h
  · rfl
  · obtain rfl : e' = e := Option.some_injective _ h
    have hj : (if e' ∈ C then j + 1 else j) = j := ite_eq_right he
    change (Sum.inr (Sum.inl ⟨(e', if e' ∈ C then j + 1 else j), i⟩) :
      Mode (fun x : X × ZMod N ↦ n x.1) (fun e : E × ZMod N ↦ r e.1)
        (fun e : E × ZMod N ↦ s e.1)) = Sum.inr (Sum.inl ⟨(e', j), i⟩)
    rw [hj]
  · rfl

end Images

/-! ### The transformations of the modes -/

private theorem mulSingle_layerEmb {Y : Type*} [DecidableEq Y] {M : Y → Type*} [∀ y, One (M y)]
    (y y' : Y) (A : M y) (j : ZMod N) :
    Pi.mulSingle (M := fun z : Y × ZMod N ↦ M z.1) (y, j) A (y', j) = Pi.mulSingle y A y' := by
  by_cases h : y' = y
  · subst h
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne fun h' ↦ h (congrArg Prod.fst h')]

private theorem mulSingle_of_notMem_range {Y : Type*} [DecidableEq Y] {M : Y → Type*}
    [∀ y, One (M y)] (y : Y) (A : M y) (j : ZMod N) {z : Y × ZMod N}
    (hz : z ∉ Set.range (layerEmb Y j)) :
    Pi.mulSingle (M := fun z : Y × ZMod N ↦ M z.1) (y, j) A z = 1 :=
  Pi.mulSingle_eq_of_ne (M := fun z : Y × ZMod N ↦ M z.1) (fun h ↦ hz ⟨y, h.symm⟩) A

/-- The gauge transformation of a vertex of a layer. -/
theorem embedModes_virtualGauge (Γ : Lattice X E) (Dm : ∀ x, G →* Matrix (n x) (n x) ℂ)
    (Dout : ∀ e, G →* Matrix (r e) (r e) ℂ) (Din : ∀ e, G →* Matrix (s e) (s e) ℂ) [NeZero N]
    (x : X) (j : ZMod N) (g : G) :
    embedModes (rowModes C j) (virtualGauge Γ Dm Dout Din x g) =
      virtualGauge (Γ.cyclicCover C N) (fun x : X × ZMod N ↦ Dm x.1)
        (fun e : E × ZMod N ↦ Dout e.1) (fun e : E × ZMod N ↦ Din e.1) (x, j) g := by
  have hsrc : ∀ e, (Γ.cyclicCover C N).src (e, if e ∈ C then j + 1 else j) = (Γ.src e, j) :=
    fun e ↦ by by_cases h : e ∈ C <;> simp [Lattice.cyclicCover, h]
  refine Eq.trans (congrArg (fun M ↦ embedModes (rowModes C j) (modeAct M)) ?_)
    (embedModes_modeAct (n := fun x : X × ZMod N ↦ n x.1) (r := fun e : E × ZMod N ↦ r e.1)
      (s := fun e : E × ZMod N ↦ s e.1) (layerEmb X j) (sourceEmb C j) (layerEmb E j) _ ?_ ?_ ?_)
  · refine Prod.ext (funext fun y ↦ ?_) (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
    · exact (mulSingle_layerEmb (M := fun x ↦ Matrix (n x) (n x) ℂ) x y (Dm x g) j).symm
    · change (if Γ.src e = x then Dout e g else 1) =
        if (Γ.cyclicCover C N).src (e, if e ∈ C then j + 1 else j) = (x, j) then Dout e g else 1
      rw [hsrc]
      by_cases h : Γ.src e = x <;> simp [h]
    · change (if Γ.dst e = x then Din e g else 1) =
        if (Γ.dst e, j) = (x, j) then Din e g else 1
      by_cases h : Γ.dst e = x <;> simp [h]
  · exact fun y hy ↦ mulSingle_of_notMem_range (M := fun x ↦ Matrix (n x) (n x) ℂ) x (Dm x g) j hy
  · rintro ⟨e, k⟩ he
    refine ite_eq_right fun h ↦ he ⟨e, ?_⟩
    have h2 : (if e ∈ C then k - 1 else k) = j := congrArg Prod.snd h
    refine Prod.ext rfl ?_
    change (if e ∈ C then j + 1 else j) = k
    rw [← h2]
    split_ifs <;> simp
  · rintro ⟨e, k⟩ he
    exact ite_eq_right fun h : (Γ.dst e, k) = (x, j) ↦
      he ⟨e, Prod.ext rfl (congrArg Prod.snd h).symm⟩

/-- The transformations at the two ends of the link `(e, j)`. -/
theorem embedModes_layerModes_mulSingle [NeZero N] (e : E) (j : ZMod N)
    (A : Matrix (r e) (r e) ℂ) (B : Matrix (s e) (s e) ℂ) :
    embedModes (layerModes (n := n) j) (modeAct (1, Pi.mulSingle e A, Pi.mulSingle e B)) =
      modeAct (n := fun x : X × ZMod N ↦ n x.1) (r := fun e : E × ZMod N ↦ r e.1)
        (s := fun e : E × ZMod N ↦ s e.1) (1, Pi.mulSingle (e, j) A, Pi.mulSingle (e, j) B) := by
  refine Eq.trans (congrArg (fun M ↦ embedModes (layerModes j) (modeAct M)) ?_)
    (embedModes_modeAct (n := fun x : X × ZMod N ↦ n x.1) (r := fun e : E × ZMod N ↦ r e.1)
      (s := fun e : E × ZMod N ↦ s e.1) (layerEmb X j) (layerEmb E j) (layerEmb E j) _
        (fun _ _ ↦ rfl) ?_ ?_)
  · refine Prod.ext rfl (Prod.ext (funext fun e' ↦ ?_) (funext fun e' ↦ ?_))
    · exact (mulSingle_layerEmb (M := fun e ↦ Matrix (r e) (r e) ℂ) e e' A j).symm
    · exact (mulSingle_layerEmb (M := fun e ↦ Matrix (s e) (s e) ℂ) e e' B j).symm
  · exact fun e' he ↦ mulSingle_of_notMem_range (M := fun e ↦ Matrix (r e) (r e) ℂ) e A j he
  · exact fun e' he ↦ mulSingle_of_notMem_range (M := fun e ↦ Matrix (s e) (s e) ℂ) e B j he

variable (Dout Din) in
theorem embedModes_linkAct [NeZero N] (e : E) (j : ZMod N) (g : G) :
    embedModes (layerModes (n := n) j) (linkAct Dout Din e g) =
      linkAct (n := fun x : X × ZMod N ↦ n x.1) (fun e : E × ZMod N ↦ Dout e.1)
        (fun e : E × ZMod N ↦ Din e.1) (e, j) g :=
  embedModes_layerModes_mulSingle e j _ _

variable (Dout) in
theorem embedModes_gaugingOp [NeZero N] (e : E) (j : ZMod N) (g : G) :
    embedModes (layerModes (n := n) (s := s) j) (gaugingOp Dout e g) =
      gaugingOp (n := fun x : X × ZMod N ↦ n x.1) (s := fun e : E × ZMod N ↦ s e.1)
        (fun e : E × ZMod N ↦ Dout e.1) (e, j) g := by
  have h := embedModes_layerModes_mulSingle (n := n) (s := s) e j (Dout e g⁻¹) 1
  rwa [Pi.mulSingle_one, Pi.mulSingle_one] at h

/-! ### The state on the cyclic cover -/

/-- **The state joined from the states `T_j` of the layers**: the vertex operators and the link
operators of `T_j` in the layer `j` of the cyclic cover. For `T_j = T` it is invariant under the
translations by a layer. -/
def unroll [NeZero N] (T : ZMod N → FermionicPEPS Γ Dm Dout Din) :
    FermionicPEPS (Γ.cyclicCover C N) (fun x : X × ZMod N ↦ Dm x.1)
      (fun e : E × ZMod N ↦ Dout e.1) (fun e : E × ZMod N ↦ Din e.1) where
  A x := embedModes (rowModes C x.2) ((T x.2).A x.1)
  A_mem x := by
    rw [← image_rowModes_vertexModes]
    exact embedModes_mem_evenModeAlgebra _ ((T x.2).A_mem x.1)
  A_invariant x g := by
    rw [← embedModes_virtualGauge]
    exact ((T x.2).A_invariant x.1 g).map (embedModes (rowModes C x.2))
  ω e := embedModes (layerModes e.2) ((T e.2).ω e.1)
  ω_mem e := by
    rw [← image_layerModes_linkModes]
    exact embedModes_mem_evenModeAlgebra _ ((T e.2).ω_mem e.1)
  ω_mul_linkAct e g := by
    rw [← embedModes_linkAct, ← map_mul, (T e.2).ω_mul_linkAct]

variable {C} [NeZero N] (T : ZMod N → FermionicPEPS Γ Dm Dout Din)

/-- The operator of a vertex in the layer `j`. -/
theorem vertexWeight_unroll (x : X) (j : ZMod N) (O : Module.End ℂ (Fock (Mode n r s))) :
    (unroll C T).vertexWeight (x, j) (embedModes (rowModes C j) O) =
      embedModes (rowModes C j) ((T j).vertexWeight x O) := by
  rw [vertexWeight, vertexWeight, map_mul, map_mul, map_mul, embedModes_star, embedModes_emptyProj,
    image_rowModes_vertexModes]
  rfl

/-- The operator of a link of the layer `j`. -/
theorem linkWeight_unroll (e : E) (j : ZMod N) (g : G) :
    (unroll C T).linkWeight (e, j) g = embedModes (layerModes j) ((T j).linkWeight e g) := by
  rw [linkWeight, linkWeight, map_mul, embedModes_star, map_mul, embedModes_gaugingOp]
  rfl

/-- The embedding of the observables of a vertex. -/
def unrollObservable (O : ZMod N → ∀ x, vertexAlgebra n r s x) (x : X × ZMod N) :
    vertexAlgebra (fun x : X × ZMod N ↦ n x.1) (fun e : E × ZMod N ↦ r e.1)
      (fun e : E × ZMod N ↦ s e.1) x :=
  ⟨embedModes (rowModes C x.2) (O x.2 x.1), by
    refine evenModeAlgebra_mono ?_ (embedModes_mem_evenModeAlgebra _ (O x.2 x.1).property)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩⟩

/-! ### The row operator -/

variable (T₀ : FermionicPEPS Γ Dm Dout Din) (O : ∀ x, vertexAlgebra n r s x)

theorem commute_vertexWeight (x y : X) :
    Commute (T₀.vertexWeight x (O x)) (T₀.vertexWeight y (O y)) := by
  by_cases h : x = y
  · subst h
    exact .refl _
  · exact commute_of_mem_vertexModes h (T₀.vertexWeight_mem (O x).property)
      (T₀.vertexWeight_mem (O y).property)

theorem commute_linkWeight (g : E → G) (e e' : E) :
    Commute (T₀.linkWeight e (g e)) (T₀.linkWeight e' (g e')) := by
  by_cases h : e = e'
  · subst h
    exact .refl _
  · exact commute_of_mem_linkModes h (T₀.linkWeight_mem e _) (T₀.linkWeight_mem e' _)

variable (C) in
/-- **The operators inside of a row**: the vertices, with observables, and the links outside the
cut. -/
def rowCell (g : E → G) : Module.End ℂ (Fock (Mode n r s)) :=
  Finset.univ.noncommProd (fun x ↦ T₀.vertexWeight x (O x))
      (fun x _ y _ _ ↦ T₀.commute_vertexWeight O x y) *
    (Finset.univ.filter (· ∉ C)).noncommProd (fun e ↦ T₀.linkWeight e (g e))
      (fun e _ e' _ _ ↦ T₀.commute_linkWeight g e e')

variable (C) in
/-- **The links of the cut**, which enter the row. -/
def rowBond (g : E → G) : Module.End ℂ (Fock (Mode n r s)) :=
  (Finset.univ.filter (· ∈ C)).noncommProd (fun e ↦ T₀.linkWeight e (g e))
    (fun e _ e' _ _ ↦ T₀.commute_linkWeight g e e')

variable (C) in
/-- **The row operator** in the gauge field `𝒢` of the row, on the operators of the modes of one
row: `𝒯(𝒢) Y = Σ_k ntr(X(𝒢) p_k(𝒢) Y) q_k(𝒢)`, with `X` the operators inside of the row and
`Σ_k q_k p_k` the links entering the row. Source: arXiv:1607.08115, `transfer`, lines 1210–1260,
before the integration over the gauge field. -/
def rowTransfer (g : E → G) : Module.End ℂ (Module.End ℂ (Fock (Mode n r s))) :=
  cellTransfer (cutSource C) (T₀.rowBond C g) (T₀.rowCell C O g)

theorem rowCell_mem (g : E → G) : T₀.rowCell C O g ∈ evenModeAlgebra Set.univ :=
  mul_mem (Submonoid.noncommProd_mem (evenModeAlgebra _).toSubmonoid _ _ _ fun x _ ↦
      evenModeAlgebra_mono (Set.subset_univ _) (T₀.vertexWeight_mem (O x).property))
    (Submonoid.noncommProd_mem (evenModeAlgebra _).toSubmonoid _ _ _ fun e _ ↦
      evenModeAlgebra_mono (Set.subset_univ _) (T₀.linkWeight_mem e _))

theorem rowBond_mem (g : E → G) : T₀.rowBond C g ∈ evenModeAlgebra (cutSource C ∪ cutTarget C) :=
  Submonoid.noncommProd_mem (evenModeAlgebra _).toSubmonoid _ _ _ fun e he ↦
    evenModeAlgebra_mono (linkModes_subset C (Finset.mem_filter.mp he).2) (T₀.linkWeight_mem e _)

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [∀ x, Fintype (n x)]
  [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
  [∀ e, DecidableEq (s e)] [NeZero N] in
/-- The rows of the cyclic cover are disjoint. -/
theorem disjoint_range_rowModes (Γ : Lattice X E) {i j : ZMod N} (h : i ≠ j) :
    Disjoint (Set.range (rowModes (n := n) (r := r) (s := s) C i)) (Set.range (rowModes C j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have key : ∀ (k : ZMod N) (a : Mode n r s), ∃ x, modeVertex (Γ.cyclicCover C N)
      (rowModes C k a) = (x, k) := fun k a ↦ ⟨modeVertex Γ a, by
    have : rowModes C k a ∈ rowModes C k '' vertexModes Γ (modeVertex Γ a) := ⟨a, rfl, rfl⟩
    rw [image_rowModes_vertexModes] at this
    exact this⟩
  obtain ⟨x, hx⟩ := key i a
  obtain ⟨y, hy⟩ := key j b
  rw [hb, hx] at hy
  exact h (congrArg Prod.snd hy)

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [∀ x, Fintype (n x)]
  [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
  [∀ e, DecidableEq (s e)] [NeZero N] in
/-- The layers of the cyclic cover are disjoint. -/
theorem disjoint_range_layerModes {i j : ZMod N} (h : i ≠ j) :
    Disjoint (Set.range (layerModes (n := n) (r := r) (s := s) i)) (Set.range (layerModes j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  let f : Mode (fun x : X × ZMod N ↦ n x.1) (fun e : E × ZMod N ↦ r e.1)
      (fun e : E × ZMod N ↦ s e.1) → ZMod N :=
    Sum.elim (fun i ↦ i.1.2) (Sum.elim (fun i ↦ i.1.2) fun i ↦ i.1.2)
  have hf : ∀ (k : ZMod N) (a : Mode n r s), f (layerModes k a) = k := by
    rintro k (a | a | a) <;> rfl
  exact h (by rw [← hf i a, ← hb, hf])

private theorem card_sigma_layers {Y : Type*} [Fintype Y] (m : Y → Type*) [∀ y, Fintype (m y)] :
    Fintype.card (Σ y : Y × ZMod N, m y.1) = N * Fintype.card (Σ y, m y) := by
  rw [Fintype.card_sigma, Fintype.card_sigma, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change ∑ _ : ZMod N, Fintype.card (m y) = _
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- The vertices and the links of the cyclic cover, collected row by row. -/
private theorem prod_unroll (O : ZMod N → ∀ x, vertexAlgebra n r s x) (g : E × ZMod N → G) :
    Finset.univ.noncommProd (fun x ↦ (unroll C T).vertexWeight x (unrollObservable (C := C) O x))
          (fun x _ y _ _ ↦ (unroll C T).commute_vertexWeight _ x y) *
        Finset.univ.noncommProd (fun e ↦ (unroll C T).linkWeight e (g e))
          (fun e _ e' _ _ ↦ (unroll C T).commute_linkWeight g e e') =
      ((List.range N).map fun j : ℕ ↦ embedModes (rowModes C (j : ZMod N))
          ((T j).rowCell C (O j) fun e ↦ g (e, j))).prod *
        ((List.range N).map fun j : ℕ ↦ embedModes (layerModes (j : ZMod N))
          ((T j).rowBond C fun e ↦ g (e, j))).prod := by
  have hcast : ∀ i j : ℕ, i < j → j < N → (i : ZMod N) ≠ j := fun i j hij hj h' ↦ by
    have := (ZMod.natCast_eq_natCast_iff' i j N).mp h'
    rw [Nat.mod_eq_of_lt (hij.trans hj), Nat.mod_eq_of_lt hj] at this
    omega
  let V₀ : ℕ → Module.End ℂ (Fock (Mode n r s)) := fun j ↦
    Finset.univ.noncommProd (fun x ↦ (T j).vertexWeight x (O j x))
      (fun x _ y _ _ ↦ (T j).commute_vertexWeight (O j) x y)
  let H₀ : ℕ → Module.End ℂ (Fock (Mode n r s)) := fun j ↦
    (Finset.univ.filter (· ∉ C)).noncommProd (fun e ↦ (T j).linkWeight e (g (e, j)))
      (fun e _ e' _ _ ↦ (T j).commute_linkWeight (fun e ↦ g (e, j)) e e')
  have hV₀ : ∀ j, V₀ j ∈ evenModeAlgebra Set.univ := fun j ↦
    Submonoid.noncommProd_mem (evenModeAlgebra _).toSubmonoid _ _ _ fun x _ ↦
      evenModeAlgebra_mono (Set.subset_univ _) ((T j).vertexWeight_mem (O j x).property)
  have hH₀ : ∀ j, H₀ j ∈ evenModeAlgebra {i | ∃ e ∉ C, i ∈ linkModes e} := fun j ↦
    Submonoid.noncommProd_mem (evenModeAlgebra _).toSubmonoid _ _ _ fun e he ↦
      evenModeAlgebra_mono (T := {i | ∃ e ∉ C, i ∈ linkModes e})
        (fun i hi ↦ ⟨e, (Finset.mem_filter.mp he).2, hi⟩) ((T j).linkWeight_mem e _)
  have hH : ∀ j : ℕ, embedModes (rowModes C (j : ZMod N)) (H₀ j) =
      embedModes (layerModes (j : ZMod N)) (H₀ j) := fun j ↦
    embedModes_congr (S := {i | ∃ e ∉ C, i ∈ linkModes e}) (fun i ⟨e, he, hi⟩ ↦
        rowModes_eq_layerModes C he _ i hi)
      (mem_evenModeAlgebra_iff.mp (hH₀ j)).1
  have hH₁ : ∀ j, H₀ j ∈ evenModeAlgebra Set.univ := fun j ↦
    evenModeAlgebra_mono (Set.subset_univ _) (hH₀ j)
  have hB₁ : ∀ j : ℕ, (T j).rowBond C (fun e ↦ g (e, j)) ∈ evenModeAlgebra Set.univ := fun j ↦
    evenModeAlgebra_mono (Set.subset_univ _) ((T j).rowBond_mem _)
  -- the vertices
  have h1 : Finset.univ.noncommProd
      (fun x ↦ (unroll C T).vertexWeight x (unrollObservable (C := C) O x))
        (fun x _ y _ _ ↦ (unroll C T).commute_vertexWeight _ x y) =
      ((List.range N).map fun j : ℕ ↦ embedModes (rowModes C (j : ZMod N)) (V₀ j)).prod := by
    refine (noncommProd_layers _ ((unroll C T).commute_vertexWeight _)).trans
      (congrArg List.prod (List.map_congr_left fun j _ ↦ ?_))
    refine Eq.trans ?_ (Finset.map_noncommProd _ _ _ (embedModes (rowModes C (j : ZMod N)))).symm
    exact Finset.noncommProd_congr rfl (fun x _ ↦ vertexWeight_unroll T x j _) _
  -- the links
  have h2 : Finset.univ.noncommProd (fun e ↦ (unroll C T).linkWeight e (g e))
        (fun e _ e' _ _ ↦ (unroll C T).commute_linkWeight g e e') =
      ((List.range N).map fun j : ℕ ↦ embedModes (layerModes (j : ZMod N)) (H₀ j) *
        embedModes (layerModes (j : ZMod N)) ((T j).rowBond C fun e ↦ g (e, j))).prod := by
    refine (noncommProd_layers _ ((unroll C T).commute_linkWeight g)).trans
      (congrArg List.prod (List.map_congr_left fun j _ ↦ ?_))
    have h3 : H₀ j * (T j).rowBond C (fun e ↦ g (e, j)) =
        Finset.univ.noncommProd (fun e ↦ (T j).linkWeight e (g (e, j)))
          (fun e _ e' _ _ ↦ (T j).commute_linkWeight (fun e ↦ g (e, j)) e e') := by
      refine Eq.trans ?_ (noncommProd_filter_mul_filter (· ∈ C) _
        ((T j).commute_linkWeight fun e ↦ g (e, j)))
      exact (Finset.noncommProd_commute _ _ _ _ fun e _ ↦
        (Finset.noncommProd_commute _ _ _ _ fun e' _ ↦
          (T j).commute_linkWeight (fun e ↦ g (e, j)) e e').symm).eq
    rw [← map_mul, h3]
    refine Eq.trans ?_ (Finset.map_noncommProd _ _ _ (embedModes (layerModes (j : ZMod N)))).symm
    exact Finset.noncommProd_congr rfl (fun e _ ↦ linkWeight_unroll T e j _) _
  have h4 : ∀ j : ℕ, embedModes (rowModes C (j : ZMod N)) ((T j).rowCell C (O j) fun e ↦ g (e, j)) =
      embedModes (rowModes C (j : ZMod N)) (V₀ j) * embedModes (layerModes (j : ZMod N)) (H₀ j) :=
    fun j ↦ by rw [← hH, ← map_mul]; rfl
  have hmem : ∀ (f : Mode n r s ↪ Mode (fun x : X × ZMod N ↦ n x.1) (fun e : E × ZMod N ↦ r e.1)
      (fun e : E × ZMod N ↦ s e.1)) {Z : Module.End ℂ (Fock (Mode n r s))},
      Z ∈ evenModeAlgebra Set.univ → embedModes f Z ∈ evenModeAlgebra (Set.range f) :=
    fun f Z hZ ↦ Set.image_univ (f := f) ▸ embedModes_mem_evenModeAlgebra f hZ
  simp only [h4]
  rw [h1, h2, list_range_prod_mul _ _ N fun i j hij hj ↦ ?_,
    list_range_prod_mul _ _ N fun i j hij hj ↦ ?_, mul_assoc]
  · rw [← hH]
    exact commute_of_mem_evenModeAlgebra (disjoint_range_rowModes Γ (hcast i j hij hj))
      (hmem _ (hH₁ i)) (mem_evenModeAlgebra_iff.mp (hmem _ (hV₀ j))).1
  · exact commute_of_mem_evenModeAlgebra (disjoint_range_layerModes (hcast i j hij hj))
      (hmem _ (hB₁ i)) (mem_evenModeAlgebra_iff.mp (hmem _ (hH₁ j))).1

/-- **The norm as a supertrace of a product of row operators.** For the state joined from the states
`T_j` of `N` layers, with even observables of the vertices,

`⟨ψ(𝒢)| ∏ O |ψ(𝒢)⟩ = dim · Tr(Π 𝒯_0(𝒢_0) 𝒯_1(𝒢_1) ⋯ 𝒯_{N-1}(𝒢_{N-1}))`,

with `dim` the dimension of the Fock space of the cyclic cover and `Π` the conjugation by the parity
of the modes of one row. Source: arXiv:1607.08115, `contract-transfer`, lines 1260–1275, where the
rows of a cylinder are contracted between two boundary vectors. -/
theorem fockInner_unroll (O : ZMod N → ∀ x, vertexAlgebra n r s x) (g : E × ZMod N → G) :
    fockInner _ ((unroll C T).backgroundState g)
        (vertexObservable (unrollObservable (C := C) O) ((unroll C T).backgroundState g)) =
      2 ^ (N * Fintype.card (Mode n r s)) *
        LinearMap.trace ℂ _ (parityConj (Mode n r s) * ((List.range N).map fun j : ℕ ↦
          (T j).rowTransfer C (O j) fun e ↦ g (e, j)).prod) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne N)).symm⟩
  have hcard : Fintype.card (Mode (fun x : X × ZMod (M + 1) ↦ n x.1)
      (fun e : E × ZMod (M + 1) ↦ r e.1) (fun e : E × ZMod (M + 1) ↦ s e.1)) =
        (M + 1) * Fintype.card (Mode n r s) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      card_sigma_layers n, card_sigma_layers r, card_sigma_layers s, mul_add, mul_add]
  have hcast : ∀ i < M + 1, ∀ j < M + 1, i ≠ j → (i : ZMod (M + 1)) ≠ j := fun i hi j hj h h' ↦ by
    have := (ZMod.natCast_eq_natCast_iff' i j (M + 1)).mp h'
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    exact h this
  -- the ring formula
  have hring := normTrace_ring (n := Mode (fun x : X × ZMod (M + 1) ↦ n x.1)
      (fun e : E × ZMod (M + 1) ↦ r e.1) (fun e : E × ZMod (M + 1) ↦ s e.1)) M
    (disjoint_cutSource_cutTarget (n := n) (r := r) (s := s) C)
    (ι := fun j ↦ rowModes C (j : ZMod (M + 1))) (κ := fun j ↦ layerModes (j : ZMod (M + 1)))
    (fun i hi j hj h ↦ disjoint_range_rowModes Γ (hcast i (by omega) j (by omega) h))
    (fun j a ha ↦ by
      obtain ⟨e, -, k, rfl⟩ := ha
      rfl)
    (fun j a ha ↦ by
      obtain ⟨e, he, k, rfl⟩ := ha
      have h : (if e ∈ C then (j : ZMod (M + 1)) + 1 else j) = ((j + 1 : ℕ) : ZMod (M + 1)) := by
        rw [ite_eq_left he, Nat.cast_succ]
      exact congrArg (fun l ↦ (Sum.inr (Sum.inl ⟨(e, l), k⟩) :
        Mode (fun x : X × ZMod (M + 1) ↦ n x.1) (fun e : E × ZMod (M + 1) ↦ r e.1)
          (fun e : E × ZMod (M + 1) ↦ s e.1))) h.symm)
    (fun a ha ↦ by
      obtain ⟨e, he, k, rfl⟩ := ha
      have h : (if e ∈ C then (M : ZMod (M + 1)) + 1 else M) = ((0 : ℕ) : ZMod (M + 1)) := by
        rw [ite_eq_left he, ← Nat.cast_succ, Nat.cast_zero]
        exact ZMod.natCast_self (M + 1)
      exact congrArg (fun l ↦ (Sum.inr (Sum.inl ⟨(e, l), k⟩) :
        Mode (fun x : X × ZMod (M + 1) ↦ n x.1) (fun e : E × ZMod (M + 1) ↦ r e.1)
          (fun e : E × ZMod (M + 1) ↦ s e.1))) h.symm)
    (X := fun j ↦ (T j).rowCell C (O j) fun e ↦ g (e, j))
    (Q := fun j ↦ (T j).rowBond C fun e ↦ g (e, j))
    (fun j ↦ (T j).rowCell_mem (O j) _) (fun j ↦ (T j).rowBond_mem _)
  rw [fockInner_vertexObservable, trace_eq_normTrace, hcard]
  exact congrArg _ (Eq.trans (congrArg _ (prod_unroll T O g)) hring)

end FermionicPEPS

end LGT

end
