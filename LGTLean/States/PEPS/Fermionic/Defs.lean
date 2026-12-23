/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockModes
import LGTLean.Realization.GroupElementGauge
import Mathlib.Data.Matrix.Block

/-!
# Fermionic projected entangled pair states in a background gauge field

The gauged fermionic projected entangled pair states of Zohar and Cirac, for an arbitrary group
`G` and an arbitrary finite lattice. Every vertex `x` carries physical fermion modes `n x`, and
every link `e` carries virtual fermion modes `r e` at its source and `s e` at its target. All the
modes, physical and virtual, live on one Fock space (`LGT.FermionFock.Fock`).

The data are

* representations `Dm x`, `Dout e`, `Din e` of `G` on the physical modes of a vertex and on the
  virtual modes of the two ends of a link;
* at every vertex an even operator `A(x)` of the physical modes of `x` and the virtual modes of
  the link ends at `x`, invariant under the *virtual gauge transformation*
  `θ̂_g(x) = Dm ⊗ ∏_{e out of x} Dout_e ⊗ ∏_{e into x} Din_e` (`transver`);
* on every link an even operator `ω(e)` of the virtual modes of `e` with
  `ω(e) Dout_e(g) Din_e(g) = ω(e)`. For the bond projectors `ω = V Ω V†` of the source this
  follows from the symmetry `translink`
  (`LGTLean.States.PEPS.Fermionic.BondProjector`).

For a configuration `𝒢 : E → G` of group elements on the links, the state in the background field
`𝒢` is

`|ψ(𝒢)⟩ = ∏_e ω(e) ∏_e 𝒰_{𝒢(e)}(e) ∏_x A(x) |Ω⟩`,

with `𝒰_g(e) = Dout_e(g)⁻¹` acting on the virtual modes at the source of `e`. This file proves
the covariance `θ_k |ψ(𝒢)⟩ = |ψ(k·𝒢)⟩` for the transformation `θ_k` of the physical modes by a
gauge transformation `k : V → G`, with `(k·𝒢)(e) = k(src e) 𝒢(e) k(dst e)⁻¹`, and that
`|ψ(1)⟩` is the ungauged state, invariant under the global symmetry.

**Conventions.** The library's gauge transformation `k` is the source's with parameter `k⁻¹`
(`docs/plan.md`, section 2.4: `left g |h⟩ = |g h⟩`, the source has `Θ̃_g |h⟩ = |g⁻¹ h⟩`). The
source uses, on even vertices, `θ̃_g` at the outgoing and `θ_g†` at the incoming virtual modes and
`θ_g†` on the physical ones, and the exchanged transformations on odd vertices. In terms of
representations of `k` this is the contragredient `D^∨` on outgoing modes and `D` on incoming and
physical modes at even vertices, with `D` and `D^∨` exchanged at odd vertices; `𝒰_g = θ̃_g` and
`θ_g†` are then both `Dout(g)⁻¹`. The instance is in
`LGTLean.States.PEPS.Fermionic.Staggered`.

The operators `A(x)` are arbitrary even invariant operators; the source takes the Gaussian ones
`exp(T_{ij} a†_i a†_j)`. As in the source the virtual modes stay in the state; the projection
`⟨Ω_v|` onto their vacuum of arXiv:1507.08837, `globPEPS`, and arXiv:1607.08115 is
`LGT.FermionicPEPS.projectedState`, with the same covariance.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`: `transver` (lines 122–128), `translink`
(lines 131–140), the ungauged state (lines 143–153), `psiG` (lines 173–178) and appendix `appc`
(lines 388–405); Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, Statements 2
and 3 (lines 363–408); Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`,
`globPEPS` (lines 153–178) and Statement `lemma:local` (lines 1411–1446).

## Main definitions

* `LGT.FermionicPEPS` — the data.
* `LGT.FermionicPEPS.backgroundState` — the state `|ψ(𝒢)⟩`.
* `LGT.FermionicPEPS.ungaugedState` — the state `|ψ₀⟩ = ∏ ω ∏ A |Ω⟩`.

## Main results

* `LGT.FermionicPEPS.matterAct_backgroundState` — **covariance** of `|ψ(𝒢)⟩`.
* `LGT.FermionicPEPS.backgroundState_one`, `LGT.FermionicPEPS.matterAct_ungaugedState` — the
  ungauged state and its global symmetry.
-/

open Matrix

noncomputable section

namespace LGT

open FermionFock

/-! ### The modes and their transformations -/

namespace FermionicPEPS

variable {V E : Type*} (n : V → Type*) (r s : E → Type*)

/-- **The fermion modes**: the physical modes `n x` of every vertex, the virtual modes `r e` at
the source and `s e` at the target of every link. Source: arXiv:1710.11013, lines 110–115. -/
abbrev Mode : Type _ :=
  (Σ x, n x) ⊕ (Σ e, r e) ⊕ (Σ e, s e)

variable {n r s}

/-- The vertex at which a mode sits: the source of a link for the modes at its beginning, the
target for the modes at its end. -/
def modeVertex (Λ : Lattice V E) : Mode n r s → V
  | .inl i => i.1
  | .inr (.inl i) => Λ.src i.1
  | .inr (.inr i) => Λ.dst i.1

/-- The link of a virtual mode. -/
def modeLink : Mode n r s → Option E
  | .inl _ => none
  | .inr (.inl i) => some i.1
  | .inr (.inr i) => some i.1

/-- The modes sitting at the vertex `x`, physical and virtual. -/
def vertexModes (Λ : Lattice V E) (x : V) : Set (Mode n r s) :=
  modeVertex Λ ⁻¹' {x}

/-- The virtual modes of the link `e`, at both of its ends. -/
def linkModes (e : E) : Set (Mode n r s) :=
  modeLink ⁻¹' {some e}

/-- The physical modes of the vertex `x`. -/
def physicalModes (x : V) : Set (Mode n r s) :=
  Set.range fun i : n x ↦ Sum.inl ⟨x, i⟩

/-- The virtual modes of all links. -/
def virtualModes : Set (Mode n r s) :=
  Set.range Sum.inr

theorem disjoint_vertexModes (Λ : Lattice V E) {x y : V} (h : x ≠ y) :
    Disjoint (vertexModes (n := n) (r := r) (s := s) Λ x) (vertexModes Λ y) :=
  Disjoint.preimage _ (Set.disjoint_singleton.mpr h)

theorem disjoint_linkModes {e e' : E} (h : e ≠ e') :
    Disjoint (linkModes (n := n) (r := r) (s := s) e) (linkModes e') :=
  Disjoint.preimage _ (Set.disjoint_singleton.mpr fun h' ↦ h (Option.some_injective _ h'))

theorem disjoint_physicalModes {x y : V} (h : x ≠ y) :
    Disjoint (physicalModes (n := n) (r := r) (s := s) x) (physicalModes y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  exact h (congrArg Sigma.fst (Sum.inl_injective hj)).symm

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)]

variable (n r s) in
/-- The matrices acting separately on the physical modes of every vertex and on the virtual modes
at each end of every link. -/
abbrev LocalMatrix : Type _ :=
  (∀ x, Matrix (n x) (n x) ℂ) × (∀ e, Matrix (r e) (r e) ℂ) × (∀ e, Matrix (s e) (s e) ℂ)

/-- A family of matrices of the vertices and the link ends as one matrix of the modes. -/
def localMatrix : LocalMatrix n r s →* Matrix (Mode n r s) (Mode n r s) ℂ where
  toFun M := fromBlocks (blockDiagonal' M.1) 0 0
    (fromBlocks (blockDiagonal' M.2.1) 0 0 (blockDiagonal' M.2.2))
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, blockDiagonal'_one, fromBlocks_one]
  map_mul' M N := by
    simp only [Prod.fst_mul, Prod.snd_mul, fromBlocks_multiply, ← blockDiagonal'_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [∀ x, Fintype (n x)]
  [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
  [∀ e, DecidableEq (s e)] in
/-- A block-diagonal matrix has the rows and columns of the identity in a block equal to the
identity. -/
private theorem blockDiagonal'_apply_of_eq_one {o : Type*} [DecidableEq o] {m : o → Type*}
    [∀ x, DecidableEq (m x)] (B : ∀ x, Matrix (m x) (m x) ℂ) (x : o) (i : m x) (j : Σ x, m x)
    (hB : B x = 1) :
    blockDiagonal' B ⟨x, i⟩ j = (1 : Matrix (Σ x, m x) (Σ x, m x) ℂ) ⟨x, i⟩ j ∧
      blockDiagonal' B j ⟨x, i⟩ = (1 : Matrix (Σ x, m x) (Σ x, m x) ℂ) j ⟨x, i⟩ := by
  obtain ⟨y, j⟩ := j
  by_cases hxy : x = y
  · subst hxy
    simp [hB, Matrix.one_apply, Sigma.mk.injEq]
  · constructor
    · rw [blockDiagonal'_apply_ne _ _ _ hxy,
        Matrix.one_apply_ne fun h ↦ hxy (congrArg Sigma.fst h)]
    · rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hxy),
        Matrix.one_apply_ne fun h ↦ hxy (congrArg Sigma.fst h).symm]

/-- The matrix of a family is the identity on every set of modes on whose blocks the family is
the identity. -/
theorem isOneOn_localMatrix {M : LocalMatrix n r s} {S : Set (Mode n r s)}
    (h1 : ∀ x i, Sum.inl ⟨x, i⟩ ∈ S → M.1 x = 1)
    (h2 : ∀ e i, Sum.inr (Sum.inl ⟨e, i⟩) ∈ S → M.2.1 e = 1)
    (h3 : ∀ e i, Sum.inr (Sum.inr ⟨e, i⟩) ∈ S → M.2.2 e = 1) : IsOneOn (localMatrix M) S := by
  rintro (⟨x, i⟩ | ⟨e, i⟩ | ⟨e, i⟩) ha b
  · rcases b with b | b | b
    · simpa [localMatrix, Matrix.one_apply] using
        blockDiagonal'_apply_of_eq_one M.1 x i b (h1 x i ha)
    · simp [localMatrix]
    · simp [localMatrix]
  · rcases b with b | b | b
    · simp [localMatrix]
    · simpa [localMatrix, Matrix.one_apply] using
        blockDiagonal'_apply_of_eq_one M.2.1 e i b (h2 e i ha)
    · simp [localMatrix]
  · rcases b with b | b | b
    · simp [localMatrix]
    · simp [localMatrix]
    · simpa [localMatrix, Matrix.one_apply] using
        blockDiagonal'_apply_of_eq_one M.2.2 e i b (h3 e i ha)

/-- **The transformation of the modes by a family of matrices**, on the Fock space. -/
def modeAct : LocalMatrix n r s →* Module.End ℂ (Fock (Mode n r s)) :=
  secondQHom.comp localMatrix

theorem modeAct_apply (M : LocalMatrix n r s) : modeAct M = secondQ (localMatrix M) :=
  rfl

variable {G : Type*} [Group G] (Λ : Lattice V E) (Dm : ∀ x, G →* Matrix (n x) (n x) ℂ)
  (Dout : ∀ e, G →* Matrix (r e) (r e) ℂ) (Din : ∀ e, G →* Matrix (s e) (s e) ℂ)

/-- **The transformation `θ_k` of the physical modes** by a gauge transformation `k`. Source:
arXiv:1710.11013, lines 77–84 (the operators `θ̌_g(x)`). -/
def matterAct : (V → G) →* Module.End ℂ (Fock (Mode n r s)) where
  toFun k := modeAct (fun x ↦ Dm x (k x), 1, 1)
  map_one' := by
    rw [← map_one modeAct]
    congr 1
    refine Prod.ext (funext fun x ↦ ?_) rfl
    simp
  map_mul' k k' := by
    rw [← map_mul]
    congr 1
    refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (mul_one _).symm (mul_one _).symm)
    simp

theorem matterAct_apply (k : V → G) :
    matterAct (r := r) (s := s) Dm k = modeAct (fun x ↦ Dm x (k x), 1, 1) :=
  rfl

/-- **The virtual gauge transformation `θ̂_g(x)`** of the vertex `x`: `g` acts on the physical
modes of `x`, on the outgoing virtual modes of the links leaving `x` and on the incoming virtual
modes of the links entering `x`. Source: arXiv:1710.11013, lines 117–120. -/
def virtualGauge (x : V) (g : G) : Module.End ℂ (Fock (Mode n r s)) :=
  modeAct (Pi.mulSingle x (Dm x g), fun e ↦ if Λ.src e = x then Dout e g else 1,
    fun e ↦ if Λ.dst e = x then Din e g else 1)

theorem virtualGauge_mul_virtualGauge (x : V) (g h : G) :
    virtualGauge Λ Dm Dout Din x g * virtualGauge Λ Dm Dout Din x h =
      virtualGauge Λ Dm Dout Din x (g * h) := by
  rw [virtualGauge, virtualGauge, virtualGauge, ← map_mul]
  congr 1
  refine Prod.ext ?_ (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
  · exact (Pi.mulSingle_mul x _ _).symm.trans (by rw [map_mul])
  · by_cases h : Λ.src e = x <;> simp [h]
  · by_cases h : Λ.dst e = x <;> simp [h]

theorem virtualGauge_one (x : V) : virtualGauge Λ Dm Dout Din x 1 = 1 := by
  rw [virtualGauge, ← map_one modeAct]
  congr 1
  refine Prod.ext ?_ (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
  · simp
  · by_cases h : Λ.src e = x <;> simp [h]
  · by_cases h : Λ.dst e = x <;> simp [h]

/-- **The transformation of the virtual modes at both ends of the link `e`** by the same group
element. Source: arXiv:1710.11013, `translink`, lines 134–140. -/
def linkAct (e : E) (g : G) : Module.End ℂ (Fock (Mode n r s)) :=
  modeAct (1, Pi.mulSingle e (Dout e g), Pi.mulSingle e (Din e g))

/-- **The gauging operator `𝒰_g(e)`**, `Dout_e(g)⁻¹` on the virtual modes at the source of `e`.
Source: arXiv:1710.11013, line 163. -/
def gaugingOp (e : E) (g : G) : Module.End ℂ (Fock (Mode n r s)) :=
  modeAct (1, Pi.mulSingle e (Dout e g⁻¹), 1)

/-- The gauging operators of all links, `∏_e 𝒰_{𝒢(e)}(e)`. -/
def gaugingOps (g : E → G) : Module.End ℂ (Fock (Mode n r s)) :=
  modeAct (1, fun e ↦ Dout e (g e)⁻¹, 1)

end FermionicPEPS

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]

open FermionicPEPS

/-- **A fermionic projected entangled pair state with a symmetry `G`**: an even invariant operator
`A(x)` at every vertex and an even operator `ω(e)` on every link absorbing the transformation of
the virtual modes at both ends. Source: arXiv:1710.11013, `transver`, `translink`,
lines 122–140. -/
structure FermionicPEPS (Λ : Lattice V E) (Dm : ∀ x, G →* Matrix (n x) (n x) ℂ)
    (Dout : ∀ e, G →* Matrix (r e) (r e) ℂ) (Din : ∀ e, G →* Matrix (s e) (s e) ℂ) where
  /-- The operator `A(x)` of the vertex `x`. -/
  A : V → Module.End ℂ (Fock (Mode n r s))
  /-- `A(x)` is an even operator of the modes sitting at `x`. -/
  A_mem : ∀ x, A x ∈ evenModeAlgebra (vertexModes Λ x)
  /-- `θ̂_g(x) A(x) θ̂_g(x)† = A(x)`. Source: arXiv:1710.11013, `transver`. -/
  A_invariant : ∀ x g, Commute (virtualGauge Λ Dm Dout Din x g) (A x)
  /-- The operator `ω(e)` of the link `e`. -/
  ω : E → Module.End ℂ (Fock (Mode n r s))
  /-- `ω(e)` is an even operator of the virtual modes of `e`. -/
  ω_mem : ∀ e, ω e ∈ evenModeAlgebra (linkModes e)
  /-- `ω(e)` absorbs the transformation of the virtual modes of `e`. Source: arXiv:1710.11013,
  `translink`; see `LGT.FermionicPEPS.bondProjector_mul_linkAct`. -/
  ω_mul_linkAct : ∀ e g, ω e * linkAct Dout Din e g = ω e

namespace FermionicPEPS

variable {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  (T : FermionicPEPS Λ Dm Dout Din)

/-- The product of the vertex operators, in any order. -/
def vertexProduct : Module.End ℂ (Fock (Mode n r s)) :=
  Finset.univ.noncommProd T.A fun x _ y _ h ↦ commute_of_mem_evenModeAlgebra
    (disjoint_vertexModes Λ h) (T.A_mem x) (mem_evenModeAlgebra_iff.mp (T.A_mem y)).1

/-- The product of the link operators, in any order. -/
def linkProduct : Module.End ℂ (Fock (Mode n r s)) :=
  Finset.univ.noncommProd T.ω fun e _ e' _ h ↦ commute_of_mem_evenModeAlgebra
    (disjoint_linkModes h) (T.ω_mem e) (mem_evenModeAlgebra_iff.mp (T.ω_mem e')).1

/-- **The ungauged state** `|ψ₀⟩ = ∏_e ω(e) ∏_x A(x) |Ω⟩`. Source: arXiv:1710.11013,
lines 143–145. -/
def ungaugedState : Fock (Mode n r s) :=
  T.linkProduct (T.vertexProduct 1)

/-- **The state in the background field `𝒢`**,
`|ψ(𝒢)⟩ = ∏_e ω(e) ∏_e 𝒰_{𝒢(e)}(e) ∏_x A(x) |Ω⟩`. Source: arXiv:1710.11013, `psiG`,
lines 173–178. -/
def backgroundState (g : E → G) : Fock (Mode n r s) :=
  T.linkProduct (gaugingOps Dout g (T.vertexProduct 1))

/-- The state in the background field `𝒢` with the virtual modes projected onto their vacuum:
`⟨Ω_v|ψ(𝒢)⟩`, as a state with empty virtual modes. Source: arXiv:1507.08837, `globPEPS`,
lines 174–178; arXiv:1607.08115, lines 319–323. -/
def projectedState (g : E → G) : Fock (Mode n r s) :=
  emptyProj virtualModes (T.backgroundState g)

/-! ### Covariance -/

/-- The product of the vertex operators is invariant under the virtual gauge transformations of
all vertices: `k` acts on the outgoing modes of `e` by `k(src e)` and on the incoming ones by
`k(dst e)`. -/
theorem commute_vertexProduct (k : V → G) :
    Commute (modeAct (fun x ↦ Dm x (k x), fun e ↦ Dout e (k (Λ.src e)),
      fun e ↦ Din e (k (Λ.dst e)))) T.vertexProduct := by
  refine Finset.noncommProd_commute _ _ _ _ fun x _ ↦ ?_
  have hsplit : ((fun x ↦ Dm x (k x), fun e ↦ Dout e (k (Λ.src e)),
      fun e ↦ Din e (k (Λ.dst e))) : LocalMatrix n r s) =
      (Pi.mulSingle x (Dm x (k x)), fun e ↦ if Λ.src e = x then Dout e (k x) else 1,
        fun e ↦ if Λ.dst e = x then Din e (k x) else 1) *
      (Function.update (fun x ↦ Dm x (k x)) x 1,
        fun e ↦ if Λ.src e = x then 1 else Dout e (k (Λ.src e)),
        fun e ↦ if Λ.dst e = x then 1 else Din e (k (Λ.dst e))) := by
    refine Prod.ext (funext fun y ↦ ?_) (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
    · by_cases h : y = x
      · subst h
        simp
      · simp [h]
    · by_cases h : Λ.src e = x
      · subst h
        simp
      · simp [h]
    · by_cases h : Λ.dst e = x
      · subst h
        simp
      · simp [h]
  rw [hsplit, map_mul]
  refine (T.A_invariant x (k x)).mul_left (commute_secondQ_of_mem_modeAlgebra
    (isOneOn_localMatrix ?_ ?_ ?_) (mem_evenModeAlgebra_iff.mp (T.A_mem x)).1)
  · rintro y i h
    have : y = x := h
    subst this
    simp
  · rintro e i h
    have : Λ.src e = x := h
    simp [this]
  · rintro e i h
    have : Λ.dst e = x := h
    simp [this]

/-- The product of the link operators commutes with every transformation of the physical
modes. -/
theorem commute_linkProduct (P : ∀ x, Matrix (n x) (n x) ℂ) :
    Commute (modeAct (P, 1, 1)) T.linkProduct := by
  refine Finset.noncommProd_commute _ _ _ _ fun e _ ↦ ?_
  exact commute_secondQ_of_mem_modeAlgebra
    (isOneOn_localMatrix (fun x i h ↦ absurd h (by simp [linkModes, modeLink]))
      (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl) (mem_evenModeAlgebra_iff.mp (T.ω_mem e)).1

/-- The product of the link operators absorbs the transformation of the virtual modes of every
link `e` by a group element `h(e)`, the same at both ends. -/
theorem linkProduct_mul (h : E → G) :
    T.linkProduct * modeAct (1, fun e ↦ Dout e (h e), fun e ↦ Din e (h e)) = T.linkProduct := by
  have hone : ∀ e g, T.linkProduct * linkAct Dout Din e g = T.linkProduct := fun e g ↦ by
    have := Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ e) T.ω
      fun e _ e' _ h ↦ commute_of_mem_evenModeAlgebra
        (disjoint_linkModes h) (T.ω_mem e) (mem_evenModeAlgebra_iff.mp (T.ω_mem e')).1
    rw [linkProduct, ← this, mul_assoc, T.ω_mul_linkAct]
  have key : ∀ t : Finset E, T.linkProduct * modeAct (1, fun e ↦ if e ∈ t then Dout e (h e) else 1,
      fun e ↦ if e ∈ t then Din e (h e) else 1) = T.linkProduct := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false]
      change T.linkProduct * modeAct 1 = _
      rw [map_one, mul_one]
    | insert a t ha ih =>
      have hs : ((1, fun e ↦ if e ∈ insert a t then Dout e (h e) else 1,
          fun e ↦ if e ∈ insert a t then Din e (h e) else 1) : LocalMatrix n r s) =
          (1, Pi.mulSingle a (Dout a (h a)), Pi.mulSingle a (Din a (h a))) *
          (1, fun e ↦ if e ∈ t then Dout e (h e) else 1,
            fun e ↦ if e ∈ t then Din e (h e) else 1) := by
        refine Prod.ext (mul_one _).symm (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)) <;>
        · by_cases he : e = a
          · subst he
            simp [ha]
          · simp [he]
      rw [hs, map_mul, ← mul_assoc]
      change T.linkProduct * linkAct Dout Din a (h a) * _ = _
      rw [hone, ih]
  simpa using key Finset.univ

/-- **Covariance of the state in a background field**: the transformation of the physical fermions
by `k : V → G` changes the background field by the gauge transformation `k`,
`θ_k |ψ(𝒢)⟩ = |ψ(k·𝒢)⟩` with `(k·𝒢)(e) = k(src e) 𝒢(e) k(dst e)⁻¹`. The source writes it for
`θ̌†_h`, `k = h⁻¹`: `𝒢'(x,k) = h⁻¹(x) 𝒢(x,k) h(x+k̂)`. Source: arXiv:1710.11013, appendix `appc`,
lines 391–399. -/
theorem matterAct_backgroundState (k : V → G) (g : E → G) :
    matterAct Dm k (T.backgroundState g) =
      T.backgroundState (GroupElement.gaugeAct (Λ := Λ) k g) := by
  have hinv : modeAct (fun x ↦ Dm x (k x), fun e ↦ Dout e (k (Λ.src e)),
      fun e ↦ Din e (k (Λ.dst e))) (T.vertexProduct 1) = T.vertexProduct 1 := by
    rw [← Module.End.mul_apply, (T.commute_vertexProduct k).eq, Module.End.mul_apply, modeAct_apply,
      secondQ_vacuum]
  have h1 : matterAct (r := r) (s := s) Dm k * gaugingOps Dout g =
      (modeAct (1, fun e ↦ Dout e ((k (Λ.dst e))⁻¹), fun e ↦ Din e ((k (Λ.dst e))⁻¹)) *
        gaugingOps Dout (GroupElement.gaugeAct (Λ := Λ) k g)) *
      modeAct (fun x ↦ Dm x (k x), fun e ↦ Dout e (k (Λ.src e)), fun e ↦ Din e (k (Λ.dst e))) := by
    rw [matterAct_apply, gaugingOps, gaugingOps, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    refine Prod.ext ?_ (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
    · simp
    · simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, Pi.one_apply, one_mul, ← map_mul]
      congr 1
      simp [GroupElement.gaugeAct, mul_assoc]
    · simp only [Prod.snd_mul, Pi.mul_apply, Pi.one_apply, mul_one, ← map_mul, inv_mul_cancel,
        map_one]
  calc matterAct Dm k (T.backgroundState g)
      = (T.linkProduct * (matterAct Dm k * gaugingOps Dout g) :
          Module.End ℂ (Fock (Mode n r s))) (T.vertexProduct 1) := by
        rw [← mul_assoc, matterAct_apply, ← (T.commute_linkProduct _).eq]
        rfl
    _ = (T.linkProduct *
          modeAct (1, fun e ↦ Dout e ((k (Λ.dst e))⁻¹), fun e ↦ Din e ((k (Λ.dst e))⁻¹)) :
          Module.End ℂ (Fock (Mode n r s)))
            (gaugingOps Dout (GroupElement.gaugeAct (Λ := Λ) k g) (T.vertexProduct 1)) := by
        conv_rhs => rw [← hinv]
        rw [h1]
        rfl
    _ = _ := by
        rw [T.linkProduct_mul fun e ↦ (k (Λ.dst e))⁻¹]
        rfl

/-- **Covariance after projecting out the virtual modes.** Source: arXiv:1507.08837, Statement
`lemma:local`, lines 1411–1446, and arXiv:1607.08115, lines 940–974, for the states with the
virtual modes projected onto their vacuum. -/
theorem matterAct_projectedState (k : V → G) (g : E → G) :
    matterAct Dm k (T.projectedState g) =
      T.projectedState (GroupElement.gaugeAct (Λ := Λ) k g) := by
  have h : Commute (matterAct (r := r) (s := s) Dm k) (emptyProj virtualModes) :=
    commute_secondQ_of_mem_modeAlgebra (S := virtualModes)
      (isOneOn_localMatrix (fun x i h ↦ absurd h (by simp [virtualModes])) (fun _ _ _ ↦ rfl)
        fun _ _ _ ↦ rfl) (mem_evenModeAlgebra_iff.mp (emptyProj_mem_evenModeAlgebra _)).1
  rw [projectedState, ← Module.End.mul_apply, h.eq, Module.End.mul_apply,
    matterAct_backgroundState, projectedState]

/-- **The ungauged state is the state in the trivial background.** Source: arXiv:1710.11013,
lines 401–405. -/
theorem backgroundState_one : T.backgroundState 1 = T.ungaugedState := by
  have h : gaugingOps (n := n) (s := s) Dout 1 = 1 := by
    rw [gaugingOps, ← map_one modeAct]
    congr 1
    refine Prod.ext rfl (Prod.ext (funext fun e ↦ ?_) rfl)
    simp
  rw [backgroundState, h, ungaugedState, Module.End.one_apply]

/-- **The ungauged state is invariant under the global symmetry**: `∏_x θ_g(x) |ψ₀⟩ = |ψ₀⟩`.
Source: arXiv:1710.11013, lines 151–153; arXiv:1607.08115, Statement 3, lines 395–408. -/
theorem matterAct_ungaugedState (g : G) :
    matterAct Dm (fun _ ↦ g) T.ungaugedState = T.ungaugedState := by
  have h : GroupElement.gaugeAct (Λ := Λ) (fun _ : V ↦ g) 1 = 1 := by
    funext e
    simp [GroupElement.gaugeAct]
  rw [← backgroundState_one, matterAct_backgroundState, h]

end FermionicPEPS

end LGT

end
