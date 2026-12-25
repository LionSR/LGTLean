/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlockGauge
import LGTLean.Reduction.HypercubicEnergyDensity

/-!
# The energy density of a gauge theory with fermions in infinite volume

On the hypercubic lattice `{0, …, L - 1}^d` with open boundary conditions let

`H_L = Σ_e φ(z_e) + Σ_v w(y_v) + Σ_p (β tr W_p + h.c.) + Σ_e (t ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

the sum over the squares `p` and links `e`, for a gauge theory with fermions that is the same at
every link and vertex (`LGT.GaugeSystem.IsUniformTheory`): `z_e` and `y_v` are the labels of a basis
of the states of a link and of a vertex, for instance the matrix elements of the irreducible
representations and the occupations, `φ ≥ 0` is zero for the trivial representation `z₀`, `w` is
bounded below and zero for an empty vertex, and `U_e` has no matrix element from `z₀` to `z₀`. Let
`E(L)` be the ground state energy. Then `E(L)/L^d` converges to a number `e`, and for every `L ≥ 1`

`e ≤ E(L)/L^d ≤ e + (2 r |β| d (d - 1) + 2 r² |t| d)/L`,

`r` the dimension of the representation of the link variable
(`LGT.GaugeSystem.exists_tendsto_cubeEnergy`). The electric energy `φ` is unbounded in general and
enters neither the bound nor its constant. The same holds with the labels of the links in a set that
contains `z₀`, so also for a truncated electric field.

*The argument.* The lattice of side `k L` contains `k^d` translates of that of side `L`, and by
`LGTLean/Reduction/BlockGauge.lean` its energy is at most the sum of the energies of these blocks,
and at least this sum minus `2 r |β|` for each of the at most `d (d - 1) (k L)^d / L` squares and
`2 r² |t|` for each of the at most `d (k L)^d / L` links that lie in no block.

The energies are the infima over the normalized states of finite support, with no Gauss law imposed,
so over all static charges. That the energy density has an infinite volume limit is a standard
property of lattice systems with interactions of finite range; the bound with the unbounded electric
energy and with fermions is the library's own.

## Main definitions

* `LGT.GaugeSystem.IsUniformTheory` — a gauge theory with fermions, the same at every link and
  vertex.
* `LGT.GaugeSystem.cubeEnergy` — the ground state energy on the open hypercubic lattice.

## Main results

* `LGT.Lattice.isCopies_hypercubicOpen`, `LGT.Lattice.isCopiesOfPlaquettes_hypercubicOpen` — the
  blocks of the hypercubic lattice.
* `LGT.GaugeSystem.cubeEnergy_le_mul`, `LGT.GaugeSystem.mul_sub_le_cubeEnergy` — the energy of a
  lattice and of its blocks.
* `LGT.GaugeSystem.exists_tendsto_cubeEnergy` — **the energy density in infinite volume, with the
  error of a finite lattice**.
-/

noncomputable section

namespace LGT

open Finset Filter Topology Matrix ManyBody

variable {L M k d : ℕ}

/-! ### The blocks of the hypercubic lattice -/

namespace Lattice

/-- Transporting a path does not change its steps. -/
theorem Path.steps_cast {V E : Type*} {Λ : Lattice V E} {x x' y y' : V} (hx : x = x')
    (hy : y = y') (p : Λ.Path x y) : (p.cast hx hy).steps = p.steps := by
  subst hx hy
  rfl

/-- The blocks of the open hypercubic lattice are copies of the lattice of smaller side. -/
theorem isCopies_hypercubicOpen (h : k * L ≤ M) :
    IsCopies (hypercubicOpen M d) (hypercubicOpen L d) (fun p ↦ hypercubicOpenBlock h p.1 p.2)
      (hypercubicOpenBlockLink h) where
  injective_vertex p p' he := by
    obtain ⟨h1, h2⟩ := hypercubicOpenBlock_inj h he
    exact Prod.ext h1 h2
  injective_link := injective_hypercubicOpenBlockLink h
  src _ _ := rfl
  dst i e := hypercubicOpenStep_block h i _ _ e.2 _

/-- The steps around a square. -/
theorem steps_hypercubicOpenSquare (p : HypercubicOpenSquare L d) :
    (hypercubicOpenSquare p).2.steps =
      [(p.1.link₁, false), (p.1.link₂, false), (p.1.link₃, true), (p.1.link₄, true)] := by
  simp only [hypercubicOpenSquare, hypercubicOpenPlaquette, Path.steps, Path.steps_cast]

/-- **The squares of the blocks** are the only squares with all links in blocks. -/
theorem isCopiesOfPlaquettes_hypercubicOpen (h : k * L ≤ M) :
    IsCopiesOfPlaquettes (hypercubicOpenBlockLink h) (hypercubicOpenSquare (L := M) (d := d))
      (hypercubicOpenSquare (L := L)) (hypercubicOpenBlockSquare h) where
  injective := injective_hypercubicOpenBlockSquare h
  steps i p := by
    have h2 : (hypercubicOpenBlockSquare h (i, p)).1.link₂ =
        hypercubicOpenBlockLink h (i, p.1.link₂) :=
      Subtype.ext (Prod.ext (hypercubicOpenStep_block h i _ _ p.1.2.1 _) rfl)
    have h3 : (hypercubicOpenBlockSquare h (i, p)).1.link₃ =
        hypercubicOpenBlockLink h (i, p.1.link₃) :=
      Subtype.ext (Prod.ext (hypercubicOpenStep_block h i _ _ p.1.2.2 _) rfl)
    rw [steps_hypercubicOpenSquare, steps_hypercubicOpenSquare, h2, h3]
    rfl
  exists_notMem p hp := by
    by_contra! hc
    simp only [steps_hypercubicOpenSquare, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hc
    obtain ⟨⟨⟨i, e⟩, h1⟩, -, -, ⟨⟨i', e'⟩, h4⟩⟩ := hc
    have h5 := Prod.ext_iff.1 (congrArg Subtype.val h1)
    have h6 := Prod.ext_iff.1 (congrArg Subtype.val h4)
    have h7 := (hypercubicOpenBlock_inj h (h5.1.trans h6.1.symm)).2
    have h8 : (e.1.1 p.1.1.2.1.1 : ℕ) + 1 < L := by
      have h9 := e.2
      rwa [show e.1.2 = p.1.1.2.1.1 from h5.2] at h9
    have h10 : (e.1.1 p.1.1.2.1.2 : ℕ) + 1 < L := by
      have h9 := e'.2
      rwa [show e'.1.2 = p.1.1.2.1.2 from h6.2, ← h7] at h9
    exact hp ⟨(i, ⟨⟨(e.1.1, p.1.1.2), h8, h10⟩, p.2⟩), Subtype.ext (Subtype.ext
      (Prod.ext h5.1 rfl))⟩

/-- A square follows no link twice. -/
theorem card_links_hypercubicOpenSquare (p : HypercubicOpenSquare L d) :
    (hypercubicOpenSquare p).2.links.card = (hypercubicOpenSquare p).2.length := by
  rw [← Path.length_steps, steps_hypercubicOpenSquare]
  exact card_links_hypercubicOpenPlaquette p.1

end Lattice

/-! ### The squares and links in no block -/

theorem card_hypercubicOpenLink_eq (hL : 0 < L) :
    (Fintype.card (HypercubicOpenLink L d) : ℝ) = d * (1 - 1 / L) * (L : ℝ) ^ d := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  rw [card_hypercubicOpenLink, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hL]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Nat.succ_sub_one, pow_succ, Nat.cast_one]
    field_simp

theorem card_hypercubicOpenLink_le (L d : ℕ) :
    (Fintype.card (HypercubicOpenLink L d) : ℝ) ≤ d * (L : ℝ) ^ d := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : IsEmpty (HypercubicOpenLink 0 d) := ⟨fun p ↦ absurd p.2 (Nat.not_lt_zero _)⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  · have h4 : 0 ≤ 1 / (L : ℝ) := by positivity
    rw [card_hypercubicOpenLink_eq hL]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
      (by positivity)

/-- The links of the lattice of side `k L` in no block of side `L` are at most `d (k L)^d / L`. -/
theorem card_hypercubicOpenLink_sub_le (hL : 0 < L) (k d : ℕ) :
    (Fintype.card (HypercubicOpenLink (k * L) d) : ℝ) -
        (k : ℝ) ^ d * Fintype.card (HypercubicOpenLink L d) ≤ d / L * ((k * L : ℕ) : ℝ) ^ d := by
  rw [card_hypercubicOpenLink_eq hL]
  refine (sub_le_sub_right (card_hypercubicOpenLink_le (k * L) d) _).trans (le_of_eq ?_)
  rw [Nat.cast_mul, mul_pow]
  ring

/-! ### Uniform gauge theories -/

namespace GaugeSystem

open FluxTail

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {AL AM Y Z : Type*} [Ring AL] [Algebra ℂ AL] [Ring AM] [Algebra ℂ AM]

section Structure

variable {V E M : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} [AddCommGroup M]
  [Module ℂ M]

/-- **A gauge theory with fermions, the same at every link and vertex**: a uniform gauge system in
a product basis with unitary link variables and fermions, whose basis states have a parity
`ε = ±1`, such that the link variable has no matrix element between two states in which the link
has the label `z₀`, the trivial representation. -/
structure IsUniformTheory [DecidableEq Z]
    (S : GaugeSystem Λ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M))
    (b : Module.Basis ((V → Y) × (E → Z)) ℂ M) (ℓ : GaugeLink D AL) (μ : Matter D AM)
    (ρ : AL → Z → Z →₀ ℂ) (η : AM → Y → Y →₀ ℂ) (τ : AM) (ε : Y → ℂ) (z₀ : Z) : Prop
    extends S.IsUniform b ℓ μ ρ η where
  string_basis : ∀ y, η τ y = Finsupp.single y (ε y)
  sign_mul_self : ∀ y, ε y * ε y = 1
  isAdjoint_Urev : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i)
  isAdjoint_string : ∀ v, IsAdjoint b (S.matterEmb v τ) (S.matterEmb v τ)
  isAdjoint_creation : ∀ v a, IsAdjoint b (S.creation v a) (S.annihilation v a)
  isInvertible : ℓ.IsInvertible
  isJWString : μ.IsJWString τ
  isCAR : μ.IsCAR
  exists_linkEmb : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z'
  indexUnit_mul_U : ∀ e i j, indexUnit b e z₀ z₀ * S.U e i j * indexUnit b e z₀ z₀ = 0

end Structure

/-- The diagonal energy `Σ_e φ(z_e) + Σ_v w(y_v)` of the links and vertices. -/
def uniformDiag {V E : Type*} [Fintype V] [Fintype E] (φ : Z → ℝ) (w : Y → ℝ)
    (x : (V → Y) × (E → Z)) : ℝ :=
  ∑ e, φ (x.2 e) + ∑ v, w (x.1 v)

section Cube

variable {M : ℕ → Type*} [∀ L, AddCommGroup (M L)] [∀ L, Module ℂ (M L)] [DecidableEq Z]
  {S : ∀ L, GaugeSystem (hypercubicOpen L d) D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ (M L))}
  {b : ∀ L, Module.Basis (((Fin d → Fin L) → Y) × (HypercubicOpenLink L d → Z)) ℂ (M L)}
  {ℓ : GaugeLink D AL} {μ : Matter D AM} {ρ : AL → Z → Z →₀ ℂ} {η : AM → Y → Y →₀ ℂ} {τ : AM}
  {ε : Y → ℂ} {z₀ : Z} [∀ L, LinearOrder (Fin d → Fin L)]

variable (S b τ) in
/-- **The ground state energy on the open hypercubic lattice of side `L`** of the Hamiltonian
`Σ_e φ(z_e) + Σ_v w(y_v) + Σ_p (β tr W_p + h.c.) + Σ_e (t ψ† U_e ψ + h.c.)` with uniform couplings,
on the states of finite support with the labels of the links in `Z₀`. -/
def cubeEnergy (φ : Z → ℝ) (w : Y → ℝ) (β t : ℂ) (Z₀ : Set Z) (L : ℕ) : ℝ :=
  groundEnergyOn (b L) (diagOp (b L) (uniformDiag φ w) + ∑ k, (S L).interactionOp (fun _ ↦ τ)
    hypercubicOpenSquare (fun _ ↦ β) (fun _ ↦ t) k) {x | ∀ e, x.2 e ∈ Z₀}

variable (h : ∀ L, (S L).IsUniformTheory (b L) ℓ μ ρ η τ ε z₀) {φ : Z → ℝ} {w : Y → ℝ} {β t : ℂ}
  {Z₀ : Set Z} (hφ : ∀ z, 0 ≤ φ z) {w₀ : ℝ} (hw : ∀ y, -w₀ ≤ w y) {y₀ : Y} (hz₀ : z₀ ∈ Z₀)

include h hφ hw hz₀

omit h hφ hw hz₀ [∀ L, AddCommGroup (M L)] [∀ L, Module ℂ (M L)] [DecidableEq Z]
  [∀ L, LinearOrder (Fin d → Fin L)] in
/-- The energy `Σ_e φ + Σ_v w` of a configuration that costs no energy outside the blocks. -/
theorem uniformDiag_eq_sum_blocks (hφ0 : φ z₀ = 0) (hw0 : w y₀ = 0) {k L N : ℕ} (hk : k * L ≤ N)
    {x : ((Fin d → Fin N) → Y) × (HypercubicOpenLink N d → Z)}
    (hx : ∀ v ∉ Set.range (fun p : (Fin d → Fin k) × (Fin d → Fin L) ↦
      hypercubicOpenBlock hk p.1 p.2), x.1 v = y₀)
    (hx' : ∀ e ∉ Set.range (hypercubicOpenBlockLink (d := d) hk), x.2 e = z₀) :
    uniformDiag φ w x = ∑ i, uniformDiag φ w (fun v ↦ x.1 (hypercubicOpenBlock hk i v),
      fun e ↦ x.2 (hypercubicOpenBlockLink hk (i, e))) := by
  have hΛ := Lattice.isCopies_hypercubicOpen (d := d) hk
  simp only [uniformDiag]
  rw [sum_add_distrib, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  congr 1
  · exact (Fintype.sum_of_injective _ hΛ.injective_link _ _ (fun e he ↦ by rw [hx' e he, hφ0])
      fun _ ↦ rfl).symm
  · exact (Fintype.sum_of_injective _ hΛ.injective_vertex _ _ (fun v hv ↦ by rw [hx v hv, hw0])
      fun _ ↦ rfl).symm

omit h hz₀ hφ [∀ L, AddCommGroup (M L)] [∀ L, Module ℂ (M L)] [DecidableEq Z]
  [∀ L, LinearOrder (Fin d → Fin L)] in
theorem neg_le_uniformDiag (hφ : ∀ z, 0 ≤ φ z) {L : ℕ}
    (x : ((Fin d → Fin L) → Y) × (HypercubicOpenLink L d → Z)) :
    -(w₀ * (L : ℝ) ^ d) ≤ uniformDiag φ w x := by
  have h1 : ∑ _v : Fin d → Fin L, -w₀ ≤ ∑ v, w (x.1 v) := sum_le_sum fun v _ ↦ hw _
  have h2 : 0 ≤ ∑ e, φ (x.2 e) := sum_nonneg fun e _ ↦ hφ _
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow] at h1
  rw [uniformDiag]
  linarith

/-- The energy of a lattice is at most the sum of the energies of its blocks. -/
theorem cubeEnergy_le_mul (hφ0 : φ z₀ = 0) (hw0 : w y₀ = 0) {k L N : ℕ} (hk : k * L ≤ N) :
    cubeEnergy S b τ φ w β t Z₀ N ≤ (k : ℝ) ^ d * cubeEnergy S b τ φ w β t Z₀ L := by
  have hΛ := Lattice.isCopies_hypercubicOpen (d := d) hk
  have h1 := groundEnergyOn_interactionOp_le_card_mul (β := fun _ ↦ β) (β₁ := fun _ ↦ β)
    (t := fun _ ↦ t) (t₁ := fun _ ↦ t) (d := uniformDiag φ w) (d₁ := uniformDiag φ w)
    (T := {x | ∀ e, x.2 e ∈ Z₀}) (T₁ := {x | ∀ e, x.2 e ∈ Z₀}) (h N).toIsUniform (h L).toIsUniform
    (h N).string_basis
    (h N).sign_mul_self hΛ (Lattice.isCopiesOfPlaquettes_hypercubicOpen hk) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (h N).isAdjoint_Urev (h N).isAdjoint_string (h N).isAdjoint_creation
    (h N).isInvertible (h N).isJWString (h N).isCAR y₀ (h N).exists_linkEmb (h N).indexUnit_mul_U
    Lattice.card_links_hypercubicOpenSquare (d₀ := -(w₀ * (N : ℝ) ^ d))
    (neg_le_uniformDiag hw hφ)
    (fun x hx hx' ↦ (uniformDiag_eq_sum_blocks hφ0 hw0 hk hx hx').le) (fun x _ hx' hx1 e ↦ ?_) ⟨(fun _ ↦ y₀, fun _ ↦ z₀), fun _ ↦ hz₀⟩
  · rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at h1
  · by_cases he : e ∈ Set.range (hypercubicOpenBlockLink (d := d) hk)
    · obtain ⟨⟨i, e⟩, rfl⟩ := he
      exact hx1 i e
    · rw [hx' e he]
      exact hz₀

/-- The energy of the lattice of side `k N` is at least the sum of the energies of its `k^d` blocks
of side `N`, minus the norms of the terms in no block. -/
theorem mul_sub_le_cubeEnergy [Nonempty Y] {k N : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (k : ℝ) ^ d * cubeEnergy S b τ φ w β t Z₀ N -
        (2 * Fintype.card n * ‖β‖ * (d * (d - 1)) + 2 * Fintype.card n ^ 2 * ‖t‖ * d) / N *
          ((k * N : ℕ) : ℝ) ^ d ≤
      cubeEnergy S b τ φ w β t Z₀ (k * N) := by
  have hΛ := Lattice.isCopies_hypercubicOpen (d := d) (le_refl (k * N))
  have hsurj : Function.Surjective fun p : (Fin d → Fin k) × (Fin d → Fin N) ↦
      hypercubicOpenBlock (le_refl (k * N)) p.1 p.2 :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hΛ.injective_vertex, by
      simp [mul_pow]⟩).surjective
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h1 := card_mul_sub_le_groundEnergyOn_interactionOp (β := fun _ ↦ β) (β₁ := fun _ ↦ β)
    (t := fun _ ↦ t) (t₁ := fun _ ↦ t) (d := uniformDiag φ w) (d₁ := uniformDiag φ w)
    (T := {x | ∀ e, x.2 e ∈ Z₀}) (T₁ := {x | ∀ e, x.2 e ∈ Z₀}) (h (k * N)).toIsUniform
    (h N).toIsUniform (h N).string_basis
    (h N).sign_mul_self hΛ (Lattice.isCopiesOfPlaquettes_hypercubicOpen le_rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (h _).isAdjoint_Urev (h _).isAdjoint_string (h _).isAdjoint_creation
    (h N).isInvertible (h N).isJWString (h N).isCAR (C₀ := 0) (neg_le_uniformDiag hw hφ)
    (fun x ↦ ?_) (h N).isAdjoint_Urev (h N).isAdjoint_string (h N).isAdjoint_creation
    (fun x hx i e ↦ hx _) ⟨(fun _ ↦ y₀, fun _ ↦ z₀), fun _ ↦ hz₀⟩
    ⟨(fun _ ↦ y₀, fun _ ↦ z₀), fun _ ↦ hz₀⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at h1
    refine le_trans (sub_le_sub_left ?_ _) h1
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_left (card_hypercubicOpenSquare_sub_le (d := d) hN hk)
      (show 0 ≤ 2 * Fintype.card n * ‖β‖ by positivity)
    have h3 := mul_le_mul_of_nonneg_left (card_hypercubicOpenLink_sub_le hN k d)
      (show 0 ≤ 2 * (Fintype.card n : ℝ) ^ 2 * ‖t‖ by positivity)
    refine le_trans (le_of_eq ?_) ((add_le_add h2 h3).trans (le_of_eq ?_)) <;> ring
  · rw [add_zero, uniformDiag]
    simp only [uniformDiag]
    rw [sum_add_distrib, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine add_le_add ?_ (le_of_eq ?_)
    · refine le_trans (le_of_eq ?_) (sum_le_univ_sum_of_nonneg
        (s := univ.image (hypercubicOpenBlockLink (d := d) (le_refl (k * N)))) fun e ↦ hφ _)
      rw [sum_image hΛ.injective_link.injOn]
    · exact Fintype.sum_bijective _ ⟨hΛ.injective_vertex, hsurj⟩ _ _ fun _ ↦ rfl

/-- The energy per site is bounded below. -/
theorem neg_mul_le_cubeEnergy [Nonempty Y] (L : ℕ) :
    -((w₀ + (Fintype.card n * ‖β‖ * (d * (d - 1)) + 2 * Fintype.card n ^ 2 * ‖t‖ * d)) *
        (L : ℝ) ^ d) ≤ cubeEnergy S b τ φ w β t Z₀ L := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine le_csInf (nonempty_groundEnergyOn ⟨(fun _ ↦ y₀, fun _ ↦ z₀), fun _ ↦ hz₀⟩) ?_
  rintro _ ⟨Ψ, ⟨-, hΨ⟩, rfl⟩
  have h1 := sub_mul_le_of_isBoundedBy (neg_le_uniformDiag hw hφ) (.sum univ fun k _ ↦
    isBoundedBy_interactionOp (plaq := hypercubicOpenSquare) (β := fun _ ↦ β) (t := fun _ ↦ t)
      (h L).isAdjoint_Urev (h L).isAdjoint_string (h L).isAdjoint_creation
      (fun e ↦ ((h L).link e).symm ▸ (h L).isInvertible)
      (fun v ↦ ((h L).matter v).symm ▸ (h L).isJWString)
      (fun v ↦ ((h L).matter v).symm ▸ (h L).isCAR) k) Ψ
  rw [hΨ, Complex.one_re, mul_one] at h1
  refine le_trans ?_ h1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_left (card_hypercubicOpenSquare_le L d)
    (show 0 ≤ 2 * Fintype.card n * ‖β‖ by positivity)
  have h3 := mul_le_mul_of_nonneg_left (card_hypercubicOpenLink_le L d)
    (show 0 ≤ 2 * (Fintype.card n : ℝ) ^ 2 * ‖t‖ by positivity)
  linarith

/-- **The energy density of a gauge theory with fermions in infinite volume.** The ground state
energies `E(L)` on the open hypercubic lattices divided by `L^d` converge, and the limit `e`
satisfies `e ≤ E(L)/L^d ≤ e + (2 r |β| d (d - 1) + 2 r² |t| d)/L` for every `L ≥ 1`, `r` the
dimension of the representation of the link variable. -/
theorem exists_tendsto_cubeEnergy (hφ0 : φ z₀ = 0) (hw0 : w y₀ = 0) :
    ∃ e, Tendsto (fun L : ℕ ↦ cubeEnergy S b τ φ w β t Z₀ L / (L : ℝ) ^ d) atTop (𝓝 e) ∧
      ∀ L : ℕ, 0 < L → e ≤ cubeEnergy S b τ φ w β t Z₀ L / (L : ℝ) ^ d ∧
        cubeEnergy S b τ φ w β t Z₀ L / (L : ℝ) ^ d ≤ e +
          (2 * Fintype.card n * ‖β‖ * (d * (d - 1)) + 2 * Fintype.card n ^ 2 * ‖t‖ * d) / L := by
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨e, he, hle⟩ := exists_tendsto_div_pow (neg_mul_le_cubeEnergy h hφ hw hz₀)
    fun k L M hk ↦ cubeEnergy_le_mul (β := β) (t := t) h hφ hw hz₀ hφ0 hw0 hk
  refine ⟨e, he, fun L hL ↦ ⟨hle L hL, ?_⟩⟩
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have h1 : Tendsto (fun k : ℕ ↦ cubeEnergy S b τ φ w β t Z₀ (k * L) / ((k * L : ℕ) : ℝ) ^ d) atTop
      (𝓝 e) := he.comp (tendsto_id.atTop_mul_const' hL)
  rw [← sub_le_iff_le_add]
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkL : (0 : ℝ) < ((k * L : ℕ) : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.mul_pos hk hL)) d
  rw [le_div_iff₀ hkL]
  refine le_trans (le_of_eq ?_) (mul_sub_le_cubeEnergy (β := β) (t := t) h hφ hw hz₀ hL hk)
  rw [Nat.cast_mul, mul_pow]
  field_simp

end Cube

end GaugeSystem

end LGT
