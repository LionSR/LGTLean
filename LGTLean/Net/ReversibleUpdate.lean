/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockGates
import QICLean.ManyBody.Sites.PairSwapPermutation

/-!
# Updating several sites of a register by one gate

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`; the Hilbert space
has the basis `Config X = ∏ v, X v`. Let `F` be a map of the configurations. For a set `S` of sites,
`ManyBody.Reversible.write F S` replaces the labels `x v`, `v ∈ S`, by `F x v`, all computed from
the same `x`. Assume

* `ManyBody.Reversible.Reads F D`: the label `F x v` only depends on `x` in a set `D v ∋ v`;
* `ManyBody.Reversible.Triangular F rank`: `x v` is determined by `F x v` and the labels of `x` at
  the sites of smaller rank.

Then `write F S` is a bijection of the configurations for every `S`, and its permutation matrix is
supported in `⋃_{v ∈ S} D v`. So it is a single gate, if the gates of the circuit may act on this
region. The gate acts on superpositions of the basis vectors without phases, and no auxiliary sites
or measurements occur.

## Main definitions

* `ManyBody.Reversible.Implements U F`: the matrix `U` maps the basis vector `e_y` to `e_{F y}`.

## Main results

* `ManyBody.Reversible.Triangular.injective_write`: `write F S` is injective.
* `ManyBody.Reversible.Reads.write_union`: updates of two sets are done one after the other, if the
  sites updated last do not read those updated first.
* `ManyBody.Reversible.Reads.gate`: `write F S` is implemented by a circuit of depth at most one.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible

section Action

variable {n : Type*} [Fintype n] [DecidableEq n]
  {U W : Matrix n n ℂ} {F H : n → n}

/-- The matrix `U` maps the basis vector `e_y` to `e_{F y}`, without phases, written as
`Uᴴ f = f ∘ F` for all functions `f`. -/
def Implements (U : Matrix n n ℂ) (F : n → n) : Prop :=
  ∀ f : n → ℂ, Uᴴ *ᵥ f = f ∘ F

theorem implements_one : Implements (1 : Matrix n n ℂ) id := by
  intro f
  simp

omit [DecidableEq n] in
/-- If `U` implements `F` and `W` implements `H`, then `U W` implements `F ∘ H`. -/
theorem Implements.mul (hU : Implements U F) (hW : Implements W H) :
    Implements (U * W) (F ∘ H) := by
  intro f
  rw [conjTranspose_mul, ← mulVec_mulVec, hU f, hW]
  rfl

/-- If the unitary matrix `U` implements `F`, then `(U f) (F y) = f y`. -/
theorem Implements.apply (hU : Implements U F) (hu : U ∈ unitaryGroup n ℂ)
    (f : n → ℂ) (y : n) : (U *ᵥ f) (F y) = f y := by
  have h := hU (U *ᵥ f)
  rw [mulVec_mulVec, show Uᴴ * U = 1 from hu.1, one_mulVec] at h
  exact congrFun h.symm y

/-- A map that is implemented by a unitary matrix is a bijection. -/
theorem Implements.bijective (hU : Implements U F) (hu : U ∈ unitaryGroup n ℂ) :
    Function.Bijective F := by
  suffices h : Function.Injective F from ⟨h, Finite.surjective_of_injective h⟩
  intro x y h
  let f : n → ℂ := Pi.single x 1
  have he : f x = f y := by rw [← hU.apply hu f x, ← hU.apply hu f y, h]
  by_contra hxy
  simp [f, Ne.symm hxy] at he

/-- If the unitary matrix `U` implements `F` and `H` is a left inverse of `F`, then `Uᴴ` implements
`H`. -/
theorem Implements.adjoint (hU : Implements U F) (hu : U ∈ unitaryGroup n ℂ)
    (h : Function.LeftInverse H F) : Implements Uᴴ H := by
  intro f
  rw [conjTranspose_conjTranspose]
  funext z
  obtain ⟨y, rfl⟩ := (hU.bijective hu).surjective z
  rw [Function.comp_apply, h y, hU.apply hu]

end Action

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {Γ : QuantumCircuit.Geometry V}
  {F : Config X → Config X} {R S T : Finset V} {D : V → Finset V}

/-- The configuration `x` with the labels at the sites `v ∈ S` replaced by `F x v`, all computed
from the same `x`. -/
def write (F : Config X → Config X) (S : Finset V) (x : Config X) : Config X :=
  fun v ↦ if v ∈ S then F x v else x v

/-- The label `F x v` only depends on the labels of `x` at the sites of `D v`, and `v ∈ D v`. -/
structure Reads (F : Config X → Config X) (D : V → Finset V) : Prop where
  /-- A site belongs to its own set. -/
  self : ∀ v, v ∈ D v
  /-- Two configurations that agree on `D v` have the same new label at `v`. -/
  congr : ∀ (v : V) (x y : Config X), (∀ u ∈ D v, x u = y u) → F x v = F y v

/-- The label `x v` is determined by the new label `F x v` and the labels of `x` at the sites of
rank smaller than that of `v`. The rank has no relation to the order of the gates in a circuit. -/
def Triangular (F : Config X → Config X) (rank : V → ℕ) : Prop :=
  ∀ (v : V) (x y : Config X), (∀ u, rank u < rank v → x u = y u) → F x v = F y v → x v = y v

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
/-- For a triangular map `F` and every set `S`, the map `write F S` is injective. -/
theorem Triangular.injective_write {rank : V → ℕ} (hF : Triangular F rank) (S : Finset V) :
    Function.Injective (write F S) := by
  intro x y he
  have h (n : ℕ) (v : V) (hv : rank v < n) : x v = y v := by
    induction n generalizing v with
    | zero => omega
    | succ n ih =>
      have h := congrFun he v
      by_cases hs : v ∈ S
      · exact hF v x y (fun u hu ↦ ih u (by omega)) (by simpa only [write, hs, ↓reduceIte] using h)
      · simpa only [write, hs, ↓reduceIte] using h
  exact funext fun v ↦ h (rank v + 1) v (Nat.lt_succ_self _)

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
/-- If no site of `T` reads a site of `S`, then updating `S ∪ T` is updating first `S` and then
`T`. -/
theorem Reads.write_union (hF : Reads F D) (h : ∀ v ∈ T, Disjoint (D v) S) :
    write F (S ∪ T) = write F T ∘ write F S := by
  funext x v
  by_cases hv : v ∈ T
  · have he : F (write F S x) v = F x v :=
      hF.congr v _ _ fun u hu ↦ ite_eq_right (disjoint_left.1 (h v hv) hu)
    simp only [Function.comp_apply, write, mem_union, hv, or_true, ↓reduceIte, he]
  · simp [write, hv]

/-- Let the permutation `e` of the configurations change no label outside of `R`, and let the new
labels in `R` only depend on the labels in `R`. Then its permutation matrix is supported in `R`. -/
theorem perm_supported (e : Equiv.Perm (Config X)) (R : Finset V)
    (hfix : ∀ v ∉ R, ∀ x, e x v = x v)
    (hloc : ∀ (v : V), v ∈ R → ∀ x y, (∀ u ∈ R, x u = y u) → e x v = e y v) :
    e.permMatrix ℂ ∈ supportedOperators X R := by
  have ha (x y : Config X) : e.permMatrix ℂ x y = if e x = y then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  refine mem_supportedOperators_iff.2 ⟨?_, ?_⟩
  · rintro x y ⟨v, hv, h⟩
    rw [ha, ite_eq_right]
    exact fun he ↦ h ((hfix v hv x).symm.trans (congrFun he v))
  intro x y x' y' hx hy hc hc'
  have he : e x = y ↔ e x' = y' := by
    constructor
    · intro h
      funext v
      by_cases hv : v ∈ R
      · rw [← hloc v hv x x' hx, h, hy v hv]
      · rw [hfix v hv x', hc' v hv]
    · intro h
      funext v
      by_cases hv : v ∈ R
      · rw [hloc v hv x x' hx, h, hy v hv]
      · rw [hfix v hv x, hc v hv]
  simp only [ha, he]

/-- If `write F S` is a permutation of the configurations, its matrix is supported in
`⋃_{v ∈ S} D v`. -/
theorem Reads.write_supported (hD : Reads F D) (e : Equiv.Perm (Config X))
    (he : ∀ x, e x = write F S x) :
    (e.permMatrix ℂ)ᴴ ∈ supportedOperators X (S.biUnion D) := by
  apply star_mem
  apply perm_supported
  · intro v hv x
    have hn : v ∉ S := fun hs ↦ hv (mem_biUnion.2 ⟨v, hs, hD.self v⟩)
    rw [he]
    exact ite_eq_right hn
  intro v hv x y h
  rw [he, he]
  by_cases hs : v ∈ S
  · simp only [write, hs, ↓reduceIte]
    exact hD.congr v x y fun u hu ↦ h u (mem_biUnion.2 ⟨v, hs, hu⟩)
  · simpa only [write, hs, ↓reduceIte] using h v hv

variable [∀ v, Nonempty (X v)] {P : Finset V → Prop} {rank : V → ℕ}

/-- Let `F` be triangular, and let the circuit geometry `Γ` allow a gate of cost at most one on
every nonempty region with the property `P`. If `⋃_{v ∈ S} D v` has this property, then `write F S`
is implemented by a circuit on this region with depth and gate count at most one. -/
theorem Reads.gate (hD : Reads F D) (hF : Triangular F rank) (hΓ : HasBlocks Γ P)
    (hs : P (S.biUnion D)) :
    ∃ c : UnitaryCircuit Γ X, c.IsIn (S.biUnion D) ∧ c.depth ≤ 1 ∧ c.gateCount ≤ 1 ∧
      Implements c.op (write F S) := by
  rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · subst S
    refine ⟨UnitaryCircuit.id Γ X, isIn_id _, by simp, by simp, ?_⟩
    rw [op_id, show write F ∅ = id from funext fun x ↦ funext fun v ↦ by simp [write]]
    exact implements_one
  let e : Equiv.Perm (Config X) := Equiv.ofBijective (write F S)
    ⟨hF.injective_write S, Finite.surjective_of_injective (hF.injective_write S)⟩
  have hu := Unitary.star_mem (show e.permMatrix ℂ ∈ unitary (Matrix (Config X) (Config X) ℂ)
    from e.permMatrix_mem_unitaryGroup)
  obtain ⟨c, hc, ho, hd, hg⟩ := hΓ.single hs ⟨v, mem_biUnion.2 ⟨v, hv, hD.self v⟩⟩
    (hD.write_supported e fun _ ↦ rfl) hu
  refine ⟨c, hc, hd, hg, fun f ↦ ?_⟩
  rw [ho, conjTranspose_conjTranspose]
  exact permMatrix_mulVec e

end ManyBody.Reversible

end
