/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2HalfGenerators
import LGTLean.Realization.FermionFockInner
import LGTLean.Realization.FermionMatter

/-!
# A site of two-colour fermions

A site of fermions with two colours, `0 = r` and `1 = g`, is the site of `LGT.FermionFock` for
the colours `Fin 2`: its operators `c_a`, `c†_a`, the parity, the second quantization and the
matter structure are those of that file, with the canonical anticommutation relations and the
transformation of the modes proved there for any number of colours. This is the matter of the
`SU(2)` gauge theories of the sources, `SU(2)` acting through `D`, and also of `U(2)`.

The Fock space is `Λ(ℂ²) = ℂ ⊕ ℂ² ⊕ ℂ`. This file gives its occupation basis indexed by the three
sectors (`LGT.SU2Fermion.siteBasis`): the empty state, the one-particle states `|a⟩ = c†_a |Ω⟩`, and
the pair `|rg⟩ = c†_r c†_g |Ω⟩`. On it, with `ε = [[0, 1], [-1, 0]]`,

* `c†_a |Ω⟩ = |a⟩`, `c†_a |b⟩ = ε_{ab} |rg⟩`, `c†_a |rg⟩ = 0`;
* `c_a |Ω⟩ = 0`, `c_a |b⟩ = δ_{ab} |Ω⟩`, `c_a |rg⟩ = Σ_b ε_{ab} |b⟩`;
* a matrix `M` acts by `1`, `M` and `det M` on the three sectors, so the site carries the
  representation `1 ⊕ D ⊕ det D` of the gauge group.

The colour charges `Q^α = ½ Σ_{ab} c†_a (σ_α)_{ab} c_b` satisfy `(Q^α)² = ¼ (n_r - n_g)²` for every
`α`.

Sources: Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines 61–72 (two colours, `Q^α`) and
line 107 (`(Q^α)² = ¼ (n_r - n_g)²`); Zohar and Burrello, arXiv:1409.3085v2, lines 143–175 (the
transformation of the matter).

## Main definitions

* `LGT.SU2Fermion.Site` — the Fock space of two colours.
* `LGT.SU2Fermion.siteBasis` — the occupation basis of the site, by sectors.
* `LGT.SU2Fermion.siteOccupation` — the number of fermions of a basis state.
* `LGT.SU2Fermion.charge` — the colour charges `Q^α`.

## Main results

* `LGT.SU2Fermion.chargeMatrix_siteBasis` — the site carries the representation `1 ⊕ D ⊕ det D`.
* `LGT.SU2Fermion.basisInner_siteBasis` — `siteBasis` is orthonormal for the inner product of the
  Fock space, so `c†_a` is the adjoint of `c_a` in it.
* `LGT.SU2Fermion.charge_sq` — `(Q^α)² = ¼ (n_r - n_g)²`.
-/

open Matrix

noncomputable section

namespace LGT

namespace SU2Fermion

open FermionFock
open SU2Half (ε)

/-- The Fock space of a site of two-colour fermions. -/
abbrev Site : Type :=
  Fock (Fin 2)

/-- The occupied colours of the three sectors of the site: none, one, and both. -/
def sectorEquiv : Unit ⊕ Fin 2 ⊕ Unit ≃ Finset (Fin 2) where
  toFun := Sum.elim (fun _ ↦ ∅) (Sum.elim (fun a ↦ {a}) fun _ ↦ Finset.univ)
  invFun s := if s = ∅ then .inl () else if s = {0} then .inr (.inl 0) else
    if s = {1} then .inr (.inl 1) else .inr (.inr ())
  left_inv := by decide
  right_inv := by decide

/-- **The occupation basis of the site by sectors**: the empty state (`Sum.inl ()`), the
one-particle states of the two colours (`Sum.inr (Sum.inl a)`) and the pair `c†_0 c†_1 |Ω⟩`
(`Sum.inr (Sum.inr ())`). It is the basis `LGT.FermionFock.basis`. -/
def siteBasis : Module.Basis (Unit ⊕ Fin 2 ⊕ Unit) ℂ Site :=
  (basis (Fin 2)).reindex sectorEquiv.symm

theorem siteBasis_empty (u : Unit) : siteBasis (.inl u) = 1 := by
  rw [siteBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  exact basis_empty

theorem siteBasis_single (a : Fin 2) : siteBasis (.inr (.inl a)) = cdag a 1 := by
  rw [siteBasis, Module.Basis.reindex_apply, Equiv.symm_symm, cdag_apply, mul_one]
  exact basis_singleton a

theorem siteBasis_pair (u : Unit) : siteBasis (.inr (.inr u)) = cdag 0 (cdag 1 1) := by
  rw [siteBasis, Module.Basis.reindex_apply, Equiv.symm_symm, cdag_apply, cdag_apply, mul_one]
  change basis (Fin 2) Finset.univ = _
  have h : ((Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl : Fin 2 → Fin 2) = id := by
    refine (Finset.orderEmbOfFin_unique rfl (fun _ ↦ Finset.mem_univ _) strictMono_id).symm
  rw [basis_eq]
  change (List.ofFn fun i : Fin 2 ↦ ExteriorAlgebra.ι ℂ (Pi.single
    ((Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl i) 1 : Fin 2 → ℂ)).prod = _
  simp only [h, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-! ### The operators on the basis -/

@[simp]
theorem cdag_siteBasis_empty (a : Fin 2) (u : Unit) :
    cdag a (siteBasis (.inl u)) = siteBasis (.inr (.inl a)) := by
  rw [siteBasis_empty, siteBasis_single]

@[simp]
theorem cdag_siteBasis_single (a b : Fin 2) :
    cdag a (siteBasis (.inr (.inl b))) = ε a b • siteBasis (.inr (.inr ())) := by
  have h (a : Fin 2) : cdag a (cdag a (1 : Site)) = 0 := LinearMap.congr_fun (cdag_mul_self a) 1
  have h' : cdag 1 (cdag 0 (1 : Site)) = -cdag 0 (cdag 1 1) :=
    eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (cdag_cdag 1 0) 1)
  rw [siteBasis_single, siteBasis_pair]
  fin_cases a <;> fin_cases b <;> simp [ε, h, h']

@[simp]
theorem cdag_siteBasis_pair (a : Fin 2) (u : Unit) : cdag a (siteBasis (.inr (.inr u))) = 0 := by
  rw [siteBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  exact cdag_basis_of_mem (Finset.mem_univ a)

@[simp]
theorem c_siteBasis_empty (a : Fin 2) (u : Unit) : c a (siteBasis (.inl u)) = 0 := by
  rw [siteBasis_empty, c_one]

@[simp]
theorem c_siteBasis_single (a b : Fin 2) :
    c a (siteBasis (.inr (.inl b))) = if a = b then siteBasis (.inl ()) else 0 := by
  rw [siteBasis_single, c_cdag_apply, c_one, map_zero, sub_zero, siteBasis_empty]

@[simp]
theorem c_siteBasis_pair (a : Fin 2) (u : Unit) :
    c a (siteBasis (.inr (.inr u))) = ∑ b, ε a b • siteBasis (.inr (.inl b)) := by
  simp only [siteBasis_pair, siteBasis_single, c_cdag_apply, c_one]
  fin_cases a <;> simp [ε]

@[simp]
theorem parity_siteBasis (x : Unit ⊕ Fin 2 ⊕ Unit) :
    parity (siteBasis x) = Sum.elim (fun _ ↦ (1 : ℂ)) (Sum.elim (fun _ ↦ -1) fun _ ↦ 1) x •
      siteBasis x := by
  have h (a : Fin 2) (v : Site) : parity (cdag a v) = -cdag a (parity v) := by
    rw [cdag_parity, neg_neg]
  rcases x with _ | a | _
  · simp [siteBasis_empty]
  · simp [siteBasis_single, h]
  · simp [siteBasis_pair, h]

/-- The number of fermions of a basis state: `0`, `1` and `2` on the three sectors. -/
def siteOccupation : Unit ⊕ Fin 2 ⊕ Unit → ℕ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) fun _ ↦ 2)

/-- The number of fermions is diagonal in the basis `siteBasis`. -/
theorem totalNumber_siteBasis (x : Unit ⊕ Fin 2 ⊕ Unit) :
    totalNumber (Fin 2) (siteBasis x) = (siteOccupation x : ℂ) • siteBasis x := by
  rw [siteBasis, Module.Basis.reindex_apply, Equiv.symm_symm, totalNumber_basis]
  congr 2
  rcases x with _ | a | _ <;> simp [sectorEquiv, siteOccupation]

theorem secondQ_siteBasis_empty (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Unit) :
    secondQ M (siteBasis (.inl u)) = siteBasis (.inl u) := by
  rw [siteBasis_empty, secondQ_apply_one]

theorem secondQ_siteBasis_single (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) :
    secondQ M (siteBasis (.inr (.inl a))) = ∑ b, M b a • siteBasis (.inr (.inl b)) := by
  simp only [siteBasis_single, secondQ_cdag_apply, secondQ_apply_one]

/-- The pair is a singlet up to the determinant: `Λ(M) |rg⟩ = det M |rg⟩`. -/
theorem secondQ_siteBasis_pair (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Unit) :
    secondQ M (siteBasis (.inr (.inr u))) = M.det • siteBasis (.inr (.inr u)) := by
  have h (x : Site) : secondQ M (cdag 0 x) = ∑ b, M b 0 • cdag b (secondQ M x) :=
    secondQ_cdag_apply M 0 x
  rw [siteBasis_pair, h, ← siteBasis_single, secondQ_siteBasis_single]
  simp [Matrix.det_fin_two, ε]
  module

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ)

/-- **The fermion site carries `1 ⊕ D ⊕ det D`**: in the basis `siteBasis`, the gauge
transformation `g` acts by `1` on the empty state, by `D(g)` on the one-particle states and by
`det D(g)` on the pair. -/
theorem chargeMatrix_siteBasis (g : G) :
    (matter D).chargeMatrix siteBasis g =
      fromBlocks 1 0 0 (fromBlocks (D g) 0 0 (Matrix.of fun _ _ ↦ (D g).det)) := by
  have h (i j) : (matter D).chargeMatrix siteBasis g i j =
      siteBasis.repr (secondQ (D g) (siteBasis j)) i := by
    simp [Matter.chargeMatrix, LinearMap.toMatrixAlgEquiv_apply, matter, chargeHom]
  ext i (j | j | j) <;> rw [h]
  · rw [secondQ_siteBasis_empty]
    rcases i with i | i | i <;> simp
  · rw [secondQ_siteBasis_single]
    rcases i with i | i | i
    · simp
    · fin_cases i <;> simp
    · simp
  · rw [secondQ_siteBasis_pair]
    rcases i with i | i | i <;> simp

/-- The charge of the fermion site on the basis `siteBasis`. -/
theorem charge_siteBasis (g : G) (x : Unit ⊕ Fin 2 ⊕ Unit) :
    ((matter D).charge g : Module.End ℂ Site) (siteBasis x) =
      ∑ x', (matter D).chargeMatrix siteBasis g x' x • siteBasis x' :=
  Matter.charge_basis _ _ g x

/-- **The basis `siteBasis` is orthonormal** for the inner product of the Fock space. -/
theorem basisInner_siteBasis : ManyBody.basisInner siteBasis = fockInner (Fin 2) := by
  rw [fockInner_eq_basisInner, siteBasis, ManyBody.basisInner_reindex]

/-! ### The colour charges -/

/-- The colour charge `Q^α = ½ Σ_{ab} c†_a (σ_α)_{ab} c_b`. Source: arXiv:1505.04441, line 72. -/
def charge (α : Fin 3) : Module.End ℂ Site :=
  ∑ a, ∑ b, ((1 / 2 : ℂ) * SpinCover.pauli α a b) • (cdag a * c b)

/-- **`(Q^α)² = ¼ (n_r - n_g)²`** for every `α`. Source: arXiv:1505.04441, line 107. -/
theorem charge_sq (α : Fin 3) :
    charge α * charge α = (1 / 4 : ℂ) • ((number 0 - number 1) * (number 0 - number 1)) := by
  refine siteBasis.ext fun x ↦ ?_
  rcases x with _ | a | _
  · simp [charge, number]
  · fin_cases α <;> fin_cases a <;>
      simp [charge, number, SpinCover.pauli, Fin.sum_univ_two, smul_smul] <;>
      ring_nf <;> simp [Complex.I_sq]
  · fin_cases α <;>
      simp [charge, number, SpinCover.pauli, ε, Fin.sum_univ_two]

end SU2Fermion

end LGT

end
