/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AbelianFlux
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Electric–magnetic duality of `ℤ_N` flux Hamiltonians

Let `B` be a matrix over `ℤ_N` whose rows are the links and whose columns are the plaquettes of a
lattice, the entry being the number of times the plaquette follows the link. The pure `ℤ_N` gauge
theory in the flux basis is

`H(B; a, b, t) = -Σ_e a_e (P_e + P_e†) - Σ_p b_p (ω^{t_p} W_p + ω^{-t_p} W_p†)`,

with `P_e |l⟩ = ω^{l_e} |l⟩`, `ω = e^{2πi/N}`, and `W_p` the shift of the fluxes by the column `p`
of `B`. The phases `t` are a magnetic background, 't Hooft's twist. A Hamiltonian preserves the
span of the flux configurations `B n + l₀`, the *flux sector* of `l₀`.

This file proves that **the theory of `B` with the couplings `(a, b)` and the twist `t` on the flux
sector of `l₀` is unitarily equivalent to the theory of the transposed matrix with the couplings
`(b, a)` and the twist `-l₀` on the flux sector of `t`**: electric and magnetic terms are
exchanged, and so are electric flux sectors and magnetic twists. The unitary is

`|c⟩ ↦ Σ_n ω^{-⟨n, c - t⟩} |B n + l₀⟩`

up to normalization. For the plaquettes of a lattice in `d` dimensions, the transposed matrix is
the lattice whose links are the plaquettes. In three dimensions this is again a cubic lattice; the
self-duality is in `LGTLean/Examples/CubicSelfDuality.lean`.

The `ℤ_N` Hamiltonian is that of Zohar, Cirac and Reznik, arXiv:1503.02312v2, Section on `ℤ_N`
(lines 815–880), which states the self-duality in `3 + 1` dimensions (lines 1046–1050) without
proof. Sectors and twists follow G. 't Hooft, *A property of electric and magnetic flux in
non-Abelian gauge theories*, Nucl. Phys. B 153 (1979) 141.

## Main definitions

* `LGT.FluxDuality.hamiltonian` — the Hamiltonian `H(B; a, b, t)`.
* `LGT.FluxDuality.sector` — the flux sector of `l₀`.
* `LGT.FluxDuality.dualityMap` — the duality map.
* `LGT.FluxDuality.UnitarilyEquivalent` — unitary equivalence of operators on subspaces.

## Main results

* `LGT.FluxDuality.hamiltonian_comp_dualityMap` — the duality map intertwines the Hamiltonians.
* `LGT.FluxDuality.exists_mulVec_eq_iff` — the image of `B` is the annihilator of the kernel of
  the transposed matrix.
* `LGT.FluxDuality.sum_conj_dualityMap_mul` — it is a multiple of an isometry on the flux sector.
* `LGT.FluxDuality.unitarilyEquivalent_transpose` — the duality.
* `LGT.FluxDuality.unitarilyEquivalent_self` — self-duality, when the transposed matrix is the
  negative of the matrix up to a relabelling of the links.
* `LGT.FluxDuality.UnitarilyEquivalent.finrank_eigenspace_inf` — unitarily equivalent operators
  have the same eigenvalues with multiplicities.
-/

open Matrix ZMod Finset
open scoped ComplexConjugate

noncomputable section

namespace LGT

namespace FluxDuality

open AbelianFlux

variable {N : ℕ} [NeZero N] {E P : Type*}

/-- `ω^x`, `ω = e^{2πi/N}`. -/
local notation "ω" => (stdAddChar (N := N))

section Defs

variable [Fintype E] [Fintype P]

/-- **The pure `ℤ_N` gauge Hamiltonian in the flux basis** with electric couplings `a`, magnetic
couplings `b` and a magnetic background `t`:
`-Σ_e a_e (P_e + P_e†) - Σ_p b_p (ω^{t_p} W_p + ω^{-t_p} W_p†)`. Source: arXiv:1503.02312v2, the
Hamiltonian of `ℤ_N` (line 865), with `a = λ/2`, `b = 1/2`, `t = 0`. -/
def hamiltonian (B : Matrix E P (ZMod N)) (a : E → ℂ) (b : P → ℂ) (t : P → ZMod N) :
    Module.End ℂ ((E → ZMod N) →₀ ℂ) :=
  -(diagEnd fun l ↦ ∑ e, a e * (ω (l e) + ω (-l e))) -
    ∑ p, b p • (ω (t p) • raise (fun e ↦ B e p) + ω (-t p) • lower fun e ↦ B e p)

/-- **The flux sector of `l₀`**: the span of the flux configurations `B n + l₀`, which the
plaquette operators reach from `l₀`. -/
def sector (B : Matrix E P (ZMod N)) (l₀ : E → ZMod N) : Submodule ℂ ((E → ZMod N) →₀ ℂ) :=
  Finsupp.supported ℂ ℂ (Set.range fun n : P → ZMod N ↦ B *ᵥ n + l₀)

/-- The image `Σ_n ω^{-⟨n, c - t⟩} |B n + l₀⟩` of the flux configuration `c` of the dual theory. -/
def dualityVec [DecidableEq P] (B : Matrix E P (ZMod N)) (l₀ : E → ZMod N) (t c : P → ZMod N) :
    (E → ZMod N) →₀ ℂ :=
  ∑ n : P → ZMod N, Finsupp.single (B *ᵥ n + l₀) (ω (n ⬝ᵥ (t - c)))

/-- **The duality map** `|c⟩ ↦ Σ_n ω^{-⟨n, c - t⟩} |B n + l₀⟩`, from the flux configurations of
the plaquettes to those of the links. -/
def dualityMap [DecidableEq P] (B : Matrix E P (ZMod N)) (l₀ : E → ZMod N) (t : P → ZMod N) :
    ((P → ZMod N) →₀ ℂ) →ₗ[ℂ] ((E → ZMod N) →₀ ℂ) :=
  Finsupp.linearCombination ℂ (dualityVec B l₀ t)

end Defs

variable [Fintype E] [Fintype P] [DecidableEq P] (B : Matrix E P (ZMod N))
  (a : E → ℂ) (b : P → ℂ) (l₀ : E → ZMod N) (t : P → ZMod N)

omit [Fintype E] in
@[simp]
theorem dualityMap_single (c : P → ZMod N) (z : ℂ) :
    dualityMap B l₀ t (Finsupp.single c z) = z • dualityVec B l₀ t c :=
  Finsupp.linearCombination_single _ _ _

/-! ### The intertwining relation -/

omit [Fintype E] in
/-- A plaquette operator multiplies the image of `|c⟩` by `ω^{c_p - t_p}`. -/
theorem raise_dualityVec (c : P → ZMod N) (p : P) :
    raise (fun e ↦ B e p) (dualityVec B l₀ t c) = ω (c p - t p) • dualityVec B l₀ t c := by
  simp only [dualityVec, map_sum, raise_single, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  refine Fintype.sum_equiv (Equiv.addRight (Pi.single p 1)) _ _ fun n ↦ ?_
  have h : B *ᵥ n + l₀ + (fun e ↦ B e p) = B *ᵥ (n + Pi.single p 1) + l₀ := by
    rw [mulVec_add, mulVec_single_one]
    exact add_right_comm _ _ _
  rw [h, Equiv.coe_addRight, ← AddChar.map_add_eq_mul, add_dotProduct, single_one_dotProduct,
    Pi.sub_apply]
  congr 2
  ring

omit [Fintype E] in
theorem lower_dualityVec (c : P → ZMod N) (p : P) :
    lower (fun e ↦ B e p) (dualityVec B l₀ t c) = ω (-(c p - t p)) • dualityVec B l₀ t c := by
  have h := congrArg (lower fun e ↦ B e p) (raise_dualityVec B l₀ t c p)
  rw [← mul_apply_eq_comp, lower_mul_raise, one_apply_eq_self, _root_.map_smul] at h
  conv_rhs => rw [h]
  rw [smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_smul]

omit [Fintype E] in
/-- The electric operator `P_e` maps the image of `|c⟩` to that of the shifted configuration. -/
theorem diagEnd_dualityVec (c : P → ZMod N) (e : E) :
    (diagEnd fun l : E → ZMod N ↦ ω (l e)) (dualityVec B l₀ t c) =
      ω (l₀ e) • dualityVec B l₀ t (c - B e) := by
  simp only [dualityVec, map_sum, diagEnd_single, Finset.smul_sum, Finsupp.smul_single,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Pi.add_apply, mulVec,
    dotProduct_comm (B e), sub_sub_eq_add_sub, add_sub_right_comm, dotProduct_add]
  congr 1
  ring

omit [Fintype E] in
theorem diagEnd_neg_dualityVec (c : P → ZMod N) (e : E) :
    (diagEnd fun l : E → ZMod N ↦ ω (-l e)) (dualityVec B l₀ t c) =
      ω (-l₀ e) • dualityVec B l₀ t (c + B e) := by
  simp only [dualityVec, map_sum, diagEnd_single, Finset.smul_sum, Finsupp.smul_single,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Pi.add_apply, mulVec,
    dotProduct_comm (B e), ← sub_sub, dotProduct_sub n (t - c)]
  congr 1
  ring

/-- The Hamiltonian on the image of `|c⟩`: the electric terms shift `c`, the magnetic terms are
diagonal. -/
theorem hamiltonian_dualityVec (c : P → ZMod N) :
    hamiltonian B a b t (dualityVec B l₀ t c) =
      -(∑ e, a e • (ω (l₀ e) • dualityVec B l₀ t (c - B e) +
        ω (-l₀ e) • dualityVec B l₀ t (c + B e))) -
        (∑ p, b p * (ω (c p) + ω (-c p))) • dualityVec B l₀ t c := by
  have hd : (diagEnd fun l : E → ZMod N ↦ ∑ e, a e * (ω (l e) + ω (-l e))) (dualityVec B l₀ t c) =
      ∑ e, a e • (ω (l₀ e) • dualityVec B l₀ t (c - B e) +
        ω (-l₀ e) • dualityVec B l₀ t (c + B e)) := by
    simp only [← diagEnd_dualityVec, ← diagEnd_neg_dualityVec]
    ext l
    simp only [diagEnd_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.add_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hp : ∀ p, b p • (ω (t p) • raise (fun e ↦ B e p) (dualityVec B l₀ t c) +
      ω (-t p) • lower (fun e ↦ B e p) (dualityVec B l₀ t c)) =
        (b p * (ω (c p) + ω (-c p))) • dualityVec B l₀ t c := fun p ↦ by
    rw [raise_dualityVec, lower_dualityVec, smul_smul, smul_smul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← add_smul, smul_smul, add_sub_cancel,
      show -t p + -(c p - t p) = -c p by ring]
  simp only [hamiltonian, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.add_apply, hd, hp, ← Finset.sum_smul]

omit [DecidableEq P] in
/-- The Hamiltonian of the transposed matrix on the flux configuration `|c⟩` of the plaquettes. -/
theorem hamiltonian_transpose_single (c : P → ZMod N) :
    hamiltonian Bᵀ b a (-l₀) (Finsupp.single c 1) =
      -Finsupp.single c (∑ p, b p * (ω (c p) + ω (-c p))) -
        ∑ e, a e • (ω (-l₀ e) • Finsupp.single (c + B e) 1 +
          ω (l₀ e) • Finsupp.single (c - B e) 1) := by
  simp only [hamiltonian, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.add_apply, diagEnd_single, mul_one, raise_single,
    lower_single, Pi.neg_apply, neg_neg]
  rfl

/-- **Electric–magnetic duality**: the duality map intertwines the Hamiltonian of `B` with
couplings `(a, b)` and twist `t` with the Hamiltonian of the transposed matrix with couplings
`(b, a)` and twist `-l₀`. -/
theorem hamiltonian_comp_dualityMap :
    hamiltonian B a b t ∘ₗ dualityMap B l₀ t =
      dualityMap B l₀ t ∘ₗ hamiltonian Bᵀ b a (-l₀) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  change hamiltonian B a b t (dualityMap B l₀ t (Finsupp.single c 1)) =
    dualityMap B l₀ t (hamiltonian Bᵀ b a (-l₀) (Finsupp.single c 1))
  rw [dualityMap_single, one_smul, hamiltonian_dualityVec, hamiltonian_transpose_single]
  simp only [map_sub, map_neg, map_sum, map_add, _root_.map_smul, dualityMap_single, one_smul]
  rw [neg_sub_left, neg_sub_left, add_comm,
    Finset.sum_congr rfl fun e _ ↦ congrArg (a e • ·) (add_comm (ω (l₀ e) • _) _)]

/-! ### The flux sectors -/

/-- The number of plaquette configurations with `B k = 0`. -/
def kerCard : ℕ :=
  Fintype.card {k : P → ZMod N // B *ᵥ k = 0}

omit [NeZero N] [Fintype E] [DecidableEq P] in
theorem mem_sector_iff {ψ : (E → ZMod N) →₀ ℂ} :
    ψ ∈ sector B l₀ ↔ ∀ l, ψ l ≠ 0 → ∃ n, B *ᵥ n + l₀ = l := by
  simp only [sector, Finsupp.mem_supported, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    Set.mem_range]

omit [Fintype E] in
theorem dualityMap_mem_sector (ψ : (P → ZMod N) →₀ ℂ) : dualityMap B l₀ t ψ ∈ sector B l₀ := by
  rw [dualityMap, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun n _ ↦
    Finsupp.single_mem_supported _ _ ⟨n, rfl⟩

/-- Characters are orthogonal: `Σ_n ω^{⟨n, v⟩} = N^{|P|} δ_{v0}`. -/
theorem sum_stdAddChar_dotProduct (v : P → ZMod N) :
    ∑ n : P → ZMod N, ω (n ⬝ᵥ v) = if v = 0 then (N : ℂ) ^ Fintype.card P else 0 := by
  let ψ : AddChar (P → ZMod N) ℂ :=
    { toFun := fun n ↦ ω (n ⬝ᵥ v)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun n m ↦ by rw [add_dotProduct, AddChar.map_add_eq_mul] }
  have h := AddChar.sum_eq_ite ψ
  have h₀ : ψ = 0 ↔ v = 0 := by
    refine ⟨fun h ↦ funext fun p ↦ ?_, fun h ↦ by ext n; simp [ψ, h]⟩
    have hp : ω (Pi.single p 1 ⬝ᵥ v) = 1 := DFunLike.congr_fun h (Pi.single p 1)
    rw [single_one_dotProduct, ← AddChar.map_zero_eq_one ω] at hp
    exact injective_stdAddChar hp
  change ∑ n, ψ n = _
  rw [h]
  simp [h₀, ZMod.card]

omit [DecidableEq P] in
/-- **The image of a matrix over `ℤ_N` is the annihilator of the kernel of the transposed
matrix.** -/
theorem exists_mulVec_eq_iff (l : E → ZMod N) :
    (∃ n, B *ᵥ n = l) ↔ ∀ A, Bᵀ *ᵥ A = 0 → A ⬝ᵥ l = 0 := by
  classical
  constructor
  · rintro ⟨n, rfl⟩ A hA
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, zero_dotProduct]
  · intro h
    by_contra hn
    have h₁ : ∑ n : P → ZMod N, ∑ A : E → ZMod N, ω (A ⬝ᵥ (B *ᵥ n - l)) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        rw [sum_stdAddChar_dotProduct, ite_eq_right]
        exact fun h₀ ↦ hn ⟨n, sub_eq_zero.mp h₀⟩
    have h₂ : ∀ A : E → ZMod N, ∑ n : P → ZMod N, ω (A ⬝ᵥ (B *ᵥ n - l)) =
        if Bᵀ *ᵥ A = 0 then (N : ℂ) ^ Fintype.card P else 0 := fun A ↦ by
      have h₃ : ∀ n : P → ZMod N, ω (A ⬝ᵥ (B *ᵥ n - l)) =
          ω (n ⬝ᵥ Bᵀ *ᵥ A) * ω (-(A ⬝ᵥ l)) := fun n ↦ by
        rw [← AddChar.map_add_eq_mul, dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose,
          dotProduct_comm n, sub_eq_add_neg]
      simp only [h₃, ← Finset.sum_mul, sum_stdAddChar_dotProduct]
      split_ifs with hA
      · rw [h A hA, neg_zero, AddChar.map_zero_eq_one, mul_one]
      · rw [zero_mul]
    rw [Finset.sum_comm] at h₁
    simp only [h₂] at h₁
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero,
      Finset.card_eq_zero] at h₁
    refine h₁.elim (fun h₀ ↦ ?_) (pow_ne_zero _ (NeZero.ne _))
    exact Finset.filter_eq_empty_iff.mp h₀ (Finset.mem_univ 0) (mulVec_zero _)

/-- The images of the flux configurations of a sector are orthogonal, with one norm. -/
theorem sum_conj_dualityVec_mul [DecidableEq E] (c c' : P → ZMod N)
    (hc' : ∃ m, Bᵀ *ᵥ m + t = c') :
    ∑ l, conj (dualityVec B l₀ t c l) * dualityVec B l₀ t c' l =
      if c = c' then (N : ℂ) ^ Fintype.card P * kerCard B else 0 := by
  obtain ⟨m, rfl⟩ := hc'
  have h₁ : ∀ c l, dualityVec B l₀ t c l =
      ∑ n : P → ZMod N, if B *ᵥ n + l₀ = l then ω (n ⬝ᵥ (t - c)) else 0 := fun c l ↦ by
    simp only [dualityVec, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h₂ : ∀ n n' : P → ZMod N, ∀ u v : ℂ,
      ∑ l, conj (if B *ᵥ n + l₀ = l then u else 0) * (if B *ᵥ n' + l₀ = l then v else 0) =
        if B *ᵥ (n' - n) = 0 then conj u * v else 0 := fun n n' u v ↦ by
    rw [Finset.sum_eq_single (B *ᵥ n + l₀) (fun l _ hl ↦ by simp [Ne.symm hl])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [mulVec_sub, sub_eq_zero]
  have h₃ : ∀ n k : P → ZMod N, B *ᵥ k = 0 →
      conj (ω (n ⬝ᵥ (t - c))) * ω ((n + k) ⬝ᵥ (t - (Bᵀ *ᵥ m + t))) =
        ω (n ⬝ᵥ (c - (Bᵀ *ᵥ m + t))) := fun n k hk ↦ by
    have hz : k ⬝ᵥ Bᵀ *ᵥ m = 0 := by
      rw [dotProduct_mulVec, vecMul_transpose, hk, zero_dotProduct]
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [dotProduct_sub, dotProduct_add, add_dotProduct, hz]
    ring
  calc _ = ∑ n : P → ZMod N, ∑ n' : P → ZMod N, if B *ᵥ (n' - n) = 0 then
        conj (ω (n ⬝ᵥ (t - c))) * ω (n' ⬝ᵥ (t - (Bᵀ *ᵥ m + t))) else 0 := by
        simp only [h₁, map_sum, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n' _ ↦ h₂ _ _ _ _
    _ = ∑ n : P → ZMod N, ∑ k : P → ZMod N, if B *ᵥ k = 0 then
        ω (n ⬝ᵥ (c - (Bᵀ *ᵥ m + t))) else 0 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Equiv.sum_comp (Equiv.addLeft n)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Equiv.coe_addLeft, add_sub_cancel_left]
        split_ifs with hk
        · exact h₃ n k hk
        · rfl
    _ = _ := by
        have hk : ∀ z : ℂ, (∑ k : P → ZMod N, if B *ᵥ k = 0 then z else 0) = z * kerCard B :=
          fun z ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, kerCard,
              Fintype.card_subtype]
        simp only [hk, ← Finset.sum_mul, sum_stdAddChar_dotProduct, sub_eq_zero, ite_mul, zero_mul]

/-- **The duality is a multiple of an isometry on the flux sector** of the dual theory. -/
theorem sum_conj_dualityMap_mul [DecidableEq E] (ψ : (P → ZMod N) →₀ ℂ)
    {φ : (P → ZMod N) →₀ ℂ} (hφ : φ ∈ sector Bᵀ t) :
    ∑ l, conj (dualityMap B l₀ t ψ l) * dualityMap B l₀ t φ l =
      (N : ℂ) ^ Fintype.card P * kerCard B * ∑ c, conj (ψ c) * φ c := by
  have h₁ : ∀ (ψ : (P → ZMod N) →₀ ℂ) l,
      dualityMap B l₀ t ψ l = ∑ c, ψ c * dualityVec B l₀ t c l := fun ψ l ↦ by
    rw [dualityMap, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  simp only [h₁, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single c]
  · have h : ∀ l, conj (ψ c * dualityVec B l₀ t c l) * (φ c * dualityVec B l₀ t c l) =
        conj (ψ c) * φ c * (conj (dualityVec B l₀ t c l) * dualityVec B l₀ t c l) := fun l ↦ by
      rw [map_mul]
      ring
    simp only [h, ← Finset.mul_sum]
    by_cases hc : φ c = 0
    · simp [hc]
    · rw [sum_conj_dualityVec_mul B l₀ t c c ((mem_sector_iff _ _).mp hφ c hc), ite_eq_left rfl]
      ring
  · intro c' _ hne
    have h : ∀ l, conj (ψ c * dualityVec B l₀ t c l) * (φ c' * dualityVec B l₀ t c' l) =
        conj (ψ c) * φ c' * (conj (dualityVec B l₀ t c l) * dualityVec B l₀ t c' l) := fun l ↦ by
      rw [map_mul]
      ring
    simp only [h, ← Finset.mul_sum]
    by_cases hc : φ c' = 0
    · simp [hc]
    · rw [sum_conj_dualityVec_mul B l₀ t c c' ((mem_sector_iff _ _).mp hφ c' hc),
        ite_eq_right (Ne.symm hne), mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The duality is injective on the flux sector of the dual theory. -/
theorem eq_zero_of_dualityMap_eq_zero {φ : (P → ZMod N) →₀ ℂ} (hφ : φ ∈ sector Bᵀ t)
    (h : dualityMap B l₀ t φ = 0) : φ = 0 := by
  classical
  have h₁ := sum_conj_dualityMap_mul B l₀ t φ hφ
  have hN : (N : ℂ) ^ Fintype.card P * kerCard B ≠ 0 := by
    have : Nonempty {k : P → ZMod N // B *ᵥ k = 0} := ⟨⟨0, mulVec_zero _⟩⟩
    exact mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [h] at h₁
  simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h₁
  have h₂ := (mul_eq_zero.mp h₁.symm).resolve_left hN
  simp only [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _, Finset.mem_univ,
    true_implies, Complex.normSq_eq_zero] at h₂
  exact Finsupp.ext h₂

/-! ### The flux sectors are invariant -/

omit [NeZero N] [Fintype E] [DecidableEq P] in
theorem raise_mem_sector {ψ : (E → ZMod N) →₀ ℂ} (h : ψ ∈ sector B l₀) (p : P) :
    raise (fun e ↦ B e p) ψ ∈ sector B l₀ := by
  classical
  rw [← Finsupp.sum_single ψ, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun l hl ↦ ?_
  obtain ⟨n, hn⟩ := (mem_sector_iff _ _).mp h l (Finsupp.mem_support_iff.mp hl)
  rw [raise_single]
  refine Finsupp.single_mem_supported _ _ ⟨n + Pi.single p 1, ?_⟩
  change B *ᵥ (n + Pi.single p 1) + l₀ = _
  rw [mulVec_add, mulVec_single_one, add_right_comm, hn]
  rfl

omit [NeZero N] [Fintype E] [DecidableEq P] in
theorem lower_mem_sector {ψ : (E → ZMod N) →₀ ℂ} (h : ψ ∈ sector B l₀) (p : P) :
    lower (fun e ↦ B e p) ψ ∈ sector B l₀ := by
  classical
  rw [← Finsupp.sum_single ψ, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun l hl ↦ ?_
  obtain ⟨n, hn⟩ := (mem_sector_iff _ _).mp h l (Finsupp.mem_support_iff.mp hl)
  rw [lower_single]
  refine Finsupp.single_mem_supported _ _ ⟨n - Pi.single p 1, ?_⟩
  change B *ᵥ (n - Pi.single p 1) + l₀ = _
  rw [mulVec_sub, mulVec_single_one, sub_add_eq_add_sub, hn]
  rfl

omit [DecidableEq P] in
/-- **The Hamiltonian preserves the flux sectors.** -/
theorem hamiltonian_mem_sector {ψ : (E → ZMod N) →₀ ℂ} (h : ψ ∈ sector B l₀) :
    hamiltonian B a b t ψ ∈ sector B l₀ := by
  simp only [hamiltonian, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.add_apply]
  refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (raise_mem_sector B l₀ h p))
      (Submodule.smul_mem _ _ (lower_mem_sector B l₀ h p))))
  rw [mem_sector_iff] at h ⊢
  refine fun l hl ↦ h l fun h₀ ↦ hl ?_
  rw [diagEnd_apply, h₀, mul_zero]

/-! ### Unitary equivalence on invariant subspaces -/

section Equivalence

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- **Unitary equivalence of two operators on invariant subspaces**: a linear equivalence of the
subspace `S` with the subspace `S'` which preserves the inner product and intertwines `H` on `S`
with `H'` on `S'`. -/
def UnitarilyEquivalent (H : Module.End ℂ (X →₀ ℂ)) (S : Submodule ℂ (X →₀ ℂ))
    (H' : Module.End ℂ (Y →₀ ℂ)) (S' : Submodule ℂ (Y →₀ ℂ)) : Prop :=
  ∃ U : S ≃ₗ[ℂ] S',
    (∀ φ χ : S, H φ = χ ↔ H' (U φ) = U χ) ∧
      ∀ φ χ : S, ∑ y, conj ((U φ : Y →₀ ℂ) y) * (U χ : Y →₀ ℂ) y =
        ∑ x, conj ((φ : X →₀ ℂ) x) * (χ : X →₀ ℂ) x

namespace UnitarilyEquivalent

variable {H : Module.End ℂ (X →₀ ℂ)} {S : Submodule ℂ (X →₀ ℂ)}
  {H' : Module.End ℂ (Y →₀ ℂ)} {S' : Submodule ℂ (Y →₀ ℂ)}
  {H'' : Module.End ℂ (Z →₀ ℂ)} {S'' : Submodule ℂ (Z →₀ ℂ)}

theorem symm (h : UnitarilyEquivalent H S H' S') : UnitarilyEquivalent H' S' H S := by
  obtain ⟨U, h₁, h₂⟩ := h
  refine ⟨U.symm, fun φ χ ↦ ?_, fun φ χ ↦ ?_⟩
  · simpa using (h₁ (U.symm φ) (U.symm χ)).symm
  · simpa using (h₂ (U.symm φ) (U.symm χ)).symm

theorem trans (h : UnitarilyEquivalent H S H' S') (h' : UnitarilyEquivalent H' S' H'' S'') :
    UnitarilyEquivalent H S H'' S'' := by
  obtain ⟨U, h₁, h₂⟩ := h
  obtain ⟨V, h₃, h₄⟩ := h'
  exact ⟨U.trans V, fun φ χ ↦ (h₁ φ χ).trans (h₃ _ _), fun φ χ ↦ (h₄ _ _).trans (h₂ φ χ)⟩

/-- An injective linear map of `S` onto `S'` which intertwines the operators and multiplies the
inner product by a positive constant gives a unitary equivalence. -/
theorem of_linearMap {T : (X →₀ ℂ) →ₗ[ℂ] (Y →₀ ℂ)} (hT : H' ∘ₗ T = T ∘ₗ H)
    (hS : ∀ φ ∈ S, H φ ∈ S) (hTS : ∀ φ ∈ S, T φ ∈ S')
    (hle : Module.finrank ℂ S' ≤ Module.finrank ℂ S) {r : ℝ} (hr : 0 < r)
    (hin : ∀ φ ∈ S, ∀ χ ∈ S, ∑ y, conj (T φ y) * T χ y = r * ∑ x, conj (φ x) * χ x) :
    UnitarilyEquivalent H S H' S' := by
  let s : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hs : conj s * s * r = 1 := by
    have h := Real.mul_self_sqrt hr.le
    have h₀ := (Real.sqrt_pos.mpr hr).ne'
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    field_simp
    linear_combination -h
  let f : S →ₗ[ℂ] S' := (s • T).restrict fun φ hφ ↦ Submodule.smul_mem _ _ (hTS φ hφ)
  have hf : ∀ φ : S, (f φ : Y →₀ ℂ) = s • T φ := fun _ ↦ rfl
  have hin' : ∀ φ χ : S, ∑ y, conj ((f φ : Y →₀ ℂ) y) * (f χ : Y →₀ ℂ) y =
      ∑ x, conj ((φ : X →₀ ℂ) x) * (χ : X →₀ ℂ) x := fun φ χ ↦ by
    have h : ∀ y, conj ((f φ : Y →₀ ℂ) y) * (f χ : Y →₀ ℂ) y =
        conj s * s * (conj (T φ y) * T χ y) := fun y ↦ by
      rw [hf, hf, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
      ring
    simp only [h, ← Finset.mul_sum]
    rw [hin φ φ.property χ χ.property, ← mul_assoc, hs, one_mul]
  have hinj : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun φ h ↦ by
    have h₂ := hin' φ φ
    rw [h] at h₂
    simp only [ZeroMemClass.coe_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero] at h₂
    have h₃ := h₂.symm
    simp only [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum, Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _, Finset.mem_univ,
      true_implies, Complex.normSq_eq_zero] at h₃
    exact Subtype.ext (Finsupp.ext h₃)
  let U := LinearEquiv.ofInjectiveOfFinrankEq f hinj
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hle)
  have hU : ∀ φ : S, H' (U φ) = U ⟨H φ, hS φ φ.property⟩ := fun φ ↦ by
    change H' (s • T φ) = s • T (H φ)
    rw [_root_.map_smul]
    exact congrArg (s • ·) (LinearMap.congr_fun hT φ)
  refine ⟨U, fun φ χ ↦ ?_, hin'⟩
  rw [hU, ← Subtype.ext_iff, U.injective.eq_iff, Subtype.ext_iff]

theorem finrank_eigenspace_inf_le (h : UnitarilyEquivalent H S H' S') (μ : ℂ) :
    Module.finrank ℂ ↥(Module.End.eigenspace H μ ⊓ S) ≤
      Module.finrank ℂ ↥(Module.End.eigenspace H' μ ⊓ S') := by
  obtain ⟨U, h₁, -⟩ := h
  have hmem : ∀ φ : ↥(Module.End.eigenspace H μ ⊓ S),
      (U ⟨φ, φ.property.2⟩ : Y →₀ ℂ) ∈ Module.End.eigenspace H' μ ⊓ S' := fun φ ↦ by
    let ξ : S := ⟨φ, φ.property.2⟩
    have hξ : H ξ = (μ • ξ : S) := Module.End.mem_eigenspace_iff.mp φ.property.1
    have h : H' (U ξ) = U (μ • ξ) := (h₁ ξ (μ • ξ)).mp hξ
    rw [_root_.map_smul] at h
    exact ⟨Module.End.mem_eigenspace_iff.mpr h, (U ξ).property⟩
  let g : ↥(Module.End.eigenspace H μ ⊓ S) →ₗ[ℂ] ↥(Module.End.eigenspace H' μ ⊓ S') :=
    LinearMap.codRestrict _ (S'.subtype ∘ₗ U.toLinearMap ∘ₗ Submodule.inclusion inf_le_right) hmem
  refine LinearMap.finrank_le_finrank_of_injective (f := g) fun φ χ h ↦ ?_
  have h₀ : (U ⟨φ, φ.property.2⟩ : Y →₀ ℂ) = U ⟨χ, χ.property.2⟩ :=
    congrArg (fun ξ ↦ ξ.val) h
  have h₂ := U.injective (Subtype.ext h₀)
  exact Subtype.ext (Subtype.mk.inj h₂)

/-- **Unitarily equivalent operators have the same eigenvalues with multiplicities.** -/
theorem finrank_eigenspace_inf (h : UnitarilyEquivalent H S H' S') (μ : ℂ) :
    Module.finrank ℂ ↥(Module.End.eigenspace H μ ⊓ S) =
      Module.finrank ℂ ↥(Module.End.eigenspace H' μ ⊓ S') :=
  le_antisymm (h.finrank_eigenspace_inf_le μ) (h.symm.finrank_eigenspace_inf_le μ)

end UnitarilyEquivalent

end Equivalence

/-! ### Relabelling and charge conjugation -/

variable (N E) in
/-- **Charge conjugation** `|l⟩ ↦ |-l⟩`. -/
def chargeConj : ((E → ZMod N) →₀ ℂ) ≃ₗ[ℂ] ((E → ZMod N) →₀ ℂ) :=
  Finsupp.domLCongr (Equiv.neg _)

omit [Fintype E] [NeZero N] [DecidableEq P] in
theorem chargeConj_mem_sector {ψ : (E → ZMod N) →₀ ℂ} (h : ψ ∈ sector B l₀) :
    chargeConj N E ψ ∈ sector B (-l₀) := by
  rw [mem_sector_iff] at h ⊢
  intro l hl
  obtain ⟨n, hn⟩ := h (-l) hl
  exact ⟨-n, by rw [mulVec_neg, ← neg_add, hn, neg_neg]⟩

omit [DecidableEq P] in
theorem finrank_sector_transpose_le :
    Module.finrank ℂ (sector Bᵀ t) ≤ Module.finrank ℂ (sector B l₀) := by
  classical
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (dualityMap B l₀ t).restrict fun φ _ ↦ dualityMap_mem_sector B l₀ t φ) ?_
  exact (injective_iff_map_eq_zero _).mpr fun φ h ↦
    Subtype.ext (eq_zero_of_dualityMap_eq_zero B l₀ t φ.property (congrArg Subtype.val h))

omit [DecidableEq P] in
/-- The dimension of the flux sector does not change under duality. -/
theorem finrank_sector_transpose :
    Module.finrank ℂ (sector Bᵀ t) = Module.finrank ℂ (sector B l₀) := by
  refine le_antisymm (finrank_sector_transpose_le B l₀ t)
    (le_trans ?_ (finrank_sector_transpose_le Bᵀ t (-l₀)))
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (chargeConj N E).toLinearMap.restrict fun ψ hψ ↦ chargeConj_mem_sector B l₀ hψ) ?_
  exact fun ψ φ h ↦ Subtype.ext ((chargeConj N E).injective (congrArg Subtype.val h))

/-- **Electric–magnetic duality**: the theory of the transposed matrix with couplings `(b, a)` and
the magnetic background `-l₀`, on the flux sector of `t`, is unitarily equivalent to the theory of
`B` with couplings `(a, b)` and the magnetic background `t`, on the flux sector of `l₀`. -/
theorem unitarilyEquivalent_transpose [DecidableEq E] :
    UnitarilyEquivalent (hamiltonian Bᵀ b a (-l₀)) (sector Bᵀ t)
      (hamiltonian B a b t) (sector B l₀) := by
  have : Nonempty {k : P → ZMod N // B *ᵥ k = 0} := ⟨⟨0, mulVec_zero _⟩⟩
  refine .of_linearMap (T := dualityMap B l₀ t) (r := (N : ℝ) ^ Fintype.card P * kerCard B)
    (hamiltonian_comp_dualityMap B a b l₀ t) (fun φ ↦ hamiltonian_mem_sector Bᵀ b a t (-l₀))
    (fun φ _ ↦ dualityMap_mem_sector B l₀ t φ) (finrank_sector_transpose B l₀ t).ge
    (mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) _) (Nat.cast_pos.mpr Fintype.card_pos))
    fun φ _ χ hχ ↦ ?_
  rw [sum_conj_dualityMap_mul B l₀ t φ hχ]
  push_cast
  rfl

omit [DecidableEq P] in
/-- Reversing all plaquettes reverses the magnetic background. -/
theorem hamiltonian_neg_matrix : hamiltonian (-B) a b t = hamiltonian B a b (-t) := by
  have h₁ : ∀ p, raise (𝕜 := ℂ) (fun e ↦ (-B) e p) = lower fun e ↦ B e p := fun p ↦
    Finsupp.lhom_ext fun l z ↦ by
      rw [raise_single, lower_single, sub_eq_add_neg]
      rfl
  have h₂ : ∀ p, lower (𝕜 := ℂ) (fun e ↦ (-B) e p) = raise fun e ↦ B e p := fun p ↦
    Finsupp.lhom_ext fun l z ↦ by
      rw [raise_single, lower_single, ← sub_neg_eq_add]
      rfl
  simp only [hamiltonian, h₁, h₂, Pi.neg_apply, neg_neg, add_comm]

omit [NeZero N] [Fintype E] [DecidableEq P] in
theorem sector_neg_matrix : sector (-B) l₀ = sector B l₀ := by
  refine congrArg _ (Set.ext fun l ↦ ⟨?_, ?_⟩) <;>
  · rintro ⟨n, rfl⟩
    exact ⟨-n, by simp [mulVec_neg, neg_mulVec]⟩

section Relabel

variable {E' P' : Type*} [Fintype E'] [Fintype P'] (σ : E' ≃ E) (τ : P' ≃ P)

variable (N) in
/-- The relabelling `|l⟩ ↦ |l ∘ σ⟩` of the links. -/
def relabel : ((E → ZMod N) →₀ ℂ) ≃ₗ[ℂ] ((E' → ZMod N) →₀ ℂ) :=
  Finsupp.domLCongr (Equiv.arrowCongr σ.symm (Equiv.refl _))

omit [NeZero N] [Fintype E] [Fintype E'] in
@[simp]
theorem relabel_single (l : E → ZMod N) (z : ℂ) :
    relabel N σ (Finsupp.single l z) = Finsupp.single (l ∘ σ) z :=
  Finsupp.domLCongr_single _ _ _

omit [DecidableEq P] in
/-- **Relabelling links and plaquettes** is a unitary equivalence. -/
theorem unitarilyEquivalent_submatrix [DecidableEq E] [DecidableEq E'] :
    UnitarilyEquivalent (hamiltonian B a b t) (sector B l₀)
      (hamiltonian (B.submatrix σ τ) (a ∘ σ) (b ∘ τ) (t ∘ τ))
      (sector (B.submatrix σ τ) (l₀ ∘ σ)) := by
  have hv : ∀ n : P' → ZMod N, B.submatrix σ τ *ᵥ n + l₀ ∘ σ =
      (B *ᵥ (n ∘ τ.symm) + l₀) ∘ σ := fun n ↦ by
    rw [submatrix_mulVec_equiv]
    rfl
  have hap : ∀ (ψ : (E → ZMod N) →₀ ℂ) l, relabel N σ ψ (l ∘ σ) = ψ l := fun ψ l ↦ by
    change ψ ((l ∘ σ) ∘ σ.symm) = ψ l
    congr 1
    funext e
    simp
  have hmem : ∀ ψ : (E → ZMod N) →₀ ℂ, ψ ∈ sector B l₀ ↔
      relabel N σ ψ ∈ sector (B.submatrix σ τ) (l₀ ∘ σ) := fun ψ ↦ by
    simp only [mem_sector_iff, hv]
    constructor
    · intro h l hl
      obtain ⟨n, hn⟩ := h (l ∘ σ.symm) hl
      refine ⟨n ∘ τ, ?_⟩
      have hn' : (n ∘ τ) ∘ τ.symm = n := by ext; simp
      rw [hn', hn]
      ext
      simp
    · intro h l hl
      obtain ⟨n, hn⟩ := h (l ∘ σ) (by rwa [hap])
      exact ⟨n ∘ τ.symm, σ.surjective.injective_comp_right hn⟩
  refine .of_linearMap (T := (relabel N σ).toLinearMap) (r := 1) ?_
    (fun ψ ↦ hamiltonian_mem_sector B a b l₀ t) (fun ψ ↦ (hmem ψ).mp) ?_ one_pos fun φ _ χ _ ↦ ?_
  · refine Finsupp.lhom_ext fun l z ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, relabel_single, hamiltonian,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.add_apply, diagEnd_single, raise_single, lower_single, map_sub, map_neg, map_sum,
      map_add, _root_.map_smul, Function.comp_apply]
    congr 1
    · congr 2
      exact congrArg (· * z) (Equiv.sum_comp σ fun e ↦ a e * (ω (l e) + ω (-l e)))
    · exact Equiv.sum_comp τ fun p ↦ b p • (ω (t p) •
        Finsupp.single ((l + fun e ↦ B e p) ∘ σ) z +
          ω (-t p) • Finsupp.single ((l - fun e ↦ B e p) ∘ σ) z)
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := (relabel N σ).symm.toLinearMap.restrict fun ψ hψ ↦ (hmem _).mpr ?_) ?_
    · simpa using hψ
    · exact fun ψ φ h ↦ Subtype.ext ((relabel N σ).symm.injective (congrArg Subtype.val h))
  · rw [Complex.ofReal_one, one_mul]
    refine (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun l ↦ ?_).symm
    change _ = conj (relabel N σ φ (l ∘ σ)) * relabel N σ χ (l ∘ σ)
    rw [hap, hap]

end Relabel

omit P [Fintype P] [DecidableEq P] B b t in
/-- **Self-duality**: when the transposed matrix is the negative of the matrix up to a relabelling
`J` of the links, the theory with couplings `(a, b)` and magnetic background `t` in the flux
sector of `l₀` is unitarily equivalent to the theory of the same matrix with the couplings
exchanged, and with the flux sector and the magnetic background exchanged. -/
theorem unitarilyEquivalent_self [DecidableEq E] (B : Matrix E E (ZMod N)) (J : E ≃ E)
    (hJ : Bᵀ = -B.submatrix J J) (a b : E → ℂ) (l₀ t : E → ZMod N) :
    UnitarilyEquivalent (hamiltonian B (b ∘ J.symm) (a ∘ J.symm) (l₀ ∘ J.symm))
      (sector B (t ∘ J.symm)) (hamiltonian B a b t) (sector B l₀) := by
  have h₁ := unitarilyEquivalent_transpose B a b l₀ t
  have h₂ := unitarilyEquivalent_submatrix B (b ∘ J.symm) (a ∘ J.symm) (t ∘ J.symm)
    (l₀ ∘ J.symm) J J
  have hc : ∀ {A : Type _} (f : E → A), (f ∘ J.symm) ∘ J = f := fun f ↦ by ext; simp
  rw [hJ, hamiltonian_neg_matrix, sector_neg_matrix, neg_neg] at h₁
  rw [hc, hc, hc, hc] at h₂
  exact h₂.trans h₁

end FluxDuality

end LGT
