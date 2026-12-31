/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.Contraction
import LGTLean.Realization.FermionGaussian.PairingAdjoint

/-!
# Projecting some of the modes onto a pairing state

Let the modes be `m ⊕ k`, and let `ω = V Ω V†` be the unnormalized projector of the modes `k` onto
the pairing state `|B⟩ = exp(Σ B_{ij} c†_i c†_j) |Ω⟩`. Then

`ω |Ψ⟩ = ⟨B|Ψ⟩ ⊠ |B⟩`

(`LGT.FermionFock.bond_apply`), where `⟨B|Ψ⟩` is the contraction of the modes `k`
(`LGT.FermionFock.contract`). So the state in which the modes `k` are left in the state `|B⟩` and
the contracted state of the modes `m` differ by a factor `|B⟩` only, and their norms by the
constant `⟨B|B⟩`. The projection of `ω |Ψ⟩` onto the vacuum of the modes `k` is `⟨B|Ψ⟩ ⊠ |Ω⟩`
(`LGT.FermionFock.emptyProj_prodVec_gaussianState`). Changes of the modes `k` pass from `|Ψ⟩` to
`|B⟩` (`LGT.FermionFock.contract_secondQ`).

This file mentions no gauge theory; it belongs in QICLean with the Fock space.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appd`, lines 446–453 and
476–492; Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 154–178.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] in
/-- **The products `x ⊠ y` span the Fock space of two sets of modes.** -/
theorem span_prodVec [Finite m] [Finite k] :
    Submodule.span ℂ (Set.range fun p : Fock m × Fock k ↦ prodVec p.1 p.2) = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
  induction v using cdag_induction with
  | h1 => exact Submodule.subset_span ⟨(1, 1), prodVec_one_one⟩
  | hadd x y hx hy => exact Submodule.add_mem _ hx hy
  | hsmul r x hx => exact Submodule.smul_mem _ _ hx
  | hcdag a x hx =>
    have h : Submodule.span ℂ (Set.range fun p : Fock m × Fock k ↦ prodVec p.1 p.2) ≤
        (Submodule.span ℂ (Set.range fun p : Fock m × Fock k ↦ prodVec p.1 p.2)).comap
          (cdag a) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      rcases a with a | b
      · exact Submodule.subset_span ⟨(cdag a x, y), (cdag_inl_prodVec a x y).symm⟩
      · exact Submodule.subset_span ⟨(parity x, cdag b y), (cdag_inr_prodVec b x y).symm⟩
    exact h hx

omit [DecidableEq m] [DecidableEq k] in
/-- Vectors with the same inner products with all products `x ⊠ y` are equal. -/
theorem ext_fockInner_prodVec {v w : Fock (m ⊕ k)}
    (h : ∀ x y, fockInner (m ⊕ k) (prodVec x y) v = fockInner (m ⊕ k) (prodVec x y) w) :
    v = w := by
  classical
  refine ext_fockInner fun u ↦ ?_
  have hu : u ∈ Submodule.span ℂ (Set.range fun p : Fock m × Fock k ↦ prodVec p.1 p.2) :=
    (span_prodVec (m := m) (k := k)) ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hx
    exact h x y
  | zero => simp
  | add _ _ _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
  | smul r _ _ h1 => simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, h1]

/-- **A change of modes within each of two sets of modes** acts on the factors. -/
theorem secondQ_fromBlocks_prodVec (U : Matrix m m ℂ) (W : Matrix k k ℂ) (x : Fock m)
    (y : Fock k) :
    secondQ (fromBlocks U 0 0 W) (prodVec x y) = prodVec (secondQ U x) (secondQ W y) := by
  have h1 : (toLin' (fromBlocks U 0 0 W)).comp (inlLin m k) =
      (inlLin m k).comp (toLin' U) := by
    refine LinearMap.ext fun f ↦ ?_
    change fromBlocks U 0 0 W *ᵥ Sum.elim f 0 = Sum.elim (U *ᵥ f) (0 : k → ℂ)
    simp [fromBlocks_mulVec]
  have h2 : (toLin' (fromBlocks U 0 0 W)).comp (inrLin m k) =
      (inrLin m k).comp (toLin' W) := by
    refine LinearMap.ext fun f ↦ ?_
    change fromBlocks U 0 0 W *ᵥ Sum.elim 0 f = Sum.elim (0 : m → ℂ) (W *ᵥ f)
    simp [fromBlocks_mulVec]
  simp only [secondQ_apply, prodVec_apply, map_mul]
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, h1, h2]

/-- The second quantization of the zero matrix is the projector onto the vacuum. -/
theorem secondQ_zero_apply {n : Type*} [Fintype n] [DecidableEq n] (y : Fock n) :
    secondQ (0 : Matrix n n ℂ) y = fockInner n 1 y • 1 := by
  have h : ∀ a, c a (secondQ (0 : Matrix n n ℂ) y) = 0 := fun a ↦ by
    rw [c_secondQ_apply]
    simp
  rw [eq_smul_one_of_forall_c h]
  congr 1
  rw [← secondQ_apply_one (0 : Matrix n n ℂ), fockInner_secondQ_left, secondQ_apply_one,
    conjTranspose_zero, ← mul_apply_eq_comp, ← secondQ_mul, Matrix.mul_zero]
  conv_rhs => rw [← secondQ_apply_one (0 : Matrix n n ℂ), fockInner_secondQ_left,
    conjTranspose_zero]

/-- **The projection of the modes `k` onto their vacuum** is the contraction with the vacuum. -/
theorem emptyProj_range_inr_apply (Ψ : Fock (m ⊕ k)) :
    emptyProj (Set.range (Sum.inr : k → m ⊕ k)) Ψ = prodVec (contract 1 Ψ) (1 : Fock k) := by
  have hM : offDiag (Set.range (Sum.inr : k → m ⊕ k)) = fromBlocks 1 0 0 0 := by
    ext (i | i) (j | j) <;> simp [offDiag, diagonal_apply, Matrix.one_apply]
  refine ext_fockInner_prodVec fun x y ↦ ?_
  rw [← fockInner_emptyProj_left, emptyProj, hM, secondQ_fromBlocks_prodVec, secondQ_one,
    secondQ_zero_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, fockInner_prodVec,
    fockInner_contract, one_apply_eq_self, smul_eq_mul, mul_comm]
  congr 1
  exact star_fockInner _ _

/-- **A pairing operator of the modes `k` acts on the second factor.** -/
theorem gaussianOp_inr_prodVec (B : Matrix k k ℂ) (x : Fock m) (y : Fock k) :
    gaussianOp (fromBlocks 0 0 0 B) (prodVec x y) = prodVec x (gaussianOp B y) := by
  have hq : ∀ x y, quadratic (fromBlocks 0 0 0 B : Matrix (m ⊕ k) (m ⊕ k) ℂ) (prodVec x y) =
      prodVec x (quadratic B y) := fun x y ↦ by
    have hp : parity (parity x) = x := by
      rw [← mul_apply_eq_comp, parity_mul_self, one_apply_eq_self]
    simp [pairingOf_apply, LinearMap.sum_apply, mul_apply_eq_comp, cdag_inr_prodVec, hp]
  have hpow : ∀ (i : ℕ) (y : Fock k),
      (quadratic (fromBlocks 0 0 0 B : Matrix (m ⊕ k) (m ⊕ k) ℂ) ^ i) (prodVec x y) =
        prodVec x ((quadratic B ^ i) y) := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih => intro y; rw [pow_succ, pow_succ, mul_apply_eq_comp, hq, ih, mul_apply_eq_comp]
  obtain ⟨a, ha⟩ := isNilpotent_pairingOf id id (fromBlocks 0 0 0 B : Matrix (m ⊕ k) (m ⊕ k) ℂ)
  obtain ⟨b, hb⟩ := isNilpotent_pairingOf id id B
  rw [gaussianOp, gaussianOp, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_max_left a b) ha),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_max_right a b) hb)]
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpow, ← Rat.cast_smul_eq_qsmul ℂ, ← Rat.cast_smul_eq_qsmul ℂ, map_smul]

/-- **Projecting the modes `k` onto the pairing state `|B⟩`**: `V Ω V† |Ψ⟩ = ⟨B|Ψ⟩ ⊠ |B⟩`, where
`V = exp(Σ B_{ij} c†_i c†_j)` creates the pairs of the modes `k`, `V†` is its adjoint and `Ω` the
projector onto the states with the modes `k` empty. Source: arXiv:1710.11013, lines 446–453. -/
theorem bond_apply (B : Matrix k k ℂ) {V' : Module.End ℂ (Fock (m ⊕ k))}
    (hV' : ∀ u v, fockInner (m ⊕ k)
        (gaussianOp (fromBlocks 0 0 0 B : Matrix (m ⊕ k) (m ⊕ k) ℂ) u) v =
      fockInner (m ⊕ k) u (V' v)) (Ψ : Fock (m ⊕ k)) :
    (gaussianOp (fromBlocks 0 0 0 B : Matrix (m ⊕ k) (m ⊕ k) ℂ) *
        emptyProj (Set.range (Sum.inr : k → m ⊕ k)) * V' :
        Module.End ℂ (Fock (m ⊕ k))) Ψ =
      prodVec (contract (gaussianState B) Ψ) (gaussianState B) := by
  have h : contract (1 : Fock k) (V' Ψ) = contract (gaussianState B) Ψ :=
    ext_fockInner fun x ↦ by
      rw [fockInner_contract, fockInner_contract, ← hV', gaussianOp_inr_prodVec]
      rfl
  rw [mul_apply_eq_comp, mul_apply_eq_comp, emptyProj_range_inr_apply, h, gaussianOp_inr_prodVec]
  rfl

/-- The projection of `x ⊠ |B⟩` onto the vacuum of the modes `k`. Source: arXiv:1507.08837,
`globPEPS`, lines 174–178. -/
theorem emptyProj_prodVec_gaussianState (B : Matrix k k ℂ) (x : Fock m) :
    emptyProj (Set.range (Sum.inr : k → m ⊕ k)) (prodVec x (gaussianState B)) = prodVec x 1 := by
  rw [emptyProj_range_inr_apply]
  congr 2
  refine ext_fockInner fun u ↦ ?_
  rw [fockInner_contract, fockInner_prodVec, fockInner_one_gaussianState, mul_one]

/-- **Changes of modes under the contraction**: those of the contracted modes pass to the state
with which they are contracted. Source: arXiv:1710.11013, lines 476–492. -/
theorem contract_secondQ (U : Matrix m m ℂ) (W : Matrix k k ℂ) (ω : Fock k) (Ψ : Fock (m ⊕ k)) :
    contract ω (secondQ (fromBlocks U 0 0 W) Ψ) = secondQ U (contract (secondQ Wᴴ ω) Ψ) := by
  refine ext_fockInner fun x ↦ ?_
  rw [fockInner_contract, ← conjTranspose_conjTranspose (fromBlocks U 0 0 W),
    ← fockInner_secondQ_left, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
    secondQ_fromBlocks_prodVec, ← fockInner_contract, fockInner_secondQ_left,
    conjTranspose_conjTranspose]

namespace IsGaussian

variable {Ψ : Fock (m ⊕ k)} {ω : Fock k}

/-- **The norm of the state with the modes `k` projected onto `|ω⟩` and left in it**:
`‖⟨ω|Ψ⟩ ⊠ ω‖² = ‖Ψ‖² ‖ω‖⁴ √det((1 - Γ_in M_D)/2)`. Source: arXiv:1710.11013, `normcalc`,
`nrmtrace`, `overlap`, lines 504–522. -/
theorem fockInner_prodVec_contract_self (hΨ : IsGaussian Ψ) (hω : IsGaussian ω) :
    fockInner (m ⊕ k) (FermionFock.prodVec (FermionFock.contract ω Ψ) ω)
        (FermionFock.prodVec (FermionFock.contract ω Ψ) ω) =
      fockInner (m ⊕ k) Ψ Ψ * fockInner k ω ω ^ 2 *
        (Real.sqrt ((1 / 2 : ℂ) •
          (1 - covMajorana ω * (covSplit Ψ).toBlocks₂₂)).det.re : ℂ) := by
  have h := hΨ.contract_norm hω
  have hne : fockInner (m ⊕ k) Ψ Ψ * fockInner k ω ω ≠ 0 :=
    mul_ne_zero (fockInner_self_ne_zero hΨ.ne_zero) (fockInner_self_ne_zero hω.ne_zero)
  rw [div_eq_iff hne] at h
  rw [fockInner_prodVec, h]
  ring

end IsGaussian

end FermionFock

end LGT

end
