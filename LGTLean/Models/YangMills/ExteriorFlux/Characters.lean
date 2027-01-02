/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ExteriorFlux.Splitting
import LGTLean.Models.YangMills.ExteriorFlux.Minimum

/-!
# The centre characters and their least electric labels

Each irreducible label has a unique residue, and each residue has a unique
least label. This file connects the two maps to the action of the centre
in the wave-function convention of LGTLean. The normalization is that of
arXiv:hep-lat/0107007v2, (56)–(59).
-/

open Matrix Finset LGT.SpecialLinear LGT.CompactGroup
noncomputable section

namespace LGT.RepFunctions

variable {N k : ℕ}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "E₀" => fun i j : Fin N ↦ leftGen D₀ (tracelessUnit i j)

open YangMills

variable [NeZero N]

/-- The eigenvalue under a generator of the centre, as a group element. -/
def fluxPhase (x : ZMod N) : ℂˣ := Units.mk0 (rootN N ^ x.val) (pow_ne_zero _ rootN_ne_zero)

omit [NeZero N] in
theorem fluxPhase_val (x : ZMod N) :
    (fluxPhase x : ℂ) = rootN N ^ x.val := rfl

theorem fluxPhase_injective (N : ℕ) [NeZero N] : Function.Injective (@fluxPhase N) := by
  intro x y h
  exact ZMod.val_injective N (isPrimitiveRoot_rootN.pow_inj x.val_lt y.val_lt
    (congrArg (fun u : ℂˣ ↦ (u : ℂ)) h))

theorem fluxPhase_zero (N : ℕ) [NeZero N] : fluxPhase (0 : ZMod N) = 1 := by
  apply Units.ext
  simp [fluxPhase_val]

theorem fluxPhase_add (x y : ZMod N) : fluxPhase (x + y) = fluxPhase x * fluxPhase y := by
  apply Units.ext
  rw [Units.val_mul, fluxPhase_val, fluxPhase_val, fluxPhase_val, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (x.val + y.val) N, pow_add, pow_mul,
    isPrimitiveRoot_rootN.pow_eq_one, one_pow, mul_one]

theorem fluxPhase_neg (x : ZMod N) : fluxPhase (-x) = (fluxPhase x)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← fluxPhase_add, neg_add_cancel, fluxPhase_zero])

theorem fluxPhase_sub (x y : ZMod N) : fluxPhase (x - y) = fluxPhase x / fluxPhase y := by
  rw [sub_eq_add_neg, fluxPhase_add, fluxPhase_neg, div_eq_mul_inv]

theorem fluxPhase_sum {E : Type*} (s : Finset E) (x : E → ZMod N) :
    fluxPhase (∑ e ∈ s, x e) = ∏ e ∈ s, fluxPhase (x e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fluxPhase_zero]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, fluxPhase_add, ih]

variable {ι : Type*}

/-- Charge and energy data needed on a cut. This formulation retains the
quantitative penalty for a wrong irreducible label. -/
structure IsFluxMinimum (C : ι → ℝ) (q : ι → ZMod N) (A : ZMod N → ι) : Prop where
  right_inv : Function.RightInverse A q
  minimum : ∀ x, C (A x) = fluxCost x
  separation : ∀ J, J ≠ A (q J) → fluxCost (q J) + exteriorSeparation N (q J).val ≤ C J

variable {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))}
  {z₀ : specialUnitaryGroup (Fin N) ℂ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} {C : ι → ℝ}

/-- The exact residue in an arbitrary irreducible representation. -/
theorem existsUnique_central_residue (hz₀ : D₀ z₀ = rootN N • 1)
    (hb : IsIrrepBasis R b) (J : ι) :
    ∃! x : ZMod N, R.rep J z₀ = (fluxPhase x : ℂ) • 1 := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have hz := commute_of_rootN hz₀
  obtain ⟨a, ha, -⟩ := exists_centre_scalar hb hz J
  obtain ⟨i⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
  have hc : z₀ ^ N = 1 := by
    apply Subtype.ext
    change D₀ (z₀ ^ N) = D₀ 1
    rw [map_pow, hz₀, smul_pow, isPrimitiveRoot_rootN.pow_eq_one, one_pow, one_smul, map_one]
  have h : (a ^ N) • (1 : Matrix (d J) (d J) ℂ) = 1 := by
    rw [← one_pow (M := Matrix (d J) (d J) ℂ) N, ← smul_pow, ← ha, ← map_pow, hc, map_one, one_pow]
  have he : a ^ N = 1 := by simpa using congrFun (congrFun h i) i
  obtain ⟨l, hl, hil⟩ := (isPrimitiveRoot_rootN (N := N)).eq_pow_of_pow_eq_one he
  refine ⟨l, by dsimp only; rw [ha, fluxPhase_val, ZMod.val_natCast_of_lt hl, hil], ?_⟩
  intro y hy
  apply fluxPhase_injective
  apply Units.ext
  rw [fluxPhase_val (l : ZMod N), ZMod.val_natCast_of_lt hl, hil]
  simpa using congrFun (congrFun (hy.symm.trans ha) i) i

/-- All characters and least-energy labels simultaneously, for the actual
basis of matrix elements of the compact group. -/
theorem exists_flux_minimum (hz₀ : D₀ z₀ = rootN N • 1)
    (hb : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i) :
    ∃ (q : ι → ZMod N) (A : ZMod N → ι), IsFluxMinimum C q A ∧
      ∀ J, R.rep J z₀ = (fluxPhase (q J) : ℂ) • 1 := by
  choose q hq using fun J ↦ (existsUnique_central_residue hz₀ hb J).exists
  choose A ha hm using fun x : ZMod N ↦ exists_exterior_label x.val_lt.le hz₀ hb hT hC
  refine ⟨q, A, ⟨fun x ↦ ?_, hm, fun J hJ ↦ ?_⟩, hq⟩
  · exact (existsUnique_central_residue hz₀ hb (A x)).unique (hq _) (ha _)
  · exact exterior_label_separation (q J).val_lt hz₀ hb hT hC (ha (q J)) (hm (q J)) (hq J) hJ

end LGT.RepFunctions

end
