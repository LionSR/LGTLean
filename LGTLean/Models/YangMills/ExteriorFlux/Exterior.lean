/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.Sharp
import LGTLean.Models.QubitEmbedding.MinorDimension

/-!
# Identifying the exterior representation

The minimizing irreducible label in a prescribed character is equivalent
to the corresponding exterior power. Use Cauchy–Binet from QICLean and
linear independence of the minors from LGTLean's qubit embedding. With
the convention for wave functions in arXiv:1409.3085v2, lines 76–112, it is
the conjugated minor that transforms by the exterior representation on
the left. The minor labels are those of arXiv:2112.02090v1, eq:qr-suN.
-/

open Matrix Finset LGT.SpecialLinear LGT.CompactGroup
noncomputable section

namespace LGT.RepFunctions

variable {N k : ℕ}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "E₀" => fun i j : Fin N ↦ leftGen D₀ (tracelessUnit i j)


open LGT.QubitEmbedding Module

/-- The action of a special unitary matrix on the k-th exterior power. -/
def exteriorHom (N k : ℕ) :
    specialUnitaryGroup (Fin N) ℂ →* Matrix (CompoundIndex N k) (CompoundIndex N k) ℂ where
  toFun g := compoundMatrix k (specialUnitaryHom (Fin N) g)
  map_one' := by rw [map_one, compoundMatrix_one]
  map_mul' g h := by rw [map_mul, compoundMatrix_mul]

theorem exteriorHom_apply (I J : CompoundIndex N k) (g : specialUnitaryGroup (Fin N) ℂ) :
    exteriorHom N k g I J = (minor I J).val g := (minor_apply I J g).symm

theorem exteriorHom_unitary (g : specialUnitaryGroup (Fin N) ℂ) :
    exteriorHom N k g ∈ unitaryGroup _ ℂ :=
  compoundMatrix_mem_unitaryGroup k (specialUnitaryHom_mem g)

theorem card_compoundIndex (N k : ℕ) : Fintype.card (CompoundIndex N k) = N.choose k := by
  unfold CompoundIndex
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem linearIndependent_grade (hk : k < N) :
    LinearIndependent ℂ fun t : CompoundIndex N k × CompoundIndex N k ↦ minor t.1 t.2 :=
  linearIndependent_minor.comp (fun t ↦ ⟨⟨k, hk⟩, t⟩) (by intro a b h; simpa using h)

private theorem extract_grade (hk : k < N) (I J : CompoundIndex N k) :
    ∃ ℓ : Space D₀ →ₗ[ℂ] ℂ, ∀ U V : CompoundIndex N k,
      ℓ (minor U V) = if U = I ∧ V = J then 1 else 0 := by
  have h := linearIndependent_grade hk
  let p := Submodule.span ℂ
    (Set.range fun t : CompoundIndex N k × CompoundIndex N k ↦ minor t.1 t.2)
  let f : p →ₗ[ℂ] ℂ :=
    FunLike.evalLinearMap ℂ ((CompoundIndex N k × CompoundIndex N k) →₀ ℂ) (I, J) ∘ₗ h.repr
  obtain ⟨ℓ, hℓ⟩ := f.exists_extend
  refine ⟨ℓ, fun U V ↦ ?_⟩
  let u : p := ⟨minor U V, Submodule.subset_span ⟨(U, V), rfl⟩⟩
  have he : ℓ (minor U V) = f u := LinearMap.congr_fun hℓ u
  rw [he]
  simp [f, h.repr_eq_single (U, V) u rfl, Finsupp.single_apply, eq_comm]

theorem exteriorHom_irreducible (hk : k < N) :
    (mulVecRepresentation (exteriorHom N k)).IsIrreducible := by
  have : Nonempty (CompoundIndex N k) := Fintype.card_pos_iff.mp
    (by rw [card_compoundIndex]; exact Nat.choose_pos hk.le)
  obtain ⟨I⟩ := this
  have hI : Nonempty (CompoundIndex N k) := ⟨I⟩
  refine isIrreducible_of_forall_commute _ exteriorHom_unitary fun X hx ↦ ?_
  refine ⟨X I I, ?_⟩
  ext J K
  have he : ∑ U, X U K • minor I U = ∑ V, X I V • minor V K := by
    refine RepFunctions.ext fun g ↦ ?_
    have h := congrFun (congrFun (hx g) I) K
    simp only [Matrix.mul_apply, exteriorHom_apply] at h
    simp only [RepFunctions.sum_apply, smul_apply]
    simpa only [mul_comm (X _ _) _] using h
  obtain ⟨ℓ, hℓ⟩ := extract_grade hk I J
  have h := congrArg ℓ he
  simp only [map_sum, map_smul, hℓ, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases hk' : K = J
  · subst K
    simpa using h.symm
  simpa [hk', Ne.symm hk'] using h.symm

local notation "cmin" => fun I J ↦ conj specialUnitaryHom_mem (minor I J)

/-- The conjugate minors transform on the left in the exterior representation. -/
theorem leftHom_conj_minor (I J : CompoundIndex N k) (g : specialUnitaryGroup (Fin N) ℂ) :
    leftHom D₀ g (cmin I J) = ∑ U, exteriorHom N k g U I • cmin U J := by
  refine RepFunctions.ext fun h ↦ ?_
  simp only [leftHom_apply, leftTranslate_apply, conj_apply, RepFunctions.sum_apply, smul_apply,
    ← exteriorHom_apply, map_mul, Matrix.mul_apply, star_sum, star_mul,
    map_inv_apply_eq_star (exteriorHom N k) (exteriorHom_unitary g), star_star]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem conj_minor_ne_zero (I : CompoundIndex N k) : cmin I I ≠ 0 := by
  intro h
  dsimp only at h
  have he := conj_apply specialUnitaryHom_mem (minor I I) 1
  rw [h, ← exteriorHom_apply, map_one, Matrix.one_apply_eq, star_one] at he
  exact zero_ne_one he

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))}

variable [NeZero N] {z₀ : specialUnitaryGroup (Fin N) ℂ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} {C : ι → ℝ}

/-- The simultaneous eigenvalue equations for conjugate minors, including
the order zero minor. -/
theorem conj_minor_joint (hk : k ≤ N) (hz₀ : D₀ z₀ = rootN N • 1)
    (hT : IsColourBasis T) (I J : CompoundIndex N k) :
    casimir T (cmin I J) = (exteriorCasimir N k : ℂ) • cmin I J ∧
    leftHom D₀ z₀ (cmin I J) = rootN N ^ k • cmin I J := by
  obtain ⟨s, hs⟩ := conj_minor I J
  change cmin I J = s • tupleMinor (compoundEmb (complIndex I)) (compoundEmb (complIndex J)) at hs
  rw [hs, map_smul, map_smul, casimir_tupleMinor (NeZero.ne N) hT, exteriorCasimir_reflect hk,
    centre_tupleMinor hz₀, inv_pow, pow_sub₀ _ rootN_ne_zero hk,
    isPrimitiveRoot_rootN.pow_eq_one, one_mul, inv_inv]
  exact ⟨smul_comm _ _ _, smul_comm _ _ _⟩

omit [NeZero N] in
/-- A nonzero component of a multiplet transforming by an irreducible
representation can occur only in the equivalent block. -/
theorem equiv_of_multiplet (hb : IsIrrepBasis R b)
    {m : Type*} [Fintype m] [DecidableEq m]
    (V : specialUnitaryGroup (Fin N) ℂ →* Matrix m m ℂ)
    (hirr : (mulVecRepresentation V).IsIrreducible) {f : m → Space D₀}
    (hf : ∀ i g, leftHom D₀ g (f i) = ∑ u, V g u i • f u)
    {i : m} {J : ι} {a c : d J} (ha : b.repr (f i) ⟨J, a, c⟩ ≠ 0) :
    Nonempty ((mulVecRepresentation V).Equiv (mulVecRepresentation (R.rep J))) := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  let W : Matrix (d J) m ℂ := Matrix.of fun r s ↦ b.repr (f s) ⟨J, r, c⟩
  have hw : ∀ g, R.rep J g * W = W * V g := fun g ↦ by
    ext r s
    have hc := hb.repr_leftHom g (f s) J r c
    let ℓ : Space D₀ →ₗ[ℂ] ℂ := Finsupp.lapply ⟨J, r, c⟩ ∘ₗ b.repr.toLinearMap
    change ℓ (leftHom D₀ g (f s)) = _ at hc
    rw [hf, map_sum] at hc
    simp only [map_smul, smul_eq_mul] at hc
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact hc.symm.trans (sum_congr rfl fun u _ ↦ mul_comm _ _)
  by_contra he
  have : IsEmpty ((mulVecRepresentation V).Equiv (mulVecRepresentation (R.rep J))) :=
    not_nonempty_iff.mp he
  have := R.irreducible J
  have h := FiniteFourier.eq_zero_of_isEmpty_equiv V (R.rep J) hw
  exact ha (congrArg (fun M ↦ M a i) h)

/-- The unique minimizing label of left character `k` represents the action
on the `k`-th exterior power. This fixes both the dimension and the orientation. -/
theorem exterior_equiv_of_minimum (hk : k < N) (hz₀ : D₀ z₀ = rootN N • 1)
    (hb : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i)
    {A : ι} (hA : R.rep A z₀ = rootN N ^ k • 1) (hm : C A = exteriorCasimir N k) :
    Nonempty ((mulVecRepresentation (exteriorHom N k)).Equiv
      (mulVecRepresentation (R.rep A))) := by
  obtain ⟨I⟩ : Nonempty (CompoundIndex N k) := Fintype.card_pos_iff.mp
    (by rw [card_compoundIndex]; exact Nat.choose_pos hk.le)
  obtain ⟨⟨J, a, c⟩, h⟩ : ∃ i, b.repr (cmin I I) i ≠ 0 := by
    by_contra! h
    exact conj_minor_ne_zero I (b.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  obtain ⟨h₁, h₂⟩ := conj_minor_joint hk.le hz₀ hT I I
  obtain ⟨q, _, _, hq⟩ := exists_flux_minimum hz₀ hb hT hC
  have hc : ∀ j, leftHom D₀ z₀ (b j) = (fluxPhase (q j.1) : ℂ) • b j :=
    fun j ↦ central_on_block hb (hq _) _ (basis_mem_isotypic j)
  have he : J = A := (existsUnique_exterior_minimizer hk hz₀ hb hT hC).2.unique
    ⟨by rw [hq, eq_diagonal_of_support b hc h₂ h],
      Complex.ofReal_injective (eq_diagonal_of_support b hC h₁ h)⟩ ⟨hA, hm⟩
  subst A
  exact equiv_of_multiplet hb _ (exteriorHom_irreducible hk) (f := fun U ↦ cmin U I)
    (fun U g ↦ leftHom_conj_minor U I g) h

theorem card_of_exterior_minimum (hk : k < N) (hz₀ : D₀ z₀ = rootN N • 1)
    (hb : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i)
    {A : ι} (hA : R.rep A z₀ = rootN N ^ k • 1) (hm : C A = exteriorCasimir N k) :
    Fintype.card (d A) = N.choose k := by
  obtain ⟨e⟩ := exterior_equiv_of_minimum hk hz₀ hb hT hC hA hm
  have he := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_pi, Module.finrank_pi, card_compoundIndex] at he
  exact he.symm

end LGT.RepFunctions

end
