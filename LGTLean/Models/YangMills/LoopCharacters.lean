/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeRemoval
import LGTLean.Models.YangMills.HilbertSpace
import LGTLean.Realization.LinkSlice
import LGTLean.Realization.SU2Characters

/-!
# The states of a closed path with definite spin for `SU(2)`

Let `p` be a closed path of a finite lattice that follows no link twice, such as a plaquette. The
state `ψ_J(u) = χ_J(hol_p(u))` with the character `χ_J` of spin `J / 2` is the state of an electric
flux line of spin `J / 2` along `p`: the Wilson loop in the representation of spin `J / 2` on the
strong-coupling vacuum. For `SU(2)`, on every lattice, with matter in a product state:

* `W_p ψ_J = ψ_{J+1} + ψ_{J-1}` with `ψ_{-1} = 0`
  (`LGT.YangMills.wilsonLoop_loopState_zero`, `LGT.YangMills.wilsonLoop_loopState_succ`);
* `E_e² ψ_J = (J (J + 2) / 4) ψ_J` for the links `e` of `p`, and `E_e² ψ_J = 0` for the other links
  (`LGT.YangMills.casimir_loopState`, `LGT.YangMills.casimir_loopState_of_notMem`);
* without matter the `ψ_J` are gauge invariant and orthonormal in `L²(SU(2)^E)`
  (`LGT.YangMills.latticeInner_loopState`).

The statements are not taken from a source.
-/

open Matrix ManyBody MeasureTheory Polynomial
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

/-- The defining representation of `SU(2)`. -/
local notation "D₂" => specialUnitaryHom (Fin 2)

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D₂ (Module.End ℂ (MM v)))

/-- **The state of the closed path `p` with the spin `J / 2`**, `ψ_J(u) = χ_J(hol_p(u))`, with the
matter in the product state `φ`: the polynomial `χ_J` of the Wilson loop on the vacuum. -/
def loopState {x : V} (p : Λ.Path x x) (φ : ∀ v, MM v) (J : ℕ) :
    (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D₂) :=
  aeval ((system Λ matter).wilsonLoop p) (Chebyshev.S ℂ J) (vacuum E D₂ φ)

variable {x : V} (p : Λ.Path x x) (φ : ∀ v, MM v)

theorem loopState_zero : loopState matter p φ 0 = vacuum E D₂ φ := by
  rw [loopState, Nat.cast_zero, Chebyshev.S_zero, map_one, one_apply_eq_self]

theorem wilsonLoop_loopState_zero :
    (system Λ matter).wilsonLoop p (loopState matter p φ 0) = loopState matter p φ 1 := by
  rw [loopState_zero, loopState, Nat.cast_one, Chebyshev.S_one, aeval_X]

/-- **The Wilson loop changes the spin by `± 1 / 2`**: `W_p ψ_{J+1} = ψ_{J+2} + ψ_J`. -/
theorem wilsonLoop_loopState_succ (J : ℕ) :
    (system Λ matter).wilsonLoop p (loopState matter p φ (J + 1)) =
      loopState matter p φ (J + 2) + loopState matter p φ J := by
  have h : aeval ((system Λ matter).wilsonLoop p) (Chebyshev.S ℂ (J + 2 : ℕ)) =
      (system Λ matter).wilsonLoop p *
        aeval ((system Λ matter).wilsonLoop p) (Chebyshev.S ℂ (J + 1 : ℕ)) -
      aeval ((system Λ matter).wilsonLoop p) (Chebyshev.S ℂ J) := by
    rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.S_add_two, map_sub, map_mul, aeval_X]
    norm_cast
  rw [loopState, loopState, loopState, h, LinearMap.sub_apply, mul_apply_eq_comp, sub_add_cancel]

variable [Fintype E]

/-- **The state `ψ_J` at a configuration**: `ψ_J(u) = χ_J(hol_p(u)) φ`. -/
theorem value_loopState (J : ℕ) (u : E → specialUnitaryGroup (Fin 2) ℂ) :
    value u (loopState matter p φ J) =
      (spinCharacter J).val (p.holonomy u) • PiTensorProduct.tprod ℂ φ := by
  have h : ∀ (P : ℂ[X]) ψ, value u (aeval ((system Λ matter).wilsonLoop p) P ψ) =
      P.eval (D₂ (p.holonomy u)).trace • value u ψ := fun P ψ ↦ by
    induction P using Polynomial.induction_on generalizing ψ with
    | C r =>
      rw [aeval_C, Module.algebraMap_end_apply, map_smul, eval_C]
    | add P Q hP hQ => rw [map_add, LinearMap.add_apply, map_add, hP, hQ, eval_add, add_smul]
    | monomial k r hk =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, hk, value_wilsonLoop,
        smul_smul, eval_mul (q := X), eval_X]
  rw [loopState, h, spinCharacter_apply, vacuum, value_tmul_tprod]
  simp

omit [Fintype E] in
/-- The Wilson loop does not depend on the orientation. -/
theorem wilsonLoop_reverse_eq [Finite E] :
    (system Λ matter).wilsonLoop p.reverse = (system Λ matter).wilsonLoop p :=
  have := Fintype.ofFinite E
  LinearMap.ext fun ψ ↦ value_ext fun u ↦ by
    rw [value_wilsonLoop, value_wilsonLoop, Lattice.Path.holonomy_reverse,
      trace_specialUnitaryHom_inv]

/-! ### The electric energy -/

section Electric

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D₂} (hT : IsColourBasis T)

omit [Fintype E] in
include hT in
/-- **The electric energy of the links of the path** in the state `ψ_J` is
`j (j + 1) = J (J + 2) / 4`. -/
theorem casimir_loopState [Finite E] (hp : p.links.card = p.length) {e : E} (he : e ∈ p.links)
    (J : ℕ) :
    (system Λ matter).linkEmb e (casimir T) (loopState matter p φ J) =
      ((J * (J + 2) / 4 : ℝ) : ℂ) • loopState matter p φ J := by
  have := Fintype.ofFinite E
  refine value_ext fun u ↦ ?_
  -- the holonomy as a function of the link
  have h1 : ∃ k, ∀ g, (spinCharacter J).val (p.holonomy (Function.update u e g)) =
      (spinCharacter J).val (g * k) := by
    obtain ⟨a, b, h | h⟩ := p.exists_holonomy_update u hp he
    · refine ⟨b * a, fun g ↦ ?_⟩
      rw [h, spinCharacter_apply, spinCharacter_apply, mul_assoc, map_mul, Matrix.trace_mul_comm,
        ← map_mul, mul_assoc]
    · refine ⟨a⁻¹ * b⁻¹, fun g ↦ ?_⟩
      rw [h, spinCharacter_apply, spinCharacter_apply, ← trace_specialUnitaryHom_inv,
        show (a * g⁻¹ * b)⁻¹ = b⁻¹ * (g * a⁻¹) by group, map_mul, Matrix.trace_mul_comm,
        ← map_mul, mul_assoc]
  obtain ⟨k, hk⟩ := h1
  have h2 := value_lTensor_siteEnd (D := D₂) u e (casimir T) (x := loopState matter p φ J)
    (f := rightHom D₂ k (spinCharacter J)) (m := PiTensorProduct.tprod ℂ φ) fun g ↦ by
      rw [value_loopState, hk]
      rfl
  refine (show _ = _ from h2).trans ?_
  rw [← mul_apply_eq_comp, (commute_casimir_rightHom T k).eq, mul_apply_eq_comp,
    casimir_spinCharacter hT, map_smul, map_smul, value_loopState, smul_smul]
  congr 1
  have h3 := hk (u e)
  rw [Function.update_eq_self] at h3
  rw [h3]
  rfl

omit [Fintype E] [DecidableEq ι] in
/-- The links off the path carry no flux in the state `ψ_J`. -/
theorem casimir_loopState_of_notMem [Finite E] {e : E} (he : e ∉ p.links) (J : ℕ) :
    (system Λ matter).linkEmb e (casimir T) (loopState matter p φ J) = 0 := by
  have := Fintype.ofFinite E
  refine value_ext fun u ↦ ?_
  have h2 := value_lTensor_siteEnd (D := D₂) u e (casimir T) (x := loopState matter p φ J)
    (f := algebraMap ℂ _ ((spinCharacter J).val (p.holonomy u))) (m := PiTensorProduct.tprod ℂ φ)
    fun g ↦ by
      rw [value_loopState, p.holonomy_update_of_notMem u g he]
      rfl
  refine (show _ = _ from h2).trans ?_
  rw [casimir_algebraMap, map_zero]
  exact zero_smul ℂ _

include hT in
/-- **The electric energy of the state `ψ_J`** is `(A / 4) J (J + 2)`, with the sum `A` of the
couplings of the links of the path. -/
theorem electric_loopState (hp : p.links.card = p.length) (a : E → ℝ) (J : ℕ) :
    (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) (loopState matter p φ J) =
      (((∑ e ∈ p.links, a e) / 4 * (J * (J + 2)) : ℝ) : ℂ) • loopState matter p φ J := by
  have h1 : ∀ e, (system Λ matter).linkEmb e ((a e : ℂ) • casimir T) (loopState matter p φ J) =
      if e ∈ p.links then ((a e * (J * (J + 2) / 4) : ℝ) : ℂ) • loopState matter p φ J else 0 :=
    fun e ↦ by
      rw [map_smul, LinearMap.smul_apply]
      split_ifs with he
      · rw [casimir_loopState matter p φ hT hp he, smul_smul, ← Complex.ofReal_mul]
      · rw [casimir_loopState_of_notMem matter p φ he, smul_zero]
  rw [GaugeSystem.electric, LinearMap.sum_apply, Finset.sum_congr rfl fun e _ ↦ h1 e,
    Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_smul, ← Complex.ofReal_sum,
    ← Finset.sum_mul]
  congr 2
  ring

end Electric

/-! ### Orthonormality in the pure theory -/

section Pure

variable [Fintype V]

/-- The states `ψ_J` of the pure theory are gauge invariant. -/
theorem loopState_mem_physical (J : ℕ) :
    loopState (noMatter V D₂) p (fun _ ↦ 1) J ∈ (system Λ (noMatter V D₂)).physical := by
  have h : ∀ (P : ℂ[X]), ∀ ψ ∈ (system Λ (noMatter V D₂)).physical,
      aeval ((system Λ (noMatter V D₂)).wilsonLoop p) P ψ ∈ (system Λ (noMatter V D₂)).physical :=
    fun P ↦ by
      induction P using Polynomial.induction_on with
      | C r =>
        intro ψ hψ
        rw [aeval_C, Module.algebraMap_end_apply]
        exact Submodule.smul_mem _ r hψ
      | add P Q hP hQ =>
        intro ψ hψ
        rw [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ (hP ψ hψ) (hQ ψ hψ)
      | monomial k r hk =>
        intro ψ hψ
        rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp]
        exact hk _ (wilsonLoop_mem_physical Λ _ p hψ)
  exact h _ _ (pureVacuum_mem_physical Λ)

variable (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

/-- **The Wilson loop of `SU(2)` is symmetric** in `L²(SU(2)^E)`, since it does not depend on the
orientation. -/
theorem latticeInner_wilsonLoop_comm {κM : V → Type*} [∀ v, Fintype (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (y z : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D₂)) :
    latticeInner bM μ ((system Λ matter).wilsonLoop p y) z =
      latticeInner bM μ y ((system Λ matter).wilsonLoop p z) := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup (T := (Empty.elim : Empty → lieAlgebra D₂)) fun a ↦ a.elim
  have h1 := isAdjoint_wilsonLoop bM μ continuous_specialUnitaryHom _ Λ matter hb p y z
  rw [wilsonLoop_reverse_eq] at h1
  rw [latticeInner_eq_basisInner bM μ _ _ hb, latticeInner_eq_basisInner bM μ _ _ hb]
  exact h1

/-- **The states `ψ_J` are orthonormal**, for a closed path that follows a link and follows no link
twice. States with different spins are eigenvectors of the electric energy of a link with different
eigenvalues, and the norms agree by the recursion for the Wilson loop, which is symmetric. -/
theorem latticeInner_loopState (hp : p.links.card = p.length) (hne : p.links.Nonempty) (J K : ℕ) :
    latticeInner (noMatterBasis V) μ (loopState (noMatter V D₂) p (fun _ ↦ 1) J)
      (loopState (noMatter V D₂) p (fun _ ↦ 1) K) = if J = K then 1 else 0 := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨m, T, hTh, hT⟩ := exists_isColourBasis_specialUnitary (n := Fin 2)
  obtain ⟨κ, b, ev, hb, -⟩ := exists_haar_eigenbasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hTh
  set ψ := loopState (noMatter V D₂) p (fun _ ↦ 1) with hψ
  set I := latticeInner (E := E) (D := D₂) (noMatterBasis V) μ with hI
  have hIb : ∀ y z, I y z = basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) y z :=
    latticeInner_eq_basisInner _ μ continuous_specialUnitaryHom _ hb
  have hsymC : ∀ y z, I ((system Λ (noMatter V D₂)).linkEmb e (casimir T) y) z =
      I y ((system Λ (noMatter V D₂)).linkEmb e (casimir T) z) := fun y z ↦ by
    rw [hIb, hIb]
    have h1 : IsAdjoint b (casimir T) (casimir T) := fun f f' ↦ by
      rw [← hb, ← hb, haarInner_casimir_comm μ _ _ hTh]
    exact GaugeSystem.isAdjoint_linkEmb (Λ := Λ) (link := fun _ ↦ gaugeLink D₂)
      (matter := noMatter V D₂) (bM := noMatterBasis V) (bL := fun _ : E ↦ b) h1 y z
  have hoff : ∀ J K, J ≠ K → I (ψ J) (ψ K) = 0 := fun J K hJK ↦ by
    have h1 := hsymC (ψ J) (ψ K)
    rw [hψ, casimir_loopState _ p _ hT hp he, casimir_loopState _ p _ hT hp he, ← hψ, hIb, hIb,
      map_smulₛₗ, LinearMap.smul_apply, map_smul, ← hIb, Complex.conj_ofReal, smul_eq_mul,
      smul_eq_mul, ← sub_eq_zero, ← sub_mul, ← Complex.ofReal_sub] at h1
    refine (mul_eq_zero.mp h1).resolve_left fun h2 ↦ hJK ?_
    have h3 : (J : ℝ) * (J + 2) / 4 - K * (K + 2) / 4 = 0 := by exact_mod_cast h2
    have h4 : ((J : ℝ) - K) * (J + K + 2) = 0 := by linarith
    have h5 : (0 : ℝ) < J + K + 2 := by positivity
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right h5.ne')
  split_ifs with hJK
  · subst hJK
    induction J with
    | zero =>
      rw [hψ, loopState_zero]
      exact latticeInner_pureVacuum_self μ
    | succ J ih =>
      have hadd : ∀ y z w, I y (z + w) = I y z + I y w := fun y z w ↦ by
        rw [hIb, hIb, hIb, map_add]
      have h1 : I (ψ (J + 1)) (ψ (J + 1)) = I ((system Λ (noMatter V D₂)).wilsonLoop p (ψ J))
          (ψ (J + 1)) := by
        cases J with
        | zero => rw [hψ, wilsonLoop_loopState_zero]
        | succ J =>
          rw [hψ, wilsonLoop_loopState_succ, ← hψ, hIb (_ + _), map_add, LinearMap.add_apply,
            ← hIb, ← hIb, hoff J (J + 1 + 1) (by omega), add_zero]
      rw [h1, hI, latticeInner_wilsonLoop_comm, ← hI, hψ,
        wilsonLoop_loopState_succ, ← hψ, hadd, hoff J (J + 2) (by omega),
        zero_add, ih]
  · exact hoff J K hJK

end Pure

end YangMills

end LGT

end
