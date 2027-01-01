/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltySpinSpectrum
import LGTLean.Realization.SpinOneExchangeRates

/-!
# Spins one as atoms

The states of spins one on the links of a finite lattice (`LGT.PenaltySpin.Space` with `N_e = 2`)
are identified with the states of bosonic atoms of spin one on the links with one atom on every
link. The operators of pairs of links are given by matrices, and `L_z L_z'`, `L_x L_x' + L_y L_y'`
and `L_z² + L_z'²` are computed.

Source: Zohar, Cirac and Reznik, arXiv:1204.6574, lines 121–173.

## Main definitions

* `LGT.PenaltySpin.atoms` — the identification.
* `LGT.PenaltySpin.pairOp` — the operator of a pair of links with a given matrix.

## Main results

* `LGT.PenaltySpin.atoms_pairOp`, `LGT.PenaltySpin.norm_pairOp_le`.
* `LGT.PenaltySpin.atoms_Lz_mul_Lz`, `LGT.PenaltySpin.atoms_planar`,
  `LGT.PenaltySpin.atoms_squares`.
-/

namespace LGT

namespace PenaltySpin

open Compression SpinOneBoson

open scoped Kronecker

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The states of spins one on the links, without matter. -/
abbrev SpinOne (E : Type*) [Fintype E] [DecidableEq E] : Type _ :=
  Space (fun _ : E ↦ 2) Unit

/-- The components of the atoms of a configuration of the links. -/
def comp (n : E → ℕ) (e : E) : Fin 3 :=
  Fin.ofNat 3 (n e)

/-- The state of the atoms of a configuration of the links. -/
noncomputable def atomsEnd : ((E → ℕ) × Unit →₀ ℂ) →ₗ[ℂ] Boson.Fock (E × Fin 3) :=
  Finsupp.linearCombination ℂ fun c ↦ oneAtom (comp c.1)

/-- **The states of spins one as states of atoms**, with one atom on every link. -/
noncomputable def atoms : SpinOne E →ₗ[ℂ] Boson.Fock (E × Fin 3) :=
  atomsEnd ∘ₗ embed (configs (fun _ : E ↦ 2) Unit)

/-- The basis state of a configuration. -/
noncomputable abbrev ket (c : configs (fun _ : E ↦ 2) Unit) : SpinOne E :=
  EuclideanSpace.single c 1

theorem atomsEnd_single (m : (E → ℕ) × Unit) (z : ℂ) :
    atomsEnd (Finsupp.single m z) = z • oneAtom (comp m.1) :=
  Finsupp.linearCombination_single _ _ _

theorem atoms_ket (c : configs (fun _ : E ↦ 2) Unit) :
    atoms (ket c) = oneAtom (comp c.val.1) := by
  rw [atoms, LinearMap.comp_apply, embed_single, atomsEnd, Finsupp.linearCombination_single,
    one_smul]

/-- A compressed operator under the identification. -/
theorem atoms_compress {Y : Module.End ℂ ((E → ℕ) × Unit →₀ ℂ)}
    (hY : Preserves (configs (fun _ : E ↦ 2) Unit) Y) (x : SpinOne E) :
    atoms (compress _ Y x) = atomsEnd (Y (embed _ x)) := by
  rw [atoms, LinearMap.comp_apply, embed_compress hY]

omit [Fintype E] in
theorem comp_update (n : E → ℕ) (e : E) (k : ℕ) :
    comp (Function.update n e k) = Function.update (comp n) e (Fin.ofNat 3 k) := by
  funext f
  by_cases h : f = e
  · subst h
    simp [comp]
  · simp [comp, h]

/-! ### Operators of pairs of links -/

/-- The elementary operator of two links: from the components `(c, d)` to `(a, b)`. -/
noncomputable def unitEnd (e f : E) (a b c d : Fin 3) : Module.End ℂ ((E → ℕ) × Unit →₀ ℂ) :=
  shiftEnd ℂ (fun m ↦ (Function.update (Function.update m.1 e a) f b, m.2)) *
    diagEnd fun m ↦ if m.1 e = (c : ℕ) ∧ m.1 f = (d : ℕ) then 1 else 0

omit [Fintype E] in
theorem unitEnd_single (e f : E) (a b c d : Fin 3) (m : (E → ℕ) × Unit) (z : ℂ) :
    unitEnd e f a b c d (Finsupp.single m z) =
      Finsupp.single (Function.update (Function.update m.1 e a) f b, m.2)
        ((if m.1 e = (c : ℕ) ∧ m.1 f = (d : ℕ) then 1 else 0) * z) := by
  rw [unitEnd, mul_apply_eq_comp, diagEnd_single, shiftEnd_single]

theorem preserves_unitEnd (e f : E) (a b c d : Fin 3) :
    Preserves (configs (fun _ : E ↦ 2) Unit) (unitEnd e f a b c d) := by
  intro m hm m' hm'
  rw [unitEnd_single, Finsupp.single_apply]
  refine ite_eq_right fun h ↦ absurd ?_ hm'
  subst h
  refine (mem_configs _).mpr fun g ↦ ?_
  have := (mem_configs _).mp hm g
  by_cases hf : g = f
  · subst hf
    simpa using Nat.lt_succ_iff.mp b.isLt
  · by_cases he : g = e
    · subst he
      simpa [hf] using Nat.lt_succ_iff.mp a.isLt
    · simpa [hf, he] using this

/-- **The operator of the links `e` and `f` with the matrix `M`**. -/
noncomputable def pairOp (e f : E) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Module.End ℂ (SpinOne E) :=
  ∑ a, ∑ b, ∑ c, ∑ d, M (a, b) (c, d) • compress _ (unitEnd e f a b c d)

theorem pairOp_add (e f : E) (M M' : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    pairOp e f (M + M') = pairOp e f M + pairOp e f M' := by
  simp only [pairOp, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem pairOp_smul (e f : E) (z : ℂ) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    pairOp e f (z • M) = z • pairOp e f M := by
  simp only [pairOp, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

theorem norm_unit_le (e f : E) (a b c d : Fin 3) (x : SpinOne E) :
    ‖compress _ (unitEnd e f a b c d) x‖ ≤ ‖x‖ := by
  rw [← one_mul ‖x‖]
  refine norm_compress_le_of_single
    (σ := fun m ↦ (Function.update (Function.update m.1 e a) f b, m.2))
    (w := fun m ↦ if m.1 e = (c : ℕ) ∧ m.1 f = (d : ℕ) then 1 else 0)
    (fun m _ ↦ by rw [unitEnd_single, mul_one]) (fun m _ m' _ hm hm' h ↦ ?_) zero_le_one
    fun m _ ↦ by split_ifs <;> simp
  have h1 : m.1 e = (c : ℕ) ∧ m.1 f = (d : ℕ) := by_contra fun h ↦ hm (ite_eq_right h)
  have h2 : m'.1 e = (c : ℕ) ∧ m'.1 f = (d : ℕ) := by_contra fun h ↦ hm' (ite_eq_right h)
  refine Prod.ext (funext fun g ↦ ?_) rfl
  have h3 := congrFun (Prod.ext_iff.mp h).1 g
  by_cases hf : g = f
  · rw [hf, h1.2, h2.2]
  · by_cases he : g = e
    · rw [he, h1.1, h2.1]
    · simpa [hf, he] using h3

/-- **An operator of a pair of links with entries at most `κ` has norm at most `81 κ`.** -/
theorem norm_pairOp_le (e f : E) {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} {κ : ℝ}
    (hM : ∀ i j, ‖M i j‖ ≤ κ) (x : SpinOne E) : ‖pairOp e f M x‖ ≤ 81 * κ * ‖x‖ := by
  have h : ∀ a b c d, ‖(M (a, b) (c, d) • compress _ (unitEnd e f a b c d)) x‖ ≤ κ * ‖x‖ :=
    fun a b c d ↦ by
      rw [LinearMap.smul_apply, norm_smul]
      exact mul_le_mul (hM _ _) (norm_unit_le e f a b c d x) (norm_nonneg _)
        ((norm_nonneg _).trans (hM (a, b) (c, d)))
  rw [pairOp]
  simp only [LinearMap.sum_apply]
  refine (norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ norm_sum_le_of_le _
    fun c _ ↦ norm_sum_le_of_le _ fun d _ ↦ h a b c d).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem val_lt (c : configs (fun _ : E ↦ 2) Unit) (e : E) : c.val.1 e < 3 :=
  Nat.lt_succ_iff.mpr ((mem_configs _).mp c.property e)

theorem comp_eq_iff (c : configs (fun _ : E ↦ 2) Unit) (e : E) (a : Fin 3) :
    c.val.1 e = a ↔ a = comp c.val.1 e := by
  rw [comp, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (val_lt c e), eq_comm]

/-- **The operators of pairs under the identification.** -/
theorem atoms_pairOp (e f : E) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (c : configs (fun _ : E ↦ 2) Unit) :
    atoms (pairOp e f M (ket c)) = pairAct e f M (comp c.val.1) := by
  simp only [pairOp, pairAct, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [atoms_compress (preserves_unitEnd e f a b _ _), embed_single, unitEnd_single,
    mul_one, atomsEnd_single, comp_eq_iff, comp_update]
  rw [Finset.sum_eq_single (comp c.val.1 e), Finset.sum_eq_single (comp c.val.1 f)]
  · simp
  · exact fun d _ hd ↦ by simp [hd]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun d _ hd ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hd]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem pairAct_one (e f : E) (σ : E → Fin 3) : pairAct e f 1 σ = oneAtom σ := by
  rw [pairAct, Finset.sum_eq_single (σ e), Finset.sum_eq_single (σ f)]
  · simp
  · exact fun b _ hb ↦ by rw [Matrix.one_apply_ne (by simp [hb]), zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.one_apply_ne (by simp [ha]), zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem atoms_apply_ket {Y : Module.End ℂ ((E → ℕ) × Unit →₀ ℂ)}
    (hY : Preserves (configs (fun _ : E ↦ 2) Unit) Y) (c : configs (fun _ : E ↦ 2) Unit) :
    atoms (compress _ Y (ket c)) = atomsEnd (Y (Finsupp.single c.val 1)) := by
  rw [atoms_compress hY, embed_single]

/-- The value of `L_z`. -/
theorem Lz_ket (e : E) (c : configs (fun _ : E ↦ 2) Unit) :
    Lz _ e (ket c) = spinZ (comp c.val.1 e) (comp c.val.1 e) • ket c := by
  have hv : (c.val.1 e : ℂ) - ((2 : ℕ) : ℂ) / 2 = spinZ (comp c.val.1 e) (comp c.val.1 e) := by
    have h1 := val_lt c e
    simp only [comp]
    interval_cases c.val.1 e <;> norm_num [spinZ, Fin.ofNat]
  ext c'
  rw [Lz, compress_diagEnd_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : c' = c
  · rw [h, hv]
  · simp [h]

theorem spinZ_of_ne {i j : Fin 3} (h : i ≠ j) : spinZ i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

/-- A diagonal matrix acts on a configuration by its value. -/
theorem pairAct_diagonal (e f : E) {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hM : ∀ i j, i ≠ j → M i j = 0) (σ : E → Fin 3) :
    pairAct e f M σ = M (σ e, σ f) (σ e, σ f) • oneAtom σ := by
  rw [pairAct, Finset.sum_eq_single (σ e), Finset.sum_eq_single (σ f)]
  · simp
  · exact fun b _ hb ↦ by rw [hM _ _ (by simp [hb]), zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by rw [hM _ _ (by simp [ha]), zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `L_z L_z'` of two links. -/
theorem atoms_Lz_mul_Lz (e f : E) (c : configs (fun _ : E ↦ 2) Unit) :
    atoms ((Lz _ e * Lz _ f : Module.End ℂ (SpinOne E)) (ket c)) =
      pairAct e f (spinZ ⊗ₖ spinZ) (comp c.val.1) := by
  rw [mul_apply_eq_comp, Lz_ket, map_smul, Lz_ket, smul_smul, map_smul, atoms_ket,
    pairAct_diagonal]
  · rw [Matrix.kroneckerMap_apply, mul_comm]
  · rintro ⟨i, i'⟩ ⟨j, j'⟩ h
    rw [Matrix.kroneckerMap_apply]
    by_cases hi : i = j
    · rw [spinZ_of_ne (i := i') (j := j') fun h' ↦ h (by rw [hi, h']), mul_zero]
    · rw [spinZ_of_ne hi, zero_mul]

theorem spinZ_mul_spinZ (i j : Fin 3) :
    (spinZ * spinZ) i j = if i = j then spinZ i i ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [spinZ, Matrix.mul_apply, Fin.sum_univ_three]

/-- `L_z² + L_z'²` of two links. -/
theorem atoms_squares (e f : E) (c : configs (fun _ : E ↦ 2) Unit) :
    atoms ((Lz _ e ^ 2 + Lz _ f ^ 2 : Module.End ℂ (SpinOne E)) (ket c)) =
      pairAct e f squares (comp c.val.1) := by
  rw [pairAct_diagonal]
  · simp only [pow_two, LinearMap.add_apply, mul_apply_eq_comp, Lz_ket, map_smul, smul_smul,
      map_add, atoms_ket, squares, Matrix.add_apply, Matrix.kroneckerMap_apply, spinZ_mul_spinZ,
      ite_true, Matrix.one_apply_eq, mul_one, one_mul, add_smul]
  · rintro ⟨i, i'⟩ ⟨j, j'⟩ h
    rw [squares, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
      spinZ_mul_spinZ, spinZ_mul_spinZ]
    by_cases hi : i = j
    · have hi' : i' ≠ j' := fun h' ↦ h (by rw [hi, h'])
      simp [hi']
    · simp [hi]

theorem pairAct_add (e f : E) (M M' : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (σ : E → Fin 3) :
    pairAct e f (M + M') σ = pairAct e f M σ + pairAct e f M' σ := by
  simp only [pairAct, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem pairAct_smul (e f : E) (z : ℂ) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (σ : E → Fin 3) : pairAct e f (z • M) σ = z • pairAct e f M σ := by
  simp only [pairAct, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

/-- The exchange of the two links. -/
theorem pairAct_swap {e f : E} (h : e ≠ f) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (σ : E → Fin 3) : pairAct f e M σ = pairAct e f (M.submatrix Prod.swap Prod.swap) σ := by
  rw [pairAct, pairAct, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Function.update_comm h]
  rfl

/-- `L₊ L₋'` of two links. -/
theorem atoms_Lp_mul_Lm {e f : E} (h : e ≠ f) (c : configs (fun _ : E ↦ 2) Unit) :
    atoms ((Lp _ e * Lm _ f : Module.End ℂ (SpinOne E)) (ket c)) =
      pairAct e f (spinP ⊗ₖ spinM) (comp c.val.1) := by
  rw [Lp, Lm, ← compress_mul (preserves_up _ e) (preserves_down _ f),
    atoms_apply_ket ((preserves_up _ e).mul (preserves_down _ f)), mul_apply_eq_comp,
    down_single, up_single, atomsEnd_single]
  dsimp only
  rw [Function.update_of_ne h, comp_update, comp_update, Function.update_comm h.symm, pairAct]
  have h1 := val_lt c e
  have h2 := val_lt c f
  have hce : comp c.val.1 e = Fin.ofNat 3 (c.val.1 e) := rfl
  have hcf : comp c.val.1 f = Fin.ofNat 3 (c.val.1 f) := rfl
  rw [hce, hcf]
  generalize comp c.val.1 = σ
  have h0 : Boson.sq 0 = 0 := Boson.sq_zero
  interval_cases c.val.1 e <;> interval_cases c.val.1 f <;>
    simp [Fin.sum_univ_three, spinP, spinM, Fin.ofNat, h0]

/-- `L_x L_x' + L_y L_y'` of two links. -/
theorem atoms_planar {e f : E} (h : e ≠ f) (c : configs (fun _ : E ↦ 2) Unit) :
    atoms ((Lx _ e * Lx _ f + Ly _ e * Ly _ f : Module.End ℂ (SpinOne E)) (ket c)) =
      pairAct e f planar (comp c.val.1) := by
  have h1 : (Lm _ e * Lp _ f : Module.End ℂ (SpinOne E)) = Lp _ f * Lm _ e :=
    ((isLadder _).up_down h.symm).eq.symm
  have h2 : (spinP ⊗ₖ spinM).submatrix Prod.swap Prod.swap = spinM ⊗ₖ spinP := by
    ext i j
    exact mul_comm _ _
  rw [Lx_mul_Lx_add_Ly_mul_Ly, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    atoms_Lp_mul_Lm h, h1, atoms_Lp_mul_Lm h.symm, pairAct_swap h, h2, planar, pairAct_smul,
    pairAct_add]

end PenaltySpin

end LGT
