/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LinkSlice
import LGTLean.Realization.FermionInvariant
import LGTLean.Realization.MirrorFermions

/-!
# The state of a meson on a link is unique

Let one link have flux, with one quark at one of its ends and a hole, one quark that is missing in
the filled state, at the other. For a group of matrices of determinant one with only scalars in the
commutant, for example `SU(N)`, there is only one gauge-invariant state of this kind, up to a factor
(`LGT.YangMills.MatterSites.exists_smul_eq_of_meson`): it is `ψ†_x U_e ψ_y` on the state without
flux.

*Proof.* By `LGT.YangMills.MatterSites.sliceMatrix_eq` the state is determined by an invariant of
the two vertices, a matrix `X_{i j}` with the colours of the quark and of the hole. The hole
transforms as the inverse of the quark, so that `X` commutes with the group
(`LGT.FermionFock.exists_eq_smul_holePair`).
-/

open Matrix ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

/-! ### A quark and a hole -/

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The matrix of the second quantization of `M` in the occupation basis. -/
def secondQMatrix (M : Matrix n n ℂ) : Matrix (Finset n) (Finset n) ℂ :=
  fockMatrix (secondQ M)

theorem secondQMatrix_apply (M : Matrix n n ℂ) (S S₁ : Finset n) :
    secondQMatrix M S S₁ = (basis n).repr (secondQ M (basis n S₁)) S :=
  fockMatrix_apply _ _ _

theorem secondQMatrix_of_card_ne (M : Matrix n n ℂ) {S S₁ : Finset n} (h : S.card ≠ S₁.card) :
    secondQMatrix M S S₁ = 0 :=
  (secondQMatrix_apply _ _ _).trans (repr_secondQ_basis_of_card_ne M (Ne.symm h))

theorem secondQMatrix_singleton (M : Matrix n n ℂ) (i k : n) : secondQMatrix M {i} {k} = M i k := by
  have h1 : ∀ k, cdag k (1 : Fock n) = basis n {k} := fun k ↦ by
    rw [cdag_apply, mul_one, ← basis_singleton]
  have h2 := DFunLike.congr_fun (secondQ_mul_cdag M k) (1 : Fock n)
  rw [mul_apply_eq_comp, h1] at h2
  rw [secondQMatrix_apply, h2]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_mul_assoc, mul_apply_eq_comp,
    secondQ_apply_one, h1, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    Finset.singleton_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The sign of the hole of the colour `a`. -/
def holeSign (a : n) : ℂ := insertSign a (Finset.univ.erase a)

theorem holeSign_mul_self (a : n) : holeSign a * holeSign a = 1 :=
  insertSign_mul_self (Finset.notMem_erase a _)

theorem secondQMatrix_hole {M N : Matrix n n ℂ} (h : N * M = 1) (hM : M.det = 1) (j l : n) :
    secondQMatrix M (Finset.univ.erase j) (Finset.univ.erase l) = holeSign j * holeSign l * N l j := by
  have h1 : ∀ a, c a (basis n Finset.univ) = holeSign a • basis n (Finset.univ.erase a) := fun a ↦
    c_basis_of_mem (Finset.mem_univ a)
  have h2 := DFunLike.congr_fun (secondQ_mul_c h l) (basis n Finset.univ)
  rw [mul_apply_eq_comp, h1, map_smul] at h2
  have h3 := congrArg (fun x ↦ (basis n).repr x (Finset.univ.erase j)) h2
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_mul_assoc, mul_apply_eq_comp,
    secondQ_basis_univ, hM, one_smul, h1, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply] at h3
  have h4 : ∀ a, Finset.univ.erase a = Finset.univ.erase j ↔ a = j := fun a ↦
    Finset.erase_inj Finset.univ (Finset.mem_univ a)
  simp only [h4, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
  rw [secondQMatrix_apply]
  have h5 := holeSign_mul_self l
  linear_combination holeSign l * h3 - (basis n).repr (secondQ M (basis n (Finset.univ.erase l)))
    (Finset.univ.erase j) * h5

/-- The invariant of a quark and a hole. -/
def holePair (n : Type*) [Fintype n] [LinearOrder n] : Matrix (Finset n) (Finset n) ℂ :=
  Matrix.of fun S S' ↦ ∑ j, if S = {j} ∧ S' = Finset.univ.erase j then holeSign j else 0

/-- **The invariant of a quark and a hole is unique**, for a group with only scalars in the
commutant. -/
theorem exists_eq_smul_holePair {G : Type*} [Group G] {D : G →* Matrix n n ℂ}
    (hdet : ∀ g, (D g).det = 1)
    (hD : ∀ Y : Matrix n n ℂ, (∀ g, D g * Y = Y * D g) → Y ∈ Set.range (Matrix.scalar n))
    {X : Matrix (Finset n) (Finset n) ℂ}
    (hX : ∀ g, X = secondQMatrix (D g) * X * (secondQMatrix (D g))ᵀ)
    (hS : ∀ S S', X S S' ≠ 0 → S.card = 1 ∧ S'.card + 1 = Fintype.card n) :
    ∃ z : ℂ, X = z • holePair n := by
  have hsing : ∀ S : Finset n, S.card = 1 → ∃ i, S = {i} := fun S h ↦ Finset.card_eq_one.1 h
  have hhole : ∀ S : Finset n, S.card + 1 = Fintype.card n → ∃ j, S = Finset.univ.erase j :=
    fun S h ↦ by
      have h1 : Sᶜ.card = 1 := by rw [Finset.card_compl]; omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
      refine ⟨j, ?_⟩
      rw [← compl_compl S, hj]
      ext a
      simp
  set Y : Matrix n n ℂ := Matrix.of fun i j ↦ X {i} (Finset.univ.erase j) * holeSign j with hY
  have hcard : ∀ j : n, (Finset.univ.erase j).card + 1 = Fintype.card n := fun j ↦ by
    rw [Finset.card_erase_add_one (Finset.mem_univ j), Finset.card_univ]
  -- a sum over all sets is one over the colours
  have hsum : ∀ (F : Finset n → Finset n → ℂ), ∑ S, ∑ S', F S S' * X S S' =
      ∑ k, ∑ l, F {k} (Finset.univ.erase l) * X {k} (Finset.univ.erase l) := fun F ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun k : n ↦ ({k} : Finset n)))
      fun S _ hSn ↦ Finset.sum_eq_zero fun S' _ ↦ ?_,
      Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun l : n ↦
        Finset.univ.erase l)) fun S' _ hSn ↦ ?_, Finset.sum_image fun a _ b _ h ↦
          (Finset.erase_inj Finset.univ (Finset.mem_univ a)).1 h]
      by_contra h0
      obtain ⟨j, hj⟩ := hhole S' (hS _ _ (right_ne_zero_of_mul h0)).2
      exact hSn (by simp [hj])
    · by_contra h0
      obtain ⟨j, hj⟩ := hsing S (hS _ _ (right_ne_zero_of_mul h0)).1
      exact hSn (by simp [hj])
  obtain ⟨z, hz⟩ := hD Y fun g ↦ by
    have h1 : D g⁻¹ * D g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : Y = D g * Y * D g⁻¹ := by
      ext i j
      have h3 := congrFun (congrFun (hX g) {i}) (Finset.univ.erase j)
      have h4 : (secondQMatrix (D g) * X * (secondQMatrix (D g))ᵀ) {i} (Finset.univ.erase j) =
          ∑ S, ∑ S', secondQMatrix (D g) {i} S * secondQMatrix (D g) (Finset.univ.erase j) S' *
            X S S' := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h4, hsum fun S S' ↦ secondQMatrix (D g) {i} S * secondQMatrix (D g) (Finset.univ.erase j) S']
        at h3
      simp only [secondQMatrix_singleton, secondQMatrix_hole h1 (hdet g)] at h3
      rw [hY, Matrix.of_apply, h3]
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      linear_combination (D g i k * holeSign l * D g⁻¹ l j * X {k} (Finset.univ.erase l)) *
        holeSign_mul_self j
    calc D g * Y = D g * Y * (D g⁻¹ * D g) := by rw [h1, Matrix.mul_one]
      _ = D g * Y * D g⁻¹ * D g := by rw [Matrix.mul_assoc _ (D g⁻¹)]
      _ = Y * D g := by rw [← h2]
  refine ⟨z, ?_⟩
  ext S S'
  rw [Matrix.smul_apply, smul_eq_mul, holePair, Matrix.of_apply]
  by_cases h1 : S.card = 1 ∧ S'.card + 1 = Fintype.card n
  · obtain ⟨i, rfl⟩ := hsing S h1.1
    obtain ⟨j, rfl⟩ := hhole S' h1.2
    have h2 : Y i j = if i = j then z else 0 := by
      rw [← hz, Matrix.scalar_apply, Matrix.diagonal_apply]
    have h3 : X {i} (Finset.univ.erase j) = Y i j * holeSign j := by
      rw [hY, Matrix.of_apply]
      linear_combination -(X {i} (Finset.univ.erase j)) * holeSign_mul_self j
    have h4 : ∀ a, ({i} : Finset n) = {a} ∧ Finset.univ.erase j = Finset.univ.erase a ↔
        a = i ∧ i = j := fun a ↦ by
      rw [Finset.singleton_inj, Finset.erase_inj Finset.univ (Finset.mem_univ j)]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rw [h3, h2]
    simp only [h4]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · have h2 : X S S' = 0 := by_contra fun h ↦ h1 (hS S S' h)
    rw [h2, Finset.sum_eq_zero fun j _ ↦ ite_eq_right ?_, mul_zero]
    rintro ⟨rfl, rfl⟩
    exact h1 ⟨Finset.card_singleton _, hcard j⟩

end FermionFock

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

/-! ### The state of the link -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ}

omit [Fintype V] [Fintype E] in
/-- The values of a function are determined by the matrix of functions on the link. -/
theorem eq_smul_of_sliceMatrix {ψ φ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    {ζ : E ⊕ V → κ × Finset n} {e : E} {K : Finset κ}
    (hψ : ∀ k ∉ K, ∀ S S', ψ (sliceConfig Λ ζ e (k, S, S')) = 0)
    (hφ : ∀ k ∉ K, ∀ S S', φ (sliceConfig Λ ζ e (k, S, S')) = 0) {z : ℂ}
    (h : ∀ U, sliceMatrix b Λ ψ ζ e K U = z • sliceMatrix b Λ φ ζ e K U)
    (q : κ × Finset n × Finset n) :
    ψ (sliceConfig Λ ζ e q) = z * φ (sliceConfig Λ ζ e q) := by
  classical
  obtain ⟨k, S, S'⟩ := q
  by_cases hk : k ∈ K
  swap
  · rw [hψ k hk, hφ k hk, mul_zero]
  have h1 : (∑ k ∈ K, (ψ (sliceConfig Λ ζ e (k, S, S')) - z * φ (sliceConfig Λ ζ e (k, S, S'))) •
      b k : Space D) = 0 := by
    refine Subtype.ext (funext fun U ↦ ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    have h2 := congrFun (congrFun (h U) S) S'
    rw [Matrix.smul_apply, sliceMatrix, sliceMatrix, Matrix.of_apply, Matrix.of_apply, smul_eq_mul,
      Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans h2
    change (_ - _) * (b l).val U = _
    ring
  have h2 := linearIndependent_iff'.1 b.linearIndependent K _ h1 k hk
  exact sub_eq_zero.1 h2

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : IsUnitaryMatter (basis n) (FermionFock.matter D)) (ho : ∃ c, b o = algebraMap ℂ (Space D) c)

/-- **One quark at the beginning of the link and one hole at its end**, for `f = true`, or the
other way round. -/
def IsPairFilling (f : Bool) (S S' : Finset n) : Prop :=
  if f then S.card = 1 ∧ S'.card + 1 = Fintype.card n
    else S'.card = 1 ∧ S.card + 1 = Fintype.card n

include hl hr hM ho in
/-- The matrix of functions of a state with a quark and a hole at the ends of the link. -/
theorem exists_sliceMatrix_eq (hdet : ∀ g, (D g).det = 1)
    (hD : ∀ Y : Matrix n n ℂ, (∀ g, D g * Y = Y * D g) → Y ∈ Set.range (Matrix.scalar n))
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)} (hψ : ∀ g, gaugeL2 b (basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) g ψ = ψ) {e : E} (hne : Λ.src e ≠ Λ.dst e)
    {ζ : E ⊕ V → κ × Finset n} (hζ : ∀ e' ≠ e, (Λ.src e' = Λ.src e ∨ Λ.dst e' = Λ.src e ∨
      Λ.src e' = Λ.dst e ∨ Λ.dst e' = Λ.dst e) → (ζ (.inl e')).1 = o) {K : Finset κ}
    (hK : ∀ k ∉ K, ∀ S S', ψ (sliceConfig Λ ζ e (k, S, S')) = 0) {f : Bool}
    (hS : ∀ k S S', ψ (sliceConfig Λ ζ e (k, S, S')) ≠ 0 → IsPairFilling f S S') :
    ∃ z : ℂ, ∀ U, sliceMatrix b Λ ψ ζ e K U =
      z • (secondQMatrix (D U) * if f then holePair n else (holePair n)ᵀ) := by
  have hζ1 : ∀ e' ≠ e, (Λ.src e' = Λ.src e ∨ Λ.dst e' = Λ.src e) → (ζ (.inl e')).1 = o :=
    fun e' h1 h2 ↦ hζ e' h1 (h2.elim .inl fun h ↦ .inr (.inl h))
  have hζ2 : ∀ e' ≠ e, (Λ.src e' = Λ.dst e ∨ Λ.dst e' = Λ.dst e) → (ζ (.inl e')).1 = o :=
    fun e' h1 h2 ↦ hζ e' h1 (h2.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr h)))
  have hΓ : ∀ h : G, chargeMatrix (basis n) (FermionFock.matter D) h = secondQMatrix (D h) :=
    fun _ ↦ Matrix.ext fun _ _ ↦ (secondQMatrix_apply _ _ _).symm
  set X := sliceMatrix b Λ ψ ζ e K 1 with hX
  have h1 : ∀ U, sliceMatrix b Λ ψ ζ e K U = secondQMatrix (D U) * X := fun U ↦ by
    have h2 := sliceMatrix_eq hl hr (fun _ ↦ hM) ho hψ hne (h := U) (h' := 1)
      (fun e' h1 h2 ↦ .inr (hζ1 e' h1 h2)) (fun _ _ _ ↦ .inl rfl) hK U
    rwa [inv_mul_cancel, one_mul, chargeMatrix_one, Matrix.transpose_one, mul_one, hΓ] at h2
  have h2 : ∀ g, X = secondQMatrix (D g) * X * (secondQMatrix (D g))ᵀ := fun g ↦ by
    have h3 := sliceMatrix_eq hl hr (fun _ ↦ hM) ho hψ hne (h := g) (h' := g)
      (fun e' h1 h2 ↦ .inr (hζ1 e' h1 h2)) (fun e' h1 h2 ↦ .inr (hζ2 e' h1 h2)) hK 1
    rwa [mul_one, inv_mul_cancel, hΓ] at h3
  have h3 : ∀ S S', X S S' ≠ 0 → IsPairFilling f S S' := fun S S' h ↦ by
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hS k S S' (left_ne_zero_of_mul hk)
  cases f
  · obtain ⟨z, hz⟩ := exists_eq_smul_holePair hdet hD (X := Xᵀ) (fun g ↦ by
      have h4 := congrArg Matrix.transpose (h2 g)
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc] at h4) fun S S' h ↦ h3 S' S h
    refine ⟨z, fun U ↦ ?_⟩
    have h4 := congrArg Matrix.transpose hz
    rw [Matrix.transpose_transpose, Matrix.transpose_smul] at h4
    rw [h1, h4, Matrix.mul_smul]
    rfl
  · obtain ⟨z, hz⟩ := exists_eq_smul_holePair hdet hD h2 fun S S' h ↦ h3 S S' h
    exact ⟨z, fun U ↦ by rw [h1, hz, Matrix.mul_smul]; rfl⟩

include hl hr hM ho in
/-- **The state of a meson on a link is unique**, up to a factor. Let `ψ` and `φ` be gauge invariant,
let the other links at the ends of the link `e` have no flux in `ζ`, and let both functions vanish
on the configurations that agree with `ζ` elsewhere unless there is one quark at one given end of
`e` and one hole at the other. If `φ` does not vanish there, then `ψ` is a multiple of `φ` on these
configurations. The determinants are one and the commutant of the group is the scalars. -/
theorem exists_smul_eq_of_meson (hdet : ∀ g, (D g).det = 1)
    (hD : ∀ Y : Matrix n n ℂ, (∀ g, D g * Y = Y * D g) → Y ∈ Set.range (Matrix.scalar n))
    {ψ φ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ∀ g, gaugeL2 b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) g ψ = ψ)
    (hφ : ∀ g, gaugeL2 b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) g φ = φ) {e : E}
    (hne : Λ.src e ≠ Λ.dst e) {ζ : E ⊕ V → κ × Finset n}
    (hζ : ∀ e' ≠ e, (Λ.src e' = Λ.src e ∨ Λ.dst e' = Λ.src e ∨
      Λ.src e' = Λ.dst e ∨ Λ.dst e' = Λ.dst e) → (ζ (.inl e')).1 = o) {K : Finset κ}
    (hKψ : ∀ k ∉ K, ∀ S S', ψ (sliceConfig Λ ζ e (k, S, S')) = 0)
    (hKφ : ∀ k ∉ K, ∀ S S', φ (sliceConfig Λ ζ e (k, S, S')) = 0) {f : Bool}
    (hSψ : ∀ k S S', ψ (sliceConfig Λ ζ e (k, S, S')) ≠ 0 → IsPairFilling f S S')
    (hSφ : ∀ k S S', φ (sliceConfig Λ ζ e (k, S, S')) ≠ 0 → IsPairFilling f S S')
    {q₀ : κ × Finset n × Finset n} (hq₀ : φ (sliceConfig Λ ζ e q₀) ≠ 0) :
    ∃ z : ℂ, ∀ q, ψ (sliceConfig Λ ζ e q) = z * φ (sliceConfig Λ ζ e q) := by
  obtain ⟨z, hz⟩ := exists_sliceMatrix_eq hl hr hM ho hdet hD hψ hne hζ hKψ hSψ
  obtain ⟨w, hw⟩ := exists_sliceMatrix_eq hl hr hM ho hdet hD hφ hne hζ hKφ hSφ
  have hw0 : w ≠ 0 := fun h ↦ hq₀ (by
    have h1 := eq_smul_of_sliceMatrix (b := b) hKφ hKφ (z := 0) (fun U ↦ by
      rw [hw, h, zero_smul, zero_smul]) q₀
    rwa [zero_mul] at h1)
  refine ⟨z / w, eq_smul_of_sliceMatrix (b := b) hKψ hKφ fun U ↦ ?_⟩
  rw [hz, hw, smul_smul, div_mul_cancel₀ _ hw0]

end MatterSites

end YangMills

end LGT

end
