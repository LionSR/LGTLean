/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StaggeredMassGap
import LGTLean.Models.YangMills.StringEnergyMatter

/-!
# A hole and a fermion joined to static charges by strings

A compact gauge theory with fermions of the masses `m_v` of either sign, on any finite lattice and
without a cutoff. Let `Ψ` be a state in which the vertex `x'` is filled and `y'` is empty, let there
be no hopping terms at these two vertices, and let the generators of the group be traceless with
`Σ_a T_a T_a = C`. For a path `p` from `x` to `x'` and a path `q` from `y'` to `y` that follow no
link twice, the family

`Φ_{ij} = Σ_{ab} W(p)_{ia} ψ_{x',a} ψ†_{y',b} W(q)_{bj} Ψ`

transforms as a static antiquark and a static quark at the vertices `y` and `x` require
(`LGT.YangMills.isCovariant_mesons`), has the norm squared `N² ‖Ψ‖²`
(`LGT.YangMills.sum_norm_mesons`) and the energy

`Σ_{ij} ⟨Φ_{ij}, H Φ_{ij}⟩ = N² (⟨Ψ, H Ψ⟩ + (a C (|p| + |q|) - m_{x'} + m_{y'}) ‖Ψ‖²)`

(`LGT.YangMills.sum_energy_mesons`), at every coupling.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

namespace LGT

/-! ### A multiplet of operators joined to a string -/

/-- Let `c_a` have the adjoints `d_a` with `d_a c_b Ψ = δ_{ab} Ψ`, and let `X c_a = c_a X'`. Then
the energy `X` of the family `Σ_a W_{ia} c_a Ψ` is that of `Σ_{ia} V_{ai} X' W_{ia}` in `Ψ`, for
operators `W_{ia}` with the adjoints `V_{ai}` that commute with the `c_a`. -/
theorem sum_basisInner_multiplet {κ M n : Type*} [AddCommGroup M] [Module ℂ M] [Fintype n]
    [DecidableEq n] {b : Module.Basis κ ℂ M} {W V : n → n → Module.End ℂ M}
    (hWV : ∀ i a, IsAdjoint b (W i a) (V a i)) {c d : n → Module.End ℂ M}
    (hcd : ∀ a, IsAdjoint b (c a) (d a)) (hcW : ∀ a i a', Commute (c a) (W i a'))
    (hcV : ∀ a a' i, Commute (c a) (V a' i)) {X X' : Module.End ℂ M}
    (hX : ∀ a, X * c a = c a * X') {Ψ : M}
    (hΨ : ∀ a a', d a (c a' Ψ) = if a = a' then Ψ else 0) :
    ∑ i, basisInner b (∑ a, W i a (c a Ψ)) (X (∑ a, W i a (c a Ψ))) =
      basisInner b Ψ ((∑ i, ∑ a, V a i * X' * W i a) Ψ) := by
  have key : ∀ i a a', basisInner b (W i a (c a Ψ)) (X (W i a' (c a' Ψ))) =
      if a' = a then basisInner b Ψ ((V a i * X' * W i a') Ψ) else 0 := fun i a a' ↦ by
    have h1 : V a i (X (W i a' (c a' Ψ))) = c a' ((V a i * X' * W i a') Ψ) := by
      have h2 : V a i * (X * (W i a' * c a')) = c a' * (V a i * X' * W i a') := by
        rw [← (hcW a' i a').eq, ← mul_assoc X, hX, mul_assoc, ← mul_assoc, ← (hcV a' a i).eq]
        simp only [mul_assoc]
      exact LinearMap.congr_fun h2 Ψ
    rw [hWV i a, h1, ← (hcd a').symm (c a Ψ), hΨ]
    split_ifs
    · rfl
    · rw [map_zero, LinearMap.zero_apply]
  simp only [map_sum, LinearMap.sum_apply, key]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

/-! ### The lowest state of a vertex -/

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- An operator that commutes with the number of fermions commutes with its functions. -/
theorem commute_diagonalOp_of_commute_totalNumber {X : Module.End ℂ (Fock n)}
    (hX : Commute (totalNumber n) X) (f : ℕ → ℂ) :
    Commute (diagonalOp fun s : Finset n ↦ f s.card) X := by
  refine (basis n).ext fun s ↦ (basis n).repr.injective (Finsupp.ext fun t ↦ ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, repr_diagonalOp, diagonalOp_basis, map_smul,
    LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases h0 : (basis n).repr (X (basis n s)) t = 0
  · rw [h0, mul_zero, mul_zero]
  · have h1 : (t.card : ℂ) = s.card := by
      have h2 := congrArg (fun f ↦ (basis n).repr f t) (LinearMap.congr_fun hX.eq (basis n s))
      have h3 : totalNumber n = diagonalOp fun s : Finset n ↦ (s.card : ℂ) :=
        (basis n).ext fun s ↦ by rw [totalNumber_basis, diagonalOp_basis]
      beta_reduce at h2
      rw [mul_apply_eq_comp, mul_apply_eq_comp, totalNumber_basis, map_smul, h3, repr_diagonalOp,
        LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
      exact mul_right_cancel₀ h0 h2
    rw [show t.card = s.card by exact_mod_cast h1]

/-- The projection onto the empty state of a vertex, or onto the filled one. -/
def extremeProj (filled : Prop) [Decidable filled] : Module.End ℂ (Fock n) :=
  diagonalOp fun s : Finset n ↦ if s.card = if filled then Fintype.card n else 0 then 1 else 0

variable (filled : Prop) [Decidable filled]

theorem extremeProj_mul_self :
    extremeProj (n := n) filled * extremeProj filled = extremeProj filled :=
  (basis n).ext fun s ↦ by
    rw [mul_apply_eq_comp, extremeProj, diagonalOp_basis, map_smul, diagonalOp_basis, smul_smul]
    split_ifs <;> simp

theorem isAdjoint_extremeProj :
    IsAdjoint (basis n) (extremeProj filled) (extremeProj filled) :=
  isAdjoint_of_eigenbasis (ev := fun s : Finset n ↦
    if s.card = if filled then Fintype.card n else 0 then 1 else 0) _ fun s ↦ by
      rw [extremeProj, diagonalOp_basis]
      split_ifs <;> simp

/-- No fermion can be created in the filled state. -/
theorem cdag_mul_extremeProj (h : filled) (a : n) : cdag a * extremeProj filled = 0 :=
  (basis n).ext fun s ↦ by
    rw [mul_apply_eq_comp, extremeProj, diagonalOp_basis, ite_eq_left h, map_smul]
    split_ifs with h1
    · rw [cdag_basis_of_mem (by rw [Finset.card_eq_iff_eq_univ s |>.1 h1]; exact mem_univ a),
        smul_zero]
      rfl
    · rw [zero_smul]
      rfl

/-- No fermion can be annihilated in the empty state. -/
theorem c_mul_extremeProj (h : ¬filled) (a : n) : c a * extremeProj filled = 0 :=
  (basis n).ext fun s ↦ by
    rw [mul_apply_eq_comp, extremeProj, diagonalOp_basis, ite_eq_right h, map_smul]
    split_ifs with h1
    · rw [Finset.card_eq_zero.1 h1, c_basis_of_notMem (Finset.notMem_empty a), smul_zero]
      rfl
    · rw [zero_smul]
      rfl

/-- The lowest state of a vertex with a mass is empty or filled. -/
theorem extremeProj_massiveVacuum (m : ℝ) :
    extremeProj (m < 0) (basis n (massiveVacuum n m)) = basis n (massiveVacuum n m) := by
  rw [extremeProj, diagonalOp_basis, massiveVacuum, ite_eq_left, one_smul]
  split_ifs
  · exact Finset.card_univ
  · exact Finset.card_empty

variable {G : Type*} [Group G] (D : G →* Matrix n n ℂ)

/-- The projection is gauge invariant. -/
theorem extremeProj_mem_invariants (m : ℝ) :
    extremeProj filled ∈ (massiveMatter D m).invariants := by
  refine Matter.mem_twist_invariants _ _ ((Matter.mem_invariants_iff _).2 fun g ↦ ?_)
  exact (commute_diagonalOp_of_commute_totalNumber (commute_totalNumber_secondQ (D g))
    fun k ↦ if k = if filled then Fintype.card n else 0 then 1 else 0).symm

theorem commute_parity_extremeProj : Commute parity (extremeProj (n := n) filled) :=
  (commute_diagonalOp_of_commute_totalNumber commute_totalNumber_parity
    fun k ↦ if k = if filled then Fintype.card n else 0 then 1 else 0).symm

end FermionFock

namespace YangMills

open RepFunctions GaugeSystem StaticColour FermionFock

section Operators

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]
  {hT : IsColourBasis T} {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {m : V → ℝ}
  {ε : E → ℂ}

/-- The strings and the anticommutation relations of the vertices with masses. -/
theorem isJWString_massiveMatter (m : V → ℝ) (v : V) :
    (massiveMatter D (m v)).IsJWString parity :=
  (isFermionSite_massiveMatter D (m v)).string

theorem isCAR_massiveMatter (m : V → ℝ) (v : V) : (massiveMatter D (m v)).IsCAR :=
  (isFermionSite_massiveMatter D (m v)).car

theorem oneBody_one_eq_totalNumber : (oneBody 1 : Module.End ℂ (Fock n)) = totalNumber n := by
  rw [oneBody_apply, totalNumber]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [Matrix.one_apply_ne hb.symm, zero_smul])
    fun h ↦ absurd (Finset.mem_univ a) h, Matrix.one_apply_eq, one_smul]
  rfl

variable {x : V} (hε : ∀ e, Λ.src e = x ∨ Λ.dst e = x → ε e = 0)

include hε

/-- An operator that commutes with the links and with the hopping terms away from the vertex `x`,
and changes the number of fermions at `x` by `s`, changes the energy by `s m_x`, if there are no
hopping terms at `x`. -/
theorem massiveHamiltonian_mul_of_charge {s : ℂ}
    {c : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hlink : ∀ e A, Commute ((system Λ fun v ↦ massiveMatter D (m v)).linkEmb e A) c)
    (hline : ∀ {u v : V} (p : Λ.Path u v) i j,
      Commute ((system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p i j) c)
    (hnum : ∀ v, (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v (totalNumber n) * c =
      c * ((system Λ fun v ↦ massiveMatter D (m v)).matterEmb v (totalNumber n) +
        (if v = x then s else 0) • 1))
    (hhop : ∀ {u v : V} (p : Λ.Path u v), u ≠ x → v ≠ x →
      Commute ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p) c) :
    massiveHamiltonian hT β plaq ε a m * c =
      c * (massiveHamiltonian hT β plaq ε a m + ((m x : ℂ) * s) • 1) := by
  classical
  have hterm : ∀ t, (massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) t * c =
      c * ((massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) t +
        (if t = .inr (.inl x) then (m x : ℂ) * s else 0) • 1) := by
    have hzero : ∀ {t}, t ≠ .inr (.inl x) →
        Commute ((massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) t) c →
        (massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) t * c =
      c * ((massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) t +
        (if t = .inr (.inl x) then (m x : ℂ) * s else 0) • 1) := fun h1 h2 ↦ by
      rw [ite_eq_right h1, zero_smul, add_zero]
      exact h2.eq
    have hhop' : ∀ (z : ℂ) {u v : V} (p : Λ.Path u v), (z ≠ 0 → u ≠ x ∧ v ≠ x) →
        Commute (z • (system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p)
          c := fun z u v p h ↦ by
      by_cases hz : z = 0
      · rw [hz, zero_smul]
        exact Commute.zero_left _
      · exact (hhop p (h hz).1 (h hz).2).smul_left _
    rintro (e | v | p | (e | e))
    · exact hzero (by simp) (hlink e _)
    · have h2 : (massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity)
          (.inr (.inl v)) = (m v : ℂ) •
            (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v (totalNumber n) := by
        change (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v ((m v : ℂ) • oneBody 1) = _
        rw [oneBody_one_eq_totalNumber, map_smul]
      rw [h2, smul_mul_assoc, hnum, ← mul_smul_comm, smul_add]
      congr 2
      by_cases hv : v = x
      · subst hv
        simp [smul_smul]
      · have h3 : (Sum.inr (Sum.inl v) : E ⊕ V ⊕ (P ⊕ P) ⊕ (E ⊕ E)) ≠ .inr (.inl x) := by simpa
        rw [ite_eq_right hv, ite_eq_right h3, zero_smul, smul_zero]
    · exact hzero (by simp) (Commute.smul_left (Commute.sum_left _ _ _ fun j _ ↦
        hline _ _ _) _)
    · exact hzero (by simp) (hhop' _ _ fun h ↦ ⟨fun h1 ↦ h (hε e (.inl h1)),
        fun h1 ↦ h (hε e (.inr h1))⟩)
    · have h3 : ε e = 0 → star (ε e) = 0 := fun h ↦ by rw [h, star_zero]
      exact hzero (by simp) (hhop' _ _ fun h ↦ ⟨fun h1 ↦ h (h3 (hε e (.inr h1))),
        fun h1 ↦ h (h3 (hε e (.inl h1)))⟩)
  rw [massiveHamiltonian, KogutSusskind.fermionicHamiltonian, Finset.sum_mul,
    Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_smul, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]

/-- **A fermion less at a vertex without hopping terms** changes the energy by its mass. -/
theorem massiveHamiltonian_mul_jwAnnihilation (i : n) :
    massiveHamiltonian hT β plaq ε a m *
        (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) x i =
      (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) x i *
        (massiveHamiltonian hT β plaq ε a m + ((m x : ℂ) * (-1)) • 1) :=
  massiveHamiltonian_mul_of_charge hε
    (fun e A ↦ (system Λ fun v ↦ massiveMatter D (m v)).commute_linkEmb_jwAnnihilation e A x i)
    (fun p j k ↦ (system Λ fun v ↦ massiveMatter D (m v)).commute_wilsonLine_jwAnnihilation
      _ p j k x i)
    (fun v ↦ by
      rw [(system Λ fun v ↦ massiveMatter D (m v)).matterNumber_mul_jwAnnihilation
        (fun _ ↦ parity) (fun _ ↦ totalNumber n) (fun _ ↦ commute_totalNumber_parity)
        (fun _ b ↦ totalNumber_mul_c b) v x i, sub_eq_add_neg]
      congr 2
      split_ifs <;> simp)
    fun p hu _ ↦ (system Λ fun v ↦ massiveMatter D (m v)).commute_fermionHopping_jwAnnihilation
      (isJWString_massiveMatter m) (isCAR_massiveMatter m) hu p i

/-- **A fermion more at a vertex without hopping terms** changes the energy by its mass. -/
theorem massiveHamiltonian_mul_jwCreation (i : n) :
    massiveHamiltonian hT β plaq ε a m *
        (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) x i =
      (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) x i *
        (massiveHamiltonian hT β plaq ε a m + ((m x : ℂ) * 1) • 1) :=
  massiveHamiltonian_mul_of_charge hε
    (fun e A ↦ (system Λ fun v ↦ massiveMatter D (m v)).commute_linkEmb_jwCreation e A x i)
    (fun p j k ↦ (system Λ fun v ↦ massiveMatter D (m v)).commute_wilsonLine_jwCreation
      _ p j k x i)
    (fun v ↦ by
      rw [(system Λ fun v ↦ massiveMatter D (m v)).matterNumber_mul_jwCreation
        (fun _ ↦ parity) (fun _ ↦ totalNumber n) (fun _ ↦ commute_totalNumber_parity)
        (fun _ b ↦ totalNumber_mul_cdag b) v x i]
      congr 2
      split_ifs <;> simp)
    fun p _ hv ↦ (system Λ fun v ↦ massiveMatter D (m v)).commute_fermionHopping_jwCreation
      (isJWString_massiveMatter m) (isCAR_massiveMatter m) hv p i

end Operators

/-! ### A hole and a fermion with a string -/

section Mesons

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {m : V → ℝ}

variable (m) in
/-- A hole at `z`, joined by a string along `p` to a colour index at `u`. -/
def holeString {u z : V} (p : Λ.Path u z) :
    n → Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p *ᵥ
    (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) z

variable (m) in
/-- A fermion at `z`, joined by a string along `p` to a colour index at `u`. -/
def fermionString {z u : V} (p : Λ.Path z u) :
    n → Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z ᵥ*
    (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p

/-- The gauge transformations of a hole with a string. -/
theorem gauge_holeString {u z : V} (p : Λ.Path u z) (g : V → G) (i : n)
    (Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val (holeString m p i Ψ) =
      ∑ k, D (g u)⁻¹ i k • holeString m p k
        (((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val Ψ) := by
  set S := system Λ fun v ↦ massiveMatter D (m v) with hS
  have h1 : conjAlgEquiv ℂ (S.gauge g) (holeString m p i) =
      (liftMatrix _ (D (g u)⁻¹) *ᵥ holeString m p) i := by
    have h2 := S.conj_gauge_jwAnnihilation (τ := fun _ ↦ parity)
      (fun v ↦ (isJWString_massiveMatter m v).mem_invariants) g z
    have h3 : conjAlgEquiv ℂ (S.gauge g) (holeString m p i) =
        ((conjAlgEquiv ℂ (S.gauge g)).mapMatrix (S.wilsonLine p) *ᵥ
          (conjAlgEquiv ℂ (S.gauge g) ∘ S.jwAnnihilation (fun _ ↦ parity) z)) i := by
      simp only [holeString, Matrix.mulVec, dotProduct, map_sum, map_mul, Function.comp_apply,
        AlgEquiv.mapMatrix_apply, Matrix.map_apply, hS]
    rw [h3, h2, S.conj_gauge_wilsonLine, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      GaugeLink.liftMatrix_mul_liftMatrix_inv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rfl
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h1
  refine (LinearMap.congr_fun h1 Ψ).trans ?_
  rw [mul_apply_eq_comp, Matrix.mulVec, dotProduct, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [liftMatrix_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]

/-- The gauge transformations of a fermion with a string. -/
theorem gauge_fermionString {z u : V} (p : Λ.Path z u) (g : V → G) (j : n)
    (Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val (fermionString m p j Ψ) =
      ∑ k, D (g u) k j • fermionString m p k
        (((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val Ψ) := by
  set S := system Λ fun v ↦ massiveMatter D (m v) with hS
  have h1 : conjAlgEquiv ℂ (S.gauge g) (fermionString m p j) =
      (fermionString m p ᵥ* liftMatrix _ (D (g u))) j := by
    have h2 := S.conj_gauge_jwCreation (τ := fun _ ↦ parity)
      (fun v ↦ (isJWString_massiveMatter m v).mem_invariants) g z
    have h3 : conjAlgEquiv ℂ (S.gauge g) (fermionString m p j) =
        ((conjAlgEquiv ℂ (S.gauge g) ∘ S.jwCreation (fun _ ↦ parity) z) ᵥ*
          (conjAlgEquiv ℂ (S.gauge g)).mapMatrix (S.wilsonLine p)) j := by
      simp only [fermionString, Matrix.vecMul, dotProduct, map_sum, map_mul, Function.comp_apply,
        AlgEquiv.mapMatrix_apply, Matrix.map_apply, hS]
    rw [h3, h2, S.conj_gauge_wilsonLine, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, GaugeLink.liftMatrix_mul_liftMatrix_inv, Matrix.one_mul,
      ← Matrix.vecMul_vecMul]
    rfl
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h1
  refine (LinearMap.congr_fun h1 Ψ).trans ?_
  rw [mul_apply_eq_comp, Matrix.vecMul, dotProduct, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [liftMatrix_apply, ← Algebra.commutes, mul_apply_eq_comp, Module.algebraMap_end_apply]

/-- **The charges of a hole and a fermion with strings**, on a gauge-invariant state. -/
theorem isCovariant_mesons {x y x' y' : V} (p : Λ.Path x x') (q : Λ.Path y' y)
    {Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : Ψ ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical) :
    (system Λ fun v ↦ massiveMatter D (m v)).IsCovariant
      (fun g ↦ (D (g x)⁻¹)ᵀ ⊗ₖ D (g y))
      fun k : n × n ↦ holeString m p k.1 (fermionString m q k.2 Ψ) := by
  rintro g ⟨i, j⟩
  have h1 := gauge_holeString (m := m) p g i (fermionString m q j Ψ)
  have h2 := gauge_fermionString (m := m) q g j Ψ
  rw [((system Λ fun v ↦ massiveMatter D (m v)).mem_physical_iff Ψ).1 hΨ g] at h2
  refine h1.trans ?_
  rw [h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [map_smul, smul_smul]
    rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {μ : Measure G} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]
  {hT : IsColourBasis T} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {ε : E → ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
theorem sum_reverse_mul_wilsonLine {x y : V} (p : Λ.Path x y) :
    ∑ q : n × n, (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p.reverse q.2 q.1 *
      (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p q.1 q.2 = Fintype.card n • 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h4 : ∀ j, ∑ i, (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p.reverse j i *
      (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p i j = 1 := fun j ↦ by
    have h4 := congrFun (congrFun ((system Λ fun v ↦ massiveMatter D (m v)).wilsonLine_reverse_mul
      (fun _ ↦ gaugeLink_isInvertible D) p) j) j
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at h4
  simp only [h4]
  rw [Finset.sum_const, Finset.card_univ]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
/-- The Hamiltonian and a number, conjugated by a string. -/
theorem sum_reverse_mul_massiveHamiltonian_mul {a₀ C : ℂ} {a : E → ℝ} (ha : ∀ e, (a e : ℂ) = a₀)
    (hC : ∑ i, (T i).val * (T i).val = C • 1) (htr : ∀ i, (T i).val.trace = 0) {x y : V}
    (p : Λ.Path x y) (hp : p.links.card = p.length) (z : ℂ) :
    ∑ q : n × n, (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p.reverse q.2 q.1 *
        (massiveHamiltonian hT β plaq ε a m + z • 1) *
          (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p q.1 q.2 =
        Fintype.card n • (massiveHamiltonian hT β plaq ε a m + (a₀ * C * p.length + z) • 1) := by
  have h1 := sum_reverse_mul_wilsonLine (D := D) (m := m) p
  have h2 := sum_reverse_mul_fermionicHamiltonian_mul
    (K := massiveCouplings Λ hT a β plaq m ε) (τ := fun _ ↦ parity) (a₀ := a₀)
    (fun e ↦ by rw [← ha e]; rfl) hC htr p hp
  have h3 : ∑ q : n × n, (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p.reverse q.2 q.1 *
      (z • 1) * (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p q.1 q.2 =
        z • (Fintype.card n • 1) := by
    rw [← h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_smul_comm, mul_one, smul_mul_assoc]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [h3]
  refine (congrArg (· + _) h2).trans ?_
  rw [smul_comm z, ← nsmul_add, add_smul (a₀ * C * p.length) z, add_assoc]

variable (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') {z : V}
  {Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

include hb

/-- The energy `X` of a hole with a string, if `X` moves past the hole. -/
theorem sum_basisInner_holeString_of_mul
    (hΨ : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z i Ψ = 0)
    {u : V} (p : Λ.Path u z) {X X' : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ]
      (⨂[ℂ] _ : E, Space D))}
    (hX : ∀ i, X * (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) z i =
      (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) z i * X') :
    ∑ i, basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) (holeString m p i Ψ)
        (X (holeString m p i Ψ)) =
      basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
        ((∑ q : n × n, (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p.reverse q.2 q.1 *
          X' * (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p q.1 q.2) Ψ) := by
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb fun v ↦ isFermionSite_massiveMatter D (m v)
  have hJ := isJWString_massiveMatter (D := D) m
  have hc := isCAR_massiveMatter (D := D) m
  rw [Fintype.sum_prod_type, ← sum_basisInner_multiplet
    (c := (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) z)
    (d := (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z)
    (V := fun a i ↦ (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p.reverse a i)
    (fun i a ↦ isAdjoint_wilsonLine (fun _ ↦ basis n) μ hD hU Λ _ hb p i a)
    (fun i ↦ hS.isAdjoint_jwAnnihilation z i)
    (fun a i j ↦ ((system Λ fun v ↦ massiveMatter D (m v)).commute_wilsonLine_jwAnnihilation
      _ p i j z a).symm)
    (fun a i j ↦ ((system Λ fun v ↦ massiveMatter D (m v)).commute_wilsonLine_jwAnnihilation
      _ p.reverse i j z a).symm) hX fun i j ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : holeString m p i Ψ = ∑ j, (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p i j
        ((system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) z j Ψ) := by
      rw [holeString, Matrix.mulVec, dotProduct, LinearMap.sum_apply]
      rfl
    rw [h1]
  · have h1 := LinearMap.congr_fun (((system Λ fun v ↦ massiveMatter D (m v)).isCARFamily hJ hc
      z).c_d j i) Ψ
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hΨ, map_zero, zero_add] at h1
    rw [h1]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]

/-- The energy `X` of a fermion with a string, if `X` moves past the fermion. -/
theorem sum_basisInner_fermionString_of_mul
    (hΨ : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) z i Ψ = 0)
    {u : V} (p : Λ.Path z u) {X X' : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ]
      (⨂[ℂ] _ : E, Space D))}
    (hX : ∀ i, X * (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z i =
      (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z i * X') :
    ∑ i, basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) (fermionString m p i Ψ)
        (X (fermionString m p i Ψ)) =
      basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
        ((∑ q : n × n, (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p.reverse q.2 q.1 *
          X' * (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p q.1 q.2) Ψ) := by
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb fun v ↦ isFermionSite_massiveMatter D (m v)
  have hJ := isJWString_massiveMatter (D := D) m
  have hc := isCAR_massiveMatter (D := D) m
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← sum_basisInner_multiplet
    (c := (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z)
    (d := (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) z)
    (W := fun i a ↦ (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p a i)
    (V := fun a i ↦ (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p.reverse i a)
    (fun i a ↦ isAdjoint_wilsonLine (fun _ ↦ basis n) μ hD hU Λ _ hb p a i)
    (fun i ↦ (hS.isAdjoint_jwAnnihilation z i).symm)
    (fun a i j ↦ ((system Λ fun v ↦ massiveMatter D (m v)).commute_wilsonLine_jwCreation
      _ p j i z a).symm)
    (fun a i j ↦ ((system Λ fun v ↦ massiveMatter D (m v)).commute_wilsonLine_jwCreation
      _ p.reverse j i z a).symm) hX fun i j ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : fermionString m p i Ψ = ∑ j,
        (system Λ fun v ↦ massiveMatter D (m v)).wilsonLine p j i
          ((system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z j Ψ) := by
      rw [fermionString, Matrix.vecMul, dotProduct, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ LinearMap.congr_fun
        ((system Λ fun v ↦ massiveMatter D (m v)).commute_wilsonLine_jwCreation _ p j i z j
          ).eq.symm Ψ
    rw [h1]
  · have h1 := LinearMap.congr_fun (((system Λ fun v ↦ massiveMatter D (m v)).isCARFamily hJ hc
      z).c_d i j) Ψ
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hΨ, map_zero, add_zero] at h1
    rw [h1]
    split_ifs <;> simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] hb in
/-- A fermion with a string does not change the other vertices. -/
theorem jwCreation_fermionString {z' : V}
    (hΨ : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z' i Ψ = 0)
    {u : V} (p : Λ.Path z u) (i j : n) :
    (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z' i
      (fermionString m p j Ψ) = 0 := by
  have hJ := isJWString_massiveMatter (D := D) m
  have hc := isCAR_massiveMatter (D := D) m
  rw [fermionString, Matrix.vecMul, dotProduct, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h1 := (system Λ fun v ↦ massiveMatter D (m v)).jwCreation_mul_comm hJ hc z' z i k
  have h2 := ((system Λ fun v ↦ massiveMatter D (m v)).commute_wilsonLine_jwCreation
    (fun _ ↦ parity) p k j z' i).eq
  rw [← mul_apply_eq_comp, ← mul_assoc, h1, neg_mul, mul_assoc, ← h2, LinearMap.neg_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, hΨ, map_zero, map_zero, neg_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] hb in
theorem re_basisInner_card_smul
    (A : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    (Φ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Φ
      ((Fintype.card n • A) Φ)).re = Fintype.card n *
        (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Φ (A Φ)).re := by
  have hN : ((Fintype.card n : ℕ) : ℂ) = ((Fintype.card n : ℝ) : ℂ) := by push_cast; rfl
  rw [← Nat.cast_smul_eq_nsmul ℂ, LinearMap.smul_apply, map_smul, smul_eq_mul, hN,
    Complex.re_ofReal_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] hb in
theorem re_basisInner_add_smul_one
    (A : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) (t : ℝ)
    (Φ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Φ ((A + (t : ℂ) • 1) Φ)).re =
      (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Φ (A Φ)).re +
        t * (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Φ Φ).re := by
  rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, one_apply_eq_self, map_smul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]

/-- The norm of a hole with a string. -/
theorem sum_norm_holeString
    (hΨ : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z i Ψ = 0)
    {u : V} (p : Λ.Path u z) :
    ∑ i, (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) (holeString m p i Ψ)
      (holeString m p i Ψ)).re = Fintype.card n *
        (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ Ψ).re := by
  have h2 := sum_basisInner_holeString_of_mul hb hΨ p (X := 1) (X' := 1) fun i ↦ by
    rw [one_mul, mul_one]
  simp only [mul_one] at h2
  rw [sum_reverse_mul_wilsonLine] at h2
  rw [← Complex.re_sum]
  exact (congrArg Complex.re h2).trans (re_basisInner_card_smul 1 _)

/-- The norm of a fermion with a string. -/
theorem sum_norm_fermionString
    (hΨ : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) z i Ψ = 0)
    {u : V} (p : Λ.Path z u) :
    ∑ i, (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) (fermionString m p i Ψ)
      (fermionString m p i Ψ)).re = Fintype.card n *
        (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ Ψ).re := by
  have h2 := sum_basisInner_fermionString_of_mul hb hΨ p (X := 1) (X' := 1) fun i ↦ by
    rw [one_mul, mul_one]
  simp only [mul_one] at h2
  rw [sum_reverse_mul_wilsonLine] at h2
  rw [← Complex.re_sum]
  exact (congrArg Complex.re h2).trans (re_basisInner_card_smul 1 _)

variable {a₀ C : ℝ} (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1)
  (htr : ∀ i, (T i).val.trace = 0)

include hC htr

/-- The energy of a hole with a string. -/
theorem sum_energy_holeString (hε : ∀ e, Λ.src e = z ∨ Λ.dst e = z → ε e = 0)
    (hΨ : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) z i Ψ = 0)
    {u : V} (p : Λ.Path u z) (hp : p.links.card = p.length) :
    ∑ i, (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) (holeString m p i Ψ)
        (massiveHamiltonian hT β plaq ε (fun _ ↦ a₀) m (holeString m p i Ψ))).re =
      Fintype.card n * ((basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
        (massiveHamiltonian hT β plaq ε (fun _ ↦ a₀) m Ψ)).re + (a₀ * C * p.length - m z) *
          (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ Ψ).re) := by
  have h4 := sum_basisInner_holeString_of_mul hb hΨ
    p (massiveHamiltonian_mul_jwAnnihilation (hT := hT) (β := β) (plaq := plaq)
      (a := fun _ ↦ a₀) hε)
  rw [sum_reverse_mul_massiveHamiltonian_mul (a₀ := a₀) (fun _ ↦ rfl) hC htr p hp] at h4
  have h5 : (a₀ * C * p.length + (m z : ℂ) * (-1) : ℂ) =
      ((a₀ * C * p.length - m z : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h5] at h4
  rw [← Complex.re_sum, ← re_basisInner_add_smul_one]
  exact (congrArg Complex.re h4).trans (re_basisInner_card_smul _ _)

/-- The energy of a fermion with a string. -/
theorem sum_energy_fermionString (hε : ∀ e, Λ.src e = z ∨ Λ.dst e = z → ε e = 0)
    (hΨ : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) z i Ψ = 0)
    {u : V} (p : Λ.Path z u) (hp : p.links.card = p.length) :
    ∑ i, (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) (fermionString m p i Ψ)
        (massiveHamiltonian hT β plaq ε (fun _ ↦ a₀) m (fermionString m p i Ψ))).re =
      Fintype.card n * ((basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
        (massiveHamiltonian hT β plaq ε (fun _ ↦ a₀) m Ψ)).re + (a₀ * C * p.length + m z) *
          (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ Ψ).re) := by
  have h4 := sum_basisInner_fermionString_of_mul hb hΨ
    p (massiveHamiltonian_mul_jwCreation (hT := hT) (β := β) (plaq := plaq)
      (a := fun _ ↦ a₀) hε)
  rw [sum_reverse_mul_massiveHamiltonian_mul (a₀ := a₀) (fun _ ↦ rfl) hC htr p hp] at h4
  have h5 : (a₀ * C * p.length + (m z : ℂ) * 1 : ℂ) = ((a₀ * C * p.length + m z : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h5] at h4
  rw [← Complex.re_sum, ← re_basisInner_add_smul_one]
  exact (congrArg Complex.re h4).trans (re_basisInner_card_smul _ _)

variable {x y x' y' : V}
  (hΨx : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) x' i Ψ = 0)
  (hΨy : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) y' i Ψ = 0)
  (p : Λ.Path x x') (q : Λ.Path y' y)

include hΨx hΨy

omit hC htr in
/-- **The norm of a hole and a fermion, with strings**, on a state in which the vertex `x'` of the
hole is filled and the vertex `y'` of the fermion is empty. -/
theorem sum_norm_mesons :
    ∑ k : n × n, (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (holeString m p k.1 (fermionString m q k.2 Ψ))
        (holeString m p k.1 (fermionString m q k.2 Ψ))).re =
      Fintype.card n ^ 2 *
        (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ Ψ).re := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦
    sum_norm_holeString hb (fun i ↦ jwCreation_fermionString hΨx q i j) p, ← Finset.mul_sum,
    sum_norm_fermionString hb hΨy q]
  ring

/-- **The energy of a hole and a fermion, with strings**, without hopping terms at their vertices.
The hole is joined to the colour index at `x` and the fermion to that at `y`. -/
theorem sum_energy_mesons (hεx : ∀ e, Λ.src e = x' ∨ Λ.dst e = x' → ε e = 0)
    (hεy : ∀ e, Λ.src e = y' ∨ Λ.dst e = y' → ε e = 0) (hp : p.links.card = p.length)
    (hq : q.links.card = q.length) :
    ∑ k : n × n, (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (holeString m p k.1 (fermionString m q k.2 Ψ)) (massiveHamiltonian hT β plaq ε
          (fun _ ↦ a₀) m (holeString m p k.1 (fermionString m q k.2 Ψ)))).re =
      Fintype.card n ^ 2 *
        ((basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
          (massiveHamiltonian hT β plaq ε (fun _ ↦ a₀) m Ψ)).re +
        (a₀ * C * (p.length + q.length) - m x' + m y') *
          (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ Ψ).re) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦
    sum_energy_holeString hb hC htr hεx (fun i ↦ jwCreation_fermionString hΨx q i j) p hp,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_norm_fermionString hb hΨy q,
    sum_energy_fermionString hb hC htr hεy hΨy q hq]
  ring

end Mesons

end YangMills

end LGT

end
