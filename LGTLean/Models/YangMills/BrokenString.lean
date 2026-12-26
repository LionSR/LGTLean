/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhysicalProjection
import LGTLean.Models.YangMills.StaggeredMassGap
import LGTLean.Models.YangMills.StringEnergyMatter

/-!
# The energy of a broken string: two heavy-light mesons

A compact gauge theory with fermions of the masses `m_v` of either sign, on any finite lattice and
without a cutoff, at strong coupling. Let `x'` be a vertex with `m_{x'} < 0`, filled in the lowest
state, and `y'` one with `m_{y'} > 0`, which is empty. A static quark at `x` is screened by a hole
at `x'`, joined to it by a string along a path `p₁`, and a static antiquark at `y` by a fermion at
`y'` with a string `p₂`. The energy of this state gives

`E(x, y) ≤ E₀ + |m_{x'}| + |m_{y'}| + a C (|p₁| + |p₂|) + 4 N Σ_e |ε_e|`,

the last sum over the links with an end in `{x', y'}` (`LGT.YangMills.pairEnergy_le_broken`). With
staggered fermions a vertex or one of its neighbours has the sign that is needed, so that the bound
is `2 M + 2 a C` up to the hopping terms, whatever the distance of `x` and `y`.

*Proof.* Without the hopping terms at `x'` and `y'` the Hamiltonian changes by at most
`2 N Σ_e |ε_e|`. Its lowest state has the vertices `x'` and `y'` in their lowest states
(`LGT.GaugeSystem.KogutSusskind.IsWeak.minMaxValueOn_range_eq`). In such a state `Ψ` the family

`Φ_{ij} = Σ_{ab} W(p₁)_{ia} ψ_{x',a} ψ†_{y',b} W(p₂)_{bj} Ψ`

has the norm squared `N² ‖Ψ‖²`, and the energy per norm squared increases by the masses and by the
electric energy of the strings, exactly.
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

end YangMills

end LGT

end
