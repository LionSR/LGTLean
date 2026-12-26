/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SU2ChainGroundState
import LGTLean.Models.YangMills.EliminationUnitary
import LGTLean.Models.YangMills.StaticFermionsUnitary
import LGTLean.Net.CurveEvolution
import LGTLean.Reduction.SpinHalfStringBreaking

/-!
# The breaking of a string in the `SU(2)` lattice gauge theory in one dimension

The Kogut–Susskind Hamiltonian of `SU(2)` with one flavour of staggered fermions on an open chain,
without a cutoff of the electric field, with a static charge in the defining representation at each
end:

`H = a Σ_e E_e² + M Σ_v (±1) ψ†_v ψ_v + Σ_e (ε_e ψ†_e U_e ψ_{e+1} + h.c.)`

(`LGT.SU2OpenChain.stringHamiltonian`). The static charges are the sites `0` and `k + 2` with one
fermion each, whose links have no hop and no electric energy; the fermions move on the sites
`1, …, k + 1`. Up to a constant the mass term is `M` times the number of quarks, the difference to
the staggered filling. The string `LGT.SU2OpenChain.stringState` has no quarks and the flux of the
static charges on all `k` links, with the energy `(3/4) a k`. The broken string
`LGT.SU2OpenChain.brokenState` has one quark next to each static charge, and no flux.

* `LGT.SU2OpenChain.exists_string_breaking`: **at resonance the string breaks**: near `2 M = (3/4) a
  k` there is a mass at which the string goes over into the broken string almost completely, at a
  time that is at most exponential in `k`.
* `LGT.SU2OpenChain.string_survival_ge`: **away from the resonance the string stays for all times.**

The time evolution is a solution of the Schrödinger equation in the space of the gauge-invariant
algebraic states (`LGT.IsSchroedingerCurve`). It exists
(`LGT.SU2OpenChain.exists_isSchroedingerCurve`), and the statements hold for every solution.

A lower bound of the time, exponential in `M / a`, for the string of `SU(N)` is
`LGT.YangMills.exists_isLongLivedString_specialUnitary`. Its initial state is another one, close to
the bare string for local observables, its static charges are not sites of the chain, and its
constants are not computed. The initial state here is the bare string.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct ComplexConjugate ComplexOrder

noncomputable section

namespace LGT

namespace SU2OpenChain

open RepFunctions YangMills FermionChain SpinHalfChain SpinHalfString
open Schwinger (chain chainTree)

variable {k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t : ι → lieAlgebra (specialUnitaryHom (Fin 2))} {a M : ℝ} {ε : Fin (k + 2) → ℂ}

/-- The electric coupling: `a` on the links between the sites `1, …, k + 1`. -/
def innerCoupling (k : ℕ) (a : ℝ) (e : Fin (k + 2)) : ℝ :=
  if 1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ k then a else 0

/-- The staggered mass on the sites `1, …, k + 1`: `-M` on the full sites, of the parity `p`, and
`M` on the empty ones. -/
def staggeredMass (k p : ℕ) (M : ℝ) (v : Fin (k + 2 + 1)) : ℝ :=
  if 1 ≤ (v : ℕ) ∧ (v : ℕ) ≤ k + 1 then (if ((v : ℕ) + p) % 2 = 0 then -M else M) else 0

/-- **The Hamiltonian of the chain between two static charges.** -/
def stringHamiltonian (ht : IsColourBasis t) (p : ℕ) (a M : ℝ) (ε : Fin (k + 2) → ℂ) :
    Module.End ℂ ((⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin (k + 2), Space (specialUnitaryHom (Fin 2)))) :=
  hamiltonian ht (innerCoupling k a) (staggeredMass k p M) ε

/-- The normalized state of the matter for a path of spins. -/
def unitState (k : ℕ) (s : ℕ → Site) : ⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2) :=
  normalized (jwCd (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2))) (emptyState _) (site (k + 2))
    (k + 3)
    (occupationBasis _) s

/-- **The string**, a gauge-invariant unit vector. -/
def stringState (k p : ℕ) : (⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
    (⨂[ℂ] _ : Fin (k + 2), Space (specialUnitaryHom (Fin 2))) :=
  dressed (k + 2) (unitState k (string k p))

/-- **The broken string**, a gauge-invariant unit vector. -/
def brokenState (k p : ℕ) : (⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
    (⨂[ℂ] _ : Fin (k + 2), Space (specialUnitaryHom (Fin 2))) :=
  dressed (k + 2) (unitState k (broken k p))

/-- The gauge-invariant states with one fermion at each static charge and with half filling. -/
abbrev stringSector (k : ℕ) := physicalSector (N := 2) (k + 2) 1 (k + 1) (k + 3) 1

/-! ### The matrix of the Hamiltonian -/

/-- The operator of the matter. -/
def matterOperator (k p : ℕ) (a M : ℝ) (ε : Fin (k + 2) → ℂ) :
    Module.End ℂ (⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2)) :=
  diagonalPart (innerCoupling k a) (staggeredMass k p M) +
    hopping (jwCd (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2)))
      (jwC (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2))) (site (k + 2)) (k + 2 + 1) (amplitude ε)

/-- The unit vectors with the phases that make the hops negative. -/
def phasedState (ε : Fin (k + 2) → ℂ) (x : SpinHalfString.sector k) :
    ⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2) :=
  conj (pathPhase (amplitude ε) (k + 3) x.val) • unitState k x.val

/-- The absolute values of the amplitudes. -/
def absAmplitude (ε : Fin (k + 2) → ℂ) (v : ℕ) : ℝ := ‖amplitude ε v‖

/-- The energy of a path, up to a constant, is the electric energy and the mass of the quarks. -/
theorem energy_eq (hk : k % 2 = 1) {s : ℕ → Site} :
    ∑ e : Fin (k + 2), innerCoupling k a e * ((spin s (e + 1) : ℝ) / 2 * (spin s (e + 1) / 2 + 1)) +
      ∑ v : Fin (k + 2 + 1), staggeredMass k p M v * ((s v).number : ℝ) =
    electricEnergy k (3 * a / 4) s + M * quarksBelow p s (k + 2) - M * (k + 1) := by
  have h1 : ∑ e : Fin (k + 2),
      innerCoupling k a e * ((spin s (e + 1) : ℝ) / 2 * (spin s (e + 1) / 2 + 1)) =
        electricEnergy k (3 * a / 4) s := by
    refine (Fin.sum_univ_eq_sum_range (fun e ↦ (if 1 ≤ e ∧ e ≤ k then a else 0) *
      ((spin s (e + 1) : ℝ) / 2 * (spin s (e + 1) / 2 + 1))) (k + 2)).trans ?_
    rw [electricEnergy, ← Finset.sum_Ico_add' _ 1 (k + 1) 1]
    refine (Finset.sum_subset (fun e he ↦ ?_) fun e _ he ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun e he ↦ ?_)
    · have := Finset.mem_Ico.1 he
      exact Finset.mem_range.2 (by omega)
    · rw [Finset.mem_Ico] at he
      rw [ite_eq_right (by omega), zero_mul]
    · have := Finset.mem_Ico.1 he
      rw [ite_eq_left (by omega), linkEnergy]
      ring
  have h2 : ∑ v : Fin (k + 2 + 1), staggeredMass k p M v * ((s v).number : ℝ) =
      M * quarksBelow p s (k + 2) - M * (k + 1) := by
    refine (Fin.sum_univ_eq_sum_range (fun v ↦ (if 1 ≤ v ∧ v ≤ k + 1 then
      (if (v + p) % 2 = 0 then -M else M) else 0) * ((s v).number : ℝ)) (k + 2 + 1)).trans ?_
    have h3 : (∑ v ∈ Finset.Ico 1 (k + 2), (filling p v : ℝ)) = k + 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      have h4 := sum_filling p (m + 1)
      rw [show 1 + 2 * (m + 1) = 2 * m + 1 + 2 by ring] at h4
      rw [← Nat.cast_sum, h4]
      push_cast
      ring
    rw [← h3, quarksBelow, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (fun v hv ↦ ?_) fun v _ hv ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun v hv ↦ ?_)
    · have := Finset.mem_Ico.1 hv
      exact Finset.mem_range.2 (by omega)
    · rw [Finset.mem_Ico] at hv
      rw [ite_eq_right (by omega), zero_mul]
    · have := Finset.mem_Ico.1 hv
      rw [ite_eq_left (by omega), quarks, filling]
      split_ifs
      · cases s v <;> simp [Site.number] <;> ring
      · simp
  rw [h1, h2]
  ring

/-- The matrix of the Hamiltonian in the phased states is real. -/
def realMatrix (k p : ℕ) (a M : ℝ) (ε : Fin (k + 2) → ℂ) : Matrix (SpinHalfString.sector k)
    (SpinHalfString.sector k) ℝ :=
  StringBreaking.ham (fun x ↦ electricEnergy k (3 * a / 4) x.val)
    (fun x ↦ (quarksBelow p x.val (k + 2) : ℝ))
    (hopMatrix (jwCd (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2)))
      (jwC (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2))) (emptyState _) (site (k + 2))
      (occupationBasis _) k (absAmplitude ε)) M

/-- The factor between the phased unit vector and the state of the path. -/
def factor (ε : Fin (k + 2) → ℂ) (x : SpinHalfString.sector k) : ℂ :=
  conj (pathPhase (amplitude ε) (k + 3) x.val) *
    (((√(normSq (occupationBasis (Fin (k + 2 + 1))) (fluxState (k + 2) x.val)))⁻¹ : ℝ) : ℂ)

theorem phasedState_eq (x : SpinHalfString.sector k) :
    phasedState ε x = factor ε x • fluxState (k + 2) x.val := by
  rw [factor, mul_smul]
  rfl

/-- The electric energy and the mass are diagonal in the phased states. -/
theorem diagonalPart_phasedState (hk : k % 2 = 1) (x : SpinHalfString.sector k) :
    diagonalPart (innerCoupling k a) (staggeredMass k p M) (phasedState ε x) =
      ((electricEnergy k (3 * a / 4) x.val + M * quarksBelow p x.val (k + 2) -
        M * (k + 1) : ℝ) : ℂ) •
        phasedState ε x := by
  rw [phasedState_eq, map_smul, diagonalPart_fluxState, smul_comm, ← energy_eq (p := p) hk]
  push_cast
  rfl

theorem basisInner_phasedState (x y : SpinHalfString.sector k) :
    basisInner (occupationBasis _) (phasedState ε x) (phasedState ε y) =
      if x = y then 1 else 0 := by
  classical
  have h1 := basisInner_normalized (N := k + 3) (isAdjoint_jw (V := Fin (k + 2 + 1))
    (D := specialUnitaryHom (Fin 2))) isFermion_jw injOn_site x.property.1 y.property.1
  simp only [phasedState, unitState, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    RingHom.id_apply, Complex.conj_conj]
  rw [h1]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_pathPhase, one_pow, Complex.ofReal_one]
  · rw [ite_eq_right hxy, ite_eq_right fun h ↦ hxy (Subtype.ext h), mul_zero, mul_zero]

/-- **The matrix of the Hamiltonian** in the phased states of the paths. -/
theorem basisInner_matterOperator (hk : k % 2 = 1)
    (hε0 : ∀ e : Fin (k + 2), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ k) → ε e = 0)
    (x y : SpinHalfString.sector k) :
    basisInner (occupationBasis _) (phasedState ε x) (matterOperator k p a M ε (phasedState ε y)) =
      (realMatrix k p a M ε x y : ℂ) + if x = y then ((-(M * (k + 1)) : ℝ) : ℂ) else 0 := by
  have hb := isAdjoint_jw (V := Fin (k + 2 + 1)) (D := specialUnitaryHom (Fin 2))
  have h := isFermion_jw (V := Fin (k + 2 + 1)) (D := specialUnitaryHom (Fin 2))
  have hx := x.property.1
  have hy := y.property.1
  have h1 := diagonalPart_phasedState (ε := ε) (a := a) (p := p) (M := M) hk y
  have h2 : basisInner (occupationBasis _) (phasedState ε x)
      (hopping (jwCd (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2)))
        (jwC (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2))) (site (k + 2)) (k + 2 + 1) (amplitude ε)
          (phasedState ε y)) = -(hopMatrix (jwCd (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2)))
      (jwC (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2))) (emptyState _) (site (k + 2))
      (occupationBasis _) k (absAmplitude ε) x y : ℂ) := by
    have h3 := phase_mul_basisInner_hopping_eq (N := k + 2 + 1) hb h injOn_site (amplitude ε) hy hx
    set nx := (√(normSq (occupationBasis (Fin (k + 2 + 1))) (fluxState (k + 2) x.val)))⁻¹ with hnx
    set ny := (√(normSq (occupationBasis (Fin (k + 2 + 1))) (fluxState (k + 2) y.val)))⁻¹ with hny
    have h4 : hopMatrix (jwCd (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2)))
        (jwC (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2))) (emptyState _) (site (k + 2))
        (occupationBasis _) k (absAmplitude ε) x y = nx * ny *
          ∑ v ∈ Finset.range (k + 2 + 1 - 1), ‖amplitude ε v‖ *
            ((basisInner (occupationBasis _) (fluxState (k + 2) x.val)
              (fermionHop (jwCd (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2)))
                (jwC (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2))) (site (k + 2) v)
                  (site (k + 2) (v + 1)) (fluxState (k + 2) y.val))).re +
            (basisInner (occupationBasis _) (fluxState (k + 2) y.val)
              (fermionHop (jwCd (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2)))
                (jwC (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2))) (site (k + 2) v)
                  (site (k + 2) (v + 1)) (fluxState (k + 2) x.val))).re) := by
      rw [hopMatrix_apply, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun v hv ↦ ?_).trans
        (Finset.sum_subset (fun v hv ↦ ?_) fun v _ hv ↦ ?_)
      · rw [absAmplitude, element, element, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
        change ‖amplitude ε v‖ * (_ * (nx * ny) + _ * (ny * nx)) = _
        rw [mul_comm ny nx]
        have h5 : ∀ t A B n : ℝ, t * (A * n + B * n) = n * (t * (A + B)) := fun t A B n ↦ by ring
        exact h5 _ _ _ _
      · have := Finset.mem_Ico.1 hv
        exact Finset.mem_range.2 (by omega)
      · rw [Finset.mem_Ico] at hv
        have h5 : amplitude ε v = 0 := by
          rw [amplitude]
          split_ifs with h6
          · exact hε0 ⟨v, h6⟩ (by
              simp only
              omega)
          · rfl
        rw [h5, norm_zero, zero_mul, mul_zero]
    rw [h4, phasedState_eq, phasedState_eq]
    simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, factor, map_mul,
      Complex.conj_conj, Complex.conj_ofReal]
    rw [← hnx, ← hny]
    calc _ = (nx * ny : ℂ) * (pathPhase (amplitude ε) (k + 3) x.val *
          basisInner (occupationBasis _) (fluxState (k + 2) x.val)
            (hopping (jwCd (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2)))
              (jwC (Fin (k + 2 + 1)) (specialUnitaryHom (Fin 2))) (site (k + 2)) (k + 2 + 1)
                (amplitude ε) (fluxState (k + 2) y.val)) *
          conj (pathPhase (amplitude ε) (k + 3) y.val)) := by ring
      _ = _ := by
        refine (congrArg ((nx * ny : ℂ) * ·) h3).trans ?_
        rw [mul_neg, Complex.ofReal_mul, Complex.ofReal_mul]
        rfl
  rw [matterOperator, LinearMap.add_apply, map_add, h1, h2, map_smul, basisInner_phasedState,
    realMatrix]
  by_cases hxy : x = y
  · subst hxy
    simp [StringBreaking.ham]
    ring
  · simp [StringBreaking.ham, hxy]

theorem span_phasedState : Submodule.span ℂ (Set.range (phasedState (k := k) ε)) =
    matterSector (k + 2) 1 (k + 1) (k + 3) 1 := by
  have hb := isAdjoint_jw (V := Fin (k + 2 + 1)) (D := specialUnitaryHom (Fin 2))
  have h := isFermion_jw (V := Fin (k + 2 + 1)) (D := specialUnitaryHom (Fin 2))
  rw [matterSector, ← span_pathState_eq_sector hb h injOn_site exists_site]
  have hne : ∀ x : SpinHalfString.sector k, ∃ z : ℂ, z ≠ 0 ∧
      phasedState ε x = z • fluxState (k + 2) x.val := fun x ↦ by
    have h1 := normSq_pathState_pos (N := k + 3) hb h injOn_site x.property.1
    have h2 : pathPhase (amplitude ε) (k + 3) x.val ≠ 0 := norm_ne_zero_iff.1 (by
      rw [norm_pathPhase]
      exact one_ne_zero)
    refine ⟨conj (pathPhase (amplitude ε) (k + 3) x.val) * _, mul_ne_zero
      ((map_ne_zero _).2 h2) (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 h1).ne')), ?_⟩
    rw [mul_smul]
    rfl
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, -, hz⟩ := hne x
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.val, x.property, rfl⟩)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz0, hz⟩ := hne ⟨s, hs⟩
    refine (Submodule.smul_mem_iff _ hz0).1 ?_
    have h1 : z • fluxState (k + 2) s ∈ Submodule.span ℂ (Set.range (phasedState ε)) := by
      rw [← hz]
      exact Submodule.subset_span ⟨_, rfl⟩
    exact h1

theorem matterOperator_mem (hk : k % 2 = 1)
    (hε0 : ∀ e : Fin (k + 2), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ k) → ε e = 0)
    (x : SpinHalfString.sector k) :
    matterOperator k p a M ε (phasedState ε x) ∈ Submodule.span ℂ (Set.range (phasedState ε)) := by
  have hx : phasedState ε x ∈ matterSector (k + 2) 1 (k + 1) (k + 3) 1 := by
    rw [← span_phasedState (ε := ε)]
    exact Submodule.subset_span ⟨x, rfl⟩
  have h := isFermion_jw (V := Fin (k + 2 + 1)) (D := specialUnitaryHom (Fin 2))
  have h1 : diagonalPart (innerCoupling k a) (staggeredMass k p M) (phasedState ε x) ∈
      matterSector (k + 2) 1 (k + 1) (k + 3) 1 := by
    rw [diagonalPart_phasedState hk]
    exact Submodule.smul_mem _ _ hx
  rw [span_phasedState, matterOperator, LinearMap.add_apply, hopping, LinearMap.sum_apply]
  refine add_mem h1 (Submodule.sum_mem _ fun v hv ↦ ?_)
  have hv := Finset.mem_range.1 hv
  by_cases hv' : 1 ≤ v ∧ v ≤ k
  · exact add_mem
      (Submodule.smul_mem _ _ (hop_mem_sector h injOn_site (by omega) (by omega) (by omega)
        (by omega) hx))
      (Submodule.smul_mem _ _ (hop_mem_sector h injOn_site (by omega) (by omega) (by omega)
        (by omega) hx))
  · have h2 : amplitude ε v = 0 := by
      rw [amplitude]
      split_ifs with h3
      · exact hε0 ⟨v, h3⟩ hv'
      · rfl
    rw [h2, map_zero, zero_smul, zero_smul, add_zero, LinearMap.zero_apply]
    exact zero_mem _

/-! ### The time evolution -/

/-- The inner product of two gauge-invariant states is that of the states of the matter. -/
theorem latticeInner_dressed (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ]
    (χ χ' : ⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2)) :
    latticeInner (fun _ ↦ FermionFock.basis (Fin 2)) μ (dressed (k + 2) χ) (dressed (k + 2) χ') =
      basisInner (occupationBasis _) χ χ' :=
  latticeInner_removal_symm_constant (bM := fun _ : Fin (k + 2 + 1) ↦ FermionFock.basis (Fin 2))
    (fun _ g ↦ FermionFock.isAdjoint_charge specialUnitaryHom_mem_unitaryGroup g)
    (chainTree (k + 2))
      (fun v ↦ (isCharge_fermions (D := specialUnitaryHom (Fin 2)) v).isRegularRep)
    continuous_specialUnitaryHom μ χ χ'

/-- A solution of the Schrödinger equation in the sector is given by one for the matter. -/
theorem exists_matter_curve (ht : IsColourBasis t) {Ψ : ℝ → (⨂[ℂ] _ : Fin (k + 2 + 1),
      FermionFock.Fock (Fin 2)) ⊗[ℂ] (⨂[ℂ] _ : Fin (k + 2), Space (specialUnitaryHom (Fin 2)))}
    (hΨ : IsSchroedingerCurve (stringHamiltonian ht p a M ε) Ψ) (hs : ∀ τ, Ψ τ ∈ stringSector k) :
    ∃ χ : ℝ → ⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2),
      IsSchroedingerCurve (matterOperator k p a M ε) χ ∧ (∀ τ, dressed (k + 2) (χ τ) = Ψ τ) ∧
        ∀ τ, χ τ ∈ matterSector (k + 2) 1 (k + 1) (k + 3) 1 := by
  choose χ hχ hχ' using fun τ ↦ mem_physicalSector.1 (hs τ)
  have hval : ∀ χ : ⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2),
      value 1 (dressed (k + 2) χ) = χ := value_one_removal_symm_constant (chainTree (k + 2)) fun v ↦
    (isCharge_fermions (D := specialUnitaryHom (Fin 2)) v).isRegularRep
  refine ⟨χ, ?_, hχ', hχ⟩
  have h1 := hΨ.map (value 1)
  have h2 : (fun τ ↦ value 1 (Ψ τ)) = χ := funext fun τ ↦ by rw [← hχ', hval]
  have h3 : (fun τ ↦ value 1 (-Complex.I • stringHamiltonian ht p a M ε (Ψ τ))) =
      fun τ ↦ -Complex.I • matterOperator k p a M ε (χ τ) := funext fun τ ↦ by
    have h4 : stringHamiltonian ht p a M ε (dressed (k + 2) (χ τ)) =
        dressed (k + 2) (matterOperator k p a M ε (χ τ)) :=
      hamiltonian_apply ht _ _ ε (mem_matterSector.1 (hχ τ)).1
    rw [map_smul, ← hχ', h4, hval]
  rw [h2, h3] at h1
  exact h1

theorem coe_step_zero (hk : k % 2 = 1) : (step hk p 0).val = string k p :=
    coe_step hk (Nat.zero_le k)

theorem coe_step_last (hk : k % 2 = 1) : (step hk p k).val = broken k p :=
  (coe_step hk le_rfl).trans (breakingPath_last hk)

/-- **The time evolution exists** in the space of the gauge-invariant algebraic states: the
Schrödinger equation has a solution that starts in the string. -/
theorem exists_isSchroedingerCurve (ht : IsColourBasis t) (hk : k % 2 = 1)
    (hε0 : ∀ e : Fin (k + 2), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ k) → ε e = 0) :
    ∃ Ψ, IsSchroedingerCurve (stringHamiltonian ht p a M ε) Ψ ∧ Ψ 0 = stringState k p ∧
      ∀ τ, Ψ τ ∈ stringSector k := by
  obtain ⟨χ, h1, h2, h3⟩ := LGT.exists_isSchroedingerCurve
    (basisInner_phasedState (ε := ε)) (matterOperator_mem (a := a) (M := M) (p := p) hk hε0)
      (step hk p 0)
  simp only [span_phasedState] at h3
  set z := pathPhase (amplitude ε) (k + 3) (step hk p 0).val with hz
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, norm_pathPhase, one_pow,
      Complex.ofReal_one]
  refine ⟨fun τ ↦ dressed (k + 2) (z • χ τ), ?_, ?_, fun τ ↦
    mem_physicalSector.2 ⟨_, Submodule.smul_mem _ _ (h3 τ), rfl⟩⟩
  · have h4 := h1.map (dressed (k + 2) ∘ₗ (z • LinearMap.id))
    have h5 : ∀ τ, dressed (k + 2) (z • (-Complex.I • matterOperator k p a M ε (χ τ))) =
        -Complex.I • stringHamiltonian ht p a M ε (dressed (k + 2) (z • χ τ)) := fun τ ↦ by
      have h6 : stringHamiltonian ht p a M ε (dressed (k + 2) (z • χ τ)) =
          dressed (k + 2) (matterOperator k p a M ε (z • χ τ)) :=
        hamiltonian_apply ht _ _ ε (mem_matterSector.1 (Submodule.smul_mem _ _ (h3 τ))).1
      rw [h6, map_smul (matterOperator k p a M ε), smul_comm z, map_smul (dressed (k + 2)) (-_)]
    rw [IsSchroedingerCurve, ← funext h5]
    exact h4
  · simp only
    rw [h2, phasedState, ← hz, smul_smul, hzz, one_smul, coe_step_zero, stringState]

/-- The transition amplitude between two states of paths, for every solution. -/
theorem norm_latticeInner_eq (ht : IsColourBasis t) (hk : k % 2 = 1)
    (hε0 : ∀ e : Fin (k + 2), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ k) → ε e = 0)
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ]
    {Ψ : ℝ → (⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin (k + 2), Space (specialUnitaryHom (Fin 2)))}
    (hΨ : IsSchroedingerCurve (stringHamiltonian ht p a M ε) Ψ) (hs : ∀ τ, Ψ τ ∈ stringSector k)
    {S : SpinHalfString.sector k} (hS : Ψ 0 = dressed (k + 2) (unitState k S.val))
    (x : SpinHalfString.sector k) (τ : ℝ) :
    ‖latticeInner (fun _ ↦ FermionFock.basis (Fin 2)) μ
      (dressed (k + 2) (unitState k x.val)) (Ψ τ)‖ =
      ‖NormedSpace.exp ((τ : ℂ) • (-Complex.I •
        (realMatrix k p a M ε).map Complex.ofReal)) x S‖ := by
  obtain ⟨χ, h1, h2, h3⟩ := exists_matter_curve ht hΨ hs
  have h4 : χ 0 = unitState k S.val := dressed_injective ((h2 0).trans hS)
  set z := conj (pathPhase (amplitude ε) (k + 3) S.val) with hz
  have h5 : IsSchroedingerCurve (matterOperator k p a M ε) fun τ ↦ z • χ τ := by
    have h6 := h1.map (z • LinearMap.id)
    refine (congrArg (HasCurveDeriv fun τ ↦ z • χ τ) (funext fun τ ↦ ?_)).mp h6
    change z • (-Complex.I • matterOperator k p a M ε (χ τ)) = _
    rw [map_smul, smul_comm]
  have h6 := h5.norm_basisInner_eq (basisInner_phasedState (ε := ε))
    (fun τ ↦ by rw [span_phasedState]; exact Submodule.smul_mem _ _ (h3 τ))
    (basisInner_matterOperator (a := a) (M := M) (p := p) hk hε0) (S := S)
    (by rw [h4]; rfl) τ x
  rw [← h6, ← h2 τ, latticeInner_dressed, phasedState]
  simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, norm_mul, hz,
    RCLike.norm_conj, norm_pathPhase, one_mul]

/-- **At resonance the string of the `SU(2)` lattice gauge theory breaks.** Let the number `k ≥ 3`
of the links between the sites `1, …, k + 1` be odd, and let the hopping amplitudes on them satisfy
`0 < θ₀ ≤ |ε_e| ≤ θ ≤ 3 a / 160`. There are a mass `M` with `|2 M - (3/4) a k| ≤ 640 θ² / (3 a)` and
a time

`0 < τ ≤ π k / (θ₁ (θ₁ / (5 M))^{k - 1})`, `θ₁ = θ₀ / √2`,

such that for every solution `Ψ` of the Schrödinger equation in the gauge-invariant states that
starts in the string, the amplitude of the broken string at the time `τ` is at least `1 - 1622 θ² /
a²`. There is no cutoff of the electric field, and the condition on `θ` does not depend on `k`. -/
theorem exists_string_breaking (ht : IsColourBasis t) (hk : k % 2 = 1) (hk3 : 3 ≤ k) (ha : 0 < a)
    {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀)
    (hε : ∀ e : Fin (k + 2), 1 ≤ (e : ℕ) → (e : ℕ) ≤ k → θ₀ ≤ ‖ε e‖ ∧ ‖ε e‖ ≤ θ)
    (hε0 : ∀ e : Fin (k + 2), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ k) → ε e = 0) (hθ : θ ≤ 3 * a / 160)
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] :
    ∃ M τ : ℝ, |2 * M - 3 / 4 * a * k| ≤ 640 * θ ^ 2 / (3 * a) ∧ 0 < τ ∧
      τ ≤ Real.pi * k / (θ₀ / √2 * (θ₀ / √2 / (5 * M)) ^ (k - 1)) ∧
      ∀ Ψ, IsSchroedingerCurve (stringHamiltonian ht p a M ε) Ψ → Ψ 0 = stringState k p →
        (∀ s, Ψ s ∈ stringSector k) → 1 - 1622 * (θ / a) ^ 2 ≤
          ‖latticeInner (fun _ ↦ FermionFock.basis (Fin 2)) μ (brokenState k p) (Ψ τ)‖ := by
  have hw : ∀ v, 1 ≤ v → v ≤ k → θ₀ ≤ absAmplitude ε v ∧ absAmplitude ε v ≤ θ := fun v h1 h2 ↦ by
    rw [absAmplitude, amplitude, dite_eq_left (by omega : v < k + 2)]
    exact hε ⟨v, by omega⟩ h1 h2
  obtain ⟨M, τ, h1, h2, h3, h4⟩ := SpinHalfString.exists_breaking (p := p)
    (isAdjoint_jw (V := Fin (k + 2 + 1)) (D := specialUnitaryHom (Fin 2))) isFermion_jw
    (e := site (k + 2)) injOn_site hk hk3 (a := 3 * a / 4) (by positivity)
    (w := absAmplitude ε) hθ₀ (fun v h1 h2 ↦ (hw v h1 h2).1) (fun v h1 h2 ↦ (hw v h1 h2).2)
    (by linarith)
  refine ⟨M, τ, ?_, h2, h3, fun Ψ hΨ hΨ0 hs ↦ ?_⟩
  · rw [show 3 / 4 * a * (k : ℝ) = k * (3 * a / 4) by ring]
    refine h1.trans (le_of_eq ?_)
    field_simp
    ring
  · have h5 := norm_latticeInner_eq ht hk hε0 μ hΨ hs (S := step hk p 0)
      (by rw [coe_step_zero]; exact hΨ0) (step hk p k) τ
    rw [coe_step_last] at h5
    refine le_trans ?_ (h4.trans_eq h5.symm)
    have h6 : (θ / (3 * a / 4)) ^ 2 = 16 / 9 * (θ / a) ^ 2 := by
      have h7 : θ / (3 * a / 4) = 4 / 3 * (θ / a) := by field_simp
      rw [h7]
      ring
    rw [h6]
    nlinarith [sq_nonneg (θ / a)]

/-- **Away from the resonance the string of the `SU(2)` lattice gauge theory stays for all times.**
Let `k ≥ 3` be odd, `|ε_e| ≤ θ`, `0 < Δ ≤ 3 a / 16`, and `2 M ≥ (3/4) a k + Δ` or `(3/4) a k - 3 a /
16 ≤ 2 M ≤ (3/4) a k - Δ`. For every solution of the Schrödinger equation in the gauge-invariant
states that starts in the string, the amplitude of the string is at least `1 - 384 θ² / (a Δ)` at
every time. -/
theorem string_survival_ge (ht : IsColourBasis t) (hk : k % 2 = 1) (hk3 : 3 ≤ k) (ha : 0 < a)
    {θ Δ : ℝ} (hθ : 0 < θ) (hε : ∀ e, ‖ε e‖ ≤ θ)
    (hε0 : ∀ e : Fin (k + 2), ¬(1 ≤ (e : ℕ) ∧ (e : ℕ) ≤ k) → ε e = 0) (hΔ : 0 < Δ)
    (hΔa : Δ ≤ 3 * a / 16)
    (hM : 3 / 4 * a * k + Δ ≤ 2 * M ∨
      3 / 4 * a * k - 3 * a / 16 ≤ 2 * M ∧ 2 * M ≤ 3 / 4 * a * k - Δ)
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ]
    {Ψ : ℝ → (⨂[ℂ] _ : Fin (k + 2 + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin (k + 2), Space (specialUnitaryHom (Fin 2)))}
    (hΨ : IsSchroedingerCurve (stringHamiltonian ht p a M ε) Ψ) (hΨ0 : Ψ 0 = stringState k p)
    (hs : ∀ s, Ψ s ∈ stringSector k) (τ : ℝ) : 1 - 384 * (θ ^ 2 / (a * Δ)) ≤
      ‖latticeInner (fun _ ↦ FermionFock.basis (Fin 2)) μ (stringState k p) (Ψ τ)‖ := by
  have hw : ∀ v, 1 ≤ v → v ≤ k → absAmplitude ε v ≤ θ := fun v h1 h2 ↦ by
    rw [absAmplitude, amplitude, dite_eq_left (by omega : v < k + 2)]
    exact hε _
  have h4 := SpinHalfString.survival_ge (p := p)
    (isAdjoint_jw (V := Fin (k + 2 + 1)) (D := specialUnitaryHom (Fin 2))) isFermion_jw
    (e := site (k + 2)) injOn_site hk hk3 (a := 3 * a / 4) (by positivity)
    (w := absAmplitude ε) hθ (fun v _ _ ↦ norm_nonneg _) hw hΔ (by linarith) (M := M)
    (by rcases hM with h | ⟨h, h'⟩
        · exact .inl (by linarith)
        · exact .inr ⟨by linarith, by linarith⟩) τ
  have h5 := norm_latticeInner_eq ht hk hε0 μ hΨ hs (S := step hk p 0)
    (by rw [coe_step_zero]; exact hΨ0) (step hk p 0) τ
  rw [coe_step_zero] at h5
  refine le_trans (le_of_eq ?_) (h4.trans_eq h5.symm)
  field_simp
  ring

end SU2OpenChain

end LGT

end
