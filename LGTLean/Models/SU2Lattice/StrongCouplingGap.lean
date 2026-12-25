/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Confinement
import LGTLean.Reduction.ClusterGap
import LGTLean.Reduction.ClusterInvariance

/-!
# The gap
-/

open ManyBody Matrix
open scoped ENNReal ComplexConjugate lp InnerProductSpace

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail GaugeSystem

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}

/-- There are finitely many states of a link below every electric energy. -/
theorem finite_setOf_electric_le {g2 : ℝ} (hg : 0 < g2) (C : ℝ) :
    {z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1) |
      g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1)) ≤ C}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * C / g2)
  refine ((Finset.range (N + 1)).sigma fun K ↦
    (Finset.univ : Finset (Fin (K + 1) × Fin (K + 1)))).finite_toSet.subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
  refine ⟨?_, Finset.mem_univ _⟩
  have h1 : g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1)) ≤ C := hz
  have h0 : (0 : ℝ) ≤ z.1 := Nat.cast_nonneg _
  have h2 : (z.1 : ℝ) ≤ 4 * C / g2 := by
    rw [le_div_iff₀ hg]
    nlinarith [mul_nonneg hg.le (mul_nonneg h0 h0)]
  have h3 : z.1 ≤ N := by exact_mod_cast h2.trans hN
  omega

/-! ### Gauge transformations in the basis -/

section Gauge

theorem repr_linkBasis_apply (f : LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))
    (z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    linkBasis.repr f z = (blockBasis z.1).repr (f z.1) z.2 :=
  rfl

/-- The translations of a link preserve the spin. -/
theorem fst_eq_of_repr_leftRight_ne_zero {a b : G} {z z' : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)}
    (h : linkBasis.repr (((normCoupling D hD).gaugeLink.leftRight (a, b) : Module.End ℂ
      (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis z')) z ≠ 0) : z.1 = z'.1 := by
  by_contra hne
  refine h ?_
  rw [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply]
  change linkBasis.repr (LGT.RepBasis.leftHom _ _ (LGT.RepBasis.rightHom _ _ _)) z = 0
  rw [linkBasis_apply, LGT.RepBasis.rightHom_single, LGT.RepBasis.leftHom_single,
    repr_linkBasis_apply, DFinsupp.single_eq_of_ne hne, map_zero, Finsupp.zero_apply]

/-- The translations of a link preserve the state of spin zero. -/
theorem leftRight_linkBasis_zero (a b : G) :
    ((normCoupling D hD).gaugeLink.leftRight (a, b) : Module.End ℂ
      (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis ⟨0, 0, 0⟩) =
        linkBasis ⟨0, 0, 0⟩ := by
  have h1 : ∀ c : G, irrep D 0 c = 1 := fun c ↦ by rw [irrep_apply, rep_zero]
  rw [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply]
  change LGT.RepBasis.leftHom _ _ (LGT.RepBasis.rightHom _ _ _) = _
  rw [linkBasis_apply, LGT.RepBasis.rightHom_single, LGT.RepBasis.leftHom_single, h1, h1]
  simp

/-- The occupations of the vertices without fermions or with two fermions, on which the gauge group
acts trivially. -/
def IsSinglet (y : Unit ⊕ Fin 2 ⊕ Unit) : Prop := ∀ i, y ≠ .inr (.inl i)

/-- A gauge transformation preserves the states of a vertex that are empty or doubly occupied. -/
theorem secondQ_siteBasis {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1)
    {y : Unit ⊕ Fin 2 ⊕ Unit} (hy : IsSinglet y) :
    SU2Fermion.secondQ M (siteBasis y) = siteBasis y := by
  rcases y with _ | i | _
  · simp [siteBasis, SU2Fermion.secondQ_apply]
  · exact absurd rfl (hy i)
  · simp [siteBasis, SU2Fermion.secondQ_apply, hM]

/-- A gauge transformation does not mix the empty and the doubly occupied state of a vertex with
other states. -/
theorem eq_iff_of_repr_secondQ_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1)
    {y₀ y y' : Unit ⊕ Fin 2 ⊕ Unit} (hy₀ : IsSinglet y₀)
    (h : siteBasis.repr (SU2Fermion.secondQ M (siteBasis y')) y ≠ 0) : y = y₀ ↔ y' = y₀ := by
  by_cases h1 : IsSinglet y'
  · rw [secondQ_siteBasis hM h1, siteBasis.repr_self] at h
    have h2 : y = y' := by
      by_contra h2
      exact h (Finsupp.single_eq_of_ne h2)
    rw [h2]
  · obtain ⟨i, rfl⟩ : ∃ i, y' = .inr (.inl i) := by
      by_contra h2
      exact h1 fun i h3 ↦ h2 ⟨i, h3⟩
    have h2 : ∃ i, y = .inr (.inl i) := by
      rcases y with _ | j | _
      · exact absurd (by simp [siteBasis, SU2Fermion.secondQ_apply]) h
      · exact ⟨j, rfl⟩
      · exact absurd (by simp [siteBasis, SU2Fermion.secondQ_apply]) h
    obtain ⟨j, rfl⟩ := h2
    exact ⟨fun h3 ↦ absurd h3.symm (hy₀ j), fun h3 ↦ absurd h3.symm (hy₀ i)⟩

variable [Fintype V]

/-- **The matrix elements of a gauge transformation** are products over the vertices and links. -/
theorem repr_gauge_orthoBasis (g : V → G)
    (x x' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    (orthoBasis V E).repr (((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) (orthoBasis V E x')) x =
      (∏ v, siteBasis.repr (SU2Fermion.secondQ (D (g v)) (siteBasis (x'.1 v))) (x.1 v)) *
        ∏ e, linkBasis.repr (((normCoupling D hD).gaugeLink.leftRight (g (Λ.src e), g (Λ.dst e)) :
          Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis (x'.2 e)))
            (x.2 e) := by
  rw [orthoBasis_apply, RepBasis.system, GaugeSystem.tensor_gauge_tprod]
  refine (Module.Basis.tensorProduct_repr_tmul_apply (Basis.piTensorProduct fun _ : V ↦ siteBasis)
      (Basis.piTensorProduct fun _ : E ↦ linkBasis) _ _ _ _).trans ?_
  rw [Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
    mul_comm]
  rfl

/-- A gauge transformation preserves the spins of the links. -/
theorem fst_eq_of_repr_gauge_ne_zero {g : V → G}
    {x x' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (h : (orthoBasis V E).repr (((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
          (orthoBasis V E x')) x ≠ 0) (e : E) : (x.2 e).1 = (x'.2 e).1 := by
  rw [repr_gauge_orthoBasis] at h
  exact fst_eq_of_repr_leftRight_ne_zero
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) e (Finset.mem_univ e))

/-- A gauge transformation does not mix a matter configuration of empty and doubly occupied vertices
with other configurations. -/
theorem fst_eq_iff_of_repr_gauge_ne_zero {g : V → G} {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit}
    (hy₀ : ∀ v, IsSinglet (y₀ v))
    {x x' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (h : (orthoBasis V E).repr (((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
          (orthoBasis V E x')) x ≠ 0) : x.1 = y₀ ↔ x'.1 = y₀ := by
  rw [repr_gauge_orthoBasis] at h
  have h1 := fun v ↦ eq_iff_of_repr_secondQ_ne_zero (hD (g v)) (hy₀ v)
    (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) v (Finset.mem_univ v))
  rw [funext_iff, funext_iff]
  exact forall_congr' h1

/-- **A gauge transformation preserves the component** of the state with spin zero on all links and
with empty and doubly occupied vertices. -/
theorem repr_gauge_vacuum (g : V → G) {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit} (hy₀ : ∀ v, IsSinglet (y₀ v))
    (y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    (orthoBasis V E).repr (((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) y)
          (y₀, fun _ ↦ ⟨0, 0, 0⟩) = (orthoBasis V E).repr y (y₀, fun _ ↦ ⟨0, 0, 0⟩) := by
  have h : (orthoBasis V E).coord (y₀, fun _ ↦ ⟨0, 0, 0⟩) ∘ₗ
      ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) =
      (orthoBasis V E).coord (y₀, fun _ ↦ ⟨0, 0, 0⟩) := by
    refine (orthoBasis V E).ext fun x' ↦ ?_
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
      (orthoBasis V E).repr_self]
    by_cases hx : (y₀, fun _ ↦ ⟨0, 0, 0⟩) = x'
    · subst hx
      rw [repr_gauge_orthoBasis, Finsupp.single_eq_same]
      simp only [secondQ_siteBasis (hD _) (hy₀ _), leftRight_linkBasis_zero, siteBasis.repr_self,
        linkBasis.repr_self, Finsupp.single_eq_same, Finset.prod_const_one, mul_one]
    · rw [Finsupp.single_eq_of_ne hx]
      by_contra h1
      refine hx (Prod.ext ((fst_eq_iff_of_repr_gauge_ne_zero hy₀ h1).1 rfl).symm (funext fun e ↦ ?_))
      have h2 : 0 = (x'.2 e).1 := fst_eq_of_repr_gauge_ne_zero h1 e
      dsimp only
      generalize x'.2 e = z at h2
      obtain ⟨K, a, a'⟩ := z
      obtain rfl : 0 = K := h2
      rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero a']
  exact LinearMap.congr_fun h y

end Gauge

/-! ### The gap -/

variable [LinearOrder V] [Fintype V] {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}
  {β : P → ℂ} {g2 : ℝ} {m : V → ℝ}

/-- **`SU(2)` lattice gauge theory at strong coupling has a gap, uniformly in the volume.** -/
theorem exists_gapped_groundState (hg : 0 < g2) {n k : ℕ} (hk : 0 < k)
    (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hβ : ∀ p, ‖β p‖ ≤ β₀) (hsmall : 32 * (k + 2) * Real.exp 1 * n * √8 ^ k * β₀ < 3 * g2)
    (y₀ : V → Unit ⊕ Fin 2 ⊕ Unit) :
    ∃ ψ : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
      ‖ψ‖ = 1 ∧ (∀ x, x.1 ≠ y₀ → ψ x = 0) ∧
      (∀ x, actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m fun _ ↦ 0) ψ x =
        groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} * ψ x) ∧
      (∀ y, (∀ x, (orthoBasis V E).repr y x ≠ 0 → x.1 = y₀) →
        ⟪ψ, toL2 (orthoBasis V E) y⟫_ℂ = 0 →
        (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} +
            (3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀)) *
              (basisInner (orthoBasis V E) y y).re ≤
          (basisInner (orthoBasis V E) y
            (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) y)).re) ∧
      ∀ u : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
        (∀ x, x.1 ≠ y₀ → u x = 0) →
        (∀ x, actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m fun _ ↦ 0) u x =
          groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} * u x) → u = ⟪ψ, u⟫_ℂ • ψ := by
  have h := (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ
    hsmall).exists_gapped_groundState (d := diagEnergy g2 m)
      (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) (diagEnergy_eq g2 m)
      (finite_setOf_electric_le hg) y₀
  rw [← hermitianHamiltonian_eq_add_magneticOp] at h
  have h1 : 2 * Real.exp 1 * n * (2 * √8 ^ k * β₀) = 4 * Real.exp 1 * n * √8 ^ k * β₀ := by ring
  rw [h1] at h
  exact h

/-! ### The ground state is gauge invariant -/

section Ground

variable (hg : 0 < g2) {n k : ℕ} (hk : 0 < k) (hp : ∀ p, 0 < (plaq p).2.length)
  (hpk : ∀ p, (plaq p).2.length ≤ k)
  (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
  (hβ : ∀ p, ‖β p‖ ≤ β₀) (hsmall : 32 * (k + 2) * Real.exp 1 * n * √8 ^ k * β₀ < 3 * g2)

omit [LinearOrder V] [Fintype P] in
/-- The magnetic terms do not see the matter. -/
theorem commute_magneticOp_setLabel (p : P) (y₁ : V → Unit ⊕ Fin 2 ⊕ Unit) :
    Commute ((RepBasis.system D (normCoupling D hD) Λ).magneticOp plaq β p)
      (setLabel (orthoBasis V E) y₁) := by
  have h : ∀ e a, Commute ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e a)
      (setLabel (orthoBasis V E) y₁) := fun e a ↦ (orthoBasis V E).ext fun x ↦ by
    have hU := (isUniformTheory (D := D) (hD := hD) Λ).linkEmb e a
    rw [Module.End.mul_apply, Module.End.mul_apply, setLabel_basis, hU, hU, Finsupp.sum,
      Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, setLabel_basis]
  exact GaugeSystem.commute_magneticOp_of_commute (fun e i j ↦ h e _) (fun e i j ↦ h e _) p

include hg hk hp hpk hn hβ₀ hβ hsmall

/-- **The ground state of the truncated theory is gauge invariant and has no static charges.** For
every bound `2 j_e ≤ M` on the spins there is a gauge-invariant state with empty and doubly occupied
vertices whose energy is the least energy over all static charges. -/
theorem exists_gaugeInvariant_groundState (M : ℕ) :
    ∃ Ω : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E, Ω ≠ 0 ∧
      (∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ω = Ω) ∧
      (∀ x, (orthoBasis V E).repr Ω x ≠ 0 → x ∈ spinCutoff V E M ∧ ∀ v, IsSinglet (x.1 v)) ∧
      (basisInner (orthoBasis V E) Ω
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) Ω)).re =
        groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M) *
          (basisInner (orthoBasis V E) Ω Ω).re := by
  classical
  have hw := isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ hsmall
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  have hd := diagEnergy_eq (E := E) g2 m
  -- the matter configuration of least energy
  set y₀ : V → Unit ⊕ Fin 2 ⊕ Unit := fun v ↦ if m v < 0 then .inr (.inr ()) else .inl () with hy₀
  have hy₀s : ∀ v, IsSinglet (y₀ v) := fun v i ↦ by
    rw [hy₀]
    dsimp only
    split_ifs <;> simp
  have hmin : ∀ y : V → Unit ⊕ Fin 2 ⊕ Unit,
      ∑ v, m v * siteOccupation (y₀ v) ≤ ∑ v, m v * siteOccupation (y v) := fun y ↦ by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h1 : (siteOccupation (y v) : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ siteOccupation (y v) := by
      rcases y v with _ | _ | _ <;> norm_num [siteOccupation]
    rw [hy₀]
    dsimp only
    split_ifs with h2
    · have h3 : (siteOccupation (.inr (.inr ())) : ℝ) = 2 := by norm_num [siteOccupation]
      rw [h3]
      nlinarith
    · have h3 : (siteOccupation (.inl ()) : ℝ) = 0 := by norm_num [siteOccupation]
      rw [h3, mul_zero]
      exact mul_nonneg (not_lt.1 h2) h1.2
  -- the labels with bounded spin
  set F : Finset (Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :=
    (Finset.range (M + 1)).sigma fun K ↦ Finset.univ with hF
  have hFm : ∀ z, z ∈ F ↔ z.1 ≤ M := fun z ↦ by
    rw [hF, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, and_iff_left (Finset.mem_univ _)]
  have hcut : {x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) |
      ∀ e, x.2 e ∈ (F : Set _)} = spinCutoff V E M := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, hFm, spinCutoff, Nat.cast_le]
  rw [hermitianHamiltonian_eq_add_magneticOp] at hb
  have h1 := hw.groundEnergyOn_fiber_eq (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) hd
    (fun p y₁ ↦ commute_magneticOp_setLabel p y₁) hb hmin (R := (F : Set _))
    (Finset.mem_coe.2 ((hFm _).2 (Nat.zero_le _)))
  obtain ⟨Ω, hΩ0, hΩT, hΩe, hΩU⟩ := hw.exists_invariant_groundState
    (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) hd hb y₀ (F := F) ((hFm _).2 (Nat.zero_le _))
  rw [hcut] at h1
  simp only [Finset.mem_coe] at h1
  rw [h1, ← hermitianHamiltonian_eq_add_magneticOp] at hΩe
  refine ⟨Ω, fun h2 ↦ ?_, fun g ↦ hΩU _ ?_ (fun x x' hx ↦ ?_)
    fun y ↦ repr_gauge_vacuum g hy₀s y, fun x hx ↦ ⟨?_, ?_⟩, hΩe⟩
  · rw [h2] at hΩ0
    simp at hΩ0
  · rw [← hermitianHamiltonian_eq_add_magneticOp]
    exact commute_gauge_hamiltonian _ _ _ _ _ _ _ _ _ _
  · refine and_congr (fst_eq_iff_of_repr_gauge_ne_zero hy₀s hx) (forall_congr' fun e ↦ ?_)
    rw [hFm, hFm, fst_eq_of_repr_gauge_ne_zero hx e]
  · rw [← hcut]
    exact fun e ↦ (hΩT x hx).2 e
  · rw [(hΩT x hx).1]
    exact hy₀s

/-- **The least energy over all static charges is that of the gauge-invariant states without
charges**, without truncation: it is approached by such states of finite support. -/
theorem exists_gaugeInvariant_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E, Ω ≠ 0 ∧
      (∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ω = Ω) ∧
      (∀ x, (orthoBasis V E).repr Ω x ≠ 0 → ∀ v, IsSinglet (x.1 v)) ∧
      (basisInner (orthoBasis V E) Ω
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) Ω)).re ≤
        (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) Set.univ + ε) *
          (basisInner (orthoBasis V E) Ω Ω).re := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  -- a state of finite support with an energy close to the least energy
  obtain ⟨_, ⟨y, ⟨-, hy1⟩, rfl⟩, hy2⟩ := exists_lt_of_csInf_lt
    (s := (fun y ↦ (basisInner (orthoBasis V E) y
      (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) y)).re) ''
        {y | (∀ x ∉ Set.univ, (orthoBasis V E).repr y x = 0) ∧ basisInner (orthoBasis V E) y y = 1})
    ⟨_, orthoBasis V E (fun _ ↦ .inl (), fun _ ↦ ⟨0, 0, 0⟩),
      ⟨fun x hx ↦ absurd (Set.mem_univ x) hx, by
        rw [basisInner_basis_left, (orthoBasis V E).repr_self, Finsupp.single_eq_same]⟩, rfl⟩
    (show _ < groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) Set.univ + ε from lt_add_of_pos_right _ hε)
  set M : ℕ := ((orthoBasis V E).repr y).support.sup fun x ↦ Finset.univ.sup fun e ↦ (x.2 e).1
    with hM
  have hyM : ∀ x, (orthoBasis V E).repr y x ≠ 0 → x ∈ spinCutoff V E M := fun x hx e ↦ by
    have h1 : (x.2 e).1 ≤ Finset.univ.sup fun e ↦ (x.2 e).1 :=
      Finset.le_sup (f := fun e ↦ (x.2 e).1) (Finset.mem_univ e)
    have h2 : (Finset.univ.sup fun e ↦ (x.2 e).1) ≤ M :=
      Finset.le_sup (f := fun x : (V → Unit ⊕ Fin 2 ⊕ Unit) ×
        (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦ Finset.univ.sup fun e ↦ (x.2 e).1)
        (Finsupp.mem_support_iff.2 hx)
    exact_mod_cast h1.trans h2
  obtain ⟨Ω, h0, hg', hs, he⟩ := exists_gaugeInvariant_groundState (D := D) (hD := hD) (m := m)
    hg hk hp hpk hn hβ₀ hβ hsmall M
  refine ⟨Ω, h0, hg', fun x hx ↦ (hs x hx).2, he.le.trans
    (mul_le_mul_of_nonneg_right ?_ (re_basisInner_self_nonneg _ Ω))⟩
  have h1 := groundEnergyOn_mul_le (T := spinCutoff V E M) hb (Ψ := y) fun x hx ↦
    by_contra fun h2 ↦ hx (hyM x h2)
  rw [hy1, Complex.one_re, mul_one] at h1
  exact h1.trans hy2.le

end Ground

end Untruncated

end SU2Lattice

end LGT
