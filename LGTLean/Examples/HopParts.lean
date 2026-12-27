/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonStates
import LGTLean.Gauge.HoppingCommutator
import LGTLean.Models.YangMills.WilsonConjugation
import LGTLean.Realization.AntisymmetricFlux

/-!
# The two directions of a hopping term

The hopping term of a link is `t ψ†_x U ψ_y + t̄ ψ†_y U⁻¹ ψ_x`. For staggered quarks one direction,
`h_e` (`LGT.YangMills.MatterSites.upHop`), moves a quark from the full to the empty sublattice, and
the other one, `h_e†` (`LGT.YangMills.MatterSites.downHop`), moves it back. As bounded operators:

* `h_e† h_e - h_e h_e†` is the number of the quarks at the full end minus the number at the empty
  end (`LGT.YangMills.MatterSites.downHop_upHop`);
* `h_e h_f = h_f h_e` for `e ≠ f` (`LGT.YangMills.MatterSites.upHop_comm`);
* `h_e†` vanishes where the empty end is empty or the full end is full
  (`LGT.YangMills.MatterSites.downHop_eq_zero`);
* `h_e h_e` on a link without flux creates two flux lines in the antisymmetric tensors of the second
  rank (`LGT.YangMills.MatterSites.energy_of_upHop_upHop`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- **The square of a sum `∑ w_{ij} X_i Y_j` with anticommuting `X`, `Y`** contains only the
antisymmetric products of the `w_{ij}`, which commute with the `X` and `Y`. -/
theorem sandwich_sum_sq_eq_zero {n R S : Type*} [Fintype n] [Ring R] [Ring S]
    (h2 : ∀ x : R, x = -x → x = 0) (ν : S →+* R) {w : n → n → S} {X Y : n → R} {A Q : S}
    (hcX : ∀ B i, Commute (ν B) (X i)) (hcY : ∀ B i, Commute (ν B) (Y i))
    (hXX : ∀ i j, X i * X j = -(X j * X i))
    (hYX : ∀ i j, Y i * X j = -(X j * Y i))
    (hA : ∀ i j k l, A * (w i j * w k l) * Q = A * (w k j * w i l) * Q) :
    ν A * ((∑ i, ∑ j, ν (w i j) * (X i * Y j)) *
      ∑ k, ∑ l, ν (w k l) * (X k * Y l)) * ν Q = 0 := by
  let F : n → n → n → n → R := fun i j k l ↦
    ν (A * (w i j * w k l) * Q) * (X i * X k * (Y j * Y l))
  have hF : ∀ i j k l, F i j k l = -F k j i l := fun i j k l ↦ by
    change ν _ * _ = -(ν _ * _)
    rw [hA i j k l, hXX i k]
    noncomm_ring
  have hterm : ∀ i j k l, ν A * (ν (w i j) * (X i * Y j) * (ν (w k l) * (X k * Y l))) * ν Q =
      -F i j k l := fun i j k l ↦ by
    have h1 : X i * Y j * ν (w k l) = ν (w k l) * (X i * Y j) :=
      ((hcX _ i).mul_right (hcY _ j)).eq.symm
    have h2 : X i * Y j * (X k * Y l) * ν Q = ν Q * (X i * Y j * (X k * Y l)) :=
      (((hcX _ i).mul_right (hcY _ j)).mul_right ((hcX _ k).mul_right (hcY _ l))).eq.symm
    have h3 : X i * Y j * (X k * Y l) = -(X i * X k * (Y j * Y l)) := by
      calc _ = X i * (Y j * X k) * Y l := by noncomm_ring
        _ = _ := by rw [hYX]; noncomm_ring
    calc _ = ν A * ν (w i j) * (X i * Y j * ν (w k l)) * (X k * Y l) * ν Q := by noncomm_ring
      _ = ν A * ν (w i j) * ν (w k l) * (X i * Y j * (X k * Y l) * ν Q) := by
        rw [h1]; noncomm_ring
      _ = ν A * ν (w i j) * ν (w k l) * ν Q * (X i * Y j * (X k * Y l)) := by
        rw [h2]; noncomm_ring
      _ = _ := by
        change _ = -(ν _ * _)
        rw [h3, map_mul, map_mul, map_mul]
        noncomm_ring
  have hsum : ν A * ((∑ i, ∑ j, ν (w i j) * (X i * Y j)) *
      ∑ k, ∑ l, ν (w k l) * (X k * Y l)) * ν Q = -∑ i, ∑ k, ∑ j, ∑ l, F i j k l := by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul, hterm, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hsum, neg_eq_zero]
  have h1 : ∑ i, ∑ k, ∑ j, ∑ l, F i j k l = -∑ i, ∑ k, ∑ j, ∑ l, F i j k l := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ hF k j i l
  exact h2 _ h1

/-! ### The algebra of one direction -/

section Algebra

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E}

variable (b Λ) in
/-- The operator `ψ†_x U_e ψ_y` for `d = false` and `ψ†_y U_e⁻¹ ψ_x` for `d = true`, for a link `e`
from `x` to `y`. -/
def hopEnd (r : V ↪ ℕ) (d : Bool) (e : E) : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ) :=
  letI := rankOrder r
  if d then (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).fermionHopping
      (fun _ ↦ FermionFock.parity) (.backward e (.nil _) : Λ.Path (Λ.dst e) (Λ.src e))
    else (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).fermionHopping
      (fun _ ↦ FermionFock.parity) (.forward e (.nil _) : Λ.Path (Λ.src e) (Λ.dst e))

variable (Λ) in
/-- The vertex at which `LGT.YangMills.MatterSites.hopEnd` creates a fermion. -/
def hopStart (d : Bool) (e : E) : V := if d then Λ.dst e else Λ.src e

variable (Λ) in
/-- The vertex at which `LGT.YangMills.MatterSites.hopEnd` annihilates a fermion. -/
def hopStop (d : Bool) (e : E) : V := if d then Λ.src e else Λ.dst e

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {f : κ → ℕ}
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)

include hU hUl

theorem isL2Bounded_hopEnd (d : Bool) (e : E) :
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × Finset n)) (hopEnd b Λ r d e) (Fintype.card n) := by
  let _ := rankOrder r
  have hS := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).isUnitary (b := b) (Λ := Λ)
    hUl
  cases d
  exacts [hS.isL2Bounded_fermionHopping _, hS.isL2Bounded_fermionHopping _]

theorem isAdjoint_hopEnd (d : Bool) (e : E) :
    IsAdjoint (configBasisL2 (E ⊕ V) (κ × Finset n)) (hopEnd b Λ r d e) (hopEnd b Λ r (!d) e) := by
  let _ := rankOrder r
  have hS := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).isUnitary (b := b) (Λ := Λ)
    hUl
  cases d
  exacts [hS.isAdjoint_fermionHopping (.forward e (.nil _)),
    hS.isAdjoint_fermionHopping (.backward e (.nil _))]

omit hUl

/-- **The commutator of the two directions** on a configuration. -/
theorem hopEnd_commutator_apply (d : Bool) (e : E) (ξ : E ⊕ V → κ × Finset n) :
    hopEnd b Λ r (!d) e (hopEnd b Λ r d e (configBasisL2 _ _ ξ)) -
      hopEnd b Λ r d e (hopEnd b Λ r (!d) e (configBasisL2 _ _ ξ)) =
        (((ξ (.inr (hopStop Λ d e))).2.card : ℂ) - (ξ (.inr (hopStart Λ d e))).2.card) •
          configBasisL2 _ _ ξ := by
  let _ := rankOrder r
  have h := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  set Sy := siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D with hSy
  have hinv : ∀ e, (Sy.link e).IsInvertible := fun _ ↦ gaugeLink_isInvertible D
  -- the number of the fermions
  have hnum : ∀ v, Sy.jwNumber (fun _ ↦ FermionFock.parity) v (configBasisL2 _ _ ξ) =
      ((ξ (.inr v)).2.card : ℂ) • configBasisL2 _ _ ξ := fun v ↦ by
    rw [← matterAlg_totalNumber_apply (b := b)]
    refine DFunLike.congr_fun ?_ _
    rw [jwNumber, FermionFock.totalNumber, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact Sy.jw_same _ (fun v ↦ (h.string v).mul_self) v _ _
  have hW : ∀ a b' c d', Commute (Sy.wilsonLine (.backward e (.nil _)) a b')
      (Sy.wilsonLine (.forward e (.nil _)) c d') := fun a b' c d' ↦ by
    simp only [wilsonLine_forward, wilsonLine_backward, wilsonLine_nil, Matrix.mul_one]
    exact (commute_linkU_linkUrev c d' a b').symm.map (linkAlg V b (FermionFock.basis n) e)
  have key : ∀ {x y : V} (p : Λ.Path x y) (q : Λ.Path y x),
      Sy.wilsonLine p * Sy.wilsonLine q = 1 → Sy.wilsonLine q * Sy.wilsonLine p = 1 →
      (∀ a b' c d', Commute (Sy.wilsonLine q a b') (Sy.wilsonLine p c d')) →
      Sy.fermionHopping (fun _ ↦ FermionFock.parity) q
          (Sy.fermionHopping (fun _ ↦ FermionFock.parity) p (configBasisL2 _ _ ξ)) -
        Sy.fermionHopping (fun _ ↦ FermionFock.parity) p
          (Sy.fermionHopping (fun _ ↦ FermionFock.parity) q (configBasisL2 _ _ ξ)) =
        (((ξ (.inr y)).2.card : ℂ) - (ξ (.inr x)).2.card) • configBasisL2 _ _ ξ :=
    fun p q h1 h2 h3 ↦ by
      have h4 := DFunLike.congr_fun (Sy.fermionHopping_commutator h.string h.car p q h1 h2 h3)
        (configBasisL2 _ _ ξ)
      rw [LinearMap.sub_apply, LinearMap.sub_apply, hnum, hnum, ← sub_smul] at h4
      exact h4
  have h1 := Sy.wilsonLine_mul_wilsonLine_reverse hinv (.forward e (.nil _))
  have h2 := Sy.wilsonLine_reverse_mul hinv (.forward e (.nil _))
  cases d
  · exact key (.forward e (.nil _)) (.backward e (.nil _)) h1 h2 hW
  · exact key (.backward e (.nil _)) (.forward e (.nil _)) h2 h1 fun a b' c d' ↦ (hW c d' a b').symm

omit hU

/-- **No fermion leaves an empty vertex or enters a full one.** -/
theorem hopEnd_eq_zero (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {d : Bool} {e : E}
    (hne : Λ.src e ≠ Λ.dst e) {ξ : E ⊕ V → κ × Finset n}
    (hξ : (ξ (.inr (hopStop Λ d e))).2 = ∅ ∨ (ξ (.inr (hopStart Λ d e))).2 = Finset.univ) :
    hopEnd b Λ r d e (configBasisL2 _ _ ξ) = 0 := by
  let _ := rankOrder r
  have h := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  set Sy := siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D with hSy
  have key : ∀ {x y : V} (p : Λ.Path x y), x ≠ y →
      (ξ (.inr y)).2 = ∅ ∨ (ξ (.inr x)).2 = Finset.univ →
        Sy.fermionHopping (fun _ ↦ FermionFock.parity) p (configBasisL2 _ _ ξ) = 0 := by
    intro x y p hxy hξ
    rw [fermionHopping_eq_sum_wilsonLine, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    rcases hξ with hy | hx
    · have h1 : Sy.jwAnnihilation (fun _ ↦ FermionFock.parity) y c (configBasisL2 _ _ ξ) = 0 := by
        change Sy.jwString _ y
          (matterAlg E b (FermionFock.basis n) y (FermionFock.c c) (configBasisL2 _ _ ξ)) = 0
        rw [matterAlg_basis_eq_zero, map_zero]
        rw [hy]
        exact FermionFock.c_basis_of_notMem (Finset.notMem_empty c)
      rw [h1, map_zero, map_zero]
    · have h1 : Sy.jwCreation (fun _ ↦ FermionFock.parity) x a (configBasisL2 _ _ ξ) = 0 := by
        change Sy.jwString _ x
          (matterAlg E b (FermionFock.basis n) x (FermionFock.cdag a) (configBasisL2 _ _ ξ)) = 0
        rw [matterAlg_basis_eq_zero, map_zero]
        rw [hx]
        exact FermionFock.cdag_basis_of_mem (Finset.mem_univ a)
      have h2 := DFunLike.congr_fun (Sy.jwAnnihilation_jwCreation h.string h.car y x c a)
        (configBasisL2 _ _ ξ)
      rw [ite_eq_right fun h ↦ hxy h.1.symm, LinearMap.add_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, h1, map_zero, zero_add, LinearMap.zero_apply] at h2
      rw [h2, map_zero]
  cases d
  · exact key (.forward e (.nil _)) hne hξ
  · exact key (.backward e (.nil _)) hne.symm hξ

/-- **Two flux lines on one link**: a link operator that vanishes on the antisymmetric products of
the link variables vanishes after two hops in one direction. -/
theorem sandwich_hopEnd_hopEnd (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {d : Bool} {e : E}
    (hne : Λ.src e ≠ Λ.dst e) {A Q : Module.End ℂ (Space D)}
    (hA : ∀ i j k l, A * (stepMatrix D d i j * stepMatrix D d k l) * Q =
      A * (stepMatrix D d k j * stepMatrix D d i l) * Q) :
    linkAlg V b (FermionFock.basis n) e A * (hopEnd b Λ r d e * hopEnd b Λ r d e) *
      linkAlg V b (FermionFock.basis n) e Q = 0 := by
  let _ := rankOrder r
  have h := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  set Sy := siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D with hSy
  set ν := linkAlg V b (FermionFock.basis n) (D := D) e with hν
  have key : ∀ {x y : V} (p : Λ.Path x y), x ≠ y →
      (∀ i j, Sy.wilsonLine p i j = ν (stepMatrix D d i j)) →
      ν A * (Sy.fermionHopping (fun _ ↦ FermionFock.parity) p *
        Sy.fermionHopping (fun _ ↦ FermionFock.parity) p) * ν Q = 0 := by
    intro x y p hxy hp
    rw [fermionHopping_eq_sum_wilsonLine]
    simp only [hp]
    refine sandwich_sum_sq_eq_zero (fun X hX ↦ ?_) ν.toRingHom
      (fun B i ↦ Sy.commute_linkEmb_jwCreation e B x i)
      (fun B i ↦ Sy.commute_linkEmb_jwAnnihilation e B y i) (fun i j ↦
        eq_neg_of_add_eq_zero_left (Sy.jwCreation_anticomm h.string h.car x x i j))
      (fun i j ↦ ?_) hA
    · have h1 : (2 : ℂ) • X = 0 := by
        rw [two_smul]
        nth_rewrite 1 [hX]
        exact neg_add_cancel X
      exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
    have h1 := Sy.jwAnnihilation_jwCreation h.string h.car y x i j
    rw [ite_eq_right fun h ↦ hxy h.1.symm] at h1
    exact eq_neg_of_add_eq_zero_left h1
  cases d
  · exact key (.forward e (.nil _)) hne fun i j ↦ by
      rw [wilsonLine_forward, wilsonLine_nil, Matrix.mul_one]; rfl
  · exact key (.backward e (.nil _)) hne.symm fun i j ↦ by
      rw [wilsonLine_backward, wilsonLine_nil, Matrix.mul_one]; rfl

end Algebra

/-! ### The two directions as bounded operators -/

section Operators

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {s : V → Bool}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ}

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- Two operators that agree on the configurations of a state agree on the state. -/
theorem apply_congr_of_support {X : Type*} {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {φ : ℓ²(X, ℂ)}
    (h : ∀ ξ, φ ξ ≠ 0 → A (ketL2 ξ) = B (ketL2 ξ)) : A φ = B φ := by
  refine lp.ext (funext fun x ↦ (hasSum_apply_ketL2 A φ x).unique ?_)
  refine (hasSum_apply_ketL2 B φ x).congr_fun fun ξ ↦ ?_
  by_cases hξ : φ ξ = 0
  · rw [hξ, zero_mul, zero_mul]
  · rw [h ξ hξ]

/-- A configuration of `A φ` comes from one of `φ`. -/
theorem exists_of_apply_ne_zero {X : Type*} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {φ : ℓ²(X, ℂ)} {x : X}
    (h : A φ x ≠ 0) : ∃ ξ, φ ξ ≠ 0 ∧ A (ketL2 ξ) x ≠ 0 := by
  by_contra! h0
  refine h ((hasSum_apply_ketL2 A φ x).unique (hasSum_zero.congr_fun fun ξ ↦ ?_))
  by_cases hξ : φ ξ = 0
  · rw [hξ, zero_mul]
  · rw [h0 ξ hξ, mul_zero]

variable (b Λ s) in
/-- **The hop `h_e` of a quark from the full to the empty sublattice** along the link `e`. -/
def upHop (r : V ↪ ℕ) (e : E) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (hopEnd b Λ r (s (Λ.src e)) e)

variable (b Λ s) in
/-- **The hop `h_e†` back.** -/
def downHop (r : V ↪ ℕ) (e : E) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (hopEnd b Λ r (!s (Λ.src e)) e)

variable (Λ s t) in
/-- The amplitude of `h_e` in the hopping term of the link `e`: `t_e` or its complex conjugate. -/
def hopAmplitude (e : E) : ℂ := if s (Λ.src e) then star (t e) else t e

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem norm_hopAmplitude (e : E) : ‖hopAmplitude Λ s t e‖ = ‖t e‖ := by
  rw [hopAmplitude]
  split_ifs
  exacts [norm_star _, rfl]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem hopStop_eq_fullEnd (e : E) : hopStop Λ (s (Λ.src e)) e = fullEnd Λ s e := rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem hopStart_eq_freeEnd (e : E) : hopStart Λ (s (Λ.src e)) e = freeEnd Λ s e := rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem hopStop_not (d : Bool) (e : E) : hopStop Λ (!d) e = hopStart Λ d e := by
  cases d <;> rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem hopStart_not (d : Bool) (e : E) : hopStart Λ (!d) e = hopStop Λ d e := by
  cases d <;> rfl

variable (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e)) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)

include hU hUl

omit [Fintype E] in
/-- `h_e†` is the adjoint of `h_e`. -/
theorem inner_upHop_left (e : E) (φ ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) :
    ⟪upHop b Λ s r e φ, ψ⟫_ℂ = ⟪φ, downHop b Λ s r e ψ⟫_ℂ := by
  have h1 := (isAdjoint_hopEnd (b := b) (Λ := Λ) hU hUl r (s (Λ.src e)) e).star_extendL2
    (isL2Bounded_hopEnd (b := b) (Λ := Λ) hU hUl r (s (Λ.src e)) e)
    (isL2Bounded_hopEnd (b := b) (Λ := Λ) hU hUl r (!s (Λ.src e)) e)
  rw [downHop, ← h1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- **The two directions of a hopping term.** -/
theorem quarkTerm_hop_eq (e : E) : quarkTerm b Λ plaq β t r (.inr e) =
    hopAmplitude Λ s t e • upHop b Λ s r e + star (hopAmplitude Λ s t e) • downHop b Λ s r e := by
  have h1 := isL2Bounded_hopEnd (b := b) (Λ := Λ) hU hUl r false e
  have h2 := isL2Bounded_hopEnd (b := b) (Λ := Λ) hU hUl r true e
  have h3 : quarkTerm b Λ plaq β t r (.inr e) =
      t e • extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (hopEnd b Λ r false e) +
        star (t e) • extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (hopEnd b Λ r true e) := by
    rw [quarkTerm, fermionCoupling, hermitianTerm, ← extendL2_smul h1, ← extendL2_smul h2,
      ← extendL2_add (h1.smul _) (h2.smul _)]
    rfl
  rw [h3, hopAmplitude, upHop, downHop]
  cases s (Λ.src e)
  · rfl
  · rw [ite_eq_left rfl, star_star, add_comm]
    rfl

omit [Fintype E] in
theorem extendL2_hopEnd_ketL2 (d : Bool) (e : E) (ξ : E ⊕ V → κ × Finset n) :
    extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (hopEnd b Λ r d e) (ketL2 ξ) =
      toL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (hopEnd b Λ r d e (configBasisL2 _ _ ξ)) := by
  rw [← toL2_configBasisL2, extendL2_toL2 (isL2Bounded_hopEnd hU hUl r d e)]

omit [Fintype E] in
/-- **The commutator of the two directions** on a state with a fixed difference `q` of the numbers
of the quarks at the full and at the empty end. -/
theorem downHop_upHop {e : E} {q : ℝ} {φ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hφ : ∀ ξ, φ ξ ≠ 0 → ((ξ (.inr (fullEnd Λ s e))).2.card : ℝ) =
      (ξ (.inr (freeEnd Λ s e))).2.card + q) :
    downHop b Λ s r e (upHop b Λ s r e φ) =
      upHop b Λ s r e (downHop b Λ s r e φ) + (q : ℂ) • φ := by
  refine sub_eq_iff_eq_add'.1 ?_
  refine apply_congr_of_support
    (A := downHop b Λ s r e * upHop b Λ s r e - upHop b Λ s r e * downHop b Λ s r e)
    (B := (q : ℂ) • (1 : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    fun ξ hξ ↦ ?_
  have h1 := hopEnd_commutator_apply (b := b) (Λ := Λ) hU r (s (Λ.src e)) e ξ
  rw [hopStop_eq_fullEnd, hopStart_eq_freeEnd, show ((ξ (.inr (fullEnd Λ s e))).2.card : ℂ) =
    (ξ (.inr (freeEnd Λ s e))).2.card + q by exact_mod_cast congrArg Complex.ofReal (hφ ξ hξ),
    add_sub_cancel_left] at h1
  have h2 := congrArg (toL2 (configBasisL2 (E ⊕ V) (κ × Finset n))) h1
  rw [map_sub, map_smul, toL2_configBasisL2] at h2
  change downHop b Λ s r e (upHop b Λ s r e (ketL2 ξ)) -
    upHop b Λ s r e (downHop b Λ s r e (ketL2 ξ)) = (q : ℂ) • ketL2 ξ
  rw [← h2, upHop, downHop, extendL2_hopEnd_ketL2 hU hUl, extendL2_hopEnd_ketL2 hU hUl,
    extendL2_toL2 (isL2Bounded_hopEnd hU hUl r _ e),
    extendL2_toL2 (isL2Bounded_hopEnd hU hUl r _ e)]

include hs

omit [Fintype E] in
/-- `h_e†` vanishes on a state in which the empty end has no quark or the full end no hole. -/
theorem downHop_eq_zero {e : E} {φ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hφ : ∀ ξ, φ ξ ≠ 0 → (ξ (.inr (freeEnd Λ s e))).2 = ∅ ∨
      (ξ (.inr (fullEnd Λ s e))).2 = Finset.univ) : downHop b Λ s r e φ = 0 := by
  have hne : Λ.src e ≠ Λ.dst e := fun h ↦ by
    have := hs e
    rw [← h] at this
    simp at this
  refine (apply_congr_of_support (B := 0) fun ξ hξ ↦ ?_).trans (_root_.zero_apply φ)
  rw [downHop, extendL2_hopEnd_ketL2 hU hUl, hopEnd_eq_zero r hU hne, map_zero, _root_.zero_apply]
  rw [hopStop_not, hopStart_not]
  exact hφ ξ hξ

omit [Fintype E] in
/-- **The hops of different links commute.** -/
theorem upHop_comm {e e' : E} (hee : e ≠ e') (φ : ConfigL2 (E ⊕ V) (κ × Finset n)) :
    upHop b Λ s r e (upHop b Λ s r e' φ) = upHop b Λ s r e' (upHop b Λ s r e φ) := by
  let _ := rankOrder r
  have h := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hsv : ∀ e e', hopStop Λ (s (Λ.src e)) e ≠ hopStart Λ (s (Λ.src e')) e' :=
    fun e e' ↦ fullEnd_ne_freeEnd hs e e'
  have h1 : Commute (hopEnd b Λ r (s (Λ.src e)) e) (hopEnd b Λ r (s (Λ.src e')) e') := by
    have h2 := hsv e e'
    have h3 := (hsv e' e).symm
    generalize s (Λ.src e) = d at h2 h3
    generalize s (Λ.src e') = d' at h2 h3
    cases d <;> cases d' <;> exact GaugeSystem.commute_fermionHopping_of_ne _ h.string h.car _ _ h2
      h3 (by simpa [Lattice.Path.links] using hee)
  have h2 := extendL2_mul (Nat.cast_nonneg _) (isL2Bounded_hopEnd (b := b) (Λ := Λ) hU hUl r
    (s (Λ.src e)) e) (isL2Bounded_hopEnd (b := b) (Λ := Λ) hU hUl r (s (Λ.src e')) e')
  have h3 := extendL2_mul (Nat.cast_nonneg _) (isL2Bounded_hopEnd (b := b) (Λ := Λ) hU hUl r
    (s (Λ.src e')) e') (isL2Bounded_hopEnd (b := b) (Λ := Λ) hU hUl r (s (Λ.src e)) e)
  rw [h1.eq, h3] at h2
  exact (DFunLike.congr_fun h2 φ).symm

/-! ### The configurations after a hop -/

/-- **The configurations after a hop** `h_e`: there is one quark more at the empty end and one less
at the full end; the other vertices, the other links and the idle factors are as before. -/
theorem of_upHop {e : E} {o : κ} {x ξ : E ⊕ V → κ × Finset n}
    (h : upHop b Λ s r e (ketL2 ξ) x ≠ 0) :
    (x (.inr (freeEnd Λ s e))).2.card = (ξ (.inr (freeEnd Λ s e))).2.card + 1 ∧
      (x (.inr (fullEnd Λ s e))).2.card + 1 = (ξ (.inr (fullEnd Λ s e))).2.card ∧
      (∀ v, v ≠ freeEnd Λ s e → v ≠ fullEnd Λ s e →
        (x (.inr v)).2.card = (ξ (.inr v)).2.card) ∧
      (∀ e' ≠ e, (x (.inl e')).1 = (ξ (.inl e')).1) ∧
      ∀ c, idleValue o ∅ c x = idleValue o ∅ c ξ := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hc : ∀ v, ((x (.inr v)).2.card : ℂ) = (ξ (.inr v)).2.card +
      ((if freeEnd Λ s e = v then 1 else 0) + if fullEnd Λ s e = v then -1 else 0) := fun v ↦ by
    let _ := rankOrder r
    have h1 := h
    rw [upHop, extendL2_ketL2_apply (isL2Bounded_hopEnd hU hUl r _ e)] at h1
    rw [← hopStop_eq_fullEnd, ← hopStart_eq_freeEnd]
    generalize s (Λ.src e) = d at h1
    cases d
    exacts [elementsIn_fermionHopping (b := b) (Λ := Λ) r (.forward e (.nil _)) v x ξ h1,
      elementsIn_fermionHopping (b := b) (Λ := Λ) r (.backward e (.nil _)) v x ξ h1]
  have hne := fullEnd_ne_freeEnd hs e e
  -- the hop is a part of a hopping term
  obtain ⟨t, ht⟩ : ∃ t : E → ℂ, quarkTerm b Λ (PEmpty.elim : PEmpty.{1} → Σ x : V, Λ.Path x x)
      PEmpty.elim t r (.inr e) (ketL2 ξ) x ≠ 0 := by
    by_contra! h0
    have h1 := h0 fun _ ↦ 1
    have h2 := h0 fun e ↦ if s (Λ.src e) then star Complex.I else Complex.I
    have k1 : ∀ t, quarkTerm b Λ (PEmpty.elim : PEmpty.{1} → Σ x : V, Λ.Path x x)
        PEmpty.elim t r (.inr e) (ketL2 ξ) x = hopAmplitude Λ s t e * upHop b Λ s r e (ketL2 ξ) x +
          star (hopAmplitude Λ s t e) * downHop b Λ s r e (ketL2 ξ) x := fun t ↦ by
      rw [quarkTerm_hop_eq (s := s) hU hUl r e]
      rfl
    have k2 : hopAmplitude Λ s (fun _ ↦ 1) e = 1 := by
      rw [hopAmplitude]; split_ifs <;> simp
    have k3 : hopAmplitude Λ s (fun e ↦ if s (Λ.src e) then star Complex.I else Complex.I) e =
        Complex.I := by
      rw [hopAmplitude]; split_ifs <;> simp
    rw [k1, k2, star_one, one_mul, one_mul] at h1
    rw [k1, k3, Complex.star_def, Complex.conj_I] at h2
    refine h ?_
    have h3 : (2 : ℂ) * upHop b Λ s r e (ketL2 ξ) x = 0 := by
      linear_combination h1 - Complex.I * h2 + (upHop b Λ s r e (ketL2 ξ) x -
        downHop b Λ s r e (ketL2 ξ) x) * Complex.I_mul_I
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
  refine ⟨?_, ?_, fun v h1 h2 ↦ ?_, fun e' he' ↦ ?_, fun c ↦ ?_⟩
  · have h1 := hc (freeEnd Λ s e)
    rw [ite_eq_left rfl, ite_eq_right hne, add_zero] at h1
    exact_mod_cast h1
  · have h1 := hc (fullEnd Λ s e)
    rw [ite_eq_left rfl, ite_eq_right hne.symm, zero_add] at h1
    have h2 : (((x (.inr (fullEnd Λ s e))).2.card + 1 : ℕ) : ℂ) =
        (ξ (.inr (fullEnd Λ s e))).2.card := by push_cast; rw [h1]; ring
    exact_mod_cast h2
  · have h3 := hc v
    rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), add_zero, add_zero] at h3
    exact_mod_cast h3
  · exact hF.link_eq_of_ne_zero hUl r (fun h1 ↦ he' (inl_mem_hopSites.1 h1)) ht
  · exact hF.idleValue_eq_of_ne_zero hUl r o ∅ c ht

/-! ### The electric energy of the link after one and after two hops -/

section Energy

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c C : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

omit hs hU hUl in
omit [Fintype V] [Fintype E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- An operator between diagonal operators of a link. -/
theorem extendL2_apply_eq_zero_of_sandwich {e : E} {α α' : κ → ℂ} {B : ℝ}
    {X : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)}
    (hX : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × Finset n)) X B)
    (h : linkAlg V b (FermionFock.basis n) e (diagonalEnd b α) * X *
      linkAlg V b (FermionFock.basis n) e (diagonalEnd b α') = 0)
    {x y : E ⊕ V → κ × Finset n} (hx : α (x (.inl e)).1 ≠ 0) (hy : α' (y (.inl e)).1 ≠ 0) :
    extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) X (ketL2 y) x = 0 := by
  rw [linkAlg_diagonalEnd, linkAlg_diagonalEnd] at h
  have h3 := repr_diagonalEnd_mul (fun x : E ⊕ V → κ × Finset n ↦ α (x (.inl e)).1)
    (fun x ↦ α' (x (.inl e)).1) X x y
  rw [h, LinearMap.zero_apply, map_zero, Finsupp.zero_apply, eq_comm] at h3
  rw [extendL2_ketL2_apply hX]
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero hx hy)

include hb

omit hs in
omit [Fintype E] in
/-- **One flux quantum** after a hop on a link without flux. -/
theorem energy_of_upHop (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • (1 : Matrix n n ℂ)) {e : E}
    {x ξ : E ⊕ V → κ × Finset n} (hξ : (ξ (.inl e)).1 = o)
    (h : upHop b Λ s r e (ketL2 ξ) x ≠ 0) : ev (x (.inl e)).1 = C := by
  classical
  let _ := rankOrder r
  by_contra hne
  refine h (extendL2_apply_eq_zero_of_sandwich (b := b) (α := fun k ↦ (ev k : ℂ) - C)
    (α' := fun k ↦ if k = o then 1 else 0) (isL2Bounded_hopEnd hU hUl r _ e) ?_
    (sub_ne_zero.2 fun h1 ↦ hne (by exact_mod_cast h1)) (by simp [hξ]))
  have hA := hb.diagonalEnd_mul_stepMatrix hC
  generalize s (Λ.src e) = d
  cases d
  · exact sandwich_fermionHopping hA (.forward e (.nil _)) (by simp [Lattice.Path.linkList_forward])
      (by simp [Lattice.Path.linkList_forward])
  · exact sandwich_fermionHopping hA (.backward e (.nil _))
      (by simp [Lattice.Path.linkList_backward]) (by simp [Lattice.Path.linkList_backward])

omit [Fintype E] in
/-- **Two antisymmetric flux lines** after two hops in the same direction on a link without flux. -/
theorem energy_of_upHop_upHop [Nonempty n] [DecidableEq ι] (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) {e : E} {x ξ : E ⊕ V → κ × Finset n}
    (hξ : (ξ (.inl e)).1 = o) (h : upHop b Λ s r e (upHop b Λ s r e (ketL2 ξ)) x ≠ 0) :
    ev (x (.inl e)).1 = antisymmetricCasimir (Fintype.card n) := by
  classical
  let _ := rankOrder r
  by_contra hne
  have hB := isL2Bounded_hopEnd (b := b) (Λ := Λ) hU hUl r (s (Λ.src e)) e
  have hsd : Λ.src e ≠ Λ.dst e := fun h ↦ by
    have := hs e
    rw [← h] at this
    simp at this
  have h1 : upHop b Λ s r e (upHop b Λ s r e (ketL2 ξ)) =
      extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n))
        (hopEnd b Λ r (s (Λ.src e)) e * hopEnd b Λ r (s (Λ.src e)) e) (ketL2 ξ) := by
    rw [extendL2_mul (Nat.cast_nonneg _) hB hB]
    rfl
  rw [h1] at h
  set c₂ := antisymmetricCasimir (Fintype.card n) with hc₂
  refine h (extendL2_apply_eq_zero_of_sandwich (b := b) (α := fun k ↦ (ev k : ℂ) - c₂)
    (α' := fun k ↦ if k = o then 1 else 0) (hB.mul (Nat.cast_nonneg _) hB) ?_
    (sub_ne_zero.2 fun h1 ↦ hne (by exact_mod_cast h1)) (by simp [hξ]))
  refine sandwich_hopEnd_hopEnd r hU hsd fun i j k l ↦ ?_
  have h2 : diagonalEnd b (fun k ↦ (ev k : ℂ) - c₂) = casimir T - (c₂ : ℂ) • 1 := b.ext fun k ↦ by
    rw [diagonalEnd_basis, LinearMap.sub_apply, hb.casimir_eq, LinearMap.smul_apply,
      one_apply_eq_self, sub_smul]
  obtain ⟨z, hz⟩ := hb.vacuum
  have hvac : ∀ k, diagonalEnd b (fun k ↦ if k = o then (1 : ℂ) else 0) (b k) =
      algebraMap ℂ (Space D) (if k = o then z else 0) := fun k ↦ by
    rw [diagonalEnd_basis]
    by_cases hk : k = o
    · rw [ite_eq_left hk, ite_eq_left hk, one_smul, hk, hz]
    · rw [ite_eq_right hk, ite_eq_right hk, zero_smul, map_zero]
  rw [h2]
  refine b.ext fun m ↦ ?_
  simp only [mul_apply_eq_comp, hvac]
  generalize (if m = o then z else 0) = w
  generalize s (Λ.src e) = d
  rw [← sub_eq_zero, ← map_sub]
  cases d
  · have h3 : stepMatrix D false i j (stepMatrix D false k l (algebraMap ℂ (Space D) w)) -
        stepMatrix D false k j (stepMatrix D false i l (algebraMap ℂ (Space D) w)) =
          w • (coeff D i j * coeff D k l - coeff D k j * coeff D i l) := by
      change coeff D i j * (coeff D k l * _) - coeff D k j * (coeff D i l * _) = _
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        mul_smul_comm, mul_one, mul_one, smul_sub]
    rw [h3, map_smul, LinearMap.sub_apply, casimir_coeff_antisymm hT hD0, LinearMap.smul_apply,
      one_apply_eq_self, sub_self, smul_zero]
  · have h3 : stepMatrix D true i j (stepMatrix D true k l (algebraMap ℂ (Space D) w)) -
        stepMatrix D true k j (stepMatrix D true i l (algebraMap ℂ (Space D) w)) =
          w • (coeffInv D i j * coeffInv D k l - coeffInv D k j * coeffInv D i l) := by
      change coeffInv D i j * (coeffInv D k l * _) - coeffInv D k j * (coeffInv D i l * _) = _
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        mul_smul_comm, mul_one, mul_one, smul_sub]
    rw [h3, map_smul, LinearMap.sub_apply, casimir_coeffInv_antisymm hT hD0, LinearMap.smul_apply,
      one_apply_eq_self, sub_self, smul_zero]

end Energy

end Operators

end MatterSites

end YangMills

end LGT

end
