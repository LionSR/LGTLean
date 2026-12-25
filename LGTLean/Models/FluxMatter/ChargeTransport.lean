/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.MatterAlone
import LGTLean.Models.FluxMatter.Species
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Charges moved by the matter and fluxes moved by the gauge field

The operators of an abelian gauge theory act on the product basis states `|s⟩ ⊗ |l⟩`, with a
configuration `s` of the matter and fluxes `l` on the links, by an operator of the matter alone
and a map of the fluxes. An operator of the matter alone moves a definite charge. This file
defines both notions, for matter with any set of configurations, and computes them for the terms of
`LGT.SpeciesMatter.hamiltonian` on an arbitrary lattice. The eliminations of the gauge field on an
open chain (`LGTLean.Models.Schwinger.Species`) and on an arbitrary lattice
(`LGTLean.Models.FluxMatter.ClosedFluxElimination`) use them.

## Main definitions

* `LGT.SpeciesMatter.Transports` — an operator of the matter that changes the charges by `δ`.
* `LGT.SpeciesMatter.Lifts` — an operator of the gauge theory that acts on the matter as `T` and on
  the fluxes by a map.
* `LGT.SpeciesMatter.IsCharge` — the operators of a site change its charge by `±1`.
* `LGT.SpeciesMatter.siteCharge` — the charges of the sites in a configuration.

## Main results

* `LGT.diagEnd_sum` — the diagonal operator of a sum of functions.
* `LGT.SpeciesMatter.transports_jwCreation`, `LGT.SpeciesMatter.transports_jwAnnihilation` — the
  charges moved by the fermions.
* `LGT.SpeciesMatter.lifts_jwCreation`, `LGT.SpeciesMatter.lifts_raise`,
  `LGT.SpeciesMatter.lifts_wilsonLoop` and their companions — the operators of the gauge theory on
  the product basis states.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace SpeciesMatter

section Matter

variable {𝕜 : Type*} [CommRing 𝕜] {Z : Type*} {S H : Type*}

omit [CommRing 𝕜] in
/-- The diagonal operator of a sum of functions is the sum of their diagonal operators. -/
theorem _root_.LGT.diagEnd_sum [CommSemiring 𝕜] {ι : Type*} (J : Finset ι) (f : ι → S → 𝕜) :
    diagEnd (fun s ↦ ∑ i ∈ J, f i s) = ∑ i ∈ J, diagEnd (f i) :=
  Finsupp.lhom_ext fun s a ↦ by
    rw [diagEnd_single, LinearMap.sum_apply, Finset.sum_mul, Finsupp.single_finsetSum]
    simp only [diagEnd_single]

/-! ### Operators of the matter that move charge -/

/-- The operator `T` changes the charge `Q` of the basis states by `δ`: its matrix element between
two basis states vanishes unless their charges differ by `δ`. The charge may be an integer, as for
one site, or the integers of all sites. -/
def Transports {A : Type*} [AddCommGroup A] (Q : S → A) (δ : A) (T : Module.End 𝕜 (S →₀ 𝕜)) :
    Prop :=
  ∀ s s', T (Finsupp.single s 1) s' ≠ 0 → Q s' = Q s + δ

namespace Transports

variable {A : Type*} [AddCommGroup A] {Q : S → A} {δ δ' : A} {T T' : Module.End 𝕜 (S →₀ 𝕜)}

theorem mul (hT : Transports Q δ T) (hT' : Transports Q δ' T') :
    Transports Q (δ + δ') (T * T') := by
  intro s s' h
  have hexp : T (T' (Finsupp.single s 1)) =
      (T' (Finsupp.single s 1)).sum fun t a ↦ a • T (Finsupp.single t 1) := by
    conv_lhs => rw [← Finsupp.sum_single (T' (Finsupp.single s 1))]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun t _ ↦ by rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [mul_apply_eq_comp, hexp, Finsupp.sum_apply, Finsupp.sum] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.smul_apply, smul_eq_mul] at ht
  rw [hT t s' (right_ne_zero_of_mul ht), hT' s t (left_ne_zero_of_mul ht)]
  abel

theorem smul (hT : Transports Q δ T) (a : 𝕜) : Transports Q δ (a • T) := fun s s' h ↦
  hT s s' (right_ne_zero_of_mul (by simpa using h))

theorem sum {ι : Type*} (J : Finset ι) {T : ι → Module.End 𝕜 (S →₀ 𝕜)}
    (hT : ∀ i ∈ J, Transports Q δ (T i)) : Transports Q δ (∑ i ∈ J, T i) := by
  intro s s' h
  rw [LinearMap.sum_apply, Finsupp.finsetSum_apply] at h
  obtain ⟨i, hi, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hT i hi s s' h'

theorem one : Transports Q 0 (1 : Module.End 𝕜 (S →₀ 𝕜)) := by
  classical
  intro s s' h
  rw [one_apply_eq_self, Finsupp.single_apply] at h
  rw [add_zero, (ite_ne_right_iff.mp h).1]

/-- A diagonal operator preserves every charge. -/
theorem diagEnd (g : S → 𝕜) : Transports Q 0 (LGT.diagEnd g) := by
  classical
  intro s s' h
  rw [diagEnd_single, Finsupp.single_apply] at h
  rw [add_zero, (ite_ne_right_iff.mp h).1]

/-- A product of commuting neutral operators is neutral. -/
theorem noncommProd {ι : Type*} (J : Finset ι) {T : ι → Module.End 𝕜 (S →₀ 𝕜)}
    (hc : (J : Set ι).Pairwise fun i j ↦ Commute (T i) (T j))
    (hT : ∀ i ∈ J, Transports Q 0 (T i)) : Transports Q 0 (J.noncommProd T hc) :=
  Finset.noncommProd_induction J T hc (Transports Q 0)
    (fun _ _ h h' ↦ by simpa using h.mul h') one hT

end Transports

/-! ### Operators of the gauge theory -/

variable [AddCommGroup H] [Module 𝕜 H] (b : S → Z → H)

/-- The operator `K` of the gauge theory acts on the states `b s l`, with matter configuration `s`
and fluxes `l`, as the operator `T` on the matter and as the map `σ` on the fluxes. -/
def Lifts (σ : Z → Z) (K : Module.End 𝕜 H) (T : Module.End 𝕜 (S →₀ 𝕜)) :
    Prop :=
  ∀ s l, K (b s l) = Finsupp.linearCombination 𝕜 (fun s' ↦ b s' (σ l)) (T (Finsupp.single s 1))

namespace Lifts

variable {b} {σ σ' : Z → Z} {K K' : Module.End 𝕜 H}
  {T T' : Module.End 𝕜 (S →₀ 𝕜)}

theorem mul (h : Lifts b σ K T) (h' : Lifts b σ' K' T') :
    Lifts b (σ ∘ σ') (K * K') (T * T') := by
  intro s l
  rw [mul_apply_eq_comp, h' s l, mul_apply_eq_comp]
  generalize T' (Finsupp.single s 1) = ψ
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single t a =>
    rw [Finsupp.linearCombination_single, map_smul, h t (σ' l), ← map_smul, ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

theorem smul (h : Lifts b σ K T) (a : 𝕜) : Lifts b σ (a • K) (a • T) := fun s l ↦ by
  rw [LinearMap.smul_apply, h s l, LinearMap.smul_apply, map_smul]

theorem sum {ι : Type*} (J : Finset ι) {K : ι → Module.End 𝕜 H}
    {T : ι → Module.End 𝕜 (S →₀ 𝕜)} (h : ∀ i ∈ J, Lifts b σ (K i) (T i)) :
    Lifts b σ (∑ i ∈ J, K i) (∑ i ∈ J, T i) := fun s l ↦ by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi s l

end Lifts

section Intertwine

variable {K : Module.End 𝕜 H} {T : Module.End 𝕜 (S →₀ 𝕜)}
  {W : (S →₀ 𝕜) →ₗ[𝕜] H} {K' : Module.End 𝕜 H} {T' : Module.End 𝕜 (S →₀ 𝕜)}

theorem intertwine_add (h : K ∘ₗ W = W ∘ₗ T) (h' : K' ∘ₗ W = W ∘ₗ T') :
    (K + K') ∘ₗ W = W ∘ₗ (T + T') := by
  rw [LinearMap.add_comp, LinearMap.comp_add, h, h']

theorem intertwine_sum {ι : Type*} (J : Finset ι) {K : ι → Module.End 𝕜 H}
    {T : ι → Module.End 𝕜 (S →₀ 𝕜)} (h : ∀ i ∈ J, K i ∘ₗ W = W ∘ₗ T i) :
    (∑ i ∈ J, K i) ∘ₗ W = W ∘ₗ ∑ i ∈ J, T i := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ LinearMap.congr_fun (h i hi) ψ

end Intertwine

end Matter

open AbelianFlux

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G]

/-! ### Charges of the sites -/

section Charge

variable {Y : Type*} {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n 𝕜}

/-- **`q` is the charge of the site**: the creation operators raise it by one, the annihilation
operators lower it by one, and the string element `τ` preserves it. -/
structure IsCharge (m : Matter D (Module.End 𝕜 (Y →₀ 𝕜))) (τ : Module.End 𝕜 (Y →₀ 𝕜))
    (q : Y → ℤ) : Prop where
  ψdag : ∀ a, Transports q 1 (m.ψdag a)
  ψ : ∀ a, Transports q (-1) (m.ψ a)
  string : Transports q 0 τ

variable {V : Type*} {X : V → Type*} (q : ∀ v, X v → ℤ)

/-- The charges of the sites in a configuration. -/
def siteCharge (s : ∀ v, X v) (v : V) : ℤ :=
  q v (s v)

variable {q} [DecidableEq V] [Finite V]

theorem transports_siteOp {v : V} {d : ℤ} {K : Module.End 𝕜 (X v →₀ 𝕜)}
    (hK : Transports (q v) d K) : Transports (siteCharge q) (Pi.single v d) (siteOp v K) := by
  classical
  intro s s' h
  rw [siteOp_single] at h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))
  have hq := hK (s v) x (Finsupp.mem_support_iff.mp hx)
  funext w
  rw [siteCharge, Pi.add_apply, siteCharge]
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self, Pi.single_eq_same, hq]
  · rw [Function.update_of_ne hw, Pi.single_eq_of_ne hw, add_zero]

theorem transports_siteOp_of_neutral {v : V} {K : Module.End 𝕜 (X v →₀ 𝕜)}
    (hK : Transports (q v) 0 K) : Transports (siteCharge q) 0 (siteOp v K) := by
  have h := transports_siteOp hK
  rwa [Pi.single_zero] at h

variable {site : ∀ v, Matter D (Module.End 𝕜 (X v →₀ 𝕜))} {τ : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)}

variable [LinearOrder V] [Fintype V]

theorem transports_jwString (hq : ∀ v, IsCharge (site v) (τ v) (q v)) (x : V) :
    Transports (siteCharge q) 0 ((matterAlone site).jwString τ x) :=
  Transports.noncommProd _ (fun _ _ _ _ h ↦ (matterAlone site).matter_commute h _ _) fun v _ ↦
    transports_siteOp_of_neutral (hq v).string

/-- A creation operator of the matter alone adds a unit of charge at its site. -/
theorem transports_jwCreation (hq : ∀ v, IsCharge (site v) (τ v) (q v)) (x : V) (a : n) :
    Transports (siteCharge q) (Pi.single x 1) ((matterAlone site).jwCreation τ x a) := by
  have h := (transports_jwString hq x).mul (transports_siteOp ((hq x).ψdag a))
  rw [zero_add] at h
  exact h

/-- An annihilation operator of the matter alone removes a unit of charge at its site. -/
theorem transports_jwAnnihilation (hq : ∀ v, IsCharge (site v) (τ v) (q v)) (x : V)
    (a : n) :
    Transports (siteCharge q) (-Pi.single x 1) ((matterAlone site).jwAnnihilation τ x a) := by
  have h := (transports_jwString hq x).mul (transports_siteOp ((hq x).ψ a))
  rw [zero_add, Pi.single_neg] at h
  exact h

end Charge

/-! ### The operators of the gauge theory on the product basis states -/

section Lifts

variable {F : Type*} [AddCommGroup F] (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ}
  (hc : χ (Multiplicative.ofAdd u) = c) {V E : Type*} [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) {n : Type*} [Fintype n] [DecidableEq n] {X : V → Type*}
  (site : ∀ v, Matter (scalarRep c n) (Module.End 𝕜 (X v →₀ 𝕜)))
  (τ : ∀ v, Module.End 𝕜 (X v →₀ 𝕜))

theorem lifts_matterEmb [Finite V] (v : V) (K : Module.End 𝕜 (X v →₀ 𝕜)) :
    Lifts (tensorBasis 𝕜) id ((SpeciesMatter.system χ u hc Λ site).matterEmb v K)
      (siteOp v K) := fun s l ↦
  tensor_matterEmb_eq Λ _ site v K s l

theorem lifts_jwStringOn [Finite V] (J : Finset V) :
    Lifts (tensorBasis 𝕜) id ((SpeciesMatter.system χ u hc Λ site).jwStringOn τ J)
      ((matterAlone site).jwStringOn τ J) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro s l
    simp [GaugeSystem.jwStringOn_empty]
  | insert v J hv ih =>
    have hd := Finset.disjoint_singleton_left.mpr hv
    rw [Finset.insert_eq, GaugeSystem.jwStringOn_union _ _ hd, GaugeSystem.jwStringOn_union _ _ hd,
      GaugeSystem.jwStringOn_singleton, GaugeSystem.jwStringOn_singleton]
    exact (lifts_matterEmb χ u hc Λ site v (τ v)).mul ih

theorem lifts_jwCreation [LinearOrder V] [Fintype V] (x : V) (a : n) :
    Lifts (tensorBasis 𝕜) id ((SpeciesMatter.system χ u hc Λ site).jwCreation τ x a)
      ((matterAlone site).jwCreation τ x a) :=
  (lifts_jwStringOn χ u hc Λ site τ _).mul (lifts_matterEmb χ u hc Λ site x _)

theorem lifts_jwAnnihilation [LinearOrder V] [Fintype V] (x : V) (a : n) :
    Lifts (tensorBasis 𝕜) id ((SpeciesMatter.system χ u hc Λ site).jwAnnihilation τ x a)
      ((matterAlone site).jwAnnihilation τ x a) :=
  (lifts_jwStringOn χ u hc Λ site τ _).mul (lifts_matterEmb χ u hc Λ site x _)

theorem lifts_raise (e : E) :
    Lifts (tensorBasis 𝕜) (fun l ↦ Function.update l e (l e + u))
      ((SpeciesMatter.system χ u hc Λ site).linkEmb e (raise u)) 1 := fun s l ↦ by
  rw [one_apply_eq_self, Finsupp.linearCombination_single]
  exact GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ ↦ F) Λ _ site e (raise u) s l
    (l e + u) 1 (raise_single _ _ _)

theorem lifts_lower (e : E) :
    Lifts (tensorBasis 𝕜) (fun l ↦ Function.update l e (l e - u))
      ((SpeciesMatter.system χ u hc Λ site).linkEmb e (lower u)) 1 := fun s l ↦ by
  rw [one_apply_eq_self, Finsupp.linearCombination_single]
  exact GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ ↦ F) Λ _ site e (lower u) s l
    (l e - u) 1 (lower_single _ _ _)

theorem fluxOperator_tensorBasis (e : E) (f : F → 𝕜) (s : ∀ v, X v) (l : E → F) :
    (SpeciesMatter.system χ u hc Λ site).linkEmb e (fluxOperator f) (tensorBasis 𝕜 s l) =
      f (l e) • tensorBasis 𝕜 s l := by
  have h := GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ : E ↦ F) Λ
    (fun _ ↦ diagonalLink n (gaugeLink χ u hc)) site e (fluxOperator f) s l (l e) (f (l e))
    (by simp only [fluxOperator, diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

/-- The hopping term along the link `e` raises its flux by `u` and acts on the matter as the hopping
term without the link variable. -/
theorem lifts_diracHopping_forward [LinearOrder V] [Fintype V] (t : Matrix n n 𝕜) (e : E) :
    Lifts (tensorBasis 𝕜) (fun l ↦ Function.update l e (l e + u))
      ((system χ u hc Λ site).diracHopping τ t
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)))
      (∑ b, ∑ a, t a b • ((matterAlone site).jwCreation τ (Λ.src e) a *
        (matterAlone site).jwAnnihilation τ (Λ.dst e) b)) := by
  rw [diracHopping_forward]
  refine Lifts.sum _ fun b _ ↦ Lifts.sum _ fun a _ ↦ Lifts.smul ?_ _
  have h := (lifts_jwCreation χ u hc Λ site τ (Λ.src e) a).mul
    ((lifts_raise χ u hc Λ site e).mul (lifts_jwAnnihilation χ u hc Λ site τ (Λ.dst e) b))
  rw [one_mul] at h
  exact h

/-- The hopping term against the link `e` lowers its flux by `u`. -/
theorem lifts_diracHopping_backward [LinearOrder V] [Fintype V] (t : Matrix n n 𝕜) (e : E) :
    Lifts (tensorBasis 𝕜) (fun l ↦ Function.update l e (l e - u))
      ((system χ u hc Λ site).diracHopping τ t
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)))
      (∑ b, ∑ a, t a b • ((matterAlone site).jwCreation τ (Λ.dst e) a *
        (matterAlone site).jwAnnihilation τ (Λ.src e) b)) := by
  rw [diracHopping_backward]
  refine Lifts.sum _ fun b _ ↦ Lifts.sum _ fun a _ ↦ Lifts.smul ?_ _
  have h := (lifts_jwCreation χ u hc Λ site τ (Λ.dst e) a).mul
    ((lifts_lower χ u hc Λ site e).mul (lifts_jwAnnihilation χ u hc Λ site τ (Λ.src e) b))
  rw [one_mul] at h
  exact h

theorem exists_wilsonLine_lifts : ∀ {x y : V} (p : Λ.Path x y),
    ∃ w, (system χ u hc Λ site).wilsonLine p = Matrix.diagonal (fun _ ↦ w) ∧
      Lifts (tensorBasis 𝕜) (fun l e ↦ l e + p.flow e • u) w 1
  | _, _, .nil _ => ⟨1, by simp, fun s l ↦ by simp [Lattice.Path.flow]⟩
  | _, _, .forward e p => by
    obtain ⟨w, hw, hl⟩ := exists_wilsonLine_lifts p
    refine ⟨(system χ u hc Λ site).linkEmb e (raise u) * w, ?_, ?_⟩
    · have hU : (system χ u hc Λ site).U e =
          Matrix.diagonal fun _ ↦ (system χ u hc Λ site).linkEmb e (raise u) := by
        rw [GaugeSystem.U]
        exact Matrix.diagonal_map (map_zero _)
      rw [GaugeSystem.wilsonLine_forward, hw, hU, Matrix.diagonal_mul_diagonal]
    · have h := (lifts_raise χ u hc Λ site e).mul hl
      rw [one_mul] at h
      convert h using 1
      funext l e'
      by_cases he : e' = e
      · subst he
        simp [Lattice.Path.flow, add_smul, add_assoc, add_comm u]
      · simp [Lattice.Path.flow, he]
  | _, _, .backward e p => by
    obtain ⟨w, hw, hl⟩ := exists_wilsonLine_lifts p
    refine ⟨(system χ u hc Λ site).linkEmb e (lower u) * w, ?_, ?_⟩
    · have hU : (system χ u hc Λ site).Urev e =
          Matrix.diagonal fun _ ↦ (system χ u hc Λ site).linkEmb e (lower u) := by
        rw [GaugeSystem.Urev]
        exact Matrix.diagonal_map (map_zero _)
      rw [GaugeSystem.wilsonLine_backward, hw, hU, Matrix.diagonal_mul_diagonal]
    · have h := (lifts_lower χ u hc Λ site e).mul hl
      rw [one_mul] at h
      convert h using 1
      funext l e'
      by_cases he : e' = e
      · subst he
        simp [Lattice.Path.flow, add_smul, sub_eq_add_neg, add_assoc, add_comm (-u)]
      · simp [Lattice.Path.flow, he]

/-- **A Wilson loop shifts the fluxes by `u` times its flow**, with the number of species as a
factor from the trace. -/
theorem lifts_wilsonLoop {x : V} (p : Λ.Path x x) :
    Lifts (tensorBasis 𝕜) (fun l e ↦ l e + p.flow e • u) ((system χ u hc Λ site).wilsonLoop p)
      ((Fintype.card n : 𝕜) • 1) := by
  obtain ⟨w, hw, hl⟩ := exists_wilsonLine_lifts χ u hc Λ site p
  have h : (system χ u hc Λ site).wilsonLoop p = (Fintype.card n : 𝕜) • w := by
    rw [GaugeSystem.wilsonLoop, hw, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  rw [h]
  exact hl.smul _

end Lifts

end SpeciesMatter

end LGT

end
