/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.EvenFermionClustering
import LGTLean.Reduction.GroundStateSectorOn
import LGTLean.Reduction.NetExtension

/-!
# Exponential decay of the correlations of odd operators of fermions

In the setting of `LGTLean/Examples/EvenFermionClustering.lean`, for every compact matrix group and
on every finite lattice, let `Ω` be a ground state with a gap `Δ` **on the gauge-invariant states**.
Let `B` and `X` be **odd** operators of the links and fermions in `Y` and `Z`, strings included, and
let `B` be gauge invariant. Then

`|⟨Ω, B X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ ℓ}`,

`ℓ` the distance of `Z` from `Y` (`LGT.YangMills.IsLinkBasis.exists_clustering_oddFermions`).

For an odd number of colours and matrices of determinant one, such as `SU(3)`, the baryon operators
`B†_x = ∏_a ψ†_{x,a}` are odd and gauge invariant, and the correlation `⟨Ω, B†_x B_y Ω⟩` of one
baryon and one antibaryon decays exponentially with their distance
(`LGT.YangMills.IsLinkBasis.exists_baryon_correlation_le`). **The gap is a hypothesis.**

*Proof.* Odd operators at a distance anticommute. Let `Π` be the total parity of the fermions. Then
`X Π` commutes with `B` and with the even operators that are not at `Z`. So `B` and `X Π` can be
added to the net of the even operators (`LGT.FluxTail.extendNet`), and the theorem for nets gives a
bound of `⟨B X Π⟩ - ⟨B⟩ ⟨X Π⟩`. The ground state has a definite parity, because `Π` commutes with
the Hamiltonian and the gauge transformations and the ground state is unique
(`LGT.YangMills.IsLinkBasis.exists_totalParity_eq_smul`). So `⟨B X Π⟩ = ± ⟨B X⟩` and `⟨B⟩ = 0`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

namespace ProductVacuum

variable {X : Type*} {a : X → ZMod 2}

theorem norm_signOp_le (a : X → ZMod 2) : ‖signOp a‖ ≤ 1 := by
  have h1 : ‖signOp a‖ * ‖signOp a‖ ≤ 1 := by
    have h2 := (isSelfAdjoint_mulOp (fun x ↦ (-1 : ℝ) ^ (a x).val) 1
      fun _ ↦ abs_neg_one_pow_val _).star_eq
    have h3 := CStarRing.norm_star_mul_self (x := signOp a)
    rw [show star (signOp a) = signOp a from h2, signOp_mul_self] at h3
    exact h3.symm.trans_le ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (signOp a)]

theorem inner_signOp (a : X → ZMod 2) (ψ φ : ℓ²(X, ℂ)) :
    ⟪signOp a ψ, φ⟫_ℂ = ⟪ψ, signOp a φ⟫_ℂ :=
  (isSelfAdjoint_mulOp _ 1 _).isSymmetric ψ φ

/-- The restriction to the points with a given sign. -/
theorem cut_eq_signOp (a : X → ZMod 2) (z : ZMod 2) (ψ : ℓ²(X, ℂ)) :
    cut {x | a x = z} ψ = (2 : ℂ)⁻¹ • (ψ + sign z • signOp a ψ) := by
  refine lp.ext (funext fun x ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    signOp_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : a x = z
  · rw [cut_apply_of_mem (show x ∈ {x | a x = z} from h), h, ← mul_assoc, sign_mul_self]
    ring
  · rw [cut_apply_of_notMem (show x ∉ {x | a x = z} from h)]
    have h1 : a x = z + 1 := by
      have : ∀ u v : ZMod 2, u ≠ v → u = v + 1 := by decide
      exact this _ _ h
    have h2 := sign_mul_self z
    rw [h1, sign_add, sign_one]
    linear_combination (2 : ℂ)⁻¹ * ψ x * h2

/-- Products of an odd number of odd local operators are odd and local. -/
theorem isOddLocal_list_prod {E : Type*} [Fintype E] {X : E → Type*}
    [∀ e, DecidableEq (X e)] {o : Config X} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis (Config X) ℂ M} {σ : ExchangeFactor o} {p : ∀ e, X e → ZMod 2}
    {S : Finset E} {l : List (Module.End ℂ M)} (h : ∀ A ∈ l, IsOddLocal b p σ S A)
    (hl : Odd l.length) : IsOddLocal b p σ S l.prod := by
  classical
  obtain _ | ⟨A, l⟩ := l
  · simp at hl
  have h1 := h A (by simp)
  have h2 := mem_localAlgebra_iff.1 (list_prod_mem_localAlgebra l (fun B hB ↦ h B (by simp [hB]))
    (by simpa [Nat.odd_add_one] using hl))
  rw [List.prod_cons]
  refine ⟨fun x hx ↦ ?_, fun e he ↦ (h1.commute_excitedProj e he).mul_left (h2.2 e he)⟩
  rw [mul_assoc, (h2.1 x hx).eq, ← mul_assoc, h1.mul_createEnd x hx, smul_mul_assoc, mul_assoc]

end ProductVacuum

/-- An element that anticommutes with every factor anticommutes with a product of an odd number of
factors. -/
theorem mul_list_prod_of_odd {A : Type*} [Ring A] {a : A} {l : List A}
    (h : ∀ b ∈ l, a * b = -(b * a)) (hl : Odd l.length) : a * l.prod = -(l.prod * a) := by
  obtain _ | ⟨b, l⟩ := l
  · simp at hl
  have h2 := commute_list_prod_of_even l (fun c hc ↦ h c (by simp [hc]))
    (by simpa [Nat.odd_add_one] using hl)
  rw [List.prod_cons, ← mul_assoc, h b (by simp), neg_mul, mul_assoc, h2.eq, mul_assoc]

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

namespace IsFermionMatter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {f : κ → ℕ} {o : κ} {μ₀ : m}

/-- **The total parity of the fermions preserves the gauge-invariant states.** -/
theorem totalParity_mem (h : IsFermionMatter bm matter τ q) (r : V ↪ ℕ)
    (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    totalParity κ q μ₀ ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  classical
  let _ := rankOrder r
  have hS := h.isUnitary (Λ := Λ) hU
  set Γ := (siteSystem b bm Λ matter).jwStringOn τ Finset.univ with hΓ
  have hb : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) Γ 1 :=
    (HasDefect.of_involution (hS.isAdjoint_jwStringOn _)
      ((siteSystem b bm Λ matter).jwStringOn_mul_self τ h.mul_self _)).isL2Bounded
  have h1 : IsPhysicalOperator b bm Λ matter o μ₀
      (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) Γ) :=
    isPhysicalOperator_extendL2 hl hr h.unitary hb (fun g ↦
      (siteSystem b bm Λ matter).conj_gauge_jwStringOn (fun v ↦ (h.string v).mem_invariants) g _)
      fun s ↦ (Subalgebra.mem_centralizer_iff ℂ).1 (idle_string_mem s _) _ rfl
  have hne : ∏ v, q v μ₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h0 ↦ by
    have := string_value_mul_self h.string_apply h.mul_self v μ₀
    simp [h0] at this
  have h2 : totalParity κ q μ₀ ψ =
      (∏ v, q v μ₀)⁻¹ • extendL2 (configBasisL2 (E ⊕ V) (κ × m)) Γ ψ := by
    refine lp.ext (funext fun x ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, extendL2_apply_of_eigen hb
      (jwStringOn_configBasis (μ₀ := μ₀) h.string_apply h.mul_self Finset.univ), totalParity,
      signOp_apply, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hne]
    congr 2
    rw [parity, Fintype.sum_sum_type]
    simp [vertexParity]
  rw [h2]
  exact Submodule.smul_mem _ _ (h1.apply_mem hψ)

end IsFermionMatter

/-! ### Baryons -/

section Baryon

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
  (matter : V → Matter D (Module.End ℂ Mm)) (τ : V → Module.End ℂ Mm) (r : V ↪ ℕ)

/-- The creation operator of a baryon at `x`, `∏_a ψ†_{x,a}`, as a bounded operator. -/
def baryonCreationL2 (x : V) : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  letI := rankOrder r
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) ((siteSystem b bm Λ matter).baryonCreation τ x)

/-- The annihilation operator of a baryon at `y`, `∏_a ψ_{y,a}`, as a bounded operator. -/
def baryonAnnihilationL2 (y : V) : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  letI := rankOrder r
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) ((siteSystem b bm Λ matter).baryonAnnihilation τ y)

variable {b bm Λ matter τ} {q : V → m → ℂ} {f : κ → ℕ} {o : κ} {μ₀ : m}

private theorem isL2Bounded_list_prod {X M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis X ℂ M} {l : List (Module.End ℂ M)} (h : ∀ A ∈ l, IsL2Bounded b A 1) :
    IsL2Bounded b l.prod 1 := by
  induction l with
  | nil => exact .one
  | cons A l ih =>
    rw [List.prod_cons, ← one_mul (1 : ℝ)]
    exact (h A (by simp)).mul zero_le_one (ih fun B hB ↦ h B (by simp [hB]))

namespace IsFermionMatter

variable (h : IsFermionMatter bm matter τ q) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))

include h hU

private theorem isL2Bounded_baryonCreation (x : V) : letI := rankOrder r
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m))
      ((siteSystem b bm Λ matter).baryonCreation τ x) 1 := by
  let _ := rankOrder r
  refine isL2Bounded_list_prod fun A hA ↦ ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
  exact (h.isUnitary hU).isL2Bounded_jwCreation x _

private theorem isL2Bounded_baryonAnnihilation (y : V) : letI := rankOrder r
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m))
      ((siteSystem b bm Λ matter).baryonAnnihilation τ y) 1 := by
  let _ := rankOrder r
  refine isL2Bounded_list_prod fun A hA ↦ ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
  exact (h.isUnitary hU).isL2Bounded_jwAnnihilation y _

theorem baryonPair_eq_mul (x y : V) : baryonPair b bm Λ matter τ r x y =
    baryonCreationL2 b bm Λ matter τ r x * baryonAnnihilationL2 b bm Λ matter τ r y :=
  extendL2_mul zero_le_one (h.isL2Bounded_baryonCreation r hU x)
    (h.isL2Bounded_baryonAnnihilation r hU y)

/-- **The creation operator of a baryon** with an odd number of colours is odd, of norm at most one,
and gauge invariant for matrices of determinant one. -/
theorem baryonCreationL2_facts (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hD : ∀ g, (D g).det = 1)
    (hn : Odd (Fintype.card n)) (x : V) :
    IsOddOperator q μ₀ r {.inr x} (baryonCreationL2 b bm Λ matter τ r x) ∧
      ‖baryonCreationL2 b bm Λ matter τ r x‖ ≤ 1 ∧
      IsPhysicalOperator b bm Λ matter o μ₀ (baryonCreationL2 b bm Λ matter τ r x) := by
  classical
  let _ := rankOrder r
  have hb := h.isL2Bounded_baryonCreation (Λ := Λ) r hU x
  refine ⟨h.isOddIn_extendL2 (b := b) (Λ := Λ) r o hb ?_ ?_, norm_extendL2_le zero_le_one hb,
    isPhysicalOperator_extendL2 hl hr h.unitary hb (fun g ↦ ?_) fun s ↦ ?_⟩
  · refine isOddLocal_list_prod (p := vertexParity q μ₀) (fun A hA ↦ ?_)
      (by rwa [List.length_ofFn, Finset.card_univ])
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact isOddLocal_jwString_mul h.string_apply h.mul_self (by simp) ((h.string x).anticomm_ψdag _)
  · refine mul_list_prod_of_odd (fun A hA ↦ ?_) (by rwa [List.length_ofFn, Finset.card_univ])
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact (siteSystem b bm Λ matter).jwStringOn_univ_mul_jwCreation h.string x _
  · rw [(siteSystem b bm Λ matter).conj_gauge_baryonCreation h.string h.car, hD, one_smul]
  · have h4 : (siteSystem b bm Λ matter).baryonCreation τ x ∈
        Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} := list_prod_mem fun A hA ↦ by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
      exact mul_mem (idle_string_mem s _) ((idle_mem s).2 _ _)
    exact (Subalgebra.mem_centralizer_iff ℂ).1 h4 _ rfl

/-- **The annihilation operator of a baryon** with an odd number of colours is odd, of norm at most
one. -/
theorem baryonAnnihilationL2_facts (o : κ) (hn : Odd (Fintype.card n)) (y : V) :
    IsOddOperator q μ₀ r {.inr y} (baryonAnnihilationL2 b bm Λ matter τ r y) ∧
      ‖baryonAnnihilationL2 b bm Λ matter τ r y‖ ≤ 1 := by
  classical
  let _ := rankOrder r
  have hb := h.isL2Bounded_baryonAnnihilation (Λ := Λ) r hU y
  refine ⟨h.isOddIn_extendL2 (b := b) (Λ := Λ) r o hb ?_ ?_, norm_extendL2_le zero_le_one hb⟩
  · refine isOddLocal_list_prod (p := vertexParity q μ₀) (fun A hA ↦ ?_)
      (by rwa [List.length_ofFn, Finset.card_univ])
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact isOddLocal_jwString_mul h.string_apply h.mul_self (by simp) ((h.string y).anticomm_ψ _)
  · refine mul_list_prod_of_odd (fun A hA ↦ ?_) (by rwa [List.length_ofFn, Finset.card_univ])
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact (siteSystem b bm Λ matter).jwStringOn_univ_mul_jwAnnihilation h.string y _

end IsFermionMatter

end Baryon

end MatterSites

open RepFunctions MatterSites MatterLattice

private theorem baryon_bound {C e κ N N' u : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hN' : 0 ≤ N')
    (h : N ≤ 1) (h' : N' ≤ 1) (hκ : κ ≤ 2) (he : 0 ≤ e) (hu : u ≤ C * (κ + 1) * N * N' * e) :
    u ≤ C * 3 * e := by
  have h1 : C * (κ + 1) ≤ C * 3 := mul_le_mul_of_nonneg_left (by linarith) hC
  have h2 : N * N' ≤ 1 := (mul_le_mul h h' hN' zero_le_one).trans (one_mul 1).le
  have h3 : C * (κ + 1) * (N * N') ≤ C * 3 * 1 :=
    mul_le_mul h1 h2 (mul_nonneg hN hN') (by positivity)
  calc u ≤ C * (κ + 1) * (N * N') * e := by rwa [← mul_assoc]
    _ ≤ C * 3 * 1 * e := mul_le_mul_of_nonneg_right h3 he
    _ = _ := by ring

variable {G : Type*} [Group G]

/-- **The ground state has a definite parity.** If `Ω` is a ground state with a gap on the
gauge-invariant states of a Hamiltonian with fermions, the total parity multiplies it by a sign. -/
theorem IsLinkBasis.exists_totalParity_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {bm : Module.Basis m ℂ Mm} {μ₀ : m} {V E Pq : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Pq] {Λ : Lattice V E}
    {pl : Pq → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)} {β : Pq → ℂ}
    {t : E → ℂ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {d : (E ⊕ V → κ × m) → ℝ}
    {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ} (hF : IsFermionMatter bm matter τ q) (r : V ↪ ℕ)
    (hΔ : 0 < Δ) (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) d
      (∑ p, fermionCoupling b bm Λ matter τ r pl β t p) Ω E₀ Δ) :
    ∃ z : ZMod 2, totalParity κ q μ₀ Ω = sign z • Ω := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  obtain ⟨k₀, hk₀⟩ : ∃ k, Ω k ≠ 0 := by
    by_contra h0
    push Not at h0
    have h1 := hΩ.norm_eq_one
    rw [show Ω = 0 from lp.ext (funext h0), norm_zero] at h1
    exact zero_ne_one h1
  set a := parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity q μ₀) with ha
  refine ⟨a k₀, lp.ext (funext fun x ↦ ?_)⟩
  have hT' : Commute (∑ p, fermionCoupling b bm Λ matter τ r pl β t p) (signOp a) :=
    Commute.sum_left _ _ _ fun p _ ↦
      (mem_fermionRegion.1 (hF.fermionCoupling_mem_evenNet (μ₀ := μ₀) r hf p)).2
  have h1 (hx : a x ≠ a k₀) : Ω x = 0 := by
    have hfin (j) := finite_energyBox (E := E) (V := V) (m := m) hb.finite j
    refine hΩ.eq_zero_of_notMem hΔ (S := {x | a x = a k₀}) (F := fun j ↦ (hfin j).toFinset)
      (x₀ := k₀) (fun ψ ↦ ?_) (fun ψ hψ ↦ ?_) (fun i j hij y hy ↦ ?_) (fun y ↦ ?_)
      (fun j ψ hψ ↦ ?_) rfl hk₀ hx
    · have h2 := congrArg (fun A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] _ ↦ A ψ) hT'.eq
      simp only [mul_apply_eq_comp] at h2
      rw [cut_eq_signOp, cut_eq_signOp, map_smul, map_add, map_smul, h2]
    · rw [cut_eq_signOp]
      exact Submodule.smul_mem _ _ (add_mem hψ (Submodule.smul_mem _ _
        (hF.totalParity_mem r hf hl hr hψ)))
    · rw [Set.Finite.mem_toFinset] at hy ⊢
      exact monotone_energyBox hij hy
    · obtain ⟨j, hj⟩ := exists_mem_energyBox hev y
      exact ⟨j, (hfin j).mem_toFinset.2 hj⟩
    · rw [Set.Finite.coe_toFinset]
      exact cut_energyBox_mem_physicalSubspace hl hr hF.unitary hT hb.casimir_eq j hψ
  rw [totalParity, signOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : a x = a k₀
  · rw [← hx]
  · rw [h1 hx, mul_zero, mul_zero]

/-- The expectation values of odd operators in a state of definite parity. -/
private theorem inner_odd {X : Type*} {a : X → ZMod 2} {B O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hB : signOp a * B = -(B * signOp a)) {Ω : ℓ²(X, ℂ)} {z : ZMod 2}
    (hΩ : signOp a Ω = sign z • Ω) :
    ‖⟪Ω, (B * (O * signOp a)) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, (O * signOp a) Ω⟫_ℂ‖ =
      ‖⟪Ω, (B * O) Ω⟫_ℂ‖ := by
  have h1 : ⟪Ω, B Ω⟫_ℂ = 0 := by
    have h2 : ⟪signOp a Ω, B Ω⟫_ℂ = -(sign z * ⟪Ω, B Ω⟫_ℂ) := by
      rw [inner_signOp]
      change ⟪Ω, (signOp a * B) Ω⟫_ℂ = _
      rw [hB]
      change ⟪Ω, -(B (signOp a Ω))⟫_ℂ = _
      rw [hΩ, map_smul, inner_neg_right, inner_smul_right]
    have h3 : star (sign z) = sign z := by simp [sign]
    rw [hΩ, inner_smul_left] at h2
    change star (sign z) * _ = _ at h2
    rw [h3] at h2
    have h4 : (2 * sign z) * ⟪Ω, B Ω⟫_ℂ = 0 := by linear_combination h2
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero two_ne_zero (sign_ne_zero' z))
  have h2 : (B * (O * signOp a)) Ω = sign z • (B * O) Ω := by
    change B (O (signOp a Ω)) = _
    rw [hΩ, map_smul, map_smul]
    rfl
  rw [h1, zero_mul, sub_zero, h2, inner_smul_right, norm_mul, norm_sign, one_mul]

/-- **Exponential decay of the correlations of odd operators with canonical fermions, for every
compact matrix group.** In the setting of
`LGT.YangMills.IsLinkBasis.exists_clustering_evenFermions`, with **(hypothesis)** the gap `Δ` on the
gauge-invariant states, let `B` be a gauge-invariant odd operator on links and vertices with `d = 0`
and `X` an odd operator on the links and vertices `Z` with `d ≥ ℓ ≥ 1`, strings included. Then
`|⟨Ω, B X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ ℓ}`. -/
theorem IsLinkBasis.exists_clustering_oddFermions {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (k : ℕ) {β₀ Δ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      (∀ p, (fermionSites pl p).card ≤ k) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ k) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ},
      (∀ p, ∀ x ∈ fermionSites pl p, ∀ y ∈ fermionSites pl p, d x ≤ d y + 1) →
      ∀ {Y Z : Finset (E ⊕ V)}, (∀ y ∈ Y, d y = 0) → ∀ {ℓ : ℕ}, 1 ≤ ℓ → (∀ z ∈ Z, ℓ ≤ d z) →
      ∀ {B X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        IsOddOperator q μ₀ r Y B → IsPhysicalOperator b bm Λ matter o μ₀ B →
        IsOddOperator q μ₀ r Z X →
        ‖⟪Ω, (B * X) Ω⟫_ℂ‖ ≤ C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * ℓ) := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_fermions_of_net hT hTh bm μ₀ k hβ₀ hΔ
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ q Ω E₀ h hF hk hk' r hΩ d hd Y Z hY ℓ hℓ hZ
    B X hB hBp hX
  obtain ⟨z, hz⟩ := hb.exists_totalParity_eq_smul (μ₀ := μ₀) hT hTh hF r hΔ hΩ
  have hYZ : Disjoint Y Z := Finset.disjoint_left.2 fun x h1 h2 ↦ by
    have h3 := hZ x h2
    have h4 := hY x h1
    omega
  let _ := rankOrder r
  have hrel := isOddOrder_vertexParity (E := E) (κ := κ) q μ₀
  have hBe (S) (hS : Disjoint Y S) (O) (hO : O ∈ (evenNet (E := E) κ q μ₀ r).region S) :
      Commute B O := (IsOddIn.commute_even hB hrel hS hO).1
  have hXe (S) (hS : Disjoint Z S) (O) (hO : O ∈ (evenNet (E := E) κ q μ₀ r).region S) :
      Commute (X * totalParity κ q μ₀) O := (IsOddIn.commute_even hX hrel hS hO).2
  have hBX : Commute B (X * totalParity κ q μ₀) := IsOddIn.commute_mul_parity hB hX hrel hYZ
  have h1 := H h hF hk hk' r hΩ (𝔄 := extendNet (evenNet κ q μ₀ r) hBe hXe hBX)
    ((isSiteNet_evenNet q μ₀ r).extendNet (IsOddIn.apply_eq_zero hB)
      (IsOddIn.mul_apply_eq_zero hX)) (region_le_extendNet (𝔄 := evenNet κ q μ₀ r)) hd hY hℓ hZ
    left_mem_extendNet hBp right_mem_extendNet
  rw [totalParity, inner_odd (IsOddIn.parity_mul hB) hz] at h1
  refine h1.trans ?_
  have h2 : ‖X * signOp (parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity q μ₀))‖ ≤ ‖X‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_signOp_le _))
  gcongr

/-- **Exponential decay of the correlation of a baryon and an antibaryon**, for matrices of
determinant one with an odd number of colours, such as those of `SU(3)`. In the setting of
`LGT.YangMills.IsLinkBasis.exists_clustering_evenFermions`, with **(hypothesis)** the gap `Δ` on the
gauge-invariant states, let `d = 0` at the vertex `x` and `d ≥ ℓ ≥ 1` at the vertex `y`. Then
`|⟨Ω, B†_x B_y Ω⟩| ≤ C e^{-κ₀ ℓ}`, `B†_x = ∏_a ψ†_{x,a}`. -/
theorem IsLinkBasis.exists_baryon_correlation_le {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hdet : ∀ g, (D g).det = 1)
    (hn : Odd (Fintype.card n)) (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (k : ℕ) {β₀ Δ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      (∀ p, (fermionSites pl p).card ≤ k) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ k) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ},
      (∀ p, ∀ x ∈ fermionSites pl p, ∀ y ∈ fermionSites pl p, d x ≤ d y + 1) →
      ∀ {x y : V}, d (.inr x) = 0 → ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ d (.inr y) →
        ‖⟪Ω, baryonPair b bm Λ matter τ r x y Ω⟫_ℂ‖ ≤ C * Real.exp (-κ₀ * ℓ) := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_oddFermions hT hTh bm μ₀ k hβ₀ hΔ
  refine ⟨C * 3, κ₀, by positivity, hκ₀, ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ q Ω E₀ h hF hk hk' r hΩ d hd x y hx ℓ hℓ hy
  obtain ⟨hB, hB1, hBp⟩ := hF.baryonCreationL2_facts (o := o) (μ₀ := μ₀) (Λ := Λ) r hf hl hr hdet
    hn x
  obtain ⟨hX, hX1⟩ := hF.baryonAnnihilationL2_facts (o := o) (μ₀ := μ₀) (Λ := Λ) r hf hn y
  have hY : ∀ s ∈ ({.inr x} : Finset (E ⊕ V)), d s = 0 := by simp [hx]
  have hZ : ∀ s ∈ ({.inr y} : Finset (E ⊕ V)), ℓ ≤ d s := by simp [hy]
  have h1 := H h hF hk hk' r hΩ hd hY hℓ hZ hB hBp hX
  rw [← hF.baryonPair_eq_mul r hf x y] at h1
  exact baryon_bound hC.le (norm_nonneg _) (norm_nonneg _) hB1 hX1
    (by rw [Finset.card_singleton]; norm_num) (Real.exp_pos _).le h1

end YangMills

end LGT

end
