/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CutoffSpectrumU1
import LGTLean.Examples.SpinGauge
import LGTLean.Models.FluxMatter.FluxCutoff
import LGTLean.Net.RelativeFormBound

/-!
# The spin-gauge Hamiltonian compared with that of compact QED

The spin-gauge model of Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1867–1898, has on every
link an angular momentum `ℓ ≥ 1`, with `L_z` for the electric field and `L_± / √(ℓ(ℓ+1))` for the
link variable and its adjoint:

  `H_SG = (g²/2) ∑_e L_{z,e}² - (1/2g²) ∑_p (U_p + U_p†)`   (`eq:HSG`).

Here it is the Kogut–Susskind Hamiltonian of the library for the gauge system whose links are
`LGT.SpinGauge.link` (`LGT.SpinGauge.hamiltonian`), so it is gauge invariant at every `ℓ`
(`LGT.SpinGauge.commute_gauge_hamiltonian`). On the flux basis it is the electric energy plus
weighted shifts (`LGT.SpinGauge.hamiltonian_eq`): a plaquette that uses no link twice, with flow
`f`, sends `|l⟩` to `w_ℓ(f, l) |l + f⟩`, where `w_ℓ` is a product over the links of the square roots
of the source (`LGT.SpinGauge.loopWeight`).

The weights satisfy `0 ≤ 1 - w_ℓ(f, l) ≤ (2/(ℓ(ℓ+1))) ∑_{e : f_e ≠ 0} l_e²`, for all fluxes, and the
same with the final fluxes `l + f` in place of `l`. If every link lies in at most `d` plaquettes,
the quadratic forms of `H_SG` and of the Hamiltonian `H` of compact QED therefore differ by at most
`4 d / (g⁴ ℓ(ℓ+1))` times the electric energy, for all states and at every coupling
(`LGT.SpinGauge.abs_re_basisInner_sub_le`). The factor does not depend on the volume. The
consequences for the spectrum are in `LGTLean/Examples/SpinGaugeLimit.lean`.

The operators act on all integer fluxes, with zero matrix elements outside `|l_e| ≤ ℓ`; the states
of the source are those with `|l_e| ≤ ℓ`, which the Hamiltonian preserves
(`LGT.SpinGauge.hamiltonian_mem_supported`).
-/

open ManyBody LGT.AbelianFlux LGT.PureFlux LGT.ZNLimit LGT.StrongCoupling
open scoped TensorProduct

noncomputable section

namespace LGT

namespace PureFlux

variable {𝕜 : Type*} [CommRing 𝕜] {F V E : Type*} [Finite V] [Finite E] {G : Type*} [Group G]
  [DecidableEq V] [DecidableEq E] {c : G →* 𝕜ˣ}

/-- **The gauge system of a pure abelian theory with given links** on the finitely supported
functions of the fluxes. For the untruncated links `LGT.AbelianFlux.gaugeLink` this is
`LGT.PureFlux.system`. -/
def systemOf (Λ : Lattice V E) (ℓ : E → GaugeLink (charRep c) (Module.End 𝕜 (F →₀ 𝕜))) :
    GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End 𝕜 (F →₀ 𝕜))
      (fun _ : V ↦ Module.End 𝕜 (Unit →₀ 𝕜)) (Module.End 𝕜 ((E → F) →₀ 𝕜)) :=
  (GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ Unit →₀ 𝕜) Λ ℓ
    (fun _ ↦ Matter.trivial (charRep c) _)).map ((fluxEquiv 𝕜 F V E).conjAlgEquiv 𝕜).toAlgHom

variable (Λ : Lattice V E) (ℓ : E → GaugeLink (charRep c) (Module.End 𝕜 (F →₀ 𝕜)))

/-- A link operator sending `|l e⟩` to `a |y⟩` sends `|l⟩` to `a |l'⟩`, with `l'` equal to `l`
except for the flux `y` on `e`. -/
theorem systemOf_linkEmb_single (e : E) (K : Module.End 𝕜 (F →₀ 𝕜)) (l : E → F) (y : F) (a : 𝕜)
    (hK : K (Finsupp.single (l e) 1) = Finsupp.single y a) :
    (systemOf Λ ℓ).linkEmb e K (Finsupp.single l 1) =
      Finsupp.single (Function.update l e y) a := by
  change fluxEquiv 𝕜 F V E (GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ Unit →₀ 𝕜)
    Λ ℓ (fun _ ↦ Matter.trivial (charRep c) _) |>.linkEmb e K
      ((fluxEquiv 𝕜 F V E).symm (Finsupp.single l 1))) = _
  rw [fluxEquiv_symm_single, one_smul, GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ ↦ F)
    (XM := fun _ ↦ Unit) _ _ _ e K _ l y a hK, map_smul, fluxEquiv_tensorBasis,
    Finsupp.smul_single_one]

end PureFlux

namespace SpinGauge

/-! ### The weights -/

/-- The matrix element of the link variable (`f = 1`), of its adjoint (`f = -1`) and of the identity
(`f = 0`) at the flux `m`. -/
def stepWeight (ℓ : ℕ) (f m : ℤ) : ℝ :=
  if f = 0 then 1 else if InRange ℓ m then √(1 - (m : ℝ) * (m + f) / ((ℓ : ℝ) * (ℓ + 1))) else 0

theorem wUp_eq (ℓ : ℕ) (m : ℤ) : wUp ℓ m = (stepWeight ℓ 1 m : ℂ) := by
  rw [wUp, stepWeight, ite_eq_right one_ne_zero]
  split_ifs <;> simp [up]

theorem wDown_eq (ℓ : ℕ) (m : ℤ) : wDown ℓ m = (stepWeight ℓ (-1) m : ℂ) := by
  rw [wDown, stepWeight, ite_eq_right (neg_ne_zero.2 one_ne_zero), up]
  split_ifs
  · push_cast
    congr 3
    ring
  · simp

theorem stepWeight_nonneg (ℓ : ℕ) (f m : ℤ) : 0 ≤ stepWeight ℓ f m := by
  rw [stepWeight]
  split_ifs <;> positivity

section Weights

variable {ℓ : ℕ} (hℓ : 0 < ℓ) {f : ℤ} (hf : |f| ≤ 1) (m : ℤ)

include hf in
theorem mul_add_nonneg : 0 ≤ m * (m + f) := by
  rcases Int.abs_le_one_iff.1 hf with rfl | rfl | rfl
  · nlinarith [sq_nonneg m]
  · rcases le_or_gt 0 m with h | h <;> nlinarith
  · rcases le_or_gt 1 m with h | h <;> nlinarith

include hf in
theorem mul_add_le : m * (m + f) ≤ 2 * m ^ 2 := by
  rcases Int.abs_le_one_iff.1 hf with rfl | rfl | rfl
  · nlinarith [sq_nonneg m]
  · rcases le_or_gt 1 m with h | h <;> nlinarith
  · rcases le_or_gt 0 m with h | h <;> nlinarith

include hf in
theorem stepWeight_le_one : stepWeight ℓ f m ≤ 1 := by
  rw [stepWeight]
  split_ifs
  · exact le_rfl
  · refine Real.sqrt_le_one.2 (sub_le_self_iff _ |>.2 ?_)
    have : (0 : ℝ) ≤ m * (m + f) := by exact_mod_cast mul_add_nonneg hf m
    positivity
  · exact zero_le_one

include hℓ hf in
/-- **The weights at small flux are close to one.** -/
theorem one_sub_stepWeight_le :
    1 - stepWeight ℓ f m ≤ 2 / ((ℓ : ℝ) * (ℓ + 1)) * if f = 0 then 0 else (m : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < ℓ * (ℓ + 1) := by positivity
  rw [stepWeight]
  split_ifs with h0 hm
  · simp
  · have h1 : (0 : ℝ) ≤ m * (m + f) := by exact_mod_cast mul_add_nonneg hf m
    have h2 : (m : ℝ) * (m + f) ≤ 2 * m ^ 2 := by exact_mod_cast mul_add_le hf m
    set u := (m : ℝ) * (m + f) / ((ℓ : ℝ) * (ℓ + 1)) with hu
    have h3 : 0 ≤ u := by positivity
    have h4 : 1 - u ≤ √(1 - u) := by
      rcases le_or_gt 0 (1 - u) with h | h
      · exact Real.le_sqrt_of_sq_le (by nlinarith)
      · exact h.le.trans (Real.sqrt_nonneg _)
    have h5 : u ≤ 2 / ((ℓ : ℝ) * (ℓ + 1)) * (m : ℝ) ^ 2 := by
      rw [hu, div_mul_eq_mul_div]
      gcongr
    linarith
  · have h1 : ((ℓ : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have : (ℓ : ℤ) + 1 ≤ |m| := by
        by_contra! h
        exact hm (abs_le.1 (by omega))
      rw [← sq_abs (m : ℝ)]
      have h2 : (ℓ : ℝ) + 1 ≤ |(m : ℝ)| := by exact_mod_cast this
      gcongr
    rw [sub_zero, div_mul_eq_mul_div, le_div_iff₀ hN]
    nlinarith

include hℓ hf in
/-- The matrix elements of the link variable and of its adjoint are the same. -/
theorem stepWeight_neg_add : stepWeight ℓ (-f) (m + f) = stepWeight ℓ f m := by
  have hN : (0 : ℝ) < ℓ * (ℓ + 1) := by positivity
  rw [stepWeight, stepWeight]
  by_cases h0 : f = 0
  · simp [h0]
  rw [ite_eq_right (neg_ne_zero.2 h0), ite_eq_right h0]
  have h1 : 1 - ((m + f : ℤ) : ℝ) * ((m + f : ℤ) + (-f : ℤ)) / ((ℓ : ℝ) * (ℓ + 1)) =
      1 - (m : ℝ) * (m + f) / ((ℓ : ℝ) * (ℓ + 1)) := by
    push_cast; ring
  rw [h1]
  have h2 : ∀ k : ℤ, m * (m + f) = ℓ * (ℓ + 1) → √(1 - (m : ℝ) * (m + f) / ((ℓ : ℝ) * (ℓ + 1))) =
      0 := fun _ h ↦ by
    have h3 : (m : ℝ) * (m + f) = ℓ * (ℓ + 1) := by exact_mod_cast h
    rw [h3, div_self hN.ne', sub_self, Real.sqrt_zero]
  split_ifs with h3 h4 h4
  · rfl
  · refine h2 0 ?_
    unfold InRange at h3 h4
    rcases Int.abs_le_one_iff.1 hf with rfl | rfl | rfl
    · exact absurd rfl h0
    · obtain rfl : m = -(ℓ : ℤ) - 1 := by omega
      ring
    · obtain rfl : m = (ℓ : ℤ) + 1 := by omega
      ring
  · refine (h2 0 ?_).symm
    unfold InRange at h3 h4
    rcases Int.abs_le_one_iff.1 hf with rfl | rfl | rfl
    · exact absurd rfl h0
    · obtain rfl : m = (ℓ : ℤ) := by omega
      ring
    · obtain rfl : m = -(ℓ : ℤ) := by omega
      ring
  · rfl

end Weights

variable {V E P : Type*} [Fintype E] [DecidableEq E]

/-- **The matrix element of a loop with flow `f`** at the fluxes `l`: the product over the links of
the matrix elements of the link variables. -/
def loopWeight (ℓ : ℕ) (f l : E → ℤ) : ℝ :=
  ∏ e, stepWeight ℓ (f e) (l e)

omit [DecidableEq E] in
theorem loopWeight_nonneg (ℓ : ℕ) (f l : E → ℤ) : 0 ≤ loopWeight ℓ f l :=
  Finset.prod_nonneg fun _ _ ↦ stepWeight_nonneg _ _ _

section LoopWeights

variable {ℓ : ℕ} (hℓ : 0 < ℓ) {f : E → ℤ} (hf : ∀ e, |f e| ≤ 1) (l : E → ℤ)

omit [DecidableEq E] in
include hf in
theorem loopWeight_le_one : loopWeight ℓ f l ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ stepWeight_nonneg _ _ _) fun e _ ↦ stepWeight_le_one (hf e) _

omit [DecidableEq E] in
include hℓ hf in
theorem one_sub_loopWeight_le : 1 - loopWeight ℓ f l ≤
    2 / ((ℓ : ℝ) * (ℓ + 1)) * ∑ e with f e ≠ 0, (l e : ℝ) ^ 2 := by
  have h1 : ∀ s : Finset E, 1 - ∏ e ∈ s, stepWeight ℓ (f e) (l e) ≤
      ∑ e ∈ s, (1 - stepWeight ℓ (f e) (l e)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s he ih =>
      rw [Finset.prod_insert he, Finset.sum_insert he]
      have h2 := stepWeight_le_one (ℓ := ℓ) (hf e) (l e)
      have h3 := stepWeight_nonneg ℓ (f e) (l e)
      have h4 : ∏ e ∈ s, stepWeight ℓ (f e) (l e) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ stepWeight_nonneg _ _ _) fun e _ ↦ stepWeight_le_one (hf e) _
      nlinarith
  refine (h1 _).trans ((Finset.sum_le_sum fun e _ ↦ one_sub_stepWeight_le hℓ (hf e) _).trans_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_filter]
  simp only [ne_eq, ite_not]

omit [DecidableEq E] in
include hℓ hf in
theorem loopWeight_neg_add : loopWeight ℓ (-f) (l + f) = loopWeight ℓ f l :=
  Finset.prod_congr rfl fun e _ ↦ stepWeight_neg_add hℓ (hf e) (l e)

omit [DecidableEq E] in
include hℓ hf in
theorem loopWeight_neg_sub : loopWeight ℓ f (l - f) = loopWeight ℓ (-f) l := by
  rw [← loopWeight_neg_add hℓ hf, sub_add_cancel]

end LoopWeights

/-! ### Wilson loops and the Hamiltonian -/

variable [Finite V] [DecidableEq V] (ℓ : ℕ) (Λ : Lattice V E)

/-- **The gauge system of the spin-gauge model**: the links are the spin-gauge links of angular
momentum `ℓ`, there is no matter, and the states are the finitely supported functions of the
fluxes. -/
def system : GaugeSystem Λ (charRep Circle.toUnits) (fun _ : E ↦ Module.End ℂ (ℤ →₀ ℂ))
    (fun _ : V ↦ Module.End ℂ (Unit →₀ ℂ)) (Module.End ℂ ((E → ℤ) →₀ ℂ)) :=
  systemOf Λ fun _ ↦ link Circle.toUnits ℓ

theorem linkEmb_single (e : E) (K : Module.End ℂ (ℤ →₀ ℂ)) (l : E → ℤ) (y : ℤ) (a : ℂ)
    (hK : K (Finsupp.single (l e) 1) = Finsupp.single y a) :
    (system ℓ Λ).linkEmb e K (Finsupp.single l 1) = Finsupp.single (Function.update l e y) a :=
  systemOf_linkEmb_single Λ _ e K l y a hK

/-- **The Wilson line of a path that uses no link twice** shifts the fluxes by its flow, with the
weight `LGT.SpinGauge.loopWeight`. -/
theorem wilsonLine_single : ∀ {x y : V} (p : Λ.Path x y), p.linkList.Nodup → ∀ l : E → ℤ,
    (system ℓ Λ).wilsonLine p () () (Finsupp.single l 1) =
      Finsupp.single (l + p.flow) (loopWeight ℓ p.flow l : ℂ)
  | _, _, .nil x, _, l => by
    rw [GaugeSystem.wilsonLine_nil, Matrix.one_apply_eq, one_apply_eq_self]
    simp [Lattice.Path.flow, loopWeight, stepWeight]
  | _, _, .forward e p, hp, l => by
    rw [Lattice.Path.linkList_forward, List.nodup_cons] at hp
    have h0 : p.flow e = 0 := by
      simpa using (p.flow_ne_zero_iff_of_nodup hp.2 e).not.2 hp.1
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      mul_apply_eq_comp]
    change (system ℓ Λ).U e () () ((system ℓ Λ).wilsonLine p () () _) = _
    rw [wilsonLine_single p hp.2 l, ← mul_one (loopWeight ℓ p.flow l : ℂ), ← smul_eq_mul,
      ← Finsupp.smul_single, map_smul]
    have h1 := linkEmb_single ℓ Λ e (U ℓ) (l + p.flow) (l e + 1) (wUp ℓ (l e)) (by
      rw [U, raiseW_single, mul_one, Pi.add_apply, h0, add_zero])
    have h2 : (system ℓ Λ).U e () () (Finsupp.single (l + p.flow) 1) = _ := h1
    rw [h2, Finsupp.smul_single, smul_eq_mul, wUp_eq, ← Complex.ofReal_mul]
    congr 1
    · funext e'
      by_cases h : e' = e
      · subst h; simp [Lattice.Path.flow, h0]
      · simp [Lattice.Path.flow, h]
    · rw [loopWeight, loopWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
        ← Finset.mul_prod_erase _
          (fun e' ↦ stepWeight ℓ ((Lattice.Path.forward e p).flow e') (l e'))
          (Finset.mem_univ e), h0]
      have h3 : ∏ e' ∈ Finset.univ.erase e, stepWeight ℓ ((Lattice.Path.forward e p).flow e')
          (l e') = ∏ e' ∈ Finset.univ.erase e, stepWeight ℓ (p.flow e') (l e') :=
        Finset.prod_congr rfl fun e' he' ↦ by
          simp [Lattice.Path.flow, Finset.ne_of_mem_erase he']
      rw [h3]
      simp [Lattice.Path.flow, h0, stepWeight, mul_comm]
  | _, _, .backward e p, hp, l => by
    rw [Lattice.Path.linkList_backward, List.nodup_cons] at hp
    have h0 : p.flow e = 0 := by
      simpa using (p.flow_ne_zero_iff_of_nodup hp.2 e).not.2 hp.1
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      mul_apply_eq_comp]
    change (system ℓ Λ).Urev e () () ((system ℓ Λ).wilsonLine p () () _) = _
    rw [wilsonLine_single p hp.2 l, ← mul_one (loopWeight ℓ p.flow l : ℂ), ← smul_eq_mul,
      ← Finsupp.smul_single, map_smul]
    have h1 := linkEmb_single ℓ Λ e (Urev ℓ) (l + p.flow) (l e - 1) (wDown ℓ (l e)) (by
      rw [Urev, lowerW_single, mul_one, Pi.add_apply, h0, add_zero])
    have h2 : (system ℓ Λ).Urev e () () (Finsupp.single (l + p.flow) 1) = _ := h1
    rw [h2, Finsupp.smul_single, smul_eq_mul, wDown_eq, ← Complex.ofReal_mul]
    congr 1
    · funext e'
      by_cases h : e' = e
      · subst h; simp [Lattice.Path.flow, h0, sub_eq_add_neg]
      · simp [Lattice.Path.flow, h]
    · rw [loopWeight, loopWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
        ← Finset.mul_prod_erase _
          (fun e' ↦ stepWeight ℓ ((Lattice.Path.backward e p).flow e') (l e'))
          (Finset.mem_univ e), h0]
      have h3 : ∏ e' ∈ Finset.univ.erase e, stepWeight ℓ ((Lattice.Path.backward e p).flow e')
          (l e') = ∏ e' ∈ Finset.univ.erase e, stepWeight ℓ (p.flow e') (l e') :=
        Finset.prod_congr rfl fun e' he' ↦ by
          simp [Lattice.Path.flow, Finset.ne_of_mem_erase he']
      rw [h3]
      simp [Lattice.Path.flow, h0, stepWeight, mul_comm]

section Hamiltonian

variable [Fintype V] [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ)

/-- The Kogut–Susskind couplings of `eq:HSG`: the electric energy `(g²/2) L_z²` of every link and
the coupling `-1/(2g²)` for both orientations of every plaquette. -/
def couplings : (system ℓ Λ).KogutSusskind (P ⊕ P) Empty where
  electric _ := fluxOperator fun m ↦ ((g ^ 2 / 2 : ℝ) : ℂ) * (m : ℂ) ^ 2
  electric_mem _ := fluxOperator_mem_invariants Circle.toUnits ℓ _
  mass _ := 0
  mass_mem _ := zero_mem _
  plaquette := withReverse Λ plaq
  plaquetteCoupling := Sum.elim (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ))
    fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)
  hop := Empty.elim
  hopCoupling := Empty.elim

/-- **The spin-gauge Hamiltonian** `H_SG = (g²/2) ∑_e L_z² - (1/2g²) ∑_p (U_p + U_p†)`, with
`U = L₊ / √(ℓ(ℓ+1))` on every link. Source: arXiv:1503.02312v2, `eq:HSG` (lines 1895–1898). -/
def hamiltonian : Module.End ℂ ((E → ℤ) →₀ ℂ) :=
  (couplings ℓ Λ plaq g).interaction.hamiltonian

/-- **The spin-gauge Hamiltonian is gauge invariant** at every `ℓ`. -/
theorem commute_gauge_hamiltonian (u : V → Circle) :
    Commute ((system ℓ Λ).gauge u : Module.End ℂ ((E → ℤ) →₀ ℂ)) (hamiltonian ℓ Λ plaq g) :=
  (couplings ℓ Λ plaq g).commute_gauge_hamiltonian u

/-- The two orientations of a plaquette with their coupling. -/
def loopTerm (p : P) : Module.End ℂ ((E → ℤ) →₀ ℂ) :=
  ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) • ((system ℓ Λ).wilsonLoop (plaq p).2 +
    (system ℓ Λ).wilsonLoop (plaq p).2.reverse)

omit [Fintype V] in
theorem linkEmb_fluxOperator (e : E) (f : ℤ → ℂ) :
    (system ℓ Λ).linkEmb e (fluxOperator f) = diagEnd fun l ↦ f (l e) :=
  Finsupp.lhom_ext' fun l ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, diagEnd_single, mul_one]
    rw [linkEmb_single ℓ Λ e _ l (l e) (f (l e))
      (by simp only [fluxOperator, diagEnd_single, mul_one]), Function.update_eq_self]

/-- **The spin-gauge Hamiltonian on the flux basis**: the electric energy plus the plaquettes. -/
theorem hamiltonian_eq : hamiltonian ℓ Λ plaq g =
    diagEnd (fun l ↦ ((∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2 : ℝ) : ℂ)) + ∑ p, loopTerm ℓ Λ plaq g p := by
  simp only [hamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type,
    GaugeSystem.KogutSusskind.term, couplings, map_zero, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Finset.sum_const_zero, zero_add, linkEmb_fluxOperator,
    loopTerm, withReverse, Sum.elim_inl, Sum.elim_inr, smul_add, Finset.sum_add_distrib]
  congr 1
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [LinearMap.sum_apply, diagEnd_single, ← Finsupp.single_finsetSum]
  push_cast
  rw [Finset.sum_mul]

variable {ℓ Λ plaq g}

omit [Fintype V] in
/-- **The Wilson loop of a plaquette and that of its reverse are adjoint.** -/
theorem isAdjointPair_wilsonLoop (hℓ : 0 < ℓ) {x : V} {p : Λ.Path x x} (hp : p.linkList.Nodup) :
    IsAdjointPair (fluxBasis ℤ E) ((system ℓ Λ).wilsonLoop p) ((system ℓ Λ).wilsonLoop p.reverse)
      (fun l ↦ (loopWeight ℓ p.flow l : ℂ)) (fun l ↦ (loopWeight ℓ (-p.flow) l : ℂ))
      (· + p.flow) (· - p.flow) := by
  have hW : ∀ q : Λ.Path x x, q.linkList.Nodup → ∀ l, (system ℓ Λ).wilsonLoop q (fluxBasis ℤ E l) =
      (loopWeight ℓ q.flow l : ℂ) • fluxBasis ℤ E (l + q.flow) := fun q hq l ↦ by
    rw [GaugeSystem.wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
      Matrix.diag_apply, Finsupp.coe_basisSingleOne, Finsupp.smul_single_one]
    exact wilsonLine_single ℓ Λ q hq l
  have hf := p.abs_flow_le_one_of_nodup hp
  refine ⟨hW p hp, fun l ↦ ?_, fun l _ ↦ ⟨add_sub_cancel_right _ _, ?_⟩,
    fun l _ ↦ ⟨sub_add_cancel _ _, ?_⟩⟩
  · rw [hW _ (by rw [Lattice.Path.linkList_reverse]; exact List.nodup_reverse.2 hp),
      Lattice.Path.flow_reverse, sub_eq_add_neg]
  · rw [loopWeight_neg_add hℓ hf]
    exact (Complex.conj_ofReal _).symm
  · rw [loopWeight_neg_sub hℓ hf]
    exact (Complex.conj_ofReal _).symm

variable (hℓ : 0 < ℓ) (hplaq : ∀ p, (plaq p).2.linkList.Nodup)

include hℓ hplaq

/-- **The spin-gauge Hamiltonian is the electric energy plus plaquette terms of norm at most
`1/g²`**, the same bounds as for compact QED. -/
theorem isDiagonalAddTerms_hamiltonian :
    IsDiagonalAddTerms (fluxBasis ℤ E) (hamiltonian ℓ Λ plaq g)
      (fun l ↦ ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2) (loopTerm ℓ Λ plaq g)
      fun _ ↦ 2 * ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ where
  apply_basis l := by
    rw [hamiltonian_eq, LinearMap.add_apply, LinearMap.sum_apply, Finsupp.coe_basisSingleOne,
      diagEnd_single, Finsupp.smul_single, smul_eq_mul]
  nonneg p := by positivity
  bounded p := by
    have h := (isAdjointPair_wilsonLoop hℓ (hplaq p)).isL2Bounded_add_two zero_le_one fun l ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (loopWeight_nonneg _ _ _)]
      exact loopWeight_le_one ((plaq p).2.abs_flow_le_one_of_nodup (hplaq p)) l
    have h2 := h.smul ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)
    exact h2.mono (by linarith)
  symm p x y := by
    have h := (isAdjointPair_wilsonLoop hℓ (hplaq p)).basisInner_add_apply x y
    simp only [loopTerm, LinearMap.smul_apply, map_smulₛₗ, RingHom.id_apply, Complex.conj_ofReal]
    rw [h]

omit [Fintype V] [Fintype P] in
/-- **The difference of a plaquette of the spin-gauge model and of compact QED**, as a form: it is
bounded by the squares of the fluxes on the links of the plaquette. -/
theorem norm_basisInner_loopTerm_sub_le (p : P) (x : (E → ℤ) →₀ ℂ) :
    ‖basisInner (fluxBasis ℤ E) x (loopTerm ℓ Λ plaq g p x) - basisInner (fluxBasis ℤ E) x
        (PureFlux.loopTerm 1 Λ plaq (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) p x)‖ ≤
      (g ^ 2)⁻¹ * ((fluxBasis ℤ E).repr x).sum fun l z ↦
        2 / ((ℓ : ℝ) * (ℓ + 1)) * (∑ e with (plaq p).2.flow e ≠ 0, (l e : ℝ) ^ 2) * ‖z‖ ^ 2 := by
  set f := (plaq p).2.flow with hfdef
  have hf : ∀ e, |f e| ≤ 1 := (plaq p).2.abs_flow_le_one_of_nodup (hplaq p)
  have hf' : ∀ e, |(-f) e| ≤ 1 := fun e ↦ by rw [Pi.neg_apply, abs_neg]; exact hf e
  have hW := isAdjointPair_wilsonLoop hℓ (hplaq p)
  have hq : ∀ l, 1 - loopWeight ℓ (-f) l ≤
      2 / ((ℓ : ℝ) * (ℓ + 1)) * ∑ e with f e ≠ 0, (l e : ℝ) ^ 2 := fun l ↦ by
    simpa using one_sub_loopWeight_le hℓ hf' l
  have hn : ∀ w : ℝ, w ≤ 1 → ‖(w : ℂ) - 1‖ = 1 - w := fun w hw ↦ by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hw)]
  have h1 := norm_basisInner_monomial_le (b := fluxBasis ℤ E)
    (A := (system ℓ Λ).wilsonLoop (plaq p).2 - raise f)
    (a := fun l ↦ (loopWeight ℓ f l : ℂ) - 1) (σ := (· + f)) (fun l ↦ by
      rw [LinearMap.sub_apply, hW.left, sub_smul, one_smul]
      simp [hfdef]) (add_left_injective f).injOn
    (q := fun l ↦ 2 / ((ℓ : ℝ) * (ℓ + 1)) * ∑ e with f e ≠ 0, (l e : ℝ) ^ 2)
    (fun l ↦ by
      rw [hn _ (loopWeight_le_one hf l)]
      exact one_sub_loopWeight_le hℓ hf l)
    (fun l ↦ by
      rw [hn _ (loopWeight_le_one hf l), ← loopWeight_neg_add hℓ hf]
      exact hq (l + f)) x
  have h2 := norm_basisInner_monomial_le (b := fluxBasis ℤ E)
    (A := (system ℓ Λ).wilsonLoop (plaq p).2.reverse - lower f)
    (a := fun l ↦ (loopWeight ℓ (-f) l : ℂ) - 1) (σ := (· - f)) (fun l ↦ by
      rw [LinearMap.sub_apply, hW.right, sub_smul, one_smul]
      simp [hfdef]) (sub_left_injective (b := f)).injOn
    (q := fun l ↦ 2 / ((ℓ : ℝ) * (ℓ + 1)) * ∑ e with f e ≠ 0, (l e : ℝ) ^ 2)
    (fun l ↦ by
      rw [hn _ (loopWeight_le_one hf' l)]
      exact hq l)
    (fun l ↦ by
      rw [hn _ (loopWeight_le_one hf' l), ← loopWeight_neg_sub hℓ hf]
      exact one_sub_loopWeight_le hℓ hf (l - f)) x
  have h3 : loopTerm ℓ Λ plaq g p x -
      PureFlux.loopTerm 1 Λ plaq (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) p x =
      ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
        (((system ℓ Λ).wilsonLoop (plaq p).2 - raise f : Module.End ℂ ((E → ℤ) →₀ ℂ)) x +
          ((system ℓ Λ).wilsonLoop (plaq p).2.reverse - lower f :
            Module.End ℂ ((E → ℤ) →₀ ℂ)) x) := by
    simp only [loopTerm, PureFlux.loopTerm, smul_eq_mul, mul_one, ← hfdef, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, smul_add, smul_sub, Complex.star_def,
      Complex.conj_ofReal]
    abel
  rw [← map_sub, h3, map_smul, map_add, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
    (show 0 ≤ (g ^ 2)⁻¹ / 2 by positivity)
  exact h4.trans (le_of_eq (by ring))

/-- **The spin-gauge Hamiltonian and that of compact QED differ by a small multiple of the electric
energy**, as quadratic forms on all states and at every coupling: if every link lies in at most `d`
plaquettes and no plaquette uses a link twice, then
`|⟨x, H_SG x⟩ - ⟨x, H x⟩| ≤ (4 d / (g⁴ ℓ(ℓ+1))) ⟨x, (g²/2) ∑_e E_e² x⟩`. -/
theorem abs_re_basisInner_sub_le (hg : g ≠ 0) {d : ℕ}
    (hd : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ d)
    (x : (E → ℤ) →₀ ℂ) :
    |(basisInner (fluxBasis ℤ E) x (hamiltonian ℓ Λ plaq g x)).re -
        (basisInner (fluxBasis ℤ E) x (hamiltonianKS Λ plaq g x)).re| ≤
      4 * d / (g ^ 4 * (ℓ * (ℓ + 1))) *
        ((fluxBasis ℤ E).repr x).sum fun l z ↦ (∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2) * ‖z‖ ^ 2 := by
  have hN : (0 : ℝ) < ℓ * (ℓ + 1) := by positivity
  have hD := isDiagonalAddTerms_hamiltonian (g := g) hℓ hplaq
  have hK := isDiagonalAddTerms_hamiltonianKS Λ plaq g
  have h1 : (basisInner (fluxBasis ℤ E) x (hamiltonian ℓ Λ plaq g x)).re -
      (basisInner (fluxBasis ℤ E) x (hamiltonianKS Λ plaq g x)).re =
      (∑ p, (basisInner (fluxBasis ℤ E) x (loopTerm ℓ Λ plaq g p x) -
        basisInner (fluxBasis ℤ E) x
          (PureFlux.loopTerm 1 Λ plaq (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) p x))).re := by
    rw [hD.eq_add, hK.eq_add, ← Complex.sub_re, Finset.sum_sub_distrib]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum]
    congr 1
    ring
  rw [h1]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun p _ ↦ norm_basisInner_loopTerm_sub_le hℓ hplaq p x).trans ?_))
  rw [← Finset.mul_sum, Finsupp.sum]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have h2 : ∑ p, ∑ e with (plaq p).2.flow e ≠ 0, (l e : ℝ) ^ 2 ≤ d * ∑ e, (l e : ℝ) ^ 2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd e) (sq_nonneg _)
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc _ = (g ^ 2)⁻¹ * (2 / ((ℓ : ℝ) * (ℓ + 1))) * ‖(fluxBasis ℤ E).repr x l‖ ^ 2 *
        ∑ p, ∑ e with (plaq p).2.flow e ≠ 0, (l e : ℝ) ^ 2 := by ring
    _ ≤ (g ^ 2)⁻¹ * (2 / ((ℓ : ℝ) * (ℓ + 1))) * ‖(fluxBasis ℤ E).repr x l‖ ^ 2 *
        (d * ∑ e, (l e : ℝ) ^ 2) := by gcongr
    _ = _ := by field_simp; ring

/-! ### Preserved sets of fluxes -/

omit [Fintype E] [DecidableEq E] hℓ hplaq in
/-- An operator preserves the wave functions on a set if it does so on the basis. -/
theorem mem_supported_of_single {T : Module.End ℂ ((E → ℤ) →₀ ℂ)} {S : Set (E → ℤ)}
    (hT : ∀ l ∈ S, T (Finsupp.single l 1) ∈ Finsupp.supported ℂ ℂ S) :
    ∀ x ∈ Finsupp.supported ℂ ℂ S, T x ∈ Finsupp.supported ℂ ℂ S := by
  intro x hx
  rw [← x.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun l hl ↦ ?_
  rw [← mul_one (x l), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  exact Submodule.smul_mem _ _ (hT l (hx hl))

omit [Finite V] hℓ hplaq in
/-- **A set of fluxes preserved by compact QED** is preserved by the shifts of the plaquettes: the
matrix elements of the plaquettes have the same sign and do not cancel. -/
theorem _root_.LGT.StrongCoupling.PreservesFluxes.add_flow_mem {S : Set (E → ℤ)}
    (hS : PreservesFluxes Λ plaq g S) (hg : g ≠ 0) (p : P) {l : E → ℤ} (hl : l ∈ S) :
    l + (plaq p).2.flow ∈ S ∧ l - (plaq p).2.flow ∈ S := by
  have key : ∀ l' : E → ℤ, l' = l + (plaq p).2.flow ∨ l' = l - (plaq p).2.flow → l' ∈ S := by
    intro l' hl'
    by_cases h0 : l' = l
    · rwa [h0]
    refine hS l l' (fun h ↦ ?_) hl
    have hc : 0 < (g ^ 2)⁻¹ / 2 := by positivity
    rw [hamiltonianKS_eq] at h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, diagEnd_single,
      raise_single, lower_single, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    rw [ite_eq_right (Ne.symm h0), mul_zero, zero_add, ← Finset.mul_sum] at h
    have h1 := (mul_eq_zero.1 h).resolve_left (by
      exact_mod_cast (neg_lt_zero.2 hc).ne)
    have h2 : ∑ p, (((if l + (plaq p).2.flow = l' then 1 else 0) +
        if l - (plaq p).2.flow = l' then 1 else 0 : ℕ) : ℂ) = 0 := by
      push_cast
      exact h1
    rw [← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at h2
    have h3 := h2 p (Finset.mem_univ p)
    rcases hl' with rfl | rfl <;> simp at h3
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

omit [Fintype V] [Fintype P] in
/-- A set of fluxes that contains the final fluxes of all nonzero matrix elements is preserved by
the plaquettes. -/
theorem loopTerm_mem_supported {S : Set (E → ℤ)}
    (hS : ∀ p, ∀ l ∈ S, (loopWeight ℓ (plaq p).2.flow l ≠ 0 → l + (plaq p).2.flow ∈ S) ∧
      (loopWeight ℓ (-(plaq p).2.flow) l ≠ 0 → l - (plaq p).2.flow ∈ S)) (p : P) :
    ∀ x ∈ Finsupp.supported ℂ ℂ S, loopTerm ℓ Λ plaq g p x ∈ Finsupp.supported ℂ ℂ S := by
  refine mem_supported_of_single fun l hl ↦ ?_
  have hW := isAdjointPair_wilsonLoop hℓ (hplaq p) (Λ := Λ)
  have h1 := hW.left l
  have h2 := hW.right l
  rw [Finsupp.coe_basisSingleOne] at h1 h2
  have h3 : ∀ (w : ℝ) (l' : E → ℤ), (w ≠ 0 → l' ∈ S) →
      (w : ℂ) • Finsupp.single l' (1 : ℂ) ∈ Finsupp.supported ℂ ℂ S := fun w l' h ↦ by
    by_cases hw : w = 0
    · rw [hw, Complex.ofReal_zero, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℂ _ (h hw))
  rw [loopTerm, LinearMap.smul_apply, LinearMap.add_apply, h1, h2]
  exact Submodule.smul_mem _ _ (add_mem (h3 _ _ (hS p l hl).1) (h3 _ _ (hS p l hl).2))

/-- **The spin-gauge Hamiltonian preserves the fluxes of the source**: a set of fluxes preserved by
compact QED, such as those with given static charges, stays preserved, also with the restriction
`|l_e| ≤ ℓ`. -/
theorem sum_loopTerm_mem_supported_window (hg : g ≠ 0) {S : Set (E → ℤ)}
    (hS : PreservesFluxes Λ plaq g S) :
    ∀ x ∈ Finsupp.supported ℂ ℂ (S ∩ window E ℓ),
      (∑ p, loopTerm ℓ Λ plaq g p) x ∈ Finsupp.supported ℂ ℂ (S ∩ window E ℓ) := by
  intro x hx
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun p _ ↦ loopTerm_mem_supported hℓ hplaq (fun p l hl ↦ ?_) p x hx
  have hf := (plaq p).2.abs_flow_le_one_of_nodup (hplaq p)
  have key : ∀ f : E → ℤ, (∀ e, |f e| ≤ 1) → loopWeight ℓ f l ≠ 0 → l + f ∈ (window E ℓ : Set _) :=
    fun f hf hw ↦ mem_window.2 fun e ↦ by
      have h1 := Finset.prod_ne_zero_iff.1 hw e (Finset.mem_univ e)
      rw [← stepWeight_neg_add hℓ (hf e)] at h1
      rw [stepWeight] at h1
      split_ifs at h1 with h2 h3
      · rw [Pi.add_apply, neg_eq_zero.1 h2, add_zero]
        exact mem_window.1 hl.2 e
      · exact abs_le.2 h3
      · exact absurd rfl h1
  refine ⟨fun hw ↦ ⟨(hS.add_flow_mem hg p hl.1).1, key _ hf hw⟩, fun hw ↦
    ⟨(hS.add_flow_mem hg p hl.1).2, ?_⟩⟩
  rw [sub_eq_add_neg]
  exact key _ (fun e ↦ by rw [Pi.neg_apply, abs_neg]; exact hf e) hw

theorem sum_loopTerm_mem_supported (hg : g ≠ 0) {S : Set (E → ℤ)}
    (hS : PreservesFluxes Λ plaq g S) :
    ∀ x ∈ Finsupp.supported ℂ ℂ S,
      (∑ p, loopTerm ℓ Λ plaq g p) x ∈ Finsupp.supported ℂ ℂ S := by
  intro x hx
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun p _ ↦ loopTerm_mem_supported hℓ hplaq
    (fun p l hl ↦ ⟨fun _ ↦ (hS.add_flow_mem hg p hl).1, fun _ ↦ (hS.add_flow_mem hg p hl).2⟩) p x hx

omit hℓ hplaq in
theorem hamiltonian_mem_of_sum_loopTerm_mem {S : Set (E → ℤ)}
    (hT : ∀ x ∈ Finsupp.supported ℂ ℂ S,
      (∑ p, loopTerm ℓ Λ plaq g p) x ∈ Finsupp.supported ℂ ℂ S) :
    ∀ x ∈ Finsupp.supported ℂ ℂ S, hamiltonian ℓ Λ plaq g x ∈ Finsupp.supported ℂ ℂ S := by
  intro x hx
  rw [hamiltonian_eq, LinearMap.add_apply]
  refine add_mem (mem_supported_of_single (fun l hl ↦ ?_) x hx) (hT x hx)
  rw [diagEnd_single]
  exact Finsupp.single_mem_supported ℂ _ hl

theorem hamiltonian_mem_supported (hg : g ≠ 0) {S : Set (E → ℤ)}
    (hS : PreservesFluxes Λ plaq g S) :
    ∀ x ∈ Finsupp.supported ℂ ℂ (S ∩ window E ℓ),
      hamiltonian ℓ Λ plaq g x ∈ Finsupp.supported ℂ ℂ (S ∩ window E ℓ) :=
  hamiltonian_mem_of_sum_loopTerm_mem (sum_loopTerm_mem_supported_window hℓ hplaq hg hS)

end Hamiltonian

end SpinGauge

end LGT

end
