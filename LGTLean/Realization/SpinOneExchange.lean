/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SpinOneBoson

/-!
# The exchange of atoms of spin one in the second order of the tunneling

Atoms of spin one on a finite set `X` of sites tunnel with real rates `t x y α = t y x α`, which
depend on the pair of sites and on the component, and interact on the sites as in
`LGTLean.Realization.SpinOneBoson`. On the states `|σ⟩` with one atom on every site, of components
`σ`, the interaction vanishes, and the effective Hamiltonian of second order is `-P T R T P`: with
the tunneling `T`, the projection `P` onto the sites occupied once, and `R T |σ⟩` a preimage of
`T |σ⟩` under the interaction. The preimage is computed here, and with it the effective
Hamiltonian for all rates: a sum over the ordered pairs of sites of the exchange matrices

`h_{ab,cd} = -t_b t_d ((U₀ + U₂)⁻¹ (δ_{ac} δ_{bd} + δ_{ad} δ_{bc}) +
  (2/3) ((U₀ - 2U₂)⁻¹ - (U₀ + U₂)⁻¹) w_{ab} w_{cd})`,

with the amplitudes `w` of the singlet.

Source: Zohar, Cirac and Reznik, arXiv:1204.6574, lines 126–173. The two energies `U₀ + U₂` and
`U₀ - 2U₂` are assumed to be nonzero.

## Main definitions

* `LGT.SpinOneBoson.tunneling`, `LGT.SpinOneBoson.interaction` — the Hamiltonian of the atoms.
* `LGT.SpinOneBoson.oneAtom`, `LGT.SpinOneBoson.oneAtomProj` — one atom on every site.
* `LGT.SpinOneBoson.virtual` — the preimage `R T |σ⟩`.
* `LGT.SpinOneBoson.exchangeMatrix` — the matrix `h`.

## Main results

* `LGT.SpinOneBoson.interaction_oneAtom`, `LGT.SpinOneBoson.interaction_virtual`,
  `LGT.SpinOneBoson.oneAtomProj_virtual`.
* `LGT.SpinOneBoson.secondOrder_eq` — **the effective Hamiltonian**.
-/

namespace LGT

namespace SpinOneBoson

open Boson

variable {X : Type*} [DecidableEq X]

/-! ### States with at most one atom on every site -/

/-- One atom of component `σ x` on every site `x ∈ A`. -/
noncomputable def filled (A : Finset X) (σ : X → Fin 3) : Fock (X × Fin 3) :=
  Finsupp.single (fun i ↦ if i.1 ∈ A ∧ σ i.1 = i.2 then 1 else 0) 1

theorem emptyAt_filled {A : Finset X} {x : X} (hx : x ∉ A) (σ : X → Fin 3) :
    EmptyAt x (filled A σ) := fun α ↦ by
  rw [filled, an_single]
  simp [hx, Boson.sq_zero]

theorem cr_filled {A : Finset X} {x : X} (hx : x ∉ A) (σ : X → Fin 3) :
    cr (x, σ x) (filled A σ) = filled (insert x A) σ := by
  rw [filled, cr_single, filled]
  have h1 : Boson.sq 1 = 1 := by simp [Boson.sq]
  simp only [hx, false_and, ite_false, zero_add, h1, one_mul]
  congr 1
  funext ⟨y, β⟩
  simp only [Pi.add_apply, e, Pi.single_apply, Prod.mk.injEq, Finset.mem_insert]
  by_cases hy : y = x
  · subst hy
    simp [hx, eq_comm]
  · simp [hy]

theorem filled_congr {A : Finset X} {σ τ : X → Fin 3} (h : ∀ x ∈ A, σ x = τ x) :
    filled A σ = filled A τ := by
  rw [filled, filled]
  congr 1
  funext i
  exact if_congr (and_congr_right fun hi ↦ by rw [h _ hi]) rfl rfl

variable [Fintype X]

/-- **One atom on every site**, with the components `σ`. -/
noncomputable def oneAtom (σ : X → Fin 3) : Fock (X × Fin 3) :=
  filled Finset.univ σ

/-- The other sites. -/
theorem oneAtom_eq {x y : X} (h : x ≠ y) (σ : X → Fin 3) :
    oneAtom σ = cr (x, σ x) (cr (y, σ y) (filled {x, y}ᶜ σ)) := by
  rw [cr_filled (by simp), cr_filled (by simp [h]), oneAtom]
  congr 1
  ext z
  by_cases hx : z = x <;> by_cases hy : z = y <;> simp [hx, hy]

/-- Creating atoms on two empty sites gives a state with one atom on every site. -/
theorem cr_cr_filled {x y : X} (h : x ≠ y) (σ : X → Fin 3) (a b : Fin 3) :
    cr (x, a) (cr (y, b) (filled {x, y}ᶜ σ)) =
      oneAtom (Function.update (Function.update σ x a) y b) := by
  rw [oneAtom_eq h, Function.update_self, Function.update_of_ne h, Function.update_self]
  congr 2
  refine filled_congr fun z hz ↦ ?_
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  rw [Function.update_of_ne hz.2, Function.update_of_ne hz.1]

/-! ### The Hamiltonian -/

/-- **The tunneling** `-Σ_{x,y,α} t_α(x,y) a†_{x,α} a_{y,α}`; for `t_α(x,y) = t_α(y,x)` every
unordered pair of sites contributes the hop and its adjoint. Source: arXiv:1204.6574,
lines 128–137. -/
noncomputable def tunneling (t : X → X → Fin 3 → ℝ) : Module.End ℂ (Fock (X × Fin 3)) :=
  -∑ x, ∑ y, ∑ α, (t x y α : ℂ) • (cr (x, α) * an (y, α))

/-- **The interaction of the atoms**. Source: arXiv:1204.6574, lines 139–141. -/
noncomputable def interaction (U₀ U₂ : ℂ) : Module.End ℂ (Fock (X × Fin 3)) :=
  ∑ x, siteInteraction U₀ U₂ x

omit [Fintype X] in
/-- The interaction on a site with at most one atom. -/
theorem siteInteraction_filled (U₀ U₂ : ℂ) (z : X) (A : Finset X) (σ : X → Fin 3) :
    siteInteraction U₀ U₂ z (filled A σ) = 0 := by
  by_cases hz : z ∈ A
  · rw [← Finset.insert_erase hz, ← cr_filled (Finset.notMem_erase z A),
      siteInteraction_one (emptyAt_filled (Finset.notMem_erase z A) σ)]
  · exact siteInteraction_empty (emptyAt_filled hz σ) U₀ U₂

/-- **The interaction vanishes on the states with one atom on every site.** -/
theorem interaction_oneAtom (U₀ U₂ : ℂ) (σ : X → Fin 3) :
    interaction U₀ U₂ (oneAtom σ) = 0 := by
  rw [interaction, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun z _ ↦ siteInteraction_filled U₀ U₂ z _ σ

/-- Two atoms on the site `x`, none on `y`, and one on every other site. -/
noncomputable def double (x y : X) (σ : X → Fin 3) (α β : Fin 3) : Fock (X × Fin 3) :=
  cr (x, α) (cr (x, β) (filled {x, y}ᶜ σ))

/-- The singlet on the site `x`. -/
noncomputable def singlet (x y : X) (σ : X → Fin 3) : Fock (X × Fin 3) :=
  ∑ γ, ∑ δ, singletAmp γ δ • double x y σ γ δ

theorem interaction_double (U₀ U₂ : ℂ) (x y : X) (σ : X → Fin 3) (α β : Fin 3) :
    interaction U₀ U₂ (double x y σ α β) =
      (U₀ + U₂) • double x y σ α β - (U₂ * singletAmp α β) • singlet x y σ := by
  rw [interaction, LinearMap.sum_apply, Finset.sum_eq_single x, double,
    siteInteraction_two (emptyAt_filled (by simp) σ)]
  · rfl
  · intro z _ hz
    rw [double, siteInteraction_cr_of_ne hz, siteInteraction_cr_of_ne hz, siteInteraction_filled,
      map_zero, map_zero]
  · exact fun h ↦ absurd (Finset.mem_univ x) h

theorem interaction_singlet (U₀ U₂ : ℂ) (x y : X) (σ : X → Fin 3) :
    interaction U₀ U₂ (singlet x y σ) = (U₀ - 2 * U₂) • singlet x y σ := by
  have h : interaction U₀ U₂ (singlet x y σ) =
      (U₀ + U₂) • singlet x y σ -
        (∑ γ, ∑ δ, singletAmp γ δ * (U₂ * singletAmp γ δ)) • singlet x y σ := by
    conv_lhs => rw [singlet]
    simp only [map_sum, map_smul, interaction_double, smul_sub, Finset.sum_sub_distrib,
      smul_smul, Finset.sum_smul]
    congr 1
    simp only [singlet, Finset.smul_sum, smul_smul, mul_comm]
  rw [h]
  simp [Fin.sum_univ_three, singletAmp]
  module

/-- The preimage of two atoms on `x` under the interaction. -/
noncomputable def resolvent (U₀ U₂ : ℂ) (x y : X) (σ : X → Fin 3) (α β : Fin 3) :
    Fock (X × Fin 3) :=
  (U₀ + U₂)⁻¹ • double x y σ α β +
    (((U₀ - 2 * U₂)⁻¹ - (U₀ + U₂)⁻¹) / 3 * singletAmp α β) • singlet x y σ

theorem interaction_resolvent {U₀ U₂ : ℂ} (h2 : U₀ + U₂ ≠ 0) (h0 : U₀ - 2 * U₂ ≠ 0) (x y : X)
    (σ : X → Fin 3) (α β : Fin 3) :
    interaction U₀ U₂ (resolvent U₀ U₂ x y σ α β) = double x y σ α β := by
  rw [resolvent, map_add, map_smul, map_smul, interaction_double, interaction_singlet, smul_sub,
    smul_smul, inv_mul_cancel₀ h2, one_smul, smul_smul, smul_smul, sub_add, ← sub_smul]
  have : (U₀ + U₂)⁻¹ * (U₂ * singletAmp α β) -
      ((U₀ - 2 * U₂)⁻¹ - (U₀ + U₂)⁻¹) / 3 * singletAmp α β * (U₀ - 2 * U₂) = 0 := by
    linear_combination -(singletAmp α β / 3) * inv_mul_cancel₀ h0 +
      singletAmp α β / 3 * inv_mul_cancel₀ h2
  rw [this, zero_smul, sub_zero]

/-- **The virtual state** `R T |σ⟩`, a sum over the hops `y → x`. -/
noncomputable def virtual (t : X → X → Fin 3 → ℝ) (U₀ U₂ : ℂ) (σ : X → Fin 3) :
    Fock (X × Fin 3) :=
  -∑ x, ∑ y, (t x y (σ y) : ℂ) • resolvent U₀ U₂ x y σ (σ y) (σ x)

theorem an_oneAtom (y : X) (α : Fin 3) (σ : X → Fin 3) :
    an (y, α) (oneAtom σ) = if α = σ y then filled {y}ᶜ σ else 0 := by
  have h1 : oneAtom σ = cr (y, σ y) (filled {y}ᶜ σ) := by
    rw [cr_filled (A := {y}ᶜ) (by simp), oneAtom]
    congr 1
    ext z
    by_cases hy : z = y <;> simp [hy]
  have h2 := congrArg (fun T : Module.End ℂ (Fock (X × Fin 3)) ↦ T (filled {y}ᶜ σ))
    (an_mul_cr_sub_cr_mul_an (y, σ y) (y, α))
  have h3 : an (y, α) (filled {y}ᶜ σ) = 0 := emptyAt_filled (by simp) σ α
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h3, map_zero, sub_zero, ← h1] at h2
  rw [h2]
  by_cases h : α = σ y
  · simp [h]
  · simp [h, Ne.symm h]

theorem tunneling_oneAtom {t : X → X → Fin 3 → ℝ} (ht : ∀ x α, t x x α = 0) (σ : X → Fin 3) :
    tunneling t (oneAtom σ) =
      -∑ x, ∑ y, (t x y (σ y) : ℂ) • double x y σ (σ y) (σ x) := by
  rw [tunneling, LinearMap.neg_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, an_oneAtom]
  refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [Finset.sum_eq_single (σ y) (fun α _ h ↦ by rw [ite_eq_right fun h' ↦ absurd h' h, map_zero,
    smul_zero]) fun h ↦ absurd (Finset.mem_univ _) h, ite_eq_left rfl]
  by_cases h : x = y
  · subst h
    rw [ht, Complex.ofReal_zero, zero_smul, zero_smul]
  · rw [double, cr_filled (by simp)]
    congr 4
    ext z
    by_cases hx : z = x <;> by_cases hy : z = y <;> simp [hx, hy, h]

/-- **The virtual state is a preimage of the tunneling under the interaction.** -/
theorem interaction_virtual {t : X → X → Fin 3 → ℝ} (ht : ∀ x α, t x x α = 0) {U₀ U₂ : ℂ}
    (h2 : U₀ + U₂ ≠ 0) (h0 : U₀ - 2 * U₂ ≠ 0) (σ : X → Fin 3) :
    interaction U₀ U₂ (virtual t U₀ U₂ σ) = tunneling t (oneAtom σ) := by
  rw [tunneling_oneAtom ht, virtual]
  simp only [map_neg, map_sum, map_smul, interaction_resolvent h2 h0]

/-! ### The projection -/

/-- The projection onto the states with exactly one atom on every site. -/
noncomputable def oneAtomProj : Module.End ℂ (Fock (X × Fin 3)) :=
  open Classical in diagEnd fun n ↦ if ∀ x, ∑ α, n (x, α) = 1 then 1 else 0

omit [DecidableEq X] in
/-- The state has `m x` atoms on the site `x`. -/
def HasOccupation (m : X → ℤ) (φ : Fock (X × Fin 3)) : Prop :=
  ∀ n, φ n ≠ 0 → ∀ x, ((∑ α, n (x, α) : ℕ) : ℤ) = m x

omit [DecidableEq X] in
theorem HasOccupation.oneAtomProj_eq {φ : Fock (X × Fin 3)} (h : HasOccupation 1 φ) :
    oneAtomProj φ = φ := by
  ext n
  rw [oneAtomProj, diagEnd_apply]
  by_cases hn : φ n = 0
  · rw [hn, mul_zero]
  · rw [ite_eq_left fun x ↦ Int.natCast_inj.mp ((h n hn x).trans Nat.cast_one.symm),
      one_mul]

omit [DecidableEq X] in
theorem HasOccupation.oneAtomProj_eq_zero {m : X → ℤ} {φ : Fock (X × Fin 3)}
    (h : HasOccupation m φ) (hm : m ≠ 1) : oneAtomProj φ = 0 := by
  ext n
  rw [oneAtomProj, diagEnd_apply]
  by_cases hn : φ n = 0
  · rw [hn, mul_zero, Finsupp.zero_apply]
  · rw [ite_eq_right fun h1 ↦ hm (funext fun x ↦ by rw [← h n hn x, h1 x]; rfl), zero_mul,
      Finsupp.zero_apply]

omit [Fintype X] in
theorem HasOccupation.cr {m : X → ℤ} {φ : Fock (X × Fin 3)} (h : HasOccupation m φ)
    (x : X) (α : Fin 3) : HasOccupation (m + Pi.single x 1) (cr (x, α) φ) := by
  intro n hn z
  rw [cr_apply] at hn
  have h0 : n (x, α) ≠ 0 := fun h0 ↦ left_ne_zero_of_mul hn (by rw [h0, Boson.sq_zero])
  have h1 := h _ (right_ne_zero_of_mul hn) z
  rw [Pi.add_apply, ← h1]
  conv_lhs => rw [← sub_e_add_e h0]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
  congr 1
  simp only [e, Pi.single_apply, Prod.mk.injEq]
  by_cases hz : z = x <;> simp [hz]

omit [Fintype X] in
theorem HasOccupation.an {m : X → ℤ} {φ : Fock (X × Fin 3)} (h : HasOccupation m φ)
    (x : X) (α : Fin 3) : HasOccupation (m - Pi.single x 1) (an (x, α) φ) := by
  intro n hn z
  rw [an_apply] at hn
  have h1 := h _ (right_ne_zero_of_mul hn) z
  rw [Pi.sub_apply, ← h1]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
  rw [eq_sub_iff_add_eq]
  congr 1
  simp only [e, Pi.single_apply, Prod.mk.injEq]
  by_cases hz : z = x <;> simp [hz]

omit [Fintype X] in
theorem hasOccupation_filled (A : Finset X) (σ : X → Fin 3) :
    HasOccupation (fun x ↦ if x ∈ A then 1 else 0) (filled A σ) := by
  intro n hn x
  classical
  rw [filled, Finsupp.single_apply] at hn
  split_ifs at hn with h
  · subst h
    by_cases hx : x ∈ A <;> simp [hx]
  · exact absurd rfl hn

theorem hasOccupation_double {x y : X} (h : x ≠ y) (σ : X → Fin 3) (α β : Fin 3) :
    HasOccupation (1 + Pi.single x 1 - Pi.single y 1) (double x y σ α β) := by
  rw [double]
  convert ((hasOccupation_filled {x, y}ᶜ σ).cr x β).cr x α using 1
  funext z
  by_cases hx : z = x
  · subst hx
    simp [h]
  · by_cases hy : z = y <;> simp [hx, hy, h.symm]

theorem oneAtomProj_oneAtom (σ : X → Fin 3) : oneAtomProj (oneAtom σ) = oneAtom σ := by
  refine HasOccupation.oneAtomProj_eq ?_
  rw [oneAtom]
  convert hasOccupation_filled Finset.univ σ using 1
  funext z
  simp

theorem oneAtomProj_double {x y : X} (h : x ≠ y) (σ : X → Fin 3) (α β : Fin 3) :
    oneAtomProj (double x y σ α β) = 0 := by
  refine (hasOccupation_double h σ α β).oneAtomProj_eq_zero fun h1 ↦ ?_
  have := congrFun h1 x
  simp [h] at this

/-- The hops from two atoms on `x` and none on `y` to one atom on every site. -/
theorem oneAtomProj_tunneling_double {t : X → X → Fin 3 → ℝ} (ht : ∀ x α, t x x α = 0) {x y : X}
    (h : x ≠ y) (σ : X → Fin 3) (α β : Fin 3) :
    oneAtomProj (tunneling t (double x y σ α β)) =
      -((t y x α : ℂ) • oneAtom (Function.update (Function.update σ x β) y α) +
        (t y x β : ℂ) • oneAtom (Function.update (Function.update σ x α) y β)) := by
  have h1 : ∀ u v γ, (u, v) ≠ (y, x) →
      (t u v γ : ℂ) • oneAtomProj (cr (u, γ) (an (v, γ) (double x y σ α β))) = 0 := by
    intro u v γ huv
    by_cases huv' : u = v
    · rw [huv', ht, Complex.ofReal_zero, zero_smul]
    · rw [(((hasOccupation_double h σ α β).an v γ).cr u γ).oneAtomProj_eq_zero, smul_zero]
      intro h2
      have h3 := congrFun h2 x
      have h4 := congrFun h2 y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Pi.one_apply, h, h.symm, ite_true,
        ite_false] at h3 h4
      have hv : x = v := by
        by_contra hv
        simp only [hv, ite_false] at h3
        split_ifs at h3 <;> omega
      have hu : y = u := by
        by_contra hu
        simp only [hu, ite_false] at h4
        split_ifs at h4 <;> omega
      exact huv (by rw [hu, hv])
  have h2 : ∀ γ, an (x, γ) (double x y σ α β) =
      (if γ = α then cr (x, β) (filled {x, y}ᶜ σ) else 0) +
        (if γ = β then cr (x, α) (filled {x, y}ᶜ σ) else 0) := by
    intro γ
    have h3 : ∀ δ φ, an (x, γ) (cr (x, δ) φ) =
        (if γ = δ then φ else 0) + cr (x, δ) (an (x, γ) φ) := by
      intro δ φ
      have h4 := congrArg (fun T : Module.End ℂ (Fock (X × Fin 3)) ↦ T φ)
        (an_mul_cr_sub_cr_mul_an (x, δ) (x, γ))
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, Prod.mk.injEq, true_and] at h4
      rw [sub_eq_iff_eq_add] at h4
      rw [h4]
      by_cases h5 : γ = δ
      · simp [h5]
      · simp [h5, Ne.symm h5]
    have h5 : an (x, γ) (filled {x, y}ᶜ σ) = 0 := emptyAt_filled (by simp) σ γ
    rw [double, h3, h3, h5, map_zero, add_zero]
    congr 1
    split_ifs <;> simp
  have h6 : ∀ a b, cr (y, a) (cr (x, b) (filled {x, y}ᶜ σ)) =
      oneAtom (Function.update (Function.update σ x b) y a) := fun a b ↦ by
    rw [← cr_cr_filled h, ← mul_apply_eq_comp, cr_mul_cr, mul_apply_eq_comp]
  rw [tunneling, LinearMap.neg_apply, map_neg]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_sum, map_smul]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · simp only [h2, map_add, smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single α, Finset.sum_eq_single β, ite_eq_left rfl, ite_eq_left rfl, h6, h6,
      oneAtomProj_oneAtom, oneAtomProj_oneAtom]
    all_goals simp +contextual
  · exact fun v _ hv ↦ Finset.sum_eq_zero fun γ _ ↦ h1 _ _ _ fun h' ↦ hv (congrArg Prod.snd h')
  · exact fun h' ↦ absurd (Finset.mem_univ _) h'
  · exact fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun γ _ ↦
      h1 _ _ _ fun h' ↦ hu (congrArg Prod.fst h')
  · exact fun h' ↦ absurd (Finset.mem_univ _) h'

/-! ### The effective Hamiltonian -/

/-- The operator of two sites with the matrix `M`, on the states with one atom on every site. -/
noncomputable def pairAct (x y : X) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (σ : X → Fin 3) : Fock (X × Fin 3) :=
  ∑ a, ∑ b, M (a, b) (σ x, σ y) • oneAtom (Function.update (Function.update σ x a) y b)

/-- **The exchange matrix** of the hops `y → x → y`, with the rates `t` of the components and
the inverse energies `r₂` and `r₀` of two atoms of total spin two and zero. -/
noncomputable def exchangeMatrix (t : Fin 3 → ℝ) (r₂ r₀ : ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  fun a c ↦ -(t a.2 * t c.2) * (r₂ * ((if a = c then 1 else 0) + if a = c.swap then 1 else 0) +
    2 * ((r₀ - r₂) / 3) * singletAmp a.1 a.2 * singletAmp c.1 c.2)

theorem singletAmp_symm (a b : Fin 3) : singletAmp a b = singletAmp b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem oneAtomProj_tunneling_resolvent {t : X → X → Fin 3 → ℝ} (ht : ∀ x α, t x x α = 0)
    (hs : ∀ x y α, t x y α = t y x α) (U₀ U₂ : ℂ) {x y : X} (h : x ≠ y) (σ : X → Fin 3) :
    oneAtomProj (tunneling t ((t x y (σ y) : ℂ) • resolvent U₀ U₂ x y σ (σ y) (σ x))) =
      pairAct x y (exchangeMatrix (t x y) (U₀ + U₂)⁻¹ (U₀ - 2 * U₂)⁻¹) σ := by
  simp only [resolvent, singlet, map_smul, map_add, map_sum, oneAtomProj_tunneling_double ht h,
    hs y x, pairAct, exchangeMatrix]
  generalize (U₀ + U₂)⁻¹ = r₂
  generalize (U₀ - 2 * U₂)⁻¹ = r₀
  generalize σ x = c
  generalize σ y = d
  generalize t x y = s
  simp only [Fin.sum_univ_three]
  fin_cases c <;> fin_cases d <;>
  · simp [singletAmp]
    module

/-- **The effective Hamiltonian of second order**: `-P T R T |σ⟩` is the sum of the exchange
matrices over the ordered pairs of sites. The virtual state `R T |σ⟩` is the one of
`LGT.SpinOneBoson.interaction_virtual`. Source: arXiv:1204.6574, lines 151–173, for all rates. -/
theorem secondOrder_eq {t : X → X → Fin 3 → ℝ} (ht : ∀ x α, t x x α = 0)
    (hs : ∀ x y α, t x y α = t y x α) (U₀ U₂ : ℂ) (σ : X → Fin 3) :
    -oneAtomProj (tunneling t (virtual t U₀ U₂ σ)) =
      ∑ x, ∑ y, if x = y then 0 else
        pairAct x y (exchangeMatrix (t x y) (U₀ + U₂)⁻¹ (U₀ - 2 * U₂)⁻¹) σ := by
  rw [virtual, map_neg, map_neg, neg_neg, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : x = y
  · subst h
    rw [ht, Complex.ofReal_zero, zero_smul, map_zero, map_zero, ite_eq_left rfl]
  · rw [oneAtomProj_tunneling_resolvent ht hs U₀ U₂ h, ite_eq_right h]

/-- The virtual state has no component with one atom on every site. -/
theorem oneAtomProj_virtual {t : X → X → Fin 3 → ℝ} (ht : ∀ x α, t x x α = 0) (U₀ U₂ : ℂ)
    (σ : X → Fin 3) : oneAtomProj (virtual t U₀ U₂ σ) = 0 := by
  rw [virtual, map_neg, map_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases h : x = y
  · subst h
    rw [ht, Complex.ofReal_zero, zero_smul, map_zero]
  · simp only [resolvent, singlet, map_smul, map_add, map_sum, oneAtomProj_double h, smul_zero,
      Finset.sum_const_zero, add_zero]

end SpinOneBoson

end LGT
