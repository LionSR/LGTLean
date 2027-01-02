/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SignedIsingGap
import LGTLean.Examples.Z2Square.StaticCharges

/-!
# A gap for every distribution of static charges

`H = κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v` on the `L × L` torus, on the space of all states.
The operators `A_v` and the two 't Hooft loops around the torus commute with `H`. Let `s_v = ±1` be
static charges with `Π_v s_v = 1`, and `w` one of the four classes. In the space of the states with
`A_v = s_v` for all `v` and with the values of the loops given by `w` (`LGT.Z2.chargeClass`) the
lowest level of `H` is simple. **If `κ < l |β|`, `l` the critical value, the gap above it is at
least `c > 0`, with the same `c` for all large tori, all classes and all distributions `s` of the
charges**, also with a positive density of charges, and for every real `J`
(`LGT.Z2.exists_chargeClass_gap`).

*Proof.* For signs `j_e = ±1` on the links let `S_j` be the diagonal operator with the values
`Π_{e : j_e = -1} g_e`. It maps the states without charges, and with loops of the value `1`, to
those with the charges `s_v = Π_{e ∋ v} j_e`, in the class given by the products of `j_e` along the
loops. All charges and classes occur (`LGT.Z2.exists_linkSigns`). `S_j` commutes with the `W_p`, and
`X_e S_j = j_e S_j X_e`. By duality `H` is an Ising model in a transverse field with the signs `j_e`
of the couplings, and its gap is at least that of the ferromagnet
(`LGT.Ising.exists_uniform_signed_gap`).

**Limits.** The gap is that inside one class. That the lowest levels of the four classes are
exponentially close to each other is `LGT.Z2.exists_chargeLevels`, the infinite plane is treated in
`LGT.Z2.exists_chargeStates_plane`, and the energies of different distributions of charges in
`LGT.Z2.exists_chargeEnergy`. Nothing is said about `κ = l |β|`, or about a second field. See
`docs/conjectures/static_charge_sectors.md`.

## Main definitions

* `LGT.Z2.linkCharacter`, `LGT.Z2.signOp` — the character of a configuration `j` and the operator
  `S_j`.
* `LGT.Z2.chargeClass`, `LGT.Z2.signedDualHamiltonian`.

## Main results

* `LGT.Z2.iSup_chargeClass`, `LGT.Z2.exists_linkSigns`,
  `LGT.Z2.hamiltonian_signOp_torusDualityMap`, `LGT.Z2.exists_chargeClass_gap`.
-/

open LGT.GroupElement (sgn)
open Finset ManyBody

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement Ising

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

/-! ### Signs on the links -/

/-- The character `g ↦ Π_{e : j_e = -1} g_e` of the configurations. -/
def linkCharacter (j : 𝒞) : 𝒞 →* ℤˣ where
  toFun g := ∏ e, signPairing (j e) (g e)
  map_one' := prod_eq_one fun e _ ↦ by simp [signPairing]
  map_mul' g g' := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun e _ ↦ signPairing_mul_right _ _ _

theorem linkCharacter_apply (j g : 𝒞) : linkCharacter j g = ∏ e, signPairing (j e) (g e) := rfl

/-- The character `g ↦ Π_{e : j_e = -1} g_e` is multiplicative in `j`. -/
theorem linkCharacter_mul_left (j j' g : 𝒞) :
    linkCharacter (j * j') g = linkCharacter j g * linkCharacter j' g := by
  simp only [linkCharacter_apply, Pi.mul_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  rw [signPairing_comm, signPairing_mul_right, signPairing_comm (g e), signPairing_comm (g e)]

theorem linkCharacter_mulSingle (j : 𝒞) (e : (ZMod L × ZMod L) × Bool) :
    linkCharacter j (Pi.mulSingle e (-1)) = j e := by
  rw [linkCharacter_apply, prod_eq_single e]
  · rw [Pi.mulSingle_eq_same]
    generalize j e = x
    revert x
    unfold signPairing
    decide
  · intro e' _ he
    rw [Pi.mulSingle_eq_of_ne he]
    simp [signPairing]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- **The operator `S_j`**, the product of the signs of the configuration over the links with
`j_e = -1`. -/
def signOp (j : 𝒞) : Module.End ℂ 𝓗 :=
  (configBasis _ _).constr ℂ fun q ↦ ((linkCharacter j q.2 : ℤ) : ℂ) • configBasis _ _ q

theorem signOp_configBasis (j : 𝒞) (q : (ZMod L × ZMod L → Unit) × 𝒞) :
    signOp j (configBasis _ _ q) = ((linkCharacter j q.2 : ℤ) : ℂ) • configBasis _ _ q :=
  (configBasis _ _).constr_basis ℂ _ q

/-- The operator `S_j` is its own inverse. -/
theorem signOp_signOp (j : 𝒞) (φ : 𝓗) : signOp j (signOp j φ) = φ := by
  have h1 : signOp j ∘ₗ signOp j = LinearMap.id := (configBasis _ _).ext fun q ↦ by
    rw [LinearMap.comp_apply, signOp_configBasis, map_smul, signOp_configBasis, smul_smul,
      unitSign_mul_self, one_smul, LinearMap.id_apply]
  exact LinearMap.congr_fun h1 φ

/-- `S_j` and a flip operator commute up to a sign. -/
theorem flipOp_signOp (j c : 𝒞) (φ : 𝓗) :
    flipOp _ _ c (signOp j φ) = ((linkCharacter j c : ℤ) : ℂ) • signOp j (flipOp _ _ c φ) := by
  have h1 : flipOp _ _ c ∘ₗ signOp j =
      ((linkCharacter j c : ℤ) : ℂ) • (signOp j ∘ₗ flipOp _ _ c) :=
    (configBasis _ _).ext fun q ↦ by
      rw [LinearMap.comp_apply, signOp_configBasis, map_smul, flipOp_configBasis,
        LinearMap.smul_apply, LinearMap.comp_apply, flipOp_configBasis, signOp_configBasis,
        smul_smul]
      congr 1
      rw [map_mul]
      push_cast
      rw [mul_comm ((linkCharacter j q.2 : ℤ) : ℂ), ← mul_assoc, unitSign_mul_self,
        one_mul]
  exact LinearMap.congr_fun h1 φ

/-- `X_e S_j = j_e S_j X_e`. -/
theorem linkEmb_flip_signOp (j : 𝒞) (e : (ZMod L × ZMod L) × Bool) (φ : 𝓗) :
    (latticeSystem (squareTorus L)).linkEmb e flip (signOp j φ) =
      ((j e : ℤ) : ℂ) • signOp j ((latticeSystem (squareTorus L)).linkEmb e flip φ) := by
  rw [← flipOp_mulSingle, flipOp_signOp, linkCharacter_mulSingle]

/-- The Wilson loops commute with `S_j`. -/
theorem wilsonLoop_signOp (j : 𝒞) {x : ZMod L × ZMod L} (q : (squareTorus L).Path x x) (φ : 𝓗) :
    (latticeSystem (squareTorus L)).wilsonLoop q (signOp j φ) =
      signOp j ((latticeSystem (squareTorus L)).wilsonLoop q φ) := by
  have h1 : (latticeSystem (squareTorus L)).wilsonLoop q ∘ₗ signOp j =
      signOp j ∘ₗ (latticeSystem (squareTorus L)).wilsonLoop q :=
    (configBasis _ _).ext fun p ↦ by
      obtain ⟨m, g⟩ := p
      obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
      have h2 : (latticeSystem (squareTorus L)).wilsonLoop q (configBasis _ _ (fun _ ↦ (), g)) =
          (((q.holonomy g : ℤˣ) : ℤ) : ℂ) • configBasis _ _ (fun _ ↦ (), g) := by
        rw [tensorBasisBasis_apply]
        exact wilsonLoop_tensorBasis' _ q g
      rw [LinearMap.comp_apply, LinearMap.comp_apply, signOp_configBasis, map_smul, h2, map_smul,
        signOp_configBasis, smul_comm]
  exact LinearMap.congr_fun h1 φ

/-! ### The classes -/

/-- The flips of the links at a vertex. -/
def starConfig (v : ZMod L × ZMod L) : 𝒞 := gaugeAct (Λ := squareTorus L) (Pi.mulSingle v (-1)) 1

/-- The operator `A_v` is the flip of the links with the configuration `starConfig v`. -/
theorem starOperator_eq_flipOp (v : ZMod L × ZMod L) :
    starOperator L v = flipOp _ _ (starConfig v) := (configBasis _ _).ext fun p ↦ by
  obtain ⟨m, g⟩ := p
  obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
  rw [tensorBasisBasis_apply, flipOp_tensorBasis, starOperator]
  have h1 := GroupElement.gauge_tensorBasis (𝕜 := ℂ) (D := sign) (Λ := squareTorus L)
    (Pi.mulSingle v (-1)) (fun _ ↦ ()) g
  rw [gaugeAct_eq_mul, mul_comm] at h1
  exact h1

variable (L) in
/-- **The states with the static charges `s` in the class `w`**: `A_v = s_v` for all `v`, and the
't Hooft loops have the values of the character `w`. -/
def chargeClass (s : ZMod L × ZMod L → ℤˣ) (w : ℤˣ × ℤˣ) : Submodule ℂ 𝓗 :=
  chargeSpace L s ⊓ ⨅ u, LinearMap.ker (tHooftLoop L u - ((sectorSign w u : ℤ) : ℂ) • 1)

/-- A state lies in `chargeClass L s w` if and only if it is an eigenvector of all `A_v` with the
eigenvalues `s_v` and of the 't Hooft loops with the values of the character `w`. -/
theorem mem_chargeClass {s : ZMod L × ZMod L → ℤˣ} {w : ℤˣ × ℤˣ} {φ : 𝓗} :
    φ ∈ chargeClass L s w ↔ (∀ v, starOperator L v φ = ((s v : ℤ) : ℂ) • φ) ∧
      ∀ u, tHooftLoop L u φ = ((sectorSign w u : ℤ) : ℂ) • φ := by
  rw [chargeClass, Submodule.mem_inf, mem_chargeSpace]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, sub_eq_zero]

/-- **The four classes span the states with given charges.** -/
theorem iSup_chargeClass (s : ZMod L × ZMod L → ℤˣ) :
    ⨆ w, chargeClass L s w = chargeSpace L s := by
  refine le_antisymm (iSup_le fun w ↦ inf_le_left) fun φ hφ ↦ ?_
  set P : ℤˣ × ℤˣ → 𝓗 := fun w ↦
    ∑ u, ((sectorSign w u : ℤ) : ℂ) • tHooftLoop L u φ with hP
  have hT : ∀ u u', tHooftLoop L u (tHooftLoop L u' φ) = tHooftLoop L (u * u') φ := fun u u' ↦ by
    rw [tHooftLoop, tHooftLoop, tHooftLoop, windingConfig_mul, map_mul, mul_apply_eq_comp]
  have hmem : ∀ w, P w ∈ chargeClass L s w := fun w ↦ by
    refine mem_chargeClass.2 ⟨fun v ↦ ?_, fun u ↦ ?_⟩
    · simp only [hP, map_sum, map_smul, smul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      have h1 : starOperator L v (tHooftLoop L u φ) = tHooftLoop L u (starOperator L v φ) := by
        rw [starOperator_eq_flipOp, tHooftLoop, ← mul_apply_eq_comp, ← map_mul, mul_comm,
          map_mul, mul_apply_eq_comp]
      rw [h1, mem_chargeSpace.1 hφ v, map_smul, smul_comm]
    · simp only [hP, map_sum, map_smul, smul_sum]
      rw [← Equiv.sum_comp (Equiv.mulLeft u)]
      refine sum_congr rfl fun u' _ ↦ ?_
      have h1 : u * u = 1 := Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)
      rw [hT, Equiv.coe_mulLeft, sectorSign_mul_right, smul_smul, ← mul_assoc, h1, one_mul]
      push_cast
      rfl
  have hsum : φ = (4 : ℂ)⁻¹ • ∑ w, P w := by
    simp only [hP]
    rw [sum_comm]
    simp only [← sum_smul]
    have h1 : ∀ u, ∑ w : ℤˣ × ℤˣ, ((sectorSign w u : ℤ) : ℂ) = if u = 1 then 4 else 0 := fun u ↦ by
      have h2 := sum_sectorSign_mul u 1
      simpa [sectorSign_comm u] using h2
    simp only [h1, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, tHooftLoop]
    rw [show windingConfig (L := L) 1 = 1 from funext fun e ↦ by
      obtain ⟨⟨a, b⟩, d⟩ := e
      cases d <;> simp [windingConfig], map_one, smul_smul]
    norm_num
  rw [hsum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ ↦
    Submodule.mem_iSup_of_mem w (hmem w))

/-- `S_j` changes the charges and the class. -/
theorem signOp_mem_chargeClass {j : 𝒞} {s s' : ZMod L × ZMod L → ℤˣ} {w w' : ℤˣ × ℤˣ}
    (h1 : ∀ v, linkCharacter j (starConfig v) = s v)
    (h2 : ∀ u, linkCharacter j (windingConfig u) = sectorSign w u) {φ : 𝓗}
    (hφ : φ ∈ chargeClass L s' w') : signOp j φ ∈ chargeClass L (s * s') (w * w') := by
  obtain ⟨h3, h4⟩ := mem_chargeClass.1 hφ
  refine mem_chargeClass.2 ⟨fun v ↦ ?_, fun u ↦ ?_⟩
  · rw [starOperator_eq_flipOp, flipOp_signOp, h1, ← starOperator_eq_flipOp, h3, map_smul,
      smul_smul, Pi.mul_apply]
    push_cast
    rfl
  · rw [tHooftLoop, flipOp_signOp, h2, ← tHooftLoop, h4, map_smul, smul_smul,
      sectorSign_comm (w * w'), sectorSign_mul_right, sectorSign_comm u, sectorSign_comm u]
    push_cast
    rfl

/-- The value of the character of `j` at the star of `v` is the product of `j` over the four links
at `v`. -/
theorem linkCharacter_starConfig (j : 𝒞) (v : ZMod L × ZMod L) :
    linkCharacter j (starConfig v) =
      j (v, false) * j (v, true) * (j ((v.1 - 1, v.2), false) * j ((v.1, v.2 - 1), true)) := by
  set k : ZMod L × ZMod L → ℤˣ := Pi.mulSingle v (-1) with hk
  have h1 : ∀ e, starConfig v e = k e.1 * k ((squareTorus L).dst e) := fun e ↦ by
    rw [starConfig, gaugeAct, Pi.one_apply, mul_one, Int.units_inv_eq_self]
  have hone : ∀ x, signPairing x 1 = 1 := by unfold signPairing; decide
  have hneg : ∀ x, signPairing x (-1) = x := by unfold signPairing; decide
  -- one end of the links
  have key : ∀ (f : ZMod L × ZMod L → ℤˣ) (t : ZMod L × ZMod L → ZMod L × ZMod L)
      (u : ZMod L × ZMod L), (∀ x, t x = v ↔ x = u) → ∏ x, signPairing (f x) (k (t x)) = f u :=
    fun f t u h ↦ by
      rw [prod_eq_single u]
      · rw [(h u).2 rfl, hk, Pi.mulSingle_eq_same, hneg]
      · intro x _ hx
        rw [hk, Pi.mulSingle_eq_of_ne fun h' ↦ hx ((h x).1 h'), hone]
      · exact fun h ↦ (h (mem_univ _)).elim
  rw [linkCharacter_apply]
  simp only [h1, signPairing_mul_right, prod_mul_distrib]
  rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type_right, Fintype.prod_bool,
    Fintype.prod_bool]
  rw [key (fun x ↦ j (x, true)) (fun x ↦ x) v fun x ↦ Iff.rfl,
    key (fun x ↦ j (x, false)) (fun x ↦ x) v fun x ↦ Iff.rfl]
  have h2 := key (fun x ↦ j (x, true)) (fun x ↦ (squareTorus L).dst (x, true)) (v.1, v.2 - 1)
    fun x ↦ by
      change (x.1, x.2 + 1) = v ↔ _
      rw [Prod.ext_iff, Prod.ext_iff, eq_sub_iff_add_eq]
  have h3 := key (fun x ↦ j (x, false)) (fun x ↦ (squareTorus L).dst (x, false)) (v.1 - 1, v.2)
    fun x ↦ by
      change (x.1 + 1, x.2) = v ↔ _
      rw [Prod.ext_iff, Prod.ext_iff, eq_sub_iff_add_eq]
  rw [h2, h3, mul_comm (j (v, true)), mul_comm (j ((v.1, v.2 - 1), true))]

/-- The values of the character of `j` at the two loops around the torus, as products of `j` along a
column and a row of links. -/
theorem linkCharacter_windingConfig (j : 𝒞) (u : ℤˣ × ℤˣ) :
    linkCharacter j (windingConfig u) =
      sectorSign (∏ y, j ((0, y), false), ∏ x, j ((x, 0), true)) u := by
  have hone : ∀ x, signPairing x 1 = 1 := by unfold signPairing; decide
  have hprod : ∀ (f : ZMod L → ℤˣ) (a : ℤˣ), signPairing (∏ x, f x) a = ∏ x, signPairing (f x) a :=
    fun f a ↦ map_prod (⟨⟨fun x ↦ signPairing x a, by rw [signPairing_comm, hone]⟩, fun x y ↦ by
      change signPairing (x * y) a = signPairing x a * signPairing y a
      rw [signPairing_comm, signPairing_mul_right, signPairing_comm a, signPairing_comm a]⟩ :
        ℤˣ →* ℤˣ) f univ
  rw [linkCharacter_apply, Fintype.prod_prod_type_right, Fintype.prod_bool, sectorSign, hprod,
    hprod, mul_comm]
  congr 1
  · rw [Fintype.prod_prod_type, prod_eq_single 0]
    · exact prod_congr rfl fun y _ ↦ by simp [windingConfig]
    · intro x _ hx
      exact prod_eq_one fun y _ ↦ by simp [windingConfig, hx, hone]
    · exact fun h ↦ (h (mem_univ _)).elim
  · rw [Fintype.prod_prod_type_right, prod_eq_single 0]
    · exact prod_congr rfl fun y _ ↦ by simp [windingConfig]
    · intro x _ hx
      exact prod_eq_one fun y _ ↦ by simp [windingConfig, hx, hone]
    · exact fun h ↦ (h (mem_univ _)).elim

/-- **All charges with the product one, and all classes, occur.** -/
theorem exists_linkSigns {s : ZMod L × ZMod L → ℤˣ} (hs : ∏ v, s v = 1) (w : ℤˣ × ℤˣ) :
    ∃ j : 𝒞, (∀ v, linkCharacter j (starConfig v) = s v) ∧
      ∀ u, linkCharacter j (windingConfig u) = sectorSign w u := by
  obtain ⟨g₀, hg₀⟩ := exists_plaquetteSign_eq (fun v ↦ s (-v))
    (by rw [← hs]; exact Equiv.prod_comp (Equiv.neg _) s)
  set g : 𝒞 := g₀ * windingConfig (winding g₀ * (w.2, w.1)) with hg
  have h1 : ∀ v, plaquetteSign g v = s (-v) := fun v ↦ by
    rw [hg, plaquetteSign_mul, plaquetteSign_windingConfig, mul_one, hg₀]
  have h2 : winding g = (w.2, w.1) := by
    rw [hg, winding_mul, winding_windingConfig, ← mul_assoc,
      show winding g₀ * winding g₀ = 1 from Prod.ext (Int.units_mul_self _) (Int.units_mul_self _),
      one_mul]
  refine ⟨fun e ↦ g (-e.1, !e.2), fun v ↦ ?_, fun u ↦ ?_⟩
  · have h3 := h1 (-v)
    rw [neg_neg] at h3
    rw [linkCharacter_starConfig, ← h3, plaquetteSign]
    have e1 : -((v.1 - 1, v.2) : ZMod L × ZMod L) = ((-v).1 + 1, (-v).2) :=
      Prod.ext (by change -(v.1 - 1) = -v.1 + 1; ring) rfl
    have e2 : -((v.1, v.2 - 1) : ZMod L × ZMod L) = ((-v).1, (-v).2 + 1) :=
      Prod.ext rfl (by change -(v.2 - 1) = -v.2 + 1; ring)
    simp only [e1, e2, Bool.not_false, Bool.not_true]
    have key : ∀ x₁ x₂ x₃ x₄ : ℤˣ, x₁ * x₂ * (x₃ * x₄) = x₂ * x₃ * x₄ * x₁ := by decide
    exact key _ _ _ _
  · rw [linkCharacter_windingConfig]
    congr 1
    have h3 := congrArg Prod.fst h2
    have h4 := congrArg Prod.snd h2
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ h4
      exact Fintype.prod_equiv (Equiv.neg _) _ _ fun y ↦ by
        change g (-(0, y), !false) = g ((0, -y), true)
        rw [Prod.neg_mk, neg_zero]; rfl
    · refine Eq.trans ?_ h3
      exact Fintype.prod_equiv (Equiv.neg _) _ _ fun x ↦ by
        change g (-(x, 0), !true) = g ((-x, 0), false)
        rw [Prod.neg_mk, neg_zero]; rfl

/-! ### Duality -/

/-- The dual Ising model with the signs `j`. -/
def signedDualHamiltonian (j : 𝒞) (κ b : ℂ) : Module.End ℂ (DualSpace (ZMod L × ZMod L)) :=
  κ • ∑ e, (1 - ((j e : ℤ) : ℂ) • dualBond (squareTorus L) (squareTorusPlaquettes L) e) -
    b • ∑ p, dualZ p

/-- The dual model with signs preserves the states that are allowed by the constraint of the
duality. -/
theorem signedDualHamiltonian_mem (j : 𝒞) (κ b : ℂ) {x : DualSpace (ZMod L × ZMod L)}
    (hx : x ∈ dualConstraint L) : signedDualHamiltonian j κ b x ∈ dualConstraint L := by
  simp only [signedDualHamiltonian, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, one_apply_eq_self]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ ↦
    Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (dualBond_mem_dualConstraint e hx))))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ ↦ dualZ_mem_dualConstraint p hx))

/-- **Duality with static charges.** -/
theorem hamiltonian_signOp_torusDualityMap (j : 𝒞) (κ b : ℂ) (x : DualSpace (ZMod L × ZMod L)) :
    (couplings (L := L) κ b).interaction.hamiltonian (signOp j (torusDualityMap 1 x)) =
      signOp j (torusDualityMap 1 (signedDualHamiltonian j κ b x)) := by
  have h1 := fun e ↦ LinearMap.congr_fun (linkEmb_flip_comp_torusDualityMap (L := L) 1 e) x
  have h2 := fun p ↦ LinearMap.congr_fun (wilsonLoop_comp_torusDualityMap (L := L) 1 p) x
  simp only [LinearMap.comp_apply, twistSign, sectorSign_one_left,
    Units.val_one, Int.cast_one, one_smul] at h1 h2
  rw [hamiltonian_eq]
  simp only [electricHamiltonian, magneticHamiltonian, signedDualHamiltonian, electric_eq,
    map_sub, map_one, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    one_apply_eq_self, map_smul, map_sum]
  congr 2
  · refine sum_congr rfl fun e _ ↦ ?_
    rw [linkEmb_flip_signOp, h1]
  · refine sum_congr rfl fun p _ ↦ ?_
    refine (wilsonLoop_signOp j _ _).trans (congrArg _ (h2 p))

/-- The signs on the links of the dual lattice. -/
def dualSigns (j : 𝒞) (e : (Fin 2 → ZMod L) × Fin 2) : ℤˣ := j (dualLinkEquiv.symm e)

/-- **The dual model with signs in the basis of the couplings.** -/
theorem dualFourier_signedDualHamiltonian (j : 𝒞) (κ b : ℝ) (x : DualSpace (ZMod L × ZMod L)) :
    dualFourier (signedDualHamiltonian j κ b x) =
      -((twistedMatrix (dualSigns j) κ b).map ((↑) : ℝ → ℂ)).mulVec
        (dualFourier x) - ((b * L ^ 2 : ℝ) : ℂ) • dualFourier x := by
  funext U
  rw [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, twistedMatrix_mulVec]
  simp only [signedDualHamiltonian, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    one_apply_eq_self, map_sub, map_smul, map_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    dualFourier_dualZ, dualFourier_dualBond, smul_eq_mul]
  have h1 : ∑ e : (ZMod L × ZMod L) × Bool, (dualFourier x U - ((j e : ℤ) : ℂ) *
      (((sgn (U (dualLink e).1) * sgn (U ((dualLink e).1 + Pi.single (dualLink e).2 1)) : ℝ) :
        ℂ) * dualFourier x U)) = (∑ e : (Fin 2 → ZMod L) × Fin 2,
          (1 - ((sgnR (dualSigns j e) *
            (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1))) : ℝ) : ℂ))) * dualFourier x U := by
    rw [← Equiv.sum_comp dualLinkEquiv, sum_mul]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [dualSigns, Equiv.symm_apply_apply]
    change _ = (1 - ((sgnR (j e) * (sgn (U (dualLink e).1) *
      sgn (U ((dualLink e).1 + Pi.single (dualLink e).2 1))) : ℝ) : ℂ)) * _
    rw [sgnR]
    push_cast
    ring
  have h2 : ∑ p : ZMod L × ZMod L, dualFourier x (flipSpin (vertexEquiv L p) U) =
      ∑ p : Fin 2 → ZMod L, dualFourier x (flipSpin p U) :=
    Equiv.sum_comp (vertexEquiv L) fun p ↦ dualFourier x (flipSpin p U)
  have h3 : ∑ p : Fin 2 → ZMod L, (dualFourier x U - dualFourier x (flipSpin p U)) =
      L ^ 2 * dualFourier x U - ∑ p : Fin 2 → ZMod L, dualFourier x (flipSpin p U) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rfl
  rw [h1, h2, h3, isingPotential]
  push_cast
  ring

/-- **The states without charges in the trivial class are the image of the duality.** -/
theorem exists_dual_of_mem_chargeClass_one {φ : 𝓗} (hφ : φ ∈ chargeClass L 1 1) :
    ∃ x ∈ dualConstraint L, torusDualityMap 1 x = φ := by
  obtain ⟨h1, h2⟩ := mem_chargeClass.1 hφ
  have hphys : φ ∈ (system (L := L)).physical := by
    rw [GaugeSystem.mem_physical_iff]
    let N : Submonoid (ZMod L × ZMod L → ℤˣ) :=
      { carrier := {k | ((system (L := L)).gauge k : Module.End ℂ 𝓗) φ = φ}
        one_mem' := by simp
        mul_mem' := fun {k k'} hk hk' ↦ by
          change ((system (L := L)).gauge (k * k') : Module.End ℂ 𝓗) φ = φ
          rw [map_mul, Units.val_mul, mul_apply_eq_comp, hk', hk] }
    intro k
    refine Submonoid.pi_mem_of_mulSingle_mem (H := N) k fun v ↦ ?_
    rcases Int.units_eq_one_or (k v) with h | h <;> rw [h]
    · rw [Pi.mulSingle_one]; exact N.one_mem
    · have h3 := h1 v
      simp only [Pi.one_apply, Units.val_one, Int.cast_one, one_smul] at h3
      exact h3
  obtain ⟨x, rfl⟩ : φ ∈ LinearMap.range (torusDualityMap (L := L) 1) := by
    rw [range_torusDualityMap]
    refine ⟨⟨hphys, ?_⟩, ?_⟩ <;> rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, h2] <;> simp
  refine ⟨∑ μ, (if ∏ p, μ p = 1 then (dualBasis _).repr x μ else 0) • dualBasis _ μ,
    (mem_dualConstraint_iff _).2 fun μ hμ ↦ ?_, ?_⟩
  · by_contra h
    refine hμ ?_
    rw [Module.Basis.repr_sum_self]
    exact ite_eq_right h
  · conv_rhs => rw [← (dualBasis _).sum_repr x]
    simp only [map_sum, map_smul]
    refine sum_congr rfl fun μ _ ↦ ?_
    by_cases h : ∏ p, μ p = 1
    · rw [ite_eq_left h]
    · rw [torusDualityMap_dualBasis_eq_zero 1 h, smul_zero, smul_zero]

/-- The duality map for the trivial sector has its image in the states without charges in the
trivial class. -/
theorem torusDualityMap_one_mem (x : DualSpace (ZMod L × ZMod L)) :
    torusDualityMap 1 x ∈ chargeClass L 1 1 := by
  refine mem_chargeClass.2 ⟨fun v ↦ ?_, fun u ↦ ?_⟩
  · rw [Pi.one_apply, Units.val_one, Int.cast_one, one_smul]
    exact (GaugeSystem.mem_physical_iff _ _).1 (torusDualityMap_mem_physical 1 x) _
  · exact LinearMap.congr_fun (tHooftLoop_comp_torusDualityMap u 1) x

/-! ### The gap -/

/-- The term with the `A_v` is a number on the states with given charges. -/
theorem toricCodeFieldHamiltonian_of_mem (κ b J : ℂ) {s : ZMod L × ZMod L → ℤˣ} {φ : 𝓗}
    (hφ : φ ∈ chargeSpace L s) : toricCodeFieldHamiltonian L κ b J φ =
      (couplings (L := L) κ b).interaction.hamiltonian φ -
        (J * ∑ v, ((s v : ℤ) : ℂ)) • φ := by
  rw [toricCodeFieldHamiltonian, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    sum_congr rfl fun v _ ↦ mem_chargeSpace.1 hφ v, ← sum_smul, smul_smul]

/-- **The spectrum in one class**: if `b > 0` and for all signs of the couplings the largest
eigenvalue of the dual Ising model is separated by `c > 0` from the others, the lowest energy in the
class is simple and the other ones are at least `c` higher. -/
theorem chargeClass_gap {κ b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hgap : ∀ (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (i₀ : (Fin 2 → ZMod L) → ℤ₂),
      (∀ i, (isHermitian_twistedMatrix J κ b).eigenvalues i ≤
        (isHermitian_twistedMatrix J κ b).eigenvalues i₀) →
      ∀ i, i ≠ i₀ → (isHermitian_twistedMatrix J κ b).eigenvalues i ≤
        (isHermitian_twistedMatrix J κ b).eigenvalues i₀ - c)
    (J : ℝ) {s : ZMod L × ZMod L → ℤˣ} (hs : ∏ v, s v = 1) (w : ℤˣ × ℤˣ) :
    ∃ (E : ℝ) (ψ : 𝓗), ψ ∈ chargeClass L s w ∧ ψ ≠ 0 ∧
      toricCodeFieldHamiltonian L κ b J ψ = (E : ℂ) • ψ ∧
      ∀ φ ∈ chargeClass L s w, φ ≠ 0 → ∀ μ : ℂ, toricCodeFieldHamiltonian L κ b J φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ (x = E ∧ φ ∈ Submodule.span ℂ {ψ} ∨ E + c ≤ x) := by
  obtain ⟨j, hj1, hj2⟩ := exists_linkSigns hs w
  have hM := isHermitian_twistedMatrix (dualSigns j) κ b
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max hM.eigenvalues
  have hlow := hgap (dualSigns j) i₀ hi₀
  set Λ := hM.eigenvalues i₀ with hΛ
  set S : ℝ := J * ∑ v, ((s v : ℤ) : ℝ) with hS
  have hScast : ((J : ℂ) * ∑ v, ((s v : ℤ) : ℂ)) = (S : ℂ) := by rw [hS]; push_cast; rfl
  have hfwd : ∀ φ ∈ chargeClass L 1 1, signOp j φ ∈ chargeClass L s w := fun φ hφ ↦ by
    have h1 := signOp_mem_chargeClass hj1 hj2 hφ
    rwa [mul_one, mul_one] at h1
  have hbwd : ∀ φ ∈ chargeClass L s w, signOp j φ ∈ chargeClass L 1 1 := fun φ hφ ↦ by
    have h1 := signOp_mem_chargeClass hj1 hj2 hφ
    rwa [show s * s = 1 from funext fun v ↦ Int.units_mul_self _,
      show w * w = 1 from Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)] at h1
  -- the lowest state
  set y : DualSpace (ZMod L × ZMod L) :=
    dualFourierEquiv.symm fun U ↦ (hM.eigenfunction i₀ U : ℂ) with hy
  have hyF : dualFourier y = fun U ↦ (hM.eigenfunction i₀ U : ℂ) :=
    dualFourierEquiv.apply_symm_apply _
  have hyc : y ∈ dualConstraint L := mem_dualConstraint_of_even fun U ↦ by
    rw [hyF]
    dsimp only
    rw [(twistedMatrix_top (dualSigns j) κ hb hi₀).2 U]
  have hy0 : y ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hyF
    have h1 := hM.sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h1
    have h2 : ∀ U, hM.eigenfunction i₀ U = 0 := fun U ↦ by
      have h3 := congrFun hyF U
      exact Complex.ofReal_eq_zero.1 h3.symm
    simp [h2] at h1
  have hyH : signedDualHamiltonian j κ b y = ((-Λ - b * L ^ 2 : ℝ) : ℂ) • y := by
    refine dualFourier_injective ?_
    rw [dualFourier_signedDualHamiltonian, map_smul, hyF]
    have h1 : ((twistedMatrix (dualSigns j) κ b).map ((↑) : ℝ → ℂ)).mulVec
        (fun U ↦ (hM.eigenfunction i₀ U : ℂ)) = fun U ↦ (Λ : ℂ) * (hM.eigenfunction i₀ U : ℂ) :=
      funext fun U ↦ by
        have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun (hM.mulVec_eigenfunction i₀) U)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2 ⊢
        push_cast at h2
        simpa using h2
    rw [h1]
    funext U
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  set ψ : 𝓗 := signOp j (torusDualityMap 1 y) with hψ
  have hψmem : ψ ∈ chargeClass L s w := hfwd _ (torusDualityMap_one_mem y)
  have hinj : ∀ x ∈ dualConstraint L, signOp j (torusDualityMap 1 x) = 0 → x = 0 := fun x hx h ↦ by
    refine torusDualityMap_injective 1 hx ?_
    rw [← signOp_signOp j (torusDualityMap 1 x), h, map_zero]
  refine ⟨-Λ - b * L ^ 2 - S, ψ, hψmem, fun h ↦ hy0 (hinj y hyc h), ?_, fun φ hφ hφ0 μ hμ ↦ ?_⟩
  · rw [toricCodeFieldHamiltonian_of_mem _ _ _ (Submodule.mem_inf.1 hψmem).1, hψ,
      hamiltonian_signOp_torusDualityMap, hyH, map_smul, map_smul, hScast, ← sub_smul]
    push_cast
    rfl
  · obtain ⟨x, hx, hxφ⟩ := exists_dual_of_mem_chargeClass_one (hbwd φ hφ)
    have hφx : φ = signOp j (torusDualityMap 1 x) := by rw [hxφ, signOp_signOp]
    have hx0 : x ≠ 0 := fun h ↦ hφ0 (by rw [hφx, h, map_zero, map_zero])
    have hxH : signedDualHamiltonian j κ b x = (μ + S) • x := by
      rw [toricCodeFieldHamiltonian_of_mem _ _ _ (Submodule.mem_inf.1 hφ).1, hScast,
        sub_eq_iff_eq_add, ← add_smul, hφx, hamiltonian_signOp_torusDualityMap] at hμ
      refine sub_eq_zero.1 (hinj _ (Submodule.sub_mem _ (signedDualHamiltonian_mem j _ _ hx)
        (Submodule.smul_mem _ _ hx)) ?_)
      rw [map_sub, map_sub, hμ, map_smul, map_smul, sub_self]
    have hf0 : dualFourier x ≠ 0 := fun h ↦
      hx0 (dualFourier_injective (h.trans (map_zero _).symm))
    have hf : ((twistedMatrix (dualSigns j) κ b).map ((↑) : ℝ → ℂ)).mulVec (dualFourier x) =
        (-(μ + S) - ((b * L ^ 2 : ℝ) : ℂ)) • dualFourier x := by
      have h1 := dualFourier_signedDualHamiltonian j κ b x
      rw [hxH, map_smul] at h1
      rw [sub_smul, neg_smul, h1]
      abel
    obtain ⟨i, hi, h2⟩ := hM.eq_eigenvalue_of_complex hf0 hf
    have hμ' : μ = ((-hM.eigenvalues i - b * L ^ 2 - S : ℝ) : ℂ) := by
      push_cast at hi ⊢
      linear_combination -hi
    refine ⟨_, hμ', ?_⟩
    by_cases hii : i = i₀
    · left
      rw [hii]
      refine ⟨rfl, ?_⟩
      have h3 := (h2 i₀ fun k hk ↦ by
        rw [hi, Complex.ofReal_re, hii]
        linarith [hlow k hk]).2
      have h4 : x = hM.coefficient (dualFourier x) i₀ • y := by
        refine dualFourier_injective ?_
        rw [map_smul, hyF]
        exact h3
      rw [hφx, h4, map_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · right
      linarith [hlow i hii]

/-- **A gap for every distribution of static charges, up to the critical point.** -/
theorem exists_chargeClass_gap : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (J : ℝ)
      (s : ZMod L × ZMod L → ℤˣ), ∏ v, s v = 1 → ∀ w : ℤˣ × ℤˣ,
        ∃ (E : ℝ) (ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
          ψ ∈ chargeClass L s w ∧ ψ ≠ 0 ∧
          toricCodeFieldHamiltonian L a ((2 * |β| : ℝ) : ℂ) J ψ = (E : ℂ) • ψ ∧
          ∀ φ ∈ chargeClass L s w, φ ≠ 0 → ∀ μ : ℂ,
            toricCodeFieldHamiltonian L a ((2 * |β| : ℝ) : ℂ) J φ = μ • φ →
              ∃ x : ℝ, μ = x ∧ (x = E ∧ φ ∈ Submodule.span ℂ {ψ} ∨ E + c ≤ x)) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  obtain ⟨c, L₀, hc, hgap⟩ := exists_uniform_signed_gap ha.le hβ hcrit
  refine ⟨c, hc, L₀, fun L _ hL J s hs w ↦ ?_⟩
  rw [abs_of_neg hβ, mul_neg]
  exact chargeClass_gap (by linarith) hc (hgap L hL) J hs w

end LGT.Z2
