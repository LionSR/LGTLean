/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.StrongCoupling
import LGTLean.Examples.Z2GaugeHiggs

/-!
# The toric-code limit of the `ℤ₂` gauge theory

The pure `ℤ₂` gauge theory on the `L × L` square torus at `κ = 0`: the Hamiltonian is
`-β Σ_p W_p`, diagonal in the group-element basis with eigenvalue `-β` times the sum of the
plaquette holonomies. Its ground space for `β ≠ 0` consists of the states fixed by every
plaquette operator; on the gauge-invariant subspace these are the states with `A_v = B_p = 1`,
the ground space of the toric code. The frustrated plaquettes of a configuration come in pairs
on the torus, so the energies are `-β L² + 4β j`, and flipping one link frustrates exactly two
plaquettes, which gives a gauge-invariant excited state at `-β L² + 4β`.

The ground state obtained by averaging the configuration `g = 1` over the gauge group has
coefficient `Ψ_TC(t) = #{s | ∂s = t}` on the configuration `t` of signs written additively, the
toric-code state `LGT.Z2GaugeHiggs.toricCode` of arXiv:1407.1025, whose projected-entangled-pair
form of bond dimension two is `LGT.Z2GaugeHiggs.gpeps_toricCode`. That is the comparison with
TNLean's toric code made here: TNLean's own toric code (`TNLean/PEPS/Examples/`) is stated for
its tensors, and is not identified with this state.

Sources: Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete, arXiv:1407.1025, file
`gauge_manualbib.tex`, lines 249–283 (`L_e(-1) = R_e(-1) = τ^x`, the toric-code ground state
`Ψ_TC`, lines 263–270, and bond dimension two, line 283); Zohar and Burrello, arXiv:1409.3085v2,
`mag` (lines 387–390) and `discmag` (lines 588–601).

**Scope restriction (torus):** the ground space is described on the torus; its dimension, four,
is `LGT.Z2.finrank_toricCodeGroundSpace` in `LGTLean/Examples/Z2Square/TorusGroundSpace.lean`.
See `docs/paper-gaps/z2_square_scope.tex`.

## Main definitions

* `LGT.Z2.configBasis` — the group-element basis.
* `LGT.Z2.gaugeSum` — the sum of all gauge transformations, which projects onto the
  gauge-invariant subspace up to the order of the gauge group.
* `LGT.Z2.plaquetteSign` — the holonomy of a plaquette in a configuration of signs.

## Main results

* `LGT.Z2.configBasis_repr_gaugeSum_one` — the gauge average of `|1⟩` is the toric-code state.
* `LGT.Z2.toricCodeHamiltonian_configBasis` — `-β Σ_p W_p` in the group-element basis.
* `LGT.Z2.even_card_plaquetteSign` — frustrated plaquettes come in pairs on the torus.
* `LGT.Z2.toricCode_ground_iff` — the ground space is the common fixed space of the plaquettes.
* `LGT.Z2.toricCode_eigenvalue` — the energies are `-β L² + 4β j`.
* `LGT.Z2.toricCode_groundState`, `LGT.Z2.toricCode_firstExcited` — gauge-invariant states at
  `-β L²` and `-β L² + 4β`: the gap is `4β`.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace Z2

/-- An operator diagonal in a basis has `x` as eigenvector of eigenvalue `c` exactly when every
basis vector on which `x` has a nonzero coefficient has diagonal entry `c`. -/
theorem apply_eq_smul_iff_of_diag {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (O : Module.End ℂ M) (d : ι → ℂ) (hO : ∀ i, O (b i) = d i • b i)
    (x : M) (c : ℂ) : O x = c • x ↔ ∀ i, b.repr x i ≠ 0 → d i = c := by
  have hrepr := b.repr_apply_eq_mul_of_apply_eq_smul O d hO x
  constructor
  · intro h i hi
    have := hrepr i
    rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ hi this).symm
  · intro h
    refine b.ext_elem fun i ↦ ?_
    rw [hrepr i, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hi : b.repr x i = 0
    · rw [hi, mul_zero, mul_zero]
    · rw [h i hi]

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

variable (V E) in
/-- The basis of group-element configurations of the pure `ℤ₂` theory. -/
abbrev configBasis : Module.Basis ((V → Unit) × (E → ℤˣ)) ℂ (StateSpace V E) :=
  tensorBasisBasis ℂ (fun _ : V ↦ Unit) (fun _ : E ↦ ℤˣ)

/-- The sum of all gauge transformations, `2^{|V|}` times the projection onto the physical
subspace. -/
def gaugeSum : Module.End ℂ (StateSpace V E) :=
  ∑ k : V → ℤˣ, ((latticeSystem Λ).gauge k : Module.End ℂ (StateSpace V E))

theorem gaugeSum_mem_physical (ψ : StateSpace V E) :
    gaugeSum Λ ψ ∈ (latticeSystem Λ).physical := by
  rw [GaugeSystem.mem_physical_iff]
  intro k
  simp only [gaugeSum, LinearMap.sum_apply, map_sum, ← Module.End.mul_apply, ← Units.val_mul,
    ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun _ ↦ rfl

theorem commute_gaugeSum {H : Module.End ℂ (StateSpace V E)}
    (hH : ∀ k, Commute ((latticeSystem Λ).gauge k : Module.End ℂ (StateSpace V E)) H) :
    Commute (gaugeSum Λ) H :=
  Commute.sum_left _ _ _ fun k _ ↦ hH k

/-- The coefficient of `Σ_k k · |g₀⟩` on `|g⟩` is the number of gauge transformations sending
`g₀` to `g`. -/
theorem configBasis_repr_gaugeSum (g₀ : E → ℤˣ) (p : (V → Unit) × (E → ℤˣ)) :
    (configBasis V E).repr (gaugeSum Λ (tensorBasis ℂ (fun _ : V ↦ ()) g₀)) p =
      #{k : V → ℤˣ | GroupElement.gaugeAct (Λ := Λ) k g₀ = p.2} := by
  simp only [gaugeSum, LinearMap.sum_apply, map_sum, Finset.sum_apply']
  simp_rw [GroupElement.gauge_tensorBasis]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← tensorBasisBasis_apply (𝕜 := ℂ) (XM := fun _ : V ↦ Unit) (XL := fun _ : E ↦ ℤˣ)
    ((fun _ ↦ ()), GroupElement.gaugeAct (Λ := Λ) k g₀), Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases h : GroupElement.gaugeAct (Λ := Λ) k g₀ = p.2
  · simp [h]
  · have h' : ((fun _ ↦ (), GroupElement.gaugeAct (Λ := Λ) k g₀) : (V → Unit) × (E → ℤˣ)) ≠ p :=
      fun h'' ↦ h (congrArg Prod.snd h'')
    simp [h, h']

theorem gaugeSum_tensorBasis_ne_zero (g : E → ℤˣ) :
    gaugeSum Λ (tensorBasis ℂ (fun _ : V ↦ ()) g) ≠ 0 := by
  intro h
  have := configBasis_repr_gaugeSum Λ g (fun _ ↦ (), g)
  rw [h, map_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm, Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  exact this (Finset.mem_univ 1) (GroupElement.gaugeAct_one g)

/-- The identification of `ℤ₂ = {±1}` with `ZMod 2`: `1 ↦ 0`, `-1 ↦ 1`. -/
def unitsEquivZMod : ℤˣ ≃ ZMod 2 where
  toFun u := if u = 1 then 0 else 1
  invFun a := if a = 0 then 1 else -1
  left_inv := by decide
  right_inv := by decide

theorem unitsEquivZMod_mul (a b : ℤˣ) :
    unitsEquivZMod (a * b) = unitsEquivZMod a - unitsEquivZMod b := by
  revert a b
  decide

/-- **The gauge average of the configuration without flux is the toric code state**: its
coefficient on `|g⟩` is `Ψ_TC(t) = #{s | ∂s = t}`, with `t` the configuration `g` written in
`ZMod 2` (`LGT.Z2GaugeHiggs.toricCode`, which is a projected entangled pair state of bond
dimension 2 by `LGT.Z2GaugeHiggs.gpeps_toricCode`). Source: arXiv:1407.1025v2, lines 259–265. -/
theorem configBasis_repr_gaugeSum_one (p : (V → Unit) × (E → ℤˣ)) :
    (configBasis V E).repr (gaugeSum Λ (tensorBasis ℂ (fun _ : V ↦ ()) 1)) p =
      Z2GaugeHiggs.toricCode Λ (fun e ↦ unitsEquivZMod (p.2 e)) := by
  rw [configBasis_repr_gaugeSum, Z2GaugeHiggs.toricCode, Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun k _ ↦ fun v ↦ unitsEquivZMod (k v)) (fun k hk ↦ ?_)
    (fun k _ k' _ h ↦ funext fun v ↦ unitsEquivZMod.injective (congrFun h v)) (fun s hs ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    funext e
    rw [← hk]
    simp [Z2GaugeHiggs.grad_apply, GroupElement.gaugeAct, unitsEquivZMod_mul]
  · refine ⟨fun v ↦ unitsEquivZMod.symm (s v), ?_, funext fun v ↦ by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    funext e
    apply unitsEquivZMod.injective
    have := congrFun hs e
    simp only [Z2GaugeHiggs.grad_apply] at this
    simp only [GroupElement.gaugeAct, Int.units_inv_eq_self, Pi.one_apply, mul_one,
      unitsEquivZMod_mul, Equiv.apply_symm_apply, this]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem sum_sign_eq {ι : Type*} [Fintype ι] (s : ι → ℤˣ) :
    ∑ i, ((s i : ℤ) : ℂ) = Fintype.card ι - 2 * #{i | s i = -1} := by
  have h : ∀ i, ((s i : ℤ) : ℂ) = 1 - 2 * (if s i = -1 then 1 else 0) := fun i ↦ by
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]; norm_num
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- A sum of signs equals the number of terms exactly when every sign is `1`. -/
theorem sum_sign_eq_card_iff {ι : Type*} [Fintype ι] (s : ι → ℤˣ) :
    ∑ i, ((s i : ℤ) : ℂ) = Fintype.card ι ↔ ∀ i, s i = 1 := by
  rw [sum_sign_eq, sub_eq_self, mul_eq_zero, Nat.cast_eq_zero]
  simp only [two_ne_zero, false_or, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies]
  refine forall_congr' fun i ↦ ?_
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

section Torus

variable {L : ℕ} [NeZero L]

/-- The holonomy of the plaquette at `v` in a configuration `g`: the product of the four group
elements around it. -/
def plaquetteSign (g : (ZMod L × ZMod L) × Bool → ℤˣ) (v : ZMod L × ZMod L) : ℤˣ :=
  g (v, false) * g ((v.1 + 1, v.2), true) * g ((v.1, v.2 + 1), false) * g (v, true)

/-- The magnetic Hamiltonian is diagonal in the group-element basis, with eigenvalue the sum of
the plaquette holonomies. Source: arXiv:1409.3085v2, `discmag`, lines 588–601. -/
theorem magneticHamiltonian_tensorBasis (m : ZMod L × ZMod L → Unit)
    (g : (ZMod L × ZMod L) × Bool → ℤˣ) :
    magneticHamiltonian (squareTorus L) (fun v ↦ ⟨v, squarePlaquette v⟩) (tensorBasis ℂ m g) =
      (∑ v, ((plaquetteSign g v : ℤ) : ℂ)) • tensorBasis ℂ m g := by
  simp only [magneticHamiltonian, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun v _ ↦ plaquette_tensorBasis v m g

/-- The Hamiltonian of the toric-code limit `κ = 0` is diagonal in the group-element basis. -/
theorem toricCodeHamiltonian_configBasis (β : ℂ)
    (p : (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ)) :
    (couplings (L := L) 0 β).interaction.hamiltonian (configBasis _ _ p) =
      (-β * ∑ v, ((plaquetteSign p.2 v : ℤ) : ℂ)) • configBasis _ _ p := by
  rw [hamiltonian_eq, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    tensorBasisBasis_apply, magneticHamiltonian_tensorBasis, zero_smul, zero_sub, smul_smul,
    ← neg_smul, neg_mul]

/-- **The product of all plaquette holonomies on the torus is `1`**: every link lies on two
plaquettes. -/
theorem prod_plaquetteSign (g : (ZMod L × ZMod L) × Bool → ℤˣ) : ∏ v, plaquetteSign g v = 1 := by
  simp only [plaquetteSign, Finset.prod_mul_distrib]
  have h1 : ∏ v : ZMod L × ZMod L, g ((v.1 + 1, v.2), true) = ∏ v, g (v, true) :=
    Fintype.prod_equiv (Equiv.addRight ((1, 0) : ZMod L × ZMod L)) _ _ fun v ↦ by
      congr 2; ext <;> simp
  have h2 : ∏ v : ZMod L × ZMod L, g ((v.1, v.2 + 1), false) = ∏ v, g (v, false) :=
    Fintype.prod_equiv (Equiv.addRight ((0, 1) : ZMod L × ZMod L)) _ _ fun v ↦ by
      congr 2; ext <;> simp
  rw [h1, h2]
  have := Int.units_mul_self ((∏ v, g (v, false)) * ∏ v, g (v, true))
  rwa [← mul_assoc] at this

/-- **Frustrated plaquettes come in pairs on the torus.** -/
theorem even_card_plaquetteSign (g : (ZMod L × ZMod L) × Bool → ℤˣ) :
    Even #{v | plaquetteSign g v = -1} := by
  have h : ∏ v, plaquetteSign g v = ∏ v, if plaquetteSign g v = -1 then (-1 : ℤˣ) else 1 :=
    Finset.prod_congr rfl fun v _ ↦ by
      rcases Int.units_eq_one_or (plaquetteSign g v) with h | h <;> simp [h]
  rw [prod_plaquetteSign, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one] at h
  exact (neg_one_pow_eq_one_iff_even (by decide)).mp h.symm

/-- **The ground space of the toric-code limit**: for `β ≠ 0` a state has the energy
`-β L²` of `-β Σ_p W_p` exactly when every plaquette operator fixes it. On the gauge-invariant
subspace these are the ground states of the toric code, `A_v = B_p = 1`. Source:
arXiv:1407.1025v2, lines 263–270 (the toric code ground state). -/
theorem toricCode_ground_iff {β : ℂ} (hβ : β ≠ 0) (ψ : StateSpace (ZMod L × ZMod L)
    ((ZMod L × ZMod L) × Bool)) :
    (couplings (L := L) 0 β).interaction.hamiltonian ψ = (-β * (L ^ 2 : ℕ)) • ψ ↔
      ∀ v, (system (L := L)).wilsonLoop (squarePlaquette v) ψ = ψ := by
  rw [apply_eq_smul_iff_of_diag (configBasis _ _) _ _ (toricCodeHamiltonian_configBasis β)]
  have hW : ∀ v, (system (L := L)).wilsonLoop (squarePlaquette v) ψ = ψ ↔
      ∀ p, (configBasis _ _).repr ψ p ≠ 0 → ((plaquetteSign p.2 v : ℤ) : ℂ) = 1 := fun v ↦ by
    have := apply_eq_smul_iff_of_diag (configBasis _ _)
      ((system (L := L)).wilsonLoop (squarePlaquette v)) _ (fun p ↦ by
        rw [tensorBasisBasis_apply]; exact plaquette_tensorBasis v p.1 p.2) ψ 1
    rwa [one_smul] at this
  simp_rw [hW]
  rw [forall_comm]
  refine forall_congr' fun p ↦ ?_
  rw [← imp_forall_iff]
  refine imp_congr_right fun _ ↦ ?_
  rw [mul_right_inj' (neg_ne_zero.mpr hβ)]
  have hcard : ((L ^ 2 : ℕ) : ℂ) = Fintype.card (ZMod L × ZMod L) := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [hcard, sum_sign_eq_card_iff]
  refine forall_congr' fun v ↦ ?_
  rcases Int.units_eq_one_or (plaquetteSign p.2 v) with h | h <;> simp [h]
  norm_num

/-- **The spectrum of the toric-code limit**: every eigenvalue of `-β Σ_p W_p` on the torus is
`-β L² + 4β j` for a natural number `j`, the number of pairs of frustrated plaquettes. For real
`β > 0` the gap above the ground energy `-β L²` is at least `4β`. -/
theorem toricCode_eigenvalue (β : ℂ) {ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (hψ : ψ ≠ 0) {μ : ℂ} (h : (couplings (L := L) 0 β).interaction.hamiltonian ψ = μ • ψ) :
    ∃ j : ℕ, μ = -β * (L ^ 2 : ℕ) + 4 * β * j := by
  rw [apply_eq_smul_iff_of_diag (configBasis _ _) _ _ (toricCodeHamiltonian_configBasis β)] at h
  obtain ⟨p, hp⟩ : ∃ p, (configBasis _ _).repr ψ p ≠ 0 := by
    by_contra! h0
    exact hψ ((configBasis _ _).ext_elem fun p ↦ by simp [h0 p])
  obtain ⟨j, hj⟩ := even_card_plaquetteSign p.2
  refine ⟨j, ?_⟩
  rw [← h p hp, sum_sign_eq, hj, Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- The configuration with the single link `((0, 0), horizontal)` flipped. -/
def flipOne : (ZMod L × ZMod L) × Bool → ℤˣ :=
  Function.update 1 ((0, 0), false) (-1)

omit [NeZero L] in
theorem plaquetteSign_flipOne (v : ZMod L × ZMod L) :
    plaquetteSign flipOne v = (if v = 0 then -1 else 1) * if v = (0, -1) then -1 else 1 := by
  have h1 : (v.1, v.2 + 1) = ((0, 0) : ZMod L × ZMod L) ↔ v = (0, -1) := by
    simp [Prod.ext_iff, eq_neg_iff_add_eq_zero]
  have h0 : v = ((0, 0) : ZMod L × ZMod L) ↔ v = 0 := Iff.rfl
  simp only [plaquetteSign, flipOne, Function.update_apply, Prod.mk.injEq, and_true,
    Bool.true_eq_false, and_false, ite_false, Pi.one_apply, mul_one, h1, h0]

omit [NeZero L] in
theorem zero_ne_zero_neg_one (hL : 2 ≤ L) : (0 : ZMod L × ZMod L) ≠ (0, -1) := by
  have : Fact (1 < L) := ⟨hL⟩
  simp [Prod.ext_iff]

theorem card_plaquetteSign_flipOne (hL : 2 ≤ L) :
    #{v | plaquetteSign (L := L) flipOne v = -1} = 2 := by
  have hne := zero_ne_zero_neg_one hL
  have : Fact (1 < L) := ⟨hL⟩
  have : ({v | plaquetteSign (L := L) flipOne v = -1} : Finset (ZMod L × ZMod L)) =
      {0, (0, -1)} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, plaquetteSign_flipOne]
    by_cases h0 : v = 0
    · subst h0
      simp [hne]
    · by_cases h1 : v = (0, -1)
      · simp [h1]
      · simp only [h0, h1, ite_false, mul_one, false_or]
        decide
  rw [this, Finset.card_pair hne]

theorem hamiltonian_gaugeSum (κ β : ℂ) (ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool))
    {μ : ℂ} (h : (couplings (L := L) κ β).interaction.hamiltonian ψ = μ • ψ) :
    (couplings (L := L) κ β).interaction.hamiltonian (gaugeSum (squareTorus L) ψ) =
      μ • gaugeSum (squareTorus L) ψ := by
  rw [← Module.End.mul_apply, ← (commute_gaugeSum (squareTorus L)
    fun k ↦ (couplings (L := L) κ β).commute_gauge_hamiltonian k).eq, Module.End.mul_apply, h,
    map_smul]

/-- **The toric-code ground state**: the gauge average `Ψ_TC = Σ_k k · |1⟩` of the configuration
without flux is a nonzero gauge-invariant state of energy `-β L²`, the ground energy, and its
coefficients are those of the toric code state `LGT.Z2GaugeHiggs.toricCode`. Source:
arXiv:1407.1025v2, lines 259–265. -/
theorem toricCode_groundState (β : ℂ) :
    gaugeSum (squareTorus L) (tensorBasis ℂ (fun _ ↦ ()) 1) ∈ (system (L := L)).physical ∧
      gaugeSum (squareTorus L) (tensorBasis ℂ (fun _ ↦ ()) 1) ≠ 0 ∧
      (couplings (L := L) 0 β).interaction.hamiltonian
          (gaugeSum (squareTorus L) (tensorBasis ℂ (fun _ ↦ ()) 1)) =
        (-β * (L ^ 2 : ℕ)) • gaugeSum (squareTorus L) (tensorBasis ℂ (fun _ ↦ ()) 1) := by
  refine ⟨gaugeSum_mem_physical _ _, gaugeSum_tensorBasis_ne_zero _ _,
    hamiltonian_gaugeSum 0 β _ ?_⟩
  have h := toricCodeHamiltonian_configBasis (L := L) β (fun _ ↦ (), 1)
  rw [tensorBasisBasis_apply] at h
  rw [h, sum_sign_eq]
  have h1 : ∀ v, plaquetteSign (1 : (ZMod L × ZMod L) × Bool → ℤˣ) v = 1 := fun v ↦ by
    simp [plaquetteSign]
  simp [h1, Fintype.card_prod, ZMod.card, sq]

/-- **The first excited level of the toric-code limit is attained by a gauge-invariant state**:
for `L ≥ 2` the gauge average of the configuration with one flipped link, which frustrates the
two plaquettes containing that link, has energy `-β L² + 4β`. With `LGT.Z2.toricCode_eigenvalue`
the gap above the ground energy is exactly `4β`. -/
theorem toricCode_firstExcited (hL : 2 ≤ L) (β : ℂ) :
    gaugeSum (squareTorus L) (tensorBasis ℂ (fun _ ↦ ()) flipOne) ∈ (system (L := L)).physical ∧
      gaugeSum (squareTorus L) (tensorBasis ℂ (fun _ ↦ ()) flipOne) ≠ 0 ∧
      (couplings (L := L) 0 β).interaction.hamiltonian
          (gaugeSum (squareTorus L) (tensorBasis ℂ (fun _ ↦ ()) flipOne)) =
        (-β * (L ^ 2 : ℕ) + 4 * β) •
          gaugeSum (squareTorus L) (tensorBasis ℂ (fun _ ↦ ()) flipOne) := by
  refine ⟨gaugeSum_mem_physical _ _, gaugeSum_tensorBasis_ne_zero _ _,
    hamiltonian_gaugeSum 0 β _ ?_⟩
  have h := toricCodeHamiltonian_configBasis (L := L) β (fun _ ↦ (), flipOne)
  rw [tensorBasisBasis_apply] at h
  rw [h, sum_sign_eq, card_plaquetteSign_flipOne hL, Fintype.card_prod, ZMod.card]
  congr 1
  push_cast
  ring

end Torus

end Z2

end LGT

end
