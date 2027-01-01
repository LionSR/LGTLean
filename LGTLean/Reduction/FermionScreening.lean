/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Contraction
import LGTLean.Net.MatrixElements
import LGTLean.Reduction.ClusterInvariance
import LGTLean.Reduction.BlockOperators
import LGTLean.Reduction.Digital.DressedHop
import LGTLean.Reduction.DressedEnergy
import LGTLean.Reduction.FermionAverage

/-!
# The energy of a lattice gauge theory after the creation or annihilation of a fermion

Let `H = H₀ + Σ_v m_v n_v + Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)` be the Hamiltonian of a gauge
theory with fermions of `N` colours on a finite lattice, where `H₀` commutes with the fermion
operators, as the electric and the magnetic terms do. Let `x` be a vertex and `Ψ` **any** state. The
mean energy of the `2 N` states `ψ†_{x,a} Ψ`, `ψ_{x,a} Ψ` exceeds that of `Ψ` by at most

`|m_x| + Σ_{e at x} |t_e|`

(`LGT.GaugeSystem.sum_energy_le`): the electric and the magnetic energies are the same, for every
coupling, and so are the terms of the fermions away from `x`. More precisely, for the sum over the
modes of `LGTLean/Reduction/FermionAverage.lean`,

`Σ_a (ψ_{x,a} H ψ†_{x,a} + ψ†_{x,a} H ψ_{x,a}) =
  N H + m_x Σ_a (ψ_{x,a} ψ†_{x,a} - ψ†_{x,a} ψ_{x,a}) - Σ_{e at x} (t_e ψ† U_e ψ + h.c.)`

(`LGT.GaugeSystem.carSum_fermionHamiltonian`). A hopping term is bounded by `N |t_e|`
(`LGT.GaugeSystem.abs_re_basisInner_hopTerm_le`), if the link variables are unitary and their
entries commute.

The states `ψ†_{x,a} Ψ`, `ψ_{x,a} Ψ` carry other static charges at `x` than `Ψ`. The static charges
are therefore screened by the fermions (`LGTLean/Reduction/ExternalCharge.lean`,
`LGTLean/Models/SU2Lattice/Screening.lean`). The statements are the library's own.

## Main definitions

* `LGT.screeningCost` — the energy `|m_x| + Σ_{e at x} |t_e|`.
* `LGT.GaugeSystem.hopTerm` — the term `t_e ψ† U_e ψ + h.c.` of a link.
* `LGT.GaugeSystem.fermionHamiltonian` — the Hamiltonian.

## Main results

* `LGT.GaugeSystem.carSum_fermionHamiltonian` — the sum over the modes of a vertex.
* `LGT.GaugeSystem.sum_energy_le` — **the energy after the creation or annihilation of a fermion**.
* `LGT.GaugeSystem.groundEnergyOn_le_add` — the least energies of two sectors that differ by a
  fermion.
-/

open Finset Matrix ManyBody

noncomputable section

namespace LGT

open FluxTail

/-! ### Selection rules -/

section Elements

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}
  {A Q : Module.End ℂ M}

/-- **A selection rule**: an operator that commutes with a diagonal operator up to a factor `c`
multiplies the eigenvalue by `c`. -/
theorem elementsIn_of_diagonal {q : X → ℂ} (hQ : ∀ x, Q (b x) = q x • b x) {c : ℂ}
    (h : Q * A = c • (A * Q)) : ElementsIn b (fun x x' ↦ q x = c * q x') A := fun x x' hx ↦ by
  have h1 := congrArg (fun y ↦ b.repr y x) (LinearMap.congr_fun h (b x'))
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, hQ, map_smul, Finsupp.smul_apply,
    smul_eq_mul, repr_of_diagonal hQ] at h1
  rw [← mul_assoc] at h1
  exact mul_right_cancel₀ hx h1

/-- The coordinates of the image of a vector, from the matrix elements of the operator. -/
theorem _root_.ManyBody.ElementsIn.mem_of_repr_ne_zero {r : X → X → Prop} (hA : ElementsIn b r A)
    {T T' : Set X} (hT : ∀ x x', r x x' → x' ∈ T → x ∈ T') {Ψ : M}
    (hΨ : ∀ x, b.repr Ψ x ≠ 0 → x ∈ T) {x : X} (hx : b.repr (A Ψ) x ≠ 0) : x ∈ T' := by
  rw [repr_apply_eq_sum, Finsupp.sum] at hx
  obtain ⟨x', -, h⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact hT x x' (hA x x' (right_ne_zero_of_mul h)) (hΨ x' (left_ne_zero_of_mul h))

end Elements

/-- **The cost of a fermion at a vertex** `|m_x| + Σ_{e at x} |t_e|`: the absolute value of the mass
at `x` and those of the hopping amplitudes of the links with an end at `x`. -/
def screeningCost {V E : Type*} [Fintype E] [DecidableEq V] (Λ : Lattice V E) (m : V → ℝ)
    (t : E → ℂ) (x : V) : ℝ :=
  |m x| + ∑ e with Λ.src e = x ∨ Λ.dst e = x, ‖t e‖

theorem screeningCost_nonneg {V E : Type*} [Fintype E] [DecidableEq V] (Λ : Lattice V E)
    (m : V → ℝ) (t : E → ℂ) (x : V) : 0 ≤ screeningCost Λ m t x := by
  rw [screeningCost]
  positivity

namespace GaugeSystem

/-! ### The fermion operators of one vertex -/

section Algebra

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  {τ : ∀ v, AM v} [LinearOrder V] [Fintype V]
  (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)

include hJ hc

/-- The fermion operators of a vertex satisfy the canonical anticommutation relations. -/
theorem isCARFamily (x : V) : IsCARFamily (S.jwAnnihilation τ x) (S.jwCreation τ x) where
  c_c := S.jwAnnihilation_anticomm hJ hc x x
  d_d := S.jwCreation_anticomm hJ hc x x
  c_d a b := by simpa using S.jwAnnihilation_jwCreation hJ hc x x a b

theorem jwAnnihilation_mul_jwCreation_of_ne {x y : V} (hxy : x ≠ y) (a b : n) :
    S.jwAnnihilation τ x a * S.jwCreation τ y b = -(S.jwCreation τ y b * S.jwAnnihilation τ x a) :=
  eq_neg_of_add_eq_zero_left (by simp [S.jwAnnihilation_jwCreation hJ hc, hxy])

theorem jwCreation_mul_jwAnnihilation_of_ne {x y : V} (hxy : x ≠ y) (a b : n) :
    S.jwCreation τ x a * S.jwAnnihilation τ y b = -(S.jwAnnihilation τ y b * S.jwCreation τ x a) :=
  by rw [S.jwAnnihilation_mul_jwCreation_of_ne hJ hc hxy.symm, neg_neg]

theorem jwAnnihilation_mul_comm (x y : V) (a b : n) :
    S.jwAnnihilation τ x a * S.jwAnnihilation τ y b =
      -(S.jwAnnihilation τ y b * S.jwAnnihilation τ x a) :=
  eq_neg_of_add_eq_zero_left (S.jwAnnihilation_anticomm hJ hc x y a b)

theorem jwCreation_mul_comm (x y : V) (a b : n) :
    S.jwCreation τ x a * S.jwCreation τ y b = -(S.jwCreation τ y b * S.jwCreation τ x a) :=
  eq_neg_of_add_eq_zero_left (S.jwCreation_anticomm hJ hc x y a b)

omit hJ hc [DecidableEq n] in
private theorem mulVec_mul {W : Matrix n n 𝒜} {f : n → 𝒜} {z : 𝒜} (hW : ∀ a b, Commute (W a b) z)
    (hf : ∀ a, f a * z = -(z * f a)) (a : n) : (W *ᵥ f) a * z = -(z * (W *ᵥ f) a) := by
  rw [mulVec, dotProduct, sum_mul, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, hf, mul_neg, ← mul_assoc, (hW a b).eq, mul_assoc]

omit hJ hc [DecidableEq n] in
private theorem vecMul_mul {W : Matrix n n 𝒜} {f : n → 𝒜} {z : 𝒜} (hW : ∀ a b, Commute (W a b) z)
    (hf : ∀ a, f a * z = -(z * f a)) (a : n) : (f ᵥ* W) a * z = -(z * (f ᵥ* W) a) := by
  rw [vecMul, dotProduct, sum_mul, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, (hW b a).eq, ← mul_assoc, hf, neg_mul, mul_assoc]

/-- The sum over the modes at the first end of a path for the hopping term along it. -/
theorem carSum_fermionHopping_left {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    carSum (S.jwAnnihilation τ x) (S.jwCreation τ x) (S.fermionHopping τ p) +
      S.fermionHopping τ p = Fintype.card n • S.fermionHopping τ p :=
  carSum_dotProduct_add (S.isCARFamily hJ hc x)
    (fun a b ↦ mulVec_mul (fun i j ↦ S.commute_wilsonLine_jwAnnihilation τ p i j x b)
      (fun c ↦ S.jwAnnihilation_mul_comm hJ hc y x c b) a)
    fun a b ↦ mulVec_mul (fun i j ↦ S.commute_wilsonLine_jwCreation τ p i j x b)
      (fun c ↦ S.jwAnnihilation_mul_jwCreation_of_ne hJ hc hxy.symm c b) a

/-- The sum over the modes at the second end of a path for the hopping term along it. -/
theorem carSum_fermionHopping_right {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    carSum (S.jwAnnihilation τ y) (S.jwCreation τ y) (S.fermionHopping τ p) +
      S.fermionHopping τ p = Fintype.card n • S.fermionHopping τ p := by
  rw [fermionHopping, dotProduct_mulVec]
  exact carSum_dotProduct_add' (S.isCARFamily hJ hc y)
    (fun a b ↦ vecMul_mul (fun i j ↦ S.commute_wilsonLine_jwAnnihilation τ p i j y b)
      (fun c ↦ S.jwCreation_mul_jwAnnihilation_of_ne hJ hc hxy c b) a)
    fun a b ↦ vecMul_mul (fun i j ↦ S.commute_wilsonLine_jwCreation τ p i j y b)
      (fun c ↦ S.jwCreation_mul_comm hJ hc x y c b) a

omit hJ hc [DecidableEq n] in
private theorem commute_dotProduct {f g : n → 𝒜} {z : 𝒜} (hf : ∀ a, f a * z = -(z * f a))
    (hg : ∀ a, g a * z = -(z * g a)) : Commute (f ⬝ᵥ g) z :=
  Commute.sum_left _ _ _ fun a _ ↦ by
    rw [commute_iff_eq, mul_assoc, hg, mul_neg, ← mul_assoc, hf, neg_mul, neg_neg, mul_assoc]

/-- A hopping term commutes with the fermion operators of the vertices that are not an end of the
path. -/
theorem commute_fermionHopping_jwAnnihilation {x y z : V} (hx : x ≠ z) (p : Λ.Path x y) (a : n) :
    Commute (S.fermionHopping τ p) (S.jwAnnihilation τ z a) :=
  commute_dotProduct (fun c ↦ S.jwCreation_mul_jwAnnihilation_of_ne hJ hc hx c a)
    (mulVec_mul (fun i j ↦ S.commute_wilsonLine_jwAnnihilation τ p i j z a)
      fun c ↦ S.jwAnnihilation_mul_comm hJ hc y z c a)

/-- A hopping term commutes with the fermion operators of the vertices that are not an end of the
path. -/
theorem commute_fermionHopping_jwCreation {x y z : V} (hy : y ≠ z) (p : Λ.Path x y) (a : n) :
    Commute (S.fermionHopping τ p) (S.jwCreation τ z a) :=
  commute_dotProduct (fun c ↦ S.jwCreation_mul_comm hJ hc x z c a)
    (mulVec_mul (fun i j ↦ S.commute_wilsonLine_jwCreation τ p i j z a)
      fun c ↦ S.jwAnnihilation_mul_jwCreation_of_ne hJ hc hy c a)

end Algebra

/-! ### The Hamiltonian -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {X M : Type*}
  [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) {τ : ∀ v, AM v} [LinearOrder V] [Fintype V]

variable (τ) in
/-- **The hopping term of a link** `t_e ψ†_{src e} U_e ψ_{dst e} + h.c.` -/
def hopTerm (t : E → ℂ) (e : E) : Module.End ℂ M :=
  t e • S.fermionHopping τ (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
    star (t e) • S.fermionHopping τ (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))

variable (τ) in
/-- **The Hamiltonian of a gauge theory with fermions**: an operator `H₀`, the masses and the
hopping terms. -/
def fermionHamiltonian [Fintype E] (H₀ : Module.End ℂ M) (m : V → ℝ) (t : E → ℂ) :
    Module.End ℂ M :=
  H₀ + ∑ v, (m v : ℂ) • S.matterEmb v (S.matter v).number + ∑ e, S.hopTerm τ t e

variable (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)

include hJ hc

/-- The sum over the modes at an end of a link for its hopping term. -/
theorem carSum_hopTerm_of_mem (t : E → ℂ) {e : E} {x : V} (he : Λ.src e ≠ Λ.dst e)
    (hx : Λ.src e = x ∨ Λ.dst e = x) :
    carSum (S.jwAnnihilation τ x) (S.jwCreation τ x) (S.hopTerm τ t e) + S.hopTerm τ t e =
      Fintype.card n • S.hopTerm τ t e := by
  have key : ∀ {A B : Module.End ℂ M},
      carSum (S.jwAnnihilation τ x) (S.jwCreation τ x) A + A = Fintype.card n • A →
      carSum (S.jwAnnihilation τ x) (S.jwCreation τ x) B + B = Fintype.card n • B → ∀ z w : ℂ,
      carSum (S.jwAnnihilation τ x) (S.jwCreation τ x) (z • A + w • B) + (z • A + w • B) =
        Fintype.card n • (z • A + w • B) := fun hA hB z w ↦ by
    rw [carSum_add, carSum_smul, carSum_smul, add_add_add_comm, ← smul_add, ← smul_add, hA, hB,
      smul_add, smul_comm z, smul_comm w]
  rcases hx with rfl | rfl
  · exact key (S.carSum_fermionHopping_left hJ hc he _)
      (S.carSum_fermionHopping_right hJ hc he.symm _) _ _
  · exact key (S.carSum_fermionHopping_right hJ hc he _)
      (S.carSum_fermionHopping_left hJ hc he.symm _) _ _

theorem carSum_hopTerm_of_notMem (t : E → ℂ) {e : E} {x : V} (h1 : Λ.src e ≠ x)
    (h2 : Λ.dst e ≠ x) : carSum (S.jwAnnihilation τ x) (S.jwCreation τ x) (S.hopTerm τ t e) =
      Fintype.card n • S.hopTerm τ t e :=
  carSum_of_commute (S.isCARFamily hJ hc x)
    (fun a ↦ ((S.commute_fermionHopping_jwAnnihilation hJ hc h1 _ a).smul_left _).add_left
      ((S.commute_fermionHopping_jwAnnihilation hJ hc h2 _ a).smul_left _))
    fun a ↦ ((S.commute_fermionHopping_jwCreation hJ hc h2 _ a).smul_left _).add_left
      ((S.commute_fermionHopping_jwCreation hJ hc h1 _ a).smul_left _)

/-- `[N_v, ψ†_{x a}] = δ_{vx} ψ†_{x a}`. -/
private theorem number_mul_jwCreation_sub (v x : V) (a : n) :
    S.matterEmb v (S.matter v).number * S.jwCreation τ x a -
        S.jwCreation τ x a * S.matterEmb v (S.matter v).number =
      if v = x then S.jwCreation τ x a else 0 := by
  have h1 : ∀ b, S.jwCreation τ v b * S.jwAnnihilation τ v b * S.jwCreation τ x a -
      S.jwCreation τ x a * (S.jwCreation τ v b * S.jwAnnihilation τ v b) =
        if v = x ∧ b = a then S.jwCreation τ v b else 0 := fun b ↦ by
    calc _ = S.jwCreation τ v b * (S.jwAnnihilation τ v b * S.jwCreation τ x a +
            S.jwCreation τ x a * S.jwAnnihilation τ v b) -
          (S.jwCreation τ x a * S.jwCreation τ v b + S.jwCreation τ v b * S.jwCreation τ x a) *
            S.jwAnnihilation τ v b := by noncomm_ring
      _ = _ := by
          rw [S.jwAnnihilation_jwCreation hJ hc, S.jwCreation_anticomm hJ hc, zero_mul, sub_zero,
            mul_ite, mul_one, mul_zero]
  rw [matterEmb_number_eq_dressedHop hJ, dressedHop, one_mulVec, dotProduct, sum_mul, mul_sum,
    ← sum_sub_distrib]
  simp only [h1]
  by_cases h : v = x
  · subst h
    simp
  · simp [h]

/-- `[N_v, ψ_{x a}] = -δ_{vx} ψ_{x a}`. -/
private theorem number_mul_jwAnnihilation_sub (v x : V) (a : n) :
    S.matterEmb v (S.matter v).number * S.jwAnnihilation τ x a -
        S.jwAnnihilation τ x a * S.matterEmb v (S.matter v).number =
      if v = x then -S.jwAnnihilation τ x a else 0 := by
  have h1 : ∀ b, S.jwCreation τ v b * S.jwAnnihilation τ v b * S.jwAnnihilation τ x a -
      S.jwAnnihilation τ x a * (S.jwCreation τ v b * S.jwAnnihilation τ v b) =
        if x = v ∧ a = b then -S.jwAnnihilation τ v b else 0 := fun b ↦ by
    calc _ = S.jwCreation τ v b * (S.jwAnnihilation τ v b * S.jwAnnihilation τ x a +
            S.jwAnnihilation τ x a * S.jwAnnihilation τ v b) -
          (S.jwAnnihilation τ x a * S.jwCreation τ v b +
            S.jwCreation τ v b * S.jwAnnihilation τ x a) * S.jwAnnihilation τ v b := by
          noncomm_ring
      _ = _ := by
          rw [S.jwAnnihilation_jwCreation hJ hc, S.jwAnnihilation_anticomm hJ hc, mul_zero,
            zero_sub, ite_mul, one_mul, zero_mul]
          split_ifs <;> simp
  rw [matterEmb_number_eq_dressedHop hJ, dressedHop, one_mulVec, dotProduct, sum_mul, mul_sum,
    ← sum_sub_distrib]
  simp only [h1]
  by_cases h : v = x
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The sum over the modes at a vertex for the number of fermions at a vertex. -/
theorem carSum_matterNumber (v x : V) :
    carSum (S.jwAnnihilation τ x) (S.jwCreation τ x) (S.matterEmb v (S.matter v).number) =
      Fintype.card n • S.matterEmb v (S.matter v).number +
        if v = x then ∑ a, (S.jwAnnihilation τ x a * S.jwCreation τ x a -
          S.jwCreation τ x a * S.jwAnnihilation τ x a) else 0 := by
  by_cases h : v = x
  · subst h
    rw [ite_eq_left rfl]
    exact carSum_number (S.isCARFamily hJ hc v)
      (fun a ↦ by simpa using S.number_mul_jwCreation_sub hJ hc v v a)
      fun a ↦ by simpa using S.number_mul_jwAnnihilation_sub hJ hc v v a
  · rw [ite_eq_right h, add_zero]
    exact carSum_of_commute (S.isCARFamily hJ hc x)
      (fun a ↦ sub_eq_zero.1 (by simpa [h] using S.number_mul_jwAnnihilation_sub hJ hc v x a))
      fun a ↦ sub_eq_zero.1 (by simpa [h] using S.number_mul_jwCreation_sub hJ hc v x a)

variable [Fintype E]

/-- **The sum over the modes of a vertex for the Hamiltonian**: it is `N H` up to a term of the mass
at the vertex and the hopping terms of the links at the vertex. -/
theorem carSum_fermionHamiltonian {H₀ : Module.End ℂ M} (m : V → ℝ) (t : E → ℂ) {x : V}
    (h1 : ∀ a, Commute H₀ (S.jwAnnihilation τ x a)) (h2 : ∀ a, Commute H₀ (S.jwCreation τ x a))
    (hloop : ∀ e, Λ.src e = x → Λ.dst e ≠ x) :
    carSum (S.jwAnnihilation τ x) (S.jwCreation τ x) (S.fermionHamiltonian τ H₀ m t) =
      Fintype.card n • S.fermionHamiltonian τ H₀ m t +
        (m x : ℂ) • ∑ a, (S.jwAnnihilation τ x a * S.jwCreation τ x a -
          S.jwCreation τ x a * S.jwAnnihilation τ x a) -
        ∑ e with Λ.src e = x ∨ Λ.dst e = x, S.hopTerm τ t e := by
  have h3 : ∀ e, carSum (S.jwAnnihilation τ x) (S.jwCreation τ x) (S.hopTerm τ t e) =
      Fintype.card n • S.hopTerm τ t e -
        if Λ.src e = x ∨ Λ.dst e = x then S.hopTerm τ t e else 0 := fun e ↦ by
    split_ifs with he
    · exact eq_sub_of_add_eq (S.carSum_hopTerm_of_mem hJ hc t (fun h ↦ by
        rcases he with he | he
        · exact hloop e he (h ▸ he)
        · exact hloop e (h.trans he) he) he)
    · rw [not_or] at he
      rw [sub_zero, S.carSum_hopTerm_of_notMem hJ hc t he.1 he.2]
  rw [fermionHamiltonian, carSum_add, carSum_add, carSum_of_commute (S.isCARFamily hJ hc x) h1 h2,
    carSum_sum, carSum_sum, sum_congr rfl fun e _ ↦ h3 e, sum_sub_distrib, ← sum_filter,
    sum_congr rfl fun v _ ↦ by rw [carSum_smul, S.carSum_matterNumber hJ hc v x, smul_add,
      smul_ite, smul_zero], sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ x), smul_add,
    smul_add]
  simp only [fun v : V ↦ smul_comm (m v : ℂ) (Fintype.card n) (S.matterEmb v (S.matter v).number),
    ← smul_sum]
  abel

omit [Fintype E]

/-! ### The energies -/

omit hJ hc

variable {S} (hu : S.IsUnitary τ b)

include hu

/-- The norms of the `2 N` states `ψ†_{x,a} Ψ`, `ψ_{x,a} Ψ` add up to `N ‖Ψ‖²`. -/
theorem sum_norm_sq_eq (x : V) (Ψ : M) :
    ∑ a, ((basisInner b (S.jwCreation τ x a Ψ) (S.jwCreation τ x a Ψ)).re +
        (basisInner b (S.jwAnnihilation τ x a Ψ) (S.jwAnnihilation τ x a Ψ)).re) =
      Fintype.card n * (basisInner b Ψ Ψ).re :=
  sum_re_basisInner_self (fun a ↦ (hu.isAdjoint_jwAnnihilation x a).symm)
    (S.isCARFamily hu.string hu.car x).sum_mul_add_mul Ψ

variable (hS : S.LinkEntriesCommute)

include hS

/-- **A hopping term is bounded by `N |t|`**, in the form of its mean values: `N` is the number of
colours, the link variables are unitary and their entries commute. -/
theorem two_mul_norm_basisInner_fermionHopping_le {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) (Ψ : M) :
    2 * ‖basisInner b Ψ (S.fermionHopping τ p Ψ)‖ ≤ Fintype.card n * (basisInner b Ψ Ψ).re := by
  have hW : ∀ i j a b, Commute (S.wilsonLine p i j) (S.wilsonLine p.reverse a b) := fun i j a b ↦
    hS.commute_wilsonLine p p.reverse i j a b
  refine two_mul_norm_basisInner_hop_le (fun a ↦ (hu.isAdjoint_jwAnnihilation x a).symm)
    (S.isCARFamily hu.string hu.car x).sum_mul_add_mul (A := S.wilsonLine p *ᵥ S.jwAnnihilation τ y)
    (A' := S.jwCreation τ y ᵥ* S.wilsonLine p.reverse) (fun a ↦ ?_) ?_ (fun a ↦ ?_) Ψ
  · exact IsAdjoint.sum _ fun c _ ↦ (hu.isAdjoint_jwAnnihilation y c).symm.mul
      (by simpa using (hu.isAdjoint_wilsonLine p a c).symm)
  · have h1 : ∑ a, (S.jwCreation τ y ᵥ* S.wilsonLine p.reverse) a *
        (S.wilsonLine p *ᵥ S.jwAnnihilation τ y) a =
          ∑ a, S.jwCreation τ y a * S.jwAnnihilation τ y a := by
      change (S.jwCreation τ y ᵥ* S.wilsonLine p.reverse) ⬝ᵥ
        (S.wilsonLine p *ᵥ S.jwAnnihilation τ y) = _
      rw [dotProduct_mulVec, vecMul_vecMul, S.wilsonLine_reverse_mul hu.link_invertible, vecMul_one]
      rfl
    have h2 : ∑ a, (S.wilsonLine p *ᵥ S.jwAnnihilation τ y) a *
        (S.jwCreation τ y ᵥ* S.wilsonLine p.reverse) a =
          ∑ a, S.jwAnnihilation τ y a * S.jwCreation τ y a := by
      simp only [mulVec, vecMul, dotProduct, sum_mul_sum]
      have h3 : ∀ a i j, S.wilsonLine p a i * S.jwAnnihilation τ y i *
          (S.jwCreation τ y j * S.wilsonLine p.reverse j a) =
            S.wilsonLine p.reverse j a * S.wilsonLine p a i *
              (S.jwAnnihilation τ y i * S.jwCreation τ y j) := fun a i j ↦ by
        rw [← (hW a i j a).eq, mul_assoc, mul_assoc, ← mul_assoc (S.jwAnnihilation τ y i),
          ((S.commute_wilsonLine_jwAnnihilation τ p.reverse j a y i).mul_right
            (S.commute_wilsonLine_jwCreation τ p.reverse j a y j)).eq]
      simp only [h3]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]
      simp only [← sum_mul, ← Matrix.mul_apply, S.wilsonLine_reverse_mul hu.link_invertible,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [sum_add_distrib, h1, h2, ← sum_add_distrib]
    exact (S.isCARFamily hu.string hu.car y).sum_mul_add_mul
  · rw [mulVec_mul (fun i j ↦ S.commute_wilsonLine_jwCreation τ p i j x a)
      (fun c ↦ S.jwAnnihilation_mul_jwCreation_of_ne hu.string hu.car hxy.symm c a) a, neg_neg]

/-- **The bound of the hopping term of a link.** -/
theorem abs_re_basisInner_hopTerm_le (t : E → ℂ) {e : E} (he : Λ.src e ≠ Λ.dst e) (Ψ : M) :
    |(basisInner b Ψ (S.hopTerm τ t e Ψ)).re| ≤
      Fintype.card n * ‖t e‖ * (basisInner b Ψ Ψ).re := by
  have h1 := hu.isAdjoint_fermionHopping
    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))
  have h2 := two_mul_norm_basisInner_fermionHopping_le hu hS he
    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) Ψ
  set z := basisInner b Ψ (S.fermionHopping τ
    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) Ψ) with hz
  have h3 : basisInner b Ψ (S.hopTerm τ t e Ψ) = t e * z + star (t e * z) := by
    rw [hopTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add,
      map_smul, map_smul, star_mul', hz, star_basisInner, h1]
    rfl
  have h4 : (t e * z + star (t e * z)).re = 2 * (t e * z).re := by
    rw [Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  rw [h3, h4, abs_mul, abs_two]
  have h5 : |(t e * z).re| ≤ ‖t e‖ * ‖z‖ := (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (t e))]

/-- **The energy after the creation or annihilation of a fermion.** Let `H₀` commute with the
fermion operators at `x`. For every state `Ψ` the energies of the `2 N` states `ψ†_{x,a} Ψ`,
`ψ_{x,a} Ψ`, whose norms add up to `N ‖Ψ‖²`, add up to at most
`N (⟨Ψ, H Ψ⟩ + (|m_x| + Σ_{e at x} |t_e|) ‖Ψ‖²)`. -/
theorem sum_energy_le [Fintype E] {H₀ : Module.End ℂ M} (m : V → ℝ) (t : E → ℂ) {x : V}
    (h1 : ∀ a, Commute H₀ (S.jwAnnihilation τ x a)) (h2 : ∀ a, Commute H₀ (S.jwCreation τ x a))
    (hloop : ∀ e, Λ.src e = x → Λ.dst e ≠ x) (Ψ : M) :
    ∑ a, ((basisInner b (S.jwCreation τ x a Ψ)
          (S.fermionHamiltonian τ H₀ m t (S.jwCreation τ x a Ψ))).re +
        (basisInner b (S.jwAnnihilation τ x a Ψ)
          (S.fermionHamiltonian τ H₀ m t (S.jwAnnihilation τ x a Ψ))).re) ≤
      Fintype.card n * ((basisInner b Ψ (S.fermionHamiltonian τ H₀ m t Ψ)).re +
        screeningCost Λ m t x * (basisInner b Ψ Ψ).re) := by
  rw [screeningCost, ← re_basisInner_carSum (fun a ↦ (hu.isAdjoint_jwAnnihilation x a).symm),
    S.carSum_fermionHamiltonian hu.string hu.car m t h1 h2 hloop, LinearMap.sub_apply,
    LinearMap.add_apply, map_sub, map_add, Complex.sub_re, Complex.add_re, LinearMap.smul_apply,
    map_nsmul, Complex.re_nsmul, nsmul_eq_mul, LinearMap.smul_apply, map_smul, smul_eq_mul,
    Complex.re_ofReal_mul, LinearMap.sum_apply _ (S.hopTerm τ t), map_sum, Complex.re_sum]
  have h3 := abs_re_basisInner_sum_sub_le (fun a ↦ (hu.isAdjoint_jwAnnihilation x a).symm)
    (S.isCARFamily hu.string hu.car x) Ψ
  have h4 := (abs_mul (m x) _).trans_le (mul_le_mul_of_nonneg_left h3 (abs_nonneg (m x)))
  have h5 : -∑ e with Λ.src e = x ∨ Λ.dst e = x, (basisInner b Ψ (S.hopTerm τ t e Ψ)).re ≤
      ∑ e with Λ.src e = x ∨ Λ.dst e = x, Fintype.card n * ‖t e‖ * (basisInner b Ψ Ψ).re := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun e he ↦ (neg_le_abs _).trans
      (abs_re_basisInner_hopTerm_le hu hS t (fun h ↦ ?_) Ψ)
    rcases (mem_filter.1 he).2 with he | he
    · exact hloop e he (h ▸ he)
    · exact hloop e (h.trans he) he
  rw [← sum_mul, ← mul_sum] at h5
  have h6 := le_abs_self (m x * (basisInner b Ψ ((∑ a, (S.jwAnnihilation τ x a *
    S.jwCreation τ x a - S.jwCreation τ x a * S.jwAnnihilation τ x a)) Ψ)).re)
  linarith

/-- **The least energies of two sectors that differ by a fermion at a vertex.** If the fermion
operators at `x` map the states with coordinates in `T` to such states for `T'`, the least energies
on `T` and `T'` satisfy `E(T') ≤ E(T) + |m_x| + Σ_{e at x} |t_e|`. -/
theorem groundEnergyOn_le_add [Fintype E] [Nonempty n] {H₀ : Module.End ℂ M} (m : V → ℝ)
    (t : E → ℂ) {x : V} (h1 : ∀ a, Commute H₀ (S.jwAnnihilation τ x a))
    (h2 : ∀ a, Commute H₀ (S.jwCreation τ x a)) (hloop : ∀ e, Λ.src e = x → Λ.dst e ≠ x)
    {e₀ : ℝ} (hb : IsEnergyBound b (S.fermionHamiltonian τ H₀ m t) e₀) {T T' : Set X}
    (hT : T.Nonempty)
    (hcre : ∀ a Ψ, (∀ s, b.repr Ψ s ≠ 0 → s ∈ T) →
      ∀ s, b.repr (S.jwCreation τ x a Ψ) s ≠ 0 → s ∈ T')
    (hann : ∀ a Ψ, (∀ s, b.repr Ψ s ≠ 0 → s ∈ T) →
      ∀ s, b.repr (S.jwAnnihilation τ x a Ψ) s ≠ 0 → s ∈ T') :
    groundEnergyOn b (S.fermionHamiltonian τ H₀ m t) T' ≤
      groundEnergyOn b (S.fermionHamiltonian τ H₀ m t) T +
        screeningCost Λ m t x := by
  rw [← sub_le_iff_le_add]
  refine le_groundEnergyOn hT fun Ψ hΨ ↦ ?_
  have h3 := sum_energy_le hu hS m t h1 h2 hloop Ψ
  have h4 := sum_le_sum fun a (_ : a ∈ univ) ↦ add_le_add
    (groundEnergyOn_mul_le hb fun s hs ↦ by_contra fun h ↦ hs (hcre a Ψ hΨ s h))
    (groundEnergyOn_mul_le hb fun s hs ↦ by_contra fun h ↦ hs (hann a Ψ hΨ s h))
  simp only [← mul_add] at h4
  rw [← mul_sum, sum_norm_sq_eq hu x Ψ] at h4
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h5 := h4.trans h3
  rw [mul_left_comm] at h5
  have h6 := le_of_mul_le_mul_left h5 hn
  linarith

end GaugeSystem

end LGT
