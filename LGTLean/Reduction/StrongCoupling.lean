/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlockEnergy
import LGTLean.Reduction.ClusterEquation
import LGTLean.Reduction.GroundStateBox
import LGTLean.Reduction.GroundStateExistence

/-!
# The energy of sectors at strong coupling

Let `H = Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` on the functions of `l ∈ G^E`, `G` a commutative
group and `T_w` the translation by `w` (`LGT.FluxTail.IsFluxSystem`), and let `D` be a homomorphism
on `G^E` with `D w_k = 0`. The values of `D` label sectors that `H` preserves. For a lattice gauge
theory with a commutative group in the basis of the fluxes, `D` is the divergence and the sectors
are those of the static charges.

*Lower bound.* Let `φ(0) = 0` and `φ ≥ Δ` off zero, let every shift `w_k` change at most `k₀`
variables and every variable be changed by at most `n` of the shifts, and let
`4 (k₀ + 2) e n c < Δ`, `e` Euler's number. Then for `q ≠ 0`

`E(D = q) ≥ E(D = 0) + min_{D l = q} Σ_{e : l_e ≠ 0} (φ(l_e) - 4 e n c)`

(`LGT.FluxTail.IsFluxSystem.add_le_groundEnergy_sector`). The energies are extensive and their
difference is not, so that a bound on the difference by the norm of the perturbation would be
useless. Here a state with values in a finite set `R ∋ 0` is an element of the algebra of
excitations over `R`, the translations are local terms (`LGT.isLocalTerm_shiftOp`), and the theorem
of `LGTLean/Reduction/ClusterEquation.lean` applies with constants that do not depend on `R`.

*Upper bound.* If moreover `φ(a + b) + φ(a - b) ≤ 2 φ(a) + 2 φ(b)`, then at every coupling
`E(D = D x) ≤ E(D = 0) + Σ_e φ(x_e)` for all `x`
(`LGT.FluxTail.IsFluxSystem.groundEnergy_sector_le`): the trial states are a state of the sector
`D = 0` translated by `x`, and its reflection `l ↦ -l` translated by `x`.

The statements and constants are the library's own. The file mentions no gauge theory and moves to
QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.shiftOp` — the translations on the functions with values in a finite set.
* `LGT.FluxTail.registerSector` — the configurations of a sector with values in a finite set.
* `LGT.FluxTail.cutHopping` — the hopping terms between the configurations of a set.

## Main results

* `LGT.isLocalTerm_shiftOp`, `LGT.FluxTail.isClusterSystem_register` — the system on a finite set as
  a weakly coupled system.
* `LGT.FluxTail.IsFluxSystem.add_le_groundEnergy_sector` — **the energy of a sector from below**.
* `LGT.FluxTail.IsFluxSystem.groundEnergy_sector_le` — **from above**, at every coupling.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset Filter ClusterAlgebra

/-! ### The translations on a finite register -/

section Register

variable {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]
  {R : Finset G}

instance [h : Fact ((0 : G) ∈ R)] : Zero R := ⟨⟨0, h.out⟩⟩

omit [DecidableEq G] in
theorem coe_zero_register [h : Fact ((0 : G) ∈ R)] : ((0 : R) : G) = 0 := rfl

/-- The configuration of elements of the group. -/
def lift (l : E → R) : E → G := fun e ↦ l e

omit [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] in
theorem lift_injective : Function.Injective (lift : (E → R) → E → G) := fun _ _ h ↦
  funext fun e ↦ Subtype.ext (congrFun h e)

omit [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] in
theorem lift_apply (l : E → R) (e : E) : lift l e = l e := rfl

omit [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] in
theorem exists_lift_eq {x : E → G} (hx : ∀ e, x e ∈ R) : ∃ l : E → R, lift l = x :=
  ⟨fun e ↦ ⟨x e, hx e⟩, rfl⟩

/-- **The translation by `w` on a register**: `(T f)(l) = f(l + w)`, and zero if `l + w` does not
lie in the register. -/
def shiftOp (w : E → G) : ClusterAlgebra E R →ₗ[ℂ] ClusterAlgebra E R where
  toFun f := fun l ↦ ∑ l', if lift l' = lift l + w then f l' else 0
  map_add' f h := by
    ext l
    refine Eq.trans (sum_congr rfl fun l' _ ↦ ?_) sum_add_distrib
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c f := by
    ext l
    refine Eq.trans (sum_congr rfl fun l' _ ↦ ?_) (mul_sum _ _ _).symm
    split_ifs
    · rfl
    · rw [mul_zero]

theorem shiftOp_apply (w : E → G) (f : ClusterAlgebra E R) (l : E → R) :
    shiftOp w f l = ∑ l', if lift l' = lift l + w then f l' else 0 := rfl

theorem shiftOp_apply_of_eq {w : E → G} {l l' : E → R} (h : lift l' = lift l + w)
    (f : ClusterAlgebra E R) : shiftOp w f l = f l' := by
  rw [shiftOp_apply, sum_eq_single l', ite_eq_left h]
  · exact fun l'' _ hl ↦ ite_eq_right fun h1 ↦ hl (lift_injective (h1.trans h.symm))
  · exact fun h1 ↦ absurd (mem_univ _) h1

theorem shiftOp_apply_of_ne {w : E → G} {l : E → R} (h : ∀ l' : E → R, lift l' ≠ lift l + w)
    (f : ClusterAlgebra E R) : shiftOp w f l = 0 := by
  rw [shiftOp_apply]
  exact sum_eq_zero fun l' _ ↦ ite_eq_right (h l')

theorem norm_shiftOp_le (w : E → G) (f : ClusterAlgebra E R) : ‖shiftOp w f‖ ≤ ‖f‖ := by
  rw [norm_def, norm_def]
  calc ∑ l, ‖shiftOp w f l‖ ≤ ∑ l, ∑ l', if lift l' = lift l + w then ‖f l'‖ else 0 := by
        refine sum_le_sum fun l _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun l' _ ↦ ?_)
        split_ifs
        · rfl
        · rw [norm_zero]
    _ = ∑ l', ∑ l, if lift l' = lift l + w then ‖f l'‖ else 0 := sum_comm
    _ ≤ ∑ l', ‖f l'‖ := by
        refine sum_le_sum fun l' _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) (Nat.cast_le_one.2 (card_le_one.2 ?_))
        intro a ha b hb
        exact lift_injective (add_right_cancel
          ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2))

variable [Fact ((0 : G) ∈ R)]

omit [Fintype E] [DecidableEq E] [DecidableEq G] in
theorem lift_zero : lift (0 : E → R) = 0 := rfl

omit [Fintype E] [DecidableEq E] [DecidableEq G] in
theorem lift_eq_zero_iff (l : E → R) (e : E) : lift l e = 0 ↔ l e = 0 :=
  ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [lift_apply, h, coe_zero_register]⟩

omit [Fintype E] [DecidableEq G] in
theorem lift_restrict (A : Finset E) (l : E → R) (e : E) :
    lift (restrict A l) e = if e ∈ A then lift l e else 0 := by
  rw [lift_apply, restrict_apply]
  split_ifs <;> rfl

omit [DecidableEq G] in
theorem lift_eq_add (A : Finset E) (l : E → R) :
    lift l = lift (restrict A l) + lift (restrict Aᶜ l) := by
  funext e
  rw [Pi.add_apply, lift_restrict, lift_restrict]
  by_cases h : e ∈ A <;> simp [h]

/-- **A translation is a local term** on the sites that it changes. -/
theorem isLocalTerm_shiftOp (w : E → G) :
    IsLocalTerm (shiftOp (R := R) w) (univ.filter fun e ↦ w e ≠ 0) 1 where
  norm_le f := by
    rw [one_mul]
    exact norm_shiftOp_le w f
  atSite e he f := by
    have hwe : w e = 0 := by simpa using he
    ext l
    rw [weight_apply, shiftOp_apply, shiftOp_apply, mul_sum]
    refine sum_congr rfl fun l' _ ↦ ?_
    split_ifs with h
    · have h1 : lift l' e = lift l e := by rw [h, Pi.add_apply, hwe, add_zero]
      have h2 : l' e = l e := Subtype.ext h1
      rw [weight_apply, atSite, atSite, h2]
    · exact mul_zero _
  mul a f ha := by
    ext l
    have key : ∀ A ⊆ excited l, a (restrict A l) ≠ 0 → ∀ e ∈ A, w e = 0 := fun A hA h e he ↦ by
      by_contra h1
      have h2 := ha _ h e (mem_filter.2 ⟨mem_univ _, h1⟩)
      rw [restrict_apply, ite_eq_left he] at h2
      exact mem_excited.1 (hA he) h2
    by_cases hl : ∃ l' : E → R, lift l' = lift l + w
    · obtain ⟨l', hl'⟩ := hl
      have key' : ∀ A ⊆ excited l', a (restrict A l') ≠ 0 → ∀ e ∈ A, w e = 0 :=
        fun A hA h e he ↦ by
          by_contra h1
          have h2 := ha _ h e (mem_filter.2 ⟨mem_univ _, h1⟩)
          rw [restrict_apply, ite_eq_left he] at h2
          exact mem_excited.1 (hA he) h2
      have hll : ∀ e, w e = 0 → l' e = l e := fun e he ↦ by
        refine Subtype.ext ?_
        have h1 := congrFun hl' e
        rwa [Pi.add_apply, he, add_zero] at h1
      have hres : ∀ A : Finset E, (∀ e ∈ A, w e = 0) → restrict A l' = restrict A l := fun A hA ↦ by
        funext e
        by_cases he : e ∈ A
        · rw [restrict_apply, restrict_apply, ite_eq_left he, ite_eq_left he, hll e (hA e he)]
        · rw [restrict_apply, restrict_apply, ite_eq_right he, ite_eq_right he]
      have hcompl : ∀ A : Finset E, (∀ e ∈ A, w e = 0) →
          lift (restrict Aᶜ l') = lift (restrict Aᶜ l) + w := fun A hA ↦ by
        funext e
        rw [Pi.add_apply, lift_restrict, lift_restrict]
        by_cases he : e ∈ A
        · simp [he, hA e he]
        · simp only [mem_compl, he, not_false_eq_true, ite_true]
          exact congrFun hl' e
      rw [shiftOp_apply_of_eq hl', ClusterAlgebra.mul_apply, ClusterAlgebra.mul_apply,
        ← sum_filter_of_ne (s := (excited l').powerset) (p := fun A ↦ ∀ e ∈ A, w e = 0)
          fun A hA h ↦ key' A (mem_powerset.1 hA) (left_ne_zero_of_mul h),
        ← sum_filter_of_ne (s := (excited l).powerset) (p := fun A ↦ ∀ e ∈ A, w e = 0)
          fun A hA h ↦ key A (mem_powerset.1 hA) (left_ne_zero_of_mul h)]
      have hset : (excited l').powerset.filter (fun A ↦ ∀ e ∈ A, w e = 0) =
          (excited l).powerset.filter fun A ↦ ∀ e ∈ A, w e = 0 := by
        ext A
        rw [mem_filter, mem_filter, mem_powerset, mem_powerset]
        refine and_congr_left fun hA ↦ ?_
        refine forall_congr' fun e ↦ forall_congr' fun he ↦ ?_
        rw [mem_excited, mem_excited, hll e (hA e he)]
      rw [hset]
      refine sum_congr rfl fun A hA ↦ ?_
      have hA' := (mem_filter.1 hA).2
      rw [hres A hA', shiftOp_apply_of_eq (hcompl A hA')]
    · push Not at hl
      rw [shiftOp_apply_of_ne hl, ClusterAlgebra.mul_apply]
      refine (sum_eq_zero fun A hA ↦ ?_).symm
      by_cases h : a (restrict A l) = 0
      · rw [h, zero_mul]
      have hA' := key A (mem_powerset.1 hA) h
      rw [shiftOp_apply_of_ne (fun l'' hl'' ↦ ?_), mul_zero]
      refine hl (fun e ↦ if e ∈ A then l e else l'' e) (funext fun e ↦ ?_)
      rw [Pi.add_apply, lift_apply]
      by_cases he : e ∈ A
      · rw [ite_eq_left he, hA' e he, add_zero, lift_apply]
      · have h1 := congrFun hl'' e
        rw [Pi.add_apply, lift_restrict] at h1
        rw [ite_eq_right he]
        simpa [he, lift_apply] using h1

end Register

namespace FluxTail

variable {E G K H : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] [Fintype K]
  [AddCommGroup H] {R : Finset G}

/-! ### The Hamiltonian on a finite register -/

/-- The hopping term `-c (T_w + T_{-w})` on a register. -/
def registerHop (c : ℝ) (w : K → E → G) (k : K) : ClusterAlgebra E R →ₗ[ℂ] ClusterAlgebra E R :=
  (((-c : ℝ) : ℂ)) • (shiftOp (w k) + shiftOp (-w k))

/-- The diagonal term `Σ_e φ(l_e)` on a register. -/
def registerDiag (φ : G → ℝ) (l : E → R) : ℝ := ∑ e, φ (l e)

section Fact

variable [Fact ((0 : G) ∈ R)]

omit [Fintype K] in
theorem isLocalTerm_registerHop {c : ℝ} (hc : 0 ≤ c) (w : K → E → G) (k : K) :
    IsLocalTerm (registerHop (R := R) c w k) (univ.filter fun e ↦ w k e ≠ 0) (2 * c) := by
  have h1 := isLocalTerm_shiftOp (R := R) (-w k)
  simp only [Pi.neg_apply, neg_ne_zero] at h1
  have h2 := (isLocalTerm_shiftOp (R := R) (w k)).smul_add h1 ((-c : ℝ) : ℂ)
  rwa [Complex.norm_real, norm_neg, Real.norm_of_nonneg hc, show c * (1 + 1) = 2 * c by ring] at h2

variable {φ : G → ℝ} {c Δ : ℝ} {w : K → E → G} {n k₀ : ℕ} {D : (E → G) →+ H}

/-- **A flux system at strong coupling** is weakly coupled above the state without flux. -/
theorem isClusterSystem_register (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b)
    (hΔ : 0 < Δ) (hk₀ : 0 < k₀) (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (hD : ∀ k, D (w k) = 0) :
    IsClusterSystem (registerDiag (E := E) (R := R) φ) (registerHop c w)
      (fun k ↦ univ.filter fun e ↦ w k e ≠ 0) (fun l ↦ D (lift l) = 0) (2 * c) Δ n k₀ where
  add l A _ := by
    rw [registerDiag, registerDiag, registerDiag, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases h : e ∈ A <;> simp [restrict_apply, h, coe_zero_register, hφ0]
  isLocalTerm := isLocalTerm_registerHop hc w
  card_le := hk
  card_filter_le e := by simpa using hn e
  neutral_zero := by rw [lift_zero, map_zero]
  neutral_add l A _ h1 h2 := by rw [lift_eq_add A l, map_add, h1, h2, add_zero]
  neutral_map k f hf l hl := by
    have h1 : shiftOp (w k) f l ≠ 0 ∨ shiftOp (-w k) f l ≠ 0 := by
      by_contra h
      push Not at h
      refine hl ?_
      rw [registerHop, LinearMap.smul_apply, LinearMap.add_apply, ClusterAlgebra.smul_apply,
        ClusterAlgebra.add_apply, h.1, h.2, add_zero, mul_zero]
    have h2 : ∀ u : E → G, D u = 0 → shiftOp u f l ≠ 0 → D (lift l) = 0 := fun u hu h ↦ by
      rw [shiftOp_apply] at h
      obtain ⟨l', _, h3⟩ := exists_ne_zero_of_sum_ne_zero h
      split_ifs at h3 with h4
      · have h5 := hf l' h3
        rwa [h4, map_add, hu, add_zero] at h5
      · exact absurd rfl h3
    exact h1.elim (h2 _ (hD k)) (h2 _ (by rw [map_neg, hD k, neg_zero]))
  mul_size_le l _ := by
    rw [size_eq_sum, mul_sum, registerDiag]
    refine sum_le_sum fun e _ ↦ ?_
    rw [atSite]
    split_ifs with h
    · rw [mul_zero, h, coe_zero_register, hφ0]
    · rw [mul_one]
      exact hφ _ fun h1 ↦ h (Subtype.ext h1)
  gap_pos := hΔ
  card_pos := hk₀
  zero_le := by positivity
  small := by
    refine lt_of_eq_of_lt ?_ hsmall
    ring

omit [DecidableEq E] in
theorem registerDiag_sub_eq (hφ0 : φ 0 = 0) (l : E → R) :
    registerDiag φ l - 2 * Real.exp 1 * n * (2 * c) * size l =
      ∑ e, if lift l e = 0 then 0 else φ (lift l e) - 4 * Real.exp 1 * n * c := by
  rw [registerDiag, size_eq_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [atSite]
  by_cases he : l e = 0
  · rw [ite_eq_left he, ite_eq_left ((lift_eq_zero_iff l e).2 he), he, coe_zero_register, hφ0]
    ring
  · rw [ite_eq_right he, ite_eq_right (mt (lift_eq_zero_iff l e).1 he), lift_apply]
    ring

end Fact

variable {𝓗 : HopData (E → G) K} {φ : G → ℝ} {c Δ : ℝ} {w : K → E → G} {D : (E → G) →+ H}

omit [DecidableEq E] [AddCommGroup H] [Fintype K] in
theorem shiftOp_eq_apply_add {y : (E → G) → ℂ} (hy : ∀ x, y x ≠ 0 → ∀ e, x e ∈ R) [DecidableEq E]
    {f : ClusterAlgebra E R} (hf : ∀ l, f l = y (lift l)) (u : E → G) (l : E → R) :
    shiftOp u f l = y (lift l + u) := by
  by_cases h : ∃ l' : E → R, lift l' = lift l + u
  · obtain ⟨l', hl'⟩ := h
    rw [shiftOp_apply_of_eq hl', hf, hl']
  · push Not at h
    rw [shiftOp_apply_of_ne h]
    by_contra h1
    obtain ⟨l', hl'⟩ := exists_lift_eq (hy _ (Ne.symm h1))
    exact h l' hl'

/-- The hopping part of the Hamiltonian on the functions that vanish off the register. -/
theorem IsFluxSystem.hoppingPart_lift (h : IsFluxSystem 𝓗 φ c w) {y : ℓ²(E → G, ℂ)}
    (hy : ∀ x, y x ≠ 0 → ∀ e, x e ∈ R) {f : ClusterAlgebra E R} (hf : ∀ l, f l = y (lift l))
    (l : E → R) : hoppingPart 𝓗 y (lift l) = (∑ k, registerHop c w k f) l := by
  rw [hoppingPart_apply, ClusterAlgebra.sum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  have h1 : (𝓗.perm k).symm (lift l) = lift l + -w k := by
    rw [Equiv.symm_apply_eq, h.perm, neg_add_cancel_right]
  rw [registerHop, LinearMap.smul_apply, LinearMap.add_apply, ClusterAlgebra.smul_apply,
    ClusterAlgebra.add_apply, shiftOp_eq_apply_add hy hf, shiftOp_eq_apply_add hy hf, h1, h.coeff,
    h.coeff, h.perm, Complex.conj_ofReal]
  ring

/-- **The configurations of a register in a sector**: the values in `R` and `D x = q`. -/
def registerSector (R : Finset G) (D : (E → G) →+ H) (q : H) : Set (E → G) :=
  {x | (∀ e, x e ∈ R) ∧ D x = q}

/-- The hopping part between the configurations of a set `S`. -/
def cutHopping {X : Type*} (𝓗 : HopData X K) (S : Set X) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  cut S * hoppingPart 𝓗 * cut S

section CutHopping

variable {X K : Type*} [Fintype K] {𝓗 : HopData X K} {S : Set X}

theorem isSelfAdjoint_cutHopping (𝓗 : HopData X K) (S : Set X) :
    IsSelfAdjoint (cutHopping 𝓗 S) :=
  (isSelfAdjoint_hoppingPart 𝓗).conjugate_self (isSelfAdjoint_mulOp _ _ _)

theorem cut_eq_self {y : ℓ²(X, ℂ)} (hy : ∀ x ∉ S, y x = 0) : cut S y = y := by
  refine lp.ext (funext fun x ↦ ?_)
  by_cases hx : x ∈ S
  · exact cut_apply_of_mem hx y
  · rw [cut_apply_of_notMem hx, hy x hx]

theorem cutHopping_apply_of_mem {y : ℓ²(X, ℂ)} (hy : ∀ x ∉ S, y x = 0) {x : X} (hx : x ∈ S) :
    cutHopping 𝓗 S y x = hoppingPart 𝓗 y x := by
  rw [cutHopping, mul_apply_eq_comp, mul_apply_eq_comp, cut_eq_self hy, cut_apply_of_mem hx]

theorem cutHopping_apply_of_notMem (y : ℓ²(X, ℂ)) {x : X} (hx : x ∉ S) :
    cutHopping 𝓗 S y x = 0 := by
  rw [cutHopping, mul_apply_eq_comp, mul_apply_eq_comp]
  exact cut_apply_of_notMem hx _

theorem energy_cutHopping (d : X → ℝ) {y : ℓ²(X, ℂ)} (hy : ∀ x ∉ S, y x = 0) :
    energy d (cutHopping 𝓗 S) y = energy d (hoppingPart 𝓗) y := by
  rw [energy, energy, cutHopping, mul_apply_eq_comp, mul_apply_eq_comp, cut_eq_self hy]
  congr 2
  have h2 : inner ℂ y (cut S (hoppingPart 𝓗 y)) = inner ℂ (cut S y) (hoppingPart 𝓗 y) :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_mulOp _ _ _ : IsSelfAdjoint (cut S))) y (hoppingPart 𝓗 y)).symm
  rw [h2, cut_eq_self hy]

theorem apply_eq_zero_of_mem_trialStates {y : ℓ²(X, ℂ)} (hy : y ∈ trialStates S) {x : X}
    (hx : x ∉ S) : y x = 0 := by
  by_contra h
  exact hx (hy.2 h)

theorem groundEnergy_cutHopping (𝓗 : HopData X K) (S : Set X) :
    groundEnergy 𝓗.diag (cutHopping 𝓗 S) S = 𝓗.groundEnergy S :=
  congrArg sInf (Set.image_congr fun _ hy ↦
    energy_cutHopping _ fun _ ↦ apply_eq_zero_of_mem_trialStates hy.1)

end CutHopping

/-- **The eigenvalue equation in a sector of the register**, for the restriction of a state to the
register. -/
theorem IsFluxSystem.register_eq (h : IsFluxSystem 𝓗 φ c w) (hD : ∀ k, D (w k) = 0) {q : H}
    {ψ : ℓ²(E → G, ℂ)} (h2 : ∀ x ∉ registerSector R D q, ψ x = 0) {z : ℂ}
    (h3 : ∀ x, 𝓗.diag x * ψ x + cutHopping 𝓗 (registerSector R D q) ψ x = z * ψ x)
    {f : ClusterAlgebra E R} (hf : ∀ l, f l = ψ (lift l)) :
    ClusterAlgebra.weight (registerDiag φ) f + ∑ k, registerHop c w k f = z • f := by
  have hψS : ∀ x, ψ x ≠ 0 → x ∈ registerSector R D q := fun x hx ↦ by
    by_contra h4
    exact hx (h2 x h4)
  ext l
  rw [ClusterAlgebra.add_apply, ← h.hoppingPart_lift (fun x hx ↦ (hψS x hx).1) hf,
    ClusterAlgebra.smul_apply, ClusterAlgebra.weight_apply, hf]
  by_cases hl : lift l ∈ registerSector R D q
  · have h4 := h3 (lift l)
    rwa [cutHopping_apply_of_mem h2 hl, h.diag] at h4
  · have hq : D (lift l) ≠ q := fun h4 ↦ hl ⟨fun e ↦ (l e).2, h4⟩
    rw [h2 _ hl, mul_zero, mul_zero, zero_add, hoppingPart_apply]
    refine sum_eq_zero fun k _ ↦ ?_
    have h4 : 𝓗.perm k (lift l) ∉ registerSector R D q := fun h5 ↦ hq (by
      have h6 := h5.2
      rwa [h.perm, map_add, hD, add_zero] at h6)
    have h5 : (𝓗.perm k).symm (lift l) ∉ registerSector R D q := fun h5 ↦ hq (by
      have h6 : (𝓗.perm k).symm (lift l) = lift l + -w k := by
        rw [Equiv.symm_apply_eq, h.perm, neg_add_cancel_right]
      have h7 := h5.2
      rwa [h6, map_add, map_neg, hD, neg_zero, add_zero] at h7)
    rw [h2 _ h4, h2 _ h5, mul_zero, mul_zero, add_zero]

omit [Fintype E] [DecidableEq E] [DecidableEq G] in
/-- A state in a sector of the register is determined by its restriction. -/
theorem eq_zero_of_register {q : H} {ψ : ℓ²(E → G, ℂ)} (h2 : ∀ x ∉ registerSector R D q, ψ x = 0)
    (h0 : ∀ l : E → R, ψ (lift l) = 0) : ψ = 0 := by
  refine lp.ext (funext fun x ↦ ?_)
  by_contra h5
  have h6 : x ∈ registerSector R D q := by
    by_contra h4
    exact h5 (h2 x h4)
  obtain ⟨l, hl⟩ := exists_lift_eq h6.1
  exact h5 (hl ▸ h0 l)

/-- **The least energy in a sector of the register is attained** at an eigenvector. -/
theorem IsFluxSystem.exists_register_eigenvector (h : IsFluxSystem 𝓗 φ c w)
    (hd : Tendsto 𝓗.diag cofinite atTop) (hD : ∀ k, D (w k) = 0) {q : H}
    (hne : (registerSector (E := E) R D q).Nonempty) :
    ∃ f : ClusterAlgebra E R, f ≠ 0 ∧ (∀ l, f l ≠ 0 → D (lift l) = q) ∧
      ClusterAlgebra.weight (registerDiag φ) f + ∑ k, registerHop c w k f =
        (𝓗.groundEnergy (registerSector R D q) : ℂ) • f := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_apply_eq_groundEnergy hd
    (isSelfAdjoint_cutHopping 𝓗 (registerSector R D q)) hne
    fun y _ x hx ↦ cutHopping_apply_of_notMem y hx
  rw [groundEnergy_cutHopping] at h3
  refine ⟨fun l ↦ ψ (lift l), fun h0 ↦ ?_, fun l hl ↦ ?_, h.register_eq hD h2 h3 fun _ ↦ rfl⟩
  · rw [eq_zero_of_register h2 fun l ↦ congrFun h0 l, norm_zero] at h1
    exact zero_ne_one h1
  · by_contra h4
    exact hl (h2 _ fun h5 ↦ h4 h5.2)

/-- **The variational principle on the register**: an eigenvalue of an eigenvector in `S` is at
least the least energy in `S`. -/
theorem IsFluxSystem.groundEnergy_le_re (h : IsFluxSystem 𝓗 φ c w) (hφ : ∀ b, 0 ≤ φ b)
    {S : Set (E → G)} {f : ClusterAlgebra E R} (hf0 : f ≠ 0) (hfS : ∀ l, f l ≠ 0 → lift l ∈ S)
    {z : ℂ} (hz : ClusterAlgebra.weight (registerDiag φ) f + ∑ k, registerHop c w k f = z • f) :
    𝓗.groundEnergy S ≤ z.re := by
  classical
  set y₀ : (E → G) → ℂ := Function.extend lift f 0 with hy₀
  have hy1 : ∀ l : E → R, y₀ (lift l) = f l := fun l ↦ lift_injective.extend_apply f 0 l
  have hy2 : ∀ x, x ∉ Set.range (lift : (E → R) → E → G) → y₀ x = 0 := fun x hx ↦
    Function.extend_apply' _ _ _ fun ⟨l, hl⟩ ↦ hx ⟨l, hl⟩
  have hfin : (Function.support y₀).Finite := (Set.finite_range lift).subset fun x hx ↦ by
    by_contra h1
    exact hx (hy2 x h1)
  set y : ℓ²(E → G, ℂ) := ⟨y₀, memℓp_two_iff.2 (summable_of_hasFiniteSupport
    (hfin.subset fun l hl h ↦ hl (by simp [h])))⟩ with hy
  have hyc : ∀ x, y x = y₀ x := fun _ ↦ rfl
  have hyS : y ∈ trialStates S := ⟨hfin, fun x hx ↦ by
    by_cases h1 : x ∈ Set.range (lift : (E → R) → E → G)
    · obtain ⟨l, rfl⟩ := h1
      exact hfS l (by rw [← hy1]; exact hx)
    · exact absurd (hy2 x h1) hx⟩
  have hsum : ∀ {M : Type} [NormedAddCommGroup M] (F : (E → G) → M), (∀ x, y₀ x = 0 → F x = 0) →
      ∑' x, F x = ∑ l : E → R, F (lift l) := fun F hF ↦ by
    rw [← lift_injective.tsum_eq (f := F) fun x hx ↦ by
      by_contra h1
      exact hx (hF x (hy2 x h1)), tsum_fintype]
  have h1 := groundEnergy_mul_le (d := 𝓗.diag) (d₀ := 0) (h.zero_le_diag hφ) (hoppingPart 𝓗) hyS
  have h2 : ‖y‖ ^ 2 = ∑ l, ‖f l‖ ^ 2 := by
    rw [← tsum_norm_sq]
    refine (hsum (fun x ↦ ‖y x‖ ^ 2) fun x hx ↦ by rw [hyc, hx]; simp).trans
      (sum_congr rfl fun l _ ↦ by rw [hyc, hy1])
  have h3 : ∀ l : E → R, hoppingPart 𝓗 y (lift l) = (∑ k, registerHop c w k f) l := fun l ↦ by
    rw [h.hoppingPart_lift (R := R) (fun x hx e ↦ by
      by_contra h4
      exact hx (hy2 x fun ⟨l, hl⟩ ↦ h4 (hl ▸ (l e).2))) fun l ↦ (hy1 l).symm]
  have h4 : energy 𝓗.diag (hoppingPart 𝓗) y = z.re * ‖y‖ ^ 2 := by
    rw [energy, lp.inner_eq_tsum, hsum (fun x ↦ 𝓗.diag x * ‖y x‖ ^ 2) (fun x hx ↦ by
        rw [hyc, hx]; simp), hsum (fun x ↦ inner ℂ (y x) (hoppingPart 𝓗 y x)) (fun x hx ↦ by
        rw [hyc, hx]; simp), Complex.re_sum, ← sum_add_distrib, h2, mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    have h5 := congrFun hz l
    rw [ClusterAlgebra.add_apply, ← h3, ClusterAlgebra.weight_apply,
      ClusterAlgebra.smul_apply] at h5
    rw [hyc, hy1, h.diag]
    have h6 : hoppingPart 𝓗 y (lift l) = z * f l - (registerDiag φ l : ℂ) * f l := by
      linear_combination h5
    rw [h6, RCLike.inner_apply, sub_mul, mul_assoc, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul,
      Complex.ofReal_re]
    simp only [registerDiag, lift_apply]
    ring
  rw [h4] at h1
  have h5 : 0 < ‖y‖ ^ 2 := by
    have h6 : ∃ l, f l ≠ 0 := by
      by_contra h7
      push Not at h7
      exact hf0 (ClusterAlgebra.ext h7)
    obtain ⟨l, hl⟩ := h6
    rw [h2]
    exact sum_pos' (fun _ _ ↦ by positivity) ⟨l, mem_univ _, by positivity⟩
  exact le_of_mul_le_mul_right h1 h5

omit [DecidableEq E] in
/-- **The energy of a sector at strong coupling.** Let `D` be a homomorphism that the shifts `w_k`
do not change, `φ(0) = 0` and `φ ≥ Δ` off zero, let every shift change at most `k₀` of the variables
and every variable be changed by at most `n` of the shifts, and `4 (k₀ + 2) e n c < Δ`. The least
energy of the states with `D l = q ≠ 0` exceeds that of the states with `D l = 0` by at least the
minimum of `Σ_{e : l_e ≠ 0} (φ(l_e) - 4 e n c)` over the `l` with `D l = q`. -/
theorem IsFluxSystem.add_le_groundEnergy_sector (h : IsFluxSystem 𝓗 φ c w)
    (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b)
    (hΔ : 0 < Δ) {n k₀ : ℕ} (hk₀ : 0 < k₀) (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (hD : ∀ k, D (w k) = 0) {q : H} (hq : q ≠ 0)
    (hne : {x | D x = q}.Nonempty) {m : ℝ}
    (hm : ∀ x, D x = q → m ≤ ∑ e, if x e = 0 then 0 else φ (x e) - 4 * Real.exp 1 * n * c) :
    𝓗.groundEnergy {x | D x = 0} + m ≤ 𝓗.groundEnergy {x | D x = q} := by
  classical
  have hφ' : ∀ b, 0 ≤ φ b := fun b ↦ by
    by_cases hb : b = 0
    · rw [hb, hφ0]
    · exact hΔ.le.trans (hφ b hb)
  refine le_groundEnergy hne fun y hy ↦ ?_
  by_cases hy0 : y = 0
  · simp [hy0, energy]
  -- a register that contains the state
  set R : Finset G := insert 0 (hy.1.toFinset.biUnion fun x ↦ univ.image x) with hR
  have hR0 : Fact ((0 : G) ∈ R) := ⟨mem_insert_self _ _⟩
  have hyR : y ∈ trialStates (registerSector R D q) :=
    ⟨hy.1, fun x hx ↦ ⟨fun e ↦ mem_insert_of_mem (mem_biUnion.2 ⟨x, hy.1.mem_toFinset.2 hx,
      mem_image_of_mem x (mem_univ e)⟩), hy.2 hx⟩⟩
  have hneR : (registerSector (E := E) R D q).Nonempty := by
    by_contra h1
    rw [Set.not_nonempty_iff_eq_empty] at h1
    refine hy0 (lp.ext (funext fun x ↦ ?_))
    by_contra h2
    exact absurd (hyR.2 h2) (h1 ▸ Set.notMem_empty x)
  refine le_trans ?_ (groundEnergy_mul_le (d₀ := 0) (h.zero_le_diag hφ') _ hyR)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  -- the two eigenvectors
  have hsys := isClusterSystem_register (R := R) (D := D) hc hφ0 hφ hΔ hk₀ hk hn hsmall hD
  obtain ⟨s, hs, hF⟩ := hsys.exists_clusterMap_eq
  obtain ⟨f, hf0, hfq, hfE⟩ := h.exists_register_eigenvector (R := R) hd hD hneR
  have hexp0 : NormedSpace.exp s ≠ 0 := fun h0 ↦ by
    have h1 : NormedSpace.exp (-s) * NormedSpace.exp s = 1 := by
      rw [← NormedSpace.exp_add, neg_add_cancel, NormedSpace.exp_zero]
    rw [h0, mul_zero] at h1
    simpa using congrArg norm h1
  have h1 : 𝓗.groundEnergy {x | D x = 0} ≤
      ((∑ i, NormedSpace.exp (-s) * registerHop c w i (NormedSpace.exp s)) 0).re :=
    h.groundEnergy_le_re hφ' hexp0 (fun l hl ↦ hsys.exp_mem_neutral hs.neutral l hl)
      (hsys.weight_add_sum_exp hs hF)
  rcases hsys.eq_smul_or_exists hs hF hfE with ⟨a, ha⟩ | ⟨l, _, hl, hE⟩
  · exfalso
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hf0 (by rw [ha, zero_smul])
    obtain ⟨l, hl⟩ : ∃ l, f l ≠ 0 := by
      by_contra h2
      push Not at h2
      exact hf0 (ClusterAlgebra.ext h2)
    have h2 := hfq l hl
    rw [ha, ClusterAlgebra.smul_apply] at hl
    exact hq (h2.symm.trans (hsys.exp_mem_neutral hs.neutral l (right_ne_zero_of_mul hl)))
  · have hlq : D (lift l) = q := by
      rw [ClusterAlgebra.mul_apply] at hl
      obtain ⟨A, _, h2⟩ := exists_ne_zero_of_sum_ne_zero hl
      have h3 := hsys.exp_mem_neutral (neg_mem hs.neutral) _ (left_ne_zero_of_mul h2)
      rw [lift_eq_add A l, map_add, h3, zero_add]
      exact hfq _ (right_ne_zero_of_mul h2)
    have h2 := hm _ hlq
    rw [registerDiag_sub_eq hφ0, Complex.sub_re, Complex.ofReal_re] at hE
    change _ ≤ 𝓗.groundEnergy _
    linarith

/-! ### The upper bound -/

omit [DecidableEq E] [DecidableEq G] in
/-- **The energy of a sector is at most that of a classical configuration**, at every coupling. Let
`φ(0) = 0`, `φ ≥ 0` and `φ(a + b) + φ(a - b) ≤ 2 φ(a) + 2 φ(b)`, for example `φ(z) = z²` or
`φ(z) = 1 - cos(2πz/N)`. Then for every configuration `x` the least energy of the states with
`D l = D x` is at most that of the states with `D l = 0` plus `Σ_e φ(x_e)`. -/
theorem IsFluxSystem.groundEnergy_sector_le (h : IsFluxSystem 𝓗 φ c w) (hφ0 : φ 0 = 0)
    (hφ : ∀ b, 0 ≤ φ b) (hφ2 : ∀ a b, φ (a + b) + φ (a - b) ≤ 2 * φ a + 2 * φ b) (D : (E → G) →+ H)
    (x : E → G) :
    𝓗.groundEnergy {l | D l = D x} ≤ 𝓗.groundEnergy {l | D l = 0} + ∑ e, φ (x e) := by
  have heven : ∀ b, φ (-b) = φ b := fun b ↦ by
    have h1 := hφ2 0 b
    have h2 := hφ2 0 (-b)
    rw [zero_add, zero_sub, hφ0] at h1
    rw [zero_add, zero_sub, hφ0, neg_neg] at h2
    linarith
  rw [← sub_le_iff_le_add]
  refine le_groundEnergy ⟨0, map_zero D⟩ fun y hy ↦ ?_
  rw [h.energy_eq]
  set Φ : (E → G) → ℝ := fun l ↦ ∑ e, φ (l e) with hΦ
  have hΦ2 : ∀ l, Φ (l + x) + Φ (l - x) ≤ 2 * Φ l + 2 * ∑ e, φ (x e) := fun l ↦ by
    simp only [hΦ, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun e _ ↦ hφ2 _ _
  have hΦe : ∀ l, Φ (-l) = Φ l := fun l ↦ sum_congr rfl fun e _ ↦ heven _
  have hs : ∀ F : (E → G) → ℝ, Summable fun l ↦ F l * ‖y l‖ ^ 2 := fun F ↦
    summable_of_hasFiniteSupport (hy.1.subset fun l hl h ↦ hl (by simp [h]))
  -- the state translated by `x`
  have h1 := h.groundEnergy_mul_tsum_le hφ (S := {l | D l = D x}) (y := fun l ↦ y (l - x))
    (hy.1.preimage (sub_left_injective.injOn)) fun l hl ↦ by
      have h2 : D (l - x) = 0 := hy.2 hl
      rwa [map_sub, sub_eq_zero] at h2
  -- the reflected state translated by `x`
  have h2 := h.groundEnergy_mul_tsum_le hφ (S := {l | D l = D x}) (y := fun l ↦ y (x - l))
    (hy.1.preimage (sub_right_injective.injOn)) fun l hl ↦ by
      have h2 : D (x - l) = 0 := hy.2 hl
      rw [map_sub, sub_eq_zero] at h2
      exact h2.symm
  have n1 : ∑' l, ‖y (l - x)‖ ^ 2 = ∑' l, ‖y l‖ ^ 2 :=
    (Equiv.subRight x).tsum_eq fun l ↦ ‖y l‖ ^ 2
  have n2 : ∑' l, ‖y (x - l)‖ ^ 2 = ∑' l, ‖y l‖ ^ 2 :=
    (Equiv.subLeft x).tsum_eq fun l ↦ ‖y l‖ ^ 2
  have d1 : ∑' l, Φ l * ‖y (l - x)‖ ^ 2 = ∑' l, Φ (l + x) * ‖y l‖ ^ 2 := by
    rw [← (Equiv.subRight x).tsum_eq fun l ↦ Φ (l + x) * ‖y l‖ ^ 2]
    exact tsum_congr fun l ↦ by rw [Equiv.subRight_apply, sub_add_cancel]
  have d2 : ∑' l, Φ l * ‖y (x - l)‖ ^ 2 = ∑' l, Φ (l - x) * ‖y l‖ ^ 2 := by
    rw [← (Equiv.subLeft x).tsum_eq fun l ↦ Φ (l - x) * ‖y l‖ ^ 2]
    exact tsum_congr fun l ↦ by
      rw [Equiv.subLeft_apply, sub_sub_cancel_left, hΦe]
  have t1 : ∀ u : E → G, ∑' l, conj (y (l - x)) * y (l + u - x) = ∑' l, conj (y l) * y (l + u) :=
    fun u ↦ by
      rw [← (Equiv.subRight x).tsum_eq fun l ↦ conj (y l) * y (l + u)]
      exact tsum_congr fun l ↦ by rw [Equiv.subRight_apply, sub_add_eq_add_sub]
  have t2 : ∀ u : E → G, (∑' l, conj (y (x - l)) * y (x - (l + u))).re =
      (∑' l, conj (y l) * y (l + u)).re := fun u ↦ by
    have h3 : ∑' l, conj (y (x - l)) * y (x - (l + u)) = ∑' l, conj (y l) * y (l - u) := by
      rw [← (Equiv.subLeft x).tsum_eq fun l ↦ conj (y l) * y (l - u)]
      exact tsum_congr fun l ↦ by rw [Equiv.subLeft_apply, sub_sub]
    have h4 : ∑' l, conj (y l) * y (l - u) = conj (∑' l, conj (y l) * y (l + u)) := by
      rw [Complex.conj_tsum, ← (Equiv.addRight u).tsum_eq fun l ↦ conj (y l) * y (l - u)]
      exact tsum_congr fun l ↦ by
        rw [Equiv.coe_addRight, add_sub_cancel_right, map_mul, Complex.conj_conj, mul_comm]
    rw [h3, h4, Complex.conj_re]
  rw [n1, d1] at h1
  rw [n2, d2] at h2
  simp only [t1] at h1
  simp only [t2] at h2
  have h3 : ∑' l, Φ (l + x) * ‖y l‖ ^ 2 + ∑' l, Φ (l - x) * ‖y l‖ ^ 2 ≤
      2 * ∑' l, Φ l * ‖y l‖ ^ 2 + 2 * (∑ e, φ (x e)) * ∑' l, ‖y l‖ ^ 2 := by
    have h5 := hs fun _ ↦ 2 * ∑ e, φ (x e)
    rw [← (hs _).tsum_add (hs _), ← tsum_mul_left, ← tsum_mul_left,
      ← ((hs Φ).mul_left 2).tsum_add h5]
    refine Summable.tsum_le_tsum (fun l ↦ ?_) ((hs _).add (hs _)) (((hs Φ).mul_left 2).add h5)
    have h4 := mul_le_mul_of_nonneg_right (hΦ2 l) (sq_nonneg ‖y l‖)
    linarith
  rw [← tsum_norm_sq, sub_mul]
  linarith

end FluxTail

end LGT
