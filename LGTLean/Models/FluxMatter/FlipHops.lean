/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.StrongCoupling
import LGTLean.Net.SchriefferWolff.VacuumConfigurations

/-!
# Hops as products of flips, and the vacuum energy at strong coupling

An abelian gauge theory with matter of two states at every vertex, on a finite lattice. A hop
between the ends of a link is written as a product of two flips of the occupations, a projection
and a shift of the flux, with any signs of the flips `F_v` such that `F_v F_w = κ F_w F_v` for
`v ≠ w`, `κ = ± 1` (`LGT.FluxMatter.IsFlipSign`). For `κ = -1` these are the Majorana operators
`ψ_v + ψ_v†` of fermions in an ordering of the vertices, for `κ = 1` hard-core bosons. The relation
is all that is used, so that the two kinds of matter have one proof.

**Locality for fermions.** The sign of a hop in the basis depends on the occupations of the
vertices between its ends, also of vertices far away. As an operator the hop is local: it is a
product of two flips, and commutes with the flips at the other vertices.

* `LGT.FluxMatter.isOutside_outsideOps` — the shifts of the fluxes and the flips outside a region
  create from the vacuum all configurations without excitations in the region.
* `LGT.FluxMatter.commute_flipTerms_of_disjoint` — terms with disjoint supports commute.
* `LGT.FluxMatter.abs_lowestEnergy_flipTerms_sub_le` — **the vacuum energy at strong coupling with
  an error proportional to the volume**, for any abelian group of fluxes and even electric energies
  with a gap.

*Source.* The method is that of Bravyi, DiVincenzo and Loss, arXiv:1105.0675, `thm:local`, line
1938; the constants are not in the source. The instances with fermions and hard-core bosons are in
`LGTLean.Models.FluxMatter.VacuumEnergy`.
-/

open scoped TensorProduct lp
open ManyBody Finset

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson PureFlux

variable {F : Type*} [AddCommGroup F] {V E : Type*} [Finite V] [Finite E] [DecidableEq V]

/-- The norm of the sum of two adjoint monomial operators on a basis vector that they map to
different basis vectors. -/
private theorem norm_add_apply_sq {κ' M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ' ℂ M} {A B : Module.End ℂ M} {a a' : κ' → ℂ} {σ σ' : κ' → κ'}
    (h : IsAdjointPair b A B a a' σ σ') {k : κ'} (hk : σ k ≠ σ' k) :
    ‖toL2 b ((A + B) (b k))‖ ^ 2 = ‖a k‖ ^ 2 + ‖a' k‖ ^ 2 := by
  classical
  have h1 : ∀ l, b.repr ((A + B) (b k)) l =
      (if σ k = l then a k else 0) + if σ' k = l then a' k else 0 := fun l ↦ by
    rw [LinearMap.add_apply, h.left, h.right]
    simp [Finsupp.single_apply]
  have h2 : (b.repr ((A + B) (b k))).support ⊆ {σ k, σ' k} := fun l hl ↦ by
    rw [Finsupp.mem_support_iff, h1] at hl
    rw [mem_insert, mem_singleton]
    by_contra h2
    push Not at h2
    exact hl (by rw [ite_eq_right h2.1.symm, ite_eq_right h2.2.symm, add_zero])
  rw [norm_toL2_sq _ _ h2, sum_pair hk, h1, h1]
  simp [hk, hk.symm]

/-! ### Flips of the occupations and shifts of the fluxes -/

/-- The occupation with the vertex `v` flipped. -/
def flipOcc (v : V) (occ : V → Bool) : V → Bool := Function.update occ v (!occ v)

omit [Finite V] in
theorem flipOcc_apply_of_ne {v w : V} (h : w ≠ v) (occ : V → Bool) : flipOcc v occ w = occ w :=
  Function.update_of_ne h _ _

omit [Finite V] in
theorem flipOcc_flipOcc_comm {v w : V} (h : v ≠ w) (occ : V → Bool) :
    flipOcc v (flipOcc w occ) = flipOcc w (flipOcc v occ) := by
  rw [flipOcc, flipOcc_apply_of_ne h, flipOcc, flipOcc, flipOcc_apply_of_ne h.symm, flipOcc,
    Function.update_comm h.symm]

/-- **The signs of the flips** `F_v |n⟩ = η_v(n) |n + v⟩`: unimodular, with `F_v` self-adjoint,
and `F_v F_w = κ F_w F_v` for `v ≠ w`, where `κ² = 1`. -/
structure IsFlipSign (η : V → (V → Bool) → ℂ) (κ : ℂ) : Prop where
  /-- The signs are unimodular. -/
  norm_eq v occ : ‖η v occ‖ = 1
  /-- The flips are self-adjoint. -/
  flip_self v occ : η v (flipOcc v occ) = star (η v occ)
  /-- The factor of an exchange is a sign. -/
  mul_self : κ * κ = 1
  /-- The exchange of two flips. -/
  exchange {v w} (h : v ≠ w) occ :
    η v (flipOcc w occ) * η w occ = κ * (η w (flipOcc v occ) * η v occ)

/-- The shift of the fluxes by `w`. -/
def fluxShift (w : E → F) : Module.End ℂ (StateSpace ℂ F V E) :=
  (configBasis F V E).constr ℂ fun q ↦ configBasis F V E (q.1, q.2 + w)

/-- The flip of the occupation of a vertex with the sign `η`. -/
def flip (η : V → (V → Bool) → ℂ) (v : V) : Module.End ℂ (StateSpace ℂ F V E) :=
  (configBasis F V E).constr ℂ fun q ↦ η v q.1 • configBasis F V E (flipOcc v q.1, q.2)

/-- The projection onto the states with `y` occupied and `x` empty. -/
def hopProj (x y : V) : Module.End ℂ (StateSpace ℂ F V E) :=
  (configBasis F V E).constr ℂ fun q ↦ hopAmp ℂ x y q.1 • configBasis F V E q

variable {η : V → (V → Bool) → ℂ} {κ : ℂ}

omit [DecidableEq V] in
theorem fluxShift_basis (w : E → F) (q : Config F V E) :
    fluxShift w (configBasis F V E q) = configBasis F V E (q.1, q.2 + w) :=
  (configBasis F V E).constr_basis ℂ _ q

omit [AddCommGroup F] in
theorem flip_basis (v : V) (q : Config F V E) :
    flip η v (configBasis F V E q) = η v q.1 • configBasis F V E (flipOcc v q.1, q.2) :=
  (configBasis F V E).constr_basis ℂ _ q

omit [AddCommGroup F] [DecidableEq V] in
theorem hopProj_basis (x y : V) (q : Config F V E) :
    hopProj x y (configBasis F V E q) = hopAmp ℂ x y q.1 • configBasis F V E q :=
  (configBasis F V E).constr_basis ℂ _ q

omit [DecidableEq V] in
theorem commute_fluxShift (w w' : E → F) :
    Commute (fluxShift (V := V) w) (fluxShift w') :=
  (configBasis F V E).ext fun q ↦ by
    simp only [mul_apply_eq_comp, fluxShift_basis, add_right_comm]

theorem commute_fluxShift_flip (w : E → F) (v : V) : Commute (fluxShift w) (flip η v) :=
  (configBasis F V E).ext fun q ↦ by
    simp only [mul_apply_eq_comp, fluxShift_basis, flip_basis, map_smul]

omit [DecidableEq V] in
theorem commute_fluxShift_hopProj (w : E → F) (x y : V) :
    Commute (fluxShift w) (hopProj x y) :=
  (configBasis F V E).ext fun q ↦ by
    simp only [mul_apply_eq_comp, fluxShift_basis, hopProj_basis, map_smul]

omit [AddCommGroup F] [DecidableEq V] in
theorem commute_hopProj (x y x' y' : V) :
    Commute (hopProj (F := F) (E := E) x y) (hopProj x' y') :=
  (configBasis F V E).ext fun q ↦ by
    simp only [mul_apply_eq_comp, hopProj_basis, map_smul, smul_smul, mul_comm]

omit [AddCommGroup F] in
theorem commute_flip_hopProj {v x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    Commute (flip (F := F) (E := E) η v) (hopProj x y) :=
  (configBasis F V E).ext fun q ↦ by
    simp only [mul_apply_eq_comp, hopProj_basis, flip_basis, map_smul, smul_smul, hopAmp,
      flipOcc_apply_of_ne hx, flipOcc_apply_of_ne hy, mul_comm]

omit [AddCommGroup F] in
theorem flip_mul_flip (hη : IsFlipSign η κ) {v w : V} (h : v ≠ w) :
    flip (F := F) (E := E) η v * flip η w = κ • (flip η w * flip η v) :=
  (configBasis F V E).ext fun q ↦ by
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, flip_basis, map_smul, smul_smul]
    rw [mul_comm (η w q.1), hη.exchange h, flipOcc_flipOcc_comm h, mul_comm (η v q.1)]

omit [AddCommGroup F] in
/-- A pair of flips commutes with a third one. -/
theorem commute_flip_mul_flip (hη : IsFlipSign η κ) {v x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    Commute (flip (F := F) (E := E) η v) (flip η x * flip η y) := by
  rw [Commute, SemiconjBy, ← mul_assoc, flip_mul_flip hη hx.symm, smul_mul_assoc, mul_assoc,
    flip_mul_flip hη hy.symm, mul_smul_comm, smul_smul, hη.mul_self, one_smul, mul_assoc]

/-- **A hop from `y` to `x`** with a shift of the fluxes, as a product of flips. -/
def hop (η : V → (V → Bool) → ℂ) (x y : V) (w : E → F) : Module.End ℂ (StateSpace ℂ F V E) :=
  flip η x * flip η y * hopProj x y * fluxShift w

theorem commute_fluxShift_hop (w w' : E → F) (x y : V) : Commute (fluxShift w) (hop η x y w') :=
  (((commute_fluxShift_flip w x).mul_right (commute_fluxShift_flip w y)).mul_right
    (commute_fluxShift_hopProj w x y)).mul_right (commute_fluxShift w w')

theorem commute_flip_hop (hη : IsFlipSign η κ) {v x y : V} (hx : x ≠ v) (hy : y ≠ v)
    (w : E → F) : Commute (flip η v) (hop η x y w) :=
  ((commute_flip_mul_flip hη hx hy).mul_right (commute_flip_hopProj hx hy)).mul_right
    (commute_fluxShift_flip w v).symm

/-- **Hops between disjoint pairs of vertices commute.** -/
theorem commute_hop (hη : IsFlipSign η κ) {x y x' y' : V} (hxx : x ≠ x') (hxy : x ≠ y')
    (hyx : y ≠ x') (hyy : y ≠ y') (w w' : E → F) :
    Commute (hop η x y w) (hop η x' y' w') :=
  (((commute_flip_hop hη hxx.symm hxy.symm w').mul_left
    (commute_flip_hop hη hyx.symm hyy.symm w')).mul_left
      (((commute_flip_hopProj hxx hyx).symm.mul_right
        (commute_flip_hopProj hxy hyy).symm).mul_right (commute_hopProj x y x' y') |>.mul_right
          (commute_fluxShift_hopProj w' x y).symm)).mul_left (commute_fluxShift_hop w w' x' y')

theorem hop_basis (x y : V) (w : E → F) (q : Config F V E) :
    hop η x y w (configBasis F V E q) =
      (hopAmp ℂ x y q.1 * (η x (flipOcc y q.1) * η y q.1)) •
        configBasis F V E (flipOcc x (flipOcc y q.1), q.2 + w) := by
  simp only [hop, mul_apply_eq_comp, fluxShift_basis, hopProj_basis, flip_basis, map_smul,
    smul_smul]
  congr 1
  ring

omit [Finite V] in
theorem flipOcc_flipOcc_eq_hopCfg {x y : V} (hxy : x ≠ y) {occ : V → Bool}
    (h : hopAmp ℂ x y occ ≠ 0) : flipOcc x (flipOcc y occ) = hopCfg x y occ := by
  obtain ⟨hy, hx⟩ := hopAmp_ne_zero h
  rw [flipOcc, flipOcc_apply_of_ne hxy, flipOcc, hy, hx]
  rfl

/-- A hop on the basis, with the occupation of the hop. -/
theorem hop_basis_hopCfg {x y : V} (hxy : x ≠ y) (w : E → F) (q : Config F V E) :
    hop η x y w (configBasis F V E q) = (η x (flipOcc y q.1) * η y q.1 * hopAmp ℂ x y q.1) •
      configBasis F V E (hopCfg x y q.1, q.2 + w) := by
  rw [hop_basis, mul_comm (hopAmp ℂ x y q.1)]
  by_cases h : hopAmp ℂ x y q.1 = 0
  · rw [h, mul_zero, zero_smul, zero_smul]
  · rw [flipOcc_flipOcc_eq_hopCfg hxy h]

/-! ### The operators outside a region -/

/-- The excitations of a configuration relative to the occupation `o` and no flux: a vertex is
excited if its occupation differs from `o`, a link if it has flux. -/
def excited (o : V → Bool) : V ⊕ E → Config F V E → Prop :=
  Sum.elim (fun v q ↦ q.1 v ≠ o v) fun e q ↦ q.2 e ≠ 0

/-- The shifts of the fluxes and the flips of the occupations outside the region `Z`. -/
def outsideOps (η : V → (V → Bool) → ℂ) (Z : Finset (V ⊕ E)) :
    Set (Module.End ℂ (StateSpace ℂ F V E)) :=
  {A | (∃ w : E → F, (∀ e, .inr e ∈ Z → w e = 0) ∧ fluxShift w = A) ∨
    ∃ v, .inl v ∉ Z ∧ flip η v = A}

omit [DecidableEq V] in
theorem isL2Bounded_fluxShift (w : E → F) :
    IsL2Bounded (configBasis F V E) (fluxShift w) 1 :=
  isL2Bounded_of_basis (a := fun _ ↦ 1) (σ := fun q ↦ (q.1, q.2 + w))
    (fun q ↦ by rw [fluxShift_basis, one_smul])
    (fun q _ q' _ h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact Prod.ext h1 (add_right_cancel h2)) zero_le_one (by simp)

omit [Finite V] in
theorem flipOcc_flipOcc_self (v : V) (occ : V → Bool) : flipOcc v (flipOcc v occ) = occ := by
  simp [flipOcc]

omit [AddCommGroup F] in
theorem isL2Bounded_flip (hη : IsFlipSign η κ) (v : V) :
    IsL2Bounded (configBasis F V E) (flip η v) 1 :=
  isL2Bounded_of_basis (a := fun q : Config F V E ↦ η v q.1)
    (σ := fun q ↦ (flipOcc v q.1, q.2)) (fun q ↦ by rw [flip_basis])
    (fun q _ q' _ h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      refine Prod.ext ?_ h2
      have h3 := congrArg (flipOcc v) h1
      rwa [flipOcc_flipOcc_self, flipOcc_flipOcc_self] at h3)
    zero_le_one fun q ↦ (hη.norm_eq v q.1).le

/-- **The shifts and flips outside a region** create from the vacuum all configurations without
excitations in the region. -/
theorem isOutside_outsideOps (hη : IsFlipSign η κ) (o : V → Bool) :
    IsOutside (configBasis F V E) (excited o) (o, 0) (outsideOps η) where
  bounded := by
    rintro Z _ (⟨w, -, rfl⟩ | ⟨v, -, rfl⟩)
    · exact ⟨1, zero_le_one, isL2Bounded_fluxShift w⟩
    · exact ⟨1, zero_le_one, isL2Bounded_flip hη v⟩
  anti := by
    rintro Z Z' hZ _ (⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact .inl ⟨w, fun e he ↦ hw e (hZ he), rfl⟩
    · exact .inr ⟨v, fun h ↦ hv (hZ h), rfl⟩
  exc_iff := by
    rintro Z _ (⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩) l hl q j hj
    · rw [fluxShift_basis, Module.Basis.repr_self] at hj
      have h1 : j = (q.1, q.2 + w) := by
        by_contra h
        exact hj (Finsupp.single_eq_of_ne h)
      subst h1
      rcases l with v | e
      · rfl
      · simp only [excited, Sum.elim_inr, Pi.add_apply, hw e hl, add_zero]
    · rw [flip_basis, map_smul, Module.Basis.repr_self] at hj
      have h1 : j = (flipOcc v q.1, q.2) := by
        by_contra h
        refine hj ?_
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne h, smul_zero]
      subst h1
      rcases l with v' | e
      · have h2 : v' ≠ v := fun h ↦ hv (h ▸ hl)
        simp only [excited, Sum.elim_inl, flipOcc_apply_of_ne h2]
      · rfl
  mem_span Z q hq := by
    have := Fintype.ofFinite V
    -- the flips create every occupation, up to a phase
    have h1 : ∀ S : Finset V, (∀ v ∈ S, .inl v ∉ Z) → ∃ A ∈ Submonoid.closure
        (outsideOps (F := F) η Z), ∃ a : ℂ, a ≠ 0 ∧ A (configBasis F V E (o, 0)) =
          a • configBasis F V E ((fun v ↦ if v ∈ S then !o v else o v), 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact fun _ ↦ ⟨1, one_mem _, 1, one_ne_zero, by simp⟩
      | insert v S hv ih =>
        intro hS
        obtain ⟨A, hA, a, ha, hAa⟩ := ih fun v' h ↦ hS v' (mem_insert_of_mem h)
        refine ⟨flip η v * A, mul_mem (Submonoid.subset_closure
          (.inr ⟨v, hS v (mem_insert_self _ _), rfl⟩)) hA,
          a * η v fun v' ↦ if v' ∈ S then !o v' else o v',
          mul_ne_zero ha (norm_ne_zero_iff.mp (by rw [hη.norm_eq]; exact one_ne_zero)), ?_⟩
        rw [mul_apply_eq_comp, hAa, map_smul, flip_basis, smul_smul]
        congr 2
        refine Prod.ext (funext fun v' ↦ ?_) rfl
        by_cases h : v' = v
        · subst h
          simp [flipOcc, hv]
        · simp [flipOcc, h]
    obtain ⟨A, hA, a, ha, hAa⟩ := h1 (univ.filter fun v ↦ q.1 v ≠ o v) fun v hv h ↦
      hq _ h (mem_filter.mp hv).2
    have h2 : configBasis F V E q = a⁻¹ •
        (fluxShift q.2 * A : Module.End ℂ (StateSpace ℂ F V E)) (configBasis F V E (o, 0)) := by
      rw [mul_apply_eq_comp, hAa, map_smul, fluxShift_basis, smul_smul, inv_mul_cancel₀ ha,
        one_smul, zero_add]
      congr 1
      refine Prod.ext (funext fun v ↦ ?_) rfl
      by_cases h : q.1 v = o v
      · simp [h]
      · simp only [mem_filter, mem_univ, true_and, ne_eq, h, not_false_eq_true, ite_true]
        exact Bool.eq_not.mpr h
    rw [h2]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, mul_mem
      (Submonoid.subset_closure (.inl ⟨q.2, fun e he ↦ ?_, rfl⟩)) hA, rfl⟩)
    exact not_not.mp (hq _ he)

/-! ### The energies -/

section Energy

variable {V E : Type*} [Fintype V] [Fintype E] (f : E → F → ℝ) (m : V → ℝ)

/-- The energy of a configuration above the vacuum is a sum over the excited vertices and links. -/
theorem diagEnergy_eq (q : Config F V E) :
    diagEnergy f m q = ∑ e, f e 0 + ∑ v, min (m v) 0 +
      (∑ e, (f e (q.2 e) - f e 0) + ∑ v, if q.1 v = vacuumOcc m v then 0 else |m v|) := by
  rw [diagEnergy, massEnergy_eq, sum_sub_distrib]
  ring

theorem diagEnergy_vacuum :
    diagEnergy f m (vacuumOcc m, 0) = ∑ e, f e 0 + ∑ v, min (m v) 0 := by
  rw [diagEnergy_eq]
  simp

/-- **The vacuum configuration** of electric energies with the gap `Δ` on every link and masses at
least `Δ`. -/
theorem isVacuumConfig_diagEnergy {Δ : ℝ} (hΔ : 0 ≤ Δ) (hf : ∀ e l, l ≠ 0 → f e 0 + Δ ≤ f e l)
    (hm : ∀ v, Δ ≤ |m v|) :
    IsVacuumConfig (diagEnergy f m) (excited (vacuumOcc m)) (vacuumOcc m, 0) Δ where
  add_le q s hs := by
    classical
    rw [diagEnergy_vacuum, diagEnergy_eq]
    set c : V ⊕ E → ℝ := Sum.elim (fun v ↦ if q.1 v = vacuumOcc m v then 0 else |m v|)
      fun e ↦ f e (q.2 e) - f e 0
    have h0 : ∀ a, 0 ≤ c a := by
      rintro (v | e)
      · change 0 ≤ if q.1 v = vacuumOcc m v then 0 else |m v|
        split_ifs <;> positivity
      · change 0 ≤ f e (q.2 e) - f e 0
        by_cases h : q.2 e = 0
        · rw [h, sub_self]
        · linarith [hf e _ h]
    have h1 : ∀ a ∈ s, Δ ≤ c a := by
      rintro (v | e) ha
      · change Δ ≤ if q.1 v = vacuumOcc m v then 0 else |m v|
        rw [ite_eq_right (hs _ ha)]
        exact hm v
      · change Δ ≤ f e (q.2 e) - f e 0
        linarith [hf e _ (hs _ ha)]
    have h2 : Δ * #s ≤ ∑ a, c a := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum h1).trans (sum_le_univ_sum_of_nonneg h0)
    rw [Fintype.sum_sum_type, add_comm (∑ v, _)] at h2
    linarith!
  vacuum := by rintro (v | e) <;> simp [excited]
  unique q h := Prod.ext (funext fun v ↦ not_not.mp (h (.inl v)))
    (funext fun e ↦ not_not.mp (h (.inr e)))

/-- The energy created by a hop on a link that is in the vacuum. -/
theorem diagEnergy_hop [DecidableEq V] [DecidableEq E] {x y : V} (hxy : x ≠ y) {q : Config F V E}
    (hx : q.1 x = vacuumOcc m x) (hy : q.1 y = vacuumOcc m y) (h : hopAmp ℂ x y q.1 ≠ 0) {e : E}
    (he : q.2 e = 0) (w : F) :
    diagEnergy f m (hopCfg x y q.1, q.2 + Pi.single e w) =
      diagEnergy f m q + (f e w - f e 0 + (|m x| + |m y|)) := by
  obtain ⟨h1, h2⟩ := hopAmp_ne_zero h
  have h3 : ∑ e', (f e' ((q.2 + Pi.single e w : E → F) e') - f e' 0) =
      ∑ e', (f e' (q.2 e') - f e' 0) + (f e w - f e 0) := by
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single e]
    · rw [Pi.add_apply, he, zero_add, Pi.single_eq_same]
      ring
    · intro e' _ h4
      rw [Pi.add_apply, Pi.single_eq_of_ne h4, add_zero, sub_self]
    · simp
  have h4 : ∀ v, (if hopCfg x y q.1 v = vacuumOcc m v then 0 else |m v|) =
      (if q.1 v = vacuumOcc m v then 0 else |m v|) +
        ((if v = x then |m x| else 0) + if v = y then |m y| else 0) := fun v ↦ by
    by_cases hvx : v = x
    · subst hvx
      rw [← hx]
      simp [hopCfg, h2, hxy]
    · by_cases hvy : v = y
      · subst hvy
        rw [← hy]
        simp [hopCfg, hxy.symm, h1]
      · simp [hopCfg, hvx, hvy]
  rw [diagEnergy_eq, diagEnergy_eq, h3, sum_congr rfl fun v _ ↦ h4 v, sum_add_distrib,
    sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  ring

end Energy

/-! ### The terms of the Hamiltonian -/

section Terms

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (f : E → F → ℝ) (m : V → ℝ) (t : E → ℂ) {η : V → (V → Bool) → ℂ} {κ : ℂ}

/-- The hops along and against every link, as products of flips. -/
def flipHops (η : V → (V → Bool) → ℂ) :
    (E → Module.End ℂ (StateSpace ℂ F V E)) × (E → Module.End ℂ (StateSpace ℂ F V E)) :=
  (fun e ↦ hop η (Λ.src e) (Λ.dst e) (Pi.single e u),
    fun e ↦ hop η (Λ.dst e) (Λ.src e) (-Pi.single e u))

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem add_single_eq_update (l : E → F) (e : E) (w : F) :
    l + Pi.single e w = Function.update l e (l e + w) := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp
  · simp [h]

/-- The two hops of a link are adjoint. -/
theorem isAdjointPair_flipHops (hη : IsFlipSign η κ) (e : E) (he : Λ.src e ≠ Λ.dst e) :
    IsAdjointPair (configBasis F V E) ((flipHops u Λ η).1 e) ((flipHops u Λ η).2 e)
      (fun q ↦ η (Λ.src e) (flipOcc (Λ.dst e) q.1) * η (Λ.dst e) q.1 *
        hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
      (fun q ↦ η (Λ.dst e) (flipOcc (Λ.src e) q.1) * η (Λ.src e) q.1 *
        hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
      (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + u)))
      (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - u))) := by
  have key : ∀ {x y : V}, x ≠ y → ∀ occ, hopAmp ℂ x y occ ≠ 0 →
      η y (flipOcc x (hopCfg x y occ)) * η x (hopCfg x y occ) =
        star (η x (flipOcc y occ) * η y occ) := fun hxy occ h ↦ by
    rw [← flipOcc_flipOcc_eq_hopCfg hxy h, flipOcc_flipOcc_self, hη.flip_self, hη.flip_self,
      star_mul']
    ring
  refine isAdjointPair_hopping u Λ e he
    (ε := fun occ ↦ η (Λ.src e) (flipOcc (Λ.dst e) occ) * η (Λ.dst e) occ)
    (ε' := fun occ ↦ η (Λ.dst e) (flipOcc (Λ.src e) occ) * η (Λ.src e) occ)
    (fun occ l ↦ ?_) (fun occ l ↦ ?_) (key he) (key he.symm)
  · have h := hop_basis_hopCfg (η := η) he (Pi.single e u) ((occ, l) : Config F V E)
    rw [configBasis_apply, configBasis_apply] at h
    exact h.trans (by rw [add_single_eq_update])
  · have h := hop_basis_hopCfg (η := η) he.symm (-Pi.single e u) ((occ, l) : Config F V E)
    rw [configBasis_apply, configBasis_apply] at h
    exact h.trans (by rw [← Pi.single_neg, add_single_eq_update, ← sub_eq_add_neg])

/-- The support of a term: a hop acts on a link and its two ends, a loop on the links with flux. -/
def flowSupport [DecidableEq F] : E ⊕ P → Finset (V ⊕ E) :=
  Sum.elim (fun e ↦ {.inl (Λ.src e), .inl (Λ.dst e), .inr e})
    fun p ↦ (univ.filter fun e ↦ (plaq p).2.flow e • u ≠ 0).map .inr

/-- The energy that a term creates from the vacuum. -/
def flowEnergy : E ⊕ P → ℝ :=
  Sum.elim (fun e ↦ f e u - f e 0 + (|m (Λ.src e)| + |m (Λ.dst e)|))
    fun p ↦ ∑ e, (f e ((plaq p).2.flow e • u) - f e 0)

/-- The energy of the vacuum to second order for general electric energies: the electric and mass
energy of the vacuum, the virtual pairs on the links between masses of opposite sign, and the
virtual flux loops. -/
def secondOrderEnergyOf [Fintype P] : ℝ :=
  ∑ e, f e 0 + ∑ v, min (m v) 0 -
    ((∑ e, if m (Λ.src e) * m (Λ.dst e) < 0 then
        ‖t e‖ ^ 2 / (f e u - f e 0 + (|m (Λ.src e)| + |m (Λ.dst e)|)) else 0) +
      ∑ p, 2 * ‖β p‖ ^ 2 / ∑ e, (f e ((plaq p).2.flow e • u) - f e 0))

/-- The terms of the Hamiltonian for given signs of the flips. -/
abbrev flipTerms (η : V → (V → Bool) → ℂ) : E ⊕ P → Module.End ℂ (StateSpace ℂ F V E) :=
  flowTerms χ u hc Λ s plaq β t (flipHops u Λ η).1 (flipHops u Λ η).2

omit [Fintype V] [Fintype E] in
/-- A Wilson loop shifts the fluxes. -/
theorem wilsonLoop_eq_fluxShift [Finite V] [Finite E] {x : V} (p : Λ.Path x x) :
    (system χ u hc Λ s).wilsonLoop p = fluxShift fun e ↦ p.flow e • u := by
  exact (configBasis F V E).ext fun q ↦ by
    rw [(isAdjointPair_wilsonLoop χ u hc Λ s p).left, fluxShift_basis, one_smul]
    rfl

theorem flipTerms_inl (e : E) : flipTerms χ u hc Λ s plaq β t η (.inl e) =
    t e • (flipHops u Λ η).1 e + star (t e) • (flipHops u Λ η).2 e := rfl

theorem flipTerms_inr (p : P) : flipTerms χ u hc Λ s plaq β t η (.inr p) =
    β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
      star (β p) • (system χ u hc Λ s).wilsonLoop (plaq p).2.reverse := rfl

/-- **An operator that commutes with the shifts and with the hop on a link commutes with the
terms.** -/
theorem commute_flipTerms {A : Module.End ℂ (StateSpace ℂ F V E)}
    (h1 : ∀ w, Commute A (fluxShift w)) :
    ∀ a, (∀ e, a = .inl e → Commute A (hop η (Λ.src e) (Λ.dst e) (Pi.single e u)) ∧
      Commute A (hop η (Λ.dst e) (Λ.src e) (-Pi.single e u))) →
      Commute A (flipTerms χ u hc Λ s plaq β t η a) := by
  rintro (e | p) h
  · exact ((h e rfl).1.smul_right _).add_right ((h e rfl).2.smul_right _)
  · change Commute A (β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
      star (β p) • (system χ u hc Λ s).wilsonLoop (plaq p).2.reverse)
    rw [wilsonLoop_eq_fluxShift, wilsonLoop_eq_fluxShift]
    exact ((h1 _).smul_right _).add_right ((h1 _).smul_right _)

theorem fluxShift_commute_flipTerms (w : E → F) (a : E ⊕ P) :
    Commute (fluxShift w) (flipTerms χ u hc Λ s plaq β t η a) :=
  commute_flipTerms χ u hc Λ s plaq β t (commute_fluxShift w) a fun _ _ ↦
    ⟨commute_fluxShift_hop _ _ _ _, commute_fluxShift_hop _ _ _ _⟩

/-- **The configurations that a term creates**: a hop moves a particle between the ends of a link
and changes its flux by `± u`; a loop shifts the fluxes. -/
theorem repr_flipTerms_ne_zero (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hη : IsFlipSign η κ)
    {a : E ⊕ P} {q j : Config F V E}
    (h : (configBasis F V E).repr (flipTerms χ u hc Λ s plaq β t η a (configBasis F V E q)) j ≠ 0) :
    (∃ e, a = .inl e ∧ (hopAmp ℂ (Λ.src e) (Λ.dst e) q.1 ≠ 0 ∧
        j = (hopCfg (Λ.src e) (Λ.dst e) q.1, q.2 + Pi.single e u) ∨
      hopAmp ℂ (Λ.dst e) (Λ.src e) q.1 ≠ 0 ∧
        j = (hopCfg (Λ.dst e) (Λ.src e) q.1, q.2 + Pi.single e (-u)))) ∨
    ∃ p, a = .inr p ∧ (j = (q.1, q.2 + fun e ↦ (plaq p).2.flow e • u) ∨
      j = (q.1, q.2 - fun e ↦ (plaq p).2.flow e • u)) := by
  rcases a with e | p
  · refine .inl ⟨e, rfl, ?_⟩
    have h2 := (isAdjointPair_flipHops u Λ hη e (hloop e)).smul (t e)
    rw [flipTerms_inl] at h
    generalize t e • (flipHops u Λ η).1 e = A at h h2
    generalize star (t e) • (flipHops u Λ η).2 e = B at h h2
    rcases h2.of_repr_add_ne_zero h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact .inl ⟨right_ne_zero_of_mul (right_ne_zero_of_mul h1),
        Prod.ext rfl (add_single_eq_update _ _ _).symm⟩
    · exact .inr ⟨right_ne_zero_of_mul (right_ne_zero_of_mul h1),
        Prod.ext rfl ((congrArg _ (sub_eq_add_neg _ _)).trans (add_single_eq_update _ _ _).symm)⟩
  · refine .inr ⟨p, rfl, ?_⟩
    rw [flipTerms_inr] at h
    rcases ((isAdjointPair_wilsonLoop χ u hc Λ s (plaq p).2).smul (β p)).of_repr_add_ne_zero h with
      ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl rfl
    · exact .inr rfl

/-- **The norm of a hop on the vacuum**: `|t_e|` if the masses at the ends have opposite signs,
zero otherwise. -/
theorem norm_flipTerms_hop_sq (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hη : IsFlipSign η κ)
    (hm : ∀ v, m v ≠ 0) (e : E) :
    ‖toL2 (configBasis F V E) (flipTerms χ u hc Λ s plaq β t η (.inl e)
      (configBasis F V E (vacuumOcc m, 0)))‖ ^ 2 =
      if m (Λ.src e) * m (Λ.dst e) < 0 then ‖t e‖ ^ 2 else 0 := by
  have h := (isAdjointPair_flipHops u Λ hη e (hloop e)).smul (t e)
  rw [flipTerms_inl, norm_add_apply_sq h fun h1 ↦ ?_]
  · simp only [norm_mul, hη.norm_eq, norm_star, one_mul]
    have ho : ∀ v, vacuumOcc m v = decide (m v < 0) := fun _ ↦ rfl
    rcases lt_or_gt_of_ne (hm (Λ.src e)) with hs | hs <;>
      rcases lt_or_gt_of_ne (hm (Λ.dst e)) with hd | hd
    · rw [ite_eq_right (not_lt.mpr (mul_pos_of_neg_of_neg hs hd).le)]
      simp [hopAmp, ho, hs, hd]
    · rw [ite_eq_left (mul_neg_of_neg_of_pos hs hd)]
      simp [hopAmp, ho, hs, not_lt.mpr hd.le]
    · rw [ite_eq_left (mul_neg_of_pos_of_neg hs hd)]
      simp [hopAmp, ho, hd, not_lt.mpr hs.le]
    · rw [ite_eq_right (not_lt.mpr (mul_pos hs hd).le)]
      simp [hopAmp, ho, not_lt.mpr hs.le, not_lt.mpr hd.le]
  · have h2 := congrFun (congrArg Prod.fst h1) (Λ.src e)
    simp [hopCfg, hloop e] at h2

/-- The norm of a loop on the vacuum. -/
theorem norm_flipTerms_loop_sq {p : P} (hp : (fun e ↦ (plaq p).2.flow e • u) ≠
      -fun e ↦ (plaq p).2.flow e • u) (o : V → Bool) :
    ‖toL2 (configBasis F V E) (flipTerms χ u hc Λ s plaq β t η (.inr p)
      (configBasis F V E (o, 0)))‖ ^ 2 = 2 * ‖β p‖ ^ 2 := by
  have h := (isAdjointPair_wilsonLoop χ u hc Λ s (plaq p).2).smul (β p)
  rw [flipTerms_inr, norm_add_apply_sq h fun h1 ↦ ?_]
  · rw [mul_one, mul_one, norm_star, two_mul]
  · refine hp ?_
    have h2 := congrArg Prod.snd h1
    simp only [Pi.zero_apply, zero_add, zero_sub] at h2
    exact h2

/-- A configuration created from the vacuum by a term determines the term, and is not the
vacuum. -/
theorem eq_of_repr_flipTerms_ne_zero (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hη : IsFlipSign η κ) (hu : u ≠ 0)
    (hinj : Function.Injective (Sum.elim (fun p e ↦ (plaq p).2.flow e • u)
      fun p ↦ -fun e ↦ (plaq p).2.flow e • u : P ⊕ P → E → F)) (o : V → Bool) {a a' : E ⊕ P}
    {j : Config F V E}
    (h : (configBasis F V E).repr (flipTerms χ u hc Λ s plaq β t η a
      (configBasis F V E (o, 0))) j ≠ 0)
    (h' : j = (o, 0) ∨ (configBasis F V E).repr (flipTerms χ u hc Λ s plaq β t η a'
      (configBasis F V E (o, 0))) j ≠ 0) :
    j ≠ (o, 0) ∧ a = a' := by
  -- a hop changes the occupations and the flux of its link; a loop only its flux
  have key : ∀ {a : E ⊕ P}, (configBasis F V E).repr (flipTerms χ u hc Λ s plaq β t η a
      (configBasis F V E (o, 0))) j ≠ 0 →
      (∃ e, a = .inl e ∧ j.1 ≠ o ∧ ∀ e', j.2 e' ≠ 0 ↔ e' = e) ∨
      ∃ p, a = .inr p ∧ j.1 = o ∧ ∃ i : Bool, j.2 =
        (Sum.elim (fun p e ↦ (plaq p).2.flow e • u) fun p ↦ -fun e ↦ (plaq p).2.flow e • u :
          P ⊕ P → E → F) (if i then .inl p else .inr p) := by
    intro a h
    have hhop : ∀ {x y : V}, hopAmp ℂ x y o ≠ 0 → hopCfg x y o ≠ o := fun {x y} h h1 ↦ by
      have h2 := congrFun h1 x
      rw [(hopAmp_ne_zero h).2] at h2
      simp [hopCfg] at h2
    have hs : ∀ (e : E) (w : F), w ≠ 0 → ∀ e', (0 + Pi.single e w : E → F) e' ≠ 0 ↔ e' = e :=
      fun e w hw e' ↦ by
        rw [zero_add]
        by_cases h1 : e' = e
        · subst h1
          simp [hw]
        · simp [h1]
    rcases repr_flipTerms_ne_zero χ u hc Λ s plaq β t hloop hη h with
      ⟨e, rfl, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ | ⟨p, rfl, rfl | rfl⟩
    · exact .inl ⟨e, rfl, hhop h1, hs e u hu⟩
    · exact .inl ⟨e, rfl, hhop h1, hs e (-u) (neg_ne_zero.mpr hu)⟩
    · exact .inr ⟨p, rfl, rfl, true, zero_add _⟩
    · exact .inr ⟨p, rfl, rfl, false, zero_sub _⟩
  have hne : j ≠ (o, 0) := by
    rintro rfl
    rcases key h with ⟨e, -, h1, -⟩ | ⟨p, -, -, i, h1⟩
    · exact h1 rfl
    · have h2 : (.inl p : P ⊕ P) = .inr p := hinj (by
        cases i
        · have h3 : (0 : E → F) = -fun e ↦ (plaq p).2.flow e • u := h1
          change (fun e ↦ (plaq p).2.flow e • u) = -fun e ↦ (plaq p).2.flow e • u
          rw [← h3, ← neg_eq_zero.mp h3.symm]
        · have h3 : (0 : E → F) = fun e ↦ (plaq p).2.flow e • u := h1
          change (fun e ↦ (plaq p).2.flow e • u) = -fun e ↦ (plaq p).2.flow e • u
          rw [← h3, neg_zero])
      exact absurd h2 (by simp)
  refine ⟨hne, ?_⟩
  have h' := h'.resolve_left hne
  rcases key h with ⟨e, rfl, h1, h2⟩ | ⟨p, rfl, h1, i, h2⟩ <;>
    rcases key h' with ⟨e', rfl, h3, h4⟩ | ⟨p', rfl, h3, i', h4⟩
  · exact congrArg _ ((h4 e).mp ((h2 e).mpr rfl))
  · exact absurd h3 h1
  · exact absurd h1 h3
  · have h5 := hinj (h2.symm.trans h4)
    cases i <;> cases i' <;> simp_all

section DecidableF

variable [DecidableEq F]

/-- The operators outside the support of a term commute with it. -/
theorem commute_outsideOps_flipTerms (hη : IsFlipSign η κ) (a : E ⊕ P) :
    ∀ A ∈ outsideOps η (flowSupport u Λ plaq a),
      Commute A (flipTerms χ u hc Λ s plaq β t η a) := by
  rintro _ (⟨w, -, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact fluxShift_commute_flipTerms χ u hc Λ s plaq β t w a
  · refine commute_flipTerms χ u hc Λ s plaq β t (fun w ↦ (commute_fluxShift_flip w v).symm) a ?_
    rintro e rfl
    simp only [flowSupport, Sum.elim_inl, mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq,
      or_false, not_or] at hv
    exact ⟨commute_flip_hop hη (Ne.symm hv.1) (Ne.symm hv.2) _,
      commute_flip_hop hη (Ne.symm hv.2) (Ne.symm hv.1) _⟩

/-- Terms with disjoint supports commute. -/
theorem commute_flipTerms_of_disjoint (hη : IsFlipSign η κ) (a a' : E ⊕ P)
    (h : Disjoint (flowSupport u Λ plaq a) (flowSupport u Λ plaq a')) :
    Commute (flipTerms χ u hc Λ s plaq β t η a) (flipTerms χ u hc Λ s plaq β t η a') := by
  refine commute_flipTerms χ u hc Λ s plaq β t
    (fun w ↦ (fluxShift_commute_flipTerms χ u hc Λ s plaq β t w a).symm) a' ?_
  rintro e' rfl
  have h1 : ∀ x y w, Λ.src e' = x ∨ Λ.dst e' = x → Λ.src e' = y ∨ Λ.dst e' = y →
      Commute (flipTerms χ u hc Λ s plaq β t η a) (hop η x y w) := fun x y w hx hy ↦ by
    refine (commute_flipTerms χ u hc Λ s plaq β t
      (fun w' ↦ (commute_fluxShift_hop w' w x y).symm) a ?_).symm
    rintro e rfl
    have h2 : ∀ v v', Λ.src e' = v ∨ Λ.dst e' = v → Λ.src e = v' ∨ Λ.dst e = v' → v ≠ v' := by
      rintro v v' hv hv' rfl
      have h3 : (.inl v : V ⊕ E) ∈ flowSupport u Λ plaq (.inl e) := by
        rcases hv' with rfl | rfl <;> simp [flowSupport]
      have h4 : (.inl v : V ⊕ E) ∈ flowSupport u Λ plaq (.inl e') := by
        rcases hv with h5 | h5 <;> simp [flowSupport, h5]
      exact disjoint_left.mp h h3 h4
    exact ⟨commute_hop hη (h2 _ _ hx (.inl rfl)) (h2 _ _ hx (.inr rfl)) (h2 _ _ hy (.inl rfl))
        (h2 _ _ hy (.inr rfl)) _ _,
      commute_hop hη (h2 _ _ hx (.inr rfl)) (h2 _ _ hx (.inl rfl)) (h2 _ _ hy (.inr rfl))
        (h2 _ _ hy (.inl rfl)) _ _⟩
  exact ⟨h1 _ _ _ (.inl rfl) (.inr rfl), h1 _ _ _ (.inr rfl) (.inl rfl)⟩

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

include hloop

/-- A term does not change the excitations outside its support. -/
theorem excited_flipTerms_iff (hη : IsFlipSign η κ) (o : V → Bool) {a : E ⊕ P} {l : V ⊕ E}
    (hl : l ∉ flowSupport u Λ plaq a) {q j : Config F V E}
    (h : (configBasis F V E).repr (flipTerms χ u hc Λ s plaq β t η a (configBasis F V E q)) j ≠ 0) :
    excited o l j ↔ excited o l q := by
  have hcfg : ∀ {x y v : V}, v ≠ x → v ≠ y → hopCfg x y q.1 v = q.1 v := fun h1 h2 ↦ by
    simp [hopCfg, h1, h2]
  rcases repr_flipTerms_ne_zero χ u hc Λ s plaq β t hloop hη h with
    ⟨e, rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨p, rfl, rfl | rfl⟩ <;> rcases l with v | e' <;>
    simp only [flowSupport, Sum.elim_inl, Sum.elim_inr, mem_insert, mem_singleton, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, or_false, false_or, not_or, mem_map, mem_filter, mem_univ,
      true_and, Function.Embedding.inr_apply, exists_eq_right, and_false, not_false_eq_true,
      not_not, exists_false, ne_eq] at hl <;>
    simp only [excited, Sum.elim_inl, Sum.elim_inr]
  · rw [hcfg hl.1 hl.2]
  · rw [Pi.add_apply, Pi.single_eq_of_ne hl, add_zero]
  · rw [hcfg hl.2 hl.1]
  · rw [Pi.add_apply, Pi.single_eq_of_ne hl, add_zero]
  · rw [Pi.add_apply, hl, add_zero]
  · rw [Pi.sub_apply, hl, sub_zero]

/-- **The energy that a term creates** on a configuration that is the vacuum on its support. -/
theorem diagEnergy_flipTerms (hη : IsFlipSign η κ) (hfn : ∀ e l, f e (-l) = f e l) {a : E ⊕ P}
    {q j : Config F V E} (hq : ∀ l ∈ flowSupport u Λ plaq a, ¬excited (vacuumOcc m) l q)
    (h : (configBasis F V E).repr (flipTerms χ u hc Λ s plaq β t η a (configBasis F V E q)) j ≠ 0) :
    diagEnergy f m j = diagEnergy f m q + flowEnergy u Λ plaq f m a := by
  have hpl : ∀ (p : P) (l : E → F), (∀ e, l e = (plaq p).2.flow e • u ∨
      l e = -((plaq p).2.flow e • u)) → (∀ e, (plaq p).2.flow e • u ≠ 0 → q.2 e = 0) →
      diagEnergy f m (q.1, q.2 + l) = diagEnergy f m q + flowEnergy u Λ plaq f m (.inr p) := by
    intro p l hl h0
    rw [diagEnergy, diagEnergy, add_right_comm]
    congr 1
    rw [flowEnergy, Sum.elim_inr, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    change f e (q.2 e + l e) = _
    by_cases h1 : (plaq p).2.flow e • u = 0
    · have h2 : l e = 0 := by rcases hl e with h2 | h2 <;> simp [h2, h1]
      rw [h1, h2, add_zero, sub_self, add_zero]
    · rw [h0 e h1, zero_add, add_sub_cancel]
      rcases hl e with h2 | h2
      · rw [h2]
      · rw [h2, hfn]
  rcases repr_flipTerms_ne_zero χ u hc Λ s plaq β t hloop hη h with
    ⟨e, rfl, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ | ⟨p, rfl, h1⟩
  · exact diagEnergy_hop f m (hloop e) (not_not.mp (hq (.inl (Λ.src e)) (by simp [flowSupport])))
      (not_not.mp (hq (.inl (Λ.dst e)) (by simp [flowSupport]))) h1
      (not_not.mp (hq (.inr e) (by simp [flowSupport]))) u
  · rw [diagEnergy_hop f m (hloop e).symm
      (not_not.mp (hq (.inl (Λ.dst e)) (by simp [flowSupport])))
      (not_not.mp (hq (.inl (Λ.src e)) (by simp [flowSupport]))) h1
      (not_not.mp (hq (.inr e) (by simp [flowSupport]))) (-u), hfn, add_comm |m (Λ.dst e)|]
    rfl
  · have h0 : ∀ e, (plaq p).2.flow e • u ≠ 0 → q.2 e = 0 := fun e he ↦
      not_not.mp (hq (.inr e) (by simpa [flowSupport] using he))
    rcases h1 with rfl | rfl
    · exact hpl p _ (fun e ↦ .inl rfl) h0
    · rw [sub_eq_add_neg]
      exact hpl p _ (fun e ↦ .inr rfl) h0

/-! ### The vacuum energy -/

omit [Fintype V] hloop in
/-- The terms at a link or a vertex have strength at most `J` if the couplings do. -/
theorem sum_termBound_le {J : ℝ} [Fintype P]
    (hJE : ∀ e, ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e • u ≠ 0, ‖β p‖ ≤ J)
    (hJV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ J) (l : V ⊕ E) :
    ∑ a with l ∈ flowSupport u Λ plaq a, termBound β t a ≤ J := by
  rw [sum_filter, Fintype.sum_sum_type]
  rcases l with v | e
  · refine le_trans (le_of_eq ?_) (hJV v)
    rw [sum_filter]
    simp [flowSupport, termBound, eq_comm (a := v)]
  · refine le_trans (le_of_eq ?_) (hJE e)
    rw [mul_sum, sum_filter]
    simp [flowSupport, termBound]

/-- **The vacuum energy at strong coupling and large mass with an error proportional to the
volume**, for hops given by any signs of the flips, any abelian group of fluxes and any finite
lattice without loops of length one. Let the even electric energies satisfy
`f_e(l) ≥ f_e(0) + Δ` for `l ≠ 0`, let `Δ ≤ |m_v|`, and let every loop create at least the energy
`ε ≤ 3 Δ` and have flux on at most `k` links, `k ≥ 3`. If the couplings at every link and at every
vertex have strength at most `J`, with `8 J ≤ Δ` and `4 k J ≤ ε`, and the fluxes of the loops and
their opposites are distinct, then the lowest energy is the second-order one up to
`8 (k J / ε)² (Σ_e |t_e| + 2 Σ_p |β_p|)`. -/
theorem abs_lowestEnergy_flipTerms_sub_le [Fintype P] (hη : IsFlipSign η κ) (hu : u ≠ 0)
    {Δ ε J : ℝ} {k : ℕ} (hΔ : 0 < Δ) (hf : ∀ e l, l ≠ 0 → f e 0 + Δ ≤ f e l)
    (hfn : ∀ e l, f e (-l) = f e l) (hm : ∀ v, Δ ≤ |m v|) (hε : 0 < ε) (hε3 : ε ≤ 3 * Δ)
    (he : ∀ p, ε ≤ ∑ e, (f e ((plaq p).2.flow e • u) - f e 0)) (hk3 : 3 ≤ k)
    (hk : ∀ p, #{e | (plaq p).2.flow e • u ≠ 0} ≤ k) (hJ0 : 0 ≤ J)
    (hJE : ∀ e, ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e • u ≠ 0, ‖β p‖ ≤ J)
    (hJV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ J)
    (hJΔ : 8 * J ≤ Δ) (hεJ : 4 * (k * J) ≤ ε)
    (hinj : Function.Injective (Sum.elim (fun p e ↦ (plaq p).2.flow e • u)
      fun p ↦ -fun e ↦ (plaq p).2.flow e • u : P ⊕ P → E → F)) :
    |lowestEnergy ((extendL2 (configBasis F V E) (∑ a, flipTerms χ u hc Λ s plaq β t η a) :
        ℓ²(Config F V E, ℂ) →ₗ[ℂ] ℓ²(Config F V E, ℂ)) +ᵥ diagonalOperator (diagEnergy f m)) -
        secondOrderEnergyOf u Λ plaq β f m t| ≤
      8 * (k * J / ε) ^ 2 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) := by
  have hD := isDiagonalAddTerms_flowTerms χ u hc Λ s plaq β f m t
    (ε := fun e occ ↦ η (Λ.src e) (flipOcc (Λ.dst e) occ) * η (Λ.dst e) occ)
    (ε' := fun e occ ↦ η (Λ.dst e) (flipOcc (Λ.src e) occ) * η (Λ.src e) occ)
    (fun e ↦ isAdjointPair_flipHops u Λ hη e (hloop e)) fun e occ ↦ by
      rw [norm_mul, hη.norm_eq, hη.norm_eq, mul_one]
  have hm0 : ∀ v, m v ≠ 0 := fun v h ↦ by
    have h1 := hm v
    rw [h, abs_zero] at h1
    linarith
  have key := hD.abs_lowestEnergy_sub_le (supp := flowSupport u Λ plaq)
    (e := flowEnergy u Λ plaq f m) (ε := ε) (J := J) (k := k)
    (isVacuumConfig_diagEnergy f m hΔ.le hf hm) (isOutside_outsideOps hη (vacuumOcc m)) hΔ
    (commute_outsideOps_flipTerms χ u hc Λ s plaq β t hη)
    (fun a l hl q j h ↦ excited_flipTerms_iff χ u hc Λ s plaq β t hloop hη _ hl h)
    (commute_flipTerms_of_disjoint χ u hc Λ s plaq β t hη) hε
    (by
      rintro (e | p)
      · have h1 := hf e u hu
        have h2 := hm (Λ.src e)
        have h3 := hm (Λ.dst e)
        change ε ≤ f e u - f e 0 + (|m (Λ.src e)| + |m (Λ.dst e)|)
        linarith
      · exact he p)
    (fun a q j hq h _ ↦ diagEnergy_flipTerms χ u hc Λ s plaq β f m t hloop hη hfn hq h)
    (by
      rintro (e | p)
      · exact card_le_three.trans hk3
      · exact (card_map _).trans_le (hk p)) hJ0
    (sum_termBound_le u Λ plaq β t hJE hJV) hJΔ hεJ
    (fun a ↦ by
      by_contra h
      exact (eq_of_repr_flipTerms_ne_zero χ u hc Λ s plaq β t hloop hη hu hinj _ (a' := a) h
        (.inl rfl)).1 rfl)
    (fun a a' h ↦ by
      rw [basisInner_eq_sum _ subset_rfl]
      refine sum_eq_zero fun j hj ↦ ?_
      by_contra h1
      exact h (eq_of_repr_flipTerms_ne_zero χ u hc Λ s plaq β t hloop hη hu hinj _
        (Finsupp.mem_support_iff.mp hj) (.inr (right_ne_zero_of_mul h1))).2)
  have hww : ∀ p, (fun e ↦ (plaq p).2.flow e • u) ≠ -fun e ↦ (plaq p).2.flow e • u := fun p h ↦ by
    have h1 : (.inl p : P ⊕ P) = .inr p := hinj h
    exact absurd h1 (by simp)
  have h1 : ∑ a, ‖toL2 (configBasis F V E) (flipTerms χ u hc Λ s plaq β t η a
      (configBasis F V E (vacuumOcc m, 0)))‖ ^ 2 / flowEnergy u Λ plaq f m a =
      (∑ e, if m (Λ.src e) * m (Λ.dst e) < 0 then
        ‖t e‖ ^ 2 / (f e u - f e 0 + (|m (Λ.src e)| + |m (Λ.dst e)|)) else 0) +
      ∑ p, 2 * ‖β p‖ ^ 2 / ∑ e, (f e ((plaq p).2.flow e • u) - f e 0) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · refine sum_congr rfl fun e _ ↦ ?_
      rw [norm_flipTerms_hop_sq χ u hc Λ s plaq β m t hloop hη hm0 e, ite_div, zero_div]
      rfl
    · refine sum_congr rfl fun p _ ↦ ?_
      rw [norm_flipTerms_loop_sq χ u hc Λ s plaq β t (hww p)]
      rfl
  have h2 : ∑ a, termBound β t a = ∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖ := by
    rw [Fintype.sum_sum_type, mul_sum]
    rfl
  rw [h1, h2, diagEnergy_vacuum] at key
  exact key

end DecidableF

end Terms

end FluxMatter

end LGT

end
