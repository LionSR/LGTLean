/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Gauge.StringEnergy
import LGTLean.Net.SchriefferWolff.VacuumConfigurations

/-!
# The strong-coupling vacuum energy of a gauge theory, uniformly in the volume

A gauge theory with any gauge group on a finite lattice, on a tensor product of link and matter
spaces with orthonormal bases (`LGT.GaugeSystem.tensor`), with the Hamiltonian

`H = Σ_e C_e + Σ_v N_v + Σ_p (β_p tr W(p) + h.c.)`,

where `C_e` and `N_v` are diagonal in the bases, with a vacuum state on every link and every vertex
and a gap `Δ` above it, and possibly unbounded. Let the link variable and its reverse send the
vacuum of a link to states of electric energy `c`, as the link variable of the fundamental
representation sends the singlet to the states of energy `(g² / 2) C₂`. Let every loop follow no
link twice, let it have at most `k` links, and let `4 n Σ_{p ∋ e} |β_p| ≤ 2 J` for every link `e`,
`n` the dimension of the representation. If `8 J ≤ Δ` and `4 k J ≤ ε`, where `ε ≤ c |p|` for every
loop, then the ground state energy is

`E₂ = E_vac - Σ_p ‖(β_p tr W(p) + h.c.) Ω‖² / (c |p|)`

up to `8 (k J / ε)² Σ_p 2 n |β_p|`
(`LGT.GaugeSystem.abs_lowestEnergy_loopHamiltonian_sub_le`). Both the condition and the error for
each loop do not depend on the size of the lattice.

If the link variables on the vacuum are orthogonal, `⟨U_{ij} 0, U_{kl} 0⟩ = δ_{ik} δ_{jl} / n`, as
the Schur orthogonality relations give for an irreducible representation, then
`‖tr W(p) Ω‖ = 1` (`LGT.GaugeSystem.norm_wilsonLoop_vacuum`).

*Source.* The strong-coupling expansion: Kogut and Susskind, Phys. Rev. D 11 (1975) 395; Zohar,
Cirac and Reznik, arXiv:1503.02312v2, lines 1077–1157. The method: Bravyi, DiVincenzo and Loss,
arXiv:1105.0675, `thm:local`, line 1938. The error bound is not in the sources.
-/

open scoped TensorProduct lp
open ManyBody Finset

noncomputable section

namespace LGT

/-! ### Reversed paths -/

namespace Lattice.Path

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E}

theorem links_reverse : ∀ {x y : V} (p : Λ.Path x y), p.reverse.links = p.links
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    simp [reverse, links_append, links, links_reverse p, union_comm]
  | _, _, .backward e p => by
    simp [reverse, links_append, links, links_reverse p, union_comm]

omit [DecidableEq E] in
theorem length_reverse : ∀ {x y : V} (p : Λ.Path x y), p.reverse.length = p.length
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by simp [reverse, length_append, length, length_reverse p]
  | _, _, .backward e p => by simp [reverse, length_append, length, length_reverse p]

end Lattice.Path
/-! ### Loops for a self-dual representation -/

namespace GaugeSystem

variable {G 𝕜 : Type*} [Group G] [CommRing 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {L : E → Type*}
  {M : V → Type*} {𝒜 : Type*} [∀ e, Ring (L e)] [∀ e, Algebra 𝕜 (L e)] [∀ v, Ring (M v)]
  [∀ v, Algebra 𝕜 (M v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D L M 𝒜)
  (A B : Matrix n n 𝕜)

/-- The matrix of operators `(B Xᵀ Aᵀ)_{ij} = Σ_{kl} A_{jk} B_{il} X_{kl}`. For the invariant form
`A = B = ε` of `SU(2)` it is the reverse of a matrix `X` of link variables. -/
def dualMatrix (X : Matrix n n 𝒜) : Matrix n n 𝒜 :=
  Matrix.of fun i j ↦ ∑ k, ∑ l, (A j k * B i l) • X k l

variable {A B}

omit [DecidableEq n] in
theorem trace_dualMatrix [DecidableEq n] (hAB : A.transpose * B = 1) (X : Matrix n n 𝒜) :
    (dualMatrix A B X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, dualMatrix, Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  have h1 : ∀ l, ∑ i, (A i k * B i l) • X k l = (if k = l then (1 : 𝕜) else 0) • X k l := fun l ↦ by
    rw [← sum_smul, ← Matrix.one_apply, ← hAB, Matrix.mul_apply]
    rfl
  simp only [h1, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]

theorem dualMatrix_one (hAB : A.transpose * B = 1) :
    dualMatrix A B (1 : Matrix n n 𝒜) = 1 := by
  have h2 : B * A.transpose = 1 := mul_eq_one_comm.mp hAB
  ext i j
  have h3 : ∑ k, A j k * B i k = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← h2, Matrix.mul_apply]
    exact sum_congr rfl fun k _ ↦ mul_comm _ _
  simp only [dualMatrix, Matrix.of_apply, Matrix.one_apply, smul_ite, smul_zero, sum_ite_eq,
    mem_univ, ite_true]
  rw [← sum_smul, h3]
  split_ifs <;> simp

omit [DecidableEq n] in
theorem dualMatrix_mul [DecidableEq n] (hAB : A.transpose * B = 1) {X Y : Matrix n n 𝒜}
    (hXY : ∀ i j k l, Commute (X i j) (Y k l)) :
    dualMatrix A B X * dualMatrix A B Y = dualMatrix A B (Y * X) := by
  -- as a product of matrices with the scalar matrices `B` and `Aᵀ`
  have h1 : ∀ X : Matrix n n 𝒜, dualMatrix A B X =
      B.map (algebraMap 𝕜 𝒜) * (X.transpose * A.transpose.map (algebraMap 𝕜 𝒜)) := fun X ↦ by
    ext i j
    simp only [dualMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
      Matrix.transpose_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [← Algebra.commutes, ← mul_assoc, ← map_mul, ← Algebra.smul_def, mul_comm]
  have h2 : A.transpose.map (algebraMap 𝕜 𝒜) * B.map (algebraMap 𝕜 𝒜) = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 : X.transpose * Y.transpose = (Y * X).transpose := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_congr rfl fun k _ ↦ (hXY k i j k).eq
  rw [h1, h1, h1, ← h3]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (B.map _), h2, Matrix.one_mul]

theorem map_dualMatrix {ℬ : Type*} [Ring ℬ] [Algebra 𝕜 ℬ] (φ : 𝒜 →ₐ[𝕜] ℬ) (X : Matrix n n 𝒜) :
    φ.mapMatrix (dualMatrix A B X) = dualMatrix A B (φ.mapMatrix X) := by
  ext i j
  simp only [dualMatrix, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum,
    map_smul]

/-- **The Wilson line of the reversed path**, for a representation with an invariant bilinear form,
whose reverse link variables are `U'_{ij} = Σ_{kl} A_{jk} B_{il} U_{kl}`, on a path that
follows no link twice. -/
theorem wilsonLine_reverse_eq_dualMatrix (hAB : A.transpose * B = 1)
    (h : ∀ e, (S.link e).Urev = dualMatrix A B (S.link e).U)
    (h' : ∀ e, (S.link e).U = dualMatrix A B (S.link e).Urev) :
    ∀ {x y : V} (p : Λ.Path x y), p.links.card = p.length →
      S.wilsonLine p.reverse = dualMatrix A B (S.wilsonLine p) := by
  intro x y p
  induction p with
  | nil _ => exact fun _ ↦ (dualMatrix_one hAB).symm
  | forward e p ih =>
    intro hp
    obtain ⟨he, hp'⟩ := p.notMem_links_of_card e hp
    rw [Lattice.Path.reverse, wilsonLine_append, wilsonLine_backward, wilsonLine_nil, mul_one,
      wilsonLine_forward, ih hp', Urev, h, map_dualMatrix]
    exact dualMatrix_mul hAB fun i j k l ↦ (commute_linkEmb_wilsonLine S _ p he i j).symm
  | backward e p ih =>
    intro hp
    obtain ⟨he, hp'⟩ := p.notMem_links_of_card e hp
    rw [Lattice.Path.reverse, wilsonLine_append, wilsonLine_forward, wilsonLine_nil, mul_one,
      wilsonLine_backward, ih hp', U, h', map_dualMatrix]
    exact dualMatrix_mul hAB fun i j k l ↦ (commute_linkEmb_wilsonLine S _ p he i j).symm

/-- **The loop of the reversed path is the loop**, for a representation with an invariant bilinear
form. -/
theorem wilsonLoop_reverse (hAB : A.transpose * B = 1)
    (h : ∀ e, (S.link e).Urev = dualMatrix A B (S.link e).U)
    (h' : ∀ e, (S.link e).U = dualMatrix A B (S.link e).Urev)
    {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length) :
    S.wilsonLoop p.reverse = S.wilsonLoop p := by
  rw [wilsonLoop, S.wilsonLine_reverse_eq_dualMatrix hAB h h' p hp, trace_dualMatrix hAB]
  rfl

end GaugeSystem

/-! ### The operators that create a state of one factor from the vacuum -/

section Factor

variable {κ η M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {b : Module.Basis κ ℂ M} {c : Module.Basis η ℂ N} {p : κ → η} {upd : κ → η → κ}
  {ρ : Module.End ℂ N → Module.End ℂ M}

/-- The matrix unit that maps the basis vector `o` to the basis vector `m`. -/
def basisUnit (c : Module.Basis η ℂ N) (o m : η) : Module.End ℂ N := (c.coord o).smulRight (c m)

theorem basisUnit_basis_self (o m : η) : basisUnit c o m (c o) = c m := by
  simp [basisUnit]

theorem basisUnit_basis_of_ne {o k : η} (m : η) (h : k ≠ o) : basisUnit c o m (c k) = 0 := by
  simp [basisUnit, h]

/-- The projection onto a basis vector is diagonal. -/
theorem basisUnit_basis [DecidableEq η] (o m : η) :
    basisUnit c o o (c m) = (if m = o then (1 : ℂ) else 0) • c m := by
  split_ifs with h
  · rw [h, basisUnit_basis_self, one_smul]
  · rw [basisUnit_basis_of_ne _ h, zero_smul]

/-- A matrix unit of one factor on a basis vector of the product. -/
theorem factorUnit_apply_of_eq (h : IsFactorAction b c p upd ρ) {o : η} (m : η) {k : κ}
    (hk : p k = o) : ρ (basisUnit c o m) (b k) = b (upd k m) := by
  rw [h.apply_basis, hk, basisUnit_basis_self, c.repr_self, 
    Finsupp.sum_single_index (by rw [zero_smul]), one_smul]

theorem factorUnit_apply_of_ne (h : IsFactorAction b c p upd ρ) {o : η} (m : η) {k : κ}
    (hk : p k ≠ o) : ρ (basisUnit c o m) (b k) = 0 := by
  rw [h.apply_basis, basisUnit_basis_of_ne m hk, map_zero, Finsupp.sum_zero_index]

/-- An operator of one factor changes only the coordinate of the factor. -/
theorem eq_upd_of_repr_factor_ne_zero (h : IsFactorAction b c p upd ρ) {A : Module.End ℂ N}
    {k j : κ} (hj : b.repr (ρ A (b k)) j ≠ 0) : j = upd k (p j) := by
  classical
  by_contra h1
  exact hj (by rw [h.repr_apply, ite_eq_right h1])

theorem isL2Bounded_factorUnit (h : IsFactorAction b c p upd ρ) (o m : η) :
    IsL2Bounded b (ρ (basisUnit c o m)) 1 := by
  classical
  refine isL2Bounded_of_basis (a := fun k ↦ if p k = o then 1 else 0) (σ := fun k ↦ upd k m)
    (fun k ↦ ?_) (fun k hk k' hk' h1 ↦ ?_) zero_le_one fun k ↦ ?_
  · split_ifs with h1
    · rw [factorUnit_apply_of_eq h m h1, one_smul]
    · rw [factorUnit_apply_of_ne h m h1, zero_smul]
  · have h2 : p k = o := by by_contra h2; exact hk (ite_eq_right h2)
    have h3 : p k' = o := by by_contra h2; exact hk' (ite_eq_right h2)
    have h4 := congrArg (fun q ↦ upd q o) h1
    simp only [h.upd_upd] at h4
    rwa [← h2, h.upd_coord, h2, ← h3, h.upd_coord] at h4
  · split_ifs <;> simp

end Factor

/-- An operator with a diagonal action on the basis has a definite value on the components of its
eigenvectors. -/
theorem eq_of_eigenvector_of_repr_ne_zero {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {T : Module.End ℂ M} {t : κ → ℂ} (hT : ∀ k, T (b k) = t k • b k)
    {x : M} {z : ℂ} (hx : T x = z • x) {j : κ} (hj : b.repr x j ≠ 0) : t j = z := by
  have h1 : ∀ y, b.repr (T y) j = t j * b.repr y j := by
    have h2 : (b.coord j).comp T = t j • b.coord j := b.ext fun k ↦ by
      classical
      simp only [LinearMap.comp_apply, hT, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
        b.repr_self, Finsupp.single_apply, smul_eq_mul]
      split_ifs with h
      · rw [h]
      · rw [mul_zero, mul_zero]
    exact fun y ↦ LinearMap.congr_fun h2 y
  have h2 := h1 x
  rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  exact (mul_right_cancel₀ hj h2).symm

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n ℂ} {ML : E → Type*} {MM : V → Type*}
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End ℂ (ML e)))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  {XL : E → Type*} {XM : V → Type*} (bM : ∀ v, Module.Basis (XM v) ℂ (MM v))
  (bL : ∀ e, Module.Basis (XL e) ℂ (ML e)) (oM : ∀ v, XM v) (oL : ∀ e, XL e)

/-! ### The vacuum and its excitations -/

omit [DecidableEq V] [DecidableEq E] in
variable {oM oL} in
/-- The excitations of a configuration: the links and vertices whose state is not the vacuum. -/
def excitedAt (oM : ∀ v, XM v) (oL : ∀ e, XL e) : E ⊕ V → (∀ v, XM v) × (∀ e, XL e) → Prop :=
  Sum.elim (fun e q ↦ q.2 e ≠ oL e) fun v q ↦ q.1 v ≠ oM v

/-- The operators that create a state from the vacuum of one link or of one vertex outside the
region `Z`. -/
def outsideUnits (Z : Finset (E ⊕ V)) :
    Set (Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))) :=
  {A | (∃ e m, .inl e ∉ Z ∧
      (GaugeSystem.tensor Λ link matter).linkEmb e (basisUnit (bL e) (oL e) m) = A) ∨
    ∃ v m, .inr v ∉ Z ∧
      (GaugeSystem.tensor Λ link matter).matterEmb v (basisUnit (bM v) (oM v) m) = A}

variable [Finite V] [Finite E]

/-- **The operators outside a region** create from the vacuum all configurations without
excitations in the region. -/
theorem isOutside_outsideUnits :
    IsOutside (productBasis bM bL) (excitedAt oM oL) (oM, oL)
      (outsideUnits Λ link matter bM bL oM oL) where
  bounded := by
    rintro Z _ (⟨e, m, -, rfl⟩ | ⟨v, m, -, rfl⟩)
    · exact ⟨1, zero_le_one,
        isL2Bounded_factorUnit (isFactorAction_linkEmb Λ link matter bM bL e) _ _⟩
    · exact ⟨1, zero_le_one,
        isL2Bounded_factorUnit (isFactorAction_matterEmb Λ link matter bM bL v) _ _⟩
  anti := by
    rintro Z Z' hZ _ (⟨e, m, he, rfl⟩ | ⟨v, m, hv, rfl⟩)
    · exact .inl ⟨e, m, fun h ↦ he (hZ h), rfl⟩
    · exact .inr ⟨v, m, fun h ↦ hv (hZ h), rfl⟩
  exc_iff := by
    classical
    rintro Z _ (⟨e, m, he, rfl⟩ | ⟨v, m, hv, rfl⟩) l hl q j hj
    · rw [eq_upd_of_repr_factor_ne_zero (isFactorAction_linkEmb Λ link matter bM bL e) hj]
      rcases l with e' | v'
      · have h2 : e' ≠ e := fun h ↦ he (h ▸ hl)
        simp only [excitedAt, Sum.elim_inl, Function.update_of_ne h2]
      · rfl
    · rw [eq_upd_of_repr_factor_ne_zero (isFactorAction_matterEmb Λ link matter bM bL v) hj]
      rcases l with e' | v'
      · rfl
      · have h2 : v' ≠ v := fun h ↦ hv (h ▸ hl)
        simp only [excitedAt, Sum.elim_inr, Function.update_of_ne h2]
  mem_span Z q hq := by
    classical
    have := Fintype.ofFinite V
    have := Fintype.ofFinite E
    -- the configuration `q` on `S` and the vacuum elsewhere
    set mix : Finset (E ⊕ V) → (∀ v, XM v) × (∀ e, XL e) := fun S ↦
      (fun v ↦ if .inr v ∈ S then q.1 v else oM v, fun e ↦ if .inl e ∈ S then q.2 e else oL e)
      with hmix
    have h1 : ∀ S : Finset (E ⊕ V), (∀ l ∈ S, l ∉ Z) →
        ∃ A ∈ Submonoid.closure (outsideUnits Λ link matter bM bL oM oL Z),
          A (productBasis bM bL (oM, oL)) = productBasis bM bL (mix S) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact fun _ ↦ ⟨1, one_mem _, by simp [hmix]⟩
      | insert l S hl ih =>
        intro hS
        obtain ⟨A, hA, hAo⟩ := ih fun l' h ↦ hS l' (mem_insert_of_mem h)
        rcases l with e | v
        · refine ⟨_ * A, mul_mem (Submonoid.subset_closure
            (.inl ⟨e, q.2 e, hS _ (mem_insert_self _ _), rfl⟩)) hA, ?_⟩
          rw [mul_apply_eq_comp, hAo, factorUnit_apply_of_eq
            (isFactorAction_linkEmb Λ link matter bM bL e) _ (by simp [hmix, hl])]
          congr 1
          refine Prod.ext (funext fun v ↦ by simp [hmix]) (funext fun e' ↦ ?_)
          by_cases h : e' = e
          · subst h
            simp [hmix]
          · simp [hmix, h]
        · refine ⟨_ * A, mul_mem (Submonoid.subset_closure
            (.inr ⟨v, q.1 v, hS _ (mem_insert_self _ _), rfl⟩)) hA, ?_⟩
          rw [mul_apply_eq_comp, hAo, factorUnit_apply_of_eq
            (isFactorAction_matterEmb Λ link matter bM bL v) _ (by simp [hmix, hl])]
          congr 1
          refine Prod.ext (funext fun v' ↦ ?_) (funext fun e ↦ by simp [hmix])
          by_cases h : v' = v
          · subst h
            simp [hmix]
          · simp [hmix, h]
    obtain ⟨A, hA, hAo⟩ := h1 (univ.filter fun l ↦ l ∉ Z) fun l hl ↦ (mem_filter.mp hl).2
    have h2 : mix (univ.filter fun l ↦ l ∉ Z) = q := by
      refine Prod.ext (funext fun v ↦ ?_) (funext fun e ↦ ?_)
      · simp only [hmix, mem_filter, mem_univ, true_and]
        split_ifs with h
        · exact (not_not.mp (hq _ h)).symm
        · rfl
      · simp only [hmix, mem_filter, mem_univ, true_and]
        split_ifs with h
        · exact (not_not.mp (hq _ h)).symm
        · rfl
    exact Submodule.subset_span ⟨A, hA, by rw [hAo, h2]⟩

omit [DecidableEq V] [DecidableEq E] [Finite V] [Finite E] in
/-- **The vacuum configuration** of energies of the links and the vertices with a gap `Δ`. -/
theorem isVacuumConfig_productBasis [Fintype V] [Fintype E] {a : ∀ e, XL e → ℝ} {d : ∀ v, XM v → ℝ}
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (ha : ∀ e m, m ≠ oL e → a e (oL e) + Δ ≤ a e m)
    (hd : ∀ v m, m ≠ oM v → d v (oM v) + Δ ≤ d v m) :
    IsVacuumConfig (fun q : (∀ v, XM v) × (∀ e, XL e) ↦ ∑ e, a e (q.2 e) + ∑ v, d v (q.1 v))
      (excitedAt oM oL) (oM, oL) Δ where
  add_le q s hs := by
    classical
    have h1 : ∀ e, a e (oL e) + (if .inl e ∈ s then Δ else 0) ≤ a e (q.2 e) := fun e ↦ by
      split_ifs with he
      · exact ha e _ (hs _ he)
      · by_cases h2 : q.2 e = oL e
        · rw [h2, add_zero]
        · linarith [ha e _ h2]
    have h2 : ∀ v, d v (oM v) + (if .inr v ∈ s then Δ else 0) ≤ d v (q.1 v) := fun v ↦ by
      split_ifs with hv
      · exact hd v _ (hs _ hv)
      · by_cases h2 : q.1 v = oM v
        · rw [h2, add_zero]
        · linarith [hd v _ h2]
    have h3 := add_le_add (sum_le_sum fun e (_ : e ∈ univ) ↦ h1 e)
      (sum_le_sum fun v (_ : v ∈ univ) ↦ h2 v)
    have h4 : Δ * #s = (∑ e, if (.inl e : E ⊕ V) ∈ s then Δ else 0) +
        ∑ v, if (.inr v : E ⊕ V) ∈ s then Δ else 0 := by
      rw [← Fintype.sum_sum_type fun l : E ⊕ V ↦ if l ∈ s then Δ else 0, sum_ite_mem, univ_inter,
        sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_add_distrib, sum_add_distrib] at h3
    rw [h4]
    linarith
  vacuum := by rintro (e | v) <;> simp [excitedAt]
  unique q h := Prod.ext (funext fun v ↦ not_not.mp (h (.inr v)))
    (funext fun e ↦ not_not.mp (h (.inl e)))

/-! ### The loops on the vacuum -/

section Loops

variable {τ : ∀ v, Module.End ℂ (MM v)} [Fintype E]
  (hS : (GaugeSystem.tensor Λ link matter).IsUnitary τ (productBasis bM bL))
  {C : ∀ e, Module.End ℂ (ML e)} {a : ∀ e, XL e → ℝ} {c : ℝ}
  (hC : ∀ e m, C e (bL e m) = (a e m : ℂ) • bL e m) (ha₀ : ∀ e, a e (oL e) = 0)
  (hU : ∀ e i j, C e ((link e).U i j (bL e (oL e))) = (c : ℂ) • (link e).U i j (bL e (oL e)))
  (hU' : ∀ e i j, C e ((link e).Urev i j (bL e (oL e))) =
    (c : ℂ) • (link e).Urev i j (bL e (oL e)))

omit [Fintype E] in
/-- The projections onto the vacuum of the links of `s` fix a configuration that is the vacuum on
`s`. -/
theorem fluxFree_apply_productBasis {s : Finset E} {q : (∀ v, XM v) × (∀ e, XL e)}
    (hq : ∀ e ∈ s, q.2 e = oL e) :
    (GaugeSystem.tensor Λ link matter).fluxFree (fun e ↦ basisUnit (bL e) (oL e) (oL e)) s
      (productBasis bM bL q) = productBasis bM bL q := by
  induction s using Finset.induction_on with
  | empty => exact LinearMap.congr_fun (noncommProd_empty _ _) _
  | insert e s he ih =>
    rw [fluxFree_insert _ _ he, mul_apply_eq_comp, ih fun e' h ↦ hq e' (mem_insert_of_mem h),
      factorUnit_apply_of_eq (isFactorAction_linkEmb Λ link matter bM bL e) _
        (hq e (mem_insert_self _ _)), ← hq e (mem_insert_self _ _)]
    simp

include hC ha₀ hU hU' in
/-- **The energy of a loop**: a loop that follows no link twice adds the energy `c` for each of its
links to a configuration that is the vacuum on the loop. -/
theorem sum_energy_of_repr_wilsonLoop {x : V} {p : Λ.Path x x} (hp : p.links.card = p.length)
    {q j : (∀ v, XM v) × (∀ e, XL e)} (hq : ∀ e ∈ p.links, q.2 e = oL e)
    (hj : (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLoop p
      (productBasis bM bL q)) j ≠ 0) :
    ∑ e, a e (j.2 e) = ∑ e, a e (q.2 e) + c * p.length := by
  have hel : ∀ k, (GaugeSystem.tensor Λ link matter).electric C (productBasis bM bL k) =
      ((∑ e, a e (k.2 e) : ℝ) : ℂ) • productBasis bM bL k := fun k ↦ by
    rw [electric, LinearMap.sum_apply]
    push_cast
    rw [sum_smul]
    exact sum_congr rfl fun e _ ↦
      (isFactorAction_linkEmb Λ link matter bM bL e).apply_of_eigen (hC e) k
  have hproj : ∀ (A : ∀ e, Module.End ℂ (ML e)),
      (∀ e, C e (A e (bL e (oL e))) = (c : ℂ) • A e (bL e (oL e))) → ∀ e,
      C e * A e * basisUnit (bL e) (oL e) (oL e) =
        (c : ℂ) • (A e * basisUnit (bL e) (oL e) (oL e)) := fun A hA e ↦
    (bL e).ext fun m ↦ by
      simp only [mul_apply_eq_comp, LinearMap.smul_apply]
      by_cases h : m = oL e
      · rw [h, basisUnit_basis_self, hA]
      · rw [basisUnit_basis_of_ne _ h, map_zero, map_zero, smul_zero]
  have h1 := electric_wilsonLoop_of_card (GaugeSystem.tensor Λ link matter) C
    (fun e ↦ basisUnit (bL e) (oL e) (oL e)) (c : ℂ)
    (fun e i j ↦ hproj (fun e ↦ (link e).U i j) (fun e ↦ hU e i j) e)
    (fun e i j ↦ hproj (fun e ↦ (link e).Urev i j) (fun e ↦ hU' e i j) e)
    (fun e ↦ (bL e).ext fun m ↦ by
      rw [mul_apply_eq_comp, LinearMap.zero_apply]
      by_cases h : m = oL e
      · rw [h, basisUnit_basis_self, hC, ha₀, Complex.ofReal_zero, zero_smul]
      · rw [basisUnit_basis_of_ne _ h, map_zero]) p hp _ _ (hel q)
    (fluxFree_apply_productBasis Λ link matter bM bL oL hq)
  have h2 := eq_of_eigenvector_of_repr_ne_zero hel h1 hj
  exact_mod_cast h2

omit [Fintype E] in
/-- **A loop changes neither the matter nor the links outside it.** -/
theorem eq_of_repr_wilsonLoop {x : V} {p : Λ.Path x x} {q j : (∀ v, XM v) × (∀ e, XL e)}
    (hj : (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLoop p
      (productBasis bM bL q)) j ≠ 0) : j.1 = q.1 ∧ ∀ e ∉ p.links, j.2 e = q.2 e := by
  -- the projection onto a state of a vertex or of a link outside the loop commutes with the loop
  have key : ∀ (T : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)))
      (t : (∀ v, XM v) × (∀ e, XL e) → ℂ), (∀ k, T (productBasis bM bL k) =
        t k • productBasis bM bL k) →
      Commute T ((GaugeSystem.tensor Λ link matter).wilsonLoop p) → t j = t q :=
    fun T t hT hTp ↦ eq_of_eigenvector_of_repr_ne_zero hT (by
      rw [← mul_apply_eq_comp, hTp.eq, mul_apply_eq_comp, hT, map_smul]) hj
  classical
  constructor
  · funext v
    have h1 := key _ _ ((isFactorAction_matterEmb Λ link matter bM bL v).apply_of_eigen
      (basisUnit_basis (q.1 v))) (Commute.sum_right _ _ _ fun i _ ↦
        commute_matterEmb_wilsonLine _ v _ p i i)
    by_contra h
    rw [ite_eq_right h, ite_eq_left rfl] at h1
    exact zero_ne_one h1
  · intro e he
    have h1 := key _ _ ((isFactorAction_linkEmb Λ link matter bM bL e).apply_of_eigen
      (basisUnit_basis (q.2 e))) (Commute.sum_right _ _ _ fun i _ ↦
        commute_linkEmb_wilsonLine _ _ p he i i)
    by_contra h
    rw [ite_eq_right h, ite_eq_left rfl] at h1
    exact zero_ne_one h1

omit [Fintype E] in
include hC ha₀ hU hU' in
/-- **A loop on the vacuum excites exactly its links.** -/
theorem ne_iff_of_repr_wilsonLoop_vacuum (hc : c ≠ 0) {x : V} {p : Λ.Path x x}
    (hp : p.links.card = p.length) {j : (∀ v, XM v) × (∀ e, XL e)}
    (hj : (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLoop p
      (productBasis bM bL (oM, oL))) j ≠ 0) (e : E) : j.2 e ≠ oL e ↔ e ∈ p.links := by
  classical
  have := Fintype.ofFinite E
  -- count the excited links by the energies `1` of every excited state
  have hsub := (eq_of_repr_wilsonLoop Λ link matter bM bL hj).2
  have hone : ∀ (A : ∀ e, Module.End ℂ (ML e)),
      (∀ e, C e (A e (bL e (oL e))) = (c : ℂ) • A e (bL e (oL e))) → ∀ e,
      (1 - basisUnit (bL e) (oL e) (oL e)) (A e (bL e (oL e))) =
        ((1 : ℝ) : ℂ) • A e (bL e (oL e)) := fun A hA e ↦ by
    have h1 : (bL e).repr (A e (bL e (oL e))) (oL e) = 0 := by
      by_contra h
      have h2 := eq_of_eigenvector_of_repr_ne_zero (hC e) (hA e) h
      rw [ha₀, Complex.ofReal_zero] at h2
      exact hc (Complex.ofReal_eq_zero.mp h2.symm)
    have h2 : basisUnit (bL e) (oL e) (oL e) (A e (bL e (oL e))) = 0 := by
      rw [basisUnit, LinearMap.smulRight_apply, Module.Basis.coord_apply, h1, zero_smul]
    rw [LinearMap.sub_apply, h2, one_apply_eq_self, sub_zero, Complex.ofReal_one, one_smul]
  have h1 := sum_energy_of_repr_wilsonLoop Λ link matter bM bL oL
    (C := fun e ↦ 1 - basisUnit (bL e) (oL e) (oL e))
    (a := fun e m ↦ if m = oL e then 0 else 1) (c := 1)
    (fun e m ↦ by
      rw [LinearMap.sub_apply, one_apply_eq_self]
      split_ifs with h
      · rw [h, basisUnit_basis_self, sub_self, Complex.ofReal_zero, zero_smul]
      · rw [basisUnit_basis_of_ne _ h, sub_zero, Complex.ofReal_one, one_smul])
    (fun e ↦ ite_eq_left rfl) (fun e i j ↦ hone (fun e ↦ (link e).U i j) (fun e ↦ hU e i j) e)
    (fun e i j ↦ hone (fun e ↦ (link e).Urev i j) (fun e ↦ hU' e i j) e) hp
    (fun e _ ↦ rfl) hj
  have h2 : #{e | j.2 e ≠ oL e} = #p.links := by
    have h3 : (#{e | j.2 e ≠ oL e} : ℝ) = #p.links := by
      rw [hp, card_filter]
      simpa [ite_not] using h1
    exact_mod_cast h3
  have h3 : univ.filter (fun e ↦ j.2 e ≠ oL e) = p.links :=
    eq_of_subset_of_card_le (fun e he ↦ by
      by_contra h
      exact (mem_filter.mp he).2 (hsub e h)) h2.ge
  rw [← h3, mem_filter]
  simp

/-! ### The loop terms -/

variable {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)

/-- The term `β_p tr W(p) + h.c.` of a closed path. -/
def loopTerm (p : P) : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :=
  β p • (GaugeSystem.tensor Λ link matter).wilsonLoop (plaq p).2 +
    star (β p) • (GaugeSystem.tensor Λ link matter).wilsonLoop (plaq p).2.reverse

/-- **The Hamiltonian on the Hilbert space**: a diagonal energy `ω` with its maximal domain and the
bounded loop terms. -/
def loopHamiltonian [Fintype P] (ω : (∀ v, XM v) × (∀ e, XL e) → ℝ) :
    ℓ²((∀ v, XM v) × (∀ e, XL e), ℂ) →ₗ.[ℂ] ℓ²((∀ v, XM v) × (∀ e, XL e), ℂ) :=
  (extendL2 (productBasis bM bL) (∑ p, loopTerm Λ link matter plaq β p) :
    ℓ²((∀ v, XM v) × (∀ e, XL e), ℂ) →ₗ[ℂ] ℓ²((∀ v, XM v) × (∀ e, XL e), ℂ)) +ᵥ
      diagonalOperator ω

omit [Finite V] [Finite E] [Fintype E] in
/-- An operator that commutes with the operators of the links of a path commutes with its Wilson
line. -/
theorem commute_wilsonLine_of_links {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))} :
    ∀ {x y : V} (p : Λ.Path x y),
      (∀ e ∈ p.links, ∀ B, Commute A ((GaugeSystem.tensor Λ link matter).linkEmb e B)) →
      ∀ i j, Commute A ((GaugeSystem.tensor Λ link matter).wilsonLine p i j)
  | _, _, .nil _, _, i, j => by
    simp only [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | _, _, .forward e p, h, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦ (h e (mem_insert_self _ _) _).mul_right
      (commute_wilsonLine_of_links p (fun e' he' ↦ h e' (mem_insert_of_mem he')) k j)
  | _, _, .backward e p, h, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦ (h e (mem_insert_self _ _) _).mul_right
      (commute_wilsonLine_of_links p (fun e' he' ↦ h e' (mem_insert_of_mem he')) k j)

omit [Finite V] [Finite E] [Fintype E] in
/-- An operator that commutes with the operators of the links of a loop commutes with its term. -/
theorem commute_loopTerm_of_links {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))} (p : P)
    (h : ∀ e ∈ (plaq p).2.links, ∀ B,
      Commute A ((GaugeSystem.tensor Λ link matter).linkEmb e B)) :
    Commute A (loopTerm Λ link matter plaq β p) :=
  ((Commute.sum_right _ _ _ fun i _ ↦ commute_wilsonLine_of_links Λ link matter _ h i i).smul_right
    _).add_right ((Commute.sum_right _ _ _ fun i _ ↦
      commute_wilsonLine_of_links Λ link matter _
        (by rwa [Lattice.Path.links_reverse]) i i).smul_right _)

omit [Finite V] [Finite E] [Fintype E] in
/-- **Loop terms without a common link commute.** -/
theorem commute_loopTerm {p p' : P} (h : Disjoint (plaq p).2.links (plaq p').2.links) :
    Commute (loopTerm Λ link matter plaq β p) (loopTerm Λ link matter plaq β p') :=
  commute_loopTerm_of_links Λ link matter plaq β p' fun _ he B ↦
    (commute_loopTerm_of_links Λ link matter plaq β p fun _ he' B' ↦
      (GaugeSystem.tensor Λ link matter).link_commute
        (ne_of_mem_of_not_mem he (disjoint_left.mp h he')) B B').symm

omit [Finite V] [Finite E] [Fintype E] in
/-- The operators outside a loop commute with its term. -/
theorem commute_outsideUnits_loopTerm (p : P) :
    ∀ A ∈ outsideUnits Λ link matter bM bL oM oL ((plaq p).2.links.map .inl),
      Commute A (loopTerm Λ link matter plaq β p) := by
  rintro _ (⟨_, _, he, rfl⟩ | ⟨v, _, -, rfl⟩) <;>
    refine commute_loopTerm_of_links Λ link matter plaq β p fun e' he' B ↦ ?_
  · refine (GaugeSystem.tensor Λ link matter).link_commute (fun h ↦ he ?_) _ _
    exact mem_map_of_mem _ (h ▸ he')
  · exact ((GaugeSystem.tensor Λ link matter).link_matter_commute e' v _ _).symm

omit [Fintype E] in
/-- A configuration created by a loop term is created by the loop or by its reverse. -/
theorem exists_path_of_repr_loopTerm {p : P} {q j : (∀ v, XM v) × (∀ e, XL e)}
    (hj : (productBasis bM bL).repr (loopTerm Λ link matter plaq β p (productBasis bM bL q)) j ≠
      0) : ∃ p' : Λ.Path (plaq p).1 (plaq p).1, p'.links = (plaq p).2.links ∧
        p'.length = (plaq p).2.length ∧ (productBasis bM bL).repr
          ((GaugeSystem.tensor Λ link matter).wilsonLoop p' (productBasis bM bL q)) j ≠ 0 := by
  by_contra h
  push Not at h
  refine hj ?_
  rw [loopTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul,
    map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h _ rfl rfl,
    h _ (Lattice.Path.links_reverse _) (Lattice.Path.length_reverse _), smul_zero, smul_zero,
    add_zero]

include hS in
omit [Fintype E] in
/-- The Hamiltonian is a diagonal operator plus terms bounded by `2 n |β_p|`. -/
theorem isDiagonalAddTerms_loopTerm [Fintype P] {D₀ : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ]
    (⨂[ℂ] e, ML e))} {ω : (∀ v, XM v) × (∀ e, XL e) → ℝ}
    (hD : ∀ q, D₀ (productBasis bM bL q) = (ω q : ℂ) • productBasis bM bL q) :
    IsDiagonalAddTerms (productBasis bM bL) (D₀ + ∑ p, loopTerm Λ link matter plaq β p) ω
      (loopTerm Λ link matter plaq β) fun p ↦ 2 * Fintype.card n * ‖β p‖ where
  apply_basis q := by rw [LinearMap.add_apply, hD, LinearMap.sum_apply]
  nonneg p := by positivity
  bounded p := by
    refine (((hS.isL2Bounded_wilsonLoop (plaq p).2).smul (β p)).add
      ((hS.isL2Bounded_wilsonLoop (plaq p).2.reverse).smul (star (β p)))).mono ?_
    rw [norm_star]
    exact le_of_eq (by ring)
  symm p x y := ((hS.isAdjoint_wilsonLoop (plaq p).2).smul (β p)).add_self x y

include hS hC ha₀ hU hU' in
/-- **The vacuum energy of a gauge theory at strong coupling, uniformly in the volume**, for any
gauge group and any finite lattice. Let the electric energies `a_e` of the links and the energies
`d_v` of the matter have a gap `Δ` above the vacuum, let the link variables create from the vacuum
of a link states of energy `c`, let every loop follow no link twice and have at most `k` links, with
different sets of links for different loops, and let `ε ≤ c |p|` for every loop. If
`Σ_{p ∋ e} 2 n |β_p| ≤ J` for every link, `8 J ≤ Δ` and `4 k J ≤ ε`, then the ground state energy is
`Σ_v d_v(vac) - Σ_p ‖(β_p tr W(p) + h.c.) Ω‖² / (c |p|)` up to `8 (k J / ε)² Σ_p 2 n |β_p|`.
Source for the method: arXiv:1105.0675, `thm:local`, line 1938. -/
theorem abs_lowestEnergy_loopHamiltonian_sub_le [Fintype V] [Fintype P] {d : ∀ v, XM v → ℝ}
    {Δ ε J : ℝ} {k : ℕ} (hΔ : 0 < Δ) (ha : ∀ e m, m ≠ oL e → Δ ≤ a e m)
    (hd : ∀ v m, m ≠ oM v → d v (oM v) + Δ ≤ d v m)
    (hplaq : ∀ p, (plaq p).2.links.card = (plaq p).2.length)
    (hk : ∀ p, (plaq p).2.length ≤ k)
    (hinj : Function.Injective fun p ↦ (plaq p).2.links) (hε : 0 < ε)
    (he : ∀ p, ε ≤ c * (plaq p).2.length) (hJ0 : 0 ≤ J)
    (hJ : ∀ e, ∑ p with e ∈ (plaq p).2.links, 2 * Fintype.card n * ‖β p‖ ≤ J)
    (hJΔ : 8 * J ≤ Δ) (hεJ : 4 * (k * J) ≤ ε) :
    |lowestEnergy (loopHamiltonian Λ link matter bM bL plaq β
        fun q ↦ ∑ e, a e (q.2 e) + ∑ v, d v (q.1 v)) -
        (∑ v, d v (oM v) - ∑ p, ‖toL2 (productBasis bM bL)
          (loopTerm Λ link matter plaq β p (productBasis bM bL (oM, oL)))‖ ^ 2 /
            (c * (plaq p).2.length))| ≤
      8 * (k * J / ε) ^ 2 * ∑ p, 2 * Fintype.card n * ‖β p‖ := by
  classical
  have hD := isDiagonalAddTerms_loopTerm Λ link matter bM bL hS plaq β
    (D₀ := (productBasis bM bL).constr ℂ fun q ↦
      ((∑ e, a e (q.2 e) + ∑ v, d v (q.1 v) : ℝ) : ℂ) • productBasis bM bL q)
    (ω := fun q ↦ ∑ e, a e (q.2 e) + ∑ v, d v (q.1 v)) fun q ↦ by rw [Module.Basis.constr_basis]
  have hrep := isVacuumConfig_productBasis (a := a) (d := d) oM oL hΔ.le
    (fun e m hm ↦ by rw [ha₀, zero_add]; exact ha e m hm) hd
  have hc : ∀ _ : P, c ≠ 0 := by
    rintro p rfl
    exact absurd (he p) (by rw [zero_mul]; exact not_le.mpr hε)
  -- a term on the vacuum excites exactly the links of its loop
  have hne : ∀ p j, (productBasis bM bL).repr (loopTerm Λ link matter plaq β p
      (productBasis bM bL (oM, oL))) j ≠ 0 → ∀ e, j.2 e ≠ oL e ↔ e ∈ (plaq p).2.links :=
    fun p j hj e ↦ by
      obtain ⟨p', h1, h2, h3⟩ := exists_path_of_repr_loopTerm Λ link matter bM bL plaq β hj
      rw [← h1]
      exact ne_iff_of_repr_wilsonLoop_vacuum Λ link matter bM bL oM oL hC ha₀ hU hU' (hc p)
        (by rw [h1, h2, hplaq]) h3 e
  have hlen : ∀ p, 0 < (plaq p).2.length := fun p ↦ by
    by_contra h
    have h1 := he p
    rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, mul_zero] at h1
    exact absurd h1 (not_le.mpr hε)
  have key := hD.abs_lowestEnergy_sub_le (supp := fun p ↦ (plaq p).2.links.map .inl)
    (e := fun p ↦ c * (plaq p).2.length) (ε := ε) (J := J) (k := k) hrep
    (isOutside_outsideUnits Λ link matter bM bL oM oL) hΔ
    (fun p ↦ commute_outsideUnits_loopTerm Λ link matter bM bL oM oL plaq β p)
    (fun p l hl q j hj ↦ by
      obtain ⟨p', h1, -, h3⟩ := exists_path_of_repr_loopTerm Λ link matter bM bL plaq β hj
      obtain ⟨h4, h5⟩ := eq_of_repr_wilsonLoop Λ link matter bM bL h3
      rcases l with e | v
      · have h6 : e ∉ p'.links := fun h ↦ hl (mem_map_of_mem _ (h1 ▸ h))
        simp only [excitedAt, Sum.elim_inl, h5 e h6]
      · simp only [excitedAt, Sum.elim_inr, h4])
    (fun p p' h ↦ commute_loopTerm Λ link matter plaq β ((disjoint_map _).mp h)) hε he
    (fun p q j hq hj _ ↦ by
      obtain ⟨p', h1, h2, h3⟩ := exists_path_of_repr_loopTerm Λ link matter bM bL plaq β hj
      have h4 := sum_energy_of_repr_wilsonLoop Λ link matter bM bL oL hC ha₀ hU hU'
        (p := p') (by rw [h1, h2, hplaq])
        (fun e he ↦ not_not.mp (hq (.inl e) (mem_map_of_mem _ (h1 ▸ he)))) h3
      simp only [h4, (eq_of_repr_wilsonLoop Λ link matter bM bL h3).1, h2]
      ring)
    (fun p ↦ by rw [card_map, hplaq]; exact hk p) hJ0
    (fun l ↦ by
      rcases l with e | v
      · refine le_trans (le_of_eq ?_) (hJ e)
        congr 1
        ext p
        simp
      · simpa using hJ0) hJΔ hεJ
    (fun p ↦ by
      by_contra h
      obtain ⟨e, he⟩ := card_pos.mp ((hplaq p).symm ▸ hlen p)
      exact (hne p _ h e).mpr he rfl)
    fun p p' h ↦ by
      rw [basisInner_apply]
      refine sum_eq_zero fun j hj ↦ ?_
      by_contra h1
      refine h (hinj (Finset.ext fun e ↦ ?_))
      rw [← hne p j (Finsupp.mem_support_iff.mp hj), ← hne p' j (right_ne_zero_of_mul h1)]
  simp only [ha₀, sum_const_zero, zero_add] at key
  exact key

/-! ### The norm of a loop on the vacuum -/

section Norm

variable {r : ℂ} (hadj : ∀ e i j, IsAdjoint (bL e) ((link e).U i j) ((link e).Urev j i))
  (hort : ∀ e i j k l, basisInner (bL e) ((link e).U i j (bL e (oL e)))
    ((link e).U k l (bL e (oL e))) = if i = k ∧ j = l then r else 0)
  (hort' : ∀ e i j k l, basisInner (bL e) ((link e).Urev i j (bL e (oL e)))
    ((link e).Urev k l (bL e (oL e))) = if i = k ∧ j = l then r else 0)

omit [Fintype E] in
/-- The Wilson line of a path is unchanged by the projection onto the vacuum of a link outside the
path. -/
theorem linkEmb_basisUnit_wilsonLine {x y : V} (p : Λ.Path x y) {e : E} (he : e ∉ p.links)
    (i j : n) : (GaugeSystem.tensor Λ link matter).linkEmb e (basisUnit (bL e) (oL e) (oL e))
      ((GaugeSystem.tensor Λ link matter).wilsonLine p i j (productBasis bM bL (oM, oL))) =
        (GaugeSystem.tensor Λ link matter).wilsonLine p i j (productBasis bM bL (oM, oL)) := by
  rw [← mul_apply_eq_comp, (commute_linkEmb_wilsonLine _ _ p he i j).eq, mul_apply_eq_comp,
    factorUnit_apply_of_eq (isFactorAction_linkEmb Λ link matter bM bL e) (o := oL e) (oL e) rfl]
  simp

omit [Fintype E] in
/-- The inner product of operators of one link on vectors with this link in the vacuum. -/
theorem basisInner_linkEmb_apply {e : E} {A A' B : Module.End ℂ (ML e)}
    (hA : IsAdjoint (bL e) A A') {x y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)}
    (hx : (GaugeSystem.tensor Λ link matter).linkEmb e (basisUnit (bL e) (oL e) (oL e)) x = x)
    (hy : (GaugeSystem.tensor Λ link matter).linkEmb e (basisUnit (bL e) (oL e) (oL e)) y = y) :
    basisInner (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).linkEmb e A x)
      ((GaugeSystem.tensor Λ link matter).linkEmb e B y) =
        basisInner (bL e) (A (bL e (oL e))) (B (bL e (oL e))) *
          basisInner (productBasis bM bL) x y := by
  classical
  have hρ := isFactorAction_linkEmb Λ link matter bM bL e
  have hP : IsAdjoint (bL e) (basisUnit (bL e) (oL e) (oL e)) (basisUnit (bL e) (oL e) (oL e)) :=
    basisInner_apply_of_basis fun k j ↦ by
      rw [basisUnit_basis, basisUnit_basis, map_smulₛₗ, LinearMap.smul_apply, map_smul,
        basisInner_basis]
      split_ifs <;> simp_all
  have h1 : basisUnit (bL e) (oL e) (oL e) * (A' * B) * basisUnit (bL e) (oL e) (oL e) =
      basisInner (bL e) (A (bL e (oL e))) (B (bL e (oL e))) •
        basisUnit (bL e) (oL e) (oL e) := (bL e).ext fun k ↦ by
    simp only [mul_apply_eq_comp, LinearMap.smul_apply]
    by_cases hk : k = oL e
    · rw [hk, basisUnit_basis_self, basisUnit, LinearMap.smulRight_apply, Module.Basis.coord_apply,
        ← basisInner_basis_left, ← hA]
    · rw [basisUnit_basis_of_ne _ hk, map_zero, map_zero, map_zero, smul_zero]
  rw [hρ.isAdjoint hA]
  conv_lhs => rw [← hx, ← hy]
  rw [hρ.isAdjoint hP, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul,
    ← map_mul, ← map_mul, mul_assoc, mul_assoc, ← mul_assoc A' B, ← mul_assoc, h1, map_smul,
    LinearMap.smul_apply, map_smul, hy, smul_eq_mul]

omit [Fintype E] in
/-- **One link in front of a family of vectors with this link in the vacuum**: if the entries of the
matrix `u` of link operators create orthogonal vectors of squared norm `r` from the vacuum, then
`⟨Σ_a u_{ia} w_{aj}, Σ_b u_{kb} w_{bl}⟩ = δ_{ik} r Σ_a ⟨w_{aj}, w_{al}⟩`. -/
theorem basisInner_sum_linkEmb {e : E} {u u' : Matrix n n (Module.End ℂ (ML e))}
    (hu : ∀ i j, IsAdjoint (bL e) (u i j) (u' j i))
    (hr : ∀ i j k l, basisInner (bL e) (u i j (bL e (oL e))) (u k l (bL e (oL e))) =
      if i = k ∧ j = l then r else 0)
    {w : n → n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)}
    (hw : ∀ a j, (GaugeSystem.tensor Λ link matter).linkEmb e
      (basisUnit (bL e) (oL e) (oL e)) (w a j) = w a j) (i j k l : n) :
    basisInner (productBasis bM bL)
      (∑ a, (GaugeSystem.tensor Λ link matter).linkEmb e (u i a) (w a j))
      (∑ b, (GaugeSystem.tensor Λ link matter).linkEmb e (u k b) (w b l)) =
        if i = k then r * ∑ a, basisInner (productBasis bM bL) (w a j) (w a l) else 0 := by
  simp only [map_sum, LinearMap.sum_apply,
    basisInner_linkEmb_apply Λ link matter bM bL oL (hu _ _) (hw _ _) (hw _ _), hr]
  rw [sum_comm]
  split_ifs with h
  · rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_eq_single a (fun b _ hb ↦ by rw [ite_eq_right fun h1 ↦ hb h1.2.symm, zero_mul])
      fun h1 ↦ absurd (mem_univ a) h1, ite_eq_left ⟨h, rfl⟩]
  · exact sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ by rw [ite_eq_right fun h1 ↦ h h1.1, zero_mul]

include hadj hort hort'

omit [Fintype E] in
/-- **The Wilson lines on the vacuum are orthogonal**: on a nonempty path that follows no link
twice, `⟨W_{ij} Ω, W_{kl} Ω⟩ = δ_{ik} δ_{jl} / n` if this holds on every link. -/
theorem basisInner_wilsonLine (hr : (Fintype.card n : ℂ) * r = 1) : ∀ {x y : V} (p : Λ.Path x y),
    p.links.card = p.length → 0 < p.length → ∀ i j k l,
      basisInner (productBasis bM bL)
        ((GaugeSystem.tensor Λ link matter).wilsonLine p i j (productBasis bM bL (oM, oL)))
        ((GaugeSystem.tensor Λ link matter).wilsonLine p k l (productBasis bM bL (oM, oL))) =
          if i = k ∧ j = l then r else 0 := by
  have hsum : ∀ {x y : V} (p : Λ.Path x y), (0 < p.length → ∀ i j k l,
      basisInner (productBasis bM bL)
        ((GaugeSystem.tensor Λ link matter).wilsonLine p i j (productBasis bM bL (oM, oL)))
        ((GaugeSystem.tensor Λ link matter).wilsonLine p k l (productBasis bM bL (oM, oL))) =
          if i = k ∧ j = l then r else 0) → ∀ j l,
      ∑ a, basisInner (productBasis bM bL)
        ((GaugeSystem.tensor Λ link matter).wilsonLine p a j (productBasis bM bL (oM, oL)))
        ((GaugeSystem.tensor Λ link matter).wilsonLine p a l (productBasis bM bL (oM, oL))) =
          if j = l then 1 else 0 := by
    classical
    intro x y p hp j l
    rcases Nat.eq_zero_or_pos p.length with h | h
    · cases p with
      | nil _ =>
        simp only [wilsonLine_nil, Matrix.one_apply]
        rw [sum_eq_single j (fun a _ ha ↦ by
            rw [ite_eq_right ha, LinearMap.zero_apply, map_zero, LinearMap.zero_apply])
          fun h1 ↦ absurd (mem_univ j) h1, ite_eq_left rfl]
        split_ifs with h1
        · rw [one_apply_eq_self, basisInner_basis, ite_eq_left rfl]
        · rw [LinearMap.zero_apply, map_zero]
      | forward e p => simp [Lattice.Path.length] at h
      | backward e p => simp [Lattice.Path.length] at h
    · simp only [hp h, true_and]
      split_ifs with h1
      · rw [sum_const, nsmul_eq_mul, card_univ, hr]
      · exact sum_const_zero
  intro x y p
  induction p with
  | nil _ => exact fun _ h ↦ absurd h (lt_irrefl 0)
  | forward e p ih =>
    intro hp _ i j k l
    obtain ⟨he, hp'⟩ := p.notMem_links_of_card e hp
    simp only [wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply, mul_apply_eq_comp]
    refine (basisInner_sum_linkEmb Λ link matter bM bL oL (u := (link e).U) (hadj e) (hort e)
      (fun a j ↦ linkEmb_basisUnit_wilsonLine Λ link matter bM bL oM oL p he a j) i j k l).trans ?_
    rw [hsum p (ih hp')]
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]
  | backward e p ih =>
    intro hp _ i j k l
    obtain ⟨he, hp'⟩ := p.notMem_links_of_card e hp
    simp only [wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply, mul_apply_eq_comp]
    refine (basisInner_sum_linkEmb Λ link matter bM bL oL (u := (link e).Urev)
      (fun i j ↦ (hadj e j i).symm) (hort' e)
      (fun a j ↦ linkEmb_basisUnit_wilsonLine Λ link matter bM bL oM oL p he a j) i j k l).trans ?_
    rw [hsum p (ih hp')]
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]

omit [Fintype E] in
/-- **A loop on the vacuum is a unit vector**, if the link variables on the vacuum of a link satisfy
the orthogonality relations `⟨U_{ij} 0, U_{kl} 0⟩ = δ_{ik} δ_{jl} / n` and their reverses too. -/
theorem norm_wilsonLoop_vacuum (hr : (Fintype.card n : ℂ) * r = 1) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) (hp0 : 0 < p.length) :
    ‖toL2 (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).wilsonLoop p
      (productBasis bM bL (oM, oL)))‖ = 1 := by
  have h1 : ((‖toL2 (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).wilsonLoop p
      (productBasis bM bL (oM, oL)))‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [ofReal_norm_toL2_sq]
    simp only [wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum,
      basisInner_wilsonLine Λ link matter bM bL oM oL hadj hort hort' hr p hp hp0, and_self]
    simp [hr]
  have h2 : ‖toL2 (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).wilsonLoop p
      (productBasis bM bL (oM, oL)))‖ ^ 2 = 1 := by exact_mod_cast h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

end Norm

end Loops

end GaugeSystem

end LGT

end
