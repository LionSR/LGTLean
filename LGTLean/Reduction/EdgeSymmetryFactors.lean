/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EdgeSymmetry
import LGTLean.Reduction.PositionParityEntropy

/-!
# The conditions on the dressed states as products of unitary operators of single sites

The involutions of `LGTLean/Reduction/EdgeSymmetry.lean` are products of unitary operators of single
sites and edges that do not change the states of the sites and edges but only the qubits
(`LGT.PositionParity.IsUnitaryFactors`):

* `LGT.PositionParity.exists_idleFactors`, at one site or edge;
* `LGT.PositionParity.exists_gaussFactors`, at the sites with the position `x` and the edges that
  end there;
* `LGT.PositionParity.exists_fluxFactors`, at the edges that touch the path.

A function is a state without strings if and only if these involutions and the lifted operators fix
it (`LGT.PositionParity.mem_dressedSubspace_iff_fixed`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.YangMills.MatterSites
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace PositionParity

variable {S α P F : Type*} [Fintype S] [DecidableEq S] [Fintype F] [DecidableEq F]
  {M : Type*} [AddCommGroup M] [Module ℂ M] {B : Module.Basis α ℂ M}

local notation "𝐂" => configBasisL2 (S ⊕ F) (α × Bool)

/-- **`X` is the product of the unitary operators `A_y`** of the sites and edges in `T`, with the
adjoints `A'_y`, and the `A_y` change the qubits only. -/
structure IsUnitaryFactors (B : Module.Basis α ℂ M) (X : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ))
    (T : Finset (S ⊕ F)) (A A' : S ⊕ F → Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ))) : Prop where
  /-- The product. -/
  product : IsSiteProduct (qubitBasis B) X A
  /-- The product of the adjoints. -/
  product_adjoint : IsSiteProduct (qubitBasis B) X A'
  /-- The adjoints. -/
  isAdjoint : ∀ y, IsAdjoint (qubitBasis B) (A y) (A' y)
  /-- The adjoint is the inverse. -/
  adjoint_mul : ∀ y, A' y * A y = 1
  /-- The adjoint is the inverse. -/
  mul_adjoint : ∀ y, A y * A' y = 1
  /-- The states of the sites and edges do not change. -/
  fst_eq : ∀ y l l', (qubitBasis B).repr (A y (qubitBasis B l')) l ≠ 0 → l.1 = l'.1
  /-- The states of the sites and edges do not change. -/
  fst_eq_adjoint : ∀ y l l', (qubitBasis B).repr (A' y (qubitBasis B l')) l ≠ 0 → l.1 = l'.1
  /-- Only the sites in `T` have a factor. -/
  eq_one : ∀ y ∉ T, A y = 1
  /-- Only the sites in `T` have a factor. -/
  eq_one_adjoint : ∀ y ∉ T, A' y = 1

omit [Fintype S] [DecidableEq S] [Fintype F] [DecidableEq F] in
theorem IsUnitaryFactors.symm [Fintype S] [Fintype F]
    {X : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ)} {T : Finset (S ⊕ F)}
    {A A' : S ⊕ F → Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ))} (h : IsUnitaryFactors B X T A A') :
    IsUnitaryFactors B X T A' A :=
  ⟨h.product_adjoint, h.product, fun y ↦ (h.isAdjoint y).symm, h.mul_adjoint, h.adjoint_mul,
    h.fst_eq_adjoint, h.fst_eq, h.eq_one_adjoint, h.eq_one⟩

omit [DecidableEq S] [DecidableEq F] in
/-- Diagonal signs. -/
theorem isUnitaryFactors_diagonal {s : (S ⊕ F → α × Bool) → ℂ} {d : S ⊕ F → α × Bool → ℂ}
    (hs : ∀ K, s K = ∏ y, d y (K y)) (hd : ∀ y l, d y l * d y l = 1) {T : Finset (S ⊕ F)}
    (hT : ∀ y ∉ T, ∀ l, d y l = 1) :
    IsUnitaryFactors B (diagonalEnd 𝐂 s) T (fun y ↦ diagonalEnd (qubitBasis B) (d y))
      fun y ↦ diagonalEnd (qubitBasis B) (d y) := by
  classical
  have h1 : ∀ y, IsAdjoint (qubitBasis B) (diagonalEnd (qubitBasis B) (d y))
      (diagonalEnd (qubitBasis B) (d y)) := fun y ↦ isAdjoint_iff.2 fun l l' ↦ by
    rw [diagonalEnd_basis, diagonalEnd_basis, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : l = l'
    · subst h
      rcases mul_self_eq_one_iff.1 (hd y l) with h2 | h2 <;> simp [h2]
    · simp [h, Ne.symm h]
  have h2 : ∀ y, diagonalEnd (qubitBasis B) (d y) * diagonalEnd (qubitBasis B) (d y) = 1 := fun y ↦
    (qubitBasis B).ext fun l ↦ by
      rw [diagonalEnd_mul_diagonalEnd, diagonalEnd_basis, hd, one_smul]; rfl
  have h3 : ∀ y l l', (qubitBasis B).repr (diagonalEnd (qubitBasis B) (d y) (qubitBasis B l')) l ≠ 0
      → l.1 = l'.1 := fun y l l' h ↦ by
    rw [diagonalEnd_basis, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] at h
    rw [(ite_ne_right_iff.1 (right_ne_zero_of_mul h)).1]
  have h4 : ∀ y ∉ T, diagonalEnd (qubitBasis B) (d y) = 1 := fun y hy ↦
    (qubitBasis B).ext fun l ↦ by rw [diagonalEnd_basis, hT y hy, one_smul]; rfl
  exact ⟨isSiteProduct_diagonalEnd hs, isSiteProduct_diagonalEnd hs, h1, h2, h2, h3, h3, h4, h4⟩

omit [DecidableEq S] [DecidableEq F] in
theorem exists_idleFactors (o : α) (y : S ⊕ F) :
    ∃ A A', IsUnitaryFactors B (idleEnd (S := S) (F := F) o y) {y} A A' := by
  classical
  refine ⟨_, _, isUnitaryFactors_diagonal (d := fun y' l ↦ if y' = y then idleSignAt o y l else 1)
    (fun K ↦ ?_) (fun y' l ↦ ?_) fun y' hy l ↦ ite_eq_right fun h ↦ hy (Finset.mem_singleton.2 h)⟩
  · rw [Finset.prod_ite_eq' Finset.univ y fun y' ↦ idleSignAt o y (K y'),
      ite_eq_left (Finset.mem_univ _)]
  · split_ifs
    exacts [idleSignAt_mul_self o y l, one_mul 1]

section Order

variable [LinearOrder P] {Γ : Lattice P F}

/-- The sites and edges at a position. -/
def gaussSitesAt (Γ : Lattice P F) (pos : S → P) (x : P) : Finset (S ⊕ F) :=
  (Finset.univ.filter fun s ↦ pos s = x).disjSum
    (Finset.univ.filter fun f ↦ Γ.src f = x ∨ Γ.dst f = x)

omit [DecidableEq S] in
/-- **The factors of the Gauss law** at a position with an edge. The constant `σ_x` belongs to that
edge. -/
theorem exists_gaussFactors {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1) {pos : S → P} {q : S → α → ℂ}
    (hq : ∀ s a, q s a * q s a = 1) {x : P} {f₀ : F} (hf₀ : Γ.src f₀ = x ∨ Γ.dst f₀ = x) :
    ∃ A A', IsUnitaryFactors B (gaussEnd Γ (siteParity σ pos q) x) (gaussSitesAt Γ pos x) A A' := by
  let d : S ⊕ F → α × Bool → ℂ := Sum.elim (fun s l ↦ if pos s = x then q s l.1 else 1)
    fun f l ↦ (if f = f₀ then σ x else 1) * ((if Γ.src f = x then bitSign l.2 else 1) *
      if Γ.dst f = x then bitSign l.2 else 1)
  refine ⟨_, _, isUnitaryFactors_diagonal (d := d) (fun K ↦ ?_) (fun y l ↦ ?_) fun y hy l ↦ ?_⟩
  · rw [gaussSign, siteParity, Fintype.prod_sum_type]
    simp only [d, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_mul_distrib (s := (Finset.univ : Finset F)), Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_univ _), vertexSign]
    simp only [edgeBits]
    ring
  · have h1 : ∀ (p : Prop) [Decidable p] (z : ℂ), z * z = 1 →
        (if p then z else 1) * (if p then z else 1) = 1 := fun p _ z hz ↦ by
      split_ifs
      exacts [hz, one_mul 1]
    rcases y with s | f
    · exact h1 _ _ (hq _ _)
    · have h2 := h1 (f = f₀) _ (hσ x)
      have h3 := h1 (Γ.src f = x) _ (bitSign_mul_self l.2)
      have h4 := h1 (Γ.dst f = x) _ (bitSign_mul_self l.2)
      simp only [d, Sum.elim_inr]
      generalize (if f = f₀ then σ x else 1) = z₁ at *
      generalize (if Γ.src f = x then bitSign l.2 else 1) = z₂ at *
      generalize (if Γ.dst f = x then bitSign l.2 else 1) = z₃ at *
      linear_combination z₂ * z₂ * (z₃ * z₃) * h2 + z₃ * z₃ * h3 + h4
  · rcases y with s | f
    · exact ite_eq_right fun h ↦ hy (Finset.inl_mem_disjSum.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    · have h1 : ¬(Γ.src f = x ∨ Γ.dst f = x) := fun h ↦ hy (Finset.inr_mem_disjSum.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      rw [not_or] at h1
      have h2 : f ≠ f₀ := by rintro rfl; exact hf₀.elim h1.1 h1.2
      simp [d, h1.1, h1.2, h2]

variable [Fintype P]

/-- The edges that touch the edges in `R`. -/
def touchingEdges (Γ : Lattice P F) (R : Finset F) : Finset F :=
  Finset.univ.filter fun g ↦ ∃ f ∈ R, Γ.Touches f g

/-- **The factors of a flip along a closed path** that contains an edge an odd number of times. -/
theorem exists_fluxFactors {x : P} (p : Γ.Path x x) {f₀ : F} (hf₀ : pathBits p f₀ = true) :
    ∃ A A', IsUnitaryFactors B (fluxEnd S α Γ (pathBits p))
      ((touchingEdges Γ p.links).map Function.Embedding.inr) A A' := by
  classical
  obtain ⟨c, hc, h⟩ := exists_edgeSign_addBits_pathBits p
  set R : Finset F := Finset.univ.filter fun f ↦ pathBits p f = true with hR
  have hbits : bitsOf R = pathBits p := funext fun f ↦ by
    rw [bitsOf, hR]
    cases h1 : pathBits p f <;> simp [h1]
  have hflux : fluxEnd S α Γ (pathBits p) = c • edgeEnd S α R p.interlaced :=
    (𝐂).ext fun K ↦ by
      rw [fluxEnd_basis, LinearMap.smul_apply, edgeEnd_basis, smul_smul, flipEdges_eq, hbits, h]
      congr 1
      linear_combination c * (∏ g ∈ p.interlaced, bitSign (edgeBits K g)) *
        edgeSign_mul_self (Γ := Γ) (edgeBits K)
  -- the edges of the flip belong to the path
  have hlinks : ∀ {x y : P} (p : Γ.Path x y) f, pathBits p f = true → f ∈ p.links := by
    intro x y p
    have key : ∀ (e : F) (q : F → Bool) (T : Finset F), (∀ f, q f = true → f ∈ T) →
        ∀ f, addBits (oneBit e) q f = true → f ∈ insert e T := fun e q T hq f hf ↦ by
      by_cases h1 : f = e
      · exact h1 ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hq f (by simpa [addBits, oneBit, h1] using hf))
    induction p with
    | nil v => intro f hf; exact absurd hf (by simp [pathBits])
    | forward e p ih => exact key e _ _ ih
    | backward e p ih => exact key e _ _ ih
  have hT : ∀ f ∈ R ∪ p.interlaced, f ∈ touchingEdges Γ p.links := fun f hf ↦ by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hf with h1 | h1
    · exact ⟨f, hlinks p f (Finset.mem_filter.1 h1).2, Γ.touches_self f⟩
    · exact Lattice.Path.exists_touches_of_mem_interlaced p h1
  have hstar : star c = c := by
    rcases mul_self_eq_one_iff.1 hc with h1 | h1 <;> rw [h1] <;> simp
  -- the constant belongs to one edge
  let z : S ⊕ F → ℂ := fun y ↦ if y = .inr f₀ then c else 1
  have hz : ∀ y, z y * z y = 1 := fun y ↦ by
    simp only [z]; split_ifs; exacts [hc, one_mul 1]
  have hzs : ∀ y, star (z y) = z y := fun y ↦ by
    simp only [z]; split_ifs; exacts [hstar, star_one _]
  have hzp : ∏ y, z y = c := by
    rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have hprod : ∀ {X : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ)}
      {A : S ⊕ F → Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ))}, IsSiteProduct (qubitBasis B) X A →
        IsSiteProduct (qubitBasis B) (c • X) fun y ↦ z y • A y := fun {X A} hX J K ↦ by
    simp only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, hzp, hX J K]
  have hadj : c • edgeEndAdjoint S α R p.interlaced = fluxEnd S α Γ (pathBits p) := by
    -- the adjoint of an involution of norm one is the involution
    have h1 : IsAdjoint 𝐂 (fluxEnd S α Γ (pathBits p)) (c • edgeEndAdjoint S α R p.interlaced) := by
      have h2 := (isAdjoint_edgeEnd (S := S) (α := α) (R := R) (Z := p.interlaced)).smul c
      rwa [hstar, ← hflux] at h2
    have h3 : c • edgeEndAdjoint S α R p.interlaced * fluxEnd S α Γ (pathBits p) = 1 := by
      have h4 := ((isSiteProduct_edgeEndAdjoint (S := S) (R := R) (Z := p.interlaced)
        (B := B)).mul isSiteProduct_edgeEnd).unique (X' := 1) (by
          rw [show edgeFactorsAdjoint S B R p.interlaced * edgeFactors S B R p.interlaced = 1 from
            funext fun y ↦ (edgeFactors_unitary y).2.1]
          exact .one)
      rw [hflux, smul_mul_smul_comm, hc, one_smul, h4]
    calc c • edgeEndAdjoint S α R p.interlaced
        = c • edgeEndAdjoint S α R p.interlaced * (fluxEnd S α Γ (pathBits p) *
            fluxEnd S α Γ (pathBits p)) := by rw [fluxEnd_mul_self, mul_one]
      _ = _ := by rw [← mul_assoc, h3, one_mul]
  have hfst : ∀ (r t : Bool) (l l' : α × Bool), (qubitBasis B).repr
      (qubitOp B r t (qubitBasis B l')) l ≠ 0 → l.1 = l'.1 := fun r t l l' h ↦ by
    rw [qubitOp_basis, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] at h
    rw [← (ite_ne_right_iff.1 (right_ne_zero_of_mul h)).1]
  have hone : ∀ y ∉ (touchingEdges Γ p.links).map (Function.Embedding.inr (α := S)),
      z y = 1 ∧ edgeFactors S B R p.interlaced y = 1 := fun y hy ↦ by
    refine ⟨ite_eq_right ?_, edgeFactors_eq_one fun h1 ↦ ?_⟩
    · rintro rfl
      exact hy (Finset.mem_map_of_mem _ (hT f₀ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₀⟩))))
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 h1
      exact hy (Finset.mem_map_of_mem _ (hT f hf))
  refine ⟨fun y ↦ z y • edgeFactors S B R p.interlaced y,
    fun y ↦ z y • edgeFactorsAdjoint S B R p.interlaced y,
    hflux ▸ hprod isSiteProduct_edgeEnd, hadj ▸ hprod isSiteProduct_edgeEndAdjoint, fun y ↦ ?_,
    fun y ↦ ?_, fun y ↦ ?_, fun y l l' h ↦ ?_, fun y l l' h ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 := (edgeFactors_unitary (B := B) (R := R) (Z := p.interlaced) y).1.smul (z y)
    rwa [hzs] at h1
  · rw [smul_mul_smul_comm, hz, one_smul, (edgeFactors_unitary y).2.1]
  · rw [smul_mul_smul_comm, hz, one_smul, (edgeFactors_unitary y).2.2]
  · rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    have h1 := right_ne_zero_of_mul h
    rcases y with s | f
    · change (qubitBasis B).repr (qubitBasis B l') l ≠ 0 at h1
      rw [Module.Basis.repr_self, Finsupp.single_apply] at h1
      rw [(ite_ne_right_iff.1 h1).1]
    · exact hfst _ _ _ _ h1
  · rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    have h1 := right_ne_zero_of_mul h
    rcases y with s | f
    · change (qubitBasis B).repr (qubitBasis B l') l ≠ 0 at h1
      rw [Module.Basis.repr_self, Finsupp.single_apply] at h1
      rw [(ite_ne_right_iff.1 h1).1]
    · change (qubitBasis B).repr (qubitOpAdjoint B _ _ (qubitBasis B l')) l ≠ 0 at h1
      rw [qubitOpAdjoint, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
      exact hfst _ _ _ _ (right_ne_zero_of_mul h1)
  · rw [(hone y hy).1, (hone y hy).2, one_smul]
  · have h1 := (edgeFactors_unitary (B := B) (R := R) (Z := p.interlaced) y).2.1
    rw [(hone y hy).2, mul_one] at h1
    rw [(hone y hy).1, h1, one_smul]

/-! ### The states without strings -/

variable {w : P → (S → α) → ℂ} {o : α}

theorem isL2Bounded_fluxEnd {x : P} (p : Γ.Path x x) {f₀ : F} (hf₀ : pathBits p f₀ = true) :
    IsL2Bounded 𝐂 (fluxEnd S α Γ (pathBits p)) 1 := by
  obtain ⟨A, A', h⟩ := exists_fluxFactors (S := S)
    (B := (Finsupp.basisSingleOne : Module.Basis α ℂ (α →₀ ℂ))) p hf₀
  exact h.product.isL2Bounded h.product_adjoint h.isAdjoint h.adjoint_mul

/-- **The action of a flip** on a square-summable function. -/
theorem extendL2_fluxEnd_apply {x : P} (p : Γ.Path x x) {f₀ : F} (hf₀ : pathBits p f₀ = true)
    (φ : ConfigL2 (S ⊕ F) (α × Bool)) (K : S ⊕ F → α × Bool) :
    extendL2 𝐂 (fluxEnd S α Γ (pathBits p)) φ K =
      edgeSign Γ (addBits (edgeBits K) (pathBits p)) * edgeSign Γ (edgeBits K) *
        φ (addToEdges (pathBits p) K) := by
  have hb := isL2Bounded_fluxEnd (S := S) (α := α) p hf₀
  have ha : IsAdjoint 𝐂 (fluxEnd S α Γ (pathBits p)) (fluxEnd S α Γ (pathBits p)) := by
    obtain ⟨A, A', h⟩ := exists_fluxFactors (S := S)
      (B := (Finsupp.basisSingleOne : Module.Basis α ℂ (α →₀ ℂ))) p hf₀
    exact h.product.isAdjoint h.product_adjoint h.isAdjoint
  have hstar : ∀ ε, star (edgeSign Γ ε) = edgeSign Γ ε := fun ε ↦ by
    rcases mul_self_eq_one_iff.1 (edgeSign_mul_self (Γ := Γ) ε) with h | h <;> rw [h] <;> simp
  rw [← inner_ketL2, ← ContinuousLinearMap.adjoint_inner_left, adjoint_extendL2 zero_le_one hb ha,
    ← toL2_configBasisL2, extendL2_toL2 hb, fluxEnd_basis, map_smul, toL2_configBasisL2,
    inner_smul_left, inner_ketL2]
  congr 1
  exact (star_mul' _ _).trans (by rw [hstar, hstar])

omit [DecidableEq S] [Fintype P] in
theorem isIdle_iff {K : S ⊕ F → α × Bool} : IsIdle o K ↔ ∀ y, idleSignAt o y (K y) = 1 := by
  have h1 : ∀ y l, idleSignAt o y l = 1 ↔ IsIdleAt o (S := S) (F := F) y l := fun y l ↦ by
    rw [idleSignAt]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by norm_num) h
  simp only [h1]
  exact ⟨fun h y ↦ by rcases y with s | f; exacts [h.1 s, h.2 f], fun h ↦
    ⟨fun s ↦ h (.inl s), fun f ↦ h (.inr f)⟩⟩

/-- **The states without strings are the common fixed points.** The Gauss law is imposed at the
positions `ν` with an edge; at the others there is no site. Every plaquette has an edge `f_p` that
it contains an odd number of times. -/
theorem mem_dressedSubspace_iff_fixed {I Q N : Type*} {plaq : Q → Σ x : P, Γ.Path x x}
    {fp : Q → F} (hfp : ∀ p, pathBits (plaq p).2 (fp p) = true) {nx : N → P}
    (hw : ∀ x k, w x k * w x k = 1)
    (hnx : ∀ x, (∀ ν, nx ν ≠ x) → ∀ ε k, vertexSign Γ ε x = w x k)
    {U' : I → ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)}
    (hc : ∀ i, Commute (U' i) (dress Γ)) {φ : ConfigL2 (S ⊕ F) (α × Bool)} :
    φ ∈ dressedSubspace Γ w o plaq U' ↔ (∀ y, extendL2 𝐂 (idleEnd o y) φ = φ) ∧
      (∀ ν, extendL2 𝐂 (gaussEnd Γ w (nx ν)) φ = φ) ∧
      (∀ p, extendL2 𝐂 (fluxEnd S α Γ (pathBits (plaq p).2)) φ = φ) ∧ ∀ i, U' i φ = φ := by
  have h1 : (∀ y, extendL2 𝐂 (idleEnd o y) φ = φ) ↔ ∀ K, ¬IsIdle o K → φ K = 0 := by
    have h2 : ∀ y, extendL2 𝐂 (idleEnd o y) φ = φ ↔ ∀ K, idleSignAt o y (K y) ≠ 1 → φ K = 0 :=
      fun y ↦ extendL2_diagonalEnd_eq_iff (fun K ↦ idleSignAt_mul_self o y (K y)) φ
    simp only [h2]
    constructor
    · intro h K hK
      rw [isIdle_iff, not_forall] at hK
      obtain ⟨y, hy⟩ := hK
      exact h y K hy
    · exact fun h y K hK ↦ h K fun h3 ↦ hK (isIdle_iff.1 h3 y)
  rw [mem_dressedSubspace_iff hc, h1]
  refine and_congr_right fun hidle ↦ and_congr ?_ (and_congr ?_ Iff.rfl)
  · -- the Gauss laws
    have h2 : ∀ x, extendL2 𝐂 (gaussEnd Γ w x) φ = φ ↔ ∀ K, gaussSign Γ w x K ≠ 1 → φ K = 0 :=
      fun x ↦ extendL2_diagonalEnd_eq_iff (gaussSign_mul_self hw x) φ
    have h3 : ∀ x ε k, gaussSign Γ w x (addEdges o ε k) = 1 ↔ vertexSign Γ ε x = w x k :=
      fun x ε k ↦ by
        change w x k * vertexSign Γ ε x = 1 ↔ _
        have h4 := hw x k
        constructor
        · intro h; linear_combination w x k * h - vertexSign Γ ε x * h4
        · intro h; rw [h, h4]
    simp only [h2]
    constructor
    · intro h ν K hK
      by_cases hK0 : IsIdle o K
      · rw [hK0.eq_addEdges] at hK ⊢
        exact h _ _ fun h5 ↦ hK ((h3 _ _ _).2 (h5 _))
      · exact hidle K hK0
    · intro h ε k hk
      obtain ⟨x, hx⟩ := not_forall.1 hk
      by_cases hν : ∃ ν, nx ν = x
      · obtain ⟨ν, rfl⟩ := hν
        exact h ν _ fun h5 ↦ hx ((h3 _ _ _).1 h5)
      · exact absurd (hnx x (not_exists.1 hν) ε k) hx
  · -- the fluxes
    refine forall_congr' fun p ↦ ⟨fun h ↦ lp.ext (funext fun K ↦ ?_), fun h ε k ↦ ?_⟩
    · rw [extendL2_fluxEnd_apply _ (hfp p)]
      by_cases hK : IsIdle o K
      · have h4 := h (edgeBits K) fun s ↦ (K (.inl s)).1
        have h5 : addEdges o (addBits (edgeBits K) (pathBits (plaq p).2)) (fun s ↦ (K (.inl s)).1) =
            addToEdges (pathBits (plaq p).2) K := by
          conv_rhs => rw [hK.eq_addEdges]
          funext s
          rcases s with s | f <;> rfl
        have h6 : addEdges o (edgeBits K) (fun s ↦ (K (.inl s)).1) = K := hK.eq_addEdges.symm
        rwa [h5, h6] at h4
      · have h4 : ¬IsIdle o (addToEdges (pathBits (plaq p).2) K) := fun h5 ↦ hK ⟨h5.1, h5.2⟩
        rw [hidle K hK, hidle _ h4, mul_zero]
    · have h4 := extendL2_fluxEnd_apply _ (hfp p) φ (addEdges o ε k)
      rw [h] at h4
      have h5 : addToEdges (pathBits (plaq p).2) (addEdges o ε k) =
          addEdges o (addBits ε (pathBits (plaq p).2)) k :=
        funext fun s ↦ by rcases s with s | f <;> rfl
      rw [h5] at h4
      exact h4.symm

/-- The lifted operators commute with the sign `W`. -/
theorem commute_liftEnd_dress {X : Module.End ℂ ((S → α) →₀ ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (hX : IsL2Bounded (configBasisL2 S α) X C) :
    Commute (extendL2 𝐂 (liftEnd F X)) (dress Γ) := by
  have hX' := isL2Bounded_liftEnd (F := F) hC hX
  have hD : IsL2Bounded 𝐂 (diagonalEnd 𝐂 fun K ↦ edgeSign Γ (edgeBits K)) 1 :=
    isL2Bounded_diagonalEnd zero_le_one fun K ↦
      (norm_eq_one_of_mul_self (edgeSign_mul_self (Γ := Γ) (edgeBits K))).le
  have h1 : Commute (liftEnd F X) (diagonalEnd 𝐂 fun K ↦ edgeSign Γ (edgeBits K)) := by
    have h2 : ∀ (r : Frame S α F) x, diagonalEnd 𝐂 (fun K ↦ edgeSign Γ (edgeBits K))
        (frameEnd r x) = edgeSign Γ (fun f ↦ (r.2 f).2) • frameEnd r x := fun r x ↦ by
      have h3 : diagonalEnd 𝐂 (fun K ↦ edgeSign Γ (edgeBits K)) ∘ₗ frameEnd r =
          edgeSign Γ (fun f ↦ (r.2 f).2) • frameEnd r := (configBasisL2 S α).ext fun k ↦ by
        rw [LinearMap.comp_apply, frameEnd_basis, diagonalEnd_basis, LinearMap.smul_apply,
          frameEnd_basis]
        rfl
      exact LinearMap.congr_fun h3 x
    refine end_ext fun r k ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h2, map_smul, liftEnd_frameEnd, h2]
  rw [Commute, SemiconjBy, dress, ← extendL2_mul hC hX' hD, ← extendL2_mul zero_le_one hD hX',
    h1.eq]

end Order

end PositionParity

end LGT

end
