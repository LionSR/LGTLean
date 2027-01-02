import LGTLean.States.PlanarAreaLaw

/-!
# A gap implies the area law in the plane, for sites with infinitely many states: the proof

The definitions and the statement are those of `PlanarAreaLaw.Challenge`. The theorem is derived
from `LGT.LocalCutoff.exists_configEntropy_le`.
-/

open Filter

open scoped ComplexConjugate ENNReal InnerProductSpace Matrix lp

noncomputable section

namespace LGTComparator.PlanarAreaLaw

/-! ### The lattice -/

/-- **The square lattice in `Λ ⊆ ℤ²`**: edges join nearest neighbours that both belong to `Λ`. -/
def lattice (Λ : Finset (ℤ × ℤ)) : SimpleGraph Λ :=
  SimpleGraph.fromRel fun v w ↦ w.val = v.val + (1, 0) ∨ w.val = v.val + (0, 1)

open scoped Classical in
/-- **The boundary** `∂A`: the pairs of nearest neighbours `v ∈ A`, `w ∈ Λ ∖ A`. -/
def boundary {Λ : Finset (ℤ × ℤ)} (A : Finset Λ) : Finset (Λ × Λ) :=
  Finset.univ.filter fun p ↦ p.1 ∈ A ∧ p.2 ∉ A ∧ (lattice Λ).Adj p.1 p.2

/-! ### The Hamiltonian -/

open scoped Classical in
/-- The basis vector `|x⟩` of `ℓ²(X)`. -/
def ket {X : Type*} (x : X) : ℓ²(X, ℂ) := lp.single 2 x 1

/-- **The numbers on which the constant of the area law may depend**, next to the gap. -/
structure Bounds where
  /-- the number of links at a point of the lattice -/
  b : ℕ
  /-- the range of a term -/
  R : ℕ
  /-- the number of terms that act on a link -/
  n : ℕ
  /-- the norm of a term -/
  τ : ℝ
  /-- the number of products in a term -/
  N : ℕ
  /-- the coefficient of a product in a term -/
  J : ℝ
  /-- the growth of the energy of a link with the height -/
  φ : ℕ → ℝ
  /-- the coefficient in the upper bound of the energy of a link -/
  c : ℝ
  /-- the power in the upper bound of the energy of a link -/
  a : ℕ
  /-- an inverse temperature -/
  β : ℝ
  /-- the partition function of a link at this temperature -/
  Z : ℝ

variable {E K P : Type*} [Fintype E] [Fintype P]

/-- `T` is **a sum of `N` products of operators on the links in `S`**,
`T = Σ_i z_i ⨂_e O_{i,e}` with `|z_i| ≤ J`, `‖O_{i,e}‖ ≤ 1` and `O_{i,e} = 1` for `e ∉ S`. The
equation is stated for the matrix elements `⟨x| T |y⟩`. -/
def IsSumOfProducts (S : Finset E) (T : ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)) (N : ℕ) (J : ℝ) : Prop :=
  ∃ (z : Fin N → ℂ) (O : Fin N → E → ℓ²(K, ℂ) →L[ℂ] ℓ²(K, ℂ)),
    (∀ i, ‖z i‖ ≤ J) ∧ (∀ i e, ‖O i e‖ ≤ 1) ∧ (∀ i, ∀ e ∉ S, O i e = 1) ∧
      ∀ x y : E → K, T (ket y) x = ∑ i, z i * ∏ e, O i e (ket (y e)) (x e)

open scoped Classical in
/-- **The hypotheses on the Hamiltonian** `H = Σ_e u_e(k_e) + Σ_p T_p`. The link `e` is at the point
`pos e` of `Λ`, and `T_p` acts on the links in `S_p`. A function `f : K → ℕ`, the height, measures
how far a basis state is from the state `o`, as `|l|` does for an integer electric flux `l`. -/
structure IsPlanar (D : Bounds) {Λ : Finset (ℤ × ℤ)} (pos : E → Λ) (u : E → K → ℝ)
    (T : P → ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)) (S : P → Finset E) (f : K → ℕ) (o : K) : Prop where
  /-- At most `b` links are at the same point. -/
  card_links_le : ∀ v, (Finset.univ.filter fun e ↦ pos e = v).card ≤ D.b
  /-- The links of a term are within distance `R` of each other, in the graph of `Λ`. -/
  range_le : ∀ p, ∀ e ∈ S p, ∀ e' ∈ S p, (lattice Λ).edist (pos e) (pos e') ≤ D.R
  /-- At most `n` terms act on a link. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ D.n
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ p, IsSelfAdjoint (T p)
  /-- The terms have norm at most `τ`. -/
  norm_le : ∀ p, ‖T p‖ ≤ D.τ
  /-- Every term is a sum of `N` products of operators on the links in `S_p`. -/
  isSumOfProducts : ∀ p, IsSumOfProducts (S p) (T p) D.N D.J
  /-- A term changes the height of a link by at most one: `⟨x| T_p |y⟩ = 0` if the height of a link
  in `x` is larger by more than one than in `y`; the terms are self-adjoint. -/
  height_le : ∀ p e (x y : E → K), f (y e) + 1 < f (x e) → T p (ket y) x = 0
  /-- The energy of a link is nonnegative. -/
  energy_nonneg : ∀ e l, 0 ≤ u e l
  /-- The energy of a link vanishes in the state `o`. -/
  energy_zero : ∀ e, u e o = 0
  /-- The energy of a link grows with the height. -/
  le_energy : ∀ e l, D.φ (f l) ≤ u e l
  /-- The energy of a link grows at most like a power of the height. -/
  energy_le : ∀ e l, u e l ≤ D.c * (1 + f l) ^ D.a
  /-- The partition function of a link is at most `Z` at one temperature. -/
  partition_le : ∀ e (s : Finset K), ∑ l ∈ s, Real.exp (-(D.β * u e l)) ≤ D.Z

/-- `Ω` is **a normalized ground state of `H = Σ_e u_e(k_e) + Σ_p T_p` with the energy `E₀` and the
gap `Δ`**: `H Ω = E₀ Ω`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for every `y` with finite support that is
orthogonal to `Ω`. -/
structure IsGappedGroundState (u : E → K → ℝ) (T : P → ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ))
    (Ω : ℓ²(E → K, ℂ)) (E₀ Δ : ℝ) : Prop where
  norm_eq_one : ‖Ω‖ = 1
  eigen : ∀ k, ((∑ e, u e (k e) : ℝ) : ℂ) * Ω k + ∑ p, T p Ω k = E₀ * Ω k
  gap : ∀ y : ℓ²(E → K, ℂ), (Function.support y).Finite → ⟪Ω, y⟫_ℂ = 0 →
    (E₀ + Δ) * ‖y‖ ^ 2 ≤ ∑' k, (∑ e, u e (k e)) * ‖y k‖ ^ 2 + ∑ p, (⟪y, T p y⟫_ℂ).re

/-! ### The entropy -/

/-- For a finite matrix `M` with `M Mᴴ = p ρ`, where `ρ` is a density matrix, the number `p S(ρ)`
with `S(ρ) = -tr ρ log ρ`. -/
def weightedEntropy {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i, Real.negMulLog ((Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i) -
    Real.negMulLog (Matrix.trace (M * Mᴴ)).re

open scoped Classical in
/-- The configuration with the values `x` on the links in `B` and `y` on the others. -/
def glue {B : Finset E} (x : {e // e ∈ B} → K) (y : {e // e ∉ B} → K) : E → K :=
  fun e ↦ if h : e ∈ B then x ⟨e, h⟩ else y ⟨e, h⟩

/-- **The entanglement entropy** of the links in `B` in the state `ψ`, with values in `[0, ∞]`: the
supremum over all finite sets of configurations of `B` and of its complement of `p S(ρ)`, where `p`
is the weight of the restriction of `ψ` to these configurations and `ρ` the reduced density matrix
of the normalized restriction. The number `p S(ρ)` does not decrease when configurations are
added. -/
def entropy (ψ : (E → K) → ℂ) (B : Finset E) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (n : ℕ) (x : Fin m ↪ ({e // e ∈ B} → K)) (y : Fin n ↪ ({e // e ∉ B} → K)),
    ENNReal.ofReal (weightedEntropy (Matrix.of fun i j ↦ ψ (glue (x i) (y j))))

open scoped Classical in
/-- The links at the points of `A`. -/
def linksOf {Λ : Finset (ℤ × ℤ)} (pos : E → Λ) (A : Finset Λ) : Finset E :=
  Finset.univ.filter fun e ↦ pos e ∈ A

/-! ### Comparison with the library -/

section Bridge

open LGT LGT.LocalCutoff LGT.FluxTail

omit [Fintype E] [Fintype P]

theorem lattice_eq (Λ : Finset (ℤ × ℤ)) : lattice Λ = ManyBody.planeDomainGraph Λ := by
  ext v w
  simp only [lattice, SimpleGraph.fromRel_adj, ManyBody.planeDomainGraph, Prod.ext_iff, ne_eq,
    Subtype.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

/-- The bounds as bounds of the library, which asks for nonnegative numbers. -/
def Bounds.toLib (D : Bounds) (hφ : Tendsto D.φ atTop atTop) : PlanarBounds where
  b := D.b
  R := D.R
  n := D.n
  τ := max D.τ 0
  growth := D.φ
  c := max D.c 0
  a := D.a
  β := max D.β 0
  Z := D.Z
  tendsto_growth := hφ
  τ_nonneg := le_max_right _ _
  c_nonneg := le_max_right _ _
  β_nonneg := le_max_right _ _

theorem IsSumOfProducts.toLib [Fintype E] {S : Finset E}
    {T : ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)} {N : ℕ} {J : ℝ} (h : IsSumOfProducts S T N J) :
    ManyBody.HasSiteProducts S T J N := by
  obtain ⟨z, O, h1, h2, h3, h4⟩ := h
  exact ⟨Fin N, inferInstance, z, O, (Fintype.card_fin N).le, h1, h2, h3, h4⟩

theorem cut_apply_cut_eq_zero {T : ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)} {f : K → ℕ} {e : E}
    (h : ∀ x y : E → K, f (y e) + 1 < f (x e) → T (ket y) x = 0) (N : ℕ) (ψ : ℓ²(E → K, ℂ)) :
    cut {k : E → K | N < f (k e)} (T (cut {k | f (k e) < N} ψ)) = 0 := by
  refine lp.ext <| funext fun x ↦ ?_
  by_cases hx : x ∈ {k : E → K | N < f (k e)}
  · rw [cut_apply_of_mem hx]
    refine (LGT.hasSum_apply_ketL2 T (cut {k | f (k e) < N} ψ) x).unique
      (hasSum_zero.congr_fun fun y ↦ ?_)
    by_cases hy : y ∈ {k : E → K | f (k e) < N}
    · have h1 : T (ManyBody.ketL2 y) x = 0 := by
        refine h x y ?_
        simp only [Set.mem_ofPred_eq] at hx hy
        omega
      simp [h1]
    · simp [cut_apply_of_notMem hy]
  · rw [cut_apply_of_notMem hx]
    rfl

theorem IsPlanar.toLib [Fintype E] [DecidableEq E] [Fintype P] {D : Bounds}
    (hφ : Tendsto D.φ atTop atTop) {Λ : Finset (ℤ × ℤ)} {pos : E → Λ} {u : E → K → ℝ}
    {T : P → ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)} {S : P → Finset E} {f : K → ℕ} {o : K}
    (h : IsPlanar D pos u T S f o) : IsPlanarHamiltonian (D.toLib hφ) pos T S f u o where
  mem p := (h.isSumOfProducts p).toLib.mem_region
  isSelfAdjoint := h.isSelfAdjoint
  norm_le p := (h.norm_le p).trans (le_max_left _ _)
  card_le e := by convert h.card_terms_le e; rfl
  raises p e N ψ := cut_apply_cut_eq_zero (h.height_le p e) N ψ
  card_pos_le v := by convert h.card_links_le v; rfl
  edist_le p e he e' he' := lattice_eq Λ ▸ h.range_le p e he e' he'
  energy_nonneg := h.energy_nonneg
  energy_vacuum := h.energy_zero
  growth_le := h.le_energy
  energy_le e l := (h.energy_le e l).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  sum_exp_le e s := by
    rcases le_total 0 D.β with hβ | hβ
    · simpa only [Bounds.toLib, max_eq_left hβ] using h.partition_le e s
    · refine (Finset.sum_le_sum fun l _ ↦ Real.exp_le_exp.2 ?_).trans (h.partition_le e s)
      simp only [Bounds.toLib, max_eq_right hβ, zero_mul, neg_zero]
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hβ (h.energy_nonneg e l))

theorem IsGappedGroundState.toLib [Fintype E] [Fintype P] {u : E → K → ℝ}
    {T : P → ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)} {Ω : ℓ²(E → K, ℂ)} {E₀ Δ : ℝ}
    (h : IsGappedGroundState u T Ω E₀ Δ) :
    FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ where
  norm_eq_one := h.norm_eq_one
  eigen k := by
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    exact h.eigen k
  gap y hy h0 := by
    rw [_root_.sum_apply, inner_sum, Complex.re_sum]
    exact h.gap y hy h0

theorem entropy_eq [DecidableEq E] (ψ : (E → K) → ℂ) (B : Finset E) :
    entropy ψ B = BoxEntropy.configEntropy ψ B := by
  have h (x : {e // e ∈ B} → K) (y : {e // e ∉ B} → K) :
      ψ (glue x y) = BoxEntropy.splitMatrix ψ B x y := by
    refine congrArg ψ (funext fun e ↦ ?_)
    unfold glue
    split_ifs <;> rfl
  unfold entropy
  simp only [h]
  rfl

theorem linksOf_eq [Fintype E] {Λ : Finset (ℤ × ℤ)} (pos : E → Λ) (A : Finset Λ) :
    linksOf pos A = ManyBody.sitesOver pos A := by
  ext e
  simp [linksOf]

theorem card_edgeBoundary_le {Λ : Finset (ℤ × ℤ)} (A : Finset Λ) :
    (ManyBody.edgeBoundary (ManyBody.planeDomainGraph Λ) A).card ≤ (boundary A).card := by
  classical
  refine (Finset.card_le_card fun e he ↦ ?_).trans
    (Finset.card_image_le (s := boundary A) (f := fun p ↦ s(p.1, p.2)))
  obtain ⟨hadj, x, hx, y, hy, rfl⟩ := ManyBody.mem_edgeBoundary.1 he
  refine Finset.mem_image.2 ⟨(x, y), ?_, rfl⟩
  rw [boundary, Finset.mem_filter, lattice_eq]
  exact ⟨Finset.mem_univ _, hx, hy, hadj⟩

end Bridge

/-! ### The theorem -/

/-- **A gap implies the area law in the plane, for links with any number of states.** If the energy
of a link tends to infinity with the height, then `C` depends on the bounds `D` and on the gap `Δ`
only: not on `Λ`, on the set `K` of states of a link, on the Hamiltonian, on `Ω` or on `A`. -/
theorem entropy_le_of_gap (D : Bounds) (hφ : Tendsto D.φ atTop atTop) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, ∀ {E K P : Type*} [Fintype E] [Fintype P] {Λ : Finset (ℤ × ℤ)} (pos : E → Λ)
      (u : E → K → ℝ) (T : P → ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)) (S : P → Finset E) (f : K → ℕ)
      (o : K) (Ω : ℓ²(E → K, ℂ)) (E₀ : ℝ), (lattice Λ).Preconnected → IsPlanar D pos u T S f o →
      IsGappedGroundState u T Ω E₀ Δ →
      ∀ A : Finset Λ, entropy Ω (linksOf pos A) ≤ ENNReal.ofReal (C * (boundary A).card) := by
  classical
  obtain ⟨C, hC, H⟩ := LGT.LocalCutoff.exists_configEntropy_le (D.toLib hφ) D.J D.N hΔ
  refine ⟨C, fun pos u T S f o Ω E₀ hΛ h hΩ A ↦ ?_⟩
  rw [entropy_eq, linksOf_eq]
  refine (H (lattice_eq _ ▸ hΛ) (h.toLib hφ) (fun p ↦ (h.isSumOfProducts p).toLib) hΩ.toLib
    A).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_edgeBoundary_le A)) hC

end LGTComparator.PlanarAreaLaw
