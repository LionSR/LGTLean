/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.ChargeSupport
import LGTLean.Models.SU2Lattice.TruncatedMatrix

/-!
# The dressed strong-coupling vacuum of `SU(2)` on finitely many configurations

Consider matrices on the configurations of the states `|j m n⟩`, `j ≤ N/2`, of the links, of the
form

  `(g²/2) Σ_e j_e(j_e + 1) + β Σ_p (A(p) + A(p⁻¹))`,

where `A(p)` is a matrix of the Wilson loop of the plaquette `p`: supported on the links of `p`,
with column sums at most `(5/2)^{|p|}`, gauge invariant, and with `A(p)† = A(p⁻¹)`
(`LGT.SU2Lattice.Untruncated.IsLoopFamily`). Two families are used: the Wilson loops of the link
variables cut off at `j ≤ N/2` (`LGTLean/Models/SU2Lattice/MassGap.lean`), and the compressions of
the Wilson loops of the full link variables (`LGTLean/Models/SU2Lattice/UntruncatedGap.lean`).

If the plaquettes have between one and `k` links, every link lies in at most `d` plaquettes and
`4 e |β| (5/2)^k d (k + 1) ≤ (3/8) g²`, the vacuum has a dressing by an invertible matrix `S` that
commutes with the gauge transformations. The Gauss law then applies to `S⁻¹ Ψ` for a
gauge-invariant eigenvector `Ψ`, and gives, with `δ = (3/8) g² - 4 e |β| (5/2)^k d`:

* without charges, an energy is `E₀` or at least `E₀ + δ·girth(Λ)`;
* with static charges of half-integer spin at `x` and `y`, an energy is at least
  `E₀ + δ·dist(x, y)`.

The statements are about vectors of `M ⊗ ℂ^Ω`, with `M` the space of the charges and `Ω` the set of
configurations. The bounds with the magnetic term are ours, by the expansion of
`LGTLean/Reduction/ProductVacuum/Gap.lean`.

## Main definitions

* `LGT.SU2Lattice.Untruncated.IsLoopFamily` — matrices of the Wilson loops.
* `LGT.SU2Lattice.Untruncated.loopHamiltonian` — the matrix of the Hamiltonian.
* `LGT.SU2Lattice.Untruncated.linkGap` — the constant `δ`.
* `LGT.SU2Lattice.Untruncated.IsGaugeDressing` — a dressing of the vacuum that commutes with the
  gauge transformations.

## Main results

* `LGT.SU2Lattice.Untruncated.IsLoopFamily.exists_isGaugeDressing` — the dressing.
* `LGT.SU2Lattice.Untruncated.IsGaugeDressing.eq_or_girth_le`,
  `LGT.SU2Lattice.Untruncated.IsGaugeDressing.dist_le` — the two bounds.
-/

open ManyBody
open scoped TensorProduct Matrix ComplexOrder

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq E] [Fintype E] [Fintype P]
  (Λ : Lattice V E) (N : ℕ)

/-- The matrices on the configurations of the states `|j m n⟩`, `j ≤ N/2`, of the links. -/
abbrev ConfigMatrix (E : Type*) (N : ℕ) : Type _ :=
  Matrix (Config fun _ : E ↦ TruncatedLabel N) (Config fun _ : E ↦ TruncatedLabel N) ℂ

/-! ### The matrix of the Hamiltonian -/

/-- **Matrices of the Wilson loops** on the configurations with `j_e ≤ N/2`: supported on the links
of the path, with column sums at most `(5/2)^{|p|}`, gauge invariant, and with the reversed path as
adjoint. -/
structure IsLoopFamily (A : ∀ x, Λ.Path x x → ConfigMatrix E N) : Prop where
  mem : ∀ {x} (p : Λ.Path x x), A x p ∈ supportedOperators (fun _ : E ↦ TruncatedLabel N) p.links
  sum_norm_le : ∀ {x} (p : Λ.Path x x), p.length ≠ 0 → ∀ y,
    ∑ z, ‖A x p z y‖ ≤ (5 / 2) ^ p.length
  conjTranspose_eq : ∀ {x} (p : Λ.Path x x), (A x p)ᴴ = A x p.reverse
  commute : ∀ (g : V → G) {x} (p : Λ.Path x x),
    Commute (Matrix.piKronecker (gaugeMatrix D hD Λ N g)) (A x p)

/-- **The matrices of the Wilson loops of a coupling form a loop family**, if the link variables
have column sums at most `5/4` and the reverse link variables are their adjoints. -/
theorem isLoopFamily_loopMatrix [DecidableEq V] [Fintype V]
    {C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D}
    (hU : ∀ m m', IsColumnBounded linkBasis (C.U m m') (5 / 4))
    (hUrev : ∀ m m', IsColumnBounded linkBasis (C.Urev m m') (5 / 4))
    (hC : ∀ m m', IsAdjointPair linkBasis (C.U m m') (C.Urev m' m)) :
    IsLoopFamily D hD Λ N fun _ p ↦ loopMatrix D Λ C N p where
  mem := loopMatrix_mem_supportedOperators D Λ C N
  sum_norm_le := sum_norm_loopMatrix_le D Λ hU hUrev N
  conjTranspose_eq := conjTranspose_loopMatrix D Λ hC N
  commute g _ p := commute_gaugeMatrix_loopMatrix D hD Λ C N g p

/-- The electric energy of the states of a link. -/
abbrev linkEnergy (g2 : ℝ) (_ : E) (a : TruncatedLabel N) : ℝ :=
  realCasimir g2 a.1

variable {Λ N} in
/-- **The matrix of the Hamiltonian** `(g²/2) Σ_e j_e(j_e + 1) + β Σ_p (A(p) + A(p⁻¹))` for given
matrices `A` of the Wilson loops. -/
def loopHamiltonian (A : ∀ x, Λ.Path x x → ConfigMatrix E N) (plaq : P → Σ x : V, Λ.Path x x)
    (g2 β : ℝ) : ConfigMatrix E N :=
  Matrix.diagonal (fun x ↦ (ProductVacuum.energy (linkEnergy (E := E) N g2) x : ℂ)) +
    ∑ p, (β : ℂ) • (A _ (plaq p).2 + A _ (plaq p).2.reverse)

variable {D hD Λ N} {A : ∀ x, Λ.Path x x → ConfigMatrix E N} (hA : IsLoopFamily D hD Λ N A)
  (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)

include hA in
/-- **The matrix of the Hamiltonian is Hermitian.** -/
theorem IsLoopFamily.isHermitian : (loopHamiltonian A plaq g2 β).IsHermitian := by
  refine Matrix.IsHermitian.add ?_ ?_
  · refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x ↦ ?_)
    exact Complex.conj_ofReal _
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, ← hA.conjTranspose_eq,
      Matrix.conjTranspose_conjTranspose, add_comm]
    exact congrArg (· • _) (Complex.conj_ofReal β)

include hA in
/-- **The matrix of the Hamiltonian is gauge invariant.** -/
theorem IsLoopFamily.commute_loopHamiltonian (g : V → G) :
    Commute (Matrix.piKronecker (gaugeMatrix D hD Λ N g)) (loopHamiltonian A plaq g2 β) := by
  refine Commute.add_right (Matrix.ext fun z y ↦ ?_) (Commute.sum_right _ _ _ fun p _ ↦
    ((hA.commute g _).add_right (hA.commute g _)).smul_right _)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  by_cases h : Matrix.piKronecker (gaugeMatrix D hD Λ N g) z y = 0
  · rw [h, mul_zero, mul_zero]
  · rw [Matrix.piKronecker_apply] at h
    congr 2
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact congrArg (fun K : Fin (N + 1) ↦ realCasimir g2 K)
      (fst_eq_of_gaugeMatrix_ne_zero D hD Λ
        (Finset.prod_ne_zero_iff.mp h e (Finset.mem_univ e))).symm

/-- The magnetic term as an interaction of matrices on the configurations. -/
def IsLoopFamily.interaction :
    Interaction (fun _ : E ↦ TruncatedLabel N) fun p ↦ (plaq p).2.links where
  term p := (β : ℂ) • (A _ (plaq p).2 + A _ (plaq p).2.reverse)
  mem p := Subalgebra.smul_mem _ (add_mem (hA.mem _)
    ((plaq p).2.links_reverse ▸ hA.mem (plaq p).2.reverse)) _

/-- An eigenvalue of a Hermitian matrix is real. -/
theorem ofReal_re_of_mulVec_eq {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {φ : n → ℂ} (hφ : φ ≠ 0) {lam : ℂ} (h : A *ᵥ φ = lam • φ) : ((lam.re : ℝ) : ℂ) = lam := by
  have h1 : star φ ⬝ᵥ (A *ᵥ φ) = lam * (star φ ⬝ᵥ φ) := by
    rw [h, dotProduct_smul, smul_eq_mul]
  have h2 : star φ ⬝ᵥ (A *ᵥ φ) = star lam * (star φ ⬝ᵥ φ) := by
    rw [Matrix.dotProduct_mulVec, ← hA.eq, ← Matrix.star_mulVec, h, star_smul, smul_dotProduct,
      smul_eq_mul]
  have h3 : star φ ⬝ᵥ φ ≠ 0 := fun h0 ↦ hφ (dotProduct_star_self_eq_zero.mp h0)
  exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ h3 (h2.symm.trans h1))

/-- The column sums of the magnetic term of one plaquette. -/
theorem IsLoopFamily.sum_norm_term_le (hA : IsLoopFamily D hD Λ N A) {k : ℕ} {x : V}
    {p : Λ.Path x x} (h0 : p.length ≠ 0) (hk : p.length ≤ k)
    (y : Config fun _ : E ↦ TruncatedLabel N) :
    ∑ z, ‖((β : ℂ) • (A x p + A x p.reverse)) z y‖ ≤ 2 * |β| * (5 / 2) ^ k := by
  have hpow : ((5 : ℝ) / 2) ^ p.length ≤ (5 / 2) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h1 := (hA.sum_norm_le p h0 y).trans hpow
  have h2 := (hA.sum_norm_le p.reverse (by rwa [p.length_reverse]) y).trans
    ((p.length_reverse ▸ hpow :))
  calc _ ≤ ∑ z, |β| * (‖A x p z y‖ + ‖A x p.reverse z y‖) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        simp only [Matrix.smul_apply, Matrix.add_apply, norm_smul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg β)
    _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (abs_nonneg β)]

/-- **The Hamiltonian is bounded below**, by `-2 |β| (5/2)^k` for every plaquette, uniformly in the
cutoff. -/
theorem IsLoopFamily.neg_le_of_mulVec_eq (hA : IsLoopFamily D hD Λ N A)
    {plaq : P → Σ x : V, Λ.Path x x} {g2 β : ℝ}
    {k : ℕ} (hg : 0 ≤ g2) (h0 : ∀ p, (plaq p).2.length ≠ 0) (hk : ∀ p, (plaq p).2.length ≤ k)
    {φ : Config (fun _ : E ↦ TruncatedLabel N) → ℂ} (hφ : φ ≠ 0) {t : ℝ}
    (h : loopHamiltonian A plaq g2 β *ᵥ φ = (t : ℂ) • φ) :
    -(2 * |β| * (5 / 2) ^ k * Fintype.card P) ≤ t := by
  set c : ℝ := 2 * |β| * (5 / 2) ^ k * Fintype.card P
  set B : ConfigMatrix E N := ∑ p, (β : ℂ) • (A _ (plaq p).2 + A _ (plaq p).2.reverse)
  have hB : ∀ y, ∑ z, ‖B z y‖ ≤ c := fun y ↦ by
    calc _ ≤ ∑ z, ∑ p, ‖((β : ℂ) • (A _ (plaq p).2 + A _ (plaq p).2.reverse)) z y‖ := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          simp only [B, Matrix.sum_apply]
          exact norm_sum_le _ _
      _ ≤ ∑ _p : P, 2 * |β| * (5 / 2) ^ k := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun p _ ↦ hA.sum_norm_term_le β (h0 p) (hk p) y
      _ = c := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  set a := ProductVacuum.energy (linkEnergy (E := E) N g2)
  have ha : ∀ x, 0 ≤ a x := fun x ↦ Finset.sum_nonneg fun e _ ↦ by
    simp only [linkEnergy, realCasimir]
    positivity
  have hBφ : ∀ x, (B *ᵥ φ) x = ((t - a x : ℝ) : ℂ) * φ x := fun x ↦ by
    have h1 := congrFun h x
    rw [loopHamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul] at h1
    push_cast
    linear_combination h1
  by_contra! hlt
  have hnorm : ∑ x, ‖(B *ᵥ φ) x‖ ≤ c * ∑ y, ‖φ y‖ := by
    calc _ ≤ ∑ x, ∑ y, ‖B x y‖ * ‖φ y‖ := Finset.sum_le_sum fun x _ ↦
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ norm_mul _ _)
      _ = ∑ y, (∑ x, ‖B x y‖) * ‖φ y‖ := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
  have hlow : -t * ∑ y, ‖φ y‖ ≤ ∑ x, ‖(B *ᵥ φ) x‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [hBφ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [neg_abs_le (t - a x), ha x]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hφ
  have hpos : 0 < ∑ y, ‖φ y‖ :=
    Finset.sum_pos' (fun _ _ ↦ norm_nonneg _) ⟨x, Finset.mem_univ x, norm_pos_iff.mpr hx⟩
  nlinarith

/-! ### The dressing of the vacuum -/

/-- The gap of one excited link, `(3/8) g² - 4 e |β| (5/2)^k d`. -/
def linkGap (g2 β : ℝ) (k d : ℕ) : ℝ :=
  g2 / 2 * (3 / 4) - 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d

variable (D hD Λ N) in
/-- **A dressing of the vacuum that commutes with the gauge transformations** of the links, for the
matrix `H` of a Hamiltonian, with gap `δ` for an excited link and with energy `E₀` of the ground
state. -/
abbrev IsGaugeDressing (H : ConfigMatrix E N) (δ : ℝ) (S : (ConfigMatrix E N)ˣ) (E₀ : ℝ) : Prop :=
  ProductVacuum.IsSymmetricDressing (zeroFlux E N) H δ
    (Matrix.piKronecker '' Set.range (gaugeMatrix D hD Λ N)) S E₀

variable {plaq g2 β} {k d : ℕ}

/-- **The magnetic term is a weak perturbation of the electric energy**, uniformly in the lattice
and in the cutoff. -/
theorem IsLoopFamily.isWeakPerturbation (hg : 0 < g2) (h0 : ∀ p, (plaq p).2.length ≠ 0)
    (hk : ∀ p, (plaq p).2.length ≤ k) (hk1 : 1 ≤ k)
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤ g2 / 2 * (3 / 4)) :
    ProductVacuum.IsWeakPerturbation (zeroFlux E N) (linkEnergy N g2)
      (hA.interaction plaq β) (g2 / 2 * (3 / 4)) (2 * |β| * (5 / 2) ^ k) k d where
  energy_vacuum _ := realCasimir_zero g2
  le_energy _ _ ha := le_realCasimir hg.le fun h ↦ ha (eq_zeroFlux_iff.mpr h)
  gap_pos := by positivity
  card_support_le p := (plaq p).2.card_links_le_length.trans (hk p)
  one_le := hk1
  card_terms_le := hd
  nonneg := by positivity
  column_sum_le p y := hA.sum_norm_term_le β (h0 p) (hk p) y
  weak := le_trans (le_of_eq (by ring)) hstrong

include hA in
/-- **The dressing of the strong-coupling vacuum**: an invertible matrix `S` on the configurations
that commutes with all gauge transformations, such that `S |0⟩` is the unique ground state, and
such that the energy of every other eigenvector `φ` is at least `δ` times the least number of
excited links in `S⁻¹ φ` above that of the ground state. -/
theorem IsLoopFamily.exists_isGaugeDressing (hg : 0 < g2) (h0 : ∀ p, (plaq p).2.length ≠ 0)
    (hk : ∀ p, (plaq p).2.length ≤ k) (hk1 : 1 ≤ k)
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤ g2 / 2 * (3 / 4)) :
    ∃ S E₀, IsGaugeDressing D hD Λ N (loopHamiltonian A plaq g2 β) (linkGap g2 β k d) S E₀ := by
  obtain ⟨S, E₀, h⟩ := (hA.isWeakPerturbation hg h0 hk hk1 hd
    hstrong).exists_isSymmetricDressing (Set.range (gaugeMatrix D hD Λ N))
    (by rintro _ ⟨g, rfl⟩; exact fixesVacuum_gaugeMatrix D hD Λ N g)
    (by
      rintro _ ⟨g, rfl⟩ e a b hab
      exact congrArg (fun K : Fin (N + 1) ↦ realCasimir g2 K)
        (fst_eq_of_gaugeMatrix_ne_zero D hD Λ hab))
    (by
      rintro _ ⟨g, rfl⟩
      exact Commute.sum_right _ _ _ fun p _ ↦
        ((hA.commute g _).add_right (hA.commute g _)).smul_right _)
  have hδ : g2 / 2 * (3 / 4) - 2 * Real.exp 1 * (2 * |β| * (5 / 2) ^ k) * d =
      linkGap g2 β k d := by
    rw [linkGap]
    ring
  rw [hδ] at h
  have hne : S.1 *ᵥ Pi.single (zeroFlux E N) 1 ≠ 0 := fun h' ↦ by
    have := h.apply_vacuum
    rw [h'] at this
    exact zero_ne_one this
  refine ⟨S, E₀.re, ?_⟩
  rw [IsGaugeDressing, ofReal_re_of_mulVec_eq (hA.isHermitian plaq g2 β) hne h.mulVec_eq]
  exact h

omit [DecidableEq E] [Fintype E] [Fintype P] in
/-- The gap of an excited link is at least the fraction `k/(k + 1)` of its value at `β = 0`. -/
theorem le_linkGap (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤
    g2 / 2 * (3 / 4)) : g2 / 2 * (3 / 4) * (k / (k + 1)) ≤ linkGap g2 β k d := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d ≤ g2 / 2 * (3 / 4) / (k + 1) := by
    rwa [le_div_iff₀ hk]
  have h2 : g2 / 2 * (3 / 4) * (k / (k + 1)) = g2 / 2 * (3 / 4) - g2 / 2 * (3 / 4) / (k + 1) := by
    field_simp
    ring
  rw [h2, linkGap]
  linarith

/-! ### Eigenvectors -/

omit [DecidableEq E] in
/-- The excited links of a truncated configuration are those with `j_e ≠ 0`. -/
theorem excited_zeroFlux (y : Config fun _ : E ↦ TruncatedLabel N) :
    ProductVacuum.excited (zeroFlux E N) y = excitedLinks 0 fun e ↦ (y e).toLabel.1 := by
  ext e
  rw [ProductVacuum.mem_excited, mem_excitedLinks, ne_eq, eq_zeroFlux_iff]

/-- The components along the matter of an eigenvector of `1 ⊗ H` are eigenvectors of `H`. -/
theorem mulVec_matterComponent {M : Type*} [AddCommGroup M] [Module ℂ M] {H : ConfigMatrix E N}
    {lam : ℂ} {Φ : M ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)}
    (h : H.mulVecLin.lTensor M Φ = lam • Φ) (f : M →ₗ[ℂ] ℂ) :
    H *ᵥ matterComponent f Φ = lam • matterComponent f Φ := by
  have h' := congrArg (matterComponent f) h
  rwa [matterComponent_lTensor, map_smul] at h'

omit [DecidableEq E] [Fintype E] in
variable (D hD Λ N) in
/-- The translations of a link by a gauge transformation, for any coupling of the link: they do not
depend on the coupling. -/
theorem leftRight_linkBasis_coupling
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (g : V → G) (e : E)
    (a : TruncatedLabel N) :
    (C.gaugeLink.leftRight (g (Λ.src e), g (Λ.dst e)) :
        Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis a.toLabel) =
      ∑ b, gaugeMatrix D hD Λ N g e b a • linkBasis b.toLabel :=
  leftRight_linkBasis D hD Λ N g e a

namespace IsGaugeDressing

variable {H : ConfigMatrix E N} {δ E₀ : ℝ} {S : (ConfigMatrix E N)ˣ}
  (hS : IsGaugeDressing D hD Λ N H δ S E₀)

include hS

theorem dressed_ne_zero : S.1 *ᵥ Pi.single (zeroFlux E N) 1 ≠ 0 := fun h' ↦ by
  have := hS.apply_vacuum
  rw [h'] at this
  exact zero_ne_one this

/-- Every energy is `E₀` or at least `E₀ + δ`, for any matter. -/
theorem eq_or_add_le {M : Type*} [AddCommGroup M] [Module ℂ M]
    {Φ : M ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)} (hΦ : Φ ≠ 0) {t : ℝ}
    (h : H.mulVecLin.lTensor M Φ = (t : ℂ) • Φ) : t = E₀ ∨ E₀ + δ ≤ t := by
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero (Module.Free.chooseBasis ℂ M) hΦ
  refine or_iff_not_imp_left.mpr fun hE ↦ ?_
  have := hS.gap 1 t _ hm (mulVec_matterComponent h _) (fun h' ↦ hE (Complex.ofReal_injective h'))
    fun x _ hx ↦ ProductVacuum.one_le_card_excited _ hx
  rwa [Complex.ofReal_re, Complex.ofReal_re, Nat.cast_one, mul_one] at this

variable [DecidableEq V] [Fintype V]

/-- **Undressing a gauge-invariant eigenvector**: a gauge-invariant eigenvector `Φ` of `1 ⊗ H` has a
nonzero component `φ` along the matter that is an eigenvector of `H`, and the coefficients of
`S⁻¹ φ` are coefficients of a gauge-invariant state. So the Gauss law applies to `S⁻¹ φ`. -/
theorem exists_undressed (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D)
    {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
    {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)}
    (hphys : (configState E N).lTensor (⨂[ℂ] v, MM v) Φ ∈
      (GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) matter).physical) (hΦ : Φ ≠ 0) {lam : ℂ}
    (h : H.mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ = lam • Φ) :
    ∃ φ : Config (fun _ : E ↦ TruncatedLabel N) → ℂ, φ ≠ 0 ∧ H *ᵥ φ = lam • φ ∧
      ∃ Ψ' ∈ (GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) matter).physical,
        ∃ m : ∀ v, κM v, ∀ y, (S⁻¹.1 *ᵥ φ) y =
          (productBasis bM fun _ : E ↦ linkBasis).repr Ψ' (m, fun e ↦ (y e).toLabel) := by
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero (Basis.piTensorProduct bM) hΦ
  refine ⟨_, hm, mulVec_matterComponent h ((Basis.piTensorProduct bM).coord m), _,
    GaugeSystem.mem_physical_of_commute _ matter (leftRight_linkBasis_coupling D hD Λ N C)
      (configState_injective N) (A := S⁻¹.1)
      (fun g ↦ hS.commute_inv ⟨_, ⟨g, rfl⟩, rfl⟩) hphys, m, fun y ↦ ?_⟩
  rw [repr_lTensor_configState, matterComponent_lTensor]
  rfl

/-- **The energies without charges**: the energy of a gauge-invariant eigenvector of the pure theory
is `E₀` or at least `E₀ + δ·girth(Λ)`. -/
theorem eq_or_girth_le (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M)
    {Φ : (⨂[ℂ] _ : V, (Unit →₀ ℂ)) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)}
    (hphys : (configState E N).lTensor _ Φ ∈ (RepBasis.pureSystem C Λ).physical) (hΦ : Φ ≠ 0)
    {t : ℝ} (h : H.mulVecLin.lTensor _ Φ = (t : ℂ) • Φ) : t = E₀ ∨ E₀ + δ * Λ.girth ≤ t := by
  refine or_iff_not_imp_left.mpr fun htE ↦ ?_
  obtain ⟨φ, hφ, hφH, Ψ', hΨ', m, hrepr⟩ := hS.exists_undressed C
    (fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)) hphys hΦ h
  have key := hS.gap Λ.girth t φ hφ hφH (fun h' ↦ htE (Complex.ofReal_injective h'))
    fun y hy hyo ↦ by
      rw [hrepr] at hy
      rw [excited_zeroFlux]
      refine RepBasis.girth_le_card_excitedLinks_of_repr_ne_zero _ Λ blockBasis
        (isTrivialLabel_irrep hSU) hΨ' hy ?_
      by_contra! hall
      exact hyo (funext fun e ↦ eq_zeroFlux_iff.mpr (hall e))
  rwa [Complex.ofReal_re, Complex.ofReal_re] at key

/-- **The energies with two static charges**: with a static charge of half-integer spin at `x` and
charges of integer spin away from `x` and `y`, the energy of a gauge-invariant eigenvector is at
least `E₀ + δ R`, if every path from `x` to `y` has at least `R` links. -/
theorem dist_le (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (hδ : 0 ≤ δ)
    {z : G} (hz : D z = -1) {q : V → ℕ} {x y : V} (hx : Odd (q x))
    (hv : ∀ v, v ≠ x → v ≠ y → Even (q v)) {R : ℕ} (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {Φ : (⨂[ℂ] v, (Fin (q v + 1) → ℂ)) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)}
    (hphys : (configState E N).lTensor _ Φ ∈ (staticSystem D C Λ q).physical) (hΦ : Φ ≠ 0)
    {t : ℝ} (h : H.mulVecLin.lTensor _ Φ = (t : ℂ) • Φ) : E₀ + δ * R ≤ t := by
  rcases Nat.eq_zero_or_pos R with rfl | hR0
  · rw [Nat.cast_zero, mul_zero, add_zero]
    rcases hS.eq_or_add_le hΦ h with rfl | ht
    · exact le_rfl
    · linarith
  · let bM := fun v ↦ Pi.basisFun ℂ (Fin (q v + 1))
    obtain ⟨φ, hφ, hφH, Ψ', hΨ', m, hrepr⟩ := hS.exists_undressed C bM hphys hΦ h
    have key := hS.le_of_forall_le hR0 hφ hφH fun k hk ↦ by
      rw [hrepr] at hk
      rw [excited_zeroFlux]
      exact le_card_excitedLinks_static D _ Λ hz hx hv hΨ' hR bM hk
    rwa [Complex.ofReal_re, Complex.ofReal_re] at key

end IsGaugeDressing

/-! ### The ground state of the pure theory -/

variable [DecidableEq V] [Fintype V]

variable (V) in
/-- The state without matter on the vertices. -/
def noMatter : ⨂[ℂ] _ : V, (Unit →₀ ℂ) :=
  Basis.piTensorProduct (fun _ : V ↦ Finsupp.basisSingleOne (R := ℂ) (ι := Unit)) fun _ ↦ ()

omit [DecidableEq V] in
theorem noMatter_ne_zero : noMatter V ≠ 0 :=
  Module.Basis.ne_zero _ _

namespace IsGaugeDressing

variable {H : ConfigMatrix E N} {δ E₀ : ℝ} {S : (ConfigMatrix E N)ˣ}
  (hS : IsGaugeDressing D hD Λ N H δ S E₀)

include hS

/-- The dressed vacuum of the pure theory is gauge invariant. -/
theorem dressed_mem_physical
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) :
    (configState E N).lTensor _ (noMatter V ⊗ₜ[ℂ] (S.1 *ᵥ Pi.single (zeroFlux E N) 1)) ∈
      (RepBasis.pureSystem C Λ).physical := by
  refine (GaugeSystem.mem_physical_iff _ _).mpr fun g ↦ ?_
  refine (GaugeSystem.gauge_lTensor_configEmb _ _
    (leftRight_linkBasis_coupling D hD Λ N C) g _).trans ?_
  have h1 : (PiTensorProduct.map fun v ↦ ((Matter.trivial D
      (Module.End ℂ (Unit →₀ ℂ))).charge (g v) : Module.End ℂ (Unit →₀ ℂ))) (noMatter V) =
      noMatter V := by
    rw [noMatter, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
    rfl
  rw [TensorProduct.map_tmul, h1, Matrix.mulVecLin_apply, hS.mulVec_dressed ⟨_, ⟨g, rfl⟩, rfl⟩
    (fixesVacuum_gaugeMatrix D hD Λ N g).piKronecker_mulVec_vacuum]

omit [DecidableEq V] in
/-- **The ground state of the pure theory is unique.** -/
theorem exists_eq_smul
    {Φ : (⨂[ℂ] _ : V, (Unit →₀ ℂ)) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)}
    (h : H.mulVecLin.lTensor _ Φ = (E₀ : ℂ) • Φ) :
    ∃ c : ℂ, Φ = c • (noMatter V ⊗ₜ[ℂ] (S.1 *ᵥ Pi.single (zeroFlux E N) 1)) := by
  let b := Basis.piTensorProduct fun _ : V ↦ Finsupp.basisSingleOne (R := ℂ) (ι := Unit)
  refine ⟨matterComponent (b.coord fun _ ↦ ()) Φ (zeroFlux E N), ?_⟩
  rw [← TensorProduct.tmul_smul,
    ← hS.eq_smul _ (mulVec_matterComponent h (b.coord fun _ ↦ ())), ← sub_eq_zero]
  by_contra hne
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero b hne
  refine hm ?_
  obtain rfl : m = fun _ ↦ () := rfl
  have h2 : b.coord (fun _ ↦ ()) (noMatter V) = 1 := by
    simp [noMatter, b]
  rw [map_sub, matterComponent_tmul, h2, one_smul, sub_self]

end IsGaugeDressing

end Untruncated

end SU2Lattice

end LGT

end
