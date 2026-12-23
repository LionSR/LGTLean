/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FermionicInvariantOperators
import LGTLean.Models.PureFlux.Defs
import LGTLean.Net.Leakage.Monomial

/-!
# Truncation of the electric flux in Abelian lattice gauge theory

The Kogut–Susskind Hamiltonian of an Abelian gauge theory with staggered fermions, or with
hard-core bosons, on an arbitrary finite lattice, with links of *unbounded* flux in a group `F`
(`F = ℤ` for `U(1)`), is

`H = ∑_e f_e(l_e) + ∑_v m_v n_v + ∑_p (β_p W_p + h.c.) + ∑_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`.

The electric energies `f_e` are arbitrary real functions of the flux. In the basis of fluxes and
occupations `H` is a diagonal operator plus bounded terms, so it generates one unitary group
`e^{-itH}` on the Hilbert space of square-summable functions of the fluxes and occupations
(`LGT.FluxMatter.existsUnique_isGeneratedBy_fermionicHamiltonian`).

Let `χ = |t_e| + 2 ∑_{p ∋ e} |β_p|`, the sum over the plaquettes containing the link `e`. Starting
from flux at most `Λ₀` on `e`, the part of the state with flux greater than `Λ₀ + m` on `e` has norm
at most `(χ |t|)^{m+1} / (m+1)!` at time `t` (`LGT.FluxMatter.leakage_fermionicHamiltonian`), and
truncating the flux of all `N` links at `Λ₀ + m` changes the evolution by at most
`√N (χ|t|)^{m+1}/(m+1)! + N (χ|t|)^{m+2}/(m+2)!`
(`LGT.FluxMatter.truncation_fermionicHamiltonian`). Neither bound contains the electric energies
or the masses, and `χ` does not depend on the size of the lattice.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, section
`sec:common_structures` (`main_quantum.tex`, lines 593–684) and theorem `thm:truncate_ham` (lines
954–971), for `U(1)`. The source takes `χ = 4 |g_B| + 2 |g_GM|` in two dimensions (line 660),
counting the hopping term of a link and its adjoint separately; no configuration is moved by both,
so together they have norm `|g_GM|`, and `χ = 4 |g_B| + |g_GM|`.

The flux enters only through a function `η : F → ℕ` that changes by at most one when the flux
changes by `u`: the absolute value for `F = ℤ`, the distance to zero for `F = ZMod N`.

## Main results

* `LGT.FluxMatter.isDiagonalAddTerms_fermionicHamiltonian`,
  `LGT.FluxMatter.isDiagonalAddTerms_hamiltonian` — the decomposition of the Hamiltonians.
* `LGT.FluxMatter.leakage_fermionicHamiltonian`, `LGT.FluxMatter.truncation_fermionicHamiltonian`
  and the versions for hard-core bosons.
* `LGT.FluxMatter.truncation_u1_fermionicHamiltonian` — `U(1)`, with all constants written out.
-/

open scoped TensorProduct lp Nat
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson PureFlux

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-! ### Loops and hopping terms on the basis -/

section Pairs

variable [Finite V] [Finite E]

variable (F V E) in
/-- The configurations: an occupation of every vertex and a flux on every link. -/
abbrev Config : Type _ := (V → Bool) × (E → F)

variable (F V E) in
/-- The basis of product states of definite occupations and fluxes. -/
abbrev configBasis : Module.Basis (Config F V E) ℂ (StateSpace ℂ F V E) :=
  tensorBasisBasis ℂ (fun _ : V ↦ Bool) fun _ : E ↦ F

omit [AddCommGroup F] [DecidableEq V] [DecidableEq E] in
theorem configBasis_apply (q : Config F V E) :
    configBasis F V E q = tensorBasis ℂ q.1 q.2 := tensorBasisBasis_apply q

/-- A Wilson loop and its reverse are adjoint shifts of the fluxes. -/
theorem isAdjointPair_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsAdjointPair (configBasis F V E) ((system χ u hc Λ s).wilsonLoop p)
      ((system χ u hc Λ s).wilsonLoop p.reverse) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun q ↦ (q.1, fun e ↦ q.2 e + p.flow e • u))
      (fun q ↦ (q.1, fun e ↦ q.2 e - p.flow e • u)) where
  left q := by rw [configBasis_apply, configBasis_apply, wilsonLoop_tensorBasis, one_smul]
  right q := by
    rw [configBasis_apply, configBasis_apply, wilsonLoop_tensorBasis, one_smul]
    congr 1
    funext e
    simp only [Lattice.Path.flow_reverse, Pi.neg_apply, neg_smul, sub_eq_add_neg]
  left_inv q _ := ⟨by simp, by simp⟩
  right_inv q _ := ⟨by simp, by simp⟩

omit [DecidableEq V] [Finite V] in
theorem hopAmp_ne_zero {x y : V} {occ : V → Bool} (h : hopAmp ℂ x y occ ≠ 0) :
    occ y = true ∧ occ x = false := by
  rw [hopAmp] at h
  revert h
  cases occ y <;> cases occ x <;> simp

omit [Finite V] in
theorem hopCfg_hopCfg {x y : V} (hxy : x ≠ y) {occ : V → Bool} (hy : occ y = true)
    (hx : occ x = false) : hopCfg y x (hopCfg x y occ) = occ := by
  funext v
  by_cases hvy : v = y
  · subst hvy; simp [hopCfg, hy]
  · by_cases hvx : v = x
    · subst hvx; simp [hopCfg, hvy, hx]
    · simp [hopCfg, hvx, hvy]

omit [Finite V] in
theorem hopAmp_hopCfg {x y : V} (hxy : x ≠ y) {occ : V → Bool} (hy : occ y = true)
    (hx : occ x = false) :
    hopAmp ℂ y x (hopCfg x y occ) = 1 ∧ hopAmp ℂ x y occ = 1 := by
  simp [hopAmp, hopCfg, hxy.symm, hx, hy]

omit [DecidableEq E] [Finite E] in
/-- **The two hopping terms of a link are adjoint**, for hopping amplitudes with signs `ε`, `ε'`
that agree on the two ends of a hop. -/
theorem isAdjointPair_hopping [DecidableEq E] [Finite E] (e : E) (he : Λ.src e ≠ Λ.dst e)
    {A B : Module.End ℂ (StateSpace ℂ F V E)} {ε ε' : (V → Bool) → ℂ}
    (hA : ∀ occ l, A (tensorBasis ℂ occ l) = (ε occ * hopAmp ℂ (Λ.src e) (Λ.dst e) occ) •
      tensorBasis ℂ (hopCfg (Λ.src e) (Λ.dst e) occ) (Function.update l e (l e + u)))
    (hB : ∀ occ l, B (tensorBasis ℂ occ l) = (ε' occ * hopAmp ℂ (Λ.dst e) (Λ.src e) occ) •
      tensorBasis ℂ (hopCfg (Λ.dst e) (Λ.src e) occ) (Function.update l e (l e - u)))
    (hε : ∀ occ, hopAmp ℂ (Λ.src e) (Λ.dst e) occ ≠ 0 →
      ε' (hopCfg (Λ.src e) (Λ.dst e) occ) = star (ε occ))
    (hε' : ∀ occ, hopAmp ℂ (Λ.dst e) (Λ.src e) occ ≠ 0 →
      ε (hopCfg (Λ.dst e) (Λ.src e) occ) = star (ε' occ)) :
    IsAdjointPair (configBasis F V E) A B
      (fun q ↦ ε q.1 * hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
      (fun q ↦ ε' q.1 * hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
      (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + u)))
      (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - u))) where
  left q := by rw [configBasis_apply, configBasis_apply, hA]
  right q := by rw [configBasis_apply, configBasis_apply, hB]
  left_inv q hq := by
    have h := right_ne_zero_of_mul hq
    obtain ⟨h1, h2⟩ := hopAmp_ne_zero h
    refine ⟨Prod.ext (hopCfg_hopCfg he h1 h2) (by simp), ?_⟩
    simp only [hε _ h, (hopAmp_hopCfg he h1 h2).1, (hopAmp_hopCfg he h1 h2).2, mul_one]
  right_inv q hq := by
    have h := right_ne_zero_of_mul hq
    obtain ⟨h1, h2⟩ := hopAmp_ne_zero h
    refine ⟨Prod.ext (hopCfg_hopCfg he.symm h1 h2) (by simp), ?_⟩
    simp only [hε' _ h, (hopAmp_hopCfg he.symm h1 h2).1, (hopAmp_hopCfg he.symm h1 h2).2, mul_one]

theorem isAdjointPair_hopping_hardCore (e : E) (he : Λ.src e ≠ Λ.dst e) :
    IsAdjointPair (configBasis F V E)
      ((system χ u hc Λ s).hopping
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)))
      ((system χ u hc Λ s).hopping
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)))
      (fun q ↦ 1 * hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
      (fun q ↦ 1 * hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
      (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + u)))
      (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - u))) :=
  isAdjointPair_hopping u Λ e he (ε := fun _ ↦ 1) (ε' := fun _ ↦ 1)
    (fun occ l ↦ by rw [hopping_forward_tensorBasis χ u hc Λ s e he, one_mul])
    (fun occ l ↦ by rw [hopping_backward_tensorBasis χ u hc Λ s e he, one_mul])
    (fun _ _ ↦ star_one ℂ |>.symm) (fun _ _ ↦ star_one ℂ |>.symm)

end Pairs

section Fermions

variable [LinearOrder V] [Fintype V] [Finite E]

/-- The sign of a hop from `y` to `x` in the ordering of the vertices. -/
def hopSign (x y : V) (occ : V → Bool) : ℂ :=
  paritySign ℂ (Finset.univ.filter (· < x)) (hopCfg x y occ) *
    paritySign ℂ (Finset.univ.filter (· < y)) occ

omit [DecidableEq V] [LinearOrder V] [Fintype V] in
theorem star_paritySign (S : Finset V) (occ : V → Bool) :
    star (paritySign ℂ S occ) = paritySign ℂ S occ := by
  rw [paritySign, star_prod]
  exact Finset.prod_congr rfl fun w _ ↦ by split_ifs <;> simp

omit [DecidableEq V] [LinearOrder V] [Fintype V] in
theorem norm_paritySign (S : Finset V) (occ : V → Bool) : ‖paritySign ℂ S occ‖ = 1 := by
  rw [paritySign, norm_prod]
  exact Finset.prod_eq_one fun w _ ↦ by split_ifs <;> simp

theorem norm_hopSign (x y : V) (occ : V → Bool) : ‖hopSign x y occ‖ = 1 := by
  rw [hopSign, norm_mul, norm_paritySign, norm_paritySign, one_mul]

theorem hopSign_hopCfg {x y : V} (hxy : x ≠ y) {occ : V → Bool} (h : hopAmp ℂ x y occ ≠ 0) :
    hopSign y x (hopCfg x y occ) = star (hopSign x y occ) := by
  obtain ⟨h1, h2⟩ := hopAmp_ne_zero h
  rw [hopSign, hopSign, hopCfg_hopCfg hxy h1 h2, star_mul', star_paritySign, star_paritySign,
    mul_comm]

theorem isAdjointPair_hopping_fermion (e : E) (he : Λ.src e ≠ Λ.dst e) :
    IsAdjointPair (configBasis F V E)
      ((system χ u hc Λ s).fermionHopping (τ (𝕜 := ℂ))
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)))
      ((system χ u hc Λ s).fermionHopping (τ (𝕜 := ℂ))
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)))
      (fun q ↦ hopSign (Λ.src e) (Λ.dst e) q.1 * hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
      (fun q ↦ hopSign (Λ.dst e) (Λ.src e) q.1 * hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
      (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + u)))
      (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - u))) :=
  isAdjointPair_hopping u Λ e he
    (fun occ l ↦ by
      rw [fermionHopping_tensorBasis χ u hc Λ s he, hopping_forward_tensorBasis χ u hc Λ s e he,
        smul_smul]; rfl)
    (fun occ l ↦ by
      rw [fermionHopping_tensorBasis χ u hc Λ s he.symm,
        hopping_backward_tensorBasis χ u hc Λ s e he, smul_smul]; rfl)
    (fun _ h ↦ hopSign_hopCfg he h) (fun _ h ↦ hopSign_hopCfg he.symm h)

end Fermions

/-! ### The terms and the flux of a link -/

section Terms

variable {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)

/-- The constants of the terms: `|t_e|` for the hopping on the link `e` and its adjoint, `2 |β_p|`
for the loop `p` and its adjoint. -/
def termBound : E ⊕ P → ℝ := Sum.elim (fun e ↦ ‖t e‖) fun p ↦ 2 * ‖β p‖

/-- The terms that change the flux on the link `e`: the hopping on `e` and the loops with nonzero
flow through `e`. -/
def termsAt [DecidableEq P] (e : E) : Finset (E ⊕ P) :=
  insert (Sum.inl e) ((Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).map
    Function.Embedding.inr)

omit [DecidableEq V] in
/-- **The constant of a link**, `|t_e| + 2 ∑_{p ∋ e} |β_p|`. -/
theorem sum_termsAt [DecidableEq P] (e : E) :
    ∑ a ∈ termsAt Λ plaq e, termBound β t a =
      ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ := by
  rw [termsAt, Finset.sum_insert (by simp), Finset.sum_map, Finset.mul_sum]
  rfl

/-- The hopping operators `A e`, `B e` along and against every link, with the loops, as terms. -/
def flowTerms (A B : E → Module.End ℂ (StateSpace ℂ F V E)) :
    E ⊕ P → Module.End ℂ (StateSpace ℂ F V E) :=
  Sum.elim (fun e ↦ t e • A e + star (t e) • B e) fun p ↦
    β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
      star (β p) • (system χ u hc Λ s).wilsonLoop (plaq p).2.reverse

variable [Finite V] [Finite E]
variable {A B : E → Module.End ℂ (StateSpace ℂ F V E)} {ε ε' : E → (V → Bool) → ℂ}
  (hAB : ∀ e, IsAdjointPair (configBasis F V E) (A e) (B e)
    (fun q ↦ ε e q.1 * hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
    (fun q ↦ ε' e q.1 * hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
    (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + u)))
    (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - u))))

include hAB

/-- **The flux of a link is a height**, raised only by the hopping on that link and by the loops
through it, for a function `η` of the flux that changes by at most one when the flux changes by
`±u`, and loops passing at most once through every link. -/
theorem isHeight_flux [DecidableEq P] {η : F → ℕ} (hη : ∀ l, η (l + u) ≤ η l + 1)
    (hη' : ∀ l, η (l - u) ≤ η l + 1) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (e : E) :
    IsHeight (configBasis F V E) (flowTerms χ u hc Λ s plaq β t A B) (fun q ↦ η (q.2 e))
      (termsAt Λ plaq e) where
  le_of_notMem := by
    rintro (e' | p) ha q j hj
    · have hne : e ≠ e' := fun h ↦ ha (by rw [h]; exact Finset.mem_insert_self _ _)
      rcases ((hAB e').smul (t e')).of_repr_add_ne_zero hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        simp [Function.update_of_ne hne]
    · have h0 : (plaq p).2.flow e = 0 := by
        by_contra h
        exact ha (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (by simpa using h)))
      rcases ((isAdjointPair_wilsonLoop χ u hc Λ s (plaq p).2).smul (β p)).of_repr_add_ne_zero hj
        with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [h0]
  le_of_mem := by
    rintro (e' | p) - q j hj
    · rcases ((hAB e').smul (t e')).of_repr_add_ne_zero hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        by_cases h : e = e'
      · subst h; simpa using hη _
      · simp [Function.update_of_ne h]
      · subst h; simpa using hη' _
      · simp [Function.update_of_ne h]
    · have h1 : (plaq p).2.flow e = -1 ∨ (plaq p).2.flow e = 0 ∨ (plaq p).2.flow e = 1 := by
        have := abs_le.1 (hflow p e); omega
      rcases ((isAdjointPair_wilsonLoop χ u hc Λ s (plaq p).2).smul (β p)).of_repr_add_ne_zero hj
        with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases h1 with h | h | h <;> simp only [h]
      · simpa [sub_eq_add_neg] using hη' (q.2 e)
      · simp
      · simpa using hη (q.2 e)
      · simpa using hη (q.2 e)
      · simp
      · simpa using hη' (q.2 e)

end Terms

/-! ### The Hamiltonian as a diagonal operator with bounded terms -/

section Decomposition

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) (f : E → F → ℝ) (m : V → ℝ) (t : E → ℂ)

/-- The energy of a configuration in the electric and mass terms. -/
def diagEnergy (q : Config F V E) : ℝ :=
  ∑ e, f e (q.2 e) + ∑ v, if q.1 v then m v else 0

variable {A B : E → Module.End ℂ (StateSpace ℂ F V E)} {ε ε' : E → (V → Bool) → ℂ}
  (hAB : ∀ e, IsAdjointPair (configBasis F V E) (A e) (B e)
    (fun q ↦ ε e q.1 * hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
    (fun q ↦ ε' e q.1 * hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
    (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + u)))
    (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - u))))
  (hε : ∀ e occ, ‖ε e occ‖ ≤ 1)

include hAB hε

theorem isDiagonalAddTerms_flowTerms :
    IsDiagonalAddTerms (configBasis F V E)
      (∑ e, (system χ u hc Λ s).linkEmb e (fluxOperator fun l ↦ (f e l : ℂ)) +
        (∑ v, (system χ u hc Λ s).matterEmb v ((m v : ℂ) • number ℂ) +
          ∑ a, flowTerms χ u hc Λ s plaq β t A B a))
      (diagEnergy f m) (flowTerms χ u hc Λ s plaq β t A B) (termBound β t) where
  apply_basis q := by
    rw [LinearMap.add_apply, LinearMap.add_apply, ← add_assoc]
    simp only [LinearMap.sum_apply]
    congr 1
    rw [configBasis_apply]
    simp only [fluxOperator_tensorBasis, map_smul, LinearMap.smul_apply, number_tensorBasis,
      smul_smul]
    rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]
    congr 1
    rw [diagEnergy]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  nonneg := by rintro (e | p) <;> simp [termBound]
  bounded := by
    rintro (e | p)
    · refine ((hAB e).smul (t e)).isL2Bounded_add (norm_nonneg _) (fun q ↦ ?_) fun q hq ↦ ?_
      · rw [norm_mul, norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left
          (norm_nonneg _) (hε e _)).trans ?_)
        rw [hopAmp]
        split_ifs <;> simp
      · obtain ⟨h1, -⟩ := hopAmp_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hq))
        simp [hopAmp, h1]
    · exact ((isAdjointPair_wilsonLoop χ u hc Λ s (plaq p).2).smul (β p)).isL2Bounded_add_two
        (norm_nonneg _) fun q ↦ by simp
  symm := by
    rintro (e | p) x y
    · exact ((hAB e).smul (t e)).basisInner_add_apply x y
    · exact ((isAdjointPair_wilsonLoop χ u hc Λ s (plaq p).2).smul (β p)).basisInner_add_apply x y

end Decomposition

/-! ### The Hamiltonians of the models -/

section Models

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) (f : E → F → ℝ) (m : V → ℝ) (t : E → ℂ)

/-- **The Hermitian Hamiltonian with staggered fermions**: real electric energies `f` and masses
`m`, the loops `plaq` with couplings `β` and their adjoints, and the hopping terms with amplitudes
`t` and their adjoints. -/
abbrev hermitianFermionicHamiltonian [LinearOrder V] : Module.End ℂ (StateSpace ℂ F V E) :=
  fermionicHamiltonian χ u hc Λ s (withReverse Λ plaq) (Sum.elim β fun p ↦ star (β p))
    (fun e l ↦ (f e l : ℂ)) (fun v ↦ (m v : ℂ)) t fun e ↦ star (t e)

/-- **The Hermitian Hamiltonian with hard-core bosons**, with the couplings of
`LGT.FluxMatter.hermitianFermionicHamiltonian`. -/
abbrev hermitianHamiltonian : Module.End ℂ (StateSpace ℂ F V E) :=
  hamiltonian χ u hc Λ s (withReverse Λ plaq) (Sum.elim β fun p ↦ star (β p))
    (fun e l ↦ (f e l : ℂ)) (fun v ↦ (m v : ℂ)) t fun e ↦ star (t e)

/-- The hopping operators of the fermions along and against a link. -/
abbrev fermionHops [LinearOrder V] : (E → Module.End ℂ (StateSpace ℂ F V E)) ×
    (E → Module.End ℂ (StateSpace ℂ F V E)) :=
  (fun e ↦ (system χ u hc Λ s).fermionHopping (τ (𝕜 := ℂ))
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)),
    fun e ↦ (system χ u hc Λ s).fermionHopping (τ (𝕜 := ℂ))
      (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)))

/-- The hopping operators of the hard-core bosons along and against a link. -/
abbrev hardCoreHops : (E → Module.End ℂ (StateSpace ℂ F V E)) ×
    (E → Module.End ℂ (StateSpace ℂ F V E)) :=
  (fun e ↦ (system χ u hc Λ s).hopping
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)),
    fun e ↦ (system χ u hc Λ s).hopping
      (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)))

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

include hloop

/-- **The Hamiltonian with staggered fermions is a diagonal operator plus bounded terms**, with the
constants `|t_e|` and `2 |β_p|`. -/
theorem isDiagonalAddTerms_fermionicHamiltonian [LinearOrder V] :
    IsDiagonalAddTerms (configBasis F V E)
      (hermitianFermionicHamiltonian χ u hc Λ s plaq β f m t) (diagEnergy f m)
      (flowTerms χ u hc Λ s plaq β t (fermionHops χ u hc Λ s).1 (fermionHops χ u hc Λ s).2)
      (termBound β t) := by
  have h := isDiagonalAddTerms_flowTerms χ u hc Λ s plaq β f m t
    (fun e ↦ isAdjointPair_hopping_fermion χ u hc Λ s e (hloop e))
    fun e occ ↦ (norm_hopSign _ _ occ).le
  convert h using 1
  simp only [fermionicHamiltonian_eq, Fintype.sum_sum_type, withReverse, Sum.elim_inl,
    Sum.elim_inr, flowTerms, Finset.sum_add_distrib]
  abel

/-- **The Hamiltonian with hard-core bosons is a diagonal operator plus bounded terms.** -/
theorem isDiagonalAddTerms_hamiltonian :
    IsDiagonalAddTerms (configBasis F V E)
      (hermitianHamiltonian χ u hc Λ s plaq β f m t) (diagEnergy f m)
      (flowTerms χ u hc Λ s plaq β t (hardCoreHops χ u hc Λ s).1 (hardCoreHops χ u hc Λ s).2)
      (termBound β t) := by
  have h := isDiagonalAddTerms_flowTerms χ u hc Λ s plaq β f m t (ε := fun _ _ ↦ 1)
    (ε' := fun _ _ ↦ 1)
    (fun e ↦ isAdjointPair_hopping_hardCore χ u hc Λ s e (hloop e)) fun _ _ ↦ by simp
  convert h using 1
  simp only [hamiltonian_eq, Fintype.sum_sum_type, withReverse, Sum.elim_inl,
    Sum.elim_inr, flowTerms, Finset.sum_add_distrib]
  abel

/-- **Abelian gauge theory with staggered fermions and unbounded flux generates exactly one
unitary group** on the square-summable functions of occupations and fluxes: `e^{-itH}` is
defined. -/
theorem existsUnique_isGeneratedBy_fermionicHamiltonian [LinearOrder V] :
    ∃! U, IsGeneratedBy (configBasis F V E) U
      (hermitianFermionicHamiltonian χ u hc Λ s plaq β f m t) :=
  (isDiagonalAddTerms_fermionicHamiltonian χ u hc Λ s plaq β f m t hloop).existsUnique_isGeneratedBy

/-- The unitary group of the theory with hard-core bosons. -/
theorem existsUnique_isGeneratedBy_hamiltonian :
    ∃! U, IsGeneratedBy (configBasis F V E) U
      (hermitianHamiltonian χ u hc Λ s plaq β f m t) :=
  (isDiagonalAddTerms_hamiltonian χ u hc Λ s plaq β f m t hloop).existsUnique_isGeneratedBy

variable {η : F → ℕ} (hη : ∀ l, η (l + u) ≤ η l + 1) (hη' : ∀ l, η (l - u) ≤ η l + 1)
  (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {U U' : UnitaryFlow ℓ²(Config F V E, ℂ)}

include hη hη' hflow

/-- **Leakage of the flux of a link in the theory with staggered fermions.** If the state `x` has
flux at most `k` on the link `e`, the part of `e^{-iTH} x` with flux greater than `k + n` on `e` has
norm at most `(χ |T|)^{n+1} / (n+1)! ‖x‖` with `χ = |t_e| + 2 ∑_{p ∋ e} |β_p|`. -/
theorem leakage_fermionicHamiltonian [LinearOrder V]
    (hU : IsGeneratedBy (configBasis F V E) U
      (hermitianFermionicHamiltonian χ u hc Λ s plaq β f m t)) (e : E) {k : ℕ}
    {x : ℓ²(Config F V E, ℂ)} (hx : x ∈ cutoffSpace fun q ↦ η (q.2 e) ≤ k) (n : ℕ) (T : ℝ) :
    ‖U T x - (cutoffSpace fun q ↦ η (q.2 e) ≤ k + n).starProjection (U T x)‖ ≤
      ((‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) * |T|) ^ (n + 1) / (n + 1)! *
        ‖x‖ := by
  classical
  rw [← sum_termsAt Λ plaq β t e]
  exact hU.leakage (isDiagonalAddTerms_fermionicHamiltonian χ u hc Λ s plaq β f m t hloop)
    (isHeight_flux χ u hc Λ s plaq β t
      (fun e ↦ isAdjointPair_hopping_fermion χ u hc Λ s e (hloop e)) hη hη' hflow e) hx n T

/-- **Leakage of the flux of a link in the theory with hard-core bosons.** -/
theorem leakage_hamiltonian
    (hU : IsGeneratedBy (configBasis F V E) U
      (hermitianHamiltonian χ u hc Λ s plaq β f m t)) (e : E) {k : ℕ}
    {x : ℓ²(Config F V E, ℂ)} (hx : x ∈ cutoffSpace fun q ↦ η (q.2 e) ≤ k) (n : ℕ) (T : ℝ) :
    ‖U T x - (cutoffSpace fun q ↦ η (q.2 e) ≤ k + n).starProjection (U T x)‖ ≤
      ((‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) * |T|) ^ (n + 1) / (n + 1)! *
        ‖x‖ := by
  classical
  rw [← sum_termsAt Λ plaq β t e]
  exact hU.leakage (isDiagonalAddTerms_hamiltonian χ u hc Λ s plaq β f m t hloop)
    (isHeight_flux χ u hc Λ s plaq β t
      (ε := fun _ _ ↦ 1) (ε' := fun _ _ ↦ 1)
      (fun e ↦ isAdjointPair_hopping_hardCore χ u hc Λ s e (hloop e)) hη hη' hflow e) hx n T

variable {χ₀ : ℝ} (hχ : ∀ e, ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ ≤ χ₀)
  (hχ0 : 0 ≤ χ₀)

include hχ hχ0

/-- **Truncating the flux of all links in the theory with staggered fermions.** Let `P` be the
projection onto fluxes at most `k + n` on every link, and `U`, `U'` the unitary groups of `H` and
of `P H P`. If `|t_e| + 2 ∑_{p ∋ e} |β_p| ≤ χ₀` for every link and `x` has flux at most `k` on every
link, then for all times `T`
`‖U(T) x - U'(T) x‖ ≤ (√|E| (χ₀|T|)^{n+1} / (n+1)! + |E| (χ₀|T|)^{n+2} / (n+2)!) ‖x‖`. -/
theorem truncation_fermionicHamiltonian [LinearOrder V]
    (hU : IsGeneratedBy (configBasis F V E) U
      (hermitianFermionicHamiltonian χ u hc Λ s plaq β f m t)) {k n : ℕ}
    (hU' : IsGeneratedBy (configBasis F V E) U'
      (cutoffEnd (configBasis F V E) (fun q ↦ ∀ e, η (q.2 e) ≤ k + n) *
        hermitianFermionicHamiltonian χ u hc Λ s plaq β f m t *
        cutoffEnd (configBasis F V E) fun q ↦ ∀ e, η (q.2 e) ≤ k + n))
    {x : ℓ²(Config F V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ η (q.2 e) ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤ (√(Fintype.card E) * ((χ₀ * |T|) ^ (n + 1) / (n + 1)!) +
      Fintype.card E * ((χ₀ * |T|) ^ (n + 2) / (n + 2)!)) * ‖x‖ := by
  classical
  exact hU.truncation (isDiagonalAddTerms_fermionicHamiltonian χ u hc Λ s plaq β f m t hloop)
    (f := fun e q ↦ η (q.2 e)) (fun e ↦ isHeight_flux χ u hc Λ s plaq β t
      (fun e ↦ isAdjointPair_hopping_fermion χ u hc Λ s e (hloop e)) hη hη' hflow e) hχ0
    (fun e ↦ (sum_termsAt Λ plaq β t e).trans_le (hχ e)) hU' hx T

/-- **Truncating the flux of all links in the theory with hard-core bosons.** -/
theorem truncation_hamiltonian
    (hU : IsGeneratedBy (configBasis F V E) U
      (hermitianHamiltonian χ u hc Λ s plaq β f m t)) {k n : ℕ}
    (hU' : IsGeneratedBy (configBasis F V E) U'
      (cutoffEnd (configBasis F V E) (fun q ↦ ∀ e, η (q.2 e) ≤ k + n) *
        hermitianHamiltonian χ u hc Λ s plaq β f m t *
        cutoffEnd (configBasis F V E) fun q ↦ ∀ e, η (q.2 e) ≤ k + n))
    {x : ℓ²(Config F V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ η (q.2 e) ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤ (√(Fintype.card E) * ((χ₀ * |T|) ^ (n + 1) / (n + 1)!) +
      Fintype.card E * ((χ₀ * |T|) ^ (n + 2) / (n + 2)!)) * ‖x‖ := by
  classical
  exact hU.truncation (isDiagonalAddTerms_hamiltonian χ u hc Λ s plaq β f m t hloop)
    (f := fun e q ↦ η (q.2 e)) (fun e ↦ isHeight_flux χ u hc Λ s plaq β t
      (ε := fun _ _ ↦ 1) (ε' := fun _ _ ↦ 1)
      (fun e ↦ isAdjointPair_hopping_hardCore χ u hc Λ s e (hloop e)) hη hη' hflow e) hχ0
    (fun e ↦ (sum_termsAt Λ plaq β t e).trans_le (hχ e)) hU' hx T

end Models

/-! ### The flux of `U(1)` and of `ℤ_N` -/

/-- For `U(1)`, the absolute value of an integer flux changes by at most one. -/
theorem natAbs_add_one_le (l : ℤ) : (l + 1).natAbs ≤ l.natAbs + 1 := by omega

/-- For `U(1)`, the absolute value of an integer flux changes by at most one. -/
theorem natAbs_sub_one_le (l : ℤ) : (l - 1).natAbs ≤ l.natAbs + 1 := by omega

omit [DecidableEq V] in
/-- **The constant of a link for uniform couplings**: with `|t_e| ≤ t₀`, `|β_p| ≤ β₀` and at most
`ν` plaquettes at a link (`ν = 2 (d - 1)` on the hypercubic lattice in `d` dimensions), it is at
most `t₀ + 2 ν β₀`. -/
theorem linkConstant_le {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) {β : P → ℂ}
    {t : E → ℂ} {t₀ β₀ : ℝ} {ν : ℕ} (ht : ∀ e, ‖t e‖ ≤ t₀) (hβ : ∀ p, ‖β p‖ ≤ β₀) (hβ0 : 0 ≤ β₀)
    (e : E) (hν : (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ ν) :
    ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ ≤ t₀ + 2 * ν * β₀ := by
  have h : ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ ≤ ν * β₀ := by
    refine (Finset.sum_le_card_nsmul _ _ β₀ fun p _ ↦ hβ p).trans ?_
    rw [nsmul_eq_mul]
    gcongr
  have := ht e
  linarith

/-- **`U(1)` lattice gauge theory with staggered fermions, with the constants written out.** Integer
flux on every link of a finite lattice, arbitrary real electric energies `f` and masses `m`,
hopping amplitudes `|t_e| ≤ t₀` and magnetic couplings `|β_p| ≤ β₀` with at most `ν` plaquettes at a
link. Truncating the flux at `|l_e| ≤ k + n` on all links changes the evolution of a state of flux
at most `k` by at most `√|E| (χ₀|T|)^{n+1} / (n+1)! + |E| (χ₀|T|)^{n+2} / (n+2)!`, where
`χ₀ = t₀ + 2 ν β₀`. -/
theorem truncation_u1_fermionicHamiltonian [LinearOrder V] [Fintype V] [Fintype E]
    (c : G →* ℂˣ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    (f : E → ℤ → ℝ) (m : V → ℝ) (t : E → ℂ) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {t₀ β₀ : ℝ} {ν : ℕ} (ht0 : 0 ≤ t₀) (hβ0 : 0 ≤ β₀)
    (ht : ∀ e, ‖t e‖ ≤ t₀) (hβ : ∀ p, ‖β p‖ ≤ β₀)
    (hν : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ ν)
    {U U' : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
    (hU : IsGeneratedBy (configBasis ℤ V E) U
      (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
        plaq β f m t)) {k n : ℕ}
    (hU' : IsGeneratedBy (configBasis ℤ V E) U'
      (cutoffEnd (configBasis ℤ V E) (fun q ↦ ∀ e, (q.2 e).natAbs ≤ k + n) *
        hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
          plaq β f m t *
        cutoffEnd (configBasis ℤ V E) fun q ↦ ∀ e, (q.2 e).natAbs ≤ k + n))
    {x : ℓ²(Config ℤ V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).natAbs ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤
      (√(Fintype.card E) * (((t₀ + 2 * ν * β₀) * |T|) ^ (n + 1) / (n + 1)!) +
        Fintype.card E * (((t₀ + 2 * ν * β₀) * |T|) ^ (n + 2) / (n + 2)!)) * ‖x‖ :=
  truncation_fermionicHamiltonian _ 1 _ Λ s plaq β f m t hloop natAbs_add_one_le
    natAbs_sub_one_le hflow (fun e ↦ linkConstant_le Λ plaq ht hβ hβ0 e (hν e)) (by positivity)
    hU hU' hx T

end FluxMatter

end LGT

end
