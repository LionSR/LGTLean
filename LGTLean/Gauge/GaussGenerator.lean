/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Gauge.KogutSusskind
import Mathlib.Tactic.NoncommRing

/-!
# Gauss-law generators

For a continuous gauge group the Gauss law at a vertex is stated by generators: the operators
`𝒢_v = Σ_{e into v} R_e + Σ_{e out of v} L_e + Q_v`, the lattice divergence of the electric field
plus the charge. This file states them for an arbitrary gauge system. An element `X` of the Lie
algebra is represented by a matrix in the representation `D` of the link variable, by a pair of
electric fields `L_e`, `R_e` on every link and by a charge `Q_v` at every vertex; the hypotheses are
the infinitesimal forms of the transformation laws of `LGT.GaugeLink` and `LGT.Matter`,

`[L, U] = -X U`, `[R, U] = U X`, `[Q, ψ†] = ψ† X`, `[Q, ψ] = -X ψ`.

The commutator of `𝒢_v` with the Wilson line of a path `p` from `x` to `y` is then
`-δ_{vx} X W(p) + δ_{vy} W(p) X` (`LGT.GaugeSystem.adMatrix_gauss_wilsonLine`), so that `𝒢_v`
commutes with every Wilson loop, with every hopping term and with the Kogut–Susskind
Hamiltonian (`LGT.GaugeSystem.KogutSusskind.commute_gauss_hamiltonian`). No exponential is
involved: the statements hold over any commutative ring, and separately from the invariance under
the finite transformations, `LGT.GaugeSystem.KogutSusskind.commute_gauge_hamiltonian`.

Source: Zohar and Burrello, arXiv:1409.3085v2, `gausscharge` (lines 371–375) for the generators
and lines 121–129 for the commutators with the link variable; lines 397 and 407 for the
commutation with the magnetic and electric terms.

## Main definitions

* `LGT.adMatrix` — the commutator of an operator with the entries of a matrix of operators.
* `LGT.GaugeLink.IsGenerator`, `LGT.Matter.IsGenerator` — electric fields and charges of a Lie
  algebra element.
* `LGT.GaugeSystem.gauss` — the Gauss-law generator of a vertex.

## Main results

* `LGT.GaugeSystem.adMatrix_gauss_wilsonLine`, `LGT.GaugeSystem.commute_gauss_wilsonLoop`,
  `LGT.GaugeSystem.commute_gauss_hopping`.
* `LGT.GaugeSystem.KogutSusskind.commute_gauss_hamiltonian` — **the Gauss-law generators are
  constants of motion**, also with fermionic matter
  (`LGT.GaugeSystem.KogutSusskind.commute_gauss_fermionicHamiltonian`).
* `LGT.GaugeSystem.gauss_mul_gauss_sub`, `LGT.GaugeSystem.commute_gauss_gauss_of_ne` — the
  generators of a vertex represent the Lie algebra, those of different vertices commute.
-/

open Matrix ManyBody

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The commutator with a matrix of operators -/

section AdMatrix

variable {A B : Type*} [Ring A] [Algebra 𝕜 A] [Ring B] [Algebra 𝕜 B]

/-- The commutators `[a, M_{ij}]` of an operator with the entries of a matrix of operators. -/
def adMatrix (a : A) (M : Matrix n n A) : Matrix n n A :=
  Matrix.of fun i j ↦ a * M i j - M i j * a

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem adMatrix_apply (a : A) (M : Matrix n n A) (i j : n) :
    adMatrix a M i j = a * M i j - M i j * a :=
  rfl

omit [DecidableEq n] in
theorem adMatrix_mul (a : A) (M N : Matrix n n A) :
    adMatrix a (M * N) = adMatrix a M * N + M * adMatrix a N := by
  ext i j
  simp only [adMatrix_apply, Matrix.mul_apply, Matrix.add_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by noncomm_ring

omit [Fintype n] in
@[simp]
theorem adMatrix_one (a : A) : adMatrix a (1 : Matrix n n A) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

omit [Fintype n] [DecidableEq n] in
theorem adMatrix_add (a b : A) (M : Matrix n n A) :
    adMatrix (a + b) M = adMatrix a M + adMatrix b M := by
  ext i j
  simp only [adMatrix_apply, Matrix.add_apply]
  noncomm_ring

omit [Fintype n] [DecidableEq n] in
theorem adMatrix_sum {ι : Type*} (s : Finset ι) (a : ι → A) (M : Matrix n n A) :
    adMatrix (∑ i ∈ s, a i) M = ∑ i ∈ s, adMatrix (a i) M := by
  ext i j
  simp only [adMatrix_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]

omit [Fintype n] [DecidableEq n] in
theorem adMatrix_eq_zero {a : A} {M : Matrix n n A} (h : ∀ i j, Commute a (M i j)) :
    adMatrix a M = 0 := by
  ext i j
  rw [adMatrix_apply, (h i j).eq, sub_self, Matrix.zero_apply]

theorem adMatrix_map (φ : A →ₐ[𝕜] B) (a : A) (M : Matrix n n A) :
    adMatrix (φ a) (φ.mapMatrix M) = φ.mapMatrix (adMatrix a M) := by
  ext i j
  simp

omit [DecidableEq n] in
theorem commute_trace_of_adMatrix {a : A} {M : Matrix n n A} (h : (adMatrix a M).trace = 0) :
    Commute a M.trace := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, ← h]
  simp only [Matrix.trace, Matrix.diag_apply, adMatrix_apply, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_sub_distrib]

end AdMatrix

/-! ### Generators on a link and on a vertex -/

/-- **The electric fields of the Lie algebra element `X` on a link**: operators `L`, `R` with
`[L, U] = -X U` and `[R, U] = U X`, the infinitesimal forms of `Θᴸ U Θᴸ⁻¹ = D(g⁻¹) U` and
`Θᴿ U Θᴿ⁻¹ = U D(g)`. Source: arXiv:1409.3085v2, lines 121–129. -/
structure GaugeLink.IsGenerator {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A]
    (ℓ : GaugeLink D A) (X : Matrix n n 𝕜) (L R : A) : Prop where
  left_U : adMatrix L ℓ.U = -(liftMatrix A X * ℓ.U)
  right_U : adMatrix R ℓ.U = ℓ.U * liftMatrix A X
  left_Urev : adMatrix L ℓ.Urev = ℓ.Urev * liftMatrix A X
  right_Urev : adMatrix R ℓ.Urev = -(liftMatrix A X * ℓ.Urev)

/-- **The charge of the Lie algebra element `X` at a vertex**: `[Q, ψ†] = ψ† X` and
`[Q, ψ] = -X ψ`. Source: arXiv:1409.3085v2, lines 148–153, in infinitesimal form. -/
structure Matter.IsGenerator {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A]
    (m : Matter D A) (X : Matrix n n 𝕜) (Q : A) : Prop where
  ψdag : ∀ a, Q * m.ψdag a - m.ψdag a * Q = (m.ψdag ᵥ* liftMatrix A X) a
  ψ : ∀ a, Q * m.ψ a - m.ψ a * Q = -(liftMatrix A X *ᵥ m.ψ) a

/-- Without matter the charge vanishes. -/
theorem Matter.isGenerator_trivial (D : G →* Matrix n n 𝕜) (A : Type*) [Ring A] [Algebra 𝕜 A]
    (X : Matrix n n 𝕜) : (Matter.trivial D A).IsGenerator X 0 where
  ψdag a := by simp [Matter.trivial]
  ψ a := by simp [Matter.trivial]

namespace GaugeSystem

variable {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  [DecidableEq V] [Fintype E]

/-- **The Gauss-law generator of the vertex `v`**, `𝒢_v = Σ_{e out of v} L_e + Σ_{e into v} R_e
+ Q_v`: the divergence of the electric field plus the charge.
Source: arXiv:1409.3085v2, `gausscharge` (lines 371–375). -/
def gauss (L R : ∀ e, AL e) (Q : ∀ v, AM v) (v : V) : 𝒜 :=
  ∑ e with Λ.src e = v, S.linkEmb e (L e) + ∑ e with Λ.dst e = v, S.linkEmb e (R e) +
    S.matterEmb v (Q v)

variable {S} {X : Matrix n n 𝕜} {L R : ∀ e, AL e} {Q : ∀ v, AM v}

omit [DecidableEq V] [Fintype E] in
theorem adMatrix_linkEmb_U [DecidableEq E] (a : ∀ e, AL e) (e e' : E) :
    adMatrix (S.linkEmb e (a e)) (S.U e') =
      if e = e' then (S.linkEmb e').mapMatrix (adMatrix (a e') (S.link e').U) else 0 := by
  split_ifs with h
  · subst h
    exact adMatrix_map _ _ _
  · exact adMatrix_eq_zero fun i j ↦ S.link_commute h _ _

omit [DecidableEq V] [Fintype E] in
theorem adMatrix_linkEmb_Urev [DecidableEq E] (a : ∀ e, AL e) (e e' : E) :
    adMatrix (S.linkEmb e (a e)) (S.Urev e') =
      if e = e' then (S.linkEmb e').mapMatrix (adMatrix (a e') (S.link e').Urev) else 0 := by
  split_ifs with h
  · subst h
    exact adMatrix_map _ _ _
  · exact adMatrix_eq_zero fun i j ↦ S.link_commute h _ _

/-- `[𝒢_v, U_e] = -δ_{v, src e} X U_e + δ_{v, dst e} U_e X`. -/
theorem adMatrix_gauss_U (hLR : ∀ e, (S.link e).IsGenerator X (L e) (R e)) (v : V) (e : E) :
    adMatrix (S.gauss L R Q v) (S.U e) =
      (if Λ.src e = v then -(liftMatrix 𝒜 X * S.U e) else 0) +
        if Λ.dst e = v then S.U e * liftMatrix 𝒜 X else 0 := by
  classical
  have hQ0 : adMatrix (S.matterEmb v (Q v)) (S.U e) = 0 :=
    adMatrix_eq_zero fun i j ↦ (S.link_matter_commute e v _ _).symm
  rw [gauss, adMatrix_add, adMatrix_add, adMatrix_sum, adMatrix_sum, hQ0, add_zero]
  simp only [adMatrix_linkEmb_U L, adMatrix_linkEmb_U R, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and, (hLR e).left_U, (hLR e).right_U, map_neg, map_mul,
    mapMatrix_liftMatrix]
  rfl

/-- `[𝒢_v, U†_e] = δ_{v, src e} U†_e X - δ_{v, dst e} X U†_e`. -/
theorem adMatrix_gauss_Urev (hLR : ∀ e, (S.link e).IsGenerator X (L e) (R e)) (v : V) (e : E) :
    adMatrix (S.gauss L R Q v) (S.Urev e) =
      (if Λ.dst e = v then -(liftMatrix 𝒜 X * S.Urev e) else 0) +
        if Λ.src e = v then S.Urev e * liftMatrix 𝒜 X else 0 := by
  classical
  have hQ0 : adMatrix (S.matterEmb v (Q v)) (S.Urev e) = 0 :=
    adMatrix_eq_zero fun i j ↦ (S.link_matter_commute e v _ _).symm
  rw [gauss, adMatrix_add, adMatrix_add, adMatrix_sum, adMatrix_sum, hQ0, add_zero, add_comm]
  simp only [adMatrix_linkEmb_Urev L, adMatrix_linkEmb_Urev R, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and, (hLR e).left_Urev, (hLR e).right_Urev, map_neg,
    map_mul, mapMatrix_liftMatrix]
  rfl

/-- **The electric flux of a Wilson line ends at its endpoints**: for a path from `x` to `y`,
`[𝒢_v, W(p)] = -δ_{vx} X W(p) + δ_{vy} W(p) X`. The generators of the vertices in between
commute with the Wilson line. -/
theorem adMatrix_gauss_wilsonLine (hLR : ∀ e, (S.link e).IsGenerator X (L e) (R e)) (v : V) :
    ∀ {x y : V} (p : Λ.Path x y), adMatrix (S.gauss L R Q v) (S.wilsonLine p) =
      (if x = v then -(liftMatrix 𝒜 X * S.wilsonLine p) else 0) +
        if y = v then S.wilsonLine p * liftMatrix 𝒜 X else 0
  | _, _, .nil x => by
    rw [wilsonLine_nil, adMatrix_one, Matrix.mul_one, Matrix.one_mul]
    split_ifs <;> simp
  | _, _, .forward e p => by
    rw [wilsonLine_forward, adMatrix_mul, adMatrix_gauss_U hLR, adMatrix_gauss_wilsonLine hLR v p]
    split_ifs <;> simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  | _, _, .backward e p => by
    rw [wilsonLine_backward, adMatrix_mul, adMatrix_gauss_Urev hLR,
      adMatrix_gauss_wilsonLine hLR v p]
    split_ifs <;> simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

/-- **The Gauss-law generators commute with Wilson loops.**
Source: arXiv:1409.3085v2, line 397. -/
theorem commute_gauss_wilsonLoop (hLR : ∀ e, (S.link e).IsGenerator X (L e) (R e)) (v : V)
    {x : V} (p : Λ.Path x x) : Commute (S.gauss L R Q v) (S.wilsonLoop p) := by
  refine commute_trace_of_adMatrix ?_
  rw [adMatrix_gauss_wilsonLine hLR]
  split_ifs
  · rw [Matrix.trace_add, Matrix.trace_neg, trace_liftMatrix_mul_comm, neg_add_cancel]
  · simp

theorem gauss_mul_creation (hQ : ∀ v, (S.matter v).IsGenerator X (Q v)) (v x : V) (a : n) :
    S.gauss L R Q v * S.creation x a - S.creation x a * S.gauss L R Q v =
      if x = v then (S.creation x ᵥ* liftMatrix 𝒜 X) a else 0 := by
  have hl : ∀ (s : Finset E) (K : ∀ e, AL e),
      Commute (∑ e ∈ s, S.linkEmb e (K e)) (S.creation x a) := fun s K ↦
    Commute.sum_left _ _ _ fun e _ ↦ S.link_matter_commute e x _ _
  rw [gauss, add_mul, mul_add, ((hl _ L).add_left (hl _ R)).eq, add_sub_add_left_eq_sub]
  split_ifs with h
  · subst h
    have := congrArg (S.matterEmb x) ((hQ x).ψdag a)
    simp only [map_sub, map_mul] at this
    rw [creation, ← comp_vecMul_liftMatrix]
    exact this
  · rw [creation, Function.comp_apply, (S.matter_commute (Ne.symm h) _ _).eq, sub_self]

theorem gauss_mul_annihilation (hQ : ∀ v, (S.matter v).IsGenerator X (Q v)) (v y : V) (a : n) :
    S.gauss L R Q v * S.annihilation y a - S.annihilation y a * S.gauss L R Q v =
      if y = v then -(liftMatrix 𝒜 X *ᵥ S.annihilation y) a else 0 := by
  have hl : ∀ (s : Finset E) (K : ∀ e, AL e),
      Commute (∑ e ∈ s, S.linkEmb e (K e)) (S.annihilation y a) := fun s K ↦
    Commute.sum_left _ _ _ fun e _ ↦ S.link_matter_commute e y _ _
  rw [gauss, add_mul, mul_add, ((hl _ L).add_left (hl _ R)).eq, add_sub_add_left_eq_sub]
  split_ifs with h
  · subst h
    have := congrArg (S.matterEmb y) ((hQ y).ψ a)
    simp only [map_sub, map_mul, map_neg] at this
    refine this.trans ?_
    simp [Matrix.mulVec, dotProduct, annihilation, liftMatrix_apply]
  · rw [annihilation, Function.comp_apply, (S.matter_commute (Ne.symm h) _ _).eq, sub_self]

/-- **The Gauss-law generators commute with a contraction of multiplets along a path**: a row `ψd`
with `[𝒢_v, ψd] = δ_{vx} ψd X` and a column `ψ'` with `[𝒢_v, ψ'] = -δ_{vy} X ψ'`, contracted with
the Wilson line of a path from `x` to `y`. The infinitesimal form of
`LGT.GaugeSystem.conj_gauge_contract`. -/
theorem commute_gauss_contract (hLR : ∀ e, (S.link e).IsGenerator X (L e) (R e)) (v : V)
    {x y : V} (p : Λ.Path x y) (ψd ψ' : n → 𝒜)
    (hd : ∀ a, S.gauss L R Q v * ψd a - ψd a * S.gauss L R Q v =
      if x = v then (ψd ᵥ* liftMatrix 𝒜 X) a else 0)
    (hψ : ∀ a, S.gauss L R Q v * ψ' a - ψ' a * S.gauss L R Q v =
      if y = v then -(liftMatrix 𝒜 X *ᵥ ψ') a else 0) :
    Commute (S.gauss L R Q v) (ψd ⬝ᵥ (S.wilsonLine p *ᵥ ψ')) := by
  set 𝒢 := S.gauss L R Q v with h𝒢
  have hW := adMatrix_gauss_wilsonLine (Q := Q) hLR v p
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  have key : 𝒢 * (ψd ⬝ᵥ (S.wilsonLine p *ᵥ ψ')) - ψd ⬝ᵥ (S.wilsonLine p *ᵥ ψ') * 𝒢 =
      (fun a ↦ 𝒢 * ψd a - ψd a * 𝒢) ⬝ᵥ (S.wilsonLine p *ᵥ ψ') +
        ψd ⬝ᵥ (adMatrix 𝒢 (S.wilsonLine p) *ᵥ ψ') +
        ψd ⬝ᵥ (S.wilsonLine p *ᵥ fun b ↦ 𝒢 * ψ' b - ψ' b * 𝒢) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, adMatrix_apply]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by noncomm_ring
  have h1 : (fun a ↦ 𝒢 * ψd a - ψd a * 𝒢) =
      if x = v then ψd ᵥ* liftMatrix 𝒜 X else 0 := funext fun a ↦ by
    rw [hd]
    split_ifs <;> rfl
  have h2 : (fun b ↦ 𝒢 * ψ' b - ψ' b * 𝒢) =
      if y = v then -(liftMatrix 𝒜 X *ᵥ ψ') else 0 := funext fun a ↦ by
    rw [hψ]
    split_ifs <;> rfl
  rw [key, h1, h2, hW]
  split_ifs <;> simp [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- **The Gauss-law generators commute with the hopping terms**: the flux created along the path
compensates the charges created at its ends. Source: arXiv:1409.3085v2, lines 360–375. -/
theorem commute_gauss_hopping (hLR : ∀ e, (S.link e).IsGenerator X (L e) (R e))
    (hQ : ∀ v, (S.matter v).IsGenerator X (Q v)) (v : V) {x y : V} (p : Λ.Path x y) :
    Commute (S.gauss L R Q v) (S.hopping p) :=
  commute_gauss_contract hLR v p _ _ (gauss_mul_creation hQ v x) (gauss_mul_annihilation hQ v y)

/-- The Gauss-law generators commute with an operator of a link that commutes with both electric
fields of the link, such as the electric energy. Source: arXiv:1409.3085v2, line 407. -/
theorem commute_gauss_linkEmb (v : V) {e : E} {a : AL e} (hL : Commute (L e) a)
    (hR : Commute (R e) a) : Commute (S.gauss L R Q v) (S.linkEmb e a) := by
  have h : ∀ (s : Finset E) (K : ∀ e, AL e), Commute (K e) a →
      Commute (∑ e' ∈ s, S.linkEmb e' (K e')) (S.linkEmb e a) := fun s K hK ↦
    Commute.sum_left _ _ _ fun e' _ ↦ by
      by_cases he : e' = e
      · subst he
        exact hK.map _
      · exact S.link_commute he _ _
  exact ((h _ L hL).add_left (h _ R hR)).add_left (S.link_matter_commute e v _ _).symm

/-- The Gauss-law generators commute with a matter operator that commutes with the charge. -/
theorem commute_gauss_matterEmb (v : V) {w : V} {a : AM w} (hQ : Commute (Q w) a) :
    Commute (S.gauss L R Q v) (S.matterEmb w a) := by
  refine ((Commute.sum_left _ _ _ fun e _ ↦ S.link_matter_commute e w _ _).add_left
    (Commute.sum_left _ _ _ fun e _ ↦ S.link_matter_commute e w _ _)).add_left ?_
  by_cases hv : v = w
  · subst hv
    exact hQ.map _
  · exact S.matter_commute hv _ _

/-- **The Gauss-law generators are constants of motion of the Kogut–Susskind Hamiltonian**, when
the electric energies commute with the electric fields and the mass terms with the charges.
Source: arXiv:1409.3085v2, lines 367–375, 397 and 407. -/
theorem KogutSusskind.commute_gauss_hamiltonian [DecidableEq E] [Fintype V] {P H : Type*}
    [Fintype P] [Fintype H] (K : S.KogutSusskind P H)
    (hLR : ∀ e, (S.link e).IsGenerator X (L e) (R e))
    (hQ : ∀ v, (S.matter v).IsGenerator X (Q v)) (hL : ∀ e, Commute (L e) (K.electric e))
    (hR : ∀ e, Commute (R e) (K.electric e)) (hM : ∀ v, Commute (Q v) (K.mass v)) (v : V) :
    Commute (S.gauss L R Q v) K.interaction.hamiltonian := by
  refine K.interaction.commute_hamiltonian ?_
  rintro (e | w | p | h)
  · exact commute_gauss_linkEmb v (hL e) (hR e)
  · exact commute_gauss_matterEmb v (hM w)
  · exact (commute_gauss_wilsonLoop hLR v _).smul_right _
  · exact (commute_gauss_hopping hLR hQ v _).smul_right _

/-! ### Fermionic matter -/

section Fermionic

variable {W : Type*} [LinearOrder W] [Fintype W] {Λ : Lattice W E} {AM : W → Type*}
  [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] {S : GaugeSystem Λ D AL AM 𝒜} {Q : ∀ v, AM v}
  {τ : ∀ v, AM v}

/-- The Gauss-law generators commute with the Jordan–Wigner strings, whose elements commute with
the charges. -/
theorem commute_gauss_jwString (hτ : ∀ v, Commute (Q v) (τ v)) (v y : W) :
    Commute (S.gauss L R Q v) (S.jwString τ y) := by
  unfold jwString jwStringOn
  exact Finset.noncommProd_commute _ _ _ _ fun w _ ↦ commute_gauss_matterEmb v (hτ w)

/-- **The Gauss-law generators commute with the fermionic hopping terms**
`ψ†_x W(p) ψ_y`, for every path and every ordering of the vertices.
Source: arXiv:1409.3085v2, lines 360–375. -/
theorem commute_gauss_fermionHopping (hLR : ∀ e, (S.link e).IsGenerator X (L e) (R e))
    (hQ : ∀ v, (S.matter v).IsGenerator X (Q v)) (hτ : ∀ v, Commute (Q v) (τ v)) (v : W)
    {x y : W} (p : Λ.Path x y) : Commute (S.gauss L R Q v) (S.fermionHopping τ p) := by
  refine commute_gauss_contract hLR v p _ _ (fun a ↦ ?_) fun a ↦ ?_
  · have h := (commute_gauss_jwString (S := S) (L := L) (R := R) hτ v x).eq
    rw [jwCreation, ← mul_assoc, h, mul_assoc, mul_assoc, ← mul_sub, gauss_mul_creation hQ]
    split_ifs
    · simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc, jwCreation]
    · rw [mul_zero]
  · have h := (commute_gauss_jwString (S := S) (L := L) (R := R) hτ v y).eq
    rw [jwAnnihilation, ← mul_assoc, h, mul_assoc, mul_assoc, ← mul_sub,
      gauss_mul_annihilation hQ]
    split_ifs
    · simp only [Matrix.mulVec, dotProduct, liftMatrix_apply, mul_neg, Finset.mul_sum,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, jwAnnihilation]
    · rw [mul_zero]

/-- **The Gauss-law generators are constants of motion of the Kogut–Susskind Hamiltonian with
fermionic matter.** Source: arXiv:1409.3085v2, lines 367–375, 397 and 407. -/
theorem KogutSusskind.commute_gauss_fermionicHamiltonian {P H : Type*} [Fintype P] [Fintype H]
    (K : S.KogutSusskind P H) (hLR : ∀ e, (S.link e).IsGenerator X (L e) (R e))
    (hQ : ∀ v, (S.matter v).IsGenerator X (Q v)) (hτ : ∀ v, Commute (Q v) (τ v))
    (hL : ∀ e, Commute (L e) (K.electric e)) (hR : ∀ e, Commute (R e) (K.electric e))
    (hM : ∀ v, Commute (Q v) (K.mass v)) (v : W) :
    Commute (S.gauss L R Q v) (K.fermionicHamiltonian τ) := by
  refine Commute.sum_right _ _ _ ?_
  rintro (e | w | p | h) -
  · exact commute_gauss_linkEmb v (hL e) (hR e)
  · exact commute_gauss_matterEmb v (hM w)
  · exact (commute_gauss_wilsonLoop hLR v _).smul_right _
  · exact (commute_gauss_fermionHopping hLR hQ hτ v _).smul_right _

end Fermionic

/-! ### The Lie algebra of the generators -/

section Lie

variable (S)

/-- Generators at different vertices commute. -/
theorem commute_gauss_gauss_of_ne {L R L' R' : ∀ e, AL e} {Q Q' : ∀ v, AM v}
    (h : ∀ e, Commute (L e) (R' e)) (h' : ∀ e, Commute (R e) (L' e)) {v w : V} (hvw : v ≠ w) :
    Commute (S.gauss L R Q v) (S.gauss L' R' Q' w) := by
  have hl : ∀ (s t : Finset E) (K K' : ∀ e, AL e), (∀ e ∈ s, e ∈ t → Commute (K e) (K' e)) →
      Commute (∑ e ∈ s, S.linkEmb e (K e)) (∑ e ∈ t, S.linkEmb e (K' e)) := fun s t K K' hK ↦
    Commute.sum_left _ _ _ fun e he ↦ Commute.sum_right _ _ _ fun e' he' ↦ by
      by_cases hee : e = e'
      · subst hee
        exact (hK e he he').map _
      · exact S.link_commute hee _ _
  have hm : ∀ (s : Finset E) (K : ∀ e, AL e) (u : V) (q : AM u),
      Commute (∑ e ∈ s, S.linkEmb e (K e)) (S.matterEmb u q) := fun s K u q ↦
    Commute.sum_left _ _ _ fun e _ ↦ S.link_matter_commute e u _ _
  unfold gauss
  refine ((((hl _ _ _ _ ?_).add_right (hl _ _ _ _ fun e _ _ ↦ h e)).add_right
    (hm _ _ _ _)).add_left (((hl _ _ _ _ fun e _ _ ↦ h' e).add_right
      (hl _ _ _ _ ?_)).add_right (hm _ _ _ _))).add_left
        (((hm _ _ _ _).symm.add_right (hm _ _ _ _).symm).add_right (S.matter_commute hvw _ _))
  · intro e he he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact absurd (he.symm.trans he') hvw
  · intro e he he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact absurd (he.symm.trans he') hvw

/-- **The commutator of two Gauss-law generators at one vertex** is the generator of the
commutators, when the left fields commute with the right fields:
`[𝒢_v(X), 𝒢_v(Y)] = 𝒢_v([X, Y])`. Source: arXiv:1409.3085v2, lines 113–120 and 371–375. -/
theorem gauss_mul_gauss_sub {L R L' R' : ∀ e, AL e} {Q Q' : ∀ v, AM v}
    (h : ∀ e, Commute (L e) (R' e)) (h' : ∀ e, Commute (R e) (L' e)) (v : V) :
    S.gauss L R Q v * S.gauss L' R' Q' v - S.gauss L' R' Q' v * S.gauss L R Q v =
      S.gauss (fun e ↦ L e * L' e - L' e * L e) (fun e ↦ R e * R' e - R' e * R e)
        (fun v ↦ Q v * Q' v - Q' v * Q v) v := by
  classical
  have hc : ∀ (s t : Finset E) (K K' : ∀ e, AL e), (∀ e, Commute (K e) (K' e)) →
      Commute (∑ e ∈ s, S.linkEmb e (K e)) (∑ e ∈ t, S.linkEmb e (K' e)) := fun s t K K' hK ↦
    Commute.sum_left _ _ _ fun e he ↦ Commute.sum_right _ _ _ fun e' he' ↦ by
      by_cases hee : e = e'
      · subst hee
        exact (hK e).map _
      · exact S.link_commute hee _ _
  have hd : ∀ (s : Finset E) (K K' : ∀ e, AL e),
      (∑ e ∈ s, S.linkEmb e (K e)) * (∑ e ∈ s, S.linkEmb e (K' e)) -
        (∑ e ∈ s, S.linkEmb e (K' e)) * (∑ e ∈ s, S.linkEmb e (K e)) =
          ∑ e ∈ s, S.linkEmb e (K e * K' e - K' e * K e) := fun s K K' ↦ by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := s) (t := s)
      (f := fun e e' ↦ S.linkEmb e (K' e) * S.linkEmb e' (K e')), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
    · simp
    · exact fun e' _ hne ↦ sub_eq_zero.2 (S.link_commute (Ne.symm hne) _ _).eq
    · exact fun h ↦ absurd he h
  have hm : ∀ (s : Finset E) (K : ∀ e, AL e) (u : V) (q : AM u),
      Commute (∑ e ∈ s, S.linkEmb e (K e)) (S.matterEmb u q) := fun s K u q ↦
    Commute.sum_left _ _ _ fun e _ ↦ S.link_matter_commute e u _ _
  have expand : ∀ a b c a' b' c' : 𝒜, Commute a b' → Commute a c' → Commute b a' →
      Commute b c' → Commute c a' → Commute c b' →
      (a + b + c) * (a' + b' + c') - (a' + b' + c') * (a + b + c) =
        (a * a' - a' * a) + (b * b' - b' * b) + (c * c' - c' * c) :=
    fun a b c a' b' c' h1 h2 h3 h4 h5 h6 ↦ by
      have e1 := h1.eq
      have e2 := h2.eq
      have e3 := h3.eq
      have e4 := h4.eq
      have e5 := h5.eq
      have e6 := h6.eq
      simp only [add_mul, mul_add, e1, e2, e3, e4, e5, e6]
      abel
  unfold gauss
  rw [expand _ _ _ _ _ _ (hc _ _ _ _ h) (hm _ _ _ _) (hc _ _ _ _ h') (hm _ _ _ _)
    (hm _ _ _ _).symm (hm _ _ _ _).symm, hd, hd, map_sub, map_mul, map_mul]

end Lie

end GaugeSystem

end LGT
