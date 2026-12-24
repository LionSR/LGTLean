/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterSharp
import LGTLean.Reduction.Digital.Hermitian

/-!
# Sharp constants of the nested commutators of the second-order Trotter error

`TrotterNested` bounds the second-order Trotter error of the fermionic Kogut–Susskind
Hamiltonian by `|t|³/(12N²)` times a weighted count of overlapping triples of local terms, each
triple weighted by `4 w_a w_b w_c`. This file replaces the weights of the triples containing
gauge–matter and mass terms by the constants of the appendix of arXiv:1804.02082
(lines 1157–1171), for bonds whose link variable is a unitary matrix of commuting operators:

* **Unitary bonds** (`LGT.GaugeSystem.UnitaryBond`): a gauge–matter term
  `t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x` with `x ≠ y` and `W` unitary with entries in a coefficient
  algebra (`IsCoefficientAlgebra`). Its norm is at most `|t| d_U`, with `d_U` the number of
  colour components. The commutator of two bonds meeting at a vertex is the current
  `t'' ψ†_y W† W' ψ_z - h.c.` of a unitary bond between their other end points, so its norm is at
  most `|t||t'| d_U` (line 1120). A current is `-i` times the term of a unitary bond, and the bounds
  on terms carry over to currents.
* **Three bonds** (line 1171). Of three bonds pairwise meeting with a common vertex, the nested
  commutator `[[h_l, h_{l'}], h_{l''}]` is the commutator of a current with a bond with different
  end points, of norm at most `λ_{GM}³ d_U`. Three bonds forming a triangle would give
  a different term; on a lattice with no triangles, such as a bipartite one, every pairwise
  meeting triple has a common vertex (`UnitaryBond.inter_nonempty_of_coloring`).
* **A mass and two bonds** (line 1163). Since `[N_v, ψ†_x W ψ_y] = (δ_{vx} - δ_{vy}) ψ†_x W ψ_y`,
  the commutator `[M_v, h_l]` is the current of the bond with coupling `μ_v (δ_{vx} - δ_{vy}) t`,
  and `[[M_v, h_l], h_{l'}]` has norm at most `M λ_{GM}² d_U`, or `2 M λ_{GM}² d_U` for `l = l'`.
* **Two masses and a bond** (line 1164): `‖[[M_v, h_l], M_w]‖ ≤ M² λ_{GM} d_U`.
* **An electric term, a bond and a mass**: `[[E_e, h_l], M_v] = [E_e, [h_l, M_v]]` since electric
  and mass terms commute, of norm at most `2 ε M λ_{GM} d_U`. The source omits this triple.
* The other triples keep `4 w_a w_b w_c` with `w = β, ε, λ_{GM} d_U` on the magnetic, electric
  and bond terms; with `η = λ_{GM} d_U` these are the constants of lines 1157–1162.

The assembled weights are `KogutSusskind.sharpNestedWeight`; the second-order error with these
weights, without the triples whose nested commutator vanishes, is in `TrotterVanishing`. The
first-order companion `KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond` has the
constants `κ = 2 M λ_{GM} d_U` and `ζ = λ_{GM}² d_U` of `TrotterSharp` (lines 1120, 1136 and 1143).
In both the only norm hypotheses are `‖E_e‖ ≤ ε`, `‖B_p‖ ≤ β`, `|μ_v| ≤ M` and `|t_l| ≤ λ_{GM}`.
For the group-element basis of a finite group (`Digital`) the link variables are unitary
matrices of diagonal operators (`Digital.linkDiagonalAlgebra`), a coefficient algebra, and
every gauge–matter term of the Kogut–Susskind Hamiltonian is a unitary bond
(`Digital.gaugeMatterTerm_eq_unitaryBondTerm`).

**Local fix (number of components, omitted triples):** the source's `d_U` is the number
`card n` of colour components at a vertex. The bounds on three bonds and on a mass and two bonds
assume that distinct bonds have distinct end points and that pairwise meeting bonds share a
vertex (`hsimple`, `htri`), both true on the hypercubic lattice of the source, on which the
bound of line 1171 is computed. The triples `[[H_E, H_{GM}], H_M]` and
`[[H_B, H_E], H_{GM}]`, which the source omits, are included. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `secondordertrott`
(lines 579–586) and Appendix `App:error` (lines 1099–1182).

## Main definitions

* `LGT.GaugeSystem.UnitaryBond` — a bond with a unitary matrix of coefficients;
  `LGT.GaugeSystem.unitaryBondTerm`, `LGT.GaugeSystem.unitaryBondCurrent` — its hopping term
  and current.
* `LGT.GaugeSystem.KogutSusskind.sharpNestedWeight` — the weights of the triples.
* `LGT.Digital.linkDiagonalAlgebra`, `LGT.Digital.linkBond` — the coefficient algebra of the
  group-element basis and its unitary bonds.

## Main results

* `LGT.GaugeSystem.exists_unitaryBondCurrent_eq_lie` — the commutator of two meeting bonds is the
  current of a bond.
* `LGT.GaugeSystem.norm_lie_unitaryBondTerm_le`,
  `LGT.GaugeSystem.norm_lie_lie_unitaryBondTerm_le` — `λ² d_U` and `λ³ d_U`.
* `LGT.GaugeSystem.lie_lie_unitaryBondTerm_eq_zero` — the vanishing of three bonds.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond` — the
  first-order error with the constants of lines 1120, 1136 and 1143.
* `LGT.GaugeSystem.KogutSusskind.norm_lie_lie_splitTerm_le_sharpNestedWeight` — the local bounds
  of lines 1157–1171.
* `LGT.Digital.isCoefficientAlgebra_linkDiagonalAlgebra`,
  `LGT.Digital.gaugeMatterTerm_eq_unitaryBondTerm` — the group-element basis supplies unitary
  bonds.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LGT

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GaugeSystem

/-! ### Commutators of dressed bonds -/

section Bonds

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {τ : ∀ v, AM v} [LinearOrder V] [Fintype V] {A : Subalgebra 𝕜 𝒜}

/-- **Dressed bonds with disjoint end points commute**, for coefficients in an algebra of
coefficients and fermions satisfying the canonical anticommutation relations, whether or not
the bonds share links: the one-body commutator `lie_dressedHop_dressedHop` vanishes. In
arXiv:1804.02082, lines 1104–1122, only bonds meeting at a vertex contribute. -/
theorem lie_dressedBond_dressedBond_eq_zero (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A) {W W' X X' : Matrix n n 𝒜}
    (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A) (hX : ∀ a b, X a b ∈ A)
    (hX' : ∀ a b, X' a b ∈ A) {x y a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (t t' s s' : 𝕜) :
    ⁅S.dressedBond τ t t' x W W' y, S.dressedBond τ s s' a X X' b⁆ = 0 := by
  rw [dressedBond, dressedBond, lie_smul_add_smul, lie_dressedHop_dressedHop hτ hc hA hW hX,
    lie_dressedHop_dressedHop hτ hc hA hW hX', lie_dressedHop_dressedHop hτ hc hA hW' hX,
    lie_dressedHop_dressedHop hτ hc hA hW' hX']
  simp [hxa, hxb, hya, hyb, hxa.symm, hxb.symm, hya.symm, hyb.symm]

omit [Fintype V] [LinearOrder V] in
/-- The elements of an algebra of coefficients commute with the fermion bilinears
`ψ†_{x a} ψ_{y b}`. -/
theorem IsCoefficientAlgebra.commute_dressedHop [Fintype V] [LinearOrder V]
    (hA : S.IsCoefficientAlgebra τ A) {w : 𝒜} (hw : w ∈ A) {W : Matrix n n 𝒜}
    (hW : ∀ a b, W a b ∈ A) (x y : V) : Commute w (S.dressedHop τ x W y) := by
  rw [S.dressedHop_eq_sum τ fun a b ↦ hA.commute_jwCreation _ (hW a b) x a]
  exact Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦
    (hA.commute w hw _ (hW a b)).mul_right
      ((hA.commute_jwCreation w hw x a).mul_right (hA.commute_jwAnnihilation w hw y b))

/-- **The number operator of a vertex is the free tunnelling term from the vertex to itself**,
`N_v = Σ_a ψ†_{v a} ψ_{v a}`: the strings cancel. -/
theorem matterEmb_number_eq_dressedHop (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (v : V) :
    S.matterEmb v (S.matter v).number = S.dressedHop τ v 1 v := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  simp only [dressedHop, Matrix.one_mulVec, dotProduct, jwCreation, jwAnnihilation, creation,
    annihilation, Function.comp_apply, S.jw_same τ hτ2, Matter.number, map_sum]

/-- **The number operator of a vertex and a dressed bond**:
`[N_v, t A + t' A'] = (δ_{vx} - δ_{vy}) (t A - t' A')` for the bond from `x` to `y` with
coefficients in an algebra of coefficients. arXiv:1804.02082, lines 1125–1133. -/
theorem lie_matterEmb_number_dressedBond (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A) {W W' : Matrix n n 𝒜}
    (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A) (v x y : V) (t t' : 𝕜) :
    ⁅S.matterEmb v (S.matter v).number, S.dressedBond τ t t' x W W' y⁆ =
      ((if v = x then 1 else 0) - (if v = y then 1 else 0) : 𝕜) •
        S.dressedBond τ t (-t') x W W' y := by
  have hN : ∀ {M : Matrix n n 𝒜}, (∀ a b, M a b ∈ A) →
      ∀ a b, Commute (S.matterEmb v (S.matter v).number) (M a b) := fun hM a b ↦ by
    rw [matterEmb_number_eq_dressedHop hτ]
    exact (hA.commute_dressedHop (hM a b) (fun _ _ ↦ by
      rw [Matrix.one_apply]; split_ifs <;> simp) v v).symm
  rw [dressedBond, dressedBond, lie_add, lie_smul, lie_smul,
    S.lie_number_dressedHop τ hτ hc v x y (hN hW), S.lie_number_dressedHop τ hτ hc v y x (hN hW')]
  rcases eq_or_ne v x with rfl | hx <;> rcases eq_or_ne v y with rfl | hy <;> simp [*]

end Bonds

/-! ### Unitary bonds in a C*-algebra -/

section UnitaryBond

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
  {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v} [LinearOrder V]
  {A : StarSubalgebra ℂ 𝒜}

/-- **A unitary bond**: the data of a gauge–matter term `t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x` with
`x ≠ y` and a unitary matrix `W` of coefficients in a star algebra, the form of the bonds
`λ_{GM} (ψ†_x U ψ_y + h.c.)` of arXiv:1804.02082, lines 395–401 and 1104–1106. -/
structure UnitaryBond (V n : Type*) [Fintype n] [DecidableEq n] (A : StarSubalgebra ℂ 𝒜) where
  /-- The vertex where the hop starts. -/
  src : V
  /-- The vertex where the hop ends. -/
  dst : V
  /-- The coupling `t` of the hop. -/
  coupling : ℂ
  /-- The matrix `W` of the hop. -/
  mat : Matrix n n 𝒜
  /-- The two end points differ. -/
  src_ne_dst : src ≠ dst
  /-- The entries of `W` lie in the coefficient algebra. -/
  mat_mem : ∀ a b, mat a b ∈ A
  /-- `W† W = 1`. -/
  conjTranspose_mul_self : matᴴ * mat = 1
  /-- `W W† = 1`. -/
  mul_conjTranspose_self : mat * matᴴ = 1

namespace UnitaryBond

variable (b : UnitaryBond V n A)

/-- The end points of a unitary bond. -/
def verts : Finset V :=
  {b.src, b.dst}

/-- The same bond read from the other end: `t̄ ψ†_y W† ψ_x + t ψ†_x W ψ_y`. -/
def reverse : UnitaryBond V n A where
  src := b.dst
  dst := b.src
  coupling := star b.coupling
  mat := b.matᴴ
  src_ne_dst := b.src_ne_dst.symm
  mat_mem a c := star_mem (b.mat_mem c a)
  conjTranspose_mul_self := by
    rw [conjTranspose_conjTranspose]; exact b.mul_conjTranspose_self
  mul_conjTranspose_self := by
    rw [conjTranspose_conjTranspose]; exact b.conjTranspose_mul_self

/-- The bond read from the end point `v`, if it is one. -/
def orient (v : V) : UnitaryBond V n A :=
  if b.src = v then b else b.reverse

/-- Reversing a bond keeps its end points. -/
theorem verts_reverse : b.reverse.verts = b.verts :=
  Finset.pair_comm _ _

/-- The bond with the coupling multiplied by `i`; its term is `i` times the current of the bond. -/
def rotate : UnitaryBond V n A :=
  { b with coupling := Complex.I * b.coupling }

/-- Orienting a bond keeps its end points. -/
theorem verts_orient (v : V) : (b.orient v).verts = b.verts := by
  unfold orient; split_ifs
  · rfl
  · exact b.verts_reverse

/-- A bond oriented at one of its end points starts there. -/
theorem orient_src {v : V} (hv : v ∈ b.verts) : (b.orient v).src = v := by
  unfold orient; split_ifs with h
  · exact h
  · simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hv
    exact (hv.resolve_left (Ne.symm h)).symm

/-- Orienting a bond keeps the modulus of its coupling. -/
theorem norm_coupling_orient (v : V) : ‖(b.orient v).coupling‖ = ‖b.coupling‖ := by
  unfold orient; split_ifs
  · rfl
  · exact norm_star _

omit [LinearOrder V] in
/-- The entries of `W†` lie in the coefficient algebra. -/
theorem conjTranspose_mem (a c : n) : b.matᴴ a c ∈ A :=
  star_mem (b.mat_mem c a)

/-- The start of a bond is an end point. -/
theorem mem_verts_src : b.src ∈ b.verts := Finset.mem_insert_self _ _

/-- The end of a bond is an end point. -/
theorem mem_verts_dst : b.dst ∈ b.verts := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The end points of a bond starting at `v`. -/
theorem verts_eq_of_src_eq {v : V} (hv : b.src = v) : b.verts = {v, b.dst} := by
  rw [verts, hv]

/-- Two bonds meeting in one end point, read from it. -/
theorem exists_orient {b' : UnitaryBond V n A} (hd : ¬Disjoint b.verts b'.verts)
    (hne : b.verts ≠ b'.verts) : ∃ v, (b.orient v).src = v ∧ (b'.orient v).src = v ∧
      (b.orient v).dst ≠ (b'.orient v).dst := by
  obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hd
  refine ⟨v, b.orient_src hv, b'.orient_src hv', fun h ↦ hne ?_⟩
  rw [← b.verts_orient v, ← b'.verts_orient v, verts_eq_of_src_eq _ (b.orient_src hv),
    verts_eq_of_src_eq _ (b'.orient_src hv'), h]

/-- Two different vertices of a bond are its two end points, in some order. -/
theorem eq_or_eq_of_mem_verts {u w : V} (hu : u ∈ b.verts) (hw : w ∈ b.verts) (huw : u ≠ w) :
    (u = b.src ∧ w = b.dst) ∨ (u = b.dst ∧ w = b.src) := by
  simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

/-- **Three bonds of a bipartite graph that meet pairwise share a vertex**: if every bond joins
vertices of different colours `col : V → ZMod 2`, the bonds have no triangle. This is the
geometric input of the constant `λ_{GM}³ d_U` of `[[H_{GM}, H_{GM}], H_{GM}]` in
arXiv:1804.02082, line 1171, where the third bond meets the path of the first two at one end. -/
theorem inter_nonempty_of_coloring {ι : Type*} (col : V → ZMod 2) {bond : ι → UnitaryBond V n A}
    (hcol : ∀ l, col (bond l).src ≠ col (bond l).dst) (l l' l'' : ι)
    (h₁ : ¬Disjoint (bond l).verts (bond l').verts)
    (h₂ : ¬Disjoint (bond l).verts (bond l'').verts)
    (h₃ : ¬Disjoint (bond l').verts (bond l'').verts) :
    ((bond l).verts ∩ (bond l').verts ∩ (bond l'').verts).Nonempty := by
  obtain ⟨u, hu, hu'⟩ := Finset.not_disjoint_iff.mp h₁
  obtain ⟨v, hv, hv''⟩ := Finset.not_disjoint_iff.mp h₂
  obtain ⟨w, hw', hw''⟩ := Finset.not_disjoint_iff.mp h₃
  by_cases huv : u = v
  · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hu, hu'⟩, huv ▸ hv''⟩⟩
  by_cases huw : u = w
  · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hu, hu'⟩, huw ▸ hw''⟩⟩
  by_cases hvw : v = w
  · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hv, hvw ▸ hw'⟩, hv''⟩⟩
  have key : ∀ (c : UnitaryBond V n A) {x y : V}, (col c.src ≠ col c.dst) → x ∈ c.verts →
      y ∈ c.verts → x ≠ y → col x ≠ col y := fun c _ _ hb hx hy hxy ↦ by
    rcases c.eq_or_eq_of_mem_verts hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb
    · exact Ne.symm hb
  have e₁ := key _ (hcol l) hu hv huv
  have e₂ := key _ (hcol l') hu' hw' huw
  have e₃ := key _ (hcol l'') hv'' hw'' hvw
  exfalso
  revert e₁ e₂ e₃
  generalize col u = a
  generalize col v = b
  generalize col w = c
  revert a b c
  decide

end UnitaryBond

variable [Fintype V] [CStarRing 𝒜]

omit [StarModule ℂ 𝒜] in
/-- **The difference of the number operators of two vertices has norm at most `d_U`**:
`‖ψ†_x · ψ_x - ψ†_y · ψ_y‖ ≤ d_U` for `x ≠ y`, fermions with `ψ_x† = ψ†_x` satisfying the
canonical anticommutation relations in a C*-algebra. -/
theorem norm_dressedHop_one_sub_dressedHop_one_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a) {x y : V}
    (hxy : x ≠ y) :
    ‖S.dressedHop τ x 1 x - S.dressedHop τ y 1 y‖ ≤ Fintype.card n := by
  have e : ∀ z, S.dressedHop τ z 1 z =
      ∑ a, star (S.jwAnnihilation τ z a) * S.jwAnnihilation τ z a := fun z ↦ by
    simp only [dressedHop, Matrix.one_mulVec, dotProduct, hstar]
  rw [e, e, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ (norm_star_mul_le_one_of_anticomm
    (eq_zero_of_add_self_eq_zero (S.jwAnnihilation_anticomm hτ hc x x a a))
    (eq_zero_of_add_self_eq_zero (S.jwAnnihilation_anticomm hτ hc y y a a)) ?_ ?_
    (S.jwAnnihilation_anticomm hτ hc x y a a) ?_).2).trans_eq (by simp))
  · simp [hstar, S.jwAnnihilation_jwCreation hτ hc]
  · simp [hstar, S.jwAnnihilation_jwCreation hτ hc]
  · simp [hstar, S.jwAnnihilation_jwCreation hτ hc, hxy]

variable (S τ) in
/-- **The Hermitian term of a unitary bond**, `t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x`. -/
def unitaryBondTerm (b : UnitaryBond V n A) : 𝒜 :=
  S.dressedBond τ b.coupling (star b.coupling) b.src b.mat b.matᴴ b.dst

variable (S τ) in
/-- **The current of a unitary bond**, `t ψ†_x W ψ_y - t̄ ψ†_y W† ψ_x`: the commutator of the
number operator at `x` with the bond (`lie_matterEmb_number_dressedBond`). -/
def unitaryBondCurrent (b : UnitaryBond V n A) : 𝒜 :=
  S.dressedBond τ b.coupling (-star b.coupling) b.src b.mat b.matᴴ b.dst

omit [CStarRing 𝒜] in
/-- Reading a bond from the other end does not change its term. -/
theorem unitaryBondTerm_reverse (b : UnitaryBond V n A) :
    S.unitaryBondTerm τ b.reverse = S.unitaryBondTerm τ b := by
  simp only [unitaryBondTerm, UnitaryBond.reverse, star_star, conjTranspose_conjTranspose]
  exact dressedBond_comm (S := S) (τ := τ) _ _ _ _ _ _

omit [CStarRing 𝒜] in
/-- Orienting a bond does not change its term. -/
theorem unitaryBondTerm_orient (b : UnitaryBond V n A) (v : V) :
    S.unitaryBondTerm τ (b.orient v) = S.unitaryBondTerm τ b := by
  unfold UnitaryBond.orient; split_ifs
  · rfl
  · exact unitaryBondTerm_reverse b

omit [CStarRing 𝒜] in
/-- The current of a bond is `-i` times the term of the bond with coupling `i t`. -/
theorem unitaryBondCurrent_eq_smul (b : UnitaryBond V n A) :
    S.unitaryBondCurrent τ b = -Complex.I • S.unitaryBondTerm τ b.rotate := by
  simp only [unitaryBondCurrent, unitaryBondTerm, dressedBond, UnitaryBond.rotate, smul_add,
    smul_smul, star_mul', Complex.star_def, Complex.conj_I, neg_mul, mul_neg, neg_neg,
    ← mul_assoc, Complex.I_mul_I, one_mul]

variable (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
  (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
  (hA : S.IsCoefficientAlgebra τ A.toSubalgebra)
include hτ hc hstar hA

omit hτ hc [CStarRing 𝒜] in
/-- The term of a unitary bond is self-adjoint. -/
theorem isSelfAdjoint_unitaryBondTerm (b : UnitaryBond V n A) :
    IsSelfAdjoint (S.unitaryBondTerm τ b) := by
  rw [IsSelfAdjoint, unitaryBondTerm, dressedBond, star_add, star_smul, star_smul,
    star_dressedHop hstar hA b.mat_mem, star_dressedHop hstar hA b.conjTranspose_mem, star_star,
    conjTranspose_conjTranspose, add_comm]

/-- `‖t ψ†_x W ψ_y + h.c.‖ ≤ |t| d_U` (arXiv:1804.02082, line 1122). -/
theorem norm_unitaryBondTerm_le (b : UnitaryBond V n A) :
    ‖S.unitaryBondTerm τ b‖ ≤ ‖b.coupling‖ * Fintype.card n :=
  norm_dressedBond_le hτ hc hstar hA b.mat_mem b.conjTranspose_mul_self b.src_ne_dst _

/-- `‖t ψ†_x W ψ_y - h.c.‖ ≤ |t| d_U` (arXiv:1804.02082, line 1136). -/
theorem norm_unitaryBondCurrent_le (b : UnitaryBond V n A) :
    ‖S.unitaryBondCurrent τ b‖ ≤ ‖b.coupling‖ * Fintype.card n := by
  simpa [unitaryBondCurrent_eq_smul, norm_smul, UnitaryBond.rotate] using
    norm_unitaryBondTerm_le hτ hc hstar hA b.rotate

omit hstar [CStarRing 𝒜] in
/-- A dressed bond commutes with a unitary bond with which it shares no end point. -/
theorem lie_dressedBond_unitaryBondTerm_eq_zero {b : UnitaryBond V n A} {t t' : ℂ} {x y : V}
    {W W' : Matrix n n 𝒜} (hW : ∀ a c, W a c ∈ A) (hW' : ∀ a c, W' a c ∈ A)
    (hd : Disjoint {x, y} b.verts) :
    ⁅S.dressedBond τ t t' x W W' y, S.unitaryBondTerm τ b⁆ = 0 := by
  simp only [UnitaryBond.verts, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  exact lie_dressedBond_dressedBond_eq_zero hτ hc hA hW hW' b.mat_mem b.conjTranspose_mem
    hd.1.1 hd.1.2 hd.2.1 hd.2.2 _ _ _ _

omit hstar [CStarRing 𝒜] in
/-- **The commutator of two unitary bonds meeting at one vertex is the current of a unitary bond**
between their other end points: for `t ψ†_v W ψ_y + h.c.` and `s ψ†_v X ψ_z + h.c.` it is
`t̄ s ψ†_y W† X ψ_z - h.c.`. arXiv:1804.02082, lines 1104–1118; the bonds `H_{GM,i}` and `H_{GM,j}`
meeting at `x` give `ψ†_n(x + k_i) U† U ψ_n(x + k_j) - h.c.`. -/
theorem exists_unitaryBondCurrent_eq_lie {b b' : UnitaryBond V n A}
    (hd : ¬Disjoint b.verts b'.verts) (hne : b.verts ≠ b'.verts) :
    ∃ e : UnitaryBond V n A, ⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆ =
        S.unitaryBondCurrent τ e ∧ ‖e.coupling‖ = ‖b.coupling‖ * ‖b'.coupling‖ ∧
      e.verts = b.verts \ b'.verts ∪ b'.verts \ b.verts := by
  obtain ⟨v, hv, hv', hyz⟩ := b.exists_orient hd hne
  rw [← unitaryBondTerm_orient b v, ← unitaryBondTerm_orient b' v, ← b.norm_coupling_orient v,
    ← b'.norm_coupling_orient v, ← b.verts_orient v, ← b'.verts_orient v,
    UnitaryBond.verts_eq_of_src_eq _ hv, UnitaryBond.verts_eq_of_src_eq _ hv']
  set c := b.orient v
  set c' := b'.orient v
  have h₁ : v ≠ c.dst := hv ▸ c.src_ne_dst
  have h₂ : v ≠ c'.dst := hv' ▸ c'.src_ne_dst
  have hM : (c.matᴴ * c'.mat)ᴴ = c'.matᴴ * c.mat := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨⟨c.dst, c'.dst, star c.coupling * c'.coupling, c.matᴴ * c'.mat, hyz,
    mul_apply_mem (A := A.toSubalgebra) c.conjTranspose_mem c'.mat_mem, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hM, Matrix.mul_assoc, ← Matrix.mul_assoc c.mat, c.mul_conjTranspose_self, Matrix.one_mul,
      c'.conjTranspose_mul_self]
  · rw [hM, Matrix.mul_assoc, ← Matrix.mul_assoc c'.mat, c'.mul_conjTranspose_self, Matrix.one_mul,
      c.conjTranspose_mul_self]
  · rw [unitaryBondTerm, unitaryBondTerm, hv, hv', lie_dressedBond_dressedBond hτ hc hA c.mat_mem
      c.conjTranspose_mem c'.mat_mem c'.conjTranspose_mem h₁ h₂ hyz]
    simp only [unitaryBondCurrent, hM, star_mul', star_star]
  · rw [norm_mul, norm_star]
  · ext u
    simp only [UnitaryBond.verts, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    grind

/-- **The commutator of two unitary bonds with different end points** has norm at most
`|t| |t'| d_U`: they commute unless they meet, and the commutator of two bonds meeting at one vertex
is the current of a unitary bond (`exists_unitaryBondCurrent_eq_lie`). The constant `λ_{GM}² d_U`
for each pair of meeting bonds of arXiv:1804.02082, lines 1104–1122, against the `2 λ_{GM}² d_U²` of
the bound `2 ‖h‖ ‖h'‖`. -/
theorem norm_lie_unitaryBondTerm_le {b b' : UnitaryBond V n A} (hne : b.verts ≠ b'.verts) :
    ‖⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆‖ ≤
      ‖b.coupling‖ * ‖b'.coupling‖ * Fintype.card n := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [unitaryBondTerm, lie_dressedBond_unitaryBondTerm_eq_zero hτ hc hA b.mat_mem
      b.conjTranspose_mem hd, norm_zero]
    positivity
  · obtain ⟨e, he, hce, -⟩ := exists_unitaryBondCurrent_eq_lie hτ hc hA hd hne
    rw [he, ← hce]
    exact norm_unitaryBondCurrent_le hτ hc hstar hA e

/-- **The commutator of the current of a bond with the term of a bond with different end points**
has norm at most `|t| |t'| d_U`: up to a phase the current is the term of a bond with the same end
points. The commutator of the mass term with a bond is a current
(`lie_matterEmb_number_dressedBond`), and this is the constant of `[[H_M, H_{GM}], H_{GM}]` for each
pair of meeting bonds, arXiv:1804.02082, line 1163. -/
theorem norm_lie_unitaryBondCurrent_le {b b' : UnitaryBond V n A} (hne : b.verts ≠ b'.verts) :
    ‖⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b'⁆‖ ≤
      ‖b.coupling‖ * ‖b'.coupling‖ * Fintype.card n := by
  simpa [unitaryBondCurrent_eq_smul, norm_smul, UnitaryBond.rotate] using
    norm_lie_unitaryBondTerm_le hτ hc hstar hA (b := b.rotate) (b' := b') hne

/-- **The commutator of the current of a bond with its term**: `[t A - h.c., t A + h.c.] =
2|t|² (N_x - N_y)`, of norm at most `2 |t|² d_U`. -/
theorem norm_lie_unitaryBondCurrent_self_le (b : UnitaryBond V n A) :
    ‖⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b⁆‖ ≤
      2 * ‖b.coupling‖ ^ 2 * Fintype.card n := by
  have e : ⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b⁆ =
      (2 * b.coupling * star b.coupling) •
        (S.dressedHop τ b.src 1 b.src - S.dressedHop τ b.dst 1 b.dst) := by
    have h := lie_dressedHop_dressedHop hτ hc hA b.mat_mem b.conjTranspose_mem b.src b.dst b.dst
      b.src
    simp only [ite_true, b.mul_conjTranspose_self, b.conjTranspose_mul_self] at h
    rw [unitaryBondCurrent, unitaryBondTerm, dressedBond, dressedBond, lie_smul_add_smul, lie_self,
      lie_self, ← lie_skew (S.dressedHop τ b.dst b.matᴴ b.src), h]
    module
  rw [e, norm_smul, norm_mul, norm_mul, norm_star, Complex.norm_two, mul_assoc 2, ← sq]
  exact mul_le_mul_of_nonneg_left
    (norm_dressedHop_one_sub_dressedHop_one_le hτ hc hstar b.src_ne_dst) (by positivity)

omit hstar [CStarRing 𝒜] in
/-- **The nested commutator of three unitary bonds vanishes away from the far end points**: if
`b` and `b'` have different end points and `b''` has no end point in `b \ b'` or in `b' \ b`,
then `[[h_b, h_{b'}], h_{b''}] = 0`. For bonds meeting at `u` with other end points `x` and `y`,
`[h_b, h_{b'}]` is the current of a bond between `x` and `y` and does not act at `u`; a third bond
at `u` with no end point in `{x, y}` commutes with it. These are the triples absent from the
count of `[[H_{GM,i}, H_{GM,j}], H_{GM,l}]` in arXiv:1804.02082, lines 1171–1180. -/
theorem lie_lie_unitaryBondTerm_eq_zero {b b' b'' : UnitaryBond V n A} (hne : b.verts ≠ b'.verts)
    (hx : Disjoint b''.verts (b.verts \ b'.verts)) (hy : Disjoint b''.verts (b'.verts \ b.verts)) :
    ⁅⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆, S.unitaryBondTerm τ b''⁆ = 0 := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [unitaryBondTerm, lie_dressedBond_unitaryBondTerm_eq_zero hτ hc hA b.mat_mem
      b.conjTranspose_mem hd, zero_lie]
  · obtain ⟨e, he, -, hve⟩ := exists_unitaryBondCurrent_eq_lie hτ hc hA hd hne
    rw [he]
    refine lie_dressedBond_unitaryBondTerm_eq_zero hτ hc hA e.mat_mem e.conjTranspose_mem ?_
    change Disjoint e.verts _
    rw [hve, Finset.disjoint_union_left]
    exact ⟨hx.symm, hy.symm⟩

/-- **The nested commutator of three unitary bonds has norm at most `|t| |t'| |t''| d_U`**, if
the first two have different end points and no three of them form a triangle (three bonds
meeting pairwise share a vertex, as on a bipartite lattice). The commutator of the first two is
the current of a bond between their free end points, and the third bond does not join these; the
bound for a current and a bond applies. This is the constant `λ_{GM}³ d_U` of each triple in
arXiv:1804.02082, line 1171, against the `4 λ³ d_U³` of the bound `4 ‖h‖ ‖h'‖ ‖h''‖`. -/
theorem norm_lie_lie_unitaryBondTerm_le {b b' b'' : UnitaryBond V n A}
    (hne : b.verts ≠ b'.verts)
    (h3 : ¬Disjoint b.verts b'.verts → ¬Disjoint b.verts b''.verts →
      ¬Disjoint b'.verts b''.verts → (b.verts ∩ b'.verts ∩ b''.verts).Nonempty) :
    ‖⁅⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆, S.unitaryBondTerm τ b''⁆‖ ≤
      ‖b.coupling‖ * ‖b'.coupling‖ * ‖b''.coupling‖ * Fintype.card n := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [unitaryBondTerm, lie_dressedBond_unitaryBondTerm_eq_zero hτ hc hA b.mat_mem
      b.conjTranspose_mem hd, zero_lie, norm_zero]
    positivity
  obtain ⟨e, he, hce, hve⟩ := exists_unitaryBondCurrent_eq_lie hτ hc hA hd hne
  rw [he, ← hce]
  refine norm_lie_unitaryBondCurrent_le hτ hc hstar hA fun h ↦ ?_
  -- the third bond joins the free end points: the three bonds form a triangle
  obtain ⟨u, hu⟩ := Finset.not_disjoint_iff.mp hd
  have hcard (c : UnitaryBond V n A) : c.verts.card = 2 := Finset.card_pair c.src_ne_dst
  have hx : (b.verts \ b'.verts).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h' ↦ hne (Finset.eq_of_subset_of_card_le h' (by rw [hcard, hcard]))
  have hy : (b'.verts \ b.verts).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h' ↦ hne (Finset.eq_of_subset_of_card_le h' (by rw [hcard, hcard])).symm
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  rw [h] at hve
  obtain ⟨w, hw⟩ := h3 hd (Finset.not_disjoint_iff.mpr ⟨x, (Finset.mem_sdiff.mp hx).1,
    hve ▸ Finset.mem_union_left _ hx⟩) (Finset.not_disjoint_iff.mpr ⟨y, (Finset.mem_sdiff.mp hy).1,
    hve ▸ Finset.mem_union_right _ hy⟩)
  rw [hve] at hw
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hw
  tauto

end UnitaryBond

/-! ### The Kogut–Susskind Hamiltonian with unitary bonds -/

namespace KogutSusskind

/-- **The weights of the sharp nested commutators** of arXiv:1804.02082, lines 1157–1171, on the
local terms `P ⊕ E ⊕ V ⊕ L` (plaquettes, links, vertices, bonds) of the splitting, for
couplings at most `λ_{GM}`, masses at most `M` and `d_U` components:
* `[[E_e, h_l], M_v]`: `2 ε M λ_{GM} d_U`;
* `[[M_v, h_l], M_w]`: `M² λ_{GM} d_U` (line 1164);
* `[[M_v, h_l], h_{l'}]`: `M λ_{GM}² d_U`, and `2 M λ_{GM}² d_U` for `l = l'` (line 1163);
* `[[h_l, h_{l'}], h_{l''}]`: `λ_{GM}³ d_U` (line 1171);
* any other triple: `4 w_a w_b w_c`, with `w` equal to `β`, `ε` and `λ_{GM} d_U` on the
  magnetic, electric and bond terms (lines 1157–1162). -/
def sharpNestedWeight {P E V L : Type*} [DecidableEq L] (β ε M lam d : ℝ) :
    P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → ℝ
  | .inr (.inl _), .inr (.inr (.inr _)), .inr (.inr (.inl _)) => 2 * ε * M * lam * d
  | .inr (.inr (.inl _)), .inr (.inr (.inr _)), .inr (.inr (.inl _)) => M ^ 2 * lam * d
  | .inr (.inr (.inl _)), .inr (.inr (.inr l)), .inr (.inr (.inr l')) =>
      (if l = l' then 2 else 1) * M * lam ^ 2 * d
  | .inr (.inr (.inr _)), .inr (.inr (.inr _)), .inr (.inr (.inr _)) => lam ^ 3 * d
  | a, b, c =>
      let w : P ⊕ E ⊕ V ⊕ L → ℝ :=
        Sum.elim (fun _ ↦ β) (Sum.elim (fun _ ↦ ε) (Sum.elim (fun _ ↦ 0) fun _ ↦ lam * d))
      4 * w a * w b * w c

section UnitaryBonds

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  {L : Type*} {grp : H → L} [DecidableEq L] {A : StarSubalgebra ℂ (Matrix m m ℂ)}

omit [Fintype V] in
/-- The coefficient `μ_v (δ_{vx} - δ_{vy})` of the commutator of a mass term with a bond has norm at
most `M` for `|μ_v| ≤ M`. -/
theorem norm_mul_ite_sub_ite_le {μ : V → ℂ} {M : ℝ} (hμ : ∀ v, ‖μ v‖ ≤ M)
    (b : UnitaryBond V n A) (v : V) :
    ‖μ v * ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0) : ℂ)‖ ≤ M := by
  have h := b.src_ne_dst
  have h₀ := (norm_nonneg _).trans (hμ v)
  split_ifs <;> simp_all

variable (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
  (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
  (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {μ : V → ℂ}
  (hmass : ∀ v, K.mass v = μ v • (S.matter v).number)

section Mass

include hτ hc hA hmass

/-- **The mass term of a vertex and a unitary bond**: for `M_v = μ_v N_v`,
`[M_v, h_l] = μ_v (δ_{vx} - δ_{vy}) (t ψ†_x W ψ_y - h.c.)`. arXiv:1804.02082,
lines 1125–1133. -/
theorem lie_mass_unitaryBondTerm (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (K.mass v), S.unitaryBondTerm τ b⁆ =
      (μ v * ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0))) •
        S.unitaryBondCurrent τ b := by
  rw [hmass, map_smul, smul_lie, unitaryBondTerm,
    lie_matterEmb_number_dressedBond hτ hc hA b.mat_mem b.conjTranspose_mem, smul_smul]
  rfl

/-- **The mass term of a vertex and the current of a unitary bond**: for `M_v = μ_v N_v`,
`[M_v, t A - h.c.] = μ_v (δ_{vx} - δ_{vy}) (t A + h.c.)`. -/
theorem lie_mass_unitaryBondCurrent (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (K.mass v), S.unitaryBondCurrent τ b⁆ =
      (μ v * ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0))) •
        S.unitaryBondTerm τ b := by
  rw [hmass, map_smul, smul_lie, unitaryBondCurrent,
    lie_matterEmb_number_dressedBond hτ hc hA b.mat_mem b.conjTranspose_mem, smul_smul, neg_neg]
  rfl

end Mass

variable [Fintype H] (bond : L → UnitaryBond V n A)
  (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
  (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l')
include hτ hc hstar hA hbond

/-- If the bonds are unitary bonds with `|t_l| ≤ λ_{GM}`, every bond term has norm at most
`λ_{GM} d_U` (arXiv:1804.02082, line 1122). -/
theorem norm_bondTerm_le {lam : ℝ} (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (l : L) :
    ‖K.bondTerm τ grp l‖ ≤ lam * Fintype.card n := by
  rw [hbond]
  exact (norm_unitaryBondTerm_le hτ hc hstar hA _).trans (by gcongr; exact hlam l)

omit hτ hc in
/-- The gauge–matter parts of a splitting whose bonds are unitary bonds are Hermitian. -/
theorem isHermitian_gaugeMatter [Fintype L] {q : ℕ} (cls : L → Fin q) (i : Fin q) :
    (K.gaugeMatter τ grp cls i).IsHermitian :=
  isSelfAdjoint_sum _ fun l _ ↦ hbond l ▸ isSelfAdjoint_unitaryBondTerm hstar hA (bond l)

include hmass in
/-- **The local constant `κ` of the first-order bound**: if the bonds are unitary bonds with
`|t_l| ≤ λ_{GM}` and `|μ_v| ≤ M`, then
`‖Σ_{h ∈ l} (μ_{x_h} - μ_{y_h}) t_h ψ†_{x_h} W_h ψ_{y_h}‖ = ‖[H_M, h_l]‖ ≤ 2 M λ_{GM} d_U`, the
constant of arXiv:1804.02082, line 1136. -/
theorem norm_weightedBondTerm_hopShift_le {M lam : ℝ} (hμ : ∀ v, ‖μ v‖ ≤ M)
    (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (l : L) :
    ‖K.weightedBondTerm τ grp (K.hopShift μ) l‖ ≤ 2 * M * lam * Fintype.card n := by
  set b := bond l with hb
  have e : K.weightedBondTerm τ grp (K.hopShift μ) l =
      (μ b.src - μ b.dst) • S.unitaryBondCurrent τ b := by
    rw [← mul_one (K.hopShift μ), ← lie_mass_weightedBondTerm hτ hc hmass, weightedBondTerm_one,
      hbond, sum_lie]
    simp only [lie_mass_unitaryBondTerm hτ hc hA hmass, ← Finset.sum_smul, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hb]
  have h₁ : ‖μ b.src - μ b.dst‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith [hμ b.src, hμ b.dst])
  have h₂ := (norm_unitaryBondCurrent_le hτ hc hstar hA b).trans
    (mul_le_mul_of_nonneg_right (hlam l) (Nat.cast_nonneg _))
  rw [e, norm_smul, mul_assoc (2 * M)]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)

include hsimple

/-- **The local constant `ζ` of the first-order bound**: if the bonds are unitary bonds with
couplings at most `λ_{GM}` and pairwise different end points, then
`‖[h_l, h_{l'}]‖ ≤ λ_{GM}² d_U`, the constant of arXiv:1804.02082, line 1120. -/
theorem norm_lie_bondTerm_bondTerm_le {lam : ℝ} (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam)
    (l l' : L) :
    ‖⁅K.bondTerm τ grp l, K.bondTerm τ grp l'⁆‖ ≤ lam ^ 2 * Fintype.card n := by
  have hlam0 : 0 ≤ lam := (norm_nonneg _).trans (hlam l)
  rcases eq_or_ne l l' with rfl | h
  · rw [lie_self, norm_zero]
    positivity
  rw [hbond, hbond, sq]
  exact (norm_lie_unitaryBondTerm_le hτ hc hstar hA fun h' ↦ h (hsimple l l' h')).trans
    (by gcongr <;> apply hlam)

variable [Fintype L] [Fintype E] [Fintype P] [DecidableEq E] {q : ℕ} (cls : L → Fin q)
include hmass

/-- **The first-order Trotter error of the fermionic Kogut–Susskind Hamiltonian with unitary
bonds**: `norm_exp_sub_trotter_fermionic_le_sharp` with the local constants
`η = λ_{GM} d_U`, `κ = 2 M λ_{GM} d_U` and `ζ = λ_{GM}² d_U`, for bonds that are
unitary bonds with couplings at most `λ_{GM}` and pairwise different end points, and masses
`μ_v N_v` with `|μ_v| ≤ M`: the constants of arXiv:1804.02082, lines 1120, 1136 and 1143, with no
norm hypothesis beyond `‖E_e‖ ≤ ε`, `‖B_p‖ ≤ β`, `|μ_v| ≤ M` and `|t_l| ≤ λ_{GM}`. -/
theorem norm_exp_sub_trotter_fermionic_le_unitaryBond (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian)
    {β ε M lam : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        ProductFormula.lieEvolution (K.splitting τ grp cls) (List.finRange _).reverse t N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) +
          2 * (lam * Fintype.card n) * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) +
          2 * M * lam * Fintype.card n * Fintype.card L +
          lam ^ 2 * Fintype.card n * ∑ l, ((Finset.univ.filter fun l' ↦ cls l < cls l' ∧
            K.BondsMeet grp l l').card : ℝ)) :=
  norm_exp_sub_trotter_fermionic_le_sharp cls hτ hc hmass hU
    (ProductFormula.forall_splitting.2
      ⟨hHB, hHE, hHM, isHermitian_gaugeMatter hstar hA bond hbond cls⟩) hE hB
    (norm_bondTerm_le hτ hc hstar hA bond hbond hlam)
    (norm_weightedBondTerm_hopShift_le hτ hc hstar hA hmass bond hbond hμ hlam)
    (fun l l' _ ↦ norm_lie_bondTerm_bondTerm_le hτ hc hstar hA bond hbond hsimple hlam l l') t hN

omit [Fintype L] [Fintype E] [Fintype P] in
/-- **The sharp local nested commutators of the fermionic Kogut–Susskind Hamiltonian**: for
unitary bonds with couplings at most `λ_{GM}`, pairwise different end points and no triangles,
masses `μ_v N_v` with `|μ_v| ≤ M`, `‖E_e‖ ≤ ε` and `‖B_p‖ ≤ β`, every triple of the
second-order formula satisfies `‖[[f_a, f_b], f_c]‖ ≤ sharpNestedWeight β ε M λ_{GM} d_U a b c`:
the constants of arXiv:1804.02082, lines 1157–1171. -/
theorem norm_lie_lie_splitTerm_le_sharpNestedWeight
    (htri : ∀ l l' l'', ¬Disjoint (bond l).verts (bond l').verts →
      ¬Disjoint (bond l).verts (bond l'').verts → ¬Disjoint (bond l').verts (bond l'').verts →
        ((bond l).verts ∩ (bond l').verts ∩ (bond l'').verts).Nonempty) {β ε M lam : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (a b c : P ⊕ E ⊕ V ⊕ L)
    (hab : splitGroup cls a < splitGroup cls b) (hac : splitGroup cls a ≤ splitGroup cls c)
    (hr : K.TermsInteract grp a b) (hs' : K.TermsInteract grp a c ∨ K.TermsInteract grp b c) :
    ‖⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c⁆‖ ≤
      sharpNestedWeight β ε M lam (Fintype.card n) a b c := by
  set d : ℝ := (Fintype.card n : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hlam0 : ∀ l, 0 ≤ lam := fun l ↦ (norm_nonneg _).trans (hlam l)
  have hM0 : ∀ v : V, 0 ≤ M := fun v ↦ (norm_nonneg _).trans (hμ v)
  have hη := norm_bondTerm_le (K := K) (grp := grp) hτ hc hstar hA bond hbond hlam
  have hcur (l) : ‖S.unitaryBondCurrent τ (bond l)‖ ≤ lam * d :=
    (norm_unitaryBondCurrent_le hτ hc hstar hA _).trans
      (mul_le_mul_of_nonneg_right (hlam l) hd0)
  have kEGM (e l v) : ‖⁅⁅S.linkEmb e (K.electric e), K.bondTerm τ grp l⁆,
      S.matterEmb v (K.mass v)⁆‖ ≤ 2 * ε * M * lam * d := by
    rw [lie_lie, (S.link_matter_commute e v _ _).lie_eq, lie_zero, sub_zero,
      ← lie_skew _ (S.matterEmb v (K.mass v)), hbond, lie_mass_unitaryBondTerm hτ hc hA hmass]
    refine (ProductFormula.norm_lie_le_of_le (hE e) (b := M * (lam * d)) ?_).trans_eq (by ring)
    rw [norm_neg, norm_smul]
    exact mul_le_mul (norm_mul_ite_sub_ite_le hμ _ v) (hcur l) (norm_nonneg _) (hM0 v)
  have kMGM (v l w) : ‖⁅⁅S.matterEmb v (K.mass v), K.bondTerm τ grp l⁆,
      S.matterEmb w (K.mass w)⁆‖ ≤ M ^ 2 * lam * d := by
    rw [hbond, lie_mass_unitaryBondTerm hτ hc hA hmass, smul_lie,
      ← lie_skew _ (S.matterEmb w (K.mass w)), lie_mass_unitaryBondCurrent hτ hc hA hmass,
      norm_smul, norm_neg, norm_smul, ← hbond, sq, mul_assoc, mul_assoc]
    exact mul_le_mul (norm_mul_ite_sub_ite_le hμ _ v) (mul_le_mul
      (norm_mul_ite_sub_ite_le hμ _ w) (hη l) (norm_nonneg _) (hM0 v)) (by positivity) (hM0 v)
  have kMGG (v l l') : ‖⁅⁅S.matterEmb v (K.mass v), K.bondTerm τ grp l⁆,
      K.bondTerm τ grp l'⁆‖ ≤ (if l = l' then 2 else 1) * M * lam ^ 2 * d := by
    have hl : ‖⁅S.unitaryBondCurrent τ (bond l), S.unitaryBondTerm τ (bond l')⁆‖ ≤
        (if l = l' then 2 else 1) * lam ^ 2 * d := by
      split_ifs with h
      · subst h
        exact (norm_lie_unitaryBondCurrent_self_le hτ hc hstar hA _).trans
          (by gcongr; exact hlam l)
      · rw [one_mul, sq]
        exact (norm_lie_unitaryBondCurrent_le hτ hc hstar hA fun h' ↦ h (hsimple l l' h')).trans
          (by gcongr <;> first | apply hlam | exact hlam0 l)
    rw [hbond, hbond, lie_mass_unitaryBondTerm hτ hc hA hmass, smul_lie, norm_smul]
    exact (mul_le_mul (norm_mul_ite_sub_ite_le hμ _ v) hl (norm_nonneg _) (hM0 v)).trans_eq
      (by ring)
  have kGGG (l l' l'') (hne : l ≠ l') : ‖⁅⁅K.bondTerm τ grp l, K.bondTerm τ grp l'⁆,
      K.bondTerm τ grp l''⁆‖ ≤ lam ^ 3 * d := by
    have := hlam0 l
    rw [hbond, hbond, hbond, pow_three']
    exact (norm_lie_lie_unitaryBondTerm_le hτ hc hstar hA (fun h' ↦ hne (hsimple l l' h'))
      (htri l l' l'')).trans (by gcongr <;> apply hlam)
  rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
    rcases c with p'' | e'' | v'' | l'' <;>
    try first
      | (simp only [splitGroup, Fin.lt_def, Fin.val_succ, Fin.val_zero] at hab
         omega)
      | (simp only [splitGroup, Fin.le_def, Fin.val_succ, Fin.val_zero] at hac
         omega)
      | (simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond] at hr; done)
      | (simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond] at hs';
          done)
  · exact ProductFormula.norm_lie_lie_le_of_le (hB p) (hE e') (hB p'')
  · exact ProductFormula.norm_lie_lie_le_of_le (hB p) (hE e') (hE e'')
  · exact ProductFormula.norm_lie_lie_le_of_le (hB p) (hE e') (hη l'')
  · exact ProductFormula.norm_lie_lie_le_of_le (hE e) (hη l') (hE e'')
  · exact kEGM e l' v''
  · exact ProductFormula.norm_lie_lie_le_of_le (hE e) (hη l') (hη l'')
  · exact kMGM v l' v''
  · exact kMGG v l' l''
  · exact kGGG l l' l'' fun h ↦ by subst h; exact lt_irrefl _ hab

end UnitaryBonds

end KogutSusskind

end GaugeSystem

/-! ### Bonds of the Kogut–Susskind models with hopping along the links -/

namespace GaugeSystem.KogutSusskind

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  [LinearOrder V] [Fintype V] {τ : ∀ v, AM v} {P : Type*} [Fintype E] [DecidableEq E]

/-- **The bonds of hopping along the links**: for `KogutSusskind.linkHopping`, with the bonds the
links (`grp = Prod.fst`), the bond term of a link is its gauge–matter term
`t_e ψ†_x U_e ψ_y + t'_e ψ†_y U_e^{rev} ψ_x` (arXiv:1607.08121, lines 410–418;
arXiv:1804.02082, lines 395–401). -/
theorem bondTerm_linkHopping (electric : ∀ e, AL e)
    (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
    (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (plaquette : P → Σ x : V, Λ.Path x x)
    (β : P → 𝕜) (t t' : E → 𝕜) (e : E) :
    (linkHopping S electric electric_mem mass mass_mem plaquette β t t').bondTerm τ Prod.fst e =
      S.gaugeMatterTerm τ (t e) (t' e) e := by
  rw [bondTerm, ← fermionicTerm_linkHopping_add τ electric electric_mem mass mass_mem plaquette β
    t t' e]
  have h : (Finset.univ.filter fun h : E × Bool ↦ h.1 = e) = {(e, false), (e, true)} := by
    ext ⟨e', b⟩
    cases b <;> simp [eq_comm]
  rw [h, Finset.sum_pair (by simp)]
  rfl

end GaugeSystem.KogutSusskind

/-! ### The group-element basis -/

namespace Digital

open GaugeSystem

section GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {Q : ∀ e, G → AL e}

variable (G E M) in
/-- **The algebra of functions of the link configuration**: the diagonal matrices
`diag(f(g))` on the configurations `(g, m)` of the links and the matter whose entries depend on
the links only. In the group-element basis it contains the entries of the link variables and is
an algebra of coefficients for the fermions (`isCoefficientAlgebra_linkDiagonalAlgebra`), so
that the link operators move through the fermions as in arXiv:1804.02082, lines 1104–1118. -/
def linkDiagonalAlgebra : StarSubalgebra ℂ (Matrix ((E → G) × M) ((E → G) × M) ℂ) where
  carrier := {X | ∃ f : (E → G) → ℂ, X = diagonal fun q ↦ f q.1}
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f * g, by rw [diagonal_mul_diagonal]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, by rw [diagonal_add]; rfl⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, by rw [algebraMap_eq_diagonal]; rfl⟩
  star_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨star f, by rw [star_eq_conjTranspose, diagonal_conjTranspose]; rfl⟩

omit [Group G] in
/-- A matrix commuting with the projections `|g⟩⟨g|_e` of every link commutes with every function
of the link configuration. -/
theorem commute_diagonal_of_forall {Y : Matrix ((E → G) × M) ((E → G) × M) ℂ}
    (hY : ∀ e g, Commute (diagonal fun q : (E → G) × M ↦ if q.1 e = g then (1 : ℂ) else 0) Y)
    (f : (E → G) → ℂ) : Commute (diagonal fun q : (E → G) × M ↦ f q.1) Y := by
  have h0 : ∀ q q' : (E → G) × M, q.1 ≠ q'.1 → Y q q' = 0 := by
    intro q q' hne
    obtain ⟨e, he⟩ := Function.ne_iff.mp hne
    have := congrFun (congrFun (hY e (q.1 e)).eq q) q'
    simpa [diagonal_mul, mul_diagonal, Ne.symm he] using this
  refine Matrix.ext fun q q' ↦ ?_
  simp only [diagonal_mul, mul_diagonal]
  by_cases h : q.1 = q'.1
  · rw [h, mul_comm]
  · rw [h0 q q' h, mul_zero, zero_mul]

/-- The product of two matrices of diagonal operators `diag_q F(q)_{ab}` and `diag_q F'(q)_{ab}` is
one if every product `F(q) F'(q)` is. -/
theorem mul_eq_one_of_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix n n (Matrix ι ι ℂ)} (F F' : ι → Matrix n n ℂ)
    (hX : ∀ a b, X a b = diagonal fun q ↦ F q a b) (hY : ∀ a b, Y a b = diagonal fun q ↦ F' q a b)
    (h : ∀ q, F q * F' q = 1) : X * Y = 1 := by
  ext a c q q'
  have h := congrFun (congrFun (h q) a) c
  rw [Matrix.mul_apply] at h
  rw [Matrix.mul_apply, Matrix.sum_apply]
  rcases eq_or_ne q q' with rfl | hq
  · simp only [hX, hY, diagonal_mul_diagonal, diagonal_apply_eq, h, one_apply]
    split_ifs <;> simp
  · simp only [hX, hY, diagonal_mul_diagonal, diagonal_apply_ne _ hq, one_apply]
    split_ifs <;> simp [hq]

variable (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e)) (hdiag : IsLinkDiagonal S Q)
  (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
include hQ hdiag

/-- In the group-element basis the entries of a link variable are functions of the link
configuration. -/
theorem U_apply_mem_linkDiagonalAlgebra (e : E) (a b : n) :
    S.U e a b ∈ linkDiagonalAlgebra G E M :=
  ⟨fun g ↦ D (g e) a b, U_apply_eq_diagonal hQ hdiag e a b⟩

include hD

omit hD in
/-- The entries of `U_e†` in the group-element basis. -/
theorem conjTranspose_U_apply_eq_diagonal (e : E) (a b : n) :
    (S.U e)ᴴ a b = diagonal fun q : (E → G) × M ↦ (D (q.1 e))ᴴ a b := by
  rw [conjTranspose_apply, U_apply_eq_diagonal hQ hdiag, star_eq_conjTranspose,
    diagonal_conjTranspose]
  rfl

/-- **The link variable is unitary**: `U_e† U_e = 1` in the group-element basis, for a unitary
representation. arXiv:1607.08121, lines 227–231. -/
theorem conjTranspose_U_mul_U (e : E) : (S.U e)ᴴ * S.U e = 1 :=
  mul_eq_one_of_eq_diagonal (fun q ↦ (D (q.1 e))ᴴ) (fun q ↦ D (q.1 e))
    (conjTranspose_U_apply_eq_diagonal hQ hdiag e) (U_apply_eq_diagonal hQ hdiag e)
    fun q ↦ (Matrix.mem_unitaryGroup_iff').1 (hD (q.1 e))

/-- `U_e U_e† = 1` in the group-element basis, for a unitary representation. -/
theorem U_mul_conjTranspose_U (e : E) : S.U e * (S.U e)ᴴ = 1 :=
  mul_eq_one_of_eq_diagonal (fun q ↦ D (q.1 e)) (fun q ↦ (D (q.1 e))ᴴ)
    (U_apply_eq_diagonal hQ hdiag e) (conjTranspose_U_apply_eq_diagonal hQ hdiag e)
    fun q ↦ (Matrix.mem_unitaryGroup_iff).1 (hD (q.1 e))

/-- `U_e† = U_e^{rev}` in the group-element basis, for a unitary representation. -/
theorem conjTranspose_U (e : E) : (S.U e)ᴴ = S.Urev e :=
  Matrix.ext fun a b ↦ by rw [conjTranspose_apply, star_eq_conjTranspose,
    conjTranspose_U_apply hQ hdiag hD e b a]

variable (Λ) in
/-- **The unitary bond of a link**, `t ψ†_x U_e ψ_y + h.c.`, in the group-element basis with
coefficients the functions of the link configuration. -/
def linkBond (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (t : E → ℂ) (e : E) :
    UnitaryBond V n (linkDiagonalAlgebra G E M) where
  src := Λ.src e
  dst := Λ.dst e
  coupling := t e
  mat := S.U e
  src_ne_dst := hloop e
  mat_mem := U_apply_mem_linkDiagonalAlgebra hQ hdiag e
  conjTranspose_mul_self := conjTranspose_U_mul_U hQ hdiag hD e
  mul_conjTranspose_self := U_mul_conjTranspose_U hQ hdiag hD e

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}

omit [Fintype V] in
/-- The end points of the unitary bond of a link are the end points of the link. -/
theorem verts_linkBond (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (t : E → ℂ) (e : E) :
    (linkBond Λ hQ hdiag hD hloop t e).verts = {Λ.src e, Λ.dst e} :=
  rfl

omit hQ hD in
/-- **The functions of the link configuration are an algebra of coefficients** for the fermions,
in the group-element basis: they commute with one another and, being combinations of the link
projections, with the fermions. arXiv:1804.02082, lines 1104–1118. -/
theorem isCoefficientAlgebra_linkDiagonalAlgebra :
    S.IsCoefficientAlgebra τ (linkDiagonalAlgebra G E M).toSubalgebra where
  commute := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    change diagonal _ * diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  commute_jwCreation := by
    rintro _ ⟨f, rfl⟩ z c
    exact commute_diagonal_of_forall (fun e g ↦ by
      rw [← hdiag e g]; exact S.commute_linkEmb_jwCreation (τ := τ) e _ z c) f
  commute_jwAnnihilation := by
    rintro _ ⟨f, rfl⟩ z c
    exact commute_diagonal_of_forall (fun e g ↦ by
      rw [← hdiag e g]; exact S.commute_linkEmb_jwAnnihilation (τ := τ) e _ z c) f

/-- **The gauge–matter term of a link is the term of its unitary bond**:
`t ψ†_x U_e ψ_y + t̄ ψ†_y U_e^{rev} ψ_x`, with `U_e^{rev} = U_e†`. arXiv:1607.08121,
lines 410–418. -/
theorem gaugeMatterTerm_eq_unitaryBondTerm (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (t : E → ℂ)
    (e : E) :
    S.gaugeMatterTerm τ (t e) (star (t e)) e =
      S.unitaryBondTerm τ (linkBond Λ hQ hdiag hD hloop t e) := by
  rw [gaugeMatterTerm_eq_dressedBond, unitaryBondTerm]
  change _ = S.dressedBond τ (t e) (star (t e)) (Λ.src e) (S.U e) (S.U e)ᴴ (Λ.dst e)
  rw [conjTranspose_U hQ hdiag hD]

end GroupElement

end Digital

end LGT
