/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Gauge.PathSteps
import LGTLean.Gauge.StringEnergy
import LGTLean.Gauge.TensorSystem
import LGTLean.Net.Leakage.Adjoint

/-!
# Truncation of the flux in lattice gauge theory with an arbitrary gauge group

Let the gauge group be any group `G` with a representation of dimension `n`, and let the links and
the fermions act on a complex vector space with a basis that is orthonormal, so that

* the link variable of every link is a unitary `n × n` matrix of operators,
  `(U_{ij})† = (U†)_{ji}`, `U† U = U U† = 1`, and so is its transpose;
* the fermions satisfy the canonical anticommutation relations and `(ψ_a)† = ψ†_a`
  (`LGT.GaugeSystem.IsUnitary`);
* the basis vectors have a *flux* `f_e ∈ ℕ` on every link `e`, raised by at most one by the entries
  of the link variable of `e` and its adjoint, and by no other link variable or fermion
  (`LGT.GaugeSystem.IsFluxHeight`): the modulus of the integer flux for `U(1)`, twice the spin for
  `SU(2)`, the length of the first row of the Young diagram, with fewer than `N` rows, for `SU(N)`.

Then in the Hamiltonian

`H = D + ∑_p (β_p tr W(p) + h.c.) + ∑_h (t_h ψ†_x W(h) ψ_y + h.c.)`

with any operator `D` diagonal in the basis, such as the electric energy and the masses, any closed
paths `p` and any paths `h` between different vertices, none using a link twice, the loop term has
norm at most `2 n |β_p|` and the hopping term norm at most `n |t_h|`
(`LGT.GaugeSystem.IsUnitary.isDiagonalAddTerms`). The two parts of the hopping term have norm
`n |t_h|` each; that their sum has the same norm is a consequence of the anticommutation relations
(`LGT.GaugeSystem.IsUnitary.isL2Bounded_fermionHopping_add`), and uses that the transposed link
variable is unitary as well, as for commuting matrix entries. Therefore, with

`χ_e = n (2 ∑_{p ∋ e} |β_p| + ∑_{h ∋ e} |t_h|)`,

`H` generates one unitary group, the flux of a link leaks from values at most `k` to values above
`k + m` within time `t` with amplitude at most `(χ_e |t|)^{m+1} / (m+1)!`, and truncating the flux
of all links at `k + m` changes the evolution by at most
`√|E| (χ|t|)^{m+1}/(m+1)! + |E| (χ|t|)^{m+2}/(m+2)!`.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
648–672 for the constants and lines 954–971 (`thm:truncate_ham`) for the truncation, there for
`U(1)` and `SU(2)` on the square lattice.

## Main results

* `LGT.GaugeSystem.IsUnitary.isL2Bounded_wilsonLoop`,
  `LGT.GaugeSystem.IsUnitary.isL2Bounded_fermionHopping`,
  `LGT.GaugeSystem.IsUnitary.isL2Bounded_fermionHopping_add` — the norms.
* `LGT.GaugeSystem.IsUnitary.existsUnique_isGeneratedBy` — the evolution exists.
* `LGT.GaugeSystem.IsUnitary.leakage`, `LGT.GaugeSystem.IsUnitary.truncation`.
* `LGT.GaugeSystem.isUnitary_tensor`, `LGT.GaugeSystem.isFluxHeight_tensor` — for a tensor product
  of links and sites the hypotheses are conditions on one link and one site.
-/

open Matrix ManyBody
open scoped TensorProduct lp Nat

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M]
  (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) (τ : ∀ v, AM v) (b : Module.Basis κ ℂ M)

/-- **A gauge system with unitary links and canonical fermions** in the inner product in which the
basis `b` is orthonormal: the reverse link variables are the adjoints and the inverses of the link
variables, the annihilation operators are the adjoints of the creation operators, and the string
elements `τ` are self-adjoint. -/
structure IsUnitary : Prop where
  /-- The adjoint of the link variable. -/
  link_adjoint : ∀ e i j, IsAdjoint b (S.U e i j) (S.Urev e j i)
  /-- The links are untruncated. -/
  link_invertible : ∀ e, (S.link e).IsInvertible
  /-- The transposed links are untruncated; for the matrix entries of a group element, which
  commute, this is `link_invertible`. -/
  link_transpose : ∀ e, (S.U e)ᵀ * (S.Urev e)ᵀ = 1 ∧ (S.Urev e)ᵀ * (S.U e)ᵀ = 1
  /-- The adjoint of the annihilation operators. -/
  matter_adjoint : ∀ v a, IsAdjoint b (S.annihilation v a) (S.creation v a)
  /-- The strings are self-adjoint. -/
  string_adjoint : ∀ v, IsAdjoint b (S.matterEmb v (τ v)) (S.matterEmb v (τ v))
  /-- The string elements are parities. -/
  string : ∀ v, (S.matter v).IsJWString (τ v)
  /-- The canonical anticommutation relations. -/
  car : ∀ v, (S.matter v).IsCAR

/-- **The flux of the links**: `f e` is raised by at most one by the link variable of `e` and its
reverse, and not by the other links and the matter. -/
structure IsFluxHeight [DecidableEq E] (f : E → κ → ℕ) : Prop where
  /-- The link variables. -/
  link : ∀ e e' i j, RaisesBy b (f e) (if e' = e then 1 else 0) (S.U e' i j)
  /-- The reverse link variables. -/
  link_rev : ∀ e e' i j, RaisesBy b (f e) (if e' = e then 1 else 0) (S.Urev e' i j)
  /-- The matter. -/
  matter : ∀ e v a, RaisesBy b (f e) 0 (S.matterEmb v a)

variable {S τ b}

/-! ### Norms and adjoints -/

/-- Removing a pair of transposed inverse matrices around commuting entries. -/
private theorem sum_mul_mul_eq {R : Type*} [Ring R] {A A' W W' : Matrix n n R}
    (h : ∀ k l, ∑ a, A a k * A' l a = if k = l then 1 else 0)
    (hW : ∀ a k l l', Commute (A a k) (W l l')) (hW' : ∀ a k l l', Commute (A a k) (W' l l'))
    (i j : n) : ∑ a, (A * W) a i * (W' * A') j a = ∑ a, W a i * W' j a := by
  have h1 : ∀ a k l, A a k * W k i * (W' j l * A' l a) = W k i * W' j l * (A a k * A' l a) :=
    fun a k l ↦ by
      rw [mul_assoc, ← mul_assoc (W k i), ← mul_assoc (A a k),
        ((hW a k k i).mul_right (hW' a k j l)).eq, mul_assoc]
  simp only [Matrix.mul_apply, Finset.sum_mul_sum, h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h]
  simp

omit [Fintype n] [DecidableEq n] in
/-- The one-link paths, along which the fermions hop. -/
def _root_.LGT.Lattice.linkPath {V E : Type*} (Λ : Lattice V E) (e : E) : Σ x y : V, Λ.Path x y :=
  ⟨Λ.src e, Λ.dst e, .forward e (.nil (Λ.dst e))⟩

/-- A link is on a path if it occurs in the list of its links. -/
theorem _root_.LGT.Lattice.Path.mem_links_iff [DecidableEq E] {e : E} :
    ∀ {x y : V} (p : Λ.Path x y), e ∈ p.links ↔ e ∈ p.linkList
  | _, _, .nil _ => by simp [Lattice.Path.links]
  | _, _, .forward e' p => by
    rw [Lattice.Path.links, Lattice.Path.linkList_forward, Finset.mem_insert, List.mem_cons,
      mem_links_iff p]
  | _, _, .backward e' p => by
    rw [Lattice.Path.links, Lattice.Path.linkList_backward, Finset.mem_insert, List.mem_cons,
      mem_links_iff p]

namespace IsUnitary

variable (h : S.IsUnitary τ b)

include h

/-- **The Wilson line of the reversed path is the adjoint of the Wilson line.** -/
theorem isAdjoint_wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    IsAdjoint b (S.wilsonLine p i j) (S.wilsonLine p.reverse j i)
  | _, _, .nil _, i, j => by
    rw [Lattice.Path.reverse_nil, wilsonLine_nil, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simpa using IsAdjoint.one
    · simpa [hij, Ne.symm hij] using IsAdjoint.zero
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_reverse_forward, wilsonLine_forward]
    exact IsAdjoint.matrix_mul (h.link_adjoint e) (isAdjoint_wilsonLine p) i j
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_reverse_backward, wilsonLine_backward]
    exact IsAdjoint.matrix_mul (fun i j ↦ (h.link_adjoint e j i).symm) (isAdjoint_wilsonLine p) i j

/-- **A Wilson loop has norm at most the dimension of the representation.** -/
theorem isL2Bounded_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsL2Bounded b (S.wilsonLoop p) (Fintype.card n) :=
  isL2Bounded_trace (h.isAdjoint_wilsonLine p) (S.wilsonLine_reverse_mul h.link_invertible p)

/-- The loop followed backwards is the adjoint of the loop. -/
theorem isAdjoint_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsAdjoint b (S.wilsonLoop p) (S.wilsonLoop p.reverse) :=
  IsAdjoint.sum _ fun i _ ↦ h.isAdjoint_wilsonLine p i i

theorem isAdjoint_jwStringOn (s : Finset V) :
    IsAdjoint b (S.jwStringOn τ s) (S.jwStringOn τ s) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [jwStringOn_empty]; exact IsAdjoint.one
  | insert a s ha ih =>
    have h1 := (h.string_adjoint a).mul ih
    rw [Finset.insert_eq, S.jwStringOn_union τ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton]
    rwa [(S.commute_jwStringOn_matterEmb τ ha (τ a)).eq] at h1

section Order

variable [LinearOrder V] [Fintype V]

/-- The global creation operators are the adjoints of the annihilation operators. -/
theorem isAdjoint_jwAnnihilation (y : V) (a : n) :
    IsAdjoint b (S.jwAnnihilation τ y a) (S.jwCreation τ y a) := by
  have h1 := (h.isAdjoint_jwStringOn (Finset.univ.filter (· < y))).mul (h.matter_adjoint y a)
  have h2 : S.creation y a * S.jwString τ y = S.jwString τ y * S.creation y a :=
    (S.commute_jwString_matterEmb τ le_rfl _).eq.symm
  change IsAdjoint b _ (S.creation y a * S.jwString τ y) at h1
  rwa [h2] at h1

theorem isL2Bounded_jwAnnihilation (y : V) (a : n) :
    IsL2Bounded b (S.jwAnnihilation τ y a) 1 :=
  (h.isAdjoint_jwAnnihilation y a).isL2Bounded_of_car (by
    simpa using S.jwAnnihilation_jwCreation h.string h.car y y a a)

theorem isL2Bounded_jwCreation (y : V) (a : n) : IsL2Bounded b (S.jwCreation τ y a) 1 :=
  (h.isAdjoint_jwAnnihilation y a).symm.isL2Bounded_of_car (by
    rw [add_comm]; simpa using S.jwAnnihilation_jwCreation h.string h.car y y a a)

/-- **A hopping term `ψ†_x W(p) ψ_y` has norm at most the dimension of the representation.** -/
theorem isL2Bounded_fermionHopping {x y : V} (p : Λ.Path x y) :
    IsL2Bounded b (S.fermionHopping τ p) (Fintype.card n) :=
  isL2Bounded_dotProduct_mulVec (h.isAdjoint_wilsonLine p)
    (S.wilsonLine_reverse_mul h.link_invertible p) (h.isL2Bounded_jwCreation x)
    (h.isL2Bounded_jwAnnihilation y)

/-- **The hop back is the adjoint of the hop forward.** -/
theorem isAdjoint_fermionHopping {x y : V} (p : Λ.Path x y) :
    IsAdjoint b (S.fermionHopping τ p) (S.fermionHopping τ p.reverse) := by
  have h1 : S.fermionHopping τ p =
      ∑ i, ∑ j, S.jwCreation τ x i * (S.wilsonLine p i j * S.jwAnnihilation τ y j) := by
    simp only [fermionHopping, dotProduct, mulVec, Finset.mul_sum]
  have h2 : S.fermionHopping τ p.reverse =
      ∑ i, ∑ j, S.jwCreation τ y j * S.wilsonLine p.reverse j i * S.jwAnnihilation τ x i := by
    rw [Finset.sum_comm]
    simp only [fermionHopping, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [h1, h2]
  exact IsAdjoint.sum _ fun i _ ↦ IsAdjoint.sum _ fun j _ ↦
    (h.isAdjoint_jwAnnihilation x i).symm.mul
      ((h.isAdjoint_wilsonLine p i j).mul (h.isAdjoint_jwAnnihilation y j))

omit [LinearOrder V] [Fintype V] in
/-- **The transposed Wilson line of a path that uses no link twice is invertible**:
`∑_a W(p)_{ab} W(p⁻¹)_{ca} = δ_{bc}`. -/
theorem sum_wilsonLine_mul_reverse : ∀ {x y : V} (p : Λ.Path x y)
    (_ : p.linkList.Nodup) (i j : n),
    ∑ a, S.wilsonLine p a i * S.wilsonLine p.reverse j a = if i = j then 1 else 0
  | _, _, .nil _, _, i, j => by
    simp only [wilsonLine_nil, Lattice.Path.reverse_nil, Matrix.one_apply]
    simp [eq_comm]
  | _, _, .forward e p, hp, i, j => by
    classical
    rw [Lattice.Path.linkList_forward, List.nodup_cons] at hp
    have he : e ∉ p.links := fun h ↦ hp.1 ((Lattice.Path.mem_links_iff p).1 h)
    have he' : e ∉ p.reverse.links := fun h ↦ hp.1 (by
      rwa [Lattice.Path.mem_links_iff, Lattice.Path.linkList_reverse, List.mem_reverse] at h)
    have h1 : ∀ k l, ∑ a, S.U e a k * S.Urev e l a = if k = l then 1 else 0 := fun k l ↦ by
      have := congr_fun₂ (h.link_transpose e).1 k l
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    rw [wilsonLine_forward, wilsonLine_reverse_forward, ← sum_wilsonLine_mul_reverse p hp.2 i j]
    exact sum_mul_mul_eq h1 (fun a k l l' ↦ S.commute_linkEmb_wilsonLine _ p he l l')
      (fun a k l l' ↦ S.commute_linkEmb_wilsonLine _ p.reverse he' l l') i j
  | _, _, .backward e p, hp, i, j => by
    classical
    rw [Lattice.Path.linkList_backward, List.nodup_cons] at hp
    have he : e ∉ p.links := fun h ↦ hp.1 ((Lattice.Path.mem_links_iff p).1 h)
    have he' : e ∉ p.reverse.links := fun h ↦ hp.1 (by
      rwa [Lattice.Path.mem_links_iff, Lattice.Path.linkList_reverse, List.mem_reverse] at h)
    have h1 : ∀ k l, ∑ a, S.Urev e a k * S.U e l a = if k = l then 1 else 0 := fun k l ↦ by
      have := congr_fun₂ (h.link_transpose e).2 k l
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    rw [wilsonLine_backward, wilsonLine_reverse_backward, ← sum_wilsonLine_mul_reverse p hp.2 i j]
    exact sum_mul_mul_eq h1 (fun a k l l' ↦ S.commute_linkEmb_wilsonLine _ p he l l')
      (fun a k l l' ↦ S.commute_linkEmb_wilsonLine _ p.reverse he' l l') i j

/-- **A hopping term plus its adjoint has norm at most the dimension of the representation**:
`‖t ψ†_x W(p) ψ_y + h.c.‖ ≤ n |t|` for a path `p` between different vertices that uses no link
twice. -/
theorem isL2Bounded_fermionHopping_add {x y : V} (hxy : x ≠ y) (p : Λ.Path x y)
    (hp : p.linkList.Nodup) (t : ℂ) :
    IsL2Bounded b (t • S.fermionHopping τ p + star t • S.fermionHopping τ p.reverse)
      (Fintype.card n * ‖t‖) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using isL2Bounded_zero (b := b)
  obtain ⟨u, hu, hut⟩ : ∃ u : ℂ, u * star u = 1 ∧ t = ‖t‖ * u := by
    have h0 : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ht
    refine ⟨t / ‖t‖, ?_, by field_simp⟩
    have h1 : t * star t = (‖t‖ : ℂ) ^ 2 := by
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [star_div₀, div_mul_div_comm, h1, ← starRingEnd_apply, Complex.conj_ofReal, sq,
      div_self (mul_ne_zero h0 h0)]
  have hcomm := S.jwAnnihilation_jwCreation h.string h.car
  -- the annihilation operators at `y` transported to `x`, and their adjoints
  let Y : n → Module.End ℂ M := fun i ↦
    u • ∑ j, S.wilsonLine p i j * S.jwAnnihilation τ y j
  let Y' : n → Module.End ℂ M := fun i ↦
    star u • ∑ j, S.jwCreation τ y j * S.wilsonLine p.reverse j i
  have hYY : ∀ i, IsAdjoint b (Y i) (Y' i) := fun i ↦ IsAdjoint.smul
    (IsAdjoint.sum _ fun j _ ↦
      (h.isAdjoint_wilsonLine p i j).mul (h.isAdjoint_jwAnnihilation y j)) u
  have h1 : ∀ i, S.jwCreation τ x i * Y i = -(Y i * S.jwCreation τ x i) := fun i ↦ by
    simp only [Y, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, ← smul_neg,
      ← Finset.sum_neg_distrib]
    refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    have e := hcomm y x j i
    rw [ite_eq_right fun h ↦ hxy h.1.symm] at e
    rw [← mul_assoc, ← (S.commute_wilsonLine_jwCreation τ p i j x i).eq, mul_assoc,
      eq_neg_of_add_eq_zero_right e, mul_neg, mul_assoc]
  have h2 : ∀ i, Y' i * S.jwAnnihilation τ x i = -(S.jwAnnihilation τ x i * Y' i) := fun i ↦ by
    simp only [Y', mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, ← smul_neg,
      ← Finset.sum_neg_distrib]
    refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    have e := hcomm x y i j
    rw [ite_eq_right fun h ↦ hxy h.1] at e
    rw [mul_assoc, (S.commute_wilsonLine_jwAnnihilation τ p.reverse j i x i).eq, ← mul_assoc,
      eq_neg_of_add_eq_zero_right e, neg_mul, mul_assoc]
  -- the number of modes
  have h3 : ∑ i, Y' i * Y i = ∑ j, S.jwCreation τ y j * S.jwAnnihilation τ y j := by
    have e : ∀ j k, ∑ i, S.wilsonLine p.reverse j i * S.wilsonLine p i k =
        if j = k then 1 else 0 := fun j k ↦ by
      have := congr_fun₂ (S.wilsonLine_reverse_mul h.link_invertible p) j k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    calc _ = ∑ j, ∑ k, S.jwCreation τ y j * (∑ i, S.wilsonLine p.reverse j i *
          S.wilsonLine p i k) * S.jwAnnihilation τ y k := by
          have e1 : ∀ i, Y' i * Y i = ∑ j, ∑ k, S.jwCreation τ y j * S.wilsonLine p.reverse j i *
              (S.wilsonLine p i k * S.jwAnnihilation τ y k) := fun i ↦ by
            simp only [Y', Y, smul_mul_smul_comm, mul_comm (star u), hu, one_smul]
            rw [Finset.sum_mul_sum]
          simp only [e1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = _ := by simp [e]
  have h4 : ∑ i, Y i * Y' i = ∑ j, S.jwAnnihilation τ y j * S.jwCreation τ y j := by
    calc _ = ∑ j, ∑ k, S.jwAnnihilation τ y j * S.jwCreation τ y k * (∑ i, S.wilsonLine p i j *
          S.wilsonLine p.reverse k i) := by
          have e1 : ∀ i, Y i * Y' i = ∑ j, ∑ k, S.wilsonLine p i j * S.jwAnnihilation τ y j *
              (S.jwCreation τ y k * S.wilsonLine p.reverse k i) := fun i ↦ by
            simp only [Y', Y, smul_mul_smul_comm, hu, one_smul]
            rw [Finset.sum_mul_sum]
          simp only [e1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc, ← mul_assoc (S.jwAnnihilation τ y j), ← mul_assoc,
            ((S.commute_wilsonLine_jwAnnihilation τ p i j y j).mul_right
              (S.commute_wilsonLine_jwCreation τ p i j y k)).eq, mul_assoc]
      _ = _ := by simp [h.sum_wilsonLine_mul_reverse p hp]
  have h5 : ∑ i, (S.jwAnnihilation τ x i * S.jwCreation τ x i +
      S.jwCreation τ x i * S.jwAnnihilation τ x i + Y i * Y' i + Y' i * Y i) =
      ((2 * (Fintype.card n : ℝ) : ℝ) : ℂ) • 1 := by
    have e : ∀ z i, S.jwAnnihilation τ z i * S.jwCreation τ z i +
        S.jwCreation τ z i * S.jwAnnihilation τ z i = 1 := fun z i ↦ by simpa using hcomm z z i i
    simp only [e, add_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3, h4, ← Finset.sum_add_distrib]
    simp only [e, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
    congr 1; push_cast; ring
  have key := isL2Bounded_sum_add_of_anticomm (h.isAdjoint_jwAnnihilation x) hYY h1 h2 h5
  have h6 : t • S.fermionHopping τ p + star t • S.fermionHopping τ p.reverse =
      (‖t‖ : ℂ) • ∑ i, (S.jwCreation τ x i * Y i + Y' i * S.jwAnnihilation τ x i) := by
    have e1 : u • S.fermionHopping τ p = ∑ i, S.jwCreation τ x i * Y i := by
      simp only [Y, fermionHopping, dotProduct, mulVec, mul_smul_comm, ← Finset.smul_sum]
    have e2 : star u • S.fermionHopping τ p.reverse = ∑ i, Y' i * S.jwAnnihilation τ x i := by
      simp only [Y', fermionHopping, dotProduct, mulVec, smul_mul_assoc, ← Finset.smul_sum]
      refine congr_arg _ ?_
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [Finset.sum_add_distrib, ← e1, ← e2, smul_add, smul_smul, smul_smul, ← hut]
    congr 2
    conv_lhs => rw [hut]
    rw [star_mul', ← starRingEnd_apply (‖t‖ : ℂ), Complex.conj_ofReal]
  rw [h6]
  refine (key.smul (‖t‖ : ℂ)).mono (le_of_eq ?_)
  rw [Complex.norm_real, norm_norm, mul_comm]

end Order

end IsUnitary

/-! ### Fluxes -/

namespace IsFluxHeight

variable [DecidableEq E] {f : E → κ → ℕ} (hf : S.IsFluxHeight b f)

include hf

/-- **A Wilson line raises the flux of a link by at most the number of times it uses the link.** -/
theorem raisesBy_wilsonLine (e : E) : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    RaisesBy b (f e) (p.linkList.count e) (S.wilsonLine p i j)
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · exact RaisesBy.one.mono (Nat.zero_le _)
    · exact RaisesBy.zero
  | _, _, .forward e' p, i, j => by
    refine (RaisesBy.matrix_mul (hf.link e e') (raisesBy_wilsonLine e p) i j).mono ?_
    rw [Lattice.Path.linkList_forward, List.count_cons, add_comm]
    simp
  | _, _, .backward e' p, i, j => by
    refine (RaisesBy.matrix_mul (hf.link_rev e e') (raisesBy_wilsonLine e p) i j).mono ?_
    rw [Lattice.Path.linkList_backward, List.count_cons, add_comm]
    simp

theorem raisesBy_wilsonLoop (e : E) {x : V} (p : Λ.Path x x) :
    RaisesBy b (f e) (p.linkList.count e) (S.wilsonLoop p) :=
  RaisesBy.sum _ fun i _ ↦ hf.raisesBy_wilsonLine e p i i

theorem raisesBy_jwStringOn (e : E) (s : Finset V) : RaisesBy b (f e) 0 (S.jwStringOn τ s) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [jwStringOn_empty]; exact RaisesBy.one
  | insert a s ha ih =>
    rw [Finset.insert_eq, S.jwStringOn_union τ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton]
    exact (hf.matter e a _).mul ih

theorem raisesBy_fermionHopping [LinearOrder V] [Fintype V] (e : E) {x y : V}
    (p : Λ.Path x y) : RaisesBy b (f e) (p.linkList.count e) (S.fermionHopping τ p) := by
  simp only [fermionHopping, dotProduct, mulVec]
  refine RaisesBy.sum _ fun i _ ↦ ((((hf.raisesBy_jwStringOn e _).mul (hf.matter e x _)).mul
    (RaisesBy.sum _ fun j _ ↦ (hf.raisesBy_wilsonLine e p i j).mul
      ((hf.raisesBy_jwStringOn e _).mul (hf.matter e y _))))).mono (by omega)

end IsFluxHeight

/-! ### The Hamiltonian -/

section Hamiltonian

variable [LinearOrder V] [Fintype V] {P H : Type*} (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)

variable (S τ) in
/-- The terms that change the fluxes: `β_p tr W(p) + h.c.` for the closed paths `p` and
`t_h ψ†_x W(h) ψ_y + h.c.` for the paths `h`. -/
def fluxTerms : P ⊕ H → Module.End ℂ M :=
  Sum.elim
    (fun p ↦ β p • S.wilsonLoop (plaq p).2 + star (β p) • S.wilsonLoop (plaq p).2.reverse)
    fun h ↦ t h • S.fermionHopping τ (hop h).2.2 +
      star (t h) • S.fermionHopping τ (hop h).2.2.reverse

variable (n) in
/-- The bounds of the terms: `2 n |β_p|` and `n |t_h|`. -/
def fluxTermBound : P ⊕ H → ℝ :=
  Sum.elim (fun p ↦ 2 * Fintype.card n * ‖β p‖) fun h ↦ Fintype.card n * ‖t h‖

variable [Fintype P] [Fintype H]

/-- The terms whose path contains the link `e`. -/
def fluxTermsAt [DecidableEq E] (e : E) : Finset (P ⊕ H) :=
  (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.linkList).disjSum
    (Finset.univ.filter fun h ↦ e ∈ (hop h).2.2.linkList)

variable (n) in
/-- **The constant of a link**: `χ_e = n (2 ∑_{p ∋ e} |β_p| + ∑_{h ∋ e} |t_h|)`, the sums over the
closed paths and the hopping paths containing the link `e`. -/
def fluxConstant [DecidableEq E] (e : E) : ℝ :=
  Fintype.card n * (2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ +
    ∑ h with e ∈ (hop h).2.2.linkList, ‖t h‖)

omit [Fintype V] [LinearOrder V] [DecidableEq n] in
theorem sum_fluxTermsAt [DecidableEq E] (e : E) :
    ∑ a ∈ fluxTermsAt plaq hop e, fluxTermBound n β t a = fluxConstant n plaq β hop t e := by
  rw [fluxTermsAt, Finset.sum_disjSum, fluxConstant, mul_add, ← mul_assoc, Finset.mul_sum,
    Finset.mul_sum, mul_comm (Fintype.card n : ℝ) 2]
  rfl

omit [Fintype V] [LinearOrder V] [DecidableEq n] in
/-- **The constant of a link when the fermions hop along the links**,
`χ_e = n (2 ∑_{p ∋ e} |β_p| + |t_e|)`. -/
theorem fluxConstant_linkPath [DecidableEq E] [Fintype E] (t : E → ℂ) (e : E) :
    fluxConstant n plaq β Λ.linkPath t e =
      Fintype.card n * (2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ + ‖t e‖) := by
  have h : ∑ e' with e ∈ (Λ.linkPath e').2.2.linkList, ‖t e'‖ = ‖t e‖ := by
    rw [Finset.sum_filter, Finset.sum_eq_single e] <;> simp [Lattice.linkPath, eq_comm]
  rw [fluxConstant, h]

variable {D₀ : Module.End ℂ M} {ω : κ → ℝ} (hD : ∀ k, D₀ (b k) = (ω k : ℂ) • b k)

namespace IsUnitary

variable (h : S.IsUnitary τ b)

include h hD

/-- The Hamiltonian is a diagonal operator plus terms bounded by `2 n |β_p|` and `2 n |t_h|`, for
paths of any form. -/
theorem isDiagonalAddTerms_two_mul :
    IsDiagonalAddTerms b (D₀ + ∑ a, fluxTerms S τ plaq β hop t a) ω (fluxTerms S τ plaq β hop t)
      (fluxTermBound n β fun p ↦ 2 * t p) where
  apply_basis k := by rw [LinearMap.add_apply, hD, LinearMap.sum_apply]
  nonneg := by rintro (p | p) <;> simp only [fluxTermBound, Sum.elim_inl, Sum.elim_inr] <;>
    positivity
  bounded := by
    rintro (p | p)
    · refine (((h.isL2Bounded_wilsonLoop (plaq p).2).smul (β p)).add
        ((h.isL2Bounded_wilsonLoop (plaq p).2.reverse).smul (star (β p)))).mono ?_
      rw [norm_star, fluxTermBound, Sum.elim_inl]
      exact le_of_eq (by ring)
    · refine (((h.isL2Bounded_fermionHopping (hop p).2.2).smul (t p)).add
        ((h.isL2Bounded_fermionHopping (hop p).2.2.reverse).smul (star (t p)))).mono ?_
      rw [norm_star, fluxTermBound, Sum.elim_inr, norm_mul, Complex.norm_ofNat]
      exact le_of_eq (by ring)
  symm := by
    rintro (p | p) x y
    · exact ((h.isAdjoint_wilsonLoop (plaq p).2).smul (β p)).add_self x y
    · exact ((h.isAdjoint_fermionHopping (hop p).2.2).smul (t p)).add_self x y

/-- **The Hamiltonian is a diagonal operator plus terms bounded by `2 n |β_p|` and `n |t_h|`**, for
hopping paths between different vertices that use no link twice. -/
theorem isDiagonalAddTerms (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
    (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) :
    IsDiagonalAddTerms b (D₀ + ∑ a, fluxTerms S τ plaq β hop t a) ω (fluxTerms S τ plaq β hop t)
      (fluxTermBound n β t) where
  apply_basis := (h.isDiagonalAddTerms_two_mul plaq β hop t hD).apply_basis
  nonneg := by rintro (p | p) <;> simp only [fluxTermBound, Sum.elim_inl, Sum.elim_inr] <;>
    positivity
  bounded := by
    rintro (p | p)
    · exact (h.isDiagonalAddTerms_two_mul plaq β hop t hD).bounded (.inl p)
    · exact h.isL2Bounded_fermionHopping_add (hne p) (hop p).2.2 (hhop p) (t p)
  symm := (h.isDiagonalAddTerms_two_mul plaq β hop t hD).symm

/-- **Lattice gauge theory generates exactly one unitary group**, for every electric energy. -/
theorem existsUnique_isGeneratedBy :
    ∃! U, IsGeneratedBy b U (D₀ + ∑ a, fluxTerms S τ plaq β hop t a) :=
  (h.isDiagonalAddTerms_two_mul plaq β hop t hD).existsUnique_isGeneratedBy

omit h hD in
/-- **The flux of a link is a height**, raised only by the terms whose path contains the link, when
no path uses a link twice. -/
theorem isHeight [DecidableEq E] {f : E → κ → ℕ} (hf : S.IsFluxHeight b f)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup) (e : E) :
    IsHeight b (fluxTerms S τ plaq β hop t) (f e) (fluxTermsAt plaq hop e) := by
  have h1 : ∀ a, RaisesBy b (f e) (Sum.elim (fun p ↦ (plaq p).2.linkList.count e)
      (fun p ↦ (hop p).2.2.linkList.count e) a) (fluxTerms S τ plaq β hop t a) := by
    rintro (p | p)
    · refine ((hf.raisesBy_wilsonLoop e _).smul _).add
        (((hf.raisesBy_wilsonLoop e _).mono ?_).smul _)
      rw [Lattice.Path.linkList_reverse, List.count_reverse]
    · refine ((hf.raisesBy_fermionHopping e _).smul _).add
        (((hf.raisesBy_fermionHopping e _).mono ?_).smul _)
      rw [Lattice.Path.linkList_reverse, List.count_reverse]
  refine ⟨fun a ha k j hj ↦ (h1 a k j hj).trans (le_of_eq ?_), fun a _ ↦ (h1 a).mono ?_⟩
  · rw [Nat.add_eq_left]
    rcases a with p | p <;>
      simpa [fluxTermsAt, List.count_eq_zero] using ha
  · rcases a with p | p
    · exact List.nodup_iff_count_le_one.1 (hplaq p) e
    · exact List.nodup_iff_count_le_one.1 (hhop p) e

variable [DecidableEq E] {f : E → κ → ℕ} (hf : S.IsFluxHeight b f)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
  (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) {U U' : UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U (D₀ + ∑ a, fluxTerms S τ plaq β hop t a))

include hf hplaq hhop hne hU

/-- **Leakage of the flux of a link.** For a state `x` of flux at most `k` on the link `e`, the part
of `e^{-iTH} x` of flux greater than `k + m` on `e` has norm at most `(χ_e|T|)^{m+1} / (m+1)! ‖x‖`,
`χ_e = n (2 ∑_{p ∋ e} |β_p| + ∑_{h ∋ e} |t_h|)`. -/
theorem leakage (e : E) {k : ℕ} {x : ℓ²(κ, ℂ)} (hx : x ∈ cutoffSpace fun q ↦ f e q ≤ k) (m : ℕ)
    (T : ℝ) :
    ‖U T x - (cutoffSpace fun q ↦ f e q ≤ k + m).starProjection (U T x)‖ ≤
      (fluxConstant n plaq β hop t e * |T|) ^ (m + 1) / (m + 1)! * ‖x‖ := by
  rw [← sum_fluxTermsAt]
  exact hU.leakage (h.isDiagonalAddTerms plaq β hop t hD hhop hne)
    (isHeight plaq β hop t hf hplaq hhop e) hx m T

/-- **Truncation of the flux of all links.** Let `P` be the projection onto fluxes at most `k + m`
on every link and `U'` the unitary group generated by `P H P`. If `χ_e ≤ χ` for every link and `x`
has flux at most `k` on every link, then for all times `T`
`‖e^{-iTH} x - U'(T) x‖ ≤ (√|E| (χ|T|)^{m+1} / (m+1)! + |E| (χ|T|)^{m+2} / (m+2)!) ‖x‖`. -/
theorem truncation [Fintype E] {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : ∀ e, fluxConstant n plaq β hop t e ≤ χ) {k m : ℕ}
    (hU' : IsGeneratedBy b U' (cutoffEnd b (fun q ↦ ∀ e, f e q ≤ k + m) *
      (D₀ + ∑ a, fluxTerms S τ plaq β hop t a) * cutoffEnd b fun q ↦ ∀ e, f e q ≤ k + m))
    {x : ℓ²(κ, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ f e q ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤ (√(Fintype.card E) * ((χ * |T|) ^ (m + 1) / (m + 1)!) +
      Fintype.card E * ((χ * |T|) ^ (m + 2) / (m + 2)!)) * ‖x‖ :=
  hU.truncation (h.isDiagonalAddTerms plaq β hop t hD hhop hne)
    (fun e ↦ isHeight plaq β hop t hf hplaq hhop e) hχ0
    (fun e ↦ (sum_fluxTermsAt plaq β hop t e).trans_le (hχ e)) hU' hx T

end IsUnitary

end Hamiltonian

/-! ### Tensor products of link and matter spaces -/

section Tensor

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n ℂ} {ML : E → Type*} {MM : V → Type*}
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End ℂ (ML e)))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) [Finite V] [Finite E]
  {XL : E → Type*} {XM : V → Type*} (bM : ∀ v, Module.Basis (XM v) ℂ (MM v))
  (bL : ∀ e, Module.Basis (XL e) ℂ (ML e))

/-- **The product basis** of bases of the matter spaces of the vertices and of the link spaces. -/
def productBasis : Module.Basis ((∀ v, XM v) × (∀ e, XL e)) ℂ
    ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :=
  (Basis.piTensorProduct bM).tensorProduct (Basis.piTensorProduct bL)

omit [DecidableEq V] [DecidableEq E] in
theorem productBasis_apply (q : (∀ v, XM v) × (∀ e, XL e)) :
    productBasis bM bL q =
      (⨂ₜ[ℂ] v, bM v (q.1 v)) ⊗ₜ[ℂ] (⨂ₜ[ℂ] e, bL e (q.2 e)) := by
  rw [productBasis, Module.Basis.tensorProduct_apply, Basis.piTensorProduct_apply,
    Basis.piTensorProduct_apply]

omit [Finite V] [Finite E] in
/-- An operator of one site on a product of basis vectors. -/
theorem siteEnd_tprod_basis {ι : Type*} [DecidableEq ι] {N X : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] (c : ∀ i, Module.Basis (X i) ℂ (N i)) (i : ι)
    (A : Module.End ℂ (N i)) (l : ∀ i, X i) :
    siteEnd i A (⨂ₜ[ℂ] j, c j (l j)) = ((c i).repr (A (c i (l i)))).sum fun m z ↦
      z • ⨂ₜ[ℂ] j, c j (Function.update l i m j) := by
  have h : ∀ m, (fun j ↦ c j (Function.update l i m j)) =
      Function.update (fun j ↦ c j (l j)) i (c i m) := fun m ↦ by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [siteEnd_tprod]
  simp only [h]
  conv_lhs => rw [← (c i).linearCombination_repr (A (c i (l i))), Finsupp.linearCombination_apply]
  rw [Finsupp.sum, Finsupp.sum, MultilinearMap.map_update_sum]
  exact Finset.sum_congr rfl fun m _ ↦ MultilinearMap.map_update_smul _ _ _ _ _

/-- A link operator acts on the link coordinate of the product basis. -/
theorem isFactorAction_linkEmb (e : E) :
    IsFactorAction (productBasis bM bL) (bL e) (fun q ↦ q.2 e)
      (fun q m ↦ (q.1, Function.update q.2 e m))
      ((GaugeSystem.tensor Λ link matter).linkEmb e) where
  coord_upd q m := by simp
  upd_coord q := by simp
  upd_upd q m m' := by simp
  apply_basis A q := by
    rw [productBasis_apply]
    change (⨂ₜ[ℂ] v, bM v (q.1 v)) ⊗ₜ[ℂ] siteEnd e A (⨂ₜ[ℂ] e, bL e (q.2 e)) = _
    rw [siteEnd_tprod_basis, Finsupp.sum, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [TensorProduct.tmul_smul]; dsimp only; rw [productBasis_apply]

/-- A matter operator acts on the matter coordinate of the product basis. -/
theorem isFactorAction_matterEmb (v : V) :
    IsFactorAction (productBasis bM bL) (bM v) (fun q ↦ q.1 v)
      (fun q m ↦ (Function.update q.1 v m, q.2))
      ((GaugeSystem.tensor Λ link matter).matterEmb v) where
  coord_upd q m := by simp
  upd_coord q := by simp
  upd_upd q m m' := by simp
  apply_basis A q := by
    rw [productBasis_apply]
    change siteEnd v A (⨂ₜ[ℂ] v, bM v (q.1 v)) ⊗ₜ[ℂ] (⨂ₜ[ℂ] e, bL e (q.2 e)) = _
    rw [siteEnd_tprod_basis, Finsupp.sum, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← TensorProduct.smul_tmul']; dsimp only; rw [productBasis_apply]

/-- **A tensor product of unitary links and canonical fermion sites is unitary** in the product of
the orthonormal bases of the factors. -/
theorem isUnitary_tensor {τ : ∀ v, Module.End ℂ (MM v)}
    (hU : ∀ e i j, IsAdjoint (bL e) ((link e).U i j) ((link e).Urev j i))
    (hinv : ∀ e, (link e).IsInvertible)
    (hinv' : ∀ e, (link e).Uᵀ * (link e).Urevᵀ = 1 ∧ (link e).Urevᵀ * (link e).Uᵀ = 1)
    (hψ : ∀ v a, IsAdjoint (bM v) ((matter v).ψ a) ((matter v).ψdag a))
    (hτ : ∀ v, IsAdjoint (bM v) (τ v) (τ v)) (hs : ∀ v, (matter v).IsJWString (τ v))
    (hc : ∀ v, (matter v).IsCAR) :
    (GaugeSystem.tensor Λ link matter).IsUnitary τ (productBasis bM bL) where
  link_adjoint e i j := (isFactorAction_linkEmb Λ link matter bM bL e).isAdjoint (hU e i j)
  link_invertible := hinv
  link_transpose e := by
    have h1 : ∀ A B : Matrix n n (Module.End ℂ (ML e)), Aᵀ * Bᵀ = 1 →
        (A.map ((GaugeSystem.tensor Λ link matter).linkEmb e))ᵀ *
          (B.map ((GaugeSystem.tensor Λ link matter).linkEmb e))ᵀ = 1 := fun A B hAB ↦ by
      rw [← Matrix.transpose_map, ← Matrix.transpose_map, ← Matrix.map_mul, hAB,
        Matrix.map_one _ (map_zero _) (map_one _)]
    exact ⟨h1 _ _ (hinv' e).1, h1 _ _ (hinv' e).2⟩
  matter_adjoint v a := (isFactorAction_matterEmb Λ link matter bM bL v).isAdjoint (hψ v a)
  string_adjoint v := (isFactorAction_matterEmb Λ link matter bM bL v).isAdjoint (hτ v)
  string := hs
  car := hc

/-- **The flux of a tensor product of links**: a function of the basis of every link that the link
variable and its reverse raise by at most one. -/
theorem isFluxHeight_tensor {f : ∀ e, XL e → ℕ}
    (hU : ∀ e i j, RaisesBy (bL e) (f e) 1 ((link e).U i j))
    (hU' : ∀ e i j, RaisesBy (bL e) (f e) 1 ((link e).Urev i j)) :
    (GaugeSystem.tensor Λ link matter).IsFluxHeight (productBasis bM bL)
      fun e q ↦ f e (q.2 e) where
  link e e' i j := by
    split_ifs with h
    · subst h
      exact (isFactorAction_linkEmb Λ link matter bM bL e').raisesBy (hU e' i j)
    · exact (isFactorAction_linkEmb Λ link matter bM bL e').raisesBy_zero
        (fun q m ↦ by simp [Function.update_of_ne (Ne.symm h)]) _
  link_rev e e' i j := by
    split_ifs with h
    · subst h
      exact (isFactorAction_linkEmb Λ link matter bM bL e').raisesBy (hU' e' i j)
    · exact (isFactorAction_linkEmb Λ link matter bM bL e').raisesBy_zero
        (fun q m ↦ by simp [Function.update_of_ne (Ne.symm h)]) _
  matter e v a := (isFactorAction_matterEmb Λ link matter bM bL v).raisesBy_zero (fun _ _ ↦ rfl) a

/-- Electric and mass terms diagonal in the bases of the factors are diagonal in the product
basis. -/
theorem sum_linkEmb_add_sum_matterEmb_apply [Fintype V] [Fintype E]
    {A : ∀ e, Module.End ℂ (ML e)} {a : ∀ e, XL e → ℝ}
    (hA : ∀ e m, A e (bL e m) = (a e m : ℂ) • bL e m)
    {B : ∀ v, Module.End ℂ (MM v)} {c : ∀ v, XM v → ℝ}
    (hB : ∀ v m, B v (bM v m) = (c v m : ℂ) • bM v m) (q : (∀ v, XM v) × (∀ e, XL e)) :
    (∑ e, (GaugeSystem.tensor Λ link matter).linkEmb e (A e) +
        ∑ v, (GaugeSystem.tensor Λ link matter).matterEmb v (B v)) (productBasis bM bL q) =
      ((∑ e, a e (q.2 e) + ∑ v, c v (q.1 v) : ℝ) : ℂ) • productBasis bM bL q := by
  rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [(isFactorAction_linkEmb Λ link matter bM bL _).apply_of_eigen (hA _),
    (isFactorAction_matterEmb Λ link matter bM bL _).apply_of_eigen (hB _)]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]
  push_cast; rfl

end Tensor

end GaugeSystem

end LGT

end
