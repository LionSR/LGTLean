/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StaticCharges
import LGTLean.Models.YangMills.WilsonConjugation

/-!
# The static potential of `SU(N)` is at most linear at every coupling

Let `E₀` be the infimum of the energy `⟨Ψ, H Ψ⟩ / ⟨Ψ, Ψ⟩` of the pure Kogut–Susskind Hamiltonian of
`SU(N)` over the gauge-invariant states, and `E(x, y)` the infimum with a static quark at `x` and a
static antiquark at `y ≠ x`. For every coupling `g² > 0`, on every finite lattice, without
truncation of the link spaces, and for every path `p` from `x` to `y` that follows no link twice,

`E(x, y) ≤ E₀ + (g²/2) (N² - 1)/(2N) |p|`

(`LGT.YangMills.groundEnergy_quarkPair_le`). So **the string tension is at most
`(g²/2) (N² - 1)/(2N)`**, its value at strong coupling
(`LGTLean/Models/YangMills/StaticCharges.lean`), in units of the lattice spacing.

*Proof.* For a gauge-invariant state `ψ` of the pure theory take
`Φ = Σ_{ij} |i⟩_x |j⟩_y W(p)_{ij} ψ`.
The magnetic term commutes with the Wilson line. In the electric energy of a link of `p` the
cross term `Σ_a tr(U⁻¹ T_a U) ⟨ψ, E_a ψ⟩` vanishes because `tr T_a = 0`. So there is an identity,

`⟨Φ, H Φ⟩ / ⟨Φ, Φ⟩ = ⟨ψ, H ψ⟩ / ⟨ψ, ψ⟩ + (g²/2) (N² - 1)/(2N) |p|`

(`LGT.YangMills.latticeInner_pairState_staticHamiltonian`). For an abelian theory the cross term
does not vanish, and `LGTLean/Examples/StringTensionUpper.lean` removes it by charge conjugation.

**Scope restriction (finite lattice, states of finite support):** the energies are infima of the
quadratic form over finite linear combinations of products of representative functions, on a finite
lattice; that they are the bottom of the spectrum of the self-adjoint closure is not formalized. See
`docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1127–1157: the flux string and its energy
at the order zero in the magnetic term. The bound at every coupling is not a statement of the
source.

## Main definitions

* `LGT.YangMills.staticHamiltonian` — the Yang–Mills Hamiltonian with static matter.
* `LGT.YangMills.groundEnergy` — the infimum of the energy over the gauge-invariant states.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

/-! ### The Hamiltonian with static matter -/

section Hamiltonian

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {ι : Type*} [Fintype ι] {P : Type*} [Fintype P]

/-- **The Yang–Mills Hamiltonian with static matter**,
`H = (g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + Tr U_p†)`, on the states of the links and of matter
without dynamics. Source: arXiv:1503.02312v2, `eq:KS_Ham` (line 699) and lines 1127–1137. -/
def staticHamiltonian (T : ι → lieAlgebra D) (g2 : ℂ) (plaq : P → Σ x : V, Λ.Path x x) :
    Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (system Λ matter).electric (fun _ ↦ (g2 / 2) • casimir T) +
    (-(1 / (2 * g2))) • ∑ p, ((system Λ matter).wilsonLoop (plaq p).2 +
      (system Λ matter).wilsonLoop (plaq p).2.reverse)

/-- Without matter this is the Hamiltonian of the pure theory. -/
theorem staticHamiltonian_noMatter [Fintype V] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) (g2 : ℂ) (plaq : P → Σ x : V, Λ.Path x x) :
    staticHamiltonian Λ (noMatter V D) T g2 plaq = hamiltonian Λ hT g2 plaq :=
  (hamiltonian_eq_electric_add Λ hT g2 plaq).symm

/-- The Hamiltonian commutes with the insertion of a state of the matter. -/
theorem staticHamiltonian_insertMatter [Fintype V] (T : ι → lieAlgebra D) (g2 : ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (m : ⨂[ℂ] v, MM v)
    (u : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    staticHamiltonian Λ matter T g2 plaq (insertMatter D E m u) =
      insertMatter D E m (staticHamiltonian Λ (noMatter V D) T g2 plaq u) := by
  simp only [staticHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    electric_insertMatter, wilsonLoop_insertMatter, map_add, map_smul, map_sum]

/-- **The Hamiltonian conjugated by a string**: for traceless generators with `Σ_a T_a T_a = C` and
a path `p` that follows no link twice,
`Σ_{ij} W(p̄)_{ji} H W(p)_{ij} = N (H + (g²/2) C |p|)`, at every coupling. -/
theorem trace_reverse_mul_staticHamiltonian_mul {T : ι → lieAlgebra D} {C : ℂ}
    (hC : ∑ a, (T a).1 * (T a).1 = C • 1) (htr : ∀ a, (T a).1.trace = 0) (g2 : ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length) :
    ((system Λ matter).wilsonLine p.reverse *
      (Matrix.diagonal fun _ ↦ staticHamiltonian Λ matter T g2 plaq) *
      (system Λ matter).wilsonLine p).trace =
      Fintype.card n • (staticHamiltonian Λ matter T g2 plaq + (g2 / 2 * C * p.length) • 1) := by
  let F : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) →ₗ[ℂ]
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
    { toFun := fun X ↦ ((system Λ matter).wilsonLine p.reverse * (Matrix.diagonal fun _ ↦ X) *
        (system Λ matter).wilsonLine p).trace
      map_add' := fun X Y ↦ by
        rw [← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      map_smul' := fun c X ↦ by
        rw [RingHom.id_apply, ← Matrix.trace_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
          ← Matrix.diagonal_smul]
        rfl }
  have hE : F ((system Λ matter).electric fun _ ↦ (g2 / 2) • casimir T) = Fintype.card n •
      ((system Λ matter).electric (fun _ ↦ (g2 / 2) • casimir T) + (g2 / 2 * C * p.length) • 1) :=
    trace_reverse_mul_electric_mul Λ matter hC htr (g2 / 2) p hp
  have hW : ∀ {z : V} (q : Λ.Path z z), F ((system Λ matter).wilsonLoop q) =
      Fintype.card n • (system Λ matter).wilsonLoop q :=
    fun q ↦ trace_reverse_mul_wilsonLoop_mul Λ matter p q
  change F (staticHamiltonian Λ matter T g2 plaq) = _
  rw [staticHamiltonian, map_add, map_smul, map_sum, hE]
  simp only [map_add, hW]
  rw [← Finset.sum_congr rfl fun q _ ↦ nsmul_add _ _ (Fintype.card n), Finset.sum_nsmul,
    smul_comm _ (Fintype.card n), ← nsmul_add]
  congr 1
  abel

end Hamiltonian

/-! ### The energy of the string state -/

section Energy

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (Λ : Lattice V E) (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]

include hD hU

/-- **The energy of the string state on any background, at every coupling**: for traceless
generators with `Σ_a T_a T_a = C` and a path `p` from `x` to `y ≠ x` that follows no
link twice, the string state `Φ` on the state `ψ` of the pure theory satisfies
`⟨Φ, H Φ⟩ = N (⟨ψ, H ψ⟩ + (g²/2) C |p| ⟨ψ, ψ⟩)`, and `⟨Φ, Φ⟩ = N ⟨ψ, ψ⟩`
(`LGT.YangMills.latticeInner_pairState`). -/
theorem latticeInner_pairState_staticHamiltonian {C : ℂ}
    (hC : ∑ a, (T a).1 * (T a).1 = C • 1) (htr : ∀ a, (T a).1.trace = 0) (g2 : ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) {x y : V} (hxy : x ≠ y) (p : Λ.Path x y)
    (hp : p.links.card = p.length) (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (pairBasis n x y) μ (pairState Λ p ψ)
        (staticHamiltonian Λ (quarkPair D x y) T g2 plaq (pairState Λ p ψ)) =
      Fintype.card n * (latticeInner (noMatterBasis V) μ ψ
        (staticHamiltonian Λ (noMatter V D) T g2 plaq ψ) +
          g2 / 2 * C * p.length * latticeInner (noMatterBasis V) μ ψ ψ) := by
  rw [latticeInner_pairState_apply μ hD hU Λ hxy p
    (staticHamiltonian_insertMatter Λ (quarkPair D x y) T g2 plaq) ψ ψ,
    trace_reverse_mul_staticHamiltonian_mul Λ (noMatter V D) hC htr g2 plaq p hp]
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis (T := (Empty.elim : Empty → lieAlgebra D)) μ hD
    hU (fun a ↦ a.elim) fun a ↦ a.elim
  have h1 := latticeInner_eq_basisInner (E := E) (noMatterBasis V) μ hD hU hb
  rw [h1, h1, h1, ← Nat.cast_smul_eq_nsmul ℂ, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_smul, map_add, map_smul, smul_eq_mul,
    smul_eq_mul]

omit [DecidableEq E] in
/-- The scalar product of a nonzero state with itself is positive. -/
theorem re_latticeInner_self_pos {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] {κM : V → Type*} [∀ v, Fintype (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ≠ 0) : 0 < (latticeInner bM μ ψ ψ).re := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis (T := (Empty.elim : Empty → lieAlgebra D)) μ hD
    hU (fun a ↦ a.elim) fun a ↦ a.elim
  have h0 := (latticeInner_self_eq_zero bM μ hD hU).not.2 hψ
  rw [latticeInner_eq_basisInner bM μ hD hU hb, basisInner_self_eq_sum] at h0 ⊢
  rw [Complex.ofReal_re]
  exact lt_of_le_of_ne (by positivity) fun h ↦ h0 (by rw [← h, Complex.ofReal_zero])

omit [Fintype V] [Fintype E] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- **The columns of the parallel transport are isometries**: `Σ_i ‖W(q)_{ij} ψ‖² = ‖ψ‖²`, in a
product basis orthonormal for the Haar measure. -/
theorem sum_basisInner_wilsonLine [Finite V] [Finite E] {MM : V → Type*}
    [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*}
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') {x y : V} (q : Λ.Path x y) (j : n)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ∑ i, basisInner (productBasis bM fun _ : E ↦ b) ((system Λ matter).wilsonLine q i j ψ)
      ((system Λ matter).wilsonLine q i j ψ) =
        basisInner (productBasis bM fun _ : E ↦ b) ψ ψ := by
  rw [Finset.sum_congr rfl fun i _ ↦ isAdjointPair_wilsonLine bM μ hD hU Λ matter hb q i j ψ _,
    ← map_sum]
  have h4 := congrFun (congrFun ((system Λ matter).wilsonLine_reverse_mul
    (fun _ ↦ gaugeLink_isInvertible D) q) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h4
  have h5 := LinearMap.congr_fun h4 ψ
  rw [LinearMap.sum_apply, Module.End.one_apply] at h5
  exact congrArg _ h5

omit [Fintype V] [Fintype E] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- **The entries of the parallel transport are contractions**: `‖W(q)_{ij} ψ‖ ≤ ‖ψ‖`. -/
theorem basisInner_wilsonLine_le [Finite V] [Finite E] {MM : V → Type*}
    [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*}
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') {x y : V} (q : Λ.Path x y)
    (i j : n) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (basisInner (productBasis bM fun _ : E ↦ b) ((system Λ matter).wilsonLine q i j ψ)
      ((system Λ matter).wilsonLine q i j ψ)).re ≤
        (basisInner (productBasis bM fun _ : E ↦ b) ψ ψ).re := by
  rw [← sum_basisInner_wilsonLine Λ μ hD hU matter bM hb q j ψ, Complex.re_sum]
  refine Finset.single_le_sum (f := fun i ↦ (basisInner (productBasis bM fun _ : E ↦ b)
    ((system Λ matter).wilsonLine q i j ψ) ((system Λ matter).wilsonLine q i j ψ)).re)
    (fun i _ ↦ ?_) (Finset.mem_univ i)
  rw [basisInner_self_eq_sum, Complex.ofReal_re]
  positivity

/-- `2 Re ⟨ψ, Tr W ψ⟩ ≤ 2 N ⟨ψ, ψ⟩` for the Wilson loop of a unitary representation. -/
theorem re_latticeInner_wilsonLoop_le {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*}
    [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {x : V} (q : Λ.Path x x)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (latticeInner bM μ ψ (((system Λ matter).wilsonLoop q +
      (system Λ matter).wilsonLoop q.reverse) ψ)).re ≤
      2 * Fintype.card n * (latticeInner bM μ ψ ψ).re := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis (T := (Empty.elim : Empty → lieAlgebra D)) μ hD
    hU (fun a ↦ a.elim) fun a ↦ a.elim
  have hI := latticeInner_eq_basisInner (E := E) bM μ hD hU hb
  set B := productBasis bM fun _ : E ↦ b
  have hpos : ∀ u, 0 ≤ (basisInner B u u).re := fun u ↦ by
    rw [basisInner_self_eq_sum, Complex.ofReal_re]
    positivity
  have hadj := fun i j ↦ isAdjointPair_wilsonLine bM μ hD hU Λ matter hb q i j
  rw [hI, hI]
  have h1 : ∀ i, (basisInner B ψ (((system Λ matter).wilsonLine q i i +
      (system Λ matter).wilsonLine q.reverse i i) ψ)).re ≤ (basisInner B ψ ψ).re +
      (basisInner B ((system Λ matter).wilsonLine q i i ψ)
        ((system Λ matter).wilsonLine q i i ψ)).re := fun i ↦ by
    have h := hpos (ψ - (system Λ matter).wilsonLine q i i ψ)
    rw [LinearMap.add_apply, map_add, ← hadj i i ψ ψ]
    simp only [map_sub, LinearMap.sub_apply, Complex.sub_re] at h
    rw [Complex.add_re]
    linarith
  have h3 : ∀ i, (basisInner B ((system Λ matter).wilsonLine q i i ψ)
      ((system Λ matter).wilsonLine q i i ψ)).re ≤ (basisInner B ψ ψ).re := fun i ↦
    basisInner_wilsonLine_le Λ μ hD hU matter bM hb q i i ψ
  have h4 : (basisInner B ψ (((system Λ matter).wilsonLoop q +
      (system Λ matter).wilsonLoop q.reverse) ψ)).re = ∑ i, (basisInner B ψ
        (((system Λ matter).wilsonLine q i i +
          (system Λ matter).wilsonLine q.reverse i i) ψ)).re := by
    rw [← Complex.re_sum, ← map_sum, ← LinearMap.sum_apply, Finset.sum_add_distrib]
    rfl
  rw [h4]
  refine (Finset.sum_le_sum fun i _ ↦ (h1 i).trans (add_le_add_right (h3 i) _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The Hamiltonian is bounded below**: `⟨ψ, H ψ⟩ ≥ -(N/g²) |P| ⟨ψ, ψ⟩` for `g² > 0`, with `|P|`
the number of plaquettes. -/
theorem neg_mul_le_latticeInner_staticHamiltonian (hT : ∀ a, (T a).1.IsHermitian)
    (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ) {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*}
    [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {g2 : ℝ} (hg : 0 < g2)
    (plaq : P → Σ x : V, Λ.Path x x) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    -(Fintype.card n / g2 * Fintype.card P) * (latticeInner bM μ ψ ψ).re ≤
      (latticeInner bM μ ψ (staticHamiltonian Λ matter T g2 plaq ψ)).re := by
  have hE := (Complex.nonneg_iff.1
    (latticeInner_electric_nonneg bM μ hD hU Λ matter hT h hg.le ψ)).1
  have hW := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦
    re_latticeInner_wilsonLoop_le Λ μ hD hU matter bM (plaq q).2 ψ
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis (T := (Empty.elim : Empty → lieAlgebra D)) μ hD
    hU (fun a ↦ a.elim) fun a ↦ a.elim
  have hI := latticeInner_eq_basisInner (E := E) bM μ hD hU hb
  have hc : (-(1 / (2 * (g2 : ℂ)))) = ((-(1 / (2 * g2)) : ℝ) : ℂ) := by push_cast; ring
  simp only [hI] at hE hW ⊢
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hW
  rw [staticHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_add, map_smul, map_sum, hc, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_sum]
  have h1 := mul_le_mul_of_nonneg_left hW (show 0 ≤ 1 / (2 * g2) by positivity)
  have h2 : ∀ r : ℝ, 1 / (2 * g2) * (Fintype.card P * (2 * Fintype.card n * r)) =
      Fintype.card n / g2 * Fintype.card P * r := fun r ↦ by field_simp
  rw [h2] at h1
  linarith

end Energy

/-! ### The infimum of the energy -/

section Ground

variable {G : Type*} [Group G] [MeasurableSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (Λ : Lattice V E) {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*} [∀ v, Fintype (κM v)]
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (μ : Measure G)

/-- The energies `⟨Ψ, H Ψ⟩ / ⟨Ψ, Ψ⟩` of the nonzero gauge-invariant states. -/
def physicalEnergies (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) : Set ℝ :=
  {t | ∃ Ψ ∈ (system Λ matter).physical, Ψ ≠ 0 ∧
    t = (latticeInner bM μ Ψ (H Ψ)).re / (latticeInner bM μ Ψ Ψ).re}

/-- **The ground-state energy** of a Hamiltonian on the gauge-invariant states: the infimum of the
energies `⟨Ψ, H Ψ⟩ / ⟨Ψ, Ψ⟩` over the finite linear combinations of products of representative
functions. -/
def groundEnergy (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) : ℝ :=
  sInf (physicalEnergies Λ matter bM μ H)

end Ground

section SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] (Λ : Lattice V E) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)} [MeasurableSpace (specialUnitaryGroup n ℂ)]
  [BorelSpace (specialUnitaryGroup n ℂ)] (μ : Measure (specialUnitaryGroup n ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {P : Type*} [Fintype P]

/-- The energies of the gauge-invariant states are bounded below by `-(N/g²) |P|`. -/
theorem neg_mem_lowerBounds_physicalEnergies (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 < g2)
    {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter (specialUnitaryHom n) (Module.End ℂ (MM v))) {κM : V → Type*}
    [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    (plaq : P → Σ x : V, Λ.Path x x) :
    -(Fintype.card n / g2 * Fintype.card P) ∈
      lowerBounds (physicalEnergies Λ matter bM μ (staticHamiltonian Λ matter T g2 plaq)) := by
  rintro _ ⟨Ψ, -, hne, rfl⟩
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_specialUnitary (n := n)
  have hH : staticHamiltonian Λ matter T g2 plaq = staticHamiltonian Λ matter T' g2 plaq := by
    rw [staticHamiltonian, staticHamiltonian, casimir_eq_casimir hT hT']
  rw [hH, le_div_iff₀ (re_latticeInner_self_pos μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup bM hne)]
  exact neg_mul_le_latticeInner_staticHamiltonian Λ μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hTh
    (fun a ↦ exists_isOneParameter_specialUnitary (hTh a)
      ((mem_lieAlgebra_specialUnitary _).1 (T' a).2)) matter bM hg plaq Ψ

/-- **The static potential of `SU(N)` is at most linear, at every coupling**: for `N ≥ 1`, every
`g² > 0`, every finite lattice with any set of plaquettes, and a path `p` from `x` to `y ≠ x` that
follows no link twice, the energy of a static quark at `x` and a static antiquark at `y` satisfies
`E(x, y) ≤ E₀ + (g²/2) (N² - 1)/(2N) |p|`. The link spaces are not truncated. -/
theorem groundEnergy_quarkPair_le [Nonempty n] (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 < g2)
    (plaq : P → Σ x : V, Λ.Path x x) {x y : V} (hxy : x ≠ y) (p : Λ.Path x y)
    (hp : p.links.card = p.length) :
    groundEnergy Λ (quarkPair (specialUnitaryHom n) x y) (pairBasis n x y) μ
        (staticHamiltonian Λ (quarkPair (specialUnitaryHom n) x y) T g2 plaq) ≤
      groundEnergy Λ (noMatter V (specialUnitaryHom n)) (noMatterBasis V) μ
        (hamiltonian Λ hT g2 plaq) + g2 / 2 * fundamentalCasimir n * p.length := by
  rw [← sub_le_iff_le_add, ← staticHamiltonian_noMatter]
  refine le_csInf ⟨_, _, pureVacuum_mem_physical Λ, pureVacuum_ne_zero, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, hne, rfl⟩
  rw [sub_le_iff_le_add]
  have hpos := re_latticeInner_self_pos μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup (noMatterBasis V) hne
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hC := hT.sum_mul_self_specialUnitary
  have hnorm : (latticeInner (pairBasis n x y) μ (pairState Λ p ψ) (pairState Λ p ψ)).re =
      Fintype.card n * (latticeInner (noMatterBasis V) μ ψ ψ).re := by
    rw [latticeInner_pairState μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup Λ
      hxy p]
    exact_mod_cast Complex.re_ofReal_mul (Fintype.card n : ℝ) _
  have henergy := latticeInner_pairState_staticHamiltonian Λ μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hC
    (fun a ↦ (mem_lieAlgebra_specialUnitary _).1 (T a).2) (g2 : ℂ) plaq hxy p hp ψ
  have hc : (g2 : ℂ) / 2 * (((Fintype.card n : ℂ) ^ 2 - 1) / (2 * Fintype.card n)) * p.length =
      ((g2 / 2 * fundamentalCasimir n * p.length : ℝ) : ℂ) := by
    simp [fundamentalCasimir]
  have hcard : (Fintype.card n : ℂ) = ((Fintype.card n : ℝ) : ℂ) := by simp
  rw [hc, hcard] at henergy
  have henergy' := congrArg Complex.re henergy
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul] at henergy'
  refine csInf_le ⟨_, neg_mem_lowerBounds_physicalEnergies Λ μ hT hg _ _ plaq⟩
    ⟨pairState Λ p ψ, pairState_mem_physical Λ hxy p hψ, fun h0 ↦ ?_, ?_⟩
  · rw [h0, (latticeInner_self_eq_zero (E := E) (pairBasis n x y) μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup).2 rfl, Complex.zero_re] at hnorm
    exact (mul_pos hN hpos).ne hnorm
  · rw [henergy', hnorm]
    field_simp

end SpecialUnitary

end YangMills

end LGT

end
