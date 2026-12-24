/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ComplexConjugation
import LGTLean.Models.YangMills.StaticCharges
import LGTLean.Models.YangMills.WilsonConjugation

/-!
# The static potential is at most linear at every coupling

Let `D` be a continuous unitary representation of a compact group whose generators satisfy
`Σ_a T_a T_a = C`. Let `E₀` be the infimum of the energy `⟨Ψ, H Ψ⟩ / ⟨Ψ, Ψ⟩` of the pure
Kogut–Susskind Hamiltonian over the gauge-invariant states, and `E(x, y)` the infimum with a static
quark at `x` and a static antiquark at `y ≠ x`. For every coupling `g² > 0`, on every finite
lattice, without truncation of the link spaces, and for every path `p` from `x` to `y` that follows
no link twice,

`E(x, y) ≤ E₀ + (g²/2) C |p|`

(`LGT.YangMills.groundEnergy_quarkPair_le_of_sum_mul_self`). So **the string tension is at most
`(g²/2) C`**, its value at strong coupling (`LGTLean/Models/YangMills/StaticPotential.lean`), in
units of the lattice spacing. For `SU(N)`, `C = (N² - 1)/(2N)`
(`LGT.YangMills.groundEnergy_quarkPair_le`), and for `U(N)`, `C = N/2`.

*Proof.* For a gauge-invariant state `ψ` of the pure theory take
`Φ = Σ_{ij} |i⟩_x |j⟩_y W(p)_{ij} ψ`.
The magnetic term commutes with the Wilson line. In the electric energy of a link of `p` there is
the cross term `∓2 Σ_a tr(T_a) ⟨ψ, E_a ψ⟩`. For traceless generators it vanishes, and

`⟨Φ, H Φ⟩ / ⟨Φ, Φ⟩ = ⟨ψ, H ψ⟩ / ⟨ψ, ψ⟩ + (g²/2) C |p|`

(`LGT.YangMills.latticeInner_pairState_staticHamiltonian`). In general the cross term changes its
sign if `ψ` is replaced by its complex conjugate, while the energy of `ψ` does not change
(`LGTLean/Models/YangMills/ComplexConjugation.lean`), so that it is not positive for one of the two
states. `LGTLean/Examples/StringTensionUpper.lean` has this argument for an abelian theory.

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
without dynamics. Source: arXiv:1503.02312v2, `eq:KS_Ham` (line 699) and lines 1087–1093. -/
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

/-- **The Hamiltonian conjugated by a string**: for generators with `Σ_a T_a T_a = C` and a path `p`
that follows no link twice, at every coupling,
`Σ_{ij} W(p̄)_{ji} H W(p)_{ij} = N (H + (g²/2) C |p|) + (g²/2) Σ_e s_e E_{tr,e}` with integers `s_e`
that depend on `p` only. -/
theorem exists_trace_reverse_mul_staticHamiltonian_mul {T : ι → lieAlgebra D} {C : ℂ}
    (hC : ∑ a, (T a).val * (T a).val = C • 1) (plaq : P → Σ x : V, Λ.Path x x) {x y : V}
    (p : Λ.Path x y) (hp : p.links.card = p.length) : ∃ s : E → ℤ, ∀ g2 : ℂ,
    ((system Λ matter).wilsonLine p.reverse *
      (Matrix.diagonal fun _ ↦ staticHamiltonian Λ matter T g2 plaq) *
      (system Λ matter).wilsonLine p).trace =
      Fintype.card n • (staticHamiltonian Λ matter T g2 plaq + (g2 / 2 * C * p.length) • 1) +
        ∑ e, (g2 / 2 * s e) • (system Λ matter).linkEmb e (traceField T) := by
  obtain ⟨s, hs⟩ := exists_trace_reverse_mul_electric_mul Λ matter hC p hp
  refine ⟨s, fun g2 ↦ ?_⟩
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
      ((system Λ matter).electric (fun _ ↦ (g2 / 2) • casimir T) + (g2 / 2 * C * p.length) • 1) +
      ∑ e, (g2 / 2 * s e) • (system Λ matter).linkEmb e (traceField T) :=
    hs (g2 / 2)
  have hW : ∀ {z : V} (q : Λ.Path z z), F ((system Λ matter).wilsonLoop q) =
      Fintype.card n • (system Λ matter).wilsonLoop q :=
    fun q ↦ trace_reverse_mul_wilsonLoop_mul Λ matter p q
  change F (staticHamiltonian Λ matter T g2 plaq) = _
  rw [staticHamiltonian, map_add, map_smul, map_sum, hE]
  simp only [map_add, hW]
  rw [← Finset.sum_congr rfl fun q _ ↦ nsmul_add _ _ (Fintype.card n), Finset.sum_nsmul,
    smul_comm _ (Fintype.card n), add_right_comm, ← nsmul_add]
  congr 2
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

/-- **The energy of the string state on any background, at every coupling**: for generators with
`Σ_a T_a T_a = C` and a path `p` from `x` to `y ≠ x` that follows no link twice there are integers
`s_e` such that the string state `Φ` on every state `ψ` of the pure theory satisfies
`⟨Φ, H Φ⟩ = N (⟨ψ, H ψ⟩ + (g²/2) C |p| ⟨ψ, ψ⟩) + (g²/2) Σ_e s_e ⟨ψ, E_{tr,e} ψ⟩`, and
`⟨Φ, Φ⟩ = N ⟨ψ, ψ⟩` (`LGT.YangMills.latticeInner_pairState`). -/
theorem exists_latticeInner_pairState_staticHamiltonian {C : ℂ}
    (hC : ∑ a, (T a).val * (T a).val = C • 1) (plaq : P → Σ x : V, Λ.Path x x)
    {x y : V} (hxy : x ≠ y)
    (p : Λ.Path x y) (hp : p.links.card = p.length) : ∃ s : E → ℤ,
      ∀ (g2 : ℂ) (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
        latticeInner (pairBasis n x y) μ (pairState Λ p ψ)
            (staticHamiltonian Λ (quarkPair D x y) T g2 plaq (pairState Λ p ψ)) =
          Fintype.card n * (latticeInner (noMatterBasis V) μ ψ
            (staticHamiltonian Λ (noMatter V D) T g2 plaq ψ) +
              g2 / 2 * C * p.length * latticeInner (noMatterBasis V) μ ψ ψ) +
          ∑ e, g2 / 2 * s e * latticeInner (noMatterBasis V) μ ψ
            ((system Λ (noMatter V D)).linkEmb e (traceField T) ψ) := by
  obtain ⟨s, hs⟩ := exists_trace_reverse_mul_staticHamiltonian_mul Λ (noMatter V D) hC plaq p hp
  refine ⟨s, fun g2 ψ ↦ ?_⟩
  rw [latticeInner_pairState_apply μ hD hU Λ hxy p
    (staticHamiltonian_insertMatter Λ (quarkPair D x y) T g2 plaq) ψ ψ, hs]
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  have h1 := latticeInner_eq_basisInner (E := E) (noMatterBasis V) μ hD hU hb
  simp only [h1]
  rw [LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum, ← Nat.cast_smul_eq_nsmul ℂ,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_smul,
    map_add, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]

/-- **The energy of the string state for traceless generators**, such as those of `SU(N)`:
`⟨Φ, H Φ⟩ = N (⟨ψ, H ψ⟩ + (g²/2) C |p| ⟨ψ, ψ⟩)`. -/
theorem latticeInner_pairState_staticHamiltonian {C : ℂ}
    (hC : ∑ a, (T a).val * (T a).val = C • 1) (htr : ∀ a, (T a).val.trace = 0) (g2 : ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) {x y : V} (hxy : x ≠ y) (p : Λ.Path x y)
    (hp : p.links.card = p.length) (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (pairBasis n x y) μ (pairState Λ p ψ)
        (staticHamiltonian Λ (quarkPair D x y) T g2 plaq (pairState Λ p ψ)) =
      Fintype.card n * (latticeInner (noMatterBasis V) μ ψ
        (staticHamiltonian Λ (noMatter V D) T g2 plaq ψ) +
          g2 / 2 * C * p.length * latticeInner (noMatterBasis V) μ ψ ψ) := by
  obtain ⟨s, hs⟩ := exists_latticeInner_pairState_staticHamiltonian Λ μ hD hU hC plaq hxy p hp
  rw [hs, Finset.sum_eq_zero fun e _ ↦ ?_, add_zero]
  rw [traceField_eq_zero htr, map_zero, LinearMap.zero_apply, latticeInner_noMatter]
  simp

omit [DecidableEq E] in
/-- The scalar product of a nonzero state with itself is positive. -/
theorem re_latticeInner_self_pos {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] {κM : V → Type*} [∀ v, Fintype (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ≠ 0) : 0 < (latticeInner bM μ ψ ψ).re := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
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
  rw [Finset.sum_congr rfl fun i _ ↦ isAdjoint_wilsonLine bM μ hD hU Λ matter hb q i j ψ _,
    ← map_sum]
  have h4 := congrFun (congrFun ((system Λ matter).wilsonLine_reverse_mul
    (fun _ ↦ gaugeLink_isInvertible D) q) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h4
  have h5 := LinearMap.congr_fun h4 ψ
  rw [LinearMap.sum_apply, one_apply_eq_self] at h5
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
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  have hI := latticeInner_eq_basisInner (E := E) bM μ hD hU hb
  set B := productBasis bM fun _ : E ↦ b
  have hpos : ∀ u, 0 ≤ (basisInner B u u).re := fun u ↦ by
    rw [basisInner_self_eq_sum, Complex.ofReal_re]
    positivity
  have hadj := fun i j ↦ isAdjoint_wilsonLine bM μ hD hU Λ matter hb q i j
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
theorem neg_mul_le_latticeInner_staticHamiltonian (hT : ∀ a, (T a).val.IsHermitian)
    {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*}
    [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {g2 : ℝ} (hg : 0 < g2)
    (plaq : P → Σ x : V, Λ.Path x x) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    -(Fintype.card n / g2 * Fintype.card P) * (latticeInner bM μ ψ ψ).re ≤
      (latticeInner bM μ ψ (staticHamiltonian Λ matter T g2 plaq ψ)).re := by
  have hE := (Complex.nonneg_iff.1
    (latticeInner_electric_nonneg bM μ hD hU Λ matter hT hg.le ψ)).1
  have hW := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦
    re_latticeInner_wilsonLoop_le Λ μ hD hU matter bM (plaq q).2 ψ
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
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

/-- The energies of the gauge-invariant states are bounded below by `-(N/g²) |P|`. -/
theorem neg_mem_lowerBounds_physicalEnergies [TopologicalSpace G] [CompactSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {P : Type*} [Fintype P] {g2 : ℝ} (hg : 0 < g2)
    (plaq : P → Σ x : V, Λ.Path x x) :
    -(Fintype.card n / g2 * Fintype.card P) ∈
      lowerBounds (physicalEnergies Λ matter bM μ (staticHamiltonian Λ matter T g2 plaq)) := by
  rintro _ ⟨Ψ, -, hne, rfl⟩
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hH : staticHamiltonian Λ matter T g2 plaq = staticHamiltonian Λ matter T' g2 plaq := by
    rw [staticHamiltonian, staticHamiltonian, casimir_eq_casimir hT hT']
  rw [hH, le_div_iff₀ (re_latticeInner_self_pos μ hD hU bM hne)]
  exact neg_mul_le_latticeInner_staticHamiltonian Λ μ hD hU hTh matter bM hg plaq Ψ

end Ground

/-! ### The upper bound -/

section Upper

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E) (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {P : Type*} [Fintype P]

include hD hU in
/-- **Conjugation keeps the energy and changes the sign of the electric field**: a gauge-invariant
state `ψ` of the pure theory has a gauge-invariant complex conjugate `ψ'`, the conjugate of `H ψ` is
`H ψ'` for a real coupling, and that of `E_{tr,e} ψ` is `-E_{tr,e} ψ'`. -/
theorem exists_isConjState_physical (hT : ∀ a, (T a).val.IsHermitian) (g2 : ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) {ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ∈ (system Λ (noMatter V D)).physical) :
    ∃ ψ' ∈ (system Λ (noMatter V D)).physical, IsConjState ψ ψ' ∧
      IsConjState (staticHamiltonian Λ (noMatter V D) T g2 plaq ψ)
        (staticHamiltonian Λ (noMatter V D) T g2 plaq ψ') ∧
      ∀ e, IsConjState ((system Λ (noMatter V D)).linkEmb e (traceField T) ψ)
        (-(system Λ (noMatter V D)).linkEmb e (traceField T) ψ') := by
  obtain ⟨ψ', h, hK, hg⟩ := exists_isConjState Λ hU ψ
  have hcas : ∀ f, casimir T (conj hU f) = conj hU (casimir T f) := fun f ↦ by
    simp only [casimir_apply, leftGen_conj hU (hT _), map_neg, neg_neg, conj_sum]
  have htr : ∀ f, (-traceField T) (conj hU f) = conj hU (traceField T f) := fun f ↦ by
    rw [LinearMap.neg_apply, traceField_apply, traceField_apply, conj_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [leftGen_conj hU (hT a), conj_smul, ← trace_conjTranspose, (hT a).eq, smul_neg, neg_neg]
  refine ⟨ψ', h.mem_physical Λ hU hD hg hψ, h, ?_, fun e ↦ ?_⟩
  · have hc : (-(1 / (2 * (g2 : ℂ)))) = ((-(1 / (2 * g2)) : ℝ) : ℂ) := by push_cast; ring
    have hc' : ((g2 : ℂ) / 2) = ((g2 / 2 : ℝ) : ℂ) := by push_cast; ring
    simp only [staticHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      GaugeSystem.electric, map_smul, hc, hc']
    refine (IsConjState.sum fun e _ ↦ (hK e _ _ hcas).real_smul _).add
      ((IsConjState.sum fun q _ ↦ ?_).real_smul _)
    have h1 := (h.wilsonLoop Λ hU (plaq q).2).add (h.wilsonLoop Λ hU (plaq q).2.reverse)
    rwa [Lattice.Path.reverse_reverse, add_comm ((system Λ (noMatter V D)).wilsonLoop
      (plaq q).2.reverse ψ')] at h1
  · have h1 := hK e _ _ htr
    rwa [map_neg, LinearMap.neg_apply] at h1

variable [DecidableEq ι] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

include hD hU in
/-- **The static potential is at most linear, at every coupling**, for a compact gauge group with a
unitary representation of dimension `N ≥ 1` and `Σ_a T_a T_a = C`: for every `g² > 0`, every finite
lattice with any set of plaquettes, and a path `p` from `x` to `y ≠ x` that follows no link twice,
the energy of a static quark at `x` and a static antiquark at `y` satisfies
`E(x, y) ≤ E₀ + (g²/2) C |p|`. The link spaces are not truncated. -/
theorem groundEnergy_quarkPair_le_of_sum_mul_self [Nonempty n] (hT : IsColourBasis T) {C : ℝ}
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) {g2 : ℝ} (hg : 0 < g2)
    (plaq : P → Σ x : V, Λ.Path x x) {x y : V} (hxy : x ≠ y) (p : Λ.Path x y)
    (hp : p.links.card = p.length) :
    groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
        (staticHamiltonian Λ (quarkPair D x y) T g2 plaq) ≤
      groundEnergy Λ (noMatter V D) (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq) +
        g2 / 2 * C * p.length := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hH : staticHamiltonian Λ (noMatter V D) T g2 plaq =
      staticHamiltonian Λ (noMatter V D) T' g2 plaq := by
    rw [staticHamiltonian, staticHamiltonian, casimir_eq_casimir hT hT']
  have hH' : staticHamiltonian Λ (quarkPair D x y) T g2 plaq =
      staticHamiltonian Λ (quarkPair D x y) T' g2 plaq := by
    rw [staticHamiltonian, staticHamiltonian, casimir_eq_casimir hT hT']
  rw [← sub_le_iff_le_add, ← staticHamiltonian_noMatter]
  refine le_csInf ⟨_, _, pureVacuum_mem_physical Λ, pureVacuum_ne_zero, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, hne, rfl⟩
  rw [sub_le_iff_le_add]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨s, hs⟩ := exists_latticeInner_pairState_staticHamiltonian Λ μ hD hU
    ((hT.sum_mul_self_eq_sum hT').trans hC) plaq hxy p hp
  -- the cross term
  set J : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) → ℂ := fun φ ↦
    ∑ e, (g2 : ℂ) / 2 * s e * latticeInner (noMatterBasis V) μ φ
      ((system Λ (noMatter V D)).linkEmb e (traceField T') φ) with hJ
  -- the bound on a state with a cross term that is not positive
  have key : ∀ φ ∈ (system Λ (noMatter V D)).physical, φ ≠ 0 → (J φ).re ≤ 0 →
      groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
        (staticHamiltonian Λ (quarkPair D x y) T g2 plaq) ≤
      (latticeInner (noMatterBasis V) μ φ (staticHamiltonian Λ (noMatter V D) T g2 plaq φ)).re /
        (latticeInner (noMatterBasis V) μ φ φ).re + g2 / 2 * C * p.length := by
    intro φ hφ hφ0 hφJ
    have hpos := re_latticeInner_self_pos μ hD hU (noMatterBasis V) hφ0
    have hnorm : (latticeInner (pairBasis n x y) μ (pairState Λ p φ) (pairState Λ p φ)).re =
        Fintype.card n * (latticeInner (noMatterBasis V) μ φ φ).re := by
      rw [latticeInner_pairState μ hD hU Λ hxy p]
      exact_mod_cast Complex.re_ofReal_mul (Fintype.card n : ℝ) _
    have henergy := congrArg Complex.re (hs g2 φ)
    have hc : (g2 : ℂ) / 2 * (C : ℂ) * p.length = ((g2 / 2 * C * p.length : ℝ) : ℂ) := by simp
    have hcard : (Fintype.card n : ℂ) = ((Fintype.card n : ℝ) : ℂ) := by simp
    rw [Complex.add_re, hc, hcard, Complex.re_ofReal_mul, Complex.add_re,
      Complex.re_ofReal_mul] at henergy
    change _ = _ + (J φ).re at henergy
    refine (csInf_le ⟨_, neg_mem_lowerBounds_physicalEnergies Λ _ _ μ hD hU hT hg plaq⟩
      ⟨pairState Λ p φ, pairState_mem_physical Λ hxy p hφ, fun h0 ↦ ?_, rfl⟩).trans ?_
    · rw [h0, (latticeInner_self_eq_zero (E := E) (pairBasis n x y) μ hD hU).2 rfl,
        Complex.zero_re] at hnorm
      exact (mul_pos hN hpos).ne hnorm
    · rw [hH, hH', henergy, hnorm, div_add' _ _ _ hpos.ne', div_le_div_iff₀ (mul_pos hN hpos) hpos]
      nlinarith
  rcases le_total (J ψ).re 0 with h | h
  · exact key ψ hψ hne h
  · obtain ⟨ψ', hψ', hcj, hcjH, hcjE⟩ := exists_isConjState_physical Λ hD hU hTh g2 plaq hψ
    have h1 := hcj.latticeInner μ hcj
    have h2 := hcj.latticeInner μ hcjH
    rw [← hH] at h2
    have h3 : J ψ' = -star (J ψ) := by
      rw [hJ]
      simp only
      rw [star_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have h4 := hcj.latticeInner μ (hcjE e)
      have h5 : latticeInner (noMatterBasis V) μ ψ'
          (-(system Λ (noMatter V D)).linkEmb e (traceField T') ψ') =
          -latticeInner (noMatterBasis V) μ ψ'
            ((system Λ (noMatter V D)).linkEmb e (traceField T') ψ') := by
        rw [latticeInner_noMatter, latticeInner_noMatter, ← integral_neg]
        simp
      rw [h5, neg_eq_iff_eq_neg] at h4
      rw [h4, star_mul', star_mul']
      simp
    have hne' : ψ' ≠ 0 := fun h0 ↦ by
      have hpos := re_latticeInner_self_pos μ hD hU (noMatterBasis V) hne
      rw [h0, (latticeInner_self_eq_zero (E := E) (noMatterBasis V) μ hD hU).2 rfl] at h1
      rw [← star_star (latticeInner _ _ _ _), ← h1] at hpos
      simp at hpos
    have h6 := key ψ' hψ' hne' (by
      rw [h3, Complex.neg_re]
      exact neg_nonpos.2 h)
    rw [h1, h2] at h6
    exact h6

end Upper

section SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] (Λ : Lattice V E) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)} [MeasurableSpace (specialUnitaryGroup n ℂ)]
  [BorelSpace (specialUnitaryGroup n ℂ)] (μ : Measure (specialUnitaryGroup n ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {P : Type*} [Fintype P]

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
        (hamiltonian Λ hT g2 plaq) + g2 / 2 * fundamentalCasimir n * p.length :=
  groundEnergy_quarkPair_le_of_sum_mul_self Λ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup μ hT hT.sum_mul_self_eq_fundamentalCasimir hg plaq hxy p hp

end SpecialUnitary

end YangMills

end LGT

end
