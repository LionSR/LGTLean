/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicCubes
import LGTLean.Gauge.VertexNet
import LGTLean.Gauge.WilsonLineAdjoint
import LGTLean.Net.AncillaLoops
import LGTLean.Reduction.Digital.Hermitian

/-!
# The loop method on the hypercubic torus

The plaquette terms of a lattice gauge theory from the hopping of heavy ancillary fermions, on the
torus `(ℤ/L)^d` with even `L ≥ 6`, for link variables that are unitary matrices of commuting
operators, as those of a compact group in the full link space. The ancillas have `|σ|`
species, each of them with the `N` components of the representation of the links. The species `t`
hops in the plane of two directions `μ_t ≠ ν_t`,
```
H_int = Σ_t ε_t Σ_x (ψ†_{x, t} U_{x, μ_t} ψ_{x + μ_t, t} +
  ψ†_{x, t} U_{x, ν_t} ψ_{x + ν_t, t} + h.c.),
```
and the penalty `λ` counts the ancillas outside their rest sites, those `x` with
`x_{μ_t} ≡ α_t`, `x_{ν_t} ≡ β_t` modulo 2. For any local terms `F` that commute with the occupation
numbers of the ancillas, such as the electric energy and dynamical matter, and with the ancillas at
rest, `P`, there is a unitary `Y` such that `Y (λ N + F + H_int) Y* P` is
```
(F - L^d N Σ_t (ε_t² / λ - 3 ε_t⁴ / λ³) - Σ_t (ε_t⁴ / λ³) Σ_x (Tr U_□(x; μ_t, ν_t) + h.c.)) P
```
up to `2^{-n} · 2 (J₀ + J₁) + (1 / 10) n² (λ₁ / λ)⁴ J₁ + (1 / 10) (λ₁ / λ)² J₀` per site, where
`J₁ = 4 e^{2 κ₀} N Σ_t |ε_t|`, `λ₁ = 60 π e^{-κ'} (J₀ + J₁) / (κ₀ - κ')` and `J₀` is the strength of
`F` (`LGT.GaugeSystem.exists_loopMethod_hypercubic`). No constant depends on `L`. For `F` of
the size `ε⁴ / λ³` of the plaquette term, as in a Kogut–Susskind Hamiltonian, and `n` of the order
of `log (λ / ε)`, the error is smaller than that term by a factor of the order of
`(ε / λ) log² (λ / ε)`.

* With one species for every plane `μ < ν` every plaquette occurs with the coefficient `-ε⁴ / λ³`
  (`LGT.GaugeSystem.exists_loopMethod_planes`).
* With the two species of the source in `d = 2`, at rest at the sites with two even and two odd
  coordinates, the coefficient is `-2 ε⁴ / λ³` (`LGT.GaugeSystem.exists_loopMethod_two_species`),
  the `H_B` of the source.

The constraint `H_C` of the source is `-λ` times the number of ancillas at rest, which differs from
the penalty by `-λ` times the number of ancillas, a conserved quantity.

The rest sites of one species share hops, so that the virtual loops of different ancillas are not
independent; the theorem contains the Pauli principle.

Source: arXiv:1303.5040v3, `Gauge.tex`, lines 1031–1135 (the interaction in lines 1042–1047, the
constraint in lines 1049–1053, the fourth order in lines 1115–1135), for `U(1)` in `d = 2` with the
two species; arXiv:1503.02312, lines 2367–2401, for `SU(N)` with unitary matrices.

**Scope restriction (bounded electric energy):** `F` is a sum of bounded operators, while the
electric energy on the full link space is not bounded. The terms of the third and the fourth order
that contain the electric energy, among them the `δH_E` of the source (lines 1118–1122), are not
computed: they are contained in the error `(1 / 10) (λ₁ / λ)² J₀`. See
`docs/paper-gaps/zcr13_loop_electric_term.tex`.

## Main definitions

* `LGT.GaugeSystem.IsUnitaryLinkMatrix` — the hypotheses on the link variables.
* `LGT.GaugeSystem.ancillaHop` — the hopping term of one species on one link.

## Main results

* `LGT.GaugeSystem.exists_loopMethod_hypercubic`, `LGT.GaugeSystem.exists_loopMethod_planes`,
  `LGT.GaugeSystem.exists_loopMethod_two_species`.
-/

open Finset Matrix ManyBody ManyBody.Potential

noncomputable section

namespace LGT

namespace GaugeSystem

section Lattice

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  [CStarAlgebra 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) {c : Type*} [Fintype c] [DecidableEq c]

/-- **Unitary matrices of commuting link operators**: `u'_e` is a right inverse of `u_e` and
its adjoint as observables, and all the entries of one link commute. -/
structure IsUnitaryLinkMatrix (u u' : ∀ e, Matrix c c (AL e)) : Prop where
  mul_inv : ∀ e, u e * u' e = 1
  star_eq : ∀ e a b, star (S.linkEmb e (u e a b)) = S.linkEmb e (u' e b a)
  commute : ∀ e a b a' b', Commute (u e a b) (u e a' b')
  commute_inv : ∀ e a b a' b', Commute (u e a b) (u' e a' b')

/-- The matrix of observables of the link `e`. -/
def linkMatrixObs (u : ∀ e, Matrix c c (AL e)) (e : E) : Matrix c c 𝒜 :=
  (u e).map (S.linkEmb e)

/-- **The hopping term of the ancillas** of the species `t` on the link `e` from `x` to `y`,
`ψ†_{x, t} u_e ψ_{y, t} + h.c.` -/
def ancillaHop {σ : Type*} [Fintype σ] [DecidableEq σ] {D : G →* Matrix (c × σ) (c × σ) ℂ}
    [LinearOrder V] [Fintype V] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)
    (u : ∀ e, Matrix c c (AL e)) (t : σ) (e : E) : 𝒜 :=
  ((fun a ↦ S.jwCreation τ (Λ.src e) (a, t)) ⬝ᵥ
      (S.linkMatrixObs u e *ᵥ fun b ↦ S.jwAnnihilation τ (Λ.dst e) (b, t))) +
    star ((fun a ↦ S.jwCreation τ (Λ.src e) (a, t)) ⬝ᵥ
      (S.linkMatrixObs u e *ᵥ fun b ↦ S.jwAnnihilation τ (Λ.dst e) (b, t)))

variable {S}

/-- The entries of the link matrices generate a commutative algebra. -/
theorem IsUnitaryLinkMatrix.isMulCommutative {u u' : ∀ e, Matrix c c (AL e)}
    (hu : S.IsUnitaryLinkMatrix u u') : IsMulCommutative (StarAlgebra.adjoin ℂ
      (Set.range fun p : E × c × c ↦ S.linkMatrixObs u p.1 p.2.1 p.2.2)) := by
  have h1 : ∀ e e' a b a' b', Commute (S.linkEmb e (u e a b)) (S.linkEmb e' (u e' a' b')) :=
    fun e e' a b a' b' ↦ by
      by_cases h : e = e'
      · subst h
        exact (hu.commute e a b a' b').map _
      · exact S.link_commute h _ _
  have h2 : ∀ e e' a b a' b', Commute (S.linkEmb e (u e a b)) (star (S.linkEmb e' (u e' a' b'))) :=
    fun e e' a b a' b' ↦ by
      rw [hu.star_eq]
      by_cases h : e = e'
      · subst h
        exact (hu.commute_inv e a b b' a').map _
      · exact S.link_commute h _ _
  refine StarAlgebra.isMulCommutative_adjoin ℂ ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨(h2 p.1 p.1 p.2.1 p.2.2 p.2.1 p.2.2).symm⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ -
    exact h1 p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ -
    exact h2 p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2

/-- **The annihilation operators of the ancillas**: the mode `((x, a), t)` has the component `a` and
the species `t`. -/
def ancilla {σ : Type*} [Fintype σ] [DecidableEq σ] {D : G →* Matrix (c × σ) (c × σ) ℂ}
    [LinearOrder V] [Fintype V] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v) (i : (V × c) × σ) :
    𝒜 :=
  S.jwAnnihilation τ i.1.1 (i.1.2, i.2)

/-- **An invertible link whose variable is a sum of copies** of `u_e`, one for every species of the
ancillas, gives unitary link matrices when its entries commute. -/
theorem isUnitaryLinkMatrix_of_blockDiagonal {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {D : G →* Matrix (c × σ) (c × σ) ℂ} {S : GaugeSystem Λ D AL AM 𝒜}
    {u u' : ∀ e, Matrix c c (AL e)} (hU : ∀ e, (S.link e).U = blockDiagonal fun _ : σ ↦ u e)
    (hU' : ∀ e, (S.link e).Urev = blockDiagonal fun _ : σ ↦ u' e)
    (hinv : ∀ e, (S.link e).IsInvertible) (hadj : S.IsAdjointLink)
    (hc : ∀ e a b a' b', Commute (u e a b) (u e a' b'))
    (hc' : ∀ e a b a' b', Commute (u e a b) (u' e a' b')) : S.IsUnitaryLinkMatrix u u' := by
  obtain ⟨t⟩ := ‹Nonempty σ›
  refine ⟨fun e ↦ ?_, fun e a b ↦ ?_, hc, hc'⟩
  · have h1 := (hinv e).1
    rw [hU, hU', ← blockDiagonal_mul, ← blockDiagonal_one] at h1
    exact congrFun (blockDiagonal_injective h1) t
  · have h1 := hadj e (a, t) (b, t)
    change star (S.linkEmb e ((S.link e).U (a, t) (b, t))) =
      S.linkEmb e ((S.link e).Urev (b, t) (a, t)) at h1
    rwa [hU, hU', blockDiagonal_apply_eq, blockDiagonal_apply_eq] at h1

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}

/-- A product of a creation operator, a link operator and an annihilation operator is localized in
the vertices of the link. -/
theorem jwCreation_mul_linkEmb_mul_jwAnnihilation_mem (hJ : ∀ v, (S.matter v).IsJWString (τ v))
    {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q) {Z : Finset V} {e : E} (he : Λ.linkEnds e ⊆ Z) {x y : V}
    (hx : x ∈ Z) (hy : y ∈ Z) (X : AL e) (a b : n) :
    S.jwCreation τ x a * S.linkEmb e X * S.jwAnnihilation τ y b ∈
      (S.vertexNet (fun v ↦ (hJ v).mul_self) hQ).region Z := by
  rw [← (S.commute_linkEmb_jwCreation e X x a).eq, mul_assoc]
  exact mul_mem (linkEmb_mem_vertexNet _ hQ he X)
    (dressed_mul_dressed_mem_vertexNet _ hQ hx hy ((hJ x).anticomm_ψdag a) ((hJ y).anticomm_ψ b))

/-- The hopping term of the ancillas on a link is localized at the ends of the link. -/
theorem ancillaHop_mem {σ : Type*} [Fintype σ] [DecidableEq σ] {D : G →* Matrix (c × σ) (c × σ) ℂ}
    {S : GaugeSystem Λ D AL AM 𝒜} (hJ : ∀ v, (S.matter v).IsJWString (τ v))
    (hτs : IsSelfAdjointString S τ) (hψ : IsAdjointMatter S) {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q)
    {u u' : ∀ e, Matrix c c (AL e)}
    (hu : ∀ e a b, star (S.linkEmb e (u e a b)) = S.linkEmb e (u' e b a)) (t : σ) (e : E) :
    S.ancillaHop τ u t e ∈ (S.vertexNet (fun v ↦ (hJ v).mul_self) hQ).region (Λ.linkEnds e) := by
  have h1 : Λ.src e ∈ Λ.linkEnds e := by simp [Lattice.linkEnds]
  have h2 : Λ.dst e ∈ Λ.linkEnds e := by simp [Lattice.linkEnds]
  rw [ancillaHop]
  simp only [dotProduct, mulVec, star_sum, mul_sum, linkMatrixObs, map_apply, star_mul, hu,
    star_jwAnnihilation hτs hψ, star_jwCreation hτs hψ, ← mul_assoc]
  exact add_mem
    (sum_mem fun a _ ↦ sum_mem fun b _ ↦
      jwCreation_mul_linkEmb_mul_jwAnnihilation_mem hJ hQ subset_rfl h1 h2 _ _ _)
    (sum_mem fun a _ ↦ sum_mem fun b _ ↦
      jwCreation_mul_linkEmb_mul_jwAnnihilation_mem hJ hQ subset_rfl h2 h1 _ _ _)

/-- The occupation number of an ancilla is localized at its vertex. -/
theorem occupation_ancilla_mem {σ : Type*} [Fintype σ] [DecidableEq σ]
    {D : G →* Matrix (c × σ) (c × σ) ℂ} {S : GaugeSystem Λ D AL AM 𝒜}
    (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hτs : IsSelfAdjointString S τ)
    (hψ : IsAdjointMatter S) {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q) (i : (V × c) × σ) :
    occupation (S.ancilla τ) i ∈ (S.vertexNet (fun v ↦ (hJ v).mul_self) hQ).region {i.1.1} := by
  rw [occupation, ancilla, star_jwAnnihilation hτs hψ]
  exact dressed_mul_dressed_mem_vertexNet _ hQ (mem_singleton_self _) (mem_singleton_self _)
    ((hJ _).anticomm_ψdag _) ((hJ _).anticomm_ψ _)

end Lattice

/-! ### The hypercubic torus -/

attribute [local instance high] LinearOrder.toDecidableEq

variable {L d : ℕ} [NeZero L]

/-- The vertices whose coordinate in the direction `μ` has the parity `α`. -/
def paritySet (hL : 2 ∣ L) (μ : Fin d) (α : ZMod 2) : Finset (Fin d → ZMod L) :=
  {x | ZMod.castHom hL (ZMod 2) (x μ) = α}

omit [NeZero L] in
private theorem add_single_mem [NeZero L] (hL : 2 ∣ L) (μ ν : Fin d) (α : ZMod 2)
    (x : Fin d → ZMod L) : x + Pi.single ν 1 ∈ paritySet hL μ α ↔
      if μ = ν then x ∉ paritySet hL μ α else x ∈ paritySet hL μ α := by
  have h1 : ∀ y β : ZMod 2, y + 1 = β ↔ ¬y = β := by decide
  by_cases h : μ = ν
  · subst h
    simp only [paritySet, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.single_eq_same, map_add,
      map_one, ite_true]
    exact h1 _ _
  · simp only [paritySet, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.single_eq_of_ne h,
      add_zero, h, ite_false]

omit [NeZero L] in
private theorem eq_zero_of_smul_single (hL : 4 < L) {μ ν : Fin d} (hμν : μ ≠ ν) (m n : ℤ)
    (h : m.natAbs + n.natAbs ≤ 4)
    (h0 : m • (Pi.single μ 1 : Fin d → ZMod L) + n • Pi.single ν 1 = 0) : m = 0 ∧ n = 0 := by
  have h1 : ∀ k : ℤ, k.natAbs ≤ 4 → (k : ZMod L) = 0 → k = 0 := fun k hk hk0 ↦ by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk0
    refine Int.eq_zero_of_abs_lt_dvd hk0 ?_
    rw [Int.abs_eq_natAbs]
    omega
  have h2 := congrFun h0 μ
  have h3 := congrFun h0 ν
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν,
    Pi.single_eq_of_ne hμν.symm, smul_zero, add_zero, zero_add, Pi.zero_apply] at h2 h3
  rw [zsmul_eq_mul, mul_one] at h2 h3
  exact ⟨h1 m (by omega) h2, h1 n (by omega) h3⟩

variable {G : Type*} [Group G] {c σ : Type*} [Fintype c] [DecidableEq c] [Fintype σ]
  [DecidableEq σ] [LinearOrder (Fin d → ZMod L)] {D : G →* Matrix (c × σ) (c × σ) ℂ}
  {AL : (Fin d → ZMod L) × Fin d → Type*} {AM : (Fin d → ZMod L) → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [CStarAlgebra 𝒜]
  {S : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜} {τ : ∀ v, AM v}

/-- **The plaquette operator** `Tr (U_{x, μ} U_{x + μ, ν} (U_{x + ν, μ})† (U_{x, ν})†)` of the link
matrices `u`. -/
def plaquetteTrace {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    (S : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜) (u : ∀ e, Matrix c c (AL e))
    (x : Fin d → ZMod L) (μ ν : Fin d) : 𝒜 :=
  (S.linkMatrixObs u (x, μ) * S.linkMatrixObs u (x + Pi.single μ 1, ν) *
    (S.linkMatrixObs u (x + Pi.single ν 1, μ))ᴴ * (S.linkMatrixObs u (x, ν))ᴴ).trace

omit [NeZero L] [LinearOrder (Fin d → ZMod L)] in
/-- **The Wilson loop of a plaquette** is `|σ|` times the plaquette operator of `u` when the link
variable is a sum of `|σ|` copies of `u`. -/
theorem wilsonLoop_eq_smul_plaquetteTrace {u u' : ∀ e, Matrix c c (AL e)}
    (hU : ∀ e, (S.link e).U = blockDiagonal fun _ : σ ↦ u e)
    (hU' : ∀ e, (S.link e).Urev = blockDiagonal fun _ : σ ↦ u' e)
    (hu : ∀ e a b, star (S.linkEmb e (u e a b)) = S.linkEmb e (u' e b a)) (x : Fin d → ZMod L)
    (μ ν : Fin d) : S.wilsonLoop (hypercubicPlaquette x μ ν) =
      Fintype.card σ • S.plaquetteTrace u x μ ν := by
  have h1 : ∀ e, S.U e = blockDiagonal fun _ : σ ↦ S.linkMatrixObs u e := fun e ↦ by
    change ((S.link e).U).map (S.linkEmb e) = _
    rw [hU, blockDiagonal_map _ _ (map_zero _)]
    rfl
  have h2 : ∀ e, S.Urev e = blockDiagonal fun _ : σ ↦ (S.linkMatrixObs u e)ᴴ := fun e ↦ by
    change ((S.link e).Urev).map (S.linkEmb e) = _
    rw [hU', blockDiagonal_map _ _ (map_zero _)]
    congr 1
    ext i a b
    exact (hu e b a).symm
  rw [wilsonLoop, hypercubicPlaquette]
  simp only [wilsonLine_forward, wilsonLine_backward, wilsonLine_cast, wilsonLine_nil, h1, h2,
    Matrix.mul_one, ← blockDiagonal_mul, trace_blockDiagonal, sum_const, card_univ, plaquetteTrace,
    ← Matrix.mul_assoc]

/-- **The rest modes** `((x, a), t)`, those with `x_{μ_t} ≡ α_t` and `x_{ν_t} ≡ β_t` modulo 2. -/
def restModes (c : Type*) [Fintype c] (hL : 2 ∣ L) (μ ν : σ → Fin d) (α β : σ → ZMod 2) :
    Finset (((Fin d → ZMod L) × c) × σ) :=
  {i | i.1.1 ∈ paritySet hL (μ i.2) (α i.2) ∧ i.1.1 ∈ paritySet hL (ν i.2) (β i.2)}

/-- The loop method, for link matrices with entries in the image of a commutative algebra. -/
private theorem exists_loopMethod_aux {u u' : ∀ e, Matrix c c (AL e)}
    {𝒞 : Type*} [CommRing 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞]
    (φ : 𝒞 →⋆ₐ[ℂ] 𝒜) (hφ : ∀ z x a, Commute (φ z) (S.jwAnnihilation τ x a))
    {R : (Fin d → ZMod L) × Fin d → Matrix c c 𝒞} (hR : ∀ e, (R e).map φ = S.linkMatrixObs u e)
    (hRu : ∀ e, R e ∈ unitaryGroup c 𝒞)
    (hus : ∀ e a b, star (S.linkEmb e (u e a b)) = S.linkEmb e (u' e b a)) (hL : 2 ∣ L)
    (hL4 : 4 < L) {μ ν : σ → Fin d} (hμν : ∀ t, μ t ≠ ν t) (α β : σ → ZMod 2)
    (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (hτs : IsSelfAdjointString S τ) (hψ : IsAdjointMatter S)
    {Q : (Fin d → ZMod L) → 𝒜} (hQ : S.IsGaussLaw τ Q) {ι : Type*} [Fintype ι]
    {T : ι → Finset (Fin d → ZMod L)} {f : ι → 𝒜} {κ₀ κ' lam J₀ J₁ : ℝ} {n : ℕ} {ε : σ → ℝ}
    (hfs : star (gather T f) = gather T f) (hfc : ∀ i j, Commute (occupation (S.ancilla τ) j) (f i))
    (hl : 0 < lam) (hf : ∀ i, f i ∈ (S.vertexNet (fun v ↦ (hJ v).mul_self) hQ).region (T i))
    (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 2 ≤ n) (hJ₀ : 0 ≤ J₀)
    (hfJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖f i‖ ≤ J₀)
    (hJ₁ : J₁ = 4 * Real.exp (2 * κ₀) * Fintype.card c * ∑ t, |ε t|)
    (hlam : n * energyScale (J₀ + J₁) κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary 𝒜, ‖Y * (lam • ∑ i ∈ (restModes c hL μ ν α β)ᶜ,
          occupation (S.ancilla τ) i + (∑ i, f i + ∑ t, ∑ x, ε t •
            (ancillaHop S τ u t (x, μ t) + ancillaHop S τ u t (x, ν t)))) * star Y *
            filledProj (S.ancilla τ) (restModes c hL μ ν α β) -
        (∑ i, f i - ((L : ℝ) ^ d * Fintype.card c *
            ∑ t, (ε t ^ 2 / lam - 3 * ε t ^ 4 / lam ^ 3)) • (1 : 𝒜) -
          ∑ t, (ε t ^ 4 / lam ^ 3) • ∑ x, (S.plaquetteTrace u x (μ t) (ν t) +
            star (S.plaquetteTrace u x (μ t) (ν t)))) *
            filledProj (S.ancilla τ) (restModes c hL μ ν α β)‖ ≤
      (L : ℝ) ^ d * ((1 / 2) ^ n * (2 * (J₀ + J₁)) +
        (1 / 10 * n ^ 2 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 4 * J₁ +
          1 / 10 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 2 * J₀)) := by
  have hJ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hJ v).mul_self
  have hst : ∀ i, star (S.ancilla τ i) = S.jwCreation τ i.1.1 (i.1.2, i.2) := fun i ↦
    star_jwAnnihilation hτs hψ _ _
  have hm : IsFermionModes φ.toAlgHom (fun i ↦ star (S.ancilla τ i)) (S.ancilla τ) := by
    refine ⟨fun z x ↦ ?_, fun z x ↦ hφ z _ _, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦
      jwAnnihilation_anticomm _ hJ hc _ _ _ _⟩
    · have h1 := (hφ (star z) x.1.1 (x.1.2, x.2)).star_star
      rw [map_star, star_star] at h1
      exact h1
    · rw [hst, ancilla, jwAnnihilation_jwCreation _ hJ hc]
      refine ite_congr (propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩) (fun _ ↦ rfl) fun _ ↦ rfl
      · obtain ⟨h1, h2⟩ := h
        obtain ⟨h2, h3⟩ := Prod.ext_iff.mp h2
        exact Prod.ext (Prod.ext h1 h2) h3
      · rw [h]
        exact ⟨rfl, rfl⟩
    · rw [hst, hst, jwCreation_anticomm _ hJ hc]
  have hhop : ∀ t x ν', linkHop φ (S.ancilla τ) (Pi.single ν' 1) (R (x, ν')) t x =
      S.ancillaHop τ u t (x, ν') := fun t x ν' ↦ by
    rw [linkHop, oneBody_add, ← star_oneBody, oneBody_linkMatrix, hR]
    simp only [hst]
    rfl
  have hloc : ∀ ν' t x, linkHop φ (S.ancilla τ) (Pi.single ν' 1) (R (x, ν')) t x ∈
      (S.vertexNet hJ2 hQ).region {x, x + Pi.single ν' 1} := fun ν' t x ↦ by
    rw [hhop]
    exact ancillaHop_mem hJ hτs hψ hQ hus t (x, ν')
  have htr : ∀ x t, φ (squareTrace (Pi.single (μ t) 1) (Pi.single (ν t) 1) (fun x ↦ R (x, μ t))
      (fun x ↦ R (x, ν t)) x) = S.plaquetteTrace u x (μ t) (ν t) := fun x t ↦ by
    rw [squareTrace, squareLoop, plaquetteTrace, ← hR, ← hR, ← hR, ← hR]
    simp only [← conjTranspose_map φ (map_star φ), ← Matrix.map_mul, trace, map_sum, diag_apply,
      map_apply]
  have hcard : (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  obtain ⟨Y, hY, h⟩ := hm.exists_loop_effective (e := fun t ↦ Pi.single (μ t) 1)
    (e' := fun t ↦ Pi.single (ν t) 1) (U := fun t x ↦ R (x, μ t)) (U' := fun t x ↦ R (x, ν t))
    (ε := ε) (E := fun t ↦ paritySet hL (μ t) (α t)) (E' := fun t ↦ paritySet hL (ν t) (β t))
    (fun t m n h h0 ↦ eq_zero_of_smul_single hL4 (hμν t) m n h h0) (fun t x ↦ hRu _)
    (fun t x ↦ hRu _) (fun t x ↦ by simp [add_single_mem])
    (fun t x ↦ by simp [add_single_mem, hμν t]) (fun t x ↦ by simp [add_single_mem, (hμν t).symm])
    (fun t x ↦ by simp [add_single_mem]) (occupation_ancilla_mem hJ hτs hψ hQ)
    (fun t x ↦ hloc _ _ _) (fun t x ↦ hloc _ _ _) hfs hfc hl hf hT hκ' hκ hn hJ₀ hfJ hJ₁ hlam
  refine ⟨Y, hY, ?_⟩
  simp only [hhop, htr, hcard, Nat.cast_mul] at h
  have hc : (restModes c hL μ ν α β)ᶜ = ({i | ¬(i.1.1 ∈ paritySet hL (μ i.2) (α i.2) ∧
      i.1.1 ∈ paritySet hL (ν i.2) (β i.2))} : Finset _) := by
    ext i
    simp [restModes]
  rw [hc]
  exact h

/-- **The loop method on the hypercubic torus**, with an error per site independent
of the volume. -/
theorem exists_loopMethod_hypercubic (hL : 2 ∣ L) (hL4 : 4 < L) {μ ν : σ → Fin d}
    (hμν : ∀ t, μ t ≠ ν t) (α β : σ → ZMod 2)
    (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (hτs : IsSelfAdjointString S τ) (hψ : IsAdjointMatter S)
    {u u' : ∀ e, Matrix c c (AL e)} (hu : S.IsUnitaryLinkMatrix u u')
    {Q : (Fin d → ZMod L) → 𝒜} (hQ : S.IsGaussLaw τ Q) {ι : Type*} [Fintype ι]
    {T : ι → Finset (Fin d → ZMod L)} {f : ι → 𝒜} {κ₀ κ' lam J₀ J₁ : ℝ} {n : ℕ} {ε : σ → ℝ}
    (hfs : star (gather T f) = gather T f) (hfc : ∀ i j, Commute (occupation (S.ancilla τ) j) (f i))
    (hl : 0 < lam) (hf : ∀ i, f i ∈ (S.vertexNet (fun v ↦ (hJ v).mul_self) hQ).region (T i))
    (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 2 ≤ n) (hJ₀ : 0 ≤ J₀)
    (hfJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖f i‖ ≤ J₀)
    (hJ₁ : J₁ = 4 * Real.exp (2 * κ₀) * Fintype.card c * ∑ t, |ε t|)
    (hlam : n * energyScale (J₀ + J₁) κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary 𝒜, ‖Y * (lam • ∑ i ∈ (restModes c hL μ ν α β)ᶜ,
          occupation (S.ancilla τ) i + (∑ i, f i + ∑ t, ∑ x, ε t •
            (ancillaHop S τ u t (x, μ t) + ancillaHop S τ u t (x, ν t)))) * star Y *
            filledProj (S.ancilla τ) (restModes c hL μ ν α β) -
        (∑ i, f i - ((L : ℝ) ^ d * Fintype.card c *
            ∑ t, (ε t ^ 2 / lam - 3 * ε t ^ 4 / lam ^ 3)) • (1 : 𝒜) -
          ∑ t, (ε t ^ 4 / lam ^ 3) • ∑ x, (S.plaquetteTrace u x (μ t) (ν t) +
            star (S.plaquetteTrace u x (μ t) (ν t)))) *
            filledProj (S.ancilla τ) (restModes c hL μ ν α β)‖ ≤
      (L : ℝ) ^ d * ((1 / 2) ^ n * (2 * (J₀ + J₁)) +
        (1 / 10 * n ^ 2 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 4 * J₁ +
          1 / 10 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 2 * J₀)) := by
  set 𝒞 : StarSubalgebra ℂ 𝒜 := StarAlgebra.adjoin ℂ
    (Set.range fun p : ((Fin d → ZMod L) × Fin d) × c × c ↦ S.linkMatrixObs u p.1 p.2.1 p.2.2)
  have hcomm : IsMulCommutative 𝒞 := hu.isMulCommutative
  have hle : (𝒞 : Set 𝒜) ⊆ {z | ∀ x a, Commute z (S.jwAnnihilation τ x a)} := fun z hz x a ↦ by
    refine StarAlgebra.adjoin_induction (p := fun z _ ↦ Commute z (S.jwAnnihilation τ x a) ∧
      Commute (star z) (S.jwAnnihilation τ x a)) ?_ ?_ ?_ ?_ ?_ hz |>.1
    · rintro _ ⟨p, rfl⟩
      refine ⟨S.commute_linkEmb_jwAnnihilation _ _ _ _, ?_⟩
      simp only [linkMatrixObs, map_apply, hu.star_eq]
      exact S.commute_linkEmb_jwAnnihilation _ _ _ _
    · exact fun r ↦ ⟨Algebra.commutes r _, by
        rw [← algebraMap_star_comm]
        exact Algebra.commutes _ _⟩
    · exact fun _ _ _ _ h1 h2 ↦ ⟨h1.1.add_left h2.1, by rw [star_add]; exact h1.2.add_left h2.2⟩
    · exact fun _ _ _ _ h1 h2 ↦ ⟨h1.1.mul_left h2.1, by rw [star_mul]; exact h2.2.mul_left h1.2⟩
    · exact fun _ _ h1 ↦ ⟨h1.2, by rw [star_star]; exact h1.1⟩
  have hRu : ∀ e, (Matrix.of fun a b ↦ ⟨S.linkMatrixObs u e a b,
      StarAlgebra.subset_adjoin ℂ _ ⟨(e, a, b), rfl⟩⟩ : Matrix c c 𝒞) *
        (Matrix.of fun a b ↦ ⟨S.linkMatrixObs u e a b,
          StarAlgebra.subset_adjoin ℂ _ ⟨(e, a, b), rfl⟩⟩ : Matrix c c 𝒞)ᴴ = 1 := fun e ↦ by
    ext a b
    have h1 := congrArg (S.linkEmb e) (congrFun (congrFun (hu.mul_inv e) a) b)
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at h1
    refine (map_sum 𝒞.subtype _ _).trans ?_
    simp only [linkMatrixObs, conjTranspose_apply, of_apply, map_apply, map_mul, map_star,
      StarSubalgebra.coe_subtype, hu.star_eq, h1, Matrix.one_apply]
    split_ifs <;> simp
  open scoped IsMulCommutative in
  exact exists_loopMethod_aux 𝒞.subtype (fun z x a ↦ hle z.property x a)
    (R := fun e ↦ Matrix.of fun a b ↦
      ⟨S.linkMatrixObs u e a b, StarAlgebra.subset_adjoin ℂ _ ⟨(e, a, b), rfl⟩⟩) (fun e ↦ rfl)
    (fun e ↦ mem_unitaryGroup_iff.mpr (hRu e))
    hu.star_eq hL hL4 hμν α β hJ hc hτs hψ hQ hfs hfc hl hf hT hκ' hκ hn hJ₀ hfJ hJ₁ hlam

section Species

/-- **Two species in one plane**, at rest at the sites with `x_μ, x_ν` both even and at those with
both odd: every plaquette of the plane has the coefficient `-2 ε⁴ / λ³`. For `d = 2` this is the
`H_B` of arXiv:1303.5040v3, lines 1128–1131, with an error per site. -/
theorem exists_loopMethod_two_species {D : G →* Matrix (c × ZMod 2) (c × ZMod 2) ℂ}
    {S : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜} (hL : 2 ∣ L) (hL4 : 4 < L) {μ ν : Fin d}
    (hμν : μ ≠ ν) (hJ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hτs : IsSelfAdjointString S τ) (hψ : IsAdjointMatter S)
    {u u' : ∀ e, Matrix c c (AL e)} (hu : S.IsUnitaryLinkMatrix u u')
    {Q : (Fin d → ZMod L) → 𝒜} (hQ : S.IsGaussLaw τ Q) {ι : Type*} [Fintype ι]
    {T : ι → Finset (Fin d → ZMod L)} {f : ι → 𝒜} {κ₀ κ' lam J₀ J₁ : ℝ} {n : ℕ} {ε : ℝ}
    (hfs : star (gather T f) = gather T f) (hfc : ∀ i j, Commute (occupation (S.ancilla τ) j) (f i))
    (hl : 0 < lam) (hf : ∀ i, f i ∈ (S.vertexNet (fun v ↦ (hJ v).mul_self) hQ).region (T i))
    (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 2 ≤ n) (hJ₀ : 0 ≤ J₀)
    (hfJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖f i‖ ≤ J₀)
    (hJ₁ : J₁ = 4 * Real.exp (2 * κ₀) * Fintype.card c * (2 * |ε|))
    (hlam : n * energyScale (J₀ + J₁) κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary 𝒜, ‖Y * (lam • ∑ i ∈ (restModes c hL (fun _ : ZMod 2 ↦ μ) (fun _ ↦ ν) id id)ᶜ,
          occupation (S.ancilla τ) i + (∑ i, f i + ε • ∑ t, ∑ x,
            (ancillaHop S τ u t (x, μ) + ancillaHop S τ u t (x, ν)))) * star Y *
            filledProj (S.ancilla τ) (restModes c hL (fun _ : ZMod 2 ↦ μ) (fun _ ↦ ν) id id) -
        (∑ i, f i -
          (2 * (L : ℝ) ^ d * Fintype.card c * (ε ^ 2 / lam - 3 * ε ^ 4 / lam ^ 3)) • (1 : 𝒜) -
          (2 * ε ^ 4 / lam ^ 3) • ∑ x, (S.plaquetteTrace u x μ ν +
            star (S.plaquetteTrace u x μ ν))) *
            filledProj (S.ancilla τ) (restModes c hL (fun _ : ZMod 2 ↦ μ) (fun _ ↦ ν) id id)‖ ≤
      (L : ℝ) ^ d * ((1 / 2) ^ n * (2 * (J₀ + J₁)) +
        (1 / 10 * n ^ 2 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 4 * J₁ +
          1 / 10 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 2 * J₀)) := by
  obtain ⟨Y, hY, h⟩ := exists_loopMethod_hypercubic hL hL4 (μ := fun _ : ZMod 2 ↦ μ)
    (ν := fun _ ↦ ν) (fun _ ↦ hμν) id id hJ hc hτs hψ hu hQ (ε := fun _ ↦ ε) hfs hfc hl hf hT hκ' hκ
    hn hJ₀ hfJ (hJ₁.trans (by simp [ZMod.card])) hlam
  refine ⟨Y, hY, ?_⟩
  have h1 : (2 * (L : ℝ) ^ d * Fintype.card c * (ε ^ 2 / lam - 3 * ε ^ 4 / lam ^ 3)) =
      (L : ℝ) ^ d * Fintype.card c * ∑ _t : ZMod 2, (ε ^ 2 / lam - 3 * ε ^ 4 / lam ^ 3) := by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∀ X : 𝒜, (2 * ε ^ 4 / lam ^ 3) • X = ∑ _t : ZMod 2, (ε ^ 4 / lam ^ 3) • X := fun X ↦ by
    rw [sum_const, card_univ, ZMod.card, two_nsmul, ← add_smul]
    congr 1
    ring
  rw [h1, h2]
  simp only [smul_sum] at h ⊢
  exact h

/-- **One species for every plane `μ < ν`**, all with the same amplitude and at rest at the sites
with `x_μ, x_ν` even: every plaquette has the coefficient `-ε⁴ / λ³`. -/
theorem exists_loopMethod_planes {D : G →* Matrix (c × Plane d) (c × Plane d) ℂ}
    {S : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜} (hL : 2 ∣ L) (hL4 : 4 < L)
    (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (hτs : IsSelfAdjointString S τ) (hψ : IsAdjointMatter S)
    {u u' : ∀ e, Matrix c c (AL e)} (hu : S.IsUnitaryLinkMatrix u u')
    {Q : (Fin d → ZMod L) → 𝒜} (hQ : S.IsGaussLaw τ Q) {ι : Type*} [Fintype ι]
    {T : ι → Finset (Fin d → ZMod L)} {f : ι → 𝒜} {κ₀ κ' lam J₀ J₁ : ℝ} {n : ℕ} {ε : ℝ}
    (hfs : star (gather T f) = gather T f) (hfc : ∀ i j, Commute (occupation (S.ancilla τ) j) (f i))
    (hl : 0 < lam) (hf : ∀ i, f i ∈ (S.vertexNet (fun v ↦ (hJ v).mul_self) hQ).region (T i))
    (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 2 ≤ n) (hJ₀ : 0 ≤ J₀)
    (hfJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖f i‖ ≤ J₀)
    (hJ₁ : J₁ = 4 * Real.exp (2 * κ₀) * Fintype.card c * (d * (d - 1) / 2 * |ε|))
    (hlam : n * energyScale (J₀ + J₁) κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary 𝒜, ‖Y * (lam •
        ∑ i ∈ (restModes c hL (fun t : Plane d ↦ t.val.1) (fun t ↦ t.val.2) 0 0)ᶜ,
          occupation (S.ancilla τ) i + (∑ i, f i + ε • ∑ t : Plane d, ∑ x,
            (ancillaHop S τ u t (x, t.val.1) + ancillaHop S τ u t (x, t.val.2)))) * star Y *
            filledProj (S.ancilla τ)
              (restModes c hL (fun t : Plane d ↦ t.val.1) (fun t ↦ t.val.2) 0 0) -
        (∑ i, f i - ((L : ℝ) ^ d * Fintype.card c * (d * (d - 1) / 2) *
            (ε ^ 2 / lam - 3 * ε ^ 4 / lam ^ 3)) • (1 : 𝒜) -
          (ε ^ 4 / lam ^ 3) • ∑ t : Plane d, ∑ x,
            (S.plaquetteTrace u x t.val.1 t.val.2 + star (S.plaquetteTrace u x t.val.1 t.val.2))) *
            filledProj (S.ancilla τ)
              (restModes c hL (fun t : Plane d ↦ t.val.1) (fun t ↦ t.val.2) 0 0)‖ ≤
      (L : ℝ) ^ d * ((1 / 2) ^ n * (2 * (J₀ + J₁)) +
        (1 / 10 * n ^ 2 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 4 * J₁ +
          1 / 10 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 2 * J₀)) := by
  have hcard : (Fintype.card (Plane d) : ℝ) = d * (d - 1) / 2 := by
    set A : Finset (Fin d × Fin d) := {p | p.1 < p.2} with hA
    set B : Finset (Fin d × Fin d) := {p | p.2 < p.1} with hB
    have h1 : #A = #B :=
      card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) (by simp [hA, hB]) (by simp [hA, hB])
        (by simp) (by simp)
    have h2 : (univ : Finset (Fin d)).offDiag = A ∪ B := by
      ext p
      simp [hA, hB, lt_or_lt_iff_ne]
    have h3 : d * d - d = #A + #B := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun p _ h ↦ h.not_gt), ← h2, offDiag_card,
        card_univ, Fintype.card_fin]
    have h4 : (#A : ℝ) + #A + d = d * d := by
      have := Nat.le_mul_self d
      exact_mod_cast (by omega : #A + #A + d = d * d)
    rw [Fintype.card_subtype]
    linarith
  obtain ⟨Y, hY, h⟩ := exists_loopMethod_hypercubic hL hL4
    (μ := fun t : Plane d ↦ t.val.1) (ν := fun t ↦ t.val.2)
    (fun t ↦ t.property.ne) 0 0 hJ hc hτs hψ hu hQ (ε := fun _ ↦ ε) hfs hfc hl hf hT hκ' hκ
    hn hJ₀ hfJ (hJ₁.trans (by rw [sum_const, card_univ, nsmul_eq_mul, hcard])) hlam
  refine ⟨Y, hY, ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul, hcard, ← mul_assoc] at h
  simp only [smul_sum] at h ⊢
  exact h

end Species

end GaugeSystem

end LGT
