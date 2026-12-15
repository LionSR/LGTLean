/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FlowDecomposition
import LGTLean.Models.FluxMatter.GaussLaw

/-!
# Gauge-invariant operators of the `U(1)` theory with hard-core matter

For the `U(1)` theory with integer flux and hard-core matter on a finite lattice
(`LGT.FluxMatter.system` with the integer pairing), this file proves that **an operator with
finitely many flux transfers commutes with the Gauss law at every vertex if and only if it is a
linear combination of products of Wilson loops and strings after diagonal operators**. A Wilson
loop is `Tr U` along a closed path; a string is the hopping term `ψ†_x U(p) ψ_y` along an open
path `p` from `x` to `y`, a product of link variables bounded by matter operators at its ends;
a diagonal operator is a function of the occupations and the fluxes.

An operator moves the product basis state `|occ, l⟩` to states `|occ', l'⟩`; the flux transfers
are the differences `l' - l`. If the operator commutes with the Gauss laws, the divergence of
`l' - l` is the change `occ' - occ` of the charges. The flux `l' - l` then decomposes into closed
paths and strings running from the vertices where a particle appears to those where one
disappears (`LGT.Lattice.flow_induction`), and the product of the Wilson loops of the closed
paths and the hopping terms of the strings moves `|occ, l⟩` to `|occ', l'⟩`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 807–812: "the
only two possibilities of contracting gauge invariant operators are traces of products of group
elements along closed loops, or along open loops, bounded by two fermionic operators on the
edges". The source asserts the statement, for staggered fermions with the Gauss law of lines
749–760 and 774–806; here the matter is the hard-core boson of `LGT.FluxMatter`, with the Gauss
law `G(v) = D(v) + s(v)` of arXiv:1905.00652v2 (`Gdef`, `GaussG`).

The spanning argument is stated for any generators that realize every allowed transfer up to a
sign (`LGT.FluxMatter.mem_span_closureDiagSet_of_commute_gaussOp`); with the Jordan–Wigner signs
it gives the fermionic statement in `LGTLean.Models.FluxMatter.FermionicInvariantOperators`.

**Scope restriction (abelian flux basis, `U(1)`, finitely many flux transfers):** the statement
is proved for the untruncated `U(1)` theory in the flux basis on a finite lattice, with
hard-core bosonic matter here and fermionic matter in the companion file, for operators with
finitely many flux transfers. The source speaks of general gauge groups and does not restrict
the operators; with dynamical matter and `ℤ_N` fluxes the conclusion fails (the pair string
`ψ†_x U(p) ψ†_y` is gauge invariant for `ℤ_2`), and the generators include junctions of `N`
strings (`LGTLean.Models.FluxMatter.ZNInvariantOperators`). Documented in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.FluxMatter.loopStringSet` — Wilson loops of closed paths and strings along open paths, for
  any flux group.
* `LGT.FluxMatter.diagonalOps` — operators diagonal in the product basis.
* `LGT.FluxMatter.stringDiagSet` — products of loops and strings after diagonal operators.
* `LGT.FluxMatter.closureDiagSet` — products of any generators after diagonal operators, for any
  flux group.

## Main results

* `LGT.FluxMatter.hopping_tensorBasis` — a string moves a particle from its end to its start and
  shifts the fluxes by the flow of its path.
* `LGT.FluxMatter.exists_mem_closure_apply_tensorBasis` — a flux transfer whose divergence is the
  change of the occupations is made by a product of Wilson loops and strings.
* `LGT.FluxMatter.mem_span_closureDiagSet_of_transfer` — the spanning argument for any flux group,
  any set of allowed transfers and any generators realizing every allowed transfer up to a sign.
* `LGT.FluxMatter.mem_span_closureDiagSet_of_commute_gaussOp` — its case for the Gauss law of the
  `U(1)` theory.
* `LGT.FluxMatter.commute_gaussOp_iff_mem_span` — **the gauge-invariant operators with finitely
  many flux transfers are the linear combinations of products of Wilson loops and strings after
  diagonal operators**.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

section Hopping

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-- The hopping term along a path `p` from `x` to `y`: create at `x`, the Wilson line of `p`,
annihilate at `y`. -/
theorem hopping_eq {x y : V} (p : Λ.Path x y) :
    (system χ u hc Λ s).hopping p = (system χ u hc Λ s).matterEmb x (create 𝕜) *
      ((system χ u hc Λ s).wilsonLine p () () *
        (system χ u hc Λ s).matterEmb y (annihilate 𝕜)) := by
  simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
    Finset.sum_singleton]
  rfl

/-- **A string moves a particle from its end to its start**: the hopping term of an open path
`p` from `x` to `y` moves a particle from `y` to `x` and shifts the flux on every link by `u`
times the flow of `p`. -/
theorem hopping_tensorBasis {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) (occ : V → Bool)
    (l : E → F) :
    (system χ u hc Λ s).hopping p (tensorBasis 𝕜 occ l) =
      hopAmp 𝕜 x y occ • tensorBasis 𝕜 (hopCfg x y occ) (fun e ↦ l e + p.flow e • u) := by
  rw [hopping_eq, Module.End.mul_apply, Module.End.mul_apply, annihilate_tensorBasis, map_smul,
    wilsonLine_tensorBasis, map_smul, create_tensorBasis, smul_smul, Function.update_of_ne hxy,
    hopAmp, mul_comm]
  rfl

/-- The Wilson loops of closed paths and the strings `ψ†_x U(p) ψ_y` along open paths `p` from
`x` to `y`, in the abelian theory with hard-core matter. -/
def loopStringSet : Set (Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  {W | ∃ (x : V) (p : Λ.Path x x), W = (system χ u hc Λ s).wilsonLoop p} ∪
    {W | ∃ (x y : V) (p : Λ.Path x y), x ≠ y ∧ W = (system χ u hc Λ s).hopping p}

end Hopping

section Span

/-! ### Diagonal operators and the spanning argument for any flux group -/

variable {𝕜 : Type*} [CommRing 𝕜] {F V E : Type*}

variable (𝕜 F V E) in
/-- The operators diagonal in the product basis: functions of the occupations and the fluxes. -/
def diagonalOps : Set (Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  {D | ∀ occ l, ∃ a : 𝕜, D (tensorBasis 𝕜 occ l) = a • tensorBasis 𝕜 occ l}

/-- The products of elements of the submonoid generated by `S` after operators diagonal in the
product basis. -/
def closureDiagSet (S : Set (Module.End 𝕜 (StateSpace 𝕜 F V E))) :
    Set (Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  {T | ∃ W ∈ Submonoid.closure S, ∃ D ∈ diagonalOps 𝕜 F V E, T = W * D}

/-- **The spanning argument, for any flux group and any set of allowed transfers.** Let `A` be a
set of transfers `(a, u)`, a change `a` of the occupations and a change `u` of the fluxes, and
suppose that for every allowed transfer some product `W` of the generators `S` sends `|occ, l⟩`
to `ε |occ', l + u⟩`, with `ε² = 1`, whenever `occ' - occ = a`. Then every operator with finitely
many flux transfers whose nonzero matrix elements `⟨occ', l'| T |occ, l⟩` all have allowed
transfers `(occ' - occ, l' - l)` is a linear combination of products of generators after
diagonal operators. -/
theorem mem_span_closureDiagSet_of_transfer [AddCommGroup F] [Finite V] [Finite E]
    (S : Set (Module.End 𝕜 (StateSpace 𝕜 F V E))) (A : (V → ℤ) → (E → F) → Prop)
    (hS : ∀ (a : V → ℤ) (u : E → F), A a u → ∃ W ∈ Submonoid.closure S,
      ∀ (occ occ' : V → Bool) (l : E → F),
        (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
        ∃ ε : 𝕜, ε * ε = 1 ∧ W (tensorBasis 𝕜 occ l) = ε • tensorBasis 𝕜 occ' (l + u))
    (T : Module.End 𝕜 (StateSpace 𝕜 F V E)) (U : Finset (E → F))
    (hU : ∀ p q : (V → Bool) × (E → F),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ F)).repr
        (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 → q.2 - p.2 ∈ U)
    (hA : ∀ p q : (V → Bool) × (E → F),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ F)).repr
        (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 →
      A (fun v ↦ (if q.1 v then 1 else 0 : ℤ) - if p.1 v then 1 else 0) (q.2 - p.2)) :
    T ∈ Submodule.span 𝕜 (closureDiagSet S) := by
  classical
  have := Fintype.ofFinite V
  set b := tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ F) with hb
  let n : Bool → ℤ := fun x ↦ if x then 1 else 0
  let τ : (V → Bool) × (E → F) → (V → Bool) × (E → F) → (V → ℤ) × (E → F) :=
    fun p q ↦ (fun v ↦ n (q.1 v) - n (p.1 v), q.2 - p.2)
  let I : Finset (V → ℤ) :=
    Finset.univ.image fun r : (V → Bool) × (V → Bool) ↦ fun v ↦ n (r.2 v) - n (r.1 v)
  have hW : ∀ t : (V → ℤ) × (E → F), ∃ W ∈ Submonoid.closure S,
      ∀ (occ occ' : V → Bool) (l : E → F), ∃ ε : 𝕜, A t.1 t.2 →
        (∀ v, n (occ' v) - n (occ v) = t.1 v) →
        ε * ε = 1 ∧ W (tensorBasis 𝕜 occ l) = ε • tensorBasis 𝕜 occ' (l + t.2) := by
    intro t
    by_cases h : A t.1 t.2
    · obtain ⟨W, hW, hWs⟩ := hS t.1 t.2 h
      refine ⟨W, hW, fun occ occ' l ↦ ?_⟩
      by_cases h' : ∀ v, n (occ' v) - n (occ v) = t.1 v
      · obtain ⟨ε, hε⟩ := hWs occ occ' l h'
        exact ⟨ε, fun _ _ ↦ hε⟩
      · exact ⟨1, fun _ h'' ↦ absurd h'' h'⟩
    · exact ⟨1, Submonoid.one_mem _, fun _ _ _ ↦ ⟨1, fun h' ↦ absurd h' h⟩⟩
  choose W hWmem ε hWspec using hW
  let d : (V → ℤ) × (E → F) → (V → Bool) × (E → F) → 𝕜 := fun t p ↦
    ∑ q ∈ (b.repr (T (b p))).support with τ p q = t, ε t p.1 q.1 p.2 * b.repr (T (b p)) q
  let D : (V → ℤ) × (E → F) → Module.End 𝕜 (StateSpace 𝕜 F V E) := fun t ↦
    b.constr 𝕜 fun p ↦ d t p • b p
  have hD : ∀ t p, D t (b p) = d t p • b p := fun t p ↦ b.constr_basis 𝕜 _ p
  have hTeq : T = ∑ t ∈ I ×ˢ U, W t * D t := by
    refine b.ext fun p ↦ ?_
    rw [LinearMap.sum_apply]
    simp only [Module.End.mul_apply, hD, d, Finset.sum_smul, map_sum, map_smul]
    have hfib : ∀ t ∈ I ×ˢ U, (∑ q ∈ (b.repr (T (b p))).support with τ p q = t,
        (ε t p.1 q.1 p.2 * b.repr (T (b p)) q) • W t (b p)) =
          ∑ q ∈ (b.repr (T (b p))).support with τ p q = t, b.repr (T (b p)) q • b q := by
      intro t _
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨hqs, rfl⟩ := Finset.mem_filter.mp hq
      have hq' : b.repr (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 := by
        rw [← tensorBasisBasis_apply]
        exact Finsupp.mem_support_iff.mp hqs
      obtain ⟨hε, hWq⟩ := hWspec (τ p q) p.1 q.1 p.2 (hA p q hq') fun v ↦ rfl
      rw [tensorBasisBasis_apply, hWq, smul_smul, tensorBasisBasis_apply,
        show p.2 + (τ p q).2 = q.2 by change p.2 + (q.2 - p.2) = q.2; abel]
      congr 1
      rw [mul_right_comm, hε, one_mul]
    rw [Finset.sum_congr rfl hfib, Finset.sum_fiberwise_of_maps_to (g := τ p)]
    · conv_lhs => rw [← b.linearCombination_repr (T (b p))]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    · intro q hq
      have hq' : b.repr (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 := by
        rw [← tensorBasisBasis_apply]
        exact Finsupp.mem_support_iff.mp hq
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(p.1, q.1), Finset.mem_univ _, rfl⟩,
        hU p q hq'⟩
  rw [hTeq]
  refine Submodule.sum_mem _ fun t _ ↦ Submodule.subset_span ⟨W t, hWmem t, D t, ?_, rfl⟩
  intro occ l
  refine ⟨d t (occ, l), ?_⟩
  have := hD t (occ, l)
  rwa [tensorBasisBasis_apply] at this

end Span

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) {V E : Type*}
  [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)

omit [DecidableEq E] in
/-- The Gauss charge is the divergence of the fluxes plus the background charge. -/
theorem gaussCharge_eq_divergence (l : E → ℤ) (v : V) :
    gaussCharge Λ s l v = Λ.divergence l v + s v :=
  rfl

omit [DecidableEq E] in
/-- A hop from `y` to `x` along a path from `x` to `y`, with `y` occupied and `x` empty, keeps the
Gauss charge minus the occupation at every vertex. -/
theorem gaussCharge_hopCfg [DecidableEq E] {x y : V} (hxy : x ≠ y) (p : Λ.Path x y)
    {occ : V → Bool} (hox : occ x = false) (hoy : occ y = true) (l : E → ℤ) (v : V) :
    gaussCharge Λ s (fun e ↦ l e + p.flow e • (1 : ℤ)) v - (if hopCfg x y occ v then 1 else 0) =
      gaussCharge Λ s l v - if occ v then 1 else 0 := by
  simp only [smul_eq_mul, mul_one, gaussCharge_add, p.div_flow]
  by_cases hvx : v = x
  · rw [hvx]
    simp [hopCfg, hxy.symm, hox]
  · by_cases hvy : v = y
    · rw [hvy]
      simp [hopCfg, Function.update_of_ne (Ne.symm hxy), hxy, hoy]
      ring
    · simp [hopCfg, Function.update_of_ne hvx, Function.update_of_ne hvy, Ne.symm hvx,
        Ne.symm hvy]

/-- The products of Wilson loops and strings after diagonal operators. -/
def stringDiagSet : Set (Module.End 𝕜 (StateSpace 𝕜 ℤ V E)) :=
  closureDiagSet (loopStringSet (integerPairing c) 1 (integerPairing_one c) Λ s)

/-- **A flux transfer whose divergence is the change of the charges is made by Wilson loops and
strings.** For a flux `u` of divergence `a`, a product of Wilson loops and strings sends
`|occ, l⟩` to `|occ', l + u⟩` whenever the occupations change by `occ' - occ = a`. -/
theorem exists_mem_closure_apply_tensorBasis [Finite V] (u : E → ℤ) (a : V → ℤ)
    (ha : ∀ v, Λ.divergence u v = a v) :
    ∃ W ∈ Submonoid.closure (loopStringSet (integerPairing c) 1 (integerPairing_one c) Λ s),
      ∀ (occ occ' : V → Bool) (l : E → ℤ),
      (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
      W (tensorBasis 𝕜 occ l) = tensorBasis 𝕜 occ' (l + u) := by
  refine Lattice.flow_induction (Λ := Λ) (P := fun u ↦ ∀ a : V → ℤ,
      (∀ v, Λ.divergence u v = a v) →
      ∃ W ∈ Submonoid.closure (loopStringSet (integerPairing c) 1 (integerPairing_one c) Λ s),
        ∀ (occ occ' : V → Bool) (l : E → ℤ),
        (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
        W (tensorBasis 𝕜 occ l) = tensorBasis 𝕜 occ' (l + u)) ?_ ?_ ?_ u a ha
  · intro a ha
    refine ⟨1, Submonoid.one_mem _, fun occ occ' l h ↦ ?_⟩
    have : occ' = occ := funext fun v ↦ by
      have hv := h v
      rw [← ha v, Lattice.divergence_zero] at hv
      revert hv
      cases occ v <;> cases occ' v <;> simp
    rw [this, add_zero, Module.End.one_apply]
  · intro u x p hp hF ih a ha
    obtain ⟨W, hW, hWs⟩ := ih a fun v ↦ by
      rw [Lattice.divergence_sub, p.divergence_flow, ha v]
      simp
    refine ⟨W * (system (integerPairing c) 1 (integerPairing_one c) Λ s).wilsonLoop p,
      Submonoid.mul_mem _ hW (Submonoid.subset_closure (Or.inl ⟨x, p, rfl⟩)),
      fun occ occ' l h ↦ ?_⟩
    rw [Module.End.mul_apply, wilsonLoop_tensorBasis]
    have hl : (fun e ↦ l e + p.flow e • (1 : ℤ)) = l + p.flow := by
      funext e
      simp
    rw [hl, hWs occ occ' _ h]
    congr 1
    abel
  · intro u x y p hp hF hx hy ih a ha
    have hxy : x ≠ y := by
      rintro rfl
      omega
    obtain ⟨W, hW, hWs⟩ := ih (fun v ↦ a v - ((if x = v then 1 else 0) - if y = v then 1 else 0))
      fun v ↦ by rw [Lattice.divergence_sub, p.divergence_flow, ha v]
    refine ⟨W * (system (integerPairing c) 1 (integerPairing_one c) Λ s).hopping p,
      Submonoid.mul_mem _ hW (Submonoid.subset_closure (Or.inr ⟨x, y, p, hxy, rfl⟩)),
      fun occ occ' l h ↦ ?_⟩
    have hx' := h x
    have hy' := h y
    have hax := ha x
    have hay := ha y
    have hox : occ x = false ∧ occ' x = true ∧ a x = 1 := by
      revert hx'
      cases occ x <;> cases occ' x <;> simp <;> omega
    have hoy : occ y = true ∧ occ' y = false ∧ a y = -1 := by
      revert hy'
      cases occ y <;> cases occ' y <;> simp <;> omega
    rw [Module.End.mul_apply, hopping_tensorBasis _ _ _ _ _ hxy]
    have hamp : hopAmp 𝕜 x y occ = 1 := by
      simp [hopAmp, hox.1, hoy.1]
    have hl : (fun e ↦ l e + p.flow e • (1 : ℤ)) = l + p.flow := by
      funext e
      simp
    rw [hamp, one_smul, hl, hWs (hopCfg x y occ) occ' _ fun v ↦ ?_]
    · congr 1
      abel
    · have hv := h v
      by_cases hvx : v = x
      · rw [hvx]
        simp [hopCfg, hxy.symm, hox.2.1, hox.2.2]
      · by_cases hvy : v = y
        · rw [hvy]
          simp [hopCfg, Function.update_of_ne (Ne.symm hxy), hxy, hoy.2.1, hoy.2.2]
        · simp only [hopCfg, Function.update_of_ne hvx, Function.update_of_ne hvy, Ne.symm hvx,
            Ne.symm hvy, ↓reduceIte]
          omega

/-- An operator moving each product basis state to a multiple of another one commutes with the
Gauss law at `v` when every nonzero multiple keeps the eigenvalue of the Gauss law. -/
theorem commute_gaussOp_of_apply_tensorBasis [Finite V] {H : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)}
    (σ : (V → Bool) × (E → ℤ) → (V → Bool) × (E → ℤ)) (κ : (V → Bool) × (E → ℤ) → 𝕜)
    (hH : ∀ p : (V → Bool) × (E → ℤ),
      H (tensorBasis 𝕜 p.1 p.2) = κ p • tensorBasis 𝕜 (σ p).1 (σ p).2) (v : V)
    (hσ : ∀ p, κ p ≠ 0 → gaussCharge Λ s (σ p).2 v - (if (σ p).1 v then 1 else 0) =
      gaussCharge Λ s p.2 v - if p.1 v then 1 else 0) :
    Commute H (gaussOp c Λ s v) := by
  refine (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).ext fun p ↦ ?_
  simp only [tensorBasisBasis_apply, Module.End.mul_apply, gaussOp_tensorBasis, map_smul, hH,
    smul_smul]
  by_cases h : κ p = 0
  · simp [h]
  · rw [hσ p h, mul_comm]

/-- The generators commute with every Gauss law. -/
theorem commute_gaussOp_of_mem_closure [Finite V] {W : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)}
    (hW : W ∈ Submonoid.closure (loopStringSet (integerPairing c) 1 (integerPairing_one c) Λ s))
    (v : V) :
    Commute W (gaussOp c Λ s v) := by
  induction hW using Submonoid.closure_induction with
  | mem W hW =>
    rcases hW with ⟨x, p, rfl⟩ | ⟨x, y, p, hxy, rfl⟩
    · refine commute_gaussOp_of_apply_tensorBasis c Λ s
        (fun q ↦ (q.1, fun e ↦ q.2 e + p.flow e • (1 : ℤ))) (fun _ ↦ 1)
        (fun q ↦ by rw [wilsonLoop_tensorBasis, one_smul]) v fun q _ ↦ ?_
      simp only [gaussCharge_add_flow]
    · refine commute_gaussOp_of_apply_tensorBasis c Λ s
        (fun q ↦ (hopCfg x y q.1, fun e ↦ q.2 e + p.flow e • (1 : ℤ)))
        (fun q ↦ hopAmp 𝕜 x y q.1)
        (fun q ↦ hopping_tensorBasis _ _ _ _ _ hxy p q.1 q.2) v fun q hq ↦ ?_
      have hoy : q.1 y = true := by
        by_contra h
        simp [hopAmp, h] at hq
      have hox : q.1 x = false := by
        by_contra h
        simp [hopAmp, h] at hq
      exact gaussCharge_hopCfg Λ s hxy p hox hoy q.2 v
  | one => exact Commute.one_left _
  | mul W W' _ _ h h' => exact h.mul_left h'

/-- **Linear combinations of products of Wilson loops and strings after diagonal operators
commute with every Gauss law.** -/
theorem commute_gaussOp_of_mem_span [Finite V] {T : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)}
    (hT : T ∈ Submodule.span 𝕜 (stringDiagSet c Λ s)) (v : V) :
    Commute T (gaussOp c Λ s v) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨W, hW, D, hD, rfl⟩ := hT
    refine (commute_gaussOp_of_mem_closure c Λ s hW v).mul_left ?_
    choose a ha using hD
    exact commute_gaussOp_of_apply_tensorBasis c Λ s id (fun q ↦ a q.1 q.2)
      (fun q ↦ ha q.1 q.2) v fun _ _ ↦ rfl
  | zero => exact Commute.zero_left _
  | add T T' _ _ h h' => exact h.add_left h'
  | smul a T _ h => exact h.smul_left a

/-- A matrix element `⟨q| T |p⟩ ≠ 0` of an operator commuting with every Gauss law changes the
fluxes by a flux whose divergence is the change of the occupations. -/
theorem divergence_sub_of_commute [Finite V] [IsDomain 𝕜] [CharZero 𝕜]
    {T : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)} (hT : ∀ v, Commute T (gaussOp c Λ s v))
    {p q : (V → Bool) × (E → ℤ)}
    (hpq : (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).repr
      (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0) (v : V) :
    Λ.divergence (q.2 - p.2) v = (if q.1 v then 1 else 0) - if p.1 v then 1 else 0 := by
  set b := tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)
  set ev : (V → Bool) × (E → ℤ) → 𝕜 :=
    fun r ↦ ((gaussCharge Λ s r.2 v - if r.1 v then 1 else 0 : ℤ) : 𝕜)
  have hG : ∀ r, gaussOp c Λ s v (b r) = ev r • b r := fun r ↦ by
    rw [tensorBasisBasis_apply]
    exact gaussOp_tensorBasis c Λ s v r.1 r.2
  have h1 := b.repr_apply_eq_mul_of_apply_eq_smul _ ev hG (T (tensorBasis 𝕜 p.1 p.2)) q
  have h2 : gaussOp c Λ s v (T (tensorBasis 𝕜 p.1 p.2)) =
      ev p • T (tensorBasis 𝕜 p.1 p.2) := by
    rw [← Module.End.mul_apply, ← (hT v).eq, Module.End.mul_apply, ← tensorBasisBasis_apply, hG,
      map_smul]
  rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h3 : (ev p - ev q) * b.repr (T (tensorBasis 𝕜 p.1 p.2)) q = 0 := by
    rw [sub_mul, h1, sub_self]
  have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hpq)
  simp only [ev, Int.cast_inj, gaussCharge_eq_divergence] at h4
  rw [Lattice.divergence_sub]
  omega

/-- **The spanning argument, for any generators that realize every allowed transfer up to a
sign.** Suppose that for every flux `u` whose divergence is a change `a` of the charges, some
product `W` of the generators `S` sends `|occ, l⟩` to `ε(occ) |occ', l + u⟩` whenever
`occ' - occ = a`, with `ε(occ)² = 1`. Then every operator with finitely many flux transfers that
commutes with the Gauss laws is a linear combination of products of generators after diagonal
operators. The signs are those of Jordan–Wigner strings for fermionic matter, and one for
hard-core matter. -/
theorem mem_span_closureDiagSet_of_commute_gaussOp [Finite V] [IsDomain 𝕜] [CharZero 𝕜]
    (S : Set (Module.End 𝕜 (StateSpace 𝕜 ℤ V E)))
    (hS : ∀ (u : E → ℤ) (a : V → ℤ), (∀ v, Λ.divergence u v = a v) →
      ∃ W ∈ Submonoid.closure S, ∃ ε : (V → Bool) → 𝕜, ∀ (occ occ' : V → Bool) (l : E → ℤ),
        (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
        ε occ * ε occ = 1 ∧ W (tensorBasis 𝕜 occ l) = ε occ • tensorBasis 𝕜 occ' (l + u))
    (T : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)) (U : Finset (E → ℤ))
    (hU : ∀ p q : (V → Bool) × (E → ℤ),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).repr
        (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 → q.2 - p.2 ∈ U)
    (hT : ∀ v, Commute T (gaussOp c Λ s v)) :
    T ∈ Submodule.span 𝕜 (closureDiagSet S) :=
  mem_span_closureDiagSet_of_transfer S (fun a u ↦ ∀ v, Λ.divergence u v = a v)
    (fun a u ha ↦ let ⟨W, hW, ε, hWs⟩ := hS u a ha
      ⟨W, hW, fun occ occ' l h ↦ ⟨ε occ, hWs occ occ' l h⟩⟩)
    T U hU fun _ _ hpq v ↦ divergence_sub_of_commute c Λ s hT hpq v

/-- **Gauge-invariant operators of the `U(1)` theory with hard-core matter are spanned by Wilson
loops and strings after diagonal operators.** On a finite lattice, an operator with finitely
many flux transfers (the differences `l' - l` of the fluxes of its nonzero matrix elements
`⟨occ', l'| T |occ, l⟩` lie in a finite set `U`) that commutes with the Gauss law at every vertex
is a linear combination of products of Wilson loops of closed paths and strings `ψ†_x U(p) ψ_y`
along open paths, after operators diagonal in the product basis. Source: arXiv:1503.02312v2,
lines 807–812. -/
theorem mem_span_of_commute_gaussOp [Finite V] [IsDomain 𝕜] [CharZero 𝕜]
    (T : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)) (U : Finset (E → ℤ))
    (hU : ∀ p q : (V → Bool) × (E → ℤ),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).repr
        (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 → q.2 - p.2 ∈ U)
    (hT : ∀ v, Commute T (gaussOp c Λ s v)) :
    T ∈ Submodule.span 𝕜 (stringDiagSet c Λ s) :=
  mem_span_closureDiagSet_of_commute_gaussOp c Λ s _ (fun u a ha ↦
    let ⟨W, hW, hWs⟩ := exists_mem_closure_apply_tensorBasis (𝕜 := 𝕜) c Λ s u a ha
    ⟨W, hW, 1, fun occ occ' l h ↦ ⟨mul_one 1, by rw [hWs occ occ' l h, Pi.one_apply, one_smul]⟩⟩)
    T U hU hT

/-- **An operator with finitely many flux transfers commutes with every Gauss law if and only if
it is a linear combination of products of Wilson loops and strings after diagonal
operators.** -/
theorem commute_gaussOp_iff_mem_span [Finite V] [IsDomain 𝕜] [CharZero 𝕜]
    (T : Module.End 𝕜 (StateSpace 𝕜 ℤ V E)) (U : Finset (E → ℤ))
    (hU : ∀ p q : (V → Bool) × (E → ℤ),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).repr
        (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 → q.2 - p.2 ∈ U) :
    (∀ v, Commute T (gaussOp c Λ s v)) ↔ T ∈ Submodule.span 𝕜 (stringDiagSet c Λ s) :=
  ⟨mem_span_of_commute_gaussOp c Λ s T U hU, fun h v ↦ commute_gaussOp_of_mem_span c Λ s h v⟩

end FluxMatter

end LGT
