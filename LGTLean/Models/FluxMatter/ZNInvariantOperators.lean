/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CycleDecomposition
import LGTLean.Models.FluxMatter.GaugeAction
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Gauge-invariant operators of the `ℤ_N` theory with hard-core matter

For the `ℤ_N` gauge theory with dynamical hard-core matter in the flux basis
(`LGT.FluxMatter.system` with fluxes in `ZMod N` and `u = 1`), this file characterizes the
operators commuting with every gauge transformation. Besides the Wilson loops and the strings
`ψ†_x U(p) ψ_y` of the `U(1)` theory there are *junctions*: `N` strings ending at a common vertex,
each starting with a creation operator (`ψ†_{x_1} U(p_1) ⋯ ψ†_{x_N} U(p_N)`) or each ending with an
annihilation operator. A junction changes the number of particles by `N` and carries total flux
`N ≡ 0` into its vertex, so it keeps every Gauss law. For `N = 2` a junction is the pair string
`ψ†_x U(p) ψ†_y`.

**Counterexample.** For `ℤ_2` the pair string `ψ†_x U(p) ψ†_y` along a path between distinct
vertices commutes with every gauge transformation
(`LGT.FluxMatter.commute_gauge_pairCreation`) but is not a linear combination of products of
Wilson loops and strings after diagonal operators (`LGT.FluxMatter.pairCreation_notMem_span`):
those all commute with the total particle number, the pair string does not. More generally no
creation junction lies in that span (`LGT.FluxMatter.creationJunction_notMem_span`).

**Characterization.** For an injective pairing of `ℤ_N` with the gauge group, over a domain, an
operator with finitely many flux transfers commutes with every gauge transformation if and only if
it is a linear combination of products of Wilson loops, strings and junctions of `N` strings after
diagonal operators (`LGT.FluxMatter.commute_gauge_iff_mem_span_zmodInvariantSet`). The proof
realizes every flux transfer `u` whose divergence is the change `a` of the occupations modulo `N`:
strings pair a vertex gaining a particle with one losing a particle in the same component, a
component in which every change has the same sign has at least `N` of them, and `N` of them are
removed by a junction; when all changes vanish the transfer is a cycle and a product of Wilson
loops (`LGT.FluxMatter.exists_mem_closure_apply_tensorBasis_zmod`).

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`. Lines 807–812 state, for
the `U(1)` theory with staggered fermions, that "the only two possibilities of contracting gauge
invariant operators are traces of products of group elements along closed loops, or along open
loops, bounded by two fermionic operators on the edges", and that "the same considerations apply
as well to other lattice gauge theories". The `ℤ_N` section, lines 815–887, treats static charges
only (the Gauss law of lines 869–876) and refers to other work for dynamical matter; it makes no
statement about the gauge-invariant operators of `ℤ_N` with dynamical matter. The
characterization here is therefore an extension, not a formalization of a source statement, and
the counterexample shows that the remark of lines 811–812, read for `ℤ_N` with dynamical matter,
needs the junctions. Documented in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

**Scope restriction (`ℤ_N` flux basis, hard-core bosonic matter, finitely many flux transfers):**
the characterization is proved for the `ℤ_N` theory in the flux basis on a finite lattice with
hard-core bosonic matter, for operators with finitely many flux transfers; nonabelian gauge
groups are not treated. Fermionic matter with Jordan–Wigner signs is treated in
`LGTLean.Models.FluxMatter.ZNFermionicInvariantOperators`. Documented in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.FluxMatter.creationJunction`, `LGT.FluxMatter.annihilationJunction` — strings ending at a
  common vertex, each started by a creation operator, or each ended by an annihilation operator.
* `LGT.FluxMatter.pairCreation` — the pair string `ψ†_x U(p) ψ†_y`.
* `LGT.FluxMatter.numberTotal` — the total particle number.
* `LGT.FluxMatter.zmodInvariantSet` — Wilson loops, strings and junctions of `N` strings.

## Main results

* `LGT.FluxMatter.creationJunction_tensorBasis` — a junction fills its starting vertices and
  shifts the fluxes by the sum of the flows of its paths.
* `LGT.FluxMatter.notMem_span_closureDiagSet_of_particleNumber` — an operator changing the
  particle number is not a combination of generators keeping it.
* `LGT.FluxMatter.creationJunction_notMem_span`, `LGT.FluxMatter.pairCreation_notMem_span` —
  junctions are not combinations of Wilson loops and strings after diagonal operators.
* `LGT.FluxMatter.pairCreation_commute_gauge_and_notMem_span` — **the `ℤ_2` counterexample**.
* `LGT.FluxMatter.exists_mem_closure_apply_tensorBasis_zmod` — every transfer allowed by the
  `ℤ_N` Gauss law is made, up to a sign, by a product of generators.
* `LGT.FluxMatter.commute_gauge_iff_mem_span_zmodInvariantSet` — **the gauge-invariant operators
  of the `ℤ_N` theory with hard-core matter are spanned by Wilson loops, strings and junctions of
  `N` strings after diagonal operators**.
* `LGT.FluxMatter.zmodPairing_injective` — the pairing of `ℤ_N` given by a character taking a
  primitive `N`-th root of unity is injective.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

section Junction

/-! ### Legs and junctions -/

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-- The creation leg `ψ†_x U(p)` of a path `p` from `x` to `j`: the Wilson line of `p` after the
creation of a particle at its start. It carries the charge of the particle to `j`. -/
def creationLeg {x j : V} (p : Λ.Path x j) : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (system χ u hc Λ s).matterEmb x (create 𝕜) * (system χ u hc Λ s).wilsonLine p () ()

/-- The annihilation leg `U(p) ψ_x` of a path `p` from `j` to `x`: the annihilation of a particle
at the end of `p` followed by its Wilson line. -/
def annihilationLeg {j x : V} (p : Λ.Path j x) : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (system χ u hc Λ s).wilsonLine p () () * (system χ u hc Λ s).matterEmb x (annihilate 𝕜)

/-- The creation junction `Π_i ψ†_{x_i} U(p_i)` of paths `p_i` from vertices `x_i` to a common
vertex `j`. For `N` paths and `ℤ_N` fluxes it creates `N` particles, of total charge zero modulo
`N`, joined at `j` by strings: the junction of `N` strings, which for `ℤ_3` is the analogue of a
baryon. -/
def creationJunction {j : V} (legs : List (Σ x : V, Λ.Path x j)) :
    Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (legs.map fun q ↦ creationLeg χ u hc Λ s q.2).prod

/-- The annihilation junction `Π_i U(p_i) ψ_{x_i}` of paths `p_i` from a common vertex `j` to
vertices `x_i`. -/
def annihilationJunction {j : V} (legs : List (Σ x : V, Λ.Path j x)) :
    Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (legs.map fun q ↦ annihilationLeg χ u hc Λ s q.2).prod

/-- The pair creation `ψ†_x U(p) ψ†_y` of a path `p` from `x` to `y`. For `ℤ_2` it is gauge
invariant (`LGT.FluxMatter.isMonomialShift_pairCreation`) and is not a combination of Wilson
loops and strings `ψ†U ψ` (`LGT.FluxMatter.pairCreation_notMem_span`). -/
def pairCreation {x y : V} (p : Λ.Path x y) : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (system χ u hc Λ s).matterEmb x (create 𝕜) *
    ((system χ u hc Λ s).wilsonLine p () () * (system χ u hc Λ s).matterEmb y (create 𝕜))

/-- The pair creation is the creation junction of the legs `p` and the empty path at `y`. -/
theorem pairCreation_eq {x y : V} (p : Λ.Path x y) :
    pairCreation χ u hc Λ s p = creationJunction χ u hc Λ s [⟨x, p⟩, ⟨y, .nil y⟩] := by
  simp only [pairCreation, creationJunction, creationLeg, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, GaugeSystem.wilsonLine_nil, Matrix.one_apply_eq,
    mul_assoc]

theorem creationLeg_tensorBasis {x j : V} (p : Λ.Path x j) (occ : V → Bool) (l : E → F) :
    creationLeg χ u hc Λ s p (tensorBasis 𝕜 occ l) =
      (if occ x then 0 else 1 : 𝕜) •
        tensorBasis 𝕜 (Function.update occ x true) (fun e ↦ l e + p.flow e • u) := by
  rw [creationLeg, Module.End.mul_apply, wilsonLine_tensorBasis, create_tensorBasis]

theorem annihilationLeg_tensorBasis {j x : V} (p : Λ.Path j x) (occ : V → Bool) (l : E → F) :
    annihilationLeg χ u hc Λ s p (tensorBasis 𝕜 occ l) =
      (if occ x then 1 else 0 : 𝕜) •
        tensorBasis 𝕜 (Function.update occ x false) (fun e ↦ l e + p.flow e • u) := by
  rw [annihilationLeg, Module.End.mul_apply, annihilate_tensorBasis, map_smul,
    wilsonLine_tensorBasis]

/-- **The action of a creation junction**: on a state empty at the distinct starts `x_i` of its
paths, it creates a particle at every `x_i` and raises the fluxes by `u` times the sum of the
flows of the paths. -/
theorem creationJunction_tensorBasis {j : V} (legs : List (Σ x : V, Λ.Path x j))
    (hnd : (legs.map Sigma.fst).Nodup) (occ : V → Bool) (hocc : ∀ q ∈ legs, occ q.1 = false)
    (l : E → F) :
    creationJunction χ u hc Λ s legs (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 (fun v ↦ if v ∈ legs.map Sigma.fst then true else occ v)
        (fun e ↦ l e + (legs.map fun q ↦ q.2.flow e).sum • u) := by
  induction legs with
  | nil => simp [creationJunction]
  | cons q legs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [creationJunction, List.map_cons, List.prod_cons, Module.End.mul_apply]
    erw [ih hnd.2 fun q' h ↦ hocc q' (List.mem_cons_of_mem _ h)]
    have hq : (if q.1 ∈ legs.map Sigma.fst then true else occ q.1) = false := by
      simp [hnd.1, hocc q List.mem_cons_self]
    rw [creationLeg_tensorBasis]
    simp only [hq, Bool.false_eq_true, ↓reduceIte, one_smul]
    congr 1
    · funext v
      by_cases hv : v = q.1
      · subst hv
        simp
      · have hmem : v ∈ (q :: legs).map Sigma.fst ↔ v ∈ legs.map Sigma.fst := by simp [hv]
        simp only [hmem, Function.update_of_ne hv]
    · funext e
      simp only [List.map_cons, List.sum_cons, add_smul]
      abel

/-- **The action of an annihilation junction**: on a state occupied at the distinct ends `x_i`
of its paths, it removes the particle at every `x_i` and raises the fluxes by `u` times the sum
of the flows of the paths. -/
theorem annihilationJunction_tensorBasis {j : V} (legs : List (Σ x : V, Λ.Path j x))
    (hnd : (legs.map Sigma.fst).Nodup) (occ : V → Bool) (hocc : ∀ q ∈ legs, occ q.1 = true)
    (l : E → F) :
    annihilationJunction χ u hc Λ s legs (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 (fun v ↦ if v ∈ legs.map Sigma.fst then false else occ v)
        (fun e ↦ l e + (legs.map fun q ↦ q.2.flow e).sum • u) := by
  induction legs with
  | nil => simp [annihilationJunction]
  | cons q legs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [annihilationJunction, List.map_cons, List.prod_cons, Module.End.mul_apply]
    erw [ih hnd.2 fun q' h ↦ hocc q' (List.mem_cons_of_mem _ h)]
    have hq : (if q.1 ∈ legs.map Sigma.fst then false else occ q.1) = true := by
      simp [hnd.1, hocc q List.mem_cons_self]
    rw [annihilationLeg_tensorBasis]
    simp only [hq, ↓reduceIte, one_smul]
    congr 1
    · funext v
      by_cases hv : v = q.1
      · subst hv
        simp
      · have hmem : v ∈ (q :: legs).map Sigma.fst ↔ v ∈ legs.map Sigma.fst := by simp [hv]
        simp only [hmem, Function.update_of_ne hv]
    · funext e
      simp only [List.map_cons, List.sum_cons, add_smul]
      abel

variable [Fintype E]

omit [DecidableEq E] in
/-- The Gauss defect after a change of the occupations and a shift of the fluxes by `u` times the
flow of a path from `x` to `y`. -/
theorem gaussDefect_add_flow [DecidableEq E] {x y : V} (p : Λ.Path x y) (occ occ' : V → Bool)
    (l : E → F) (v : V) :
    gaussDefect u Λ s occ' (fun e ↦ l e + p.flow e • u) v =
      gaussDefect u Λ s occ l v +
        (((if occ' v then 1 else 0) - if occ v then 1 else 0) -
          ((if x = v then 1 else 0) - if y = v then 1 else 0) : ℤ) • u := by
  have h : (fun e ↦ l e + p.flow e • u) = l + fun e ↦ p.flow e • u := rfl
  rw [gaussDefect, gaussDefect, h, Lattice.divergence_add, Lattice.divergence_zsmul_right,
    p.divergence_flow]
  simp only [chargeOf, sub_smul]
  abel

/-- **A creation leg ending at `j` shifts the Gauss defect at `j` by `u`.** -/
theorem isMonomialShift_creationLeg {x j : V} (p : Λ.Path x j) :
    IsMonomialShift (gaussDefects u Λ s) (Pi.single j u)
      (creationLeg χ u hc Λ s p : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  IsMonomialShift.of_apply (fun q ↦ (Function.update q.1 x true, fun e ↦ q.2 e + p.flow e • u))
    (fun q ↦ if q.1 x then 0 else 1) (fun q ↦ creationLeg_tensorBasis χ u hc Λ s p q.1 q.2)
    fun q hq ↦ funext fun v ↦ by
      have hx : q.1 x = false := by
        by_contra h
        simp [h] at hq
      simp only [gaussDefects, Pi.add_apply]
      rw [gaussDefect_add_flow]
      congr 1
      by_cases hvx : v = x
      · subst hvx
        by_cases hvj : v = j
        · subst hvj
          simp [hx]
        · simp [hx, hvj, Ne.symm hvj]
      · by_cases hvj : v = j
        · subst hvj
          simp [Function.update_of_ne hvx, Ne.symm hvx]
        · simp [Function.update_of_ne hvx, Ne.symm hvx, hvj, Ne.symm hvj]

/-- **An annihilation leg starting at `j` shifts the Gauss defect at `j` by `-u`.** -/
theorem isMonomialShift_annihilationLeg {j x : V} (p : Λ.Path j x) :
    IsMonomialShift (gaussDefects u Λ s) (Pi.single j (-u))
      (annihilationLeg χ u hc Λ s p : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  IsMonomialShift.of_apply (fun q ↦ (Function.update q.1 x false, fun e ↦ q.2 e + p.flow e • u))
    (fun q ↦ if q.1 x then 1 else 0) (fun q ↦ annihilationLeg_tensorBasis χ u hc Λ s p q.1 q.2)
    fun q hq ↦ funext fun v ↦ by
      have hx : q.1 x = true := by
        by_contra h
        simp [h] at hq
      simp only [gaussDefects, Pi.add_apply]
      rw [gaussDefect_add_flow]
      congr 1
      by_cases hvx : v = x
      · subst hvx
        by_cases hvj : v = j
        · subst hvj
          simp [hx]
        · simp [hx, hvj, Ne.symm hvj]
      · by_cases hvj : v = j
        · subst hvj
          simp [Function.update_of_ne hvx, Ne.symm hvx]
        · simp [Function.update_of_ne hvx, Ne.symm hvx, hvj, Ne.symm hvj]

/-- **A creation junction of `m` paths with `m • u = 0` keeps the Gauss defects**: for `ℤ_N`
fluxes and `N` paths it commutes with every gauge transformation. -/
theorem isMonomialShift_creationJunction {j : V} (legs : List (Σ x : V, Λ.Path x j))
    (hlen : legs.length • u = 0) :
    IsMonomialShift (gaussDefects u Λ s) 0
      (creationJunction χ u hc Λ s legs : Module.End 𝕜 (StateSpace 𝕜 F V E)) := by
  have h := isMonomialShift_list_prod (legs.map fun q ↦ creationLeg χ u hc Λ s q.2)
    (Q := gaussDefects u Λ s) (δ := Pi.single j u) fun H hH ↦ by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hH
      exact isMonomialShift_creationLeg χ u hc Λ s q.2
  rwa [List.length_map, ← Pi.single_smul, hlen, Pi.single_zero] at h

/-- **An annihilation junction of `m` paths with `m • u = 0` keeps the Gauss defects.** -/
theorem isMonomialShift_annihilationJunction {j : V} (legs : List (Σ x : V, Λ.Path j x))
    (hlen : legs.length • u = 0) :
    IsMonomialShift (gaussDefects u Λ s) 0
      (annihilationJunction χ u hc Λ s legs : Module.End 𝕜 (StateSpace 𝕜 F V E)) := by
  have h := isMonomialShift_list_prod (legs.map fun q ↦ annihilationLeg χ u hc Λ s q.2)
    (Q := gaussDefects u Λ s) (δ := Pi.single j (-u)) fun H hH ↦ by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hH
      exact isMonomialShift_annihilationLeg χ u hc Λ s q.2
  rwa [List.length_map, ← Pi.single_smul, smul_neg, hlen, neg_zero, Pi.single_zero] at h

/-- **For `2 • u = 0`, the pair creation `ψ†_x U(p) ψ†_y` keeps the Gauss defects**: for `ℤ_2`
fluxes it commutes with every gauge transformation. -/
theorem isMonomialShift_pairCreation {x y : V} (p : Λ.Path x y) (hu : 2 • u = 0) :
    IsMonomialShift (gaussDefects u Λ s) 0
      (pairCreation χ u hc Λ s p : Module.End 𝕜 (StateSpace 𝕜 F V E)) := by
  rw [pairCreation_eq]
  exact isMonomialShift_creationJunction χ u hc Λ s _ hu

end Junction

section Number

/-! ### The particle number and the counterexample -/

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] (Λ : Lattice V E) (s : V → ℤ)

/-- The particle number `Σ_v n_v` of a product basis state. -/
def particleNumber (p : (V → Bool) × (E → F)) : ℤ :=
  ∑ v, if p.1 v then 1 else 0

/-- The total particle number `Σ_v n_v`. -/
def numberTotal : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  ∑ v, (system χ u hc Λ s).matterEmb v (number 𝕜)

theorem numberTotal_tensorBasis (p : (V → Bool) × (E → F)) :
    numberTotal χ u hc Λ s (tensorBasis 𝕜 p.1 p.2) =
      ((particleNumber p : ℤ) : 𝕜) • tensorBasis 𝕜 p.1 p.2 := by
  simp only [numberTotal, LinearMap.sum_apply, number_tensorBasis, particleNumber, Int.cast_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- A Wilson loop keeps the particle number. -/
theorem isMonomialShift_particleNumber_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsMonomialShift (particleNumber : (V → Bool) × (E → F) → ℤ) 0
      ((system χ u hc Λ s).wilsonLoop p : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  IsMonomialShift.of_apply (fun q ↦ (q.1, fun e ↦ q.2 e + p.flow e • u)) (fun _ ↦ 1)
    (fun q ↦ by rw [wilsonLoop_tensorBasis, one_smul]) fun q _ ↦ (add_zero _).symm

/-- A string `ψ†_x U(p) ψ_y` keeps the particle number. -/
theorem isMonomialShift_particleNumber_hopping {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    IsMonomialShift (particleNumber : (V → Bool) × (E → F) → ℤ) 0
      ((system χ u hc Λ s).hopping p : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  IsMonomialShift.of_apply (fun q ↦ (hopCfg x y q.1, fun e ↦ q.2 e + p.flow e • u))
    (fun q ↦ hopAmp 𝕜 x y q.1) (fun q ↦ hopping_tensorBasis χ u hc Λ s hxy p q.1 q.2)
    fun q hq ↦ by
      have hoy : q.1 y = true := by
        by_contra h
        simp [hopAmp, h] at hq
      have hox : q.1 x = false := by
        by_contra h
        simp [hopAmp, h] at hq
      have h : ∀ v, (if hopCfg x y q.1 v then 1 else 0 : ℤ) =
          (if q.1 v then 1 else 0) + ((if v = x then 1 else 0) - if v = y then 1 else 0) := by
        intro v
        by_cases hvx : v = x
        · subst hvx
          simp [hopCfg, hxy, hox]
        · by_cases hvy : v = y
          · subst hvy
            simp [hopCfg, hvx, hoy]
          · simp [hopCfg, hvx, hvy]
      simp only [particleNumber, h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, add_zero]

/-- Wilson loops and strings `ψ†_x U(p) ψ_y` keep the particle number. -/
theorem isMonomialShift_particleNumber_of_mem_loopStringSet
    {W : Module.End 𝕜 (StateSpace 𝕜 F V E)} (hW : W ∈ loopStringSet χ u hc Λ s) :
    IsMonomialShift (particleNumber : (V → Bool) × (E → F) → ℤ) 0 W := by
  rcases hW with ⟨x, p, rfl⟩ | ⟨x, y, p, hxy, rfl⟩
  · exact isMonomialShift_particleNumber_wilsonLoop χ u hc Λ s p
  · exact isMonomialShift_particleNumber_hopping χ u hc Λ s hxy p

/-- Linear combinations of products of Wilson loops and strings `ψ†U ψ` after diagonal operators
commute with the total particle number. -/
theorem commute_numberTotal_of_mem_span [Finite E] {T : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (hT : T ∈ Submodule.span 𝕜 (closureDiagSet (loopStringSet χ u hc Λ s))) :
    Commute T (numberTotal χ u hc Λ s) :=
  commute_of_mem_span_closureDiagSet
    (fun _ hW ↦ isMonomialShift_particleNumber_of_mem_loopStringSet χ u hc Λ s hW) hT
    (fun m : ℤ ↦ (m : 𝕜)) (numberTotal_tensorBasis χ u hc Λ s)

omit [AddCommGroup F] [DecidableEq V] [DecidableEq E] in
/-- **An operator changing the particle number is not a combination of generators keeping it.**
Over a ring of characteristic zero, if the generators `S` keep the particle number and `H` sends a
product basis state to a unit multiple of a product basis state with a different particle number,
then `H` is not a linear combination of products of generators after diagonal operators. -/
theorem notMem_span_closureDiagSet_of_particleNumber [Finite E] [CharZero 𝕜]
    {S : Set (Module.End 𝕜 (StateSpace 𝕜 F V E))}
    (hS : ∀ W ∈ S, IsMonomialShift (particleNumber : (V → Bool) × (E → F) → ℤ) 0 W)
    {H : Module.End 𝕜 (StateSpace 𝕜 F V E)} {p q : (V → Bool) × (E → F)} {κ : 𝕜}
    (hκ : IsUnit κ) (hH : H (tensorBasis 𝕜 p.1 p.2) = κ • tensorBasis 𝕜 q.1 q.2)
    (hpq : particleNumber q ≠ particleNumber p) :
    H ∉ Submodule.span 𝕜 (closureDiagSet S) := by
  intro hT
  have hD : ∀ r : (V → Bool) × (E → F),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ F)).constr 𝕜
          (fun r ↦ ((particleNumber r : ℤ) : 𝕜) • tensorBasisBasis 𝕜 _ _ r)
          (tensorBasis 𝕜 r.1 r.2) =
        ((particleNumber r : ℤ) : 𝕜) • tensorBasis 𝕜 r.1 r.2 := fun r ↦ by
    rw [← tensorBasisBasis_apply, Module.Basis.constr_basis]
  have key := congrArg (fun A : Module.End 𝕜 (StateSpace 𝕜 F V E) ↦
    (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ F)).repr
      (A (tensorBasis 𝕜 p.1 p.2)) q)
    (commute_of_mem_span_closureDiagSet hS hT (fun m : ℤ ↦ (m : 𝕜)) hD).eq
  simp only [Module.End.mul_apply, hD, map_smul, hH] at key
  rw [← tensorBasisBasis_apply q] at key
  simp only [Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one] at key
  have h0 : κ * ((particleNumber q - particleNumber p : ℤ) : 𝕜) = 0 := by
    rw [Int.cast_sub, mul_sub, ← key, mul_comm, sub_self]
  rw [hκ.mul_right_eq_zero, Int.cast_eq_zero, sub_eq_zero] at h0
  exact hpq h0

/-- The particle number of the state created by a creation junction from the empty state with
zero fluxes: the number of its paths. -/
theorem particleNumber_creationJunction {j : V} (legs : List (Σ x : V, Λ.Path x j))
    (hnd : (legs.map Sigma.fst).Nodup) :
    particleNumber ((fun v ↦ if v ∈ legs.map Sigma.fst then true else (fun _ : V ↦ false) v),
      fun e ↦ (0 : E → F) e + (legs.map fun q ↦ q.2.flow e).sum • u) = legs.length := by
  have h : ∀ v, (if (if v ∈ legs.map Sigma.fst then true else false) then (1 : ℤ) else 0) =
      if v ∈ (legs.map Sigma.fst).toFinset then 1 else 0 := fun v ↦ by
    by_cases hv : v ∈ legs.map Sigma.fst <;> simp [hv]
  rw [particleNumber, Finset.sum_congr rfl fun v _ ↦ h v, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, List.toFinset_card_of_nodup hnd,
    List.length_map]

omit [Fintype V] in
/-- **A creation junction is not a combination of Wilson loops and strings `ψ†U ψ`.** Over a ring
of characteristic zero, the creation junction of a nonempty list of paths with distinct starts is
not a linear combination of products of Wilson loops and strings `ψ†_x U(p) ψ_y` after diagonal
operators: those commute with the total particle number, and the junction raises it by the number
of its paths. -/
theorem creationJunction_notMem_span [Finite V] [Finite E] [CharZero 𝕜] {j : V}
    (legs : List (Σ x : V, Λ.Path x j)) (hnd : (legs.map Sigma.fst).Nodup) (hne : legs ≠ []) :
    creationJunction χ u hc Λ s legs ∉
      Submodule.span 𝕜 (closureDiagSet (loopStringSet χ u hc Λ s)) := by
  have := Fintype.ofFinite V
  refine notMem_span_closureDiagSet_of_particleNumber
    (fun W hW ↦ isMonomialShift_particleNumber_of_mem_loopStringSet χ u hc Λ s hW) isUnit_one
    (p := (fun _ ↦ false, 0))
    (q := (fun v ↦ if v ∈ legs.map Sigma.fst then true else (fun _ : V ↦ false) v,
      fun e ↦ (0 : E → F) e + (legs.map fun q ↦ q.2.flow e).sum • u))
    ((creationJunction_tensorBasis χ u hc Λ s legs hnd (fun _ ↦ false) (fun _ _ ↦ rfl) 0).trans
      (one_smul 𝕜 _).symm) ?_
  rw [particleNumber_creationJunction u Λ legs hnd]
  simpa [particleNumber] using hne

omit [Fintype V] in
/-- **Counterexample for `ℤ_2` with dynamical matter.** For fluxes with `2 • u = 0`, such as `ℤ_2`
with `u = 1`, and a path `p` between distinct vertices `x` and `y`, the pair creation
`ψ†_x U(p) ψ†_y` commutes with every gauge transformation but, over a ring of characteristic zero,
is not a linear combination of products of Wilson loops and strings `ψ†U ψ` after diagonal
operators. The source statement of arXiv:1503.02312v2, lines 807–812, read for `ℤ_2` with
dynamical matter, needs the strings `ψ†U ψ†` and `ψ U ψ` as well. -/
theorem pairCreation_notMem_span [Finite V] [Finite E] [CharZero 𝕜] {x y : V} (hxy : x ≠ y)
    (p : Λ.Path x y) :
    pairCreation χ u hc Λ s p ∉ Submodule.span 𝕜 (closureDiagSet (loopStringSet χ u hc Λ s)) := by
  rw [pairCreation_eq]
  exact creationJunction_notMem_span χ u hc Λ s _ (by simp [hxy]) (by simp)

/-- For `2 • u = 0` the pair creation commutes with every gauge transformation. -/
theorem commute_gauge_pairCreation [Fintype E] {x y : V} (p : Λ.Path x y) (hu : 2 • u = 0)
    (k : V → G) :
    Commute (pairCreation χ u hc Λ s p)
      ((system χ u hc Λ s).gauge k : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  commute_gauge_of_isMonomialShift χ u hc Λ s (isMonomialShift_pairCreation χ u hc Λ s p hu) k

end Number

section Combinatorics

/-! ### Charges modulo `N` on the components of a lattice -/

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E)

omit [DecidableEq E] in
open scoped Classical in
/-- **The divergences of a flux sum to zero over the vertices reachable from a vertex**: links
leaving that set would have to end outside it. -/
theorem sum_divergence_reachable [Fintype V] {X : Type*} [AddCommGroup X] (l : E → X) (v : V) :
    ∑ w ∈ Finset.univ.filter (fun w ↦ Nonempty (Λ.Path v w)), Λ.divergence l w = 0 := by
  have hlink : ∀ e, Nonempty (Λ.Path v (Λ.src e)) ↔ Nonempty (Λ.Path v (Λ.dst e)) := fun e ↦
    ⟨fun ⟨p⟩ ↦ ⟨p.append (.forward e (.nil _))⟩, fun ⟨p⟩ ↦ ⟨p.append (.backward e (.nil _))⟩⟩
  have h := Lattice.sum_zsmul_divergence (Λ := Λ) l
    (fun w ↦ if Nonempty (Λ.Path v w) then 1 else 0)
  simp only [hlink, sub_self, zero_smul, Finset.sum_const_zero, ite_smul, one_smul] at h
  rw [Finset.sum_filter]
  exact h

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- A list of vertices, each carrying an element of a nonempty type, lifts to a list of pairs. -/
theorem exists_list_sigma {P : V → Type*} (L : List V) (h : ∀ w ∈ L, Nonempty (P w)) :
    ∃ legs : List (Σ w, P w), legs.map Sigma.fst = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons w L ih =>
    obtain ⟨legs, hlegs⟩ := ih fun w' hw' ↦ h w' (List.mem_cons_of_mem _ hw')
    obtain ⟨p⟩ := h w List.mem_cons_self
    exact ⟨⟨w, p⟩ :: legs, by rw [List.map_cons, hlegs]⟩

/-- The divergence of the sum of the flows of paths from distinct vertices `x_i` to `j`. -/
theorem divergence_sum_flow_to {j : V} (legs : List (Σ x : V, Λ.Path x j))
    (hnd : (legs.map Sigma.fst).Nodup) (w : V) :
    Λ.divergence (fun e ↦ (legs.map fun q ↦ q.2.flow e).sum) w =
      (if w ∈ legs.map Sigma.fst then 1 else 0) - legs.length * if j = w then 1 else 0 := by
  induction legs with
  | nil => simp [Lattice.divergence]
  | cons q legs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have h : (fun e ↦ ((q :: legs).map fun q ↦ q.2.flow e).sum) =
        q.2.flow + fun e ↦ (legs.map fun q ↦ q.2.flow e).sum := funext fun e ↦ by simp
    rw [h, Lattice.divergence_add, q.2.divergence_flow, ih hnd.2]
    simp only [List.map_cons, List.mem_cons, List.length_cons]
    by_cases hw : w = q.1
    · subst hw
      simp only [hnd.1, true_or, ↓reduceIte]
      push_cast
      ring
    · simp only [Ne.symm hw, hw, false_or, ↓reduceIte]
      push_cast
      ring

/-- The divergence of the sum of the flows of paths from `j` to distinct vertices `x_i`. -/
theorem divergence_sum_flow_from {j : V} (legs : List (Σ x : V, Λ.Path j x))
    (hnd : (legs.map Sigma.fst).Nodup) (w : V) :
    Λ.divergence (fun e ↦ (legs.map fun q ↦ q.2.flow e).sum) w =
      legs.length * (if j = w then 1 else 0) - if w ∈ legs.map Sigma.fst then 1 else 0 := by
  induction legs with
  | nil => simp [Lattice.divergence]
  | cons q legs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have h : (fun e ↦ ((q :: legs).map fun q ↦ q.2.flow e).sum) =
        q.2.flow + fun e ↦ (legs.map fun q ↦ q.2.flow e).sum := funext fun e ↦ by simp
    rw [h, Lattice.divergence_add, q.2.divergence_flow, ih hnd.2]
    simp only [List.map_cons, List.mem_cons, List.length_cons]
    by_cases hw : w = q.1
    · subst hw
      simp only [hnd.1, true_or, ↓reduceIte]
      push_cast
      ring
    · simp only [Ne.symm hw, hw, false_or, ↓reduceIte]
      push_cast
      ring

omit [DecidableEq E] in
/-- **A charge modulo `N` is neutralized by a string or a junction.** Let `a : V → {-1, 0, 1}` be
a change of the charges with `a ≡ div u` modulo `N` for a `ℤ_N` flux `u`, and `a v ≠ 0`. Then
there is a path from a vertex where `a = 1` to one where `a = -1`, or `N` vertices with `a = 1`
joined by paths to a common vertex, or `N` vertices with `a = -1` reached by paths from a common
vertex: on the component of `v` the charges sum to zero modulo `N`. -/
theorem exists_string_or_junction [Finite V] {N : ℕ} [NeZero N] (a : V → ℤ) (u : E → ZMod N)
    (ha : ∀ v, Λ.divergence u v = (a v : ZMod N)) (h1 : ∀ v, a v = 1 ∨ a v = 0 ∨ a v = -1)
    {v : V} (hv : a v ≠ 0) :
    (∃ x y, a x = 1 ∧ a y = -1 ∧ Nonempty (Λ.Path x y)) ∨
      (∃ (j : V) (t : Finset V), t.card = N ∧ ∀ w ∈ t, a w = 1 ∧ Nonempty (Λ.Path w j)) ∨
      (∃ (j : V) (t : Finset V), t.card = N ∧ ∀ w ∈ t, a w = -1 ∧ Nonempty (Λ.Path j w)) := by
  classical
  have := Fintype.ofFinite V
  set C := Finset.univ.filter fun w ↦ Nonempty (Λ.Path v w)
  have hsum : ∑ w ∈ C, ((a w : ℤ) : ZMod N) = 0 := by
    rw [← sum_divergence_reachable Λ u v]
    exact Finset.sum_congr rfl fun w _ ↦ (ha w).symm
  by_cases hp : ∃ w ∈ C, a w = -a v
  · obtain ⟨w, hwC, hw⟩ := hp
    obtain ⟨p⟩ := (Finset.mem_filter.mp hwC).2
    rcases h1 v with h | h | h
    · exact Or.inl ⟨v, w, h, by rw [hw, h], ⟨p⟩⟩
    · exact absurd h hv
    · exact Or.inl ⟨w, v, by rw [hw, h, neg_neg], h, ⟨p.reverse⟩⟩
  push Not at hp
  set P := C.filter fun w ↦ a w = a v
  have hvP : v ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.nil v⟩⟩, rfl⟩
  have hsumP : ∑ w ∈ C, ((a w : ℤ) : ZMod N) = (P.card : ZMod N) * (a v : ZMod N) := by
    rw [← Finset.sum_filter_add_sum_filter_not C fun w ↦ a w = a v]
    have h0 : ∑ w ∈ C.filter (fun w ↦ ¬a w = a v), ((a w : ℤ) : ZMod N) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        obtain ⟨hwC, hwv⟩ := Finset.mem_filter.mp hw
        have := hp w hwC
        rcases h1 w with h | h | h <;> rcases h1 v with h' | h' | h' <;>
          simp_all
    rw [h0, add_zero, Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2],
      Finset.sum_const, nsmul_eq_mul]
  have hcard : (P.card : ZMod N) = 0 := by
    rw [hsumP] at hsum
    rcases h1 v with h | h | h
    · simpa [h] using hsum
    · exact absurd h hv
    · simpa [h] using hsum
  have hN : N ≤ P.card :=
    Nat.le_of_dvd (Finset.card_pos.mpr ⟨v, hvP⟩) ((ZMod.natCast_eq_zero_iff _ _).mp hcard)
  obtain ⟨t, htP, htc⟩ := Finset.exists_subset_card_eq hN
  have hmem : ∀ w ∈ t, a w = a v ∧ Nonempty (Λ.Path v w) := fun w hw ↦ by
    obtain ⟨hwC, hwv⟩ := Finset.mem_filter.mp (htP hw)
    exact ⟨hwv, (Finset.mem_filter.mp hwC).2⟩
  rcases h1 v with h | h | h
  · refine Or.inr (Or.inl ⟨v, t, htc, fun w hw ↦ ?_⟩)
    obtain ⟨hwv, ⟨p⟩⟩ := hmem w hw
    exact ⟨hwv.trans h, ⟨p.reverse⟩⟩
  · exact absurd h hv
  · refine Or.inr (Or.inr ⟨v, t, htc, fun w hw ↦ ?_⟩)
    obtain ⟨hwv, hp⟩ := hmem w hw
    exact ⟨hwv.trans h, hp⟩

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- Fewer vertices with a nonzero change of the charges. -/
theorem card_filter_ne_zero_lt [Fintype V] {a a' : V → ℤ} (h : ∀ w, a' w ≠ 0 → a w ≠ 0) {x : V}
    (hx : a x ≠ 0) (hx' : a' x = 0) :
    (Finset.univ.filter (a' · ≠ 0)).card < (Finset.univ.filter (a · ≠ 0)).card := by
  refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact h w hw
  · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this hx'

end Combinatorics

section ZMod

/-! ### The `ℤ_N` theory -/

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {N : ℕ}
  (χ : Multiplicative (ZMod N) →* G →* 𝕜ˣ) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd 1) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)

omit [Fintype E] in
/-- Generators acting as Wilson loops make every sum of weighted flows of closed paths. -/
theorem exists_mem_closure_apply_tensorBasis_loops [NeZero N]
    (S : Set (Module.End 𝕜 (StateSpace 𝕜 (ZMod N) V E)))
    (hloop : ∀ (x : V) (p : Λ.Path x x), ∃ W ∈ S, ∀ occ l,
      W (tensorBasis 𝕜 occ l) = (system χ 1 hc Λ s).wilsonLoop p (tensorBasis 𝕜 occ l))
    (cs : List ((Σ x : V, Λ.Path x x) × ZMod N)) :
    ∃ W ∈ Submonoid.closure S, ∀ (occ : V → Bool) (l : E → ZMod N),
      W (tensorBasis 𝕜 occ l) =
        tensorBasis 𝕜 occ (l + (cs.map fun c ↦ fun e ↦ c.1.2.flow e • c.2).sum) := by
  induction cs with
  | nil => exact ⟨1, Submonoid.one_mem _, fun occ l ↦ by simp⟩
  | cons c cs ih =>
    obtain ⟨W, hW, hWs⟩ := ih
    obtain ⟨L, hLS, hL⟩ := hloop c.1.1 c.1.2
    have hpow : ∀ (k : ℕ) (occ : V → Bool) (l : E → ZMod N), (L ^ k) (tensorBasis 𝕜 occ l) =
        tensorBasis 𝕜 occ (l + k • fun e ↦ c.1.2.flow e • (1 : ZMod N)) := by
      intro k
      induction k with
      | zero => intro occ l; simp
      | succ k ihk =>
        intro occ l
        rw [pow_succ, Module.End.mul_apply, hL, wilsonLoop_tensorBasis]
        erw [ihk]
        congr 1
        rw [succ_nsmul]
        funext e
        simp only [Pi.add_apply, Pi.smul_apply]
        abel
    refine ⟨W * L ^ c.2.val, Submonoid.mul_mem _ hW
      (Submonoid.pow_mem _ (Submonoid.subset_closure hLS) _), fun occ l ↦ ?_⟩
    have hc2 : (c.2.val • fun e ↦ c.1.2.flow e • (1 : ZMod N)) = fun e ↦ c.1.2.flow e • c.2 :=
      funext fun e ↦ by simp [nsmul_eq_mul, zsmul_eq_mul, mul_comm]
    rw [Module.End.mul_apply, hpow, hWs, hc2, List.map_cons, List.sum_cons, add_assoc]

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- One step of the realization: a product `G` of generators moves the state toward the target
and `W'` realizes the rest. -/
theorem realize_mul {F : Type*} [AddCommGroup F] {a a' : V → ℤ} {u uG u' : E → F}
    {W' G : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (hW' : ∀ (occ occ' : V → Bool) (l : E → F),
      (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a' v) →
      ∃ ε : 𝕜, ε * ε = 1 ∧ W' (tensorBasis 𝕜 occ l) = ε • tensorBasis 𝕜 occ' (l + u'))
    (hG : ∀ (occ occ' : V → Bool) (l : E → F),
      (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
      ∃ (σ : 𝕜) (occm : V → Bool), σ * σ = 1 ∧
        G (tensorBasis 𝕜 occ l) = σ • tensorBasis 𝕜 occm (l + uG) ∧
        ∀ v, ((if occ' v then 1 else 0 : ℤ) - if occm v then 1 else 0) = a' v)
    (hu : uG + u' = u) (occ occ' : V → Bool) (l : E → F)
    (h : ∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) :
    ∃ ε : 𝕜, ε * ε = 1 ∧ (W' * G) (tensorBasis 𝕜 occ l) = ε • tensorBasis 𝕜 occ' (l + u) := by
  obtain ⟨σ, occm, hσ, hGs, hm⟩ := hG occ occ' l h
  obtain ⟨ε, hε, hWs⟩ := hW' occm occ' (l + uG) hm
  refine ⟨σ * ε, by rw [mul_mul_mul_comm, hσ, hε, one_mul], ?_⟩
  rw [Module.End.mul_apply, hGs, map_smul, hWs, smul_smul, add_assoc, hu]

/-- **A flux transfer whose divergence is the change of the charges modulo `N` is made, up to a
sign, by Wilson loops, strings and junctions of `N` strings.** Suppose the generators `S` contain
an operator acting on the product basis as the Wilson loop of every closed path, and operators
acting, up to signs `σ` with `σ² = 1`, as the string `ψ†_x U(p) ψ_y` of every open path on the
states it moves, and as the creation and annihilation junctions of every `N` paths with distinct
ends on the states they move. Then for a `ℤ_N` flux `u` with `div u ≡ a` modulo `N`, a product of
generators sends `|occ, l⟩` to `ε |occ', l + u⟩` with `ε² = 1`, whenever `occ' - occ = a`. -/
theorem exists_mem_closure_apply_tensorBasis_zmod [Finite V] [NeZero N]
    (S : Set (Module.End 𝕜 (StateSpace 𝕜 (ZMod N) V E)))
    (hloop : ∀ (x : V) (p : Λ.Path x x), ∃ W ∈ S, ∀ occ l,
      W (tensorBasis 𝕜 occ l) = (system χ 1 hc Λ s).wilsonLoop p (tensorBasis 𝕜 occ l))
    (hstring : ∀ (x y : V) (p : Λ.Path x y), x ≠ y → ∃ W ∈ S, ∀ occ l,
      occ x = false → occ y = true → ∃ σ : 𝕜, σ * σ = 1 ∧
        W (tensorBasis 𝕜 occ l) = σ • (system χ 1 hc Λ s).hopping p (tensorBasis 𝕜 occ l))
    (hcreate : ∀ (j : V) (legs : List (Σ x : V, Λ.Path x j)), legs.length = N →
      (legs.map Sigma.fst).Nodup → ∃ W ∈ S, ∀ occ l, (∀ q ∈ legs, occ q.1 = false) →
        ∃ σ : 𝕜, σ * σ = 1 ∧
          W (tensorBasis 𝕜 occ l) = σ • creationJunction χ 1 hc Λ s legs (tensorBasis 𝕜 occ l))
    (hannihilate : ∀ (j : V) (legs : List (Σ x : V, Λ.Path j x)), legs.length = N →
      (legs.map Sigma.fst).Nodup → ∃ W ∈ S, ∀ occ l, (∀ q ∈ legs, occ q.1 = true) →
        ∃ σ : 𝕜, σ * σ = 1 ∧ W (tensorBasis 𝕜 occ l) =
          σ • annihilationJunction χ 1 hc Λ s legs (tensorBasis 𝕜 occ l))
    (a : V → ℤ) (u : E → ZMod N) (ha : ∀ v, Λ.divergence u v = (a v : ZMod N)) :
    ∃ W ∈ Submonoid.closure S, ∀ (occ occ' : V → Bool) (l : E → ZMod N),
      (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
      ∃ ε : 𝕜, ε * ε = 1 ∧ W (tensorBasis 𝕜 occ l) = ε • tensorBasis 𝕜 occ' (l + u) := by
  classical
  have := Fintype.ofFinite V
  suffices hm : ∀ m (a : V → ℤ) (u : E → ZMod N), (∀ v, Λ.divergence u v = (a v : ZMod N)) →
      (Finset.univ.filter (a · ≠ 0)).card = m →
      ∃ W ∈ Submonoid.closure S, ∀ (occ occ' : V → Bool) (l : E → ZMod N),
        (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
        ∃ ε : 𝕜, ε * ε = 1 ∧ W (tensorBasis 𝕜 occ l) = ε • tensorBasis 𝕜 occ' (l + u) from
    hm _ a u ha rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a u ha hm
  by_cases hreal : ∃ occ₀ occ₀' : V → Bool,
      ∀ v, ((if occ₀' v then 1 else 0 : ℤ) - if occ₀ v then 1 else 0) = a v
  swap
  · exact ⟨1, Submonoid.one_mem _, fun occ occ' l h ↦ absurd ⟨occ, occ', h⟩ hreal⟩
  obtain ⟨occ₀, occ₀', h₀⟩ := hreal
  have h1 : ∀ v, a v = 1 ∨ a v = 0 ∨ a v = -1 := fun v ↦ by
    have := h₀ v
    revert this
    cases occ₀ v <;> cases occ₀' v <;> simp <;> omega
  have hpos : ∀ (occ occ' : V → Bool),
      (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
      ∀ v, a v = 1 → occ v = false ∧ occ' v = true := fun occ occ' h v hv ↦ by
    have := h v
    revert this
    cases occ v <;> cases occ' v <;> simp <;> omega
  have hneg : ∀ (occ occ' : V → Bool),
      (∀ v, ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) = a v) →
      ∀ v, a v = -1 → occ v = true ∧ occ' v = false := fun occ occ' h v hv ↦ by
    have := h v
    revert this
    cases occ v <;> cases occ' v <;> simp <;> omega
  by_cases hz : ∀ v, a v = 0
  · have hu : Λ.IsDivergenceFree u := fun v ↦ by rw [ha v, hz v, Int.cast_zero]
    obtain ⟨cs, hcs, -⟩ := hu.exists_eq_sum_zsmul_flow
    obtain ⟨W, hW, hWs⟩ := exists_mem_closure_apply_tensorBasis_loops χ hc Λ s S hloop cs
    refine ⟨W, hW, fun occ occ' l h ↦ ⟨1, one_mul 1, ?_⟩⟩
    have hocc : occ' = occ := funext fun v ↦ by
      have hv := h v
      rw [hz v] at hv
      revert hv
      cases occ v <;> cases occ' v <;> simp
    rw [hocc, hWs, one_smul, ← hcs]
  push Not at hz
  obtain ⟨v, hv⟩ := hz
  rcases exists_string_or_junction Λ a u ha h1 hv with
    ⟨x, y, hx, hy, ⟨p⟩⟩ | ⟨j, t, htc, ht⟩ | ⟨j, t, htc, ht⟩
  · -- a string from a created particle to an annihilated one
    have hxy : x ≠ y := by
      rintro rfl
      omega
    set a' : V → ℤ := fun w ↦ a w - ((if x = w then 1 else 0) - if y = w then 1 else 0)
    set uG : E → ZMod N := fun e ↦ p.flow e • (1 : ZMod N)
    have ha' : ∀ w, Λ.divergence (u - uG) w = (a' w : ZMod N) := fun w ↦ by
      rw [Lattice.divergence_sub, Lattice.divergence_zsmul_right, p.divergence_flow, ha w,
        zsmul_one]
      simp only [a']
      push_cast
      ring
    have hlt : (Finset.univ.filter (a' · ≠ 0)).card < m := hm ▸
      card_filter_ne_zero_lt (x := x) (fun w hw h0 ↦ hw (by
        have hwx : x ≠ w := fun h ↦ by rw [← h, hx] at h0; exact one_ne_zero h0
        have hwy : y ≠ w := fun h ↦ by rw [← h, hy] at h0; exact neg_ne_zero.mpr one_ne_zero h0
        simp [a', h0, hwx, hwy])) (by rw [hx]; exact one_ne_zero) (by simp [a', hx, Ne.symm hxy])
    obtain ⟨W', hW', hW's⟩ := ih _ hlt a' (u - uG) ha' rfl
    obtain ⟨Ws, hWsS, hWss⟩ := hstring x y p hxy
    refine ⟨W' * Ws, Submonoid.mul_mem _ hW' (Submonoid.subset_closure hWsS),
      realize_mul hW's (fun occ occ' l h ↦ ?_) (add_sub_cancel uG u)⟩
    obtain ⟨hox, hox'⟩ := hpos occ occ' h x hx
    obtain ⟨hoy, hoy'⟩ := hneg occ occ' h y hy
    obtain ⟨σ, hσ, hWσ⟩ := hWss occ l hox hoy
    refine ⟨σ, hopCfg x y occ, hσ, ?_, fun w ↦ ?_⟩
    · rw [hWσ, hopping_tensorBasis χ 1 hc Λ s hxy p, hopAmp, hox, hoy]
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, one_smul]
      rfl
    · have hw := h w
      by_cases hwx : w = x
      · rw [hwx]
        simp [hopCfg, a', hxy.symm, hox', hx]
      · by_cases hwy : w = y
        · rw [hwy]
          simp [hopCfg, a', Function.update_of_ne (Ne.symm hxy), hxy, hoy', hy]
        · simp only [hopCfg, Function.update_of_ne hwx, Function.update_of_ne hwy, a',
            Ne.symm hwx, Ne.symm hwy, ↓reduceIte]
          omega
  · -- a creation junction of `N` strings
    obtain ⟨legs, hlegs⟩ := exists_list_sigma (P := fun w ↦ Λ.Path w j) t.toList
      fun w hw ↦ (ht w (Finset.mem_toList.mp hw)).2
    have hnd : (legs.map Sigma.fst).Nodup := hlegs ▸ t.nodup_toList
    have hlen : legs.length = N := by
      rw [← List.length_map (f := Sigma.fst), hlegs, Finset.length_toList, htc]
    have hmem : ∀ w, w ∈ legs.map Sigma.fst ↔ w ∈ t := fun w ↦ by
      rw [hlegs, Finset.mem_toList]
    set a' : V → ℤ := fun w ↦ a w - if w ∈ t then 1 else 0
    set uG : E → ZMod N := fun e ↦ (legs.map fun q ↦ q.2.flow e).sum • (1 : ZMod N)
    have ha' : ∀ w, Λ.divergence (u - uG) w = (a' w : ZMod N) := fun w ↦ by
      rw [Lattice.divergence_sub, Lattice.divergence_zsmul_right,
        divergence_sum_flow_to Λ legs hnd, ha w, zsmul_one, hlen]
      simp only [a', hmem]
      push_cast
      rw [ZMod.natCast_self]
      ring
    obtain ⟨w₀, hw₀⟩ : t.Nonempty := Finset.card_pos.mp (htc ▸ Nat.pos_of_neZero N)
    have hlt : (Finset.univ.filter (a' · ≠ 0)).card < m := hm ▸
      card_filter_ne_zero_lt (x := w₀) (fun w hw h0 ↦ hw (by
        by_cases hwt : w ∈ t
        · rw [(ht w hwt).1] at h0
          exact absurd h0 one_ne_zero
        · simp [a', h0, hwt])) (by rw [(ht w₀ hw₀).1]; exact one_ne_zero)
        (by simp [a', hw₀, (ht w₀ hw₀).1])
    obtain ⟨W', hW', hW's⟩ := ih _ hlt a' (u - uG) ha' rfl
    obtain ⟨Wj, hWjS, hWjs⟩ := hcreate j legs hlen hnd
    refine ⟨W' * Wj, Submonoid.mul_mem _ hW' (Submonoid.subset_closure hWjS),
      realize_mul hW's (fun occ occ' l h ↦ ?_) (add_sub_cancel uG u)⟩
    have hocc : ∀ q ∈ legs, occ q.1 = false := fun q hq ↦
      (hpos occ occ' h q.1 (ht q.1 ((hmem q.1).mp (List.mem_map_of_mem hq))).1).1
    obtain ⟨σ, hσ, hWσ⟩ := hWjs occ l hocc
    refine ⟨σ, fun v ↦ if v ∈ legs.map Sigma.fst then true else occ v, hσ, ?_, fun w ↦ ?_⟩
    · rw [hWσ, creationJunction_tensorBasis χ 1 hc Λ s legs hnd occ hocc]
      rfl
    · have hw := h w
      by_cases hwt : w ∈ t
      · have := hpos occ occ' h w (ht w hwt).1
        simp [a', hwt, (hmem w).mpr hwt, this.2, (ht w hwt).1]
      · have hwt' : w ∉ legs.map Sigma.fst := fun h' ↦ hwt ((hmem w).mp h')
        simp only [a', hwt, hwt', ↓reduceIte, sub_zero]
        exact hw
  · -- an annihilation junction of `N` strings
    obtain ⟨legs, hlegs⟩ := exists_list_sigma (P := fun w ↦ Λ.Path j w) t.toList
      fun w hw ↦ (ht w (Finset.mem_toList.mp hw)).2
    have hnd : (legs.map Sigma.fst).Nodup := hlegs ▸ t.nodup_toList
    have hlen : legs.length = N := by
      rw [← List.length_map (f := Sigma.fst), hlegs, Finset.length_toList, htc]
    have hmem : ∀ w, w ∈ legs.map Sigma.fst ↔ w ∈ t := fun w ↦ by
      rw [hlegs, Finset.mem_toList]
    set a' : V → ℤ := fun w ↦ a w + if w ∈ t then 1 else 0
    set uG : E → ZMod N := fun e ↦ (legs.map fun q ↦ q.2.flow e).sum • (1 : ZMod N)
    have ha' : ∀ w, Λ.divergence (u - uG) w = (a' w : ZMod N) := fun w ↦ by
      rw [Lattice.divergence_sub, Lattice.divergence_zsmul_right,
        divergence_sum_flow_from Λ legs hnd, ha w, zsmul_one, hlen]
      simp only [a', hmem]
      push_cast
      rw [ZMod.natCast_self]
      ring
    obtain ⟨w₀, hw₀⟩ : t.Nonempty := Finset.card_pos.mp (htc ▸ Nat.pos_of_neZero N)
    have hlt : (Finset.univ.filter (a' · ≠ 0)).card < m := hm ▸
      card_filter_ne_zero_lt (x := w₀) (fun w hw h0 ↦ hw (by
        by_cases hwt : w ∈ t
        · rw [(ht w hwt).1] at h0
          exact absurd h0 (neg_ne_zero.mpr one_ne_zero)
        · simp [a', h0, hwt])) (by rw [(ht w₀ hw₀).1]; exact neg_ne_zero.mpr one_ne_zero)
        (by simp [a', hw₀, (ht w₀ hw₀).1])
    obtain ⟨W', hW', hW's⟩ := ih _ hlt a' (u - uG) ha' rfl
    obtain ⟨Wj, hWjS, hWjs⟩ := hannihilate j legs hlen hnd
    refine ⟨W' * Wj, Submonoid.mul_mem _ hW' (Submonoid.subset_closure hWjS),
      realize_mul hW's (fun occ occ' l h ↦ ?_) (add_sub_cancel uG u)⟩
    have hocc : ∀ q ∈ legs, occ q.1 = true := fun q hq ↦
      (hneg occ occ' h q.1 (ht q.1 ((hmem q.1).mp (List.mem_map_of_mem hq))).1).1
    obtain ⟨σ, hσ, hWσ⟩ := hWjs occ l hocc
    refine ⟨σ, fun v ↦ if v ∈ legs.map Sigma.fst then false else occ v, hσ, ?_, fun w ↦ ?_⟩
    · rw [hWσ, annihilationJunction_tensorBasis χ 1 hc Λ s legs hnd occ hocc]
      rfl
    · have hw := h w
      by_cases hwt : w ∈ t
      · have := hneg occ occ' h w (ht w hwt).1
        simp [a', hwt, (hmem w).mpr hwt, this.2, (ht w hwt).1]
      · have hwt' : w ∉ legs.map Sigma.fst := fun h' ↦ hwt ((hmem w).mp h')
        simp only [a', hwt, hwt', ↓reduceIte, add_zero]
        exact hw

/-- The gauge-invariant generators of the `ℤ_N` theory with hard-core matter: Wilson loops of
closed paths, strings `ψ†_x U(p) ψ_y` along open paths, and the creation and annihilation
junctions of `N` paths with distinct ends meeting at a common vertex. -/
def zmodInvariantSet : Set (Module.End 𝕜 (StateSpace 𝕜 (ZMod N) V E)) :=
  loopStringSet χ 1 hc Λ s ∪
    ({W | ∃ (j : V) (legs : List (Σ x : V, Λ.Path x j)), legs.length = N ∧
        (legs.map Sigma.fst).Nodup ∧ W = creationJunction χ 1 hc Λ s legs} ∪
      {W | ∃ (j : V) (legs : List (Σ x : V, Λ.Path j x)), legs.length = N ∧
        (legs.map Sigma.fst).Nodup ∧ W = annihilationJunction χ 1 hc Λ s legs})

/-- The generators keep the Gauss defects. -/
theorem isMonomialShift_of_mem_zmodInvariantSet {W : Module.End 𝕜 (StateSpace 𝕜 (ZMod N) V E)}
    (hW : W ∈ zmodInvariantSet χ hc Λ s) :
    IsMonomialShift (gaussDefects (1 : ZMod N) Λ s) 0 W := by
  have hN : ∀ n : ℕ, n = N → n • (1 : ZMod N) = 0 := fun n hn ↦ by
    rw [hn, nsmul_eq_mul, mul_one, ZMod.natCast_self]
  rcases hW with (⟨x, p, rfl⟩ | ⟨x, y, p, hxy, rfl⟩) | ⟨j, legs, hlen, -, rfl⟩ |
    ⟨j, legs, hlen, -, rfl⟩
  · exact isMonomialShift_wilsonLoop χ 1 hc Λ s p
  · exact isMonomialShift_hopping χ 1 hc Λ s hxy p
  · exact isMonomialShift_creationJunction χ 1 hc Λ s legs (hN _ hlen)
  · exact isMonomialShift_annihilationJunction χ 1 hc Λ s legs (hN _ hlen)

/-- **Gauge-invariant operators of the `ℤ_N` theory with hard-core matter.** On a finite lattice,
for an injective pairing `χ` of `ℤ_N` fluxes with the gauge group (for `ℤ_N` itself, a character
taking a primitive `N`-th root of unity, `LGT.FluxMatter.zmodPairing_injective`) and over a
domain, an operator with finitely many flux transfers commutes with every gauge transformation if
and only if it is a linear combination of products of Wilson loops, strings `ψ†_x U(p) ψ_y`, and
creation and annihilation junctions of `N` strings, after operators diagonal in the product
basis. For `N = 2` the junctions are the pair strings `ψ†_x U(p) ψ†_y` and `U(p) ψ_x ψ_y`. -/
theorem commute_gauge_iff_mem_span_zmodInvariantSet [Fintype V] [IsDomain 𝕜] [NeZero N]
    (hχ : Function.Injective χ) (T : Module.End 𝕜 (StateSpace 𝕜 (ZMod N) V E))
    (U : Finset (E → ZMod N))
    (hU : ∀ p q : (V → Bool) × (E → ZMod N),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ZMod N)).repr
        (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 → q.2 - p.2 ∈ U) :
    (∀ k : V → G, Commute T ((system χ 1 hc Λ s).gauge k : Module.End 𝕜 _)) ↔
      T ∈ Submodule.span 𝕜 (closureDiagSet (zmodInvariantSet χ hc Λ s)) := by
  refine ⟨fun hT ↦ ?_, fun hT k ↦ commute_gauge_of_mem_span χ 1 hc Λ s
    (fun W hW ↦ isMonomialShift_of_mem_zmodInvariantSet χ hc Λ s hW) hT k⟩
  refine mem_span_closureDiagSet_of_transfer _
    (fun a u ↦ ∀ v, Λ.divergence u v = (a v : ZMod N)) (fun a u ha ↦ ?_) T U hU
    fun p q hpq v ↦ ?_
  · refine exists_mem_closure_apply_tensorBasis_zmod χ hc Λ s _ (fun x p ↦ ?_)
      (fun x y p hxy ↦ ?_) (fun j legs hlen hnd ↦ ?_) (fun j legs hlen hnd ↦ ?_) a u ha
    · exact ⟨_, Or.inl (Or.inl ⟨x, p, rfl⟩), fun _ _ ↦ rfl⟩
    · exact ⟨_, Or.inl (Or.inr ⟨x, y, p, hxy, rfl⟩), fun _ _ _ _ ↦ ⟨1, one_mul 1, by
        rw [one_smul]⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨j, legs, hlen, hnd, rfl⟩), fun _ _ _ ↦ ⟨1, one_mul 1, by
        rw [one_smul]⟩⟩
    · exact ⟨_, Or.inr (Or.inr ⟨j, legs, hlen, hnd, rfl⟩), fun _ _ _ ↦ ⟨1, one_mul 1, by
        rw [one_smul]⟩⟩
  · have h := (gaussDefect_eq_iff (1 : ZMod N) Λ s p.1 q.1 p.2 q.2 v).mp
      (gaussDefect_eq_of_commute_gauge χ 1 hc Λ s hχ hT hpq v)
    rw [h, zsmul_one]

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- The pairing `zmodPairing N c` of `ℤ_N` fluxes is injective when the character `c` takes a
primitive `N`-th root of unity. -/
theorem zmodPairing_injective [NeZero N] (hcN : c ^ N = 1) {g₀ : G}
    (hg₀ : IsPrimitiveRoot (c g₀ : 𝕜) N) : Function.Injective (zmodPairing N c hcN) := by
  have hval : ∀ a : ZMod N, (zmodPairing N c hcN (Multiplicative.ofAdd a) g₀ : 𝕜) =
      (c g₀ : 𝕜) ^ a.val := fun a ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← nsmul_one, ofAdd_nsmul, map_pow,
      zmodPairing_one, MonoidHom.pow_apply]
    rw [Units.val_pow_eq_pow_val]
  intro x y h
  have h' := congrArg (fun f : G →* 𝕜ˣ ↦ (f g₀ : 𝕜)) h
  rw [← ofAdd_toAdd x, ← ofAdd_toAdd y, hval, hval] at h'
  rw [← ofAdd_toAdd x, ← ofAdd_toAdd y,
    ZMod.val_injective N (hg₀.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h')]

omit [Fintype E] in
/-- **The `ℤ_2` counterexample.** For `ℤ_2` fluxes, over a ring of characteristic zero, and a path
`p` between distinct vertices `x` and `y`, the pair string `ψ†_x U(p) ψ†_y` commutes with every
gauge transformation and is not a linear combination of products of Wilson loops and strings
`ψ†U ψ` after diagonal operators. -/
theorem pairCreation_commute_gauge_and_notMem_span [Fintype V] [Fintype E] [CharZero 𝕜]
    (χ : Multiplicative (ZMod 2) →* G →* 𝕜ˣ) (hc : χ (Multiplicative.ofAdd 1) = c) {x y : V}
    (hxy : x ≠ y) (p : Λ.Path x y) :
    (∀ k : V → G, Commute (pairCreation χ 1 hc Λ s p)
      ((system χ 1 hc Λ s).gauge k : Module.End 𝕜 (StateSpace 𝕜 (ZMod 2) V E))) ∧
      pairCreation χ 1 hc Λ s p ∉
        Submodule.span 𝕜 (closureDiagSet (loopStringSet χ 1 hc Λ s)) :=
  ⟨commute_gauge_pairCreation χ 1 hc Λ s p (by decide),
    pairCreation_notMem_span χ 1 hc Λ s hxy p⟩

end ZMod

end FluxMatter

end LGT
