/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FermionicInvariantOperators
import LGTLean.Models.FluxMatter.ZNInvariantOperators

/-!
# Gauge-invariant operators of the `ℤ_N` theory with fermionic matter

For the `ℤ_N` gauge theory in the flux basis with fermionic matter, the matter of
`LGT.FluxMatter` made fermionic by the Jordan–Wigner strings of the site parities for an ordering
of the vertices (`LGTLean.Models.FluxMatter.Fermionic`), this file characterizes the operators
commuting with every gauge transformation. The global fermions are
`ψ†_x = (Π_{w < x} (-1)^{n_w}) ψ†^{loc}_x`. Besides the Wilson loops and the fermionic strings
`ψ†_x U(p) ψ_y` there are *fermionic junctions*: `N` strings ending at a common vertex, each
started by a fermionic creation operator, `ψ†_{x_1} U(p_1) ⋯ ψ†_{x_N} U(p_N)`, or each ended by a
fermionic annihilation operator. For `N = 2` a junction is the fermionic pair string
`ψ†_x U(p) ψ†_y`.

The parity strings are diagonal in the product basis with eigenvalues `±1`
(`LGT.FluxMatter.jwStringOn_tensorBasis`). So every fermionic generator acts on a product basis
state as the corresponding hard-core generator of `LGTLean.Models.FluxMatter.ZNInvariantOperators`
times a sign `σ` with `σ² = 1` (`LGT.FluxMatter.IsSignedOf`), and the realization of the flux
transfers there, which is stated for generators carrying such signs
(`LGT.FluxMatter.exists_mem_closure_apply_tensorBasis_zmod`), applies unchanged.

**Characterization.** For an injective pairing of `ℤ_N` with the gauge group, over a domain, an
operator with finitely many flux transfers commutes with every gauge transformation if and only if
it is a linear combination of products of Wilson loops, fermionic strings and fermionic junctions
of `N` strings after diagonal operators
(`LGT.FluxMatter.commute_gauge_iff_mem_span_fermionZModInvariantSet`).

**Counterexample.** For `ℤ_2` the fermionic pair string `ψ†_x U(p) ψ†_y` along a path between
distinct vertices commutes with every gauge transformation but is not a linear combination of
products of Wilson loops and fermionic strings after diagonal operators
(`LGT.FluxMatter.fermionPairCreation_commute_gauge_and_notMem_span`): those keep the total particle
number, the pair string does not.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`. Lines 807–812 state, for
the `U(1)` theory with staggered fermions, that "the only two possibilities of contracting gauge
invariant operators are traces of products of group elements along closed loops, or along open
loops, bounded by two fermionic operators on the edges", and that "the same considerations apply
as well to other lattice gauge theories". The `ℤ_N` section, lines 815–887, treats static charges
only (the Gauss law of lines 869–876) and makes no statement about the gauge-invariant operators
of `ℤ_N` with dynamical matter. The characterization here is therefore an extension, not a
formalization of a source statement, and the counterexample shows that the remark of
lines 811–812, read for `ℤ_N` with dynamical fermions, needs the junctions. Documented in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

**Scope restriction (`ℤ_N` flux basis, one fermionic mode per vertex, finitely many flux
transfers):** the characterization is proved for the `ℤ_N` theory in the flux basis on a finite
lattice with one fermionic mode per vertex and the Jordan–Wigner strings of an ordering of the
vertices, for operators with finitely many flux transfers; nonabelian gauge groups are not
treated. Documented in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.FluxMatter.IsSignedOf` — an operator acting on every product basis state as another one
  times a sign.
* `LGT.FluxMatter.fermionCreationJunction`, `LGT.FluxMatter.fermionAnnihilationJunction` —
  strings ending at a common vertex, each started by a fermionic creation operator, or each ended
  by a fermionic annihilation operator.
* `LGT.FluxMatter.fermionPairCreation` — the fermionic pair string `ψ†_x U(p) ψ†_y`.
* `LGT.FluxMatter.fermionZModInvariantSet` — Wilson loops, fermionic strings and fermionic
  junctions of `N` strings.

## Main results

* `LGT.FluxMatter.isSignedOf_fermionHopping`, `LGT.FluxMatter.isSignedOf_fermionCreationJunction`,
  `LGT.FluxMatter.isSignedOf_fermionAnnihilationJunction` — the fermionic generators are the
  hard-core ones up to signs.
* `LGT.FluxMatter.commute_gauge_iff_mem_span_fermionZModInvariantSet` — **the gauge-invariant
  operators of the `ℤ_N` theory with fermionic matter are spanned by Wilson loops, fermionic
  strings and fermionic junctions of `N` strings after diagonal operators**.
* `LGT.FluxMatter.fermionPairCreation_commute_gauge_and_notMem_span` — **the fermionic `ℤ_2`
  counterexample**.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

section Sign

/-! ### Operators equal up to signs on the product basis -/

variable {𝕜 : Type*} [CommRing 𝕜] {F V E : Type*} {M : Type*} [AddCommGroup M]

/-- The operator `W` acts on every product basis state as `H` times a sign: `W |p⟩ = σ_p H |p⟩`
with `σ_p² = 1`. The fermionic generators, which carry Jordan–Wigner parity strings, are in this
relation to the hard-core ones. -/
def IsSignedOf (W H : Module.End 𝕜 (StateSpace 𝕜 F V E)) : Prop :=
  ∀ p : (V → Bool) × (E → F), ∃ σ : 𝕜, σ * σ = 1 ∧
    W (tensorBasis 𝕜 p.1 p.2) = σ • H (tensorBasis 𝕜 p.1 p.2)

theorem IsSignedOf.refl (H : Module.End 𝕜 (StateSpace 𝕜 F V E)) : IsSignedOf H H :=
  fun _ ↦ ⟨1, one_mul 1, (one_smul 𝕜 _).symm⟩

/-- Products of signed versions are signed versions of the products, when the right factor sends
product basis states to multiples of product basis states. -/
theorem IsSignedOf.mul {W₁ W₂ H₁ H₂ : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    {Q : (V → Bool) × (E → F) → M} {δ : M} (h₁ : IsSignedOf W₁ H₁) (h₂ : IsSignedOf W₂ H₂)
    (hH₂ : IsMonomialShift Q δ H₂) : IsSignedOf (W₁ * W₂) (H₁ * H₂) := fun p ↦ by
  obtain ⟨σ₂, hσ₂, h₂p⟩ := h₂ p
  obtain ⟨κ, q, hq, -⟩ := hH₂ p
  obtain ⟨σ₁, hσ₁, h₁q⟩ := h₁ q
  refine ⟨σ₁ * σ₂, by rw [mul_mul_mul_comm, hσ₁, hσ₂, one_mul], ?_⟩
  rw [Module.End.mul_apply, Module.End.mul_apply, h₂p, hq, map_smul, map_smul, map_smul, h₁q,
    smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- A signed version of a monomial shift is a monomial shift by the same amount. -/
theorem IsSignedOf.isMonomialShift {W H : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    {Q : (V → Bool) × (E → F) → M} {δ : M} (h : IsSignedOf W H) (hH : IsMonomialShift Q δ H) :
    IsMonomialShift Q δ W := fun p ↦ by
  obtain ⟨σ, -, hp⟩ := h p
  obtain ⟨κ, q, hq, hQ⟩ := hH p
  exact ⟨σ * κ, q, by rw [hp, hq, smul_smul], fun h ↦ hQ (right_ne_zero_of_mul h)⟩

/-- A product of signed versions of monomial shifts is a signed version of the product. -/
theorem isSignedOf_list_prod {ι : Type*} {Q : (V → Bool) × (E → F) → M} {δ : M} (L : List ι)
    (f g : ι → Module.End 𝕜 (StateSpace 𝕜 F V E)) (h : ∀ i ∈ L, IsSignedOf (f i) (g i))
    (hg : ∀ i ∈ L, IsMonomialShift Q δ (g i)) :
    IsSignedOf (L.map f).prod (L.map g).prod := by
  induction L with
  | nil => exact IsSignedOf.refl 1
  | cons i L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (h i List.mem_cons_self).mul
      (ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)) fun j hj ↦ hg j (List.mem_cons_of_mem _ hj))
      (isMonomialShift_list_prod (L.map g) fun H hH ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hH
        exact hg j (List.mem_cons_of_mem _ hj))

end Sign

section Legs

/-! ### Fermionic legs and junctions -/

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)
  [LinearOrder V] [Fintype V]

/-- A parity string acts on the product basis as the identity times a sign. -/
theorem isSignedOf_jwString (x : V) :
    IsSignedOf ((system χ u hc Λ s).jwString (τ (𝕜 := 𝕜)) x) 1 := fun p ↦
  ⟨paritySign 𝕜 (Finset.univ.filter (· < x)) p.1, paritySign_mul_self _ _,
    by rw [GaugeSystem.jwString, jwStringOn_tensorBasis, Module.End.one_apply]⟩

/-- An operator after a parity string is the operator up to signs. -/
theorem isSignedOf_jwString_mul {M : Type*} [AddCommGroup M] {Q : (V → Bool) × (E → F) → M}
    {δ : M} (x : V) {H : Module.End 𝕜 (StateSpace 𝕜 F V E)} (hH : IsMonomialShift Q δ H) :
    IsSignedOf ((system χ u hc Λ s).jwString τ x * H) H := by
  simpa only [one_mul] using (isSignedOf_jwString χ u hc Λ s x).mul (IsSignedOf.refl H) hH

/-- **A fermionic string `ψ†_x U(p) ψ_y` is the hard-core string up to signs.** -/
theorem isSignedOf_fermionHopping {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    IsSignedOf ((system χ u hc Λ s).fermionHopping (τ (𝕜 := 𝕜)) p)
      ((system χ u hc Λ s).hopping p) := fun q ↦
  ⟨paritySign 𝕜 (Finset.univ.filter (· < x)) (hopCfg x y q.1) *
      paritySign 𝕜 (Finset.univ.filter (· < y)) q.1,
    by rw [mul_mul_mul_comm, paritySign_mul_self, paritySign_mul_self, one_mul],
    fermionHopping_tensorBasis χ u hc Λ s hxy p q.1 q.2⟩

/-- The fermionic creation leg `ψ†_x U(p)` of a path `p` from `x` to `j`, with the global
creation operator `ψ†_x = (Π_{w < x} (-1)^{n_w}) ψ†^{loc}_x`. -/
def fermionCreationLeg {x j : V} (p : Λ.Path x j) : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (system χ u hc Λ s).jwCreation τ x () * (system χ u hc Λ s).wilsonLine p () ()

/-- The fermionic annihilation leg `U(p) ψ_x` of a path `p` from `j` to `x`, with the global
annihilation operator `ψ_x = (Π_{w < x} (-1)^{n_w}) ψ^{loc}_x`. -/
def fermionAnnihilationLeg {j x : V} (p : Λ.Path j x) : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (system χ u hc Λ s).wilsonLine p () () * (system χ u hc Λ s).jwAnnihilation τ x ()

/-- The fermionic creation junction `Π_i ψ†_{x_i} U(p_i)` of paths `p_i` from vertices `x_i` to a
common vertex `j`. -/
def fermionCreationJunction {j : V} (legs : List (Σ x : V, Λ.Path x j)) :
    Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (legs.map fun q ↦ fermionCreationLeg χ u hc Λ s q.2).prod

/-- The fermionic annihilation junction `Π_i U(p_i) ψ_{x_i}` of paths `p_i` from a common vertex
`j` to vertices `x_i`. -/
def fermionAnnihilationJunction {j : V} (legs : List (Σ x : V, Λ.Path j x)) :
    Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (legs.map fun q ↦ fermionAnnihilationLeg χ u hc Λ s q.2).prod

/-- The fermionic pair string `ψ†_x U(p) ψ†_y` of a path `p` from `x` to `y`, with the global
creation operators. For `ℤ_2` it is gauge invariant and is not a combination of Wilson loops and
fermionic strings `ψ†U ψ` (`LGT.FluxMatter.fermionPairCreation_commute_gauge_and_notMem_span`). -/
def fermionPairCreation {x y : V} (p : Λ.Path x y) : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (system χ u hc Λ s).jwCreation τ x () *
    ((system χ u hc Λ s).wilsonLine p () () * (system χ u hc Λ s).jwCreation τ y ())

/-- The fermionic pair string is the fermionic creation junction of the legs `p` and the empty
path at `y`. -/
theorem fermionPairCreation_eq {x y : V} (p : Λ.Path x y) :
    fermionPairCreation χ u hc Λ s p =
      fermionCreationJunction χ u hc Λ s [⟨x, p⟩, ⟨y, .nil y⟩] := by
  simp only [fermionPairCreation, fermionCreationJunction, fermionCreationLeg, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, GaugeSystem.wilsonLine_nil,
    Matrix.one_apply_eq, mul_assoc]

omit [LinearOrder V] [Fintype V] in
/-- A creation leg sends product basis states to multiples of product basis states. -/
theorem isMonomialShift_zero_creationLeg {x j : V} (p : Λ.Path x j) :
    IsMonomialShift (fun _ ↦ (0 : ℤ)) 0
      (creationLeg χ u hc Λ s p : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  IsMonomialShift.of_apply (fun q ↦ (Function.update q.1 x true, fun e ↦ q.2 e + p.flow e • u))
    (fun q ↦ if q.1 x then 0 else 1) (fun q ↦ creationLeg_tensorBasis χ u hc Λ s p q.1 q.2)
    fun _ _ ↦ (add_zero _).symm

omit [LinearOrder V] [Fintype V] in
/-- An annihilation leg sends product basis states to multiples of product basis states. -/
theorem isMonomialShift_zero_annihilationLeg {j x : V} (p : Λ.Path j x) :
    IsMonomialShift (fun _ ↦ (0 : ℤ)) 0
      (annihilationLeg χ u hc Λ s p : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  IsMonomialShift.of_apply (fun q ↦ (Function.update q.1 x false, fun e ↦ q.2 e + p.flow e • u))
    (fun q ↦ if q.1 x then 1 else 0) (fun q ↦ annihilationLeg_tensorBasis χ u hc Λ s p q.1 q.2)
    fun _ _ ↦ (add_zero _).symm

/-- **A fermionic creation leg is the hard-core creation leg up to signs.** -/
theorem isSignedOf_fermionCreationLeg {x j : V} (p : Λ.Path x j) :
    IsSignedOf (fermionCreationLeg χ u hc Λ s p : Module.End 𝕜 (StateSpace 𝕜 F V E))
      (creationLeg χ u hc Λ s p) := by
  have h : (fermionCreationLeg χ u hc Λ s p : Module.End 𝕜 (StateSpace 𝕜 F V E)) =
      (system χ u hc Λ s).jwString τ x * creationLeg χ u hc Λ s p := by
    rw [fermionCreationLeg, creationLeg, ← mul_assoc]
    rfl
  rw [h]
  exact isSignedOf_jwString_mul χ u hc Λ s x (isMonomialShift_zero_creationLeg χ u hc Λ s p)

/-- **A fermionic annihilation leg is the hard-core annihilation leg up to signs.** -/
theorem isSignedOf_fermionAnnihilationLeg {j x : V} (p : Λ.Path j x) :
    IsSignedOf (fermionAnnihilationLeg χ u hc Λ s p : Module.End 𝕜 (StateSpace 𝕜 F V E))
      (annihilationLeg χ u hc Λ s p) := by
  have hA : IsMonomialShift (fun _ ↦ (0 : ℤ)) 0
      ((system χ u hc Λ s).matterEmb x (annihilate 𝕜) : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
    IsMonomialShift.of_apply (fun q ↦ (Function.update q.1 x false, q.2))
      (fun q ↦ if q.1 x then 1 else 0) (fun q ↦ annihilate_tensorBasis χ u hc Λ s x q.1 q.2)
      fun _ _ ↦ (add_zero _).symm
  exact (IsSignedOf.refl _).mul (isSignedOf_jwString_mul χ u hc Λ s x hA) hA

/-- **A fermionic creation junction is the hard-core creation junction up to signs.** -/
theorem isSignedOf_fermionCreationJunction {j : V} (legs : List (Σ x : V, Λ.Path x j)) :
    IsSignedOf (fermionCreationJunction χ u hc Λ s legs : Module.End 𝕜 (StateSpace 𝕜 F V E))
      (creationJunction χ u hc Λ s legs) :=
  isSignedOf_list_prod legs _ _ (fun q _ ↦ isSignedOf_fermionCreationLeg χ u hc Λ s q.2)
    fun q _ ↦ isMonomialShift_zero_creationLeg χ u hc Λ s q.2

/-- **A fermionic annihilation junction is the hard-core annihilation junction up to signs.** -/
theorem isSignedOf_fermionAnnihilationJunction {j : V} (legs : List (Σ x : V, Λ.Path j x)) :
    IsSignedOf (fermionAnnihilationJunction χ u hc Λ s legs : Module.End 𝕜 (StateSpace 𝕜 F V E))
      (annihilationJunction χ u hc Λ s legs) :=
  isSignedOf_list_prod legs _ _ (fun q _ ↦ isSignedOf_fermionAnnihilationLeg χ u hc Λ s q.2)
    fun q _ ↦ isMonomialShift_zero_annihilationLeg χ u hc Λ s q.2

/-- Wilson loops and fermionic strings keep the particle number. -/
theorem isMonomialShift_particleNumber_of_mem_fermionLoopStringSet
    {W : Module.End 𝕜 (StateSpace 𝕜 F V E)} (hW : W ∈ fermionLoopStringSet χ u hc Λ s) :
    IsMonomialShift (particleNumber : (V → Bool) × (E → F) → ℤ) 0 W := by
  rcases hW with ⟨x, p, rfl⟩ | ⟨x, y, p, hxy, rfl⟩
  · exact isMonomialShift_particleNumber_wilsonLoop χ u hc Λ s p
  · exact (isSignedOf_fermionHopping χ u hc Λ s hxy p).isMonomialShift
      (isMonomialShift_particleNumber_hopping χ u hc Λ s hxy p)

/-- **A fermionic creation junction is not a combination of Wilson loops and fermionic strings
`ψ†U ψ`.** Over a ring of characteristic zero, the fermionic creation junction of a nonempty list
of paths with distinct starts is not a linear combination of products of Wilson loops and
fermionic strings after diagonal operators: those keep the particle number, and the junction
raises it by the number of its paths. -/
theorem fermionCreationJunction_notMem_span [Finite E] [CharZero 𝕜] {j : V}
    (legs : List (Σ x : V, Λ.Path x j)) (hnd : (legs.map Sigma.fst).Nodup) (hne : legs ≠ []) :
    fermionCreationJunction χ u hc Λ s legs ∉
      Submodule.span 𝕜 (closureDiagSet (fermionLoopStringSet χ u hc Λ s)) := by
  obtain ⟨σ, hσ, hJ⟩ :=
    isSignedOf_fermionCreationJunction (𝕜 := 𝕜) χ u hc Λ s legs ((fun _ ↦ false), 0)
  refine notMem_span_closureDiagSet_of_particleNumber
    (fun W hW ↦ isMonomialShift_particleNumber_of_mem_fermionLoopStringSet χ u hc Λ s hW)
    (IsUnit.of_mul_eq_one σ hσ) (p := (fun _ ↦ false, 0))
    (q := (fun v ↦ if v ∈ legs.map Sigma.fst then true else (fun _ : V ↦ false) v,
      fun e ↦ (0 : E → F) e + (legs.map fun q ↦ q.2.flow e).sum • u))
    (hJ.trans (by
      rw [creationJunction_tensorBasis χ u hc Λ s legs hnd (fun _ ↦ false) (fun _ _ ↦ rfl) 0]))
    ?_
  rw [particleNumber_creationJunction u Λ legs hnd]
  simpa [particleNumber] using hne

variable [Fintype E]

/-- **A fermionic creation junction of `m` paths with `m • u = 0` keeps the Gauss defects**: for
`ℤ_N` fluxes and `N` paths it commutes with every gauge transformation. -/
theorem isMonomialShift_fermionCreationJunction {j : V} (legs : List (Σ x : V, Λ.Path x j))
    (hlen : legs.length • u = 0) :
    IsMonomialShift (gaussDefects u Λ s) 0
      (fermionCreationJunction χ u hc Λ s legs : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  (isSignedOf_fermionCreationJunction χ u hc Λ s legs).isMonomialShift
    (isMonomialShift_creationJunction χ u hc Λ s legs hlen)

/-- **A fermionic annihilation junction of `m` paths with `m • u = 0` keeps the Gauss
defects.** -/
theorem isMonomialShift_fermionAnnihilationJunction {j : V} (legs : List (Σ x : V, Λ.Path j x))
    (hlen : legs.length • u = 0) :
    IsMonomialShift (gaussDefects u Λ s) 0
      (fermionAnnihilationJunction χ u hc Λ s legs : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  (isSignedOf_fermionAnnihilationJunction χ u hc Λ s legs).isMonomialShift
    (isMonomialShift_annihilationJunction χ u hc Λ s legs hlen)

end Legs

section ZMod

/-! ### The `ℤ_N` theory with fermionic matter -/

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {N : ℕ}
  (χ : Multiplicative (ZMod N) →* G →* 𝕜ˣ) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd 1) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)
  [LinearOrder V] [Fintype V]

/-- The gauge-invariant generators of the `ℤ_N` theory with fermionic matter: Wilson loops of
closed paths, fermionic strings `ψ†_x U(p) ψ_y` along open paths, and the fermionic creation and
annihilation junctions of `N` paths with distinct ends meeting at a common vertex. -/
def fermionZModInvariantSet : Set (Module.End 𝕜 (StateSpace 𝕜 (ZMod N) V E)) :=
  fermionLoopStringSet χ 1 hc Λ s ∪
    ({W | ∃ (j : V) (legs : List (Σ x : V, Λ.Path x j)), legs.length = N ∧
        (legs.map Sigma.fst).Nodup ∧ W = fermionCreationJunction χ 1 hc Λ s legs} ∪
      {W | ∃ (j : V) (legs : List (Σ x : V, Λ.Path j x)), legs.length = N ∧
        (legs.map Sigma.fst).Nodup ∧ W = fermionAnnihilationJunction χ 1 hc Λ s legs})

/-- The generators keep the Gauss defects. -/
theorem isMonomialShift_of_mem_fermionZModInvariantSet
    {W : Module.End 𝕜 (StateSpace 𝕜 (ZMod N) V E)} (hW : W ∈ fermionZModInvariantSet χ hc Λ s) :
    IsMonomialShift (gaussDefects (1 : ZMod N) Λ s) 0 W := by
  have hN : ∀ n : ℕ, n = N → n • (1 : ZMod N) = 0 := fun n hn ↦ by
    rw [hn, nsmul_eq_mul, mul_one, ZMod.natCast_self]
  rcases hW with (⟨x, p, rfl⟩ | ⟨x, y, p, hxy, rfl⟩) | ⟨j, legs, hlen, -, rfl⟩ |
    ⟨j, legs, hlen, -, rfl⟩
  · exact isMonomialShift_wilsonLoop χ 1 hc Λ s p
  · exact (isSignedOf_fermionHopping χ 1 hc Λ s hxy p).isMonomialShift
      (isMonomialShift_hopping χ 1 hc Λ s hxy p)
  · exact isMonomialShift_fermionCreationJunction χ 1 hc Λ s legs (hN _ hlen)
  · exact isMonomialShift_fermionAnnihilationJunction χ 1 hc Λ s legs (hN _ hlen)

/-- **Gauge-invariant operators of the `ℤ_N` theory with fermionic matter.** On a finite lattice
with the Jordan–Wigner fermions of an ordering of the vertices, for an injective pairing `χ` of
`ℤ_N` fluxes with the gauge group (for `ℤ_N` itself, a character taking a primitive `N`-th root
of unity, `LGT.FluxMatter.zmodPairing_injective`) and over a domain, an operator with finitely
many flux transfers commutes with every gauge transformation if and only if it is a linear
combination of products of Wilson loops, fermionic strings `ψ†_x U(p) ψ_y`, and fermionic creation
and annihilation junctions of `N` strings, after operators diagonal in the product basis. For
`N = 2` the junctions are the fermionic pair strings `ψ†_x U(p) ψ†_y` and `U(p) ψ_x ψ_y`. An
extension of arXiv:1503.02312v2, lines 807–812, to the `ℤ_N` theory of lines 815–887 with
dynamical fermions. -/
theorem commute_gauge_iff_mem_span_fermionZModInvariantSet [IsDomain 𝕜] [NeZero N]
    (hχ : Function.Injective χ) (T : Module.End 𝕜 (StateSpace 𝕜 (ZMod N) V E))
    (U : Finset (E → ZMod N))
    (hU : ∀ p q : (V → Bool) × (E → ZMod N),
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ZMod N)).repr
        (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0 → q.2 - p.2 ∈ U) :
    (∀ k : V → G, Commute T ((system χ 1 hc Λ s).gauge k : Module.End 𝕜 _)) ↔
      T ∈ Submodule.span 𝕜 (closureDiagSet (fermionZModInvariantSet χ hc Λ s)) := by
  refine ⟨fun hT ↦ ?_, fun hT k ↦ commute_gauge_of_mem_span χ 1 hc Λ s
    (fun W hW ↦ isMonomialShift_of_mem_fermionZModInvariantSet χ hc Λ s hW) hT k⟩
  refine mem_span_closureDiagSet_of_transfer _
    (fun a u ↦ ∀ v, Λ.divergence u v = (a v : ZMod N)) (fun a u ha ↦ ?_) T U hU
    fun p q hpq v ↦ ?_
  · refine exists_mem_closure_apply_tensorBasis_zmod χ hc Λ s _ (fun x p ↦ ?_)
      (fun x y p hxy ↦ ?_) (fun j legs hlen hnd ↦ ?_) (fun j legs hlen hnd ↦ ?_) a u ha
    · exact ⟨_, Or.inl (Or.inl ⟨x, p, rfl⟩), fun _ _ ↦ rfl⟩
    · exact ⟨_, Or.inl (Or.inr ⟨x, y, p, hxy, rfl⟩), fun occ l _ _ ↦
        isSignedOf_fermionHopping χ 1 hc Λ s hxy p (occ, l)⟩
    · exact ⟨_, Or.inr (Or.inl ⟨j, legs, hlen, hnd, rfl⟩), fun occ l _ ↦
        isSignedOf_fermionCreationJunction χ 1 hc Λ s legs (occ, l)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨j, legs, hlen, hnd, rfl⟩), fun occ l _ ↦
        isSignedOf_fermionAnnihilationJunction χ 1 hc Λ s legs (occ, l)⟩
  · have h := (gaussDefect_eq_iff (1 : ZMod N) Λ s p.1 q.1 p.2 q.2 v).mp
      (gaussDefect_eq_of_commute_gauge χ 1 hc Λ s hχ hT hpq v)
    rw [h, zsmul_one]

omit [Fintype E] in
/-- **The fermionic `ℤ_2` counterexample.** For `ℤ_2` fluxes, over a ring of characteristic zero,
and a path `p` between distinct vertices `x` and `y`, the fermionic pair string `ψ†_x U(p) ψ†_y`
commutes with every gauge transformation and is not a linear combination of products of Wilson
loops and fermionic strings `ψ†U ψ` after diagonal operators. The remark of arXiv:1503.02312v2,
lines 811–812, read for `ℤ_2` with dynamical fermions, needs the strings `ψ†U ψ†` and `U ψ ψ`. -/
theorem fermionPairCreation_commute_gauge_and_notMem_span [Fintype E] [CharZero 𝕜]
    (χ : Multiplicative (ZMod 2) →* G →* 𝕜ˣ) (hc : χ (Multiplicative.ofAdd 1) = c) {x y : V}
    (hxy : x ≠ y) (p : Λ.Path x y) :
    (∀ k : V → G, Commute (fermionPairCreation χ 1 hc Λ s p)
      ((system χ 1 hc Λ s).gauge k : Module.End 𝕜 (StateSpace 𝕜 (ZMod 2) V E))) ∧
      fermionPairCreation χ 1 hc Λ s p ∉
        Submodule.span 𝕜 (closureDiagSet (fermionLoopStringSet χ 1 hc Λ s)) := by
  rw [fermionPairCreation_eq]
  exact ⟨fun k ↦ commute_gauge_of_isMonomialShift χ 1 hc Λ s
      (isMonomialShift_fermionCreationJunction χ 1 hc Λ s [⟨x, p⟩, ⟨y, .nil y⟩]
        (by rw [List.length_cons, List.length_cons, List.length_nil]; decide)) k,
    fermionCreationJunction_notMem_span χ 1 hc Λ s _ (by simp [hxy]) (by simp)⟩

end ZMod

end FluxMatter

end LGT
