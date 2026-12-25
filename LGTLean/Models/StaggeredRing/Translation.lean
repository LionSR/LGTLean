/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Defs
import LGTLean.Models.StaggeredRing.Shift
import LGTLean.Realization.HardCoreFermion

/-!
# The translation of the ring in the tensor product realization

In the tensor product realization of a gauge system on the ring (`LGT.GaugeSystem.tensor`), with
the same matter space at every site and the same link space on every link, the translation by
one site is the conjugation by the cyclic permutation of the tensor factors, `v ↦ v + 1` on the
sites and `e ↦ e + 1` on the links (`LGT.StaggeredRing.tensorTranslation`). It is an algebra
automorphism of the operators on the state space and moves the operators of every site and every
link to the next. When the matter multiplets and the link variables are the same everywhere it
is a translation in the sense of `LGT.StaggeredRing.IsTranslation`
(`LGT.StaggeredRing.isTranslation_tensorTranslation`); the gauge transformations may differ from
site to site, as they do for the staggered background charges.

This constructs the translation that the fermionic translation `LGT.StaggeredRing.fermionShift`
is built from. The shift symmetry holds for the tensor product realization
(`LGT.StaggeredRing.tensor_fermionShift_hamiltonian`), where the fermionic translation is an
automorphism (`LGT.StaggeredRing.tensor_fermionShift_bijective`), and in particular for the
lattice Schwinger model on the ring, with hard-core fermions, the flux of an abelian group on
the links and arbitrary background charges, the staggered ones of `eq:Gaussferm` included
(`LGT.StaggeredRing.fluxMatter_fermionShift_hamiltonian`).

Sources: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, lines 530–549 (the translation
`T^{(1)}` by one site of a periodic chain), `eq:Hferm`, lines 243–248 (the Kogut–Susskind
Hamiltonian), and `eq:Gaussferm`, lines 257–260 (the staggered background charges
`½(1 - (-1)^n)`).

## Main definitions

* `LGT.StaggeredRing.tensorTranslation` — the translation by one site of the tensor product
  realization on the ring.

## Main results

* `LGT.StaggeredRing.isTranslation_tensorTranslation` — it is a translation of the gauge system.
* `LGT.StaggeredRing.tensor_fermionShift_hamiltonian` — **the shift symmetry** of the tensor
  product realization, `H(m) ↦ H(-m)`, and `LGT.StaggeredRing.tensor_fermionShift_bijective`.
* `LGT.StaggeredRing.fluxMatter_fermionShift_hamiltonian`,
  `LGT.StaggeredRing.fluxMatter_fermionShift_hamiltonian_zero` — the shift symmetry of the
  lattice Schwinger model on the ring.
-/

open scoped TensorProduct

namespace LGT

namespace StaggeredRing

section Tensor

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜} {M L : Type*} [AddCommGroup M] [Module 𝕜 M]
  [AddCommGroup L] [Module 𝕜 L] {N : ℕ}

variable (𝕜 M L N) in
/-- **The translation by one site** of the tensor product realization on the ring of `N + 1`
sites: the conjugation by the cyclic permutation `v ↦ v + 1` of the tensor factors of the sites
and of the links. -/
def tensorTranslation :
    Module.End 𝕜 ((⨂[𝕜] _ : Fin (N + 1), M) ⊗[𝕜] (⨂[𝕜] _ : Fin (N + 1), L)) ≃ₐ[𝕜]
      Module.End 𝕜 ((⨂[𝕜] _ : Fin (N + 1), M) ⊗[𝕜] (⨂[𝕜] _ : Fin (N + 1), L)) :=
  tensorRelabel 𝕜 M L (Equiv.addRight 1) (Equiv.addRight 1)

variable (link : Fin (N + 1) → GaugeLink D (Module.End 𝕜 L))
  (matter : Fin (N + 1) → Matter D (Module.End 𝕜 M))

/-- **The translation of the tensor product realization**: when the matter multiplets and the
link variables are the same at every site and on every link, the conjugation by the cyclic
permutation of the tensor factors is a translation of the gauge system on the ring. -/
theorem isTranslation_tensorTranslation (hψ : ∀ v, (matter (v + 1)).ψ = (matter v).ψ)
    (hψdag : ∀ v, (matter (v + 1)).ψdag = (matter v).ψdag)
    (hU : ∀ e, (link (e + 1)).U = (link e).U) (hUrev : ∀ e, (link (e + 1)).Urev = (link e).Urev) :
    IsTranslation (GaugeSystem.tensor (ML := fun _ ↦ L) (MM := fun _ ↦ M) (Ring.ring N) link matter)
      (tensorTranslation 𝕜 M L N).toAlgHom where
  matterEmb v a := GaugeSystem.tensorRelabel_matterEmb _ link matter _ _ v a
  linkEmb e b := GaugeSystem.tensorRelabel_linkEmb _ link matter _ _ e b
  ψ_succ := hψ
  ψdag_succ := hψdag
  U_succ := hU
  Urev_succ := hUrev

variable {t : Module.End 𝕜 M}
  (ht : ∀ v, ((GaugeSystem.tensor (ML := fun _ ↦ L) (MM := fun _ ↦ M) (Ring.ring N) link
    matter).matter v).IsJWString t)

/-- The fermionic translation of the tensor product realization is an algebra automorphism. -/
theorem tensor_fermionShift_bijective [Invertible (2 : 𝕜)] :
    Function.Bijective (fermionShift ht (tensorTranslation 𝕜 M L N).toAlgHom) :=
  (AlgEquiv.bijective (conjAlgEquiv 𝕜 (twistUnit ht))).comp
    (tensorTranslation 𝕜 M L N).bijective

/-- **The shift symmetry of the tensor product realization**: on a ring of even length, with the
same matter multiplets and link variables everywhere, the fermionic translation built from the
cyclic permutation of the tensor factors maps the Kogut–Susskind Hamiltonian of mass `m` to that
of mass `-m`: arXiv:1305.3765v2, `eq:Hferm`, lines 243–248, and lines 530–549. -/
theorem tensor_fermionShift_hamiltonian [Invertible (2 : 𝕜)]
    (hψ : ∀ v, (matter (v + 1)).ψ = (matter v).ψ)
    (hψdag : ∀ v, (matter (v + 1)).ψdag = (matter v).ψdag)
    (hU : ∀ e, (link (e + 1)).U = (link e).U) (hUrev : ∀ e, (link (e + 1)).Urev = (link e).Urev)
    {Nloc : Module.End 𝕜 M} (hNloc : Commute t Nloc) (hN : Even (N + 1)) (E : Module.End 𝕜 L)
    (ε ε' m : 𝕜) :
    fermionShift ht (tensorTranslation 𝕜 M L N).toAlgHom
        (hamiltonian (GaugeSystem.tensor (ML := fun _ ↦ L) (MM := fun _ ↦ M) (Ring.ring N) link
          matter) t E Nloc ε ε' m) =
      hamiltonian (GaugeSystem.tensor (ML := fun _ ↦ L) (MM := fun _ ↦ M) (Ring.ring N) link
        matter) t E Nloc ε ε' (-m) :=
  fermionShift_hamiltonian (isTranslation_tensorTranslation link matter hψ hψdag hU hUrev) ht
    hNloc hN E ε ε' m

end Tensor

section FluxMatter

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*}
  [AddCommGroup F] (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ}
  (hc : χ (Multiplicative.ofAdd u) = c) {N : ℕ} (s : Fin (N + 1) → ℤ)

/-- The translation of the abelian gauge theory with hard-core matter on the ring, for any
background charges `s`. -/
theorem isTranslation_fluxMatter :
    IsTranslation (FluxMatter.system χ u hc (Ring.ring N) s)
      (tensorTranslation 𝕜 (Bool →₀ 𝕜) (F →₀ 𝕜) N).toAlgHom :=
  have hψ (z z' : ℤ) : (matter c z).ψ = (matter c z').ψ := rfl
  have hψdag (z z' : ℤ) : (matter c z).ψdag = (matter c z').ψdag := rfl
  isTranslation_tensorTranslation _ _ (fun _ ↦ hψ _ _) (fun _ ↦ hψdag _ _) (fun _ ↦ rfl)
    fun _ ↦ rfl

/-- **The shift symmetry of the lattice Schwinger model on the ring**: for hard-core fermions
with the parity as Jordan–Wigner string, the flux of an abelian group on the links, an electric
energy `f` of the flux and any background charges, among them the staggered charges
`½(1 - (-1)^n)` of `eq:Gaussferm` (arXiv:1305.3765v2, lines 257–260), the fermionic translation
of a ring of even length maps the Kogut–Susskind Hamiltonian of mass `m` to that of mass `-m`:
arXiv:1305.3765v2, `eq:Hferm`, lines 243–248, and lines 530–549. -/
theorem fluxMatter_fermionShift_hamiltonian [Invertible (2 : 𝕜)] (hN : Even (N + 1)) (f : F → 𝕜)
    (ε ε' m : 𝕜) :
    fermionShift (S := FluxMatter.system χ u hc (Ring.ring N) s) (fun v ↦ isJWString_parity c (s v))
        (tensorTranslation 𝕜 (Bool →₀ 𝕜) (F →₀ 𝕜) N).toAlgHom
        (hamiltonian (FluxMatter.system χ u hc (Ring.ring N) s) (parity 𝕜) (fluxOperator f)
          (number 𝕜) ε ε' m) =
      hamiltonian (FluxMatter.system χ u hc (Ring.ring N) s) (parity 𝕜) (fluxOperator f)
        (number 𝕜) ε ε' (-m) :=
  fermionShift_hamiltonian (isTranslation_fluxMatter χ u hc s) _ commute_parity_number hN _ ε ε' m

/-- **The shift symmetry of the massless lattice Schwinger model on the ring**: at `m = 0` the
fermionic translation of a ring of even length leaves the Hamiltonian invariant. -/
theorem fluxMatter_fermionShift_hamiltonian_zero [Invertible (2 : 𝕜)] (hN : Even (N + 1))
    (f : F → 𝕜) (ε ε' : 𝕜) :
    fermionShift (S := FluxMatter.system χ u hc (Ring.ring N) s) (fun v ↦ isJWString_parity c (s v))
        (tensorTranslation 𝕜 (Bool →₀ 𝕜) (F →₀ 𝕜) N).toAlgHom
        (hamiltonian (FluxMatter.system χ u hc (Ring.ring N) s) (parity 𝕜) (fluxOperator f)
          (number 𝕜) ε ε' 0) =
      hamiltonian (FluxMatter.system χ u hc (Ring.ring N) s) (parity 𝕜) (fluxOperator f)
        (number 𝕜) ε ε' 0 :=
  fermionShift_hamiltonian_zero (isTranslation_fluxMatter χ u hc s) _ commute_parity_number hN _
    ε ε'

end FluxMatter

end StaggeredRing

end LGT
