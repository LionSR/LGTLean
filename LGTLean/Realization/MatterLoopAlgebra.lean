/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GaugeMatterLoopAlgebra
import LGTLean.Realization.MatterFieldAlgebra
import LGTLean.Realization.SpecialUnitaryGroup

/-!
# Loops, strings and junctions generate the gauge-invariant functions of links and matter

For a compact group `G` with a continuous representation `D` of dimension `N` whose image is
`SU(N)`, in particular for `SU(N)` in the fundamental representation, a polynomial in the links and
in the creation and annihilation multiplets of the matter is gauge invariant if and only if it is a
polynomial in

* the Wilson loops `tr D(hol_p g)`,
* the strings `ψ†_x D(hol_p g) ψ_y`,
* the junctions of `N` creation multiplets, or of `N` annihilation multiplets, transported to one
  vertex and contracted there with the determinant tensor

(`LGT.MatterFields.mem_stringAlgebra_iff`). The matter is bosonic or fermionic, the lattice may be
infinite and need not be connected, and the links are not truncated. Zohar, Cirac and Reznik,
arXiv:1503.02312v2, lines 807–812, name the loops and the strings only; for `SU(2)` the junctions
are not polynomials in them (`LGTLean/Models/SU2Lattice/Baryon.lean`). Recorded in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

This is the case without electric fields of `LGT.GaugeMatterFields.mem_stringAlgebra_iff`: the
functions of the links with values in the matter operators form an algebra on which a gauge
transformation acts by `X ↦ (g ↦ Θ_k X(k⁻¹ · g))` (`LGT.MatterFields.toGaugeMatterFields`).
-/

open Matrix

noncomputable section

namespace LGT

open LinkFunction GroupElement

namespace MatterFields

variable {G : Type*} [Group G] {N : ℕ} {D : G →* Matrix (Fin N) (Fin N) ℂ}
  {V E : Type*} {Λ : Lattice V E} {F 𝓜 : Type*} [Ring 𝓜] [Algebra ℂ 𝓜]
  (m : MatterFields D V F 𝓜)

/-- A function of links and matter is gauge invariant: transforming the matter is the same as
transforming the links. -/
def IsGaugeInvariant (m : MatterFields D V F 𝓜) (Λ : Lattice V E) (X : (E → G) → 𝓜) : Prop :=
  ∀ (k : V → G) (g : E → G), m.act k (X g) = X (gaugeAct (Λ := Λ) k g)

variable (Λ) in
/-- The functions of the links with values in the matter operators, as an algebra with links and
matter fields and without electric fields. -/
def toGaugeMatterFields : GaugeMatterFields D Λ PEmpty.{1} F ((E → G) → 𝓜) where
  link := ((Algebra.ofId ℂ 𝓜).compLeft (E → G)).comp (polynomialAlgebra D E).val
  loc := PEmpty.elim
  el f := f.elim
  act k := AlgHom.ofLinearMap
    { toFun := fun X g ↦ m.act k (X (gaugeAct (Λ := Λ) k⁻¹ g))
      map_add' := fun X Y ↦ funext fun g ↦ map_add _ _ _
      map_smul' := fun c X ↦ funext fun g ↦ map_smul _ _ _ }
    (funext fun g ↦ map_one (m.act k)) fun X Y ↦ funext fun g ↦ map_mul (m.act k) _ _
  act_link k p p' h := funext fun g ↦
    ((m.act k).commutes _).trans (congrArg (algebraMap ℂ 𝓜) (h g).symm)
  act_el _ f := f.elim
  el_link f := f.elim
  el_el f := f.elim
  mloc := m.loc
  ψ f a _ := m.ψ f a
  ψdag f a _ := m.ψdag f a
  act_ψ k f a := funext fun g ↦ (m.act_ψ k f a).trans (by simp)
  act_ψdag k f a := funext fun g ↦ (m.act_ψdag k f a).trans (by simp)
  commute_link p u _ := funext fun g ↦ Algebra.commutes _ _
  commute_el f := f.elim
  sgn := m.sgn
  exchange := by
    have h : ∀ u ∈ m.components, ∀ v ∈ m.components, ∃ c : ℂ, (fun _ : E → G ↦ u) * (fun _ ↦ v) =
        m.sgn • ((fun _ ↦ v) * fun _ ↦ u) + algebraMap ℂ _ c := fun u hu v hv ↦ by
      obtain ⟨c, hc⟩ := m.exchange u hu v hv
      exact ⟨c, funext fun _ ↦ hc⟩
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) _ (⟨t', rfl⟩ | ⟨t', rfl⟩)
    · exact h _ (.inl ⟨t, rfl⟩) _ (.inl ⟨t', rfl⟩)
    · exact h _ (.inl ⟨t, rfl⟩) _ (.inr ⟨t', rfl⟩)
    · exact h _ (.inr ⟨t, rfl⟩) _ (.inl ⟨t', rfl⟩)
    · exact h _ (.inr ⟨t, rfl⟩) _ (.inr ⟨t', rfl⟩)

theorem isGaugeInvariant_iff (X : (E → G) → 𝓜) :
    m.IsGaugeInvariant Λ X ↔ ∀ k, (m.toGaugeMatterFields Λ).act k X = X := by
  refine forall_congr' fun k ↦ ⟨fun h ↦ funext fun g ↦ ?_, fun h g ↦ ?_⟩
  · refine (h _).trans ?_
    rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]
  · refine Eq.trans ?_ (congrFun h (gaugeAct (Λ := Λ) k g))
    change _ = m.act k (X (gaugeAct k⁻¹ (gaugeAct k g)))
    rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]

theorem toGaugeMatterFields_fieldAlgebra :
    (m.toGaugeMatterFields Λ).fieldAlgebra = m.fieldAlgebra E := by
  rw [GaugeMatterFields.fieldAlgebra, ElectricFields.operatorAlgebra, ← Algebra.adjoin_union,
    fieldAlgebra]
  congr 1
  ext X
  constructor
  · rintro ((⟨p, rfl⟩ | ⟨t, rfl⟩) | (⟨t, rfl⟩ | ⟨t, rfl⟩))
    · exact .inl ⟨p.val, p.property, rfl⟩
    · exact t.1.elim
    · exact .inr ⟨_, m.ψ_mem_components t.1 t.2, rfl⟩
    · exact .inr ⟨_, m.ψdag_mem_components t.1 t.2, rfl⟩
  · rintro (⟨f, hf, rfl⟩ | ⟨u, ⟨t, rfl⟩ | ⟨t, rfl⟩, rfl⟩)
    · exact .inl (.inl ⟨⟨f, hf⟩, rfl⟩)
    · exact .inr (.inl ⟨t, rfl⟩)
    · exact .inr (.inr ⟨t, rfl⟩)

theorem toGaugeMatterFields_stringAlgebra :
    (m.toGaugeMatterFields Λ).stringAlgebra = m.stringAlgebra Λ := by
  let S := m.toGaugeMatterFields Λ
  have hline : ∀ {x y : V} (K : S.Line x y), ∃ p : Λ.Path x y, K = .path p := fun K ↦ by
    cases K with
    | path p => exact ⟨p, rfl⟩
    | insert f => exact f.elim
  have htr : ∀ {x : V} (p : Λ.Path x x), (ElectricFields.Line.toMatrix (S := S.toElectricFields)
      (.path p)).trace = fun g ↦ algebraMap ℂ 𝓜 (D (p.holonomy g)).trace := fun p ↦ by
    funext g
    simp only [Matrix.trace, Matrix.diag, Finset.sum_apply, map_sum]
    rfl
  have hstr : ∀ {f f' : F} (p : Λ.Path (m.loc f) (m.loc f')),
      S.string (f := f) (f' := f') (.path p) = m.string Λ p := fun p ↦ by
    funext g
    simp only [GaugeMatterFields.string, string, Finset.sum_apply, Algebra.smul_def]
    rfl
  have hjunc : ∀ (u : Fin N → Fin N → (E → G) → 𝓜) (g : E → G),
      GaugeMatterFields.junction u g = ∑ e : Fin N → Fin N, detTensor e •
        (List.ofFn fun i ↦ u i (e i) g).prod := fun u g ↦ by
    simp only [GaugeMatterFields.junction, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun e _ ↦ congrArg _ ?_
    rw [Pi.list_prod_apply, List.map_ofFn]
    rfl
  have hcr : ∀ {r : V} (f : Fin N → F) (p : ∀ i, Λ.Path (m.loc (f i)) r),
      GaugeMatterFields.junction (fun i ↦ S.creation (f i) (.path (p i))) =
        m.creationJunction Λ f p := fun f p ↦ by
    funext g
    simp only [hjunc, creationJunction, GaugeMatterFields.creation, Finset.sum_apply,
      Algebra.smul_def (A := 𝓜)]
    rfl
  have han : ∀ {r : V} (f : Fin N → F) (p : ∀ i, Λ.Path r (m.loc (f i))),
      GaugeMatterFields.junction (fun i ↦ S.annihilation (f i) (.path (p i))) =
        m.annihilationJunction Λ f p := fun f p ↦ by
    funext g
    simp only [hjunc, annihilationJunction, GaugeMatterFields.annihilation, Finset.sum_apply,
      Algebra.smul_def (A := 𝓜)]
    rfl
  rw [GaugeMatterFields.stringAlgebra, stringAlgebra]
  congr 1
  ext X
  constructor
  · rintro (((⟨x, K, rfl⟩ | ⟨f, f', K, rfl⟩) | ⟨r, f, K, rfl⟩) | ⟨r, f, K, rfl⟩)
    · obtain ⟨p, rfl⟩ := hline K
      exact .inl (.inl (.inl ⟨x, p, htr p⟩))
    · obtain ⟨p, rfl⟩ := hline K
      exact .inl (.inl (.inr ⟨f, f', p, hstr p⟩))
    · choose p hp using fun i ↦ hline (K i)
      obtain rfl : K = fun i ↦ .path (p i) := funext hp
      exact .inl (.inr ⟨r, f, p, hcr f p⟩)
    · choose p hp using fun i ↦ hline (K i)
      obtain rfl : K = fun i ↦ .path (p i) := funext hp
      exact .inr ⟨r, f, p, han f p⟩
  · rintro (((⟨x, p, rfl⟩ | ⟨f, f', p, rfl⟩) | ⟨r, f, p, rfl⟩) | ⟨r, f, p, rfl⟩)
    · exact .inl (.inl (.inl ⟨x, .path p, (htr p).symm⟩))
    · exact .inl (.inl (.inr ⟨f, f', .path p, (hstr p).symm⟩))
    · exact .inl (.inr ⟨r, f, fun i ↦ .path (p i), (hcr f p).symm⟩)
    · exact .inr ⟨r, f, fun i ↦ .path (p i), (han f p).symm⟩

section Generation

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The Wilson loops, the strings and the junctions of `N` strings generate the gauge-invariant
polynomials in the links and the matter fields** (the corrected form of arXiv:1503.02312,
lines 807–812, which omits the junctions). For a compact group with a continuous representation
`D` onto `SU(N)`, on any lattice, finite or infinite, with bosonic or fermionic matter: a
function of the links with values in the matter operators that is a polynomial in the matrix
elements of the `D(g_e)` and `D(g_e)⁻¹` and in the creation and annihilation multiplets is gauge
invariant if and only if it is a polynomial in the traces `tr D(hol_p g)`, the strings
`ψ†_x D(hol_p g) ψ_y` and the junctions. -/
theorem mem_stringAlgebra_iff (hD : Continuous D) (hdet : ∀ g, (D g).det = 1)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) (X : (E → G) → 𝓜) :
    X ∈ m.stringAlgebra Λ ↔ X ∈ m.fieldAlgebra E ∧ m.IsGaugeInvariant Λ X := by
  rw [← toGaugeMatterFields_stringAlgebra, ← toGaugeMatterFields_fieldAlgebra (Λ := Λ),
    isGaugeInvariant_iff]
  exact (m.toGaugeMatterFields Λ).mem_stringAlgebra_iff hD hdet hSU X

/-- **`SU(N)`**: the case of the fundamental representation. -/
theorem mem_stringAlgebra_specialUnitaryGroup_iff
    (m : MatterFields (specialUnitaryGroup (Fin N) ℂ).subtype V F 𝓜)
    (X : (E → specialUnitaryGroup (Fin N) ℂ) → 𝓜) :
    X ∈ m.stringAlgebra Λ ↔ X ∈ m.fieldAlgebra E ∧ m.IsGaugeInvariant Λ X :=
  mem_stringAlgebra_iff m continuous_subtypeVal
    (fun g ↦ (mem_specialUnitaryGroup_iff.mp g.property).2) (fun U hU ↦ ⟨⟨U, hU⟩, rfl⟩) X

end Generation

end MatterFields

end LGT
