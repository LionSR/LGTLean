/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Ring.LinkModel
import LGTLean.Net.CircuitControl
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Controllability of the `ℤ₂` gauge theory on a ring in the signs of the links

Let the generators of a circuit be hopping terms of sets of links, gauge terms of sets of links
and the mass term, and let the full hopping, gauge and mass terms be combinations of them. On the
subspace of the initial state `|+⋯+⟩ + |-⋯-⟩` the real Lie algebra of the circuit contains every
skew-adjoint operator of trace zero (`LGT.Z2Ring.LinkModel.mem_circuitLie`).

The rank-one operators of `LGT.Z2Ring.LinkModel.ket_mem` are combined with the criterion
`ManyBody.RankOneLie.Data.mem_of_trace_eq_zero`. This is a step to the statement of
arXiv:2606.05719v1, line 548.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open Module ManyBody ManyBody.RankOneLie

noncomputable section

namespace LGT.Z2Ring.LinkModel

variable {N : ℕ}

/-! ### The scalar product -/

/-- The standard scalar product of functions on a finite set. -/
def dot (X : Type*) [Fintype X] : (X → ℂ) →ₗ⋆[ℂ] (X → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f g ↦ ∑ x, star (f x) * g x)
    (fun f f' g ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun r f g ↦ by simp [Finset.mul_sum, mul_assoc])
    (fun f g g' ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun r f g ↦ by simp [Finset.mul_sum, mul_left_comm])

theorem dot_apply {X : Type*} [Fintype X] (f g : X → ℂ) :
    dot X f g = ∑ x, star (f x) * g x :=
  rfl

open scoped ComplexOrder in
theorem eq_zero_of_dot_self {X : Type*} [Fintype X] {f : X → ℂ} (h : dot X f f = 0) :
    f = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ star_mul_self_nonneg (f x)).1 h
  exact funext fun x ↦ by simpa using h1 x (Finset.mem_univ x)

variable [NeZero N]

/-! ### The generators -/

/-- The terms that occur as generators. -/
def IsTerm (T : End ℂ (LinkState N)) : Prop :=
  (∃ A, T = hopTerm A) ∨ (∃ A, T = gaugeTerm A) ∨ T = massTerm

omit [NeZero N] in
theorem dot_diag {h : (Fin N → Bool) → ℂ} (hh : ∀ x, star (h x) = h x) (f g : LinkState N) :
    dot _ (diag h f) g = dot _ f (diag h g) := by
  rw [dot_apply, dot_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [diag_apply, diag_apply, star_mul', hh]
  ring

omit [NeZero N] in
theorem star_sgn (b : Bool) : star (sgn b) = sgn b := by
  cases b <;> simp [sgn]

omit [NeZero N] in
theorem flipAt_flipAt (n : Fin N) (x : Fin N → Bool) : flipAt n (flipAt n x) = x := by
  funext m
  by_cases h : m = n
  · subst h; simp [flipAt_same]
  · simp [flipAt_ne h]

theorem sub_one_ne (h2 : 2 ≤ N) (n : Fin N) : n - 1 ≠ n := fun h ↦
  val_ne_add_one h2 n (by nth_rw 1 [← sub_add_cancel n 1]; rw [h])

theorem dot_hop (h2 : 2 ≤ N) (A : Finset (Fin N)) (f g : LinkState N) :
    dot _ (hopTerm A f) g = dot _ f (hopTerm A g) := by
  rw [dot_apply, dot_apply]
  simp only [hopTerm, flips_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x n ↦ star (f x) * _)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  refine Finset.sum_nbij' (flipAt n) (flipAt n) (by simp) (by simp)
    (fun x _ ↦ flipAt_flipAt n x) (fun x _ ↦ flipAt_flipAt n x) fun x _ ↦ ?_
  rw [flipAt_ne (sub_one_ne h2 n), flipAt_ne (val_ne_add_one h2 n).symm, flipAt_flipAt]
  split_ifs <;> simp

theorem dot_term (h2 : 2 ≤ N) {T : End ℂ (LinkState N)} (hT : IsTerm T) (f g : LinkState N) :
    dot _ (T f) g = dot _ f (T g) := by
  rcases hT with ⟨A, rfl⟩ | ⟨A, rfl⟩ | rfl
  · exact dot_hop h2 A f g
  · exact dot_diag (fun x ↦ by simp only [star_sum, star_sgn]) f g
  · exact dot_diag (fun x ↦ by simp only [massValue, star_sum, star_mul', star_sgn]) f g

/-! ### Fixed and moved states -/

omit [NeZero N] in
theorem diag_const (h : (Fin N → Bool) → ℂ) (b : Bool) :
    diag h (const b) = h (fun _ ↦ b) • const b := by
  funext x
  rw [diag_apply, Pi.smul_apply, smul_eq_mul, const]
  by_cases hx : x = fun _ ↦ b
  · rw [hx]
  · simp [hx]

omit [NeZero N] in
theorem amp_diag (h : (Fin N → Bool) → ℂ) (b : Bool) :
    amp b ∘ₗ diag h = h (fun _ ↦ b) • amp b :=
  rfl

theorem massValue_const (b : Bool) : massValue (N := N) (fun _ ↦ b) = N := by
  cases b <;> simp [massValue, sgn]

omit [NeZero N] in
theorem amp_const [NeZero N] (b b' : Bool) :
    amp (N := N) b (const b') = if b = b' then 1 else 0 := by
  change const b' (fun _ ↦ b) = _
  rw [const, Pi.single_apply]
  refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
  exact ⟨fun h ↦ congrFun h 0, fun h ↦ by rw [h]⟩

omit [NeZero N] in
theorem flipAt_const_ne (h2 : 2 ≤ N) (n : Fin N) (b b' : Bool) :
    flipAt n (fun _ ↦ b) ≠ fun _ ↦ b' := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : Fin N, m ≠ n := by
    by_cases h0 : n = ⟨0, by lia⟩
    · exact ⟨⟨1, by lia⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨_, Ne.symm h0⟩
  have h1 := congrFun h n
  have h3 := congrFun h m
  rw [flipAt_same] at h1
  rw [flipAt_ne hm] at h3
  rw [h3] at h1
  cases b' <;> simp at h1

theorem amp_hop_const (h2 : 2 ≤ N) (A : Finset (Fin N)) (b b' : Bool) :
    amp b (hopTerm A (const b')) = 0 := by
  change hopTerm A (const b') (fun _ ↦ b) = 0
  rw [hopTerm, flips_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [const, Pi.single_eq_of_ne (flipAt_const_ne h2 n b b'), ite_self]

theorem mass_hop_const (h2 : 2 ≤ N) (A : Finset (Fin N)) (b : Bool) :
    massTerm (hopTerm A (const b)) = (N - 4 : ℂ) • hopTerm (N := N) A (const b) := by
  funext x
  rw [massTerm, diag_apply, Pi.smul_apply, smul_eq_mul, hopTerm, flips_apply, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : flipAt n x = fun _ ↦ b
  · have hx : x = flipAt n fun _ ↦ b := by rw [← h, flipAt_flipAt]
    have h1 := massValue_flipAt h2 n fun _ ↦ b
    rw [massValue_const, ← hx] at h1
    rw [h1]
    congr 1
    cases b <;> simp [sgn] <;> ring
  · rw [const, Pi.single_eq_of_ne h]
    simp

theorem amp_hop_mass (h2 : 2 ≤ N) (A : Finset (Fin N)) (b : Bool) :
    (amp b ∘ₗ hopTerm A) ∘ₗ massTerm = (N - 4 : ℂ) • (amp (N := N) b ∘ₗ hopTerm A) := by
  refine LinearMap.ext fun f ↦ ?_
  change hopTerm A (massTerm f) (fun _ ↦ b) = (N - 4 : ℂ) * hopTerm A f fun _ ↦ b
  rw [hopTerm, flips_apply, flips_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [massTerm, diag_apply, massValue_flipAt h2, massValue_const]
  split_ifs
  · congr 1
    cases b <;> simp [sgn] <;> ring
  · simp

/-! ### The criterion on the subspace of the initial state -/

omit [NeZero N] in
theorem gauge_const_smul (b : Bool) : gaugeTerm Finset.univ (const (N := N) b) =
    (sgn b * N : ℂ) • const (N := N) b := by
  rw [gaugeTerm, diag_const]
  congr 1
  simp [mul_comm]

/-- **Controllability in the signs of the links.** Let the generators `Ts` be hopping terms of
sets of links, gauge terms of sets of links and the mass term, and let the full hopping, gauge and
mass terms be combinations of them. On the subspace of the state `|+⋯+⟩ + |-⋯-⟩` every
skew-adjoint operator of trace zero lies in the real Lie algebra generated by the `i T`. -/
theorem mem_circuitLie (hN : Even N) (h2 : 2 ≤ N) {Ts : List (End ℂ (LinkState N))}
    (hTs : ∀ T ∈ Ts, IsTerm T) (hT : hopTerm Finset.univ ∈ Submodule.span ℂ {T | T ∈ Ts})
    (hG : gaugeTerm Finset.univ ∈ Submodule.span ℂ {T | T ∈ Ts})
    (hM : massTerm ∈ Submodule.span ℂ {T | T ∈ Ts}) {r : ℂ} (hr : r ≠ 0)
    {X : End ℂ (circuitSubspace Ts (r • (const true + const false) : LinkState N))}
    (hX : IsSkew (dot _) X) (htr : LinearMap.trace ℂ _ X = 0) :
    X ∈ circuitLie Ts (r • (const true + const false) : LinkState N) := by
  refine mem_circuitLie_of_mem_lieSpan (dot _) (fun v ↦ eq_zero_of_dot_self)
    (fun T hT ↦ dot_term h2 (hTs T hT)) hX ?_
  set ψ : LinkState N := r • (const true + const false) with hψ
  set W := circuitSubspace Ts ψ with hW
  set 𝔤 := LieSubalgebra.lieSpan ℂ (End ℂ W) {X | ∃ T, ∃ hT : T ∈ Ts, X = restrictGen T hT} with h𝔤
  -- the operators that preserve the subspace and restrict to elements of the Lie algebra
  let 𝔨 : LieSubalgebra ℂ (End ℂ (LinkState N)) :=
    { carrier := {Y | ∃ h : ∀ v ∈ W, Y v ∈ W, Y.restrict h ∈ 𝔤}
      add_mem' := by
        rintro Y Z ⟨h, hY⟩ ⟨h', hZ⟩
        exact ⟨fun v hv ↦ W.add_mem (h v hv) (h' v hv), 𝔤.add_mem hY hZ⟩
      zero_mem' := ⟨fun v _ ↦ W.zero_mem, 𝔤.zero_mem⟩
      smul_mem' := by
        rintro c Y ⟨h, hY⟩
        exact ⟨fun v hv ↦ W.smul_mem c (h v hv), 𝔤.smul_mem c hY⟩
      lie_mem' := by
        rintro Y Z ⟨h, hY⟩ ⟨h', hZ⟩
        refine ⟨fun v hv ↦ ?_, 𝔤.lie_mem hY hZ⟩
        rw [Ring.lie_def]
        exact W.sub_mem (h _ (h' v hv)) (h' _ (h v hv)) }
  have hgen : ∀ T ∈ Ts, T ∈ 𝔨 := fun T hT ↦
    ⟨fun _ ↦ map_mem_circuitSubspace hT, LieSubalgebra.subset_lieSpan ⟨T, hT, rfl⟩⟩
  have hspan : Submodule.span ℂ {T | T ∈ Ts} ≤ 𝔨.toSubmodule := Submodule.span_le.2 hgen
  have hG' : gaugeTerm Finset.univ ∈ 𝔨 := hspan hG
  have hM' : massTerm ∈ 𝔨 := hspan hM
  have hk := ket_mem (𝔨 := 𝔨) hN h2 (hspan hT) hG' hM'
  -- the two constant states lie in the subspace
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hψW : ψ ∈ W := mem_circuitSubspace_self
  have hcW : ∀ b, const b ∈ W := by
    have h1 : gaugeTerm Finset.univ ψ ∈ W := hG'.choose ψ hψW
    have h3 : gaugeTerm Finset.univ ψ = r • ((N : ℂ) • const true - (N : ℂ) • const false) := by
      rw [hψ, map_smul, map_add, gauge_const_smul, gauge_const_smul]
      congr 1
      simp [sgn, sub_eq_add_neg]
    intro b
    have h5 := W.smul_mem (r⁻¹ * (1 / 2)) (W.add_mem hψW (W.smul_mem (sgn b * (N : ℂ)⁻¹) h1))
    convert h5 using 1
    rw [h3, hψ]
    funext x
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    cases b <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;> ring
  let e : Bool → W := fun b ↦ ⟨const b, hcW b⟩
  let α : Bool → Dual ℂ W := fun b ↦ amp b ∘ₗ W.subtype
  have hα : ∀ b b', α b (e b') = if b = b' then 1 else 0 := amp_const
  have hket : ∀ b, ket (e b) (α !b) ∈ 𝔤 := fun b ↦ (hk b).choose_spec
  have hne : (N : ℂ) ≠ N - 4 := fun h ↦ by
    have : (4 : ℂ) = 0 := by linear_combination h
    norm_num at this
  have D : RankOneLie.Data 𝔤 (e true) (e false) (α true) (α false) (massTerm.restrict hM'.choose)
      N (N - 4) {X | ∃ T, ∃ hT : T ∈ Ts, X = restrictGen T hT} :=
    { aa := by rw [hα]; rfl
      ab := by rw [hα]; rfl
      ba := by rw [hα]; rfl
      bb := by rw [hα]; rfl
      ket_ab := hket true
      ket_ba := hket false
      mem_M := hM'.choose_spec
      Ma := Subtype.ext (by
        change massTerm (const true) = (N : ℂ) • const true
        rw [massTerm, diag_const, massValue_const])
      Mb := Subtype.ext (by
        change massTerm (const false) = (N : ℂ) • const false
        rw [massTerm, diag_const, massValue_const])
      Ma' := LinearMap.ext fun v ↦ by
        change massValue (fun _ ↦ true) * _ = _
        rw [massValue_const]
        rfl
      Mb' := LinearMap.ext fun v ↦ by
        change massValue (fun _ ↦ false) * _ = _
        rw [massValue_const]
        rfl
      ne := hne
      mem := fun Y hY ↦ LieSubalgebra.subset_lieSpan hY
      cases := by
        have hdiag : ∀ (h : (Fin N → Bool) → ℂ) (hT : diag h ∈ Ts),
            Fixes (e true) (e false) (α true) (α false) (restrictGen (φ := ψ) (diag h) hT) :=
          fun h hT ↦ ⟨⟨h fun _ ↦ true, Subtype.ext (diag_const h true), rfl⟩,
            ⟨h fun _ ↦ false, Subtype.ext (diag_const h false), rfl⟩⟩
        rintro _ ⟨T, hT, rfl⟩
        rcases hTs T hT with ⟨A, rfl⟩ | ⟨A, rfl⟩ | rfl
        · right
          exact ⟨amp_hop_const h2 A true true, amp_hop_const h2 A false true,
            amp_hop_const h2 A true false, amp_hop_const h2 A false false,
            Subtype.ext (mass_hop_const h2 A true), Subtype.ext (mass_hop_const h2 A false),
            LinearMap.ext fun v ↦ LinearMap.congr_fun (amp_hop_mass h2 A true) v,
            LinearMap.ext fun v ↦ LinearMap.congr_fun (amp_hop_mass h2 A false) v⟩
        · exact Or.inl (hdiag _ hT)
        · exact Or.inl (hdiag _ hT)
      span := by
        intro U ha hb hU
        have h1 : W ≤ U.map W.subtype := by
          refine circuitSubspace_le ⟨r • (e true + e false),
            U.smul_mem r (U.add_mem ha hb), rfl⟩ ?_
          rintro T hT _ ⟨v, hv, rfl⟩
          exact ⟨restrictGen T hT v, hU _ ⟨T, hT, rfl⟩ v hv, rfl⟩
        refine eq_top_iff.2 fun v _ ↦ ?_
        obtain ⟨w, hw, h⟩ := h1 v.property
        rwa [← Subtype.ext h] }
  refine D.mem_of_trace_eq_zero (fun U ha hb hU ↦ ?_) htr
  -- the vectors on which the functionals of `U` vanish are orthogonal to the subspace
  have h0 : U.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_
    rw [Submodule.mem_dualCoannihilator] at hw
    have hconst : ∀ b (f : LinkState N), dot _ f (const b) = star (amp b f) := by
      intro b f
      rw [dot_apply, Finset.sum_eq_single (fun _ ↦ b) (fun x _ hx ↦ by simp [const, hx])
        (by simp)]
      simp [const, amp]
    let P : Submodule ℂ (LinkState N) :=
      { carrier := {v | ∀ w' : W, (∀ f ∈ U, f w' = 0) → dot _ (w' : LinkState N) v = 0}
        add_mem' := fun {v v'} h h' w' hw' ↦ by rw [map_add, h w' hw', h' w' hw', add_zero]
        zero_mem' := fun w' _ ↦ map_zero _
        smul_mem' := fun c v h w' hw' ↦ by rw [map_smul, h w' hw', smul_zero] }
    have hP : W ≤ P := by
      refine circuitSubspace_le (fun w' hw' ↦ ?_) fun T hT v hv w' hw' ↦ ?_
      · have h1 : amp true (w' : LinkState N) = 0 := hw' _ ha
        have h3 : amp false (w' : LinkState N) = 0 := hw' _ hb
        rw [hψ, map_smul, map_add, hconst, hconst, h1, h3]
        simp
      · rw [← dot_term h2 (hTs T hT)]
        exact hv (restrictGen T hT w') fun f hf ↦ hw' _ (hU _ ⟨T, hT, rfl⟩ f hf)
    exact Subtype.ext (eq_zero_of_dot_self (hP w.property w hw))
  have h3 := Subspace.dualCoannihilator_dualAnnihilator_eq (W := U)
  rw [← h3, h0, Submodule.dualAnnihilator_bot]

end LGT.Z2Ring.LinkModel
