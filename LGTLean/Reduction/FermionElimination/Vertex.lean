/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.Core

/-!
# Elimination of fermionic matter: the transformation of a link variable

At a vertex `x` the transformation is `𝒰_x = V_k ⋯ V_1`, one building block
`V_i = P_i^{(1 - C_i)/2}` for every incident link `i`, with `C_i = i c_x ζ_i`, in a fixed order of
the links (`Ulocdef`). This file computes the conjugation `𝒰_x X 𝒰_x†` for an ordered list of
links, from the relations of the auxiliary Majorana modes and of the operators `P` only:

* operators commuting with every `C_i` and `P_i` are fixed;
* the Majorana mode `c_x` becomes `(∏_i P_i) c_x`;
* a link variable `U` on the link at position `r` becomes `(∏_{i > r} P_i) · i c_x ζ_r · U`: the
  block of its own link contributes `C_r`, and the blocks after it contribute the operators `P`
  of their links.

For a link from `x` to `y` this gives the transformation of the source,
`𝒰 U 𝒰† = i ξ (1 - 2 f f†) c_x U c_y` with `f f† = ½(1 + i ζ_r ζ'_r)`, and the sign factor `ξ`
is the product of the operators `P` of the links after the link at `x` and after it at `y`. For
the order `h, v, h', v'` of the square lattice this is the factor `ξ_h = P_{x,2} P_{x,3} P_{x,4}
P_{y,4}` of the source, and so for every lattice with ordered incident links.

Source: Zohar and Cirac, arXiv:1805.05347, lines 225–255 (`Ulocdef`, `Urtrans`, `sgnfactors`)
and the appendix, lines 545–560.

## Main definitions

* `LGT.FermionElimination.vertexConj` — conjugation by `𝒰_x`, the block of the first link first.

## Main results

* `LGT.FermionElimination.vertexConj_c` — `𝒰_x c_x 𝒰_x† = (∏ P_i) c_x`.
* `LGT.FermionElimination.vertexConj_link` — the transformation of a link variable at a vertex.
* `LGT.FermionElimination.conj_link` — `Urtrans`.
-/

noncomputable section

namespace LGT

namespace FermionElimination

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Conjugation by a building block. -/
def vConj (C P Y : R) : R :=
  vOp C P * Y * vOp C P

theorem vConj_mul {C P : R} (hC : C * C = 1) (hP : P * P = 1) (hCP : Commute C P) (Y Z : R) :
    vConj C P (Y * Z) = vConj C P Y * vConj C P Z := by
  unfold vConj
  rw [show vOp C P * Y * vOp C P * (vOp C P * Z * vOp C P) =
      vOp C P * Y * (vOp C P * vOp C P) * Z * vOp C P by noncomm_ring,
    vOp_mul_self hC hP hCP, mul_one]
  noncomm_ring

theorem vConj_smul (C P Y : R) (z : ℂ) : vConj C P (z • Y) = z • vConj C P Y := by
  simp [vConj]

/-- `i c ζ`. -/
def cOp (c ζ : R) : R :=
  Complex.I • (c * ζ)

/-- The relations at a vertex: the Majorana mode `c` and the modes `ζ_i` of the incident links
square to one and anticommute, the operators `P_i` are involutions commuting with each other and
with the Majorana modes. The list holds the pairs `(ζ_i, P_i)` in the order of `𝒰_x`. -/
structure VertexRel (c : R) (Ls : List (R × R)) : Prop where
  c_sq : c * c = 1
  ζ_sq : ∀ p ∈ Ls, p.1 * p.1 = 1
  c_ζ : ∀ p ∈ Ls, c * p.1 = -(p.1 * c)
  ζ_ζ : Ls.Pairwise fun p q ↦ p.1 * q.1 = -(q.1 * p.1)
  P_sq : ∀ p ∈ Ls, p.2 * p.2 = 1
  P_c : ∀ p ∈ Ls, Commute p.2 c
  P_ζ : ∀ p ∈ Ls, ∀ q ∈ Ls, Commute p.2 q.1
  P_P : ∀ p ∈ Ls, ∀ q ∈ Ls, Commute p.2 q.2

omit [Algebra ℂ R] in
/-- An element anticommuting with two elements commutes with their product. -/
theorem commute_mul_of_anticomm {a b d : R} (hb : a * b = -(b * a)) (hd : a * d = -(d * a)) :
    Commute a (b * d) := by
  change a * (b * d) = b * d * a
  rw [← mul_assoc, hb, neg_mul, mul_assoc, hd, mul_neg, neg_neg, mul_assoc]

theorem commute_cOp_of_anticomm {a c ζ : R} (hc : a * c = -(c * a)) (hζ : a * ζ = -(ζ * a)) :
    Commute a (cOp c ζ) :=
  (commute_mul_of_anticomm hc hζ).smul_right _

theorem cOp_mul_self {c ζ : R} (hc : c * c = 1) (hζ : ζ * ζ = 1) (hcζ : c * ζ = -(ζ * c)) :
    cOp c ζ * cOp c ζ = 1 := by
  have hk : c * ζ * (c * ζ) = -1 := by
    rw [show c * ζ * (c * ζ) = c * (ζ * c) * ζ by noncomm_ring,
      show ζ * c = -(c * ζ) by rw [hcζ, neg_neg],
      show c * -(c * ζ) * ζ = -(c * c * (ζ * ζ)) by noncomm_ring, hc, hζ, one_mul]
  rw [cOp, smul_mul_smul_comm, Complex.I_mul_I, hk, neg_smul, one_smul, neg_neg]

theorem cOp_anticomm_c {c ζ : R} (hc : c * c = 1) (hcζ : c * ζ = -(ζ * c)) :
    c * cOp c ζ = -(cOp c ζ * c) := by
  rw [cOp, mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  rw [← mul_assoc, hc, one_mul, mul_assoc, show ζ * c = -(c * ζ) by rw [hcζ, neg_neg], mul_neg,
    ← mul_assoc, hc, one_mul, neg_neg]

theorem commute_P_cOp {P c ζ : R} (hc : Commute P c) (hζ : Commute P ζ) :
    Commute P (cOp c ζ) :=
  (hc.mul_right hζ).smul_right _

/-- Conjugation by `𝒰_x = V_k ⋯ V_1`: the block of the first link of the list first. -/
def vertexConj (c : R) (Ls : List (R × R)) (Y : R) : R :=
  Ls.foldl (fun acc p ↦ vConj (cOp c p.1) p.2 acc) Y

@[simp]
theorem vertexConj_nil (c Y : R) : vertexConj c [] Y = Y :=
  rfl

theorem vertexConj_cons (c : R) (p : R × R) (Ls : List (R × R)) (Y : R) :
    vertexConj c (p :: Ls) Y = vertexConj c Ls (vConj (cOp c p.1) p.2 Y) :=
  rfl

theorem vertexConj_append (c : R) (L₁ L₂ : List (R × R)) (Y : R) :
    vertexConj c (L₁ ++ L₂) Y = vertexConj c L₂ (vertexConj c L₁ Y) := by
  simp [vertexConj, List.foldl_append]

omit [Algebra ℂ R] in
theorem VertexRel.tail {c : R} {p : R × R} {Ls : List (R × R)} (h : VertexRel c (p :: Ls)) :
    VertexRel c Ls where
  c_sq := h.c_sq
  ζ_sq q hq := h.ζ_sq q (List.mem_cons_of_mem _ hq)
  c_ζ q hq := h.c_ζ q (List.mem_cons_of_mem _ hq)
  ζ_ζ := (List.pairwise_cons.mp h.ζ_ζ).2
  P_sq q hq := h.P_sq q (List.mem_cons_of_mem _ hq)
  P_c q hq := h.P_c q (List.mem_cons_of_mem _ hq)
  P_ζ q hq q' hq' := h.P_ζ q (List.mem_cons_of_mem _ hq) q' (List.mem_cons_of_mem _ hq')
  P_P q hq q' hq' := h.P_P q (List.mem_cons_of_mem _ hq) q' (List.mem_cons_of_mem _ hq')

theorem VertexRel.cOp_sq {c : R} {Ls : List (R × R)} (h : VertexRel c Ls) {p : R × R}
    (hp : p ∈ Ls) : cOp c p.1 * cOp c p.1 = 1 :=
  cOp_mul_self h.c_sq (h.ζ_sq p hp) (h.c_ζ p hp)

theorem VertexRel.commute_cOp_P {c : R} {Ls : List (R × R)} (h : VertexRel c Ls) {p : R × R}
    (hp : p ∈ Ls) : Commute (cOp c p.1) p.2 :=
  (commute_P_cOp (h.P_c p hp) (h.P_ζ p hp p hp)).symm

/-- The conjugation by `𝒰_x` is multiplicative. -/
theorem vertexConj_mul {c : R} {Ls : List (R × R)} (h : VertexRel c Ls) (Y Z : R) :
    vertexConj c Ls (Y * Z) = vertexConj c Ls Y * vertexConj c Ls Z := by
  induction Ls generalizing Y Z with
  | nil => rfl
  | cons p Ls ih =>
    rw [vertexConj_cons, vertexConj_cons, vertexConj_cons,
      vConj_mul (h.cOp_sq (List.mem_cons_self ..)) (h.P_sq p (List.mem_cons_self ..))
        (h.commute_cOp_P (List.mem_cons_self ..)), ih h.tail]

theorem vertexConj_smul (c : R) (Ls : List (R × R)) (Y : R) (z : ℂ) :
    vertexConj c Ls (z • Y) = z • vertexConj c Ls Y := by
  induction Ls generalizing Y with
  | nil => rfl
  | cons p Ls ih => rw [vertexConj_cons, vertexConj_cons, vConj_smul, ih]

/-- **Operators commuting with every `C_i` and `P_i` are fixed by `𝒰_x`.** -/
theorem vertexConj_of_commute {c : R} {Ls : List (R × R)} (h : VertexRel c Ls) {Y : R}
    (hY : ∀ p ∈ Ls, Commute Y (cOp c p.1) ∧ Commute Y p.2) : vertexConj c Ls Y = Y := by
  induction Ls with
  | nil => rfl
  | cons p Ls ih =>
    have hp := List.mem_cons_self (a := p) (l := Ls)
    rw [vertexConj_cons, vConj, vOp_conj_of_commute (h.cOp_sq hp) (h.P_sq p hp)
      (h.commute_cOp_P hp) (hY p hp).1 (hY p hp).2]
    exact ih h.tail fun q hq ↦ hY q (List.mem_cons_of_mem _ hq)

/-- **`𝒰_x c_x 𝒰_x† = (∏_i P_i) c_x`.** Source: arXiv:1805.05347, `ctrans`, line 546. -/
theorem vertexConj_c {c : R} {Ls : List (R × R)} (h : VertexRel c Ls) {Y : R}
    (hY : ∀ p ∈ Ls, Commute Y (cOp c p.1) ∧ Commute Y p.2) :
    vertexConj c Ls (Y * c) = Y * ((Ls.map Prod.snd).prod * c) := by
  induction Ls generalizing Y with
  | nil => simp
  | cons p Ls ih =>
    have hp := List.mem_cons_self (a := p) (l := Ls)
    rw [vertexConj_cons, vConj, show vOp (cOp c p.1) p.2 * (Y * c) * vOp (cOp c p.1) p.2 =
        (vOp (cOp c p.1) p.2 * Y * vOp (cOp c p.1) p.2) *
          (vOp (cOp c p.1) p.2 * c * vOp (cOp c p.1) p.2) by
      rw [show vOp (cOp c p.1) p.2 * Y * vOp (cOp c p.1) p.2 *
          (vOp (cOp c p.1) p.2 * c * vOp (cOp c p.1) p.2) =
          vOp (cOp c p.1) p.2 * Y * (vOp (cOp c p.1) p.2 * vOp (cOp c p.1) p.2) * c *
            vOp (cOp c p.1) p.2 by noncomm_ring,
        vOp_mul_self (h.cOp_sq hp) (h.P_sq p hp) (h.commute_cOp_P hp)]
      noncomm_ring,
      vOp_conj_of_commute (h.cOp_sq hp) (h.P_sq p hp) (h.commute_cOp_P hp) (hY p hp).1
        (hY p hp).2,
      vOp_conj_anticomm_C (h.cOp_sq hp) (h.commute_cOp_P hp) (cOp_anticomm_c h.c_sq (h.c_ζ p hp))
        (h.P_c p hp).symm, ← mul_assoc]
    rw [ih h.tail]
    · simp [mul_assoc]
    · intro q hq
      have hq' := List.mem_cons_of_mem p hq
      refine ⟨(hY q hq').1.mul_left (commute_P_cOp (h.P_c p hp) (h.P_ζ p hp q hq')),
        (hY q hq').2.mul_left (h.P_P p hp q hq')⟩

omit [Algebra ℂ R] in
theorem VertexRel.sublist {c : R} {L L' : List (R × R)} (h : VertexRel c L)
    (hs : List.Sublist L' L) :
    VertexRel c L' where
  c_sq := h.c_sq
  ζ_sq q hq := h.ζ_sq q (hs.subset hq)
  c_ζ q hq := h.c_ζ q (hs.subset hq)
  ζ_ζ := h.ζ_ζ.sublist hs
  P_sq q hq := h.P_sq q (hs.subset hq)
  P_c q hq := h.P_c q (hs.subset hq)
  P_ζ q hq q' hq' := h.P_ζ q (hs.subset hq) q' (hs.subset hq')
  P_P q hq q' hq' := h.P_P q (hs.subset hq) q' (hs.subset hq')

/-- **The transformation of a link variable at one end.** Let the link sit at position `r` of the
ordered list of links of `x`, with Majorana mode `ζ` and operator `P`. If `U` anticommutes with
`P` and commutes with all other blocks, then `𝒰_x U 𝒰_x† = (∏_{i > r} P_i) · i c_x ζ · U`.
Source: arXiv:1805.05347, lines 545–551. -/
theorem vertexConj_link {c ζ P U : R} {B A : List (R × R)}
    (h : VertexRel c (B ++ (ζ, P) :: A))
    (hUB : ∀ p ∈ B, Commute U (cOp c p.1) ∧ Commute U p.2)
    (hUA : ∀ p ∈ A, Commute U (cOp c p.1) ∧ Commute U p.2)
    (hUc : Commute U (cOp c ζ)) (hUP : P * U = -(U * P)) :
    vertexConj c (B ++ (ζ, P) :: A) U = (A.map Prod.snd).prod * cOp c ζ * U := by
  have hB : VertexRel c B := h.sublist (List.sublist_append_left _ _)
  have hrA : VertexRel c ((ζ, P) :: A) := h.sublist (List.sublist_append_right _ _)
  have hA : VertexRel c A := hrA.tail
  have hmem : (ζ, P) ∈ (ζ, P) :: A := List.mem_cons_self
  rw [vertexConj_append, vertexConj_of_commute hB hUB, vertexConj_cons, vConj,
    vOp_conj_anticomm_P (hrA.cOp_sq hmem) (hrA.P_sq _ hmem) (hrA.commute_cOp_P hmem) hUc hUP,
    vertexConj_mul hA, vertexConj_of_commute hA hUA,
    show cOp c ζ = Complex.I • (c * ζ) from rfl, vertexConj_smul, vertexConj_mul hA]
  have hζ : vertexConj c A ζ = ζ := by
    refine vertexConj_of_commute hA fun q hq ↦ ⟨?_, (hrA.P_ζ q (List.mem_cons_of_mem _ hq) _
      hmem).symm⟩
    have hζq := (List.pairwise_cons.mp hrA.ζ_ζ).1 q hq
    have hζc : ζ * c = -(c * ζ) := by rw [hrA.c_ζ _ hmem, neg_neg]
    exact commute_cOp_of_anticomm hζc hζq
  have hc := vertexConj_c hA (Y := 1) fun q _ ↦ ⟨Commute.one_left _, Commute.one_left _⟩
  rw [one_mul, one_mul] at hc
  rw [hc, hζ]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- **The transformation of a link variable**, `Urtrans`: for a link from `x` to `y` with
operator `P`, at position `r` in the order of `x` and `r'` in the order of `y`,
`𝒰 U 𝒰† = (∏_{i > r} P_i) · i c_x ζ_x · (∏_{i > r'} P_i) · i c_y ζ_y · U`. The hypothesis `hfix`
says that the factor produced at `x` is fixed by the blocks at `y`, which holds since its
Majorana modes anticommute with those of `y` and the operators `P` commute with all of them.
Source: arXiv:1805.05347, `Urtrans`, lines 244–255. -/
theorem conj_link {cx cy ζx ζy P U : R} {Bx Ax By Ay : List (R × R)}
    (hx : VertexRel cx (Bx ++ (ζx, P) :: Ax)) (hy : VertexRel cy (By ++ (ζy, P) :: Ay))
    (hUx : ∀ p ∈ Bx ++ Ax, Commute U (cOp cx p.1) ∧ Commute U p.2)
    (hUy : ∀ p ∈ By ++ Ay, Commute U (cOp cy p.1) ∧ Commute U p.2)
    (hUcx : Commute U (cOp cx ζx)) (hUcy : Commute U (cOp cy ζy)) (hUP : P * U = -(U * P))
    (hfix : ∀ q ∈ By ++ (ζy, P) :: Ay,
      Commute ((Ax.map Prod.snd).prod * cOp cx ζx) (cOp cy q.1) ∧
        Commute ((Ax.map Prod.snd).prod * cOp cx ζx) q.2) :
    vertexConj cy (By ++ (ζy, P) :: Ay) (vertexConj cx (Bx ++ (ζx, P) :: Ax) U) =
      (Ax.map Prod.snd).prod * cOp cx ζx * ((Ay.map Prod.snd).prod * cOp cy ζy * U) := by
  rw [vertexConj_link hx (fun p hp ↦ hUx p (List.mem_append_left _ hp))
      (fun p hp ↦ hUx p (List.mem_append_right _ hp)) hUcx hUP,
    vertexConj_mul hy, vertexConj_of_commute hy hfix,
    vertexConj_link hy (fun p hp ↦ hUy p (List.mem_append_left _ hp))
      (fun p hp ↦ hUy p (List.mem_append_right _ hp)) hUcy hUP]

/-- The rearrangement of `Urtrans` into the form of the source. -/
theorem cOp_mul_cOp {cx cy ζx ζy : R} (hcxζy : cx * ζy = -(ζy * cx))
    (hζxcy : ζx * cy = -(cy * ζx)) (hcyζy : cy * ζy = -(ζy * cy))
    (hcxζx : cx * ζx = -(ζx * cx)) :
    Complex.I • (cx * ζx) * (Complex.I • (cy * ζy)) =
      Complex.I • ((-Complex.I) • (ζx * ζy) * cx * cy) := by
  have h1 : cx * ζx * (cy * ζy) = -(cx * cy * (ζx * ζy)) := by
    rw [show cx * ζx * (cy * ζy) = cx * (ζx * cy) * ζy by noncomm_ring, hζxcy]; noncomm_ring
  have h2 : ζx * ζy * cx * cy = cx * cy * (ζx * ζy) := by
    have a1 : ζx * ζy * cx = cx * (ζx * ζy) := by
      rw [mul_assoc, show ζy * cx = -(cx * ζy) by rw [hcxζy, neg_neg], mul_neg, ← mul_assoc,
        show ζx * cx = -(cx * ζx) by rw [hcxζx, neg_neg], neg_mul, neg_neg, mul_assoc]
    have a2 : ζx * ζy * cy = cy * (ζx * ζy) := by
      rw [mul_assoc, show ζy * cy = -(cy * ζy) by rw [hcyζy, neg_neg], mul_neg, ← mul_assoc,
        hζxcy, neg_mul, neg_neg, mul_assoc]
    rw [a1, mul_assoc, a2, ← mul_assoc]
  rw [smul_mul_smul_comm, Complex.I_mul_I, h1, smul_mul_assoc, smul_mul_assoc, h2, smul_smul,
    show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul,
    neg_smul, one_smul, neg_neg]


end FermionElimination

end LGT

end
