/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SpinHalfChainBasis
import Mathlib.Data.Fintype.Pi

/-!
# The states without spin of a chain of fermions of spin one half

The bosons of `LGT.SpinHalfChain.Relations` are realized on the power series in two variables with
coefficients in the states of the fermions, `LGT.SpinHalfChain.isRelations_series`. For a path of
spins that ends at the spin zero the state is a constant, that is, a state of the fermions alone
(`LGT.SpinHalfChain.pathState`). These states

* do not vanish (`LGT.SpinHalfChain.pathState_ne_zero`),
* are eigenvectors of the numbers of all vertices and of the squares of the charges of all initial
  parts of the chain (`LGT.SpinHalfChain.number_pathState`,
  `LGT.SpinHalfChain.casimir_pathState`),
* span the states without total charge (`LGT.SpinHalfChain.mem_span_pathState`), and
* the hop between neighbouring vertices has nonnegative coefficients in them
  (`LGT.SpinHalfChain.hop_pathState`).

The statements mention no gauge theory; the file moves to QICLean.
-/

namespace LGT

namespace SpinHalfChain

noncomputable section

variable {F V : Type*} [AddCommGroup F] [Module ℂ F]

/-- The canonical anticommutation relations of fermions with components `α` at the vertices `V`,
with the state `Ω` as their only state without fermions. -/
structure IsFermion {α : Type*} (cd c : V → α → Module.End ℂ F) (Ω : F) : Prop where
  c_cd : ∀ u v a b, u ≠ v ∨ a ≠ b → c u a * cd v b = -(cd v b * c u a)
  c_cd_self : ∀ v a, c v a * cd v a = 1 - cd v a * c v a
  cd_cd : ∀ u v a b, cd u a * cd v b = -(cd v b * cd u a)
  c_c : ∀ u v a b, c u a * c v b = -(c v b * c u a)
  vacuum : ∀ v a, c v a Ω = 0
  ne_zero : Ω ≠ 0
  unique : ∀ ψ, (∀ v a, c v a ψ = 0) → ψ ∈ Submodule.span ℂ {Ω}

/-- An operator that is equal to its negative vanishes. -/
private theorem eq_zero_of_eq_neg {A : Module.End ℂ F} (hA : A = -A) : A = 0 := by
  have h1 : (2 : ℂ) • A = 0 := by rw [two_smul, ← sub_neg_eq_add, ← hA, sub_self]
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- The power series in two variables with coefficients in `F`. -/
abbrev Series (F : Type*) := ℕ → ℕ → F

/-- An operator on the coefficients. -/
def lift : Module.End ℂ F →ₐ[ℂ] Module.End ℂ (Series F) where
  toFun A :=
    { toFun := fun f a b ↦ A (f a b)
      map_add' := fun f g ↦ by ext; simp
      map_smul' := fun r f ↦ by ext; simp }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem lift_apply (A : Module.End ℂ F) (f : Series F) (a b : ℕ) : lift A f a b = A (f a b) := rfl

/-- The multiplication by the first variable. -/
def mulX : Module.End ℂ (Series F) where
  toFun f a b := match a with
    | 0 => 0
    | a + 1 => f a b
  map_add' f g := by ext a b; cases a <;> simp
  map_smul' r f := by ext a b; cases a <;> simp

/-- The multiplication by the second variable. -/
def mulY : Module.End ℂ (Series F) where
  toFun f a b := match b with
    | 0 => 0
    | b + 1 => f a b
  map_add' f g := by ext a b; cases b <;> simp
  map_smul' r f := by ext a b; cases b <;> simp

/-- The derivative with respect to the first variable. -/
def derivX : Module.End ℂ (Series F) where
  toFun f a b := ((a : ℂ) + 1) • f (a + 1) b
  map_add' f g := by ext a b; simp
  map_smul' r f := by ext a b; exact smul_comm _ _ _

/-- The derivative with respect to the second variable. -/
def derivY : Module.End ℂ (Series F) where
  toFun f a b := ((b : ℂ) + 1) • f a (b + 1)
  map_add' f g := by ext a b; simp
  map_smul' r f := by ext a b; exact smul_comm _ _ _

@[simp] theorem mulX_zero (f : Series F) (b : ℕ) : mulX f 0 b = 0 := rfl

@[simp] theorem mulX_succ (f : Series F) (a b : ℕ) : mulX f (a + 1) b = f a b := rfl

@[simp] theorem mulY_zero (f : Series F) (a : ℕ) : mulY f a 0 = 0 := rfl

@[simp] theorem mulY_succ (f : Series F) (a b : ℕ) : mulY f a (b + 1) = f a b := rfl

@[simp] theorem derivX_apply (f : Series F) (a b : ℕ) :
    derivX f a b = ((a : ℂ) + 1) • f (a + 1) b := rfl

@[simp] theorem derivY_apply (f : Series F) (a b : ℕ) :
    derivY f a b = ((b : ℂ) + 1) • f a (b + 1) := rfl

/-- The constant series. -/
def const (χ : F) : Series F := fun a b ↦ if a = 0 ∧ b = 0 then χ else 0

omit [Module ℂ F] in
@[simp] theorem const_zero_zero (χ : F) : const χ 0 0 = χ := rfl

theorem degree_apply (f : Series F) (a b : ℕ) :
    degree mulX mulY derivX derivY f a b = ((a : ℂ) + b) • f a b := by
  have h1 : (mulX * derivX : Module.End ℂ (Series F)) f a b = (a : ℂ) • f a b := by
    cases a <;> simp
  have h2 : (mulY * derivY : Module.End ℂ (Series F)) f a b = (b : ℂ) • f a b := by
    cases b <;> simp
  rw [degree, LinearMap.add_apply, Pi.add_apply, Pi.add_apply, h1, h2, add_smul]

theorem eq_const {f : Series F} (hf : degree mulX mulY derivX derivY f = 0) :
    f = const (f 0 0) := by
  ext a b
  have h1 := congrFun (congrFun hf a) b
  rw [degree_apply] at h1
  rw [const]
  split_ifs with hab
  · rw [hab.1, hab.2]
  · refine (smul_eq_zero.1 h1).resolve_left ?_
    have : ((a + b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rwa [Nat.cast_add] at this

theorem degree_const (χ : F) : degree mulX mulY derivX derivY (const χ) = 0 := by
  ext a b
  rw [degree_apply, const]
  split_ifs with hab
  · simp [hab.1, hab.2]
  · simp

theorem lift_const (A : Module.End ℂ F) (χ : F) : lift A (const χ) = const (A χ) := by
  ext a b
  rw [lift_apply, const, const]
  split_ifs <;> simp

variable {cd c : V → Fin 2 → Module.End ℂ F} {Ω : F}

section

variable (h : IsFermion cd c Ω)
include h

/-- **The bosons and fermions on the power series.** -/
theorem isRelations_series : Relations (mulX : Module.End ℂ (Series F)) mulY derivX derivY
    (fun v ↦ lift (cd v 0)) (fun v ↦ lift (cd v 1)) (fun v ↦ lift (c v 0))
    (fun v ↦ lift (c v 1)) := by
  have hsq : ∀ v a, cd v a * cd v a = 0 := fun v a ↦ eq_zero_of_eq_neg (h.cd_cd v v a a)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · ext f a b; cases a <;> cases b <;> rfl
  · ext f a b; simp [smul_smul, mul_comm]
  · ext f a b; cases a <;> simp [add_smul]
  · ext f a b; cases b <;> simp [add_smul]
  · ext f a b; cases b <;> simp
  · ext f a b; cases a <;> simp
  · exact fun v ↦ by rw [← map_mul, hsq, map_zero]
  · exact fun v ↦ by rw [← map_mul, hsq, map_zero]
  · exact fun u v ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.cd_cd]
  · exact fun u v ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.cd_cd]
  · exact fun u v ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.cd_cd]
  · exact fun v ↦ by rw [← map_mul, ← map_mul, h.c_cd_self, map_sub, map_one]
  · exact fun v ↦ by rw [← map_mul, ← map_mul, h.c_cd_self, map_sub, map_one]
  · exact fun u v huv ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.c_cd _ _ _ _ (.inl huv)]
  · exact fun u v huv ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.c_cd _ _ _ _ (.inl huv)]
  · exact fun u v ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.c_cd _ _ _ _ (.inr h01)]
  · exact fun u v ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.c_cd _ _ _ _ (.inr h01.symm)]
  · have key : ∀ A : Module.End ℂ F, ∀ β ∈ ({mulX, mulY, derivX, derivY} :
        Set (Module.End ℂ (Series F))), lift A * β = β * lift A := fun A β hβ ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
      rcases hβ with rfl | rfl | rfl | rfl <;> ext f a b
      · cases a <;> simp [lift_apply]
      · cases b <;> simp [lift_apply]
      · simp [lift_apply]
      · simp [lift_apply]
    intro v β hβ f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact key _ β hβ

theorem holes_series : Holes (fun v ↦ lift (c v 0)) fun v ↦ lift (c v 1) := by
  have hsq : ∀ v a, c v a * c v a = 0 := fun v a ↦ eq_zero_of_eq_neg (h.c_c v v a a)
  constructor
  · exact fun u v ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.c_c]
  · exact fun u v ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.c_c]
  · exact fun u v ↦ by rw [← map_mul, ← map_mul, ← map_neg, h.c_c]
  · exact fun v ↦ by rw [← map_mul, hsq, map_zero]
  · exact fun v ↦ by rw [← map_mul, hsq, map_zero]

theorem isVacuum_series : IsVacuum (mulX : Module.End ℂ (Series F)) mulY derivX derivY (const Ω)
    (fun v ↦ lift (c v 0)) fun v ↦ lift (c v 1) where
  P_eq v := by
    rw [lift_const, h.vacuum]
    ext
    simp [const]
  Q_eq v := by
    rw [lift_const, h.vacuum]
    ext
    simp [const]
  degree_eq := degree_const Ω
  deriv_eq ψ hψ := by
    rw [eq_const hψ]
    constructor <;> ext a b <;> simp [const]

theorem isComplete_series : IsComplete (mulX : Module.End ℂ (Series F)) mulY derivX derivY (const Ω)
    (fun v ↦ lift (c v 0)) fun v ↦ lift (c v 1) where
  unique ψ hψ h1 h2 := by
    have h3 : derivX ψ = 0 := by
      ext a b
      simpa using congrFun (congrFun h1 a) (b + 1)
    have h4 : derivY ψ = 0 := by
      ext a b
      simpa using congrFun (congrFun h2 (a + 1)) b
    have h5 : ψ = const (ψ 0 0) := eq_const (by simp [degree, h3, h4])
    have h6 : ∀ v a, c v a (ψ 0 0) = 0 := fun v a ↦ by
      fin_cases a
      · exact congrFun (congrFun (hψ v).1 0) 0
      · exact congrFun (congrFun (hψ v).2 0) 0
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h.unique _ h6)
    refine Submodule.mem_span_singleton.2 ⟨r, ?_⟩
    rw [h5, ← hr]
    ext a b
    simp only [Pi.smul_apply, const]
    split_ifs <;> simp
  nonneg ψ d hψ hd := by
    ext a b
    have h1 := congrFun (congrFun hψ a) b
    rw [degree_apply, Pi.smul_apply, Pi.smul_apply, ← sub_eq_zero, ← sub_smul] at h1
    refine (smul_eq_zero.1 h1).resolve_left ?_
    have : ((a + b - d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
    push_cast at this
    exact this

end

/-! ### The states of the paths -/

variable (cd e Ω) in
/-- **The state of a path of spins** of `N` vertices that ends at the spin zero. -/
def pathState (e : ℕ → V) (N : ℕ) (s : ℕ → Site) : F :=
  state mulX mulY derivX derivY (fun v ↦ lift (cd v 0)) (fun v ↦ lift (cd v 1)) e (const Ω) s N 0 0

variable {e : ℕ → V} {N : ℕ}

section

variable (h : IsFermion cd c Ω) (he : Set.InjOn e (Set.Iio N))
include h

theorem state_eq_const {s : ℕ → Site} (hs : spin s N = 0) :
    state mulX mulY derivX derivY (fun v ↦ lift (cd v 0)) (fun v ↦ lift (cd v 1)) e (const Ω) s N =
      const (pathState cd Ω e N s) :=
  eq_const (by
    rw [degree_state (isRelations_series h) (isVacuum_series h), hs, Int.cast_zero, zero_smul])

/-- A path with a negative spin has the state zero. -/
theorem pathState_eq_zero {s : ℕ → Site} {k : ℕ} (hk : k ≤ N) (hs : spin s k < 0) :
    pathState cd Ω e N s = 0 := by
  rw [pathState, state_eq_zero (isRelations_series h) (isVacuum_series h) s hk hs]
  rfl

include he

theorem pathState_ne_zero {s : ℕ → Site} (hs : spin s N = 0) (hs' : ∀ k ≤ N, 0 ≤ spin s k) :
    pathState cd Ω e N s ≠ 0 := fun h0 ↦ by
  refine state_ne_zero (isRelations_series h) (holes_series h) (isVacuum_series h) (fun h1 ↦
    h.ne_zero (congrFun (congrFun h1 0) 0)) he s le_rfl hs' ?_
  rw [state_eq_const h hs, h0]
  ext
  simp [const]

/-- **The action of the hop on the states of the paths.** -/
theorem hop_pathState (s : ℕ → Site) {n : ℕ} (hn : n + 2 ≤ N) (hs : 0 ≤ spin s n) :
    (cd (e n) 0 * c (e (n + 1)) 0 + cd (e n) 1 * c (e (n + 1)) 1) (pathState cd Ω e N s) =
      ∑ a, ∑ b, (coef (spin s n) (s n) (s (n + 1)) a b : ℂ) •
        pathState cd Ω e N (replace s n a b) := by
  let ev : Series F →ₗ[ℂ] F := LinearMap.proj 0 ∘ₗ LinearMap.proj 0
  have h1 := congrArg ev (hop_state (isRelations_series h) (isVacuum_series h) he s hn le_rfl hs)
  simp only [map_sum, map_smul] at h1
  exact h1

/-- **The square of the charge of the first `n` vertices.** -/
theorem casimir_pathState (s : ℕ → Site) {n : ℕ} (hn : n ≤ N) :
    casimir (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) (fun v ↦ c v 1) e n
      (pathState cd Ω e N s) =
        ((spin s n : ℂ) / 2 * (spin s n / 2 + 1)) • pathState cd Ω e N s := by
  have h1 := congrFun (congrFun
    (casimir_state (isRelations_series h) (isVacuum_series h) he s hn le_rfl) 0) 0
  have h2 : casimir (fun v ↦ lift (cd v 0)) (fun v ↦ lift (cd v 1)) (fun v ↦ lift (c v 0))
      (fun v ↦ lift (c v 1)) e n = lift (casimir (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0)
        (fun v ↦ c v 1) e n) := by
    simp only [casimir, partialSum, raise, lower, weight, map_add, map_smul, map_mul, map_sum,
      map_sub]
  rw [h2] at h1
  exact h1

theorem number_pathState (s : ℕ → Site) {k : ℕ} (hk : k < N) :
    (cd (e k) 0 * c (e k) 0 + cd (e k) 1 * c (e k) 1) (pathState cd Ω e N s) =
      ((s k).number : ℂ) • pathState cd Ω e N s :=
  congrFun (congrFun
    (number_state (isRelations_series h) (isVacuum_series h) he s hk le_rfl) 0) 0

/-- The states of the paths that end at the spin zero have no total charge. -/
theorem charge_pathState {s : ℕ → Site} (hs : spin s N = 0) :
    partialSum e (raise (fun v ↦ cd v 0) fun v ↦ c v 1) N (pathState cd Ω e N s) = 0 ∧
      partialSum e (lower (fun v ↦ cd v 1) fun v ↦ c v 0) N (pathState cd Ω e N s) = 0 ∧
      partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) fun v ↦ c v 1) N
        (pathState cd Ω e N s) = 0 := by
  have h0 := (isVacuum_series h).deriv_eq _ (degree_const (pathState cd Ω e N s))
  have h1 := (isSymmetry_raise (isRelations_series h) (isVacuum_series h)).partialSum_state
    (isRelations_series h) (isVacuum_series h) he s le_rfl
  have h2 := (isSymmetry_lower (isRelations_series h) (isVacuum_series h)).partialSum_state
    (isRelations_series h) (isVacuum_series h) he s le_rfl
  have h3 := (isSymmetry_weight (isRelations_series h) (isVacuum_series h)).partialSum_state
    (isRelations_series h) (isVacuum_series h) he s le_rfl
  rw [state_eq_const h hs] at h1 h2 h3
  simp only [LinearMap.neg_apply, LinearMap.sub_apply, mul_apply_eq_comp, h0.1, h0.2, map_zero,
    neg_zero, sub_zero] at h1 h2 h3
  have key : ∀ A : Module.End ℂ F, lift A (const (pathState cd Ω e N s)) = 0 →
      A (pathState cd Ω e N s) = 0 := fun A hA ↦ congrFun (congrFun hA 0) 0
  refine ⟨key _ ?_, key _ ?_, key _ ?_⟩
  · rw [← h1]
    simp only [partialSum, raise, map_sum, map_mul]
  · rw [← h2]
    simp only [partialSum, lower, map_sum, map_mul]
  · rw [← h3]
    simp only [partialSum, weight, map_sum, map_mul, map_sub]

/-- **The states of the paths span the states without total charge.** -/
theorem mem_span_pathState (hV : ∀ v, ∃ k < N, e k = v) {χ : F}
    (hR : partialSum e (raise (fun v ↦ cd v 0) fun v ↦ c v 1) N χ = 0)
    (hL : partialSum e (lower (fun v ↦ cd v 1) fun v ↦ c v 0) N χ = 0)
    (hW : partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) fun v ↦ c v 1) N χ
      = 0) :
    χ ∈ Submodule.span ℂ (pathState cd Ω e N '' {s | spin s N = 0}) := by
  have hd := degree_const χ
  have h0 := (isVacuum_series h).deriv_eq _ hd
  have hz : const (0 : F) = 0 := by ext; simp [const]
  have h1 := mem_pathSpan (isRelations_series h) (holes_series h) (isVacuum_series h)
    (isComplete_series h) he le_rfl (d := 0) (ψ := const χ) (fun v hv ↦ by
      obtain ⟨k, hk, rfl⟩ := hV v
      exact absurd rfl (hv k hk)) ?_ ?_ ?_ (by rw [hd, Int.cast_zero, zero_smul])
  · let ev : Series F →ₗ[ℂ] F := LinearMap.proj 0 ∘ₗ LinearMap.proj 0
    have h2 := Submodule.mem_map_of_mem (f := ev) h1
    rw [pathSpan, Submodule.map_span, Set.image_image] at h2
    exact h2
  · rw [h0.1, map_zero, ← hz, ← hR, ← lift_const]
    simp only [partialSum, raise, map_sum, map_mul]
  · rw [h0.2, map_zero, ← hz, ← hL, ← lift_const]
    simp only [partialSum, lower, map_sum, map_mul]
  · rw [h0.1, h0.2, map_zero, map_zero, sub_zero, ← hz, ← hW, ← lift_const]
    simp only [partialSum, weight, map_sum, map_mul, map_sub]

end

end

end SpinHalfChain

end LGT
