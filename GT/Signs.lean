import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

/-!
# Detecting sign characters

The character group has a subspace S of reductions of integral sign characters.
N is the norm on the reduction of the full character group. Detection in high
cohomology gives a kernel inclusion, precisely the hypothesis `detect` below.
The rank estimate does not need a classification of integral involutions.
-/

namespace GT.Signs

open Module LinearMap Matrix
local notation "𝔽" => ZMod 2

/-- An anti-symplectic involution has trace zero, also for the bivector
convention used for compact homology. We supply the inverse of J explicitly. -/
theorem handle_trace {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (D J B : Matrix ι ι K) (hD : D * D = 1) (hJ : J * B = 1) (hBJ : B * J = 1)
    (hRev : D * J * Dᵀ = -J) : D.trace = 0 := by
  have he : J * Dᵀ = -(D * J) := by
    calc J * Dᵀ = D * (D * J * Dᵀ) := by rw [← mul_assoc, ← mul_assoc, hD, one_mul]
         _ = -(D * J) := by rw [hRev, mul_neg]
  have tr : D.trace = -D.trace := by
    calc D.trace = (B * J * Dᵀ).trace := by rw [hBJ, one_mul, Matrix.trace_transpose]
         _ = (J * Dᵀ * B).trace := (Matrix.trace_mul_cycle _ _ _).symm
         _ = -D.trace := by rw [he, neg_mul, mul_assoc, hJ, mul_one, Matrix.trace_neg]
  have hd : (2 : K) * D.trace = 0 := by rw [two_mul, ← sub_neg_eq_add, ← tr, sub_self]
  exact (mul_eq_zero.mp hd).resolve_left (by norm_num)

/-- A sign character kills every fixed element even for an inner twist. -/
theorem fixed_killed {H A : Type*} [Group H] [AddCommGroup A] [IsAddTorsionFree A]
    (d : H → H) (χ : H → A) (mul : ∀ x y, χ (x * y) = χ x + χ y)
    (sign : ∀ x, χ (d x) = -χ x) (t h : H) (fix : t * d h = h * t) :
    χ h = 0 := by
  have e := congrArg χ fix
  rw [mul, mul, sign, add_comm (χ t), add_left_inj] at e
  have hh : (2 : ℕ) • χ h = 0 := by rw [two_smul, ← sub_neg_eq_add, e, sub_self]
  exact (smul_eq_zero.mp hh).resolve_left (by decide)

/-- Saturation of the minus lattice at 2. -/
theorem saturated {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (d : M →+ M) (x : M) (h : d (x + x) = -(x + x)) : d x = -x := by
  rw [map_add, neg_add] at h
  have ht : (2 : ℕ) • d x = (2 : ℕ) • (-x) := by simpa only [two_smul] using h
  exact smul_right_injective M (show (2 : ℕ) ≠ 0 by decide) ht

/-- The lower bound on the number of classes. S is the reduction of M⁻
and V the set of conjugacy classes. The base class is z. -/
theorem class_bound {M V : Type*} [AddCommGroup M] [Module 𝔽 M]
    [FiniteDimensional 𝔽 M] [Fintype V] (z : V)
    (S : Submodule 𝔽 M) (N : M →ₗ[𝔽] M) (ev : S →ₗ[𝔽] V → 𝔽)
    (anti : ∀ x ∈ S, N x = 0)
    (based : ∀ x, ev x z = 0)
    (detect : ∀ x : S, ev x = 0 → x.val ∈ LinearMap.range N) :
    1 + 2 * finrank 𝔽 S ≤ Fintype.card V + finrank 𝔽 M := by
  let e : (V → 𝔽) →ₗ[𝔽] 𝔽 := LinearMap.proj z
  have es : Function.Surjective e := fun y => ⟨fun _ => y, rfl⟩
  have er := e.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr es, finrank_top, finrank_self, finrank_pi] at er
  have sub : LinearMap.range ev ≤ LinearMap.ker e := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (based x)
  have h₁ := Submodule.finrank_mono sub
  have h₂ : (LinearMap.ker ev).map S.subtype ≤ LinearMap.range N := by
    rintro _ ⟨x, hx, rfl⟩
    exact detect x (LinearMap.mem_ker.mp hx)
  have h₃ := Submodule.finrank_mono h₂
  rw [Submodule.finrank_map_subtype_eq] at h₃
  have h₄ : S ≤ LinearMap.ker N := fun x hx => LinearMap.mem_ker.mpr (anti x hx)
  have h₅ := Submodule.finrank_mono h₄
  have h₆ := N.finrank_range_add_finrank_ker
  have h₇ := ev.finrank_range_add_finrank_ker
  omega

end GT.Signs
