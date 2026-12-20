import GT.Signs

/-!
# Evaluation at the sections of a reflection

When the number of fixed cusps equals the number of classes, equality holds
in all three rank estimates for the sign characters. The norm is N = 1 + d
on mod-two characters. Its kernel is the space of invariant characters.
-/

namespace GT.Signs

open Module LinearMap
local notation "𝔽" => ZMod 2

variable {M V : Type*} [AddCommGroup M] [Module 𝔽 M] [FiniteDimensional 𝔽 M]
    [Fintype V] (z : V) (S : Submodule 𝔽 M) (N : M →ₗ[𝔽] M)
    (ev : S →ₗ[𝔽] V → 𝔽)
    (anti : ∀ x ∈ S, N x = 0)
    (based : ∀ x, ev x z = 0)
    (detect : ∀ x : S, ev x = 0 → x.val ∈ LinearMap.range N)
    (trace : Fintype.card V + finrank 𝔽 M = 1 + 2 * finrank 𝔽 S)

include anti based detect trace in
/-- The trace identity with exactly as many classes as fixed cusps makes
the inclusion of sign reductions, the detection bound and the bound on
the range of evaluation all equalities. -/
theorem evaluation_exact :
    S = LinearMap.ker N ∧
    (LinearMap.ker ev).map S.subtype = LinearMap.range N ∧
    LinearMap.range ev = LinearMap.ker (LinearMap.proj z : (V → 𝔽) →ₗ[𝔽] 𝔽) := by
  let e : (V → 𝔽) →ₗ[𝔽] 𝔽 := LinearMap.proj z
  have es : Function.Surjective e := fun y => ⟨fun _ => y, rfl⟩
  have er := e.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr es, finrank_top, finrank_self, finrank_pi] at er
  have h₁ : S ≤ LinearMap.ker N := fun x hx => LinearMap.mem_ker.mpr (anti x hx)
  have h₂ : (LinearMap.ker ev).map S.subtype ≤ LinearMap.range N := by
    rintro _ ⟨x, hx, rfl⟩
    exact detect x (LinearMap.mem_ker.mp hx)
  have h₃ : LinearMap.range ev ≤ LinearMap.ker e := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (based x)
  have d₁ := Submodule.finrank_mono h₁
  have d₂ := Submodule.finrank_mono h₂
  rw [Submodule.finrank_map_subtype_eq] at d₂
  have d₃ := Submodule.finrank_mono h₃
  have nr := N.finrank_range_add_finrank_ker
  have vr := ev.finrank_range_add_finrank_ker
  have onto : LinearMap.range ev = LinearMap.ker e :=
    Submodule.eq_of_le_of_finrank_le h₃ (by omega)
  refine ⟨Submodule.eq_of_le_of_finrank_le h₁ (by omega),
    Submodule.eq_of_le_of_finrank_le h₂ ?_, onto⟩
  rw [Submodule.finrank_map_subtype_eq]
  omega

/-- Evaluation induces the isomorphism from invariant characters modulo
norms to functions on classes vanishing at the chosen section. -/
noncomputable def evaluation_equiv :
    ((LinearMap.ker N) ⧸ (LinearMap.range N).comap (LinearMap.ker N).subtype) ≃ₗ[𝔽]
      LinearMap.ker (LinearMap.proj z : (V → 𝔽) →ₗ[𝔽] 𝔽) := by
  obtain ⟨hs, hk, hr⟩ := evaluation_exact z S N ev anti based detect trace
  subst S
  have eq := congrArg (Submodule.comap (LinearMap.ker N).subtype) hk
  rw [Submodule.comap_map_eq_of_injective (LinearMap.ker N).subtype_injective] at eq
  exact (Submodule.quotEquivOfEq _ _ eq.symm).trans
    (ev.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))

end GT.Signs
