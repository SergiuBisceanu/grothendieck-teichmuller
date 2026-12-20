import GT.Assembly
import GT.RealPlaces

/-!
# Theorem A with the normalized conjugator

The subgroup is defined by the reduction of the multiplier modulo four.
The prime-order and braid inputs are those of GT.classification. The
centralizer hypothesis is the theorem of Lochak and Schneps.
-/

namespace GT.FiniteOrder

open GT.Multiplier GT.RealPlaces
open scoped Padic

local instance primeFact (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

variable {P : Type} [Group P]

/-- The residue of the 2-component of the multiplier. -/
noncomputable def modFour (χ : P →* Coeff) : P →* ZMod (2 ^ 2) where
  toFun x := PadicInt.toZModPow 2 (χ x two : ℤ_[2])
  map_one' := by rw [map_one, Pi.one_apply, map_one]
  map_mul' x y := by rw [map_mul, Pi.mul_apply, map_mul]

/-- The subgroup denoted by P⁺ in Theorem A. -/
def positive (χ : P →* Coeff) : Subgroup P where
  carrier := {u | modFour χ u = 1}
  one_mem' := map_one _
  mul_mem' {x y} hx hy := by
    change modFour χ (x * y) = 1
    rw [map_mul, show modFour χ x = 1 from hx, show modFour χ y = 1 from hy, one_mul]
  inv_mem' {x} hx := by
    have h := (modFour χ).map_mul x x⁻¹
    rw [mul_inv_cancel, map_one, show modFour χ x = 1 from hx, one_mul] at h
    exact h.symm

theorem mem_positive_iff (χ : P →* Coeff) (u : P) :
    u ∈ positive χ ↔ PadicInt.toZModPow 2 (χ u two : ℤ_[2]) = 1 := Iff.rfl

theorem closed_positive [TopologicalSpace P] (χ : P →* Coeff) (hχ : Continuous χ) :
    IsClosed (positive χ : Set P) := by
  let f : P → ℤ_[2] := fun u => χ u two
  have he : Continuous f := (continuous_apply two).comp hχ
  have hs : (positive χ : Set P) =
      {u | ‖f u - 1‖ ≤ ((2 : ℕ) : ℝ) ^ (-(2 : ℕ) : ℤ)} := by
    ext u
    change PadicInt.toZModPow 2 (f u) = 1 ↔ ‖f u - 1‖ ≤ ((2 : ℕ) : ℝ) ^ (-(2 : ℕ) : ℤ)
    rw [PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (f u - 1) 2,
      ← PadicInt.ker_toZModPow (p := 2) 2, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  rw [hs]
  exact isClosed_le (he.sub continuous_const).norm continuous_const

theorem normalize (χ : P →* Coeff) {c : P} (hc : χ c = -1) :
    c ∉ positive χ ∧ ∀ u : P, u ∈ positive χ ∨ u * c ∈ positive χ := by
  have hm : modFour χ c = -1 := by
    change PadicInt.toZModPow 2 (χ c two : ℤ_[2]) = -1
    rw [hc, Pi.neg_apply, Pi.one_apply, map_neg, map_one]
  constructor
  · change modFour χ c ≠ 1
    rw [hm]
    decide
  · intro u
    have hu : modFour χ u * modFour χ u⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have signs : ∀ a b : ZMod (2 ^ 2), a * b = 1 → a = 1 ∨ a * (-1) = 1 := by decide
    change modFour χ u = 1 ∨ modFour χ (u * c) = 1
    rw [map_mul, hm]
    exact signs _ _ hu

def involution (c : P) (hc : orderOf c = 2) : Involutions P :=
  ⟨c, by rw [← hc, pow_orderOf_eq_one], fun h => by rw [h, orderOf_one] at hc; omega⟩

/-- Finite subgroups have order at most two, and the conjugation map from
the multiplier-one subgroup modulo four to all involutions is a homeomorphism. -/
theorem theoremA [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    (c : P) (hc : orderOf c = 2) (χ : P →* Coeff) (hχ : Continuous χ)
    (localData : ∀ x : P, ∀ p : Nat.Primes, orderOf x = p.val →
      Nonempty (PrimeData p (χ x)))
    (geometry : ∀ u : P, orderOf u = 2 → χ u = -1 → Charts c u)
    (central : ∀ x : P, x * c = c * x → x = 1 ∨ x = c) :
    (∀ H : Subgroup P, Finite H → Nat.card H ≤ 2) ∧
    IsHomeomorph (fun u : positive χ => conjugate (involution c hc) u.val) := by
  have hfin : IsOfFinOrder c := orderOf_pos_iff.mp (by omega)
  have hcχ := (finite_order χ localData hfin (involution c hc).property.2).2
  obtain ⟨outside, cover⟩ := normalize χ hcχ
  have ambient (d : Involutions P) : ∃ u : P, d.val = u * c * u⁻¹ :=
    (classification c hc χ localData geometry d.val).mp
      ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, d.property.1⟩, d.property.2⟩
  letI : CompactSpace (positive χ) :=
    isCompact_iff_compactSpace.mp (closed_positive χ hχ).isCompact
  exact ⟨fun H _ => finite_subgroup χ localData H,
    normalized_homeomorph (involution c hc) central ambient (positive χ) outside cover⟩

end GT.FiniteOrder
