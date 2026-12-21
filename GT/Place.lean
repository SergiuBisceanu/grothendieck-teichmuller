import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recovering a place from two additive subgroups

U and B record membership in the closed ball and, after inversion, the
open ball. No multiplication on the images of marked points is assumed.
-/

namespace GT.Place

variable {K : Type*} [Field K] {U B : AddSubgroup K}

def Opposite (U B : AddSubgroup K) : Prop :=
  ∀ x : K, x ≠ 0 → (x ∈ U ↔ x⁻¹ ∉ B)

lemma Opposite.symm (h : Opposite U B) : Opposite B U := by
  intro x hx
  have t := h x⁻¹ (inv_ne_zero hx)
  rw [inv_inv] at t
  exact not_not.symm.trans (not_iff_not.mpr t).symm

lemma square_mul (h : Opposite U B) {a b : K} (ha : a ∈ U) (hb : b ∈ B) :
    a ^ 2 * b ∈ U := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  have outside : b⁻¹ - a ∉ U := by
    intro ht
    apply (h.symm b hb0).mp hb
    simpa using U.add_mem ht ha
  have hs : b⁻¹ - a ≠ 0 := fun e => outside (e.symm ▸ U.zero_mem)
  have ht : (b⁻¹ - a)⁻¹ ∈ B := (h.symm _ (inv_ne_zero hs)).mpr (by
    rw [inv_inv]
    exact outside)
  have hz : a⁻¹ + (b⁻¹ - a)⁻¹ ∉ B := by
    intro hi
    apply (h a ha0).mp ha
    simpa using B.sub_mem hi ht
  have hn : a⁻¹ + (b⁻¹ - a)⁻¹ ≠ 0 := fun e => hz (e.symm ▸ B.zero_mem)
  have hw := (h _ (inv_ne_zero hn)).mpr (by rw [inv_inv]; exact hz)
  have hi : (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a - a ^ 2 * b := by
    rw [← one_div, div_eq_iff hn]
    have hab : 1 - a * b ≠ 0 := by
      rw [show 1 - a * b = (b⁻¹ - a) * b by rw [sub_mul, inv_mul_cancel₀ hb0]]
      exact mul_ne_zero hs hb0
    field_simp
    ring
  rw [hi] at hw
  simpa using U.sub_mem ha hw

lemma triple [CharZero K] (h : Opposite U B) (half : ∀ x ∈ U, x / 2 ∈ U)
    {a b z : K} (ha : a ∈ U) (hb : b ∈ U) (hz : z ∈ B) : a * b * z ∈ U := by
  have t := half _ (U.sub_mem (U.sub_mem (square_mul h (U.add_mem ha hb) hz)
    (square_mul h ha hz)) (square_mul h hb hz))
  convert t using 1
  ring

def multipliers (U : AddSubgroup K) : Subring K where
  carrier := {x | ∀ a ∈ U, x * a ∈ U}
  zero_mem' := by intro a _; simp
  one_mem' := by intro a ha; simpa
  add_mem' := by
    intro x y hx hy a ha
    rw [add_mul]
    exact U.add_mem (hx a ha) (hy a ha)
  neg_mem' := by
    intro x hx a ha
    rw [neg_mul]
    exact U.neg_mem (hx a ha)
  mul_mem' := by
    intro x y hx hy a ha
    rw [mul_assoc]
    exact hx _ (hy _ ha)

theorem dichotomy [CharZero K] (h : Opposite U B)
    (half : ∀ x ∈ U, x / 2 ∈ U) (x : K) :
    x ∈ multipliers U ∨ x⁻¹ ∈ multipliers U := by
  classical
  by_contra! hbad
  have h₁ : ¬ ∀ a ∈ U, x * a ∈ U := hbad.1
  have h₂ : ¬ ∀ b ∈ U, x⁻¹ * b ∈ U := hbad.2
  push_neg at h₁ h₂
  obtain ⟨a, ha, ha'⟩ := h₁
  obtain ⟨b, hb, hb'⟩ := h₂
  have hxa : x * a ≠ 0 := fun e => ha' (e.symm ▸ U.zero_mem)
  have hin : (x * a)⁻¹ ∈ B := (h.symm _ (inv_ne_zero hxa)).mpr (by
    rw [inv_inv]
    exact ha')
  have hx := left_ne_zero_of_mul hxa
  have hna := right_ne_zero_of_mul hxa
  apply hb'
  convert triple h half ha hb hin using 1
  field_simp

def recovered [CharZero K] (h : Opposite U B) (half : ∀ x ∈ U, x / 2 ∈ U) :
    ValuationSubring K :=
  ValuationSubring.ofSubring (multipliers U) (dichotomy h half)

theorem proper (hu : (1 : K) ∈ U) (hout : ∃ x, x ∉ U) :
    multipliers U ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hout
  intro e
  have t : x ∈ multipliers U := by rw [e]; trivial
  exact hx (by simpa using t 1 hu)

theorem stable (σ : K ≃+* K) (hσ : ∀ x, σ x ∈ U ↔ x ∈ U) (x : K) :
    σ x ∈ multipliers U ↔ x ∈ multipliers U := by
  constructor
  · intro hx a ha
    apply (hσ _).mp
    rw [map_mul]
    exact hx _ ((hσ _).mpr ha)
  · intro hx a ha
    obtain ⟨y, rfl⟩ := σ.surjective a
    rw [← map_mul]
    exact (hσ _).mpr (hx _ ((hσ _).mp ha))

end GT.Place
