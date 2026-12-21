import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Period of a line in a cyclic tower

Here `R` can be the 3-adic integers and `M` an integral cohomology lattice.
Take a primitive vector `x` and an endomorphism `f` congruent to the identity
modulo three. A transverse linear functional measures the first digit at
which the line of `x` moves. The return period then triples at every step.
-/

namespace GT.LocalDegree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Pointwise congruence to the identity. -/
def Near (f : Module.End R M) : Prop :=
  ∀ y, ∃ z, f y = y + (3 : R) • z

/-- At precision `n`, the image of `x` lies in the span of `x` modulo `3^n`. -/
def Returns (f : Module.End R M) (x : M) (n m : ℕ) : Prop :=
  ∃ (a : R) (z : M), (f ^ m) x = a • x + (3 : R) ^ n • z

/-- The first transverse coefficient of `f x` has exact order `t`.
For a primitive basis vector one may take a coordinate off that vector. -/
def Leading (f : Module.End R M) (x : M) (φ : M →ₗ[R] R) (t : ℕ) : Prop :=
  φ x = 0 ∧ ∃ (c : R) (y : M), f x = (1 + 3*c) • x + (3 : R)^t • y ∧ ¬ (3 : R) ∣ φ y

variable {f : Module.End R M} {x : M} {φ : M →ₗ[R] R} {t : ℕ}

theorem Near.pow (h : Near f) (m : ℕ) : Near (f ^ m) := by
  intro y
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := h ((f ^ m) y)
    exact ⟨z + w, by rw [pow_succ', Module.End.mul_apply, hw, hz, smul_add, add_assoc]⟩

/-- Cubing advances the first transverse digit by one place. -/
theorem Leading.cube (h : Leading f x φ t) (hf : Near f) :
    Leading (f ^ 3) x φ (t + 1) := by
  obtain ⟨hφ, c, y, hx, hy⟩ := h
  obtain ⟨u, hu⟩ := hf y
  obtain ⟨v, hv⟩ := hf u
  let z := (c + c^2) • y + (1 + c) • u + v
  refine ⟨hφ, 3*c + 9*c^2 + 9*c^3, y + (3 : R) • z, ?_, ?_⟩
  · rw [pow_succ', pow_two, Module.End.mul_apply, Module.End.mul_apply,
      hx, map_add, map_smul, map_smul, hx, hu]
    simp only [map_add, map_smul, hx, hu, hv]
    dsimp [z]
    rw [pow_succ]
    module
  · rw [map_add, map_smul, smul_eq_mul, dvd_add_left (dvd_mul_right _ _)]
    exact hy

private theorem iterate_aux (hf : Near f) {c : R} {y : M}
    (hx : f x = (1 + 3*c) • x + (3 : R)^t • y) (m : ℕ) :
    ∃ (a : R) (z : M),
      (f ^ m) x = a • x + (3 : R)^t • ((m : R) • y + (3 : R) • z) := by
  induction m with
  | zero => exact ⟨1, 0, by simp⟩
  | succ m ih =>
    obtain ⟨a, z, hz⟩ := ih
    obtain ⟨w, hw⟩ := hf.pow m y
    refine ⟨(1 + 3*c)*a, (c*m) • y + (1 + 3*c) • z + w, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hx, map_add, map_smul, map_smul, hz, hw, Nat.cast_succ]
    module

theorem Leading.returns (h : Leading f x φ t) (hf : Near f) (m : ℕ) :
    Returns f x t m := by
  obtain ⟨_, c, y, hx, _⟩ := h
  obtain ⟨a, z, hz⟩ := iterate_aux hf hx m
  exact ⟨a, _, hz⟩

variable [IsDomain R] [CharZero R]

/-- Every return beyond precision `t` needs a multiple of three steps. -/
theorem Leading.three_dvd (h : Leading f x φ t) (hf : Near f)
    {n m : ℕ} (hm : Returns f x (t + (n + 1)) m) : 3 ∣ m := by
  obtain ⟨hφ, c, y, hx, hy⟩ := h
  obtain ⟨a, z, hz⟩ := iterate_aux hf hx m
  obtain ⟨b, w, hw⟩ := hm
  have he := congrArg φ (hz.symm.trans hw)
  simp only [map_add, map_smul, hφ, smul_eq_mul, mul_zero, zero_add] at he
  rw [pow_add, pow_succ' (3 : R) n, mul_assoc] at he
  have he' := mul_left_cancel₀ (by norm_num : (3 : R)^t ≠ 0) he
  have hd : (3 : R) ∣ (m : R) * φ y := by
    rw [← dvd_add_left (dvd_mul_right (3 : R) (φ z)), he', mul_assoc]
    exact dvd_mul_right _ _
  by_contra hnd
  have hcop : IsCoprime (3 : R) (m : R) := by
    simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr hnd).cast (R := R)
  exact hy (hcop.dvd_of_dvd_mul_left hd)

/-- The period of the projective class at precision `t + n` is exactly `3^n`. -/
theorem return_iff (hf : Near f) (h : Leading f x φ t) (n m : ℕ) :
    Returns f x (t + n) m ↔ 3 ^ n ∣ m := by
  induction n generalizing f t m with
  | zero => simp [h.returns hf m]
  | succ n ih =>
    by_cases hm : 3 ∣ m
    · obtain ⟨q, rfl⟩ := hm
      have hret : Returns f x (t + (n + 1)) (3 * q) ↔
          Returns (f ^ 3) x ((t + 1) + n) q := by
        rw [show t + (n + 1) = t + 1 + n by omega]
        simp only [Returns, pow_mul]
      rw [hret, ih (hf.pow 3) (h.cube hf) q, pow_succ', mul_dvd_mul_iff_left (by decide : 3 ≠ 0)]
    · refine iff_of_false (fun hret => hm (h.three_dvd hf hret)) ?_
      exact fun hd => hm (dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero n)) hd)

open MulAction

/-- Forgetting a marking with at most `3^b` choices costs at most `b`
powers of three. Here `X` is the full unmarked orbit under the finite local
group `G`, and `N` is a normal 3-subgroup. The marked iterates `u i` lie
over a single `N`-orbit. Equal marked lines give a projective return. -/
theorem unmarked_degree {G X B : Type*} [Group G] [MulAction G X]
    [IsPretransitive G X] [Finite X] [Finite B]
    {N : Subgroup G} [N.Normal] (hN : IsPGroup 3 N)
    (hf : Near f) (h : Leading f x φ t) (n b : ℕ)
    (p : B → X) (y : X) (u : ℕ → B)
    (hsize : ∀ a, Nat.card {z // p z = a} ≤ 3 ^ b)
    (hmem : ∀ i, p (u i) ∈ orbit N y)
    (hret : ∀ i j, u i = u j → Returns f x (t + n) (j - i)) :
    3 ^ (n - b) ∣ Nat.card X := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI := Fintype.ofFinite (orbit N y)
  let F : Fin (3 ^ n) → Σ a : orbit N y, {z // p z = a.val} :=
    fun i => ⟨⟨p (u i), hmem i⟩, ⟨u i, rfl⟩⟩
  have hi : Function.Injective F := by
    intro i j hij
    have hu : u i = u j := congrArg (fun w => w.2.val) hij
    have hij' := (return_iff hf h n _).mp (hret i j hu)
    have hji' := (return_iff hf h n _).mp (hret j i hu.symm)
    have := Nat.eq_zero_of_dvd_of_lt hij' ((Nat.sub_le _ _).trans_lt j.isLt)
    have := Nat.eq_zero_of_dvd_of_lt hji' ((Nat.sub_le _ _).trans_lt i.isLt)
    exact Fin.ext (by omega)
  obtain ⟨k, hk⟩ := hN.card_orbit y
  have hbound : 3 ^ n ≤ 3 ^ (k + b) := by
    calc
      _ = Nat.card (Fin (3 ^ n)) := (Nat.card_fin _).symm
      _ ≤ _ := Nat.card_le_card_of_injective F hi
      _ = ∑ a : orbit N y, Nat.card {z // p z = a.val} := Nat.card_sigma
      _ ≤ ∑ _a : orbit N y, 3 ^ b := Finset.sum_le_sum (fun a _ => hsize a.val)
      _ = 3 ^ (k + b) := by
        rw [pow_add, ← hk, Nat.card_eq_fintype_card]
        simp
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hbound
  have hdiv : Nat.card (orbit N y) ∣ Nat.card X := by
    rw [Nat.card_coe_set_eq]
    exact (IsBlock.orbit_of_normal (N := N) y).ncard_dvd_card ⟨y, mem_orbit_self y⟩
  rw [hk] at hdiv
  exact dvd_trans (pow_dvd_pow 3 (by omega : n - b ≤ k)) hdiv

end GT.LocalDegree
