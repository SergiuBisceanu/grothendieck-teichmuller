import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Prescribed vectors in random column spaces

The sample space of a block consists of *all* matrices over its finite field.
Zero is an allowed target, but the coefficients of the column combination
may not all vanish. All probability bounds are written as integer inequalities.
-/

namespace GT.MatrixCount

open Matrix

/-- A union bound with a common denominator. The witness may depend on the sample. -/
theorem union_bound {Ω T : Type*} [Finite Ω] [Finite T] (p : Ω → T → Prop)
    (b c : ℕ) (h : ∀ t, Nat.card {ω // p ω t} * b ≤ c) :
    Nat.card {ω // ∃ t, p ω t} * b ≤ Nat.card T * c := by
  letI := Fintype.ofFinite T
  let forget : (Σ t, {ω // p ω t}) → {ω // ∃ t, p ω t} :=
    fun z => ⟨z.2.1, z.1, z.2.2⟩
  have onto : Function.Surjective forget := by
    rintro ⟨ω, t, ht⟩
    exact ⟨⟨t, ω, ht⟩, rfl⟩
  refine (Nat.mul_le_mul_right b (Nat.card_le_card_of_surjective forget onto)).trans ?_
  rw [Nat.card_sigma, Finset.sum_mul]
  refine (Finset.sum_le_sum (fun t _ => h t)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

section Block

variable {K : Type*} [Field K] {d r : ℕ}

/-- The target is a linear combination of the columns with nonzero coefficient vector. -/
def Hits (M : Matrix (Fin d) (Fin r) K) (y : Fin d → K) : Prop :=
  ∃ x : Fin r → K, x ≠ 0 ∧ M *ᵥ x = y

/-- Fixing a nonzero coefficient vector costs exactly a factor of the
cardinality of the target space. Translate the fiber along a single column. -/
theorem fiber_card (x : Fin r → K) (hx : x ≠ 0) (y : Fin d → K) :
    Nat.card {M : Matrix (Fin d) (Fin r) K // M *ᵥ x = y} * Nat.card K ^ d =
      Nat.card (Matrix (Fin d) (Fin r) K) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let s : (Fin d → K) → Matrix (Fin d) (Fin r) K :=
    fun z => Matrix.of fun j => Pi.single i (z j / x i)
  have hs : ∀ z, s z *ᵥ x = z := by
    intro z
    ext j
    exact (single_dotProduct x (z j / x i) i).trans (div_mul_cancel₀ _ hi)
  let F := {M : Matrix (Fin d) (Fin r) K // M *ᵥ x = y}
  let e : F × (Fin d → K) ≃ Matrix (Fin d) (Fin r) K :=
    { toFun := fun p => p.1.1 + s (p.2 - y)
      invFun := fun M => (⟨M - s (M *ᵥ x - y), by rw [sub_mulVec, hs, sub_sub_cancel]⟩, M *ᵥ x)
      left_inv := by
        rintro ⟨⟨M, hM⟩, z⟩
        apply Prod.ext
        · apply Subtype.ext
          change M + s (z - y) - s ((M + s (z - y)) *ᵥ x - y) = M
          rw [add_mulVec, hs, hM, add_sub_cancel, add_sub_cancel_right]
        · change (M + s (z - y)) *ᵥ x = z
          rw [add_mulVec, hs, hM, add_sub_cancel]
      right_inv := fun _ => sub_add_cancel _ _ }
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using Nat.card_congr e

variable [Finite K]

/-- Sum the fiber counts over the nonzero coefficient vectors. -/
theorem hit_bound (y : Fin d → K) :
    Nat.card {M : Matrix (Fin d) (Fin r) K // Hits M y} * Nat.card K ^ d ≤
      (Nat.card K ^ r - 1) * Nat.card (Matrix (Fin d) (Fin r) K) := by
  let F := {x : Fin r → K // x ≠ 0}
  have hn : Nat.card F = Nat.card K ^ r - 1 := by
    classical
    letI := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_pi_const]
    exact Set.card_ne_eq (0 : Fin r → K)
  let p := fun (M : Matrix (Fin d) (Fin r) K) (x : F) => M *ᵥ x.val = y
  have hp : ∀ M, Hits M y ↔ ∃ x, p M x := by
    intro M
    exact ⟨fun ⟨x, h, e⟩ => ⟨⟨x, h⟩, e⟩, fun ⟨x, e⟩ => ⟨x.val, x.property, e⟩⟩
  simp_rw [hp, ← hn]
  exact union_bound p _ _ fun x => (fiber_card x.val x.property y).le

/-- A block of height d and multiplicity r gives the saving q^(d-r). -/
theorem block_bound (h : r ≤ d) (y : Fin d → K) :
    Nat.card {M : Matrix (Fin d) (Fin r) K // Hits M y} * Nat.card K ^ (d - r) ≤
      Nat.card (Matrix (Fin d) (Fin r) K) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := r) (Nat.card_pos (α := K)))
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le h]
  exact (hit_bound y).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

end Block

/-- Multiply the savings over independent blocks. The fields may have
different degrees over the binary field. -/
theorem product_bound {I : Type*} [Fintype I] {K : I → Type*}
    [∀ i, Field (K i)] [∀ i, Finite (K i)] {r d : ℕ} (h : r ≤ d)
    (y : ∀ i, Fin d → K i) (f : I → ℕ) (q : ∀ i, Nat.card (K i) = 2 ^ f i) :
    Nat.card {M : ∀ i, Matrix (Fin d) (Fin r) (K i) // ∀ i, Hits (M i) (y i)} *
      2 ^ ((∑ i, f i) * (d - r)) ≤ Nat.card (∀ i, Matrix (Fin d) (Fin r) (K i)) := by
  have size : 2 ^ ((∑ i, f i) * (d - r)) = ∏ i, Nat.card (K i) ^ (d - r) := by
    rw [pow_mul, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
    simp_rw [q]
  rw [size, Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i M => Hits M (y i))),
    Nat.card_pi, Nat.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => block_bound h (y i)

/-- The data needed for a single prescribed output. The coordinates partition
the sample into the selected matrices and an unrestricted factor B. A hit is
necessary on every selected block. No choice of coefficients is fixed in advance. -/
inductive Test {Ω : Type*} (p : Ω → Prop) (n : ℕ) : Prop where
  | of_blocks {I B : Type} [Fintype I] [Finite B] {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Finite (K i)] {r d : ℕ} (h : r ≤ d)
    (y : ∀ i, Fin d → K i) (f : I → ℕ) (q : ∀ i, Nat.card (K i) = 2 ^ f i)
    (saving : n ≤ (∑ i, f i) * (d - r))
    (e : Ω ≃ (∀ i, Matrix (Fin d) (Fin r) (K i)) × B)
    (necessary : ∀ ω, p ω → ∀ i, Hits ((e ω).1 i) (y i)) : Test p n

/-- Unused coordinates do not affect the proportion bound. -/
theorem Test.bound {Ω : Type*} {p : Ω → Prop} {n : ℕ} (t : Test p n) :
    Nat.card {ω // p ω} * 2 ^ n ≤ Nat.card Ω := by
  cases t with
  | @of_blocks I B _ _ K _ _ r d h y f q saving e necessary =>
    let H := {M : ∀ i, Matrix (Fin d) (Fin r) (K i) // ∀ i, Hits (M i) (y i)}
    let g : {ω // p ω} → H × B :=
      fun ω => (⟨(e ω.val).1, necessary ω.val ω.property⟩, (e ω.val).2)
    have inj : Function.Injective g := by
      intro ω ω' eq
      exact Subtype.ext (e.injective (congrArg (fun z : H × B => (z.1.val, z.2)) eq))
    refine (Nat.mul_le_mul (Nat.card_le_card_of_injective g inj)
      (Nat.pow_le_pow_right (by decide : 0 < 2) saving)).trans ?_
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, mul_right_comm]
    exact Nat.mul_le_mul_right _ (product_bound h y f q)

/-- Union over a finite list, for example all deck automorphisms paired
with all short edge words. The block decompositions may differ between tests. -/
theorem tests_bound {Ω T : Type*} [Finite Ω] [Finite T] {n : ℕ}
    (p : Ω → T → Prop) (h : ∀ t, Test (fun ω => p ω t) n) :
    Nat.card {ω // ∃ t, p ω t} * 2 ^ n ≤ Nat.card T * Nat.card Ω :=
  union_bound p _ _ fun t => (h t).bound

/-- Conditioning on a subset of relative size at least 2^(-w) costs
at most w bits in the savings, without an independence assumption. -/
theorem conditioned_bound {Ω T : Type*} [Finite Ω] [Finite T] {n w : ℕ}
    (p : Ω → T → Prop) (h : ∀ t, Test (fun ω => p ω t) n)
    (good : Ω → Prop) (size : Nat.card Ω ≤ Nat.card {ω // good ω} * 2 ^ w)
    (hw : w ≤ n) :
    Nat.card {ω : {ω // good ω} // ∃ t, p ω.val t} * 2 ^ (n - w) ≤
      Nat.card T * Nat.card {ω // good ω} := by
  let g : {ω : {ω // good ω} // ∃ t, p ω.val t} → {ω // ∃ t, p ω t} :=
    fun ω => ⟨ω.val.val, ω.property⟩
  have inj : Function.Injective g := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : {ω // ∃ t, p ω t} => z.val) e))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := w) (by decide : 0 < 2))
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hw, mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective g inj)).trans
    ((tests_bound p h).trans (Nat.mul_le_mul_left _ size))

/-- A sample in the prescribed subset avoids every test once the
number of tests is smaller than the remaining saving. -/
theorem exists_avoiding {Ω T : Type*} [Finite Ω] [Nonempty Ω] [Finite T] {n w : ℕ}
    (p : Ω → T → Prop) (h : ∀ t, Test (fun ω => p ω t) n)
    (good : Ω → Prop) (size : Nat.card Ω ≤ Nat.card {ω // good ω} * 2 ^ w)
    (hw : w ≤ n) (few : Nat.card T < 2 ^ (n - w)) :
    ∃ ω, good ω ∧ ∀ t, ¬p ω t := by
  have pos : 0 < Nat.card {ω // good ω} := Nat.pos_of_mul_pos_right (Nat.card_pos.trans_le size)
  have lt := (conditioned_bound p h good size hw).trans_lt (Nat.mul_lt_mul_of_pos_right few pos)
  rw [mul_comm (2 ^ (n - w))] at lt
  by_contra! all
  have onto : Function.Surjective
      (Subtype.val : {ω : {ω // good ω} // ∃ t, p ω.val t} → {ω // good ω}) :=
    fun ω => ⟨⟨ω, all ω.val ω.property⟩, rfl⟩
  exact lt.not_ge (Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective _ onto))

/-- Count binary words of weight at most u. Give each zero a weight k
and each one a weight 1. The sum of the weights of all words is (k+1)^L. -/
theorem short_word_bound (L u k : ℕ) (hk : 0 < k) :
    Nat.card {x : Fin L → Bool // Nat.card {i // x i = true} ≤ u} * k ^ (L - u) ≤
      (k + 1) ^ L := by
  let a : Fin L → Bool → ℕ := fun _ b => if ¬b = true then k else 1
  have sum : (∑ x : Fin L → Bool, ∏ i, a i (x i)) = (k + 1) ^ L := by
    rw [← Fintype.prod_sum a]
    simp [a, add_comm]
  have prod (x : Fin L → Bool) :
      (∏ i, a i (x i)) = k ^ (L - Nat.card {i // x i = true}) := by
    rw [← Finset.prod_filter (s := Finset.univ) (fun i => ¬x i = true) (fun _ => k),
      Finset.prod_const, ← Fintype.card_subtype, Fintype.card_subtype_compl,
      Fintype.card_fin, Nat.card_eq_fintype_card]
  rw [← sum, Nat.card_eq_fintype_card, Fintype.card_subtype, ← smul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  intro x hx
  rw [prod]
  exact Nat.pow_le_pow_right hk (Nat.sub_le_sub_left (Finset.mem_filter.mp hx).2 L)

end GT.MatrixCount
