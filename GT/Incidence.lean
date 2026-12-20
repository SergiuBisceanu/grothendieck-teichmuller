import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Incidences above the real punctures

The finite part of the proof uses the two ends of *each* fixed puncture,
even when both ends represent the same conjugacy class. We work dually,
with the functions on the set of classes obtained from mod-two characters.
An explicit inverse for the augmented difference operator proves both
affine independence and the degree count.
-/

namespace GT.Incidence

open Fintype
local notation "𝔽" => ZMod 2

section Base

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E]

/-- Endpoints of the fixed punctures and their mod-two characters.
The base puncture is `root`. The character indexed by `i` has residue one
at `i` and `root` and zero elsewhere, with the two residues cancelling
when `i = root`. The upper bound on the number of classes is the
input from high-degree cohomology. -/
structure Data (E V : Type*) [Fintype E] [Fintype V] [DecidableEq E] where
  root : E
  endpoint : E × Bool → V
  χ : E → V → 𝔽
  residue : ∀ i e, χ i (endpoint (e, true)) + χ i (endpoint (e, false)) =
    (if i = e then 1 else 0) + (if root = e then 1 else 0)
  bound : card V ≤ card E

namespace Data
variable (D : Data E V)

private theorem twice (x : 𝔽) : x + x = 0 := by
  rw [← two_mul, show (2 : 𝔽) = 0 from rfl, zero_mul]

/-- A fixed endpoint serves as the value at which to normalize. -/
def start : V := D.endpoint (D.root, true)

/-- The difference across a puncture, with a value added at the root. -/
def diff (f : V → 𝔽) (e : E) : 𝔽 :=
  (f (D.endpoint (e, true)) + f (D.endpoint (e, false))) +
    if D.root = e then f D.start else 0

/-- An affine combination of characters giving a function on classes. -/
def solve (b : E → 𝔽) (v : V) : 𝔽 :=
  ∑ i, b i * (D.χ i v + (D.χ i D.start + 1))

theorem solve_start (b : E → 𝔽) : D.solve b D.start = ∑ i, b i := by
  simp [solve, ← add_assoc, twice]

theorem solve_ends (b : E → 𝔽) (e : E) :
    D.solve b (D.endpoint (e, true)) + D.solve b (D.endpoint (e, false)) =
      b e + if D.root = e then ∑ i, b i else 0 := by
  unfold solve
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ((if i = e then b i else 0) + if D.root = e then b i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_add, add_add_add_comm, twice, add_zero, D.residue, mul_add]
      simp only [mul_ite, mul_one, mul_zero]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      by_cases h : D.root = e <;> simp [h]

theorem diff_solve : Function.LeftInverse D.diff D.solve := by
  intro b
  funext e
  rw [diff, D.solve_ends, D.solve_start, add_assoc, twice, add_zero]

theorem solve_diff : Function.LeftInverse D.solve D.diff := by
  classical
  apply D.diff_solve.rightInverse_of_card_le
  rw [card_fun, card_fun, ZMod.card]
  exact Nat.pow_le_pow_right (by decide) D.bound

include D in
/-- The upper bound on the number of classes is attained. -/
theorem card_classes : card V = card E := by
  classical
  have h := Fintype.card_of_bijective (f := D.diff)
    ⟨D.solve_diff.injective, D.diff_solve.surjective⟩
  rw [card_fun, card_fun, ZMod.card] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h

/-- The characters distinguish all involution classes. -/
theorem separation {v w : V} (h : ∀ i, D.χ i v = D.χ i w) : v = w := by
  classical
  let f : V → 𝔽 := fun x => if x = v then 1 else 0
  have he : f v = f w := by
    conv_lhs => rw [← D.solve_diff f]
    conv_rhs => rw [← D.solve_diff f]
    simp only [solve, h]
  by_contra hn
  simp [f, Ne.symm hn] at he

/-- In fact every affine dependence of the labels is trivial. -/
theorem affine_independent (a : V → 𝔽) (total : ∑ v, a v = 0)
    (annihilates : ∀ i, ∑ v, a v * D.χ i v = 0) : ∀ v, a v = 0 := by
  classical
  have vanish (b : E → 𝔽) : ∑ v, a v * D.solve b v = 0 := by
    unfold solve
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp only [mul_left_comm (a _) (b i), mul_add, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul, annihilates, total, zero_mul,
      zero_add, mul_zero]
  intro v
  let f : V → 𝔽 := fun w => if w = v then 1 else 0
  have hv := vanish (D.diff f)
  rw [D.solve_diff f] at hv
  simpa [f, mul_ite] using hv

/-- The sum of the unaugmented differences vanishes on every function. -/
theorem sum_differences (f : V → 𝔽) :
    ∑ e, (f (D.endpoint (e, true)) + f (D.endpoint (e, false))) = 0 := by
  obtain ⟨b, rfl⟩ := D.solve_diff.surjective f
  simp only [D.solve_ends, Finset.sum_add_distrib]
  simp [twice]


variable [DecidableEq V]

/-- Every class occurs among the endpoints. -/
theorem onto : Function.Surjective D.endpoint := by
  intro v
  by_contra hv
  have none : ∀ i, D.endpoint i ≠ v := fun i hi => hv ⟨i, hi⟩
  let f : V → 𝔽 := fun x => if x = v then 1 else 0
  have hd : D.diff f = D.diff (fun _ => 0) := by
    funext e
    simp [diff, start, f, none]
  have hx := congrFun (D.solve_diff.injective hd) v
  simp [f] at hx

/-- Count ends with multiplicity rather than counting their puncture labels. -/
def degree (v : V) : ℕ := (Finset.univ.filter fun i => D.endpoint i = v).card

theorem even_degree (v : V) : 2 ∣ D.degree v := by
  rw [← ZMod.natCast_eq_zero_iff, degree, ← Finset.sum_boole,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  exact D.sum_differences (fun x => if x = v then 1 else 0)

theorem degree_lower (v : V) : 2 ≤ D.degree v := by
  obtain ⟨i, hi⟩ := D.onto v
  have hp : 0 < D.degree v := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hi⟩⟩
  exact Nat.le_of_dvd hp (D.even_degree v)

/-- Each class has exactly two incidences, even in the one-puncture case. -/
theorem degree_eq_two (v : V) : D.degree v = 2 := by
  have hsum : (∑ _ : V, (2 : ℕ)) = ∑ w, D.degree w := by
    unfold degree
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [D.card_classes]
  exact ((Finset.sum_eq_sum_iff_of_le (fun w _ => D.degree_lower w)).mp
    hsum v (Finset.mem_univ v)).symm

theorem fiber_card (v : V) : card {i // D.endpoint i = v} = 2 := by
  rw [Fintype.card_subtype]
  exact D.degree_eq_two v

end Data
end Base


section Lift

variable {E V W I : Type*} [Fintype E] [Fintype V] [DecidableEq E]
  [Fintype W] [Fintype I]

/-- At one finite cover, `W` is the set of section classes and `I` its
incidences. The map `down` records a *base incidence* via a peripheral
root, retaining the distinction between the two ends of the same cusp.
The lower bound on the number of section classes is the
cohomological input. -/
structure Level (D : Data E V) (W I : Type*) [Fintype W] [Fintype I] where
  fixedCusps : ℕ
  lower : fixedCusps ≤ card W
  count : card I = fixedCusps * 2
  over : W → V
  atClass : I → W
  down : I → E × Bool
  square : ∀ i, D.endpoint (down i) = over (atClass i)
  lift : ∀ w i, D.endpoint i = over w → ∃ j, atClass j = w ∧ down j = i

namespace Level
variable {D : Data E V} (L : Level D W I)

/-- A possible pair consists of an upstairs section class and one end
of its image downstairs. -/
abbrev Target := Σ w : W, {i // D.endpoint i = L.over w}

def record (i : I) : L.Target := ⟨L.atClass i, L.down i, L.square i⟩

theorem onto : Function.Surjective L.record := by
  rintro ⟨w, i, hi⟩
  obtain ⟨j, hj, hj'⟩ := L.lift w i hi
  subst w i
  exact ⟨j, rfl⟩

variable [DecidableEq V]

theorem card_target : card L.Target = card W * 2 := by
  rw [Fintype.card_sigma]
  simp [D.fiber_card]

theorem card_eq : card I = card L.Target := by
  apply le_antisymm _ (Fintype.card_le_of_surjective _ L.onto)
  rw [L.card_target, L.count]
  exact Nat.mul_le_mul_right _ L.lower

theorem count_exact : card W = L.fixedCusps := by
  have h := L.card_eq
  rw [L.card_target, L.count] at h
  omega

theorem record_bijective : Function.Bijective L.record :=
  (Fintype.bijective_iff_surjective_and_card _).mpr ⟨L.onto, L.card_eq⟩

/-- Two lifts at the same section above the same *end* must coincide. -/
theorem unique {i j : I} (hw : L.atClass i = L.atClass j) (hi : L.down i = L.down j) :
    i = j := by
  apply L.record_bijective.1
  have aux {w w' : W} {e e' : E × Bool}
      (p : D.endpoint e = L.over w) (q : D.endpoint e' = L.over w')
      (a : w = w') (b : e = e') :
      (⟨w, e, p⟩ : L.Target) = ⟨w', e', q⟩ := by
    cases a
    cases b
    rfl
  exact aux (L.square i) (L.square j) hw hi

end Level
end Lift


section Limit

variable {F : Type*} [Group F]

/-- At one level, equality of cusps gives a conjugator `h` in the
kernel of the quotient map `q`. As soon as the section inverts the
centralizer of the indicated peripheral power, the image of the
fixed element has square one. -/
theorem square_at_level {Q : Type*} [Group Q] (q : F →* Q) (t : F →* F)
    {g h v : F} (fixed : t g = g) (hq : q h = 1) (htq : q (t h) = 1)
    (conj : g * v * g⁻¹ = h * v * h⁻¹)
    (inverts : ∀ x : F, x * v = v * x → t x = x⁻¹) : q (g * g) = 1 := by
  have hc : h⁻¹ * g * v = v * (h⁻¹ * g) := by
    have hg := congrArg (fun z => h⁻¹ * z * g) conj
    simpa [mul_assoc] using hg
  have hi := congrArg q (inverts _ hc)
  simp only [map_mul, map_inv, fixed, hq, htq, inv_one, one_mul] at hi
  rw [map_mul]
  exact mul_eq_one_iff_eq_inv.mpr hi

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] {D : Data E V}
  {A : Type*} {W I Q : A → Type*} [∀ a, Fintype (W a)] [∀ a, Fintype (I a)]
  [∀ a, Group (Q a)]

/-- Separation by the tower kills the fixed subgroup.

Here `v a` is the peripheral power on level `a`. For `g` fixed by the
section action `t`, `mark a g` represents the incidence of the given
section with the conjugate of `v a` by `g`. The hypotheses `sameClass`
and `sameEnd` express the two fixed projections, upstairs to the section
and downstairs to the base end. The only required implication from
equality of incidences is conjugacy by a member of the stable kernel. -/
theorem fixed_trivial
    (L : ∀ a, Level D (W a) (I a))
    (q : ∀ a, F →* Q a)
    (separates : ∀ x : F, (∀ a, q a x = 1) → x = 1)
    (noTwo : ∀ x : F, x * x = 1 → x = 1)
    (t : F →* F)
    (stable : ∀ a x, q a x = 1 → q a (t x) = 1)
    (v : A → F)
    (inverts : ∀ a x, x * v a = v a * x → t x = x⁻¹)
    (mark : ∀ a, F → I a)
    (sameClass : ∀ a g, t g = g →
      (L a).atClass (mark a g) = (L a).atClass (mark a 1))
    (sameEnd : ∀ a g, t g = g →
      (L a).down (mark a g) = (L a).down (mark a 1))
    (conjugate : ∀ a g, t g = g → mark a g = mark a 1 →
      ∃ h, q a h = 1 ∧ g * v a * g⁻¹ = h * v a * h⁻¹)
    {g : F} (fixed : t g = g) : g = 1 := by
  classical
  apply noTwo
  apply separates
  intro a
  have he := (L a).unique (sameClass a g fixed) (sameEnd a g fixed)
  obtain ⟨h, hq, hc⟩ := conjugate a g fixed he
  exact square_at_level (q a) t fixed hq (stable a h hq) hc (inverts a)

end Limit


section OneCusp

variable {Γ : Type*} [Group Γ]

/-- Stabilizer and parity facts for a peripheral subgroup.
Here `s` is a chosen lift inverting the meridian `v`, in an extension
of `H` by a group of order two. For a procyclic peripheral group the
last three fields are torsion-freeness and reduction modulo two. -/
structure Peripheral (H : Subgroup Γ) (s v : Γ) : Prop where
  mem : v ∈ H
  sq : s * s ∈ H
  inverse : ∀ x ∈ H, x * v = v * x → s * x * s⁻¹ = x⁻¹
  noTwo : ∀ x ∈ H, x * v = v * x → x * x = 1 → x = 1
  odd : ∀ x ∈ H, x * v = v * x → x * x ≠ v
  parity : ∀ x ∈ H, x * v = v * x →
    ∃ h ∈ H, h * v = v * h ∧ (x = h * h ∨ x = h * h * v)

namespace Peripheral
variable {H : Subgroup Γ} {s v : Γ} (P : Peripheral H s v)
include P

theorem inverts : s * v * s⁻¹ = v⁻¹ := P.inverse v P.mem rfl

theorem square_one : s * s = 1 := by
  have hc : s * s * v = v * (s * s) := by
    have hh : s * v⁻¹ * s⁻¹ = v := by
      simpa [mul_assoc] using congrArg Inv.inv P.inverts
    calc
      _ = s * (s * v * s⁻¹) * s := by simp [mul_assoc]
      _ = _ := by rw [P.inverts, mul_inv_eq_iff_eq_mul.mp hh, mul_assoc]
  apply P.noTwo _ P.sq hc
  apply mul_eq_one_iff_eq_inv.mpr
  simpa [mul_assoc] using P.inverse _ P.sq hc

theorem conjugate_one {h : Γ} (hh : h ∈ H) (hc : h * v = v * h) :
    h * s * h⁻¹ = h * h * s := by
  have hi := P.inverse _ (H.inv_mem hh) (by
    apply inv_mul_eq_iff_eq_mul.mpr
    rw [← mul_assoc, hc, mul_inv_cancel_right])
  rw [inv_inv] at hi
  rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp hi, mul_assoc]

/-- The two explicit representatives give different incidences. -/
theorem distinct {h : Γ} (hh : h ∈ H) (hc : h * v = v * h) :
    h * s * h⁻¹ ≠ v * s := by
  rw [P.conjugate_one hh hc]
  exact fun e => P.odd h hh hc (mul_right_cancel e)

theorem second_inverts : v * s * v * (v * s)⁻¹ = v⁻¹ := by
  calc
    _ = v * (s * v * s⁻¹) * v⁻¹ := by simp [mul_assoc]
    _ = _ := by simp [P.inverts]

/-- Every inverter in the coset is an involution, conjugate to either
`s` or `v*s` by a conjugation fixing the meridian. -/
theorem exhaust {r : Γ} (coset : r * s⁻¹ ∈ H) (hi : r * v * r⁻¹ = v⁻¹) :
    r * r = 1 ∧ ∃ h ∈ H, h * v = v * h ∧
      (h * s * h⁻¹ = r ∨ h * (v * s) * h⁻¹ = r) := by
  let x := r * s⁻¹
  have hr : r = x * s := by simp [x]
  have hc : x * v = v * x := by
    have he : x * v⁻¹ * x⁻¹ = v⁻¹ := by
      rw [hr] at hi
      calc
        _ = x * (s * v * s⁻¹) * x⁻¹ := by rw [P.inverts]
        _ = v⁻¹ := by simpa [mul_assoc] using hi
    apply mul_inv_eq_iff_eq_mul.mp
    simpa [mul_assoc] using congrArg Inv.inv he
  constructor
  · rw [hr]
    calc
      _ = x * (s * x * s⁻¹) * (s * s) := by simp [mul_assoc]
      _ = 1 := by rw [P.inverse x coset hc, P.square_one, mul_inv_cancel, one_mul]
  · obtain ⟨h, hh, hv, hl⟩ := P.parity x coset hc
    refine ⟨h, hh, hv, ?_⟩
    rcases hl with h1 | h2
    · left
      rw [P.conjugate_one hh hv, hr, h1]
    · right
      calc
        _ = v * (h * s * h⁻¹) := by rw [← mul_assoc, hv]; simp [mul_assoc]
        _ = h * h * v * s := by
          have hh2 : h * h * v = v * (h * h) := by
            rw [mul_assoc, hv, ← mul_assoc, hv, mul_assoc]
          rw [P.conjugate_one hh hv, hh2]; simp only [mul_assoc]
        _ = r := by rw [hr, h2]

end Peripheral
end OneCusp


section Roots

variable {F : Type*} [Group F]

/-- Every meridian admits a character taking value one modulo each
positive integer, obtained by giving a different cusp the value -1. -/
def PrimitiveMod (u : F) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ χ : F →* Multiplicative (ZMod n), (χ u).toAdd = 1

/-- The order of a peripheral power in a cyclic quotient detects
divisibility of its exponent. -/
theorem exponent_dvd {u v : F} {m n : ℕ} (prim : PrimitiveMod u)
    (hn : 0 < n) (eq : u ^ m = v ^ n) : n ∣ m := by
  obtain ⟨χ, hχ⟩ := prim n hn
  have hh := congrArg (fun x => (χ x).toAdd) eq
  simp only [map_pow, toAdd_pow, hχ, nsmul_eq_mul, mul_one] at hh
  rw [← ZMod.natCast_eq_zero_iff, hh, (ZMod.natCast_eq_zero_iff n n).mpr dvd_rfl,
    zero_mul]

/-- A power specifies its index and its root. Only the implication
from commuting with a power to commuting with the meridian is needed
from the peripheral centralizer argument. -/
theorem root_unique {u v : F} {m n : ℕ} (pu : PrimitiveMod u) (pv : PrimitiveMod v)
    (hm : 0 < m) (hn : 0 < n)
    (tf : ∀ x : F, x ^ m = 1 → x = 1)
    (central : ∀ x : F, Commute x (u ^ m) → Commute x u)
    (eq : u ^ m = v ^ n) : m = n ∧ u = v := by
  have e : m = n := Nat.dvd_antisymm (exponent_dvd pv hm eq.symm) (exponent_dvd pu hn eq)
  subst n
  have hc : Commute v u := central _ (eq.symm ▸ (Commute.refl v).pow_right m)
  refine ⟨rfl, ?_⟩
  apply eq_of_mul_inv_eq_one
  apply tf
  rw [hc.symm.inv_right.mul_pow, inv_pow, eq, mul_inv_cancel]

/-- The least positive power belonging to a finite-index subgroup. -/
def IsFirstPower (H : Subgroup F) (u : F) (n : ℕ) : Prop :=
  0 < n ∧ u ^ n ∈ H ∧ ∀ k : ℕ, 0 < k → u ^ k ∈ H → n ≤ k

theorem first_power (H : Subgroup F) (hH : H.index ≠ 0) (u : F) :
    ∃ n, IsFirstPower H u n := by
  classical
  obtain ⟨n, hn, _, hu⟩ := H.exists_pow_mem_of_index_ne_zero hH u
  have hex : ∃ k : ℕ, 0 < k ∧ u ^ k ∈ H := ⟨n, hn, hu⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk hk' => Nat.find_min' hex ⟨hk, hk'⟩⟩

/-- Conjugate a representative to the desired section and take the
first peripheral power in the subgroup. Its inversion is preserved. -/
theorem lifted_incidence (H : Subgroup F) (hH : H.index ≠ 0)
    {s w g t : F} (inv : s * w * s⁻¹ = w⁻¹) (conj : g * s * g⁻¹ = t) :
    ∃ n, IsFirstPower H (g * w * g⁻¹) n ∧
      t * (g * w * g⁻¹) ^ n * t⁻¹ = ((g * w * g⁻¹) ^ n)⁻¹ := by
  obtain ⟨n, hn⟩ := first_power H hH (g * w * g⁻¹)
  have hc : t * (g * w * g⁻¹) * t⁻¹ = (g * w * g⁻¹)⁻¹ := by
    subst t
    rw [conj_inv, conj_inv, ← inv]
    simp [mul_assoc]
  refine ⟨n, hn, ?_⟩
  rw [← conj_pow, hc, inv_pow]

end Roots


section Centralizer

variable {F : Type*} [Group F] {w : F}
  {A : Type*} {Q : A → Type*} [∀ a, Group (Q a)]

/-- A separating family of regular covers. The cusp-separating residue
character is the only geometric input here. On the cover with group
`Q a`, if two cosets of the cyclic image of `w` differ, the two cusps
are separated by a character with residues one and zero. One may give a third
cusp residue minus one. The index `e a` is the order of the image of
the meridian. -/
structure Covers (w : F) (Q : A → Type*) [∀ a, Group (Q a)] where
  q : ∀ a, F →* Q a
  separates : ∀ x : F, (∀ a, q a x = 1) → x = 1
  e : A → ℕ
  positive : ∀ a, 0 < e a
  trivial : ∀ a, w ^ e a ∈ (q a).ker
  conjugate : ∀ a x, x * w ^ e a * x⁻¹ ∈ (q a).ker
  residues : ∀ a x, (¬ ∃ j : ℕ, q a x = (q a w) ^ j) →
    ∀ n : ℕ, 0 < n →
    ∃ χ : (q a).ker →* Multiplicative (ZMod n),
      (χ ⟨w ^ e a, trivial a⟩).toAdd = 1 ∧
      (χ ⟨x * w ^ e a * x⁻¹, conjugate a x⟩).toAdd = 0

namespace Covers

variable (C : Covers w Q)

/-- A centralizer of a nonzero meridian power maps into the cyclic
meridian subgroup on every level. -/
theorem projects {m : ℕ} (hm : 0 < m) {x : F} (hc : Commute x (w ^ m)) (a : A) :
    ∃ j : ℕ, C.q a x = (C.q a w) ^ j := by
  by_contra hn
  obtain ⟨χ, hχ, hχ'⟩ := C.residues a x hn (m + 1) (Nat.succ_pos m)
  let u : (C.q a).ker := ⟨w ^ C.e a, C.trivial a⟩
  let v : (C.q a).ker := ⟨x * w ^ C.e a * x⁻¹, C.conjugate a x⟩
  have he : u ^ m = v ^ m := by
    apply Subtype.ext
    change (w ^ C.e a) ^ m = (x * w ^ C.e a * x⁻¹) ^ m
    rw [conj_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    exact (mul_inv_eq_iff_eq_mul.mpr (hc.pow_right (C.e a)).eq).symm
  have h := congrArg (fun z => (χ z).toAdd) he
  simp only [u, v, map_pow, toAdd_pow, hχ, hχ', nsmul_eq_mul, mul_one, mul_zero] at h
  exact Nat.not_succ_le_self m (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff _ _).mp h))

include C in
/-- The projections suffice to deduce commutation with the meridian. -/
theorem centralizes {m : ℕ} (hm : 0 < m) {x : F} (hc : Commute x (w ^ m)) :
    Commute x w := by
  apply eq_of_mul_inv_eq_one
  apply C.separates
  intro a
  obtain ⟨j, hj⟩ := C.projects hm hc a
  simp only [map_mul, map_inv, hj]
  exact mul_eq_one_iff_eq_inv.mpr (by rw [inv_inv]; exact (Commute.refl _).pow_left j)

/-- Inverting the meridian implies inversion on the whole centralizer
of each nonzero power, without having to represent a profinite exponent. -/
theorem inverts (t : F →* F)
    (stable : ∀ a x, C.q a x = 1 → C.q a (t x) = 1)
    (hw : t w = w⁻¹) {m : ℕ} (hm : 0 < m) {x : F} (hc : Commute x (w ^ m)) :
    t x = x⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  apply C.separates
  intro a
  obtain ⟨j, hj⟩ := C.projects hm hc a
  have hx : C.q a (x * (w ^ j)⁻¹) = 1 := by simp [hj]
  have hi := stable a _ hx
  simpa only [map_mul, map_inv, map_pow, hw, inv_pow, inv_inv, hj] using hi

end Covers
end Centralizer


section Assembly

variable {F : Type*} [Group F]
  {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] {D : Data E V}
  {A : Type*} {W I Q : A → Type*} [∀ a, Fintype (W a)] [∀ a, Fintype (I a)]
  [∀ a, Group (Q a)]

/-- The incidence criterion for a trivial fixed subgroup. The input
about the section action on the group has been reduced to inversion of
a single meridian, in addition to the stated cover and incidence data. -/
theorem Covers.fixed_trivial {w : F} (C : Covers w Q)
    (L : ∀ a, Level D (W a) (I a))
    (noTwo : ∀ x : F, x * x = 1 → x = 1)
    (t : F →* F)
    (stable : ∀ a x, C.q a x = 1 → C.q a (t x) = 1)
    (hw : t w = w⁻¹)
    (mark : ∀ a, F → I a)
    (sameClass : ∀ a g, t g = g →
      (L a).atClass (mark a g) = (L a).atClass (mark a 1))
    (sameEnd : ∀ a g, t g = g →
      (L a).down (mark a g) = (L a).down (mark a 1))
    (conjugate : ∀ a g, t g = g → mark a g = mark a 1 →
      ∃ h, C.q a h = 1 ∧ g * w ^ C.e a * g⁻¹ = h * w ^ C.e a * h⁻¹)
    {g : F} (fixed : t g = g) : g = 1 :=
  GT.Incidence.fixed_trivial L C.q C.separates noTwo t stable (fun a => w ^ C.e a)
    (fun a _ hc => C.inverts t stable hw (C.positive a) hc)
    mark sameClass sameEnd conjugate fixed

end Assembly


section Representatives

variable {Γ : Type*} [Group Γ] {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E]

/-- Every homomorphism to a commutative group is constant on conjugacy classes. -/
private theorem eval_conj (χ : Γ →* Multiplicative 𝔽) (s g : Γ) :
    χ (g * s * g⁻¹) = χ s := by
  rw [map_mul, map_mul, map_inv, mul_comm (χ g), mul_inv_cancel_right]

/-- Construct the mod-two incidence data from actual section representatives.
At each cusp the two representatives are conjugate to `s e` and `v e * s e`.
Only the values of the extended characters on the meridians are required. -/
def Data.ofRepresentatives (root : E) (endpoint : E × Bool → V)
    (rep : V → Γ) (s v : E → Γ)
    (first : ∀ e, ∃ g, rep (endpoint (e, true)) = g * s e * g⁻¹)
    (second : ∀ e, ∃ g, rep (endpoint (e, false)) = g * (v e * s e) * g⁻¹)
    (χ : E → Γ →* Multiplicative 𝔽)
    (res : ∀ i e, (χ i (v e)).toAdd =
      (if i = e then 1 else 0) + (if root = e then 1 else 0))
    (bound : card V ≤ card E) : Data E V where
  root := root
  endpoint := endpoint
  χ := fun i z => (χ i (rep z)).toAdd
  residue := by
    intro i e
    obtain ⟨g, hg⟩ := first e
    obtain ⟨h, hh⟩ := second e
    rw [hg, hh, eval_conj, eval_conj, map_mul, toAdd_mul, add_comm _ (_ + _),
      add_assoc, Data.twice, add_zero, res]
  bound := bound

/-- Derive the lifting hypothesis of `Level` from representative data.
The section conjugator is chosen first. A finite-index subgroup supplies
the first positive power, and inversion guarantees that the resulting pair
represents an upstairs incidence. -/
theorem lift_by_power {W I : Type*} (D : Data E V)
    (F H : Subgroup Γ) (hH : H.index ≠ 0)
    (s v : E × Bool → Γ) (t : W → Γ)
    (over : W → V) (atClass : I → W) (down : I → E × Bool)
    (inv : ∀ i, s i * v i * (s i)⁻¹ = (v i)⁻¹)
    (conjugator : ∀ w i, D.endpoint i = over w →
      ∃ g ∈ F, g * s i * g⁻¹ = t w)
    (record : ∀ w i g, g ∈ F → g * s i * g⁻¹ = t w →
      ∀ n, IsFirstPower H (g * v i * g⁻¹) n →
        t w * (g * v i * g⁻¹) ^ n * (t w)⁻¹ = ((g * v i * g⁻¹) ^ n)⁻¹ →
        ∃ j, atClass j = w ∧ down j = i) :
    ∀ w i, D.endpoint i = over w → ∃ j, atClass j = w ∧ down j = i := by
  intro w i hi
  obtain ⟨g, hg, he⟩ := conjugator w i hi
  obtain ⟨n, hn, hv⟩ := lifted_incidence H hH (inv i) he
  exact record w i g hg he n hn hv

end Representatives

end GT.Incidence
