import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Multiplicity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Instances.ZMod

/-!
# Multipliers of elements of finite order

We use the full product of rings of p-adic integers. The local
calculation and the passage to arbitrary orders are unconditional.
The geometric hypotheses used for the prime-order step are isolated below.
-/

namespace GT.Multiplier

open scoped Padic

local instance primeFact (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

abbrev Coeff := (q : Nat.Primes) → ℤ_[q.val]

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- An odd prime p cannot be the order of an element of ℤₚ.
Reduce modulo p, then apply lifting the exponent to the geometric sum. -/
theorem odd_prime_root {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    (x : ℤ_[p]) (hx : x ^ p = 1) : x = 1 := by
  have hred : PadicInt.toZMod x = 1 := by
    simpa only [map_pow, ZMod.pow_card, map_one] using congrArg PadicInt.toZMod hx
  have hd : (p : ℤ_[p]) ∣ x - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, hred, map_one, sub_self]
  have hn : ¬ (p : ℤ_[p]) ∣ x := by
    intro h
    apply (PadicInt.prime_p (p := p)).not_unit
    exact isUnit_of_dvd_one ((dvd_iff_dvd_of_dvd_sub hd).mp h)
  have he := emultiplicity_geom_sum₂_eq_one PadicInt.prime_p
    (hp.out.odd_of_ne_two hodd) hd hn
  have hg := geom_sum₂_mul x 1 p
  rw [hx, one_pow, sub_self] at hg
  rcases mul_eq_zero.mp hg with h | h
  · rw [h, emultiplicity_zero] at he
    simp at he
  · exact sub_eq_zero.mp h

/-- The obstruction in the 2-component already appears modulo four. -/
theorem neg_one_not_square (x : ℤ_[2]) : x ^ 2 ≠ -1 := by
  have h : ∀ a : ZMod (2 ^ 2), a ^ 2 ≠ -1 := by decide
  intro he
  apply h (PadicInt.toZModPow 2 x)
  rw [← map_pow, he, map_neg, map_one]

section Orders
variable {P : Type*} [Group P] (χ : P →* Coeff)

/-- Extracting subgroups of prime order and excluding a square root of
minus one in the 2-component excludes *all* higher orders. -/
theorem of_prime_orders
    (hprime : ∀ x : P, (orderOf x).Prime → orderOf x = 2 ∧ χ x = -1)
    {g : P} (hg : IsOfFinOrder g) (hne : g ≠ 1) :
    orderOf g = 2 ∧ χ g = -1 := by
  have hd : ∀ p : ℕ, p.Prime → p ∣ orderOf g → p = 2 ∧ χ (g ^ (orderOf g / p)) = -1 := by
    intro p hp hpg
    have h := orderOf_pow_orderOf_div hg.orderOf_pos.ne' hpg
    exact ⟨h.symm.trans (hprime _ (h.symm ▸ hp)).1, (hprime _ (h.symm ▸ hp)).2⟩
  have h2 : 2 ∣ orderOf g := by
    obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
    rwa [← (hd p hp hpg).1]
  have hh : orderOf g / 2 = 1 := by
    by_contra ht
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd ht
    have hpg : p ∣ orderOf g := hpd.trans (Nat.div_dvd_of_dvd h2)
    rw [(hd p hp hpg).1] at hpd
    obtain ⟨k,hk⟩ := hpd
    have hs := (hd 2 Nat.prime_two h2).2
    rw [hk, mul_comm, pow_mul, map_pow] at hs
    exact neg_one_not_square (χ (g ^ k) two) (congrFun hs two)
  have ho : orderOf g = 2 := by omega
  exact hprime g (ho.symm ▸ Nat.prime_two)

/-- On a finite subgroup only the identity and one nonidentity element
can occur, since the nonidentity elements all have multiplier −1. -/
theorem subgroup_card_le_two
    (hs : ∀ x : P, IsOfFinOrder x → x ≠ 1 → χ x = -1)
    (H : Subgroup P) [Finite H] : Nat.card H ≤ 2 := by
  classical
  have hf (x : H) : IsOfFinOrder (x : P) := by
    apply orderOf_ne_zero_iff.mp
    rw [Subgroup.orderOf_coe]
    exact (isOfFinOrder_of_finite x).orderOf_pos.ne'
  have ht (x : H) (hx : χ x = 1) : x = 1 := by
    by_contra h
    have hneg := hs x (hf x) (fun he => h (Subtype.ext he))
    exact neg_one_not_square 1 (by rw [one_pow]; exact congrFun (hx.symm.trans hneg) two)
  have hχ : Function.Injective (fun x : H => χ (x : P)) := by
    intro x y he
    apply mul_inv_eq_one.mp
    apply ht
    change χ (x : P) = χ (y : P) at he
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, he, ← map_mul, mul_inv_cancel, map_one]
  have hi : Function.Injective (fun x : H => decide (x = 1)) := by
    intro x y h
    by_cases hx : x = 1
    · simpa [hx, eq_comm] using h
    have hy : y ≠ 1 := by simpa [hx] using h
    exact hχ ((hs x (hf x) (fun he => hx (Subtype.ext he))).trans
      (hs y (hf y) (fun he => hy (Subtype.ext he))).symm)
  simpa using Nat.card_le_card_of_injective _ hi

end Orders

/-- Division by p in the profinite integers only requires divisibility in
the p-component. -/
theorem div_at (p : Nat.Primes) (u : Coeff) (hu : (p.val : ℤ_[p.val]) ∣ u p) :
    ∃ t : Coeff, ∀ q : Nat.Primes, (p.val : ℤ_[q.val]) * t q = u q := by
  have hd : ∀ q : Nat.Primes, (p.val : ℤ_[q.val]) ∣ u q := by
    intro q
    by_cases h : q = p
    · subst q; exact hu
    have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
        map_natCast, ZMod.natCast_eq_zero_iff, p.property.dvd_iff_eq q.property.ne_one]
      exact fun he => h (Subtype.ext he.symm)
    exact hunit.dvd
  choose t ht using hd
  exact ⟨t, fun q => (ht q).symm⟩

/-- A meridian, together with a chosen lift of the generator of the cyclic
group normalizing it. The equation for the p-th power is where the
peripheral centralizer theorem enters. -/
structure Meridian {E : Type*} [Group E] (p : Nat.Primes) (l : Coeff) (π : E → ZMod p.val) where
  w : Coeff → E
  add : ∀ a b, w (a + b) = w a * w b
  ker : ∀ a, π (w a) = 0
  h : E
  over : π h = 1
  act : ∀ a, h * w a = w (l * a) * h
  u : Coeff
  power : h ^ p.val = w u
  inj : Function.Injective w

section Meridians
variable {E : Type*} [Group E] {p : Nat.Primes} {l : Coeff} {π : E → ZMod p.val}
variable (m : Meridian p l π)

lemma Meridian.zero : m.w 0 = 1 := by
  simpa using m.add 0 0

lemma Meridian.npow (z : Coeff) (k : ℕ) : m.w z ^ k = m.w (k • z) := by
  induction k with
  | zero => simp [m.zero]
  | succ k ih => rw [pow_succ, ih, succ_nsmul, m.add]

lemma Meridian.invariant : l * m.u = m.u := by
  apply m.inj
  apply mul_right_cancel (b := m.h)
  rw [← m.act, ← m.power, ← pow_succ, ← pow_succ']

lemma Meridian.normalize (hπ : ∀ x y, π (x * y) = π x + π y)
    (hu : (p.val : ℤ_[p.val]) ∣ m.u p) :
    ∃ s : E, π s = 1 ∧ s ^ p.val = 1 ∧ ∀ z, s * m.w z = m.w (l * z) * s := by
  obtain ⟨t,ht⟩ := div_at p m.u hu
  have hp : (p.val : Coeff) * t = m.u := funext ht
  have hf : l * t = t := by
    funext q
    have hne : (p.val : ℤ_[q.val]) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
    apply mul_left_cancel₀ hne
    change (p.val : ℤ_[q.val]) * (l q * t q) = _
    rw [mul_left_comm, ht]
    exact congrFun m.invariant q
  refine ⟨m.w (-t) * m.h, by rw [hπ, m.ker, m.over, zero_add], ?_, ?_⟩
  · have comm : Commute m.h (m.w (-t)) := by
      show m.h * m.w (-t) = m.w (-t) * m.h
      rw [m.act, mul_neg, hf]
    rw [comm.symm.mul_pow, m.npow, m.power, ← m.add, nsmul_eq_mul, mul_neg, hp,
        neg_add_cancel, m.zero]
  · intro z
    rw [mul_assoc, m.act, ← mul_assoc, ← m.add, add_comm, m.add, mul_assoc]

end Meridians

/-- A character need only be additive on the subgroup in question.
Writing it as a total function avoids choosing values on representatives. -/
def CharOn {E V : Type*} [Group E] [AddCommGroup V] (S : E → Prop) (φ : E → V) : Prop :=
  ∀ x y, S x → S y → φ (x * y) = φ x + φ y

/-- Two concrete consequences of the cohomological input in Proposition 2.1(i).
The first describes restriction to the cyclic subgroups, identified by
projection. The second describes restriction to the fixed subgroup. -/
structure Restrictions (E : Type*) [Group E] (p : Nat.Primes) where
  topology : TopologicalSpace E
  π : E → ZMod p.val
  π_mul : ∀ x y, π (x * y) = π x + π y
  d : E
  d_over : π d = 1
  d_pow : d ^ p.val = 1
  a : E → ZMod p.val
  b : E → ZMod p.val
  a_mul : ∀ x y, a (x * y) = a x + a y
  b_mul : ∀ x y, b (x * y) = b x + b y
  sections : ∀ φ : E → ZMod p.val, (∀ x y, IsConj x y → φ x = φ y) →
    ∃ c A B : ZMod p.val, ∀ s, π s = 1 → s ^ p.val = 1 →
      φ s = c + A * a s + B * b s
  fixed : ∀ φ : E → ZMod p.val, @Continuous E (ZMod p.val) topology _ φ →
    CharOn (fun x => π x = 0 ∧ d * x = x * d) φ →
    ∃ A B : ZMod p.val, ∀ x, π x = 0 → d * x = x * d → φ x = A * a x + B * b x

section Restrict
variable {E V : Type*} [Group E] [AddCommGroup V] {p : Nat.Primes}
variable (R : Restrictions E p)

lemma char_pow {f : E → V} (hf : ∀ x y, f (x*y) = f x + f y) (x : E) (k : ℕ) :
    f (x ^ k) = k • f x := by
  induction k with
  | zero =>
    have h : f 1 = 0 := by simpa using hf 1 1
    simp [h]
  | succ k ih => rw [pow_succ, hf, ih, succ_nsmul]

lemma char_conj {f : E → V} (hf : ∀ x y, f (x*y) = f x + f y) (g x : E) :
    f (g * x * g⁻¹) = f x := by
  have h : f 1 = 0 := by simpa using hf 1 1
  rw [hf, hf, add_comm (f g), add_assoc, ← hf, mul_inv_cancel, h, add_zero]

lemma char_vanish {f : E → ℤ_[p.val]} (hf : ∀ x y, f (x*y) = f x + f y)
    (x : E) (hx : x ^ p.val = 1) : f x = 0 := by
  have h : f 1 = 0 := by simpa using hf 1 1
  have hpow := char_pow hf x p.val
  rw [hx, h, nsmul_eq_mul] at hpow
  exact (mul_eq_zero.mp hpow.symm).resolve_left (Nat.cast_ne_zero.mpr p.property.ne_zero)

noncomputable def testClass (x : E) (y : E) : ZMod p.val := by
  classical
  exact if IsConj x y then 1 else 0

lemma testClass_self (x : E) : testClass (p := p) x x = 1 := by
  classical
  exact if_pos (IsConj.refl x)

lemma testClass_ne {x y : E} (h : ¬IsConj x y) : testClass (p := p) x y = 0 := by
  classical
  exact if_neg h

lemma testClass_invariant (x y z : E) (hyz : IsConj y z) :
    testClass (p := p) x y = testClass x z := by
  classical
  have he : IsConj x y ↔ IsConj x z :=
    ⟨fun h => h.trans hyz, fun h => h.trans hyz.symm⟩
  simp only [testClass, he]

/-- Equality of character pairs detects classes of normalized lifts.
No count of classes is assumed here. -/
lemma Restrictions.conj {x y : E} (hx : R.π x = 1) (hx' : x ^ p.val = 1)
    (hy : R.π y = 1) (hy' : y ^ p.val = 1)
    (ha : R.a x = R.a y) (hb : R.b x = R.b y) : IsConj x y := by
  obtain ⟨c,A,B,h⟩ := R.sections _ (testClass_invariant x)
  have he := h x hx hx'
  rw [ha, hb, ← h y hy hy'] at he
  by_contra hn
  rw [testClass_self, testClass_ne hn] at he
  exact one_ne_zero he

/-- A fourth section class is incompatible with the three affinely
independent character pairs in Proposition 2.1(iii). -/
lemma Restrictions.three {x y z : E}
    (hx : R.π x = 1) (hx' : x ^ p.val = 1) (hax : R.a x = 0) (hbx : R.b x = 0)
    (hy : R.π y = 1) (hy' : y ^ p.val = 1) (hay : R.a y = 1) (hby : R.b y = 0)
    (hz : R.π z = 1) (hz' : z ^ p.val = 1) (haz : R.a z = 0) (hbz : R.b z = 1)
    (s : E) (hs : R.π s = 1) (hs' : s ^ p.val = 1) :
    IsConj s x ∨ IsConj s y ∨ IsConj s z := by
  obtain ⟨c,A,B,h⟩ := R.sections _ (testClass_invariant s)
  by_contra hnone
  obtain ⟨nx,ny,nz⟩ := not_or.mp hnone |>.imp_right not_or.mp
  have hc : c = 0 := by simpa [testClass_ne nx, hax, hbx, eq_comm] using h x hx hx'
  have ha : A = 0 := by simpa [testClass_ne ny, hay, hby, hc, eq_comm] using h y hy hy'
  have hb : B = 0 := by simpa [testClass_ne nz, haz, hbz, hc, eq_comm] using h z hz hz'
  have hss := h s hs hs'
  rw [testClass_self, hc, ha, hb, zero_mul, zero_mul, zero_add, zero_add] at hss
  exact one_ne_zero hss

/-- Conjugate lifts over the generator are already conjugate in the
kernel, by changing the conjugator by a suitable power of the target. -/
lemma Restrictions.kernel_conj {x y : E} (hy : R.π y = 1) (hc : IsConj x y) :
    ∃ g : E, R.π g = 0 ∧ g * x * g⁻¹ = y := by
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  let k := (-R.π g).val
  refine ⟨y ^ k * g, ?_, ?_⟩
  · rw [R.π_mul, char_pow R.π_mul, hy, nsmul_eq_mul, mul_one]
    simp [k]
  · have h : y ^ k * y * (y ^ k)⁻¹ = y := by
      rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
    calc
      _ = y ^ k * (g * x * g⁻¹) * (y ^ k)⁻¹ := by group
      _ = y := by rw [hg, h]

end Restrict

section Tripod
variable {E : Type*} [Group E] {p : Nat.Primes} {l : Coeff} {R : Restrictions E p}

/-- The residue property used in Proposition 2.1(ii). The k punctures include three
distinguished ones, with a nonzero local factor for each power. A residue
assignment of total zero gives a character on the fixed subgroup by
restriction from the chosen open overgroup. Its extension by zero
outside that overgroup is continuous on E. -/
structure CuspTest (R : Restrictions E p) (x : Fin 3 → E) where
  k : ℕ
  fourth : 3 < k
  cusp : Fin 3 → Fin k
  distinct : Function.Injective cusp
  scale : Fin 3 → ZMod p.val
  nonzero : ∀ i, scale i ≠ 0
  residue : ∀ a : Fin k → ZMod p.val, ∑ i, a i = 0 →
    ∃ φ : E → ZMod p.val, @Continuous E (ZMod p.val) R.topology _ φ ∧
      CharOn (fun y => R.π y = 0 ∧ R.d * y = y * R.d) φ ∧
      ∀ i, φ (x i) = scale i * a (cusp i)

/-- The three marked meridians cannot satisfy the total-sum relation in
the presence of a fourth puncture. -/
lemma CuspTest.impossible {x : Fin 3 → E} (U : CuspTest R x)
    (hker : ∀ i, R.π (x i) = 0) (hfix : ∀ i, R.d * x i = x i * R.d)
    (ha : ∑ i, R.a (x i) = 0) (hb : ∑ i, R.b (x i) = 0) : False := by
  have hn : ¬Function.Surjective U.cusp := by
    intro h
    apply (not_le_of_gt U.fourth)
    simpa using Fintype.card_le_of_surjective U.cusp h
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨j,hj⟩ := hn
  let a : Fin U.k → ZMod p.val :=
    fun i => (if U.cusp 0 = i then 1 else 0) - (if j = i then 1 else 0)
  have he : ∑ i, a i = 0 := by simp [a, Finset.sum_sub_distrib]
  obtain ⟨φ,hcont,hφ,hres⟩ := U.residue a he
  obtain ⟨A,B,hAB⟩ := R.fixed φ hcont hφ
  have hz : ∑ i, φ (x i) = 0 := by
    calc
      _ = ∑ i, (A * R.a (x i) + B * R.b (x i)) := Finset.sum_congr rfl
        (fun i _ => hAB _ (hker i) (hfix i))
      _ = 0 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb]; simp
  have he' : ∀ i, φ (x i) = if i = 0 then U.scale i else 0 := by
    intro i
    rw [hres]
    simp [a, (hj i).symm, U.distinct.eq_iff, eq_comm]
  apply U.nonzero 0
  simpa only [he', Finset.sum_ite_eq', Finset.mem_univ, if_true] using hz

/-- Input supplied in the case where the p-coordinate of the multiplier
is 1. The test cover is the q-coordinate cover if another component is
nontrivial. Otherwise take a proper open overgroup of the fixed group.
In this latter case the three distinguished cusps have index one. -/
structure Tripod (R : Restrictions E p) (l : Coeff) where
  m : Fin 3 → Meridian p l R.π
  liftA : E → ℤ_[p.val]
  liftB : E → ℤ_[p.val]
  liftA_mul : ∀ x y, liftA (x * y) = liftA x + liftA y
  liftB_mul : ∀ x y, liftB (x * y) = liftB x + liftB y
  redA : ∀ x, R.a x = PadicInt.toZMod (liftA x)
  redB : ∀ x, R.b x = PadicInt.toZMod (liftB x)
  coordinate : ∀ i, ∃ f : E → ℤ_[p.val], (∀ x y, f (x*y) = f x + f y) ∧
    ∀ z, f ((m i).w z) = z p
  relationA : ∀ z, ∑ i, R.a ((m i).w z) = 0
  relationB : ∀ z, ∑ i, R.b ((m i).w z) = 0
  cover : ∀ (z : Coeff), z p = 1 → (l = 1 → z = 1) →
    ∀ g : Fin 3 → E, (∀ i, R.π (g i) = 0) →
      (∀ i, R.d * (g i * (m i).w z * (g i)⁻¹) = (g i * (m i).w z * (g i)⁻¹) * R.d) →
      CuspTest R (fun i => g i * (m i).w z * (g i)⁻¹)

lemma Tripod.normalized (T : Tripod R l) (i : Fin 3) :
    ∃ s : E, R.π s = 1 ∧ s ^ p.val = 1 ∧ ∀ z, s * (T.m i).w z = (T.m i).w (l * z) * s := by
  apply (T.m i).normalize R.π_mul
  obtain ⟨f,hf,hw⟩ := T.coordinate i
  refine ⟨f (T.m i).h, ?_⟩
  rw [← hw (T.m i).u, ← (T.m i).power, char_pow hf, nsmul_eq_mul]

lemma Tripod.exclude (T : Tripod R l) (hl : l p = 1) : False := by
  classical
  have hz : ∃ z : Coeff, z p = 1 ∧ (l = 1 → z = 1) ∧ l * z = z := by
    by_cases h : l = 1
    · exact ⟨1,rfl,fun _ => rfl,by rw [h, mul_one]⟩
    refine ⟨fun q => if q = p then 1 else 0, by simp, fun ht => (h ht).elim, ?_⟩
    funext q
    by_cases hq : q = p
    · subst q; simp [hl]
    · simp [hq]
  obtain ⟨z,hzp,hz1,hlz⟩ := hz
  have hga : ∀ i, ∃ g, R.π g = 0 ∧
      R.d * (g * (T.m i).w z * g⁻¹) = (g * (T.m i).w z * g⁻¹) * R.d := by
    intro i
    obtain ⟨s,hs,hs',hsw⟩ := T.normalized i
    have hc : IsConj s R.d := by
      apply R.conj hs hs' R.d_over R.d_pow
      · rw [T.redA, T.redA, char_vanish (p := p) T.liftA_mul _ hs',
           char_vanish (p := p) T.liftA_mul _ R.d_pow]
      · rw [T.redB, T.redB, char_vanish (p := p) T.liftB_mul _ hs',
           char_vanish (p := p) T.liftB_mul _ R.d_pow]
    obtain ⟨g,hg,hc'⟩ := R.kernel_conj R.d_over hc
    specialize hsw z
    rw [hlz] at hsw
    refine ⟨g,hg,?_⟩
    rw [← hc']
    calc
      _ = g * (s * (T.m i).w z) * g⁻¹ := by group
      _ = _ := by rw [hsw]; group
  choose g hπ hfix using hga
  apply (T.cover z hzp hz1 g hπ hfix).impossible _ hfix
  · simpa only [char_conj R.a_mul] using T.relationA z
  · simpa only [char_conj R.b_mul] using T.relationB z
  · intro i; rw [char_conj R.π_mul, (T.m i).ker]

end Tripod


section Odd
variable {E : Type*} [Group E] {q : Nat.Primes} {l : Coeff} {R : Restrictions E two}

/-- Projection idempotent for the pro-2 component of a meridian. -/
noncomputable def e₂ : Coeff := fun q => if q = two then 1 else 0

lemma e₂_sign (hl : l two = -1) : l * e₂ = -e₂ := by
  funext q
  by_cases h : q = two
  · subst q; simp [e₂, hl]
  · simp [e₂, h]

lemma Meridian.inverts (m : Meridian two l R.π) (hl : l two = -1)
    {s : E} (hs : s ^ 2 = 1) (hsw : ∀ z, s * m.w z = m.w (l * z) * s) :
    (m.w e₂ * s) ^ 2 = 1 := by
  rw [sq, mul_assoc, ← mul_assoc s, hsw, e₂_sign hl, mul_assoc _ s s,
    ← sq, hs, mul_one, ← m.add, add_neg_cancel, m.zero]

lemma Meridian.normalize_two (m : Meridian two l R.π) (hl : l two = -1) :
    ∃ s : E, R.π s = 1 ∧ s ^ 2 = 1 ∧ (m.w e₂ * s) ^ 2 = 1 := by
  have hu : m.u two = 0 := by
    have h := congrFun m.invariant two
    change l two * m.u two = m.u two at h
    rw [hl, neg_one_mul] at h
    have h2 : (2 : ℤ_[two.val]) * m.u two = 0 := by
      rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  obtain ⟨s,hπ,hs,hsw⟩ := m.normalize R.π_mul (by rw [hu]; exact dvd_zero _)
  exact ⟨s,hπ,hs,m.inverts (R := R) hl hs hsw⟩

lemma kernel_of_sq {ρ : E → ZMod q.val} (hρ : ∀ x y, ρ (x*y) = ρ x + ρ y)
    (hq : q.val ≠ 2) {s : E} (hs : s ^ 2 = 1) : ρ s = 0 := by
  have h : ρ 1 = 0 := by simpa using hρ 1 1
  have he := char_pow hρ s 2
  rw [hs, h, nsmul_eq_mul] at he
  refine (mul_eq_zero.mp he.symm).resolve_left ?_
  rw [ZMod.natCast_eq_zero_iff, Nat.prime_two.dvd_iff_eq q.property.ne_one]
  exact Ne.symm hq

/-- If the centralizer of y surjects on the deck group, its class
does not split on restriction to the kernel. -/
lemma no_split {ρ : E → ZMod q.val} (hρ : ∀ x y, ρ (x*y) = ρ x + ρ y)
    {x y : E} (hc : IsConj x y)
    (hs : ∀ i, ∃ c : E, ρ c = i ∧ c * y = y * c) :
    ∃ g : E, ρ g = 0 ∧ g * x * g⁻¹ = y := by
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  obtain ⟨c,hc',hcy⟩ := hs (-ρ g)
  refine ⟨c * g, by rw [hρ, hc', neg_add_cancel], ?_⟩
  calc
    _ = c * (g * x * g⁻¹) * c⁻¹ := by group
    _ = y := by rw [hg, hcy, mul_assoc, mul_inv_cancel, mul_one]

/-- Fixed-cusp and residue input on the odd cyclic cover of Proposition 2.1(iii).
The two base lifts are d and f·d; the functions on their meridians
in the fixed directions encode the q-parts of x and y. -/
structure OddCover (R : Restrictions E two) (l : Coeff) (q : Nat.Primes) where
  ρ : E → ZMod q.val
  ρ_mul : ∀ x y, ρ (x*y) = ρ x + ρ y
  x : Meridian two l R.π
  y : Meridian two l R.π
  x_pow : x.h ^ 2 = 1
  y_pow : y.h ^ 2 = 1
  ax : R.a x.h = 0
  bx : R.b x.h = 0
  ay : R.a y.h = 0
  by' : R.b y.h = 0
  x_a : R.a (x.w e₂) = 1
  x_b : R.b (x.w e₂) = 0
  y_a : R.a (y.w e₂) = 0
  y_b : R.b (y.w e₂) = 1
  x_q : ∀ i, ∃ z, l * z = z ∧ ρ (x.w z) = i
  y_q : ∀ i, ∃ z, l * z = z ∧ ρ (y.w z) = i
  m : Fin 4 → Meridian two l R.π
  τ : E → (Fin (q.val+1) → ZMod 2)
  τ_mul : CharOn (fun e => ρ e = 0) τ
  nonzero : ∀ i, τ ((m i).w e₂) ≠ 0
  distinct : Function.Injective (fun i => τ ((m i).w e₂))

lemma OddCover.classes (T : OddCover R l q) (hl : l two = -1)
    (s : E) (hs : R.π s = 1) (hs' : s ^ 2 = 1) :
    IsConj s T.x.h ∨ IsConj s (T.x.w e₂ * T.x.h) ∨ IsConj s (T.y.w e₂ * T.y.h) := by
  apply R.three T.x.over T.x_pow T.ax T.bx _ (T.x.inverts (R := R) hl T.x_pow T.x.act)
    _ _ _ (T.y.inverts (R := R) hl T.y_pow T.y.act) _ _ s hs hs'
  · rw [R.π_mul, T.x.ker, T.x.over, zero_add]
  · rw [R.a_mul, T.x_a, T.ax, add_zero]
  · rw [R.b_mul, T.x_b, T.bx, add_zero]
  · rw [R.π_mul, T.y.ker, T.y.over, zero_add]
  · rw [R.a_mul, T.y_a, T.ay, add_zero]
  · rw [R.b_mul, T.y_b, T.by', add_zero]

lemma OddCover.equal_image (T : OddCover R l q) (hq : q.val ≠ 2)
    {s y : E} (hs : s ^ 2 = 1) (hc : IsConj s y)
    (hcent : ∀ i, ∃ c : E, T.ρ c = i ∧ c * y = y * c) :
    T.τ s = T.τ y := by
  obtain ⟨g,hg,hs'⟩ := no_split T.ρ_mul hc hcent
  have hρs := kernel_of_sq T.ρ_mul hq hs
  have hρy : T.ρ y = 0 := by rw [← hs', char_conj T.ρ_mul, hρs]
  have h : g * s = y * g := by rw [← hs']; group
  have he := congrArg T.τ h
  rw [T.τ_mul _ _ hg hρs, T.τ_mul _ _ hρy hg, add_comm (T.τ y)] at he
  exact add_left_cancel he

lemma Meridian.centralizer (m : Meridian two l R.π) (ρ : E → ZMod q.val)
    (hq : ∀ i, ∃ z, l * z = z ∧ ρ (m.w z) = i) (a : Coeff) (i : ZMod q.val) :
    ∃ c : E, ρ c = i ∧ c * (m.w a * m.h) = m.w a * m.h * c := by
  obtain ⟨z,hz,hρ⟩ := hq i
  refine ⟨m.w z,hρ,?_⟩
  rw [mul_assoc (m.w a), m.act, hz, ← mul_assoc, ← mul_assoc,
    ← m.add, ← m.add, add_comm]

lemma OddCover.at_most_three (T : OddCover R l q) (hl : l two = -1) (hq : q.val ≠ 2)
    (s : E) (hs : R.π s = 1) (hs' : s ^ 2 = 1) :
    T.τ s = T.τ T.x.h ∨ T.τ s = T.τ (T.x.w e₂ * T.x.h) ∨ T.τ s = T.τ (T.y.w e₂ * T.y.h) := by
  rcases T.classes hl s hs hs' with hx | hy | hz
  · left
    apply T.equal_image hq hs' hx
    simpa only [T.x.zero, one_mul] using T.x.centralizer T.ρ T.x_q 0
  · exact Or.inr <| Or.inl <| T.equal_image hq hs' hy (T.x.centralizer T.ρ T.x_q e₂)
  · exact Or.inr <| Or.inr <| T.equal_image hq hs' hz (T.y.centralizer T.ρ T.y_q e₂)

end Odd

/-- Three points in characteristic two give at most three distinct
nonzero differences. -/
lemma four_differences {V : Type*} [AddCommGroup V] (h2 : ∀ a : V, a + a = 0)
    (x y z : V) (w : Fin 4 → V) (hn : ∀ i, w i ≠ 0) (hi : Function.Injective w)
    (hp : ∀ i, ∃ s t : V, w i + s = t ∧
      (s = x ∨ s = y ∨ s = z) ∧ (t = x ∨ t = y ∨ t = z)) : False := by
  classical
  have hsub : Finset.univ.image w ⊆ ({x+y,x+z,y+z} : Finset V) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨s,t,ht,h₁,h₂⟩ := hp i
    have hw : w i = s + t := by rw [← ht, add_left_comm, h2, add_zero]
    rw [hw]
    have hn' := hn i
    rw [hw] at hn'
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      simp_all [add_comm]
  have hle : (Finset.univ.image w).card ≤ 3 :=
    (Finset.card_le_card hsub).trans Finset.card_le_three
  rw [Finset.card_image_of_injective _ hi] at hle
  simp at hle

lemma OddCover.exclude {E : Type*} [Group E] {q : Nat.Primes} {l : Coeff}
    {R : Restrictions E two} (T : OddCover R l q) (hl : l two = -1)
    (hq : q.val ≠ 2) : False := by
  refine four_differences ?_ (T.τ T.x.h) (T.τ (T.x.w e₂ * T.x.h))
    (T.τ (T.y.w e₂ * T.y.h)) _ T.nonzero T.distinct ?_
  · intro a; funext j
    change a j + a j = 0
    generalize a j = z
    fin_cases z <;> decide
  intro i
  obtain ⟨s,hπ,hs,hs'⟩ := (T.m i).normalize_two (R := R) hl
  have hπ' : R.π ((T.m i).w e₂ * s) = 1 := by rw [R.π_mul, (T.m i).ker, hπ, zero_add]
  have hρ := kernel_of_sq T.ρ_mul hq hs
  have hρ' := kernel_of_sq T.ρ_mul hq hs'
  rw [T.ρ_mul, hρ, add_zero] at hρ'
  exact ⟨T.τ s,T.τ ((T.m i).w e₂ * s), (T.τ_mul _ _ hρ' hρ).symm,
    T.at_most_three hl hq _ hπ hs, T.at_most_three hl hq _ hπ' hs'⟩

/-- The extension E in each case is the semidirect product of the
profinite tripod group by the cyclic group of order p. No such extension
is asserted to exist in Lean. Its cohomology and the covers of Proposition 2.1(ii)–(iii)
are the external inputs to the theorem. -/
structure PrimeData (p : Nat.Primes) (l : Coeff) where
  E : Type
  group : Group E
  R : @Restrictions E group p
  tripod : l p = 1 → @Tripod E group p R l
  odd : ∀ h : p = two, l two = -1 → ∀ q : Nat.Primes, q.val ≠ 2 → l q = 1 →
    @OddCover E group (h ▸ R) l q

/-- The local prime-order test. -/
theorem prime_sign {p : Nat.Primes} {l : Coeff} (D : PrimeData p l)
    (hl : l ^ p.val = 1) : p.val = 2 ∧ l = -1 := by
  letI : Group D.E := D.group
  have hn : l p ≠ 1 := fun he => (D.tripod he).exclude he
  have hp : p.val = 2 := by
    by_contra he
    apply hn
    exact odd_prime_root he (l p) (congrFun hl p)
  have he : p = two := Subtype.ext hp
  subst p
  have hpm (q : Nat.Primes) : l q = 1 ∨ l q = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [one_pow]
    exact congrFun hl q
  have htwo := (hpm two).resolve_left hn
  refine ⟨rfl, ?_⟩
  funext q
  by_cases hq : q.val = 2
  · have hq' : q = two := Subtype.ext hq
    subst q; exact htwo
  apply (hpm q).resolve_left
  intro heq
  exact (D.odd rfl htwo q hq heq).exclude htwo hq

section Conclusion
variable {P : Type*} [Group P] (χ : P →* Coeff)
    (input : ∀ x : P, ∀ p : Nat.Primes, orderOf x = p.val → Nonempty (PrimeData p (χ x)))
include input

/-- Finite-order assertion of Proposition 2.1, conditional only on the indicated
cohomological and geometric data for elements of prime order. -/
theorem finite_order {g : P} (hg : IsOfFinOrder g) (hne : g ≠ 1) :
    orderOf g = 2 ∧ χ g = -1 := by
  apply of_prime_orders χ _ hg hne
  intro x hx
  obtain ⟨D⟩ := input x ⟨orderOf x, hx⟩ rfl
  apply prime_sign D
  change χ x ^ orderOf x = 1
  rw [← map_pow, pow_orderOf_eq_one, map_one]

theorem finite_subgroup (H : Subgroup P) [Finite H] : Nat.card H ≤ 2 :=
  subgroup_card_le_two χ (fun _ hg hne => (finite_order χ input hg hne).2) H

end Conclusion

end GT.Multiplier
