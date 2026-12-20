import GT.Multiplier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.ZMod

/-!
# Peripheral powers and invertibility

We isolate the finite-cover input in the structures below and prove the
odd-exponent argument of Lemma 5.2. Surjectivity via open overgroups and the
Hopf property of topologically finitely generated profinite groups are
proved with their actual topological hypotheses.
-/

namespace GT.Units

open GT.Multiplier
open scoped Padic

local instance primeFact (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

section Hopf

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A finite subset that generates a dense subgroup. -/
def TopFG (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Finset G, Dense ((Subgroup.closure (S : Set G)) : Set G)

/-- Continuous homomorphisms into a finite discrete group are determined
by their values on finitely many topological generators. -/
theorem finite_hom (h : TopFG G) {Q : Type*} [Group Q] [Finite Q]
    [TopologicalSpace Q] [T2Space Q] : Finite (G →ₜ* Q) := by
  obtain ⟨S,hS⟩ := h
  refine Finite.of_injective (fun f : G →ₜ* Q => fun x : S => f x) ?_
  intro f g hfg
  have he : Set.EqOn f.toMonoidHom g.toMonoidHom (S : Set G) :=
    fun x hx => congrFun hfg ⟨x,hx⟩
  have hd : Set.EqOn f g (Subgroup.closure (S : Set G) : Set G) := MonoidHom.eqOn_closure he
  exact ContinuousMonoidHom.ext (fun x =>
    hd.closure (map_continuous f) (map_continuous g) (hS x))

/-- Precomposition by a surjection permutes the finite set of continuous
maps to each finite quotient. -/
lemma factor_finite_quotient (h : TopFG G) {f : G →ₜ* G} (hf : Function.Surjective f)
    {Q : Type*} [Group Q] [Finite Q] [TopologicalSpace Q] [T2Space Q] (π : G →ₜ* Q) :
    ∃ g : G →ₜ* Q, g.comp f = π := by
  letI : Finite (G →ₜ* Q) := finite_hom h
  have hi : Function.Injective (fun g : G →ₜ* Q => g.comp f) := by
    intro g k he
    apply ContinuousMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact DFunLike.congr_fun he x
  exact Finite.surjective_of_injective hi π

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Every surjective continuous endomorphism of a topologically finitely
generated profinite group is injective. -/
theorem hopfian (h : TopFG G) {f : G →ₜ* G} (hf : Function.Surjective f) :
    Function.Injective f := by
  intro x y he
  by_contra hn
  have h1 : (1 : G) ∈ ({x⁻¹ * y} : Set G)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h => hn (inv_mul_eq_one.mp h.symm)
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isClosed_singleton.isOpen_compl h1
  let π : G →ₜ* (G ⧸ N.toSubgroup) :=
    ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.continuous_mk⟩
  obtain ⟨g,hg⟩ := factor_finite_quotient h hf π
  have hq : π x = π y := by rw [← hg]; simp [he]
  have hmem : x⁻¹ * y ∈ N.toSubgroup := QuotientGroup.eq.mp hq
  exact hN hmem rfl

/-- A compact image is the intersection of its open overgroups. -/
theorem onto_of_overgroups [T2Space G] (f : G →ₜ* G)
    (h : ∀ H : Subgroup G, IsOpen (H : Set G) → f.toMonoidHom.range ≤ H → H = ⊤) :
    Function.Surjective f := by
  intro x
  by_contra hx
  have hclosed : IsClosed (Set.range f) := (isCompact_range (map_continuous f)).isClosed
  have hopen : IsOpen {z : G | x * z ∉ Set.range f} :=
    (continuous_const.mul continuous_id).isOpen_preimage _ hclosed.isOpen_compl
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hopen (by simpa using hx)
  let π := QuotientGroup.mk' N.toSubgroup
  have hc : Continuous π := QuotientGroup.continuous_mk
  let H := (f.toMonoidHom.range.map π).comap π
  have hH : IsOpen (H : Set G) := hc.isOpen_preimage (f.toMonoidHom.range.map π : Set (G ⧸ N.toSubgroup)) (isOpen_discrete _)
  have he : H = ⊤ := h H hH (fun y hy => ⟨y,hy,rfl⟩)
  have hxH : x ∈ H := by rw [he]; trivial
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hxH
  have hm : x⁻¹ * f a ∈ N.toSubgroup := QuotientGroup.eq.mp ha.symm
  exact hN hm ⟨a, by simp⟩

end Hopf

section Coefficients

/-- Componentwise reduction of the profinite integers. -/
noncomputable def red (q : Nat.Primes) : Coeff →+* ZMod q.val :=
  PadicInt.toZMod.comp (Pi.evalRingHom (fun q : Nat.Primes => ℤ_[q.val]) q)

theorem isUnit_iff (a : Coeff) : IsUnit a ↔ ∀ q : Nat.Primes, red q a ≠ 0 := by
  rw [Pi.isUnit_iff]
  apply forall_congr'
  intro q
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  rfl

/-- Any ordinary nonnegative integer which is a profinite unit is one. -/
theorem nat_unit {e : ℕ} (he : IsUnit (e : Coeff)) : e = 1 := by
  by_contra hn
  obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd hn
  apply (isUnit_iff _).mp he ⟨p,hp⟩
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact hpe

/-- An additive map from the profinite integers to a prime field is
determined by the value at 1, without a continuity assumption. -/
theorem prime_field_scalar {q : Nat.Primes} (g : Coeff → ZMod q.val)
    (hg : ∀ a b, g (a+b) = g a + g b) (a : Coeff) :
    g a = red q a * g 1 := by
  let r : ℕ := (red q a).val
  have hr : (r : ZMod q.val) = red q a := ZMod.natCast_zmod_val _
  have hd : (q.val : ℤ_[q.val]) ∣ (a - (r : Coeff)) q := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker]
    change red q (a - r) = 0
    rw [map_sub, map_natCast, hr, sub_self]
  obtain ⟨t,ht⟩ := div_at q (a - r) hd
  have he : a = (q.val : Coeff) * t + r := by
    apply sub_eq_iff_eq_add.mp
    exact (show (q.val : Coeff) * t = a - r from funext ht).symm
  let F : Coeff →+ ZMod q.val :=
    { toFun := g, map_zero' := by simpa using hg 0 0, map_add' := hg }
  have hm (n : ℕ) (u : Coeff) : g (↑n * u) = n * g u := by
    simpa only [nsmul_eq_mul] using map_nsmul F n u
  have hr' : g r = r * g 1 := by simpa only [mul_one] using hm r 1
  conv_lhs => rw [he, hg, hm, hr', hr, ZMod.natCast_self, zero_mul, zero_add]

end Coefficients

section Covers
variable {G : Type*} [Group G] [TopologicalSpace G] {m : ℕ}

/-- The geometric input for a connected finite cover of a punctured
sphere. The chosen lifts of the base punctures are specified by the
conjugated peripheral maps w. The period is the ramification index.
The residue assertion is the existence of a character with assigned
values on the peripheral generators whenever these values sum to zero.
It can be extended by zero off the open subgroup H. -/
structure Cover (w : Fin m → Coeff → G) (H : Subgroup G) where
  k : ℕ
  mark : Fin k → Fin m
  lift : Fin m → Fin k
  section_law : ∀ i, mark (lift i) = i
  e : Fin k → ℕ
  degree : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => mark j = i), e j) = H.index
  period : ∀ i t, w i t ∈ H ↔ (e (lift i) : Coeff) ∣ t
  residues : ∀ (q : Nat.Primes) (a : Fin k → ZMod q.val), ∑ j, a j = 0 →
    ∃ φ : G → ZMod q.val, Continuous φ ∧ CharOn (fun x => x ∈ H) φ ∧
      ∀ i, φ (w i (e (lift i))) = a (lift i)

/-- The chosen base meridians generate densely and have product one.
Each maps to a power of its conjugate. No assumption is made that the
conjugated meridians together generate. -/
structure Sphere (f : G →ₜ* G) (μ : Coeff) (m : ℕ) where
  marks : 3 ≤ m
  mer : Fin m → G
  relation : (List.ofFn mer).prod = 1
  generate : Dense (Subgroup.closure (Set.range mer) : Set G)
  w : Fin m → Coeff → G
  add : ∀ i a b, w i (a+b) = w i a * w i b
  image : ∀ i, f (mer i) = w i μ
  covers : ∀ H : Subgroup G, IsOpen (H : Set G) → Cover w H

variable {f : G →ₜ* G} {μ : Coeff} {H : Subgroup G} {w : Fin m → Coeff → G}

lemma Cover.lift_injective (C : Cover w H) : Function.Injective C.lift :=
  Function.LeftInverse.injective C.section_law

/-- With one lift over each mark, an index-one lift makes the entire
cover trivial. -/
lemma Cover.one_sheet (C : Cover w H) (hs : Function.Surjective C.lift)
    (i : Fin m) (hi : w i 1 ∈ H) : H = ⊤ := by
  have he : C.e (C.lift i) = 1 :=
    nat_unit (isUnit_of_dvd_one ((C.period i 1).mp hi))
  have hl : Finset.univ.filter (fun j => C.mark j = i) = {C.lift i} := by
    ext j
    obtain ⟨k,rfl⟩ := hs j
    simp [C.section_law, C.lift_injective.eq_iff]
  apply Subgroup.index_eq_one.mp
  rw [← C.degree i, hl, Finset.sum_singleton, he]

lemma Sphere.topFG (S : Sphere f μ m) : TopFG G := by
  classical
  exact ⟨Finset.univ.image S.mer, by simpa using S.generate⟩

lemma Sphere.range_le (S : Sphere f μ m) (hc : IsClosed (H : Set G))
    (h : ∀ i, S.w i μ ∈ H) : f.toMonoidHom.range ≤ H := by
  rintro _ ⟨x,rfl⟩
  have hsub : Subgroup.closure (Set.range S.mer) ≤ H.comap f.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change f (S.mer i) ∈ H
    rw [S.image]
    exact h i
  have hclosed : IsClosed (H.comap f.toMonoidHom : Set G) :=
    hc.preimage (map_continuous f)
  exact closure_minimal (show (Subgroup.closure (Set.range S.mer) : Set G) ⊆
    (H.comap f.toMonoidHom : Set G) from hsub) hclosed (S.generate x)

/-- A character on an overgroup of the image kills the boundary relation. -/
lemma Sphere.boundary (S : Sphere f μ m) (hr : f.toMonoidHom.range ≤ H)
    {q : Nat.Primes} {φ : G → ZMod q.val} (hφ : CharOn (fun x => x ∈ H) φ) :
    ∑ i, φ (f (S.mer i)) = 0 := by
  have hmem (x : G) : f x ∈ H := hr (show f x ∈ f.toMonoidHom.range from ⟨x,rfl⟩)
  have hz : φ 1 = 0 := by simpa using hφ 1 1 H.one_mem H.one_mem
  have hh (L : List G) : φ (f L.prod) = (L.map (fun x => φ (f x))).sum := by
    induction L with
    | nil => simp [hz]
    | cons x L ih => rw [List.prod_cons, map_mul, hφ _ _ (hmem _) (hmem _), ih]; rfl
  have he := hh (List.ofFn S.mer)
  rw [S.relation, map_one, hz, List.map_ofFn, List.sum_ofFn] at he
  exact he.symm

/-- A nonzero residue at the chosen lift yields a nonzero value on the
image of the base meridian as soon as the exponent is nonzero modulo q. -/
lemma Cover.residue_at (C : Cover w H) (hadd : ∀ i a b, w i (a+b) = w i a * w i b)
    {q : Nat.Primes} {φ : G → ZMod q.val} (hφ : CharOn (fun x => x ∈ H) φ)
    (i : Fin m) (hmem : w i μ ∈ H) (hμ : red q μ ≠ 0) :
    φ (w i μ) = 0 ↔ φ (w i (C.e (C.lift i))) = 0 := by
  let e : Coeff := C.e (C.lift i)
  obtain ⟨t,ht⟩ := (C.period i μ).mp hmem
  have ht' : red q t ≠ 0 := by
    intro hz; apply hμ; rw [ht, map_mul, hz, mul_zero]
  let g : Coeff → ZMod q.val := fun a => φ (w i (e*a))
  have hg (a b : Coeff) : g (a+b) = g a + g b := by
    have hm (r : Coeff) : w i (e*r) ∈ H := (C.period i _).mpr (dvd_mul_right _ _)
    change φ (w i (e*(a+b))) = _
    rw [mul_add, hadd, hφ _ _ (hm _) (hm _)]
  rw [ht]
  change g t = 0 ↔ _
  rw [prime_field_scalar g hg t, mul_eq_zero, or_iff_right ht']
  simp [g,e]

end Covers

section OddExponent
variable {G : Type*} [Group G] [TopologicalSpace G] {m : ℕ}
variable {f : G →ₜ* G} {μ : Coeff} {H : Subgroup G} {w : Fin m → Coeff → G}

/-- A test character supported at one chosen cusp and at any other cusp. -/
lemma Cover.test (C : Cover w H) (q : Nat.Primes) (i : Fin m) (j : Fin C.k) (hj : C.lift i ≠ j) :
    ∃ φ : G → ZMod q.val, Continuous φ ∧ CharOn (fun x => x ∈ H) φ ∧
      φ (w i (C.e (C.lift i))) = 1 ∧
      ∀ k, k ≠ i → C.lift k ≠ j → φ (w k (C.e (C.lift k))) = 0 := by
  let r : Fin C.k → ZMod q.val :=
    fun a => (if C.lift i = a then 1 else 0) - (if j = a then 1 else 0)
  have he : ∑ a, r a = 0 := by simp [r, Finset.sum_sub_distrib]
  obtain ⟨φ,hc,hm,hr⟩ := C.residues q r he
  refine ⟨φ,hc,hm,?_,?_⟩
  · rw [hr]; simp [r, Ne.symm hj]
  intro k hk hk'
  rw [hr]
  simp [r, C.lift_injective.eq_iff, Ne.symm hk, Ne.symm hk']

/-- If the exponent is odd, every puncture of every overgroup of
the image must be among the distinguished lifts. -/
theorem Sphere.no_extra (S : Sphere f μ m) (hodd : red two μ ≠ 0)
    (C : Cover S.w H) (hr : f.toMonoidHom.range ≤ H) : Function.Surjective C.lift := by
  intro j
  by_contra hn
  push_neg at hn
  have hm := S.marks
  let i : Fin m := ⟨0, by omega⟩
  obtain ⟨φ,_,hφ,hi,hk⟩ := C.test two i j (hn i)
  have hmem (t : Fin m) : S.w t μ ∈ H := by
    rw [← S.image]
    exact hr (show f (S.mer t) ∈ f.toMonoidHom.range from ⟨_,rfl⟩)
  have hz := S.boundary (q := two) hr hφ
  simp_rw [S.image] at hz
  rw [Finset.sum_eq_single i] at hz
  · have hzero := (C.residue_at S.add (q := two) hφ i (hmem i) hodd).mp hz
    exact one_ne_zero (hi.symm.trans hzero)
  · intro k _ hki
    exact (C.residue_at S.add (q := two) hφ k (hmem k) hodd).mpr (hk k hki (hn k))
  · simp

/-- On the base, choose a character which has value 1 at the first
meridian and vanishes at the third. The second meridian balances the first. -/
lemma Sphere.coordinate (S : Sphere f μ m) (q : Nat.Primes) :
    ∃ (φ : G → ZMod q.val) (i j : Fin m), Continuous φ ∧
      (∀ a b, φ (a*b) = φ a + φ b) ∧ φ (S.w i 1) = 1 ∧ φ (S.w j 1) = 0 := by
  have hm := S.marks
  let i : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨1, by omega⟩
  let j : Fin m := ⟨2, by omega⟩
  let C := S.covers ⊤ (by simp)
  have he (t : Fin m) : C.e (C.lift t) = 1 :=
    nat_unit (isUnit_of_dvd_one ((C.period t 1).mp (Subgroup.mem_top _)))
  have hik : C.lift i ≠ C.lift k := C.lift_injective.ne (by simp [i,k])
  have hjk : C.lift j ≠ C.lift k := C.lift_injective.ne (by simp [j,k])
  obtain ⟨φ,hc,hφ,hi,hj⟩ := C.test q i (C.lift k) hik
  refine ⟨φ,i,j,hc,fun a b => hφ a b (Subgroup.mem_top _) (Subgroup.mem_top _),?_,?_⟩
  · simpa only [he, Nat.cast_one] using hi
  · simpa only [he, Nat.cast_one] using hj j (by simp [j,i]) hjk

/-- Test the image against the kernel of one coordinate modulo q. The
vanishing of the third peripheral value forces the cover to have degree
one, whereas the first shows that it cannot. -/
theorem Sphere.exponent_unit (S : Sphere f μ m) (hodd : red two μ ≠ 0) : IsUnit μ := by
  apply (isUnit_iff μ).mpr
  intro q hq
  obtain ⟨φ,i,j,hc,hφ,hi,hj⟩ := S.coordinate q
  have hz : φ 1 = 0 := by simpa using hφ 1 1
  let H : Subgroup G := {
    carrier := {x | φ x = 0}
    one_mem' := hz
    mul_mem' := fun {x y} hx hy => by
      change φ x = 0 at hx
      change φ y = 0 at hy
      change φ (x*y) = 0
      rw [hφ, hx, hy, zero_add]
    inv_mem' := fun {x} hx => by
      have h := hφ x x⁻¹
      change φ x = 0 at hx
      rw [hx, zero_add, mul_inv_cancel, hz] at h
      exact h.symm }
  have ho : IsOpen (H : Set G) := hc.isOpen_preimage {0} (isOpen_discrete _)
  have hcl : IsClosed (H : Set G) := (isClosed_singleton (x := (0 : ZMod q.val))).preimage hc
  have hr : f.toMonoidHom.range ≤ H := by
    apply S.range_le hcl
    intro k
    have hg (a b : Coeff) : φ (S.w k (a+b)) = φ (S.w k a) + φ (S.w k b) := by
      rw [S.add,hφ]
    change φ (S.w k μ) = 0
    exact (prime_field_scalar (q := q) (fun u => φ (S.w k u)) hg μ).trans (by rw [hq,zero_mul])
  let C := S.covers H ho
  have ht := C.one_sheet (S.no_extra hodd C hr) j hj
  have hmem : S.w i 1 ∈ H := by rw [ht]; trivial
  exact one_ne_zero (hi.symm.trans hmem)

/-- A unit exponent forces one sheet in every open overgroup. -/
theorem Sphere.open_top (S : Sphere f μ m) (hu : IsUnit μ)
    (ho : IsOpen (H : Set G)) (hr : f.toMonoidHom.range ≤ H) : H = ⊤ := by
  let C := S.covers H ho
  have hm := S.marks
  let i : Fin m := ⟨0, by omega⟩
  apply C.one_sheet (S.no_extra ((isUnit_iff _).mp hu two) C hr) i
  have hmem : S.w i μ ∈ H := by
    rw [← S.image]
    exact hr (show f (S.mer i) ∈ f.toMonoidHom.range from ⟨_,rfl⟩)
  exact (C.period i 1).mpr (isUnit_of_dvd_unit ((C.period i _).mp hmem) hu).dvd

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem Sphere.bijective_of_unit (S : Sphere f μ m) (hu : IsUnit μ) : Function.Bijective f := by
  have hs : Function.Surjective f :=
    onto_of_overgroups f (fun _ ho hr => S.open_top hu ho hr)
  exact ⟨hopfian S.topFG hs,hs⟩

/-- The arithmetic and topological conclusions of the boundary argument. -/
theorem Sphere.odd_bijective (S : Sphere f μ m) (hodd : red two μ ≠ 0) :
    IsUnit μ ∧ Function.Bijective f :=
  ⟨S.exponent_unit hodd, S.bijective_of_unit (S.exponent_unit hodd)⟩

end OddExponent

section Tower

/-- Bijectivity on a kernel and quotient gives bijectivity in the middle.
Only exactness in the middle and surjectivity on the right are needed
from the presentation of the group extension, besides injectivity of i. -/
theorem exact_bijective {K M Q : Type*} [Group K] [Group M] [Group Q]
    (i : K →* M) (π : M →* Q) (g : K →* K) (f : M →* M) (h : Q →* Q)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ x, π x = 1 → ∃ k, i k = x)
    (hf : ∀ k, f (i k) = i (g k)) (hf' : ∀ x, π (f x) = h (π x))
    (hg : Function.Bijective g) (hh : Function.Bijective h) : Function.Bijective f := by
  constructor
  · intro x y he
    have hz : f (x*y⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    have hq : π (x*y⁻¹) = 1 := by
      apply hh.1
      rw [← hf', hz, map_one, map_one]
    obtain ⟨k,hk⟩ := hex _ hq
    have hk' : k = 1 := by
      apply hg.1
      apply hi
      rw [← hf, hk, hz, map_one, map_one]
    rw [hk',map_one] at hk
    exact mul_inv_eq_one.mp hk.symm
  · intro y
    obtain ⟨q,hq⟩ := hh.2 (π y)
    obtain ⟨x,hx⟩ := hπ q
    have he : π (y*(f x)⁻¹) = 1 := by
      rw [map_mul, map_inv, hf', hx, hq, mul_inv_cancel]
    obtain ⟨k,hk⟩ := hex _ he
    obtain ⟨l,hl⟩ := hg.2 k
    exact ⟨i l * x, by rw [map_mul, hf, hl, hk, mul_assoc, inv_mul_cancel, mul_one]⟩

/-- Multiplication by a unit is bijective in winding coordinates. -/
theorem winding_bijective {A : Type*} (e : A ≃ Coeff) (f : A → A)
    {μ : Coeff} (hu : IsUnit μ) (hf : ∀ x, e (f x) = μ * e x) : Function.Bijective f := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  constructor
  · intro x y he
    apply e.injective
    have h := congrArg (fun z => v * e z) he
    simpa only [hf, ← mul_assoc, mul_comm v μ, hv, one_mul] using h
  · intro x
    obtain ⟨y,hy⟩ := e.surjective (v * e x)
    exact ⟨y, e.injective (by rw [hf, hy, ← mul_assoc, hv, one_mul])⟩

/-- The induction for the pure braid tower. Take P n to be the pure
braid group on n+2 strands. The first forgetful fibre K 0 is already
the tripod, so its peripheral test supplies the unit needed at P 0.
The actual construction of this tower and its compatible fibre maps
from an operad endomorphism is geometric input. -/
theorem tower_bijective
    {P K : ℕ → Type*} [∀ n, Group (P n)] [∀ n, Group (K n)] [∀ n, TopologicalSpace (K n)]
    [∀ n, IsTopologicalGroup (K n)] [∀ n, CompactSpace (K n)] [∀ n, T2Space (K n)]
    [∀ n, TotallyDisconnectedSpace (K n)] {μ : Coeff} (hodd : red two μ ≠ 0)
    (f : ∀ n, P n →* P n) (g : ∀ n, K n →ₜ* K n)
    (i : ∀ n, K n →* P (n+1)) (π : ∀ n, P (n+1) →* P n)
    (hi : ∀ n, Function.Injective (i n)) (hπ : ∀ n, Function.Surjective (π n))
    (hex : ∀ n x, π n x = 1 → ∃ k, i n k = x)
    (hf : ∀ n k, f (n+1) (i n k) = i n (g n k))
    (hf' : ∀ n x, π n (f (n+1) x) = f n (π n x))
    (wind : P 0 ≃ Coeff) (hwind : ∀ x, wind (f 0 x) = μ * wind x)
    (sphere : ∀ n, Sphere (g n) μ (n+3)) :
    IsUnit μ ∧ ∀ n, Function.Bijective (f n) := by
  have hu := (sphere 0).exponent_unit hodd
  refine ⟨hu, ?_⟩
  intro n
  induction n with
  | zero => exact winding_bijective wind (f 0) hu hwind
  | succ n ih =>
    exact exact_bijective (i n) (π n) (g n).toMonoidHom (f (n+1)) (f n)
      (hi n) (hπ n) (hex n) (hf n) (hf' n) ((sphere n).bijective_of_unit hu) ih

end Tower

end GT.Units
