import GT.Units
import GT.Braids
import GT.Multiplier
import GT.Incidence
import GT.Signs

/-!
# Assembly and the residual hypotheses

The group P is abstract. No instance for profinite GT is asserted in Lean.
The geometric and cohomological inputs and the presentation are described
in the guide.
-/

open CategoryTheory Module
namespace GT
open Braids

/-- Detection and the residue trace formula imply the lower bound on
the number of classes required by Incidence.Level. -/
theorem fixed_cusp_bound {M V : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [FiniteDimensional (ZMod 2) M] [Fintype V] (z : V)
    (S : Submodule (ZMod 2) M) (N : M →ₗ[ZMod 2] M)
    (ev : S →ₗ[ZMod 2] V → ZMod 2) (r : ℕ)
    (trace : r + finrank (ZMod 2) M = 1 + 2 * finrank (ZMod 2) S)
    (anti : ∀ x ∈ S, N x = 0)
    (based : ∀ x, ev x z = 0)
    (detect : ∀ x : S, ev x = 0 → x.val ∈ LinearMap.range N) : r ≤ Fintype.card V := by
  have b := Signs.class_bound z S N ev anti based detect
  omega

/-- The labels of the incidence graph solve the section problem.
Its vertices are the classes of cocycles in the quotient. -/
noncomputable def labelledSection {C T : Type} [Groupoid.{0} C] {X : T → C} {d : Reflection X}
    {a b : T} {Q W E : Type} [Group Q] [AddCommGroup W]
    (p : d.Coordinates a Q W) [Fintype E] [DecidableEq E] [Fintype p.Classes]
    (D : Incidence.Data E p.Classes) (w : X a ⟶ X b)
    (zero : p.wind (d.defect w) = 0)
    (test : ∀ i, D.χ i p.baseClass = D.χ i (p.defectClass w)) :
    SectionData d a b :=
  SectionData.of_labels p w zero D.χ (fun {_ _} h => D.separation h) test

open GT.Multiplier

/-- A coherent pair presents an endomorphism with a tower of loop maps.
The last hypothesis identifies an invertible endomorphism with an element
of the acting group. Bijectivity of all the maps is proved in Units. -/
inductive Presented {G A B : Type} [Group G] (M : Generators G A B) (a : A) (b : B) : Prop where
  | tower
    {P K : ℕ → Type} [∀ n, Group (P n)] [∀ n, Group (K n)] [∀ n, TopologicalSpace (K n)]
    [∀ n, IsTopologicalGroup (K n)] [∀ n, CompactSpace (K n)] [∀ n, T2Space (K n)]
    [∀ n, TotallyDisconnectedSpace (K n)] {μ : Coeff} (hodd : GT.Units.red two μ ≠ 0)
    (f : ∀ n, P n →* P n) (g : ∀ n, K n →ₜ* K n)
    (i : ∀ n, K n →* P (n+1)) (π : ∀ n, P (n+1) →* P n)
    (hi : ∀ n, Function.Injective (i n)) (hπ : ∀ n, Function.Surjective (π n))
    (hex : ∀ n x, π n x = 1 → ∃ k, i n k = x)
    (hf : ∀ n k, f (n+1) (i n k) = i n (g n k))
    (hf' : ∀ n x, π n (f (n+1) x) = f n (π n x))
    (wind : P 0 ≃ Coeff) (hwind : ∀ x, wind (f 0 x) = μ * wind x)
    (sphere : ∀ n, GT.Units.Sphere (g n) μ (n+3))
    (unitAction : (∀ n, Function.Bijective (f n)) →
      ∃ h : G, M.moveA h M.α = a ∧ M.moveB h M.β = b) : Presented M a b

theorem Presented.realize {G A B : Type} [Group G] {M : Generators G A B} {a : A} {b : B}
    (h : Presented M a b) : ∃ t : G, M.moveA t M.α = a ∧ M.moveB t M.β = b := by
  cases h with
  | tower hodd f g i π hi hπ hex hf hcomp wind hwind sphere unitAction =>
    exact unitAction (GT.Units.tower_bijective hodd f g i π hi hπ hex hf hcomp wind hwind sphere).2

/-- Geometric input for an involution. C can be the disjoint union of the
braid groupoids in the three arities. The last assumption is the realization
of a coherent pair of generators. The pentagon and both hexagons for the
constructed paths are derived in Braids.lean. -/
inductive Charts {P : Type} [Group P] (c u : P) : Prop where
  | make {C : Type} [Groupoid.{0} C] {S T : Type}
    {X : T → C} {Y : S → C} {Z : S → Bool → C}
    {s t i j k l m n : S} {x₀ x₁ x₂ x₃ x₄ : T} {d : Reflection X} {e : Exchange Z}
    {a₀ a₁ : T} {W : Type} [AddCommGroup W]
    (M : Generators P (X a₀ ⟶ X a₁) (Y s ⟶ Y t))
    (cα : M.moveA c M.α = M.α) (cβ : M.moveB c M.β = M.mirror M.β)
    (actA : ∀ a, M.moveA u a = d.act a)
    (d₂ : Reflection Y) (actB : ∀ b, M.moveB u b = d₂.act b)
    (revB : ∀ b : Y s ⟶ Y t, d₂.act b = M.mirror b)
    (source : SectionData d a₀ a₁) (pair : SectionData e.twist s t)
    (F : Faces (@d.act a₀ a₁) W)
    {p : Pentagon (X a₀ ⟶ X a₁) (X x₀) (X x₁) (X x₂) (X x₃) (X x₄)}
    (eqv : Equivariant d (@d.act a₀ a₁) p) (rigid : d.Rigid x₀)
    {L : Lift e (@d.act a₀ a₁) s t i j k l m n}
    {H : Hex (X a₀ ⟶ X a₁) (Y s ⟶ Y t) (Y i) (Y j) (Y k) (Y l) (Y m) (Y n)}
    {δ ε : Deletion e Y} (hδ : Projects L H δ) (hε : Projects L H ε)
    (rigidPair : e.twist.Rigid i)
    (swap : ∀ g : Z s false ⟶ Z t false, δ.drop (e.swap g) = d₂.act (ε.drop g))
    (realize : ∀ a b, F.normal a → p.law a → H.law a b → H.law a (M.mirror b) →
      Presented M a b) : Charts c u

theorem Charts.conjugacy {P : Type} [Group P] {c u : P} (D : Charts c u) :
    ∃ h : P, u = h * c * h⁻¹ := by
  cases D with
  | make M cα cβ actA d₂ actB revB source pair F eqv rigid hδ hε rigidPair swap realize =>
    exact conjugate_of_sections M cα cβ actA d₂ actB revB source pair F eqv rigid hδ hε
      rigidPair swap (fun a b ha hp hl hr => (realize a b ha hp hl hr).realize)

/-- Finite-order classification relative to the two explicit families of
inputs. The converse follows from conjugacy and the order of c. -/
theorem classification {P : Type} [Group P] (c : P) (hc : orderOf c = 2)
    (χ : P →* Multiplier.Coeff)
    (localData : ∀ x : P, ∀ p : Nat.Primes, orderOf x = p.val →
      Nonempty (Multiplier.PrimeData p (χ x)))
    (geometry : ∀ u : P, orderOf u = 2 → χ u = -1 → Charts c u)
    (u : P) :
    (IsOfFinOrder u ∧ u ≠ 1) ↔ ∃ h : P, u = h * c * h⁻¹ := by
  constructor
  · rintro ⟨hf, hn⟩
    obtain ⟨ho, hχ⟩ := Multiplier.finite_order χ localData hf hn
    exact (geometry u ho hχ).conjugacy
  · rintro ⟨h, rfl⟩
    have e : SemiconjBy h c (h * c * h⁻¹) := by
      unfold SemiconjBy
      rw [inv_mul_cancel_right]
    have ho : orderOf (h * c * h⁻¹) = 2 := (SemiconjBy.orderOf_eq h e).symm.trans hc
    exact ⟨orderOf_pos_iff.mp (by omega), fun he => by rw [he, orderOf_one] at ho; omega⟩

end GT
