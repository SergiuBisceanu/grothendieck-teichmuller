import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Group

/-!
# Normalized conjugators and the fixed point of an involution

The two conjugacy assumptions concern different groups. For the arithmetic
subgroup the assumption is Artin–Schreier. For the ambient group it is the
conjugacy assertion of Theorem A. The centralizer is supplied explicitly.
The subgroup K plays the role of the multiplier-one subgroup modulo four.
-/

namespace GT.RealPlaces

abbrev Involutions (P : Type*) [Group P] := {d : P // d ^ 2 = 1 ∧ d ≠ 1}

variable {P : Type*} [Group P] (c : Involutions P)

/-- The involution attached to a conjugator. -/
def conjugate (u : P) : Involutions P :=
  ⟨u * c.val * u⁻¹, by
    constructor
    · calc
        _ = u * c.val ^ 2 * u⁻¹ := by rw [pow_two, pow_two]; group
        _ = 1 := by rw [c.property.1, mul_one, mul_inv_cancel]
    · intro he
      apply c.property.2
      calc
        c.val = u⁻¹ * (u * c.val * u⁻¹) * u := by group
        _ = 1 := by rw [he, mul_one, inv_mul_cancel]⟩

variable (central : ∀ x : P, x * c.val = c.val * x → x = 1 ∨ x = c.val)
  (ambient : ∀ d : Involutions P, ∃ u : P, d.val = u * c.val * u⁻¹)

include central in
theorem conjugators {u v : P} (h : conjugate c u = conjugate c v) :
    u = v ∨ u = v * c.val := by
  have he : u * c.val * u⁻¹ = v * c.val * v⁻¹ := congrArg Subtype.val h
  have comm : (v⁻¹ * u) * c.val = c.val * (v⁻¹ * u) := by
    calc
      _ = v⁻¹ * (u * c.val * u⁻¹) * u := by group
      _ = _ := by rw [he]; group
  rcases central _ comm with h1 | hc
  · exact Or.inl (inv_mul_eq_one.mp h1).symm
  · exact Or.inr (inv_mul_eq_iff_eq_mul.mp hc)

section Normalization

variable (K : Subgroup P) (outside : c.val ∉ K) (cover : ∀ u : P, u ∈ K ∨ u * c.val ∈ K)

include central ambient outside cover in
/-- Each involution admits exactly one conjugator in K. -/
theorem normalized_bijective :
    Function.Bijective (fun u : K => conjugate c u.val) := by
  constructor
  · intro u v he
    rcases conjugators c central he with h | h
    · exact Subtype.ext h
    · have hmem : v.val * c.val ∈ K := h ▸ u.property
      exact False.elim (outside ((K.mul_mem_cancel_left v.property).mp hmem))
  · intro d
    obtain ⟨u, hu⟩ := ambient d
    rcases cover u with h | h
    · exact ⟨⟨u, h⟩, Subtype.ext hu.symm⟩
    · refine ⟨⟨u * c.val, h⟩, Subtype.ext ?_⟩
      change u * c.val * c.val * (u * c.val)⁻¹ = d.val
      rw [hu]
      group

include central ambient outside cover in
/-- The bijection is a homeomorphism for compact K in a Hausdorff group. -/
theorem normalized_homeomorph [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CompactSpace K] :
    IsHomeomorph (fun u : K => conjugate c u.val) := by
  refine isHomeomorph_iff_continuous_bijective.mpr
    ⟨?_, normalized_bijective c central ambient K outside cover⟩
  exact ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv).subtype_mk _

end Normalization

section Arithmetic

variable (G : Subgroup P) (arithmetic : c.val ∈ G)
  (inside : ∀ d : Involutions P, d.val ∈ G → ∃ g : G, d.val = g.val * c.val * g.val⁻¹)

include central arithmetic inside in
/-- Arithmetic involutions are precisely the conjugates with arithmetic conjugator. -/
theorem arithmetic_iff (u : P) : (conjugate c u).val ∈ G ↔ u ∈ G := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := inside _ h
    have e : conjugate c u = conjugate c g.val := Subtype.ext hg
    rcases conjugators c central e with rfl | rfl
    · exact g.property
    · exact G.mul_mem g.property arithmetic
  · intro h
    exact G.mul_mem (G.mul_mem h arithmetic) (G.inv_mem h)

include central arithmetic inside in
/-- The action uses the actual space of left cosets. No normality is assumed. -/
theorem fixed_coset_iff (u : P) (q : P ⧸ G) :
    (conjugate c u).val • q = q ↔ q = QuotientGroup.mk u := by
  induction q using QuotientGroup.induction_on with
  | _ x =>
    change QuotientGroup.mk (u * c.val * u⁻¹ * x) = (QuotientGroup.mk x : P ⧸ G) ↔ _
    rw [eq_comm, QuotientGroup.eq, QuotientGroup.eq]
    have he : x⁻¹ * (u * c.val * u⁻¹ * x) = (conjugate c (x⁻¹ * u)).val := by
      change _ = (x⁻¹ * u) * c.val * (x⁻¹ * u)⁻¹
      group
    rw [he, arithmetic_iff c central G arithmetic inside]

include central ambient arithmetic inside in
theorem unique_fixed_coset (d : Involutions P) : ∃! q : P ⧸ G, d.val • q = q := by
  obtain ⟨u, hu⟩ := ambient d
  have he : d = conjugate c u := Subtype.ext hu
  rw [he]
  refine ⟨QuotientGroup.mk u, ?_, ?_⟩
  · exact (fixed_coset_iff c central G arithmetic inside u _).mpr rfl
  · exact fun q h => (fixed_coset_iff c central G arithmetic inside u q).mp h

variable (point : Involutions P → P ⧸ G) (fixed : ∀ d, d.val • point d = point d)

include central arithmetic inside fixed in
/-- Surjectivity already follows using the conjugates of c alone. -/
theorem point_surjective : Function.Surjective point := by
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨conjugate c u, (fixed_coset_iff c central G arithmetic inside u _).mp (fixed _)⟩

include central arithmetic inside fixed in
/-- Arithmeticity says exactly that the fixed-point map is constant. -/
theorem point_constant_iff : (∀ d e, point d = point e) ↔ G = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x _
    have hs := point_surjective c central G arithmetic inside point fixed
    obtain ⟨d, hd⟩ := hs (QuotientGroup.mk (1 : P))
    obtain ⟨e, he⟩ := hs (QuotientGroup.mk x)
    have hq : (QuotientGroup.mk (1 : P) : P ⧸ G) = QuotientGroup.mk x :=
      hd.symm.trans ((h d e).trans he)
    simpa using QuotientGroup.eq.mp hq
  · intro h d e
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (point d)
    obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective (point e)
    rw [← hu, ← hv, QuotientGroup.eq, h]
    exact Subgroup.mem_top _

end Arithmetic
end GT.RealPlaces
