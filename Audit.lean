import GT
import Lean.Util.CollectAxioms

/-! Fail if a named theorem depends on any axiom outside the three standard
ones below. This includes proof placeholders and unchecked native evaluation. -/
open Lean Elab Command

elab "audit_theorem " decl:ident : command => do
  let name := decl.getId
  unless (← getEnv).contains name do
    throwError "unknown declaration {name}"
  let axioms ← collectAxioms name
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in axioms do
    unless allowed.contains ax do
      throwError "{name} uses the unexpected axiom {ax}"
  logInfo m!"'{name}' depends on axioms: {axioms}"

audit_theorem GT.classification
audit_theorem GT.Multiplier.finite_subgroup
audit_theorem GT.Multiplier.prime_sign
audit_theorem GT.Signs.handle_trace
audit_theorem GT.Signs.fixed_killed
audit_theorem GT.Signs.saturated
audit_theorem GT.Signs.class_bound
audit_theorem GT.fixed_cusp_bound
audit_theorem GT.Incidence.Data.degree_eq_two
audit_theorem GT.Incidence.Level.record_bijective
audit_theorem GT.Incidence.Covers.fixed_trivial
audit_theorem GT.Incidence.Peripheral.exhaust
audit_theorem GT.labelledSection
audit_theorem GT.Braids.Exchange.twist
audit_theorem GT.Braids.two_hexagons
audit_theorem GT.Braids.pentagon
audit_theorem GT.Braids.conjugate_of_sections
audit_theorem GT.Units.Sphere.odd_bijective
audit_theorem GT.Units.hopfian
audit_theorem GT.Units.tower_bijective
audit_theorem GT.Presented.realize
audit_theorem GT.Charts.conjugacy

audit_theorem GT.Signs.evaluation_exact
audit_theorem GT.Signs.evaluation_equiv

audit_theorem GT.RealPlaces.conjugators
audit_theorem GT.RealPlaces.normalized_bijective
audit_theorem GT.RealPlaces.normalized_homeomorph
audit_theorem GT.RealPlaces.arithmetic_iff
audit_theorem GT.RealPlaces.fixed_coset_iff
audit_theorem GT.RealPlaces.unique_fixed_coset
audit_theorem GT.RealPlaces.point_surjective
audit_theorem GT.RealPlaces.point_constant_iff

#check GT.classification
audit_theorem GT.FiniteOrder.mem_positive_iff
audit_theorem GT.FiniteOrder.closed_positive
audit_theorem GT.FiniteOrder.normalize
audit_theorem GT.FiniteOrder.theoremA

#check GT.FiniteOrder.theoremA

audit_theorem GT.Place.Opposite.symm
audit_theorem GT.Place.square_mul
audit_theorem GT.Place.triple
audit_theorem GT.Place.dichotomy
audit_theorem GT.Place.recovered
audit_theorem GT.Place.proper
audit_theorem GT.Place.stable

audit_theorem GT.LocalDegree.Near.pow
audit_theorem GT.LocalDegree.Leading.cube
audit_theorem GT.LocalDegree.Leading.returns
audit_theorem GT.LocalDegree.Leading.three_dvd
audit_theorem GT.LocalDegree.return_iff
audit_theorem GT.LocalDegree.unmarked_degree

audit_theorem GT.MatrixCount.union_bound
audit_theorem GT.MatrixCount.fiber_card
audit_theorem GT.MatrixCount.hit_bound
audit_theorem GT.MatrixCount.block_bound
audit_theorem GT.MatrixCount.product_bound
audit_theorem GT.MatrixCount.Test.bound
audit_theorem GT.MatrixCount.tests_bound
audit_theorem GT.MatrixCount.conditioned_bound
audit_theorem GT.MatrixCount.exists_avoiding
audit_theorem GT.MatrixCount.short_word_bound

audit_theorem GT.Binary.norm_root
audit_theorem GT.Binary.one_bit
audit_theorem GT.Binary.phase_bound
audit_theorem GT.Binary.walsh_mul
audit_theorem GT.Binary.walsh_sign
audit_theorem GT.Binary.Bounded.on_slice
audit_theorem GT.Binary.Bounded.vertex_mul
audit_theorem GT.Binary.Bounded.vertices
audit_theorem GT.Binary.affine_bound
audit_theorem GT.Binary.walsh_bound
audit_theorem GT.Binary.slice_size
audit_theorem GT.Binary.corrected_average

#check GT.Place.dichotomy
#check GT.LocalDegree.unmarked_degree
#check GT.MatrixCount.conditioned_bound
#check GT.Binary.corrected_average
