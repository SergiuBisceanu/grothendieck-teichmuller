import Mathlib.CategoryTheory.Groupoid
import Mathlib.Algebra.Group.Basic

/-!
# An exchanged pair and the hexagons

This file uses a groupoid and families of objects, with composition in traversal order.
The data supplied by geometry are visible as hypotheses. In particular we do not
construct the profinite braid groups or invoke a coherence theorem by an axiom.

 * The pointwise involution is recovered from the action exchanging two labels.
 * The fixed-path argument passes through a quotient of the loop group with a
   complementary winding coordinate.
 * The path comparisons use actual groupoid composition, inverse and six vertices
   of the block crossing. The two deletion maps give separate hexagons.
-/

open CategoryTheory

noncomputable section

namespace GT.Braids

universe u v w
variable {C : Type u} [Groupoid.{v} C] {S : Type w}

/-- An involution on paths fixing the objects indexed by S. -/
structure Reflection (X : S → C) where
  act : {i j : S} → (X i ⟶ X j) → (X i ⟶ X j)
  comp : ∀ {i j k : S} (f : X i ⟶ X j) (g : X j ⟶ X k),
    act (f ≫ g) = act f ≫ act g
  square : ∀ {i j : S} (f : X i ⟶ X j), act (act f) = f

namespace Reflection

variable {X : S → C} (d : Reflection X) {i j : S}

theorem ident (i : S) : d.act (𝟙 (X i)) = 𝟙 (X i) := by
  apply (cancel_epi (d.act (𝟙 (X i)))).mp
  rw [← d.comp, Category.id_comp, Category.comp_id]

theorem reverse (w : X i ⟶ X j) : d.act (inv w) = inv (d.act w) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← d.comp, IsIso.hom_inv_id, d.ident]

/-- Fixed loops at the source suffice for uniqueness of a fixed path. -/
def Rigid (i : S) : Prop := ∀ f : X i ⟶ X i, d.act f = f → f = 𝟙 (X i)

theorem unique (rigid : d.Rigid i) {f g : X i ⟶ X j}
    (hf : d.act f = f) (hg : d.act g = g) : f = g := by
  have h := rigid (f ≫ inv g) (by rw [d.comp, d.reverse, hf, hg])
  rw [IsIso.comp_inv_eq, Category.id_comp] at h
  exact h

/-- In traversal order the discrepancy goes along the reflected path and back
along the original path. It is a loop at the source. -/
def defect (w : X i ⟶ X j) : X i ⟶ X i := d.act w ≫ inv w

theorem cocycle (w : X i ⟶ X j) :
    d.defect w ≫ d.act (d.defect w) = 𝟙 (X i) := by
  unfold defect
  rw [d.comp, d.reverse, d.square, Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id]

theorem correction (w : X i ⟶ X j) (l : X i ⟶ X i) :
    d.act (l ≫ w) = l ≫ w ↔ d.defect w = inv (d.act l) ≫ l := by
  unfold defect
  rw [d.comp, IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]

/-- A quotient of a vertex group with an independent winding coordinate.
For three strands these are projection modulo full twist and a pairwise winding.
Q uses traversal as multiplication. -/
structure Coordinates (i : S) (Q W : Type*) [Group Q] [AddCommGroup W] where
  q : (X i ⟶ X i) → Q
  wind : (X i ⟶ X i) → W
  q_id : q (𝟙 (X i)) = 1
  q_mul : ∀ f g, q (f ≫ g) = q f * q g
  wind_id : wind (𝟙 (X i)) = 0
  wind_mul : ∀ f g, wind (f ≫ g) = wind f + wind g
  reflectQ : Q → Q
  equiv : ∀ f, q (d.act f) = reflectQ (q f)
  sign : ∀ f, wind (d.act f) = -wind f
  separate : ∀ f g, q f = q g → wind f = wind g → f = g
  normalize : ∀ z, ∃ l, q l = z ∧ wind l = 0

variable {Q W : Type*} [Group Q] [AddCommGroup W]

theorem rigid_of_quotient (p : d.Coordinates i Q W)
    (fixQ : ∀ z, p.reflectQ z = z → z = 1)
    (torsionFree : ∀ u : W, -u = u → u = 0) : d.Rigid i := by
  intro f hf
  apply p.separate
  · rw [p.q_id]
    exact fixQ _ (by rw [← p.equiv, hf])
  · rw [p.wind_id]
    exact torsionFree _ (by rw [← p.sign, hf])

/-- The input about the sections is only required for a specified class of
cocycles, e.g. those with trivial mod-two coordinates for the reassociation.
For the exchanged pair the predicate can be True. -/
theorem fixed_of_sections (p : d.Coordinates i Q W)
    (w : X i ⟶ X j) (zero : p.wind (d.defect w) = 0)
    (admissible : Q → Prop) (hw : admissible (p.q (d.defect w)))
    (sections : ∀ z, z * p.reflectQ z = 1 → admissible z →
        ∃ t, z = (p.reflectQ t)⁻¹ * t) :
    ∃ f : X i ⟶ X j, d.act f = f := by
  have hz : p.q (d.defect w) * p.reflectQ (p.q (d.defect w)) = 1 := by
    rw [← p.equiv, ← p.q_mul, d.cocycle, p.q_id]
  obtain ⟨t, ht⟩ := sections _ hz hw
  obtain ⟨l, hq, hl⟩ := p.normalize t
  refine ⟨l ≫ w, (d.correction w l).mpr (p.separate _ _ ?_ ?_)⟩
  · have hinv : p.q (inv (d.act l)) = (p.q (d.act l))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← p.q_mul, IsIso.inv_hom_id, p.q_id]
    rw [p.q_mul, hinv, p.equiv, hq, ht]
  · have hwind := p.wind_mul (inv (d.act l)) (d.act l)
    rw [IsIso.inv_hom_id, p.wind_id, p.sign, hl, neg_zero, add_zero] at hwind
    rw [zero, p.wind_mul, hl, add_zero, ← hwind]

end Reflection

/-- Objects with one designated two-letter block. The Boolean records its order.
The map swap is the composite of the label exchange and the original involution.
The second and third constraints are required only on the indicated arrows. -/
structure Exchange (Z : S → Bool → C) where
  swap : {x y : S} → {i j : Bool} →
    (Z x i ⟶ Z y j) → (Z x (!i) ⟶ Z y (!j))
  comp : ∀ {x y z : S} {i j k : Bool} (f : Z x i ⟶ Z y j) (g : Z y j ⟶ Z z k),
    swap (f ≫ g) = swap f ≫ swap g
  square : ∀ {x y : S} (f : Z x false ⟶ Z y false), swap (swap f) = f
  cross : ∀ x, Z x false ⟶ Z x true
  flip : ∀ x, swap (cross x) = inv (cross x)
  flipBack : ∀ x, swap (inv (cross x)) = cross x

namespace Exchange

variable {Z : S → Bool → C} (e : Exchange Z)

/-- Conjugating by the internal crossing, as opposed to merely swapping labels. -/
def twist : Reflection (fun x => Z x false) where
  act {x y} f := e.cross x ≫ e.swap f ≫ inv (e.cross y)
  comp := by
    intro x y z f g
    simp only [e.comp, Category.assoc, IsIso.inv_hom_id_assoc]
  square := by
    intro x y f
    simp only [e.comp, e.flip, e.flipBack, e.square, Category.assoc,
      IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id]

end Exchange

/-! ## The lifted hexagon -/

variable {Z : S → Bool → C} {e : Exchange Z}
variable {A : Type*} {r : A → A} {s t x y : S}

/-- Put a two-letter block in one slot of a reassociation. The two maps
correspond to the two orders of the block. The slide is operadic interchange. -/
structure Cable (e : Exchange Z) (r : A → A) (x y : S) where
  pos : A → (Z x false ⟶ Z y false)
  neg : A → (Z x true ⟶ Z y true)
  natural : ∀ a, e.swap (pos a) = neg (r a)
  slide : ∀ a, e.cross x ≫ neg a = pos a ≫ e.cross y

theorem Cable.fixed (c : Cable e r x y) {a : A} (ha : r a = a) :
    e.twist.act (c.pos a) = c.pos a := by
  change e.cross x ≫ e.swap (c.pos a) ≫ inv (e.cross y) = _
  rw [c.natural, ha, ← Category.assoc, c.slide, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]

/-- Insert an exterior strand, or substitute a block for the outside strand.
The two whiskering laws are the two instances of functoriality used below. -/
structure Exterior (e : Exchange Z) (s t x y : S) where
  put : {i j : Bool} → (Z s i ⟶ Z t j) → (Z x i ⟶ Z y j)
  natural : ∀ f : Z s false ⟶ Z t false, e.swap (put f) = put (e.swap f)
  before : ∀ f : Z s true ⟶ Z t false, put (e.cross s ≫ f) = e.cross x ≫ put f
  after : ∀ f : Z s true ⟶ Z t true, put (f ≫ inv (e.cross t)) = put f ≫ inv (e.cross y)

theorem Exterior.fixed (c : Exterior e s t x y) {g : Z s false ⟶ Z t false}
    (hg : e.twist.act g = g) : e.twist.act (c.put g) = c.put g := by
  change e.cross s ≫ e.swap g ≫ inv (e.cross t) = g at hg
  change e.cross x ≫ e.swap (c.put g) ≫ inv (e.cross y) = _
  rw [c.natural, ← c.after, ← c.before, hg]

/-- A hexagon for moving a letter from the far left to the far right.
Objects in traversal order are X(AB), (XA)B, (AX)B, A(XB), A(BX), (AB)X.
The three reassociation edges all take the same orientation as the generator. -/
structure Hex (A B : Type*) (x₀ x₁ x₂ x₃ x₄ x₅ : C) where
  left : A → (x₁ ⟶ x₀)
  first : B → (x₁ ⟶ x₂)
  middle : A → (x₂ ⟶ x₃)
  second : B → (x₃ ⟶ x₄)
  right : A → (x₅ ⟶ x₄)
  block : B → (x₀ ⟶ x₅)

def Hex.law {B : Type*} {x₀ x₁ x₂ x₃ x₄ x₅ : C}
    (h : Hex A B x₀ x₁ x₂ x₃ x₄ x₅) (a : A) (b : B) : Prop :=
  h.block b =
    inv (h.left a) ≫ h.first b ≫ h.middle a ≫ h.second b ≫ inv (h.right a)

structure Lift (e : Exchange Z) (r : A → A) (s t i j k l m n : S) where
  left : Cable e r j i
  first : Exterior e s t j k
  middle : Cable e r k l
  second : Exterior e s t l m
  right : Cable e r n m
  block : Exterior e s t i n

variable {i j k l m n : S}

def Lift.top (L : Lift e r s t i j k l m n) :
    Hex A (Z s false ⟶ Z t false) (Z i false) (Z j false) (Z k false)
      (Z l false) (Z m false) (Z n false) where
  left := L.left.pos
  first := L.first.put
  middle := L.middle.pos
  second := L.second.put
  right := L.right.pos
  block := L.block.put

/-- The block crossing and the composite of five edges are equal *before*
either strand of the pair is forgotten. -/
theorem Lift.agree (L : Lift e r s t i j k l m n) (rigid : e.twist.Rigid i)
    {a : A} {g : Z s false ⟶ Z t false} (ha : r a = a) (hg : e.twist.act g = g) :
    L.top.law a g := by
  apply e.twist.unique rigid (L.block.fixed hg)
  change e.twist.act (inv (L.left.pos a) ≫ L.first.put g ≫ L.middle.pos a ≫
    L.second.put g ≫ inv (L.right.pos a)) = _
  rw [e.twist.comp, e.twist.comp, e.twist.comp, e.twist.comp,
    e.twist.reverse, e.twist.reverse, L.left.fixed ha, L.first.fixed hg,
    L.middle.fixed ha, L.second.fixed hg, L.right.fixed ha]
  rfl

/-- After deletion identify the remaining member of the pair with X, regardless
of the original order of the pair. -/
structure Deletion (e : Exchange Z) (Y : S → C) where
  drop : {x y : S} → {p q : Bool} → (Z x p ⟶ Z y q) → (Y x ⟶ Y y)
  comp : ∀ {x y z : S} {p q w : Bool} (f : Z x p ⟶ Z y q) (g : Z y q ⟶ Z z w),
    drop (f ≫ g) = drop f ≫ drop g
  reverse : ∀ {x y : S} {p q : Bool} (f : Z x p ⟶ Z y q), drop (inv f) = inv (drop f)
  erase : ∀ x, drop (e.cross x) = 𝟙 (Y x)

variable {Y : S → C}

theorem Deletion.crossing (p q : Deletion e Y) (d : Reflection Y)
    {g : Z s false ⟶ Z t false} (hg : e.twist.act g = g)
    (swap : p.drop (e.swap g) = d.act (q.drop g)) :
    p.drop g = d.act (q.drop g) := by
  change e.cross s ≫ e.swap g ≫ inv (e.cross t) = g at hg
  calc
    p.drop g = p.drop (e.cross s ≫ e.swap g ≫ inv (e.cross t)) := by rw [hg]
    _ = _ := by
      rw [p.comp, p.comp, p.reverse, p.erase, p.erase, Category.id_comp,
        IsIso.inv_id, Category.comp_id, swap]

/-- Only compatibility of single edges with deletion is needed. -/
structure Projects (L : Lift e r s t i j k l m n)
    (H : Hex A (Y s ⟶ Y t) (Y i) (Y j) (Y k) (Y l) (Y m) (Y n))
    (p : Deletion e Y) : Prop where
  left : ∀ a, p.drop (L.left.pos a) = H.left a
  first : ∀ g : Z s false ⟶ Z t false, p.drop (L.first.put g) = H.first (p.drop g)
  middle : ∀ a, p.drop (L.middle.pos a) = H.middle a
  second : ∀ g : Z s false ⟶ Z t false, p.drop (L.second.put g) = H.second (p.drop g)
  right : ∀ a, p.drop (L.right.pos a) = H.right a
  block : ∀ g : Z s false ⟶ Z t false, p.drop (L.block.put g) = H.block (p.drop g)

variable {L : Lift e r s t i j k l m n}
variable {H : Hex A (Y s ⟶ Y t) (Y i) (Y j) (Y k) (Y l) (Y m) (Y n)}

theorem Projects.down {p : Deletion e Y} (h : Projects L H p)
    {a : A} {g : Z s false ⟶ Z t false} (up : L.top.law a g) :
    H.law a (p.drop g) := by
  have E := congrArg (fun f : Z i false ⟶ Z n false => p.drop f) up
  dsimp only [Lift.top] at E
  rw [h.block, p.comp, p.comp, p.comp, p.comp, p.reverse, p.reverse,
    h.left, h.first, h.middle, h.second, h.right] at E
  exact E

theorem two_hexagons (d : Reflection Y) {p q : Deletion e Y}
    (hp : Projects L H p) (hq : Projects L H q) (rigid : e.twist.Rigid i)
    {a : A} {g : Z s false ⟶ Z t false} (ha : r a = a) (hg : e.twist.act g = g)
    (swap : p.drop (e.swap g) = d.act (q.drop g)) :
    H.law a (q.drop g) ∧ H.law a (d.act (q.drop g)) := by
  have up := L.agree rigid ha hg
  exact ⟨hq.down up, (p.crossing q d hg swap) ▸ hp.down up⟩

/-! ## The pentagon and identification of the conjugator -/

/-- The vertices are (((AB)C)D), ((A(BC))D), (A((BC)D)), (A(B(CD))) and ((AB)(CD)).
The first three steps go around one side and the remaining two around the other. -/
structure Pentagon (A : Type*) (x₀ x₁ x₂ x₃ x₄ : C) where
  insideLeft : A → (x₀ ⟶ x₁)
  middle : A → (x₁ ⟶ x₂)
  insideRight : A → (x₂ ⟶ x₃)
  split : A → (x₀ ⟶ x₄)
  join : A → (x₄ ⟶ x₃)

def Pentagon.law {x₀ x₁ x₂ x₃ x₄ : C} (p : Pentagon A x₀ x₁ x₂ x₃ x₄) (a : A) : Prop :=
  p.insideLeft a ≫ p.middle a ≫ p.insideRight a = p.split a ≫ p.join a

variable {T : Type*} {X : T → C} {x₀ x₁ x₂ x₃ x₄ : T} {d : Reflection X}

structure Equivariant (d : Reflection X) (r : A → A)
    (p : Pentagon A (X x₀) (X x₁) (X x₂) (X x₃) (X x₄)) : Prop where
  left : ∀ a, d.act (p.insideLeft a) = p.insideLeft (r a)
  middle : ∀ a, d.act (p.middle a) = p.middle (r a)
  right : ∀ a, d.act (p.insideRight a) = p.insideRight (r a)
  split : ∀ a, d.act (p.split a) = p.split (r a)
  join : ∀ a, d.act (p.join a) = p.join (r a)

theorem pentagon {p : Pentagon A (X x₀) (X x₁) (X x₂) (X x₃) (X x₄)}
    (eqv : Equivariant d r p) (rigid : d.Rigid x₀) {a : A} (ha : r a = a) :
    p.law a := by
  apply d.unique rigid
  · rw [d.comp, d.comp, eqv.left, eqv.middle, eqv.right, ha]
  · rw [d.comp, eqv.split, eqv.join, ha]

/-- Exactly the data required to lift a fixed path through the full twist
quotient. The class relation is supplied on Q alone. -/
structure SectionData (d : Reflection X) (i j : T) where
  Q : Type
  W : Type
  [groupQ : Group Q]
  [groupW : AddCommGroup W]
  p : d.Coordinates i Q W
  w : X i ⟶ X j
  zero : p.wind (d.defect w) = 0
  admissible : Q → Prop
  test : admissible (p.q (d.defect w))
  sections : ∀ z, z * p.reflectQ z = 1 → admissible z → ∃ z', z = (p.reflectQ z')⁻¹ * z'

theorem SectionData.fixed {i j : T} (D : SectionData d i j) :
    ∃ a : X i ⟶ X j, d.act a = a := by
  letI := D.groupQ
  letI := D.groupW
  exact d.fixed_of_sections D.p D.w D.zero D.admissible D.test D.sections

/-- Two-strand winding numbers of the three faces of a reassociation. -/
structure Faces (r : A → A) (W : Type*) [AddCommGroup W] where
  wind : Fin 3 → A → W
  sign : ∀ i a, wind i (r a) = -wind i a
  torsionFree : ∀ w : W, -w = w → w = 0

def Faces.normal {W : Type*} [AddCommGroup W] (F : Faces r W) (a : A) : Prop :=
  ∀ i, F.wind i a = 0

theorem Faces.normal_fixed {W : Type*} [AddCommGroup W] (F : Faces r W)
    {a : A} (ha : r a = a) : F.normal a := by
  intro i
  exact F.torsionFree _ (by rw [← F.sign, ha])

/-- The properties of the action on the two generators needed for the
last comparison. In PaB the mirror operation is inverse followed by relabelling.
No freeness of the action on either individual generator is assumed. -/
structure Generators (P A B : Type*) [Group P] where
  α : A
  β : B
  moveA : P → A → A
  moveB : P → B → B
  mirror : B → B
  mulA : ∀ g h a, moveA (g * h) a = moveA g (moveA h a)
  mulB : ∀ g h b, moveB (g * h) b = moveB g (moveB h b)
  natural : ∀ g b, moveB g (mirror b) = mirror (moveB g b)
  separate : ∀ g h, moveA g α = moveA h α → moveB g β = moveB h β → g = h

variable {P B : Type*} [Group P] {c u : P}

theorem Generators.conjugate (M : Generators P A B)
    (cα : M.moveA c M.α = M.α) (cβ : M.moveB c M.β = M.mirror M.β)
    {h : P} (fixA : M.moveA u (M.moveA h M.α) = M.moveA h M.α)
    (revB : M.moveB u (M.moveB h M.β) = M.mirror (M.moveB h M.β)) :
    u = h * c * h⁻¹ := by
  have E : u * h = h * c := by
    apply M.separate
    · rw [M.mulA, M.mulA, cα, fixA]
    · rw [M.mulB, M.mulB, cβ, M.natural, revB]
  rw [← E, mul_inv_cancel_right]

/-- The full formal implication. It requires the presentation and invertibility
theorem in the form of 'realize'. The other geometric hypotheses are the
loop and section results in arities three and four, equivariance of the basic
edges, and the behavior of the two-strand generator. -/
theorem conjugate_of_sections {a₀ a₁ : T} {W : Type*} [AddCommGroup W]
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
      ∃ h : P, M.moveA h M.α = a ∧ M.moveB h M.β = b) :
    ∃ h : P, u = h * c * h⁻¹ := by
  obtain ⟨a, ha⟩ := source.fixed
  obtain ⟨g, hg⟩ := pair.fixed
  have pent := pentagon eqv rigid ha
  obtain ⟨hpos, hneg⟩ := two_hexagons d₂ hδ hε rigidPair ha hg (swap g)
  rw [revB] at hneg
  obtain ⟨h, hα, hβ⟩ := realize a (ε.drop g) (F.normal_fixed ha) pent hpos hneg
  refine ⟨h, M.conjugate cα cβ ?_ ?_⟩
  · rw [hα, actA, ha]
  · rw [hβ, actB, revB]

/-! ## From section classes and the forgetful fiber to the input of the theorem -/

namespace Reflection

/-- The passage from arity three to four. It uses exactness only for loops in
the kernel, and never requires a functorial splitting of the forgetful map. -/
theorem rigid_of_fiber {i : T} {j : S} {K : Type*} [One K]
    (low : Reflection Y) (base : low.Rigid j)
    (forget : (X i ⟶ X i) → (Y j ⟶ Y j))
    (equiv : ∀ f, forget (d.act f) = low.act (forget f))
    (put : K → (X i ⟶ X i)) (inj : Function.Injective put) (unit : put 1 = 𝟙 (X i))
    (exactAt : ∀ f, forget f = 𝟙 (Y j) → ∃ k, put k = f)
    (σ : K → K) (natural : ∀ k, put (σ k) = d.act (put k))
    (noFixed : ∀ k, σ k = k → k = 1) : d.Rigid i := by
  intro f hf
  have zero := base (forget f) (by rw [← equiv, hf])
  obtain ⟨k, hk⟩ := exactAt f zero
  have hk' := noFixed k (inj (by rw [natural, hk, hf]))
  rw [← hk, hk', unit]

namespace Coordinates

variable {Q W : Type} [Group Q] [AddCommGroup W] {a b : T}
variable (p : d.Coordinates a Q W)

theorem one : p.reflectQ 1 = 1 := by
  rw [← p.q_id, ← p.equiv, d.ident]

theorem mul (u v : Q) : p.reflectQ (u * v) = p.reflectQ u * p.reflectQ v := by
  obtain ⟨f, rfl, _⟩ := p.normalize u
  obtain ⟨g, rfl, _⟩ := p.normalize v
  rw [← p.q_mul, ← p.equiv, d.comp, p.q_mul, p.equiv, p.equiv]

theorem inverse (u : Q) : p.reflectQ u⁻¹ = (p.reflectQ u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← p.mul, inv_mul_cancel, p.one]

theorem involutive (u : Q) : p.reflectQ (p.reflectQ u) = u := by
  obtain ⟨f, rfl, _⟩ := p.normalize u
  rw [← p.equiv, ← p.equiv, d.square]

/-- The cocycles giving splittings of the quotient-by-center extension. -/
abbrev Cocycle := {z : Q // z * p.reflectQ z = 1}

/-- Changing the lift by an element of the quotient loop group.
Multiplication on Q follows the same traversal order as composition. -/
def relation : Setoid p.Cocycle where
  r z w := ∃ t, w.val = (p.reflectQ t)⁻¹ * z.val * t
  iseqv := by
    constructor
    · intro z
      exact ⟨1, by rw [p.one, inv_one, one_mul, mul_one]⟩
    · rintro z w ⟨t, ht⟩
      refine ⟨t⁻¹, ?_⟩
      rw [p.inverse, inv_inv, ht, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
        mul_inv_cancel_right]
    · rintro z w v ⟨t, ht⟩ ⟨s, hs⟩
      refine ⟨t * s, ?_⟩
      rw [hs, ht, p.mul, mul_inv_rev]
      simp only [mul_assoc]

abbrev Classes := Quotient p.relation

def baseClass : p.Classes :=
  Quotient.mk p.relation ⟨1, by rw [one_mul, p.one]⟩

def defectClass (w : X a ⟶ X b) : p.Classes :=
  Quotient.mk p.relation ⟨p.q (d.defect w), by rw [← p.equiv, ← p.q_mul, d.cocycle, p.q_id]⟩

/-- A character invariant under the reflection descends to section classes. -/
def descend {F : Type*} [AddCommGroup F] (χ : Q → F)
    (mulχ : ∀ u v, χ (u * v) = χ u + χ v)
    (stable : ∀ u, χ (p.reflectQ u) = χ u) : p.Classes → F :=
  Quotient.lift (fun z : p.Cocycle => χ z.val) <| by
    rintro z w ⟨t, ht⟩
    have hzero : χ 1 = 0 := by
      have h := mulχ 1 1
      rw [one_mul] at h
      exact (add_left_cancel ((add_zero _).trans h)).symm
    change χ z.val = χ w.val
    rw [ht, mulχ, mulχ, ← p.inverse, stable, add_comm (χ (t⁻¹)), add_assoc,
      ← mulχ, inv_mul_cancel, hzero, add_zero]

end Coordinates
end Reflection

variable {Q W : Type} [Group Q] [AddCommGroup W] {a b : T}

/-- Separation is precisely the conclusion of the finite incidence argument.
For the exchanged pair there is only one class, and the index type can be empty. -/
def SectionData.of_labels (p : d.Coordinates a Q W)
    (w : X a ⟶ X b) (zero : p.wind (d.defect w) = 0)
    {I F : Type*} (lab : I → p.Classes → F)
    (separate : ∀ {v v'}, (∀ i, lab i v = lab i v') → v = v')
    (test : ∀ i, lab i p.baseClass = lab i (p.defectClass w)) :
    SectionData d a b where
  Q := Q
  W := W
  p := p
  w := w
  zero := zero
  admissible z := z = p.q (d.defect w)
  test := rfl
  sections := by
    intro z _ hz
    obtain ⟨t, ht⟩ := Quotient.exact (separate test)
    change p.q (d.defect w) = (p.reflectQ t)⁻¹ * 1 * t at ht
    rw [mul_one] at ht
    exact ⟨t, hz.trans ht⟩

/-- In particular, if the only invariant for the section is its trivial class,
there is no constraint on the initial path other than zero winding defect. -/
def SectionData.of_one_class (p : d.Coordinates a Q W)
    (w : X a ⟶ X b) (zero : p.wind (d.defect w) = 0)
    (unique : ∀ u v : p.Classes, u = v) : SectionData d a b :=
  of_labels p w zero (fun (_ : Empty) (_ : p.Classes) => ())
    (fun {_ _} _ => unique _ _) (fun _ => rfl)

/-- For the ordinary reassociation it suffices to check that the characters
separating section classes vanish on the defect. No section or correction
element is chosen by this hypothesis. -/
def SectionData.of_characters (p : d.Coordinates a Q W)
    (w : X a ⟶ X b) (zero : p.wind (d.defect w) = 0)
    {I F : Type*} [AddCommGroup F] (χ : I → Q → F)
    (add : ∀ i u v, χ i (u * v) = χ i u + χ i v)
    (stable : ∀ i u, χ i (p.reflectQ u) = χ i u)
    (separate : ∀ {v v' : p.Classes},
      (∀ i, p.descend (χ i) (add i) (stable i) v =
        p.descend (χ i) (add i) (stable i) v') → v = v')
    (test : ∀ i, χ i (p.q (d.defect w)) = 0) : SectionData d a b :=
  of_labels p w zero (fun i => p.descend (χ i) (add i) (stable i)) separate <| by
    intro i
    change χ i 1 = χ i (p.q (d.defect w))
    rw [test]
    have h := add i 1 1
    rw [one_mul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm

/-- The initial lift of the exchanged-pair path can have arbitrary winding.
Putting a full twist of the opposite winding before it normalizes the defect. -/
def SectionData.of_winding (p : d.Coordinates a Q W)
    (w : X a ⟶ X b) (unique : ∀ u v : p.Classes, u = v)
    (turn : W → (X a ⟶ X a)) (wind_turn : ∀ z, p.wind (turn z) = z)
    (number : (X a ⟶ X b) → W)
    (shift : ∀ l f, number (l ≫ f) = p.wind l + number f)
    (sign : ∀ f, number (d.act f) = -number f) : SectionData d a b :=
  of_one_class p (turn (-number w) ≫ w) (by
    let w₀ := turn (-number w) ≫ w
    have h₀ : number w₀ = 0 := by
      unfold w₀
      rw [shift, wind_turn, neg_add_cancel]
    have h := shift (d.defect w₀) w₀
    rw [Reflection.defect, Category.assoc, IsIso.inv_hom_id, Category.comp_id, sign,
      h₀, neg_zero, add_zero] at h
    exact h.symm) unique

end GT.Braids
