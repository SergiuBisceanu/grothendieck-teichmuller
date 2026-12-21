import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Binary Fourier estimates for double covers

A word records edge evaluations. A Walsh character is a product of the
signs on a subset of the coordinates. We work first with unnormalized sums.
At that scale imposing an affine parity equation costs nothing.
-/

noncomputable section

namespace GT.Binary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sign (b : Bool) : ℂ := if b then -1 else 1

def walsh (a x : ι → Bool) : ℂ := ∏ i, sign (a i && x i)

def phase (ω : ℂ) (x : ι → Bool) : ℂ := ∏ i, if x i then 1 else ω

/-- All unnormalized Walsh coefficients are bounded by `K`. -/
def Bounded (f : (ι → Bool) → ℂ) (K : ℝ) : Prop :=
  ∀ a, ‖∑ x, walsh a x * f x‖ ≤ K

variable {ω : ℂ}

theorem norm_root (hω : ω ^ 2 + ω + 1 = 0) : ‖ω‖ = 1 := by
  have hc : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hn := congrArg norm hc
  rw [norm_pow, norm_one] at hn
  exact (pow_left_inj₀ (norm_nonneg ω) zero_le_one (by decide : 3 ≠ 0)).mp
    (by simpa using hn)

theorem one_bit (hω : ω ^ 2 + ω + 1 = 0) (a : Bool) :
    ‖∑ b : Bool, sign (a && b) * (if b then 1 else ω)‖ ≤ Real.sqrt 3 := by
  rw [Fintype.sum_bool]
  cases a
  · have h : 1 + ω = -ω ^ 2 := by linear_combination hω
    simp only [sign, Bool.false_and, Bool.false_eq_true, if_false, if_true, one_mul]
    rw [h, norm_neg, norm_pow, norm_root hω, one_pow]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · have h : (-1 + ω) ^ 2 = -3 * ω := by linear_combination hω
    simp only [sign, Bool.true_and, Bool.false_eq_true, if_false, if_true, one_mul, mul_one]
    rw [Real.le_sqrt (norm_nonneg _) (by norm_num), ← norm_pow, h, norm_mul,
      norm_neg, norm_root hω]
    norm_num

theorem phase_bound (hω : ω ^ 2 + ω + 1 = 0) :
    Bounded (phase ω (ι := ι)) (Real.sqrt 3 ^ Fintype.card ι) := by
  intro a
  let g (i : ι) (b : Bool) := sign (a i && b) * (if b then 1 else ω)
  have he : ∑ x, walsh a x * phase ω x = ∏ i, ∑ b, g i b := by
    rw [Fintype.prod_sum (κ := fun _ => Bool) g]
    simp only [walsh, phase, g, Finset.prod_mul_distrib]
  rw [he, norm_prod]
  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (g := fun _ => Real.sqrt 3) (fun i _ => one_bit hω (a i))).trans_eq (by simp)

omit [DecidableEq ι] in
theorem walsh_mul (a b x : ι → Bool) :
    walsh (fun i => xor (a i) (b i)) x = walsh a x * walsh b x := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  cases ha : a i <;> cases hb : b i <;> cases x i <;> norm_num [sign, ha, hb]

omit [DecidableEq ι] in
theorem walsh_sign (a x : ι → Bool) : walsh a x = 1 ∨ walsh a x = -1 := by
  rw [← sq_eq_one_iff, pow_two, ← walsh_mul]
  simp [walsh, sign]

/-- A list of affine parity requirements cuts out a subset of the cube. -/
def slice : List ((ι → Bool) × Bool) → Finset (ι → Bool)
  | [] => Finset.univ
  | (a, b) :: L => (slice L).filter (fun x => walsh a x = sign b)

variable {f : (ι → Bool) → ℂ} {K : ℝ}

/-- Restriction to an arbitrary list of parity conditions preserves
the bound for unnormalized sums. -/
theorem Bounded.on_slice (hf : Bounded f K) (L : List ((ι → Bool) × Bool)) (a : ι → Bool) :
    ‖∑ x ∈ slice L, walsh a x * f x‖ ≤ K := by
  induction L generalizing a with
  | nil => exact hf a
  | cons c L ih =>
    obtain ⟨b, s⟩ := c
    let d := fun i => xor (b i) (a i)
    have he : 2 * ∑ x ∈ slice ((b, s) :: L), walsh a x * f x =
        ∑ x ∈ slice L, walsh a x * f x + sign s * ∑ x ∈ slice L, walsh d x * f x := by
      rw [slice, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro x _
      dsimp [d]
      rw [walsh_mul]
      rcases walsh_sign b x with h | h <;> cases s <;> norm_num [sign, h] <;> ring
    have hs : ‖sign s‖ = 1 := by cases s <;> simp [sign]
    have hn := (norm_add_le _ _).trans (add_le_add (ih a)
      (show ‖sign s * ∑ x ∈ slice L, walsh d x * f x‖ ≤ K by
        rw [norm_mul, hs, one_mul]; exact ih d))
    rw [← he, norm_mul, Complex.norm_ofNat] at hn
    linarith

/-- A vertex contributes a phase precisely on the slice where all its
restriction equations hold. -/
def vertex (L : List ((ι → Bool) × Bool)) (η : ℂ) (x : ι → Bool) : ℂ :=
  if x ∈ slice L then η else 1

/-- Each vertex contributes a factor at most three. -/
theorem Bounded.vertex_mul (hf : Bounded f K) (L : List ((ι → Bool) × Bool))
    {η : ℂ} (hη : ‖η‖ ≤ 1) :
    Bounded (fun x => vertex L η x * f x) (3 * K) := by
  intro a
  have he : ∑ x, walsh a x * (vertex L η x * f x) =
      ∑ x, walsh a x * f x + (η - 1) * ∑ x ∈ slice L, walsh a x * f x := by
    have hs : slice L = Finset.univ.filter (fun x => x ∈ slice L) := by ext; simp
    conv_rhs => rhs; rw [hs]
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases h : x ∈ slice L <;> simp [vertex, h]
    ring
  have hn : ‖η - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show 3 * K = K + 2 * K by ring]
  exact add_le_add (hf a) (mul_le_mul hn (hf.on_slice L a) (norm_nonneg _) (by norm_num))

/-- The list may contain dependent or repeated systems of equations. -/
theorem Bounded.vertices (hf : Bounded f K)
    (V : List (List ((ι → Bool) × Bool) × ℂ)) (hV : ∀ v ∈ V, ‖v.2‖ ≤ 1) :
    Bounded (fun x => (V.map (fun v => vertex v.1 v.2 x)).prod * f x)
      (3 ^ V.length * K) := by
  induction V with
  | nil => simpa using hf
  | cons v V ih =>
    have htail := ih (fun w hw => hV w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', mul_assoc]
    exact htail.vertex_mul v.1 (hV v List.mem_cons_self)

/-- A normalized coefficient on a slice of density at least `2^(-q)`. -/
theorem affine_bound (hω : ω ^ 2 + ω + 1 = 0)
    (L : List ((ι → Bool) × Bool)) (a : ι → Bool)
    (V : List (List ((ι → Bool) × Bool) × ℂ)) (hV : ∀ v ∈ V, ‖v.2‖ ≤ 1)
    {q : ℕ} (hsize : 2 ^ Fintype.card ι ≤ 2 ^ q * (slice L).card) :
    ‖(∑ x ∈ slice L, walsh a x * ((V.map (fun v => vertex v.1 v.2 x)).prod * phase ω x)) /
        ((slice L).card : ℂ)‖ ≤ 2 ^ q * 3 ^ V.length * (Real.sqrt 3 / 2) ^ Fintype.card ι := by
  have hn := ((phase_bound hω).vertices V hV).on_slice L a
  have hs : (2 : ℝ) ^ Fintype.card ι ≤ 2 ^ q * ((slice L).card : ℝ) := by exact_mod_cast hsize
  have hpos : (0 : ℝ) < (slice L).card :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hs) (by positivity)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hpos, div_pow]
  refine hn.trans ?_
  calc
    _ = (3 ^ V.length * (Real.sqrt 3 ^ Fintype.card ι / 2 ^ Fintype.card ι)) *
        2 ^ Fintype.card ι := by
        rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ 3 ^ V.length * (Real.sqrt 3 ^ Fintype.card ι / 2 ^ Fintype.card ι))).trans_eq (by ring)

/-- The normalized Walsh estimate on the whole binary cube. -/
theorem walsh_bound (hω : ω ^ 2 + ω + 1 = 0) (a : ι → Bool) :
    ‖(∑ x, walsh a x * phase ω x) / (2 : ℂ) ^ Fintype.card ι‖ ≤
      (Real.sqrt 3 / 2) ^ Fintype.card ι := by
  rw [norm_div, norm_pow, Complex.norm_ofNat, div_pow]
  exact div_le_div_of_nonneg_right (phase_bound hω a) (by positivity)

private def toggle (x y : ι → Bool) : ι → Bool := fun i => xor (x i) (y i)

omit [DecidableEq ι] in
private theorem walsh_toggle (a x y : ι → Bool) :
    walsh a (toggle x y) = walsh a x * walsh a y := by
  have hc : ∀ b c : ι → Bool, walsh b c = walsh c b := by
    intro b c
    simp only [walsh, Bool.and_comm]
  rw [hc a, hc a x, hc a y]
  exact walsh_mul x y a

private theorem triple_mem (L : List ((ι → Bool) × Bool)) {x y z : ι → Bool}
    (hx : x ∈ slice L) (hy : y ∈ slice L) (hz : z ∈ slice L) :
    toggle (toggle z y) x ∈ slice L := by
  induction L with
  | nil => simp [slice]
  | cons c L ih =>
    obtain ⟨a, s⟩ := c
    rw [slice, Finset.mem_filter] at hx hy hz ⊢
    refine ⟨ih hx.1 hy.1 hz.1, ?_⟩
    rw [walsh_toggle, walsh_toggle, hx.2, hy.2, hz.2]
    cases s <;> simp [sign]

private theorem half {a : ι → Bool} {s : Bool} (L : List ((ι → Bool) × Bool))
    {x : ι → Bool} (hx : x ∈ slice ((a, s) :: L)) :
    (slice L).card ≤ 2 * (slice ((a, s) :: L)).card := by
  let T := slice ((a, s) :: L)
  let U := slice L \ T
  have hbad : ∀ y ∈ U, y ∈ slice L ∧ walsh a y = -sign s := by
    intro y hy
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hy
    have hne : ¬walsh a y = sign s := fun he => hn (by
      change y ∈ slice ((a,s) :: L)
      rw [slice, Finset.mem_filter]
      exact ⟨h, he⟩)
    refine ⟨h, ?_⟩
    rcases walsh_sign a y with hw | hw <;> cases s <;> simp [hw, sign] at hne ⊢
  have hs : U.card ≤ T.card := by
    rcases U.eq_empty_or_nonempty with hU | ⟨y, hy⟩
    · simp [hU]
    refine Finset.card_le_card_of_injOn (fun z => toggle (toggle z y) x) ?_ ?_
    · intro z hz
      obtain ⟨hy', hyw⟩ := hbad y hy
      obtain ⟨hz', hzw⟩ := hbad z hz
      change toggle (toggle z y) x ∈ slice ((a, s) :: L)
      rw [slice, Finset.mem_filter] at hx ⊢
      refine ⟨triple_mem L hx.1 hy' hz', ?_⟩
      rw [walsh_toggle, walsh_toggle, hx.2, hyw, hzw]
      cases s <;> simp [sign]
    · intro z _ w _ h
      funext i
      simpa only [toggle, Bool.xor_left_inj] using congrFun h i
  exact (Finset.card_le_card_sdiff_add_card (s := slice L) (t := T)).trans
    ((Nat.add_le_add_right hs _).trans_eq (two_mul _).symm)

/-- Each affine equation at most halves the size of a nonempty slice. -/
theorem slice_size (L : List ((ι → Bool) × Bool)) (h : (slice L).Nonempty) :
    2 ^ Fintype.card ι ≤ 2 ^ L.length * (slice L).card := by
  induction L with
  | nil => simp [slice]
  | cons c L ih =>
    obtain ⟨a, s⟩ := c
    obtain ⟨x, hx⟩ := h
    have hle := half L hx
    rw [slice, Finset.mem_filter] at hx
    rw [List.length_cons, pow_succ, mul_assoc]
    exact (ih ⟨x, hx.1⟩).trans (Nat.mul_le_mul_left _ hle)

/-- The joint cost of the edge equations and the vertex corrections.
No independence between the separate lists of equations is assumed. -/
theorem corrected_average (hω : ω ^ 2 + ω + 1 = 0)
    (L : List ((ι → Bool) × Bool)) (h : (slice L).Nonempty)
    (V : List (List ((ι → Bool) × Bool) × ℂ)) (hV : ∀ v ∈ V, ‖v.2‖ ≤ 1) :
    ‖(∑ x ∈ slice L, (V.map (fun v => vertex v.1 v.2 x)).prod * phase ω x) /
        ((slice L).card : ℂ)‖ ≤
      2 ^ L.length * 3 ^ V.length * (Real.sqrt 3 / 2) ^ Fintype.card ι := by
  simpa [walsh, sign] using affine_bound hω L (fun _ => false) V hV (slice_size L h)

end GT.Binary
