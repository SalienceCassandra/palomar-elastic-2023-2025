module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Set.NAry
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Reading the 2023–2025 records

The interval laws distinguish matching endpoints from exact sets of attainable
values. Other results test the assumptions of particular statements, or
derive consequences from explicitly declared parameters. The historical
sources and limits of each interpretation are described in README.md.
-/

/-!
The early transcript records two different interval products. Compare them
on their own terms. Distributivity for the second product is posed as an
open issue at R00530 line 632. The characterization below answers it for
closed real interval ranges. It is an audit result, not a quotation.

The distinction between EN as a bijection into a separate domain and EN
as a real-valued function with ordinary real operations matters throughout.
-/

@[expose] public section
noncomputable section
namespace OriginalArithmetic

def plus (A B : ℝ × ℝ) : ℝ × ℝ := (A.1+B.1,A.2+B.2)
def times (A B : ℝ × ℝ) : ℝ × ℝ := (A.1*B.1,A.2*B.2)

/-- R00530, lines 249, 258, 279. Matching endpoints only. -/
theorem endpoint_identities (A B C : ℝ × ℝ) :
    plus A (plus B C) = plus (plus A B) C ∧ plus A B = plus B A ∧
    times A (plus B C) = plus (times A B) (times A C) := by
  simp only [plus,times,Prod.mk.injEq]
  exact ⟨⟨(add_assoc _ _ _).symm,(add_assoc _ _ _).symm⟩,
    ⟨add_comm _ _,add_comm _ _⟩,⟨mul_add _ _ _,mul_add _ _ _⟩⟩

theorem endpoint_example : plus (2,3) (1,2) = (3,5) ∧ times (2,3) (1,2) = (2,6) := by
  norm_num [plus,times]

/-- Reachable values. The correspondence with the four-corner rule on
closed real intervals is Elastic.RealRanges.real_interval_ranges in the main archive. -/
def sums (A B : Set ℝ) := Set.image2 (· + ·) A B
def products (A B : Set ℝ) := Set.image2 (· * ·) A B

theorem distributive_inclusion (A B C : Set ℝ) :
    products A (sums B C) ⊆ sums (products A B) (products A C) := by
  rintro _ ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
  exact ⟨x*y,⟨x,hx,y,hy,rfl⟩,x*z,⟨x,hx,z,hz,rfl⟩,(mul_add x y z).symm⟩

/-- The universal law for all closed real addends characterizes a singleton multiplier. -/
theorem full_distributivity_iff (l u : ℝ) (ordered : l ≤ u) :
    (∀ a b c d : ℝ, a ≤ b → c ≤ d →
      products (Set.Icc l u) (sums (Set.Icc a b) (Set.Icc c d)) =
      sums (products (Set.Icc l u) (Set.Icc a b))
        (products (Set.Icc l u) (Set.Icc c d))) ↔ l = u := by
  constructor
  · intro h
    have v : u*1 + l*(-1) ∈
        sums (products (Set.Icc l u) (Set.Icc 1 1))
          (products (Set.Icc l u) (Set.Icc (-1) (-1))) :=
      ⟨u*1,⟨u,⟨ordered,le_rfl⟩,1,⟨le_rfl,le_rfl⟩,rfl⟩,
       l*(-1),⟨l,⟨le_rfl,ordered⟩,-1,⟨le_rfl,le_rfl⟩,rfl⟩,rfl⟩
    rw [← h 1 1 (-1) (-1) le_rfl le_rfl] at v
    obtain ⟨x,_,_,⟨y,hy,z,hz,rfl⟩,eq⟩ := v
    rw [Set.Icc_self, Set.mem_singleton_iff] at hy hz
    rw [hy,hz] at eq
    linarith
  · rintro rfl a b c d _ _
    apply Set.Subset.antisymm (distributive_inclusion _ _ _)
    rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,_,⟨t,ht,z,hz,rfl⟩,rfl⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at hx ht
    exact ⟨l,Set.left_mem_Icc.mpr le_rfl,y+z,⟨y,hy,z,hz,rfl⟩,by rw [hx,ht]; exact mul_add l y z⟩

/-- R00634 line 34. Existence of a unique output for each input
does not imply the heading "Bijectiveness". -/
theorem unique_output_test :
    ∃ f : ℝ → ℝ, (∀ x, ∃! y, y = f x) ∧ ¬ Function.Injective f ∧ ¬ Function.Surjective f := by
  refine ⟨fun _ => 0,fun _ => ⟨0,rfl,fun _ h => h⟩,?_,?_⟩
  · intro h
    exact zero_ne_one (h (a₁:=0) (a₂:=1) rfl)
  · intro h
    obtain ⟨x,hx⟩ := h 1
    exact zero_ne_one hx

theorem single_output {E : Type*} (f : ℝ → E) (x : ℝ) :
    ¬ ∃ a b, a ≠ b ∧ a = f x ∧ b = f x := by
  rintro ⟨a,b,ne,rfl,rfl⟩
  exact ne rfl

/-- R00634 lines 38–42, taking bijectivity as an assumption and giving
distinct names to the two operations identified in the prose. -/
theorem transported_laws_iff {E : Type*} (EN : ℝ ≃ E) (add mul : E → E → E) :
    ((∀ x y, EN (x + y) = add (EN x) (EN y)) ∧
     (∀ x y, EN (x * y) = mul (EN x) (EN y))) ↔
    ((∀ a b, add a b = EN (EN.symm a + EN.symm b)) ∧
     (∀ a b, mul a b = EN (EN.symm a * EN.symm b))) := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro a b
      rw [h,EN.apply_symm_apply, EN.apply_symm_apply]
    · intro a b
      rw [k,EN.apply_symm_apply, EN.apply_symm_apply]
  · rintro ⟨h,k⟩
    constructor
    · intro x y
      rw [h,EN.symm_apply_apply,EN.symm_apply_apply]
    · intro x y
      rw [k,EN.symm_apply_apply,EN.symm_apply_apply]

/-- R01077 lines 10–11, only on the ordinary real arithmetic reading. -/
theorem real_arithmetic_dichotomy (EN : ℝ → ℝ)
    (add : ∀ x y, EN x + EN y = EN (x+y))
    (mul : ∀ x y, EN x * EN y = EN (x*y)) :
    (∀ x, EN x = 0) ∨ (∀ x, EN x = x) := by
  by_cases h : EN 1 = 0
  · left
    intro x
    simpa [h] using (mul x 1).symm
  · right
    have hone : EN 1 = 1 := by
      apply mul_left_cancel₀ h
      simpa only [mul_one] using mul 1 1
    have hzero : EN 0 = 0 := by
      have t := add 0 0
      rw [zero_add] at t
      linarith
    let F : ℝ →+* ℝ :=
      { toFun := EN, map_one' := hone, map_zero' := hzero,
        map_add' := fun x y => (add x y).symm, map_mul' := fun x y => (mul x y).symm }
    exact fun x => Real.ringHom_apply F x

theorem difference_law (EN : ℝ → ℝ)
    (add : ∀ x y, EN x + EN y = EN (x+y)) (x y : ℝ) :
    EN x - EN y = EN (x-y) := by
  have h := add (x-y) y
  rw [sub_add_cancel] at h
  linarith

/-- R02160 line 35. The polynomial itself is distinct from its empirical fit. -/
theorem displayed_quadratic (x : ℝ) :
    0.865 ≤ 0.0002*x^2 - 0.01*x + 0.99 ∧
    (0.0002*x^2 - 0.01*x + 0.99 = 0.865 ↔ x = 25) := by
  have he : 0.0002*x^2 - 0.01*x + 0.99 = 0.865 + 0.0002*(x-25)^2 := by ring
  rw [he]
  refine ⟨by nlinarith [sq_nonneg (x-25)], ?_⟩
  constructor
  · intro h
    have hz : (x-25)^2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro h
    rw [h]
    norm_num

end OriginalArithmetic
end
end

/-!
R02050. A diagnostic of the four numerical rates in the source, using
r = a exp(k t) and a single shared real parameter t. This is narrower
than the general projected intersections of points on different turns.
R02722 and R02735. The last two theorems are conditional on the recorded
differential laws. No energies or entropy dynamics are postulated here.
-/
@[expose] public section
noncomputable section
namespace OriginalSpirals

def radius (a k t : ℝ) := a * Real.exp (k*t)

theorem equal_radius_iff (a b k m t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    radius a k t = radius b m t ↔
      Real.log a + k*t = Real.log b + m*t := by
  unfold radius
  have H : ∀ x y : ℝ, 0 < x → 0 < y → (x = y ↔ Real.log x = Real.log y) := by
    intro x y hx hy
    exact ⟨congrArg Real.log, fun he => by
      simpa [Real.exp_log hx,Real.exp_log hy] using congrArg Real.exp he⟩
  rw [H _ _ (mul_pos ha (Real.exp_pos _)) (mul_pos hb (Real.exp_pos _)),
    Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_mul hb.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]

theorem four_at_one_parameter (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    (radius a 0.5 t = radius b 0.75 t ∧
     radius b 0.75 t = radius c 1.0 t ∧
     radius c 1.0 t = radius d 1.25 t) ↔
    (t = 4*(Real.log a - Real.log b) ∧
     Real.log a - Real.log b = Real.log b - Real.log c ∧
     Real.log b - Real.log c = Real.log c - Real.log d) := by
  rw [equal_radius_iff _ _ _ _ _ ha hb,equal_radius_iff _ _ _ _ _ hb hc,
      equal_radius_iff _ _ _ _ _ hc hd]
  constructor <;> rintro ⟨h,k,q⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem four_intersection_criterion (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    (∃! t : ℝ, radius a 0.5 t = radius b 0.75 t ∧
     radius b 0.75 t = radius c 1.0 t ∧
     radius c 1.0 t = radius d 1.25 t) ↔
    (a*c = b*b ∧ b*d = c*c) := by
  have eq : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      (x*z = y*y ↔ Real.log x - Real.log y = Real.log y - Real.log z) := by
    intro x y z hx hy hz
    have he : (x*z = y*y) ↔ Real.log (x*z) = Real.log (y*y) :=
      ⟨congrArg Real.log, fun h => by
        simpa [Real.exp_log (mul_pos hx hz),Real.exp_log (mul_pos hy hy)] using congrArg Real.exp h⟩
    rw [he, Real.log_mul hx.ne' hz.ne', Real.log_mul hy.ne' hy.ne']
    constructor <;> intro h <;> linarith
  rw [eq a b c ha hb hc, eq b c d hb hc hd]
  simp only [ExistsUnique, four_at_one_parameter a b c d ha hb hc hd]
  constructor
  · rintro ⟨t,⟨_,p,q⟩,_⟩
    exact ⟨p,q⟩
  · rintro ⟨p,q⟩
    exact ⟨_,⟨rfl,p,q⟩,fun _ h => h.1⟩

theorem first_law_consequence (E W : ℝ → ℝ) (he : Differentiable ℝ E)
    (hw : Differentiable ℝ W) (law : ∀ t, deriv E t = deriv W t) (s t : ℝ) :
    E t - W t = E s - W s := by
  have hd (x : ℝ) : HasDerivAt (fun u => E u - W u) 0 x := by
    simpa only [law x,sub_self] using! (he x).hasDerivAt.sub (hw x).hasDerivAt
  apply is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun u => E u - W u)
    (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).hasFDerivAt.fderiv]
  ext
  simp

theorem second_law_consequence (S : ℝ → ℝ) (hs : Differentiable ℝ S)
    (law : ∀ t, 0 ≤ deriv S t) : Monotone S :=
  monotone_of_deriv_nonneg hs law

end OriginalSpirals
end
end

@[expose] public section
noncomputable section
namespace Elastic.FurtherReadings

/-- October 7, R00850. The identity and the stated equivalence relation
are enough for the condition to hold exactly when every pair is related. -/
theorem all_products_equivalent {G : Type*} (op : G → G → G) (e : G)
    (rightId : ∀ a, op a e = a) (rel : G → G → Prop) (eqv : Equivalence rel) :
    (∀ a b, rel (op a b) e) ↔ ∀ x y, rel x y := by
  constructor
  · intro h x y
    have toId (a : G) : rel a e := by simpa only [rightId] using h a e
    exact eqv.trans (toId x) (eqv.symm (toId y))
  · exact fun h a b => h (op a b) e

/-- October 7, R00850. The notation ± does not uniquely select a real
number at an input where the variation is nonzero. -/
theorem branches_agree (δ ω : ℝ) : δ + ω = δ - ω ↔ ω = 0 := by
  constructor <;> intro h <;> linarith

/-- December 15, R02037. Every finite initial observation can be
retained and the very next value can violate the recurrence. -/
theorem unobserved_successor (n : ℕ) (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ i ≤ n+1, g i = f i) ∧ g (n+2) ≠ g (n+1) + g n := by
  let g := fun i => if i ≤ n+1 then f i else f (n+1) + f n + 1
  refine ⟨g, fun i hi => ite_eq_left hi, ?_⟩
  dsimp only [g]
  rw [ite_eq_right (by omega), ite_eq_left (le_refl _), ite_eq_left (by omega)]
  omega

/-- December 15, R02039. Hold the parameter fixed and use exactly
the stated recurrence. The same first two values force every value. -/
theorem parameter_independent (F : ℕ → ℝ → ℝ)
    (recurrence : ∀ n d, F (n+2) d = F (n+1) d + F n d)
    (d e : ℝ) (h₀ : F 0 d = F 0 e) (h₁ : F 1 d = F 1 e) :
    ∀ n, F n d = F n e := by
  have pair (n : ℕ) : F n d = F n e ∧ F (n+1) d = F (n+1) e := by
    induction n with
    | zero => exact ⟨h₀,h₁⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [recurrence, recurrence n e, ih.1, ih.2]
  exact fun n => (pair n).1

/-- June 11, R06498. The constant is permitted to depend on both
indices. The test is confined to the scalar inequality. -/
theorem pointwise_bound {M : Type*} (C : M → ℕ → ℝ) (m : M) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ C m n ≤ c := by
  exact ⟨max 1 (C m n), lt_of_lt_of_le zero_lt_one (le_max_left _ _), le_max_right _ _⟩

/-- August 16, R07895. An additive constant has no effect on the
gradient equation. This checks only its one-dimensional implication. -/
theorem free_offset (C : ℝ → ℝ) (d x k t : ℝ) (h : HasDerivAt C d x) :
    ∃ ρ : ℝ → ℝ, HasDerivAt ρ (k*d) x ∧ ρ x = t := by
  exact ⟨fun y => k*C y + (t-k*C x), (h.const_mul k).add_const _, by dsimp; ring⟩

end Elastic.FurtherReadings
end
end

@[expose] public section
noncomputable section
namespace Elastic.TheChart

/-- R08781, line 14. The scalar expression before binary rounding. -/
def en (x ε : ℝ) := x * (1 + ε * Real.sin (x / 10))

/-- R08781, line 22. The input to the base-two logarithm. -/
def blue (n : ℕ) (ε : ℝ) := en n ε * (n:ℝ)^2

theorem zeroSetting (n : ℕ) : blue n 0 = (n:ℝ)^3 := by
  unfold blue en
  ring

private theorem piLower : 3 ≤ Real.pi := by
  have h := Real.sin_le (show (0:ℝ) ≤ Real.pi / 6 by positivity)
  rw [Real.sin_pi_div_six] at h
  linarith

theorem phase (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    0 < Real.sin ((n:ℝ) / 10) := by
  have hlo : (1:ℝ) ≤ n := by exact_mod_cast h
  have hhi : (n:ℝ) ≤ 20 := by exact_mod_cast hh
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [piLower])

theorem envelope (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (n:ℝ)^3 ≤ blue n ε ∧ blue n ε ≤ 2 * (n:ℝ)^3 := by
  have hs := phase n h hh
  have h0 : 0 ≤ ε * Real.sin ((n:ℝ) / 10) := mul_nonneg hε hs.le
  have h1 := (mul_le_of_le_one_right hε (Real.sin_le_one ((n:ℝ)/10))).trans hε'
  have hc : 0 ≤ (n:ℝ)^3 := by positivity
  unfold blue en
  constructor <;> linarith [mul_le_mul_of_nonneg_left h0 hc, mul_le_mul_of_nonneg_left h1 hc]

theorem strictlyRises (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    StrictMono (blue n) := by
  intro a b hab
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold blue en
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_right hab (phase n h hh)) _) hn) (by positivity)

theorem logarithmicBand (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    Real.log ((n:ℝ)^3) / Real.log 2 ≤ Real.log (blue n ε) / Real.log 2 ∧
    Real.log (blue n ε) / Real.log 2 ≤ Real.log ((n:ℝ)^3) / Real.log 2 + 1 := by
  obtain ⟨hl, hu⟩ := envelope n h hh ε hε hε'
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc : (0:ℝ) < (n:ℝ)^3 := by positivity
  have he := Real.log_le_log hc hl
  have hf := Real.log_le_log (hc.trans_le hl) hu
  rw [Real.log_mul (by norm_num) hc.ne'] at hf
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨div_le_div_of_nonneg_right he hp.le, ?_⟩
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith

theorem smallIndices (n : ℕ) (h : 2 ≤ n) (hh : n ≤ 9)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (2:ℝ)^n < blue n ε := by
  apply lt_of_lt_of_le _ (envelope n (by omega) (by omega) ε hε hε').1
  interval_cases n <;> norm_num

theorem outerIndices (n : ℕ) (h : n = 1 ∨ 12 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    blue n ε < (2:ℝ)^n := by
  rcases h with h|h
  · subst n
    have hs := Real.sin_le (show (0:ℝ) ≤ 1/10 by norm_num)
    have hk := mul_le_of_le_one_left (phase 1 (by decide) (by decide)).le hε'
    norm_num [blue, en] at hk ⊢
    linarith
  apply lt_of_le_of_lt (envelope n (by omega) hh ε hε hε').2
  interval_cases n <;> norm_num

theorem switchingIndices (n : ℕ) (h : n = 10 ∨ n = 11) :
    blue n 0 < (2:ℝ)^n ∧ (2:ℝ)^n < blue n 1 := by
  have hs := Real.sin_ge_sub_cube (show (0:ℝ) ≤ (n:ℝ)/10 by positivity)
  rw [zeroSetting]
  rcases h with rfl|rfl <;> norm_num [blue,en] at hs ⊢ <;> linarith

/-- A continuous slider is a separate real-valued interpretation. The code
sets a step of 0.01, so no interior value is claimed to be a selectable tick. -/
theorem realEquality (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    (∃ ε ∈ Set.Icc (0:ℝ) 1, blue n ε = (2:ℝ)^n) ↔ n = 10 ∨ n = 11 := by
  constructor
  · rintro ⟨ε, ⟨h0,h1⟩,he⟩
    by_contra hn
    by_cases hb : 2 ≤ n ∧ n ≤ 9
    · exact (smallIndices n hb.1 hb.2 ε h0 h1).ne he.symm
    exact (outerIndices n (by omega) hh ε h0 h1).ne he
  · intro ht
    obtain ⟨a,b⟩ := switchingIndices n ht
    have hc : Continuous (blue n) := by unfold blue en; fun_prop
    exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn ⟨a.le,b.le⟩

private theorem sinEleven :
    0.885 < Real.sin (11/10) ∧ Real.sin (11/10) < 0.897 := by
  have hs := Real.sin_bound (show |(11:ℝ)/20| ≤ 1 by norm_num)
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ)<11/20)] at hs
  have hs1 : 0.521 < Real.sin (11/20) := by linarith
  have hs2 : Real.sin (11/20) < 0.523 := by linarith
  have hc := Real.one_sub_sq_div_two_le_cos (x:=(11:ℝ)/20)
  have hc1 : 0.85 < Real.cos (11/20) := by
    nlinarith [Real.sin_sq_add_cos_sq (11/20)]
  have hc2 : Real.cos (11/20) < 0.855 := by
    nlinarith [Real.sin_sq_add_cos_sq (11/20)]
  rw [show (11:ℝ)/10 = 2*(11/20) by norm_num, Real.sin_two_mul]
  constructor
  · linarith [mul_lt_mul_of_pos_left hs1 (show 0 < Real.cos (11/20) by linarith)]
  · linarith [mul_lt_mul_of_pos_left hs2 (show 0 < Real.cos (11/20) by linarith)]

/-- Exact adjacent ticks of the stated 0.01 grid where the order reverses. -/
theorem stepCrossing :
    blue 10 0.02 < (2:ℝ)^10 ∧ (2:ℝ)^10 < blue 10 0.03 ∧
    blue 11 0.60 < (2:ℝ)^11 ∧ (2:ℝ)^11 < blue 11 0.61 := by
  have h := Real.sin_ge_sub_cube (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨hl,hh⟩ := sinEleven
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [blue,en] <;> linarith [Real.sin_le_one 1]

theorem noGridEquality (n i : ℕ) (hn : 1 ≤ n) (hu : n ≤ 20) (hi : i ≤ 100) :
    blue n ((i:ℝ)/100) ≠ (2:ℝ)^n := by
  intro he
  have h : (i:ℝ) ≤ 100 := by exact_mod_cast hi
  have hm := strictlyRises n hn hu
  obtain ⟨a,b,c,d⟩ := stepCrossing
  have hh : n = 10 ∨ n = 11 :=
    (realEquality n hn hu).mp ⟨_, ⟨by positivity,by linarith⟩, he⟩
  rcases hh with rfl|rfl
  · by_cases j : i ≤ 2
    · have hj : (i:ℝ) ≤ 2 := by exact_mod_cast j
      exact ((hm.monotone (show (i:ℝ)/100 ≤ 0.02 by linarith)).trans_lt a).ne he
    · have hj : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
      exact (b.trans_le (hm.monotone (show 0.03 ≤ (i:ℝ)/100 by linarith))).ne he.symm
  · by_cases j : i ≤ 60
    · have hj : (i:ℝ) ≤ 60 := by exact_mod_cast j
      exact ((hm.monotone (show (i:ℝ)/100 ≤ 0.60 by linarith)).trans_lt c).ne he
    · have hj : (61:ℝ) ≤ i := by exact_mod_cast (show 61 ≤ i by omega)
      exact (d.trans_le (hm.monotone (show 0.61 ≤ (i:ℝ)/100 by linarith))).ne he.symm

/-- R06756. What the stated critical exponent fixes for positive ε. -/
theorem doubling (ε : ℝ) (h : 0 < ε) :
    (1+ε) ^ (1 / (Real.log (1+ε) / Real.log 2)) = (2:ℝ) := by
  have hp := Real.log_pos (show 1 < 1+ε by linarith)
  rw [Real.rpow_def_of_pos (by positivity), one_div, inv_div, mul_div_cancel₀ _ hp.ne',
    Real.exp_log (by norm_num)]

end Elastic.TheChart
end
end

@[expose] public section
noncomputable section
namespace Elastic.SpiralTable

/-- R10197, ten-term series. The input t k stands for the trace of the kth power. -/
def loggedSum (t : ℕ → ℝ) (z : ℝ) :=
  -(∑ j ∈ Finset.range 10, z^(j+1) / ((j:ℝ)+1) * t (j+1))

/-- A consistency condition under the stated additional nonnegativity test. -/
theorem growth (t : ℕ → ℝ) (hn : ∀ k, 1 ≤ k → k ≤ 10 → 0 ≤ t k) :
    loggedSum t 0.3 ≤ (3/2) * loggedSum t 0.2 := by
  unfold loggedSum
  rw [mul_neg, neg_le_neg_iff, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hk := hn (j+1) (by omega) (Nat.lt_succ_iff.mp (by
    have h := Finset.mem_range.mp hj
    omega))
  rw [← mul_assoc, ← mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ hk
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.2) (by norm_num : (0.2:ℝ) ≤ 0.3) j
  rw [pow_succ,pow_succ]
  linarith

/-- Rounded to six decimal places. A common pair of evaluations in these
rounding intervals is incompatible with nonnegative trace powers. -/
theorem printedPairs (t : ℕ → ℝ) (hn : ∀ k, 1 ≤ k → k ≤ 10 → 0 ≤ t k)
    (u v : ℝ)
    (hp : (u = -5.106770 ∧ v = -5.781457) ∨
          (u = -5.109598 ∧ v = -5.784758) ∨
          (u = -5.114925 ∧ v = -5.790732)) :
    ¬ (|loggedSum t 0.2 - u| ≤ 0.0000005 ∧ |loggedSum t 0.3 - v| ≤ 0.0000005) := by
  rw [abs_le,abs_le]
  rintro ⟨hu,hv⟩
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith [growth t hn]

theorem reportedErrors :
    (3.2:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (6.6:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (4.5:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (8.9:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (8.1:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (9.3:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) := by norm_num

theorem rmsOrder :
    (17.95:ℝ) < 18.92 ∧ (18.92:ℝ) < 20.63 ∧
    (17.74:ℝ) < 18.67 ∧ (18.67:ℝ) < 20.28 ∧
    (17.41:ℝ) < 18.31 ∧ (18.31:ℝ) < 19.90 := by norm_num

theorem colourRange (r lo hi : ℝ) (hl : lo ≤ r) (hh : r ≤ hi) (hne : lo < hi) :
    0 ≤ (r-lo)/(hi-lo) ∧ (r-lo)/(hi-lo) ≤ 1 := by
  exact ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hne.le),
    (div_le_one (sub_pos.mpr hne)).mpr (by linarith)⟩

end Elastic.SpiralTable
end
end
