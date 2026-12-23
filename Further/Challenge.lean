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

@[expose] public section
noncomputable section
namespace OriginalArithmetic

def plus (A B : ℝ × ℝ) : ℝ × ℝ := (A.1+B.1,A.2+B.2)

def times (A B : ℝ × ℝ) : ℝ × ℝ := (A.1*B.1,A.2*B.2)

theorem endpoint_identities (A B C : ℝ × ℝ) :
    plus A (plus B C) = plus (plus A B) C ∧ plus A B = plus B A ∧
    times A (plus B C) = plus (times A B) (times A C) := by sorry

theorem endpoint_example : plus (2,3) (1,2) = (3,5) ∧ times (2,3) (1,2) = (2,6) := by sorry

def sums (A B : Set ℝ) := Set.image2 (· + ·) A B

def products (A B : Set ℝ) := Set.image2 (· * ·) A B

theorem distributive_inclusion (A B C : Set ℝ) :
    products A (sums B C) ⊆ sums (products A B) (products A C) := by sorry

theorem full_distributivity_iff (l u : ℝ) (ordered : l ≤ u) :
    (∀ a b c d : ℝ, a ≤ b → c ≤ d →
      products (Set.Icc l u) (sums (Set.Icc a b) (Set.Icc c d)) =
      sums (products (Set.Icc l u) (Set.Icc a b))
        (products (Set.Icc l u) (Set.Icc c d))) ↔ l = u := by sorry

theorem unique_output_test :
    ∃ f : ℝ → ℝ, (∀ x, ∃! y, y = f x) ∧ ¬ Function.Injective f ∧ ¬ Function.Surjective f := by sorry

theorem single_output {E : Type*} (f : ℝ → E) (x : ℝ) :
    ¬ ∃ a b, a ≠ b ∧ a = f x ∧ b = f x := by sorry

theorem transported_laws_iff {E : Type*} (EN : ℝ ≃ E) (add mul : E → E → E) :
    ((∀ x y, EN (x + y) = add (EN x) (EN y)) ∧
     (∀ x y, EN (x * y) = mul (EN x) (EN y))) ↔
    ((∀ a b, add a b = EN (EN.symm a + EN.symm b)) ∧
     (∀ a b, mul a b = EN (EN.symm a * EN.symm b))) := by sorry

theorem real_arithmetic_dichotomy (EN : ℝ → ℝ)
    (add : ∀ x y, EN x + EN y = EN (x+y))
    (mul : ∀ x y, EN x * EN y = EN (x*y)) :
    (∀ x, EN x = 0) ∨ (∀ x, EN x = x) := by sorry

theorem difference_law (EN : ℝ → ℝ)
    (add : ∀ x y, EN x + EN y = EN (x+y)) (x y : ℝ) :
    EN x - EN y = EN (x-y) := by sorry

theorem displayed_quadratic (x : ℝ) :
    0.865 ≤ 0.0002*x^2 - 0.01*x + 0.99 ∧
    (0.0002*x^2 - 0.01*x + 0.99 = 0.865 ↔ x = 25) := by sorry

end OriginalArithmetic
end
end

@[expose] public section
noncomputable section
namespace OriginalSpirals

def radius (a k t : ℝ) := a * Real.exp (k*t)

theorem equal_radius_iff (a b k m t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    radius a k t = radius b m t ↔
      Real.log a + k*t = Real.log b + m*t := by sorry

theorem four_at_one_parameter (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    (radius a 0.5 t = radius b 0.75 t ∧
     radius b 0.75 t = radius c 1.0 t ∧
     radius c 1.0 t = radius d 1.25 t) ↔
    (t = 4*(Real.log a - Real.log b) ∧
     Real.log a - Real.log b = Real.log b - Real.log c ∧
     Real.log b - Real.log c = Real.log c - Real.log d) := by sorry

theorem four_intersection_criterion (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    (∃! t : ℝ, radius a 0.5 t = radius b 0.75 t ∧
     radius b 0.75 t = radius c 1.0 t ∧
     radius c 1.0 t = radius d 1.25 t) ↔
    (a*c = b*b ∧ b*d = c*c) := by sorry

theorem first_law_consequence (E W : ℝ → ℝ) (he : Differentiable ℝ E)
    (hw : Differentiable ℝ W) (law : ∀ t, deriv E t = deriv W t) (s t : ℝ) :
    E t - W t = E s - W s := by sorry

theorem second_law_consequence (S : ℝ → ℝ) (hs : Differentiable ℝ S)
    (law : ∀ t, 0 ≤ deriv S t) : Monotone S := by sorry

end OriginalSpirals
end
end

@[expose] public section
noncomputable section
namespace Elastic.FurtherReadings

theorem all_products_equivalent {G : Type*} (op : G → G → G) (e : G)
    (rightId : ∀ a, op a e = a) (rel : G → G → Prop) (eqv : Equivalence rel) :
    (∀ a b, rel (op a b) e) ↔ ∀ x y, rel x y := by sorry

theorem branches_agree (δ ω : ℝ) : δ + ω = δ - ω ↔ ω = 0 := by sorry

theorem unobserved_successor (n : ℕ) (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ i ≤ n+1, g i = f i) ∧ g (n+2) ≠ g (n+1) + g n := by sorry

theorem parameter_independent (F : ℕ → ℝ → ℝ)
    (recurrence : ∀ n d, F (n+2) d = F (n+1) d + F n d)
    (d e : ℝ) (h₀ : F 0 d = F 0 e) (h₁ : F 1 d = F 1 e) :
    ∀ n, F n d = F n e := by sorry

theorem pointwise_bound {M : Type*} (C : M → ℕ → ℝ) (m : M) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ C m n ≤ c := by sorry

theorem free_offset (C : ℝ → ℝ) (d x k t : ℝ) (h : HasDerivAt C d x) :
    ∃ ρ : ℝ → ℝ, HasDerivAt ρ (k*d) x ∧ ρ x = t := by sorry

end Elastic.FurtherReadings
end
end

@[expose] public section
noncomputable section
namespace Elastic.TheChart

def en (x ε : ℝ) := x * (1 + ε * Real.sin (x / 10))

def blue (n : ℕ) (ε : ℝ) := en n ε * (n:ℝ)^2

theorem zeroSetting (n : ℕ) : blue n 0 = (n:ℝ)^3 := by sorry

theorem phase (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    0 < Real.sin ((n:ℝ) / 10) := by sorry

theorem envelope (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (n:ℝ)^3 ≤ blue n ε ∧ blue n ε ≤ 2 * (n:ℝ)^3 := by sorry

theorem strictlyRises (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    StrictMono (blue n) := by sorry

theorem logarithmicBand (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    Real.log ((n:ℝ)^3) / Real.log 2 ≤ Real.log (blue n ε) / Real.log 2 ∧
    Real.log (blue n ε) / Real.log 2 ≤ Real.log ((n:ℝ)^3) / Real.log 2 + 1 := by sorry

theorem smallIndices (n : ℕ) (h : 2 ≤ n) (hh : n ≤ 9)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (2:ℝ)^n < blue n ε := by sorry

theorem outerIndices (n : ℕ) (h : n = 1 ∨ 12 ≤ n) (hh : n ≤ 20)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    blue n ε < (2:ℝ)^n := by sorry

theorem switchingIndices (n : ℕ) (h : n = 10 ∨ n = 11) :
    blue n 0 < (2:ℝ)^n ∧ (2:ℝ)^n < blue n 1 := by sorry

theorem realEquality (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 20) :
    (∃ ε ∈ Set.Icc (0:ℝ) 1, blue n ε = (2:ℝ)^n) ↔ n = 10 ∨ n = 11 := by sorry

theorem stepCrossing :
    blue 10 0.02 < (2:ℝ)^10 ∧ (2:ℝ)^10 < blue 10 0.03 ∧
    blue 11 0.60 < (2:ℝ)^11 ∧ (2:ℝ)^11 < blue 11 0.61 := by sorry

theorem noGridEquality (n i : ℕ) (hn : 1 ≤ n) (hu : n ≤ 20) (hi : i ≤ 100) :
    blue n ((i:ℝ)/100) ≠ (2:ℝ)^n := by sorry

theorem doubling (ε : ℝ) (h : 0 < ε) :
    (1+ε) ^ (1 / (Real.log (1+ε) / Real.log 2)) = (2:ℝ) := by sorry

end Elastic.TheChart
end
end

@[expose] public section
noncomputable section
namespace Elastic.SpiralTable

def loggedSum (t : ℕ → ℝ) (z : ℝ) :=
  -(∑ j ∈ Finset.range 10, z^(j+1) / ((j:ℝ)+1) * t (j+1))

theorem growth (t : ℕ → ℝ) (hn : ∀ k, 1 ≤ k → k ≤ 10 → 0 ≤ t k) :
    loggedSum t 0.3 ≤ (3/2) * loggedSum t 0.2 := by sorry

theorem printedPairs (t : ℕ → ℝ) (hn : ∀ k, 1 ≤ k → k ≤ 10 → 0 ≤ t k)
    (u v : ℝ)
    (hp : (u = -5.106770 ∧ v = -5.781457) ∨
          (u = -5.109598 ∧ v = -5.784758) ∨
          (u = -5.114925 ∧ v = -5.790732)) :
    ¬ (|loggedSum t 0.2 - u| ≤ 0.0000005 ∧ |loggedSum t 0.3 - v| ≤ 0.0000005) := by sorry

theorem reportedErrors :
    (3.2:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (6.6:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (4.5:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (8.9:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (8.1:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) ∧
    (9.3:ℝ) * 10^(-8:ℤ) < 10^(-7:ℤ) := by sorry

theorem rmsOrder :
    (17.95:ℝ) < 18.92 ∧ (18.92:ℝ) < 20.63 ∧
    (17.74:ℝ) < 18.67 ∧ (18.67:ℝ) < 20.28 ∧
    (17.41:ℝ) < 18.31 ∧ (18.31:ℝ) < 19.90 := by sorry

theorem colourRange (r lo hi : ℝ) (hl : lo ≤ r) (hh : r ≤ hi) (hne : lo < hi) :
    0 ≤ (r-lo)/(hi-lo) ∧ (r-lo)/(hi-lo) ≤ 1 := by sorry

end Elastic.SpiralTable
end
end
