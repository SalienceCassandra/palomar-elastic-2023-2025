module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Set.NAry
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Elastic Mathematics: arithmetic of pairs, interval ranges and attainable values

Three arithmetic rules from October 2023 are examined separately. The real pair operations fail
associativity on legal inputs. Multiplying matching endpoints can reverse order for negative
intervals. Four-corner multiplication gives the exact attainable interval, commutes and
associates. A related theorem identifies all attainable values at fixed time for a scalar
differential equation with a common initial value and a constant coefficient chosen from a
closed interval.

The pair results use the printed reading after each operation. All interval statements
requiring order have explicit hypotheses. The scalar ODE fixes one real coefficient per
trajectory. No theorem about arbitrary variable coefficients, statistical independence or
machine rounding is claimed.
-/

@[expose] public section
noncomputable section

namespace Archive.Pair

/-- A state contains two real numbers, the base and its elasticity. -/
abbrev State := ℝ × ℝ

/-- A state is admissible precisely when its elasticity lies in the closed unit interval. -/
def ok (x : State) : Prop := 0 ≤ x.2 ∧ x.2 ≤ 1

/-- Read a state by multiplying its base by one plus its elasticity. -/
def V (x : State) := x.1 * (1 + x.2)

/-- Add the readings to form the new base. Add the elasticities without clipping. -/
def add (x y : State) : State := (V x + V y, x.2 + y.2)

/-- Multiply the readings to form the new base. Multiply the elasticities. -/
def mul (x y : State) : State := (V x * V y, x.2 * y.2)

/-- Associativity tested only when inputs and both entire evaluation trees are admissible. -/
def AssocOnLegal (op : State → State → State) : Prop :=
  ∀ x y z : State, ok x → ok y → ok z →
    ok (op x y) → ok (op y z) →
    ok (op (op x y) z) → ok (op x (op y z)) →
    op (op x y) z = op x (op y z)

/-- The proposed pair sum commutes as an equality of ordered pairs. -/
theorem addition_commutes (x y : State) : add x y = add y x := by
  sorry

/-- The proposed pair product commutes as an equality of ordered pairs. -/
theorem multiplication_commutes (x y : State) : mul x y = mul y x := by
  sorry

/-- Among legal operands the sum is legal exactly when the two elasticities sum to at most
one. -/
theorem addition_domain (x y : State) (hx : ok x) (hy : ok y) :
    ok (add x y) ↔ x.2 + y.2 ≤ 1 := by
  sorry

/-- Addition fails closure on the specified domain. Two elasticities equal to one suffice. -/
theorem addition_not_closed : ¬ ∀ x y : State, ok x → ok y → ok (add x y) := by
  sorry

/-- A product of legal inputs remains legal. -/
theorem multiplication_closed (x y : State) (hx : ok x) (hy : ok y) :
    ok (mul x y) := by
  sorry

/-- Regrouping can change the sum even when both groupings are legal throughout. -/
theorem addition_associativity_refuted : ¬ AssocOnLegal add := by
  sorry

/-- Regrouping can change the product even when both groupings are legal throughout. -/
theorem multiplication_associativity_refuted : ¬ AssocOnLegal mul := by
  sorry

/-- One triple gives four exact outcomes witnessing the failures of the two laws. -/
theorem both_groupings :
    let x : State := (2,1/10)
    let y : State := (3,2/10)
    let z : State := (5,3/10)
    add (add x y) z = (1404/100, 6/10) ∧
    add x (add y z) = (1735/100, 6/10) ∧
    mul (mul x y) z = (525096/10000, 6/1000) ∧
    mul x (mul y z) = (545688/10000, 6/1000) := by
  sorry

end Archive.Pair

namespace Source23
open Set

/-- The endpoint formula for summing two pairs of real numbers. -/
def plus (x y : ℝ × ℝ) := (x.1+y.1,x.2+y.2)

/-- Multiply lower endpoints together and upper endpoints together, with no reordering. -/
def paired (x y : ℝ × ℝ) := (x.1*y.1,x.2*y.2)

/-- Without imposing an interval interpretation, coordinatewise addition commutes and
associates, and matching-endpoint multiplication distributes over it. -/
theorem early_rules (a b c : ℝ × ℝ) :
    plus a (plus b c) = plus (plus a b) c ∧ plus a b = plus b a ∧
    paired a (plus b c) = plus (paired a b) (paired a c) := by
  sorry

/-- Two ordered intervals can have a reversed pair of matching endpoint products. -/
theorem paired_is_not_closed :
    ¬ ∀ a b : ℝ × ℝ, a.1 ≤ a.2 → b.1 ≤ b.2 → (paired a b).1 ≤ (paired a b).2 := by
  sorry

end Source23

namespace Elastic.RealRanges

/-- The lower endpoint is the sum of lower endpoints and likewise for upper endpoints. -/
def sum (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 + b.1, a.2 + b.2)

/-- The lower and upper endpoints are the extreme values of the four corner products. -/
def product (a b : ℝ × ℝ) : ℝ × ℝ :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))

/-- With ordered inputs the sum and four-corner product remain ordered. Both intervals
coincide with their full sets of attained values. -/
theorem real_interval_ranges (a b : ℝ × ℝ) (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) :
    (sum a b).1 ≤ (sum a b).2 ∧ (product a b).1 ≤ (product a b).2 ∧
    Set.Icc (sum a b).1 (sum a b).2 =
      Set.image2 (· + ·) (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) ∧
    Set.Icc (product a b).1 (product a b).2 =
      Set.image2 (· * ·) (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) := by
  sorry

/-- Sum and four-corner product commute and associate on ordered closed real intervals. -/
theorem real_interval_laws (a b c : ℝ × ℝ)
    (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) (hc : c.1 ≤ c.2) :
    sum a b = sum b a ∧ product a b = product b a ∧
    sum a (sum b c) = sum (sum a b) c ∧
    product a (product b c) = product (product a b) c := by
  sorry

/-- For intervals in the unit interval the matching endpoints give the exact numerical product
range. No probability model is assumed. -/
theorem probability_product (a b : ℝ × ℝ)
    (ha : 0 ≤ a.1) (ha' : a.1 ≤ a.2) (ha'' : a.2 ≤ 1)
    (hb : 0 ≤ b.1) (hb' : b.1 ≤ b.2) (hb'' : b.2 ≤ 1) :
    product a b = (a.1*b.1, a.2*b.2) ∧
    Set.Icc (a.1*b.1) (a.2*b.2) ⊆ Set.Icc (0:ℝ) 1 ∧
    Set.Icc (a.1*b.1) (a.2*b.2) =
      Set.image2 (· * ·) (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) := by
  sorry

end Elastic.RealRanges

namespace Archive.ODE

/-- The unique real solution of the scalar constant-coefficient equation with a fixed initial
value is the corresponding exponential trajectory. -/
theorem solution_iff (k y₀ : ℝ) (y : ℝ → ℝ) :
    (y 0 = y₀ ∧ ∀ t, HasDerivAt y (k * y t) t) ↔
    ∀ t, y t = y₀ * Real.exp (k*t) := by
  sorry

/-- The two extremal coefficients bound each trajectory at every time, with explicit minimum
and maximum to account for signs. -/
theorem endpoint_bounds (lo hi k y₀ t : ℝ) (hlo : lo ≤ k) (hhi : k ≤ hi)
    (y : ℝ → ℝ) (h₀ : y 0 = y₀) (h : ∀ s, HasDerivAt y (k * y s) s) :
    min (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) ≤ y t ∧
    y t ≤ max (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) := by
  sorry

/-- A real value is attained at the specified time by a constant coefficient in the interval
exactly when it lies between the two endpoint solutions. -/
theorem attainable_iff (lo hi y₀ t z : ℝ) (hab : lo ≤ hi) :
    (∃ k ∈ Set.Icc lo hi, ∃ y : ℝ → ℝ,
      y 0 = y₀ ∧ (∀ s, HasDerivAt y (k * y s) s) ∧ y t = z) ↔
    min (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) ≤ z ∧
    z ≤ max (y₀ * Real.exp (lo*t)) (y₀ * Real.exp (hi*t)) := by
  sorry

end Archive.ODE

end
end
