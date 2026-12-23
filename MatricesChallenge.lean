module
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Elastic Mathematics / finite matrix claims and perturbations

Finite matrix tests include identities, singularity, uniqueness and rank. The counterexamples
specify a dimension and show why a proposed implication needs additional hypotheses.

The examples test the exact algebraic conditions written in each statement. They do not
establish instability or failure of properly specified numerical algorithms.
-/

@[expose] public section
noncomputable section

namespace Source23
open Set

/-- Trace from eigenvalues. -/
theorem trace_and_determinant {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [IsAlgClosed K] (A : Matrix n n K) :
    A.charpoly.roots.sum = A.trace ∧ A.charpoly.roots.prod = A.det := by
  sorry

/-- Determinant of a sum. -/
theorem determinant_sum (δ : ℝ) (hd : 0 ≤ δ) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      δ < |(A+B).det - (A.det + B.det)| := by
  sorry

/-- Exact inverse of an invertible realization. -/
theorem det_and_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : IsUnit A.det) : A * A⁻¹ = 1 := by
  sorry

/-- Residual null set. -/
theorem residual_null :
    let E := {x : ℝ | |1*x| ≤ 1}
    (1:ℝ) ∈ E ∧ (1:ℝ) + 1 ∉ E := by
  sorry

/-- Projection residual. -/
theorem projection_failure :
    ∃ x p q : ℝ, |x-p| ≤ 1 ∧ |x-q| ≤ 1 ∧ p ≠ q ∧ |x-p| > |x-q| := by
  sorry

/-- Cholesky uniqueness with residual. -/
theorem cholesky_failure :
    ∃ a x y δ : ℝ, 0 < a ∧ 0 < x ∧ 0 < y ∧ 0 < δ ∧
      |a - x*x| ≤ δ ∧ |a - y*y| ≤ δ ∧ x ≠ y := by
  sorry

/-- Cholesky necessity with residual. -/
theorem cholesky_necessity_failure :
    ∃ a x δ : ℝ, ¬ 0 < a ∧ 0 < x ∧ 0 < δ ∧ |a-x*x| ≤ δ := by
  sorry

/-- Entrywise eigenvalue step. -/
theorem equality_spectrum_failure :
    ∃ EN : ℝ → ℝ, Function.Bijective EN ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := 0
      (A - (0:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      ((A.map EN) - (EN 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
  sorry

/-- QR convergence. -/
theorem qr_iteration_failure :
    ∃ A Q R : Matrix (Fin 2) (Fin 2) ℝ,
      A.transpose = A ∧ Q.transpose * Q = 1 ∧ R = 1 ∧ A = Q*R ∧ R*Q = A ∧
      A 0 0 = 0 ∧ A 1 1 = 0 ∧ A.det ≠ 0 := by
  sorry

/-- Dominant eigenvalue convergence. -/
theorem power_axis :
    let f := fun p : ℝ × ℝ =>
      let n := Real.sqrt ((2*p.1)^2 + p.2^2);
      (2*p.1 / n,p.2 / n)
    ∀ k : ℕ, f^[k] (0,1) = (0,1) ∧
      let z := f^[k] (0,1);
      2*z.1^2 + z.2^2 ≠ 2 := by
  sorry

/-- Proposition 6.2, determinant. -/
theorem determinant_failure :
    ∃ (EN : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      Function.Bijective EN ∧ (A.map EN).det ≠ EN A.det := by
  sorry

/-- Elastic Cramer rule. -/
theorem cramer_failure :
    ∃ (EN : ℝ → ℝ) (a b : ℝ), Function.Bijective EN ∧ a ≠ 0 ∧ EN a ≠ 0 ∧
      a*(EN b / EN a) ≠ b := by
  sorry

/-- Rank variation. -/
theorem rank_varies :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ,
      (∀ i j, A i j ∈ Icc (-1:ℝ) 1 ∧ B i j ∈ Icc (-1:ℝ) 1) ∧ A.rank ≠ B.rank := by
  sorry

/-- Transpose identity. -/
theorem transpose_product {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (A*B).transpose = B.transpose * A.transpose := by
  sorry

/-- Product of determinants. -/
theorem determinant_product {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    (A*B).det = A.det * B.det := by
  sorry

/-- Determinant condition inside the proof. -/
theorem determinant_guard {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ)
    (δ : ℝ) (h : |B.det - A.det| ≤ δ) (hδ : δ < |A.det|) : IsUnit B := by
  sorry

/-- Invertibility of every perturbation. -/
theorem singular_perturbation :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ, IsUnit A ∧
      (∀ i j, B i j ∈ Icc (A i j - 1) (A i j + 1)) ∧ ¬ IsUnit B := by
  sorry

/-- Same orthogonality tolerance. -/
theorem orthogonality_failure :
    ∃ a b d : ℝ, a*a=1 ∧ 0 < d ∧ |b-a| ≤ d ∧ ¬ |b*b-1| ≤ d := by
  sorry

/-- First perturbed transpose step. -/
theorem transpose_step_failure :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).transpose ≠ A * B.transpose := by
  sorry

/-- QR uniqueness. -/
theorem qr_failure :
    ∃ a q r q' r' : ℝ, a ≠ 0 ∧ q*q=1 ∧ q'*q'=1 ∧ q*r=a ∧ q'*r'=a ∧ q ≠ q' := by
  sorry

/-- LU necessity. -/
theorem lu_existence_failure : ∃ a l u : ℝ, l = 1 ∧ l*u=a ∧ a=0 := by
  sorry

/-- LU uniqueness with the stated residual. -/
theorem lu_unique_failure :
    ∃ a l u v d : ℝ, a ≠ 0 ∧ l = 1 ∧ 0 < d ∧ |a-l*u| ≤ d ∧ |a-l*v| ≤ d ∧ u ≠ v := by
  sorry

/-- Product rank. -/
theorem product_rank {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A*B).rank ≤ min A.rank B.rank := by
  sorry

end Source23

end
end
