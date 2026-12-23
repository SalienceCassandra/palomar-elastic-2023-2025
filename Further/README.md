# Further results on Elastic Mathematics, 2023–2025

## Which multipliers distribute over all interval sums?

The October 6 transcript asks how distributivity should work with intervals. Two formulas appear in that transcript. Multiplying matching endpoints gives a coordinate identity. Using exact attainable sets instead leads to the following test.

For closed, nonempty real intervals A, B and C, one always has A(B+C) contained in AB+AC. Equality holds for **every** pair B,C exactly when A contains one point. If A is [l,u], choose B={1} and C={−1}. The left side is {0}. The right side contains u−l, since its two products can use different elements of A. Equality forces u=l. In the other direction there is only one multiplier and ordinary distributivity suffices.

The source raises the question. The quantified characterization is a separate derivation in this review. The parent project proves the correspondence between attainable product sets and the printed four-corner formula.

## Which four spirals meet together?

For positive a,b,c,d and respective exponential rates 0.5, 0.75, 1 and 1.25, a unique shared real parameter exists exactly when ac=b² and bd=c². Taking logarithms gives three consecutive equal differences. They all specify the same parameter, 4(log a−log b). This calculation leaves projected meetings on different turns open.

## Why does the slider matter?

The November 2024 display uses 2ⁿ and n³(1+ε sin(n/10)). Within n=1 through 20, equality for some real ε in [0,1] is possible precisely at n=10 or n=11. The two crossings lie strictly between adjacent hundredths. On the ideal grid from 0 through 1 in steps of 0.01, all 101 settings miss every equality. The fragment gives the step and maximum. The grid analysis takes zero as its lower bound. This says nothing about the computational cost of an algorithm.

## Scope

The review distinguishes the historical definitions from new consequences and counterexamples. The 38 statements address separately stated questions. No claim of historical priority, novelty of the classical interval laws or validity of an entire source manuscript is made.

The original manuscripts include incomplete text extraction. Interpretations of ambiguous arithmetic are explicitly separated. The four-arm result requires positive radii and one common real parameter. The chart analysis uses real sin and log, with an ideal grid at exact hundredths. The trace-table test assumes a common sequence of nonnegative trace powers at the two arguments for each pair. The physical and statistical examples test only the printed mathematical inferences.

Cassandra Gustafson directed the inquiry. OpenAI models supplied mathematical analysis, code, formalization and documentation. The source role distinguishes user, assistant and tool records. No independent human review is claimed. The repository licence concerns this new development and does not relicense private conversations.

## Statement guide

Every index below refers to the local [Challenge](Challenge.lean) and [Solution](Solution.lean). The root repository contains the licence. Select the project path `Further` for this comparison. The standard configuration and metadata in this folder use local paths.

### `OriginalArithmetic.endpoint_identities`

The equality of both ordered coordinates follows by the corresponding real law. It does not establish that the two computed products are in increasing order.

Source aaa2322b lines 249–249, aaa2322b lines 258–258, aaa2322b lines 279–279. Challenge line 32. Solution line 42.

### `OriginalArithmetic.endpoint_example`

For inputs [2,3] and [1,2] the matching endpoints give the printed sum [3,5] and product [2,6].

Source aaa2322b lines 289–317. Challenge line 36. Solution line 49.

### `OriginalArithmetic.distributive_inclusion`

Under the exact attainable-range semantics of the four-corner rule, A(B+C) lies inside AB+AC. On the left the same multiplier occurs in both terms. On the right the two multipliers may differ. This addresses a question in the passage.

Source aaa2322b lines 632–632. Challenge line 42. Solution line 57.

### `OriginalArithmetic.full_distributivity_iff`

For A=[l,u] the equality A(B+C)=AB+AC holds for every pair of closed real intervals B,C exactly when l=u. Using B=[1,1] and C=[−1,−1], the left is {0}, but the right contains u−l. A singleton multiplier restores equality. This is a new consequence of the recorded definitions.

Source aaa2322b lines 632–632. Challenge line 45. Solution line 63.

### `OriginalArithmetic.unique_output_test`

The condition under the heading only says that every input has exactly one output. The constant zero map satisfies that sentence but misses 1 and identifies 0 with 1. This refutes sufficiency of that sentence, without denying that bijectivity may be postulated independently.

Source aaa2fa71 lines 34–37. Challenge line 51. Solution line 88.

### `OriginalArithmetic.single_output`

Within the preceding single-valued function definition, two distinct outputs for the same input are impossible. A relation with several values or several limiting values would be a separate interpretation.

Source aaa2fa71 lines 49–50. Challenge line 54. Solution line 97.

### `OriginalArithmetic.transported_laws_iff`

Assume the bijectivity named in the heading. The extraction drops operation symbols, but its prose distinguishes addition from multiplication. Both preservation laws hold precisely when each operation takes preimages under EN, uses the real operation and maps the result forward.

Source aaa2fa71 lines 38–42. Challenge line 57. Solution line 104.

### `OriginalArithmetic.real_arithmetic_dichotomy`

Taking the operations on both sides to be ordinary real operations forces EN to be identically zero or the identity. This diagnostic concerns only that interpretation of the earlier extraction. The two operations on a separate elastic codomain need not be the usual real operations. A nonzero map under the ordinary operations preserves one, giving a real ring endomorphism. The zero branch is excluded by bijectivity.

Source 5091a1bc lines 1–1, 9a8eef42 lines 10–11. Challenge line 63. Solution line 124.

### `OriginalArithmetic.difference_law`

For a real-valued EN satisfying the printed addition law, apply it to x−y and y and subtract EN(y).

Source 9a8eef42 lines 12–12. Challenge line 68. Solution line 145.

### `OriginalArithmetic.displayed_quadratic`

Taking its decimals exactly gives 0.0002(x−25)²+0.865. The minimum is 0.865, attained only at 25. This checks the polynomial itself.

Source de0cf5b7 lines 35–35. Challenge line 72. Solution line 153.

### `OriginalSpirals.equal_radius_iff`

For positive initial radii at a common real parameter, equality of radii is equivalent to equality of log radius plus growth rate times parameter. This is an invertible calculation.

Source 76fa73e7 lines 11–11. Challenge line 86. Solution line 184.

### `OriginalSpirals.four_at_one_parameter`

The individual lines contain OCR damage. The diagnostic uses the explicit final exponential law and the four readable rates 0.5, 0.75, 1.0 and 1.25. For positive initial radii a,b,c,d, equal radii at a common real t require equal adjacent log differences and t=4(log a−log b), which also suffice.

Source 76fa73e7 lines 6–11. Challenge line 90. Solution line 196.

### `OriginalSpirals.four_intersection_criterion`

For the same reading a unique shared real parameter exists exactly when ac=b² and bd=c². The text leaves initial radii free. This does not assert simultaneous meeting for any particular plot or test intersections at unequal turn parameters.

Source 76fa73e7 lines 6–11. Challenge line 99. Solution line 208.

### `OriginalSpirals.first_law_consequence`

For differentiable real functions of real time, the printed derivative equality makes E_C−W constant. No particular algorithmic energy or work has been supplied or verified.

Source cf607ffb lines 1–1, 7245c837 lines 1–1. Challenge line 106. Solution line 230.

### `OriginalSpirals.second_law_consequence`

For differentiable real entropy on the real line, the derivative sign implies monotonicity. The sign itself remains a conjecture about the intended dynamics.

Source cf607ffb lines 1–1, 7245c837 lines 1–1. Challenge line 110. Solution line 242.

### `Elastic.FurtherReadings.all_products_equivalent`

The definition quantifies over every pair. Choose b=e and use the right identity. Then a≈e for every a. Symmetry and transitivity imply a≈b for all a,b. Conversely this one-class relation satisfies the formula. The carrier itself can have many elements.

Source 736fe667 lines 8–16. Challenge line 121. Solution line 256.

### `Elastic.FurtherReadings.branches_agree`

As two real alternatives, δ+ω and δ−ω agree exactly at ω=0. A set-valued distance or a specified choice of sign would be additional structure.

Source 736fe667 lines 27–30. Challenge line 125. Solution line 267.

### `Elastic.FurtherReadings.unobserved_successor`

No finite initial segment forces the next value of an unrestricted sequence. Keep all values up to n+1 and choose the next value one larger than the predicted sum. This identifies the unproved extension in the speculative proof.

Source 02b3912b lines 34–44. Challenge line 127. Solution line 272.

### `Elastic.FurtherReadings.parameter_independent`

Under the displayed recurrence, any two parameter choices sharing the initial two terms give identical sequences, by induction. This is conditional. The source assumes the recurrence and supplies no argument from observed geometry that establishes it.

Source e2b1a009 lines 32–38. Challenge line 130. Solution line 282.

### `Elastic.FurtherReadings.pointwise_bound`

The constant can depend on the motive and the index. If the displayed quantity has a finite real value, the maximum of one and that value proves this scalar bound for each pair. This gives no uniform bound or existence result for the underlying arithmetic objects.

Source 8ad98fbb lines 25–29. Challenge line 135. Solution line 296.

### `Elastic.FurtherReadings.free_offset`

The printed equation compares gradients. In one real dimension, if C has derivative d, the function kC plus a constant has derivative kd and can take any prescribed value at the selected point. A value or boundary condition is required to fix the constant. This tests the inference from gradients only.

Source 4b4e9de1 lines 27–33. Challenge line 138. Solution line 302.

### `Elastic.TheChart.zeroSetting`

The initial slider value ε=0 on line 9 gives n³ for every input. It does not recover either of the other growth laws.

Source 650b0294 lines 20–22. Challenge line 153. Solution line 320.

### `Elastic.TheChart.phase`

For each integer n from 1 through 20, n/10 lies strictly between zero and π. Every displayed sine factor is positive.

Source 650b0294 lines 14–14. Challenge line 155. Solution line 329.

### `Elastic.TheChart.envelope`

On 1≤n≤20 and 0≤ε≤1, the blue value before logarithmic display lies in [n³,2n³]. The check uses exact real arithmetic.

Source 650b0294 lines 21–22. Challenge line 158. Solution line 335.

### `Elastic.TheChart.strictlyRises`

Increasing ε strictly raises the blue input at each of the twenty listed integer n. No monotonicity for n beyond the plotted range is claimed.

Source 650b0294 lines 14–14. Challenge line 162. Solution line 345.

### `Elastic.TheChart.logarithmicBand`

For 0≤ε≤1 the ordinate lies between log₂(n³) and log₂(n³)+1. The conversion uses the ratio of natural logarithms.

Source 650b0294 lines 25–27. Challenge line 165. Solution line 353.

### `Elastic.TheChart.smallIndices`

At every ε in [0,1], the blue input is strictly above 2ⁿ on these eight indices.

Source 650b0294 lines 20–22. Challenge line 170. Solution line 368.

### `Elastic.TheChart.outerIndices`

At every ε in [0,1], the blue input is strictly below 2ⁿ at these ten indices.

Source 650b0294 lines 20–22. Challenge line 174. Solution line 374.

### `Elastic.TheChart.switchingIndices`

At n=10 and n=11, the blue input starts below 2ⁿ and ends above it as ε goes from zero to one.

Source 650b0294 lines 20–22. Challenge line 178. Solution line 386.

### `Elastic.TheChart.realEquality`

With ε free to vary over the real interval [0,1], equality occurs for some ε exactly at n=10 or 11. This continuous parameter is a separate diagnostic from the actual step size.

Source 650b0294 lines 20–22. Challenge line 181. Solution line 394.

### `Elastic.TheChart.stepCrossing`

For n=10, the order reverses between ε=0.02 and 0.03. For n=11, it reverses between 0.60 and 0.61. All four inequalities are strict.

Source 650b0294 lines 80–84. Challenge line 184. Solution line 424.

### `Elastic.TheChart.noGridEquality`

Among all 20×101 combinations with ε=i/100 and i from 0 through 100, no blue input equals 2ⁿ. This concerns exact data values, independent of drawn interpolation and pixel resolution.

Source 650b0294 lines 80–84. Challenge line 188. Solution line 431.

### `Elastic.TheChart.doubling`

For positive ε₀ the printed critical time gives (1+ε₀) raised to n_c equal to 2. The exponent is real and need not be an integer. The base-two logarithm is the quotient of natural logs.

Source d6f37c2f lines 4–4. Challenge line 191. Solution line 452.

### `Elastic.SpiralTable.growth`

When every trace power through degree ten is nonnegative, each term of the magnitude at 0.3 is at least 1.5 times its value at 0.2. This explicitly conditional check uses the same operator at both arguments.

Source b0019f07 lines 55–60. Challenge line 205. Solution line 471.

### `Elastic.SpiralTable.printedPairs`

For nonnegative trace powers, these two series_RHS values cannot both be correct for a common operator, even allowing half a unit in the sixth decimal. This tests that hypothesis and the assistant table, without asserting that the original matrix has been recovered.

Source b0019f07 lines 18–19, b0019f07 lines 24–25, b0019f07 lines 30–31. Challenge line 208. Solution line 489.

### `Elastic.SpiralTable.reportedErrors`

Each of the six printed abs_diff numbers in lines 18–31 is below 10⁻⁷. This verifies the comparisons only. It cannot authenticate the six underlying computations.

Source b0019f07 lines 60–60. Challenge line 215. Solution line 499.

### `Elastic.SpiralTable.rmsOrder`

In the three printed groups the RMSE entries strictly decrease from σ=0.6 to 1.0 and again to 1.4. This checks the ordering of table entries, without recovering the observations.

Source b0019f07 lines 70–71. Challenge line 223. Solution line 507.

### `Elastic.SpiralTable.colourRange`

For an observed value between distinct extrema the fraction lies in [0,1]. A constant array has zero denominator. The formula supplies no fallback for that case.

Source fc4a83da lines 4–4. Challenge line 228. Solution line 512.
