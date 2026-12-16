# Relative Entropy of Entanglement for Two Qubits

Lean 4 formalization of two results for Vienna Problem 8.

1. **Fixed integral.** For every two-qubit density operator, including rank-deficient inputs, an absolutely convergent integral over a fixed bounded region in 15 real dimensions gives a closest separable state. The relative entropy at that state equals the relative entropy of entanglement.
2. **Obstruction to finite expressions.** For an explicit rational family of full-rank two-qubit states with simple spectrum, every nonempty open subinterval of the parameter range `0 < u < 1/3` contains a point where the germ of the relative entropy of entanglement is outside every finite tower of the specified algebraic and Liouvillian operations, finite linear differential systems, and inversions of integrals on fixed algebraic curves.

Both statements are in [Solution.lean](Solution.lean).

## License and acknowledgment

The original code is under the [MIT License](LICENSE).

The two-qubit PPT sufficiency lemma reuses Lean code from Physical Superintelligence’s three-copy qutrit Werner-state formalization (Apache-2.0).

The vendored files in `ThreeCopyQutritWerner/` are from [upstream commit `e5dd29c`](https://github.com/physical-superintelligence/oqp-batch-2026/tree/e5dd29ca987a15c883f3a19a97372acf155b617c/oqp02-three-copy-werner/lean) and retain the upstream [license](ThreeCopyQutritWerner/LICENSE) and [notice](ThreeCopyQutritWerner/NOTICE).
