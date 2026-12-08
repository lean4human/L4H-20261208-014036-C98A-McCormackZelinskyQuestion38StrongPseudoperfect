import Mathlib

open scoped BigOperators

/-- A positive integer is pseudoperfect if some set of proper divisors sums to it. -/
def q38Pseudoperfect (N : ℕ) : Prop :=
  ∃ S₀ : Finset ℕ, S₀ ⊆ N.properDivisors ∧ ∑ d ∈ S₀, d = N

/-- Strong pseudoperfection as in McCormack–Zelinsky, arXiv:2312.11661v4, §4. -/
def q38StronglyPseudoperfect (N : ℕ) : Prop :=
  0 < N ∧ q38Pseudoperfect N ∧
    ∃ S₁ : Finset ℕ, S₁ ⊆ N.divisors ∧
      (∀ d ∈ N.divisors, d ∈ S₁ ↔ N / d ∈ S₁) ∧ ∑ d ∈ S₁, d = 2 * N

/-- Question 38, with zero included among the exponents. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, q38StronglyPseudoperfect (60 * 2 ^ n)
