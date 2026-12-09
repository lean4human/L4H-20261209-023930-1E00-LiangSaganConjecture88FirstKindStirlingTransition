import Mathlib.Combinatorics.Enumerative.Stirling

/-- Liang–Sagan Conjecture 8.8, with center indices starting at one. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, ∃ N : Int, ∀ n : ℕ, 1 ≤ n →
    ((n : Int) < N →
      Nat.stirlingFirst (n - 1) k * Nat.stirlingFirst (n + 1) k ≤ Nat.stirlingFirst n k ^ 2) ∧
    (N ≤ (n : Int) →
      Nat.stirlingFirst n k ^ 2 ≤ Nat.stirlingFirst (n - 1) k * Nat.stirlingFirst (n + 1) k)
