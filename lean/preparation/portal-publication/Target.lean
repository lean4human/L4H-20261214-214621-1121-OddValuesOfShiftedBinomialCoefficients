import Mathlib

def wishpool_target_prop : Prop :=
  ∀ a b α β : ℤ, 0 < b → b < a → a % 2 = 1 →
    ∃ n : ℤ, 0 < n ∧
      0 ≤ b * n + β ∧
      b * n + β ≤ a * n + α ∧
      Nat.choose (Int.toNat (a * n + α)) (Int.toNat (b * n + β)) % 2 = 1
