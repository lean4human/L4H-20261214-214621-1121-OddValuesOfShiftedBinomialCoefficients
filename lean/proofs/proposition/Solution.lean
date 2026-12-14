import Target

theorem e1121_ratio (k : ℕ) :
    3 * Nat.choose (3 * k + 2) (k + 1) = 2 * Nat.choose (3 * k + 3) (k + 1) := by
  have h := Nat.choose_mul_succ_eq (3 * k + 2) (k + 1)
  have e1 : 3 * k + 2 + 1 = 3 * k + 3 := by omega
  have e2 : 3 * k + 2 + 1 - (k + 1) = 2 * k + 2 := by omega
  rw [e1, e2] at h
  have h3 : (k + 1) * (3 * Nat.choose (3 * k + 2) (k + 1)) =
      (k + 1) * (2 * Nat.choose (3 * k + 3) (k + 1)) := by
    calc (k + 1) * (3 * Nat.choose (3 * k + 2) (k + 1))
        = Nat.choose (3 * k + 2) (k + 1) * (3 * k + 3) := by ring
      _ = Nat.choose (3 * k + 3) (k + 1) * (2 * k + 2) := h
      _ = (k + 1) * (2 * Nat.choose (3 * k + 3) (k + 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h3

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨n, hn, -, -, hodd⟩ := h 3 1 (-1) 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  have e1 : Int.toNat (3 * ((k : ℤ) + 1) + -1) = 3 * k + 2 := by omega
  have e2 : Int.toNat (1 * ((k : ℤ) + 1) + 0) = k + 1 := by omega
  rw [e1, e2] at hodd
  have := e1121_ratio k
  omega
