import OMAReductions.R_oeis_a394227_R1

-- One fixed witness works simultaneously for every bound in H1.
theorem OMA.solution : OMA.R_oeis_a394227_R1.H1 := by
  let n : ℕ := 322236222362262362223323262222336
  -- Nat.digits places the units digit first.
  let ds : List ℕ := [6, 3, 3, 2, 2, 2, 2, 6, 2, 3, 2,
    3, 3, 2, 2, 2, 6, 3, 2, 6, 2, 2, 6, 3, 2, 2, 2, 6, 3, 2, 2, 2, 3]
  have val : Nat.ofDigits 10 ds = n := by decide
  have digits : Nat.digits 10 n = ds := by
    rw [← val]
    apply Nat.digits_ofDigits 10 (by decide)
    · decide
    · intro _
      change (3 : ℕ) ≠ 0
      decide
  intro B hB
  refine ⟨n, lt_of_le_of_lt hB (by decide : 10 ^ 19 < n), ?_⟩
  unfold OMA.S_oeis_a394227.T
  rw [digits]
  exact ⟨by decide, by decide, ⟨1338553212984545303, by decide⟩⟩
