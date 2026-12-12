import StanleyZanello.Basic

namespace StanleyZanello

theorem d_below (k L : ℕ) {j : ℤ} (hj : j < 0) : d k L j = 0 := by
  rw [d, below _ _ hj, below _ _ (by omega), sub_zero]

theorem one_row (L : ℕ) (j : ℤ) :
    G 1 L j = if 0 ≤ j ∧ j ≤ L then 1 else 0 := by
  induction L generalizing j with
  | zero => simp [G, unitCoeff]; split_ifs <;> omega
  | succ L ih =>
    rw [pascal 0, ih]
    simp only [G, unitCoeff, Nat.cast_zero, Nat.cast_succ]
    split_ifs <;> omega

theorem d_one (L : ℕ) (j : ℤ) :
    d 1 L j = unitCoeff j - unitCoeff (j-L-1) := by
  simp only [d, one_row, unitCoeff]
  split_ifs <;> omega

theorem low (k L : ℕ) {j : ℤ} (hj : j ≤ L) :
    d (k+1) L j = d k L j + d (k+1) L (j-k-1) := by
  have a := d_stride k L j
  rw [d_below k L (j := j-L-k-1) (by omega)] at a
  omega

theorem two_left (L : ℕ) {j : ℤ} (hj : j ≤ L) :
    G 2 L j = if j < 0 then 0 else j / 2 + 1 := by
  by_cases hn : j < 0
  · rw [if_pos hn, below _ _ hn]
  rw [if_neg hn]
  have a := stride 1 L j
  rw [one_row, one_row] at a
  norm_num at a
  by_cases h : j-1-1 < 0
  · rw [below 2 L h] at a
    split_ifs at a <;> omega
  have b := two_left L (j := j-1-1) (by omega)
  rw [b] at a
  split_ifs at a <;> omega
termination_by j.toNat
decreasing_by omega

theorem two_d (L : ℕ) {j : ℤ} (hj : j ≤ L) :
    d 2 L j = if 0 ≤ j ∧ j % 2 = 0 then 1 else 0 := by
  rw [d, two_left L hj, two_left L (by omega)]
  split_ifs <;> omega

theorem d_two_bound (L : ℕ) (j : ℤ) : |d 2 L j| ≤ 1 := by
  by_cases hj : j ≤ L
  · rw [two_d L hj, abs_le]; split <;> omega
  have a := reflect 2 L (2*L-j+1)
  norm_num at a
  rw [show 2*(L : ℤ)-(2*L-j+1)+1 = j by ring, two_d L (j := 2*L-j+1) (by omega)] at a
  rw [a, abs_le]
  split <;> omega

theorem d_pos_low (k L : ℕ) (hk : 1 ≤ k) {j : ℤ} (hj : j ≤ L) : 0 ≤ d k L j := by
  by_cases hn : j < 0
  · rw [d_below _ _ hn]
  match hmatch : k with
  | 0 => omega
  | 1 => rw [d_one]; unfold unitCoeff; split_ifs <;> omega
  | k+2 =>
    rw [low (k+1) L hj]
    exact add_nonneg (d_pos_low _ _ (by omega) hj)
      (d_pos_low (k+2) L (by omega) (by omega))
termination_by (k, (j+1).toNat)
decreasing_by
  all_goals
    simp_wf
    first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

theorem low_step (s k L : ℕ) (hs : 2 ≤ s) (hk : s ≤ k)
    {j : ℤ} (hj : j ≤ L) : d k L (j-s) ≤ d k L j := by
  by_cases hn : j < 0
  · rw [d_below _ _ hn, d_below _ _ (by omega)]
  match hmatch : k with
  | 0 => omega
  | k+1 =>
    by_cases he : s = k+1
    · subst s
      rw [low k L hj, show j - ((k+1 : ℕ) : ℤ) = j-k-1 by omega]
      exact le_add_of_nonneg_left (d_pos_low k L (by omega) hj)
    rw [low k L hj, low k L (j := j-s) (by omega),
        show j-s-k-1 = j-k-1-s by ring]
    exact add_le_add (low_step s k L hs (by omega) hj)
      (low_step s (k+1) L hs hk (by omega))
termination_by (k, (j+1).toNat)
decreasing_by
  all_goals
    simp_wf
    first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

theorem low_shift (k L : ℕ) (hk : 3 ≤ k) (h : ℕ) (hh : h ≠ 1)
    {j : ℤ} (hj : j ≤ L) : d k L (j-h) ≤ d k L j := by
  match h with
  | 0 => simp
  | 1 => omega
  | 2 => exact low_step 2 k L (by omega) (by omega) hj
  | 3 => exact low_step 3 k L (by omega) hk hj
  | h+4 =>
    rw [show j - ((h+4 : ℕ) : ℤ) = j - (2 : ℕ) - ((h+2 : ℕ) : ℤ) by omega]
    exact le_trans (low_shift k L hk (h+2) (by omega) (by omega))
      (low_step 2 k L (by omega) (by omega) hj)

theorem low_stable (k L B : ℕ) {j : ℤ} (hj : j ≤ L) (hb : j ≤ B) :
    G k L j = G k B j := by
  have step (n : ℕ) (hn : j ≤ n) : G k (n+1) j = G k n j := by
    cases k with
    | zero => simp [G]
    | succ k => rw [pascal', below k _ (by omega), zero_add]
  have extend (n t : ℕ) (hn : j ≤ n) : G k (n+t) j = G k n j := by
    induction t with
    | zero => rfl
    | succ t ih => rw [← Nat.add_assoc, step _ (by omega), ih]
  rw [← extend L B hj, Nat.add_comm, extend B L hb]

theorem edge (r L B h : ℕ) (hr : 3 ≤ r) (hh : h ≠ 1)
    (hc : 2*(h : ℤ) + r * (B : ℤ) = ((r : ℤ)+2)*L)
    {j : ℤ} (hj : j ≤ L) : d r B (j-h) ≤ d (r+2) L j := by
  by_cases hn : j < h
  · rw [d_below _ _ (by omega)]
    exact d_pos_low _ _ (by omega) hj
  have hb : j ≤ B := by
    by_contra! hlt
    have := mul_lt_mul_of_pos_left hlt (show 0 < (r : ℤ) by omega)
    nlinarith
  have same : d r B (j-h) = d r L (j-h) := by
    unfold d
    rw [low_stable r B L (j := j-h) (by omega) (by omega),
        low_stable r B L (j := j-h-1) (by omega) (by omega)]
  rw [same, low (r+1) L hj, low r L hj]
  exact le_trans (low_shift r L hr h hh hj)
    (le_trans (le_add_of_nonneg_right (d_pos_low (r+1) L (by omega) (by omega)))
      (le_add_of_nonneg_right (d_pos_low (r+2) L (by omega) (by omega))))

end StanleyZanello
