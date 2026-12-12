import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Integer-indexed coefficients, extended by zero on both sides. -/
namespace StanleyZanello

def unitCoeff (j : ℤ) : ℤ := if j = 0 then 1 else 0

/-- Coefficient of q^j in the Gaussian polynomial of a k by L rectangle. -/
def G : ℕ → ℕ → ℤ → ℤ
  | 0, _, j => unitCoeff j
  | _ + 1, 0, j => unitCoeff j
  | k + 1, L + 1, j => G k (L+1) j + G (k+1) L (j - (k+1 : ℕ))
termination_by k L _ => k + L

theorem pascal (k L : ℕ) (j : ℤ) :
    G (k+1) (L+1) j = G k (L+1) j + G (k+1) L (j - k - 1) := by
  rw [G, show j - ((k+1 : ℕ) : ℤ) = j - k - 1 by omega]

theorem pascal' (k L : ℕ) (j : ℤ) :
    G (k+1) (L+1) j = G k (L+1) (j - L - 1) + G (k+1) L j := by
  induction k generalizing L j with
  | zero =>
    induction L generalizing j with
    | zero => simp [pascal, G, add_comm]
    | succ L ih =>
      rw [pascal, ih (j - ((0 : ℕ) : ℤ) - 1), pascal 0 L j]
      simp only [G, Nat.cast_zero, Nat.cast_succ, sub_zero]
      rw [show j - 1 - L - 1 = j - (L + 1) - 1 by ring]
      ring
  | succ k prev =>
    induction L generalizing j with
    | zero =>
      rw [pascal, prev 0 j, pascal k 0 (j - ((0 : ℕ) : ℤ) - 1)]
      simp only [G, Nat.cast_succ, Nat.cast_zero, sub_zero]
      rw [show j - (k + 1) - 1 = j - 1 - k - 1 by ring]
      ring
    | succ L ih =>
      rw [pascal, prev (L+1) j, ih, pascal k (L+1), pascal (k+1) L j]
      push_cast
      rw [show j - (k + 1) - 1 - L - 1 = j - (L + 1) - 1 - k - 1 by ring]
      ring

/-- Removing the last factor in the product gives this coefficient identity. -/
theorem stride (k L : ℕ) (j : ℤ) :
    G (k+1) L j - G (k+1) L (j-k-1) =
    G k L j - G k L (j-L-k-1) := by
  cases L with
  | zero => cases k <;> simp [G]
  | succ L =>
    rw [pascal k L j, pascal' k L (j-k-1)]
    push_cast
    rw [show j-k-1-L-1 = j-(L+1)-k-1 by ring]
    ring

theorem mirror (k L : ℕ) (j : ℤ) : G k L (k * (L : ℤ) - j) = G k L j := by
  induction k generalizing L j with
  | zero => simp [G, unitCoeff]
  | succ k prev =>
    induction L generalizing j with
    | zero => simp [G, unitCoeff]
    | succ L ih =>
      rw [pascal, pascal' k L j]
      push_cast
      rw [show (k+1 : ℤ)*(L+1)-j = k * ((L+1 : ℕ) : ℤ) - (j-L-1) by push_cast; ring,
          prev, show (k : ℤ) * ((L+1 : ℕ) : ℤ) - (j-L-1) - k - 1 =
            ((k+1 : ℕ) : ℤ) * L - j by push_cast; ring, ih]

theorem below (k L : ℕ) {j : ℤ} (hj : j < 0) : G k L j = 0 := by
  induction k generalizing L j with
  | zero => simp [G, unitCoeff, hj.ne]
  | succ k prev =>
    induction L generalizing j with
    | zero => simp [G, unitCoeff, hj.ne]
    | succ L ih => rw [pascal, prev _ hj, ih (by omega), add_zero]

theorem nonneg (k L : ℕ) (j : ℤ) : 0 ≤ G k L j := by
  induction k generalizing L j with
  | zero => simp [G, unitCoeff]; split <;> omega
  | succ k prev =>
    induction L generalizing j with
    | zero => simp [G, unitCoeff]; split <;> omega
    | succ L ih => rw [pascal]; exact add_nonneg (prev _ _) (ih _)

/-- Backward differences of orders one, two, and three. -/
def d (k L : ℕ) (j : ℤ) := G k L j - G k L (j-1)
def e (k L : ℕ) (j : ℤ) := d k L j - d k L (j-1)
def f (k L : ℕ) (j : ℤ) := e k L j - e k L (j-1)

theorem reflect (k L : ℕ) (j : ℤ) : d k L (k * (L : ℤ) - j + 1) = -d k L j := by
  unfold d
  rw [add_sub_cancel_right, mirror, show k * (L : ℤ) - j + 1 = k * (L : ℤ) - (j-1) by ring, mirror]
  ring

theorem d_stride (k L : ℕ) (j : ℤ) :
    d (k+1) L j - d (k+1) L (j-k-1) = d k L j - d k L (j-L-k-1) := by
  unfold d
  rw [show j-k-1-1 = j-1-k-1 by ring, show j-L-k-1-1 = j-1-L-k-1 by ring]
  linarith only [stride k L j, stride k L (j-1)]

theorem e_stride (k L : ℕ) (j : ℤ) :
    e (k+1) L j - e (k+1) L (j-k-1) = e k L j - e k L (j-L-k-1) := by
  unfold e
  rw [show j-k-1-1 = j-1-k-1 by ring, show j-L-k-1-1 = j-1-L-k-1 by ring]
  linarith only [d_stride k L j, d_stride k L (j-1)]

theorem d_pascal (k L : ℕ) (j : ℤ) :
    d (k+1) (L+1) j = d k (L+1) j + d (k+1) L (j-k-1) := by
  unfold d
  rw [pascal, pascal k L (j-1), show j-1-k-1 = j-k-1-1 by ring]
  ring

theorem e_pascal (k L : ℕ) (j : ℤ) :
    e (k+1) (L+1) j = e k (L+1) j + e (k+1) L (j-k-1) := by
  unfold e
  rw [d_pascal, d_pascal k L (j-1), show j-1-k-1 = j-k-1-1 by ring]
  ring

end StanleyZanello
