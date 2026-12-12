import StanleyZanello.Center

/-! Part (iv) of Stanley and Zanello's Conjecture 1.1 in rectangle coordinates. -/
namespace StanleyZanello

def F (k L B h : ℕ) (j : ℤ) := G k L j - G (k-2) B (j-h)

/-- Adjacent comparisons on the entire inclusive interval [0,D]. -/
def Unimodal (u : ℤ → ℤ) (D : ℤ) : Prop :=
  ∃ m : ℤ, 0 ≤ m ∧ m ≤ D ∧
    (∀ i : ℤ, 0 ≤ i → i < m → u i ≤ u (i+1)) ∧
    (∀ i : ℤ, m ≤ i → i < D → u (i+1) ≤ u i)

def Good (u : ℤ → ℤ) (D : ℤ) : Prop :=
  (∀ j : ℤ, 0 ≤ j → j ≤ D → 0 ≤ u j) ∧ Unimodal u D

theorem from_left (u : ℤ → ℤ) (D : ℤ) (hD : 0 ≤ D)
    (mirrorU : ∀ i, u (D-i) = u i) (start : u (-1) = 0)
    (step : ∀ i, 0 ≤ i → 2*i ≤ D → u (i-1) ≤ u i) : Good u D := by
  have pos (j : ℤ) (hj : 0 ≤ j) (h : 2*j ≤ D) : 0 ≤ u j := by
    have a := segment u (-1) j 0 0 (by omega) (by
      intro i hi hi'
      have := step i (by omega) (by omega)
      omega)
    rw [start] at a
    omega
  constructor
  · intro j hj hjD
    by_cases h : 2*j ≤ D
    · exact pos j hj h
    · rw [← mirrorU j]; exact pos _ (by omega) (by omega)
  refine ⟨D/2, by omega, by omega, ?_, ?_⟩
  · intro i hi hi'
    simpa using step (i+1) (by omega) (by omega)
  · intro i hi hi'
    by_cases h : 2*i+1 = D
    · rw [show i+1 = D-i by omega, mirrorU]
    rw [← mirrorU (i+1), ← mirrorU i, show D-(i+1) = D-i-1 by ring]
    exact step _ (by omega) (by omega)

theorem compare_slopes (p : ℕ) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ B h : ℕ,
      2*(h : ℤ) + ((p : ℤ)+3)*B = ((p : ℤ)+5)*L → h ≠ 1 →
      ∀ j : ℤ, 0 ≤ j → 2*j ≤ ((p : ℤ)+5)*L →
        d (p+3) B (j-h) ≤ d (p+5) L j := by
  obtain ⟨C,hC,H⟩ := d_bound (p+1)
  obtain ⟨N,Q⟩ := center_bound p (C*((p : ℤ)+5)^(p+1)) (by positivity)
  refine ⟨N, ?_⟩
  intro L hL B h hc hh j _ hj
  by_cases small : j ≤ L
  · exact edge (p+3) L B h (by omega) hh (by push_cast; linarith) small
  have hb : (B : ℤ) + 1 ≤ ((p : ℤ)+5)*(L+1) := by
    nlinarith [mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg B)]
  calc
    _ ≤ |d (p+3) B (j-h)| := le_abs_self _
    _ ≤ C*(B+1 : ℤ)^(p+1) := H _ _
    _ ≤ C*(((p : ℤ)+5)*(L+1))^(p+1) := by gcongr
    _ = C*((p : ℤ)+5)^(p+1)*(L+1 : ℤ)^(p+1) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Q L hL j (by omega) hj

private theorem initial (k L : ℕ) (hk : 2 ≤ k) (j : ℤ) (hj : j ≤ 2) :
    G k L j = G 2 L j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 1
    · subst k; rfl
    have a := stride k L j
    rw [below (k+1) L (j := j-k-1) (by omega),
        below k L (j := j-L-k-1) (by omega), ih (by omega)] at a
    omega

theorem exceptional (k L B : ℕ) (hk : 5 ≤ k) (hL : 2 ≤ L)
    (hc : 2 + (k-2 : ℕ)*B = k*L) :
    ¬ Unimodal (F k L B 1) (k*(L : ℤ)) := by
  have hD : 10 ≤ k*L := Nat.mul_le_mul hk hL
  have hb : 1 ≤ B := by
    by_contra! h
    rw [show B = 0 by omega, Nat.mul_zero] at hc
    omega
  have start (j : ℤ) (hj : j ≤ 2) :
      F k L B 1 j = (if j < 0 then 0 else j/2+1) -
        (if j-1 < 0 then 0 else (j-1)/2+1) := by
    unfold F
    rw [Nat.cast_one]
    rw [initial k L (by omega) j hj, initial (k-2) B (by omega) _ (by omega),
        two_left L (by omega), two_left B (by omega)]
  have a := start 0 (by decide)
  have b := start 1 (by decide)
  have c := start 2 (by decide)
  norm_num at a b c
  rintro ⟨m,hm,_,up,down⟩
  by_cases h : 0 < m
  · have := up 0 le_rfl h
    norm_num at this
    omega
  · have hd : (10 : ℤ) ≤ k*(L : ℤ) := by exact_mod_cast hD
    have := down 1 (by omega) (by omega)
    norm_num at this
    omega

/-- The threshold is chosen before the smaller width and shift. -/
theorem stanley_zanello (k : ℕ) (hk : 5 ≤ k) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ B h : ℕ, 2*h + (k-2)*B = k*L →
      (Good (F k L B h) (k*(L : ℤ)) ↔ h ≠ 1) := by
  obtain ⟨p,rfl⟩ : ∃ p, k = p+5 := ⟨k-5, by omega⟩
  obtain ⟨N,H⟩ := compare_slopes p
  refine ⟨N+2, ?_⟩
  intro L hL B h hc
  constructor
  · intro good he
    subst h
    exact exceptional _ L B hk (by omega) (by simpa using hc) good.2
  intro hh
  have hc' : 2*(h : ℤ) + ((p : ℤ)+3)*B = ((p : ℤ)+5)*L := by
    change 2*h + (p+3)*B = (p+5)*L at hc
    exact_mod_cast hc
  apply from_left _ _ (by positivity)
  · intro i
    unfold F
    rw [show p+5-2=p+3 by omega, mirror, show ((p+5 : ℕ) : ℤ)*L-i-h = ((p+3 : ℕ) : ℤ)*B-(i-h) by
      push_cast; linarith, mirror (p+3) B (i-h)]
  · unfold F
    rw [below _ _ (by omega), below _ _ (by omega), sub_zero]
  · intro i hi hiD
    have z := H L (by omega) B h hc' hh i hi (by simpa using hiD)
    unfold F
    change G (p+5) L (i-1) - G (p+3) B (i-1-h) ≤ G (p+5) L i - G (p+3) B (i-h)
    rw [show i-1-h = i-h-1 by ring]
    unfold d at z
    omega

end StanleyZanello
