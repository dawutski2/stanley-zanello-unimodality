import StanleyZanello.Bounds

namespace StanleyZanello

/-- Telescope a lower bound for adjacent differences on an integer interval. -/
theorem segment (u : ℤ → ℤ) (a b X Y : ℤ) (hab : a ≤ b)
    (step : ∀ i, a < i → i ≤ b → X ≤ u i - u (i-1) + Y) :
    (b-a)*X ≤ u b - u a + (b-a)*Y := by
  by_cases h : a = b
  · subst b; simp
  have ih := segment u a (b-1) X Y (by omega)
    (fun i hi hj => step i hi (by omega))
  linarith only [ih, step b (by omega) le_rfl]
termination_by (b-a).toNat
decreasing_by omega

/-- Approximate a stride by its length times the last difference. -/
theorem average (u v : ℤ → ℤ) (C : ℤ) (hv : ∀ i, v i = u i - u (i-1))
    (hC : ∀ i, |v i - v (i-1)| ≤ C) (n : ℕ) (j : ℤ) :
    |u j - u (j-n) - n*v j| ≤ (n : ℤ)^2*C := by
  have hp := le_trans (abs_nonneg _) (hC j)
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have a := ih (j-1)
    have b := hC j
    rw [abs_le] at a b ⊢
    push_cast
    rw [show j-(n+1) = j-1-n by ring]
    have w := mul_le_mul_of_nonneg_left b.1 (Int.natCast_nonneg n)
    have z := mul_le_mul_of_nonneg_left b.2 (Int.natCast_nonneg n)
    constructor <;> nlinarith only [a,w,z,hp,hv j,mul_nonneg (Int.natCast_nonneg n) hp]

/-- At distance at least M*t from either endpoint of the left half, the slope
has a main term of order t^(p+1). The error bound also applies at t = 0. -/
def Bulk (p : ℕ) : Prop :=
  ∃ M A C : ℤ, 1 ≤ M ∧ 0 < A ∧ 0 < C ∧
  ∀ (L : ℕ) (j t : ℤ), 0 ≤ t → 4*M*t ≤ L → M*t ≤ j →
    2*j + 2*M*t ≤ ((p : ℤ)+3)*L →
    t^(p+1) ≤ A*d (p+3) L j + C*(L+1 : ℤ)^p

private theorem folded (k L : ℕ) (j : ℤ) :
    G k L (min j (k*(L : ℤ)-j)) = G k L j := by
  rcases le_total j (k*(L : ℤ)-j) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h, mirror]

private theorem clipped (k L : ℕ) (x : ℤ) :
    G k L (max (-1) x) = G k L x := by
  rcases le_total (-1 : ℤ) x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, below _ _ (by omega), below _ _ (by omega)]

theorem bulk_zero : Bulk 0 := by
  refine ⟨1,6,150,by decide,by decide,by decide,?_⟩
  intro L j t ht htL hj hjL
  norm_num at htL hj hjL ⊢
  have z := average (G 3 L) (d 3 L) 8 (fun _ => rfl) (e_three L) 3 j
  have a := stride 2 L j
  have b := folded 2 L j
  norm_num at z a b
  rw [show j-2-1 = j-3 by ring] at a
  rw [abs_le] at z
  rw [two_left L (by omega)] at b
  have c := two_left L (j := j-L-2-1) (by omega)
  split_ifs at b c <;> omega

private theorem bulk_gap (p k L : ℕ) (M A E t a b : ℤ)
    (ht : 0 ≤ t) (hM : 1 ≤ M) (ha : -1 ≤ a)
    (hab : a + 2*M*t ≤ b) (hb : 3*M*t ≤ b) (hc : 2*b ≤ k*(L : ℤ))
    (H : ∀ i s : ℤ, 0 ≤ s → s ≤ t → M*s ≤ i →
        2*i+2*M*s ≤ k*(L : ℤ) → s^(p+1) ≤ A*d k L i + E) :
    t^(p+2) ≤ A*(G k L b - G k L a) + (b-a)*E := by
  let u := b-M*t-t
  let v := b-M*t
  have hm : t ≤ M*t := by nlinarith
  have au : a ≤ u := by unfold u; linarith
  have uv : u ≤ v := by unfold u v; omega
  have vb : v ≤ b := by unfold v; omega
  have weak (i : ℤ) (hi : a < i) (hi' : i ≤ b) :
      0 ≤ A*G k L i - A*G k L (i-1) + E := by
    have q := H i 0 le_rfl ht (by omega) (by omega)
    simp only [zero_pow (Nat.succ_ne_zero p), d] at q
    linarith only [q]
  have first := segment (fun i => A*G k L i) a u 0 E au
    (fun i hi hi' => weak i hi (by omega))
  have last := segment (fun i => A*G k L i) v b 0 E vb
    (fun i hi hi' => weak i (by omega) hi')
  have middle := segment (fun i => A*G k L i) u v (t^(p+1)) E uv (by
    intro i hi hi'
    unfold u at hi
    unfold v at hi'
    have q := H i t ht le_rfl (by linarith) (by linarith)
    dsimp only
    unfold d at q
    linarith only [q])
  rw [show v-u=t by unfold u v; ring] at middle
  rw [pow_succ t (p+1)]
  dsimp only [u,v] at first last middle
  linarith only [first,last,middle]

theorem bulk (p : ℕ) : Bulk p := by
  induction p with
  | zero => exact bulk_zero
  | succ p ih =>
    obtain ⟨M,A,C,hM,hA,hC,H⟩ := ih
    obtain ⟨R,hR,HR⟩ := e_bound (p+1)
    let k := p+3
    let N : ℤ := k+1
    have hn : 0 < N := by unfold N; omega
    refine ⟨4*M,A*N,C*N + A*N^2*R,by omega,by positivity,by positivity,?_⟩
    intro L j t ht htL hj hjL
    have hm : 0 ≤ M*t := by positivity
    have hk : 3 ≤ (k : ℤ) := by unfold k; omega
    have hkl := mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg L)
    have hcenter : 2*j+8*M*t ≤ (k+1 : ℤ)*L := by
      unfold k
      push_cast at *
      linarith
    let b := min j (k*(L : ℤ)-j)
    let a := max (-1) (j-L-k-1)
    have ha : -1 ≤ a := le_max_left _ _
    have hb : 3*M*t ≤ b := by unfold b; apply le_min <;> linarith
    have hc : 2*b ≤ k*(L : ℤ) := by unfold b; omega
    have hab : a + 2*M*t ≤ b := by
      unfold a b
      rcases le_total (-1 : ℤ) (j-L-k-1) with h | h
      · rw [max_eq_right h]; apply le_min <;> linarith
      · rw [max_eq_left h]; apply le_min <;> linarith
    have hlen : b-a ≤ N*(L+1 : ℤ) := by
      have h := le_max_right (-1 : ℤ) (j-L-k-1)
      have z := min_le_left j (k*(L : ℤ)-j)
      unfold a b N
      linarith
    have gap := bulk_gap p k L M A (C*(L+1 : ℤ)^p) t a b ht hM ha hab hb hc (by
      intro i s hs hst hi hic
      apply H L i s hs _ hi
      · simpa [k] using hic
      · nlinarith)
    unfold a b at gap
    rw [folded, clipped, ← stride] at gap
    have av := average (G (k+1) L) (d (k+1) L) (R*(L+1 : ℤ)^(p+1))
      (fun _ => rfl) (HR L) (k+1) j
    rw [abs_le, show j - ((k+1 : ℕ) : ℤ) = j-k-1 by omega] at av
    have av' := mul_le_mul_of_nonneg_left av.2 hA.le
    have len' := mul_le_mul_of_nonneg_right hlen (show 0 ≤ C*(L+1 : ℤ)^p by positivity)
    change t^(p+1+1) ≤ A*N*d (k+1) L j + _ * (L+1 : ℤ)^(p+1)
    unfold a b at len'
    unfold N at *
    push_cast at av'
    rw [pow_succ _ p] at av' ⊢
    linarith only [av',gap,len']

end StanleyZanello
