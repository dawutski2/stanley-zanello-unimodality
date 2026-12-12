import StanleyZanello.Bulk

namespace StanleyZanello

/-- A fixed fraction of L away from the boundary and the center, one can
beat any prescribed multiple of the next smaller power. -/
theorem bulk_strong (p : ℕ) (T : ℤ) (hT : 0 < T) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ j : ℤ, (L : ℤ) ≤ 4*j →
      (L : ℤ) ≤ 4*(((p : ℤ)+3)*L-2*j) →
      T*(L+1 : ℤ)^p ≤ d (p+3) L j := by
  obtain ⟨M,A,C,hM,hA,hC,H⟩ := bulk p
  let W := 8*M
  have hw : 1 ≤ W := by unfold W; omega
  let K := (A*T+C)*(2*W)^p
  have hk : 0 < K := by unfold K; positivity
  refine ⟨(W*K).toNat, ?_⟩
  intro L hL j hj hc
  let t := (L : ℤ) / W
  have htk : K ≤ t := (Int.le_ediv_iff_mul_le (by omega : 0 < W)).mpr
    (by rw [mul_comm]; omega)
  have ht : 1 ≤ t := by omega
  have hu : W*t ≤ L := by
    rw [mul_comm]
    exact (Int.le_ediv_iff_mul_le (by omega : 0 < W)).mp (le_refl t)
  have hl : (L : ℤ) < (t+1)*W := by
    by_contra! h
    have := (Int.le_ediv_iff_mul_le (by omega : 0 < W)).mpr h
    change t+1 ≤ t at this
    omega
  have hs : (L+1 : ℤ) ≤ 2*W*t := by nlinarith
  have hm : 8*M*t ≤ L := hu
  have a := H L j t (by omega) (by linarith) (by linarith) (by linarith)
  have z : (A*T+C)*(L+1 : ℤ)^p ≤ t^(p+1) := by
    calc
      _ ≤ (A*T+C)*(2*W*t)^p := by gcongr
      _ = K*t^p := by rw [mul_pow]; unfold K; ring
      _ ≤ t*t^p := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hA
  linarith only [a,z]

/-- At the center use a stride of the first difference. After reflection,
both arguments of the smaller rectangle lie in its bulk. -/
theorem curvature (p : ℕ) (T : ℤ) (hT : 0 < T) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ j : ℤ,
      - (L : ℤ) - 8 ≤ 4*(((p : ℤ)+5)*L - 2*j) →
      4*(((p : ℤ)+5)*L - 2*j) ≤ L →
      e (p+5) L j ≤ -(T*(L+1 : ℤ)^(p+1)) := by
  obtain ⟨R,hR,HR⟩ := f_bound p
  let k := p+4
  let m : ℤ := k+1
  have hmn : 0 < m := by unfold m; omega
  let S := m^2*R + m*T
  have hs : 0 < S := by unfold S; positivity
  obtain ⟨N,H⟩ := bulk_strong (p+1) S hs
  refine ⟨N + 16*(p+6), ?_⟩
  intro L hL j hl hu
  have hpl := mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg L)
  have hsize : 16*((p : ℤ)+6) ≤ L := by omega
  have a := H L (by omega) (k*(L : ℤ)-j+1)
    (by unfold k; push_cast; linarith) (by unfold k; push_cast; linarith)
  have b := H L (by omega) (j-L-k-1)
    (by unfold k; push_cast; linarith) (by unfold k; push_cast; linarith)
  change _ ≤ d k L _ at a b
  rw [reflect] at a
  have av := average (d (k+1) L) (e (k+1) L) (R*(L+1 : ℤ)^(p+1))
    (fun _ => rfl) (HR L) (k+1) j
  rw [abs_le, show j - ((k+1 : ℕ) : ℤ) = j-k-1 by omega, d_stride] at av
  apply le_of_mul_le_mul_left _ hmn
  change m * e (k+1) L j ≤ _
  have hn := mul_nonneg hs.le (show 0 ≤ (L+1 : ℤ)^(p+1) by positivity)
  unfold S m at *
  push_cast at av
  linarith only [a,b,av,hn]

theorem center_bound (p : ℕ) (T : ℤ) (hT : 0 < T) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ j : ℤ, (L : ℤ) ≤ 4*j →
      2*j ≤ ((p : ℤ)+5)*L → T*(L+1 : ℤ)^(p+1) ≤ d (p+5) L j := by
  obtain ⟨N,H⟩ := bulk_strong (p+2) T hT
  obtain ⟨M,Q⟩ := curvature p (2*T) (by omega)
  refine ⟨N+M, ?_⟩
  intro L hL j hj hc
  by_cases h : (L : ℤ) ≤ 4*(((p : ℤ)+5)*L-2*j)
  · have a := H L (by omega) j hj (by push_cast; linarith)
    apply le_trans _ a
    rw [pow_succ _ (p+1)]
    have hp : 0 ≤ (L+1 : ℤ)^(p+1) := by positivity
    gcongr
    exact le_mul_of_one_le_right hp (by omega)
  let D := ((p : ℤ)+5)*L
  let X := T*(L+1 : ℤ)^(p+1)
  have hx : 0 ≤ X := by unfold X; positivity
  have a := segment (fun i => -d (p+5) L i) j (D-j+1) (2*X) 0 (by unfold D; omega)
    (by
      intro i hi hi'
      unfold D at hi'
      have z := Q L (by omega) i (by omega) (by omega)
      unfold e at z
      dsimp only [X]
      linarith only [z])
  dsimp only at a
  rw [show D = ((p+5 : ℕ) : ℤ)*L by unfold D; push_cast; ring, reflect] at a
  push_cast at a
  have w := mul_le_mul_of_nonneg_right hc hx
  change X ≤ _
  linarith only [a,w]

end StanleyZanello
