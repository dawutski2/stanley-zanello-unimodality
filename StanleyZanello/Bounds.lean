import StanleyZanello.Edge

/-! Bounds by cancellation of consecutive strides. -/
namespace StanleyZanello

def Bound (u : ℕ → ℤ → ℤ) (p : ℕ) : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ (L : ℕ) (j : ℤ), |u L j| ≤ C * (L+1 : ℤ)^p

theorem lift_bound {u v : ℕ → ℤ → ℤ} {p : ℕ} (a : ℤ) (hu : Bound u p)
    (base : ∀ j, |v 0 j| ≤ 8)
    (step : ∀ (L : ℕ) j, v (L+1) j = u (L+1) j + v L (j-a-1)) :
    Bound v (p+1) := by
  obtain ⟨C,hC,H⟩ := hu
  refine ⟨C+8, by omega, ?_⟩
  intro L j
  induction L generalizing j with
  | zero => simpa using (show |v 0 j| ≤ C + 8 from by have := base j; omega)
  | succ L ih =>
    rw [step]
    apply le_trans (abs_add_le _ _)
    apply le_trans (add_le_add (H _ _) (ih _))
    push_cast
    rw [pow_succ, pow_succ]
    have hpow : ((L : ℤ)+1)^p ≤ (L+1+1 : ℤ)^p := by gcongr; omega
    calc
      _ ≤ C * (L+1+1 : ℤ)^p + (C+8) * ((L+1+1 : ℤ)^p * (L+1)) := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ (L+1+1 : ℤ)^p by positivity]

theorem d_bound (p : ℕ) : Bound (d (p+2)) p := by
  induction p with
  | zero => exact ⟨1,by decide,fun L j => by simpa using d_two_bound L j⟩
  | succ p ih =>
    apply lift_bound (p+2 : ℕ) ih
    · intro j
      simp only [d, G, unitCoeff, abs_le]
      split_ifs <;> omega
    · exact d_pascal (p+2)

-- Charge the four possible impulses of the two-row stride to a bounded
-- potential. All four arguments drop strictly under (L,j) ↦ (L-1,j-3).
private def stepFn (x : ℤ) : ℤ := if 0 ≤ x then 1 else 0
private def weight (L : ℕ) (j : ℤ) :=
  stepFn j + stepFn (j-L-1) + stepFn (j-L-2) + stepFn (j-2*L-3)

private theorem charge (j x : ℤ) (hx : x < j) : |unitCoeff j| ≤ stepFn j - stepFn x := by
  simp only [unitCoeff, stepFn, abs_le]
  split_ifs <;> omega

private theorem deltaTwo (L : ℕ) (j : ℤ) :
    |d 2 L j - d 2 L (j-2)| ≤ weight L j - weight (L-1) (j-3) := by
  have a := d_stride 1 L j
  norm_num [d_one] at a
  rw [show j-2 = j-1-1 by ring, a]
  unfold weight
  have h1 := charge j (j-3) (by omega)
  have h2 := charge (j-L-1) (j-3-((L-1 : ℕ) : ℤ)-1) (by omega)
  have h3 := charge (j-L-1-1) (j-3-((L-1 : ℕ) : ℤ)-2) (by omega)
  have h4 := charge (j-L-1-1-L-1) (j-3-2*((L-1 : ℕ) : ℤ)-3) (by omega)
  rw [show j-L-1-1 = j-L-2 by ring, show j-L-2-L-1 = j-2*L-3 by ring] at *
  rw [abs_le] at *
  constructor <;> linarith only [h1,h2,h3,h4]

private theorem strideTwoThree (L : ℕ) (j : ℤ) :
    |d 3 L j - d 3 L (j-2)| ≤ 2 + weight L j := by
  induction L generalizing j with
  | zero =>
    have hp (x : ℤ) : 0 ≤ stepFn x := by unfold stepFn; split <;> omega
    have hw : 0 ≤ weight 0 j := by unfold weight; repeat' first | apply add_nonneg | apply hp
    simp only [d, G, unitCoeff, abs_le]
    split_ifs <;> omega
  | succ L ih =>
    have a := deltaTwo (L+1) j
    rw [Nat.add_sub_cancel] at a
    rw [d_pascal 2 L j, d_pascal 2 L (j-2)]
    norm_num
    rw [show j-2-2-1 = j-3-2 by ring, show j-2-1 = j-3 by ring]
    have b := ih (j-3)
    rw [abs_le] at a b ⊢
    omega

/-- Subtract the length-two stride from the length-three stride. -/
theorem e_three (L : ℕ) (j : ℤ) : |e 3 L j| ≤ 8 := by
  have a := d_stride 2 L j
  norm_num at a
  have b := strideTwoThree L (j-1)
  have h (x : ℤ) : stepFn x ≤ 1 := by unfold stepFn; split <;> omega
  have hw : weight L (j-1) ≤ 4 := by
    unfold weight
    linarith only [h (j-1), h (j-1-L-1), h (j-1-L-2), h (j-1-2*L-3)]
  have c := d_two_bound L j
  have z := d_two_bound L (j-L-2-1)
  rw [show j-1-2 = j-2-1 by ring] at b
  unfold e
  rw [abs_le] at b c z ⊢
  omega

theorem e_bound (p : ℕ) : Bound (e (p+3)) p := by
  induction p with
  | zero => exact ⟨8,by decide,fun L j => by simpa using e_three L j⟩
  | succ p ih =>
    apply lift_bound (p+3 : ℕ) ih
    · intro j
      simp only [e, d, G, unitCoeff, abs_le]
      split_ifs <;> omega
    · exact e_pascal (p+3)

private theorem strideFourFive (L : ℕ) (j : ℤ) :
    |e 5 L j - e 5 L (j-4)| ≤ 16 * (L+1 : ℤ) := by
  induction L generalizing j with
  | zero =>
    simp only [e, d, G, unitCoeff, abs_le]
    split_ifs <;> omega
  | succ L ih =>
    rw [e_pascal 4 L j, e_pascal 4 L (j-4)]
    norm_num
    have a := e_stride 3 (L+1) j
    norm_num at a
    rw [show j-3-1 = j-4 by ring] at a
    have b := ih (j-4-1)
    have c := e_three (L+1) j
    have z := e_three (L+1) (j-(L+1)-3-1)
    rw [show j-4-4-1 = j-4-1-4 by ring]
    rw [abs_le] at b c z ⊢
    omega

/-- The length-five and length-four strides of e give the third difference. -/
theorem f_bound (p : ℕ) : Bound (f (p+5)) (p+1) := by
  induction p with
  | zero =>
    obtain ⟨C,hC,H⟩ := e_bound 1
    refine ⟨2*C+16, by omega, ?_⟩
    intro L j
    have a := e_stride 4 L j
    have b := strideFourFive L (j-1)
    have c := H L j
    have z := H L (j-L-4-1)
    norm_num at a b c z ⊢
    rw [show j-1-4 = j-4-1 by ring] at b
    unfold f
    rw [abs_le] at b c z ⊢
    constructor <;> linarith only [a,b,c,z]
  | succ p ih =>
    apply lift_bound (p+5 : ℕ) ih
    · intro j
      simp only [f, e, d, G, unitCoeff, abs_le]
      split_ifs <;> omega
    · intro L j
      unfold f
      rw [e_pascal, e_pascal (p+5) L (j-1),
          show j-1-((p+5 : ℕ) : ℤ)-1 = j-((p+5 : ℕ) : ℤ)-1-1 by ring]
      ring

end StanleyZanello
