-- trureturing-ref: ffe285422fa720a9435a654c567c291866c5b9c5
import Target
import D5.S1.Digit.Admissibility.KurkovGrayInverseRecurrence

open D5.S1.Digit.Admissibility.KurkovGrayInverseRecurrence
open D5.S1.Digit.Admissibility.GrayCodeBinaryRecurrenceClosedForm (gray)

theorem wishpool_solution : wishpool_target_prop := by
  have hInverse : ∀ n : ℕ, kurkovA006068Inverse n = a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : n = 0
        · subst n
          rw [kurkovA006068Inverse, a]
          simp
        · rw [kurkovA006068Inverse, a]
          simp only [dif_neg hn]
          rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
  rcases D5.S1.Digit.Admissibility.KurkovGrayInverseRecurrence.result with
    ⟨hGray, hZero, hRecurrence⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n
    change gray (kurkovA006068Inverse n) = n
    rw [hInverse n]
    exact hGray n
  · rw [hInverse 0]
    exact hZero
  · intro n hn
    rw [hInverse n,
      hInverse (kurkovA006068Toggle n - kurkovA006068Msb (kurkovA006068Toggle n))]
    exact hRecurrence n hn
