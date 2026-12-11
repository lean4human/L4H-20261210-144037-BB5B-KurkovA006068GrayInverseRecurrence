-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S1.Digit.Admissibility.KurkovGrayInverseRecurrence

open D5.S1.Digit.Admissibility.KurkovGrayInverseRecurrence (a msb complementSecondBit result)
open D5.S1.Digit.Admissibility.GrayCodeBinaryRecurrenceClosedForm (gray)

/-- The two definitions of A006068 use the same recursion. -/
private theorem kurkovA006068Inverse_eq (n : ℕ) : kurkovA006068Inverse n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [kurkovA006068Inverse, a] <;> simp only [dif_pos rfl]
    · rw [kurkovA006068Inverse, a] <;> simp only [dif_neg hn] <;>
        rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, kurkovA006068Inverse_eq,
    kurkovA006068Gray, gray, kurkovA006068Msb, msb,
    kurkovA006068Toggle, complementSecondBit] using result
