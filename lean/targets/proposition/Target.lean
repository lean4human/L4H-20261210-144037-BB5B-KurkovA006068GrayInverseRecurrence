import Mathlib

/-- Forward binary-reflected Gray encoding. -/
def kurkovA006068Gray (n : ℕ) : ℕ := n ^^^ (n / 2)

/-- A006068, using Hanna's recursive form of the XOR formula. -/
def kurkovA006068Inverse (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n ^^^ kurkovA006068Inverse (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- A053644 on positive inputs. -/
def kurkovA006068Msb (n : ℕ) : ℕ := 2 ^ Nat.log 2 n

/-- A063946, which flips the second bit from the left when it exists. -/
def kurkovA006068Toggle (n : ℕ) : ℕ :=
  if n < 2 then n else n ^^^ 2 ^ (Nat.log 2 n - 1)

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, kurkovA006068Gray (kurkovA006068Inverse n) = n) ∧
    kurkovA006068Inverse 0 = 0 ∧
    ∀ n : ℕ, 0 < n →
      kurkovA006068Inverse n =
        kurkovA006068Inverse (kurkovA006068Toggle n - kurkovA006068Msb (kurkovA006068Toggle n)) +
          kurkovA006068Msb n
