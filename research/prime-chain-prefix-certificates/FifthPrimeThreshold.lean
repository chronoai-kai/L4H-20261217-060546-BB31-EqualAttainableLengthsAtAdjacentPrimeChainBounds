-- Formalizes the fifth-prime threshold from the BB31 discussion, comment 7909434121.
-- The replacement-and-truncation reduction is due to ElonSG, comments 7797780347 and 7825882335.
import ExactPrefixCover
import Mathlib.NumberTheory.Bertrand

namespace PrimeChainCover

private theorem exists_insertion_prime {d : ℕ} (minOffset : 2 ≤ d) (even : d % 2 = 0) :
    ∃ y : ℕ, y.Prime ∧ 7 ≤ y ∧ d+10 ≤ 2*y ∧ y ≤ 2*d+3 ∧ y ≤ d+9 := by
  by_cases small : d < 8
  · have cases : d = 2 ∨ d = 4 ∨ d = 6 := by omega
    rcases cases with rfl | rfl | rfl
    · exact ⟨7, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨7, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨11, by decide, by decide, by decide, by decide, by decide⟩
  · obtain ⟨y, prime, lower, upper⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (d/2+5) (by omega)
    have odd := prime.eq_two_or_odd.resolve_left (by omega)
    exact ⟨y, prime, by omega, by omega, by omega, by omega⟩

/-- A prime at offset `d` from the exceptional third entry permits a
replacement that rejoins the original chain at its fourth and fifth entries. -/
theorem cover_fifth_of_offset_prime {B d r : ℕ} (minBound : 6 ≤ B)
    (offsetPositive : 0 < d) (offsetFits : d+2 ≤ B)
    (third : (B+5).Prime) (fourth : (3*B+7).Prime)
    (bridge : (B+5+d).Prime) (fifth : Step B (B+5) (3*B+7) r)
    (threshold : r+d ≤ 6*B+9) :
    Covered B 5 (3*B+7) r := by
  have oddThird := third.eq_two_or_odd.resolve_left (by omega)
  have oddBridge := bridge.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨y, primeY, minimumY, twiceY, twiceD, maximumY⟩ :=
    exists_insertion_prime (d := d) (by omega) (by omega)
  obtain ⟨incR, primeR, upperR, lowerR⟩ := fifth
  apply cover_here (by decide) [5, y, B+5+d, 3*B+7, r] ?_ (by rfl) (by simp)
  simp only [Walk, Step, and_true]
  have prime5 : Nat.Prime 5 := by decide
  exact ⟨⟨by omega, prime5, by omega, by omega⟩,
    ⟨by omega, primeY, by omega, by omega⟩,
    ⟨by omega, bridge, by omega, by omega⟩,
    ⟨by omega, fourth, by omega, by omega⟩,
    by omega, primeR, by omega, by omega⟩

/-- Above the threshold, this offset cannot rejoin at the same last pair. -/
theorem fifth_offset_not_a_step_above_threshold {B d r : ℕ}
    (pastThreshold : 6*B+9 < r+d) :
    ¬Step B (B+5+d) (3*B+7) r := by
  rintro ⟨_, _, upper, _⟩
  omega

/-- If the exceptional fourth prime has no fifth successor above the cut,
the offset suffices for equality of all attainable lengths at (B,B+1). -/
theorem equal_lengths_of_fifth_threshold {B d : ℕ} (minBound : 6 ≤ B)
    (even : B % 2 = 0) (offsetPositive : 0 < d) (offsetFits : d+2 ≤ B)
    (third : (B+5).Prime) (bridge : (B+5+d).Prime)
    (window : ∀ r, Step B (B+5) (3*B+7) r → r+d ≤ 6*B+9) (t : ℕ) :
    length181437 (B+1) t ↔ length181437 B t := by
  apply cover_from_exceptional even
  have prime5 : Nat.Prime 5 := by decide
  have prime7 : Nat.Prime 7 := by decide
  have seed : Walk B 2 3 [5,7] := by
    simp only [Walk, Step, and_true]
    exact ⟨⟨by omega, prime5, by omega, by omega⟩, by omega, prime7, by omega, by omega⟩
  apply cover_next (by decide) [5,7] seed (by decide)
  intro q stepQ
  obtain ⟨incQ, primeQ, upperQ, lowerQ⟩ := stepQ
  have oddQ := primeQ.eq_two_or_odd.resolve_left (by omega)
  by_cases maximal : q = 3*B+7
  · subst q
    apply cover_next (by decide) [5,7] seed (by decide)
    intro r stepR
    exact cover_fifth_of_offset_prime minBound offsetPositive offsetFits third primeQ bridge
      stepR (window r stepR)
  · apply cover_here (by decide) [5, B+5, q] ?_ (by rfl) (by simp)
    simp only [Walk, Step, and_true]
    exact ⟨⟨by omega, prime5, by omega, by omega⟩,
      ⟨by omega, third, by omega, by omega⟩,
      by omega, primeQ, by omega, by omega⟩

/-- A case with a twenty-unit bridge offset. The exact fifth-prime cut is
122173, and every larger integer in the original window is composite. -/
theorem equal_lengths_bounds_20364_20365 (t : ℕ) :
    length181437 20365 t ↔ length181437 20364 t := by
  apply equal_lengths_of_fifth_threshold (B := 20364) (d := 20)
  · decide
  · decide
  · decide
  · decide
  · norm_num
  · norm_num
  · intro r stepR
    obtain ⟨_, primeR, upperR, _⟩ := stepR
    by_contra tooLarge
    have low : 122174 ≤ r := by omega
    have high : r ≤ 122193 := by omega
    interval_cases r <;> norm_num at primeR

end PrimeChainCover

#print axioms PrimeChainCover.cover_fifth_of_offset_prime
#print axioms PrimeChainCover.fifth_offset_not_a_step_above_threshold
#print axioms PrimeChainCover.equal_lengths_of_fifth_threshold
#print axioms PrimeChainCover.equal_lengths_bounds_20364_20365
