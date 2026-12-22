import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
Arithmetic for the necessary finite-cover degrees in the four remaining comparisons.
The input equality comes from multiplicativity of Euler characteristic of the
projective arrangement complements. That geometric step is a separate hypothesis.
-/

namespace ArtinCoverIndices

private theorem matchingDegrees {left right leftDegree rightDegree : ℕ}
    (coprime : left.Coprime right) (rightPositive : 0 < right) :
    left * leftDegree = right * rightDegree ↔
      ∃ multiple : ℕ, leftDegree = right * multiple ∧ rightDegree = left * multiple := by
  constructor
  · intro equal
    have rightDivides : right ∣ left * leftDegree := ⟨rightDegree, equal⟩
    obtain ⟨multiple, rfl⟩ := coprime.symm.dvd_of_dvd_mul_left rightDivides
    refine ⟨multiple, rfl, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left rightPositive
      (equal.symm.trans (Nat.mul_left_comm left right multiple))
  · rintro ⟨multiple, rfl, rfl⟩
    exact Nat.mul_left_comm left right multiple

theorem f4_h4 (leftDegree rightDegree : ℕ) :
    240 * leftDegree = 5040 * rightDegree ↔
      ∃ multiple : ℕ, leftDegree = 21 * multiple ∧ rightDegree = multiple := by
  have scaled : 240 * leftDegree = 5040 * rightDegree ↔
      1 * leftDegree = 21 * rightDegree := by omega
  simpa only [one_mul] using scaled.trans (matchingDegrees (by decide) (by decide))

theorem d6_e6 (leftDegree rightDegree : ℕ) :
    1536 * leftDegree = 5040 * rightDegree ↔
      ∃ multiple : ℕ, leftDegree = 105 * multiple ∧ rightDegree = 32 * multiple := by
  have scaled : 1536 * leftDegree = 5040 * rightDegree ↔
      32 * leftDegree = 105 * rightDegree := by omega
  exact scaled.trans (matchingDegrees (by decide) (by decide))

theorem d7_e7 (leftDegree rightDegree : ℕ) :
    19200 * leftDegree = 368640 * rightDegree ↔
      ∃ multiple : ℕ, leftDegree = 96 * multiple ∧ rightDegree = 5 * multiple := by
  have scaled : 19200 * leftDegree = 368640 * rightDegree ↔
      5 * leftDegree = 96 * rightDegree := by omega
  exact scaled.trans (matchingDegrees (by decide) (by decide))

theorem d8_e8 (leftDegree rightDegree : ℕ) :
    276480 * leftDegree = 127733760 * rightDegree ↔
      ∃ multiple : ℕ, leftDegree = 462 * multiple ∧ rightDegree = multiple := by
  have scaled : 276480 * leftDegree = 127733760 * rightDegree ↔
      1 * leftDegree = 462 * rightDegree := by omega
  simpa only [one_mul] using scaled.trans (matchingDegrees (by decide) (by decide))

end ArtinCoverIndices

#print axioms ArtinCoverIndices.f4_h4
#print axioms ArtinCoverIndices.d6_e6
#print axioms ArtinCoverIndices.d7_e7
#print axioms ArtinCoverIndices.d8_e8
