import Statements.CostSep

/-!
# Operation count of sec:time: the bound for one separator search in closed form

paper.tex 1797-1820. `sepB_le`: the step bound `sepB s b` of one search (`s = |J|`,
`b = |B|`, `b ≤ s`) is at most `(6K + 20324) (s+1)^6 + sepC K (s+1)^(K+1) (s+1)^(2K)`, with
`K = 10074` and the constant `sepC K = ((13K + 170) + (5K + 21) 2^(K+1)) 2^K`. The first term
is the construction of the family, the second the at most `((s+1)^2+1)^K` subfamilies times the
test of each. The proof is for an arbitrary `k ≥ 1` in place of `K` (with `b ≤ s`), so that no
power of the constant is evaluated.
-/

namespace EHFPaper.Lang

/-- `sepB` with an arbitrary `k` in place of the constant K. -/
def sepBk (k s b : ℕ) : ℕ :=
  s * (poolB s + 4) + 6 * k + 20200 +
    (evBound s b s k k (k + 1) + 10) * ((s + 1) ^ 2 + 1) ^ k

/-- The constant of the second term. -/
def sepC (k : ℕ) : ℕ := ((13 * k + 170) + (5 * k + 21) * 2 ^ (k + 1)) * 2 ^ k

theorem sepB_eq (s b : ℕ) : sepB s b = sepBk 10074 s b := rfl

/-- For `k ≥ 1` and `b ≤ s`, the bound for one candidate, plus 10, is at most
`((13k+170) + (5k+21) 2^(k+1)) (s+1)^(k+1)`. -/
theorem evBound_le (k s b : ℕ) (hk : 1 ≤ k) (hb : b ≤ s) :
    evBound s b s k k (k + 1) + 10 ≤
      ((13 * k + 170) + (5 * k + 21) * 2 ^ (k + 1)) * (s + 1) ^ (k + 1) := by
  have h1 : s ≤ s + 1 := by omega
  have h2 : 5 * s + 8 ≤ 8 * (s + 1) := by omega
  have h3 : 9 ≤ 9 * (s + 1) := by omega
  have h4 : 5 * s + 9 ≤ 9 * (s + 1) := by omega
  have h5 : 13 * s + 29 ≤ 29 * (s + 1) := by omega
  have h6 : 5 * b + 19 ≤ 19 * (s + 1) := by omega
  have poly : s * (k * (5 * s + 8) + 9) + s * (5 * s + 9) + s * (13 * s + 29) +
      2 * s * (5 * b + 19) ≤
      (s + 1) * (k * (8 * (s + 1)) + 9 * (s + 1)) + (s + 1) * (9 * (s + 1)) +
        (s + 1) * (29 * (s + 1)) + 2 * (s + 1) * (19 * (s + 1)) := by
    gcongr
  have e1 : (s + 1) * (k * (8 * (s + 1)) + 9 * (s + 1)) + (s + 1) * (9 * (s + 1)) +
      (s + 1) * (29 * (s + 1)) + 2 * (s + 1) * (19 * (s + 1)) =
      (8 * k + 85) * (s + 1) ^ 2 := by ring
  have sq : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
  have lin : 8 * s + 50 ≤ 50 * (s + 1) ^ 2 := by omega
  have p2 : (s + 1) ^ 2 ≤ (s + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have p3 : (2 * s) ^ (k + 1) ≤ (2 * (s + 1)) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
  have e2 : (2 * (s + 1)) ^ (k + 1) = 2 ^ (k + 1) * (s + 1) ^ (k + 1) := Nat.mul_pow _ _ _
  have p4 : (5 * (k + 1) + 16) * (2 * s) ^ (k + 1) ≤
      (5 * k + 21) * (2 ^ (k + 1) * (s + 1) ^ (k + 1)) := by
    rw [← e2]
    exact Nat.mul_le_mul (by omega) p3
  have m1 : (8 * k + 135) * (s + 1) ^ 2 ≤ (13 * k + 170) * (s + 1) ^ (k + 1) :=
    Nat.mul_le_mul (by omega) p2
  have e3 : (8 * k + 135) * (s + 1) ^ 2 = (8 * k + 85) * (s + 1) ^ 2 + 50 * (s + 1) ^ 2 := by
    ring
  have e4 : ((13 * k + 170) + (5 * k + 21) * 2 ^ (k + 1)) * (s + 1) ^ (k + 1) =
      (13 * k + 170) * (s + 1) ^ (k + 1) +
        (5 * k + 21) * (2 ^ (k + 1) * (s + 1) ^ (k + 1)) := by ring
  unfold evBound
  omega

/-- One separator search in closed form, for an arbitrary `k`. -/
theorem sepBk_le (k s b : ℕ) (hk : 1 ≤ k) (hb : b ≤ s) :
    sepBk k s b ≤
      (6 * k + 20324) * (s + 1) ^ 6 + sepC k * ((s + 1) ^ (k + 1) * (s + 1) ^ (2 * k)) := by
  have hfam := fam_cost_le s (s * (poolB s + 4)) (by omega)
  have p6 : 1 ≤ (s + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have c1 : 6 * k + 20200 ≤ (6 * k + 20200) * (s + 1) ^ 6 := Nat.le_mul_of_pos_right _ p6
  have e1 : (6 * k + 20324) * (s + 1) ^ 6 = 124 * (s + 1) ^ 6 + (6 * k + 20200) * (s + 1) ^ 6 := by
    ring
  have hev := evBound_le k s b hk hb
  have sq : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
  have b1 : (s + 1) ^ 2 + 1 ≤ 2 * (s + 1) ^ 2 := by omega
  have b2 : ((s + 1) ^ 2 + 1) ^ k ≤ (2 * (s + 1) ^ 2) ^ k := Nat.pow_le_pow_left b1 _
  have e2 : (2 * (s + 1) ^ 2) ^ k = 2 ^ k * (s + 1) ^ (2 * k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [e2] at b2
  have prod := Nat.mul_le_mul hev b2
  have e3 : ((13 * k + 170) + (5 * k + 21) * 2 ^ (k + 1)) * (s + 1) ^ (k + 1) *
      (2 ^ k * (s + 1) ^ (2 * k)) = sepC k * ((s + 1) ^ (k + 1) * (s + 1) ^ (2 * k)) := by
    unfold sepC
    ring
  rw [e3] at prod
  unfold sepBk
  omega

/-- paper.tex 1797-1820 with constants: for `b ≤ s`, the step bound `sepB s b` of one search for
a balanced separator (`s = |J|`, `b = |B|`) is at most
`(6K + 20324) (s+1)^6 + sepC K (s+1)^(K+1) (s+1)^(2K)`, where `K = 10074`. -/
theorem sepB_le (s b : ℕ) (hb : b ≤ s) :
    sepB s b ≤ (6 * 10074 + 20324) * (s + 1) ^ 6 +
      sepC 10074 * ((s + 1) ^ (10074 + 1) * (s + 1) ^ (2 * 10074)) := by
  rw [sepB_eq]
  exact sepBk_le 10074 s b (by omega) hb

end EHFPaper.Lang
