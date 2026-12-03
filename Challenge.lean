module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Exp

@[expose] public section

namespace OeisA227463

open scoped BigOperators

def oddBlockPart : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      ∑ j ∈ (Finset.range (n + 1)).filter Even, n.choose j * oddBlockPart (n - j) k

def oddBlockBell (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), oddBlockPart n k

def expSinhPoly (z : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (oddBlockPart n k : ℤ) * z ^ k

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, oddBlockPart n k * n ^ (k - 1)

def aShifted (c : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (oddBlockPart n k : ℤ) * (c * (n : ℤ)) ^ (k - 1)

def centralFactEven : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, k + 1 => centralFactEven m k + (k + 1) ^ 2 * centralFactEven m (k + 1)

def centralFactRowSum (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 m, centralFactEven m k

def oddShiftTri : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k =>
      (if 0 < k then oddShiftTri m (k - 1) else 0) +
        (1 + 2 * k * (k + 1)) * oddShiftTri m k +
        2 * (k + 1) ^ 2 * oddShiftTri m (k + 1) +
        (k + 1) * (k + 2) / 2 * oddShiftTri m (k + 2)

def oddScaledPoly (z : ℤ) (m : ℕ) : ℤ :=
  z * ∑ k ∈ Finset.range (m + 1),
    (4 : ℤ) ^ k * ((z ^ 2 - 1) / 8) ^ k * (oddShiftTri m k : ℤ)

noncomputable def sinhSeries : PowerSeries ℚ :=
  (2⁻¹ : ℚ) • (PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ))

noncomputable def arcsinhSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 1 then
      (-1 : ℚ) ^ (n / 2) * (Nat.choose (2 * (n / 2)) (n / 2) : ℚ) /
        ((4 : ℚ) ^ (n / 2) * (n : ℚ))
    else 0

noncomputable def arcsinhDivExp : PowerSeries ℚ :=
  arcsinhSeries * PowerSeries.evalNegHom (PowerSeries.exp ℚ)

noncomputable def egf : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ) / (n.factorial : ℚ)

noncomputable def egfShifted (c : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (aShifted c n : ℚ) / (n.factorial : ℚ)

noncomputable def expSinhSeries (z : ℚ) : PowerSeries ℚ :=
  PowerSeries.subst (z • sinhSeries) (PowerSeries.exp ℚ)

def oddPart8n3Mod16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 5
  | 1 => 3
  | 2 => 1
  | 3 => 7
  | 4 => 13
  | 5 => 11
  | 6 => 9
  | _ => 15

def oddPart8n5Mod16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 11
  | 1 => 1
  | 2 => 7
  | 3 => 5
  | 4 => 3
  | 5 => 9
  | 6 => 15
  | _ => 13

theorem egf_reversion_and_lagrange :
    arcsinhDivExp * PowerSeries.exp ℚ = arcsinhSeries ∧
      PowerSeries.constantCoeff egf = 0 ∧
      PowerSeries.subst egf arcsinhDivExp = PowerSeries.X ∧
      PowerSeries.subst arcsinhDivExp egf = PowerSeries.X ∧
      egf = PowerSeries.subst
        (PowerSeries.X * PowerSeries.subst egf (PowerSeries.exp ℚ)) sinhSeries ∧
      (∀ B : PowerSeries ℚ, PowerSeries.constantCoeff B = 0 →
        (PowerSeries.subst B arcsinhDivExp = PowerSeries.X ∨
          B = PowerSeries.subst
            (PowerSeries.X * PowerSeries.subst B (PowerSeries.exp ℚ)) sinhSeries) →
        B = egf) ∧
      ∀ n : ℕ, 1 ≤ n →
        0 < a n ∧
          (n.factorial : ℚ) * PowerSeries.coeff n egf = (a n : ℚ) ∧
          (a n : ℚ) = ((n - 1).factorial : ℚ) * PowerSeries.coeff n (expSinhSeries (n : ℚ)) ∧
          (n : ℤ) * (a n : ℤ) = expSinhPoly (n : ℤ) n := by
  sorry

theorem egfShifted_functional_and_lagrange (c : ℤ) :
    PowerSeries.constantCoeff (egfShifted c) = 0 ∧
      egfShifted c = PowerSeries.subst
        (PowerSeries.X * PowerSeries.subst ((c : ℚ) • egfShifted c) (PowerSeries.exp ℚ))
        sinhSeries ∧
      (∀ B : PowerSeries ℚ, PowerSeries.constantCoeff B = 0 →
        B = PowerSeries.subst
          (PowerSeries.X * PowerSeries.subst ((c : ℚ) • B) (PowerSeries.exp ℚ)) sinhSeries →
        B = egfShifted c) ∧
      ∀ n : ℕ, 1 ≤ n →
        (n.factorial : ℚ) * PowerSeries.coeff n (egfShifted c) = (aShifted c n : ℚ) ∧
          (c * (n : ℤ)) * aShifted c n = expSinhPoly (c * (n : ℤ)) n := by
  sorry

theorem odd_index_scaled_and_dyadic_periodicity :
    (∀ (z : ℤ), Odd z → ∀ m : ℕ,
      expSinhPoly z (2 * m + 1) = (2 : ℤ) ^ m * oddScaledPoly z m) ∧
    (∀ (z : ℤ) (s m : ℕ), 1 ≤ s →
      oddScaledPoly z (m + 2 ^ (s + 1)) ≡ oddScaledPoly z m [ZMOD (2 : ℤ) ^ s]) ∧
    (∀ m : ℕ,
      oddBlockBell (2 * m + 1) = 2 ^ m * oddShiftTri m 0 ∧
        (m % 4 ≠ 3 → padicValNat 2 (oddBlockBell (2 * m + 1)) = m) ∧
        oddBlockBell (2 * m) % 2 = 1) ∧
    (∀ (s m : ℕ), 1 ≤ s →
      (oddBlockBell (2 * (m + 2 ^ (s + 1)) + 1) / 2 ^ (m + 2 ^ (s + 1)) : ℤ) ≡
        (oddBlockBell (2 * m + 1) / 2 ^ m : ℤ) [ZMOD (2 : ℤ) ^ s]) := by
  sorry

theorem bala_two_adic_conjectures (n : ℕ) :
    padicValNat 2 (a (8 * n + 1)) = 4 * n ∧
      padicValNat 2 (a (8 * n + 3)) = 4 * n + 1 ∧
      padicValNat 2 (a (8 * n + 5)) = 4 * n + 2 ∧
      padicValNat 2 (a (8 * n + 4)) = 8 * n + 4 := by
  sorry

theorem odd_index_mod16_and_shifted_branch :
    (∀ n : ℕ,
      (a (8 * n + 1) / 2 ^ (4 * n)) % 16 =
          (if n % 2 = 0 then 1 else if n % 4 = 1 then 5 else 13) ∧
        (a (8 * n + 3) / 2 ^ (4 * n + 1)) % 16 = oddPart8n3Mod16 n ∧
        (a (8 * n + 5) / 2 ^ (4 * n + 2)) % 16 = oddPart8n5Mod16 n) ∧
    (∀ (z : ℤ), Odd z → ∀ m : ℕ, m % 4 ≠ 3 →
      padicValNat 2 (expSinhPoly z (2 * m + 1)).natAbs = m) ∧
    (∀ (z : ℤ), z % 8 = 3 ∨ z % 8 = 5 → ∀ n : ℕ,
      padicValNat 2 (expSinhPoly z (8 * n + 7)).natAbs = 4 * n + 5) ∧
    (∀ (c : ℤ), c % 8 = 3 ∨ c % 8 = 5 → ∀ n : ℕ,
      padicValNat 2 (aShifted c (8 * n + 7)).natAbs = 4 * n + 5) := by
  sorry

theorem odd_index_8n_add_7_hensel_classification :
    (∀ n : ℕ, 2 ^ (4 * n + 6) ∣ a (8 * n + 7)) ∧
    (∀ s n : ℕ, 1 ≤ s →
      (a (8 * (n + 2 ^ (s + 1)) + 7) / 2 ^ (4 * (n + 2 ^ (s + 1)) + 6) : ℤ) -
        (a (8 * n + 7) / 2 ^ (4 * n + 6) : ℤ) ≡ (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)]) ∧
    (∀ n : ℕ, (n % 8 = 0 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 7) →
      padicValNat 2 (a (8 * n + 7)) = 4 * n + 6) ∧
    (∀ n : ℕ, (n % 8 = 1 ∨ n % 8 = 2) →
      padicValNat 2 (a (8 * n + 7)) = 4 * n + 7) ∧
    (∃! ν₁ : ℤ_[2], ((2 : ℤ_[2]) ^ 3) ∣ (ν₁ - 5) ∧
      ∀ n : ℕ, n % 8 = 5 →
        (n : ℤ_[2]) ≠ ν₁ ∧
          padicValNat 2 (a (8 * n + 7)) = 4 * n + 5 + ((n : ℤ_[2]) - ν₁).valuation) ∧
    (∀ ν₁ : ℤ_[2], ((2 : ℤ_[2]) ^ 3) ∣ (ν₁ - 5) →
      (∀ n : ℕ, n % 8 = 5 →
        padicValNat 2 (a (8 * n + 7)) = 4 * n + 5 + ((n : ℤ_[2]) - ν₁).valuation) →
      ((2 : ℤ_[2]) ^ 8) ∣ (ν₁ - 133)) ∧
    (∃! ν₂ : ℤ_[2], ((2 : ℤ_[2]) ^ 3) ∣ (ν₂ - 6) ∧
      ∀ n : ℕ, n % 8 = 6 →
        (n : ℤ_[2]) ≠ ν₂ ∧
          padicValNat 2 (a (8 * n + 7)) = 4 * n + 5 + ((n : ℤ_[2]) - ν₂).valuation) ∧
    (∀ ν₂ : ℤ_[2], ((2 : ℤ_[2]) ^ 3) ∣ (ν₂ - 6) →
      (∀ n : ℕ, n % 8 = 6 →
        padicValNat 2 (a (8 * n + 7)) = 4 * n + 5 + ((n : ℤ_[2]) - ν₂).valuation) →
      ((2 : ℤ_[2]) ^ 8) ∣ (ν₂ - 150)) := by
  sorry

theorem even_index_central_factorial_and_complete_hensel :
    (∀ m : ℕ, 1 ≤ m →
      a (2 * m) = 2 ^ (2 * m - 1) *
        ∑ k ∈ Finset.Icc 1 m, centralFactEven m k * m ^ (2 * k - 1)) ∧
    (∀ m : ℕ, 1 ≤ m →
      centralFactRowSum (m + 3) ≡ centralFactRowSum m [MOD 2] ∧
        ∀ s : ℕ, 1 ≤ s →
          (centralFactRowSum (m + 3 * 2 ^ s) : ℤ) ≡
            (centralFactRowSum m : ℤ) [ZMOD (2 : ℤ) ^ (s + 2)]) ∧
    (∀ n : ℕ, 1 ≤ n →
      padicValNat 2 (a (8 * n)) = 8 * n + 1 + padicValNat 2 n ∧
        a (8 * n) / (2 ^ (8 * n + 1) * n) ≡ 1 [MOD 16 * n ^ 2]) ∧
    (∀ n : ℕ,
      padicValNat 2 (a (8 * n + 4)) = 8 * n + 4 ∧
        a (8 * n + 4) / 2 ^ (8 * n + 4) ≡ 10 * n + 5 [MOD 16] ∧
        (1 ≤ n → a (8 * n + 4) / 2 ^ (8 * n + 4) ≡ 21 * (2 * n + 1) [MOD 32])) ∧
    (∀ t : ℕ, 2 ^ (12 * t + 12) ∣ a (12 * t + 10) ∧
      ∀ s : ℕ, 1 ≤ s →
        (a (12 * (t + 2 ^ s) + 10) / 2 ^ (12 * (t + 2 ^ s) + 12) : ℤ) -
          (a (12 * t + 10) / 2 ^ (12 * t + 12) : ℤ) ≡
          (2 : ℤ) ^ (s - 1) [ZMOD (2 : ℤ) ^ s]) ∧
    (∀ n : ℕ, n % 3 ≠ 1 → padicValNat 2 (a (8 * n + 2)) = 8 * n + 1) ∧
    (∃! μ₁ : ℤ_[2], ∀ j : ℕ,
      (j : ℤ_[2]) ≠ μ₁ ∧
        padicValNat 2 (a (8 * (3 * j + 1) + 2)) =
          8 * (3 * j + 1) + 4 + ((j : ℤ_[2]) - μ₁).valuation) ∧
    (∀ μ₁ : ℤ_[2],
      (∀ j : ℕ, padicValNat 2 (a (8 * (3 * j + 1) + 2)) =
        8 * (3 * j + 1) + 4 + ((j : ℤ_[2]) - μ₁).valuation) →
      ((2 : ℤ_[2]) ^ 7) ∣ (μ₁ - 92)) ∧
    (∀ n : ℕ, n % 3 ≠ 2 → padicValNat 2 (a (8 * n + 6)) = 8 * n + 5) ∧
    (∃! μ₂ : ℤ_[2], ∀ j : ℕ,
      (j : ℤ_[2]) ≠ μ₂ ∧
        padicValNat 2 (a (8 * (3 * j + 2) + 6)) =
          8 * (3 * j + 2) + 8 + ((j : ℤ_[2]) - μ₂).valuation) ∧
    (∀ μ₂ : ℤ_[2],
      (∀ j : ℕ, padicValNat 2 (a (8 * (3 * j + 2) + 6)) =
        8 * (3 * j + 2) + 8 + ((j : ℤ_[2]) - μ₂).valuation) →
      ((2 : ℤ_[2]) ^ 7) ∣ (μ₂ - 75)) := by
  sorry

theorem two_adic_parity_envelopes_and_unbounded_excess :
    (∀ m : ℕ, 1 ≤ m → 2 * m - 1 ≤ padicValNat 2 (a (2 * m))) ∧
    (∀ m : ℕ, m ≤ padicValNat 2 (a (2 * m + 1))) ∧
    (∀ K : ℕ,
      (∃ n : ℕ, 1 ≤ n ∧ 8 * n + K ≤ padicValNat 2 (a (8 * n))) ∧
      (∃ n : ℕ, 8 * n + 2 + K ≤ padicValNat 2 (a (8 * n + 2))) ∧
      (∃ n : ℕ, 8 * n + 6 + K ≤ padicValNat 2 (a (8 * n + 6))) ∧
      (∃ n : ℕ, n % 8 = 5 ∧ 4 * n + 3 + K ≤ padicValNat 2 (a (8 * n + 7))) ∧
      (∃ n : ℕ, n % 8 = 6 ∧ 4 * n + 3 + K ≤ padicValNat 2 (a (8 * n + 7)))) := by
  sorry

theorem bala_congruences_and_wieferich_supercongruences :
    (∀ n : ℕ, 1 ≤ n → a (2 * n) ≡ 0 [MOD 2 * n]) ∧
    (∀ n : ℕ, a (2 * n + 1) ≡ 1 [MOD (2 * n + 1) ^ 2] ∧ a (2 * n + 1) ≡ 1 [MOD 2 * n + 1]) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.Coprime n 30 →
      8 * a n ≡ 8 + n ^ 2 * (3 ^ (n - 1) - 1) [MOD n ^ 4]) ∧
    (a 3 = 10 ∧ ∀ p : ℕ, p.Prime → 3 ≤ p → a (p + 1) ≡ 2 [MOD p]) ∧
    (∀ p r : ℕ, p.Prime → 7 ≤ p → 1 ≤ r →
      24 * a (p ^ r) ≡ 24 + p ^ (2 * r) * (3 ^ (p ^ r) - 3) [MOD p ^ (4 * r + 1)] ∧
        a (p ^ r) ≡ 1 [MOD p ^ (2 * r + 1)] ∧
        (∀ e : ℕ, e ≤ 2 * r + 1 →
          (p ^ (2 * r + e) ∣ (a (p ^ r) - 1) ↔ p ^ e ∣ (3 ^ (p - 1) - 1))) ∧
        min (padicValNat p (a (p ^ r) - 1)) (4 * r + 1) =
          min (2 * r + padicValNat p (3 ^ (p - 1) - 1)) (4 * r + 1)) ∧
    (∀ r : ℕ, 1 ≤ r →
      24 * a (5 ^ r) ≡ 24 + 5 ^ (2 * r) * (3 ^ (5 ^ r) - 3) + 24 * 5 ^ (4 * r)
          [MOD 5 ^ (4 * r + 1)] ∧
        a (5 ^ r) ≡ 1 [MOD 5 ^ (2 * r + 1)] ∧
        padicValNat 5 (a (5 ^ r) - 1) = 2 * r + 1) ∧
    (∀ r : ℕ, 1 ≤ r →
      8 * a (3 ^ r) ≡ 8 + 3 ^ (2 * r) * (3 ^ (3 ^ r - 1) - 1) [MOD 3 ^ (4 * r + 1)] ∧
        (2 ≤ r → (8 * (a (3 ^ r) : ℤ)) ≡ 8 - (3 : ℤ) ^ (2 * r) [ZMOD (3 : ℤ) ^ (4 * r + 1)]) ∧
        a (3 ^ r) ≡ 1 [MOD 3 ^ (2 * r)] ∧
        padicValNat 3 (a (3 ^ r) - 1) = 2 * r) := by
  sorry

end OeisA227463

end
