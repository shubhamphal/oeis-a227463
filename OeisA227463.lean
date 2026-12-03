module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Complete 2-Adic Valuation Law and Prime-Power Supercongruences for OEIS A227463

OEIS sequence A227463 (Paul D. Hanna, July 13, 2013) is defined for `n >= 1` by the exponential
generating function `A(x) = sum_{n >= 1} a(n) x^n / n!` equal to the compositional inverse (series
reversion) of `arcsinh(x) / exp(x)`, equivalently `A(x) = sinh(x exp(A(x)))`. On September 3, 2026,
Peter Bala gave the Lagrange formula `a(n) = (n - 1)! [x^n] exp(n sinh(x)) = sum_{k=1}^n T(n, k)
n^{k-1}` (with `T(n, k) = A136630(n, k)`), recorded modular and prime-power supercongruences for
`a(n)`, and conjectured the four exact 2-adic valuations
`v_2(a(8n + 1)) = 4n`, `v_2(a(8n + 3)) = 4n + 1`, `v_2(a(8n + 5)) = 4n + 2`, and
`v_2(a(8n + 4)) = 8n + 4` for all `n >= 0`.

We prove all four of Bala's 2-adic valuation conjectures and extend them to an exact determination
of `v_2(a(n))` for every positive integer `n >= 1` across all eight residue classes modulo `8`,
governed by an unramified block-weighted 2-adic operator filtration and four unique simple 2-adic
Hensel roots `(nu_1, nu_2, mu_1, mu_2)` in `Z_2`. We also establish universal dyadic periodicity
for the rescaled odd-index polynomials `P_{2m+1}(z) / 2^m` (specializing at `z = 1` to the
odd-block Bell numbers A003724) and for the even central-factorial row sums A135920, prove formal
Lagrange inversion for the shifted family `A_c(x) = sinh(x exp(c A_c(x)))`, and establish all of
Bala's stated congruences together with sharpened `mod p^{4r+1}` base-3 Wieferich prime-power
supercongruences for every odd prime `p >= 3` and `r >= 1`.
-/

@[expose] public section

namespace OeisA227463

open scoped BigOperators

/-! ### Public definitions -/

/-- `oddBlockPart n k` (`A136630(n, k)`) is the number of partitions of an `n`-element set into `k`
blocks of odd cardinality, equivalently `n! [x^n] (sinh(x)^k / k!)`. -/
def oddBlockPart : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      ∑ j ∈ (Finset.range (n + 1)).filter Even, n.choose j * oddBlockPart (n - j) k

/-- `oddBlockBell n` (`A003724(n)`) is the number of partitions of an `n`-element set into blocks
of odd cardinality, equivalently `n! [x^n] exp(sinh(x))`. -/
def oddBlockBell (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), oddBlockPart n k

/-- `expSinhPoly z n` is the exponential-hyperbolic Bell polynomial
`P_n(z) = n! [x^n] exp(z sinh(x)) = sum_{k=0}^n T(n, k) z^k` (so `P_n(1) = A003724(n)` and
`P_n(n) = A293022(n)`). -/
def expSinhPoly (z : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (oddBlockPart n k : ℤ) * z ^ k

/-- `a n` is the `n`-th term of OEIS A227463 for `n >= 1` (with `a 0 = 0`), given by
`sum_{k=1}^n T(n, k) n^{k-1} = (n - 1)! [x^n] exp(n sinh(x))`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, oddBlockPart n k * n ^ (k - 1)

/-- `aShifted c n` is the `n`-th coefficient `n! [x^n] A_c(x)` of the shifted functional equation
`A_c(x) = sinh(x exp(c A_c(x)))` for `c : ℤ` and `n >= 1` (with `aShifted c 0 = 0`). -/
def aShifted (c : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (oddBlockPart n k : ℤ) * (c * (n : ℤ)) ^ (k - 1)

/-- `centralFactEven m k` is Riordan's even central factorial number `T(2m, 2k)` (`A036969`),
defined by `T(0, 0) = 1` and `T(2m + 2, 2k + 2) = T(2m, 2k) + (k + 1)^2 T(2m, 2k + 2)`. -/
def centralFactEven : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, k + 1 => centralFactEven m k + (k + 1) ^ 2 * centralFactEven m (k + 1)

/-- `centralFactRowSum m` (`A135920(m)` for `m >= 1`) is the row sum
`S(m) = sum_{k=1}^m T(2m, 2k)` of the even central factorial triangle. -/
def centralFactRowSum (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 m, centralFactEven m k

/-- `oddShiftTri m k` is the rescaled nonnegative integer triangle `d_k(m)` governing the
`(z^2 - 1)`-expansion `P_{2m+1}(z) / 2^m = z sum_{k=0}^m 4^k ((z^2 - 1) / 8)^k d_k(m)`. -/
def oddShiftTri : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k =>
      (if 0 < k then oddShiftTri m (k - 1) else 0) +
        (1 + 2 * k * (k + 1)) * oddShiftTri m k +
        2 * (k + 1) ^ 2 * oddShiftTri m (k + 1) +
        (k + 1) * (k + 2) / 2 * oddShiftTri m (k + 2)

/-- `oddScaledPoly z m` is the rescaled odd-index polynomial `Q_m(z) = P_{2m+1}(z) / 2^m` for odd
integers `z`. -/
def oddScaledPoly (z : ℤ) (m : ℕ) : ℤ :=
  z * ∑ k ∈ Finset.range (m + 1),
    (4 : ℤ) ^ k * ((z ^ 2 - 1) / 8) ^ k * (oddShiftTri m k : ℤ)

/-- Formal power series `sinh(X) = (exp(X) - exp(-X)) / 2` in `ℚ[[X]]`. -/
noncomputable def sinhSeries : PowerSeries ℚ :=
  (2⁻¹ : ℚ) • (PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ))

/-- Formal power series `arcsinh(X) = sum_{m >= 0} (-1)^m C(2m, m) / (4^m (2m + 1)) X^{2m+1}`
in `ℚ[[X]]`. -/
noncomputable def arcsinhSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 1 then
      (-1 : ℚ) ^ (n / 2) * (Nat.choose (2 * (n / 2)) (n / 2) : ℚ) /
        ((4 : ℚ) ^ (n / 2) * (n : ℚ))
    else 0

/-- Formal power series `arcsinh(X) / exp(X) = arcsinh(X) * exp(-X)` in `ℚ[[X]]`. -/
noncomputable def arcsinhDivExp : PowerSeries ℚ :=
  arcsinhSeries * PowerSeries.evalNegHom (PowerSeries.exp ℚ)

/-- Exponential generating function `A(X) = sum_{n >= 1} a(n) X^n / n!` of OEIS A227463. -/
noncomputable def egf : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ) / (n.factorial : ℚ)

/-- Exponential generating function `A_c(X) = sum_{n >= 1} a_c(n) X^n / n!` for the shifted
equation `A_c(X) = sinh(X exp(c A_c(X)))`. -/
noncomputable def egfShifted (c : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (aShifted c n : ℚ) / (n.factorial : ℚ)

/-- Formal power series `exp(z sinh(X))` in `ℚ[[X]]`. -/
noncomputable def expSinhSeries (z : ℚ) : PowerSeries ℚ :=
  PowerSeries.subst (z • sinhSeries) (PowerSeries.exp ℚ)

/-- Exact mod-16 residue of the odd part `a(8n + 3) / 2^{4n+1}` (period `8` in `n`). -/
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

/-- Exact mod-16 residue of the odd part `a(8n + 5) / 2^{4n+2}` (period `8` in `n`). -/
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

/-! ### Section 1. Formal power series, `arcsinh` inversion, and formal Lagrange inversion -/

private noncomputable def coshSeries : PowerSeries ℚ :=
  (2⁻¹ : ℚ) • (PowerSeries.exp ℚ + PowerSeries.evalNegHom (PowerSeries.exp ℚ))

private lemma coeff_evalNegHom (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.evalNegHom f) = (-1 : ℚ) ^ n * PowerSeries.coeff n f := by
  simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]

private lemma coeff_sinhSeries (n : ℕ) :
    PowerSeries.coeff n sinhSeries =
      if Even n then 0 else (n.factorial : ℚ)⁻¹ := by
  simp only [sinhSeries, map_smul, map_sub, coeff_evalNegHom, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, one_div]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := ⟨m, by ring⟩
    have hpow : (-1 : ℚ) ^ (2 * m) = 1 := Even.neg_one_pow hev
    simp [hev, hpow]
  · have hodd : ¬Even (2 * m + 1) := by
      intro ⟨t, ht⟩
      omega
    have hpow : (-1 : ℚ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    simp [hodd, hpow]
    ring

private lemma coeff_coshSeries (n : ℕ) :
    PowerSeries.coeff n coshSeries =
      if Even n then (n.factorial : ℚ)⁻¹ else 0 := by
  simp only [coshSeries, map_smul, map_add, coeff_evalNegHom, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, one_div]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := ⟨m, by ring⟩
    have hpow : (-1 : ℚ) ^ (2 * m) = 1 := Even.neg_one_pow hev
    simp [hev, hpow]
    ring
  · have hodd : ¬Even (2 * m + 1) := by
      intro ⟨t, ht⟩
      omega
    have hpow : (-1 : ℚ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    simp [hodd, hpow]

private lemma constantCoeff_sinhSeries : PowerSeries.constantCoeff sinhSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_sinhSeries]
  simp

private lemma constantCoeff_coshSeries : PowerSeries.constantCoeff coshSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coshSeries]
  simp

private lemma constantCoeff_arcsinhSeries : PowerSeries.constantCoeff arcsinhSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [arcsinhSeries]

private lemma constantCoeff_arcsinhDivExp : PowerSeries.constantCoeff arcsinhDivExp = 0 := by
  simp [arcsinhDivExp, constantCoeff_arcsinhSeries]

private lemma hasSubst_sinhSeries : PowerSeries.HasSubst sinhSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_sinhSeries

private lemma hasSubst_arcsinhSeries : PowerSeries.HasSubst arcsinhSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_arcsinhSeries

private lemma hasSubst_arcsinhDivExp : PowerSeries.HasSubst arcsinhDivExp :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_arcsinhDivExp

private lemma derivative_smul_rat (c : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (c • f) = c • PowerSeries.derivative ℚ f := by
  ext n
  simp [PowerSeries.coeff_derivative]

private lemma subst_smul_X {u : PowerSeries ℚ} (hu : PowerSeries.HasSubst u) (q : ℚ) :
    PowerSeries.subst u (q • (PowerSeries.X : PowerSeries ℚ)) = q • u := by
  rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.subst_mul hu, PowerSeries.subst_X hu]
  congr 1
  simpa using PowerSeries.subst_coe hu (Polynomial.C q)

private lemma constantCoeff_subst_eq {u : PowerSeries ℚ}
    (hu : PowerSeries.constantCoeff u = 0) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (PowerSeries.subst u f) = PowerSeries.constantCoeff f := by
  have hus : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hus,
    finsum_eq_single _ (0 : ℕ)]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, zero_pow hd]

private lemma derivative_evalNegHom_exp :
    PowerSeries.derivative ℚ (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
      -PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
  ext n
  rw [PowerSeries.coeff_derivative, map_neg, coeff_evalNegHom, coeff_evalNegHom,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private lemma derivative_sinhSeries : PowerSeries.derivative ℚ sinhSeries = coshSeries := by
  rw [sinhSeries, coshSeries, derivative_smul_rat, map_sub, PowerSeries.derivative_exp,
    derivative_evalNegHom_exp, sub_neg_eq_add]

private lemma derivative_coshSeries : PowerSeries.derivative ℚ coshSeries = sinhSeries := by
  rw [sinhSeries, coshSeries, derivative_smul_rat, map_add, PowerSeries.derivative_exp,
    derivative_evalNegHom_exp, ← sub_eq_add_neg]

private lemma coshSeries_sq_sub_sinhSeries_sq :
    coshSeries ^ 2 - sinhSeries ^ 2 = 1 := by
  have hprod : PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ) = 1 :=
    PowerSeries.exp_mul_exp_neg_eq_one
  have hc : coshSeries = PowerSeries.C (2⁻¹ : ℚ) *
      (PowerSeries.exp ℚ + PowerSeries.evalNegHom (PowerSeries.exp ℚ)) := by
    rw [coshSeries, Algebra.smul_def]; rfl
  have hs : sinhSeries = PowerSeries.C (2⁻¹ : ℚ) *
      (PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) := by
    rw [sinhSeries, Algebra.smul_def]; rfl
  have h4 : (4 : PowerSeries ℚ) * (PowerSeries.C (2⁻¹ : ℚ)) ^ 2 = 1 := by
    rw [show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from map_ofNat PowerSeries.C 4,
      ← map_pow, ← map_mul]
    norm_num
  rw [hc, hs]
  calc
    (PowerSeries.C (2⁻¹ : ℚ) *
          (PowerSeries.exp ℚ + PowerSeries.evalNegHom (PowerSeries.exp ℚ))) ^ 2 -
        (PowerSeries.C (2⁻¹ : ℚ) *
          (PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ))) ^ 2
        = ((4 : PowerSeries ℚ) * (PowerSeries.C (2⁻¹ : ℚ)) ^ 2) *
            (PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ)) := by ring
    _ = 1 := by rw [h4, hprod, mul_one]

private lemma exp_subst_zero :
    PowerSeries.subst (0 : PowerSeries ℚ) (PowerSeries.exp ℚ) = 1 := by
  ext n
  rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.zero']
  cases n with
  | zero =>
      rw [finsum_eq_single _ (0 : ℕ)]
      · simp [PowerSeries.coeff_exp]
      · intro d hd; simp [zero_pow hd]
  | succ m =>
      rw [finsum_eq_zero_of_forall_eq_zero]
      · simp
      · intro d; cases d with
        | zero => simp
        | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

private lemma derivative_expSinhSeries (z : ℚ) :
    PowerSeries.derivative ℚ (expSinhSeries z) = z • (expSinhSeries z * coshSeries) := by
  have hzs : PowerSeries.HasSubst (z • sinhSeries) := hasSubst_sinhSeries.smul' z
  rw [expSinhSeries, PowerSeries.derivative_subst hzs, PowerSeries.derivative_exp,
    derivative_smul_rat, derivative_sinhSeries, mul_smul_comm]

private lemma exp_subst_add {f g : PowerSeries ℚ}
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0) :
    PowerSeries.subst (f + g) (PowerSeries.exp ℚ) =
      PowerSeries.subst f (PowerSeries.exp ℚ) * PowerSeries.subst g (PowerSeries.exp ℚ) := by
  have hf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hfg : PowerSeries.HasSubst (f + g) := hf.add hg
  have hneg : ∀ u : PowerSeries ℚ, PowerSeries.HasSubst u →
      PowerSeries.subst u (PowerSeries.exp ℚ) * PowerSeries.subst (-u) (PowerSeries.exp ℚ) = 1 := by
    intro u hu
    have heval : PowerSeries.subst (-u) (PowerSeries.exp ℚ) =
        PowerSeries.subst u (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) := by
      have hnu : PowerSeries.HasSubst (-u) := by simpa using hu.smul' (-1 : ℚ)
      ext k
      rw [PowerSeries.coeff_subst' hnu, PowerSeries.coeff_subst' hu]
      refine finsum_congr fun d => ?_
      rw [coeff_evalNegHom]
      have hneg1 : (-u) ^ d = (-1 : ℚ) ^ d • u ^ d := by
        rw [neg_eq_neg_one_mul, mul_pow, Algebra.smul_def, map_pow, map_neg, map_one]
      rw [hneg1, map_smul]
      simp only [smul_eq_mul]
      ring
    rw [heval, ← PowerSeries.subst_mul hu, PowerSeries.exp_mul_exp_neg_eq_one]
    simpa using PowerSeries.subst_coe hu (1 : Polynomial ℚ)
  have hderiv : ∀ u : PowerSeries ℚ, PowerSeries.HasSubst u →
      PowerSeries.derivative ℚ (PowerSeries.subst u (PowerSeries.exp ℚ)) =
        PowerSeries.subst u (PowerSeries.exp ℚ) * PowerSeries.derivative ℚ u := by
    intro u hu
    rw [PowerSeries.derivative_subst hu, PowerSeries.derivative_exp]
  have hnf : PowerSeries.HasSubst (-f) := by simpa using hf.smul' (-1 : ℚ)
  have hng : PowerSeries.HasSubst (-g) := by simpa using hg.smul' (-1 : ℚ)
  set W : PowerSeries ℚ :=
    PowerSeries.subst (f + g) (PowerSeries.exp ℚ) *
      PowerSeries.subst (-f) (PowerSeries.exp ℚ) *
      PowerSeries.subst (-g) (PowerSeries.exp ℚ)
  have hW1 : W = 1 := by
    apply PowerSeries.derivative.ext
    · rw [PowerSeries.derivative_one]
      simp only [W, Derivation.leibniz, smul_eq_mul,
        hderiv (f + g) hfg, hderiv (-f) hnf, hderiv (-g) hng, map_add, map_neg]
      ring
    · have hc : ∀ u : PowerSeries ℚ, PowerSeries.constantCoeff u = 0 →
          PowerSeries.constantCoeff (PowerSeries.subst u (PowerSeries.exp ℚ)) = 1 := by
        intro u hu
        rw [constantCoeff_subst_eq hu, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [PowerSeries.coeff_exp]
      simp [W, hc (f + g) (by simp [hf0, hg0]), hc (-f) (by simp [hf0]),
        hc (-g) (by simp [hg0])]
  calc
    PowerSeries.subst (f + g) (PowerSeries.exp ℚ)
        = W * (PowerSeries.subst f (PowerSeries.exp ℚ) *
            PowerSeries.subst g (PowerSeries.exp ℚ)) := by
            simp only [W]
            calc
              PowerSeries.subst (f + g) (PowerSeries.exp ℚ)
                  = PowerSeries.subst (f + g) (PowerSeries.exp ℚ) *
                      (PowerSeries.subst f (PowerSeries.exp ℚ) *
                        PowerSeries.subst (-f) (PowerSeries.exp ℚ)) *
                      (PowerSeries.subst g (PowerSeries.exp ℚ) *
                        PowerSeries.subst (-g) (PowerSeries.exp ℚ)) := by
                      rw [hneg f hf, hneg g hg, mul_one, mul_one]
              _ = _ := by ring
    _ = PowerSeries.subst f (PowerSeries.exp ℚ) * PowerSeries.subst g (PowerSeries.exp ℚ) := by
        rw [hW1, one_mul]

private lemma exp_subst_neg {f : PowerSeries ℚ} (hf0 : PowerSeries.constantCoeff f = 0) :
    PowerSeries.subst f (PowerSeries.exp ℚ) * PowerSeries.subst (-f) (PowerSeries.exp ℚ) = 1 := by
  rw [← exp_subst_add hf0 (by simp [hf0]), add_neg_cancel, exp_subst_zero]

private lemma exp_subst_natMul {f : PowerSeries ℚ} (hf0 : PowerSeries.constantCoeff f = 0) :
    ∀ n : ℕ, PowerSeries.subst ((n : ℚ) • f) (PowerSeries.exp ℚ) =
      (PowerSeries.subst f (PowerSeries.exp ℚ)) ^ n
  | 0 => by simp [exp_subst_zero]
  | n + 1 => by
      have hsplit : ((n + 1 : ℕ) : ℚ) • f = (n : ℚ) • f + f := by
        rw [Nat.cast_succ, add_smul, one_smul]
      rw [hsplit, exp_subst_add (by simp [hf0]) hf0, exp_subst_natMul hf0 n, pow_succ]

/-- `(d/dX arcsinh(X))^2 * (1 + X^2) = 1` via the differential equation of `(1 + X^2)^{-1/2}`. -/
private lemma derivative_arcsinhSeries_sq_mul :
    (PowerSeries.derivative ℚ arcsinhSeries) ^ 2 * (1 + PowerSeries.X ^ 2) = 1 := by
  set h : PowerSeries ℚ := PowerSeries.derivative ℚ arcsinhSeries
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n h =
      if n % 2 = 0 then
        (-1 : ℚ) ^ (n / 2) * (Nat.choose (2 * (n / 2)) (n / 2) : ℚ) / (4 : ℚ) ^ (n / 2)
      else 0 := by
    intro n
    rw [show h = PowerSeries.derivative ℚ arcsinhSeries from rfl, PowerSeries.coeff_derivative]
    simp only [arcsinhSeries, PowerSeries.coeff_mk]
    by_cases he : n % 2 = 0
    · have ho : (n + 1) % 2 = 1 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      simp only [he, ho, hdiv, ↓reduceIte]
      push_cast
      field_simp
    · have ho : (n + 1) % 2 = 0 := by omega
      simp [he, ho]
  -- Prove `(1 + X^2) * D h + X * h = 0`, hence `D(h^2 * (1 + X^2)) = 0`.
  have hode : (1 + PowerSeries.X ^ 2) * PowerSeries.derivative ℚ h + PowerSeries.X * h = 0 := by
    ext n
    simp only [map_add, map_zero, add_mul, one_mul, PowerSeries.coeff_derivative]
    cases n with
    | zero =>
        have hX2 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * PowerSeries.derivative ℚ h) = 0 := by
          rw [PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow']
          simp
        have hX1 : PowerSeries.coeff 0 (PowerSeries.X * h) = 0 := by
          simp [PowerSeries.coeff_zero_X_mul]
        rw [hX2, hX1, hcoeff 1]
        norm_num
    | succ m =>
        have hX1 : PowerSeries.coeff (m + 1) (PowerSeries.X * h) = PowerSeries.coeff m h :=
          (PowerSeries.coeff_succ_X_mul m h)
        have hX2 : PowerSeries.coeff (m + 1) (PowerSeries.X ^ 2 * PowerSeries.derivative ℚ h) =
            if m = 0 then 0 else PowerSeries.coeff (m - 1) (PowerSeries.derivative ℚ h) := by
          cases m with
          | zero =>
              rw [PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow']
              simp
          | succ r =>
              rw [PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow']
              simp
        rw [hX1, hX2]
        by_cases hm0 : m = 0
        · subst hm0
          simp only [↓reduceIte, hcoeff 2, hcoeff 0]
          norm_num
        · simp only [hm0, ↓reduceIte, PowerSeries.coeff_derivative]
          have hm1 : m - 1 + 1 = m := by omega
          rw [hm1, hcoeff (m + 2), hcoeff m]
          by_cases hme : m % 2 = 0
          · set k : ℕ := m / 2
            have hm_eq : m = 2 * k := by omega
            have hm2e : (m + 2) % 2 = 0 := by omega
            have hm2d : (m + 2) / 2 = k + 1 := by omega
            simp only [hme, hm2e, hm2d, ↓reduceIte]
            have hck : (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
                2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) := by
              have h2 : Nat.choose (2 * k + 2) (k + 1) * (k + 1) =
                  (2 * k + 2) * Nat.choose (2 * k + 1) k := by
                simpa [mul_comm] using (Nat.add_one_mul_choose_eq (2 * k + 1) k).symm
              have h1' : Nat.choose (2 * k + 1) k * (k + 1) =
                  Nat.choose (2 * k) k * (k + 1) + Nat.choose (2 * k) (k + 1) * (k + 1) := by
                have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
                  rw [← Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)]
                  congr 1; omega
                rw [hsym, Nat.choose_succ_succ (2 * k) k, add_mul]
              have h3 : Nat.choose (2 * k) (k + 1) * (k + 1) = Nat.choose (2 * k) k * k := by
                have := Nat.choose_succ_right_eq (2 * k) k
                simpa [show 2 * k - k = k by omega] using this
              have h5 : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
                  2 * (2 * k + 1) * Nat.choose (2 * k) k := by
                rw [show 2 * (k + 1) = 2 * k + 2 by ring, h2,
                  show (2 * k + 2) * Nat.choose (2 * k + 1) k =
                    2 * (Nat.choose (2 * k + 1) k * (k + 1)) by ring, h1', h3]
                ring
              have hcast : ((Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) : ℕ) : ℚ) =
                  ((2 * (2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) := by exact_mod_cast h5
              push_cast at hcast ⊢
              linarith
            have h4pos : (4 : ℚ) ^ (k + 1) ≠ 0 := by positivity
            have h4kpos : (4 : ℚ) ^ k ≠ 0 := by positivity
            have hm_cast : ((m - 1 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) := by
              have : ((m - 1 + 1 : ℕ) : ℚ) = (2 * k : ℚ) := by
                rw [hm1]; exact_mod_cast hm_eq
              push_cast at this; exact this
            have hm2_cast : ((m + 1 : ℕ) : ℚ) + 1 = 2 * ((k : ℚ) + 1) := by
              rw [hm_eq]; push_cast; ring
            rw [hm2_cast, hm_cast, pow_succ (-1 : ℚ), pow_succ (4 : ℚ)]
            have hck' : (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) * ((k : ℚ) + 1) =
                2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) := by
              push_cast at hck; exact hck
            field_simp
            linear_combination (-2 : ℚ) * (-1 : ℚ) ^ k * hck'
          · simp [hme]
  apply PowerSeries.derivative.ext
  · have hdX2 : PowerSeries.derivative ℚ (1 + PowerSeries.X ^ 2 : PowerSeries ℚ) =
        2 * PowerSeries.X := by
      rw [map_add, PowerSeries.derivative_one, zero_add, PowerSeries.derivative_pow]; simp [two_mul]
    have hdh2 : PowerSeries.derivative ℚ (h ^ 2) = 2 * h * PowerSeries.derivative ℚ h := by
      rw [PowerSeries.derivative_pow]
      simp [mul_assoc]
    calc
      PowerSeries.derivative ℚ (h ^ 2 * (1 + PowerSeries.X ^ 2))
          = h ^ 2 * PowerSeries.derivative ℚ (1 + PowerSeries.X ^ 2) +
              (1 + PowerSeries.X ^ 2) * PowerSeries.derivative ℚ (h ^ 2) := by
            rw [Derivation.leibniz]; simp only [smul_eq_mul]
      _ = 2 * h * ((1 + PowerSeries.X ^ 2) * PowerSeries.derivative ℚ h + PowerSeries.X * h) := by
            rw [hdX2, hdh2]; ring
      _ = 0 := by rw [hode, mul_zero]
      _ = PowerSeries.derivative ℚ (1 : PowerSeries ℚ) := by simp
  · have hc0 : PowerSeries.constantCoeff h = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff 0]
      simp
    simp [hc0]

private lemma arcsinh_subst_sinh :
    PowerSeries.subst sinhSeries arcsinhSeries = PowerSeries.X := by
  set g : PowerSeries ℚ := PowerSeries.subst sinhSeries arcsinhSeries
  set d : PowerSeries ℚ := PowerSeries.derivative ℚ g
  have hdsq : d ^ 2 = 1 := by
    have hd : d = PowerSeries.subst sinhSeries (PowerSeries.derivative ℚ arcsinhSeries) *
        coshSeries := by
      simp only [d, g, PowerSeries.derivative_subst hasSubst_sinhSeries, derivative_sinhSeries]
    have hsub := congr_arg (PowerSeries.subst sinhSeries) derivative_arcsinhSeries_sq_mul
    rw [PowerSeries.subst_mul hasSubst_sinhSeries, PowerSeries.subst_pow hasSubst_sinhSeries,
      PowerSeries.subst_add hasSubst_sinhSeries, PowerSeries.subst_pow hasSubst_sinhSeries,
      PowerSeries.subst_X hasSubst_sinhSeries] at hsub
    have h1 : PowerSeries.subst sinhSeries (1 : PowerSeries ℚ) = 1 := by
      simpa using PowerSeries.subst_coe hasSubst_sinhSeries (1 : Polynomial ℚ)
    rw [h1] at hsub
    have hcs : 1 + sinhSeries ^ 2 = coshSeries ^ 2 := by
      have := coshSeries_sq_sub_sinhSeries_sq
      calc
        1 + sinhSeries ^ 2 = (coshSeries ^ 2 - sinhSeries ^ 2) + sinhSeries ^ 2 := by rw [this]
        _ = coshSeries ^ 2 := by ring
    rw [hd, mul_pow, hcs.symm, hsub]
  have hd1 : d = 1 := by
    have hfac : (d - 1) * (d + 1) = 0 := by
      calc
        (d - 1) * (d + 1) = d ^ 2 - 1 := by ring
        _ = 0 := by rw [hdsq, sub_self]
    have hd0 : PowerSeries.constantCoeff d = 1 := by
      rw [show d = PowerSeries.derivative ℚ g from rfl,
        show g = PowerSeries.subst sinhSeries arcsinhSeries from rfl,
        PowerSeries.derivative_subst hasSubst_sinhSeries, derivative_sinhSeries, map_mul,
        constantCoeff_subst_eq constantCoeff_sinhSeries, constantCoeff_coshSeries, mul_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
      simp [arcsinhSeries]
    have hne : d + 1 ≠ 0 := by
      intro h0
      have : PowerSeries.constantCoeff (d + 1) = 0 := by simp [h0]
      rw [map_add, hd0, map_one] at this
      norm_num at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  apply PowerSeries.derivative.ext
  · simpa [d] using hd1
  · simp [g, constantCoeff_subst_eq constantCoeff_sinhSeries, constantCoeff_arcsinhSeries]

/-- General compositional left-to-right inverse lemma in `ℚ[[X]]` for series with `f(0) = 0`
and `f'(0) = 1`. -/
private lemma right_inv_of_left_inv {f g : PowerSeries ℚ}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f = 1)
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hfg : PowerSeries.subst f g = PowerSeries.X) :
    PowerSeries.subst g f = PowerSeries.X := by
  have hf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  set w : PowerSeries ℚ := PowerSeries.subst g f
  have hw0 : PowerSeries.constantCoeff w = 0 := by
    simp [w, constantCoeff_subst_eq hg0, hf0]
  have hfw : PowerSeries.subst w g = g := by
    rw [show w = PowerSeries.subst g f from rfl, ← PowerSeries.subst_comp_subst_apply hf hg, hfg,
      PowerSeries.subst_X hg]
  have hg1 : PowerSeries.coeff 1 g = 1 := by
    have h1 := congr_arg (PowerSeries.coeff 1) hfg
    rw [PowerSeries.coeff_subst' hf, PowerSeries.coeff_one_X] at h1
    rw [finsum_eq_single _ (1 : ℕ)] at h1
    · simp only [pow_one, hf1, mul_one, smul_eq_mul] at h1
      exact h1
    · intro d hd
      cases d with
      | zero => simp
      | succ m =>
          cases m with
          | zero => exact absurd rfl hd
          | succ r =>
              have hzero : PowerSeries.coeff 1 (f ^ (r + 2)) = 0 := by
                have hdvd : PowerSeries.X ^ (r + 2) ∣ f ^ (r + 2) :=
                  pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hf0) (r + 2)
                rcases hdvd with ⟨q, hq⟩
                rw [hq, PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow']
                simp
              simp [hzero]
  -- Prove `coeff n (w - X) = 0` by strong induction on `n` using `subst w g = subst X g`.
  suffices hdiff : ∀ n : ℕ, PowerSeries.coeff n w = PowerSeries.coeff n (PowerSeries.X) by
    ext n; exact hdiff n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hw0
      | succ m =>
          have hpow_eq : ∀ d : ℕ, 2 ≤ d →
              PowerSeries.coeff (m + 1) (w ^ d) =
                PowerSeries.coeff (m + 1) ((PowerSeries.X : PowerSeries ℚ) ^ d) := by
            intro d hd
            obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
            clear hd
            induction r generalizing m with
            | zero =>
                rw [Nat.zero_add, pow_two, pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
                apply Finset.sum_congr rfl
                intro p hp
                rw [Finset.mem_antidiagonal] at hp
                rcases Nat.eq_zero_or_pos p.1 with h1 | h1
                · simp [h1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0]
                · rcases Nat.eq_zero_or_pos p.2 with h2 | h2
                  · simp [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0]
                  · rw [ih p.1 (by omega), ih p.2 (by omega)]
            | succ r ihr =>
                rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ w (r + 2),
                  pow_succ (PowerSeries.X : PowerSeries ℚ) (r + 2),
                  PowerSeries.coeff_mul, PowerSeries.coeff_mul]
                apply Finset.sum_congr rfl
                intro p hp
                rw [Finset.mem_antidiagonal] at hp
                rcases Nat.eq_zero_or_pos p.2 with h2 | h2
                · simp [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0]
                · rcases Nat.eq_zero_or_pos p.1 with h1 | h1
                  · have h0w : PowerSeries.constantCoeff (w ^ (r + 2)) = 0 := by
                      rw [map_pow, hw0, zero_pow (by omega)]
                    have h0x : PowerSeries.constantCoeff
                        ((PowerSeries.X : PowerSeries ℚ) ^ (r + 2)) = 0 := by
                      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
                    rw [h1, PowerSeries.coeff_zero_eq_constantCoeff_apply,
                      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0w, h0x, zero_mul,
                      zero_mul]
                  · have h1eq : PowerSeries.coeff p.1 (w ^ (r + 2)) =
                        PowerSeries.coeff p.1 ((PowerSeries.X : PowerSeries ℚ) ^ (r + 2)) := by
                      obtain ⟨u, hu⟩ : ∃ u, p.1 = u + 1 := ⟨p.1 - 1, by omega⟩
                      rw [hu]
                      exact ihr u (fun k hk => ih k (by omega))
                    rw [h1eq, ih p.2 (by omega)]
          have hw : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' hw0
          have hx : PowerSeries.HasSubst (PowerSeries.X : PowerSeries ℚ) :=
            PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
          have heq' : PowerSeries.coeff (m + 1) (PowerSeries.subst w g) =
              PowerSeries.coeff (m + 1) (PowerSeries.subst (PowerSeries.X : PowerSeries ℚ) g) := by
            rw [hfw, PowerSeries.X_subst]
          rw [PowerSeries.coeff_subst' hw, PowerSeries.coeff_subst' hx] at heq'
          have hfin : ∀ u : PowerSeries ℚ, PowerSeries.constantCoeff u = 0 →
              ∀ d : ℕ, m + 1 < d → PowerSeries.coeff (m + 1) (u ^ d) = 0 := by
            intro u hu d hd
            rcases pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hu) d with ⟨q, hq⟩
            rw [hq, PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow']
            simp [show ¬(d ≤ m + 1) by omega]
          have hsum_eq : ∀ u : PowerSeries ℚ, PowerSeries.constantCoeff u = 0 →
              (∑ᶠ d : ℕ, PowerSeries.coeff d g • PowerSeries.coeff (m + 1) (u ^ d)) =
                ∑ d ∈ Finset.range (m + 2),
                  PowerSeries.coeff d g * PowerSeries.coeff (m + 1) (u ^ d) := by
            intro u hu
            rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 2))]
            · simp [smul_eq_mul]
            · intro d hd
              simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
              exact Finset.mem_range.mpr (by
                by_contra hge
                exact hd (by rw [hfin u hu d (by omega), mul_zero]))
          rw [hsum_eq w hw0, hsum_eq PowerSeries.X (by simp)] at heq'
          have hsplit : ∀ u : PowerSeries ℚ,
              ∑ d ∈ Finset.range (m + 2),
                  PowerSeries.coeff d g * PowerSeries.coeff (m + 1) (u ^ d) =
                PowerSeries.coeff 1 g * PowerSeries.coeff (m + 1) u +
                  ∑ d ∈ Finset.Ico 2 (m + 2),
                    PowerSeries.coeff d g * PowerSeries.coeff (m + 1) (u ^ d) := by
            intro u
            rw [Finset.sum_range_succ']
            simp only [pow_zero, PowerSeries.coeff_one, show m + 1 ≠ 0 by omega, ↓reduceIte,
              mul_zero, add_zero]
            rw [Finset.sum_range_succ', pow_one, add_comm]
            congr 1
            refine Finset.sum_nbij (fun k => k + 2) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
            · intro k1 _ k2 _ h; dsimp at h; omega
            · intro d hd
              simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range]
              simp only [Finset.mem_coe, Finset.mem_Ico] at hd
              exact ⟨d - 2, by omega, by omega⟩
            · intro k _; rfl
          rw [hsplit w, hsplit PowerSeries.X, hg1, one_mul, one_mul] at heq'
          have htail :
              ∑ d ∈ Finset.Ico 2 (m + 2),
                  PowerSeries.coeff d g * PowerSeries.coeff (m + 1) (w ^ d) =
                ∑ d ∈ Finset.Ico 2 (m + 2),
                  PowerSeries.coeff d g *
                    PowerSeries.coeff (m + 1) ((PowerSeries.X : PowerSeries ℚ) ^ d) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [Finset.mem_Ico] at hd
            rw [hpow_eq d hd.1]
          linarith

private lemma sinh_subst_arcsinh :
    PowerSeries.subst arcsinhSeries sinhSeries = PowerSeries.X :=
  right_inv_of_left_inv constantCoeff_sinhSeries
    (by rw [coeff_sinhSeries]; simp) constantCoeff_arcsinhSeries arcsinh_subst_sinh

/-- Existence of a formal compositional inverse for any `F ∈ ℚ[[X]]` with `F(0) = 0, F'(0) = 1`. -/
private noncomputable def compInvCoeff (F : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      -∑ d ∈ (Finset.range (m + 1)).attach,
        have : d.1 + 1 < m + 2 := Nat.succ_lt_succ (Finset.mem_range.mp d.2)
        compInvCoeff F (d.1 + 1) * PowerSeries.coeff (m + 2) (F ^ (d.1 + 1))

private lemma compInvCoeff_def (F : PowerSeries ℚ) (m : ℕ) :
    compInvCoeff F (m + 2) =
      -∑ d ∈ Finset.Icc 1 (m + 1), compInvCoeff F d * PowerSeries.coeff (m + 2) (F ^ d) := by
  rw [compInvCoeff, neg_inj, Finset.sum_attach (Finset.range (m + 1))
    (fun d => compInvCoeff F (d + 1) * PowerSeries.coeff (m + 2) (F ^ (d + 1)))]
  refine Finset.sum_nbij (fun d => d + 1) ?_ ?_ ?_ ?_
  · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Icc]; omega
  · intro a _ b _ h; dsimp at h; omega
  · intro k hk
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range]
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨k - 1, by omega, by omega⟩
  · intro _ _; rfl

private lemma existsUnique_compositional_inv (F : PowerSeries ℚ)
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F = 1) :
    ∃! A : PowerSeries ℚ,
      PowerSeries.constantCoeff A = 0 ∧
        PowerSeries.subst A F = PowerSeries.X ∧
        PowerSeries.subst F A = PowerSeries.X := by
  have hF : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' hF0
  set A : PowerSeries ℚ := PowerSeries.mk (compInvCoeff F)
  have hA0 : PowerSeries.constantCoeff A = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [A, compInvCoeff]
  have hFA : PowerSeries.subst F A = PowerSeries.X := by
    ext n
    rw [PowerSeries.coeff_subst' hF]
    have hfin : ∀ d : ℕ, n < d → PowerSeries.coeff n (F ^ d) = 0 := by
      intro d hd
      rcases pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hF0) d with ⟨q, hq⟩
      rw [hq, PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow']
      simp [show ¬(d ≤ n) by omega]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · simp only [smul_eq_mul, A, PowerSeries.coeff_mk]
      cases n with
      | zero => simp [compInvCoeff]
      | succ k =>
          cases k with
          | zero =>
              simp [Finset.sum_range_succ, compInvCoeff, hF1]
          | succ m =>
              rw [Finset.sum_range_succ]
              have hdiag : PowerSeries.coeff (m + 2) (F ^ (m + 2)) = 1 := by
                have hq : ∃ G : PowerSeries ℚ, F = PowerSeries.X * G ∧
                    PowerSeries.constantCoeff G = 1 := by
                  rcases PowerSeries.X_dvd_iff.mpr hF0 with ⟨G, hG⟩
                  refine ⟨G, hG, ?_⟩
                  have := congr_arg (PowerSeries.coeff 1) hG
                  rw [hF1, PowerSeries.coeff_succ_X_mul,
                    PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
                  exact this.symm
                rcases hq with ⟨G, rfl, hG0⟩
                rw [mul_pow, PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow']
                simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
              have hsplit : ∑ x ∈ Finset.range (m + 2),
                  compInvCoeff F x * PowerSeries.coeff (m + 2) (F ^ x) =
                ∑ x ∈ Finset.Icc 1 (m + 1),
                  compInvCoeff F x * PowerSeries.coeff (m + 2) (F ^ x) := by
                symm
                apply Finset.sum_subset
                · intro x hx
                  rw [Finset.mem_Icc] at hx
                  exact Finset.mem_range.mpr (by omega)
                · intro x hx hnot
                  rw [Finset.mem_range] at hx
                  rw [Finset.mem_Icc] at hnot
                  have hx0 : x = 0 := by omega
                  simp [hx0, compInvCoeff]
              rw [hdiag, mul_one, hsplit, compInvCoeff_def F m]
              simp [PowerSeries.coeff_X]
    · intro d hd
      simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
      exact Finset.mem_range.mpr (by
        by_contra hge
        exact hd (by rw [hfin d (by omega), mul_zero]))
  have hAF : PowerSeries.subst A F = PowerSeries.X :=
    right_inv_of_left_inv hF0 hF1 hA0 hFA
  refine ⟨A, ⟨hA0, hAF, hFA⟩, ?_⟩
  rintro B ⟨hB0, hBF, _⟩
  have hB : PowerSeries.HasSubst B := PowerSeries.HasSubst.of_constantCoeff_zero' hB0
  calc
    B = PowerSeries.subst B PowerSeries.X := (PowerSeries.subst_X hB).symm
    _ = PowerSeries.subst B (PowerSeries.subst F A) := by rw [hFA]
    _ = PowerSeries.subst (PowerSeries.subst B F) A :=
        (PowerSeries.subst_comp_subst_apply hF hB A)
    _ = PowerSeries.subst PowerSeries.X A := by rw [hBF]
    _ = A := PowerSeries.X_subst A

/-- `n! [x^n] exp(z sinh(x)) = sum_{k=0}^n T(n, k) z^k` in `ℚ[[x]]`. -/
private lemma coeff_expSinhSeries (z : ℚ) (n : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (expSinhSeries z) =
      ∑ k ∈ Finset.range (n + 1), (oddBlockPart n k : ℚ) * z ^ k := by
  have hderiv : PowerSeries.derivative ℚ (expSinhSeries z) =
      z • (coshSeries * expSinhSeries z) := by
    rw [derivative_expSinhSeries z, mul_comm]
  induction n using Nat.strong_induction_on with
  | h m ihm =>
      cases m with
      | zero =>
          rw [expSinhSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
            constantCoeff_subst_eq (by simp [constantCoeff_sinhSeries]),
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
          simp [PowerSeries.coeff_exp, oddBlockPart]
      | succ r =>
                have hcr := congr_arg (PowerSeries.coeff r) hderiv
                rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul,
                  PowerSeries.coeff_mul] at hcr
                have hfr : ((r + 1).factorial : ℚ) *
                    PowerSeries.coeff (r + 1) (expSinhSeries z) =
                  z * ∑ j ∈ (Finset.range (r + 1)).filter Even,
                    (r.choose j : ℚ) *
                      ∑ k ∈ Finset.range (r - j + 1), (oddBlockPart (r - j) k : ℚ) * z ^ k := by
                  have hs : ((r + 1).factorial : ℚ) *
                      PowerSeries.coeff (r + 1) (expSinhSeries z) =
                    (r.factorial : ℚ) *
                      (PowerSeries.coeff (r + 1) (expSinhSeries z) * ((r : ℚ) + 1)) := by
                    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
                  rw [hs, hcr, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
                    ← mul_assoc, mul_comm (r.factorial : ℚ) z, mul_assoc, Finset.mul_sum,
                    Finset.sum_filter]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro j hj
                  rw [Finset.mem_range_succ_iff] at hj
                  have hch : (r.factorial : ℚ) =
                      (r.choose j : ℚ) * (j.factorial : ℚ) * ((r - j).factorial : ℚ) := by
                    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm
                  rw [coeff_coshSeries]
                  split_ifs with hev
                  · have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
                    have hih := ihm (r - j) (by omega)
                    calc
                      (r.factorial : ℚ) * ((j.factorial : ℚ)⁻¹ *
                          PowerSeries.coeff (r - j) (expSinhSeries z))
                          = (r.choose j : ℚ) * (((j.factorial : ℚ) * (j.factorial : ℚ)⁻¹) *
                              (((r - j).factorial : ℚ) *
                                PowerSeries.coeff (r - j) (expSinhSeries z))) := by
                            rw [hch]; ring
                      _ = (r.choose j : ℚ) *
                            ∑ k ∈ Finset.range (r - j + 1),
                              (oddBlockPart (r - j) k : ℚ) * z ^ k := by
                            rw [mul_inv_cancel₀ hjf, one_mul, hih]
                  · ring
                rw [hfr]
                -- Swap sums over `j` and `k` (note `oddBlockPart m k = 0` for `k > m`).
                have hgt : ∀ u v : ℕ, u < v → oddBlockPart u v = 0 := by
                  intro u
                  induction u using Nat.strong_induction_on with
                  | h u ihu =>
                      intro v hv
                      cases u with
                      | zero =>
                          cases v with
                          | zero => omega
                          | succ w => simp [oddBlockPart]
                      | succ p =>
                          cases v with
                          | zero => omega
                          | succ w =>
                              simp only [oddBlockPart]
                              apply Finset.sum_eq_zero
                              intro j _
                              rw [ihu (p - j) (by omega) w (by omega), mul_zero]
                rw [Finset.sum_range_succ']
                simp only [oddBlockPart, Nat.cast_zero, zero_mul, add_zero]
                have hext : ∀ j ∈ (Finset.range (r + 1)).filter Even,
                    ∑ k ∈ Finset.range (r - j + 1), (oddBlockPart (r - j) k : ℚ) * z ^ k =
                      ∑ k ∈ Finset.range (r + 1), (oddBlockPart (r - j) k : ℚ) * z ^ k := by
                  intro j hj
                  apply Finset.sum_subset (Finset.range_mono (by omega))
                  intro k _ hnot
                  rw [Finset.mem_range] at hnot
                  rw [hgt (r - j) k (by omega)]
                  simp
                calc
                  z * ∑ j ∈ (Finset.range (r + 1)).filter Even,
                      (r.choose j : ℚ) *
                        ∑ k ∈ Finset.range (r - j + 1), (oddBlockPart (r - j) k : ℚ) * z ^ k
                      = z * ∑ j ∈ (Finset.range (r + 1)).filter Even,
                          ∑ k ∈ Finset.range (r + 1),
                            (r.choose j : ℚ) * (oddBlockPart (r - j) k : ℚ) * z ^ k := by
                        congr 1
                        apply Finset.sum_congr rfl
                        intro j hj
                        rw [hext j hj, Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro k _; ring
                  _ = ∑ k ∈ Finset.range (r + 1),
                        (∑ j ∈ (Finset.range (r + 1)).filter Even,
                          (r.choose j : ℚ) * (oddBlockPart (r - j) k : ℚ)) * z ^ (k + 1) := by
                        rw [Finset.sum_comm, Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro k _
                        rw [Finset.sum_mul, Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro j _; rw [pow_succ]; ring
                  _ = ∑ k ∈ Finset.range (r + 1),
                        (oddBlockPart (r + 1) (k + 1) : ℚ) * z ^ (k + 1) := by
                        apply Finset.sum_congr rfl
                        intro k _
                        simp [oddBlockPart, Nat.cast_sum, Nat.cast_mul]

private lemma coeff_expSinhSeries_int (z : ℤ) (n : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (expSinhSeries (z : ℚ)) =
      (expSinhPoly z n : ℚ) := by
  rw [coeff_expSinhSeries]
  simp [expSinhPoly, Int.cast_sum, Int.cast_mul, Int.cast_pow]

/-- Formal Lagrange inversion for the shifted equation `A_c(X) = sinh(X exp(c A_c(X)))` and its
equivalent reversion `arcsinh(X) exp(-c X)`. -/
private noncomputable def arcsinhDivExpShifted (c : ℤ) : PowerSeries ℚ :=
  arcsinhSeries * PowerSeries.subst ((-(c : ℚ)) • PowerSeries.X) (PowerSeries.exp ℚ)

private lemma arcsinhDivExpShifted_one : arcsinhDivExpShifted 1 = arcsinhDivExp := by
  simp only [arcsinhDivExpShifted, arcsinhDivExp, Int.cast_one]
  congr 1
  ext n
  have hsub : PowerSeries.HasSubst ((-1 : ℚ) • (PowerSeries.X : PowerSeries ℚ)) :=
    PowerSeries.HasSubst.smul_X' (-1 : ℚ)
  rw [PowerSeries.coeff_subst' hsub, coeff_evalNegHom]
  have hnegX : ∀ d : ℕ, ((-1 : ℚ) • (PowerSeries.X : PowerSeries ℚ)) ^ d =
      (-1 : ℚ) ^ d • (PowerSeries.X : PowerSeries ℚ) ^ d := fun _ => smul_pow _ _ _
  rw [finsum_eq_single _ n]
  · rw [hnegX n, map_smul, PowerSeries.coeff_X_pow_self]; simp [mul_comm]
  · intro d hd
    rw [hnegX d, map_smul, PowerSeries.coeff_X_pow, if_neg (Ne.symm hd)]; simp

private lemma shifted_reversion_core (c : ℤ) :
    let F := arcsinhDivExpShifted c
    let A := egfShifted c
    PowerSeries.constantCoeff A = 0 ∧
      PowerSeries.subst A F = PowerSeries.X ∧
      PowerSeries.subst F A = PowerSeries.X ∧
      A = PowerSeries.subst
        (PowerSeries.X * PowerSeries.subst ((c : ℚ) • A) (PowerSeries.exp ℚ)) sinhSeries ∧
      ∀ B : PowerSeries ℚ, PowerSeries.constantCoeff B = 0 →
        (PowerSeries.subst B F = PowerSeries.X ∨
          B = PowerSeries.subst
            (PowerSeries.X * PowerSeries.subst ((c : ℚ) • B) (PowerSeries.exp ℚ)) sinhSeries) →
        B = A := by
  intro F A
  have hnx : PowerSeries.HasSubst ((-(c : ℚ)) • (PowerSeries.X : PowerSeries ℚ)) :=
    PowerSeries.HasSubst.smul_X' (-(c : ℚ))
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    simp [F, arcsinhDivExpShifted, constantCoeff_arcsinhSeries]
  have hF1 : PowerSeries.coeff 1 F = 1 := by
    simp only [F, arcsinhDivExpShifted, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero,
      zero_add]
    have ha0 : PowerSeries.coeff 0 arcsinhSeries = 0 := by simp [arcsinhSeries]
    have ha1 : PowerSeries.coeff 1 arcsinhSeries = 1 := by simp [arcsinhSeries]
    have he0 : PowerSeries.coeff 0
        (PowerSeries.subst ((-(c : ℚ)) • (PowerSeries.X : PowerSeries ℚ)) (PowerSeries.exp ℚ)) =
        1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_eq (by simp),
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [PowerSeries.coeff_exp]
    rw [ha0, ha1, he0]; ring
  obtain ⟨B, ⟨hB0, hBF, hFB⟩, hBuniq⟩ := existsUnique_compositional_inv F hF0 hF1
  have hF : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' hF0
  -- Equivalence between `subst D F = X` and `D = sinh(X * exp(c * D))` for `D(0) = 0`.
  have hfunc_iff : ∀ D : PowerSeries ℚ, PowerSeries.constantCoeff D = 0 →
      (PowerSeries.subst D F = PowerSeries.X ↔
        D = PowerSeries.subst
          (PowerSeries.X * PowerSeries.subst ((c : ℚ) • D) (PowerSeries.exp ℚ)) sinhSeries) := by
    intro D hD0
    have hD : PowerSeries.HasSubst D := PowerSeries.HasSubst.of_constantCoeff_zero' hD0
    have hcD : PowerSeries.HasSubst ((c : ℚ) • D) := hD.smul' (c : ℚ)
    have hncD : PowerSeries.HasSubst (-(c : ℚ) • D) := hD.smul' (-(c : ℚ))
    have hsubF : PowerSeries.subst D F =
        PowerSeries.subst D arcsinhSeries *
          PowerSeries.subst ((-(c : ℚ)) • D) (PowerSeries.exp ℚ) := by
      simp only [F, arcsinhDivExpShifted, PowerSeries.subst_mul hD]
      congr 1
      rw [PowerSeries.subst_comp_subst_apply hnx hD, subst_smul_X hD]
    have hinvD : PowerSeries.subst ((-(c : ℚ)) • D) (PowerSeries.exp ℚ) *
        PowerSeries.subst ((c : ℚ) • D) (PowerSeries.exp ℚ) = 1 := by
      have : (-(c : ℚ)) • D = -((c : ℚ) • D) := by rw [neg_smul]
      rw [this, mul_comm]
      exact exp_subst_neg (by simp [hD0])
    have hXe : PowerSeries.HasSubst
        (PowerSeries.X * PowerSeries.subst ((c : ℚ) • D) (PowerSeries.exp ℚ)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    constructor
    · intro hDF
      have has : PowerSeries.subst D arcsinhSeries =
          PowerSeries.X * PowerSeries.subst ((c : ℚ) • D) (PowerSeries.exp ℚ) := by
        calc
          PowerSeries.subst D arcsinhSeries
              = PowerSeries.subst D arcsinhSeries *
                  (PowerSeries.subst ((-(c : ℚ)) • D) (PowerSeries.exp ℚ) *
                    PowerSeries.subst ((c : ℚ) • D) (PowerSeries.exp ℚ)) := by
                rw [hinvD, mul_one]
          _ = PowerSeries.subst D F * PowerSeries.subst ((c : ℚ) • D) (PowerSeries.exp ℚ) := by
                rw [hsubF, mul_assoc]
          _ = PowerSeries.X * PowerSeries.subst ((c : ℚ) • D) (PowerSeries.exp ℚ) := by
                rw [hDF]
      calc
        D = PowerSeries.subst D PowerSeries.X := (PowerSeries.subst_X hD).symm
        _ = PowerSeries.subst D (PowerSeries.subst arcsinhSeries sinhSeries) := by
            rw [sinh_subst_arcsinh]
        _ = PowerSeries.subst (PowerSeries.subst D arcsinhSeries) sinhSeries :=
            (PowerSeries.subst_comp_subst_apply hasSubst_arcsinhSeries hD sinhSeries)
        _ = PowerSeries.subst
              (PowerSeries.X * PowerSeries.subst ((c : ℚ) • D) (PowerSeries.exp ℚ)) sinhSeries := by
            rw [has]
    · intro hDeq
      have has : PowerSeries.subst D arcsinhSeries =
          PowerSeries.X * PowerSeries.subst ((c : ℚ) • D) (PowerSeries.exp ℚ) := by
        nth_rw 1 [hDeq]
        rw [← PowerSeries.subst_comp_subst_apply hasSubst_sinhSeries hXe, arcsinh_subst_sinh,
          PowerSeries.subst_X hXe]
      rw [hsubF, has, mul_assoc, mul_comm (PowerSeries.subst ((c : ℚ) • D) _), hinvD, mul_one]
  -- Extract coefficients of `B` via formal Lagrange inversion on `H = X exp(-c sinh X)`.
  have hBcoeff : B = A := by
    set V : PowerSeries ℚ := expSinhSeries (-(c : ℚ))
    set W : PowerSeries ℚ := expSinhSeries (c : ℚ)
    set H : PowerSeries ℚ := PowerSeries.X * V
    have hVW : V * W = 1 := by
      simp only [V, W, expSinhSeries]
      have : (-(c : ℚ)) • sinhSeries = -((c : ℚ) • sinhSeries) := neg_smul _ _
      rw [this, mul_comm]
      exact exp_subst_neg (by simp [constantCoeff_sinhSeries])
    have hH0 : PowerSeries.constantCoeff H = 0 := by simp [H]
    have hH : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero' hH0
    have hFH : F.subst sinhSeries = H := by
      simp only [F, arcsinhDivExpShifted, PowerSeries.subst_mul hasSubst_sinhSeries,
        arcsinh_subst_sinh, H, V, expSinhSeries]
      congr 1
      rw [PowerSeries.subst_comp_subst_apply hnx hasSubst_sinhSeries,
        subst_smul_X hasSubst_sinhSeries]
    have hBH : PowerSeries.subst H B = sinhSeries := by
      rw [← hFH, ← PowerSeries.subst_comp_subst_apply hF hasSubst_sinhSeries, hFB,
        PowerSeries.subst_X hasSubst_sinhSeries]
    have hdBH : PowerSeries.subst H (PowerSeries.derivative ℚ B) *
        PowerSeries.derivative ℚ H = coshSeries := by
      have := congr_arg (PowerSeries.derivative ℚ) hBH
      simpa [PowerSeries.derivative_subst hH, derivative_sinhSeries] using this
    have hdV : PowerSeries.derivative ℚ V = (-(c : ℚ)) • (coshSeries * V) := by
      rw [show V = expSinhSeries (-(c : ℚ)) from rfl, derivative_expSinhSeries, mul_comm]
    have hdH : PowerSeries.derivative ℚ H = V + PowerSeries.X * PowerSeries.derivative ℚ V := by
      simp [H, Derivation.leibniz, smul_eq_mul, add_comm]
    -- Key residue lemma: for `1 <= k <= n`, `[X^{n-k}] (W^{n-k+1} * H') = if k = n then 1 else 0`.
    have hres : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
        PowerSeries.coeff (n - k) (W ^ (n - k + 1) * PowerSeries.derivative ℚ H) =
          if k = n then 1 else 0 := by
      intro n k hk hkn
      set m : ℕ := n - k
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have hkn' : k = n := by omega
        have hWV : W * V = 1 := by rw [mul_comm, hVW]
        have hWX : W * (PowerSeries.X * PowerSeries.derivative ℚ V) =
            PowerSeries.X * (W * PowerSeries.derivative ℚ V) := by ring
        rw [hm0, zero_add, pow_one, if_pos hkn', hdH, mul_add, hWV, hWX,
          map_add, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_zero_X_mul, add_zero]
      · have hk_ne : k ≠ n := by omega
        simp only [hk_ne, ↓reduceIte]
        have hdWm : PowerSeries.derivative ℚ (W ^ m) =
            -(m : ℚ) • (W ^ (m + 1) * PowerSeries.derivative ℚ V) := by
          have hdW : PowerSeries.derivative ℚ W = (c : ℚ) • (coshSeries * W) := by
            rw [show W = expSinhSeries (c : ℚ) from rfl, derivative_expSinhSeries, mul_comm]
          rw [PowerSeries.derivative_pow, hdW, hdV]
          have hqs : ∀ (r : ℚ) (u : PowerSeries ℚ), r • u = PowerSeries.C r * u := by
            intro r u; rw [Algebra.smul_def]; rfl
          have hmc : (m : PowerSeries ℚ) = PowerSeries.C (m : ℚ) := by simp
          simp only [hqs, hmc, map_neg, neg_mul]
          have h1 : W ^ (m + 1) = W ^ m * W := pow_succ W m
          have h2 : W ^ (m - 1) * W = W ^ m := by
            rw [← pow_succ, show m - 1 + 1 = m by omega]
          calc
            PowerSeries.C (m : ℚ) * W ^ (m - 1) * (PowerSeries.C (c : ℚ) * (coshSeries * W))
                = PowerSeries.C (m : ℚ) * PowerSeries.C (c : ℚ) * coshSeries *
                    (W ^ (m - 1) * W) := by ring
            _ = PowerSeries.C (m : ℚ) * PowerSeries.C (c : ℚ) * coshSeries * (W ^ m * (V * W)) := by
                rw [h2, hVW, mul_one]
            _ = -(PowerSeries.C (m : ℚ) *
                  (W ^ (m + 1) * -(PowerSeries.C (c : ℚ) * (coshSeries * V)))) := by
                rw [h1]; ring
        have hid : (m : ℚ) • (W ^ (m + 1) * PowerSeries.derivative ℚ H) =
            (m : ℚ) • W ^ m - PowerSeries.X * PowerSeries.derivative ℚ (W ^ m) := by
          have hqs : ∀ (r : ℚ) (u : PowerSeries ℚ), r • u = PowerSeries.C r * u := by
            intro r u; rw [Algebra.smul_def]; rfl
          rw [hdH, hdWm, mul_add, show W ^ (m + 1) * V = W ^ m * (V * W) by rw [pow_succ]; ring,
            hVW, mul_one]
          simp only [hqs, map_neg]
          ring
        have hcm := congr_arg (PowerSeries.coeff m) hid
        obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        rw [map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul] at hcm
        have hxd : PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative ℚ (W ^ m)) =
            (m : ℚ) * PowerSeries.coeff m (W ^ m) := by
          rw [hr, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
          push_cast; ring
        rw [hxd, sub_self] at hcm
        have hmne : (m : ℚ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hcm).resolve_left hmne
    ext n
    cases n with
    | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hB0]
        simp [A, egfShifted]
    | succ m =>
        set n := m + 1
        have hnpos : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
        -- Multiply `hdBH` by `W^n` and take `coeff m` (`m = n - 1`).
        have hlhs : PowerSeries.coeff m
            (W ^ n * (PowerSeries.subst H (PowerSeries.derivative ℚ B) *
              PowerSeries.derivative ℚ H)) =
            (n : ℚ) * PowerSeries.coeff n B := by
          rw [← mul_assoc, mul_comm (W ^ n), mul_assoc]
          -- Rewrite directly via expanding `subst H (derivative B)`.
          have hexp : PowerSeries.coeff m
              (PowerSeries.subst H (PowerSeries.derivative ℚ B) *
                (W ^ n * PowerSeries.derivative ℚ H)) =
              ∑ j ∈ Finset.range n,
                PowerSeries.coeff j (PowerSeries.derivative ℚ B) *
                  PowerSeries.coeff (m - j) (W ^ (n - j) * PowerSeries.derivative ℚ H) := by
            rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
            have hsub_term : ∀ p ≤ m,
                PowerSeries.coeff p (PowerSeries.subst H (PowerSeries.derivative ℚ B)) =
                  ∑ j ∈ Finset.range (p + 1),
                    PowerSeries.coeff j (PowerSeries.derivative ℚ B) *
                      PowerSeries.coeff (p - j) (V ^ j) := by
              intro p _
              rw [PowerSeries.coeff_subst' hH,
                finsum_eq_sum_of_support_subset _ (s := Finset.range (p + 1))]
              · apply Finset.sum_congr rfl
                intro j hj
                rw [Finset.mem_range_succ_iff] at hj
                simp only [smul_eq_mul, H, mul_pow, PowerSeries.X_pow_mul,
                  PowerSeries.coeff_mul_X_pow', hj, ↓reduceIte]
              · intro d hd
                simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
                exact Finset.mem_range.mpr (by
                  by_contra hge
                  apply hd
                  simp [H, mul_pow, PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow',
                    show ¬(d ≤ p) by omega])
            calc
              ∑ p ∈ Finset.range (m + 1),
                  PowerSeries.coeff p (PowerSeries.subst H (PowerSeries.derivative ℚ B)) *
                    PowerSeries.coeff (m - p) (W ^ n * PowerSeries.derivative ℚ H)
                  = ∑ p ∈ Finset.range n, ∑ j ∈ Finset.range n,
                      if j ≤ p then
                        PowerSeries.coeff j (PowerSeries.derivative ℚ B) *
                          (PowerSeries.coeff (p - j) (V ^ j) *
                            PowerSeries.coeff (m - p) (W ^ n * PowerSeries.derivative ℚ H))
                      else 0 := by
                    apply Finset.sum_congr rfl
                    intro p hp
                    rw [Finset.mem_range] at hp
                    rw [hsub_term p (by omega), Finset.sum_mul, ← Finset.sum_filter]
                    have hfilt : (Finset.range n).filter (fun j => j ≤ p) =
                        Finset.range (p + 1) := by
                      ext j; simp [Finset.mem_range]; omega
                    rw [hfilt]
                    apply Finset.sum_congr rfl
                    intro j _; ring
              _ = ∑ j ∈ Finset.range n,
                    PowerSeries.coeff j (PowerSeries.derivative ℚ B) *
                      PowerSeries.coeff (m - j)
                        (V ^ j * (W ^ n * PowerSeries.derivative ℚ H)) := by
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [Finset.mem_range] at hj
                    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
                      Finset.mul_sum]
                    rw [← Finset.sum_filter]
                    refine Finset.sum_bij (fun p _ => p - j) ?_ ?_ ?_ ?_
                    · intro p hp
                      simp only [Finset.mem_filter, Finset.mem_range] at hp
                      rw [Finset.mem_range]; omega
                    · intro p1 hp1 p2 hp2 h
                      simp only [Finset.mem_filter, Finset.mem_range] at hp1 hp2
                      omega
                    · intro q hq
                      rw [Finset.mem_range] at hq
                      exact ⟨q + j, Finset.mem_filter.mpr
                        ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
                    · intro p hp
                      simp only [Finset.mem_filter, Finset.mem_range] at hp
                      have hmp : m - j - (p - j) = m - p := by omega
                      rw [hmp]
              _ = _ := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [Finset.mem_range] at hj
                    have hvwj : V ^ j * W ^ n = W ^ (n - j) := by
                      have hsplit : n = j + (n - j) := by omega
                      nth_rw 1 [hsplit]
                      rw [pow_add, ← mul_assoc, ← mul_pow, hVW, one_pow, one_mul]
                    rw [← mul_assoc, hvwj]
          rw [hexp]
          rw [Finset.sum_eq_single m]
          · simp only [Nat.sub_self, show n - m = 1 by omega]
            have hr1 := hres n n hnpos le_rfl
            simp only [Nat.sub_self, zero_add, ↓reduceIte] at hr1
            rw [hr1, mul_one, PowerSeries.coeff_derivative]
            have hn_eq : (n : ℚ) = (m : ℚ) + 1 := by simp [n]
            rw [show m + 1 = n from rfl, hn_eq]; ring
          · intro j hj hne
            rw [Finset.mem_range] at hj
            have h1 : m - j = n - (j + 1) := by omega
            have h2 : n - j = n - (j + 1) + 1 := by omega
            have h3 : j + 1 ≠ n := by omega
            rw [h1, h2, hres n (j + 1) (by omega) (by omega)]
            simp [h3]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        have hrhs : PowerSeries.coeff m (W ^ n * coshSeries) =
            (aShifted c n : ℚ) / ((n - 1).factorial : ℚ) := by
          have hWn : W ^ n = expSinhSeries ((c : ℚ) * (n : ℚ)) := by
            simp only [W, expSinhSeries]
            rw [← exp_subst_natMul (by simp [constantCoeff_sinhSeries]) n, smul_smul, mul_comm]
          rcases eq_or_ne c 0 with rfl | hc0
          · have hW1 : W = 1 := by
              simp only [W, expSinhSeries, Int.cast_zero, zero_smul]
              simpa using exp_subst_natMul constantCoeff_sinhSeries 0
            rw [hW1, one_pow, one_mul, coeff_coshSeries]
            have ha0 : (aShifted 0 n : ℚ) = (oddBlockPart n 1 : ℚ) := by
              simp only [aShifted, zero_mul]
              rw [Finset.sum_eq_single 1]
              · simp
              · intro k hk hne
                rw [Finset.mem_Icc] at hk
                rw [zero_pow (by omega), mul_zero]
              · intro hmem
                exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hnpos⟩) hmem
            have hob1 : oddBlockPart n 1 = if Even m then 1 else 0 := by
              change oddBlockPart (m + 1) 1 = if Even m then 1 else 0
              simp only [oddBlockPart]
              split_ifs with hev
              · rw [Finset.sum_eq_single m]
                · simp [oddBlockPart]
                · intro j hj hne
                  simp only [Finset.mem_filter, Finset.mem_range] at hj
                  obtain ⟨u, hu⟩ : ∃ u, m - j = u + 1 := ⟨m - j - 1, by omega⟩
                  simp [hu, oddBlockPart]
                · intro hmem
                  exact absurd (Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr (by omega), hev⟩) hmem
              · apply Finset.sum_eq_zero
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_range] at hj
                have hne : j ≠ m := fun h => hev (h ▸ hj.2)
                obtain ⟨u, hu⟩ : ∃ u, m - j = u + 1 := ⟨m - j - 1, by omega⟩
                simp [hu, oddBlockPart]
            rw [ha0, hob1]
            change (if Even m then (m.factorial : ℚ)⁻¹ else 0) =
              ((if Even m then (1 : ℕ) else 0 : ℕ) : ℚ) / (m.factorial : ℚ)
            split_ifs <;> simp [one_div]
          · have hcn : (c : ℚ) * (n : ℚ) ≠ 0 :=
              mul_ne_zero (Int.cast_ne_zero.mpr hc0) (by positivity)
            have hdWn := derivative_expSinhSeries ((c : ℚ) * (n : ℚ))
            have hcd := congr_arg (PowerSeries.coeff m) hdWn
            rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul, ← hWn] at hcd
            have hpoly := coeff_expSinhSeries ((c : ℚ) * (n : ℚ)) n
            have hpoly_eq : ∑ k ∈ Finset.range (n + 1),
                (oddBlockPart n k : ℚ) * ((c : ℚ) * (n : ℚ)) ^ k =
                ((c : ℚ) * (n : ℚ)) * (aShifted c n : ℚ) := by
              rw [Finset.sum_range_succ']
              have h0 : oddBlockPart n 0 = 0 := by simp [n, oddBlockPart]
              rw [h0, Nat.cast_zero, zero_mul, add_zero]
              simp only [aShifted, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
                Finset.mul_sum]
              refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
              · intro k hk
                rw [Finset.mem_range] at hk
                rw [Finset.mem_Icc]; omega
              · intro k1 _ k2 _ h; omega
              · intro k hk
                rw [Finset.mem_Icc] at hk
                exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro k _
                simp only [Nat.add_sub_cancel, pow_succ]; ring
            rw [hpoly_eq] at hpoly
            have hfac_n : (n.factorial : ℚ) = (n : ℚ) * (m.factorial : ℚ) := by
              change ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ)
              rw [Nat.factorial_succ, Nat.cast_mul]
            have hmf : (m.factorial : ℚ) ≠ 0 := by positivity
            apply mul_left_cancel₀ hcn
            apply mul_left_cancel₀ hmf
            calc
              (m.factorial : ℚ) * (((c : ℚ) * (n : ℚ)) * PowerSeries.coeff m (W ^ n * coshSeries))
                  = (n.factorial : ℚ) *
                      PowerSeries.coeff n (expSinhSeries ((c : ℚ) * (n : ℚ))) := by
                    have hcd' : (c : ℚ) * (n : ℚ) * PowerSeries.coeff m (W ^ n * coshSeries) =
                        PowerSeries.coeff n (expSinhSeries ((c : ℚ) * (n : ℚ))) * (n : ℚ) := by
                      simpa [n, hWn] using hcd.symm
                    rw [hcd', hfac_n]; ring
              _ = (m.factorial : ℚ) *
                    (((c : ℚ) * (n : ℚ)) * ((aShifted c n : ℚ) / (m.factorial : ℚ))) := by
                    rw [hpoly]; field_simp
        rw [hdBH] at hlhs
        rw [hrhs] at hlhs
        simp only [A, egfShifted, PowerSeries.coeff_mk, show n ≠ 0 by omega, ↓reduceIte]
        have hn_ne : (n : ℚ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℚ) ≠ 0 := by positivity
        have hfac_n : (n.factorial : ℚ) = (n : ℚ) * (m.factorial : ℚ) := by
          change ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ)
          rw [Nat.factorial_succ, Nat.cast_mul]
        change PowerSeries.coeff n B = (aShifted c n : ℚ) / (n.factorial : ℚ)
        change (aShifted c n : ℚ) / (m.factorial : ℚ) = (n : ℚ) * PowerSeries.coeff n B at hlhs
        rw [hfac_n]
        apply mul_left_cancel₀ hn_ne
        rw [← hlhs]
        field_simp
  rw [hBcoeff] at hB0 hBF hFB hBuniq
  refine ⟨hB0, hBF, hFB, (hfunc_iff A hB0).mp hBF, ?_⟩
  intro D hD0 hcond
  have hDF : PowerSeries.subst D F = PowerSeries.X := by
    rcases hcond with h1 | h2
    · exact h1
    · exact (hfunc_iff D hD0).mpr h2
  have hD1 : PowerSeries.coeff 1 D = 1 := by
    have hD : PowerSeries.HasSubst D := PowerSeries.HasSubst.of_constantCoeff_zero' hD0
    have h1 := congr_arg (PowerSeries.coeff 1) hDF
    rw [PowerSeries.coeff_subst' hD, PowerSeries.coeff_one_X, finsum_eq_single _ (1 : ℕ)] at h1
    · simpa [hF1] using h1
    · intro d hd
      cases d with
      | zero => simp
      | succ u =>
          cases u with
          | zero => exact absurd rfl hd
          | succ v =>
              rcases pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hD0) (v + 2) with ⟨q, hq⟩
              rw [hq, PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow']
              simp
  exact hBuniq D ⟨hD0, hDF, right_inv_of_left_inv hD0 hD1 hF0 hDF⟩

/-! ### Section 2. Combinatorial properties of `oddBlockPart`, `a`, and `centralFactEven` -/

private lemma oddBlockPart_gt_zero {n k : ℕ} (h : n < k) : oddBlockPart n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
      cases n with
      | zero =>
          cases k with
          | zero => omega
          | succ k => simp [oddBlockPart]
      | succ n =>
          cases k with
          | zero => omega
          | succ k =>
              simp only [oddBlockPart]
              apply Finset.sum_eq_zero
              intro j _
              rw [ih (n - j) (by omega) (by omega), mul_zero]

private lemma oddBlockPart_diag (n : ℕ) : oddBlockPart n n = 1 := by
  induction n with
  | zero => simp [oddBlockPart]
  | succ n ih =>
      simp only [oddBlockPart]
      rw [Finset.sum_eq_single 0]
      · simp [ih]
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        rw [oddBlockPart_gt_zero (by omega), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Even.zero⟩) hmem

private lemma oddBlockPart_parity_zero :
    ∀ n k : ℕ, n % 2 ≠ k % 2 → oddBlockPart n k = 0
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, h => by
      simp only [oddBlockPart]
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rcases hj.2 with ⟨t, rfl⟩
      rw [oddBlockPart_parity_zero (n - (t + t)) k (by omega), mul_zero]

private lemma oddBlockPart_one_odd (m : ℕ) : oddBlockPart (2 * m + 1) 1 = 1 := by
  simp only [oddBlockPart]
  rw [Finset.sum_eq_single (2 * m)]
  · simp [oddBlockPart]
  · intro j hj hne
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨u, hu⟩ : ∃ u, 2 * m - j = u + 1 := ⟨2 * m - j - 1, by omega⟩
    simp [hu, oddBlockPart]
  · intro hmem
    exact absurd (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨m, by ring⟩⟩) hmem

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  unfold a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, ?_⟩
  rw [oddBlockPart_diag, one_mul]
  exact Nat.pow_pos (by omega)

private lemma aShifted_one (n : ℕ) : aShifted 1 n = (a n : ℤ) := by
  simp [aShifted, a, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

private lemma egfShifted_one : egfShifted 1 = egf := by
  ext n
  simp [egfShifted, egf, aShifted_one]

private lemma mul_aShifted_eq_expSinhPoly (c : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (c * (n : ℤ)) * aShifted c n = expSinhPoly (c * (n : ℤ)) n := by
  unfold aShifted expSinhPoly
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [oddBlockPart, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]; omega
  · intro k1 hk1 k2 hk2 h
    rw [Finset.mem_Icc] at hk1 hk2; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hpow_k : (c * ((m : ℤ) + 1)) * (c * ((m : ℤ) + 1)) ^ (k - 1) =
        (c * ((m : ℤ) + 1)) ^ k := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    calc
      c * ((m : ℤ) + 1) * ((oddBlockPart (m + 1) k : ℤ) * (c * ((m : ℤ) + 1)) ^ (k - 1))
          = (oddBlockPart (m + 1) k : ℤ) *
              ((c * ((m : ℤ) + 1)) * (c * ((m : ℤ) + 1)) ^ (k - 1)) := by ring
      _ = (oddBlockPart (m + 1) k : ℤ) * (c * ((m : ℤ) + 1)) ^ k := by rw [hpow_k]
      _ = ((∑ j ∈ Finset.range (m + 1) with Even j,
              m.choose j * oddBlockPart (m - j) (k - 1) : ℕ) : ℤ) *
            (c * ((m + 1 : ℕ) : ℤ)) ^ (k - 1 + 1) := by
          rw [show k - 1 + 1 = k by omega, Nat.cast_succ]
          rcases k with _ | u
          · omega
          · rfl

private lemma mul_a_eq_expSinhPoly {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) * (a n : ℤ) = expSinhPoly (n : ℤ) n := by
  simpa [aShifted_one] using mul_aShifted_eq_expSinhPoly 1 hn

/-- Hyperbolic binomial formula `2^k * k! * T(n, k) = sum_{j=0}^k (-1)^{k-j} C(k, j) (2j - k)^n`
and two-step differential recurrence `T(n + 2, k) = T(n, k - 2) + k^2 T(n, k)`. -/
private lemma sinh_pow_coeff (n k : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (sinhSeries ^ k) =
      (k.factorial : ℚ) * (oddBlockPart n k : ℚ) := by
  -- Compare coefficients of `z^k` in `n! [x^n] exp(z sinh(x))` as polynomials in `z`.
  have hpoly : ∀ z : ℚ,
      ∑ j ∈ Finset.range (n + 1),
          ((n.factorial : ℚ) * PowerSeries.coeff n (sinhSeries ^ j) / (j.factorial : ℚ)) * z ^ j =
        ∑ j ∈ Finset.range (n + 1), (oddBlockPart n j : ℚ) * z ^ j := by
    intro z
    rw [← coeff_expSinhSeries z n, expSinhSeries,
      PowerSeries.coeff_subst' (hasSubst_sinhSeries.smul' z),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)), Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div,
        smul_pow, map_smul, smul_eq_mul]
      ring
    · intro d hd
      simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
      exact Finset.mem_range.mpr (by
        by_contra hge
        apply hd
        rcases pow_dvd_pow_of_dvd
            (PowerSeries.X_dvd_iff.mpr constantCoeff_sinhSeries) d with ⟨q, hq⟩
        rw [smul_pow, map_smul, smul_eq_mul, hq, PowerSeries.X_pow_mul,
          PowerSeries.coeff_mul_X_pow']
        simp [show ¬(d ≤ n) by omega])
  rcases le_or_gt k n with hkn | hkn
  · set P : Polynomial ℚ :=
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C
          ((n.factorial : ℚ) * PowerSeries.coeff n (sinhSeries ^ j) / (j.factorial : ℚ) -
            (oddBlockPart n j : ℚ)) * Polynomial.X ^ j
    have hP0 : P = 0 := by
      apply Polynomial.funext
      intro z
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib, hpoly z,
        sub_self, Polynomial.eval_zero]
    have hck := congr_arg (fun q : Polynomial ℚ => q.coeff k) hP0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hck
    rw [Finset.sum_eq_single k (fun j _ hjk => if_neg (Ne.symm hjk))
      (fun hk' => absurd (Finset.mem_range.mpr (by omega)) hk'), if_pos rfl, sub_eq_zero] at hck
    have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [div_eq_iff hkf] at hck
    linarith
  · rw [oddBlockPart_gt_zero hkn, Nat.cast_zero, mul_zero]
    rcases pow_dvd_pow_of_dvd
        (PowerSeries.X_dvd_iff.mpr constantCoeff_sinhSeries) k with ⟨q, hq⟩
    rw [hq, PowerSeries.X_pow_mul, PowerSeries.coeff_mul_X_pow']
    simp [show ¬(k ≤ n) by omega]

private lemma derivative_two_sinh_pow (k : ℕ) :
    PowerSeries.derivative ℚ (PowerSeries.derivative ℚ (sinhSeries ^ k)) =
      ((k * (k - 1) : ℕ) : ℚ) • sinhSeries ^ (k - 2) + ((k ^ 2 : ℕ) : ℚ) • sinhSeries ^ k := by
  cases k with
  | zero => simp
  | succ m =>
      cases m with
      | zero =>
          simp [derivative_sinhSeries, derivative_coshSeries]
      | succ r =>
          have hqs : ∀ (q : ℚ) (u : PowerSeries ℚ), q • u = PowerSeries.C q * u := by
            intro q u; rw [Algebra.smul_def]; rfl
          have hd1 : PowerSeries.derivative ℚ (sinhSeries ^ (r + 2)) =
              ((r + 2 : ℕ) : ℚ) • (sinhSeries ^ (r + 1) * coshSeries) := by
            rw [PowerSeries.derivative_pow, derivative_sinhSeries, hqs]
            simp only [show r + 2 - 1 = r + 1 by omega,
              show ((r + 2 : ℕ) : PowerSeries ℚ) = PowerSeries.C ((r + 2 : ℕ) : ℚ) from
                (map_natCast PowerSeries.C (r + 2)).symm]
            ring
          have hd2 : PowerSeries.derivative ℚ (sinhSeries ^ (r + 1) * coshSeries) =
              ((r + 1 : ℕ) : ℚ) • (sinhSeries ^ r * coshSeries ^ 2) + sinhSeries ^ (r + 2) := by
            rw [Derivation.leibniz, PowerSeries.derivative_pow, derivative_sinhSeries,
              derivative_coshSeries]
            simp only [Nat.add_sub_cancel, smul_eq_mul, hqs, map_natCast]
            rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
            ring
          have hcs : coshSeries ^ 2 = 1 + sinhSeries ^ 2 := by
            have := coshSeries_sq_sub_sinhSeries_sq
            calc
              coshSeries ^ 2 = (coshSeries ^ 2 - sinhSeries ^ 2) + sinhSeries ^ 2 := by ring
              _ = 1 + sinhSeries ^ 2 := by rw [this]
          rw [hd1, derivative_smul_rat, hd2, hcs,
            show r + 2 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega,
            show sinhSeries ^ (r + 2) = sinhSeries ^ r * sinhSeries ^ 2 by rw [pow_add]]
          simp only [hqs]
          have hlin : PowerSeries.C ((r + 2 : ℕ) : ℚ) *
              (PowerSeries.C ((r + 1 : ℕ) : ℚ) * (sinhSeries ^ r * (1 + sinhSeries ^ 2)) +
                sinhSeries ^ r * sinhSeries ^ 2) =
              (PowerSeries.C ((r + 2 : ℕ) : ℚ) * PowerSeries.C ((r + 1 : ℕ) : ℚ)) *
                sinhSeries ^ r +
              (PowerSeries.C ((r + 2 : ℕ) : ℚ) * PowerSeries.C ((r + 1 : ℕ) : ℚ) +
                PowerSeries.C ((r + 2 : ℕ) : ℚ)) * (sinhSeries ^ r * sinhSeries ^ 2) := by ring
          rw [hlin, ← map_mul, ← map_add,
            show ((r + 2 : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ) =
              (((r + 2) * (r + 1) : ℕ) : ℚ) by push_cast; ring,
            show (((r + 2) * (r + 1) : ℕ) : ℚ) + ((r + 2 : ℕ) : ℚ) =
              (((r + 2) ^ 2 : ℕ) : ℚ) by push_cast; ring]

private lemma oddBlockPart_add_two (n k : ℕ) :
    oddBlockPart (n + 2) k =
      (if 2 ≤ k then oddBlockPart n (k - 2) else 0) + k ^ 2 * oddBlockPart n k := by
  have hc := congr_arg (fun f => (n.factorial : ℚ) * PowerSeries.coeff n f)
    (derivative_two_sinh_pow k)
  simp only [PowerSeries.coeff_derivative, map_add, map_smul, smul_eq_mul] at hc
  have hlhs : (n.factorial : ℚ) *
      (PowerSeries.coeff (n + 1 + 1) (sinhSeries ^ k) * (((n + 1 : ℕ) : ℚ) + 1) *
        ((n : ℚ) + 1)) =
      (k.factorial : ℚ) * (oddBlockPart (n + 2) k : ℚ) := by
    rw [← sinh_pow_coeff (n + 2) k]
    simp only [Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring
  have hr1 : (n.factorial : ℚ) *
      (((k * (k - 1) : ℕ) : ℚ) * PowerSeries.coeff n (sinhSeries ^ (k - 2))) =
      ((k * (k - 1) : ℕ) : ℚ) *
        (((k - 2).factorial : ℚ) * (oddBlockPart n (k - 2) : ℚ)) := by
    rw [← mul_assoc, mul_comm (n.factorial : ℚ), mul_assoc, sinh_pow_coeff n (k - 2)]
  have hr2 : (n.factorial : ℚ) *
      (((k ^ 2 : ℕ) : ℚ) * PowerSeries.coeff n (sinhSeries ^ k)) =
      ((k ^ 2 : ℕ) : ℚ) * ((k.factorial : ℚ) * (oddBlockPart n k : ℚ)) := by
    rw [← mul_assoc, mul_comm (n.factorial : ℚ), mul_assoc, sinh_pow_coeff n k]
  rw [hlhs, mul_add, hr1, hr2] at hc
  have hterm1 : ((k * (k - 1) : ℕ) : ℚ) *
      (((k - 2).factorial : ℚ) * (oddBlockPart n (k - 2) : ℚ)) =
      (k.factorial : ℚ) * ((if 2 ≤ k then oddBlockPart n (k - 2) else 0 : ℕ) : ℚ) := by
    cases k with
    | zero => simp
    | succ a =>
        cases a with
        | zero => simp
        | succ b =>
            have hle : 2 ≤ b + 2 := by omega
            simp only [hle, ↓reduceIte, show b + 2 - 1 = b + 1 by omega,
              show b + 2 - 2 = b by omega, Nat.factorial_succ, Nat.cast_mul]
            ring
  rw [hterm1] at hc
  have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hq : (oddBlockPart (n + 2) k : ℚ) =
      (((if 2 ≤ k then oddBlockPart n (k - 2) else 0) + k ^ 2 * oddBlockPart n k : ℕ) : ℚ) := by
    apply mul_left_cancel₀ hkf
    rw [Nat.cast_add, Nat.cast_mul, mul_add]
    have hmul2 : ((k ^ 2 : ℕ) : ℚ) * ((k.factorial : ℚ) * (oddBlockPart n k : ℚ)) =
        (k.factorial : ℚ) * ((k ^ 2 : ℕ) : ℚ) * (oddBlockPart n k : ℚ) := by ring
    rw [hmul2] at hc; push_cast at hc ⊢; linarith
  exact_mod_cast hq

private lemma oddBlockPart_even_eq_centralFact :
    ∀ m k : ℕ, oddBlockPart (2 * m) (2 * k) = 2 ^ (2 * m - 2 * k) * centralFactEven m k
  | 0, 0 => by simp [oddBlockPart, centralFactEven]
  | 0, k + 1 => by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring]
      simp [oddBlockPart, centralFactEven]
  | m + 1, 0 => by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring]
      simp [oddBlockPart, centralFactEven]
  | m + 1, k + 1 => by
      rcases lt_or_ge m k with hlt | hge
      · have h1 : oddBlockPart (2 * (m + 1)) (2 * (k + 1)) = 0 :=
          oddBlockPart_gt_zero (by omega)
        have h2 : centralFactEven (m + 1) (k + 1) = 0 := by
          clear h1
          revert k
          induction m with
          | zero =>
              intro k hk
              cases k with
              | zero => omega
              | succ r => simp [centralFactEven]
          | succ u ihu =>
              intro k hk
              cases k with
              | zero => omega
              | succ r =>
                  rw [centralFactEven, ihu r (by omega), ihu (r + 1) (by omega)]
                  simp
        rw [h1, h2, mul_zero]
      · have hrec := oddBlockPart_add_two (2 * m) (2 * k + 2)
        have hle : 2 ≤ 2 * k + 2 := by omega
        have hsub : 2 * k + 2 - 2 = 2 * k := by omega
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * (k + 1) = 2 * k + 2 by ring,
          hrec, if_pos hle, hsub, oddBlockPart_even_eq_centralFact m k,
          show 2 * k + 2 = 2 * (k + 1) by ring, oddBlockPart_even_eq_centralFact m (k + 1)]
        rcases eq_or_lt_of_le hge with hmk | hgt
        · subst hmk
          have hc0 : centralFactEven k (k + 1) = 0 := by
            have := oddBlockPart_even_eq_centralFact k (k + 1)
            rw [oddBlockPart_gt_zero (by omega)] at this
            simpa using this.symm
          rw [centralFactEven, hc0, Nat.sub_self,
            show 2 * k + 2 - 2 * (k + 1) = 0 by omega]
          ring
        · set d : ℕ := 2 * m - 2 * (k + 1)
          have he1 : 2 * m - 2 * k = d + 2 := by omega
          have he2 : 2 * m + 2 - 2 * (k + 1) = d + 2 := by omega
          rw [he1, he2, pow_add, centralFactEven]
          ring

private lemma a_even_eq_centralFact {m : ℕ} (hm : 1 ≤ m) :
    a (2 * m) = 2 ^ (2 * m - 1) *
      ∑ k ∈ Finset.Icc 1 m, centralFactEven m k * m ^ (2 * k - 1) := by
  unfold a
  have hfilt : ∑ k ∈ Finset.Icc 1 (2 * m), oddBlockPart (2 * m) k * (2 * m) ^ (k - 1) =
      ∑ k ∈ (Finset.Icc 1 (2 * m)).filter (fun k => k % 2 = 0),
        oddBlockPart (2 * m) k * (2 * m) ^ (k - 1) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hnot
    simp only [Finset.mem_filter] at hnot
    have hkodd : (2 * m) % 2 ≠ k % 2 := fun heq => hnot ⟨hk, by omega⟩
    rw [oddBlockPart_parity_zero (2 * m) k hkodd, zero_mul]
  have hfilt' : ∑ k ∈ Finset.Icc 1 (2 * m), oddBlockPart (2 * m) k * (2 * m) ^ (k - 1) =
      ∑ k ∈ (Finset.Icc 1 (2 * m)).filter (fun k => k % 2 = 0),
        oddBlockPart (2 * m) k * (2 * m) ^ (k - 1) := hfilt
  clear hfilt
  rw [hfilt', Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k1 _ k2 _ h; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    exact ⟨j / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [oddBlockPart_even_eq_centralFact m k, mul_pow]
    have hpow : 2 ^ (2 * m - 2 * k) * 2 ^ (2 * k - 1) = 2 ^ (2 * m - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      2 ^ (2 * m - 1) * (centralFactEven m k * m ^ (2 * k - 1))
          = (2 ^ (2 * m - 2 * k) * 2 ^ (2 * k - 1)) * centralFactEven m k * m ^ (2 * k - 1) := by
            rw [hpow]; ring
      _ = 2 ^ (2 * m - 2 * k) * centralFactEven m k *
            (2 ^ (2 * k - 1) * m ^ (2 * k - 1)) := by ring

/-- Hyperbolic binomial formula `2^k * k! * T(n, k) = sum_{j=0}^k (-1)^{k-j} C(k, j) (2j - k)^n`. -/
private lemma oddBlockPart_hyperbolic_sum (n k : ℕ) :
    (2 : ℤ) ^ k * (k.factorial : ℤ) * (oddBlockPart n k : ℤ) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (2 * (j : ℤ) - (k : ℤ)) ^ n := by
  have hq : ((2 : ℚ) ^ k * (k.factorial : ℚ) * (oddBlockPart n k : ℚ)) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (2 * (j : ℚ) - (k : ℚ)) ^ n := by
    rw [mul_assoc, ← sinh_pow_coeff n k]
    have h2s : (2 : ℚ) • sinhSeries =
        PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
      simp [sinhSeries, smul_smul]
    have hpow : ((2 : ℚ) • sinhSeries) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k - j) * (k.choose j : ℚ)) •
            ((PowerSeries.exp ℚ) ^ j * (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ (k - j)) := by
      rw [h2s, sub_eq_add_neg, add_pow]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range_succ_iff] at hj
      rw [neg_pow, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    have hexp_prod : ∀ j ≤ k,
        (n.factorial : ℚ) * PowerSeries.coeff n
          ((PowerSeries.exp ℚ) ^ j * (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ (k - j)) =
          (2 * (j : ℚ) - (k : ℚ)) ^ n := by
      intro j hj
      have hx : PowerSeries.HasSubst (PowerSeries.X : PowerSeries ℚ) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
      have hnx : PowerSeries.HasSubst (-(PowerSeries.X : PowerSeries ℚ)) :=
        by simpa using hx.smul' (-1 : ℚ)
      have he1 : (PowerSeries.exp ℚ) ^ j =
          PowerSeries.subst ((j : ℚ) • PowerSeries.X) (PowerSeries.exp ℚ) := by
        rw [exp_subst_natMul (by simp) j, PowerSeries.X_subst]
      have hen : PowerSeries.evalNegHom (PowerSeries.exp ℚ) =
          PowerSeries.subst (-PowerSeries.X) (PowerSeries.exp ℚ) := by
        ext r
        have hnX : ∀ d : ℕ, (-(PowerSeries.X : PowerSeries ℚ)) ^ d =
            (-1 : ℚ) ^ d • (PowerSeries.X : PowerSeries ℚ) ^ d := by
          intro d; rw [neg_eq_neg_one_mul, mul_pow, Algebra.smul_def, map_pow, map_neg, map_one]
        rw [coeff_evalNegHom, PowerSeries.coeff_subst' hnx, finsum_eq_single _ r]
        · rw [hnX r, map_smul, PowerSeries.coeff_X_pow_self]; simp [mul_comm]
        · intro d hd
          rw [hnX d, map_smul, PowerSeries.coeff_X_pow, if_neg (Ne.symm hd)]; simp
      have he2 : (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ (k - j) =
          PowerSeries.subst ((-((k - j : ℕ) : ℚ)) • PowerSeries.X) (PowerSeries.exp ℚ) := by
        rw [hen, ← exp_subst_natMul (by simp) (k - j), smul_neg, neg_smul]
      rw [he1, he2, ← exp_subst_add (by simp) (by simp), ← add_smul]
      set c : ℚ := (j : ℚ) + -((k - j : ℕ) : ℚ)
      have hc_eq : c = 2 * (j : ℚ) - (k : ℚ) := by
        simp only [c, Nat.cast_sub hj]; ring
      rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.smul_X' c), finsum_eq_single _ n]
      · simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div,
          smul_pow, map_smul, PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one, hc_eq]
        have hnf : (n.factorial : ℚ) ≠ 0 := by positivity
        field_simp
      · intro d hd
        simp [smul_pow, PowerSeries.coeff_X_pow, Ne.symm hd]
    have hcoeff := congr_arg (fun f => (n.factorial : ℚ) * PowerSeries.coeff n f) hpow
    rw [smul_pow, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (n.factorial : ℚ) ((2 : ℚ) ^ k),
      mul_assoc] at hcoeff
    rw [hcoeff, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range_succ_iff] at hj
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm (n.factorial : ℚ), mul_assoc, hexp_prod j hj]
  exact_mod_cast hq

private lemma oddBlockPart_three_odd (n : ℕ) (hn : Odd n) :
    8 * oddBlockPart n 3 = 3 ^ (n - 1) - 1 := by
  rcases hn with ⟨m, rfl⟩
  have h := oddBlockPart_hyperbolic_sum (2 * m + 1) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, Nat.choose] at h
  norm_num at h
  have hneg3 : (-3 : ℤ) ^ (2 * m + 1) = -(3 : ℤ) ^ (2 * m + 1) :=
    Odd.neg_pow ⟨m, rfl⟩ 3
  have hneg1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  rw [hneg3, hneg1] at h
  have hpow3 : (3 : ℤ) ^ (2 * m + 1) = 3 * (3 : ℤ) ^ (2 * m) := by rw [pow_succ']
  have h8 : (8 : ℤ) * (oddBlockPart (2 * m + 1) 3 : ℤ) = (3 : ℤ) ^ (2 * m) - 1 := by linarith
  have hge : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
  have hcast : ((8 * oddBlockPart (2 * m + 1) 3 : ℕ) : ℤ) =
      ((3 ^ (2 * m) - 1 : ℕ) : ℤ) := by
    simpa [Nat.cast_sub hge] using h8
  simpa using Int.ofNat.inj hcast

private lemma oddBlockPart_five_odd (n : ℕ) (hn : Odd n) :
    (1920 : ℤ) * (oddBlockPart n 5 : ℤ) = (5 : ℤ) ^ n - 5 * (3 : ℤ) ^ n + 10 := by
  rcases hn with ⟨m, rfl⟩
  have h := oddBlockPart_hyperbolic_sum (2 * m + 1) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hf5 : (5 : ℕ).factorial = 120 := rfl
  have hc0 : Nat.choose 5 0 = 1 := rfl
  have hc1 : Nat.choose 5 1 = 5 := rfl
  have hc2 : Nat.choose 5 2 = 10 := rfl
  have hc3 : Nat.choose 5 3 = 10 := rfl
  have hc4 : Nat.choose 5 4 = 5 := rfl
  have hc5 : Nat.choose 5 5 = 1 := rfl
  rw [hf5, hc0, hc1, hc2, hc3, hc4, hc5] at h
  have hn5 : (-5 : ℤ) ^ (2 * m + 1) = -(5 : ℤ) ^ (2 * m + 1) := Odd.neg_pow ⟨m, rfl⟩ 5
  have hn3 : (-3 : ℤ) ^ (2 * m + 1) = -(3 : ℤ) ^ (2 * m + 1) := Odd.neg_pow ⟨m, rfl⟩ 3
  have hn1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  norm_num at h
  rw [hn5, hn3, hn1] at h
  linarith

/-! ### Expansion of `P_{2m+1}(z)` in `(z^2 - 1)` and of `a(2m)` in `(m^2 - 1)` -/

private def oddRawShift (m k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (m + 1), r.choose k * oddBlockPart (2 * m + 1) (2 * r + 1)

private lemma oddRawShift_gt {m k : ℕ} (h : m < k) : oddRawShift m k = 0 := by
  unfold oddRawShift
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

private lemma oddRawShift_succ (m k : ℕ) :
    oddRawShift (m + 1) k =
      (if 0 < k then oddRawShift m (k - 1) else 0) +
        (2 + 4 * k * (k + 1)) * oddRawShift m k +
        8 * (k + 1) ^ 2 * oddRawShift m (k + 1) +
        4 * (k + 1) * (k + 2) * oddRawShift m (k + 2) := by
  -- Use `T(2m+3, 2r+1) = T(2m+1, 2r-1) + (1 + 4 r (r + 1)) T(2m+1, 2r+1)` and Newton identities.
  have hstep : oddRawShift (m + 1) k =
      (∑ s ∈ Finset.range (m + 1),
        (s + 1).choose k * oddBlockPart (2 * m + 1) (2 * s + 1)) +
      (∑ r ∈ Finset.range (m + 1),
        r.choose k * (2 * r + 1) ^ 2 * oddBlockPart (2 * m + 1) (2 * r + 1)) := by
    unfold oddRawShift
    have hsplit : ∀ r ∈ Finset.range (m + 2),
        r.choose k * oddBlockPart (2 * (m + 1) + 1) (2 * r + 1) =
          r.choose k * (if 2 ≤ 2 * r + 1 then oddBlockPart (2 * m + 1) (2 * r - 1) else 0) +
            r.choose k * (2 * r + 1) ^ 2 * oddBlockPart (2 * m + 1) (2 * r + 1) := by
      intro r _
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        oddBlockPart_add_two (2 * m + 1) (2 * r + 1),
        show 2 * r + 1 - 2 = 2 * r - 1 by omega]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ']
      have hnot2 : ¬(2 ≤ 2 * 0 + 1) := by omega
      rw [if_neg hnot2, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro s _
      have hle : 2 ≤ 2 * (s + 1) + 1 := by omega
      have hsub : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
      simp [hle, hsub]
    · rw [Finset.sum_range_succ]
      have h0 : oddBlockPart (2 * m + 1) (2 * (m + 1) + 1) = 0 :=
        oddBlockPart_gt_zero (by omega)
      simp [h0]
  have hnewton : ∀ r : ℕ,
      (r + 1).choose k + r.choose k * (2 * r + 1) ^ 2 =
        (if 0 < k then r.choose (k - 1) else 0) +
          (2 + 4 * k * (k + 1)) * r.choose k +
          8 * (k + 1) ^ 2 * r.choose (k + 1) +
          4 * (k + 1) * (k + 2) * r.choose (k + 2) := by
    intro r
    have hpas : (r + 1).choose k = (if 0 < k then r.choose (k - 1) else 0) + r.choose k := by
      cases k with
      | zero => simp
      | succ u => simp [Nat.choose_succ_succ]
    have hc1 : (k + 1) * r.choose (k + 1) = r.choose k * (r - k) := by
      rw [mul_comm]; exact Nat.choose_succ_right_eq r k
    have hc2 : (k + 1) * (k + 2) * r.choose (k + 2) =
        r.choose k * (r - k) * (r - k - 1) := by
      have h2 := Nat.choose_succ_right_eq r (k + 1)
      calc
        (k + 1) * (k + 2) * r.choose (k + 2)
            = (k + 1) * (r.choose (k + 2) * (k + 2)) := by ring
        _ = ((k + 1) * r.choose (k + 1)) * (r - (k + 1)) := by rw [h2]; ring
        _ = r.choose k * (r - k) * (r - k - 1) := by
            rw [hc1, show r - (k + 1) = r - k - 1 by omega]
    have hquad : r.choose k * r * (r + 1) =
        k * (k + 1) * r.choose k + 2 * (k + 1) ^ 2 * r.choose (k + 1) +
          (k + 1) * (k + 2) * r.choose (k + 2) := by
      rcases lt_or_ge r k with hlt | hge
      · have z0 : r.choose k = 0 := Nat.choose_eq_zero_of_lt hlt
        have z1 : r.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have z2 : r.choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [z0, z1, z2]
      · set d : ℕ := r - k
        have hr : r = k + d := by omega
        have h1 : 2 * (k + 1) ^ 2 * r.choose (k + 1) =
            2 * (k + 1) * (r.choose k * d) := by
          calc
            2 * (k + 1) ^ 2 * r.choose (k + 1)
                = 2 * (k + 1) * ((k + 1) * r.choose (k + 1)) := by ring
            _ = 2 * (k + 1) * (r.choose k * d) := by rw [hc1]
        have h2 : (k + 1) * (k + 2) * r.choose (k + 2) = r.choose k * (d * (d - 1)) := by
          rw [hc2]; ring
        have hdd : d * d = d * (d - 1) + d := by
          cases d with
          | zero => simp
          | succ v => simp; ring
        rw [h1, h2]
        calc
          r.choose k * r * (r + 1)
              = r.choose k * (k + d) * (k + d + 1) := by rw [hr]
          _ = k * (k + 1) * r.choose k + (2 * k + 1) * (r.choose k * d) +
                r.choose k * (d * d) := by ring
          _ = k * (k + 1) * r.choose k + 2 * (k + 1) * (r.choose k * d) +
                r.choose k * (d * (d - 1)) := by rw [hdd]; ring
    have hsq : r.choose k * (2 * r + 1) ^ 2 =
        r.choose k + 4 * (r.choose k * r * (r + 1)) := by ring
    rw [hpas, hsq, hquad]
    ring
  rw [hstep, ← Finset.sum_add_distrib]
  have hcomb : ∑ x ∈ Finset.range (m + 1),
      ((x + 1).choose k * oddBlockPart (2 * m + 1) (2 * x + 1) +
        x.choose k * (2 * x + 1) ^ 2 * oddBlockPart (2 * m + 1) (2 * x + 1)) =
      ∑ x ∈ Finset.range (m + 1),
        ((if 0 < k then x.choose (k - 1) else 0) +
          (2 + 4 * k * (k + 1)) * x.choose k +
          8 * (k + 1) ^ 2 * x.choose (k + 1) +
          4 * (k + 1) * (k + 2) * x.choose (k + 2)) *
          oddBlockPart (2 * m + 1) (2 * x + 1) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [← add_mul, hnewton r]
  rw [hcomb]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, oddRawShift]
  congr 3
  split_ifs <;> simp [Finset.sum_const_zero]

private lemma oddRawShift_eq_oddShiftTri :
    ∀ m k : ℕ, 2 ^ k * oddRawShift m k = 2 ^ m * oddShiftTri m k
  | 0, 0 => by
      have h11 : oddBlockPart 1 1 = 1 := oddBlockPart_diag 1
      simp [oddRawShift, oddShiftTri, h11]
  | 0, k + 1 => by simp [oddRawShift, oddShiftTri]
  | m + 1, k => by
      rw [oddRawShift_succ, oddShiftTri]
      have ih0 := oddRawShift_eq_oddShiftTri m k
      have ih1 := oddRawShift_eq_oddShiftTri m (k + 1)
      have ih2 := oddRawShift_eq_oddShiftTri m (k + 2)
      have hhalf : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := by
        refine Nat.mul_div_cancel' ?_
        rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (k + 2), by rw [ht]; ring⟩
        · have hk2 : k + 2 = 2 * (t + 1) := by omega
          exact ⟨(k + 1) * (t + 1), by rw [hk2]; ring⟩
      have hterm0 : 2 ^ k * (if 0 < k then oddRawShift m (k - 1) else 0) =
          2 ^ (m + 1) * (if 0 < k then oddShiftTri m (k - 1) else 0) := by
        cases k with
        | zero => simp
        | succ u =>
            simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
            have ihp := oddRawShift_eq_oddShiftTri m u
            calc
              2 ^ (u + 1) * oddRawShift m u = 2 * (2 ^ u * oddRawShift m u) := by
                rw [pow_succ']; ring
              _ = 2 ^ (m + 1) * oddShiftTri m u := by rw [ihp, pow_succ']; ring
      have hterm1 : 2 ^ k * ((2 + 4 * k * (k + 1)) * oddRawShift m k) =
          2 ^ (m + 1) * ((1 + 2 * k * (k + 1)) * oddShiftTri m k) := by
        calc
          2 ^ k * ((2 + 4 * k * (k + 1)) * oddRawShift m k)
              = 2 * (1 + 2 * k * (k + 1)) * (2 ^ k * oddRawShift m k) := by ring
          _ = 2 ^ (m + 1) * ((1 + 2 * k * (k + 1)) * oddShiftTri m k) := by
              rw [ih0, pow_succ']; ring
      have hterm2 : 2 ^ k * (8 * (k + 1) ^ 2 * oddRawShift m (k + 1)) =
          2 ^ (m + 1) * (2 * (k + 1) ^ 2 * oddShiftTri m (k + 1)) := by
        calc
          2 ^ k * (8 * (k + 1) ^ 2 * oddRawShift m (k + 1))
              = 4 * (k + 1) ^ 2 * (2 ^ (k + 1) * oddRawShift m (k + 1)) := by
                rw [pow_succ']; ring
          _ = 2 ^ (m + 1) * (2 * (k + 1) ^ 2 * oddShiftTri m (k + 1)) := by
              rw [ih1, pow_succ']; ring
      have hterm3 : 2 ^ k * (4 * (k + 1) * (k + 2) * oddRawShift m (k + 2)) =
          2 ^ (m + 1) * ((k + 1) * (k + 2) / 2 * oddShiftTri m (k + 2)) := by
        calc
          2 ^ k * (4 * (k + 1) * (k + 2) * oddRawShift m (k + 2))
              = (k + 1) * (k + 2) * (2 ^ (k + 2) * oddRawShift m (k + 2)) := by
                rw [pow_add]; ring
          _ = 2 * ((k + 1) * (k + 2) / 2) * (2 ^ m * oddShiftTri m (k + 2)) := by
              rw [ih2, hhalf]
          _ = 2 ^ (m + 1) * ((k + 1) * (k + 2) / 2 * oddShiftTri m (k + 2)) := by
              rw [pow_succ']; ring
      rw [mul_add, mul_add, mul_add, hterm0, hterm1, hterm2, hterm3]
      simp only [mul_add]

private lemma oddShiftTri_gt {m k : ℕ} (h : m < k) : oddShiftTri m k = 0 := by
  have h1 := oddRawShift_eq_oddShiftTri m k
  rw [oddRawShift_gt h, mul_zero] at h1
  exact (Nat.mul_eq_zero.mp h1.symm).resolve_left (by positivity)

private lemma expSinhPoly_odd_eq_scaled (z : ℤ) (hz : Odd z) (m : ℕ) :
    expSinhPoly z (2 * m + 1) = (2 : ℤ) ^ m * oddScaledPoly z m := by
  rcases hz with ⟨t, ht⟩
  have h8 : z ^ 2 - 1 = 8 * ((z ^ 2 - 1) / 8) := by
    have hdvd : (8 : ℤ) ∣ z ^ 2 - 1 := by
      have hfac : z ^ 2 - 1 = 4 * ((t : ℤ) * ((t : ℤ) + 1)) := by rw [ht]; ring
      rw [hfac]
      rcases Int.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨u * (u + u + 1), by ring⟩
      · exact ⟨(2 * u + 1) * (u + 1), by ring⟩
    exact (Int.mul_ediv_cancel' hdvd).symm
  set w : ℤ := (z ^ 2 - 1) / 8
  -- Extract odd indices `2r + 1` in `expSinhPoly z (2m + 1)`.
  have hodd_sum : expSinhPoly z (2 * m + 1) =
      z * ∑ r ∈ Finset.range (m + 1),
        (oddBlockPart (2 * m + 1) (2 * r + 1) : ℤ) * (1 + 8 * w) ^ r := by
    unfold expSinhPoly
    have hfilt : ∑ k ∈ Finset.range (2 * m + 2), (oddBlockPart (2 * m + 1) k : ℤ) * z ^ k =
        ∑ k ∈ (Finset.range (2 * m + 2)).filter (fun k => k % 2 = 1),
          (oddBlockPart (2 * m + 1) k : ℤ) * z ^ k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hnot
      simp only [Finset.mem_filter] at hnot
      have hne : (2 * m + 1) % 2 ≠ k % 2 := fun heq => hnot ⟨by assumption, by omega⟩
      rw [oddBlockPart_parity_zero _ _ hne]; simp
    rw [hfilt, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun r _ => 2 * r + 1) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro r1 _ r2 _ h; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _
      have hz2 : 1 + 8 * w = z ^ 2 := by linarith
      rw [hz2, ← pow_mul, pow_succ]; ring
  rw [hodd_sum]
  have hbin : ∑ r ∈ Finset.range (m + 1),
      (oddBlockPart (2 * m + 1) (2 * r + 1) : ℤ) * (1 + 8 * w) ^ r =
      ∑ k ∈ Finset.range (m + 1), (8 * w) ^ k * (oddRawShift m k : ℤ) := by
    calc
      ∑ r ∈ Finset.range (m + 1),
          (oddBlockPart (2 * m + 1) (2 * r + 1) : ℤ) * (1 + 8 * w) ^ r
          = ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
              (oddBlockPart (2 * m + 1) (2 * r + 1) : ℤ) *
                ((r.choose k : ℤ) * (8 * w) ^ k) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.mem_range] at hr
            rw [add_comm 1 (8 * w), add_pow, Finset.mul_sum]
            have hsub : ∑ k ∈ Finset.range (r + 1),
                (oddBlockPart (2 * m + 1) (2 * r + 1) : ℤ) *
                  ((8 * w) ^ k * 1 ^ (r - k) * (r.choose k : ℤ)) =
                ∑ k ∈ Finset.range (m + 1),
                  (oddBlockPart (2 * m + 1) (2 * r + 1) : ℤ) *
                    ((r.choose k : ℤ) * (8 * w) ^ k) := by
              calc
                _ = ∑ k ∈ Finset.range (r + 1),
                      (oddBlockPart (2 * m + 1) (2 * r + 1) : ℤ) *
                        ((r.choose k : ℤ) * (8 * w) ^ k) := by
                    apply Finset.sum_congr rfl; intro k _; ring
                _ = _ := by
                    apply Finset.sum_subset (Finset.range_mono (by omega))
                    intro k _ hnot
                    rw [Finset.mem_range] at hnot
                    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
            exact hsub
      _ = ∑ k ∈ Finset.range (m + 1), (8 * w) ^ k * (oddRawShift m k : ℤ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro k _
            simp only [oddRawShift, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _; ring
  rw [hbin, oddScaledPoly, ← mul_assoc, mul_comm ((2 : ℤ) ^ m) z, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hrel : (2 : ℤ) ^ k * (oddRawShift m k : ℤ) = (2 : ℤ) ^ m * (oddShiftTri m k : ℤ) := by
    exact_mod_cast oddRawShift_eq_oddShiftTri m k
  calc
    (8 * w) ^ k * (oddRawShift m k : ℤ)
        = (4 : ℤ) ^ k * w ^ k * ((2 : ℤ) ^ k * (oddRawShift m k : ℤ)) := by
          rw [mul_pow, show (8 : ℤ) = 4 * 2 by norm_num, mul_pow]; ring
    _ = (2 : ℤ) ^ m * ((4 : ℤ) ^ k * w ^ k * (oddShiftTri m k : ℤ)) := by
          rw [hrel]; ring

private def evenShiftTri (m r : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 m, (k - 1).choose r * centralFactEven m k

private lemma centralFactEven_gt {m k : ℕ} (h : m < k) : centralFactEven m k = 0 := by
  have := oddBlockPart_even_eq_centralFact m k
  rw [oddBlockPart_gt_zero (by omega)] at this
  simpa using this.symm

private lemma evenShiftTri_zero (m : ℕ) : evenShiftTri m 0 = centralFactRowSum m := by
  simp [evenShiftTri, centralFactRowSum]

private lemma evenShiftTri_one (r : ℕ) : evenShiftTri 1 r = if r = 0 then 1 else 0 := by
  simp only [evenShiftTri, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
    Nat.sub_self, centralFactEven]
  cases r <;> simp

private lemma evenShiftTri_gt {m r : ℕ} (_ : 1 ≤ m) (h : m ≤ r) : evenShiftTri m r = 0 := by
  unfold evenShiftTri
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

private lemma evenShiftTri_succ {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    evenShiftTri (m + 1) r =
      (if 0 < r then evenShiftTri m (r - 1) else 0) +
        (1 + (r + 1) ^ 2) * evenShiftTri m r +
        (r + 1) * (2 * r + 3) * evenShiftTri m (r + 1) +
        (r + 1) * (r + 2) * evenShiftTri m (r + 2) := by
  have hsplit : evenShiftTri (m + 1) r =
      (∑ u ∈ Finset.Icc 1 m, u.choose r * centralFactEven m u) +
      (∑ u ∈ Finset.Icc 1 m, (u - 1).choose r * u ^ 2 * centralFactEven m u) := by
    unfold evenShiftTri
    have hstep : ∀ k ∈ Finset.Icc 1 (m + 1),
        (k - 1).choose r * centralFactEven (m + 1) k =
          (k - 1).choose r * centralFactEven m (k - 1) +
            (k - 1).choose r * k ^ 2 * centralFactEven m k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp [centralFactEven]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    congr 1
    · have h1 : ∑ x ∈ Finset.Icc 1 (m + 1), (x - 1).choose r * centralFactEven m (x - 1) =
          ∑ x ∈ Finset.Icc 2 (m + 1), (x - 1).choose r * centralFactEven m (x - 1) := by
        symm
        apply Finset.sum_subset (fun x hx => by
          rw [Finset.mem_Icc] at hx ⊢; omega)
        intro x hx hnot
        rw [Finset.mem_Icc] at hx hnot
        have hx1 : x = 1 := by omega
        obtain ⟨v, rfl⟩ : ∃ v, m = v + 1 := ⟨m - 1, by omega⟩
        simp [hx1, centralFactEven]
      rw [h1]
      refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
      · intro x1 hx1 x2 hx2 h; rw [Finset.mem_Icc] at hx1 hx2; omega
      · intro u hu; rw [Finset.mem_Icc] at hu
        exact ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    · symm
      apply Finset.sum_subset (fun x hx => by rw [Finset.mem_Icc] at hx ⊢; omega)
      intro x hx hnot
      rw [Finset.mem_Icc] at hx hnot
      have hxm : x = m + 1 := by omega
      simp [hxm, centralFactEven_gt (Nat.lt_succ_self m)]
  have hnewt : ∀ s : ℕ,
      (s + 1).choose r + s.choose r * (s + 1) ^ 2 =
        (if 0 < r then s.choose (r - 1) else 0) +
          (1 + (r + 1) ^ 2) * s.choose r +
          (r + 1) * (2 * r + 3) * s.choose (r + 1) +
          (r + 1) * (r + 2) * s.choose (r + 2) := by
    intro s
    have hpas : (s + 1).choose r = (if 0 < r then s.choose (r - 1) else 0) + s.choose r := by
      cases r with
      | zero => simp
      | succ v => simp [Nat.choose_succ_succ]
    have hc1 : (r + 1) * s.choose (r + 1) = s.choose r * (s - r) := by
      rw [mul_comm]; exact Nat.choose_succ_right_eq s r
    have hc2 : (r + 1) * (r + 2) * s.choose (r + 2) =
        s.choose r * (s - r) * (s - r - 1) := by
      have h2 := Nat.choose_succ_right_eq s (r + 1)
      calc
        (r + 1) * (r + 2) * s.choose (r + 2)
            = (r + 1) * (s.choose (r + 2) * (r + 2)) := by ring
        _ = ((r + 1) * s.choose (r + 1)) * (s - (r + 1)) := by rw [h2]; ring
        _ = s.choose r * (s - r) * (s - r - 1) := by
            rw [hc1, show s - (r + 1) = s - r - 1 by omega]
    rcases lt_or_ge s r with hlt | hge
    · have z0 : s.choose r = 0 := Nat.choose_eq_zero_of_lt hlt
      have z1 : s.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have z2 : s.choose (r + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hpas]; simp [z0, z1, z2]
    · set d : ℕ := s - r
      have hs : s = r + d := by omega
      have h1 : (r + 1) * (2 * r + 3) * s.choose (r + 1) =
          (2 * r + 3) * (s.choose r * d) := by
        calc
          (r + 1) * (2 * r + 3) * s.choose (r + 1)
              = (2 * r + 3) * ((r + 1) * s.choose (r + 1)) := by ring
          _ = (2 * r + 3) * (s.choose r * d) := by rw [hc1]
      have h2 : (r + 1) * (r + 2) * s.choose (r + 2) = s.choose r * (d * (d - 1)) := by
        rw [hc2]; ring
      have hdd : d * d = d * (d - 1) + d := by
        cases d with
        | zero => simp
        | succ w => simp; ring
      rw [hpas, h1, h2]
      calc
        ((if 0 < r then s.choose (r - 1) else 0) + s.choose r) + s.choose r * (s + 1) ^ 2
            = (if 0 < r then s.choose (r - 1) else 0) +
                s.choose r * (1 + (r + 1) ^ 2 + (2 * r + 2) * d + d * d) := by
              conv_lhs => rhs; rhs; rw [hs]
              ring
        _ = _ := by rw [hdd]; ring
  rw [hsplit, ← Finset.sum_add_distrib]
  have hcomb : ∑ u ∈ Finset.Icc 1 m,
      (u.choose r * centralFactEven m u + (u - 1).choose r * u ^ 2 * centralFactEven m u) =
      ∑ u ∈ Finset.Icc 1 m,
        ((if 0 < r then (u - 1).choose (r - 1) else 0) +
          (1 + (r + 1) ^ 2) * (u - 1).choose r +
          (r + 1) * (2 * r + 3) * (u - 1).choose (r + 1) +
          (r + 1) * (r + 2) * (u - 1).choose (r + 2)) * centralFactEven m u := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_Icc] at hu
    obtain ⟨s, rfl⟩ : ∃ s, u = s + 1 := ⟨u - 1, by omega⟩
    simp only [Nat.add_sub_cancel, ← add_mul, hnewt s]
  rw [hcomb]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, evenShiftTri]
  congr 3
  split_ifs <;> simp [Finset.sum_const_zero]

private lemma even_oddpart_eq_shift {m : ℕ} (hm : Odd m) :
    ((∑ k ∈ Finset.Icc 1 m, centralFactEven m k * m ^ (2 * k - 1) : ℕ) : ℤ) =
      (m : ℤ) * ∑ r ∈ Finset.range m,
        (8 : ℤ) ^ r * (((m : ℤ) ^ 2 - 1) / 8) ^ r * (evenShiftTri m r : ℤ) := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  have h8 : (m : ℤ) ^ 2 - 1 = 8 * (((m : ℤ) ^ 2 - 1) / 8) := by
    rcases hm with ⟨t, rfl⟩
    have hdvd : (8 : ℤ) ∣ ((2 * t + 1 : ℕ) : ℤ) ^ 2 - 1 := by
      rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · refine ⟨(u : ℤ) * (2 * (u : ℤ) + 1), ?_⟩; push_cast; ring
      · refine ⟨(2 * (u : ℤ) + 1) * ((u : ℤ) + 1), ?_⟩; push_cast; ring
    exact (Int.mul_ediv_cancel' hdvd).symm
  set w : ℤ := ((m : ℤ) ^ 2 - 1) / 8
  push_cast
  have hfac : ∑ k ∈ Finset.Icc 1 m, (centralFactEven m k : ℤ) * (m : ℤ) ^ (2 * k - 1) =
      (m : ℤ) * ∑ k ∈ Finset.Icc 1 m, (centralFactEven m k : ℤ) * (1 + 8 * w) ^ (k - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hw : 1 + 8 * w = (m : ℤ) ^ 2 := by linarith
    have he : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [hw, ← pow_mul, he, pow_succ]; ring
  rw [hfac]
  congr 1
  calc
    ∑ k ∈ Finset.Icc 1 m, (centralFactEven m k : ℤ) * (1 + 8 * w) ^ (k - 1)
        = ∑ k ∈ Finset.Icc 1 m, ∑ r ∈ Finset.range m,
            (centralFactEven m k : ℤ) * (((k - 1).choose r : ℤ) * (8 * w) ^ r) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [add_comm 1 (8 * w), add_pow, Finset.mul_sum]
          calc
            ∑ r ∈ Finset.range (k - 1 + 1),
                (centralFactEven m k : ℤ) * ((8 * w) ^ r * 1 ^ (k - 1 - r) *
                  ((k - 1).choose r : ℤ))
                = ∑ r ∈ Finset.range (k - 1 + 1),
                    (centralFactEven m k : ℤ) * (((k - 1).choose r : ℤ) * (8 * w) ^ r) := by
                apply Finset.sum_congr rfl; intro r _; ring
            _ = _ := by
                apply Finset.sum_subset (Finset.range_mono (by omega))
                intro r _ hnot
                rw [Finset.mem_range] at hnot
                rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    _ = ∑ r ∈ Finset.range m, (8 : ℤ) ^ r * w ^ r * (evenShiftTri m r : ℤ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          simp only [evenShiftTri, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, mul_pow]
          apply Finset.sum_congr rfl; intro k _; ring

/-! ### Section 3. Unramified superblock 2-adic operator filtration for `L` and `E` -/

private abbrev InfMat : Type := ℕ → ℕ → ℤ

private def matId : InfMat := fun i j => if i = j then 1 else 0

private def matAdd (A B : InfMat) : InfMat := fun i j => A i j + B i j

private def matSub (A B : InfMat) : InfMat := fun i j => A i j - B i j

private def matScale (c : ℤ) (A : InfMat) : InfMat := fun i j => c * A i j

private def UpperBand (u : ℕ) (A : InfMat) : Prop :=
  ∀ i j : ℕ, j + u < i → A i j = 0

private def matMulB (u : ℕ) (A B : InfMat) : InfMat :=
  fun i j => ∑ l ∈ Finset.range (j + u + 1), A i l * B l j

private lemma upperBand_id : UpperBand 0 matId := by
  intro i j hij; simp [matId, show i ≠ j by omega]

private lemma upperBand_add {u : ℕ} {A B : InfMat}
    (hA : UpperBand u A) (hB : UpperBand u B) : UpperBand u (matAdd A B) := by
  intro i j hij; simp [matAdd, hA i j hij, hB i j hij]

private lemma upperBand_sub {u : ℕ} {A B : InfMat}
    (hA : UpperBand u A) (hB : UpperBand u B) : UpperBand u (matSub A B) := by
  intro i j hij; simp [matSub, hA i j hij, hB i j hij]

private lemma upperBand_mono {u1 u2 : ℕ} {A : InfMat}
    (h : u1 ≤ u2) (hA : UpperBand u1 A) : UpperBand u2 A :=
  fun i j hij => hA i j (by omega)

private lemma upperBand_mulB {u1 u2 : ℕ} {A B : InfMat}
    (hA : UpperBand u1 A) : UpperBand (u1 + u2) (matMulB u2 A B) := by
  intro i j hij
  apply Finset.sum_eq_zero
  intro l hl
  rw [Finset.mem_range] at hl
  simp [hA i l (by omega)]

private lemma matMulB_assoc {uB uC : ℕ} {A B C : InfMat}
    (hB : UpperBand uB B) :
    matMulB (uB + uC) A (matMulB uC B C) = matMulB uC (matMulB uB A B) C := by
  funext i j
  simp only [matMulB, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro l _ hnot
  rw [Finset.mem_range] at hnot
  simp [hB l m (by omega)]

private def matPow (u : ℕ) (U : InfMat) : ℕ → InfMat
  | 0 => matId
  | n + 1 => matMulB (u * n) U (matPow u U n)

private lemma upperBand_matPow {u : ℕ} {U : InfMat} (hU : UpperBand u U) :
    ∀ n : ℕ, UpperBand (u * n) (matPow u U n)
  | 0 => by simp only [Nat.mul_zero, matPow]; exact upperBand_id
  | n + 1 => by
      have ih := upperBand_matPow hU n
      simpa [matPow, Nat.mul_succ, Nat.add_comm] using
        (upperBand_mulB (u2 := u * n) (B := matPow u U n) hU)

private lemma matPow_add {u : ℕ} {U : InfMat} (hU : UpperBand u U) :
    ∀ a b : ℕ, matPow u U (a + b) = matMulB (u * b) (matPow u U a) (matPow u U b)
  | 0, b => by
      funext i j
      simp only [Nat.zero_add, matPow, matMulB, matId]
      have hb := upperBand_matPow hU b
      rcases le_or_gt i (j + u * b) with hle | hgt
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hne; simp [Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [Finset.sum_eq_zero, hb i j hgt]
        intro l hl
        rw [Finset.mem_range] at hl
        simp [show i ≠ l by omega]
  | a + 1, b => by
      have ih := matPow_add hU a b
      have ha := upperBand_matPow hU a
      simp only [Nat.succ_add, matPow, ih, Nat.mul_add]
      exact matMulB_assoc ha

private lemma matPow_two_mul_sub_id {u : ℕ} {U : InfMat} (hU : UpperBand u U) (d : ℕ) :
    matSub (matPow u U (2 * d)) matId =
      matAdd (matScale 2 (matSub (matPow u U d) matId))
        (matMulB (u * d) (matSub (matPow u U d) matId) (matSub (matPow u U d) matId)) := by
  have hd := upperBand_matPow hU d
  have hadd : matPow u U (2 * d) = matMulB (u * d) (matPow u U d) (matPow u U d) := by
    rw [Nat.two_mul]; exact matPow_add hU d d
  funext i j
  rw [hadd]
  simp only [matSub, matAdd, matScale, matMulB]
  have hexp :
      ∑ l ∈ Finset.range (j + u * d + 1),
          (matPow u U d i l - matId i l) * (matPow u U d l j - matId l j) =
        (∑ l ∈ Finset.range (j + u * d + 1), matPow u U d i l * matPow u U d l j) -
          (∑ l ∈ Finset.range (j + u * d + 1), matPow u U d i l * matId l j) -
          (∑ l ∈ Finset.range (j + u * d + 1), matId i l * matPow u U d l j) +
          (∑ l ∈ Finset.range (j + u * d + 1), matId i l * matId l j) := by
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have hr : ∑ l ∈ Finset.range (j + u * d + 1), matPow u U d i l * matId l j =
      matPow u U d i j := by
    rw [Finset.sum_eq_single j]
    · simp [matId]
    · intro l _ hne; simp [matId, hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hl : ∑ l ∈ Finset.range (j + u * d + 1), matId i l * matPow u U d l j =
      matPow u U d i j := by
    rcases le_or_gt i (j + u * d) with hle | hgt
    · rw [Finset.sum_eq_single i]
      · simp [matId]
      · intro l _ hne; simp [matId, Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [Finset.sum_eq_zero, hd i j hgt]
      intro l hl'; rw [Finset.mem_range] at hl'
      simp [matId, show i ≠ l by omega]
  have hid : ∑ l ∈ Finset.range (j + u * d + 1), matId i l * matId l j = matId i j := by
    rw [Finset.sum_eq_single j]
    · simp [matId]
    · intro l _ hne; simp [matId, hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hexp, hr, hl, hid]; ring

private lemma matPow_act_vec {U : InfMat} (hU : UpperBand 1 U) (v : ℕ → ℕ → ℤ)
    (hv0 : ∀ m k : ℕ, m < k → v m k = 0)
    (hstep : ∀ m i : ℕ, v (m + 1) i = ∑ l ∈ Finset.range (m + 1), U i l * v m l) :
    ∀ d m i : ℕ, v (m + d) i = ∑ j ∈ Finset.range (m + 1), matPow 1 U d i j * v m j
  | 0, m, i => by
      simp only [Nat.add_zero, matPow, matId]
      rcases le_or_gt i m with hle | hgt
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [hv0 m i hgt, Finset.sum_eq_zero]
        intro j hj; rw [Finset.mem_range] at hj
        simp [show i ≠ j by omega]
  | d + 1, m, i => by
      rw [show m + (d + 1) = (m + d) + 1 by omega, hstep (m + d) i]
      have ih : ∀ l : ℕ, v (m + d) l =
          ∑ j ∈ Finset.range (m + 1), matPow 1 U d l j * v m j :=
        matPow_act_vec hU v hv0 hstep d m
      have hd := upperBand_matPow hU d
      simp_rw [ih, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [matPow, matMulB, one_mul, ← Finset.sum_mul]
      congr 1
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro l _ hnot
      rw [Finset.mem_range] at hnot
      simp [hd l j (by omega)]

/-- Unramified block-weighted 2-adic ideal `BlockFilt b s`: every entry `A i j` satisfies
`2^k | A i j` for some `k >= s + j / b - i / b`. -/
private def BlockFilt (b s : ℕ) (A : InfMat) : Prop :=
  ∀ i j : ℕ, ∃ k : ℕ, s + j / b ≤ k + i / b ∧ ((2 : ℤ) ^ k) ∣ A i j

private lemma blockFilt_mono {b s1 s2 : ℕ} {A : InfMat}
    (h : s1 ≤ s2) (hA : BlockFilt b s2 A) : BlockFilt b s1 A := by
  intro i j
  rcases hA i j with ⟨k, hk, hd⟩
  exact ⟨k, by omega, hd⟩

private lemma blockFilt_add {b s : ℕ} {A B : InfMat}
    (hA : BlockFilt b s A) (hB : BlockFilt b s B) : BlockFilt b s (matAdd A B) := by
  intro i j
  rcases hA i j with ⟨k1, hk1, hd1⟩
  rcases hB i j with ⟨k2, hk2, hd2⟩
  refine ⟨min k1 k2, by omega, dvd_add ?_ ?_⟩
  · exact dvd_trans (pow_dvd_pow 2 (Nat.min_le_left k1 k2)) hd1
  · exact dvd_trans (pow_dvd_pow 2 (Nat.min_le_right k1 k2)) hd2

private lemma blockFilt_sub {b s : ℕ} {A B : InfMat}
    (hA : BlockFilt b s A) (hB : BlockFilt b s B) : BlockFilt b s (matSub A B) := by
  intro i j
  rcases hA i j with ⟨k1, hk1, hd1⟩
  rcases hB i j with ⟨k2, hk2, hd2⟩
  refine ⟨min k1 k2, by omega, dvd_sub ?_ ?_⟩
  · exact dvd_trans (pow_dvd_pow 2 (Nat.min_le_left k1 k2)) hd1
  · exact dvd_trans (pow_dvd_pow 2 (Nat.min_le_right k1 k2)) hd2

private lemma blockFilt_scale_two {b s : ℕ} {A : InfMat}
    (hA : BlockFilt b s A) : BlockFilt b (s + 1) (matScale 2 A) := by
  intro i j
  rcases hA i j with ⟨k, hk, hd⟩
  exact ⟨k + 1, by omega, by rw [pow_succ']; exact mul_dvd_mul_left 2 hd⟩

private lemma blockFilt_mulB {b s1 s2 u : ℕ} {A B : InfMat}
    (hA : BlockFilt b s1 A) (hB : BlockFilt b s2 B) :
    BlockFilt b (s1 + s2) (matMulB u A B) := by
  intro i j
  refine ⟨(s1 + s2 + j / b) - i / b, by omega, Finset.dvd_sum fun l _ => ?_⟩
  rcases hA i l with ⟨k1, hk1, hd1⟩
  rcases hB l j with ⟨k2, hk2, hd2⟩
  refine dvd_trans (pow_dvd_pow 2 (show (s1 + s2 + j / b) - i / b ≤ k1 + k2 by omega)) ?_
  rw [pow_add]
  exact mul_dvd_mul hd1 hd2

private lemma blockFilt_dvd {b s : ℕ} {A : InfMat} (hA : BlockFilt b s A)
    (i j k : ℕ) (hk : k + i / b ≤ s + j / b) : ((2 : ℤ) ^ k) ∣ A i j := by
  rcases hA i j with ⟨r, hr, hd⟩
  exact dvd_trans (pow_dvd_pow 2 (by omega)) hd

private lemma blockFilt_pow_congr {b u : ℕ} {U V : InfMat}
    (hU : UpperBand u U) (hV : UpperBand u V)
    (hU0 : BlockFilt b 0 U) (hV0 : BlockFilt b 0 V)
    (hdiff : BlockFilt b 1 (matSub U V)) :
    ∀ n : ℕ, BlockFilt b 1 (matSub (matPow u U n) (matPow u V n))
  | 0 => fun i j => ⟨1 + j / b, Nat.le_add_right _ _, by simp [matSub, matPow]⟩
  | n + 1 => by
      have ih := blockFilt_pow_congr hU hV hU0 hV0 hdiff n
      have hVn : BlockFilt b 0 (matPow u V n) := by
        clear ih hdiff
        induction n with
        | zero =>
            intro i j
            by_cases h : i = j
            · subst h; exact ⟨0, by omega, by simp [matPow, matId]⟩
            · exact ⟨j / b, by simp, by simp [matPow, matId, h]⟩
        | succ m ihm =>
            simpa [matPow] using blockFilt_mulB (u := u * m) hV0 ihm
      have hsplit : matSub (matPow u U (n + 1)) (matPow u V (n + 1)) =
          matAdd (matMulB (u * n) U (matSub (matPow u U n) (matPow u V n)))
            (matMulB (u * n) (matSub U V) (matPow u V n)) := by
        funext i j
        simp only [matSub, matAdd, matPow, matMulB]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro l _; ring
      rw [hsplit]
      exact blockFilt_add
        (by simpa using blockFilt_mulB (u := u * n) hU0 ih)
        (by simpa using blockFilt_mulB (u := u * n) hdiff hVn)

/-- Master unramified dyadic squaring theorem: `U^d - I ∈ F_{b, 1}` lifts automatically to
`U^{d * 2^s} - I ∈ F_{b, s + 1}` and `(U^{d * 2^{s+1}} - I) - 2 (U^{d * 2^s} - I) ∈ F_{b, 2s + 2}`
for all `s : ℕ`. -/
private lemma blockFilt_dyadic_lift {b d : ℕ} {U : InfMat}
    (hU : UpperBand 1 U) (h0 : BlockFilt b 1 (matSub (matPow 1 U d) matId)) :
    ∀ s : ℕ,
      BlockFilt b (s + 1) (matSub (matPow 1 U (d * 2 ^ s)) matId) ∧
        BlockFilt b (2 * (s + 1))
          (matSub (matSub (matPow 1 U (d * 2 ^ (s + 1))) matId)
            (matScale 2 (matSub (matPow 1 U (d * 2 ^ s)) matId))) := by
  have hmain : ∀ s : ℕ, BlockFilt b (s + 1) (matSub (matPow 1 U (d * 2 ^ s)) matId) := by
    intro s
    induction s with
    | zero => simpa using h0
    | succ s ih =>
        rw [show d * 2 ^ (s + 1) = 2 * (d * 2 ^ s) by rw [pow_succ]; ring,
          matPow_two_mul_sub_id hU (d * 2 ^ s)]
        refine blockFilt_add (blockFilt_scale_two ih) ?_
        exact blockFilt_mono (by omega) (blockFilt_mulB ih ih)
  intro s
  refine ⟨hmain s, ?_⟩
  have hsq : matSub (matSub (matPow 1 U (d * 2 ^ (s + 1))) matId)
      (matScale 2 (matSub (matPow 1 U (d * 2 ^ s)) matId)) =
      matMulB (1 * (d * 2 ^ s)) (matSub (matPow 1 U (d * 2 ^ s)) matId)
        (matSub (matPow 1 U (d * 2 ^ s)) matId) := by
    rw [show d * 2 ^ (s + 1) = 2 * (d * 2 ^ s) by rw [pow_succ]; ring,
      matPow_two_mul_sub_id hU (d * 2 ^ s)]
    funext i j; simp [matSub, matAdd]
  rw [hsq]
  simpa [Nat.two_mul] using blockFilt_mulB (hmain s) (hmain s)

/-- Finite superblock matrix power helper: if `V` decomposes into isolated `(2b) x (2b)` upper
block-triangular superblocks `[M, 2 J; 0, M]`, then `V^d` has diagonal blocks `M^d` and
off-diagonal blocks `2 * sum_{r=0}^{d-1} M^r J M^{d-1-r}`. -/
private def finMatMul (b : ℕ) (X Y : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  fun r c => ∑ t ∈ Finset.range b, X r t * Y t c

private def finMatPow (b : ℕ) (M : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0 => matId
  | n + 1 => finMatMul b M (finMatPow b M n)

private def superblockOp (b : ℕ) (M J : ℕ → ℕ → ℤ) : InfMat :=
  fun i j =>
    if i / b = j / b then M (i % b) (j % b)
    else if i / b + 1 = j / b ∧ j / b % 2 = 1 then 2 * J (i % b) (j % b)
    else 0

private def superblockOff (b : ℕ) (M J : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0 => fun _ _ => 0
  | n + 1 => fun r c =>
      finMatMul b M (superblockOff b M J n) r c +
        finMatMul b J (finMatPow b M n) r c

private lemma superblockOp_upperBand {b : ℕ} (hb : 0 < b) (M J : ℕ → ℕ → ℤ) :
    UpperBand b (superblockOp b M J) := by
  intro i j hij
  unfold superblockOp
  have hdiv_lt : j / b < i / b := by
    by_contra hge
    have hmul : b * (i / b) ≤ b * (j / b) := Nat.mul_le_mul_left b (by omega)
    have hi := Nat.div_add_mod i b
    have hj := Nat.div_add_mod j b
    have hmi : i % b < b := Nat.mod_lt i hb
    omega
  have h1 : i / b ≠ j / b := by omega
  have h2 : ¬(i / b + 1 = j / b ∧ j / b % 2 = 1) := by omega
  simp [h1, h2]

private lemma superblockOp_blockFilt {b : ℕ} (M J : ℕ → ℕ → ℤ) :
    BlockFilt b 0 (superblockOp b M J) := by
  intro i j
  unfold superblockOp
  by_cases h1 : i / b = j / b
  · exact ⟨0, by omega, by simp [h1]⟩
  · by_cases h2 : i / b + 1 = j / b ∧ j / b % 2 = 1
    · exact ⟨1, by omega, by simp [h1, h2]⟩
    · exact ⟨j / b, by simp, by simp [h1, h2]⟩

private lemma superblockOp_pow {b : ℕ} (hb : 0 < b) (M J : ℕ → ℕ → ℤ) :
    ∀ n i j : ℕ, matPow b (superblockOp b M J) n i j =
      if i / b = j / b then finMatPow b M n (i % b) (j % b)
      else if i / b + 1 = j / b ∧ j / b % 2 = 1 then
        2 * superblockOff b M J n (i % b) (j % b)
      else 0
  | 0, i, j => by
      simp only [matPow, matId, finMatPow, superblockOff, mul_zero]
      by_cases hq : i / b = j / b
      · simp only [hq, ↓reduceIte]
        by_cases hr : i % b = j % b
        · have hij : i = j := by
            rw [← Nat.div_add_mod i b, ← Nat.div_add_mod j b, hq, hr]
          simp [hij]
        · have hij : i ≠ j := fun h => hr (by rw [h])
          simp [hr, hij]
      · have hij : i ≠ j := fun h => hq (by rw [h])
        simp [hq, hij]
  | n + 1, i, j => by
      simp only [matPow, matMulB]
      have ih := superblockOp_pow hb M J n
      simp_rw [ih]
      have sum_block : ∀ (q : ℕ) (f : ℕ → ℤ),
          q ≤ j / b →
          ∑ l ∈ (Finset.range (j + b * (n + 1) + 1)).filter (fun l => l / b = q), f (l % b) =
            ∑ t ∈ Finset.range b, f t := by
        intro q f hq
        symm
        refine Finset.sum_bij (fun t _ => b * q + t) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_range] at ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · have hbq : b * q ≤ b * (j / b) := Nat.mul_le_mul_left b hq
            have hbj : b * (j / b) ≤ j := Nat.mul_div_le j b
            have hbn : b ≤ b * (n + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos n)
            omega
          · rw [Nat.mul_add_div hb, Nat.div_eq_zero_iff.mpr (Or.inr ht), add_zero]
        · intro t1 _ t2 _ h; omega
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_range] at hl
          refine ⟨l % b, Finset.mem_range.mpr (Nat.mod_lt l hb), ?_⟩
          rw [← hl.2]; exact Nat.div_add_mod l b
        · intro t ht
          rw [Finset.mem_range] at ht
          simp [Nat.add_mod, Nat.mod_eq_of_lt ht]
      -- Expand over `range (j + b * (n + 1) + 1)` (extending `range (j + b * n + 1)` by zeros).
      have hext :
          ∑ l ∈ Finset.range (j + b * n + 1),
              superblockOp b M J i l *
                (if l / b = j / b then finMatPow b M n (l % b) (j % b)
                 else if l / b + 1 = j / b ∧ j / b % 2 = 1 then
                   2 * superblockOff b M J n (l % b) (j % b)
                 else 0) =
            ∑ l ∈ Finset.range (j + b * (n + 1) + 1),
              superblockOp b M J i l *
                (if l / b = j / b then finMatPow b M n (l % b) (j % b)
                 else if l / b + 1 = j / b ∧ j / b % 2 = 1 then
                   2 * superblockOff b M J n (l % b) (j % b)
                 else 0) := by
        apply Finset.sum_subset (Finset.range_mono (by
          have : b * n ≤ b * (n + 1) := Nat.mul_le_mul_left b (Nat.le_succ n); omega))
        intro l _ hnot
        rw [Finset.mem_range] at hnot
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · have hjl : j < l := by omega
          by_cases hdiv : l / b = j / b
          · have hmod : l % b ≠ j % b := by
              intro hm
              have h1 := Nat.div_add_mod l b
              have h2 := Nat.div_add_mod j b
              rw [hdiv, hm] at h1; omega
            simp [hdiv, finMatPow, matId, hmod]
          · have hgt : j / b < l / b := by
              have hle : j / b ≤ l / b := Nat.div_le_div_right (by omega)
              omega
            have hne2 : ¬(l / b + 1 = j / b ∧ j / b % 2 = 1) := by omega
            simp [hdiv, hne2]
        · have hgt : j / b < l / b := by
            by_contra hle
            have h1 : b * (l / b) ≤ b * (j / b) := Nat.mul_le_mul_left b (by omega)
            have h2 := Nat.div_add_mod l b
            have h3 : l % b < b := Nat.mod_lt l hb
            have h4 : b * (j / b) ≤ j := Nat.mul_div_le j b
            have h5 : b ≤ b * n := Nat.le_mul_of_pos_right b hn_pos
            omega
          have hne1 : l / b ≠ j / b := by omega
          have hne2 : ¬(l / b + 1 = j / b ∧ j / b % 2 = 1) := by omega
          simp [hne1, hne2]
      rw [hext]
      by_cases hq : i / b = j / b
      · simp only [hq, ↓reduceIte]
        have hcollapse : ∀ l ∈ Finset.range (j + b * (n + 1) + 1),
            superblockOp b M J i l *
              (if l / b = j / b then finMatPow b M n (l % b) (j % b)
               else if l / b + 1 = j / b ∧ j / b % 2 = 1 then
                 2 * superblockOff b M J n (l % b) (j % b)
               else 0) =
            if l / b = j / b then M (i % b) (l % b) * finMatPow b M n (l % b) (j % b)
            else 0 := by
          intro l _
          unfold superblockOp
          rw [hq]
          by_cases hl : l / b = j / b
          · simp [hl]
          · have h1 : j / b ≠ l / b := Ne.symm hl
            by_cases hl2 : j / b + 1 = l / b ∧ l / b % 2 = 1
            · have : ¬(l / b + 1 = j / b ∧ j / b % 2 = 1) := by omega
              simp [hl, h1, hl2, this]
            · simp [hl, h1, hl2]
        rw [Finset.sum_congr rfl hcollapse, ← Finset.sum_filter,
          sum_block (j / b) (fun t => M (i % b) t * finMatPow b M n t (j % b)) le_rfl]
        rfl
      · simp only [hq, ↓reduceIte]
        by_cases hq2 : i / b + 1 = j / b ∧ j / b % 2 = 1
        · rw [if_pos hq2]; simp only [superblockOff, mul_add]
          have hcollapse : ∀ l ∈ Finset.range (j + b * (n + 1) + 1),
              superblockOp b M J i l *
                (if l / b = j / b then finMatPow b M n (l % b) (j % b)
                 else if l / b + 1 = j / b ∧ j / b % 2 = 1 then
                   2 * superblockOff b M J n (l % b) (j % b)
                 else 0) =
              (if l / b = i / b then
                 2 * (M (i % b) (l % b) * superblockOff b M J n (l % b) (j % b)) else 0) +
              (if l / b = j / b then
                 2 * (J (i % b) (l % b) * finMatPow b M n (l % b) (j % b)) else 0) := by
            intro l _
            unfold superblockOp
            by_cases hl1 : l / b = i / b
            · have hne : l / b ≠ j / b := by omega
              have hok : l / b + 1 = j / b ∧ j / b % 2 = 1 := ⟨by omega, hq2.2⟩
              rw [if_pos hl1.symm, if_neg hne, if_pos hok, if_pos hl1, if_neg hne]; ring
            · by_cases hl2 : l / b = j / b
              · have hne : i / b ≠ l / b := by omega
                have hok : i / b + 1 = l / b ∧ l / b % 2 = 1 := ⟨by omega, hl2 ▸ hq2.2⟩
                rw [if_neg hne, if_pos hok, if_pos hl2, if_neg hl1, if_pos hl2]; ring
              · have hne : i / b ≠ l / b := Ne.symm hl1
                have hno : ¬(i / b + 1 = l / b ∧ l / b % 2 = 1) := by omega
                simp [hl1, hl2, hne, hno]
          rw [show j + (b * n + b * 1) + 1 = j + b * (n + 1) + 1 by ring,
            Finset.sum_congr rfl hcollapse, Finset.sum_add_distrib, ← Finset.sum_filter,
            ← Finset.sum_filter,
            sum_block (i / b) (fun t => 2 * (M (i % b) t * superblockOff b M J n t (j % b)))
              (by omega),
            sum_block (j / b) (fun t => 2 * (J (i % b) t * finMatPow b M n t (j % b))) le_rfl]
          simp [finMatMul, Finset.mul_sum]
        · rw [if_neg hq2]
          apply Finset.sum_eq_zero
          intro l _
          unfold superblockOp
          by_cases hl1 : i / b = l / b
          · have hne : l / b ≠ j / b := by omega
            have hno : ¬(l / b + 1 = j / b ∧ j / b % 2 = 1) := by
              rw [← hl1]; exact hq2
            simp [hl1, hne, hno]
          · by_cases hl2 : i / b + 1 = l / b ∧ l / b % 2 = 1
            · have hne : l / b ≠ j / b := fun h => hq2 ⟨by omega, h ▸ hl2.2⟩
              have hno : ¬(l / b + 1 = j / b ∧ j / b % 2 = 1) := by omega
              simp [hl1, hl2, hne, hno]
            · simp [hl1, hl2]

private lemma matPow_congr_upper {u1 u2 : ℕ} {U : InfMat}
    (hU : UpperBand u1 U) (hu : u1 ≤ u2) :
    ∀ n : ℕ, matPow u1 U n = matPow u2 U n
  | 0 => rfl
  | n + 1 => by
      simp only [matPow, ← matPow_congr_upper hU hu n]
      funext i j
      simp only [matMulB]
      have hn := upperBand_matPow hU n
      apply Finset.sum_subset (Finset.range_mono (by
        have := Nat.mul_le_mul_right n hu; omega))
      intro l _ hnot
      rw [Finset.mem_range] at hnot
      simp [hn l j (by omega)]

/-- Superblock congruence theorem: if `U ∈ F_{b, 0}` agrees with `superblockOp b M J` modulo
`F_{b, 1}`, and the `b x b` matrices `M, J` satisfy `M^d ≡ I (mod 2)` and
`sum_{r=0}^{d-1} M^r J M^{d-1-r} ≡ 0 (mod 2)`, then `U^d - I ∈ F_{b, 1}`. -/
private lemma blockFilt_of_superblock {b d : ℕ} (hb : 0 < b) {U : InfMat}
    (hU : UpperBand 1 U) (hU0 : BlockFilt b 0 U) (M J : ℕ → ℕ → ℤ)
    (hdiff : BlockFilt b 1 (matSub U (superblockOp b M J)))
    (hMd : ∀ r c : ℕ, r < b → c < b →
      (2 : ℤ) ∣ (finMatPow b M d r c - matId r c))
    (hOd : ∀ r c : ℕ, r < b → c < b →
      (2 : ℤ) ∣ superblockOff b M J d r c) :
    BlockFilt b 1 (matSub (matPow 1 U d) matId) := by
  have h1b : 1 ≤ b := hb
  have hUb : UpperBand b U := upperBand_mono h1b hU
  have hVb : UpperBand b (superblockOp b M J) := superblockOp_upperBand hb M J
  have hV0 : BlockFilt b 0 (superblockOp b M J) := superblockOp_blockFilt M J
  have hcongr := blockFilt_pow_congr hUb hVb hU0 hV0 hdiff d
  rw [matPow_congr_upper hU h1b d]
  have hsplit : matSub (matPow b U d) matId =
      matAdd (matSub (matPow b U d) (matPow b (superblockOp b M J) d))
        (matSub (matPow b (superblockOp b M J) d) matId) := by
    funext i j; simp [matSub, matAdd]
  rw [hsplit]
  refine blockFilt_add hcongr fun i j => ?_
  simp only [matSub, superblockOp_pow hb M J d]
  have hri : i % b < b := Nat.mod_lt i hb
  have hrj : j % b < b := Nat.mod_lt j hb
  by_cases hq : i / b = j / b
  · have hid : matId i j = matId (i % b) (j % b) := by
      by_cases hr : i % b = j % b
      · have hij : i = j := by
          rw [← Nat.div_add_mod i b, ← Nat.div_add_mod j b, hq, hr]
        simp [matId, hij]
      · have hij : i ≠ j := fun h => hr (by rw [h])
        simp [matId, hr, hij]
    refine ⟨1, by omega, ?_⟩
    simp only [hq, ↓reduceIte, pow_one, hid]
    exact hMd (i % b) (j % b) hri hrj
  · have hij : i ≠ j := fun h => hq (by rw [h])
    by_cases hq2 : i / b + 1 = j / b ∧ j / b % 2 = 1
    · refine ⟨2, by omega, ?_⟩
      simp only [hq, hq2, and_self, ↓reduceIte, matId, hij, sub_zero]
      rw [show (2 : ℤ) ^ 2 = 2 * 2 by norm_num]
      exact mul_dvd_mul_left 2 (hOd (i % b) (j % b) hri hrj)
    · refine ⟨1 + j / b, Nat.le_add_right _ _, ?_⟩
      rw [if_neg hq, if_neg hq2]; simp [matId, hij]

/-! #### Instantiation 1: Odd operator `L` (`b = 4`, `d = 4`) -/

private def oddOp : InfMat := fun i j =>
  if i = j + 1 then 1
  else if i = j then 1 + 2 * (j : ℤ) * ((j : ℤ) + 1)
  else if i + 1 = j then 2 * (j : ℤ) ^ 2
  else if i + 2 = j then (j : ℤ) * ((j : ℤ) - 1) / 2
  else 0

private def oddM4 : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 1 | 1, 3 => 1
  | 2, 1 => 1 | 2, 2 => 1
  | 3, 2 => 1 | 3, 3 => 1
  | _, _ => 0

private def oddJ4 : ℕ → ℕ → ℤ
  | 2, 0 => 1
  | 3, 1 => 1
  | _, _ => 0

private lemma upperBand_oddOp : UpperBand 1 oddOp := by
  intro i j hij
  simp [oddOp, show i ≠ j + 1 by omega, show i ≠ j by omega,
    show i + 1 ≠ j by omega, show i + 2 ≠ j by omega]

private lemma oddOp_act (d m i : ℕ) :
    (oddShiftTri (m + d) i : ℤ) =
      ∑ j ∈ Finset.range (m + 1), matPow 1 oddOp d i j * (oddShiftTri m j : ℤ) := by
  refine matPow_act_vec upperBand_oddOp (fun m k => (oddShiftTri m k : ℤ))
    (fun m k h => by simp [oddShiftTri_gt h]) ?_ d m i
  intro n k
  have hrec : (oddShiftTri (n + 1) k : ℤ) =
      (if 0 < k then (oddShiftTri n (k - 1) : ℤ) else 0) +
        (1 + 2 * (k : ℤ) * ((k : ℤ) + 1)) * (oddShiftTri n k : ℤ) +
        (2 * ((k : ℤ) + 1) ^ 2) * (oddShiftTri n (k + 1) : ℤ) +
        (((k : ℤ) + 2) * ((k : ℤ) + 1) / 2) * (oddShiftTri n (k + 2) : ℤ) := by
    have hdiv : (((k + 1) * (k + 2) / 2 : ℕ) : ℤ) = ((k : ℤ) + 2) * ((k : ℤ) + 1) / 2 := by
      have hev : 2 ∣ (k + 1) * (k + 2) := by
        rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (k + 2), by rw [ht]; ring⟩
        · have hk2 : k + 2 = 2 * (t + 1) := by omega
          exact ⟨(k + 1) * (t + 1), by rw [hk2]; ring⟩
      rcases hev with ⟨q, hq⟩
      have hzq : ((k : ℤ) + 2) * ((k : ℤ) + 1) = (q : ℤ) * 2 := by
        have : (((k + 1) * (k + 2) : ℕ) : ℤ) = ((2 * q : ℕ) : ℤ) := by rw [hq]
        push_cast at this; linarith
      rw [hq, Nat.mul_div_cancel_left q (by omega), hzq, Int.mul_ediv_cancel _ (by norm_num)]
    rw [oddShiftTri]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hdiv]
    split_ifs <;> push_cast <;> ring
  rw [hrec]
  -- Extend range `n + 1` to `max (n + 1) (k + 3)` using `oddShiftTri_gt`.
  set N : ℕ := max (n + 1) (k + 3)
  have hext : ∑ l ∈ Finset.range (n + 1), oddOp k l * (oddShiftTri n l : ℤ) =
      ∑ l ∈ Finset.range N, oddOp k l * (oddShiftTri n l : ℤ) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _))
    intro l _ hnot
    rw [Finset.mem_range] at hnot
    simp [oddShiftTri_gt (show n < l by omega)]
  rw [hext]
  have hsub : ({k, k + 1, k + 2} ∪ (if 0 < k then {k - 1} else ∅) : Finset ℕ) ⊆
      Finset.range N := by
    intro l hl
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    rw [Finset.mem_range]
    rcases hl with (rfl | rfl | rfl) | hl
    · omega
    · omega
    · omega
    · split_ifs at hl with hk
      · rw [Finset.mem_singleton] at hl; omega
      · simp at hl
  rw [← Finset.sum_subset hsub]
  · cases k with
    | zero =>
        simp only [lt_self_iff_false, ↓reduceIte, Finset.union_empty, zero_add]
        have h01 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by simp
        have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by simp
        rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
        simp only [oddOp]
        norm_num; ring
    | succ r =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
        have hset : ({r + 1, r + 2, r + 3} ∪ {r} : Finset ℕ) = {r, r + 1, r + 2, r + 3} := by
          ext x; simp; omega
        rw [hset]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton]
        have o0 : oddOp (r + 1) r = 1 := by simp [oddOp]
        have o1 : oddOp (r + 1) (r + 1) =
            1 + 2 * ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) := by
          unfold oddOp; rw [if_neg (by omega), if_pos rfl]
        have o2 : oddOp (r + 1) (r + 2) = 2 * (((r + 1 : ℕ) : ℤ) + 1) ^ 2 := by
          unfold oddOp; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          push_cast; ring
        have o3 : oddOp (r + 1) (r + 3) =
            (((r + 1 : ℕ) : ℤ) + 2) * (((r + 1 : ℕ) : ℤ) + 1) / 2 := by
          unfold oddOp; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
          push_cast; ring_nf
        rw [o0, o1, o2, o3]; ring
  · intro l _ hnot
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hnot
    have h1 : k ≠ l + 1 := by
      intro h; apply hnot; right; rw [if_pos (by omega)]; simp; omega
    have h2 : k ≠ l := fun h => hnot (Or.inl (Or.inl h.symm))
    have h3 : k + 1 ≠ l := fun h => hnot (Or.inl (Or.inr (Or.inl h.symm)))
    have h4 : k + 2 ≠ l := fun h => hnot (Or.inl (Or.inr (Or.inr h.symm)))
    simp [oddOp, h1, h2, h3, h4]

private lemma oddM4_fourth_and_off :
    (∀ r c, r < 4 → c < 4 → (2 : ℤ) ∣ (finMatPow 4 oddM4 4 r c - matId r c)) ∧
    (∀ r c, r < 4 → c < 4 → (2 : ℤ) ∣ superblockOff 4 oddM4 oddJ4 4 r c) := by
  have hmul : ∀ (A B : ℕ → ℕ → ℤ) (i j : ℕ),
      finMatMul 4 A B i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
    intro A B i j
    simp only [finMatMul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hm2 : ∀ i < 4, ∀ j < 4, finMatPow 4 oddM4 2 i j =
      (([[1, 1, 2, 0], [2, 1, 2, 2], [1, 2, 1, 1], [0, 1, 2, 1]] : List (List ℤ)).getD i []).getD
        j 0 := by
    intro i hi j hj
    simp only [finMatPow, hmul]; interval_cases i <;> interval_cases j <;> rfl
  have hm3 : ∀ i < 4, ∀ j < 4, finMatPow 4 oddM4 3 i j =
      (([[2, 3, 3, 1], [3, 3, 6, 3], [3, 3, 3, 3], [1, 3, 3, 2]] : List (List ℤ)).getD i []).getD
        j 0 := by
    intro i hi j hj
    change finMatMul 4 oddM4 (finMatPow 4 oddM4 2) i j = _
    rw [hmul, hm2 0 (by omega) j hj, hm2 1 (by omega) j hj,
      hm2 2 (by omega) j hj, hm2 3 (by omega) j hj]
    interval_cases i <;> interval_cases j <;> rfl
  have ho2 : ∀ i < 4, ∀ j < 4, superblockOff 4 oddM4 oddJ4 2 i j =
      (([[1, 0, 0, 0], [0, 1, 0, 0], [2, 0, 1, 0], [2, 2, 0, 1]] : List (List ℤ)).getD i []).getD
        j 0 := by
    intro i hi j hj
    simp only [superblockOff, finMatPow, hmul]; interval_cases i <;> interval_cases j <;> rfl
  have ho3 : ∀ i < 4, ∀ j < 4, superblockOff 4 oddM4 oddJ4 3 i j =
      (([[3, 0, 1, 0], [3, 3, 0, 1], [3, 2, 3, 0], [6, 3, 3, 3]] : List (List ℤ)).getD i []).getD
        j 0 := by
    intro i hi j hj
    change finMatMul 4 oddM4 (superblockOff 4 oddM4 oddJ4 2) i j +
        finMatMul 4 oddJ4 (finMatPow 4 oddM4 2) i j = _
    rw [hmul, hmul, ho2 0 (by omega) j hj, ho2 1 (by omega) j hj,
      ho2 2 (by omega) j hj, ho2 3 (by omega) j hj,
      hm2 0 (by omega) j hj, hm2 1 (by omega) j hj,
      hm2 2 (by omega) j hj, hm2 3 (by omega) j hj]
    interval_cases i <;> interval_cases j <;> rfl
  refine ⟨fun r c hr hc => ?_, fun r c hr hc => ?_⟩
  · change (2 : ℤ) ∣ (finMatMul 4 oddM4 (finMatPow 4 oddM4 3) r c - matId r c)
    rw [hmul, hm3 0 (by omega) c hc, hm3 1 (by omega) c hc,
      hm3 2 (by omega) c hc, hm3 3 (by omega) c hc]
    interval_cases r <;> interval_cases c <;> norm_num [oddM4, matId, List.getD]
  · change (2 : ℤ) ∣ (finMatMul 4 oddM4 (superblockOff 4 oddM4 oddJ4 3) r c +
        finMatMul 4 oddJ4 (finMatPow 4 oddM4 3) r c)
    rw [hmul, hmul, ho3 0 (by omega) c hc, ho3 1 (by omega) c hc,
      ho3 2 (by omega) c hc, ho3 3 (by omega) c hc,
      hm3 0 (by omega) c hc, hm3 1 (by omega) c hc,
      hm3 2 (by omega) c hc, hm3 3 (by omega) c hc]
    interval_cases r <;> interval_cases c <;> norm_num [oddM4, oddJ4, List.getD]

private lemma oddOp_fourth_sub_id : BlockFilt 4 1 (matSub (matPow 1 oddOp 4) matId) := by
  have hL0 : BlockFilt 4 0 oddOp := by
    intro i j
    by_cases h1 : i = j + 1
    · exact ⟨0, by omega, by simp⟩
    · by_cases h2 : i = j
      · exact ⟨0, by omega, by simp⟩
      · by_cases h3 : i + 1 = j
        · exact ⟨1, by omega, by simp [oddOp, h1, h2, h3]⟩
        · by_cases h4 : i + 2 = j
          · by_cases hq : i / 4 = j / 4
            · exact ⟨0, by omega, by simp⟩
            · refine ⟨1, by omega, ?_⟩
              simp only [oddOp, h1, h2, h3, h4, ↓reduceIte, pow_one]
              have hmod : j % 4 = 0 ∨ j % 4 = 1 := by omega
              set q : ℕ := j / 4
              rcases hmod with hm | hm
              · have hj : (j : ℤ) = 4 * (q : ℤ) := by exact_mod_cast (show j = 4 * q by omega)
                rw [hj, show (4 * (q : ℤ)) * (4 * (q : ℤ) - 1) =
                  (2 * (q : ℤ) * (4 * (q : ℤ) - 1)) * 2 by ring,
                  Int.mul_ediv_cancel _ (by norm_num)]
                exact ⟨(q : ℤ) * (4 * (q : ℤ) - 1), by ring⟩
              · have hj : (j : ℤ) = 4 * (q : ℤ) + 1 := by
                  exact_mod_cast (show j = 4 * q + 1 by omega)
                rw [hj, show (4 * (q : ℤ) + 1) * (4 * (q : ℤ) + 1 - 1) =
                  (2 * (q : ℤ) * (4 * (q : ℤ) + 1)) * 2 by ring,
                  Int.mul_ediv_cancel _ (by norm_num)]
                exact ⟨(q : ℤ) * (4 * (q : ℤ) + 1), by ring⟩
          · exact ⟨j / 4, by omega, by simp [oddOp, h1, h2, h3, h4]⟩
  refine blockFilt_of_superblock (by omega) upperBand_oddOp hL0 oddM4 oddJ4 ?_ ?_ ?_
  · -- Verify `oddOp - superblockOp 4 oddM4 oddJ4 ∈ BlockFilt 4 1`.
    intro i j
    simp only [matSub, superblockOp]
    by_cases hq : i / 4 = j / 4
    · refine ⟨1, by omega, ?_⟩
      simp only [hq, ↓reduceIte, pow_one]
      set q : ℕ := j / 4
      set ri : ℕ := i % 4
      set rj : ℕ := j % 4
      have hi : i = 4 * q + ri := by omega
      have hj : j = 4 * q + rj := by omega
      have hri : ri = 0 ∨ ri = 1 ∨ ri = 2 ∨ ri = 3 := by omega
      have hrj : rj = 0 ∨ rj = 1 ∨ rj = 2 ∨ rj = 3 := by omega
      have hdiag : ∀ r : ℕ, (2 : ℤ) ∣ (oddOp (4 * q + r) (4 * q + r) - 1) := fun r => by
        unfold oddOp; rw [if_neg (by omega), if_pos rfl]
        exact ⟨((4 * q + r : ℕ) : ℤ) * (((4 * q + r : ℕ) : ℤ) + 1), by ring⟩
      have hsup1 : ∀ r : ℕ, (2 : ℤ) ∣ oddOp (4 * q + r) (4 * q + (r + 1)) := fun r => by
        unfold oddOp; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact ⟨((4 * q + (r + 1) : ℕ) : ℤ) ^ 2, by ring⟩
      have hsub1 : ∀ r : ℕ, oddOp (4 * q + (r + 1)) (4 * q + r) = 1 := fun r => by
        unfold oddOp; rw [if_pos (by omega)]
      have h02 : (2 : ℤ) ∣ (oddOp (4 * q + 0) (4 * q + 2) - 1) := by
        unfold oddOp
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have : ((4 * q + 2 : ℕ) : ℤ) * (((4 * q + 2 : ℕ) : ℤ) - 1) =
            ((2 * (q : ℤ) + 1) * (4 * (q : ℤ) + 1)) * 2 := by push_cast; ring
        rw [this, Int.mul_ediv_cancel _ (by norm_num)]
        exact ⟨4 * (q : ℤ) ^ 2 + 3 * (q : ℤ), by ring⟩
      have h13 : (2 : ℤ) ∣ (oddOp (4 * q + 1) (4 * q + 3) - 1) := by
        unfold oddOp
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have : ((4 * q + 3 : ℕ) : ℤ) * (((4 * q + 3 : ℕ) : ℤ) - 1) =
            ((4 * (q : ℤ) + 3) * (2 * (q : ℤ) + 1)) * 2 := by push_cast; ring
        rw [this, Int.mul_ediv_cancel _ (by norm_num)]
        exact ⟨4 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 1, by ring⟩
      have hzero : ∀ a b : ℕ, a ≠ b + 1 → a ≠ b → a + 1 ≠ b → a + 2 ≠ b →
          oddOp (4 * q + a) (4 * q + b) = 0 := fun a b h1 h2 h3 h4 => by
        unfold oddOp
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hi, hj]
      change (2 : ℤ) ∣ (oddOp (4 * q + ri) (4 * q + rj) - oddM4 ri rj)
      rcases hri with h1 | h1 | h1 | h1 <;>
        rcases hrj with h2 | h2 | h2 | h2 <;> rw [h1, h2]
      · simpa [oddM4] using hdiag 0
      · simpa [oddM4] using hsup1 0
      · simpa [oddM4] using h02
      · rw [hzero 0 3 (by omega) (by omega) (by omega) (by omega)]; simp [oddM4]
      · rw [hsub1 0]; simp [oddM4]
      · simpa [oddM4] using hdiag 1
      · simpa [oddM4] using hsup1 1
      · simpa [oddM4] using h13
      · rw [hzero 2 0 (by omega) (by omega) (by omega) (by omega)]; simp [oddM4]
      · rw [hsub1 1]; simp [oddM4]
      · simpa [oddM4] using hdiag 2
      · simpa [oddM4] using hsup1 2
      · rw [hzero 3 0 (by omega) (by omega) (by omega) (by omega)]; simp [oddM4]
      · rw [hzero 3 1 (by omega) (by omega) (by omega) (by omega)]; simp [oddM4]
      · rw [hsub1 2]; simp [oddM4]
      · simpa [oddM4] using hdiag 3
    · simp only [hq, ↓reduceIte]
      by_cases hup : j / 4 < i / 4
      · exact ⟨0, by omega, by simp⟩
      · by_cases hdn1 : i / 4 + 1 = j / 4
        · refine ⟨2, by omega, ?_⟩
          set q : ℕ := j / 4
          have hqpos : 1 ≤ q := by omega
          set ri : ℕ := i % 4
          set rj : ℕ := j % 4
          have hi : i = 4 * (q - 1) + ri := by omega
          have hj : j = 4 * q + rj := by omega
          by_cases hsub1 : i + 1 = j
          · have hri3 : ri = 3 := by omega
            have hrj0 : rj = 0 := by omega
            have hop : oddOp i j = 2 * ((4 * q : ℕ) : ℤ) ^ 2 := by
              unfold oddOp
              rw [if_neg (by omega), if_neg (by omega), if_pos hsub1, hj, hrj0, Nat.add_zero]
            rw [hop, hri3, hrj0]
            simp only [hdn1, true_and, oddJ4, mul_zero, ite_self, sub_zero]
            exact ⟨8 * (q : ℤ) ^ 2, by push_cast; ring⟩
          · by_cases hsub2 : i + 2 = j
            · have hcases : (ri = 2 ∧ rj = 0) ∨ (ri = 3 ∧ rj = 1) := by omega
              have hop : oddOp i j = (j : ℤ) * ((j : ℤ) - 1) / 2 := by
                unfold oddOp
                rw [if_neg (by omega), if_neg (by omega), if_neg hsub1, if_pos hsub2]
              rw [hop]
              simp only [hdn1, true_and]
              rcases hcases with ⟨h2, h0⟩ | ⟨h3, h1⟩
              · have hj0 : j = 4 * q := by omega
                have hjj : (j : ℤ) * ((j : ℤ) - 1) / 2 = 2 * (q : ℤ) * (4 * (q : ℤ) - 1) := by
                  have : (j : ℤ) * ((j : ℤ) - 1) = (2 * (q : ℤ) * (4 * (q : ℤ) - 1)) * 2 := by
                    rw [hj0]; push_cast; ring
                  rw [this, Int.mul_ediv_cancel _ (by norm_num)]
                rw [h2, h0, hjj]
                change (4 : ℤ) ∣ (2 * (q : ℤ) * (4 * (q : ℤ) - 1) -
                  if q % 2 = 1 then 2 * oddJ4 2 0 else 0)
                simp only [oddJ4]
                rcases Nat.even_or_odd' q with ⟨u, hqu | hqu⟩
                · rw [hqu, if_neg (by omega), sub_zero]
                  exact ⟨(u : ℤ) * (8 * (u : ℤ) - 1), by push_cast; ring⟩
                · rw [hqu, if_pos (by omega)]
                  exact ⟨8 * (u : ℤ) ^ 2 + 7 * (u : ℤ) + 1, by push_cast; ring⟩
              · have hj1 : j = 4 * q + 1 := by omega
                have hjj : (j : ℤ) * ((j : ℤ) - 1) / 2 = 2 * (q : ℤ) * (4 * (q : ℤ) + 1) := by
                  have : (j : ℤ) * ((j : ℤ) - 1) = (2 * (q : ℤ) * (4 * (q : ℤ) + 1)) * 2 := by
                    rw [hj1]; push_cast; ring
                  rw [this, Int.mul_ediv_cancel _ (by norm_num)]
                rw [h3, h1, hjj]
                change (4 : ℤ) ∣ (2 * (q : ℤ) * (4 * (q : ℤ) + 1) -
                  if q % 2 = 1 then 2 * oddJ4 3 1 else 0)
                simp only [oddJ4]
                rcases Nat.even_or_odd' q with ⟨u, hqu | hqu⟩
                · rw [hqu, if_neg (by omega), sub_zero]
                  exact ⟨(u : ℤ) * (8 * (u : ℤ) + 1), by push_cast; ring⟩
                · rw [hqu, if_pos (by omega)]
                  exact ⟨8 * (u : ℤ) ^ 2 + 9 * (u : ℤ) + 2, by push_cast; ring⟩
            · simp only [oddOp, show i ≠ j + 1 by omega, show i ≠ j by omega, hsub1, hsub2,
                ↓reduceIte, hdn1, true_and, zero_sub, dvd_neg]
              have hnotJ : oddJ4 ri rj = 0 := by
                have hri : ri = 0 ∨ ri = 1 ∨ ri = 2 ∨ ri = 3 := by omega
                have hrj : rj = 0 ∨ rj = 1 ∨ rj = 2 ∨ rj = 3 := by omega
                rcases hri with h | h | h | h <;> rcases hrj with g | g | g | g <;>
                  first | omega | simp [h, g, oddJ4]
              simp [hnotJ]
        · exact ⟨1 + j / 4, by omega, by
            simp [hdn1, oddOp, show i ≠ j + 1 by omega, show i ≠ j by omega,
              show i + 1 ≠ j by omega, show i + 2 ≠ j by omega]⟩
  · exact oddM4_fourth_and_off.1
  · exact oddM4_fourth_and_off.2

private lemma oddOp_dyadic (s : ℕ) :
    BlockFilt 4 (s + 1) (matSub (matPow 1 oddOp (2 ^ (s + 2))) matId) ∧
      BlockFilt 4 (2 * (s + 1))
        (matSub (matSub (matPow 1 oddOp (2 ^ (s + 3))) matId)
          (matScale 2 (matSub (matPow 1 oddOp (2 ^ (s + 2))) matId))) := by
  have h := blockFilt_dyadic_lift upperBand_oddOp oddOp_fourth_sub_id s
  have he1 : 4 * 2 ^ s = 2 ^ (s + 2) := by ring
  have he2 : 4 * 2 ^ (s + 1) = 2 ^ (s + 3) := by ring
  simpa [he1, he2] using h

/-! #### Instantiation 2: Even operator `E` (`b = 2`, `d = 3`) -/

private def evenOp : InfMat := fun i j =>
  if i = j + 1 then 1
  else if i = j then 1 + ((j : ℤ) + 1) ^ 2
  else if i + 1 = j then (j : ℤ) * (2 * (j : ℤ) + 1)
  else if i + 2 = j then (j : ℤ) * ((j : ℤ) - 1)
  else 0

private def evenM2 : ℕ → ℕ → ℤ
  | 0, 1 => 1
  | 1, 0 => 1 | 1, 1 => 1
  | _, _ => 0

private def evenJ2 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 1, 0 => 1 | 1, 1 => 1
  | _, _ => 0

private lemma upperBand_evenOp : UpperBand 1 evenOp := by
  intro i j hij
  simp [evenOp, show i ≠ j + 1 by omega, show i ≠ j by omega,
    show i + 1 ≠ j by omega, show i + 2 ≠ j by omega]

private lemma evenOp_act (d m i : ℕ) :
    (evenShiftTri (m + 1 + d) i : ℤ) =
      ∑ j ∈ Finset.range (m + 1), matPow 1 evenOp d i j * (evenShiftTri (m + 1) j : ℤ) := by
  rw [show m + 1 + d = m + d + 1 by omega]
  refine matPow_act_vec upperBand_evenOp (fun n r => (evenShiftTri (n + 1) r : ℤ))
    (fun n r h => by
      rw [evenShiftTri_gt (Nat.succ_pos n) (show n + 1 ≤ r by omega), Nat.cast_zero])
    ?_ d m i
  intro n r
  rw [evenShiftTri_succ (Nat.succ_pos n) r]
  push_cast
  set N : ℕ := max (n + 1) (r + 3)
  have hext : ∑ l ∈ Finset.range (n + 1), evenOp r l * (evenShiftTri (n + 1) l : ℤ) =
      ∑ l ∈ Finset.range N, evenOp r l * (evenShiftTri (n + 1) l : ℤ) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _))
    intro l _ hnot
    rw [Finset.mem_range] at hnot
    simp [evenShiftTri_gt (Nat.succ_pos n) (show n + 1 ≤ l by omega)]
  rw [hext]
  have hsub : ({r, r + 1, r + 2} ∪ (if 0 < r then {r - 1} else ∅) : Finset ℕ) ⊆
      Finset.range N := by
    intro l hl
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    rw [Finset.mem_range]
    rcases hl with (rfl | rfl | rfl) | hl
    · omega
    · omega
    · omega
    · split_ifs at hl with hr
      · rw [Finset.mem_singleton] at hl; omega
      · simp at hl
  rw [← Finset.sum_subset hsub]
  · cases r with
    | zero =>
        simp only [lt_self_iff_false, ↓reduceIte, Finset.union_empty, zero_add]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        simp only [evenOp]; norm_num; ring
    | succ u =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
        have hset : ({u + 1, u + 2, u + 3} ∪ {u} : Finset ℕ) = {u, u + 1, u + 2, u + 3} := by
          ext x; simp; omega
        rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton]
        have e0 : evenOp (u + 1) u = 1 := by simp [evenOp]
        have e1 : evenOp (u + 1) (u + 1) = 1 + (((u + 1 : ℕ) : ℤ) + 1) ^ 2 := by simp [evenOp]
        have e2 : evenOp (u + 1) (u + 2) =
            (((u + 1 : ℕ) : ℤ) + 1) * (2 * ((u + 1 : ℕ) : ℤ) + 3) := by simp [evenOp]; ring
        have e3 : evenOp (u + 1) (u + 3) =
            (((u + 1 : ℕ) : ℤ) + 1) * (((u + 1 : ℕ) : ℤ) + 2) := by simp [evenOp]; ring
        rw [e0, e1, e2, e3]; ring
  · intro l _ hnot
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hnot
    have h1 : r ≠ l + 1 := by
      intro h; apply hnot; right; rw [if_pos (by omega)]; simp; omega
    have h2 : r ≠ l := fun h => hnot (Or.inl (Or.inl h.symm))
    have h3 : r + 1 ≠ l := fun h => hnot (Or.inl (Or.inr (Or.inl h.symm)))
    have h4 : r + 2 ≠ l := fun h => hnot (Or.inl (Or.inr (Or.inr h.symm)))
    simp [evenOp, h1, h2, h3, h4]

private lemma evenOp_cube_sub_id : BlockFilt 2 1 (matSub (matPow 1 evenOp 3) matId) := by
  have hE0 : BlockFilt 2 0 evenOp := by
    intro i j
    by_cases h1 : i = j + 1
    · exact ⟨0, by omega, by simp⟩
    · by_cases h2 : i = j
      · exact ⟨0, by omega, by simp⟩
      · by_cases h3 : i + 1 = j
        · by_cases hq : i / 2 = j / 2
          · exact ⟨0, by omega, by simp⟩
          · refine ⟨1, by omega, ?_⟩
            simp only [evenOp, h1, h2, h3, ↓reduceIte, pow_one]
            have hev : j % 2 = 0 := by omega
            exact ⟨((j / 2 : ℕ) : ℤ) * (2 * (j : ℤ) + 1), by
              have : (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) := by
                exact_mod_cast (show j = 2 * (j / 2) by omega)
              rw [this]; ring⟩
        · by_cases h4 : i + 2 = j
          · refine ⟨1, by omega, ?_⟩
            simp only [evenOp, h1, h2, h3, h4, ↓reduceIte, pow_one]
            rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
            · exact ⟨(t : ℤ) * (2 * (t : ℤ) - 1), by push_cast; ring⟩
            · exact ⟨(2 * (t : ℤ) + 1) * (t : ℤ), by push_cast; ring⟩
          · exact ⟨j / 2, by omega, by simp [evenOp, h1, h2, h3, h4]⟩
  refine blockFilt_of_superblock (by omega) upperBand_evenOp hE0 evenM2 evenJ2 ?_ ?_ ?_
  · intro i j
    simp only [matSub, superblockOp]
    by_cases hq : i / 2 = j / 2
    · refine ⟨1, by omega, ?_⟩
      simp only [hq, ↓reduceIte, pow_one]
      set q : ℕ := j / 2
      set ri : ℕ := i % 2
      set rj : ℕ := j % 2
      have hi : i = 2 * q + ri := by omega
      have hj : j = 2 * q + rj := by omega
      have hri : ri = 0 ∨ ri = 1 := by omega
      have hrj : rj = 0 ∨ rj = 1 := by omega
      rcases hri with hri | hri <;> rcases hrj with hrj | hrj <;>
        simp only [hri, hrj, evenM2, evenOp, hi, hj]
      · simp only [show 2 * q + 0 ≠ 2 * q + 0 + 1 by omega, ↓reduceIte, sub_zero]
        exact ⟨2 * (q : ℤ) ^ 2 + 2 * (q : ℤ) + 1, by push_cast; ring⟩
      · have hne1 : 2 * q + 0 ≠ 2 * q + 1 + 1 := by omega
        have hne2 : 2 * q + 0 ≠ 2 * q + 1 := by omega
        have heq3 : 2 * q + 0 + 1 = 2 * q + 1 := by omega
        simp only [hne1, hne2, if_false, if_true]
        exact ⟨4 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 1, by push_cast; ring⟩
      · have heq1 : 2 * q + 1 = 2 * q + 0 + 1 := by omega
        simp only [heq1, if_true, sub_self, dvd_zero]
      · simp only [show 2 * q + 1 ≠ 2 * q + 1 + 1 by omega, ↓reduceIte]
        exact ⟨2 * (q : ℤ) ^ 2 + 4 * (q : ℤ) + 2, by push_cast; ring⟩
    · simp only [hq, ↓reduceIte]
      by_cases hup : j / 2 < i / 2
      · exact ⟨0, by omega, by simp⟩
      · by_cases hdn1 : i / 2 + 1 = j / 2
        · refine ⟨2, by omega, ?_⟩
          set q : ℕ := j / 2
          have hqpos : 1 ≤ q := by omega
          set ri : ℕ := i % 2
          set rj : ℕ := j % 2
          have hi : i = 2 * (q - 1) + ri := by omega
          have hj : j = 2 * q + rj := by omega
          have hri : ri = 0 ∨ ri = 1 := by omega
          have hrj : rj = 0 ∨ rj = 1 := by omega
          simp only [hdn1, true_and]
          rcases hri with hri | hri <;> rcases hrj with hrj | hrj <;>
            simp only [hri, hrj, evenJ2, evenOp, hi, hj]
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            simp only [Nat.add_zero]
            rcases Nat.even_or_odd' q with ⟨u, hqu | hqu⟩
            · rw [hqu, if_neg (by omega), sub_zero]
              exact ⟨(u : ℤ) * (4 * (u : ℤ) - 1), by push_cast; ring⟩
            · rw [hqu, if_pos (by omega)]
              exact ⟨4 * (u : ℤ) ^ 2 + 3 * (u : ℤ), by push_cast; ring⟩
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            simp
          · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            simp only [Nat.add_zero]
            rcases Nat.even_or_odd' q with ⟨u, hqu | hqu⟩
            · rw [hqu, if_neg (by omega), sub_zero]
              exact ⟨(u : ℤ) * (8 * (u : ℤ) + 1), by push_cast; ring⟩
            · rw [hqu, if_pos (by omega)]
              exact ⟨8 * (u : ℤ) ^ 2 + 9 * (u : ℤ) + 2, by push_cast; ring⟩
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            rcases Nat.even_or_odd' q with ⟨u, hqu | hqu⟩
            · rw [hqu, if_neg (by omega), sub_zero]
              exact ⟨(u : ℤ) * (4 * (u : ℤ) + 1), by push_cast; ring⟩
            · rw [hqu, if_pos (by omega)]
              exact ⟨4 * (u : ℤ) ^ 2 + 5 * (u : ℤ) + 1, by push_cast; ring⟩
        · exact ⟨1 + j / 2, by omega, by
            simp [hdn1, evenOp, show i ≠ j + 1 by omega, show i ≠ j by omega,
              show i + 1 ≠ j by omega, show i + 2 ≠ j by omega]⟩
  · intro r c hr hc
    have hr2 : r = 0 ∨ r = 1 := by omega
    have hc2 : c = 0 ∨ c = 1 := by omega
    rcases hr2 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      norm_num [finMatPow, finMatMul, Finset.sum_range_succ, Finset.sum_range_zero, evenM2, matId]
  · intro r c hr hc
    have hr2 : r = 0 ∨ r = 1 := by omega
    have hc2 : c = 0 ∨ c = 1 := by omega
    rcases hr2 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      norm_num [superblockOff, finMatPow, finMatMul, Finset.sum_range_succ, Finset.sum_range_zero,
        evenM2, evenJ2, matId]

private lemma evenOp_dyadic (s : ℕ) :
    BlockFilt 2 (s + 1) (matSub (matPow 1 evenOp (3 * 2 ^ s)) matId) :=
  (blockFilt_dyadic_lift upperBand_evenOp evenOp_cube_sub_id s).1

/-- Row-0 boost for `evenOp`: `(2 : ℤ) ^ (s + 2) | (E^{3 * 2^s} - I)_{0, j}` for all `s >= 1` and
all `j : ℕ`, checked from the sole two scalars `(E^6 - I)_{0, 0} = 27912 = 8 * 3489` and
`(E^6 - I)_{0, 1} = 331080 = 8 * 41385`. -/
private lemma evenOp_row0_boost :
    ∀ s : ℕ, 1 ≤ s → ∀ j : ℕ, ((2 : ℤ) ^ (s + 2)) ∣ matSub (matPow 1 evenOp (3 * 2 ^ s)) matId 0 j
  | 0, hs, _ => by omega
  | 1, _, j => by
      have h6 : BlockFilt 2 2 (matSub (matPow 1 evenOp 6) matId) := by
        simpa using evenOp_dyadic 1
      rcases le_or_gt 2 j with hj | hj
      · exact blockFilt_dvd h6 0 j 3 (by omega)
      · have hj01 : j = 0 ∨ j = 1 := by omega
        -- Fast concrete 6-step evaluation of `(E^6)_{0, 0} = 27913` and `(E^6)_{0, 1} = 331080`.
        rcases hj01 with rfl | rfl
        · have hv : matPow 1 evenOp 6 0 0 = 27913 := by
            norm_num [matPow, matMulB, Finset.sum_range_succ, evenOp, matId]
          simp [matSub, hv, matId]
        · have hv : matPow 1 evenOp 6 0 1 = 331080 := by
            norm_num [matPow, matMulB, Finset.sum_range_succ, evenOp, matId]
          simp [matSub, hv, matId]
  | s + 2, _, j => by
      have ih := evenOp_row0_boost (s + 1) (by omega) j
      have hprev := evenOp_dyadic (s + 1)
      have heq : 3 * 2 ^ (s + 2) = 2 * (3 * 2 ^ (s + 1)) := by rw [pow_succ]; ring
      rw [heq, matPow_two_mul_sub_id upperBand_evenOp (3 * 2 ^ (s + 1))]
      refine dvd_add ?_ ?_
      · simp only [matScale]
        rw [show s + 2 + 2 = (s + 1 + 2) + 1 by omega, pow_succ']
        exact mul_dvd_mul_left 2 ih
      · have hsq : BlockFilt 2 (2 * (s + 2))
            (matMulB (1 * (3 * 2 ^ (s + 1))) (matSub (matPow 1 evenOp (3 * 2 ^ (s + 1))) matId)
              (matSub (matPow 1 evenOp (3 * 2 ^ (s + 1))) matId)) := by
          simpa [Nat.two_mul] using blockFilt_mulB hprev hprev
        exact blockFilt_dvd hsq 0 j (s + 4) (by omega)

/-! ### Section 4. Odd-index dyadic periodicity, Bala Conjectures 1--3, and the `8n + 7` shift -/

private lemma oddShiftTri_period (s m i : ℕ) (hs : 1 ≤ s) (hk : i / 4 ≤ s) :
    ((2 : ℤ) ^ (s - i / 4)) ∣
      ((oddShiftTri (m + 2 ^ (s + 1)) i : ℤ) - (oddShiftTri m i : ℤ)) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have hfilt := (oddOp_dyadic r).1
  have hact := oddOp_act (2 ^ (r + 2)) m i
  have hsub : (oddShiftTri (m + 2 ^ (r + 2)) i : ℤ) - (oddShiftTri m i : ℤ) =
      ∑ j ∈ Finset.range (m + 1),
        matSub (matPow 1 oddOp (2 ^ (r + 2))) matId i j * (oddShiftTri m j : ℤ) := by
    rw [hact]
    have hid : (oddShiftTri m i : ℤ) =
        ∑ j ∈ Finset.range (m + 1), matId i j * (oddShiftTri m j : ℤ) := by
      rcases le_or_gt i m with hle | hgt
      · rw [Finset.sum_eq_single i]
        · simp [matId]
        · intro j _ hne; simp [matId, Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [oddShiftTri_gt hgt, Nat.cast_zero, Finset.sum_eq_zero]
        intro j hj; rw [Finset.mem_range] at hj
        simp [matId, show i ≠ j by omega]
    conv_lhs => rhs; rw [hid]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; simp [matSub, sub_mul]
  rw [hsub]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_left (blockFilt_dvd hfilt i j (r + 1 - i / 4) (by omega)) _

private lemma oddShiftTri_zero_period (s m : ℕ) (hs : 1 ≤ s) :
    ((2 : ℤ) ^ s) ∣ ((oddShiftTri (m + 2 ^ (s + 1)) 0 : ℤ) - (oddShiftTri m 0 : ℤ)) := by
  simpa using oddShiftTri_period s m 0 hs (by omega)

private lemma oddShiftTri_zero_double (s m : ℕ) (hs : 1 ≤ s) :
    ((2 : ℤ) ^ (2 * s)) ∣
      (((oddShiftTri (m + 2 ^ (s + 2)) 0 : ℤ) - (oddShiftTri m 0 : ℤ)) -
        2 * ((oddShiftTri (m + 2 ^ (s + 1)) 0 : ℤ) - (oddShiftTri m 0 : ℤ))) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have hfilt := (oddOp_dyadic r).2
  have ha1 := oddOp_act (2 ^ (r + 3)) m 0
  have ha2 := oddOp_act (2 ^ (r + 2)) m 0
  have hid : (oddShiftTri m 0 : ℤ) =
      ∑ j ∈ Finset.range (m + 1), matId 0 j * (oddShiftTri m j : ℤ) := by
    rw [Finset.sum_eq_single 0]
    · simp [matId]
    · intro j _ hne; simp [matId, Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have heq : (((oddShiftTri (m + 2 ^ (r + 3)) 0 : ℤ) - (oddShiftTri m 0 : ℤ)) -
      2 * ((oddShiftTri (m + 2 ^ (r + 2)) 0 : ℤ) - (oddShiftTri m 0 : ℤ))) =
      ∑ j ∈ Finset.range (m + 1),
        matSub (matSub (matPow 1 oddOp (2 ^ (r + 3))) matId)
          (matScale 2 (matSub (matPow 1 oddOp (2 ^ (r + 2))) matId)) 0 j *
          (oddShiftTri m j : ℤ) := by
    rw [ha1, ha2]
    conv_lhs =>
      rw [show (oddShiftTri m 0 : ℤ) =
        ∑ j ∈ Finset.range (m + 1), matId 0 j * (oddShiftTri m j : ℤ) from hid]
    simp only [matSub, matScale, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [heq]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_left (blockFilt_dvd hfilt 0 j (2 * (r + 1)) (by omega)) _

private lemma four_pow_mul_oddShiftTri_period (s m k : ℕ) (hs : 1 ≤ s) :
    ((2 : ℤ) ^ (s + (if k = 0 then 0 else 2))) ∣
      (4 : ℤ) ^ k * ((oddShiftTri (m + 2 ^ (s + 1)) k : ℤ) - (oddShiftTri m k : ℤ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using oddShiftTri_zero_period s m hs
  · simp only [hk, ↓reduceIte]
    rw [show (4 : ℤ) ^ k = (2 : ℤ) ^ (2 * k) by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]]
    rcases le_or_gt (k / 4) s with hle | hgt
    · refine dvd_trans (pow_dvd_pow 2 (show s + 2 ≤ 2 * k + (s - k / 4) by omega)) ?_
      rw [pow_add]
      exact mul_dvd_mul_left _ (oddShiftTri_period s m k hs hle)
    · refine dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _

private lemma oddScaledPoly_dyadic_period (z : ℤ) (s m : ℕ) (hs : 1 ≤ s) :
    oddScaledPoly z (m + 2 ^ (s + 1)) ≡ oddScaledPoly z m [ZMOD (2 : ℤ) ^ s] := by
  refine Int.ModEq.symm ?_
  rw [Int.modEq_iff_dvd]
  unfold oddScaledPoly
  set w : ℤ := (z ^ 2 - 1) / 8
  set M : ℕ := m + 2 ^ (s + 1)
  have hmM : m ≤ M := Nat.le_add_right _ _
  have hext : ∑ k ∈ Finset.range (m + 1), (4 : ℤ) ^ k * w ^ k * (oddShiftTri m k : ℤ) =
      ∑ k ∈ Finset.range (M + 1), (4 : ℤ) ^ k * w ^ k * (oddShiftTri m k : ℤ) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hnot
    rw [Finset.mem_range] at hnot
    simp [oddShiftTri_gt (show m < k by omega)]
  rw [hext, ← mul_sub, ← Finset.sum_sub_distrib]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun k _ => ?_) z
  have hterm : (4 : ℤ) ^ k * w ^ k * (oddShiftTri M k : ℤ) -
      (4 : ℤ) ^ k * w ^ k * (oddShiftTri m k : ℤ) =
      w ^ k * ((4 : ℤ) ^ k * ((oddShiftTri M k : ℤ) - (oddShiftTri m k : ℤ))) := by ring
  rw [hterm]
  refine dvd_mul_of_dvd_right ?_ _
  exact dvd_trans (pow_dvd_pow 2 (by split_ifs <;> omega))
    (four_pow_mul_oddShiftTri_period s m k hs)

/-- Parity of `d_0(m)` and `d_1(m)`: period `4` with `d_0 mod 2 = [1, 1, 1, 0]` and
`d_1 mod 2 = [0, 1, 0, 1]`. -/
private lemma oddShiftTri_mod2 (m : ℕ) :
    oddShiftTri m 0 % 2 = (if m % 4 = 3 then 0 else 1) ∧
      oddShiftTri m 1 % 2 = (if m % 2 = 1 then 1 else 0) := by
  have hstep : ∀ q : ℕ,
      oddShiftTri (q + 4) 0 % 2 = oddShiftTri q 0 % 2 ∧
        oddShiftTri (q + 4) 1 % 2 = oddShiftTri q 1 % 2 := by
    intro q
    have h0 := oddShiftTri_period 1 q 0 le_rfl (by omega)
    have h1 := oddShiftTri_period 1 q 1 le_rfl (by omega)
    simp only [show 1 / 4 = 0 by omega, Nat.sub_zero, pow_one,
      show 2 ^ (1 + 1) = 4 by norm_num] at h0 h1
    omega
  have hred : ∀ q : ℕ,
      oddShiftTri q 0 % 2 = oddShiftTri (q % 4) 0 % 2 ∧
        oddShiftTri q 1 % 2 = oddShiftTri (q % 4) 1 % 2 := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
        rcases lt_or_ge q 4 with hlt | hge
        · simp [Nat.mod_eq_of_lt hlt]
        · obtain ⟨u, rfl⟩ : ∃ u, q = u + 4 := ⟨q - 4, by omega⟩
          have hs := hstep u
          have hi := ih u (by omega)
          have hm : (u + 4) % 4 = u % 4 := Nat.add_mod_right u 4
          rw [hm, hs.1, hs.2, hi.1, hi.2]
          exact ⟨rfl, rfl⟩
  rw [(hred m).1, (hred m).2]
  have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm4 with h | h | h | h
  · have h2 : m % 2 = 0 := by omega
    simp [h, h2, oddShiftTri]
  · have h2 : m % 2 = 1 := by omega
    simp [h, h2, oddShiftTri]
  · have h2 : m % 2 = 0 := by omega
    simp [h, h2, oddShiftTri]
  · have h2 : m % 2 = 1 := by omega
    simp [h, h2, oddShiftTri]

private lemma oddScaledPoly_odd_of_mod4_ne3 (z : ℤ) (hz : Odd z) {m : ℕ} (hm : m % 4 ≠ 3) :
    Odd (oddScaledPoly z m) := by
  have hev : (2 : ℤ) ∣ (oddScaledPoly z m - z * (oddShiftTri m 0 : ℤ)) := by
    unfold oddScaledPoly
    rw [Finset.sum_range_succ', mul_add]
    simp only [pow_zero, one_mul, add_sub_cancel_right]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun k _ => ?_) z
    rw [pow_succ (4 : ℤ)]
    exact ⟨2 * (4 : ℤ) ^ k * ((z ^ 2 - 1) / 8) ^ (k + 1) * (oddShiftTri m (k + 1) : ℤ), by ring⟩
  have hd0 : Odd (oddShiftTri m 0 : ℤ) := by
    have := (oddShiftTri_mod2 m).1
    rw [if_neg hm] at this
    exact Int.odd_iff.mpr (by omega)
  have hprod : Odd (z * (oddShiftTri m 0 : ℤ)) := hz.mul hd0
  rcases hev with ⟨q, hq⟩
  rcases hprod with ⟨r, hr⟩
  exact ⟨q + r, by linarith⟩

private lemma padicValNat_two_mul_odd (k u : ℕ) (hu : Odd u) :
    padicValNat 2 (2 ^ k * u) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : u ≠ 0 := by rcases hu with ⟨t, rfl⟩; omega
  rw [padicValNat.mul (by positivity) hne, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by rcases hu with ⟨t, rfl⟩; omega), add_zero]

private lemma padicValNat_expSinhPoly_odd_ne3 (z : ℤ) (hz : Odd z) {m : ℕ} (hm : m % 4 ≠ 3) :
    padicValNat 2 (expSinhPoly z (2 * m + 1)).natAbs = m := by
  rw [expSinhPoly_odd_eq_scaled z hz m, Int.natAbs_mul, Int.natAbs_pow,
    show Int.natAbs (2 : ℤ) = 2 from rfl]
  refine padicValNat_two_mul_odd m _ ?_
  exact Int.natAbs_odd.mpr (oddScaledPoly_odd_of_mod4_ne3 z hz hm)

private lemma padicValNat_a_odd_ne3 {m : ℕ} (hm : m % 4 ≠ 3) :
    padicValNat 2 (a (2 * m + 1)) = m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := mul_a_eq_expSinhPoly (n := 2 * m + 1) (by omega)
  have habs := congr_arg Int.natAbs hmul
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hval := padicValNat_expSinhPoly_odd_ne3 ((2 * m + 1 : ℕ) : ℤ) ⟨m, by push_cast; ring⟩ hm
  rw [← habs, padicValNat.mul (by omega) (Nat.ne_of_gt (a_pos (by omega))),
    padicValNat.eq_zero_of_not_dvd (by omega), zero_add] at hval
  exact hval

private lemma a_odd_div_eq_sum (m : ℕ) :
    ((a (2 * m + 1) / 2 ^ m : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (m + 1),
        (4 : ℤ) ^ k * ((((2 * m + 1 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ k * (oddShiftTri m k : ℤ) ∧
      2 ^ m ∣ a (2 * m + 1) := by
  set z : ℤ := ((2 * m + 1 : ℕ) : ℤ)
  have hz : Odd z := ⟨m, by simp [z]⟩
  have h1 := mul_a_eq_expSinhPoly (n := 2 * m + 1) (by omega)
  rw [expSinhPoly_odd_eq_scaled z hz m, oddScaledPoly, ← mul_assoc, mul_comm ((2 : ℤ) ^ m) z,
    mul_assoc] at h1
  have hzne : z ≠ 0 := by simp only [z]; positivity
  have h2 := mul_left_cancel₀ hzne h1
  have hdvd_z : ((2 : ℤ) ^ m) ∣ (a (2 * m + 1) : ℤ) := ⟨_, h2⟩
  have hdvd : 2 ^ m ∣ a (2 * m + 1) := by exact_mod_cast hdvd_z
  refine ⟨?_, hdvd⟩
  apply mul_left_cancel₀ (show ((2 : ℤ) ^ m) ≠ 0 by positivity)
  rw [← h2]
  exact_mod_cast Nat.mul_div_cancel' hdvd

/-- Exact modular computation of `oddShiftTri m k mod 32` for `m <= 31` via a 16-entry state
(since `oddShiftTri m k = 0` for `k > m`, and `(k+1)(k+2)/2` is divisible by `16` at
`k = 30, 31`). -/
private def dMod32Step (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((if 0 < k then v (k - 1) else 0) +
    (1 + 2 * k * (k + 1)) * v k +
    2 * (k + 1) ^ 2 * v (k + 1) +
    (k + 1) * (k + 2) / 2 * v (k + 2)) % 32

private lemma oddShiftTri_mod32_step (m : ℕ) :
    ∀ k : ℕ, oddShiftTri (m + 1) k % 32 = dMod32Step (fun j => oddShiftTri m j % 32) k := by
  intro k
  simp only [oddShiftTri, dMod32Step]
  have h0 : (if 0 < k then oddShiftTri m (k - 1) else 0) % 32 =
      (if 0 < k then oddShiftTri m (k - 1) % 32 else 0) % 32 := by
    split_ifs <;> simp
  conv_lhs =>
    rw [Nat.add_mod, Nat.add_mod (a := _ + _), Nat.add_mod (a := if 0 < k then _ else 0), h0,
      Nat.mul_mod (1 + 2 * k * (k + 1)), Nat.mul_mod (2 * (k + 1) ^ 2),
      Nat.mul_mod ((k + 1) * (k + 2) / 2)]
  conv_rhs =>
    rw [Nat.add_mod, Nat.add_mod (a := _ + _), Nat.add_mod (a := if 0 < k then _ else 0),
      Nat.mul_mod (1 + 2 * k * (k + 1)), Nat.mul_mod (2 * (k + 1) ^ 2),
      Nat.mul_mod ((k + 1) * (k + 2) / 2)]
  simp

private def dNextRow (M k prev : ℕ) : List ℕ → List ℕ
  | [] => if prev = 0 then [] else [prev % M]
  | x :: rest =>
      ((prev + (1 + 2 * k * (k + 1)) * x +
        2 * (k + 1) * (k + 1) * rest.getD 0 0 +
        (k + 1) * (k + 2) / 2 * rest.getD 1 0) % M) :: dNextRow M (k + 1) x rest

private lemma dNextRow_getD (M : ℕ) :
    ∀ (k prev : ℕ) (L : List ℕ) (i : ℕ),
      (dNextRow M k prev L).getD i 0 =
        ((if i = 0 then prev else L.getD (i - 1) 0) +
          (1 + 2 * (k + i) * (k + i + 1)) * L.getD i 0 +
          2 * (k + i + 1) * (k + i + 1) * L.getD (i + 1) 0 +
          (k + i + 1) * (k + i + 2) / 2 * L.getD (i + 2) 0) % M
  | k, prev, [], 0 => by
      simp only [dNextRow, ↓reduceIte, List.getD_nil, mul_zero, add_zero]
      split_ifs with h
      · simp [h]
      · simp [List.getD]
  | k, prev, [], i + 1 => by
      simp only [dNextRow, Nat.add_one_ne_zero, ↓reduceIte, List.getD_nil, mul_zero, add_zero,
        Nat.zero_mod]
      split_ifs <;> simp [List.getD]
  | k, prev, x :: rest, 0 => by
      simp [dNextRow, List.getD]
  | k, prev, x :: rest, i + 1 => by
      rw [dNextRow]
      change (dNextRow M (k + 1) x rest).getD i 0 = _
      rw [dNextRow_getD M (k + 1) x rest i, show k + 1 + i = k + (i + 1) by omega]
      cases i <;> simp [List.getD]

private def dIterRow (M : ℕ) : ℕ → List ℕ → List ℕ
  | 0, L => L
  | n + 1, L => dIterRow M n (dNextRow M 0 0 L)

private lemma oddShiftTri_zero_getD (M j : ℕ) (hM : 1 < M) :
    oddShiftTri 0 j % M = ([1] : List ℕ).getD j 0 := by
  cases j with
  | zero => simp [oddShiftTri, List.getD, Nat.mod_eq_of_lt hM]
  | succ u => simp [oddShiftTri, List.getD]

private lemma dNextRow_oddShiftTri (M m : ℕ) (L : List ℕ)
    (hL : ∀ j, oddShiftTri m j % M = L.getD j 0) (j : ℕ) :
    oddShiftTri (m + 1) j % M = (dNextRow M 0 0 L).getD j 0 := by
  rw [dNextRow_getD M 0 0 L j, zero_add, oddShiftTri]
  have hmul : ∀ c x y : ℕ, x % M = y → c * x % M = c * y % M := by
    intro c x y h; rw [Nat.mul_mod c x, h, Nat.mul_mod c y, ← h, Nat.mod_mod, h]
  have h0 : (if 0 < j then oddShiftTri m (j - 1) else 0) % M =
      (if j = 0 then 0 else L.getD (j - 1) 0) % M := by
    cases j with
    | zero => simp
    | succ u => simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Nat.add_one_ne_zero,
        ← hL u, Nat.mod_mod]
  have h1 := hmul (1 + 2 * j * (j + 1)) _ _ (hL j)
  have h2 : 2 * (j + 1) ^ 2 * oddShiftTri m (j + 1) % M =
      2 * (j + 1) * (j + 1) * L.getD (j + 1) 0 % M := by
    rw [show 2 * (j + 1) ^ 2 = 2 * (j + 1) * (j + 1) by ring]
    exact hmul _ _ _ (hL (j + 1))
  have h3 := hmul ((j + 1) * (j + 2) / 2) _ _ (hL (j + 2))
  rw [Nat.add_mod, Nat.add_mod (_ + _), Nat.add_mod (if 0 < j then _ else _),
    h0, h1, h2, h3]
  simp [Nat.add_mod]

private lemma dIterRow_oddShiftTri (M : ℕ) :
    ∀ (n m : ℕ) (L : List ℕ), (∀ j, oddShiftTri m j % M = L.getD j 0) →
      ∀ j, oddShiftTri (m + n) j % M = (dIterRow M n L).getD j 0
  | 0, m, L, hL => by simpa [dIterRow] using hL
  | n + 1, m, L, hL => by
      simpa [dIterRow, show m + (n + 1) = (m + 1) + n by omega] using
        dIterRow_oddShiftTri M n (m + 1) (dNextRow M 0 0 L)
          (dNextRow_oddShiftTri M m L hL)

private lemma d0_mod32_fn (m : ℕ) (hm : m < 32) :
    oddShiftTri m 0 % 32 =
      ([1, 1, 3, 16, 21, 23, 25, 0, 1, 29, 15, 8, 29, 11, 29, 24,
        1, 25, 27, 0, 5, 31, 1, 16, 1, 21, 7, 24, 13, 19, 5, 8] : List ℕ).getD m 0 := by
  have h0 : ∀ j, oddShiftTri 0 j % 32 = ([1] : List ℕ).getD j 0 :=
    fun j => oddShiftTri_zero_getD 32 j (by omega)
  have h8 : ∀ j, oddShiftTri 8 j % 32 =
      [1, 16, 28, 24, 30, 16, 20, 24, 1].getD j 0 := by
    have hr : dIterRow 32 8 [1] =
      [1, 16, 28, 24, 30, 16, 20, 24, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 32 8 0 [1] h0 j
  have h16 : ∀ j, oddShiftTri 16 j % 32 =
      [1, 0, 24, 16, 12, 0, 24, 16, 6, 0, 8, 16, 12, 0, 8, 16, 1].getD j 0 := by
    have hr : dIterRow 32 8
      [1, 16, 28, 24, 30, 16, 20, 24, 1] =
      [1, 0, 24, 16, 12, 0, 24, 16, 6, 0, 8, 16, 12, 0, 8, 16, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 32 8 8 _ h8 j
  have h24 : ∀ j, oddShiftTri 24 j % 32 =
      [1, 16, 20, 8, 10, 16, 12, 8, 15, 0, 8, 16, 12, 0, 24, 16, 15, 16, 4, 8,
       10, 16, 28, 8, 1].getD j 0 := by
    have hr : dIterRow 32 8
      [1, 0, 24, 16, 12, 0, 24, 16, 6, 0, 8, 16, 12, 0, 8, 16, 1] =
      [1, 16, 20, 8, 10, 16, 12, 8, 15, 0, 8, 16, 12, 0, 24, 16, 15, 16, 4, 8,
       10, 16, 28, 8, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 32 8 16 _ h16 j
  rcases lt_or_ge m 8 with c1 | c1
  · obtain ⟨r, rfl⟩ : ∃ r, m = 0 + r := ⟨m, by omega⟩
    have hr : r < 8 := by omega
    interval_cases r <;> exact dIterRow_oddShiftTri 32 _ 0 _ h0 0
  · rcases lt_or_ge m 16 with c2 | c2
    · obtain ⟨r, rfl⟩ : ∃ r, m = 8 + r := ⟨m - 8, by omega⟩
      have hr : r < 8 := by omega
      interval_cases r <;> exact dIterRow_oddShiftTri 32 _ 8 _ h8 0
    · rcases lt_or_ge m 24 with c3 | c3
      · obtain ⟨r, rfl⟩ : ∃ r, m = 16 + r := ⟨m - 16, by omega⟩
        have hr : r < 8 := by omega
        interval_cases r <;> exact dIterRow_oddShiftTri 32 _ 16 _ h16 0
      · obtain ⟨r, rfl⟩ : ∃ r, m = 24 + r := ⟨m - 24, by omega⟩
        have hr : r < 8 := by omega
        interval_cases r <;> exact dIterRow_oddShiftTri 32 _ 24 _ h24 0

private lemma d1_mod4_values (m : ℕ) :
    oddShiftTri m 1 % 4 =
      match m % 8 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 2 | _ => 3 := by
  have hper : ∀ q : ℕ, oddShiftTri (q + 8) 1 % 4 = oddShiftTri q 1 % 4 := by
    intro q
    have h := oddShiftTri_period 2 q 1 (by omega) (by omega)
    simp only [show 1 / 4 = 0 by omega, Nat.sub_zero, show 2 ^ (2 + 1) = 8 by norm_num,
      show (2 : ℤ) ^ 2 = 4 by norm_num] at h
    omega
  have hred : ∀ q : ℕ, oddShiftTri q 1 % 4 = oddShiftTri (q % 8) 1 % 4 := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
        rcases lt_or_ge q 8 with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]
        · obtain ⟨u, rfl⟩ : ∃ u, q = u + 8 := ⟨q - 8, by omega⟩
          rw [Nat.add_mod_right, hper u, ih u (by omega)]
  have h0 : ∀ j, oddShiftTri 0 j % 4 = ([1] : List ℕ).getD j 0 :=
    fun j => oddShiftTri_zero_getD 4 j (by omega)
  rw [hred m]
  obtain ⟨r, heqr⟩ : ∃ r, m % 8 = 0 + r := ⟨m % 8, by omega⟩
  have hr : r < 8 := by have hlt : m % 8 < 8 := Nat.mod_lt m (by omega); omega
  rw [heqr]
  interval_cases r <;> exact dIterRow_oddShiftTri 4 _ 0 _ h0 1

private lemma odd_part_mod16 (n : ℕ) :
    (a (8 * n + 1) / 2 ^ (4 * n)) % 16 =
        (if n % 2 = 0 then 1 else if n % 4 = 1 then 5 else 13) ∧
      (a (8 * n + 3) / 2 ^ (4 * n + 1)) % 16 = oddPart8n3Mod16 n ∧
      (a (8 * n + 5) / 2 ^ (4 * n + 2)) % 16 = oddPart8n5Mod16 n := by
  have hmod16 : ∀ m : ℕ,
      ((a (2 * m + 1) / 2 ^ m) % 16 : ℕ) =
        (oddShiftTri m 0 % 16 + 4 * ((m * (m + 1) / 2) % 4) * (oddShiftTri m 1 % 4)) % 16 := by
    intro m
    have hsum := (a_odd_div_eq_sum m).1
    have hw : (((2 * m + 1 : ℕ) : ℤ) ^ 2 - 1) / 8 = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
      have hev : 2 ∣ m * (m + 1) := by
        rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
        · exact ⟨t * (2 * t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      rcases hev with ⟨q, hq⟩
      have h1 : ((2 * m + 1 : ℕ) : ℤ) ^ 2 - 1 = (q : ℤ) * 8 := by
        have : ((m * (m + 1) : ℕ) : ℤ) = ((2 * q : ℕ) : ℤ) := by rw [hq]
        push_cast at this ⊢; linarith
      rw [hq, Nat.mul_div_cancel_left q (by omega), h1, Int.mul_ediv_cancel _ (by norm_num)]
    rw [hw] at hsum
    have h16 : (16 : ℤ) ∣ (((a (2 * m + 1) / 2 ^ m : ℕ) : ℤ) -
        ((oddShiftTri m 0 : ℤ) +
          4 * ((m * (m + 1) / 2 : ℕ) : ℤ) * (oddShiftTri m 1 : ℤ))) := by
      rw [hsum]
      cases m with
      | zero =>
          simp [oddShiftTri]
      | succ u =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_zero,
            pow_one, pow_one, one_mul, one_mul,
            show ∀ (S A B : ℤ), (S + A + B) - (B + A) = S from fun _ _ _ => by ring]
          refine Finset.dvd_sum fun k _ => ?_
          rw [pow_add (4 : ℤ) k 2]
          exact ⟨(4 : ℤ) ^ k * (((u + 1) * (u + 2) / 2 : ℕ) : ℤ) ^ (k + 2) *
            (oddShiftTri (u + 1) (k + 2) : ℤ), by ring⟩
    have hnat : (a (2 * m + 1) / 2 ^ m) % 16 =
        (oddShiftTri m 0 + 4 * (m * (m + 1) / 2) * oddShiftTri m 1) % 16 := by
      have h16' : (16 : ℤ) ∣ (((a (2 * m + 1) / 2 ^ m : ℕ) : ℤ) -
          ((oddShiftTri m 0 + 4 * (m * (m + 1) / 2) * oddShiftTri m 1 : ℕ) : ℤ)) := by
        simpa [Nat.cast_add, Nat.cast_mul] using h16
      omega
    rw [hnat]
    have h4 : (4 * (m * (m + 1) / 2) * oddShiftTri m 1) % 16 =
        (4 * ((m * (m + 1) / 2) % 4) * (oddShiftTri m 1 % 4)) % 16 := by
      have ha : m * (m + 1) / 2 = 4 * ((m * (m + 1) / 2) / 4) + (m * (m + 1) / 2) % 4 :=
        (Nat.div_add_mod _ 4).symm
      have hb : oddShiftTri m 1 = 4 * (oddShiftTri m 1 / 4) + oddShiftTri m 1 % 4 :=
        (Nat.div_add_mod _ 4).symm
      set qa := (m * (m + 1) / 2) / 4; set ra := (m * (m + 1) / 2) % 4
      set qb := oddShiftTri m 1 / 4; set rb := oddShiftTri m 1 % 4
      have : 4 * (4 * qa + ra) * (4 * qb + rb) =
          16 * (4 * qa * qb + qa * rb + ra * qb) + 4 * ra * rb := by ring
      rw [ha, hb, this, Nat.mul_add_mod]
    omega
  have hd0_per : ∀ m : ℕ, oddShiftTri m 0 % 16 = oddShiftTri (m % 32) 0 % 16 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        rcases lt_or_ge m 32 with hlt | hge
        · simp [Nat.mod_eq_of_lt hlt]
        · obtain ⟨u, rfl⟩ : ∃ u, m = u + 32 := ⟨m - 32, by omega⟩
          have hp := oddShiftTri_zero_period 4 u (by omega)
          simp only [show 2 ^ (4 + 1) = 32 by norm_num,
            show (2 : ℤ) ^ 4 = 16 by norm_num] at hp
          rw [Nat.add_mod_right, show oddShiftTri (u + 32) 0 % 16 = oddShiftTri u 0 % 16 by omega,
            ih u (by omega)]
  have hw_mod4 : ∀ m : ℕ, (m * (m + 1) / 2) % 4 = ((m % 8) * (m % 8 + 1) / 2) % 4 := by
    intro m
    set q := m / 8; set r := m % 8
    have hm : m = 8 * q + r := (Nat.div_add_mod m 8).symm
    have h1 : (8 * q + r) * (8 * q + r + 1) =
        2 * (4 * (8 * q * q + 2 * q * r + q)) + r * (r + 1) := by ring
    rw [hm, h1, Nat.mul_add_div (by omega), Nat.mul_add_mod]
  set r := n % 8
  have hr : r < 8 := Nat.mod_lt n (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hmod16 (4 * n)
    rw [show 2 * (4 * n) + 1 = 8 * n + 1 by omega] at h1
    rw [h1, hd0_per (4 * n), d1_mod4_values (4 * n), hw_mod4 (4 * n),
      show (4 * n) % 32 = 4 * r by omega, show (4 * n) % 8 = (4 * r) % 8 by omega,
      show n % 2 = r % 2 by omega, show n % 4 = r % 4 by omega]
    rw [show oddShiftTri (4 * r) 0 % 16 = (oddShiftTri (4 * r) 0 % 32) % 16 by omega,
      d0_mod32_fn (4 * r) (by omega)]
    interval_cases r <;> norm_num [List.getD]
  · have h1 := hmod16 (4 * n + 1)
    rw [show 2 * (4 * n + 1) + 1 = 8 * n + 3 by omega] at h1
    rw [h1, hd0_per (4 * n + 1), d1_mod4_values (4 * n + 1), hw_mod4 (4 * n + 1),
      show (4 * n + 1) % 32 = 4 * r + 1 by omega,
      show (4 * n + 1) % 8 = (4 * r + 1) % 8 by omega]
    unfold oddPart8n3Mod16
    change _ = match r with
      | 0 => 5 | 1 => 3 | 2 => 1 | 3 => 7 | 4 => 13 | 5 => 11 | 6 => 9 | _ => 15
    rw [show oddShiftTri (4 * r + 1) 0 % 16 = (oddShiftTri (4 * r + 1) 0 % 32) % 16 by omega,
      d0_mod32_fn (4 * r + 1) (by omega)]
    interval_cases r <;> norm_num [List.getD]
  · have h1 := hmod16 (4 * n + 2)
    rw [show 2 * (4 * n + 2) + 1 = 8 * n + 5 by omega] at h1
    rw [h1, hd0_per (4 * n + 2), d1_mod4_values (4 * n + 2), hw_mod4 (4 * n + 2),
      show (4 * n + 2) % 32 = 4 * r + 2 by omega,
      show (4 * n + 2) % 8 = (4 * r + 2) % 8 by omega]
    unfold oddPart8n5Mod16
    change _ = match r with
      | 0 => 11 | 1 => 1 | 2 => 7 | 3 => 5 | 4 => 3 | 5 => 9 | 6 => 15 | _ => 13
    rw [show oddShiftTri (4 * r + 2) 0 % 16 = (oddShiftTri (4 * r + 2) 0 % 32) % 16 by omega,
      d0_mod32_fn (4 * r + 2) (by omega)]
    interval_cases r <;> norm_num [List.getD]

/-- Exact `d_0(4n + 3) ≡ 0 (mod 8)` for all `n : ℕ`, giving `v_2(P_{8n+7}(z)) = 4n + 5` whenever
`z ≡ 3, 5 (mod 8)` and `2^{4n+6} | a(8n + 7)`. -/
private lemma d0_4n3_mod8 (n : ℕ) : oddShiftTri (4 * n + 3) 0 % 8 = 0 := by
  have hred : ∀ q : ℕ, oddShiftTri q 0 % 8 = oddShiftTri (q % 16) 0 % 8 := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
        rcases lt_or_ge q 16 with hlt | hge
        · simp [Nat.mod_eq_of_lt hlt]
        · obtain ⟨u, rfl⟩ : ∃ u, q = u + 16 := ⟨q - 16, by omega⟩
          have hp := oddShiftTri_zero_period 3 u (by omega)
          simp only [show 2 ^ (3 + 1) = 16 by norm_num,
            show (2 : ℤ) ^ 3 = 8 by norm_num] at hp
          rw [Nat.add_mod_right, show oddShiftTri (u + 16) 0 % 8 = oddShiftTri u 0 % 8 by omega,
            ih u (by omega)]
  rw [hred (4 * n + 3)]
  set r := n % 4
  have hr : r < 4 := Nat.mod_lt n (by omega)
  rw [show (4 * n + 3) % 16 = 4 * r + 3 by omega,
    show oddShiftTri (4 * r + 3) 0 % 8 = (oddShiftTri (4 * r + 3) 0 % 32) % 8 by omega,
    d0_mod32_fn (4 * r + 3) (by omega)]
  interval_cases r <;> norm_num [List.getD]

private lemma padicValNat_expSinhPoly_8n7_35 (z : ℤ) (hz : z % 8 = 3 ∨ z % 8 = 5) (n : ℕ) :
    padicValNat 2 (expSinhPoly z (8 * n + 7)).natAbs = 4 * n + 5 := by
  have hzodd : Odd z := Int.odd_iff.mpr (by omega)
  have hw_odd : ((z ^ 2 - 1) / 8) % 2 = 1 := by
    set q : ℤ := z / 8
    rcases hz with h3 | h5
    · have hzeq : z = 8 * q + 3 := by omega
      have h1 : z ^ 2 - 1 = (8 * q ^ 2 + 6 * q + 1) * 8 := by rw [hzeq]; ring
      rw [h1, Int.mul_ediv_cancel _ (by norm_num)]; omega
    · have hzeq : z = 8 * q + 5 := by omega
      have h1 : z ^ 2 - 1 = (8 * q ^ 2 + 10 * q + 3) * 8 := by rw [hzeq]; ring
      rw [h1, Int.mul_ediv_cancel _ (by norm_num)]; omega
  have hmod8 : oddScaledPoly z (4 * n + 3) % 8 = 4 := by
    unfold oddScaledPoly
    set w : ℤ := (z ^ 2 - 1) / 8
    have hsplit : ∑ k ∈ Finset.range (4 * n + 3 + 1),
        (4 : ℤ) ^ k * w ^ k * (oddShiftTri (4 * n + 3) k : ℤ) =
        (oddShiftTri (4 * n + 3) 0 : ℤ) + 4 * w * (oddShiftTri (4 * n + 3) 1 : ℤ) +
          8 * ∑ k ∈ Finset.range (4 * n + 2),
            2 * (4 : ℤ) ^ k * w ^ (k + 2) * (oddShiftTri (4 * n + 3) (k + 2) : ℤ) := by
      rw [show 4 * n + 3 + 1 = (4 * n + 2) + 1 + 1 by omega,
        Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum,
        pow_zero, pow_zero, pow_one, pow_one, one_mul, one_mul]
      have : ∀ k, (4 : ℤ) ^ (k + 1 + 1) * w ^ (k + 1 + 1) *
          (oddShiftTri (4 * n + 3) (k + 1 + 1) : ℤ) =
          8 * (2 * (4 : ℤ) ^ k * w ^ (k + 2) * (oddShiftTri (4 * n + 3) (k + 2) : ℤ)) := by
        intro k; rw [show k + 1 + 1 = k + 2 by omega, pow_add (4 : ℤ) k 2]; ring
      simp_rw [this]; ring
    rw [hsplit]
    have hd0 : (oddShiftTri (4 * n + 3) 0 : ℤ) % 8 = 0 := by
      exact_mod_cast d0_4n3_mod8 n
    have hd1 : (oddShiftTri (4 * n + 3) 1 : ℤ) % 2 = 1 := by
      have := (oddShiftTri_mod2 (4 * n + 3)).2
      simp only [show (4 * n + 3) % 2 = 1 by omega, ↓reduceIte] at this
      omega
    have h4 : (4 * w * (oddShiftTri (4 * n + 3) 1 : ℤ)) % 8 = 4 := by
      have hwd : (w * (oddShiftTri (4 * n + 3) 1 : ℤ)) % 2 = 1 := by
        rw [Int.mul_emod, hw_odd, hd1]; norm_num
      rw [mul_assoc]; omega
    have hsum8 : ((oddShiftTri (4 * n + 3) 0 : ℤ) + 4 * w * (oddShiftTri (4 * n + 3) 1 : ℤ) +
        8 * ∑ k ∈ Finset.range (4 * n + 2),
          2 * (4 : ℤ) ^ k * w ^ (k + 2) * (oddShiftTri (4 * n + 3) (k + 2) : ℤ)) % 8 = 4 := by
      omega
    rw [Int.mul_emod, hsum8]
    rcases hz with h3 | h5 <;> [rw [h3]; rw [h5]] <;> norm_num
  obtain ⟨u, hu, huodd⟩ : ∃ u : ℕ, (oddScaledPoly z (4 * n + 3)).natAbs = 4 * u ∧ Odd u := by
    have h4dvd : (4 : ℤ) ∣ oddScaledPoly z (4 * n + 3) := by omega
    have h8not : ¬((8 : ℤ) ∣ oddScaledPoly z (4 * n + 3)) := by omega
    have h4n : 4 ∣ (oddScaledPoly z (4 * n + 3)).natAbs := Int.natCast_dvd.mp h4dvd
    rcases h4n with ⟨u, hu⟩
    refine ⟨u, hu, Nat.odd_iff.mpr ?_⟩
    by_contra hne
    apply h8not
    exact Int.natCast_dvd.mpr ⟨u / 2, by omega⟩
  rw [show 8 * n + 7 = 2 * (4 * n + 3) + 1 by omega,
    expSinhPoly_odd_eq_scaled z hzodd (4 * n + 3), Int.natAbs_mul, Int.natAbs_pow,
    show Int.natAbs (2 : ℤ) = 2 from rfl, hu,
    show 2 ^ (4 * n + 3) * (4 * u) = 2 ^ (4 * n + 5) * u by ring]
  exact padicValNat_two_mul_odd (4 * n + 5) u huodd

/-- Rescaled quotient `F_7(n) = a(8n + 7) / 2^{4n+6}` and its universal dyadic derivative law
`F_7(n + 2^{s+1}) - F_7(n) ≡ 2^s (mod 2^{s+1})` for all `s >= 1, n >= 0`. -/
private def oddBranch7Quot (n : ℕ) : ℕ :=
  a (8 * n + 7) / 2 ^ (4 * n + 6)

private lemma oddBranch7_dvd_and_pos (n : ℕ) :
    2 ^ (4 * n + 6) ∣ a (8 * n + 7) ∧ 0 < oddBranch7Quot n := by
  have ⟨hsum, hdvd⟩ := a_odd_div_eq_sum (4 * n + 3)
  rw [show 2 * (4 * n + 3) + 1 = 8 * n + 7 by omega] at hsum hdvd
  set w : ℤ := (((8 * n + 7 : ℕ) : ℤ) ^ 2 - 1) / 8
  have hw : w = 2 * (4 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 3) := by
    have : ((8 * n + 7 : ℕ) : ℤ) ^ 2 - 1 = (2 * (4 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 3)) * 8 := by
      push_cast; ring
    change (((8 * n + 7 : ℕ) : ℤ) ^ 2 - 1) / 8 = _
    rw [this, Int.mul_ediv_cancel _ (by norm_num)]
  have h8 : (8 : ℤ) ∣ ((a (8 * n + 7) / 2 ^ (4 * n + 3) : ℕ) : ℤ) := by
    rw [hsum, Finset.sum_range_succ']
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun k _ => ?_
      have h41 : (4 : ℤ) ^ (k + 1) = (4 : ℤ) ^ k * 4 := pow_succ (4 : ℤ) k
      have hw1 : w ^ (k + 1) = w ^ k * (2 * (4 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 3)) := by
        rw [pow_succ, hw]
      rw [h41, hw1]
      exact ⟨(4 : ℤ) ^ k * w ^ k * (4 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 3) *
        (oddShiftTri (4 * n + 3) (k + 1) : ℤ), by ring⟩
    · simp only [pow_zero, one_mul]
      have := d0_4n3_mod8 n
      exact_mod_cast Nat.dvd_of_mod_eq_zero this
  have h8n : 8 ∣ a (8 * n + 7) / 2 ^ (4 * n + 3) := by exact_mod_cast h8
  rcases h8n with ⟨q, hq⟩
  have hfull : a (8 * n + 7) = 2 ^ (4 * n + 6) * q := by
    have := Nat.mul_div_cancel' hdvd
    rw [hq] at this
    linarith [show 2 ^ (4 * n + 3) * (8 * q) = 2 ^ (4 * n + 6) * q by ring]
  refine ⟨⟨q, hfull⟩, ?_⟩
  unfold oddBranch7Quot
  rw [hfull, Nat.mul_div_cancel_left q (by positivity)]
  have hap : 0 < a (8 * n + 7) := a_pos (by omega)
  by_contra hq0
  have : q = 0 := by omega
  simp [this] at hfull; omega

private lemma d0_4n3_dyadic_shift :
    ∀ r : ℕ, 3 ≤ r → ∀ n : ℕ,
      ((oddShiftTri (4 * n + 3 + 2 ^ (r + 1)) 0 : ℤ) - (oddShiftTri (4 * n + 3) 0 : ℤ)) ≡
        (2 : ℤ) ^ (r + 1) [ZMOD (2 : ℤ) ^ (r + 2)] := by
  intro r hr
  obtain ⟨u, rfl⟩ : ∃ u, r = u + 3 := ⟨r - 3, by omega⟩
  clear hr
  induction u with
  | zero =>
      -- Base `r = 3`: `d_0(4n + 19) - d_0(4n + 3) ≡ 16 (mod 32)` has period `4` in `n`.
      have hper : ∀ m : ℕ,
          ((oddShiftTri (m + 16 + 16) 0 : ℤ) - (oddShiftTri (m + 16) 0 : ℤ)) % 32 =
            ((oddShiftTri (m + 16) 0 : ℤ) - (oddShiftTri m 0 : ℤ)) % 32 := by
        intro m
        have hd := oddShiftTri_zero_double 3 m (by omega)
        simp only [show 2 ^ (3 + 2) = 32 by norm_num, show 2 ^ (3 + 1) = 16 by norm_num,
          show (2 : ℤ) ^ (2 * 3) = 64 by norm_num, show m + 16 + 16 = m + 32 by omega] at hd ⊢
        omega
      have hred : ∀ n : ℕ,
          ((oddShiftTri (4 * n + 3 + 16) 0 : ℤ) - (oddShiftTri (4 * n + 3) 0 : ℤ)) % 32 =
            ((oddShiftTri (4 * (n % 4) + 3 + 16) 0 : ℤ) -
              (oddShiftTri (4 * (n % 4) + 3) 0 : ℤ)) % 32 := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
            rcases lt_or_ge n 4 with hlt | hge
            · rw [Nat.mod_eq_of_lt hlt]
            · obtain ⟨q, rfl⟩ : ∃ q, n = q + 4 := ⟨n - 4, by omega⟩
              have h1 := hper (4 * q + 3)
              rw [show 4 * (q + 4) + 3 = 4 * q + 3 + 16 by omega, h1,
                Nat.add_mod_right, ih q (by omega)]
      intro n
      simp only [Nat.zero_add, show 2 ^ (3 + 1) = 16 by norm_num,
        show (2 : ℤ) ^ (3 + 1) = 16 by norm_num, show (2 : ℤ) ^ (3 + 2) = 32 by norm_num]
      have mod32_cast : ∀ a b : ℕ, ((a : ℤ) - (b : ℤ)) % 32 =
          (((a % 32 : ℕ) : ℤ) - ((b % 32 : ℕ) : ℤ)) % 32 := fun a b => by omega
      rw [Int.ModEq, hred n, mod32_cast]
      set c := n % 4
      have hc : c < 4 := Nat.mod_lt n (by omega)
      rw [d0_mod32_fn (4 * c + 3 + 16) (by omega), d0_mod32_fn (4 * c + 3) (by omega)]
      interval_cases c <;> norm_num [List.getD]
  | succ u ih =>
      intro n
      have hprev := ih n
      have hdbl := oddShiftTri_zero_double (u + 3) (4 * n + 3) (by omega)
      have hdvd : ((2 : ℤ) ^ (u + 6)) ∣
          (((oddShiftTri (4 * n + 3 + 2 ^ (u + 5)) 0 : ℤ) - (oddShiftTri (4 * n + 3) 0 : ℤ)) -
            2 * ((oddShiftTri (4 * n + 3 + 2 ^ (u + 4)) 0 : ℤ) -
              (oddShiftTri (4 * n + 3) 0 : ℤ))) :=
        dvd_trans (pow_dvd_pow 2 (show u + 6 ≤ 2 * (u + 3) by omega))
          (by simpa [show u + 3 + 2 = u + 5 by omega, show u + 3 + 1 = u + 4 by omega] using hdbl)
      have hprev' : ((2 : ℤ) ^ (u + 5)) ∣
          (((oddShiftTri (4 * n + 3 + 2 ^ (u + 4)) 0 : ℤ) - (oddShiftTri (4 * n + 3) 0 : ℤ)) -
            (2 : ℤ) ^ (u + 4)) := by
        simpa [Int.modEq_iff_dvd, show u + 3 + 1 = u + 4 by omega,
          show u + 3 + 2 = u + 5 by omega] using hprev.symm
      have h2prev : ((2 : ℤ) ^ (u + 6)) ∣
          (2 * ((oddShiftTri (4 * n + 3 + 2 ^ (u + 4)) 0 : ℤ) -
            (oddShiftTri (4 * n + 3) 0 : ℤ)) - (2 : ℤ) ^ (u + 5)) := by
        rcases hprev' with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have h6 : (2 : ℤ) ^ (u + 6) = 2 * (2 : ℤ) ^ (u + 5) := by rw [pow_succ']
        have h5 : (2 : ℤ) ^ (u + 5) = 2 * (2 : ℤ) ^ (u + 4) := by rw [pow_succ']
        set d : ℤ := (oddShiftTri (4 * n + 3 + 2 ^ (u + 4)) 0 : ℤ) -
          (oddShiftTri (4 * n + 3) 0 : ℤ)
        calc
          2 * d - (2 : ℤ) ^ (u + 5) = 2 * (d - (2 : ℤ) ^ (u + 4)) := by rw [h5]; ring
          _ = (2 : ℤ) ^ (u + 6) * q := by rw [hq, h6]; ring
      have htot := dvd_add hdvd h2prev
      rw [show u + 1 + 3 + 1 = u + 5 by omega, show u + 1 + 3 + 2 = u + 6 by omega]
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      have hring : ((oddShiftTri (4 * n + 3 + 2 ^ (u + 5)) 0 : ℤ) -
            (oddShiftTri (4 * n + 3) 0 : ℤ) -
            2 * ((oddShiftTri (4 * n + 3 + 2 ^ (u + 4)) 0 : ℤ) -
              (oddShiftTri (4 * n + 3) 0 : ℤ))) +
          (2 * ((oddShiftTri (4 * n + 3 + 2 ^ (u + 4)) 0 : ℤ) -
            (oddShiftTri (4 * n + 3) 0 : ℤ)) - (2 : ℤ) ^ (u + 5)) =
          (oddShiftTri (4 * n + 3 + 2 ^ (u + 5)) 0 : ℤ) -
            (oddShiftTri (4 * n + 3) 0 : ℤ) - (2 : ℤ) ^ (u + 5) := by ring
      rwa [hring] at htot

private lemma oddBranch7_dyadic_shift (s n : ℕ) (hs : 1 ≤ s) :
    (oddBranch7Quot (n + 2 ^ (s + 1)) : ℤ) - (oddBranch7Quot n : ℤ) ≡
      (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)] := by
  set n2 : ℕ := n + 2 ^ (s + 1)
  set m1 : ℕ := 4 * n + 3
  set m2 : ℕ := 4 * n2 + 3
  have hm2 : m2 = m1 + 2 ^ (s + 3) := by
    simp only [m2, m1, n2]
    have : 4 * 2 ^ (s + 1) = 2 ^ (s + 3) := by ring
    omega
  set w1 : ℤ := (((2 * m1 + 1 : ℕ) : ℤ) ^ 2 - 1) / 8
  set w2 : ℤ := (((2 * m2 + 1 : ℕ) : ℤ) ^ 2 - 1) / 8
  have hw_val : ∀ k : ℕ, (((2 * (4 * k + 3) + 1 : ℕ) : ℤ) ^ 2 - 1) / 8 =
      8 * (k : ℤ) ^ 2 + 14 * (k : ℤ) + 6 := by
    intro k
    have : ((2 * (4 * k + 3) + 1 : ℕ) : ℤ) ^ 2 - 1 =
        (8 * (k : ℤ) ^ 2 + 14 * (k : ℤ) + 6) * 8 := by push_cast; ring
    rw [this, Int.mul_ediv_cancel _ (by norm_num)]
  have hw1_ev : (2 : ℤ) ∣ w1 := ⟨4 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 3, by
    simp only [w1, m1, hw_val]; ring⟩
  have hw2_ev : (2 : ℤ) ∣ w2 := ⟨4 * (n2 : ℤ) ^ 2 + 7 * (n2 : ℤ) + 3, by
    simp only [w2, m2, hw_val]; ring⟩
  have hdw : ((2 : ℤ) ^ (s + 2)) ∣ (w2 - w1) := by
    have hdiff : w2 - w1 =
        (2 : ℤ) ^ (s + 2) * (8 * (n : ℤ) + 7 + 2 * (2 : ℤ) ^ (s + 2)) := by
      simp only [w1, w2, m1, m2, hw_val, n2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℤ) ^ (s + 2) = 2 * (2 : ℤ) ^ (s + 1) := by rw [pow_succ']
      ring
    exact ⟨_, hdiff⟩
  have h8F : ∀ k : ℕ, 8 * (oddBranch7Quot k : ℤ) =
      ∑ j ∈ Finset.range (4 * k + 3 + 1),
        (4 : ℤ) ^ j * ((((2 * (4 * k + 3) + 1 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ j *
          (oddShiftTri (4 * k + 3) j : ℤ) := by
    intro k
    have ⟨hsum, hdvd⟩ := a_odd_div_eq_sum (4 * k + 3)
    rw [← hsum]
    have hdvd6 := (oddBranch7_dvd_and_pos k).1
    have hmul : 8 * oddBranch7Quot k = a (2 * (4 * k + 3) + 1) / 2 ^ (4 * k + 3) := by
      unfold oddBranch7Quot
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (4 * k + 3) by positivity)
      rw [Nat.mul_div_cancel' hdvd,
        show 2 ^ (4 * k + 3) * (8 * (a (8 * k + 7) / 2 ^ (4 * k + 6))) =
          2 ^ (4 * k + 6) * (a (8 * k + 7) / 2 ^ (4 * k + 6)) by ring,
        Nat.mul_div_cancel' hdvd6, show 8 * k + 7 = 2 * (4 * k + 3) + 1 by omega]
    exact_mod_cast hmul
  have h8diff : 8 * ((oddBranch7Quot n2 : ℤ) - (oddBranch7Quot n : ℤ)) =
      ∑ j ∈ Finset.range (m2 + 1),
        ((4 : ℤ) ^ j * w2 ^ j * (oddShiftTri m2 j : ℤ) -
          (4 : ℤ) ^ j * w1 ^ j * (oddShiftTri m1 j : ℤ)) := by
    rw [mul_sub, h8F n2, h8F n]
    have hm12 : m1 ≤ m2 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) 3
    have hext : ∑ j ∈ Finset.range (m1 + 1), (4 : ℤ) ^ j * w1 ^ j * (oddShiftTri m1 j : ℤ) =
        ∑ j ∈ Finset.range (m2 + 1), (4 : ℤ) ^ j * w1 ^ j * (oddShiftTri m1 j : ℤ) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hnot; rw [Finset.mem_range] at hnot
      simp [oddShiftTri_gt (show m1 < j by omega)]
    change (∑ j ∈ Finset.range (m2 + 1), (4 : ℤ) ^ j * w2 ^ j * (oddShiftTri m2 j : ℤ)) -
        (∑ j ∈ Finset.range (m1 + 1), (4 : ℤ) ^ j * w1 ^ j * (oddShiftTri m1 j : ℤ)) = _
    rw [hext, ← Finset.sum_sub_distrib]
  -- Check `8 * (F_7(n2) - F_7(n)) - 2^(s + 3)` is divisible by `2^(s + 4)`.
  suffices h16 : ((2 : ℤ) ^ (s + 4)) ∣
      (8 * ((oddBranch7Quot n2 : ℤ) - (oddBranch7Quot n : ℤ)) - (2 : ℤ) ^ (s + 3)) by
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    rcases h16 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have e4 : (2 : ℤ) ^ (s + 4) = 8 * (2 : ℤ) ^ (s + 1) := by ring
    have e3 : (2 : ℤ) ^ (s + 3) = 8 * (2 : ℤ) ^ s := by ring
    rw [e4, e3] at hq; linarith
  rw [h8diff, Finset.sum_range_succ']
  simp only [pow_zero, one_mul]
  rw [show (∑ k ∈ Finset.range m2,
        ((4 : ℤ) ^ (k + 1) * w2 ^ (k + 1) * (oddShiftTri m2 (k + 1) : ℤ) -
          (4 : ℤ) ^ (k + 1) * w1 ^ (k + 1) * (oddShiftTri m1 (k + 1) : ℤ)) +
        ((oddShiftTri m2 0 : ℤ) - (oddShiftTri m1 0 : ℤ))) - (2 : ℤ) ^ (s + 3) =
      (((oddShiftTri m2 0 : ℤ) - (oddShiftTri m1 0 : ℤ)) - (2 : ℤ) ^ (s + 3)) +
        ∑ k ∈ Finset.range m2,
          ((4 : ℤ) ^ (k + 1) * (w2 ^ (k + 1) - w1 ^ (k + 1)) * (oddShiftTri m2 (k + 1) : ℤ) +
            w1 ^ (k + 1) * ((4 : ℤ) ^ (k + 1) *
              ((oddShiftTri m2 (k + 1) : ℤ) - (oddShiftTri m1 (k + 1) : ℤ)))) by
      rw [← Finset.sum_congr rfl fun k _ => (by ring :
        (4 : ℤ) ^ (k + 1) * (w2 ^ (k + 1) - w1 ^ (k + 1)) * (oddShiftTri m2 (k + 1) : ℤ) +
          w1 ^ (k + 1) * ((4 : ℤ) ^ (k + 1) *
            ((oddShiftTri m2 (k + 1) : ℤ) - (oddShiftTri m1 (k + 1) : ℤ))) =
        (4 : ℤ) ^ (k + 1) * w2 ^ (k + 1) * (oddShiftTri m2 (k + 1) : ℤ) -
          (4 : ℤ) ^ (k + 1) * w1 ^ (k + 1) * (oddShiftTri m1 (k + 1) : ℤ))]
      ring]
  refine dvd_add ?_ (Finset.dvd_sum fun k _ => dvd_add ?_ ?_)
  · have hd0 := d0_4n3_dyadic_shift (s + 2) (by omega) n
    rw [hm2]
    simpa [Int.modEq_iff_dvd, show s + 2 + 1 = s + 3 by omega,
      show s + 2 + 2 = s + 4 by omega] using hd0.symm
  · have hsub : (w2 - w1) ∣ (w2 ^ (k + 1) - w1 ^ (k + 1)) := sub_dvd_pow_sub_pow w2 w1 (k + 1)
    have h4 : ((2 : ℤ) ^ 2) ∣ (4 : ℤ) ^ (k + 1) := by
      rw [pow_succ]; exact ⟨(4 : ℤ) ^ k, by ring⟩
    refine dvd_mul_of_dvd_left ?_ _
    rw [show s + 4 = 2 + (s + 2) by omega, pow_add]
    exact mul_dvd_mul h4 (dvd_trans hdw hsub)
  · have hp := four_pow_mul_oddShiftTri_period (s + 2) m1 (k + 1) (by omega)
    simp only [Nat.succ_ne_zero, ↓reduceIte, show s + 2 + 1 = s + 3 by omega, ← hm2,
      show s + 2 + 2 = s + 4 by omega] at hp
    exact dvd_mul_of_dvd_right hp _

private lemma oddBranch7_mod4 (n : ℕ) :
    oddBranch7Quot n % 4 =
      match n % 8 with
      | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 0 | 6 => 0 | _ => 1 := by
  have hper : ∀ k : ℕ, oddBranch7Quot (k + 8) % 4 = oddBranch7Quot k % 4 := by
    intro k
    have h := oddBranch7_dyadic_shift 2 k (by omega)
    simp only [show 2 ^ (2 + 1) = 8 by norm_num, show (2 : ℤ) ^ 2 = 4 by norm_num,
      show (2 : ℤ) ^ (2 + 1) = 8 by norm_num, Int.modEq_iff_dvd] at h
    omega
  have hred : ∀ k : ℕ, oddBranch7Quot k % 4 = oddBranch7Quot (k % 8) % 4 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        rcases lt_or_ge k 8 with hlt | hge
        · simp [Nat.mod_eq_of_lt hlt]
        · obtain ⟨u, rfl⟩ : ∃ u, k = u + 8 := ⟨k - 8, by omega⟩
          rw [Nat.add_mod_right, hper u, ih u (by omega)]
  have hmod32 : ∀ k : ℕ, (8 * oddBranch7Quot k) % 32 =
      (oddShiftTri (4 * k + 3) 0 % 32 +
        (8 * (4 * k * k + 7 * k + 3) * (oddShiftTri (4 * k + 3) 1 % 4)) % 32) % 32 := by
    intro k
    have ⟨hsum, hdvd⟩ := a_odd_div_eq_sum (4 * k + 3)
    have hdvd6 := (oddBranch7_dvd_and_pos k).1
    have hmul : 8 * oddBranch7Quot k = a (2 * (4 * k + 3) + 1) / 2 ^ (4 * k + 3) := by
      unfold oddBranch7Quot
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (4 * k + 3) by positivity)
      rw [Nat.mul_div_cancel' hdvd,
        show 2 ^ (4 * k + 3) * (8 * (a (8 * k + 7) / 2 ^ (4 * k + 6))) =
          2 ^ (4 * k + 6) * (a (8 * k + 7) / 2 ^ (4 * k + 6)) by ring,
        Nat.mul_div_cancel' hdvd6, show 8 * k + 7 = 2 * (4 * k + 3) + 1 by omega]
    set w : ℤ := (((2 * (4 * k + 3) + 1 : ℕ) : ℤ) ^ 2 - 1) / 8
    have hw : w = 2 * ((4 * k * k + 7 * k + 3 : ℕ) : ℤ) := by
      have : ((2 * (4 * k + 3) + 1 : ℕ) : ℤ) ^ 2 - 1 =
          (2 * ((4 * k * k + 7 * k + 3 : ℕ) : ℤ)) * 8 := by push_cast; ring
      change (((2 * (4 * k + 3) + 1 : ℕ) : ℤ) ^ 2 - 1) / 8 = _
      rw [this, Int.mul_ediv_cancel _ (by norm_num)]
    have h32 : (32 : ℤ) ∣ (((8 * oddBranch7Quot k : ℕ) : ℤ) -
        ((oddShiftTri (4 * k + 3) 0 : ℤ) +
          8 * ((4 * k * k + 7 * k + 3 : ℕ) : ℤ) * (oddShiftTri (4 * k + 3) 1 : ℤ))) := by
      rw [hmul, hsum, show 4 * k + 3 + 1 = (4 * k + 2) + 1 + 1 by omega,
        Finset.sum_range_succ', Finset.sum_range_succ',
        pow_zero, pow_zero, pow_one, pow_one, one_mul, one_mul]
      have h4w : (4 : ℤ) * w = 8 * ((4 * k * k + 7 * k + 3 : ℕ) : ℤ) := by rw [hw]; ring
      change (32 : ℤ) ∣
        ((∑ j ∈ Finset.range (4 * k + 2),
            (4 : ℤ) ^ (j + 1 + 1) * w ^ (j + 1 + 1) *
              (oddShiftTri (4 * k + 3) (j + 1 + 1) : ℤ) +
          (4 : ℤ) * w * (oddShiftTri (4 * k + 3) 1 : ℤ) +
          (oddShiftTri (4 * k + 3) 0 : ℤ)) - _)
      rw [h4w]
      have hsimp :
          (∑ j ∈ Finset.range (4 * k + 2),
              (4 : ℤ) ^ (j + 1 + 1) * w ^ (j + 1 + 1) *
                (oddShiftTri (4 * k + 3) (j + 1 + 1) : ℤ) +
            8 * ((4 * k * k + 7 * k + 3 : ℕ) : ℤ) * (oddShiftTri (4 * k + 3) 1 : ℤ) +
            (oddShiftTri (4 * k + 3) 0 : ℤ)) -
          ((oddShiftTri (4 * k + 3) 0 : ℤ) +
            8 * ((4 * k * k + 7 * k + 3 : ℕ) : ℤ) * (oddShiftTri (4 * k + 3) 1 : ℤ)) =
          ∑ j ∈ Finset.range (4 * k + 2),
            (4 : ℤ) ^ (j + 2) * w ^ (j + 2) * (oddShiftTri (4 * k + 3) (j + 2) : ℤ) := by ring
      rw [hsimp]
      refine Finset.dvd_sum fun j _ => ?_
      have h4j : (4 : ℤ) ^ (j + 2) = (4 : ℤ) ^ j * 16 := by rw [pow_add]; norm_num
      have hwj : w ^ (j + 2) = w ^ j * (4 * ((4 * k * k + 7 * k + 3 : ℕ) : ℤ) ^ 2) := by
        rw [pow_add, hw]; ring
      rw [h4j, hwj]
      exact ⟨2 * (4 : ℤ) ^ j * w ^ j * ((4 * k * k + 7 * k + 3 : ℕ) : ℤ) ^ 2 *
        (oddShiftTri (4 * k + 3) (j + 2) : ℤ), by ring⟩
    have hd1 : oddShiftTri (4 * k + 3) 1 =
        4 * (oddShiftTri (4 * k + 3) 1 / 4) + oddShiftTri (4 * k + 3) 1 % 4 :=
      (Nat.div_add_mod _ 4).symm
    have h8mod : (8 * (4 * k * k + 7 * k + 3) * oddShiftTri (4 * k + 3) 1) % 32 =
        (8 * (4 * k * k + 7 * k + 3) * (oddShiftTri (4 * k + 3) 1 % 4)) % 32 := by
      set q := oddShiftTri (4 * k + 3) 1 / 4
      set r := oddShiftTri (4 * k + 3) 1 % 4
      rw [hd1, show 8 * (4 * k * k + 7 * k + 3) * (4 * q + r) =
        32 * ((4 * k * k + 7 * k + 3) * q) + 8 * (4 * k * k + 7 * k + 3) * r by ring,
        Nat.mul_add_mod]
    have h32' : (32 : ℤ) ∣ (((8 * oddBranch7Quot k : ℕ) : ℤ) -
        ((oddShiftTri (4 * k + 3) 0 +
          8 * (4 * k * k + 7 * k + 3) * oddShiftTri (4 * k + 3) 1 : ℕ) : ℤ)) := by
      simpa [Nat.cast_add, Nat.cast_mul] using h32
    have hnat32 : (8 * oddBranch7Quot k) % 32 =
        (oddShiftTri (4 * k + 3) 0 +
          8 * (4 * k * k + 7 * k + 3) * oddShiftTri (4 * k + 3) 1) % 32 := by omega
    rw [hnat32, Nat.add_mod, h8mod, ← Nat.add_mod]
  rw [hred n]
  set r := n % 8
  have hr : r < 8 := Nat.mod_lt n (by omega)
  have hm := hmod32 r
  rw [d0_mod32_fn (4 * r + 3) (by omega), d1_mod4_values (4 * r + 3)] at hm
  have hdiv8 : ∀ x v : ℕ, (8 * x) % 32 = 8 * v → v < 4 → x % 4 = v := fun _ _ _ _ => by omega
  interval_cases r
  · exact hdiv8 _ 1 (by simpa [List.getD] using hm) (by omega)
  · exact hdiv8 _ 2 (by simpa [List.getD] using hm) (by omega)
  · exact hdiv8 _ 2 (by simpa [List.getD] using hm) (by omega)
  · exact hdiv8 _ 3 (by simpa [List.getD] using hm) (by omega)
  · exact hdiv8 _ 3 (by simpa [List.getD] using hm) (by omega)
  · exact hdiv8 _ 0 (by simpa [List.getD] using hm) (by omega)
  · exact hdiv8 _ 0 (by simpa [List.getD] using hm) (by omega)
  · exact hdiv8 _ 1 (by simpa [List.getD] using hm) (by omega)

/-! ### Section 5. Even-index dyadic periodicity (`A135920`), `8n`, `8n + 4`, and `12t + 10` -/

private lemma evenShiftTri_period (s m i : ℕ) (hm : 1 ≤ m) (hk : i / 2 ≤ s + 1) :
    ((2 : ℤ) ^ (s + 1 - i / 2)) ∣
      ((evenShiftTri (m + 3 * 2 ^ s) i : ℤ) - (evenShiftTri m i : ℤ)) := by
  obtain ⟨u, rfl⟩ : ∃ u, m = u + 1 := ⟨m - 1, by omega⟩
  have hact := evenOp_act (3 * 2 ^ s) u i
  have hid : (evenShiftTri (u + 1) i : ℤ) =
      ∑ j ∈ Finset.range (u + 1), matId i j * (evenShiftTri (u + 1) j : ℤ) := by
    rcases le_or_gt i u with hle | hgt
    · rw [Finset.sum_eq_single i]
      · simp [matId]
      · intro j _ hne; simp [matId, Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [evenShiftTri_gt (Nat.succ_pos u) (by omega), Nat.cast_zero, Finset.sum_eq_zero]
      intro j hj; rw [Finset.mem_range] at hj; simp [matId, show i ≠ j by omega]
  have hsub : (evenShiftTri (u + 1 + 3 * 2 ^ s) i : ℤ) - (evenShiftTri (u + 1) i : ℤ) =
      ∑ j ∈ Finset.range (u + 1),
        matSub (matPow 1 evenOp (3 * 2 ^ s)) matId i j * (evenShiftTri (u + 1) j : ℤ) := by
    rw [hact]
    conv_lhs =>
      rw [show (evenShiftTri (u + 1) i : ℤ) =
        ∑ j ∈ Finset.range (u + 1), matId i j * (evenShiftTri (u + 1) j : ℤ) from hid]
    simp [matSub, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_left
    (blockFilt_dvd (evenOp_dyadic s) i j (s + 1 - i / 2) (by omega)) _

private lemma centralFactRowSum_dyadic_period (s m : ℕ) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    (centralFactRowSum (m + 3 * 2 ^ s) : ℤ) ≡
      (centralFactRowSum m : ℤ) [ZMOD (2 : ℤ) ^ (s + 2)] := by
  refine (Int.modEq_iff_dvd.mpr ?_).symm
  rw [← evenShiftTri_zero, ← evenShiftTri_zero]
  obtain ⟨u, rfl⟩ : ∃ u, m = u + 1 := ⟨m - 1, by omega⟩
  have hact := evenOp_act (3 * 2 ^ s) u 0
  have hid : (evenShiftTri (u + 1) 0 : ℤ) =
      ∑ j ∈ Finset.range (u + 1), matId 0 j * (evenShiftTri (u + 1) j : ℤ) := by
    rw [Finset.sum_eq_single 0]
    · simp [matId]
    · intro j _ hne; simp [matId, Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hsub : (evenShiftTri (u + 1 + 3 * 2 ^ s) 0 : ℤ) - (evenShiftTri (u + 1) 0 : ℤ) =
      ∑ j ∈ Finset.range (u + 1),
        matSub (matPow 1 evenOp (3 * 2 ^ s)) matId 0 j * (evenShiftTri (u + 1) j : ℤ) := by
    rw [hact]
    conv_lhs =>
      rw [show (evenShiftTri (u + 1) 0 : ℤ) =
        ∑ j ∈ Finset.range (u + 1), matId 0 j * (evenShiftTri (u + 1) j : ℤ) from hid]
    simp [matSub, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_left (evenOp_row0_boost s hs j) _

private lemma centralFactRowSum_mod2 {m : ℕ} (hm : 1 ≤ m) :
    centralFactRowSum m % 2 = (if m % 3 = 2 then 0 else 1) ∧
      evenShiftTri m 1 % 2 = (if m % 3 = 1 then 0 else 1) := by
  have hper : ∀ q : ℕ, 1 ≤ q →
      evenShiftTri (q + 3) 0 % 2 = evenShiftTri q 0 % 2 ∧
        evenShiftTri (q + 3) 1 % 2 = evenShiftTri q 1 % 2 := by
    intro q hq
    have h0 := evenShiftTri_period 0 q 0 hq (by omega)
    have h1 := evenShiftTri_period 0 q 1 hq (by omega)
    simp at h0 h1
    omega
  rw [← evenShiftTri_zero]
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases le_or_gt m 3 with hle | hgt
      · interval_cases m
        · norm_num [evenShiftTri, Finset.sum_Icc_succ_top, centralFactEven]
        · norm_num [evenShiftTri, Finset.sum_Icc_succ_top, centralFactEven]
        · norm_num [evenShiftTri, Finset.sum_Icc_succ_top, centralFactEven]
      · obtain ⟨u, rfl⟩ : ∃ u, m = u + 3 := ⟨m - 3, by omega⟩
        have hp := hper u (by omega)
        have hi := ih u (by omega) (by omega)
        rw [Nat.add_mod_right, hp.1, hp.2]
        exact hi

private lemma centralFactRowSum_6t5_mod8 (t : ℕ) :
    centralFactRowSum (6 * t + 5) % 8 = 0 := by
  induction t with
  | zero =>
      norm_num [centralFactRowSum, Finset.sum_Icc_succ_top, centralFactEven]
  | succ t ih =>
      have hp := centralFactRowSum_dyadic_period 1 (6 * t + 5) le_rfl (by omega)
      simp only [show 3 * 2 ^ 1 = 6 by norm_num, show (2 : ℤ) ^ (1 + 2) = 8 by norm_num,
        show 6 * t + 5 + 6 = 6 * (t + 1) + 5 by omega, Int.modEq_iff_dvd] at hp
      omega

private lemma centralFactEven_one : ∀ m : ℕ, 1 ≤ m → centralFactEven m 1 = 1
  | 0, h => by omega
  | 1, _ => by simp [centralFactEven]
  | m + 2, _ => by
      rw [centralFactEven, centralFactEven_one (m + 1) (by omega)]
      simp [centralFactEven]

private lemma centralFactEven_two_formula :
    ∀ m : ℕ, 1 ≤ m → 3 * centralFactEven m 2 + 1 = 4 ^ (m - 1)
  | 0, h => by omega
  | 1, _ => by simp [centralFactEven]
  | m + 2, _ => by
      have ih := centralFactEven_two_formula (m + 1) (by omega)
      have h1 := centralFactEven_one (m + 1) (by omega)
      rw [show m + 1 - 1 = m by omega] at ih
      rw [show m + 2 - 1 = m + 1 by omega, centralFactEven, h1, pow_succ 4 m]
      linarith

private lemma centralFactEven_three_mod2 :
    ∀ m : ℕ, 2 ≤ m → centralFactEven m 3 % 2 = m % 2
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp [centralFactEven]
  | m + 3, _ => by
      have ih := centralFactEven_three_mod2 (m + 2) (by omega)
      have h2 := centralFactEven_two_formula (m + 2) (by omega)
      have h4 : 4 ^ (m + 2 - 1) = 4 * 4 ^ m := by
        rw [show m + 2 - 1 = m + 1 by omega, pow_succ']
      have h2odd : centralFactEven (m + 2) 2 % 2 = 1 := by omega
      rw [centralFactEven, Nat.add_mod, h2odd, Nat.mul_mod, ih]
      omega

/-- Even branch `8n` (`n >= 1`): `v_2(a(8n)) = 8n + 1 + v_2(n)` and
`a(8n) / (2^{8n+1} * n) ≡ 1 (mod 16 * n^2)`. -/
private lemma even_branch_8n {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (8 * n + 1) * n ∣ a (8 * n) ∧
      padicValNat 2 (a (8 * n)) = 8 * n + 1 + padicValNat 2 n ∧
      a (8 * n) / (2 ^ (8 * n + 1) * n) ≡ 1 [MOD 16 * n ^ 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha := a_even_eq_centralFact (m := 4 * n) (by omega)
  rw [show 2 * (4 * n) = 8 * n by omega] at ha
  set Q : ℕ := 1 + 16 * n ^ 2 *
    ∑ k ∈ Finset.Icc 2 (4 * n), centralFactEven (4 * n) k * (4 * n) ^ (2 * k - 4)
  have hsum : ∑ k ∈ Finset.Icc 1 (4 * n), centralFactEven (4 * n) k * (4 * n) ^ (2 * k - 1) =
      4 * n * Q := by
    have hsplit : Finset.Icc 1 (4 * n) = insert 1 (Finset.Icc 2 (4 * n)) := by
      ext k; simp [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), centralFactEven_one (4 * n) (by omega)]
    simp only [Q, mul_add, mul_one, one_mul, Finset.mul_sum]
    rw [show 2 * 1 - 1 = 1 by omega, pow_one]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have he : 2 * k - 1 = (2 * k - 4) + 3 := by omega
    rw [he, pow_add]; ring
  have hfull : a (8 * n) = (2 ^ (8 * n + 1) * n) * Q := by
    rw [ha, hsum]
    have h24 : 2 ^ (8 * n - 1) * 4 = 2 ^ (8 * n + 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    calc
      2 ^ (8 * n - 1) * (4 * n * Q) = (2 ^ (8 * n - 1) * 4) * n * Q := by ring
      _ = 2 ^ (8 * n + 1) * n * Q := by rw [h24]
  have hQodd : Odd Q :=
    ⟨8 * n ^ 2 * ∑ k ∈ Finset.Icc 2 (4 * n), centralFactEven (4 * n) k * (4 * n) ^ (2 * k - 4),
      by simp only [Q]; ring⟩
  refine ⟨⟨Q, hfull⟩, ?_, ?_⟩
  · have hQne : Q ≠ 0 := by rcases hQodd with ⟨t, ht⟩; omega
    have hQnd : ¬(2 ∣ Q) := by rcases hQodd with ⟨t, ht⟩; omega
    have hpnz : 2 ^ (8 * n + 1) * n ≠ 0 := Nat.mul_ne_zero (by positivity) (by omega)
    rw [hfull, padicValNat.mul hpnz hQne,
      padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hQnd, add_zero]
  · have hpn : 0 < 2 ^ (8 * n + 1) * n := Nat.mul_pos (by positivity) (by omega)
    rw [hfull, Nat.mul_div_cancel_left Q hpn]
    simp only [Q, Nat.ModEq]
    rw [add_comm, Nat.mul_add_mod]

/-- Even branch `8n + 4` (`n >= 0`, Bala Conjecture 4): `v_2(a(8n + 4)) = 8n + 4`, with exact odd
part `≡ 10n + 5 (mod 16)` for all `n >= 0` and `≡ 21 (2n + 1) (mod 32)` for all `n >= 1`. -/
private lemma even_branch_8n4 (n : ℕ) :
    2 ^ (8 * n + 4) ∣ a (8 * n + 4) ∧
      padicValNat 2 (a (8 * n + 4)) = 8 * n + 4 ∧
      a (8 * n + 4) / 2 ^ (8 * n + 4) ≡ 10 * n + 5 [MOD 16] ∧
      (1 ≤ n → a (8 * n + 4) / 2 ^ (8 * n + 4) ≡ 21 * (2 * n + 1) [MOD 32]) := by
  set m : ℕ := 4 * n + 2
  have ha := a_even_eq_centralFact (m := m) (by omega)
  rw [show 2 * m = 8 * n + 4 by omega] at ha
  set u : ℕ := 2 * n + 1
  have hm : m = 2 * u := by omega
  have hc3_even : 2 ∣ centralFactEven m 3 :=
    Nat.dvd_of_mod_eq_zero (by rw [centralFactEven_three_mod2 m (by omega)]; omega)
  set tail : ℕ := 16 * centralFactEven m 3 * u ^ 5 +
    32 * ∑ k ∈ Finset.Icc 4 m, centralFactEven m k * 2 ^ (2 * k - 7) * u ^ (2 * k - 1)
  have htail32 : tail % 32 = 0 := by
    rcases hc3_even with ⟨c3, hc3⟩
    have : tail = 32 * (c3 * u ^ 5 +
        ∑ k ∈ Finset.Icc 4 m, centralFactEven m k * 2 ^ (2 * k - 7) * u ^ (2 * k - 1)) := by
      simp only [tail, hc3]; ring
    rw [this, Nat.mul_mod_right]
  set Q : ℕ := u + 4 * centralFactEven m 2 * u ^ 3 + tail
  have hsum : ∑ k ∈ Finset.Icc 1 m, centralFactEven m k * m ^ (2 * k - 1) = 2 * Q := by
    have hs1 : Finset.Icc 1 m = insert 1 (insert 2 (Finset.Icc 3 m)) := by
      ext k; simp [Finset.mem_Icc]; omega
    have hs3 : ∑ k ∈ Finset.Icc 3 m, centralFactEven m k * m ^ (2 * k - 1) =
        centralFactEven m 3 * m ^ 5 +
          ∑ k ∈ Finset.Icc 4 m, centralFactEven m k * m ^ (2 * k - 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h23 : centralFactEven m 3 = 0 := by simp [m, centralFactEven]
        simp [m, h23]
      · have hsplit : Finset.Icc 3 m = insert 3 (Finset.Icc 4 m) := by
          ext k; simp [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]
    rw [hs1, Finset.sum_insert (by simp [Finset.mem_Icc]),
      Finset.sum_insert (by simp [Finset.mem_Icc]), hs3,
      centralFactEven_one m (by omega)]
    simp only [Q, tail, mul_add, Finset.mul_sum, hm, mul_pow, one_mul]
    have htail_eq : ∑ k ∈ Finset.Icc 4 (2 * u),
          centralFactEven (2 * u) k * (2 ^ (2 * k - 1) * u ^ (2 * k - 1)) =
        ∑ k ∈ Finset.Icc 4 (2 * u),
          2 * (32 * (centralFactEven (2 * u) k * 2 ^ (2 * k - 7) * u ^ (2 * k - 1))) := by
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_Icc] at hk
      have he : 2 ^ (2 * k - 1) = 64 * 2 ^ (2 * k - 7) := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
      rw [he]; ring
    rw [htail_eq, show 2 * 1 - 1 = 1 by omega, show 2 * 2 - 1 = 3 by omega]
    ring
  have hfull : a (8 * n + 4) = 2 ^ (8 * n + 4) * Q := by
    rw [ha, hsum, show 8 * n + 4 - 1 = 8 * n + 3 by omega,
      show 2 ^ (8 * n + 3) * (2 * Q) = 2 ^ (8 * n + 4) * Q by rw [pow_succ]; ring]
  have hQodd : Odd Q := Nat.odd_iff.mpr (by
    have h4m : (4 * centralFactEven m 2 * u ^ 3) % 2 = 0 := by
      rw [mul_assoc, show (4 : ℕ) = 2 * 2 by rfl, mul_assoc, Nat.mul_mod_right]
    have htm : tail % 2 = 0 := by omega
    have hum : u % 2 = 1 := by simp only [u]; omega
    simp only [Q]; omega)
  have h4mod : ∀ r : ℕ, 1 ≤ r → (4 * 4 ^ (4 * r)) % 24 = 16 := by
    intro r hr
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    clear hr
    induction t with
    | zero => norm_num
    | succ t ih =>
        rw [show 4 * (t + 1 + 1) = 4 * (t + 1) + 4 by omega, pow_add, ← mul_assoc,
          Nat.mul_mod, ih]; norm_num
  have hc2_32 : 1 ≤ n → centralFactEven m 2 % 8 = 5 := by
    intro hn
    have hf := centralFactEven_two_formula m (by omega)
    have hpow : 4 ^ (m - 1) % 24 = 16 := by
      rw [show m - 1 = 4 * n + 1 by omega, pow_succ']; exact h4mod n hn
    omega
  have hu2_8 : u ^ 2 % 8 = 1 := by
    have hev : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    rcases hev with ⟨t, ht⟩
    have : u ^ 2 = 8 * t + 1 := by
      simp only [u]; linarith [show (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 by ring]
    omega
  have hQ_mod32 : 1 ≤ n → Q % 32 = (21 * u) % 32 := by
    intro hn
    have h5 := hc2_32 hn
    have h4term : (4 * centralFactEven m 2 * u ^ 3) % 32 = (20 * u) % 32 := by
      set q1 := centralFactEven m 2 / 8
      set q2 := u ^ 2 / 8
      have h1 : centralFactEven m 2 = 8 * q1 + 5 := by omega
      have h2 : u ^ 2 = 8 * q2 + 1 := by omega
      rw [show u ^ 3 = u ^ 2 * u by ring, h1, h2,
        show 4 * (8 * q1 + 5) * ((8 * q2 + 1) * u) =
          32 * ((8 * q1 * q2 + q1 + 5 * q2) * u) + 20 * u by ring, Nat.mul_add_mod]
    simp only [Q]; omega
  refine ⟨⟨Q, hfull⟩, ?_, ?_, ?_⟩
  · rw [hfull]; exact padicValNat_two_mul_odd (8 * n + 4) Q hQodd
  · rw [hfull, Nat.mul_div_cancel_left Q (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · have hc2 : centralFactEven m 2 = 1 := by simp [m, centralFactEven]
      simp only [Nat.ModEq, Q, u, hc2]; omega
    · have h32 := hQ_mod32 hnpos
      simp only [Nat.ModEq, u] at h32 ⊢; omega
  · intro hn
    rw [hfull, Nat.mul_div_cancel_left Q (by positivity)]
    exact hQ_mod32 hn

/-- Even branch `2m` with odd `m ≢ 2 (mod 3)`: `v_2(a(2m)) = 2m - 1`. -/
private lemma even_branch_odd_ne2 {m : ℕ} (hm : Odd m) (h3 : m % 3 ≠ 2) :
    padicValNat 2 (a (2 * m)) = 2 * m - 1 := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  rw [a_even_eq_centralFact hm1]
  refine padicValNat_two_mul_odd (2 * m - 1) _ ?_
  have hsh := even_oddpart_eq_shift hm
  have hSodd : centralFactRowSum m % 2 = 1 := by
    have := (centralFactRowSum_mod2 hm1).1
    rw [if_neg h3] at this; exact this
  have h2 : (2 : ℤ) ∣
      (((∑ k ∈ Finset.Icc 1 m, centralFactEven m k * m ^ (2 * k - 1) : ℕ) : ℤ) -
        (m : ℤ) * (centralFactRowSum m : ℤ)) := by
    rw [hsh, ← evenShiftTri_zero]
    obtain ⟨u, rfl⟩ : ∃ u, m = u + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', mul_add]
    simp only [pow_zero, one_mul, add_sub_cancel_right]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun r _ => ?_) _
    rw [pow_succ (8 : ℤ)]
    exact ⟨4 * (8 : ℤ) ^ r * ((((u + 1 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ (r + 1) *
      (evenShiftTri (u + 1) (r + 1) : ℤ), by ring⟩
  have hmodd : m % 2 = 1 := Nat.odd_iff.mp hm
  exact Nat.odd_iff.mpr (by
    have : (m * centralFactRowSum m) % 2 = 1 := by rw [Nat.mul_mod, hmodd, hSodd]
    omega)

/-- Rescaled quotient `H(t) = a(12t + 10) / 2^{12t+12}` and its universal dyadic isometry law
`H(t + 2^s) - H(t) ≡ 2^{s-1} (mod 2^s)` for all `s >= 1, t >= 0`. -/
private def evenBranch10Quot (t : ℕ) : ℕ :=
  a (12 * t + 10) / 2 ^ (12 * t + 12)

private lemma evenBranch10_dvd_and_pos (t : ℕ) :
    2 ^ (12 * t + 12) ∣ a (12 * t + 10) ∧ 0 < evenBranch10Quot t := by
  set m : ℕ := 6 * t + 5
  have hm : Odd m := ⟨3 * t + 2, by omega⟩
  have ha := a_even_eq_centralFact (m := m) (by omega)
  have hsh := even_oddpart_eq_shift hm
  have h8 : (8 : ℤ) ∣
      ((∑ k ∈ Finset.Icc 1 m, centralFactEven m k * m ^ (2 * k - 1) : ℕ) : ℤ) := by
    rw [hsh]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show m = (6 * t + 4) + 1 by omega, Finset.sum_range_succ']
    refine dvd_add (Finset.dvd_sum fun r _ => ?_) ?_
    · rw [pow_succ (8 : ℤ)]
      exact ⟨(8 : ℤ) ^ r * ((((6 * t + 4 + 1 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ (r + 1) *
        (evenShiftTri (6 * t + 4 + 1) (r + 1) : ℤ), by ring⟩
    · simp only [pow_zero, one_mul, evenShiftTri_zero]
      have := centralFactRowSum_6t5_mod8 t
      rw [show 6 * t + 4 + 1 = 6 * t + 5 by omega]
      exact_mod_cast Nat.dvd_of_mod_eq_zero this
  have h8n : 8 ∣ ∑ k ∈ Finset.Icc 1 m, centralFactEven m k * m ^ (2 * k - 1) := by
    exact_mod_cast h8
  rcases h8n with ⟨q, hq⟩
  have hfull : a (12 * t + 10) = 2 ^ (12 * t + 12) * q := by
    rw [show 12 * t + 10 = 2 * m by omega, ha, hq, show 2 * m - 1 = 12 * t + 9 by omega]
    ring
  refine ⟨⟨q, hfull⟩, ?_⟩
  unfold evenBranch10Quot
  rw [hfull, Nat.mul_div_cancel_left q (by positivity)]
  have hap : 0 < a (12 * t + 10) := a_pos (by omega)
  by_contra hq0
  have : q = 0 := by omega
  simp [this] at hfull; omega

private lemma evenBranch10_dyadic_shift (s t : ℕ) (hs : 1 ≤ s) :
    (evenBranch10Quot (t + 2 ^ s) : ℤ) - (evenBranch10Quot t : ℤ) ≡
      (2 : ℤ) ^ (s - 1) [ZMOD (2 : ℤ) ^ s] := by
  set t2 : ℕ := t + 2 ^ s
  set m1 : ℕ := 6 * t + 5
  set m2 : ℕ := 6 * t2 + 5
  have hm2 : m2 = m1 + 3 * 2 ^ (s + 1) := by
    simp only [m2, m1, t2]; rw [pow_succ]; omega
  set w1 : ℤ := (((m1 : ℕ) : ℤ) ^ 2 - 1) / 8
  set w2 : ℤ := (((m2 : ℕ) : ℤ) ^ 2 - 1) / 8
  have hw_eq : ∀ k : ℕ, 2 * ((((6 * k + 5 : ℕ) : ℤ) ^ 2 - 1) / 8) =
      9 * (k : ℤ) ^ 2 + 15 * (k : ℤ) + 6 := by
    intro k
    have hev : 2 ∣ 3 * k * (3 * k + 5) := by
      rcases Nat.even_or_odd' k with ⟨u, rfl | rfl⟩
      · exact ⟨3 * u * (6 * u + 5), by ring⟩
      · exact ⟨(6 * u + 3) * (3 * u + 4), by ring⟩
    rcases hev with ⟨q, hq⟩
    have hqz : 9 * (k : ℤ) ^ 2 + 15 * (k : ℤ) = 2 * (q : ℤ) := by
      have : ((3 * k * (3 * k + 5) : ℕ) : ℤ) = ((2 * q : ℕ) : ℤ) := by rw [hq]
      push_cast at this; linear_combination this
    have h1 : ((6 * k + 5 : ℕ) : ℤ) ^ 2 - 1 = ((q : ℤ) + 3) * 8 := by
      push_cast; linear_combination 4 * hqz
    rw [h1, Int.mul_ediv_cancel _ (by norm_num)]
    linear_combination -hqz
  have hdw_eq : w2 - w1 = (2 : ℤ) ^ (s - 1) * (3 * (m1 : ℤ) + 9 * (2 : ℤ) ^ s) := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
    have h1 := hw_eq t
    have h2 := hw_eq t2
    have h2s : 2 * (2 : ℤ) ^ (s - 1) = (2 : ℤ) ^ s := by
      rw [← pow_succ', show s - 1 + 1 = s by omega]
    calc
      2 * (w2 - w1) = 2 * w2 - 2 * w1 := by ring
      _ = (9 * (t2 : ℤ) ^ 2 + 15 * (t2 : ℤ) + 6) -
            (9 * (t : ℤ) ^ 2 + 15 * (t : ℤ) + 6) := by rw [h2, h1]
      _ = (2 : ℤ) ^ s * (3 * (m1 : ℤ) + 9 * (2 : ℤ) ^ s) := by
            simp only [t2, m1]; push_cast; ring
      _ = 2 * ((2 : ℤ) ^ (s - 1) * (3 * (m1 : ℤ) + 9 * (2 : ℤ) ^ s)) := by
            rw [← h2s]; ring
  have hdw_dvd : ((2 : ℤ) ^ (s - 1)) ∣ (w2 - w1) := ⟨_, hdw_eq⟩
  have hdw_odd : ((2 : ℤ) ^ s) ∣ ((w2 - w1) - (2 : ℤ) ^ (s - 1)) := by
    rw [hdw_eq]
    have hev : (2 : ℤ) ∣ (3 * (m1 : ℤ) + 9 * (2 : ℤ) ^ s - 1) := by
      refine ⟨9 * (t : ℤ) + 7 + 9 * (2 : ℤ) ^ (s - 1), ?_⟩
      have h2s : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
        rw [← pow_succ', show s - 1 + 1 = s by omega]
      simp only [m1, h2s]; push_cast; ring
    rcases hev with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h2s : (2 : ℤ) ^ s = (2 : ℤ) ^ (s - 1) * 2 := by
      rw [← pow_succ, show s - 1 + 1 = s by omega]
    calc
      (2 : ℤ) ^ (s - 1) * (3 * (m1 : ℤ) + 9 * (2 : ℤ) ^ s) - (2 : ℤ) ^ (s - 1)
          = (2 : ℤ) ^ (s - 1) * (3 * (m1 : ℤ) + 9 * (2 : ℤ) ^ s - 1) := by ring
      _ = (2 : ℤ) ^ s * q := by rw [hq, h2s]; ring
  -- Write `8 * H(k) = (6k + 5) * G(k)` with `8 | G(k)`.
  let G : ℕ → ℤ := fun k =>
    ∑ r ∈ Finset.range (6 * k + 5),
      (8 : ℤ) ^ r * ((((6 * k + 5 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ r *
        (evenShiftTri (6 * k + 5) r : ℤ)
  have h8H : ∀ k : ℕ, 8 * (evenBranch10Quot k : ℤ) = ((6 * k + 5 : ℕ) : ℤ) * G k := by
    intro k
    have ha := a_even_eq_centralFact (m := 6 * k + 5) (by omega)
    have hsh := even_oddpart_eq_shift (m := 6 * k + 5) ⟨3 * k + 2, by omega⟩
    have hdvd12 := (evenBranch10_dvd_and_pos k).1
    have hnat : 8 * evenBranch10Quot k =
        ∑ j ∈ Finset.Icc 1 (6 * k + 5),
          centralFactEven (6 * k + 5) j * (6 * k + 5) ^ (2 * j - 1) := by
      unfold evenBranch10Quot
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (12 * k + 9) by positivity)
      rw [show 2 ^ (12 * k + 9) * (8 * (a (12 * k + 10) / 2 ^ (12 * k + 12))) =
        2 ^ (12 * k + 12) * (a (12 * k + 10) / 2 ^ (12 * k + 12)) by ring,
        Nat.mul_div_cancel' hdvd12, show 12 * k + 10 = 2 * (6 * k + 5) by omega, ha,
        show 2 * (6 * k + 5) - 1 = 12 * k + 9 by omega]
    have hz : ((8 * evenBranch10Quot k : ℕ) : ℤ) = ((6 * k + 5 : ℕ) : ℤ) * G k := by
      rw [hnat, hsh]
    simpa using hz
  have hG8 : (8 : ℤ) ∣ G t2 := by
    change (8 : ℤ) ∣ ∑ r ∈ Finset.range (6 * t2 + 5),
      (8 : ℤ) ^ r * ((((6 * t2 + 5 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ r *
        (evenShiftTri (6 * t2 + 5) r : ℤ)
    rw [show 6 * t2 + 5 = (6 * t2 + 4) + 1 by omega, Finset.sum_range_succ']
    refine dvd_add (Finset.dvd_sum fun r _ => ?_) ?_
    · rw [pow_succ (8 : ℤ)]
      exact ⟨(8 : ℤ) ^ r * ((((6 * t2 + 4 + 1 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ (r + 1) *
        (evenShiftTri (6 * t2 + 4 + 1) (r + 1) : ℤ), by ring⟩
    · simp only [pow_zero, one_mul, evenShiftTri_zero,
        show 6 * t2 + 4 + 1 = 6 * t2 + 5 by omega]
      exact_mod_cast Nat.dvd_of_mod_eq_zero (centralFactRowSum_6t5_mod8 t2)
  -- Show `2^(s + 3) | (8 * (H(t2) - H(t)) - 2^(s + 2))`.
  suffices h8d : ((2 : ℤ) ^ (s + 3)) ∣
      (8 * ((evenBranch10Quot t2 : ℤ) - (evenBranch10Quot t : ℤ)) - (2 : ℤ) ^ (s + 2)) by
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    rcases h8d with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have e1 : (2 : ℤ) ^ (s + 3) = 8 * (2 : ℤ) ^ s := by ring
    have e2 : (2 : ℤ) ^ (s + 2) = 8 * (2 : ℤ) ^ (s - 1) := by
      rw [show s + 2 = (s - 1) + 3 by omega, pow_add]; ring
    rw [e1, e2] at hq; linarith
  have hsplit_top :
      8 * ((evenBranch10Quot t2 : ℤ) - (evenBranch10Quot t : ℤ)) - (2 : ℤ) ^ (s + 2) =
        (((m2 : ℤ) - (m1 : ℤ)) * G t2) +
          (((m1 : ℤ) - 1) * (2 : ℤ) ^ (s + 2)) +
          (m1 : ℤ) * ((G t2 - G t) - (2 : ℤ) ^ (s + 2)) := by
    rw [mul_sub, h8H t2, h8H t]
    change (m2 : ℤ) * G t2 - (m1 : ℤ) * G t - (2 : ℤ) ^ (s + 2) = _
    ring
  rw [hsplit_top]
  refine dvd_add (dvd_add ?_ ?_) (dvd_mul_of_dvd_right ?_ _)
  · have hdm : (m2 : ℤ) - (m1 : ℤ) = 3 * (2 : ℤ) ^ (s + 1) := by
      rw [hm2]; push_cast; ring
    rcases hG8 with ⟨q, hq⟩
    refine ⟨6 * q, ?_⟩
    rw [hdm, hq, show s + 3 = (s + 1) + 2 by omega, pow_add]; ring
  · refine ⟨(3 * (t : ℤ) + 2), ?_⟩
    rw [show s + 3 = (s + 2) + 1 by omega, pow_succ]
    simp only [m1]; push_cast; ring
  · -- Prove `2^(s + 3) | ((G t2 - G t) - 2^(s + 2))`.
    have hGdiff : G t2 - G t =
        ((centralFactRowSum m2 : ℤ) - (centralFactRowSum m1 : ℤ)) +
          (8 * (w2 - w1) * (evenShiftTri m2 1 : ℤ)) +
          (8 * w1 * ((evenShiftTri m2 1 : ℤ) - (evenShiftTri m1 1 : ℤ))) +
          ∑ r ∈ Finset.range (6 * t2 + 3),
            ((8 : ℤ) ^ (r + 2) * (w2 ^ (r + 2) - w1 ^ (r + 2)) * (evenShiftTri m2 (r + 2) : ℤ) +
              w1 ^ (r + 2) * ((8 : ℤ) ^ (r + 2) *
                ((evenShiftTri m2 (r + 2) : ℤ) - (evenShiftTri m1 (r + 2) : ℤ)))) := by
      have hm12 : m1 ≤ m2 := by simp only [m1, m2, t2]; omega
      have hext : G t = ∑ r ∈ Finset.range m2,
          (8 : ℤ) ^ r * w1 ^ r * (evenShiftTri m1 r : ℤ) := by
        change (∑ r ∈ Finset.range m1, (8 : ℤ) ^ r * w1 ^ r * (evenShiftTri m1 r : ℤ)) = _
        apply Finset.sum_subset (Finset.range_mono hm12)
        intro r _ hnot; rw [Finset.mem_range] at hnot
        rw [evenShiftTri_gt (by omega) (show m1 ≤ r by omega)]; simp
      change (∑ r ∈ Finset.range m2, (8 : ℤ) ^ r * w2 ^ r * (evenShiftTri m2 r : ℤ)) - G t = _
      rw [hext, ← Finset.sum_sub_distrib, show m2 = (6 * t2 + 3) + 1 + 1 by omega,
        Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, one_mul, evenShiftTri_zero]
      rw [pow_one, pow_one]
      have : ∀ r, (8 : ℤ) ^ (r + 1 + 1) * w2 ^ (r + 1 + 1) *
            (evenShiftTri ((6 * t2 + 3) + 1 + 1) (r + 1 + 1) : ℤ) -
          (8 : ℤ) ^ (r + 1 + 1) * w1 ^ (r + 1 + 1) * (evenShiftTri m1 (r + 1 + 1) : ℤ) =
          (8 : ℤ) ^ (r + 2) * (w2 ^ (r + 2) - w1 ^ (r + 2)) *
            (evenShiftTri ((6 * t2 + 3) + 1 + 1) (r + 2) : ℤ) +
          w1 ^ (r + 2) * ((8 : ℤ) ^ (r + 2) *
            ((evenShiftTri ((6 * t2 + 3) + 1 + 1) (r + 2) : ℤ) -
              (evenShiftTri m1 (r + 2) : ℤ))) := fun _ => by ring
      simp_rw [this]; ring
    rw [hGdiff, show
      ((centralFactRowSum m2 : ℤ) - (centralFactRowSum m1 : ℤ)) +
        (8 * (w2 - w1) * (evenShiftTri m2 1 : ℤ)) +
        (8 * w1 * ((evenShiftTri m2 1 : ℤ) - (evenShiftTri m1 1 : ℤ))) +
        (∑ r ∈ Finset.range (6 * t2 + 3),
          ((8 : ℤ) ^ (r + 2) * (w2 ^ (r + 2) - w1 ^ (r + 2)) * (evenShiftTri m2 (r + 2) : ℤ) +
            w1 ^ (r + 2) * ((8 : ℤ) ^ (r + 2) *
              ((evenShiftTri m2 (r + 2) : ℤ) - (evenShiftTri m1 (r + 2) : ℤ))))) -
        (2 : ℤ) ^ (s + 2) =
      ((centralFactRowSum m2 : ℤ) - (centralFactRowSum m1 : ℤ)) +
        (8 * (w2 - w1) * (evenShiftTri m2 1 : ℤ) - (2 : ℤ) ^ (s + 2)) +
        (8 * w1 * ((evenShiftTri m2 1 : ℤ) - (evenShiftTri m1 1 : ℤ))) +
        (∑ r ∈ Finset.range (6 * t2 + 3),
          ((8 : ℤ) ^ (r + 2) * (w2 ^ (r + 2) - w1 ^ (r + 2)) * (evenShiftTri m2 (r + 2) : ℤ) +
            w1 ^ (r + 2) * ((8 : ℤ) ^ (r + 2) *
              ((evenShiftTri m2 (r + 2) : ℤ) - (evenShiftTri m1 (r + 2) : ℤ))))) by ring]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) (Finset.dvd_sum fun r _ => dvd_add ?_ ?_)
    · have hp := centralFactRowSum_dyadic_period (s + 1) m1 (by omega) (by omega)
      rw [hm2]
      simpa [Int.modEq_iff_dvd] using hp.symm
    · have he1 : (2 : ℤ) ∣ ((evenShiftTri m2 1 : ℤ) - 1) := by
        have := (centralFactRowSum_mod2 (m := m2) (by omega)).2
        rw [if_neg (show m2 % 3 ≠ 1 by omega)] at this
        omega
      have hdecomp : 8 * (w2 - w1) * (evenShiftTri m2 1 : ℤ) - (2 : ℤ) ^ (s + 2) =
          8 * ((w2 - w1) - (2 : ℤ) ^ (s - 1)) * (evenShiftTri m2 1 : ℤ) +
            (2 : ℤ) ^ (s + 2) * ((evenShiftTri m2 1 : ℤ) - 1) := by
        have h8s : 8 * (2 : ℤ) ^ (s - 1) = (2 : ℤ) ^ (s + 2) := by
          rw [show s + 2 = (s - 1) + 3 by omega, pow_add]; ring
        linear_combination (evenShiftTri m2 1 : ℤ) * h8s
      rw [hdecomp]
      refine dvd_add ?_ ?_
      · refine dvd_mul_of_dvd_left ?_ _
        rw [show (2 : ℤ) ^ (s + 3) = 8 * (2 : ℤ) ^ s by ring]
        exact mul_dvd_mul_left 8 hdw_odd
      · rw [pow_succ (2 : ℤ) (s + 2)]
        exact mul_dvd_mul_left _ he1
    · have hp := evenShiftTri_period (s + 1) m1 1 (by omega) (by omega)
      simp only [show 1 / 2 = 0 by omega, Nat.sub_zero, ← hm2] at hp
      rcases hp with ⟨q, hq⟩
      exact ⟨4 * w1 * q, by rw [hq, show s + 3 = (s + 2) + 1 by omega, pow_succ]; ring⟩
    · refine dvd_mul_of_dvd_left ?_ _
      have h8r : ((2 : ℤ) ^ 6) ∣ (8 : ℤ) ^ (r + 2) := by
        rw [pow_add (8 : ℤ) r 2]; exact ⟨(8 : ℤ) ^ r, by ring⟩
      refine dvd_trans (pow_dvd_pow 2 (show s + 3 ≤ 6 + (s - 1) by omega)) ?_
      rw [pow_add]
      exact mul_dvd_mul h8r (dvd_trans hdw_dvd (sub_dvd_pow_sub_pow w2 w1 (r + 2)))
    · refine dvd_mul_of_dvd_right ?_ _
      rw [show (8 : ℤ) ^ (r + 2) = (2 : ℤ) ^ (3 * (r + 2)) by
        rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul]]
      rcases le_or_gt ((r + 2) / 2) (s + 2) with hle | hgt
      · have hp := evenShiftTri_period (s + 1) m1 (r + 2) (by omega) hle
        rw [← hm2] at hp
        refine dvd_trans (pow_dvd_pow 2
          (show s + 3 ≤ 3 * (r + 2) + (s + 1 + 1 - (r + 2) / 2) by omega)) ?_
        rw [pow_add]
        exact mul_dvd_mul_left _ hp
      · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _

/-! ### Section 6. General 2-adic Hensel isometry and the roots `(nu_1, nu_2, mu_1, mu_2)` -/

/-- Recursive Hensel root approximations in `0 .. 2^s - 1` for any function `g : ℕ → ℤ` obeying
the universal dyadic isometry shift `g(q + 2^s) - g(q) ≡ 2^s (mod 2^{s+1})`. -/
private def henselSeq (g : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
      if ((2 : ℤ) ^ (s + 1)) ∣ g (henselSeq g s) then henselSeq g s
      else henselSeq g s + 2 ^ s

private lemma dyadic_isometry_diff {g : ℕ → ℤ}
    (hg : ∀ s q : ℕ, g (q + 2 ^ s) - g q ≡ (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)]) :
    ∀ (s q : ℕ) (m : ℕ),
      ((2 : ℤ) ^ s) ∣ (g (q + 2 ^ s * m) - g q) ∧
        (m % 2 = 1 → ¬(((2 : ℤ) ^ (s + 1)) ∣ (g (q + 2 ^ s * m) - g q))) := by
  intro s q m
  have hmod : g (q + 2 ^ s * m) - g q ≡ (m : ℤ) * (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)] := by
    induction m with
    | zero => simp [Int.ModEq]
    | succ m ih =>
        have hstep := hg s (q + 2 ^ s * m)
        rw [show q + 2 ^ s * (m + 1) = q + 2 ^ s * m + 2 ^ s by ring]
        have hsum : g (q + 2 ^ s * m + 2 ^ s) - g q =
            (g (q + 2 ^ s * m + 2 ^ s) - g (q + 2 ^ s * m)) +
              (g (q + 2 ^ s * m) - g q) := by ring
        rw [hsum]
        simpa [Nat.cast_succ, add_mul, one_mul, add_comm] using hstep.add ih
  have hdvd1 : ((2 : ℤ) ^ (s + 1)) ∣ ((g (q + 2 ^ s * m) - g q) - (m : ℤ) * (2 : ℤ) ^ s) :=
    Int.modEq_iff_dvd.mp hmod.symm
  refine ⟨?_, ?_⟩
  · have h1 : ((2 : ℤ) ^ s) ∣ ((g (q + 2 ^ s * m) - g q) - (m : ℤ) * (2 : ℤ) ^ s) :=
      dvd_trans (pow_dvd_pow 2 (Nat.le_succ s)) hdvd1
    have h2 := dvd_add h1 (dvd_mul_left ((2 : ℤ) ^ s) (m : ℤ))
    simpa using h2
  · intro hodd hbad
    have hsub := dvd_sub hbad hdvd1
    simp only [sub_sub_cancel] at hsub
    rw [pow_succ] at hsub
    have h2m : (2 : ℤ) ∣ (m : ℤ) := by
      rcases hsub with ⟨c, hc⟩
      refine ⟨c, mul_left_cancel₀ (show ((2 : ℤ) ^ s) ≠ 0 by positivity) ?_⟩
      linarith
    omega

private lemma henselSeq_spec {g : ℕ → ℤ}
    (hg : ∀ s q : ℕ, g (q + 2 ^ s) - g q ≡ (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)]) (s : ℕ) :
    henselSeq g s < 2 ^ s ∧
      ((2 : ℤ) ^ s) ∣ g (henselSeq g s) ∧
      2 ^ s ∣ (henselSeq g (s + 1) - henselSeq g s) ∧
      henselSeq g s ≤ henselSeq g (s + 1) := by
  induction s with
  | zero =>
      refine ⟨by simp [henselSeq], by simp, by simp, ?_⟩
      simp only [henselSeq]; split_ifs <;> omega
  | succ s ih =>
      have hstep : henselSeq g (s + 1) < 2 ^ (s + 1) ∧
          ((2 : ℤ) ^ (s + 1)) ∣ g (henselSeq g (s + 1)) := by
        simp only [henselSeq]
        split_ifs with hd
        · have hle_p : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ s)
          exact ⟨lt_of_lt_of_le ih.1 hle_p, hd⟩
        · refine ⟨by rw [pow_succ]; omega, ?_⟩
          rcases ih.2.1 with ⟨c, hc⟩
          have hcodd : ¬((2 : ℤ) ∣ c) := by
            rintro ⟨u, rfl⟩
            exact hd ⟨u, by rw [hc, pow_succ]; ring⟩
          have hc1 : (2 : ℤ) ∣ (c + 1) := by omega
          have hsh := Int.modEq_iff_dvd.mp (hg s (henselSeq g s)).symm
          have hadd : ((2 : ℤ) ^ (s + 1)) ∣ ((c + 1) * (2 : ℤ) ^ s) := by
            rcases hc1 with ⟨u, hu⟩
            exact ⟨u, by rw [hu, pow_succ]; ring⟩
          have htot := dvd_add hsh hadd
          have hring : g (henselSeq g s + 2 ^ s) - g (henselSeq g s) - (2 : ℤ) ^ s +
              (c + 1) * (2 : ℤ) ^ s = g (henselSeq g s + 2 ^ s) := by rw [hc]; ring
          rwa [hring] at htot
      refine ⟨hstep.1, hstep.2, ?_, ?_⟩
      · rw [henselSeq]; split_ifs <;> simp
      · conv_rhs => rw [henselSeq]
        split_ifs
        · exact le_rfl
        · exact Nat.le_add_right _ _

private lemma henselSeq_dvd_sub {g : ℕ → ℤ}
    (hg : ∀ s q : ℕ, g (q + 2 ^ s) - g q ≡ (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)])
    {a b : ℕ} (hab : a ≤ b) :
    henselSeq g a ≤ henselSeq g b ∧ 2 ^ a ∣ (henselSeq g b - henselSeq g a) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
      have hs := henselSeq_spec hg (a + d)
      refine ⟨le_trans ih.1 hs.2.2.2, ?_⟩
      have hsplit : henselSeq g (a + d + 1) - henselSeq g a =
          (henselSeq g (a + d + 1) - henselSeq g (a + d)) +
            (henselSeq g (a + d) - henselSeq g a) := by
        have := ih.1; have := hs.2.2.2; omega
      rw [show a + (d + 1) = a + d + 1 by omega, hsplit]
      exact dvd_add (dvd_trans (pow_dvd_pow 2 (by omega)) hs.2.2.1) ih.2

private lemma padicInt_two_pow_dvd_int {m : ℤ} {k : ℕ} :
    ((2 : ℤ_[2]) ^ k) ∣ (m : ℤ_[2]) ↔ ((2 : ℤ) ^ k) ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hd
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hmz : (m : ℤ_[2]) ≠ 0 := by exact_mod_cast hm0
      have hmem : (m : ℤ_[2]) ∈ (Ideal.span {((2 : ℕ) : ℤ_[2]) ^ k} : Ideal ℤ_[2]) := by
        rw [Nat.cast_ofNat]; exact Ideal.mem_span_singleton.mpr hd
      rw [PadicInt.mem_span_pow_iff_le_valuation (m : ℤ_[2]) hmz] at hmem
      have habs_ne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
      set v : ℕ := padicValNat 2 m.natAbs
      rcases (pow_padicValNat_dvd : 2 ^ v ∣ m.natAbs) with ⟨u, hu⟩
      have hu_odd : ¬(2 ∣ u) := by
        rintro ⟨w, rfl⟩
        have hv1 : 2 ^ (v + 1) ∣ m.natAbs := ⟨w, by rw [hu, pow_succ]; ring⟩
        have := (padicValNat_dvd_iff_le habs_ne).mp hv1; omega
      have hune : (u : ℤ_[2]) ≠ 0 := by
        have : u ≠ 0 := fun h0 => habs_ne (by rw [h0, mul_zero] at hu; exact hu)
        exact_mod_cast this
      have hval_u : (u : ℤ_[2]).valuation = 0 := by
        by_contra hv0
        have h1 : 1 ≤ (u : ℤ_[2]).valuation := by omega
        rw [← PadicInt.mem_span_pow_iff_le_valuation _ hune, pow_one,
          Ideal.mem_span_singleton, Nat.cast_ofNat] at h1
        have hu1 : u = 2 * (u / 2) + 1 := by omega
        have h1dvd : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
          set q : ℕ := u / 2
          have hsub : (1 : ℤ_[2]) = (u : ℤ_[2]) - (2 : ℤ_[2]) * (q : ℤ_[2]) := by
            have huq : u = 2 * q + 1 := hu1
            rw [huq]; push_cast; ring
          rw [hsub]; exact dvd_sub h1 (dvd_mul_right _ _)
        have hunit : IsUnit ((2 : ℕ) : ℤ_[2]) := by
          rw [Nat.cast_ofNat]; exact isUnit_of_dvd_one h1dvd
        have hnorm2 : ‖((2 : ℕ) : ℤ_[2])‖ < 1 := by rw [PadicInt.norm_p]; norm_num
        rw [PadicInt.isUnit_iff] at hunit; linarith
      have hma : ((m.natAbs : ℕ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ v * (u : ℤ_[2]) := by
        rw [hu]; push_cast; rfl
      have hval_m : (m : ℤ_[2]).valuation = v := by
        rcases Int.natAbs_eq m with h | h
        · have hm' : (m : ℤ_[2]) = ((m.natAbs : ℕ) : ℤ_[2]) := by
            conv_lhs => rw [h]
            simp
          rw [hm', hma, PadicInt.valuation_p_pow_mul v _ hune, hval_u, add_zero]
        · have hm' : (m : ℤ_[2]) = -((m.natAbs : ℕ) : ℤ_[2]) := by
            conv_lhs => rw [h]
            simp
          have hv1 : (-1 : ℤ_[2]).valuation = 0 := by
            have hsq := PadicInt.valuation_pow (-1 : ℤ_[2]) 2
            norm_num at hsq; exact hsq
          have hma_ne : ((m.natAbs : ℕ) : ℤ_[2]) ≠ 0 := by exact_mod_cast habs_ne
          rw [hm', neg_eq_neg_one_mul, PadicInt.valuation_mul (by norm_num) hma_ne,
            hv1, zero_add, hma, PadicInt.valuation_p_pow_mul v _ hune, hval_u, add_zero]
      exact Int.natCast_dvd.mpr (dvd_trans (pow_dvd_pow 2 (by omega)) ⟨u, hu⟩)
  · rintro ⟨q, rfl⟩
    exact ⟨(q : ℤ_[2]), by push_cast; rfl⟩

/-- Master 2-adic Hensel root existence, uniqueness, and exact valuation theorem: if `g : ℕ → ℕ`
takes strictly positive values and obeys `g(q + 2^s) - g(q) ≡ 2^s (mod 2^{s+1})` for all `s, q : ℕ`,
then there is a unique `ρ : ℤ_[2]` with `padicValNat 2 (g q) = ((q : ℤ_[2]) - ρ).valuation` for all
`q : ℕ`; moreover `(q : ℤ_[2]) ≠ ρ` for all `q : ℕ`, and `2^s | g q ↔ (2 : ℤ_[2])^s | (q - ρ)`. -/
private lemma existsUnique_padic_root_of_isometry (g : ℕ → ℕ)
    (hpos : ∀ q : ℕ, 0 < g q)
    (hshift : ∀ s q : ℕ, (g (q + 2 ^ s) : ℤ) - (g q : ℤ) ≡
      (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)]) :
    ∃ ρ : ℤ_[2],
      (∀ q : ℕ, (q : ℤ_[2]) ≠ ρ ∧
        padicValNat 2 (g q) = ((q : ℤ_[2]) - ρ).valuation) ∧
      (∀ s q : ℕ, 2 ^ s ∣ g q ↔ ((2 : ℤ_[2]) ^ s) ∣ ((q : ℤ_[2]) - ρ)) ∧
      (∀ ρ' : ℤ_[2],
        (∀ q : ℕ, padicValNat 2 (g q) = ((q : ℤ_[2]) - ρ').valuation) → ρ' = ρ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let gz : ℕ → ℤ := fun q => (g q : ℤ)
  let seq : ℕ → ℕ := henselSeq gz
  have hcau : IsCauSeq (padicNorm 2) (fun s => ((seq s : ℤ) : ℚ)) := by
    intro eps heps
    -- Pick `N` with `(2 : ℚ) ^ (-(N : ℤ)) < eps` since `2 ^ N > eps⁻¹`.
    obtain ⟨N, hN⟩ : ∃ N : ℕ, eps⁻¹ < (2 : ℚ) ^ N :=
      by
        refine ⟨(eps⁻¹).num.natAbs + 1, ?_⟩
        have hden : (1 : ℚ) ≤ ((eps⁻¹).den : ℚ) := by exact_mod_cast (eps⁻¹).pos
        set aN : ℕ := (eps⁻¹).num.natAbs
        set dN : ℕ := (eps⁻¹).den
        have hn_int : (eps⁻¹).num ≤ (aN : ℤ) := Int.le_natAbs
        have hnum : ((eps⁻¹).num : ℚ) ≤ (aN : ℚ) := by
          simpa only [Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr hn_int
        have hnn : (0 : ℚ) ≤ (aN : ℚ) := Nat.cast_nonneg _
        have hden_pos : (0 : ℚ) < (dN : ℚ) := by exact_mod_cast (eps⁻¹).pos
        have h1 : eps⁻¹ ≤ (aN : ℚ) := by
          have hnd : ((eps⁻¹).num : ℚ) / (dN : ℚ) = eps⁻¹ := Rat.num_div_den (eps⁻¹)
          rw [← hnd, div_le_iff₀ hden_pos]
          exact le_trans hnum (le_mul_of_one_le_right hnn hden)
        have h2 : ∀ k : ℕ, k < 2 ^ (k + 1) := fun k => by
          induction k with | zero => norm_num | succ k ih => rw [pow_succ]; omega
        exact lt_of_le_of_lt h1 (by exact_mod_cast h2 _)
    refine ⟨N, fun j hj => ?_⟩
    have ⟨hle, hdvd⟩ := henselSeq_dvd_sub (g := gz) hshift hj
    have hzdvd : ((2 : ℤ) ^ N) ∣ ((seq j : ℤ) - (seq N : ℤ)) := by
      have : (seq j : ℤ) - (seq N : ℤ) = ((seq j - seq N : ℕ) : ℤ) :=
        (Int.ofNat_sub hle).symm
      rw [this]; exact_mod_cast hdvd
    have hnorm : padicNorm 2 (((seq j : ℤ) - (seq N : ℤ) : ℤ) : ℚ) ≤ (2 : ℚ) ^ (-(N : ℤ)) :=
      (padicNorm.dvd_iff_norm_le (p := 2) (n := N) (z := (seq j : ℤ) - (seq N : ℤ))).mp hzdvd
    have hlt : (2 : ℚ) ^ (-(N : ℤ)) < eps := by
      rw [zpow_neg, zpow_natCast]
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ N := by positivity
      rw [inv_lt_comm₀ h2pos heps]
      exact hN
    simpa [Int.cast_sub] using lt_of_le_of_lt hnorm hlt
  set ρ : ℤ_[2] := PadicInt.ofIntSeq (fun s => (seq s : ℤ)) hcau
  -- For every `s : ℕ`, `(2 : ℤ_[2]) ^ s | (ρ - seq s)` by explicit Cauchy quotient sequence.
  have hρ_approx : ∀ s : ℕ, ((2 : ℤ_[2]) ^ s) ∣ (ρ - (seq s : ℤ_[2])) := by
    intro s
    let qfun : ℕ → ℤ := fun j => ((seq (max j s) : ℤ) - (seq s : ℤ)) / (2 : ℤ) ^ s
    have hq_mul : ∀ j : ℕ, (2 : ℤ) ^ s * qfun j = (seq (max j s) : ℤ) - (seq s : ℤ) := by
      intro j
      refine Int.mul_ediv_cancel' ?_
      have ⟨hle, hdvd⟩ := henselSeq_dvd_sub (g := gz) hshift (Nat.le_max_right j s)
      rw [show (seq (max j s) : ℤ) - (seq s : ℤ) = ((seq (max j s) - seq s : ℕ) : ℤ) from
        (Int.ofNat_sub hle).symm]
      exact_mod_cast hdvd
    have hqcau : IsCauSeq (padicNorm 2) (fun j => (qfun j : ℚ)) := by
      intro eps heps
      obtain ⟨N, hN⟩ : ∃ N : ℕ, eps⁻¹ < (2 : ℚ) ^ N :=
        by
        refine ⟨(eps⁻¹).num.natAbs + 1, ?_⟩
        have hden : (1 : ℚ) ≤ ((eps⁻¹).den : ℚ) := by exact_mod_cast (eps⁻¹).pos
        set aN : ℕ := (eps⁻¹).num.natAbs
        set dN : ℕ := (eps⁻¹).den
        have hn_int : (eps⁻¹).num ≤ (aN : ℤ) := Int.le_natAbs
        have hnum : ((eps⁻¹).num : ℚ) ≤ (aN : ℚ) := by
          simpa only [Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr hn_int
        have hnn : (0 : ℚ) ≤ (aN : ℚ) := Nat.cast_nonneg _
        have hden_pos : (0 : ℚ) < (dN : ℚ) := by exact_mod_cast (eps⁻¹).pos
        have h1 : eps⁻¹ ≤ (aN : ℚ) := by
          have hnd : ((eps⁻¹).num : ℚ) / (dN : ℚ) = eps⁻¹ := Rat.num_div_den (eps⁻¹)
          rw [← hnd, div_le_iff₀ hden_pos]
          exact le_trans hnum (le_mul_of_one_le_right hnn hden)
        have h2 : ∀ k : ℕ, k < 2 ^ (k + 1) := fun k => by
          induction k with | zero => norm_num | succ k ih => rw [pow_succ]; omega
        exact lt_of_le_of_lt h1 (by exact_mod_cast h2 _)
      refine ⟨N + s, fun j hj => ?_⟩
      have hdiff_mul : (2 : ℤ) ^ s * (qfun j - qfun (N + s)) =
          (seq j : ℤ) - (seq (N + s) : ℤ) := by
        rw [mul_sub, hq_mul j, hq_mul (N + s), Nat.max_eq_left (by omega),
          Nat.max_eq_left (by omega)]
        ring
      have ⟨hle, hdvd⟩ := henselSeq_dvd_sub (g := gz) hshift hj
      have hzd : ((2 : ℤ) ^ (N + s)) ∣ ((seq j : ℤ) - (seq (N + s) : ℤ)) := by
        rw [show (seq j : ℤ) - (seq (N + s) : ℤ) = ((seq j - seq (N + s) : ℕ) : ℤ) from
          (Int.ofNat_sub hle).symm]
        exact_mod_cast hdvd
      have hqd : ((2 : ℤ) ^ N) ∣ (qfun j - qfun (N + s)) := by
        rcases hzd with ⟨c, hc⟩
        refine ⟨c, mul_left_cancel₀ (show ((2 : ℤ) ^ s) ≠ 0 by positivity) ?_⟩
        rw [hdiff_mul, hc, pow_add]; ring
      have hnorm : padicNorm 2 (((qfun j - qfun (N + s) : ℤ) : ℚ)) ≤ (2 : ℚ) ^ (-(N : ℤ)) :=
        (padicNorm.dvd_iff_norm_le (p := 2) (n := N) (z := qfun j - qfun (N + s))).mp
          (by simpa using hqd)
      have hlt : (2 : ℚ) ^ (-(N : ℤ)) < eps := by
        rw [zpow_neg, zpow_natCast]
        exact (inv_lt_comm₀ heps (by positivity)).mp hN
      simpa [Int.cast_sub] using lt_of_le_of_lt hnorm hlt
    refine ⟨PadicInt.ofIntSeq qfun hqcau, ?_⟩
    apply PadicInt.ext
    change Padic.mk _ - Padic.mk _ = Padic.mk _ * Padic.mk _
    have hsub : (ρ : ℚ_[2]) - ((seq s : ℤ_[2]) : ℚ_[2]) =
        Padic.mk (⟨fun j => ((seq j : ℤ) : ℚ), hcau⟩ -
          CauSeq.const (padicNorm 2) ((seq s : ℤ) : ℚ)) := rfl
    have hmul : (((2 : ℤ_[2]) ^ s * PadicInt.ofIntSeq qfun hqcau : ℤ_[2]) : ℚ_[2]) =
        Padic.mk (CauSeq.const (padicNorm 2) ((2 : ℚ) ^ s) *
          ⟨fun j => (qfun j : ℚ), hqcau⟩) := by
      have h2s : (((2 : ℤ_[2]) ^ s : ℤ_[2]) : ℚ_[2]) =
          Padic.mk (CauSeq.const (padicNorm 2) ((2 : ℚ) ^ s)) := by
        push_cast; rfl
      change (((2 : ℤ_[2]) ^ s : ℤ_[2]) : ℚ_[2]) *
        ((PadicInt.ofIntSeq qfun hqcau : ℤ_[2]) : ℚ_[2]) = _
      rw [h2s]; rfl
    change (ρ : ℚ_[2]) - ((seq s : ℤ_[2]) : ℚ_[2]) =
      (((2 : ℤ_[2]) ^ s * PadicInt.ofIntSeq qfun hqcau : ℤ_[2]) : ℚ_[2])
    rw [hsub, hmul, Padic.mk_eq]
    intro eps heps
    refine ⟨s, fun j hj => ?_⟩
    have heq : ((seq j : ℤ) : ℚ) - ((seq s : ℤ) : ℚ) - (2 : ℚ) ^ s * (qfun j : ℚ) = 0 := by
      have hq' := hq_mul j
      rw [Nat.max_eq_left hj] at hq'
      have hzq : (2 : ℚ) ^ s * (qfun j : ℚ) = ((seq j : ℤ) : ℚ) - ((seq s : ℤ) : ℚ) := by
        simpa using congr_arg (fun z : ℤ => (z : ℚ)) hq'
      linarith
    change padicNorm 2 (((seq j : ℤ) : ℚ) - ((seq s : ℤ) : ℚ) - (2 : ℚ) ^ s * (qfun j : ℚ)) < eps
    rw [heq, padicNorm.zero]; exact heps
  -- Exact equivalence `2^s | g q ↔ (2 : ℤ_[2])^s | (q - ρ)` for all `s, q : ℕ`.
  have hdvd_iff : ∀ s q : ℕ, 2 ^ s ∣ g q ↔ ((2 : ℤ_[2]) ^ s) ∣ ((q : ℤ_[2]) - ρ) := by
    intro s q
    have hgs : ((2 : ℤ) ^ s) ∣ gz (seq s) := (henselSeq_spec hshift s).2.1
    have hsplit : (q : ℤ_[2]) - ρ =
        (((q : ℤ) - (seq s : ℤ) : ℤ) : ℤ_[2]) - (ρ - (seq s : ℤ_[2])) := by push_cast; ring
    have hrhs : ((2 : ℤ_[2]) ^ s) ∣ ((q : ℤ_[2]) - ρ) ↔
        ((2 : ℤ) ^ s) ∣ ((q : ℤ) - (seq s : ℤ)) := by
      rw [hsplit, dvd_sub_left (hρ_approx s), padicInt_two_pow_dvd_int]
    rw [hrhs]
    -- Compare `2^s | g q` with `2^s | (q - seq s)` via `dyadic_isometry_diff`.
    have hlhs : 2 ^ s ∣ g q ↔ ((2 : ℤ) ^ s) ∣ (gz q - gz (seq s)) := by
      have hz : 2 ^ s ∣ g q ↔ ((2 : ℤ) ^ s) ∣ gz q := by
        simp only [gz]; exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
      rw [hz, dvd_sub_left hgs]
    rw [hlhs]
    have hsymm : ∀ a b : ℕ, a ≤ b →
        (((2 : ℤ) ^ s) ∣ (gz b - gz a) ↔ 2 ^ s ∣ (b - a)) := by
      intro a b hab
      set d : ℕ := b - a
      have hb : b = a + d := by omega
      rw [hb]
      rcases eq_or_ne d 0 with hd0 | hd0
      · simp [hd0]
      · set v : ℕ := padicValNat 2 d
        have hvd : 2 ^ v ∣ d := pow_padicValNat_dvd
        rcases hvd with ⟨m, hm⟩
        have hmodd : m % 2 = 1 := by
          by_contra hne
          have h2 : 2 ∣ m := by omega
          rcases h2 with ⟨u, rfl⟩
          have : 2 ^ (v + 1) ∣ d := ⟨u, by rw [hm, pow_succ]; ring⟩
          have hle : v + 1 ≤ padicValNat 2 d := (padicValNat_dvd_iff_le hd0).mp this
          omega
        rw [hm]
        have ⟨hd1, hnd2⟩ := dyadic_isometry_diff (g := gz) hshift v a m
        rcases le_or_gt s v with hsv | hvs
        · exact ⟨fun _ => dvd_mul_of_dvd_left (pow_dvd_pow 2 hsv) m,
            fun _ => dvd_trans (pow_dvd_pow 2 hsv) hd1⟩
        · constructor
          · intro hbad
            exact absurd (dvd_trans (pow_dvd_pow 2 (by omega)) hbad) (hnd2 hmodd)
          · intro hbad
            have hle : s ≤ padicValNat 2 d :=
              (padicValNat_dvd_iff_le hd0).mp (by rwa [hm])
            omega
    rcases le_total (seq s) q with hle | hle
    · rw [hsymm (seq s) q hle,
        show (q : ℤ) - (seq s : ℤ) = ((q - seq s : ℕ) : ℤ) from (Int.ofNat_sub hle).symm]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    · have h1 : ((2 : ℤ) ^ s) ∣ (gz q - gz (seq s)) ↔ ((2 : ℤ) ^ s) ∣ (gz (seq s) - gz q) := by
        rw [show gz q - gz (seq s) = -(gz (seq s) - gz q) by ring, dvd_neg]
      have h2 : ((2 : ℤ) ^ s) ∣ ((q : ℤ) - (seq s : ℤ)) ↔
          ((2 : ℤ) ^ s) ∣ ((seq s : ℤ) - (q : ℤ)) := by
        rw [show (q : ℤ) - (seq s : ℤ) = -((seq s : ℤ) - (q : ℤ)) by ring, dvd_neg]
      rw [h1, h2, hsymm q (seq s) hle,
        show (seq s : ℤ) - (q : ℤ) = ((seq s - q : ℕ) : ℤ) from (Int.ofNat_sub hle).symm]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  have hval : ∀ q : ℕ, (q : ℤ_[2]) ≠ ρ ∧
      padicValNat 2 (g q) = ((q : ℤ_[2]) - ρ).valuation := by
    intro q
    have hgne : g q ≠ 0 := Nat.ne_of_gt (hpos q)
    set v : ℕ := padicValNat 2 (g q)
    have hdv : 2 ^ v ∣ g q := pow_padicValNat_dvd
    have hndv : ¬(2 ^ (v + 1) ∣ g q) := by
      intro hbad
      have := (padicValNat_dvd_iff_le hgne).mp hbad
      omega
    have hne : (q : ℤ_[2]) ≠ ρ := by
      intro heq
      apply hndv
      rw [hdvd_iff (v + 1) q, heq, sub_self]
      exact dvd_zero _
    have hsub_ne : (q : ℤ_[2]) - ρ ≠ 0 := sub_ne_zero.mpr hne
    have hle : v ≤ ((q : ℤ_[2]) - ρ).valuation := by
      rw [← PadicInt.mem_span_pow_iff_le_valuation _ hsub_ne, Ideal.mem_span_singleton,
        Nat.cast_ofNat, ← hdvd_iff v q]
      exact hdv
    have hlt : ¬(v + 1 ≤ ((q : ℤ_[2]) - ρ).valuation) := by
      rw [← PadicInt.mem_span_pow_iff_le_valuation _ hsub_ne, Ideal.mem_span_singleton,
        Nat.cast_ofNat, ← hdvd_iff (v + 1) q]
      exact hndv
    exact ⟨hne, by omega⟩
  refine ⟨ρ, hval, hdvd_iff, ?_⟩
  intro ρ' hρ'
  by_contra hne
  have hdiff_ne : ρ' - ρ ≠ 0 := sub_ne_zero.mpr hne
  set w : ℕ := (ρ' - ρ).valuation
  have hnot : ¬(((2 : ℤ_[2]) ^ (w + 1)) ∣ (ρ' - ρ)) := by
    rw [← Ideal.mem_span_singleton,
      show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rw [Nat.cast_ofNat],
      PadicInt.mem_span_pow_iff_le_valuation _ hdiff_ne]
    omega
  apply hnot
  set q : ℕ := seq (w + 1)
  have hd1 : ((2 : ℤ_[2]) ^ (w + 1)) ∣ (ρ - (q : ℤ_[2])) := hρ_approx (w + 1)
  have hdq : 2 ^ (w + 1) ∣ g q := by
    have hz : ((2 : ℤ) ^ (w + 1)) ∣ (g q : ℤ) :=
      (henselSeq_spec (g := gz) hshift (w + 1)).2.1
    exact_mod_cast hz
  have hvq : w + 1 ≤ padicValNat 2 (g q) :=
    (padicValNat_dvd_iff_le (Nat.ne_of_gt (hpos q))).mp hdq
  have hd2 : ((2 : ℤ_[2]) ^ (w + 1)) ∣ ((q : ℤ_[2]) - ρ') := by
    rcases eq_or_ne ((q : ℤ_[2]) - ρ') 0 with h0 | hsne
    · simp [h0]
    · rw [← Ideal.mem_span_singleton,
        show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rw [Nat.cast_ofNat],
        PadicInt.mem_span_pow_iff_le_valuation _ hsne, ← hρ' q]
      exact hvq
  have hsum' := dvd_neg.mpr (dvd_add hd1 hd2)
  convert hsum' using 1
  ring

/-- Higher-order binomial truncation lemma: if `B = U^d - I ∈ F_{b, c}`, then the `p`-th forward
difference `sum_{j=0}^p (-1)^{p-j} C(p, j) v(m + d * j, i)` is divisible by `2^{p * c - i / b}`. -/
private lemma oddShiftTri_fwdDiff_dvd (p m i : ℕ) (hi : i / 4 ≤ 2 * p) :
    ((2 : ℤ) ^ (2 * p - i / 4)) ∣
      ∑ t ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ (p - t) * (p.choose t : ℤ) * (oddShiftTri (m + 8 * t) i : ℤ) := by
  set B : InfMat := matSub (matPow 1 oddOp 8) matId
  have hB : BlockFilt 4 2 B := by simpa using (oddOp_dyadic 1).1
  have hB_up : UpperBand 8 B :=
    upperBand_sub (by simpa using upperBand_matPow upperBand_oddOp 8)
      (upperBand_mono (by omega) upperBand_id)
  have hpow : ∀ n : ℕ, BlockFilt 4 (2 * n) (matPow 8 B n) := by
    intro n
    induction n with
    | zero =>
        intro a c
        by_cases h : a = c
        · subst h; exact ⟨0, by omega, by simp [matPow, matId]⟩
        · exact ⟨c / 4, by omega, by simp [matPow, matId, h]⟩
    | succ n ih =>
        simpa [matPow, Nat.mul_succ, Nat.add_comm] using
          blockFilt_mulB (u := 8 * n) hB ih
  have hact_diff : ∀ n q k : ℕ,
      ∑ t ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (oddShiftTri (q + 8 * t) k : ℤ) =
        ∑ j ∈ Finset.range (q + 1), matPow 8 B n k j * (oddShiftTri q j : ℤ) := by
    intro n
    induction n with
    | zero =>
        intro q k
        rw [Finset.sum_range_one]
        simp only [Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one,
          one_mul, mul_zero, add_zero, matPow, matId]
        rcases le_or_gt k q with hle | hgt
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hne; rw [if_neg (Ne.symm hne), zero_mul]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [oddShiftTri_gt hgt, Nat.cast_zero, Finset.sum_eq_zero]
          intro j hj; rw [Finset.mem_range] at hj; rw [if_neg (by omega), zero_mul]
    | succ n ih =>
        intro q k
        have hpascal :
            ∑ t ∈ Finset.range (n + 2),
                (-1 : ℤ) ^ (n + 1 - t) * ((n + 1).choose t : ℤ) *
                  (oddShiftTri (q + 8 * t) k : ℤ) =
              (∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (oddShiftTri ((q + 8) + 8 * t) k : ℤ)) -
              (∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (oddShiftTri (q + 8 * t) k : ℤ)) := by
          have hs1 : ∑ t ∈ Finset.range (n + 2),
              (-1 : ℤ) ^ (n + 1 - t) * ((n + 1).choose t : ℤ) *
                (oddShiftTri (q + 8 * t) k : ℤ) =
              (-1 : ℤ) ^ (n + 1) * (oddShiftTri q k : ℤ) +
                ∑ t ∈ Finset.range (n + 1),
                  (-1 : ℤ) ^ (n - t) * ((n.choose t : ℤ) + (n.choose (t + 1) : ℤ)) *
                    (oddShiftTri (q + 8 * (t + 1)) k : ℤ) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero,
              add_zero, add_comm]
            congr 1
            apply Finset.sum_congr rfl
            intro t _
            rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
          have hs2 : ∑ t ∈ Finset.range (n + 1),
              (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (oddShiftTri (q + 8 * t) k : ℤ) =
              (-1 : ℤ) ^ n * (oddShiftTri q k : ℤ) +
                ∑ t ∈ Finset.range n,
                  (-1 : ℤ) ^ (n - (t + 1)) * (n.choose (t + 1) : ℤ) *
                    (oddShiftTri (q + 8 * (t + 1)) k : ℤ) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero,
              add_zero]
            ring
          have hs2' : ∑ t ∈ Finset.range n,
              (-1 : ℤ) ^ (n - (t + 1)) * (n.choose (t + 1) : ℤ) *
                (oddShiftTri (q + 8 * (t + 1)) k : ℤ) =
              -∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose (t + 1) : ℤ) *
                  (oddShiftTri (q + 8 * (t + 1)) k : ℤ) := by
            rw [Finset.sum_range_succ (f := fun t =>
              (-1 : ℤ) ^ (n - t) * (n.choose (t + 1) : ℤ) *
                (oddShiftTri (q + 8 * (t + 1)) k : ℤ))]
            simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
              ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro t ht; rw [Finset.mem_range] at ht
            have : n - t = (n - (t + 1)) + 1 := by omega
            rw [this, pow_succ]; ring
          rw [hs1, hs2, hs2', pow_succ (-1 : ℤ) n]
          have : ∑ t ∈ Finset.range (n + 1),
              (-1 : ℤ) ^ (n - t) * ((n.choose t : ℤ) + (n.choose (t + 1) : ℤ)) *
                (oddShiftTri (q + 8 * (t + 1)) k : ℤ) =
              (∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (oddShiftTri ((q + 8) + 8 * t) k : ℤ)) +
              (∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose (t + 1) : ℤ) *
                  (oddShiftTri (q + 8 * (t + 1)) k : ℤ)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro t _; rw [show q + 8 * (t + 1) = (q + 8) + 8 * t by ring]; ring
          rw [this]; ring
        rw [hpascal, ih (q + 8) k, ih q k]
        have hext : ∑ j ∈ Finset.range (q + 1), matPow 8 B n k j * (oddShiftTri q j : ℤ) =
            ∑ j ∈ Finset.range (q + 8 + 1), matPow 8 B n k j * (oddShiftTri q j : ℤ) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j _ hnot; rw [Finset.mem_range] at hnot
          simp [oddShiftTri_gt (show q < j by omega)]
        rw [hext, ← Finset.sum_sub_distrib]
        have hB1 : ∀ l : ℕ, (oddShiftTri (q + 8) l : ℤ) - (oddShiftTri q l : ℤ) =
            ∑ j ∈ Finset.range (q + 1), B l j * (oddShiftTri q j : ℤ) := by
          intro l
          rw [oddOp_act 8 q l]
          have hid : (oddShiftTri q l : ℤ) =
              ∑ j ∈ Finset.range (q + 1), matId l j * (oddShiftTri q j : ℤ) := by
            rcases le_or_gt l q with hle | hgt
            · rw [Finset.sum_eq_single l]
              · simp [matId]
              · intro j _ hne; simp [matId, Ne.symm hne]
              · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
            · rw [oddShiftTri_gt hgt, Nat.cast_zero, Finset.sum_eq_zero]
              intro j hj; rw [Finset.mem_range] at hj; simp [matId, show l ≠ j by omega]
          conv_lhs => rhs; rw [hid]
          simp only [B, matSub, sub_mul, Finset.sum_sub_distrib]
        simp_rw [← mul_sub, hB1, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hpow1 : matPow 8 B 1 = B := by
          funext a b; simp [matPow, matMulB, matId]
        have hcomm : matPow 8 B (n + 1) = matMulB 8 (matPow 8 B n) B := by
          have h := matPow_add hB_up n 1
          simp only [Nat.mul_one, hpow1] at h; exact h
        rw [hcomm]
        apply Finset.sum_congr rfl
        intro j hj; rw [Finset.mem_range] at hj
        simp only [matMulB, ← Finset.sum_mul]; congr 1; symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hnot; rw [Finset.mem_range] at hnot; simp [hB_up l j (by omega)]
  rw [hact_diff p m i]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_left (blockFilt_dvd (hpow p) i j (2 * p - i / 4) (by omega)) _

private lemma evenShiftTri_fwdDiff_dvd (p m i : ℕ) (hm : 1 ≤ m) (hi : i / 2 ≤ 2 * p) :
    ((2 : ℤ) ^ (2 * p - i / 2)) ∣
      ∑ t ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ (p - t) * (p.choose t : ℤ) * (evenShiftTri (m + 6 * t) i : ℤ) := by
  set B : InfMat := matSub (matPow 1 evenOp 6) matId
  have hB : BlockFilt 2 2 B := by simpa using evenOp_dyadic 1
  have hB_up : UpperBand 6 B :=
    upperBand_sub (by simpa using upperBand_matPow upperBand_evenOp 6)
      (upperBand_mono (by omega) upperBand_id)
  have hpow : ∀ n : ℕ, BlockFilt 2 (2 * n) (matPow 6 B n) := by
    intro n
    induction n with
    | zero =>
        intro a c
        by_cases h : a = c
        · subst h; exact ⟨0, by omega, by simp [matPow, matId]⟩
        · exact ⟨c / 2, by omega, by simp [matPow, matId, h]⟩
    | succ n ih =>
        simpa [matPow, Nat.mul_succ, Nat.add_comm] using blockFilt_mulB (u := 6 * n) hB ih
  obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
  have hact_diff : ∀ n q k : ℕ,
      ∑ t ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (evenShiftTri (q + 1 + 6 * t) k : ℤ) =
        ∑ j ∈ Finset.range (q + 1), matPow 6 B n k j * (evenShiftTri (q + 1) j : ℤ) := by
    intro n
    induction n with
    | zero =>
        intro q k
        rw [Finset.sum_range_one]
        simp only [Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one,
          one_mul, mul_zero, add_zero, matPow, matId]
        rcases le_or_gt k q with hle | hgt
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hne; rw [if_neg (Ne.symm hne), zero_mul]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [evenShiftTri_gt (Nat.succ_pos q) (show q + 1 ≤ k by omega), Nat.cast_zero,
            Finset.sum_eq_zero]
          intro j hj; rw [Finset.mem_range] at hj; rw [if_neg (by omega), zero_mul]
    | succ n ih =>
        intro q k
        have hpascal :
            ∑ t ∈ Finset.range (n + 2),
                (-1 : ℤ) ^ (n + 1 - t) * ((n + 1).choose t : ℤ) *
                  (evenShiftTri (q + 1 + 6 * t) k : ℤ) =
              (∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) *
                  (evenShiftTri ((q + 6) + 1 + 6 * t) k : ℤ)) -
              (∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (evenShiftTri (q + 1 + 6 * t) k : ℤ)) := by
          have hs1 : ∑ t ∈ Finset.range (n + 2),
              (-1 : ℤ) ^ (n + 1 - t) * ((n + 1).choose t : ℤ) *
                (evenShiftTri (q + 1 + 6 * t) k : ℤ) =
              (-1 : ℤ) ^ (n + 1) * (evenShiftTri (q + 1) k : ℤ) +
                ∑ t ∈ Finset.range (n + 1),
                  (-1 : ℤ) ^ (n - t) * ((n.choose t : ℤ) + (n.choose (t + 1) : ℤ)) *
                    (evenShiftTri (q + 1 + 6 * (t + 1)) k : ℤ) := by
            rw [Finset.sum_range_succ', add_comm]
            simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero,
              add_zero]
            congr 1; apply Finset.sum_congr rfl; intro t _
            rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
          have hs2 : ∑ t ∈ Finset.range (n + 1),
              (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) * (evenShiftTri (q + 1 + 6 * t) k : ℤ) =
              (-1 : ℤ) ^ n * (evenShiftTri (q + 1) k : ℤ) +
                ∑ t ∈ Finset.range n,
                  (-1 : ℤ) ^ (n - (t + 1)) * (n.choose (t + 1) : ℤ) *
                    (evenShiftTri (q + 1 + 6 * (t + 1)) k : ℤ) := by
            rw [Finset.sum_range_succ']; simp [add_comm]
          have hs2' : ∑ t ∈ Finset.range n,
              (-1 : ℤ) ^ (n - (t + 1)) * (n.choose (t + 1) : ℤ) *
                (evenShiftTri (q + 1 + 6 * (t + 1)) k : ℤ) =
              -∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose (t + 1) : ℤ) *
                  (evenShiftTri (q + 1 + 6 * (t + 1)) k : ℤ) := by
            rw [Finset.sum_range_succ (f := fun t =>
              (-1 : ℤ) ^ (n - t) * (n.choose (t + 1) : ℤ) *
                (evenShiftTri (q + 1 + 6 * (t + 1)) k : ℤ))]
            simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
              ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro t ht; rw [Finset.mem_range] at ht
            rw [show n - t = (n - (t + 1)) + 1 by omega, pow_succ]; ring
          rw [hs1, hs2, hs2', pow_succ (-1 : ℤ) n]
          have : ∑ t ∈ Finset.range (n + 1),
              (-1 : ℤ) ^ (n - t) * ((n.choose t : ℤ) + (n.choose (t + 1) : ℤ)) *
                (evenShiftTri (q + 1 + 6 * (t + 1)) k : ℤ) =
              (∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose t : ℤ) *
                  (evenShiftTri ((q + 6) + 1 + 6 * t) k : ℤ)) +
              (∑ t ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ (n - t) * (n.choose (t + 1) : ℤ) *
                  (evenShiftTri (q + 1 + 6 * (t + 1)) k : ℤ)) := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _
            rw [show q + 1 + 6 * (t + 1) = (q + 6) + 1 + 6 * t by ring]; ring
          rw [this]; ring
        rw [hpascal, ih (q + 6) k, ih q k]
        have hext : ∑ j ∈ Finset.range (q + 1), matPow 6 B n k j * (evenShiftTri (q + 1) j : ℤ) =
            ∑ j ∈ Finset.range (q + 6 + 1), matPow 6 B n k j * (evenShiftTri (q + 1) j : ℤ) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j _ hnot; rw [Finset.mem_range] at hnot
          rw [evenShiftTri_gt (Nat.succ_pos q) (show q + 1 ≤ j by omega)]; simp
        rw [hext, ← Finset.sum_sub_distrib]
        have hB1 : ∀ l : ℕ, (evenShiftTri (q + 6 + 1) l : ℤ) - (evenShiftTri (q + 1) l : ℤ) =
            ∑ j ∈ Finset.range (q + 1), B l j * (evenShiftTri (q + 1) j : ℤ) := by
          intro l
          rw [show q + 6 + 1 = q + 1 + 6 by omega, evenOp_act 6 q l]
          have hid : (evenShiftTri (q + 1) l : ℤ) =
              ∑ j ∈ Finset.range (q + 1), matId l j * (evenShiftTri (q + 1) j : ℤ) := by
            rcases le_or_gt l q with hle | hgt
            · rw [Finset.sum_eq_single l]
              · simp [matId]
              · intro j _ hne; simp [matId, Ne.symm hne]
              · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
            · rw [evenShiftTri_gt (Nat.succ_pos q) (by omega), Nat.cast_zero, Finset.sum_eq_zero]
              intro j hj; rw [Finset.mem_range] at hj; simp [matId, show l ≠ j by omega]
          conv_lhs => rhs; rw [hid]
          simp only [B, matSub, sub_mul, Finset.sum_sub_distrib]
        simp_rw [← mul_sub, hB1, Finset.mul_sum, ← mul_assoc]
        have hpow1 : matPow 6 B 1 = B := by
          funext a b; simp [matPow, matMulB, matId]
        have hstep_pow : matPow 6 B (n + 1) = matMulB 6 (matPow 6 B n) B := by
          have h := matPow_add hB_up n 1
          simp only [Nat.mul_one, hpow1] at h; exact h
        rw [Finset.sum_comm, hstep_pow]
        apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
        simp only [matMulB, ← Finset.sum_mul]; congr 1; symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro l _ hnot; rw [Finset.mem_range] at hnot; simp [hB_up l j (by omega)]
  rw [hact_diff p m0 i]
  apply Finset.dvd_sum; intro j _
  exact dvd_mul_of_dvd_left (blockFilt_dvd (hpow p) i j (2 * p - i / 2) (by omega)) _

/-- Discrete Newton interpolation modulo `M`: if all `p`-th forward differences of `f : ℕ → ℤ` are
divisible by `M`, then `f q ≡ sum_{r=0}^{p-1} (Δ^r f 0) * C(q, r) (mod M)` for all `q : ℕ`. -/
private lemma newton_interp_mod (f : ℕ → ℤ) (M : ℤ) (p : ℕ)
    (hd : ∀ q : ℕ, M ∣ ∑ t ∈ Finset.range (p + 1),
      (-1 : ℤ) ^ (p - t) * (p.choose t : ℤ) * f (q + t)) :
    ∀ q : ℕ, M ∣ (f q - ∑ r ∈ Finset.range p,
      (∑ t ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * f t) *
        (q.choose r : ℤ)) := by
  let df : ℕ → ℕ → ℤ := fun r q =>
    ∑ t ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * f (q + t)
  have hdf_step : ∀ r q : ℕ, df (r + 1) q = df r (q + 1) - df r q := by
    intro r q
    simp only [df]
    have h1 : ∑ t ∈ Finset.range (r + 2),
        (-1 : ℤ) ^ (r + 1 - t) * ((r + 1).choose t : ℤ) * f (q + t) =
        (-1 : ℤ) ^ (r + 1) * f q +
          ∑ t ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (r - t) * ((r.choose t : ℤ) + (r.choose (t + 1) : ℤ)) *
              f (q + (t + 1)) := by
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, add_zero, add_comm]
      congr 1; apply Finset.sum_congr rfl; intro t _
      rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
    have h2 : ∑ t ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * f (q + t) =
        (-1 : ℤ) ^ r * f q -
          ∑ t ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (r - t) * (r.choose (t + 1) : ℤ) * f (q + (t + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, add_comm]
      have htail : ∑ t ∈ Finset.range r,
          (-1 : ℤ) ^ (r - (t + 1)) * (r.choose (t + 1) : ℤ) * f (q + (t + 1)) =
          -∑ t ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (r - t) * (r.choose (t + 1) : ℤ) * f (q + (t + 1)) := by
        rw [Finset.sum_range_succ (f := fun t =>
          (-1 : ℤ) ^ (r - t) * (r.choose (t + 1) : ℤ) * f (q + (t + 1)))]
        simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
          ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro t ht; rw [Finset.mem_range] at ht
        rw [show r - t = (r - (t + 1)) + 1 by omega, pow_succ]; ring
      rw [htail]; ring
    rw [h1, h2, pow_succ (-1 : ℤ) r]
    have : ∑ t ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - t) * ((r.choose t : ℤ) + (r.choose (t + 1) : ℤ)) * f (q + (t + 1)) =
        (∑ t ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * f (q + 1 + t)) +
        (∑ t ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r - t) * (r.choose (t + 1) : ℤ) * f (q + (t + 1))) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _
      rw [show q + (t + 1) = q + 1 + t by omega]; ring
    rw [this]; ring
  have hbinom : ∀ q : ℕ, f q = ∑ r ∈ Finset.range (q + 1), df r 0 * (q.choose r : ℤ) := by
    intro q
    induction q with
    | zero => simp [df]
    | succ q ih =>
        have hgen : ∀ n a : ℕ, f (a + n) =
            ∑ r ∈ Finset.range (n + 1), df r a * (n.choose r : ℤ) := by
          intro n
          induction n with
          | zero => intro a; simp [df]
          | succ n ihn =>
              intro a
              have h1 := ihn (a + 1)
              have h2 := ihn a
              have hsub : ∀ r, df r (a + 1) = df r a + df (r + 1) a := fun r => by
                linarith [hdf_step r a]
              rw [show a + (n + 1) = a + 1 + n by omega, h1]
              simp_rw [hsub, add_mul, Finset.sum_add_distrib]
              rw [Finset.sum_range_succ' (fun r => df r a * (n.choose r : ℤ)) n,
                Finset.sum_range_succ (fun r => df (r + 1) a * (n.choose r : ℤ)) n]
              simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.choose_self]
              rw [Finset.sum_range_succ' (fun r => df r a * ((n + 1).choose r : ℤ)) (n + 1),
                Finset.sum_range_succ (fun k => df (k + 1) a * ((n + 1).choose (k + 1) : ℤ)) n]
              simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one]
              have hcomb : ∑ k ∈ Finset.range n, df (k + 1) a * (n.choose (k + 1) : ℤ) +
                  ∑ k ∈ Finset.range n, df (k + 1) a * (n.choose k : ℤ) =
                  ∑ k ∈ Finset.range n, df (k + 1) a * ((n + 1).choose (k + 1) : ℤ) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro k _
                rw [Nat.choose_succ_succ, Nat.cast_add]; ring
              linarith
        simpa using hgen (q + 1) 0
  have hdf_dvd : ∀ r : ℕ, p ≤ r → ∀ q : ℕ, M ∣ df r q := by
    intro r hr
    obtain ⟨u, rfl⟩ : ∃ u, r = p + u := ⟨r - p, by omega⟩
    clear hr
    induction u with
    | zero => simpa [df] using hd
    | succ u ih =>
        intro q
        rw [show p + (u + 1) = (p + u) + 1 by omega, hdf_step]
        exact dvd_sub (ih (q + 1)) (ih q)
  intro q
  have hsum_eq' : ∑ r ∈ Finset.range p,
      (∑ t ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * f t) *
        (q.choose r : ℤ) =
      ∑ r ∈ Finset.range p, df r 0 * (q.choose r : ℤ) := by
    apply Finset.sum_congr rfl; intro r _; simp only [df, zero_add]
  rw [hsum_eq', hbinom q]
  rcases lt_or_ge q p with hlt | hge
  · have hext : ∑ r ∈ Finset.range (q + 1), df r 0 * (q.choose r : ℤ) =
        ∑ r ∈ Finset.range p, df r 0 * (q.choose r : ℤ) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro r _ hnot; rw [Finset.mem_range] at hnot
      simp [Nat.choose_eq_zero_of_lt (show q < r by omega)]
    rw [hext, sub_self]; exact dvd_zero M
  · have hsplit : ∑ r ∈ Finset.range (q + 1), df r 0 * (q.choose r : ℤ) -
        ∑ r ∈ Finset.range p, df r 0 * (q.choose r : ℤ) =
        ∑ r ∈ Finset.Ico p (q + 1), df r 0 * (q.choose r : ℤ) := by
      have := Finset.sum_range_add_sum_Ico (fun r => df r 0 * (q.choose r : ℤ))
        (show p ≤ q + 1 by omega)
      linarith
    rw [hsplit]
    exact Finset.dvd_sum fun r hr =>
      dvd_mul_of_dvd_left (hdf_dvd r (Finset.mem_Ico.mp hr).1 0) _

/-- Exact high-precision root checks `F_7(133) ≡ 0 (mod 128)`, `F_7(150) ≡ 0 (mod 128)`,
`H(2 * 92) ≡ 0 (mod 128)`, and `H(2 * 75 + 1) ≡ 0 (mod 128)`. -/
private def eNextRow (M k prev : ℕ) : List ℕ → List ℕ
  | [] => if prev = 0 then [] else [prev % M]
  | x :: rest =>
      ((prev + (1 + (k + 1) * (k + 1)) * x +
        (k + 1) * (2 * k + 3) * rest.getD 0 0 +
        (k + 1) * (k + 2) * rest.getD 1 0) % M) :: eNextRow M (k + 1) x rest

private lemma eNextRow_getD (M : ℕ) :
    ∀ (k prev : ℕ) (L : List ℕ) (i : ℕ),
      (eNextRow M k prev L).getD i 0 =
        ((if i = 0 then prev else L.getD (i - 1) 0) +
          (1 + (k + i + 1) * (k + i + 1)) * L.getD i 0 +
          (k + i + 1) * (2 * (k + i) + 3) * L.getD (i + 1) 0 +
          (k + i + 1) * (k + i + 2) * L.getD (i + 2) 0) % M
  | k, prev, [], 0 => by
      simp only [eNextRow, ↓reduceIte, List.getD_nil, mul_zero, add_zero]
      split_ifs with h
      · simp [h]
      · simp [List.getD]
  | k, prev, [], i + 1 => by
      simp only [eNextRow, Nat.add_one_ne_zero, ↓reduceIte, List.getD_nil, mul_zero, add_zero,
        Nat.zero_mod]
      split_ifs <;> simp [List.getD]
  | k, prev, x :: rest, 0 => by
      simp [eNextRow, List.getD]
  | k, prev, x :: rest, i + 1 => by
      rw [eNextRow]
      change (eNextRow M (k + 1) x rest).getD i 0 = _
      rw [eNextRow_getD M (k + 1) x rest i, show k + 1 + i = k + (i + 1) by omega]
      cases i <;> simp [List.getD]

private def eIterRow (M : ℕ) : ℕ → List ℕ → List ℕ
  | 0, L => L
  | n + 1, L => eIterRow M n (eNextRow M 0 0 L)

private lemma eNextRow_evenShiftTri (M m : ℕ) (hm : 1 ≤ m) (L : List ℕ)
    (hL : ∀ j, evenShiftTri m j % M = L.getD j 0) (j : ℕ) :
    evenShiftTri (m + 1) j % M = (eNextRow M 0 0 L).getD j 0 := by
  rw [eNextRow_getD M 0 0 L j, zero_add, evenShiftTri_succ hm j]
  have hmul : ∀ c x y : ℕ, x % M = y → c * x % M = c * y % M := by
    intro c x y h; rw [Nat.mul_mod c x, h, Nat.mul_mod c y, ← h, Nat.mod_mod, h]
  have h0 : (if 0 < j then evenShiftTri m (j - 1) else 0) % M =
      (if j = 0 then 0 else L.getD (j - 1) 0) % M := by
    cases j with
    | zero => simp
    | succ u => simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Nat.add_one_ne_zero,
        ← hL u, Nat.mod_mod]
  have h1 : (1 + (j + 1) ^ 2) * evenShiftTri m j % M =
      (1 + (j + 1) * (j + 1)) * L.getD j 0 % M := by
    rw [show (j + 1) ^ 2 = (j + 1) * (j + 1) by ring]; exact hmul _ _ _ (hL j)
  have h2 := hmul ((j + 1) * (2 * j + 3)) _ _ (hL (j + 1))
  have h3 := hmul ((j + 1) * (j + 2)) _ _ (hL (j + 2))
  rw [Nat.add_mod, Nat.add_mod (_ + _), Nat.add_mod (if 0 < j then _ else _),
    h0, h1, h2, h3]
  simp [Nat.add_mod]

private lemma eIterRow_evenShiftTri (M : ℕ) :
    ∀ (n m : ℕ), 1 ≤ m → ∀ (L : List ℕ), (∀ j, evenShiftTri m j % M = L.getD j 0) →
      ∀ j, evenShiftTri (m + n) j % M = (eIterRow M n L).getD j 0
  | 0, m, _, L, hL => by simpa [eIterRow] using hL
  | n + 1, m, hm, L, hL => by
      simpa [eIterRow, show m + (n + 1) = (m + 1) + n by omega] using
        eIterRow_evenShiftTri M n (m + 1) (by omega) (eNextRow M 0 0 L)
          (eNextRow_evenShiftTri M m hm L hL)

private lemma mod_zero_of_half_shift {x y : ℕ} (hx : x % 128 = 64)
    (hs : (128 : ℤ) ∣ ((y : ℤ) - (x : ℤ) - 64)) : y % 128 = 0 := by omega

private lemma nat_mod_of_dvd_sub {x r M : ℕ} (hr : r < M)
    (hd : (M : ℤ) ∣ ((x : ℤ) - (r : ℤ))) : x % M = r := by
  have heq : (x : ℤ) % (M : ℤ) = (r : ℤ) % (M : ℤ) := Int.ModEq.symm (Int.modEq_iff_dvd.mpr hd)
  rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt hr] at heq
  exact Int.ofNat.inj heq

private lemma quot_mod128_of_8dvd {F d0 d1 d2 d3 r0 r1 r2 r3 : ℕ} {u : ℤ}
    (h0 : d0 % 1024 = r0) (h1 : d1 % 128 = r1) (h2 : d2 % 16 = r2) (h3 : d3 % 2 = r3)
    (h8 : (1024 : ℤ) ∣ (((8 * F : ℕ) : ℤ) -
      ((d0 : ℤ) + 8 * u * (d1 : ℤ) + 64 * u ^ 2 * (d2 : ℤ) + 512 * u ^ 3 * (d3 : ℤ))))
    (hval : ((r0 : ℤ) + 8 * u * (r1 : ℤ) + 64 * u ^ 2 * (r2 : ℤ) +
      512 * u ^ 3 * (r3 : ℤ)) % 1024 = 512) : F % 128 = 64 := by
  have q0 : (1024 : ℤ) ∣ ((d0 : ℤ) - (r0 : ℤ)) := by omega
  have q1 : (1024 : ℤ) ∣ (8 * u * (d1 : ℤ) - 8 * u * (r1 : ℤ)) := by
    have : (128 : ℤ) ∣ ((d1 : ℤ) - (r1 : ℤ)) := by omega
    rcases this with ⟨c, hc⟩
    exact ⟨u * c, by linear_combination 8 * u * hc⟩
  have q2 : (1024 : ℤ) ∣ (64 * u ^ 2 * (d2 : ℤ) - 64 * u ^ 2 * (r2 : ℤ)) := by
    have : (16 : ℤ) ∣ ((d2 : ℤ) - (r2 : ℤ)) := by omega
    rcases this with ⟨c, hc⟩
    exact ⟨u ^ 2 * c, by linear_combination 64 * u ^ 2 * hc⟩
  have q3 : (1024 : ℤ) ∣ (512 * u ^ 3 * (d3 : ℤ) - 512 * u ^ 3 * (r3 : ℤ)) := by
    have : (2 : ℤ) ∣ ((d3 : ℤ) - (r3 : ℤ)) := by omega
    rcases this with ⟨c, hc⟩
    exact ⟨u ^ 3 * c, by linear_combination 512 * u ^ 3 * hc⟩
  have hsum := dvd_add h8 (dvd_add (dvd_add q0 q1) (dvd_add q2 q3))
  have hring : (((8 * F : ℕ) : ℤ) -
      ((d0 : ℤ) + 8 * u * (d1 : ℤ) + 64 * u ^ 2 * (d2 : ℤ) + 512 * u ^ 3 * (d3 : ℤ))) +
      (((d0 : ℤ) - (r0 : ℤ)) + (8 * u * (d1 : ℤ) - 8 * u * (r1 : ℤ)) +
        ((64 * u ^ 2 * (d2 : ℤ) - 64 * u ^ 2 * (r2 : ℤ)) +
          (512 * u ^ 3 * (d3 : ℤ) - 512 * u ^ 3 * (r3 : ℤ)))) =
      ((8 * F : ℕ) : ℤ) - ((r0 : ℤ) + 8 * u * (r1 : ℤ) + 64 * u ^ 2 * (r2 : ℤ) +
        512 * u ^ 3 * (r3 : ℤ)) := by ring
  rw [hring] at hsum
  omega

private lemma even_quot_mod128_of_8dvd {H m d0 d1 d2 d3 r0 r1 r2 r3 : ℕ} {w : ℤ}
    (h0 : d0 % 1024 = r0) (h1 : d1 % 128 = r1) (h2 : d2 % 16 = r2) (h3 : d3 % 2 = r3)
    (h8 : (1024 : ℤ) ∣ (((8 * H : ℕ) : ℤ) - (m : ℤ) *
      ((d0 : ℤ) + 8 * w * (d1 : ℤ) + 64 * w ^ 2 * (d2 : ℤ) + 512 * w ^ 3 * (d3 : ℤ))))
    (hval : ((m : ℤ) * ((r0 : ℤ) + 8 * w * (r1 : ℤ) + 64 * w ^ 2 * (r2 : ℤ) +
      512 * w ^ 3 * (r3 : ℤ))) % 1024 = 512) : H % 128 = 64 := by
  have q0 : (1024 : ℤ) ∣ ((d0 : ℤ) - (r0 : ℤ)) := by omega
  have q1 : (1024 : ℤ) ∣ (8 * w * (d1 : ℤ) - 8 * w * (r1 : ℤ)) := by
    have : (128 : ℤ) ∣ ((d1 : ℤ) - (r1 : ℤ)) := by omega
    rcases this with ⟨c, hc⟩
    exact ⟨w * c, by linear_combination 8 * w * hc⟩
  have q2 : (1024 : ℤ) ∣ (64 * w ^ 2 * (d2 : ℤ) - 64 * w ^ 2 * (r2 : ℤ)) := by
    have : (16 : ℤ) ∣ ((d2 : ℤ) - (r2 : ℤ)) := by omega
    rcases this with ⟨c, hc⟩
    exact ⟨w ^ 2 * c, by linear_combination 64 * w ^ 2 * hc⟩
  have q3 : (1024 : ℤ) ∣ (512 * w ^ 3 * (d3 : ℤ) - 512 * w ^ 3 * (r3 : ℤ)) := by
    have : (2 : ℤ) ∣ ((d3 : ℤ) - (r3 : ℤ)) := by omega
    rcases this with ⟨c, hc⟩
    exact ⟨w ^ 3 * c, by linear_combination 512 * w ^ 3 * hc⟩
  have qm := dvd_mul_of_dvd_right (dvd_add (dvd_add q0 q1) (dvd_add q2 q3)) (m : ℤ)
  have hsum := dvd_add h8 qm
  have hring : (((8 * H : ℕ) : ℤ) - (m : ℤ) *
      ((d0 : ℤ) + 8 * w * (d1 : ℤ) + 64 * w ^ 2 * (d2 : ℤ) + 512 * w ^ 3 * (d3 : ℤ))) +
      (m : ℤ) * (((d0 : ℤ) - (r0 : ℤ)) + (8 * w * (d1 : ℤ) - 8 * w * (r1 : ℤ)) +
        ((64 * w ^ 2 * (d2 : ℤ) - 64 * w ^ 2 * (r2 : ℤ)) +
          (512 * w ^ 3 * (d3 : ℤ) - 512 * w ^ 3 * (r3 : ℤ)))) =
      ((8 * H : ℕ) : ℤ) - (m : ℤ) * ((r0 : ℤ) + 8 * w * (r1 : ℤ) +
        64 * w ^ 2 * (r2 : ℤ) + 512 * w ^ 3 * (r3 : ℤ)) := by ring
  rw [hring] at hsum
  omega

private lemma choose_four_vals (q c2 c3 c4 : ℕ)
    (h2 : q.choose 2 = c2) (h3 : c2 * (q - 2) = c3 * 3) (h4 : c3 * (q - 3) = c4 * 4) :
    q.choose 0 = 1 ∧ q.choose 1 = q ∧ q.choose 2 = c2 ∧ q.choose 3 = c3 ∧ q.choose 4 = c4 := by
  refine ⟨Nat.choose_zero_right q, Nat.choose_one_right q, h2, ?_, ?_⟩
  · have e : q.choose 3 * 3 = q.choose 2 * (q - 2) := Nat.choose_succ_right_eq q 2
    rw [h2, h3] at e; omega
  · have e1 : q.choose 3 * 3 = q.choose 2 * (q - 2) := Nat.choose_succ_right_eq q 2
    rw [h2, h3] at e1
    have hc3 : q.choose 3 = c3 := by omega
    have e2 : q.choose 4 * 4 = q.choose 3 * (q - 3) := Nat.choose_succ_right_eq q 3
    rw [hc3, h4] at e2; omega

private lemma odd_rows_mod1024 :
    oddShiftTri 3 3 % 1024 = 1 ∧ oddShiftTri 3 0 % 1024 = 16 ∧
    oddShiftTri 3 1 % 1024 = 41 ∧ oddShiftTri 3 2 % 1024 = 19 ∧
    oddShiftTri 11 0 % 1024 = 424 ∧ oddShiftTri 11 1 % 1024 = 949 ∧
    oddShiftTri 11 2 % 1024 = 651 ∧ oddShiftTri 19 0 % 1024 = 608 ∧
    oddShiftTri 19 1 % 1024 = 289 ∧ oddShiftTri 19 2 % 1024 = 643 ∧
    oddShiftTri 23 0 % 1024 = 592 ∧ oddShiftTri 23 1 % 1024 = 207 ∧
    oddShiftTri 23 2 % 1024 = 147 ∧ oddShiftTri 27 0 % 1024 = 952 ∧
    oddShiftTri 27 1 % 1024 = 557 ∧ oddShiftTri 35 0 % 1024 = 816 := by
  have h0 : ∀ j, oddShiftTri 0 j % 1024 = ([1] : List ℕ).getD j 0 :=
    fun j => oddShiftTri_zero_getD 1024 j (by omega)
  have h3 : ∀ j, oddShiftTri 3 j % 1024 =
      [16, 41, 19, 1].getD j 0 := by
    have hr : dIterRow 1024 3 [1] =
      [16, 41, 19, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 1024 3 0 [1] h0 j
  have h11 : ∀ j, oddShiftTri 11 j % 1024 =
      [424, 949, 651, 565, 288, 78, 2, 898, 752, 5, 891, 1].getD j 0 := by
    have hr : dIterRow 1024 8
      [16, 41, 19, 1] =
      [424, 949, 651, 565, 288, 78, 2, 898, 752, 5, 891, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 1024 8 3 _ h3 j
  have h19 : ∀ j, oddShiftTri 19 j % 1024 =
      [608, 289, 643, 617, 160, 604, 852, 676, 368, 550, 978, 670, 960, 508, 308,
       84, 464, 161, 483, 1].getD j 0 := by
    have hr : dIterRow 1024 8
      [424, 949, 651, 565, 288, 78, 2, 898, 752, 5, 891, 1] =
      [608, 289, 643, 617, 160, 604, 852, 676, 368, 550, 978, 670, 960, 508, 308,
       84, 464, 161, 483, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 1024 8 11 _ h11 j
  have h23 : ∀ j, oddShiftTri 23 j % 1024 =
      [592, 207, 147, 767, 752, 811, 699, 453, 432, 414, 54, 902, 784, 446, 718,
       618, 640, 627, 631, 971, 768, 439, 951, 1].getD j 0 := by
    have hr : dIterRow 1024 4
      [608, 289, 643, 617, 160, 604, 852, 676, 368, 550, 978, 670, 960, 508, 308,
       84, 464, 161, 483, 1] =
      [592, 207, 147, 767, 752, 811, 699, 453, 432, 414, 54, 902, 784, 446, 718,
       618, 640, 627, 631, 971, 768, 439, 951, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 1024 4 19 _ h19 j
  have h27 : ∀ j, oddShiftTri 27 j % 1024 =
      [952, 557, 315, 221, 832, 746, 694, 230, 640, 307, 709, 167, 672, 236, 788,
       772, 856, 131, 853, 923, 480, 202, 790, 374, 176, 509, 843, 1].getD j 0 := by
    have hr : dIterRow 1024 4
      [592, 207, 147, 767, 752, 811, 699, 453, 432, 414, 54, 902, 784, 446, 718,
       618, 640, 627, 631, 971, 768, 439, 951, 1] =
      [952, 557, 315, 221, 832, 746, 694, 230, 640, 307, 709, 167, 672, 236, 788,
       772, 856, 131, 853, 923, 480, 202, 790, 374, 176, 509, 843, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 1024 4 23 _ h23 j
  have h31 : ∀ j, oddShiftTri 31 j % 1024 =
      [744, 803, 979, 347, 488, 81, 13, 535, 880, 355, 523, 527, 880, 641, 757,
       515, 904, 1, 481, 737, 840, 635, 799, 485, 32, 185, 897, 949, 352, 627,
       415, 1].getD j 0 := by
    have hr : dIterRow 1024 4
      [952, 557, 315, 221, 832, 746, 694, 230, 640, 307, 709, 167, 672, 236, 788,
       772, 856, 131, 853, 923, 480, 202, 790, 374, 176, 509, 843, 1] =
      [744, 803, 979, 347, 488, 81, 13, 535, 880, 355, 523, 527, 880, 641, 757,
       515, 904, 1, 481, 737, 840, 635, 799, 485, 32, 185, 897, 949, 352, 627,
       415, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 1024 4 27 _ h27 j
  have h35 : ∀ j, oddShiftTri 35 j % 1024 =
      [816, 153, 1011, 465, 448, 184, 232, 968, 544, 252, 20, 236, 512, 456, 920,
       24, 960, 470, 562, 310, 704, 136, 216, 440, 864, 252, 916, 140, 384, 120,
       296, 488, 912, 25, 947, 1].getD j 0 := by
    have hr : dIterRow 1024 4
      [744, 803, 979, 347, 488, 81, 13, 535, 880, 355, 523, 527, 880, 641, 757,
       515, 904, 1, 481, 737, 840, 635, 799, 485, 32, 185, 897, 949, 352, 627,
       415, 1] =
      [816, 153, 1011, 465, 448, 184, 232, 968, 544, 252, 20, 236, 512, 456, 920,
       24, 960, 470, 562, 310, 704, 136, 216, 440, 864, 252, 916, 140, 384, 120,
       296, 488, 912, 25, 947, 1] := rfl
    intro j; simpa [hr] using dIterRow_oddShiftTri 1024 4 31 _ h31 j
  exact ⟨h3 3, h3 0, h3 1, h3 2, h11 0, h11 1, h11 2, h19 0, h19 1, h19 2,
    h23 0, h23 1, h23 2, h27 0, h27 1, h35 0⟩

private lemma odd_roots_mod128 :
    oddBranch7Quot 133 % 128 = 0 ∧ oddBranch7Quot 150 % 128 = 0 := by
  rcases odd_rows_mod1024 with ⟨d3_3, v3_0, v3_1, v3_2, v11_0, v11_1, v11_2,
    v19_0, v19_1, v19_2, d23_0, d23_1, d23_2, v27_0, v27_1, v35_0⟩
  have hmod128 : ∀ {x r : ℕ}, x % 1024 = r → x % 128 = r % 128 := fun h => by omega
  have hmod16 : ∀ {x r : ℕ}, x % 1024 = r → x % 16 = r % 16 := fun h => by omega
  have hmod2 : ∀ {x r : ℕ}, x % 1024 = r → x % 2 = r % 2 := fun h => by omega
  have hv : ∀ {x v : ℕ}, x % 1024 = v → (x : ℤ) % 1024 = (v : ℤ) := fun h => by omega
  have hrem : ∀ {M A B C : ℤ}, M ∣ (A - B) → B % M = C % M → M ∣ (A - C) :=
    fun hd hbc => by simpa using dvd_add hd (Int.modEq_iff_dvd.mp hbc.symm)
  have hd3_odd : ∀ n : ℕ, oddShiftTri (4 * n + 3) 3 % 2 = 1 := by
    intro n
    induction n with
    | zero => simpa using hmod2 d3_3
    | succ n ih =>
        have hp := oddShiftTri_period 1 (4 * n + 3) 3 le_rfl (by omega)
        simp only [show 3 / 4 = 0 by omega, Nat.sub_zero, pow_one,
          show 2 ^ (1 + 1) = 4 by norm_num,
          show 4 * n + 3 + 4 = 4 * (n + 1) + 3 by omega] at hp
        have hstep : ∀ {x y : ℕ}, (2 : ℤ) ∣ ((y : ℤ) - (x : ℤ)) → x % 2 = 1 → y % 2 = 1 :=
          fun _ _ => by omega
        exact hstep hp ih
  have h8F : ∀ n : ℕ, (1024 : ℤ) ∣ (((8 * oddBranch7Quot n : ℕ) : ℤ) -
      ((oddShiftTri (4 * n + 3) 0 : ℤ) +
        8 * ((4 * n * n + 7 * n + 3 : ℕ) : ℤ) * (oddShiftTri (4 * n + 3) 1 : ℤ) +
        64 * ((4 * n * n + 7 * n + 3 : ℕ) : ℤ) ^ 2 * (oddShiftTri (4 * n + 3) 2 : ℤ) +
        512 * ((4 * n * n + 7 * n + 3 : ℕ) : ℤ) ^ 3 * (oddShiftTri (4 * n + 3) 3 : ℤ))) := by
    intro n
    set m : ℕ := 4 * n + 3
    set u : ℕ := 4 * n * n + 7 * n + 3
    have ⟨hsum, hdvd⟩ := a_odd_div_eq_sum m
    have hdvd6 := (oddBranch7_dvd_and_pos n).1
    have hmul : 8 * oddBranch7Quot n = a (2 * m + 1) / 2 ^ m := by
      unfold oddBranch7Quot
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ m by positivity)
      rw [Nat.mul_div_cancel' hdvd,
        show 2 ^ m * (8 * (a (8 * n + 7) / 2 ^ (4 * n + 6))) =
          2 ^ (4 * n + 6) * (a (8 * n + 7) / 2 ^ (4 * n + 6)) by simp only [m]; ring,
        Nat.mul_div_cancel' hdvd6, show 8 * n + 7 = 2 * m + 1 by omega]
    set w : ℤ := (((2 * m + 1 : ℕ) : ℤ) ^ 2 - 1) / 8
    have hw : w = 2 * (u : ℤ) := by
      have : ((2 * m + 1 : ℕ) : ℤ) ^ 2 - 1 = (2 * (u : ℤ)) * 8 := by
        simp only [m, u]; push_cast; ring
      change (((2 * m + 1 : ℕ) : ℤ) ^ 2 - 1) / 8 = _
      rw [this, Int.mul_ediv_cancel _ (by norm_num)]
    rw [hmul, hsum, show m + 1 = (4 * n) + 1 + 1 + 1 + 1 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ', pow_zero, pow_zero, pow_one, pow_one, one_mul, one_mul]
    have hsub_eq : ∀ (S a0 a1 a2 a3 : ℤ),
        (S + (4 : ℤ) ^ (1 + 1 + 1) * w ^ (1 + 1 + 1) * a3 +
          (4 : ℤ) ^ (1 + 1) * w ^ (1 + 1) * a2 + 4 * w * a1 + a0) -
        (a0 + 8 * (u : ℤ) * a1 + 64 * (u : ℤ) ^ 2 * a2 + 512 * (u : ℤ) ^ 3 * a3) = S := by
      intro S a0 a1 a2 a3; rw [hw]; ring
    rw [hsub_eq]
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_add (4 : ℤ) k 4, pow_add w k 4, hw]
    exact ⟨4 * (4 : ℤ) ^ k * (2 * (u : ℤ)) ^ k * (u : ℤ) ^ 4 *
      (oddShiftTri m (k + 4) : ℤ), by ring⟩
  have hF5 : oddBranch7Quot 5 % 128 = 64 :=
    quot_mod128_of_8dvd d23_0 (hmod128 d23_1) (hmod16 d23_2) (hd3_odd 5) (h8F 5)
      (by simp only [Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]; norm_num)
  have hF22 : oddBranch7Quot 22 % 128 = 64 := by
    have nd0 := newton_interp_mod (fun q => (oddShiftTri (3 + 8 * q) 0 : ℤ)) 1024 5
      (fun q => by
        simpa [show (2 : ℤ) ^ (2 * 5 - 0 / 4) = 1024 by norm_num,
          show ∀ t, 3 + 8 * (q + t) = (3 + 8 * q) + 8 * t from fun _ => by ring] using
          oddShiftTri_fwdDiff_dvd 5 (3 + 8 * q) 0 (by omega)) 11
    have nd1 := newton_interp_mod (fun q => (oddShiftTri (3 + 8 * q) 1 : ℤ)) 128 4
      (fun q => by
        refine dvd_trans (show (128 : ℤ) ∣ (2 : ℤ) ^ (2 * 4 - 1 / 4) by norm_num) ?_
        simpa [show ∀ t, 3 + 8 * (q + t) = (3 + 8 * q) + 8 * t from fun _ => by ring] using
          oddShiftTri_fwdDiff_dvd 4 (3 + 8 * q) 1 (by omega)) 11
    have nd2 := newton_interp_mod (fun q => (oddShiftTri (3 + 8 * q) 2 : ℤ)) 16 2
      (fun q => by
        simpa [show (2 : ℤ) ^ (2 * 2 - 2 / 4) = 16 by norm_num,
          show ∀ t, 3 + 8 * (q + t) = (3 + 8 * q) + 8 * t from fun _ => by ring] using
          oddShiftTri_fwdDiff_dvd 2 (3 + 8 * q) 2 (by omega)) 11
    have newt5 : ∀ (M q c2 c3 c4 z0 z1 z2 z3 z4 r0 r1 r2 r3 r4 : ℤ),
        M ∣ 1024 → z0 % 1024 = r0 → z1 % 1024 = r1 → z2 % 1024 = r2 →
        z3 % 1024 = r3 → z4 % 1024 = r4 →
        (z0 * 1 + ((-1) * z0 + z1) * q + (z0 + (-2) * z1 + z2) * c2 +
          ((-1) * z0 + 3 * z1 + (-3) * z2 + z3) * c3 +
          (z0 + (-4) * z1 + 6 * z2 + (-4) * z3 + z4) * c4) % M =
        (r0 + (r1 - r0) * q + (r2 - 2 * r1 + r0) * c2 +
          (r3 - 3 * r2 + 3 * r1 - r0) * c3 +
          (r4 - 4 * r3 + 6 * r2 - 4 * r1 + r0) * c4) % M := by
      intro M q c2 c3 c4 z0 z1 z2 z3 z4 r0 r1 r2 r3 r4 hM e0 e1 e2 e3 e4
      refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_trans hM ?_))
      have d0 : (1024 : ℤ) ∣ (z0 - r0) := by omega
      have d1 : (1024 : ℤ) ∣ (z1 - r1) := by omega
      have d2 : (1024 : ℤ) ∣ (z2 - r2) := by omega
      have d3 : (1024 : ℤ) ∣ (z3 - r3) := by omega
      have d4 : (1024 : ℤ) ∣ (z4 - r4) := by omega
      rcases d0 with ⟨a0, ha0⟩; rcases d1 with ⟨a1, ha1⟩; rcases d2 with ⟨a2, ha2⟩
      rcases d3 with ⟨a3, ha3⟩; rcases d4 with ⟨a4, ha4⟩
      refine ⟨a0 * (1 - q + c2 - c3 + c4) + a1 * (q - 2 * c2 + 3 * c3 - 4 * c4) +
        a2 * (c2 - 3 * c3 + 6 * c4) + a3 * (c3 - 4 * c4) + a4 * c4, ?_⟩
      linear_combination (1 - q + c2 - c3 + c4) * ha0 + (q - 2 * c2 + 3 * c3 - 4 * c4) * ha1 +
        (c2 - 3 * c3 + 6 * c4) * ha2 + (c3 - 4 * c4) * ha3 + c4 * ha4
    have c0 : oddShiftTri 91 0 % 1024 = 248 :=
      nat_mod_of_dvd_sub (by omega) (hrem nd0 (C := ((248 : ℕ) : ℤ)) (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.choose, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
          Nat.cast_one, Nat.cast_ofNat, Int.reducePow, one_mul]
        exact (newt5 1024 11 55 165 330 _ _ _ _ _ 16 424 608 952 816 dvd_rfl
          (hv v3_0) (hv v11_0) (hv v19_0) (hv v27_0) (hv v35_0)).trans (by norm_num)))
    have c1 : oddShiftTri 91 1 % 128 = 13 :=
      nat_mod_of_dvd_sub (by omega) (hrem nd1 (C := ((13 : ℕ) : ℤ)) (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.choose, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
          Nat.cast_one, Nat.cast_ofNat, Int.reducePow, one_mul]
        have h4 := newt5 128 11 55 165 0 _ _ _ _ 0 41 949 289 557 0 (by norm_num)
          (hv v3_1) (hv v11_1) (hv v19_1) (hv v27_1) rfl
        simp only [mul_zero, add_zero] at h4
        exact h4.trans (by norm_num)))
    have c2 : oddShiftTri 91 2 % 16 = 11 :=
      nat_mod_of_dvd_sub (by omega) (hrem nd2 (C := ((11 : ℕ) : ℤ)) (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.choose, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
          Nat.cast_one, Nat.cast_ofNat, Int.reducePow, one_mul]
        have h2 := newt5 16 11 0 0 0 _ _ 0 0 0 19 651 0 0 0 (by norm_num)
          (hv v3_2) (hv v11_2) rfl rfl rfl
        simp only [mul_zero, add_zero] at h2
        exact h2.trans (by norm_num)))
    exact quot_mod128_of_8dvd c0 c1 c2 (hd3_odd 22) (h8F 22) (by norm_num)
  have hs5 : (128 : ℤ) ∣ ((oddBranch7Quot 133 : ℤ) - (oddBranch7Quot 5 : ℤ) - 64) := by
    have h := (oddBranch7_dyadic_shift 6 5 (by omega)).symm
    rw [show 5 + 2 ^ (6 + 1) = 133 by norm_num, show (2 : ℤ) ^ 6 = 64 by norm_num,
      show (2 : ℤ) ^ (6 + 1) = 128 by norm_num, Int.modEq_iff_dvd] at h
    exact h
  have hs22 : (128 : ℤ) ∣ ((oddBranch7Quot 150 : ℤ) - (oddBranch7Quot 22 : ℤ) - 64) := by
    have h := (oddBranch7_dyadic_shift 6 22 (by omega)).symm
    rw [show 22 + 2 ^ (6 + 1) = 150 by norm_num, show (2 : ℤ) ^ 6 = 64 by norm_num,
      show (2 : ℤ) ^ (6 + 1) = 128 by norm_num, Int.modEq_iff_dvd] at h
    exact h
  exact ⟨mod_zero_of_half_shift hF5 hs5, mod_zero_of_half_shift hF22 hs22⟩

private lemma even_rows_mod1024 :
    evenShiftTri 5 3 % 1024 = 34 ∧ evenShiftTri 5 0 % 1024 = 264 ∧
    evenShiftTri 5 1 % 1024 = 473 ∧ evenShiftTri 5 2 % 1024 = 243 ∧
    evenShiftTri 11 0 % 1024 = 112 ∧ evenShiftTri 11 1 % 1024 = 797 ∧
    evenShiftTri 11 2 % 1024 = 845 ∧ evenShiftTri 17 0 % 1024 = 24 ∧
    evenShiftTri 17 1 % 1024 = 177 ∧ evenShiftTri 17 2 % 1024 = 887 ∧
    evenShiftTri 23 0 % 1024 = 0 ∧ evenShiftTri 23 1 % 1024 = 661 ∧
    evenShiftTri 29 0 % 1024 = 40 := by
  have h1 : ∀ j, evenShiftTri 1 j % 1024 = ([1] : List ℕ).getD j 0 := by
    intro j; cases j with
    | zero => simp [evenShiftTri_one, List.getD]
    | succ u => rw [evenShiftTri_gt le_rfl (by omega)]; simp [List.getD]
  have h5 : ∀ j, evenShiftTri 5 j % 1024 =
      [264, 473, 243, 34, 1].getD j 0 := by
    have hr : eIterRow 1024 4 [1] =
      [264, 473, 243, 34, 1] := rfl
    intro j; simpa [hr] using eIterRow_evenShiftTri 1024 4 1 le_rfl [1] h1 j
  have h11 : ∀ j, evenShiftTri 11 j % 1024 =
      [112, 797, 845, 770, 916, 149, 553, 904, 589, 395, 1].getD j 0 := by
    have hr : eIterRow 1024 6
      [264, 473, 243, 34, 1] =
      [112, 797, 845, 770, 916, 149, 553, 904, 589, 395, 1] := rfl
    intro j; simpa [hr] using eIterRow_evenShiftTri 1024 6 5 (by omega) _ h5 j
  have h17 : ∀ j, evenShiftTri 17 j % 1024 =
      [24, 177, 887, 834, 307, 86, 910, 532, 47, 894, 122, 572, 566, 180, 900,
       488, 1].getD j 0 := by
    have hr : eIterRow 1024 6
      [112, 797, 845, 770, 916, 149, 553, 904, 589, 395, 1] =
      [24, 177, 887, 834, 307, 86, 910, 532, 47, 894, 122, 572, 566, 180, 900,
       488, 1] := rfl
    intro j; simpa [hr] using eIterRow_evenShiftTri 1024 6 11 (by omega) _ h11 j
  have h23 : ∀ j, evenShiftTri 23 j % 1024 =
      [0, 661, 913, 226, 302, 1011, 783, 252, 74, 877, 261, 810, 474, 893, 41,
       504, 875, 234, 544, 890, 788, 745, 1].getD j 0 := by
    have hr : eIterRow 1024 6
      [24, 177, 887, 834, 307, 86, 910, 532, 47, 894, 122, 572, 566, 180, 900,
       488, 1] =
      [0, 661, 913, 226, 302, 1011, 783, 252, 74, 877, 261, 810, 474, 893, 41,
       504, 875, 234, 544, 890, 788, 745, 1] := rfl
    intro j; simpa [hr] using eIterRow_evenShiftTri 1024 6 17 (by omega) _ h17 j
  have h29 : ∀ j, evenShiftTri 29 j % 1024 =
      [40, 457, 699, 482, 853, 412, 396, 280, 754, 108, 572, 992, 772, 516, 268,
       464, 765, 351, 353, 26, 87, 206, 770, 584, 681, 159, 649, 574, 1].getD j 0 := by
    have hr : eIterRow 1024 6
      [0, 661, 913, 226, 302, 1011, 783, 252, 74, 877, 261, 810, 474, 893, 41,
       504, 875, 234, 544, 890, 788, 745, 1] =
      [40, 457, 699, 482, 853, 412, 396, 280, 754, 108, 572, 992, 772, 516, 268,
       464, 765, 351, 353, 26, 87, 206, 770, 584, 681, 159, 649, 574, 1] := rfl
    intro j; simpa [hr] using eIterRow_evenShiftTri 1024 6 23 (by omega) _ h23 j
  exact ⟨h5 3, h5 0, h5 1, h5 2, h11 0, h11 1, h11 2, h17 0, h17 1, h17 2,
    h23 0, h23 1, h29 0⟩

private lemma even_roots_mod128 :
    evenBranch10Quot (2 * 92) % 128 = 0 ∧ evenBranch10Quot (2 * 75 + 1) % 128 = 0 := by
  rcases even_rows_mod1024 with ⟨e5_3, v5_0, v5_1, v5_2, v11_0, v11_1, v11_2,
    v17_0, v17_1, v17_2, v23_0, v23_1, v29_0⟩
  have hmod2 : ∀ {x r : ℕ}, x % 1024 = r → x % 2 = r % 2 := fun h => by omega
  have hv : ∀ {x v : ℕ}, x % 1024 = v → (x : ℤ) % 1024 = (v : ℤ) := fun h => by omega
  have hrem : ∀ {M A B C : ℤ}, M ∣ (A - B) → B % M = C % M → M ∣ (A - C) :=
    fun hd hbc => by simpa using dvd_add hd (Int.modEq_iff_dvd.mp hbc.symm)
  have he3_even : ∀ t : ℕ, evenShiftTri (6 * t + 5) 3 % 2 = 0 := by
    intro t
    induction t with
    | zero => simpa using hmod2 e5_3
    | succ t ih =>
        have hp := evenShiftTri_period 1 (6 * t + 5) 3 (by omega) (by omega)
        simp only [show 3 / 2 = 1 by omega, show 1 + 1 - 1 = 1 by omega, pow_one,
          Nat.reduceMul, show 6 * t + 5 + 6 = 6 * (t + 1) + 5 by omega] at hp
        have hstep : ∀ {x y : ℕ}, (2 : ℤ) ∣ ((y : ℤ) - (x : ℤ)) → x % 2 = 0 → y % 2 = 0 :=
          fun _ _ => by omega
        exact hstep hp ih
  have h8H : ∀ t : ℕ, (1024 : ℤ) ∣ (((8 * evenBranch10Quot t : ℕ) : ℤ) -
      ((6 * t + 5 : ℕ) : ℤ) *
        ((evenShiftTri (6 * t + 5) 0 : ℤ) +
          8 * ((((6 * t + 5 : ℕ) : ℤ) ^ 2 - 1) / 8) * (evenShiftTri (6 * t + 5) 1 : ℤ) +
          64 * ((((6 * t + 5 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ 2 * (evenShiftTri (6 * t + 5) 2 : ℤ) +
          512 * ((((6 * t + 5 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ 3 *
            (evenShiftTri (6 * t + 5) 3 : ℤ))) := by
    intro t
    set m : ℕ := 6 * t + 5
    set w : ℤ := (((m : ℕ) : ℤ) ^ 2 - 1) / 8
    have ha := a_even_eq_centralFact (m := m) (by omega)
    have hsh := even_oddpart_eq_shift (m := m) ⟨3 * t + 2, by omega⟩
    have hdvd12 := (evenBranch10_dvd_and_pos t).1
    have hnat : 8 * evenBranch10Quot t =
        ∑ j ∈ Finset.Icc 1 m, centralFactEven m j * m ^ (2 * j - 1) := by
      unfold evenBranch10Quot
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (12 * t + 9) by positivity)
      rw [show 2 ^ (12 * t + 9) * (8 * (a (12 * t + 10) / 2 ^ (12 * t + 12))) =
          2 ^ (12 * t + 12) * (a (12 * t + 10) / 2 ^ (12 * t + 12)) by ring,
        Nat.mul_div_cancel' hdvd12, show 12 * t + 10 = 2 * m by omega, ha,
        show 2 * m - 1 = 12 * t + 9 by omega]
    rw [hnat, hsh, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show m = (6 * t + 1) + 1 + 1 + 1 + 1 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ', pow_zero, pow_zero, pow_one, pow_one, one_mul, one_mul]
    rw [show ∀ (S a0 a1 a2 a3 : ℤ),
      (S + (8 : ℤ) ^ (1 + 1 + 1) * w ^ (1 + 1 + 1) * a3 +
        (8 : ℤ) ^ (1 + 1) * w ^ (1 + 1) * a2 + 8 * w * a1 + a0) -
      (a0 + 8 * w * a1 + 64 * w ^ 2 * a2 + 512 * w ^ 3 * a3) = S from
      fun _ _ _ _ _ => by ring]
    refine Finset.dvd_sum fun r _ => ?_
    rw [pow_add (8 : ℤ) r 4]
    exact ⟨4 * (8 : ℤ) ^ r * w ^ (r + 4) *
      (evenShiftTri ((6 * t + 1) + 1 + 1 + 1 + 1) (r + 4) : ℤ), by ring⟩
  have newt5 : ∀ (M q c2 c3 c4 z0 z1 z2 z3 z4 r0 r1 r2 r3 r4 : ℤ),
      M ∣ 1024 → z0 % 1024 = r0 → z1 % 1024 = r1 → z2 % 1024 = r2 →
      z3 % 1024 = r3 → z4 % 1024 = r4 →
      (z0 * 1 + ((-1) * z0 + z1) * q + (z0 + (-2) * z1 + z2) * c2 +
        ((-1) * z0 + 3 * z1 + (-3) * z2 + z3) * c3 +
        (z0 + (-4) * z1 + 6 * z2 + (-4) * z3 + z4) * c4) % M =
      (r0 + (r1 - r0) * q + (r2 - 2 * r1 + r0) * c2 +
        (r3 - 3 * r2 + 3 * r1 - r0) * c3 +
        (r4 - 4 * r3 + 6 * r2 - 4 * r1 + r0) * c4) % M := by
    intro M q c2 c3 c4 z0 z1 z2 z3 z4 r0 r1 r2 r3 r4 hM e0 e1 e2 e3 e4
    refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_trans hM ?_))
    have d0 : (1024 : ℤ) ∣ (z0 - r0) := by omega
    have d1 : (1024 : ℤ) ∣ (z1 - r1) := by omega
    have d2 : (1024 : ℤ) ∣ (z2 - r2) := by omega
    have d3 : (1024 : ℤ) ∣ (z3 - r3) := by omega
    have d4 : (1024 : ℤ) ∣ (z4 - r4) := by omega
    rcases d0 with ⟨a0, ha0⟩; rcases d1 with ⟨a1, ha1⟩; rcases d2 with ⟨a2, ha2⟩
    rcases d3 with ⟨a3, ha3⟩; rcases d4 with ⟨a4, ha4⟩
    refine ⟨a0 * (1 - q + c2 - c3 + c4) + a1 * (q - 2 * c2 + 3 * c3 - 4 * c4) +
      a2 * (c2 - 3 * c3 + 6 * c4) + a3 * (c3 - 4 * c4) + a4 * c4, ?_⟩
    linear_combination (1 - q + c2 - c3 + c4) * ha0 + (q - 2 * c2 + 3 * c3 - 4 * c4) * ha1 +
      (c2 - 3 * c3 + 6 * c4) * ha2 + (c3 - 4 * c4) * ha3 + c4 * ha4
  have eval_t : ∀ (t c2 c3 c4 r0 r1 r2 : ℕ),
      t.choose 2 = c2 → c2 * (t - 2) = c3 * 3 → c3 * (t - 3) = c4 * 4 →
      (264 - 152 * (t : ℤ) + 64 * (c2 : ℤ)) % 1024 = (r0 : ℤ) % 1024 → r0 < 1024 →
      (473 + 324 * (t : ℤ) - 944 * (c2 : ℤ) + 2048 * (c3 : ℤ)) % 128 = (r1 : ℤ) % 128 →
      r1 < 128 →
      (243 + 602 * (t : ℤ) - 560 * (c2 : ℤ)) % 16 = (r2 : ℤ) % 16 → r2 < 16 →
      (((6 * t + 5 : ℕ) : ℤ) * ((r0 : ℤ) +
        8 * ((((6 * t + 5 : ℕ) : ℤ) ^ 2 - 1) / 8) * (r1 : ℤ) +
        64 * ((((6 * t + 5 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ 2 * (r2 : ℤ) +
        512 * ((((6 * t + 5 : ℕ) : ℤ) ^ 2 - 1) / 8) ^ 3 * (0 : ℤ))) % 1024 = 512 →
      evenBranch10Quot t % 128 = 64 := by
    intro t c2 c3 c4 r0 r1 r2 hc2 hc3 hc4 hr0 hr0lt hr1 hr1lt hr2 hr2lt hval
    rcases choose_four_vals t c2 c3 c4 hc2 hc3 hc4 with ⟨k0, k1, k2, k3, k4⟩
    have ne0 := newton_interp_mod (fun q => (evenShiftTri (5 + 6 * q) 0 : ℤ)) 1024 5
      (fun q => by
        simpa [show (2 : ℤ) ^ (2 * 5 - 0 / 2) = 1024 by norm_num,
          show ∀ u, 5 + 6 * (q + u) = (5 + 6 * q) + 6 * u from fun _ => by ring] using
          evenShiftTri_fwdDiff_dvd 5 (5 + 6 * q) 0 (by omega) (by omega)) t
    have ne1 := newton_interp_mod (fun q => (evenShiftTri (5 + 6 * q) 1 : ℤ)) 128 4
      (fun q => by
        refine dvd_trans (show (128 : ℤ) ∣ (2 : ℤ) ^ (2 * 4 - 1 / 2) by norm_num) ?_
        simpa [show ∀ u, 5 + 6 * (q + u) = (5 + 6 * q) + 6 * u from fun _ => by ring] using
          evenShiftTri_fwdDiff_dvd 4 (5 + 6 * q) 1 (by omega) (by omega)) t
    have ne2 := newton_interp_mod (fun q => (evenShiftTri (5 + 6 * q) 2 : ℤ)) 16 3
      (fun q => by
        refine dvd_trans (show (16 : ℤ) ∣ (2 : ℤ) ^ (2 * 3 - 2 / 2) by norm_num) ?_
        simpa [show ∀ u, 5 + 6 * (q + u) = (5 + 6 * q) + 6 * u from fun _ => by ring] using
          evenShiftTri_fwdDiff_dvd 3 (5 + 6 * q) 2 (by omega) (by omega)) t
    have a0 : evenShiftTri (6 * t + 5) 0 % 1024 = r0 := by
      rw [show 6 * t + 5 = 5 + 6 * t by omega]
      refine nat_mod_of_dvd_sub hr0lt (hrem ne0 (C := (r0 : ℤ)) ?_)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        k0, k1, k2, k3, k4, Nat.choose, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Nat.cast_one, Nat.cast_ofNat, Int.reducePow, one_mul]
      refine (newt5 1024 t c2 c3 c4 _ _ _ _ _ 264 112 24 0 40 dvd_rfl
        (hv v5_0) (hv v11_0) (hv v17_0) (hv v23_0) (hv v29_0)).trans ?_
      rw [show (264 + (112 - 264) * (t : ℤ) + (24 - 2 * 112 + 264) * (c2 : ℤ) +
        (0 - 3 * 24 + 3 * 112 - 264) * (c3 : ℤ) +
        (40 - 4 * 0 + 6 * 24 - 4 * 112 + 264) * (c4 : ℤ)) =
        264 - 152 * (t : ℤ) + 64 * (c2 : ℤ) by ring]
      exact hr0
    have a1 : evenShiftTri (6 * t + 5) 1 % 128 = r1 := by
      rw [show 6 * t + 5 = 5 + 6 * t by omega]
      refine nat_mod_of_dvd_sub hr1lt (hrem ne1 (C := (r1 : ℤ)) ?_)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        k0, k1, k2, k3, Nat.choose, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Nat.cast_one, Nat.cast_ofNat, Int.reducePow, one_mul]
      have h4 := newt5 128 t c2 c3 0 _ _ _ _ 0 473 797 177 661 0 (by norm_num)
        (hv v5_1) (hv v11_1) (hv v17_1) (hv v23_1) rfl
      simp only [mul_zero, add_zero] at h4
      refine h4.trans ?_
      rw [show (473 + (797 - 473) * (t : ℤ) + (177 - 2 * 797 + 473) * (c2 : ℤ) +
        (661 - 3 * 177 + 3 * 797 - 473) * (c3 : ℤ)) =
        473 + 324 * (t : ℤ) - 944 * (c2 : ℤ) + 2048 * (c3 : ℤ) by ring]
      exact hr1
    have a2 : evenShiftTri (6 * t + 5) 2 % 16 = r2 := by
      rw [show 6 * t + 5 = 5 + 6 * t by omega]
      refine nat_mod_of_dvd_sub hr2lt (hrem ne2 (C := (r2 : ℤ)) ?_)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        k0, k1, k2, Nat.choose, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Nat.cast_one, Nat.cast_ofNat, Int.reducePow, one_mul]
      have h3 := newt5 16 t c2 0 0 _ _ _ 0 0 243 845 887 0 0 (by norm_num)
        (hv v5_2) (hv v11_2) (hv v17_2) rfl rfl
      simp only [mul_zero, add_zero] at h3
      refine h3.trans ?_
      rw [show (243 + (845 - 243) * (t : ℤ) + (887 - 2 * 845 + 243) * (c2 : ℤ)) =
        243 + 602 * (t : ℤ) - 560 * (c2 : ℤ) by ring]
      exact hr2
    exact even_quot_mod128_of_8dvd a0 a1 a2 (he3_even t) (h8H t) hval
  have h56 : evenBranch10Quot 56 % 128 = 64 :=
    eval_t 56 1540 27720 367290 200 121 3 (by norm_num [Nat.choose_two_right])
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
      (by norm_num) (by omega) (by norm_num)
  have h23 : evenBranch10Quot 23 % 128 = 64 :=
    eval_t 23 253 1771 8855 672 5 9 (by norm_num [Nat.choose_two_right])
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
      (by norm_num) (by omega) (by norm_num)
  have hs56 : (128 : ℤ) ∣
      ((evenBranch10Quot (2 * 92) : ℤ) - (evenBranch10Quot 56 : ℤ) - 64) := by
    have h := (evenBranch10_dyadic_shift 7 56 (by omega)).symm
    rw [show 56 + 2 ^ 7 = 2 * 92 by norm_num, show (2 : ℤ) ^ (7 - 1) = 64 by norm_num,
      show (2 : ℤ) ^ 7 = 128 by norm_num, Int.modEq_iff_dvd] at h
    exact h
  have hs23 : (128 : ℤ) ∣
      ((evenBranch10Quot (2 * 75 + 1) : ℤ) - (evenBranch10Quot 23 : ℤ) - 64) := by
    have h := (evenBranch10_dyadic_shift 7 23 (by omega)).symm
    rw [show 23 + 2 ^ 7 = 2 * 75 + 1 by norm_num, show (2 : ℤ) ^ (7 - 1) = 64 by norm_num,
      show (2 : ℤ) ^ 7 = 128 by norm_num, Int.modEq_iff_dvd] at h
    exact h
  exact ⟨mod_zero_of_half_shift h56 hs56, mod_zero_of_half_shift h23 hs23⟩

/-! ### Section 7. Elementary Fermat/Wieferich lemmas and prime-power supercongruences -/

private lemma prime_not_dvd_factorial {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    ¬(p ∣ k.factorial) := by
  induction k with
  | zero => exact hp.not_dvd_one
  | succ k ih =>
      rw [Nat.factorial_succ, hp.dvd_mul]
      rintro (h1 | h2)
      · have := Nat.le_of_dvd (by omega) h1; omega
      · exact ih (by omega) h2

private lemma prime_dvd_choose {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ p.choose k := by
  have hpf : p ∣ p.choose k * k.factorial * (p - k).factorial := by
    rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    rw [Nat.factorial_succ]; exact dvd_mul_right _ _
  rcases hp.dvd_mul.mp hpf with h1 | h2
  · exact (hp.dvd_mul.mp h1).resolve_right (prime_not_dvd_factorial hp hkp)
  · exact absurd h2 (prime_not_dvd_factorial hp (by omega))

private lemma fermat_little_int {p : ℕ} (hp : p.Prime) (b : ℕ) :
    (p : ℤ) ∣ ((b : ℤ) ^ p - (b : ℤ)) := by
  induction b with
  | zero => simp [hp.ne_zero]
  | succ b ih =>
      have hexp : (((b + 1 : ℕ) : ℤ) ^ p - ((b + 1 : ℕ) : ℤ)) - ((b : ℤ) ^ p - (b : ℤ)) =
          ∑ k ∈ Finset.Ico 1 p, (p.choose k : ℤ) * (b : ℤ) ^ k := by
        push_cast
        have hbin := add_pow (b : ℤ) 1 p
        rw [Finset.sum_range_succ, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot hp.pos
            (fun k => (b : ℤ) ^ k * 1 ^ (p - k) * (p.choose k : ℤ))] at hbin
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow,
          mul_one] at hbin
        have hcomm : ∑ k ∈ Finset.Ico 1 p, (b : ℤ) ^ k * (p.choose k : ℤ) =
            ∑ k ∈ Finset.Ico 1 p, (p.choose k : ℤ) * (b : ℤ) ^ k :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hcomm] at hbin; linarith
      have hsum : (p : ℤ) ∣ ∑ k ∈ Finset.Ico 1 p, (p.choose k : ℤ) * (b : ℤ) ^ k := by
        refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_left ?_ _
        rw [Finset.mem_Ico] at hk
        have hcd : p ∣ p.choose k := prime_dvd_choose hp (by omega) hk.2
        exact_mod_cast hcd
      have htot := dvd_add ih hsum
      rw [show ((b : ℤ) ^ p - (b : ℤ)) +
          ∑ k ∈ Finset.Ico 1 p, (p.choose k : ℤ) * (b : ℤ) ^ k =
        ((b + 1 : ℕ) : ℤ) ^ p - ((b + 1 : ℕ) : ℤ) by linarith] at htot
      exact htot

private lemma fermat_prime_pow_int {p : ℕ} (hp : p.Prime) (b : ℕ) :
    ∀ r : ℕ, (p : ℤ) ∣ ((b : ℤ) ^ (p ^ r) - (b : ℤ))
  | 0 => by simp
  | r + 1 => by
      have ih := fermat_prime_pow_int hp b r
      have hf := fermat_little_int hp (b ^ p ^ r)
      rw [pow_succ, pow_mul]
      simpa [Nat.cast_pow] using dvd_add hf ih

private lemma fermat_three_pow_exact_val {p r e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    p ^ e ∣ (3 ^ (p ^ r) - 3) ↔ p ^ e ∣ (3 ^ (p - 1) - 1) := by
  have hp1 : 1 ≤ p := by omega
  have hpr1 : 1 ≤ p ^ r := Nat.one_le_pow r p hp1
  set M : ℕ := ∑ i ∈ Finset.range r, p ^ i
  have hM : (p - 1) * M = p ^ r - 1 := by
    have hz : ((p : ℤ) - 1) * ∑ i ∈ Finset.range r, (p : ℤ) ^ i = (p : ℤ) ^ r - 1 := by
      simpa using mul_geom_sum (p : ℤ) r
    have hcast : (((p - 1) * M : ℕ) : ℤ) = ((p ^ r - 1 : ℕ) : ℤ) := by
      simp only [M, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_sub hp1,
        Nat.cast_sub hpr1, Nat.cast_one]
      exact hz
    exact Int.ofNat.inj hcast
  set S : ℕ := ∑ j ∈ Finset.range M, (3 ^ (p - 1)) ^ j
  have hfac : 3 ^ (p ^ r) - 3 = 3 * (3 ^ (p - 1) - 1) * S := by
    have h3ge : 1 ≤ 3 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have h3rge : 3 ≤ 3 ^ (p ^ r) := by
      calc 3 = 3 ^ 1 := by simp
        _ ≤ 3 ^ (p ^ r) := Nat.pow_le_pow_right (by omega) hpr1
    have hz : ((3 ^ (p - 1) : ℤ) - 1) * ∑ j ∈ Finset.range M, ((3 ^ (p - 1) : ℕ) : ℤ) ^ j =
        ((3 ^ (p - 1) : ℕ) : ℤ) ^ M - 1 := by
      simpa using mul_geom_sum ((3 ^ (p - 1) : ℕ) : ℤ) M
    have hpow : (3 : ℤ) * (((3 ^ (p - 1) : ℕ) : ℤ) ^ M - 1) = (3 : ℤ) ^ (p ^ r) - 3 := by
      push_cast; rw [← pow_mul, hM, mul_sub, mul_one, ← pow_succ',
        show p ^ r - 1 + 1 = p ^ r by omega]
    have hcast : ((3 ^ (p ^ r) - 3 : ℕ) : ℤ) = ((3 * (3 ^ (p - 1) - 1) * S : ℕ) : ℤ) := by
      simp only [S, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_sub h3ge,
        Nat.cast_sub h3rge, Nat.cast_ofNat, Nat.cast_one]
      rw [mul_assoc, ← hpow]; push_cast at hz ⊢; rw [hz]
    exact Int.ofNat.inj hcast
  have hM_mod : (p : ℤ) ∣ ((M : ℤ) - 1) := by
    obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
    simp only [M, Finset.sum_range_succ', pow_zero, Nat.cast_add, Nat.cast_sum, Nat.cast_pow,
      Nat.cast_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun i _ => ?_
    rw [pow_succ']; exact dvd_mul_right (p : ℤ) _
  have h3ferm : (p : ℤ) ∣ ((3 : ℤ) ^ (p - 1) - 1) := by
    have hf : (p : ℤ) ∣ ((3 : ℤ) ^ p - 3) := by simpa using fermat_little_int hp 3
    have h3f : (3 : ℤ) ^ p - 3 = 3 * ((3 : ℤ) ^ (p - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', show p - 1 + 1 = p by omega]
    rw [h3f] at hf
    have hcop : IsCoprime (p : ℤ) 3 :=
      Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun h3d => by
        have := Nat.le_of_dvd (show 0 < 3 by omega) h3d; omega)
    exact hcop.dvd_of_dvd_mul_left hf
  have hS_not : ¬(p ∣ S) := by
    intro hbad
    have hS1 : (p : ℤ) ∣ ((S : ℤ) - (M : ℤ)) := by
      have : (S : ℤ) - (M : ℤ) = ∑ j ∈ Finset.range M, (((3 : ℤ) ^ (p - 1)) ^ j - 1) := by
        simp [S, Finset.sum_sub_distrib]
      rw [this]
      refine Finset.dvd_sum fun j _ => ?_
      simpa using dvd_trans h3ferm (sub_dvd_pow_sub_pow ((3 : ℤ) ^ (p - 1)) 1 j)
    have h1 : (p : ℤ) ∣ (1 : ℤ) := by
      have hSz : (p : ℤ) ∣ (S : ℤ) := by exact_mod_cast hbad
      have := dvd_sub hSz (dvd_add hS1 hM_mod)
      simpa using this
    have h1n : p ≤ 1 := Nat.le_of_dvd (by omega) (by exact_mod_cast h1)
    omega
  have hcop3 : Nat.Coprime (p ^ e) 3 :=
    (hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega).pow_left e
  have hcopS : Nat.Coprime (p ^ e) S :=
    (hp.coprime_iff_not_dvd.mpr hS_not).pow_left e
  rw [hfac]
  constructor
  · intro hd
    have h1 : p ^ e ∣ 3 * (3 ^ (p - 1) - 1) := hcopS.dvd_of_dvd_mul_right hd
    rw [mul_comm] at h1
    exact hcop3.dvd_of_dvd_mul_right h1
  · intro hd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 3) S

private lemma a_odd_decomp_mod_n4 {n : ℕ} (hn : Odd n) :
    a n = 1 + oddBlockPart n 3 * n ^ 2 +
      (if 5 ≤ n then oddBlockPart n 5 * n ^ 4 else 0) +
      n ^ 6 * ∑ k ∈ (Finset.Icc 7 n).filter (fun k => k % 2 = 1),
        oddBlockPart n k * n ^ (k - 7) := by
  have hn1 : 1 ≤ n := by rcases hn with ⟨t, rfl⟩; omega
  unfold a
  have hfilt : ∑ k ∈ Finset.Icc 1 n, oddBlockPart n k * n ^ (k - 1) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 2 = 1), oddBlockPart n k * n ^ (k - 1) := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hnot
    simp only [Finset.mem_filter, hk, true_and] at hnot
    rw [oddBlockPart_parity_zero n k (by have := Nat.odd_iff.mp hn; omega), zero_mul]
  rw [hfilt]
  have h1 : oddBlockPart n 1 = 1 := by rcases hn with ⟨t, rfl⟩; exact oddBlockPart_one_odd t
  rcases lt_or_ge n 3 with hlt3 | hge3
  · have hn_eq : n = 1 := by have := Nat.odd_iff.mp hn; omega
    subst hn_eq
    have h30 : oddBlockPart 1 3 = 0 := oddBlockPart_gt_zero (by omega)
    have hset1 : (Finset.Icc 1 1).filter (fun k => k % 2 = 1) = {1} := by ext k; simp; omega
    have hset7 : (Finset.Icc 7 1).filter (fun k => k % 2 = 1) = ∅ := by ext k; simp
    rw [hset1, hset7, Finset.sum_singleton, h1, h30]; simp
  · rcases lt_or_ge n 5 with hlt5 | hge5
    · have hn_eq : n = 3 := by have := Nat.odd_iff.mp hn; omega
      subst hn_eq
      have hset : (Finset.Icc 1 3).filter (fun k => k % 2 = 1) = {1, 3} := by
        ext k; simp [Finset.mem_Icc]; omega
      have hset7 : (Finset.Icc 7 3).filter (fun k => k % 2 = 1) = ∅ := by ext k; simp
      rw [hset, hset7, Finset.sum_insert (by simp), Finset.sum_singleton, h1]
      simp
    · have hset : (Finset.Icc 1 n).filter (fun k => k % 2 = 1) =
          insert 1 (insert 3 (insert 5 ((Finset.Icc 7 n).filter (fun k => k % 2 = 1)))) := by
        ext k; simp [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp [Finset.mem_Icc]),
        Finset.sum_insert (by simp [Finset.mem_Icc]),
        Finset.sum_insert (by simp [Finset.mem_Icc]), if_pos hge5, h1, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, mul_one, add_assoc]
      congr 3
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [show n ^ (k - 1) = n ^ 6 * n ^ (k - 7) by rw [← pow_add]; congr 1; omega]; ring

private lemma a_even_mod_2n {n : ℕ} (hn : 1 ≤ n) : a (2 * n) ≡ 0 [MOD 2 * n] := by
  rw [Nat.modEq_zero_iff_dvd, a_even_eq_centralFact hn]
  have h2 : 2 ∣ 2 ^ (2 * n - 1) := dvd_pow_self 2 (by omega)
  have hn_dvd : n ∣ ∑ k ∈ Finset.Icc 1 n, centralFactEven n k * n ^ (2 * k - 1) := by
    refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right ?_ _
    rw [Finset.mem_Icc] at hk
    exact dvd_pow_self n (by omega)
  exact mul_dvd_mul h2 hn_dvd

private lemma a_odd_mod_sq (n : ℕ) : a (2 * n + 1) ≡ 1 [MOD (2 * n + 1) ^ 2] := by
  have hd := a_odd_decomp_mod_n4 (n := 2 * n + 1) ⟨n, rfl⟩
  refine ((Nat.modEq_iff_dvd' (a_pos (by omega))).mpr ?_).symm
  set q : ℕ := 2 * n + 1
  have hsub : a q - 1 = q ^ 2 * (oddBlockPart q 3 +
      (if 5 ≤ q then oddBlockPart q 5 * q ^ 2 else 0) +
      q ^ 4 * ∑ k ∈ (Finset.Icc 7 q).filter (fun k => k % 2 = 1),
        oddBlockPart q k * q ^ (k - 7)) := by
    have : a q = 1 + q ^ 2 * (oddBlockPart q 3 +
        (if 5 ≤ q then oddBlockPart q 5 * q ^ 2 else 0) +
        q ^ 4 * ∑ k ∈ (Finset.Icc 7 q).filter (fun k => k % 2 = 1),
          oddBlockPart q k * q ^ (k - 7)) := by
      rw [hd]; split_ifs <;> ring
    omega
  exact ⟨_, hsub⟩

private lemma a_composite_mod_n4 {n : ℕ} (_ : 1 ≤ n) (hcop : Nat.Coprime n 30) :
    8 * a n ≡ 8 + n ^ 2 * (3 ^ (n - 1) - 1) [MOD n ^ 4] := by
  have hodd : Odd n := by
    refine Nat.odd_iff.mpr ?_
    by_contra hne
    have h2 : 2 ∣ Nat.gcd n 30 := Nat.dvd_gcd (by omega) (by norm_num)
    rw [hcop.gcd_eq_one] at h2; omega
  have hd := a_odd_decomp_mod_n4 hodd
  have ht3 := oddBlockPart_three_odd n hodd
  have heq : 8 * a n = (8 + n ^ 2 * (3 ^ (n - 1) - 1)) +
      n ^ 4 * (8 * (if 5 ≤ n then oddBlockPart n 5 else 0) +
        8 * n ^ 2 * ∑ k ∈ (Finset.Icc 7 n).filter (fun k => k % 2 = 1),
          oddBlockPart n k * n ^ (k - 7)) := by
    calc
      8 * a n = 8 + (8 * oddBlockPart n 3) * n ^ 2 +
          8 * (if 5 ≤ n then oddBlockPart n 5 * n ^ 4 else 0) +
          8 * n ^ 6 * ∑ k ∈ (Finset.Icc 7 n).filter (fun k => k % 2 = 1),
            oddBlockPart n k * n ^ (k - 7) := by rw [hd]; ring
      _ = _ := by rw [ht3]; split_ifs <;> ring
  rw [heq, Nat.ModEq, add_comm, Nat.mul_add_mod]

private lemma a_prime_add_one_mod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    a (p + 1) ≡ 2 [MOD p] := by
  -- Reduce `a(p + 1) = sum_{k=1}^{p+1} T(p + 1, k) (p + 1)^{k-1} ≡ T(p+1, 2) + T(p+1, p+1) ≡ 2`.
  have hmod_sum : (p : ℤ) ∣ ((a (p + 1) : ℤ) -
      ∑ k ∈ Finset.Icc 1 (p + 1), (oddBlockPart (p + 1) k : ℤ)) := by
    simp only [a, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [show (oddBlockPart (p + 1) k : ℤ) * ((p + 1 : ℕ) : ℤ) ^ (k - 1) -
        (oddBlockPart (p + 1) k : ℤ) =
        (oddBlockPart (p + 1) k : ℤ) * (((p : ℤ) + 1) ^ (k - 1) - 1) by push_cast; ring]
    refine dvd_mul_of_dvd_right ?_ _
    simpa using sub_dvd_pow_sub_pow ((p : ℤ) + 1) 1 (k - 1)
  have ht1 : oddBlockPart (p + 1) 1 = 0 :=
    oddBlockPart_parity_zero (p + 1) 1 (by have := hp.eq_two_or_odd; omega)
  have ht2 : (p : ℤ) ∣ ((oddBlockPart (p + 1) 2 : ℤ) - 1) := by
    have hs := oddBlockPart_hyperbolic_sum (p + 1) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
    have hf2 : (2 : ℕ).factorial = 2 := rfl
    have hc20 : Nat.choose 2 0 = 1 := rfl
    have hc21 : Nat.choose 2 1 = 2 := rfl
    have hc22 : Nat.choose 2 2 = 1 := rfl
    rw [hf2, hc20, hc21, hc22] at hs
    have hev : Even (p + 1) := by
      have := hp.eq_two_or_odd.resolve_left (by omega)
      exact ⟨(p + 1) / 2, by omega⟩
    have hn2 : (-2 : ℤ) ^ (p + 1) = (2 : ℤ) ^ (p + 1) := hev.neg_pow 2
    have h0p : (0 : ℤ) ^ (p + 1) = 0 := zero_pow (Nat.succ_ne_zero p)
    norm_num [h0p] at hs
    rw [hn2] at hs
    have h2 : (oddBlockPart (p + 1) 2 : ℤ) = (2 : ℤ) ^ (p - 1) := by
      have : (2 : ℤ) ^ (p + 1) = 4 * (2 : ℤ) ^ (p - 1) := by
        rw [show p + 1 = (p - 1) + 2 by omega, pow_add]; ring
      linarith
    rw [h2]
    have hf : (p : ℤ) ∣ ((2 : ℤ) ^ p - 2) := by simpa using fermat_little_int hp 2
    have h2f : (2 : ℤ) ^ p - 2 = 2 * ((2 : ℤ) ^ (p - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', show p - 1 + 1 = p by omega]
    rw [h2f] at hf
    have hcop : IsCoprime (p : ℤ) 2 :=
      Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun h2d => by
        have := Nat.le_of_dvd (show 0 < 2 by omega) h2d; omega)
    exact hcop.dvd_of_dvd_mul_left hf
  have htp : oddBlockPart (p + 1) p = 0 :=
    oddBlockPart_parity_zero (p + 1) p (by omega)
  have htp1 : oddBlockPart (p + 1) (p + 1) = 1 := oddBlockPart_diag (p + 1)
  have hmid : ∀ k ∈ Finset.Icc 3 (p - 1), (p : ℤ) ∣ (oddBlockPart (p + 1) k : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 := oddBlockPart_hyperbolic_sum (p + 1) k
    have h2 := oddBlockPart_hyperbolic_sum 2 k
    rw [oddBlockPart_gt_zero (show 2 < k by omega), Nat.cast_zero, mul_zero] at h2
    have hdiff : (p : ℤ) ∣ ((2 : ℤ) ^ k * (k.factorial : ℤ) * (oddBlockPart (p + 1) k : ℤ)) := by
      have h12 : (2 : ℤ) ^ k * (k.factorial : ℤ) * (oddBlockPart (p + 1) k : ℤ) =
          ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (2 * (j : ℤ) - (k : ℤ)) ^ (p + 1) -
              (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (2 * (j : ℤ) - (k : ℤ)) ^ 2) := by
        rw [Finset.sum_sub_distrib, ← h1, ← h2, sub_zero]
      rw [h12]
      refine Finset.dvd_sum fun j _ => ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      set u : ℤ := 2 * (j : ℤ) - (k : ℤ)
      have hup : (p : ℤ) ∣ (u ^ (p + 1) - u ^ 2) := by
        have hfac : u ^ (p + 1) - u ^ 2 = u * (u ^ p - u) := by
          rw [mul_sub, ← pow_succ', ← pow_two]
        rw [hfac]
        refine dvd_mul_of_dvd_right ?_ u
        rcases le_or_gt 0 u with hu | hu
        · set v : ℕ := u.natAbs
          have huv : u = (v : ℤ) := by omega
          rw [huv]; exact fermat_little_int hp v
        · set v : ℕ := (-u).natAbs
          have huv : u = -(v : ℤ) := by omega
          have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
          rw [huv, hpodd.neg_pow, show -(v : ℤ) ^ p - -(v : ℤ) = -((v : ℤ) ^ p - (v : ℤ)) by ring,
            dvd_neg]
          exact fermat_little_int hp v
      exact hup
    have hcop2 : Nat.Coprime p (2 ^ k) :=
      (hp.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega).pow_right k
    have hcopf : Nat.Coprime p k.factorial :=
      hp.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial hp (by omega))
    have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ k * (k.factorial : ℤ)) := by
      exact_mod_cast hcop2.mul_right hcopf
    exact hcop.dvd_of_dvd_mul_left hdiff
  have hsplit : Finset.Icc 1 (p + 1) =
      insert 1 (insert 2 (insert p (insert (p + 1) (Finset.Icc 3 (p - 1))))) := by
    ext k; simp [Finset.mem_Icc]; omega
  have hsum_2 : (p : ℤ) ∣
      ((∑ k ∈ Finset.Icc 1 (p + 1), (oddBlockPart (p + 1) k : ℤ)) - 2) := by
    have hm1 : (1 : ℕ) ∉ insert 2 (insert p (insert (p + 1) (Finset.Icc 3 (p - 1)))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm2 : (2 : ℕ) ∉ insert p (insert (p + 1) (Finset.Icc 3 (p - 1))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmp : p ∉ insert (p + 1) (Finset.Icc 3 (p - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmp1 : p + 1 ∉ Finset.Icc 3 (p - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hmp,
      Finset.sum_insert hmp1, ht1, htp, htp1]
    push_cast
    rw [show (0 : ℤ) + ((oddBlockPart (p + 1) 2 : ℤ) +
        (0 + (1 + ∑ k ∈ Finset.Icc 3 (p - 1), (oddBlockPart (p + 1) k : ℤ)))) - 2 =
        ((oddBlockPart (p + 1) 2 : ℤ) - 1) +
          ∑ k ∈ Finset.Icc 3 (p - 1), (oddBlockPart (p + 1) k : ℤ) by ring]
    exact dvd_add ht2 (Finset.dvd_sum hmid)
  have htot : (p : ℤ) ∣ ((a (p + 1) : ℤ) - 2) := by
    simpa using dvd_add hmod_sum hsum_2
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr htot))

private lemma prime_pow_supercongruence_ge7 {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hr : 1 ≤ r) :
    24 * a (p ^ r) ≡ 24 + p ^ (2 * r) * (3 ^ (p ^ r) - 3) [MOD p ^ (4 * r + 1)] ∧
      a (p ^ r) ≡ 1 [MOD p ^ (2 * r + 1)] ∧
      (∀ e : ℕ, e ≤ 2 * r + 1 → (p ^ (2 * r + e) ∣ (a (p ^ r) - 1) ↔ p ^ e ∣ (3 ^ (p - 1) - 1))) ∧
      min (padicValNat p (a (p ^ r) - 1)) (4 * r + 1) =
        min (2 * r + padicValNat p (3 ^ (p - 1) - 1)) (4 * r + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set q : ℕ := p ^ r
  have hq5 : 5 ≤ q := le_trans (by omega) (Nat.le_self_pow (by omega) p)
  have hqodd : Odd q := (hp.odd_of_ne_two (by omega)).pow
  have hd := a_odd_decomp_mod_n4 hqodd
  rw [if_pos hq5] at hd
  have ht3 : 24 * oddBlockPart q 3 = 3 ^ q - 3 := by
    have h8 := oddBlockPart_three_odd q hqodd
    have h3 : 3 * (3 ^ (q - 1) - 1) = 3 ^ q - 3 := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', show q - 1 + 1 = q by omega]
    linarith
  have ht5 : p ∣ oddBlockPart q 5 := by
    have h5 := oddBlockPart_five_odd q hqodd
    have hf5 := fermat_prime_pow_int hp 5 r
    have hf3 := fermat_prime_pow_int hp 3 r
    have hrhs : (p : ℤ) ∣ ((5 : ℤ) ^ q - 5 * (3 : ℤ) ^ q + 10) := by
      have : (5 : ℤ) ^ q - 5 * (3 : ℤ) ^ q + 10 =
          ((5 : ℤ) ^ q - 5) - 5 * ((3 : ℤ) ^ q - 3) := by ring
      rw [this]; exact dvd_sub hf5 (dvd_mul_of_dvd_right hf3 5)
    rw [← h5] at hrhs
    have h1920 : ¬(p ∣ 1920) := by
      intro hbad
      have hfac : 1920 = 2 ^ 7 * 3 * 5 := by norm_num
      rw [hfac] at hbad
      rcases hp.dvd_mul.mp hbad with h1 | h5d
      · rcases hp.dvd_mul.mp h1 with h2d | h3d
        · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h2d); omega
        · have := Nat.le_of_dvd (by omega) h3d; omega
      · have := Nat.le_of_dvd (by omega) h5d; omega
    have hcop : IsCoprime (p : ℤ) 1920 :=
      Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr h1920)
    exact_mod_cast hcop.dvd_of_dvd_mul_left hrhs
  have hmod : p ^ (4 * r + 1) ∣ (24 * a q - (24 + p ^ (2 * r) * (3 ^ q - 3))) := by
    rcases ht5 with ⟨u, hu⟩
    have h6 : p ^ (4 * r + 1) ∣ q ^ 6 := by
      simp only [q, ← pow_mul]; exact pow_dvd_pow p (by omega)
    rcases h6 with ⟨v, hv⟩
    have heq : 24 * a q = (24 + p ^ (2 * r) * (3 ^ q - 3)) +
        p ^ (4 * r + 1) * (24 * u +
          24 * v * ∑ k ∈ (Finset.Icc 7 q).filter (fun k => k % 2 = 1),
            oddBlockPart q k * q ^ (k - 7)) := by
      have hq2 : q ^ 2 = p ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
      have hq4 : p * q ^ 4 = p ^ (4 * r + 1) := by
        simp [q, ← pow_mul, ← pow_succ', mul_comm]
      calc
        24 * a q = 24 + (24 * oddBlockPart q 3) * q ^ 2 + 24 * oddBlockPart q 5 * q ^ 4 +
            24 * q ^ 6 * ∑ k ∈ (Finset.Icc 7 q).filter (fun k => k % 2 = 1),
              oddBlockPart q k * q ^ (k - 7) := by rw [hd]; ring
        _ = _ := by rw [ht3, hq2, hu, hv, ← hq4]; ring
    exact ⟨_, Nat.sub_eq_of_eq_add' heq⟩
  have h1 : 24 * a q ≡ 24 + p ^ (2 * r) * (3 ^ q - 3) [MOD p ^ (4 * r + 1)] := by
    rcases hmod with ⟨c, hc⟩
    have hge : 24 + p ^ (2 * r) * (3 ^ q - 3) ≤ 24 * a q := by
      have hq2 : q ^ 2 = p ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
      have hle1 : 1 + oddBlockPart q 3 * q ^ 2 ≤ a q := by rw [hd]; omega
      calc 24 + p ^ (2 * r) * (3 ^ q - 3)
          = 24 * (1 + oddBlockPart q 3 * q ^ 2) := by rw [← hq2, ← ht3]; ring
        _ ≤ 24 * a q := Nat.mul_le_mul_left 24 hle1
    rw [show 24 * a q = (24 + p ^ (2 * r) * (3 ^ q - 3)) + p ^ (4 * r + 1) * c by omega,
      Nat.ModEq, add_comm, Nat.mul_add_mod]
  have hiff : ∀ e : ℕ, e ≤ 2 * r + 1 →
      (p ^ (2 * r + e) ∣ (a q - 1) ↔ p ^ e ∣ (3 ^ (p - 1) - 1)) := by
    intro e he
    have hcop24 : Nat.Coprime (p ^ (2 * r + e)) 24 := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
      intro hbad
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num] at hbad
      rcases hp.dvd_mul.mp hbad with h2 | h3
      · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h2); omega
      · have := Nat.le_of_dvd (by omega) h3; omega
    have h24 : p ^ (2 * r + e) ∣ (a q - 1) ↔ p ^ (2 * r + e) ∣ 24 * (a q - 1) :=
      ⟨fun h => dvd_mul_of_dvd_right h 24, fun h => hcop24.dvd_of_dvd_mul_left h⟩
    have hap : 1 ≤ a q := a_pos (by omega)
    have hdiff : p ^ (2 * r + e) ∣ (24 * (a q - 1) - p ^ (2 * r) * (3 ^ q - 3)) := by
      have : 24 * (a q - 1) - p ^ (2 * r) * (3 ^ q - 3) =
          24 * a q - (24 + p ^ (2 * r) * (3 ^ q - 3)) := by omega
      rw [this]; exact dvd_trans (pow_dvd_pow p (by omega)) hmod
    have hge : p ^ (2 * r) * (3 ^ q - 3) ≤ 24 * (a q - 1) := by
      have hq2 : q ^ 2 = p ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
      have hle1 : oddBlockPart q 3 * q ^ 2 ≤ a q - 1 := by rw [hd]; omega
      calc p ^ (2 * r) * (3 ^ q - 3)
          = 24 * (oddBlockPart q 3 * q ^ 2) := by rw [← hq2, ← ht3]; ring
        _ ≤ 24 * (a q - 1) := Nat.mul_le_mul_left 24 hle1
    have hmid_iff : p ^ (2 * r + e) ∣ 24 * (a q - 1) ↔
        p ^ (2 * r + e) ∣ p ^ (2 * r) * (3 ^ q - 3) := by
      rcases hdiff with ⟨c, hc⟩
      rw [show 24 * (a q - 1) = p ^ (2 * r + e) * c + p ^ (2 * r) * (3 ^ q - 3) by omega]
      exact Nat.dvd_add_right (dvd_mul_right _ c)
    rw [h24, hmid_iff, pow_add, mul_dvd_mul_iff_left (by positivity)]
    exact fermat_three_pow_exact_val hp (by omega) hr
  have h2 : a q ≡ 1 [MOD p ^ (2 * r + 1)] := by
    refine ((Nat.modEq_iff_dvd' (a_pos (by omega))).mpr ?_).symm
    rw [hiff 1 (by omega), pow_one]
    have hf : (p : ℤ) ∣ ((3 : ℤ) ^ p - 3) := by simpa using fermat_little_int hp 3
    have h3 : (3 : ℤ) ^ p - 3 = 3 * ((3 : ℤ) ^ (p - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', show p - 1 + 1 = p by omega]
    rw [h3] at hf
    have hcop : IsCoprime (p : ℤ) 3 :=
      Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun h3d => by
        have := Nat.le_of_dvd (show 0 < 3 by omega) h3d; omega)
    have hd1 := hcop.dvd_of_dvd_mul_left hf
    have hge1 : 1 ≤ 3 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (show (p : ℤ) ∣ ((3 ^ (p - 1) - 1 : ℕ) : ℤ) by
      simpa [Nat.cast_sub hge1] using hd1)
  have h4 : min (padicValNat p (a q - 1)) (4 * r + 1) =
      min (2 * r + padicValNat p (3 ^ (p - 1) - 1)) (4 * r + 1) := by
    have ha1_ne : a q - 1 ≠ 0 := by
      rw [hd]
      have : 0 < oddBlockPart q 3 := by
        have := ht3
        have : 3 < 3 ^ q := by
          calc 3 = 3 ^ 1 := by simp
            _ < 3 ^ q := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have : 0 < oddBlockPart q 3 * q ^ 2 := Nat.mul_pos this (by positivity)
      omega
    have h3_ne : 3 ^ (p - 1) - 1 ≠ 0 := by
      have : 1 < 3 ^ (p - 1) := Nat.one_lt_pow (by omega) (by omega)
      omega
    set w : ℕ := padicValNat p (3 ^ (p - 1) - 1)
    rcases le_or_gt (2 * r + 1) w with hbig | hsmall
    · have hdp : p ^ (4 * r + 1) ∣ (a q - 1) := by
        rw [show 4 * r + 1 = 2 * r + (2 * r + 1) by omega, hiff (2 * r + 1) le_rfl]
        exact dvd_trans (pow_dvd_pow p hbig) pow_padicValNat_dvd
      have hle : 4 * r + 1 ≤ padicValNat p (a q - 1) :=
        (padicValNat_dvd_iff_le ha1_ne).mp hdp
      rw [Nat.min_eq_right hle, Nat.min_eq_right (by omega)]
    · have hdw : p ^ (2 * r + w) ∣ (a q - 1) :=
        (hiff w (by omega)).mpr pow_padicValNat_dvd
      have hndw : ¬(p ^ (2 * r + (w + 1)) ∣ (a q - 1)) := by
        rw [hiff (w + 1) (by omega)]
        intro hbad
        have := (padicValNat_dvd_iff_le h3_ne).mp hbad
        omega
      have hle : 2 * r + w ≤ padicValNat p (a q - 1) :=
        (padicValNat_dvd_iff_le ha1_ne).mp hdw
      have hlt : ¬(2 * r + w + 1 ≤ padicValNat p (a q - 1)) :=
        mt (padicValNat_dvd_iff_le ha1_ne).mpr hndw
      have heq : padicValNat p (a q - 1) = 2 * r + w := by omega
      rw [heq]
  exact ⟨h1, h2, hiff, h4⟩

private lemma prime_pow_supercongruence_five {r : ℕ} (hr : 1 ≤ r) :
    24 * a (5 ^ r) ≡ 24 + 5 ^ (2 * r) * (3 ^ (5 ^ r) - 3) + 24 * 5 ^ (4 * r)
        [MOD 5 ^ (4 * r + 1)] ∧
      a (5 ^ r) ≡ 1 [MOD 5 ^ (2 * r + 1)] ∧
      padicValNat 5 (a (5 ^ r) - 1) = 2 * r + 1 := by
  have h5p : Nat.Prime 5 := Nat.prime_five
  have : Fact (Nat.Prime 5) := ⟨h5p⟩
  set q : ℕ := 5 ^ r
  have hq5 : 5 ≤ q := Nat.le_self_pow (by omega) 5
  have hqodd : Odd q := (show Odd 5 from ⟨2, rfl⟩).pow
  have hd := a_odd_decomp_mod_n4 hqodd
  rw [if_pos hq5] at hd
  have ht3 : 24 * oddBlockPart q 3 = 3 ^ q - 3 := by
    have h8 := oddBlockPart_three_odd q hqodd
    have h3 : 3 * (3 ^ (q - 1) - 1) = 3 ^ q - 3 := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', show q - 1 + 1 = q by omega]
    linarith
  have ht5_mod : oddBlockPart q 5 % 5 = 1 := by
    have h5 := oddBlockPart_five_odd q hqodd
    have h384 : (384 : ℤ) * (oddBlockPart q 5 : ℤ) =
        (5 : ℤ) ^ (q - 1) - (3 : ℤ) ^ q + 2 := by
      apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by norm_num)
      have : (5 : ℤ) * (5 : ℤ) ^ (q - 1) = (5 : ℤ) ^ q := by
        rw [← pow_succ', show q - 1 + 1 = q by omega]
      linarith
    have h5q1 : (5 : ℤ) ∣ (5 : ℤ) ^ (q - 1) := dvd_pow_self 5 (by omega)
    have h3q : (5 : ℤ) ∣ ((3 : ℤ) ^ q - 3) := fermat_prime_pow_int h5p 3 r
    have hrem : (5 : ℤ) ∣ ((384 : ℤ) * ((oddBlockPart q 5 : ℤ) - 1)) := by
      have : (384 : ℤ) * ((oddBlockPart q 5 : ℤ) - 1) =
          (5 : ℤ) ^ (q - 1) - ((3 : ℤ) ^ q - 3) - 385 := by linarith
      rw [this]
      exact dvd_sub (dvd_sub h5q1 h3q) (by norm_num)
    have hcop : IsCoprime (5 : ℤ) 384 := ⟨77, -1, by norm_num⟩
    have := hcop.dvd_of_dvd_mul_left hrem
    omega
  have ht5_ge : 1 ≤ oddBlockPart q 5 := by omega
  have hmod : 24 * a q ≡ 24 + 5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r)
      [MOD 5 ^ (4 * r + 1)] := by
    obtain ⟨u, hu⟩ : ∃ u, oddBlockPart q 5 = 1 + 5 * u := ⟨oddBlockPart q 5 / 5, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, q ^ 6 = 5 ^ (4 * r + 1) * v := by
      have : 5 ^ (4 * r + 1) ∣ q ^ 6 := by
        simp only [q, ← pow_mul]; exact pow_dvd_pow 5 (by omega)
      exact this
    have hq2 : q ^ 2 = 5 ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
    have hq4 : q ^ 4 = 5 ^ (4 * r) := by simp [q, ← pow_mul, mul_comm]
    have heq : 24 * a q = (24 + 5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r)) +
        5 ^ (4 * r + 1) * (24 * u +
          24 * v * ∑ k ∈ (Finset.Icc 7 q).filter (fun k => k % 2 = 1),
            oddBlockPart q k * q ^ (k - 7)) := by
      calc
        24 * a q = 24 + (24 * oddBlockPart q 3) * q ^ 2 + 24 * oddBlockPart q 5 * q ^ 4 +
            24 * q ^ 6 * ∑ k ∈ (Finset.Icc 7 q).filter (fun k => k % 2 = 1),
              oddBlockPart q k * q ^ (k - 7) := by rw [hd]; ring
        _ = _ := by
            rw [ht3, hq2, hu, hq4, hv, show 5 ^ (4 * r + 1) = 5 * 5 ^ (4 * r) by rw [pow_succ']]
            ring
    rw [heq, Nat.ModEq, add_comm, Nat.mul_add_mod]
  have h5_1 : 5 ∣ (3 ^ q - 3) := by
    simpa using
      (fermat_three_pow_exact_val (e := 1) h5p le_rfl hr).mpr (by norm_num)
  have h5_2 : ¬(5 ^ 2 ∣ (3 ^ q - 3)) := by
    rw [fermat_three_pow_exact_val h5p le_rfl hr]; norm_num
  have hdv : 5 ^ (2 * r + 1) ∣ (a q - 1) := by
    have hcop : Nat.Coprime (5 ^ (2 * r + 1)) 24 :=
      (h5p.coprime_iff_not_dvd.mpr (by norm_num)).pow_left _
    refine hcop.dvd_of_dvd_mul_left ?_
    have hsub := (Nat.modEq_iff_dvd' (show 24 + 5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r) ≤
        24 * a q by
      have hq2 : q ^ 2 = 5 ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
      have hq4 : q ^ 4 = 5 ^ (4 * r) := by simp [q, ← pow_mul, mul_comm]
      have h5le : 24 * 5 ^ (4 * r) ≤ 24 * (oddBlockPart q 5 * q ^ 4) := by
        rw [← hq4]
        simpa [mul_assoc] using Nat.mul_le_mul_left 24 (Nat.le_mul_of_pos_left _ ht5_ge)
      have h3eq : 5 ^ (2 * r) * (3 ^ q - 3) = 24 * (oddBlockPart q 3 * q ^ 2) := by
        rw [← hq2, ← ht3]; ring
      rw [hd, h3eq]; omega)).mp hmod.symm
    have h1 : 5 ^ (2 * r + 1) ∣
        (24 * (a q - 1) - (5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r))) := by
      have : 24 * (a q - 1) - (5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r)) =
          24 * a q - (24 + 5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r)) := by omega
      rw [this]; exact dvd_trans (pow_dvd_pow 5 (by omega)) hsub
    have h2 : 5 ^ (2 * r + 1) ∣ (5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r)) := by
      refine dvd_add ?_ (dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega)) 24)
      rw [pow_succ]; exact mul_dvd_mul_left _ h5_1
    have hge : 5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r) ≤ 24 * (a q - 1) := by
      have hq2 : q ^ 2 = 5 ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
      have hq4 : q ^ 4 = 5 ^ (4 * r) := by simp [q, ← pow_mul, mul_comm]
      have h5le : 24 * 5 ^ (4 * r) ≤ 24 * (oddBlockPart q 5 * q ^ 4) := by
        rw [← hq4]
        simpa [mul_assoc] using Nat.mul_le_mul_left 24 (Nat.le_mul_of_pos_left _ ht5_ge)
      have h3eq : 5 ^ (2 * r) * (3 ^ q - 3) = 24 * (oddBlockPart q 3 * q ^ 2) := by
        rw [← hq2, ← ht3]; ring
      rw [hd, h3eq]; omega
    have := dvd_add h1 h2
    rwa [Nat.sub_add_cancel hge] at this
  have hndv : ¬(5 ^ (2 * r + 2) ∣ (a q - 1)) := by
    intro hbad
    have h24 : 5 ^ (2 * r + 2) ∣ 24 * (a q - 1) := dvd_mul_of_dvd_right hbad 24
    have hsub := (Nat.modEq_iff_dvd' (show 24 + 5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r) ≤
        24 * a q by
      have hq2 : q ^ 2 = 5 ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
      have hq4 : q ^ 4 = 5 ^ (4 * r) := by simp [q, ← pow_mul, mul_comm]
      have h5le : 24 * 5 ^ (4 * r) ≤ 24 * (oddBlockPart q 5 * q ^ 4) := by
        rw [← hq4]
        simpa [mul_assoc] using Nat.mul_le_mul_left 24 (Nat.le_mul_of_pos_left _ ht5_ge)
      have h3eq : 5 ^ (2 * r) * (3 ^ q - 3) = 24 * (oddBlockPart q 3 * q ^ 2) := by
        rw [← hq2, ← ht3]; ring
      rw [hd, h3eq]; omega)).mp hmod.symm
    have h1 : 5 ^ (2 * r + 2) ∣
        (24 * (a q - 1) - (5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r))) := by
      have : 24 * (a q - 1) - (5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r)) =
          24 * a q - (24 + 5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r)) := by omega
      rw [this]; exact dvd_trans (pow_dvd_pow 5 (by omega)) hsub
    have hge : 5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r) ≤ 24 * (a q - 1) := by
      have hq2 : q ^ 2 = 5 ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
      have hq4 : q ^ 4 = 5 ^ (4 * r) := by simp [q, ← pow_mul, mul_comm]
      have h5le : 24 * 5 ^ (4 * r) ≤ 24 * (oddBlockPart q 5 * q ^ 4) := by
        rw [← hq4]
        simpa [mul_assoc] using Nat.mul_le_mul_left 24 (Nat.le_mul_of_pos_left _ ht5_ge)
      have h3eq : 5 ^ (2 * r) * (3 ^ q - 3) = 24 * (oddBlockPart q 3 * q ^ 2) := by
        rw [← hq2, ← ht3]; ring
      rw [hd, h3eq]; omega
    have h2 : 5 ^ (2 * r + 2) ∣ (5 ^ (2 * r) * (3 ^ q - 3) + 24 * 5 ^ (4 * r)) := by
      have := Nat.dvd_sub h24 h1
      rwa [Nat.sub_sub_self hge] at this
    have h4r : 5 ^ (2 * r + 2) ∣ 24 * 5 ^ (4 * r) :=
      dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega)) 24
    have h3 : 5 ^ (2 * r + 2) ∣ 5 ^ (2 * r) * (3 ^ q - 3) := (Nat.dvd_add_iff_left h4r).mpr h2
    rw [pow_add, mul_dvd_mul_iff_left (by positivity)] at h3
    exact h5_2 h3
  have ha1_ne : a q - 1 ≠ 0 := by
    rcases hdv with ⟨c, hc⟩
    intro h0; rw [h0] at hc
    have hq4 : 0 < 5 ^ (4 * r) := by positivity
    have hge : 24 * 5 ^ (4 * r) ≤ 24 * (a q - 1) := by
      have hq4' : q ^ 4 = 5 ^ (4 * r) := by simp [q, ← pow_mul, mul_comm]
      have h5le : 5 ^ (4 * r) ≤ oddBlockPart q 5 * q ^ 4 := by
        rw [← hq4']; exact Nat.le_mul_of_pos_left _ ht5_ge
      rw [hd]; omega
    omega
  have hle : 2 * r + 1 ≤ padicValNat 5 (a q - 1) := (padicValNat_dvd_iff_le ha1_ne).mp hdv
  have hlt : ¬(2 * r + 2 ≤ padicValNat 5 (a q - 1)) := mt (padicValNat_dvd_iff_le ha1_ne).mpr hndv
  exact ⟨hmod, ((Nat.modEq_iff_dvd' (a_pos (by omega))).mpr hdv).symm, by omega⟩

private lemma prime_pow_supercongruence_three {r : ℕ} (hr : 1 ≤ r) :
    8 * a (3 ^ r) ≡ 8 + 3 ^ (2 * r) * (3 ^ (3 ^ r - 1) - 1) [MOD 3 ^ (4 * r + 1)] ∧
      (2 ≤ r → (8 * (a (3 ^ r) : ℤ)) ≡ 8 - (3 : ℤ) ^ (2 * r) [ZMOD (3 : ℤ) ^ (4 * r + 1)]) ∧
      a (3 ^ r) ≡ 1 [MOD 3 ^ (2 * r)] ∧
      padicValNat 3 (a (3 ^ r) - 1) = 2 * r := by
  have h3p : Nat.Prime 3 := Nat.prime_three
  have : Fact (Nat.Prime 3) := ⟨h3p⟩
  set q : ℕ := 3 ^ r
  have hq3 : 3 ≤ q := Nat.le_self_pow (by omega) 3
  have hqodd : Odd q := (show Odd 3 from ⟨1, rfl⟩).pow
  have hd := a_odd_decomp_mod_n4 hqodd
  have ht3 := oddBlockPart_three_odd q hqodd
  have ht5 : 5 ≤ q → 3 ∣ oddBlockPart q 5 := by
    intro _
    have h5 := oddBlockPart_five_odd q hqodd
    have h5q_mod9 : (9 : ℤ) ∣ ((5 : ℤ) ^ q + 10) := by
      have hpow : ∀ k : ℕ, 1 ≤ k → (5 : ℤ) ^ (3 ^ k) % 9 = 8 := by
        intro k hk
        obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
        clear hk
        induction u with
        | zero => norm_num
        | succ u ih =>
            rw [show 3 ^ (u + 1 + 1) = 3 ^ (u + 1) * 3 by rw [pow_succ], pow_mul]
            have : (5 : ℤ) ^ (3 ^ (u + 1)) = 9 * ((5 : ℤ) ^ (3 ^ (u + 1)) / 9) + 8 := by omega
            set c := (5 : ℤ) ^ (3 ^ (u + 1)) / 9
            rw [this, show (9 * c + 8) ^ 3 = 9 * (81 * c ^ 3 + 216 * c ^ 2 + 192 * c + 56) + 8
              by ring]
            omega
      have hpr : (5 : ℤ) ^ q % 9 = 8 := hpow r hr
      exact ⟨((5 : ℤ) ^ q + 10) / 9, by omega⟩
    have h3q_mod9 : (9 : ℤ) ∣ (5 * (3 : ℤ) ^ q) :=
      dvd_mul_of_dvd_right (by
        rw [show (9 : ℤ) = 3 ^ 2 by norm_num]
        exact pow_dvd_pow 3 (by omega)) 5
    have h9 : (9 : ℤ) ∣ ((1920 : ℤ) * (oddBlockPart q 5 : ℤ)) := by
      rw [h5, show (5 : ℤ) ^ q - 5 * (3 : ℤ) ^ q + 10 = ((5 : ℤ) ^ q + 10) - 5 * (3 : ℤ) ^ q
        by ring]
      exact dvd_sub h5q_mod9 h3q_mod9
    rcases h9 with ⟨c, hc⟩
    have h640 : (640 : ℤ) * (oddBlockPart q 5 : ℤ) = 3 * c := by linarith
    have h3d : (3 : ℤ) ∣ (640 : ℤ) * (oddBlockPart q 5 : ℤ) := ⟨c, h640⟩
    have hcop : IsCoprime (3 : ℤ) 640 := ⟨-213, 1, by norm_num⟩
    exact_mod_cast hcop.dvd_of_dvd_mul_left h3d
  have hmod : 8 * a q ≡ 8 + 3 ^ (2 * r) * (3 ^ (q - 1) - 1) [MOD 3 ^ (4 * r + 1)] := by
    obtain ⟨v, hv⟩ : ∃ v, q ^ 6 = 3 ^ (4 * r + 1) * v :=
      by simp only [q, ← pow_mul]; exact pow_dvd_pow 3 (by omega)
    have hq2 : q ^ 2 = 3 ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
    have h5term : ∃ u, (if 5 ≤ q then oddBlockPart q 5 * q ^ 4 else 0) = 3 ^ (4 * r + 1) * u := by
      split_ifs with h5
      · rcases ht5 h5 with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rw [hu, show 3 * u * q ^ 4 = (3 * q ^ 4) * u by ring]
        congr 1; simp [q, ← pow_mul, ← pow_succ', mul_comm]
      · exact ⟨0, by simp⟩
    rcases h5term with ⟨u, hu⟩
    have heq : 8 * a q = (8 + 3 ^ (2 * r) * (3 ^ (q - 1) - 1)) +
        3 ^ (4 * r + 1) * (8 * u +
          8 * v * ∑ k ∈ (Finset.Icc 7 q).filter (fun k => k % 2 = 1),
            oddBlockPart q k * q ^ (k - 7)) := by
      calc
        8 * a q = 8 + (8 * oddBlockPart q 3) * q ^ 2 +
            8 * (if 5 ≤ q then oddBlockPart q 5 * q ^ 4 else 0) +
            8 * q ^ 6 * ∑ k ∈ (Finset.Icc 7 q).filter (fun k => k % 2 = 1),
              oddBlockPart q k * q ^ (k - 7) := by rw [hd]; ring
        _ = _ := by rw [ht3, hq2, hu, hv]; ring
    rw [heq, Nat.ModEq, add_comm, Nat.mul_add_mod]
  have hr2 : 2 ≤ r →
      (8 * (a q : ℤ)) ≡ 8 - (3 : ℤ) ^ (2 * r) [ZMOD (3 : ℤ) ^ (4 * r + 1)] := by
    intro h2
    have h1z : (8 * (a q : ℤ)) ≡
        8 + (3 : ℤ) ^ (2 * r) * ((3 : ℤ) ^ (q - 1) - 1) [ZMOD (3 : ℤ) ^ (4 * r + 1)] := by
      have hge1 : 1 ≤ 3 ^ (q - 1) := Nat.one_le_pow _ _ (by omega)
      simpa [Nat.cast_sub hge1] using (Int.natCast_modEq_iff.mpr hmod)
    refine h1z.trans (Int.modEq_iff_dvd.mpr ?_)
    have hsub : (8 - (3 : ℤ) ^ (2 * r)) - (8 + (3 : ℤ) ^ (2 * r) * ((3 : ℤ) ^ (q - 1) - 1)) =
        -(3 : ℤ) ^ (2 * r + (q - 1)) := by rw [pow_add]; ring
    rw [hsub, dvd_neg]
    refine pow_dvd_pow 3 ?_
    have h3fn : ∀ u : ℕ, 2 * (u + 2) + 2 ≤ 3 ^ (u + 2) := fun u => by
      induction u with
      | zero => norm_num
      | succ u ih =>
          rw [show u + 1 + 2 = (u + 2) + 1 by omega, pow_succ 3 (u + 2)]; omega
    have h3ge : 2 * r + 2 ≤ 3 ^ r := by simpa [show r - 2 + 2 = r by omega] using h3fn (r - 2)
    omega
  have hge_rhs : 8 + 3 ^ (2 * r) * (3 ^ (q - 1) - 1) ≤ 8 * a q := by
    have hq2 : q ^ 2 = 3 ^ (2 * r) := by simp [q, ← pow_mul, mul_comm]
    have hle1 : 1 + oddBlockPart q 3 * q ^ 2 ≤ a q := by rw [hd]; omega
    calc 8 + 3 ^ (2 * r) * (3 ^ (q - 1) - 1)
        = 8 * (1 + oddBlockPart q 3 * q ^ 2) := by rw [← hq2, ← ht3]; ring
      _ ≤ 8 * a q := Nat.mul_le_mul_left 8 hle1
  have hsub := (Nat.modEq_iff_dvd' hge_rhs).mp hmod.symm
  have hdv : 3 ^ (2 * r) ∣ (a q - 1) := by
    have hcop : Nat.Coprime (3 ^ (2 * r)) 8 :=
      (h3p.coprime_iff_not_dvd.mpr (by norm_num)).pow_left _
    refine hcop.dvd_of_dvd_mul_left ?_
    have h1 : 3 ^ (2 * r) ∣ (8 * (a q - 1) - 3 ^ (2 * r) * (3 ^ (q - 1) - 1)) := by
      rw [show 8 * (a q - 1) - 3 ^ (2 * r) * (3 ^ (q - 1) - 1) =
        8 * a q - (8 + 3 ^ (2 * r) * (3 ^ (q - 1) - 1)) by omega]
      exact dvd_trans (pow_dvd_pow 3 (by omega)) hsub
    have := dvd_add h1 (dvd_mul_right (3 ^ (2 * r)) (3 ^ (q - 1) - 1))
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hndv : ¬(3 ^ (2 * r + 1) ∣ (a q - 1)) := by
    intro hbad
    have h8 : 3 ^ (2 * r + 1) ∣ 8 * (a q - 1) := dvd_mul_of_dvd_right hbad 8
    have h1 : 3 ^ (2 * r + 1) ∣ (8 * (a q - 1) - 3 ^ (2 * r) * (3 ^ (q - 1) - 1)) := by
      rw [show 8 * (a q - 1) - 3 ^ (2 * r) * (3 ^ (q - 1) - 1) =
        8 * a q - (8 + 3 ^ (2 * r) * (3 ^ (q - 1) - 1)) by omega]
      exact dvd_trans (pow_dvd_pow 3 (by omega)) hsub
    have h2 := Nat.dvd_sub h8 h1
    rw [Nat.sub_sub_self (by omega), pow_succ, mul_dvd_mul_iff_left (by positivity)] at h2
    have h3d : 3 ∣ 3 ^ (q - 1) := dvd_pow_self 3 (by omega)
    have hge1 : 1 ≤ 3 ^ (q - 1) := Nat.one_le_pow _ _ (by omega)
    have : 3 ∣ 1 := by
      have := Nat.dvd_sub h3d h2
      rwa [Nat.sub_sub_self hge1] at this
    omega
  have ha1_ne : a q - 1 ≠ 0 := by
    have : 1 < 3 ^ (q - 1) := Nat.one_lt_pow (by omega) (by omega)
    have : 0 < 3 ^ (2 * r) * (3 ^ (q - 1) - 1) := Nat.mul_pos (by positivity) (by omega)
    omega
  have hle : 2 * r ≤ padicValNat 3 (a q - 1) := (padicValNat_dvd_iff_le ha1_ne).mp hdv
  have hlt : ¬(2 * r + 1 ≤ padicValNat 3 (a q - 1)) := mt (padicValNat_dvd_iff_le ha1_ne).mpr hndv
  exact ⟨hmod, hr2, ((Nat.modEq_iff_dvd' (a_pos (by omega))).mpr hdv).symm, by omega⟩

/-! ### Section 8. Main exported theorems -/

/-- Formal series reversion and Lagrange inversion for OEIS A227463: `egf` is the unique
zero-constant-term compositional inverse of `arcsinh(X) / exp(X)` (and the unique solution of
`A(X) = sinh(X exp(A(X)))`), with positive integer coefficients `a(n) = (n - 1)! [X^n]
exp(n sinh(X)) = P_n(n) / n` for all `n >= 1`. -/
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
  have hcore := shifted_reversion_core 1
  simp only [arcsinhDivExpShifted_one, egfShifted_one, Int.cast_one, one_smul] at hcore
  have hdiv : arcsinhDivExp * PowerSeries.exp ℚ = arcsinhSeries := by
    rw [arcsinhDivExp, mul_assoc, mul_comm (PowerSeries.evalNegHom _),
      PowerSeries.exp_mul_exp_neg_eq_one, mul_one]
  refine ⟨hdiv, hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2, ?_⟩
  intro n hn
  have hne : n ≠ 0 := by omega
  have hcegf : (n.factorial : ℚ) * PowerSeries.coeff n egf = (a n : ℚ) := by
    simp only [egf, PowerSeries.coeff_mk, hne, ↓reduceIte]
    have hnf : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have hmul := mul_a_eq_expSinhPoly hn
  have hlag : (a n : ℚ) =
      ((n - 1).factorial : ℚ) * PowerSeries.coeff n (expSinhSeries (n : ℚ)) := by
    have hpoly := coeff_expSinhSeries_int (n : ℤ) n
    simp only [Int.cast_natCast] at hpoly
    have hmul_q : (n : ℚ) * (a n : ℚ) = (expSinhPoly (n : ℤ) n : ℚ) := by exact_mod_cast hmul
    have hfac : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, mul_assoc] at hpoly
    apply mul_left_cancel₀ (show (n : ℚ) ≠ 0 by positivity)
    linarith
  exact ⟨a_pos hn, hcegf, hlag, hmul⟩

/-- Formal Lagrange inversion for the shifted one-parameter family `A_c(X) = sinh(X exp(c A_c(X)))`
(`c : ℤ`): `egfShifted c` is the unique zero-constant-term solution, and its coefficients satisfy
`(c * n) * a_c(n) = P_n(c * n)` for every `n >= 1`. -/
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
  have hcore := shifted_reversion_core c
  refine ⟨hcore.1, hcore.2.2.2.1, fun B hB0 hB => hcore.2.2.2.2 B hB0 (Or.inr hB), ?_⟩
  intro n hn
  refine ⟨?_, mul_aShifted_eq_expSinhPoly c hn⟩
  simp only [egfShifted, PowerSeries.coeff_mk, show n ≠ 0 by omega, ↓reduceIte]
  have hnf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- Universal odd-index rescaling and dyadic periodicity theorem for `P_{2m+1}(z) = n! [x^n]
exp(z sinh(x))` across all odd integers `z`, together with the specialization `z = 1` to the
odd-block Bell numbers `oddBlockBell` (OEIS A003724). -/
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
  have hbell_eq : ∀ n : ℕ, (oddBlockBell n : ℤ) = expSinhPoly 1 n := by
    intro n; simp [oddBlockBell, expSinhPoly]
  have hbell_odd : ∀ m : ℕ, oddBlockBell (2 * m + 1) = 2 ^ m * oddShiftTri m 0 := by
    intro m
    have h1 := expSinhPoly_odd_eq_scaled 1 odd_one m
    rw [← hbell_eq] at h1
    have hq1 : oddScaledPoly 1 m = (oddShiftTri m 0 : ℤ) := by
      unfold oddScaledPoly
      rw [Finset.sum_range_succ']
      simp [zero_pow (Nat.succ_ne_zero _)]
    rw [hq1] at h1
    exact_mod_cast h1
  have hbell_even : ∀ m : ℕ, oddBlockBell (2 * m) % 2 = 1 := by
    intro m
    cases m with
    | zero => simp [oddBlockBell, oddBlockPart]
    | succ u =>
        set m := u + 1
        unfold oddBlockBell
        have hfilt : ∑ k ∈ Finset.range (2 * m + 1), oddBlockPart (2 * m) k =
            ∑ k ∈ Finset.range (m + 1), oddBlockPart (2 * m) (2 * k) := by
          have hf : ∑ k ∈ Finset.range (2 * m + 1), oddBlockPart (2 * m) k =
              ∑ k ∈ (Finset.range (2 * m + 1)).filter (fun k => k % 2 = 0),
                oddBlockPart (2 * m) k := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro k hk hnot; simp only [Finset.mem_filter, hk, true_and] at hnot
            exact oddBlockPart_parity_zero (2 * m) k (by omega)
          rw [hf]; symm
          refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          · intro k1 _ k2 _ h; omega
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
            exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hfilt, Finset.sum_range_succ, oddBlockPart_diag (2 * m)]
        have hev : 2 ∣ ∑ k ∈ Finset.range m, oddBlockPart (2 * m) (2 * k) := by
          refine Finset.dvd_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [oddBlockPart_even_eq_centralFact]
          exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
        omega
  refine ⟨expSinhPoly_odd_eq_scaled, oddScaledPoly_dyadic_period, fun m => ⟨hbell_odd m, ?_,
    hbell_even m⟩, fun s m hs => ?_⟩
  · intro hm
    have hv := padicValNat_expSinhPoly_odd_ne3 1 odd_one hm
    rw [← hbell_eq, Int.natAbs_natCast] at hv
    exact hv
  · have hd : ∀ k : ℕ, (oddBlockBell (2 * k + 1) : ℤ) / (2 : ℤ) ^ k =
        (oddShiftTri k 0 : ℤ) := fun k => by
      rw [hbell_odd k, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Int.mul_ediv_cancel_left _ (by positivity)]
    rw [hd (m + 2 ^ (s + 1)), hd m]
    exact Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr (oddShiftTri_zero_period s m hs))

/-- Resolution of all four of Peter Bala's September 3, 2026 conjectural 2-adic valuations for
OEIS A227463: `v_2(a(8n + 1)) = 4n`, `v_2(a(8n + 3)) = 4n + 1`, `v_2(a(8n + 5)) = 4n + 2`, and
`v_2(a(8n + 4)) = 8n + 4` for every `n : ℕ`. -/
theorem bala_two_adic_conjectures (n : ℕ) :
    padicValNat 2 (a (8 * n + 1)) = 4 * n ∧
      padicValNat 2 (a (8 * n + 3)) = 4 * n + 1 ∧
      padicValNat 2 (a (8 * n + 5)) = 4 * n + 2 ∧
      padicValNat 2 (a (8 * n + 4)) = 8 * n + 4 :=
  ⟨by simpa [show 2 * (4 * n) + 1 = 8 * n + 1 by omega] using
      padicValNat_a_odd_ne3 (m := 4 * n) (by omega),
   by simpa [show 2 * (4 * n + 1) + 1 = 8 * n + 3 by omega] using
      padicValNat_a_odd_ne3 (m := 4 * n + 1) (by omega),
   by simpa [show 2 * (4 * n + 2) + 1 = 8 * n + 5 by omega] using
      padicValNat_a_odd_ne3 (m := 4 * n + 2) (by omega),
   (even_branch_8n4 n).2.1⟩

/-- Exact mod-16 odd parts on `8n + 1`, `8n + 3`, `8n + 5`, uniform odd-`z` valuation on
`m ≢ 3 (mod 4)`, and exact linear collapse `v_2(P_{8n+7}(z)) = v_2(a_c(8n + 7)) = 4n + 5` for
`z ≡ 3, 5 (mod 8)` and shifted parameters `c ≡ 3, 5 (mod 8)`. -/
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
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨odd_part_mod16, fun z hz m hm => padicValNat_expSinhPoly_odd_ne3 z hz hm,
    fun z hz n => padicValNat_expSinhPoly_8n7_35 z hz n, ?_⟩
  intro c hc n
  have hmul := mul_aShifted_eq_expSinhPoly c (n := 8 * n + 7) (by omega)
  have hcn : (c * ((8 * n + 7 : ℕ) : ℤ)) % 8 = 3 ∨ (c * ((8 * n + 7 : ℕ) : ℤ)) % 8 = 5 := by
    rw [Int.mul_emod]
    have : ((8 * n + 7 : ℕ) : ℤ) % 8 = 7 := by omega
    rw [this]; rcases hc with h | h <;> [right; left] <;> rw [h] <;> norm_num
  have hval := padicValNat_expSinhPoly_8n7_35 (c * ((8 * n + 7 : ℕ) : ℤ)) hcn n
  have habs := congr_arg Int.natAbs hmul
  rw [Int.natAbs_mul] at habs
  have hcne : (c * ((8 * n + 7 : ℕ) : ℤ)).natAbs ≠ 0 := by
    intro h0; have : c * ((8 * n + 7 : ℕ) : ℤ) = 0 := Int.natAbs_eq_zero.mp h0; omega
  have hane : (aShifted c (8 * n + 7)).natAbs ≠ 0 := by
    intro h0
    have : (expSinhPoly (c * ((8 * n + 7 : ℕ) : ℤ)) (8 * n + 7)).natAbs = 0 := by
      rw [← habs, h0, mul_zero]
    rw [this, padicValNat_zero_right] at hval; omega
  have hcodd : ¬(2 ∣ (c * ((8 * n + 7 : ℕ) : ℤ)).natAbs) := by
    intro h2
    have : (2 : ℤ) ∣ c * ((8 * n + 7 : ℕ) : ℤ) := Int.natCast_dvd.mpr h2
    omega
  rw [← habs, padicValNat.mul hcne hane, padicValNat.eq_zero_of_not_dvd hcodd, zero_add] at hval
  exact hval

/-- Complete 2-adic valuation and two-root Hensel classification of the fourth odd branch
`a(8n + 7)`: `2^{4n+6} | a(8n + 7)` with dyadic shift `2^s (mod 2^{s+1})`, exact valuation `4n + 6`
on `n ≡ 0, 3, 4, 7 (mod 8)` and `4n + 7` on `n ≡ 1, 2 (mod 8)`, and two unique simple 2-adic roots
`nu_1, nu_2 ∈ ℤ_[2]` (`nu_1 ≡ 133`, `nu_2 ≡ 150 (mod 256)`) on `n ≡ 5, 6 (mod 8)`. -/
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
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval_base : ∀ n : ℕ, padicValNat 2 (a (8 * n + 7)) =
      4 * n + 6 + padicValNat 2 (oddBranch7Quot n) := by
    intro n
    have ⟨hdvd, hpos⟩ := oddBranch7_dvd_and_pos n
    have hmul : a (8 * n + 7) = 2 ^ (4 * n + 6) * oddBranch7Quot n :=
      (Nat.mul_div_cancel' hdvd).symm
    rw [hmul, padicValNat.mul (by positivity) (Nat.ne_of_gt hpos), padicValNat.prime_pow]
  have build_branch : ∀ r : ℕ, (r = 5 ∨ r = 6) →
      ∃ ν : ℤ_[2],
        ((2 : ℤ_[2]) ^ 3) ∣ (ν - (r : ℤ_[2])) ∧
        (∀ n : ℕ, n % 8 = r → (n : ℤ_[2]) ≠ ν ∧
          padicValNat 2 (a (8 * n + 7)) = 4 * n + 5 + ((n : ℤ_[2]) - ν).valuation) ∧
        (∀ s n : ℕ, n % 8 = r →
          (2 ^ (s + 2) ∣ oddBranch7Quot n ↔ ((2 : ℤ_[2]) ^ (s + 3)) ∣ ((n : ℤ_[2]) - ν))) ∧
        (∀ ν' : ℤ_[2], ((2 : ℤ_[2]) ^ 3) ∣ (ν' - (r : ℤ_[2])) →
          (∀ n : ℕ, n % 8 = r →
            padicValNat 2 (a (8 * n + 7)) = 4 * n + 5 + ((n : ℤ_[2]) - ν').valuation) →
          ν' = ν) := by
    intro r hr
    let g : ℕ → ℕ := fun q => oddBranch7Quot (8 * q + r) / 4
    have hg_mul : ∀ q : ℕ, oddBranch7Quot (8 * q + r) = 4 * g q := by
      intro q
      have hm := oddBranch7_mod4 (8 * q + r)
      have h4 : 4 ∣ oddBranch7Quot (8 * q + r) := by
        rcases hr with rfl | rfl <;> simp [show (8 * q + 5) % 8 = 5 by omega,
          show (8 * q + 6) % 8 = 6 by omega] at hm <;> omega
      exact (Nat.mul_div_cancel' h4).symm
    have hg_pos : ∀ q : ℕ, 0 < g q := by
      intro q
      have := (oddBranch7_dvd_and_pos (8 * q + r)).2
      rw [hg_mul q] at this; omega
    have hg_shift : ∀ s q : ℕ, (g (q + 2 ^ s) : ℤ) - (g q : ℤ) ≡
        (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)] := by
      intro s q
      have hs := oddBranch7_dyadic_shift (s + 2) (8 * q + r) (by omega)
      rw [show 8 * q + r + 2 ^ (s + 2 + 1) = 8 * (q + 2 ^ s) + r by ring,
        hg_mul (q + 2 ^ s), hg_mul q] at hs
      have hd := Int.modEq_iff_dvd.mp hs.symm
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      rcases hd with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      push_cast at hc
      have e1 : (2 : ℤ) ^ (s + 2) = 4 * (2 : ℤ) ^ s := by ring
      have e2 : (2 : ℤ) ^ (s + 2 + 1) = 4 * (2 : ℤ) ^ (s + 1) := by ring
      rw [e1, e2] at hc; linarith
    obtain ⟨ρ, hval, hdvd, huniq⟩ := existsUnique_padic_root_of_isometry g hg_pos hg_shift
    set ν : ℤ_[2] := (2 : ℤ_[2]) ^ 3 * ρ + (r : ℤ_[2])
    have hν3 : ((2 : ℤ_[2]) ^ 3) ∣ (ν - (r : ℤ_[2])) := ⟨ρ, by simp [ν]⟩
    have hn_val : ∀ n : ℕ, n % 8 = r → (n : ℤ_[2]) ≠ ν ∧
        padicValNat 2 (a (8 * n + 7)) = 4 * n + 5 + ((n : ℤ_[2]) - ν).valuation := by
      intro n hn
      set q : ℕ := n / 8
      have hnq : n = 8 * q + r := by omega
      have hdiff : (n : ℤ_[2]) - ν = (2 : ℤ_[2]) ^ 3 * ((q : ℤ_[2]) - ρ) := by
        simp only [ν, hnq]; push_cast; ring
      have hqne := (hval q).1
      have hsub_ne : (q : ℤ_[2]) - ρ ≠ 0 := sub_ne_zero.mpr hqne
      have hnne : (n : ℤ_[2]) ≠ ν := by
        intro heq
        have : (n : ℤ_[2]) - ν = 0 := sub_eq_zero.mpr heq
        rw [hdiff] at this
        exact hsub_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
      refine ⟨hnne, ?_⟩
      have hv3 : ((n : ℤ_[2]) - ν).valuation = 3 + ((q : ℤ_[2]) - ρ).valuation := by
        rw [hdiff, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rw [Nat.cast_ofNat],
          PadicInt.valuation_p_pow_mul 3 _ hsub_ne]
      rw [hval_base n, hv3, hnq, hg_mul q, show (4 : ℕ) = 2 ^ 2 by norm_num,
        padicValNat.mul (by norm_num) (Nat.ne_of_gt (hg_pos q)), padicValNat.prime_pow,
        (hval q).2]
      omega
    have hn_dvd : ∀ s n : ℕ, n % 8 = r →
        (2 ^ (s + 2) ∣ oddBranch7Quot n ↔ ((2 : ℤ_[2]) ^ (s + 3)) ∣ ((n : ℤ_[2]) - ν)) := by
      intro s n hn
      set q : ℕ := n / 8
      have hnq : n = 8 * q + r := by omega
      have hdiff : (n : ℤ_[2]) - ν = (2 : ℤ_[2]) ^ 3 * ((q : ℤ_[2]) - ρ) := by
        simp only [ν, hnq]; push_cast; ring
      rw [hdiff, hnq, hg_mul q, show 2 ^ (s + 2) = 4 * 2 ^ s by ring,
        mul_dvd_mul_iff_left (by omega), hdvd s q,
        show (2 : ℤ_[2]) ^ (s + 3) = (2 : ℤ_[2]) ^ 3 * (2 : ℤ_[2]) ^ s by ring,
        mul_dvd_mul_iff_left (show (2 : ℤ_[2]) ^ 3 ≠ 0 by norm_num)]
    refine ⟨ν, hν3, hn_val, hn_dvd, ?_⟩
    intro ν' hν'3 hν'val
    rcases hν'3 with ⟨ρ', hρ'⟩
    have hν'_eq : ν' = (2 : ℤ_[2]) ^ 3 * ρ' + (r : ℤ_[2]) := by
      calc ν' = (ν' - (r : ℤ_[2])) + (r : ℤ_[2]) := by ring
        _ = (2 : ℤ_[2]) ^ 3 * ρ' + (r : ℤ_[2]) := by rw [hρ']
    suffices hρeq : ρ' = ρ by rw [hν'_eq, hρeq]
    apply huniq ρ'
    intro q
    have hv1 := (hn_val (8 * q + r) (by omega)).2
    have hv2 := hν'val (8 * q + r) (by omega)
    have hveq : (((8 * q + r : ℕ) : ℤ_[2]) - ν').valuation =
        (((8 * q + r : ℕ) : ℤ_[2]) - ν).valuation := by omega
    have hd1 : ((8 * q + r : ℕ) : ℤ_[2]) - ν = (2 : ℤ_[2]) ^ 3 * ((q : ℤ_[2]) - ρ) := by
      simp only [ν]; push_cast; ring
    have hd2 : ((8 * q + r : ℕ) : ℤ_[2]) - ν' = (2 : ℤ_[2]) ^ 3 * ((q : ℤ_[2]) - ρ') := by
      rw [hν'_eq]; push_cast; ring
    have hs1 : (q : ℤ_[2]) - ρ ≠ 0 := sub_ne_zero.mpr (hval q).1
    have h2nat : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := (Nat.cast_ofNat).symm
    have hs2 : (q : ℤ_[2]) - ρ' ≠ 0 := by
      intro h0
      rw [hd2, h0, mul_zero, PadicInt.valuation_zero, hd1, h2nat,
        PadicInt.valuation_p_pow_mul 3 _ hs1] at hveq
      omega
    rw [hd1, hd2, h2nat, PadicInt.valuation_p_pow_mul 3 _ hs1,
      PadicInt.valuation_p_pow_mul 3 _ hs2] at hveq
    rw [(hval q).2]; omega
  obtain ⟨ν₁, hν1_3, hν1_val, hν1_dvd, hν1_u⟩ := build_branch 5 (Or.inl rfl)
  obtain ⟨ν₂, hν2_3, hν2_val, hν2_dvd, hν2_u⟩ := build_branch 6 (Or.inr rfl)
  have ⟨hr133, hr150⟩ := odd_roots_mod128
  refine ⟨fun n => (oddBranch7_dvd_and_pos n).1, oddBranch7_dyadic_shift, ?_, ?_,
    ⟨ν₁, ⟨by simpa using hν1_3, hν1_val⟩,
      fun ν' h => hν1_u ν' (by simpa using h.1) (fun n hn => (h.2 n hn).2)⟩,
    ?_,
    ⟨ν₂, ⟨by simpa using hν2_3, hν2_val⟩,
      fun ν' h => hν2_u ν' (by simpa using h.1) (fun n hn => (h.2 n hn).2)⟩,
    ?_⟩
  · intro n hn
    rw [hval_base n, padicValNat.eq_zero_of_not_dvd]
    have hm := oddBranch7_mod4 n
    rcases hn with h | h | h | h <;> rw [h] at hm <;> simp only at hm <;> omega
  · intro n hn
    rw [hval_base n]
    have hm := oddBranch7_mod4 n
    have h2 : oddBranch7Quot n % 4 = 2 := by rcases hn with h | h <;> rw [h] at hm <;> exact hm
    obtain ⟨u, hu, huo⟩ : ∃ u, oddBranch7Quot n = 2 ^ 1 * u ∧ Odd u :=
      ⟨oddBranch7Quot n / 2, by omega, Nat.odd_iff.mpr (by omega)⟩
    rw [hu, padicValNat_two_mul_odd 1 u huo]
  · intro ν' h3 hv
    have heq := hν1_u ν' (by simpa using h3) hv
    rw [heq]
    have hd : ((2 : ℤ_[2]) ^ 8) ∣ ((133 : ℤ_[2]) - ν₁) := by
      simpa using (hν1_dvd 5 133 (by omega)).mp (by
        rw [show 2 ^ (5 + 2) = 128 by norm_num]; exact Nat.dvd_of_mod_eq_zero hr133)
    rw [show ν₁ - (133 : ℤ_[2]) = -((133 : ℤ_[2]) - ν₁) by ring]; exact dvd_neg.mpr hd
  · intro ν' h3 hv
    have heq := hν2_u ν' (by simpa using h3) hv
    rw [heq]
    have hd : ((2 : ℤ_[2]) ^ 8) ∣ ((150 : ℤ_[2]) - ν₂) := by
      simpa using (hν2_dvd 5 150 (by omega)).mp (by
        rw [show 2 ^ (5 + 2) = 128 by norm_num]; exact Nat.dvd_of_mod_eq_zero hr150)
    rw [show ν₂ - (150 : ℤ_[2]) = -((150 : ℤ_[2]) - ν₂) by ring]; exact dvd_neg.mpr hd

/-- Complete even-index central-factorial representation, `A135920` dyadic periodicity, exact
valuation and odd-part congruences on `8n` and `8n + 4`, and unique isometric 2-adic Hensel root
classification of `8n + 2` (`mu_1 ≡ 92 (mod 128)`) and `8n + 6` (`mu_2 ≡ 75 (mod 128)`). -/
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
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH_val : ∀ t : ℕ,
      padicValNat 2 (a (12 * t + 10)) = 12 * t + 12 + padicValNat 2 (evenBranch10Quot t) := by
    intro t
    have ⟨hdvd, hpos⟩ := evenBranch10_dvd_and_pos t
    have hmul_eq : a (12 * t + 10) = 2 ^ (12 * t + 12) * evenBranch10Quot t :=
      (Nat.mul_div_cancel' hdvd).symm
    rw [hmul_eq, padicValNat.mul (by positivity) (Nat.ne_of_gt hpos), padicValNat.prime_pow]
  obtain ⟨μ₁, hμ1_v, hμ1_d, hμ1_u⟩ := existsUnique_padic_root_of_isometry
    (fun j => evenBranch10Quot (2 * j))
    (fun j => (evenBranch10_dvd_and_pos (2 * j)).2)
    (fun s j => by
      simpa [show 2 * (j + 2 ^ s) = 2 * j + 2 ^ (s + 1) by rw [pow_succ]; ring] using
        evenBranch10_dyadic_shift (s + 1) (2 * j) (by omega))
  obtain ⟨μ₂, hμ2_v, hμ2_d, hμ2_u⟩ := existsUnique_padic_root_of_isometry
    (fun j => evenBranch10Quot (2 * j + 1))
    (fun j => (evenBranch10_dvd_and_pos (2 * j + 1)).2)
    (fun s j => by
      simpa [show 2 * (j + 2 ^ s) + 1 = (2 * j + 1) + 2 ^ (s + 1) by rw [pow_succ]; ring] using
        evenBranch10_dyadic_shift (s + 1) (2 * j + 1) (by omega))
  have ⟨hr92, hr75⟩ := even_roots_mod128
  refine ⟨fun m hm => a_even_eq_centralFact hm,
    fun m hm => ⟨?_, fun s hs => centralFactRowSum_dyadic_period s m hs hm⟩,
    fun n hn => ⟨(even_branch_8n hn).2.1, (even_branch_8n hn).2.2⟩,
    fun n => (even_branch_8n4 n).2,
    fun t => ⟨(evenBranch10_dvd_and_pos t).1, fun s hs => evenBranch10_dyadic_shift s t hs⟩,
    fun n hn => by
      simpa [show 2 * (4 * n + 1) = 8 * n + 2 by omega] using
        even_branch_odd_ne2 (m := 4 * n + 1) ⟨2 * n, by omega⟩ (by omega),
    ⟨μ₁, fun j => ⟨(hμ1_v j).1, by
      rw [show 8 * (3 * j + 1) + 2 = 12 * (2 * j) + 10 by ring, hH_val (2 * j), (hμ1_v j).2]
      ring⟩,
      fun μ' h => hμ1_u μ' fun j => by
        have h1 := (h j).2
        rw [show 8 * (3 * j + 1) + 2 = 12 * (2 * j) + 10 by ring, hH_val (2 * j)] at h1; omega⟩,
    fun μ' h => by
      have heq : μ' = μ₁ := hμ1_u μ' fun j => by
        have h1 := h j
        rw [show 8 * (3 * j + 1) + 2 = 12 * (2 * j) + 10 by ring, hH_val (2 * j)] at h1; omega
      rw [heq]
      have h128 : 2 ^ 7 ∣ evenBranch10Quot (2 * 92) := by
        rw [show (2 : ℕ) ^ 7 = 128 by norm_num]; exact Nat.dvd_of_mod_eq_zero hr92
      have hd : ((2 : ℤ_[2]) ^ 7) ∣ ((92 : ℤ_[2]) - μ₁) := (hμ1_d 7 92).mp h128
      rw [show μ₁ - (92 : ℤ_[2]) = -((92 : ℤ_[2]) - μ₁) by ring]; exact dvd_neg.mpr hd,
    fun n hn => by
      simpa [show 2 * (4 * n + 3) = 8 * n + 6 by omega] using
        even_branch_odd_ne2 (m := 4 * n + 3) ⟨2 * n + 1, by omega⟩ (by omega),
    ⟨μ₂, fun j => ⟨(hμ2_v j).1, by
      rw [show 8 * (3 * j + 2) + 6 = 12 * (2 * j + 1) + 10 by ring,
        hH_val (2 * j + 1), (hμ2_v j).2]; ring⟩,
      fun μ' h => hμ2_u μ' fun j => by
        have h1 := (h j).2
        rw [show 8 * (3 * j + 2) + 6 = 12 * (2 * j + 1) + 10 by ring,
          hH_val (2 * j + 1)] at h1; omega⟩,
    fun μ₂' h => by
      have heq : μ₂' = μ₂ := hμ2_u μ₂' fun j => by
        have h1 := h j
        rw [show 8 * (3 * j + 2) + 6 = 12 * (2 * j + 1) + 10 by ring,
          hH_val (2 * j + 1)] at h1; omega
      rw [heq]
      have h128 : 2 ^ 7 ∣ evenBranch10Quot (2 * 75 + 1) := by
        rw [show (2 : ℕ) ^ 7 = 128 by norm_num]; exact Nat.dvd_of_mod_eq_zero hr75
      have hd : ((2 : ℤ_[2]) ^ 7) ∣ ((75 : ℤ_[2]) - μ₂) := (hμ2_d 7 75).mp h128
      rw [show μ₂ - (75 : ℤ_[2]) = -((75 : ℤ_[2]) - μ₂) by ring]; exact dvd_neg.mpr hd⟩
  · rw [Nat.ModEq, (centralFactRowSum_mod2 (by omega)).1, (centralFactRowSum_mod2 hm).1,
      Nat.add_mod_right]

/-- Sharp even/odd 2-adic valuation envelopes (asymptotic lower slopes `1` on even indices vs
`1 / 2` on odd indices) and unbounded valuation excess on each of the four exceptional classes
`n ≡ 0, 2, 6, 7 (mod 8)`. -/
theorem two_adic_parity_envelopes_and_unbounded_excess :
    (∀ m : ℕ, 1 ≤ m → 2 * m - 1 ≤ padicValNat 2 (a (2 * m))) ∧
    (∀ m : ℕ, m ≤ padicValNat 2 (a (2 * m + 1))) ∧
    (∀ K : ℕ,
      (∃ n : ℕ, 1 ≤ n ∧ 8 * n + K ≤ padicValNat 2 (a (8 * n))) ∧
      (∃ n : ℕ, 8 * n + 2 + K ≤ padicValNat 2 (a (8 * n + 2))) ∧
      (∃ n : ℕ, 8 * n + 6 + K ≤ padicValNat 2 (a (8 * n + 6))) ∧
      (∃ n : ℕ, n % 8 = 5 ∧ 4 * n + 3 + K ≤ padicValNat 2 (a (8 * n + 7))) ∧
      (∃ n : ℕ, n % 8 = 6 ∧ 4 * n + 3 + K ≤ padicValNat 2 (a (8 * n + 7)))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun m hm => ?_, fun m => ?_, fun K => ?_⟩
  · refine (padicValNat_dvd_iff_le (Nat.ne_of_gt (a_pos (by omega)))).mp ?_
    rw [a_even_eq_centralFact hm]; exact dvd_mul_right _ _
  · exact (padicValNat_dvd_iff_le (Nat.ne_of_gt (a_pos (by omega)))).mp (a_odd_div_eq_sum m).2
  · have hev0 : ∃ j : ℕ, 2 ^ K ∣ evenBranch10Quot (2 * j) := by
      let f : ℕ → ℤ := fun j => (evenBranch10Quot (2 * j) : ℤ)
      have hf : ∀ s j : ℕ, f (j + 2 ^ s) - f j ≡ (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)] :=
        fun s j => by
          simpa [f, show 2 * (j + 2 ^ s) = 2 * j + 2 ^ (s + 1) by rw [pow_succ]; ring] using
            evenBranch10_dyadic_shift (s + 1) (2 * j) (by omega)
      have hz : ((2 : ℤ) ^ K) ∣ (evenBranch10Quot (2 * henselSeq f K) : ℤ) :=
        (henselSeq_spec hf K).2.1
      exact ⟨henselSeq f K, by exact_mod_cast hz⟩
    have hev1 : ∃ j : ℕ, 2 ^ K ∣ evenBranch10Quot (2 * j + 1) := by
      let f : ℕ → ℤ := fun j => (evenBranch10Quot (2 * j + 1) : ℤ)
      have hf : ∀ s j : ℕ, f (j + 2 ^ s) - f j ≡ (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)] :=
        fun s j => by
          simpa [f, show 2 * (j + 2 ^ s) + 1 = (2 * j + 1) + 2 ^ (s + 1) by rw [pow_succ]; ring]
            using evenBranch10_dyadic_shift (s + 1) (2 * j + 1) (by omega)
      have hz : ((2 : ℤ) ^ K) ∣ (evenBranch10Quot (2 * henselSeq f K + 1) : ℤ) :=
        (henselSeq_spec hf K).2.1
      exact ⟨henselSeq f K, by exact_mod_cast hz⟩
    have hodd_r : ∀ r : ℕ, r = 5 ∨ r = 6 → ∃ q : ℕ, 2 ^ K ∣ oddBranch7Quot (8 * q + r) := by
      intro r hr
      let f : ℕ → ℤ := fun q => ((oddBranch7Quot (8 * q + r) / 4 : ℕ) : ℤ)
      have hmul : ∀ q : ℕ, oddBranch7Quot (8 * q + r) = 4 * (oddBranch7Quot (8 * q + r) / 4) := by
        intro q; have hm := oddBranch7_mod4 (8 * q + r)
        rcases hr with rfl | rfl <;> simp [show (8 * q + 5) % 8 = 5 by omega,
          show (8 * q + 6) % 8 = 6 by omega] at hm <;> omega
      have hf : ∀ s q : ℕ, f (q + 2 ^ s) - f q ≡ (2 : ℤ) ^ s [ZMOD (2 : ℤ) ^ (s + 1)] := by
        intro s q
        have hs := oddBranch7_dyadic_shift (s + 2) (8 * q + r) (by omega)
        rw [show 8 * q + r + 2 ^ (s + 2 + 1) = 8 * (q + 2 ^ s) + r by ring,
          hmul (q + 2 ^ s), hmul q] at hs
        rcases Int.modEq_iff_dvd.mp hs.symm with ⟨c, hc⟩
        refine (Int.modEq_iff_dvd.mpr ⟨c, ?_⟩).symm
        simp only [f] at hc ⊢
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          show (2 : ℤ) ^ (s + 2) = 4 * (2 : ℤ) ^ s by ring,
          show (2 : ℤ) ^ (s + 2 + 1) = 4 * (2 : ℤ) ^ (s + 1) by ring] at hc
        linarith
      refine ⟨henselSeq f K, ?_⟩
      rw [hmul]
      have hz : ((2 : ℤ) ^ K) ∣ ((oddBranch7Quot (8 * henselSeq f K + r) / 4 : ℕ) : ℤ) :=
        (henselSeq_spec hf K).2.1
      exact dvd_mul_of_dvd_right (by exact_mod_cast hz) 4
    rcases hev0 with ⟨j0, hj0⟩
    rcases hev1 with ⟨j1, hj1⟩
    rcases hodd_r 5 (Or.inl rfl) with ⟨q5, hq5⟩
    rcases hodd_r 6 (Or.inr rfl) with ⟨q6, hq6⟩
    have h2K : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
    refine ⟨⟨2 ^ K, h2K, ?_⟩, ⟨3 * j0 + 1, ?_⟩, ⟨3 * j1 + 2, ?_⟩,
      ⟨8 * q5 + 5, by omega, ?_⟩, ⟨8 * q6 + 6, by omega, ?_⟩⟩
    · rw [(even_branch_8n (n := 2 ^ K) h2K).2.1, padicValNat.prime_pow]; omega
    · refine (padicValNat_dvd_iff_le (Nat.ne_of_gt (a_pos (by omega)))).mp ?_
      have hd := (evenBranch10_dvd_and_pos (2 * j0)).1
      have hfull : 2 ^ (12 * (2 * j0) + 12 + K) ∣ a (12 * (2 * j0) + 10) := by
        rw [(Nat.mul_div_cancel' hd).symm, pow_add]; exact mul_dvd_mul_left _ hj0
      rw [show 8 * (3 * j0 + 1) + 2 = 12 * (2 * j0) + 10 by ring]
      exact dvd_trans (pow_dvd_pow 2 (by omega)) hfull
    · refine (padicValNat_dvd_iff_le (Nat.ne_of_gt (a_pos (by omega)))).mp ?_
      have hd := (evenBranch10_dvd_and_pos (2 * j1 + 1)).1
      have hfull : 2 ^ (12 * (2 * j1 + 1) + 12 + K) ∣ a (12 * (2 * j1 + 1) + 10) := by
        rw [(Nat.mul_div_cancel' hd).symm, pow_add]; exact mul_dvd_mul_left _ hj1
      rw [show 8 * (3 * j1 + 2) + 6 = 12 * (2 * j1 + 1) + 10 by ring]
      exact dvd_trans (pow_dvd_pow 2 (by omega)) hfull
    · refine (padicValNat_dvd_iff_le (Nat.ne_of_gt (a_pos (by omega)))).mp ?_
      have hd := (oddBranch7_dvd_and_pos (8 * q5 + 5)).1
      have hfull : 2 ^ (4 * (8 * q5 + 5) + 6 + K) ∣ a (8 * (8 * q5 + 5) + 7) := by
        rw [(Nat.mul_div_cancel' hd).symm, pow_add]; exact mul_dvd_mul_left _ hq5
      exact dvd_trans (pow_dvd_pow 2 (by omega)) hfull
    · refine (padicValNat_dvd_iff_le (Nat.ne_of_gt (a_pos (by omega)))).mp ?_
      have hd := (oddBranch7_dvd_and_pos (8 * q6 + 6)).1
      have hfull : 2 ^ (4 * (8 * q6 + 6) + 6 + K) ∣ a (8 * (8 * q6 + 6) + 7) := by
        rw [(Nat.mul_div_cancel' hd).symm, pow_add]; exact mul_dvd_mul_left _ hq6
      exact dvd_trans (pow_dvd_pow 2 (by omega)) hfull

/-- Peter Bala's stated modular congruences and sharpened `mod p^{4r+1}` base-3 Wieferich
prime-power supercongruences for OEIS A227463 across all odd primes `p >= 3` and `r >= 1`,
together with composite `mod (2n + 1)^2` and `mod n^4` (`gcd(n, 30) = 1`) supercongruences and the
odd-prime `p >= 3` congruence `a(p + 1) ≡ 2 (mod p)` (with `a(3) = 10` at `p = 2`). -/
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
  have ha3 : a 3 = 10 := by
    have hd := a_odd_decomp_mod_n4 (n := 3) ⟨1, rfl⟩
    have ht3 := oddBlockPart_three_odd 3 ⟨1, rfl⟩
    have hset : (Finset.Icc 7 3).filter (fun k => k % 2 = 1) = ∅ := by ext k; simp
    rw [hset] at hd; simp at hd ht3; omega
  exact ⟨fun n hn => a_even_mod_2n hn,
    fun n => ⟨a_odd_mod_sq n, (a_odd_mod_sq n).of_dvd (dvd_pow_self _ (by omega))⟩,
    fun n hn hcop => a_composite_mod_n4 hn hcop,
    ⟨ha3, fun p hp hp3 => a_prime_add_one_mod hp hp3⟩,
    fun p r hp hp7 hr => prime_pow_supercongruence_ge7 hp hp7 hr,
    fun r hr => prime_pow_supercongruence_five hr,
    fun r hr => prime_pow_supercongruence_three hr⟩

end OeisA227463

end
