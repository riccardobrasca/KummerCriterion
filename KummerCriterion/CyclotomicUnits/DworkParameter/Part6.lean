module

public import KummerCriterion.CyclotomicUnits.DworkParameter.Part5
import KummerCriterion.Reflection.ResidueSymbol.DworkFactorization.FiniteLogBounds
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar

@[expose] public section

noncomputable section

open scoped NumberField
open PowerSeries

namespace KummerCriterion
namespace CyclotomicUnits
namespace PadicLogSetup
namespace DworkParameter

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

noncomputable def samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum
    (N d : ℕ) (x : ValuedIntegerRing p K) (hx : x ∈ lambdaIdeal p K) :
    ValuedIntegerRing p K ⧸ (lambdaIdeal p K) ^ (N + 1) :=
  ∑ a ∈ (Finset.Icc 1 d).attach,
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousTerm (p := p) (K := K) N a.val d x hx

theorem samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum_eq_eval_sum
    (N d : ℕ) {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K) :
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum (p := p) (K := K) N d x hx =
      ∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator
            (p := p) (K := K) N a.val d x)
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            have had : a.val ≤ d := (Finset.mem_Icc.mp a.property).2
            have hden : a.val.factorization p * (p - 1) ≤ d :=
              samePrimeFiniteArtinHasse_den_exponent_le (p := p)
                (Nat.ne_zero_of_lt ha1) had
            simpa [samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator] using
              (Ideal.pow_le_pow_right hden
                (samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator_mem_lambdaIdeal_pow
                  (p := p) (K := K) N a.val d hx))) := by
  classical
  unfold samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum
  refine Finset.sum_congr rfl ?_
  intro a _ha
  have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
  have had : a.val ≤ d := (Finset.mem_Icc.mp a.property).2
  have han : a.val ≠ 0 := Nat.ne_zero_of_lt ha1
  have hden : a.val.factorization p * (p - 1) ≤ d :=
    samePrimeFiniteArtinHasse_den_exponent_le (p := p) han had
  have hcoeff :
      ((samePrimeFiniteArtinHasseExpCoordPoly (p := p) (K := K) N x) ^ a.val).coeff d ∈
        (lambdaIdeal p K) ^ d :=
    samePrimeFiniteArtinHasseExpCoordPoly_pow_coeff_mem_lambdaIdeal_pow
      (p := p) (K := K) N hx a.val d
  have hsign :
      (((-1 : ValuedIntegerRing p K) ^ (a.val + 1)) *
          ((samePrimeFiniteArtinHasseExpCoordPoly (p := p) (K := K) N x) ^ a.val).coeff d) ∈
        (lambdaIdeal p K) ^ d :=
    samePrimeFiniteArtinHasseExpCoord_signed_pow_coeff_mem_lambdaIdeal_pow
      (p := p) (K := K) N a.val d hx
  have hnum0 :
      samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator
          (p := p) (K := K) N a.val d x ∈
        (lambdaIdeal p K) ^ (a.val.factorization p * (p - 1) + 0) := by
    simpa [samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator] using
      (Ideal.pow_le_pow_right hden hsign)
  have hmk :
      Ideal.Quotient.mk ((lambdaIdeal p K) ^ (N + 1))
          ((-1 : ValuedIntegerRing p K) ^ (a.val + 1)) =
        ((-1 : ValuedIntegerRing p K ⧸ (lambdaIdeal p K) ^ (N + 1)) ^ (a.val + 1)) := by
    simp
  rw [samePrimeFiniteArtinHasseExpCoordLogHomogeneousTerm_eq_signed_eval
    (p := p) (K := K) N a.val d hx han had]
  rw [← hmk]
  rw [← samePrimeNatDivEvalAtDegree_mul_left (p := p) (K := K) han
    ((-1 : ValuedIntegerRing p K) ^ (a.val + 1)) hcoeff hsign hden]
  rw [samePrimeNatDivEvalAtDegree_eq_samePrimeNatDivEval (p := p) (K := K)
    han hsign hden hnum0]
  exact samePrimeNatDivEval_eq_of_eq (p := p) (K := K) han
    (by simp [samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator]) hnum0 _

theorem
  samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum_eq_zero_of_factorial_weighted_sum_mem
    (N d : ℕ) {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K)
    (hclear :
      (∑ n ∈ Finset.Icc 1 d,
        ((d.factorial / n : ℕ) : ValuedIntegerRing p K) *
          (((-1 : ValuedIntegerRing p K) ^ (n + 1)) *
            ((samePrimeFiniteArtinHasseExpCoordPoly (p := p) (K := K) N x) ^ n).coeff d)) ∈
        (lambdaIdeal p K) ^ (d.factorial.factorization p * (p - 1) + (N + 1))) :
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum
        (p := p) (K := K) N d x hx = 0 := by
  classical
  let z : ℕ → ValuedIntegerRing p K := fun n =>
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator
      (p := p) (K := K) N n d x
  have hz0 : ∀ n ∈ Finset.Icc 1 d,
      z n ∈ (lambdaIdeal p K) ^ (n.factorization p * (p - 1) + 0) := by
    intro n hnI
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hnd : n ≤ d := (Finset.mem_Icc.mp hnI).2
    have hden : n.factorization p * (p - 1) ≤ d :=
      samePrimeFiniteArtinHasse_den_exponent_le (p := p)
        (Nat.ne_zero_of_lt hn1) hnd
    simpa [z] using
      (Ideal.pow_le_pow_right hden
        (samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator_mem_lambdaIdeal_pow
          (p := p) (K := K) N n d hx))
  have htransport :=
    samePrimeNatDivEval_Icc_sum_eq_zero_of_factorial_weighted_sum_mem_lambdaIdeal_pow
      (p := p) (K := K) (N := N) (d := d) (s := 0) (t := N + 1) z hz0
      (by simpa [z, samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator] using hclear)
      le_rfl
  calc
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum
        (p := p) (K := K) N d x hx
        =
      ∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (z a.val) (hz0 a.val a.property) := by
        simpa [z] using
          samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum_eq_eval_sum
            (p := p) (K := K) N d hx
    _ = 0 := htransport

set_option linter.style.longLine false in
theorem samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum_eq_zero_of_not_pow
    (N d : ℕ) {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K)
    (hd : ¬ ∃ r : ℕ, d = p ^ r) :
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum
        (p := p) (K := K) N d x hx = 0 :=
  samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum_eq_zero_of_factorial_weighted_sum_mem
    (p := p) (K := K) N d hx
    (by
      simpa [samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator] using
        samePrimeFiniteArtinHasseLogHomogeneousNumerator_factorial_weighted_sum_mem_lambdaIdeal_pow_of_not_pow
          (p := p) (K := K) N d hx hd)

theorem samePrimeFiniteLogTermCore_finiteArtinHasseExpCoord_eq_homogeneous_support_sum
    (N n : ℕ) {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K) (hn : n ≠ 0) :
    samePrimeFiniteLogTermCore (p := p) (K := K) N n
        (samePrimeFiniteArtinHasseExpCoord (p := p) (K := K) N x)
        (samePrimeFiniteArtinHasseExpCoord_mem_lambdaIdeal (p := p) (K := K) N hx) =
      ∑ d ∈ ((samePrimeFiniteArtinHasseExpCoordPoly (p := p) (K := K) N x) ^ n).support,
        samePrimeFiniteArtinHasseExpCoordLogHomogeneousCore (p := p) (K := K) N n d x hx := by
  classical
  let P : Polynomial (ValuedIntegerRing p K) :=
    samePrimeFiniteArtinHasseExpCoordPoly (p := p) (K := K) N x
  let z : ValuedIntegerRing p K :=
    samePrimeFiniteArtinHasseExpCoord (p := p) (K := K) N x
  let s : ℕ := samePrimeFiniteLogTermOrder (p := p) n
  have hz : z ∈ lambdaIdeal p K := by
    simpa [z] using samePrimeFiniteArtinHasseExpCoord_mem_lambdaIdeal
      (p := p) (K := K) N hx
  have hpow_order : z ^ n ∈ (lambdaIdeal p K) ^ (n.factorization p * (p - 1) + s) := by
    simpa [z, s, factorization_mul_pred_add_samePrimeFiniteLogTermOrder
        (p := p) hn] using
      Ideal.pow_mem_pow hz n
  have hcoeff_order_of_mem :
      ∀ d ∈ (P ^ n).support,
        (P ^ n).coeff d ∈ (lambdaIdeal p K) ^ (n.factorization p * (p - 1) + s) := by
    intro d hd
    have hnd : n ≤ d := by
      simpa [P] using
        samePrimeFiniteArtinHasseExpCoordPoly_pow_le_of_mem_support
          (p := p) (K := K) N x hd
    have hcoeff : (P ^ n).coeff d ∈ (lambdaIdeal p K) ^ d := by
      simpa [P] using
        samePrimeFiniteArtinHasseExpCoordPoly_pow_coeff_mem_lambdaIdeal_pow
          (p := p) (K := K) N hx n d
    have hle : (lambdaIdeal p K) ^ d ≤
        (lambdaIdeal p K) ^ (n.factorization p * (p - 1) + s) := by
      rw [factorization_mul_pred_add_samePrimeFiniteLogTermOrder (p := p) hn]
      exact Ideal.pow_le_pow_right hnd
    exact hle hcoeff
  have hcoeff_order :
      ∀ d, (P ^ n).coeff d ∈ (lambdaIdeal p K) ^ (n.factorization p * (p - 1) + s) := by
    intro d
    by_cases hd : d ∈ (P ^ n).support
    · exact hcoeff_order_of_mem d hd
    · have hzero : (P ^ n).coeff d = 0 := by
        simpa [Polynomial.mem_support_iff] using hd
      rw [hzero]
      exact zero_mem _
  have heval :
      (P ^ n).eval 1 = ∑ d ∈ (P ^ n).support, (P ^ n).coeff d := by
    rw [Polynomial.eval_eq_sum]
    simp [Polynomial.sum]
  have hsum_eq : z ^ n = ∑ d ∈ (P ^ n).support, (P ^ n).coeff d := by
    calc
      z ^ n = ((samePrimeFiniteArtinHasseExpCoordPoly (p := p) (K := K) N x).eval 1) ^ n := by
        rw [samePrimeFiniteArtinHasseExpCoordPoly_eval_one]
      _ = (P ^ n).eval 1 := by
        simp [P, Polynomial.eval_pow]
      _ = ∑ d ∈ (P ^ n).support, (P ^ n).coeff d := heval
  have hsum_order :
      (∑ d ∈ (P ^ n).support, (P ^ n).coeff d) ∈
        (lambdaIdeal p K) ^ (n.factorization p * (p - 1) + s) := by
    rw [← hsum_eq]
    exact hpow_order
  calc
    samePrimeFiniteLogTermCore (p := p) (K := K) N n
        (samePrimeFiniteArtinHasseExpCoord (p := p) (K := K) N x)
        (samePrimeFiniteArtinHasseExpCoord_mem_lambdaIdeal (p := p) (K := K) N hx)
        =
      samePrimeNatDivEval (p := p) (K := K) N n s hn (z ^ n) hpow_order := by
        rw [samePrimeFiniteLogTermCore_eq_samePrimeNatDivEvalAtDegree
          (p := p) (K := K) hn hz]
        rw [samePrimeNatDivEvalAtDegree_eq_samePrimeNatDivEval
          (p := p) (K := K) hn (Ideal.pow_mem_pow hz n)
          (by
            have h := Nat.factorization_mul_pred_le_pred
              (ell := p) (n := n) (Fact.out : Nat.Prime p) hn
            omega)
          hpow_order]
    _ =
      samePrimeNatDivEval (p := p) (K := K) N n s hn
        (∑ d ∈ (P ^ n).support, (P ^ n).coeff d) hsum_order :=
        samePrimeNatDivEval_eq_of_eq (p := p) (K := K) hn
          hsum_eq hpow_order hsum_order
    _ =
      ∑ d ∈ (P ^ n).support,
        samePrimeNatDivEval (p := p) (K := K) N n s hn ((P ^ n).coeff d)
          (hcoeff_order d) := by
        rw [samePrimeNatDivEval_sum (p := p) (K := K) hn (P ^ n).support
          (fun d => (P ^ n).coeff d) hcoeff_order hsum_order]
    _ =
      ∑ d ∈ (P ^ n).support,
        samePrimeFiniteArtinHasseExpCoordLogHomogeneousCore (p := p) (K := K) N n d x hx := by
        refine Finset.sum_congr rfl ?_
        intro d hd
        have hnd : n ≤ d := by
          simpa [P] using
            samePrimeFiniteArtinHasseExpCoordPoly_pow_le_of_mem_support
              (p := p) (K := K) N x hd
        have hden : n.factorization p * (p - 1) ≤ d :=
          samePrimeFiniteArtinHasse_den_exponent_le (p := p) hn hnd
        have hcoeff : (P ^ n).coeff d ∈ (lambdaIdeal p K) ^ d := by
          simpa [P] using
            samePrimeFiniteArtinHasseExpCoordPoly_pow_coeff_mem_lambdaIdeal_pow
              (p := p) (K := K) N hx n d
        rw [samePrimeFiniteArtinHasseExpCoordLogHomogeneousCore, dite_eq_right hn, dite_eq_left hnd]
        exact (samePrimeNatDivEvalAtDegree_eq_samePrimeNatDivEval
          (p := p) (K := K) hn hcoeff hden (hcoeff_order d)).symm

theorem samePrimeFiniteLogTerm_finiteArtinHasseExpCoord_eq_homogeneous_support_sum
    (N n : ℕ) {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K) (hn : n ≠ 0) :
    samePrimeFiniteLogTerm (p := p) (K := K) N n
        (samePrimeFiniteArtinHasseExpCoord (p := p) (K := K) N x)
        (samePrimeFiniteArtinHasseExpCoord_mem_lambdaIdeal (p := p) (K := K) N hx) =
      ∑ d ∈ ((samePrimeFiniteArtinHasseExpCoordPoly (p := p) (K := K) N x) ^ n).support,
        samePrimeFiniteArtinHasseExpCoordLogHomogeneousTerm (p := p) (K := K) N n d x hx := by
  rw [samePrimeFiniteLogTerm,
    samePrimeFiniteLogTermCore_finiteArtinHasseExpCoord_eq_homogeneous_support_sum
      (p := p) (K := K) N n hx hn,
    Finset.mul_sum]
  simp [samePrimeFiniteArtinHasseExpCoordLogHomogeneousTerm]

/-- Forced lambda-adic order of the `r`-th Artin--Hasse logarithm term
`x^(p^r) / p^r` for `x` in the lambda ideal. -/
def samePrimeArtinHasseLogTermOrder (r : ℕ) : ℕ :=
  p ^ r - r * (p - 1)

private theorem nat_mul_le_pow_self_of_two_le {a r : ℕ} (ha : 2 ≤ a) :
    r * a ≤ a ^ r :=
  Nat.mul_comm a r ▸ Nat.mul_le_pow (by omega) r

theorem samePrimeArtinHasseLog_den_le (r : ℕ) :
    r * (p - 1) ≤ p ^ r := by
  have hp_two : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hmul := nat_mul_le_pow_self_of_two_le (a := p) (r := r) hp_two
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpred : p - 1 ≤ p := Nat.sub_le p 1
  exact (Nat.mul_le_mul_left r hpred).trans hmul

theorem samePrimeArtinHasseLog_den_add_order (r : ℕ) :
    r * (p - 1) + samePrimeArtinHasseLogTermOrder (p := p) r = p ^ r := by
  simp [samePrimeArtinHasseLogTermOrder,
    Nat.add_sub_cancel' (samePrimeArtinHasseLog_den_le (p := p) r)]

theorem le_samePrimeArtinHasseLogTermOrder (r : ℕ) :
    r ≤ samePrimeArtinHasseLogTermOrder (p := p) r := by
  have hp_two : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hmul := nat_mul_le_pow_self_of_two_le (a := p) (r := r) hp_two
  have hp_one : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  have hadd : r + r * (p - 1) ≤ p ^ r := by
    calc
      r + r * (p - 1) = r * (1 + (p - 1)) := by
        rw [Nat.mul_add, mul_one]
      _ = r * p := by
        rw [Nat.add_comm 1 (p - 1), Nat.sub_add_cancel hp_one]
      _ ≤ p ^ r := hmul
  exact Nat.le_sub_of_add_le hadd

/-- The numerator data representing `x^(p^r) / p^r` in the same-prime
lambda-adic quotient. -/
theorem samePrimeArtinHasseLogTermData_exists (r : ℕ)
    {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K) :
    ∃ y : ValuedIntegerRing p K,
      y ∈ (lambdaIdeal p K) ^ samePrimeArtinHasseLogTermOrder (p := p) r ∧
        (p : ValuedIntegerRing p K) ^ r * y = x ^ (p ^ r) := by
  have hxpow : x ^ (p ^ r) ∈
      (lambdaIdeal p K) ^
        (r * (p - 1) + samePrimeArtinHasseLogTermOrder (p := p) r) := by
    simpa [samePrimeArtinHasseLog_den_add_order (p := p) r] using
      Ideal.pow_mem_pow hx (p ^ r)
  exact exists_natCast_prime_pow_mul_eq_of_mem_lambdaIdeal_pow_mul_pred_add
    (p := p) (K := K) r (samePrimeArtinHasseLogTermOrder (p := p) r) hxpow

/-- Chosen numerator representing the same-prime Artin--Hasse logarithm term
`x^(p^r) / p^r`. -/
noncomputable def samePrimeArtinHasseLogTermNumerator (r : ℕ)
    (x : ValuedIntegerRing p K) (hx : x ∈ lambdaIdeal p K) :
    ValuedIntegerRing p K :=
  Classical.choose (samePrimeArtinHasseLogTermData_exists (p := p) (K := K) r hx)

theorem samePrimeArtinHasseLogTermNumerator_spec (r : ℕ)
    {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K) :
    samePrimeArtinHasseLogTermNumerator (p := p) (K := K) r x hx ∈
        (lambdaIdeal p K) ^ samePrimeArtinHasseLogTermOrder (p := p) r ∧
      (p : ValuedIntegerRing p K) ^ r *
          samePrimeArtinHasseLogTermNumerator (p := p) (K := K) r x hx =
        x ^ (p ^ r) :=
  Classical.choose_spec (samePrimeArtinHasseLogTermData_exists (p := p) (K := K) r hx)

/-- The `r`-th same-prime Artin--Hasse logarithm term in
`R / lambda^(N+1)`. -/
noncomputable def samePrimeFiniteArtinHasseLogTerm (N r : ℕ)
    (x : ValuedIntegerRing p K) (hx : x ∈ lambdaIdeal p K) :
    ValuedIntegerRing p K ⧸ (lambdaIdeal p K) ^ (N + 1) :=
  Ideal.Quotient.mk ((lambdaIdeal p K) ^ (N + 1))
    (samePrimeArtinHasseLogTermNumerator (p := p) (K := K) r x hx)

theorem samePrimeNatDivEval_prime_pow_zero_eq_finiteArtinHasseLogTerm
    (N r : ℕ) {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K)
    (hmem : x ^ (p ^ r) ∈
      (lambdaIdeal p K) ^ ((p ^ r).factorization p * (p - 1) + 0)) :
    samePrimeNatDivEval (p := p) (K := K) N (p ^ r) 0
        (pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero) (x ^ (p ^ r)) hmem =
      samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx := by
  let y : ValuedIntegerRing p K :=
    samePrimeArtinHasseLogTermNumerator (p := p) (K := K) r x hx
  have hfac : (p ^ r).factorization p = r :=
    Nat.factorization_pow_self (Fact.out : Nat.Prime p)
  have hy :
      (p : ValuedIntegerRing p K) ^ (p ^ r).factorization p * y =
        x ^ (p ^ r) := by
    rw [hfac]
    simpa [y] using
      (samePrimeArtinHasseLogTermNumerator_spec (p := p) (K := K) r hx).2
  rw [samePrimeFiniteArtinHasseLogTerm]
  rw [samePrimeNatDivEval_eq_of_spec (p := p) (K := K)
    (N := N) (n := p ^ r) (s := 0)
    (pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero) hmem hy]
  have hord : ordCompl[p] (p ^ r) = 1 :=
    Nat.ordCompl_self_pow (Fact.out : Nat.Prime p)
  have hinv :
      quotientNatCastInv (p := p) (K := K) N (ordCompl[p] (p ^ r))
          (samePrimeFiniteLog_ordCompl_coprime (p := p)
            (pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero)) = 1 := by
    refine quotientNatCastInv_eq_of_mul_right_eq_one
      (p := p) (K := K) (N := N) (m := ordCompl[p] (p ^ r))
      (samePrimeFiniteLog_ordCompl_coprime (p := p)
        (pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero)) ?_
    rw [hord]
    simp
  rw [hinv, mul_one]

/-- Multiplying the same-prime Artin--Hasse term by `p^r` recovers
`x^(p^r)` in the finite quotient. -/
theorem samePrimeFiniteArtinHasseLogTerm_natCast_prime_pow_mul_eq_mk
    (N r : ℕ) {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K) :
    Ideal.Quotient.mk ((lambdaIdeal p K) ^ (N + 1))
        ((p : ValuedIntegerRing p K) ^ r) *
      samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx =
    Ideal.Quotient.mk ((lambdaIdeal p K) ^ (N + 1)) (x ^ (p ^ r)) := by
  rw [samePrimeFiniteArtinHasseLogTerm, ← map_mul,
    (samePrimeArtinHasseLogTermNumerator_spec (p := p) (K := K) r hx).2]

theorem samePrimeFiniteArtinHasseLogTerm_eq_zero_of_succ_le
    {N r : ℕ} {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K)
    (horder : N + 1 ≤ samePrimeArtinHasseLogTermOrder (p := p) r) :
    samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx = 0 := by
  rw [samePrimeFiniteArtinHasseLogTerm]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_le_pow_right horder
      (samePrimeArtinHasseLogTermNumerator_spec (p := p) (K := K) r hx).1)

theorem samePrimeFiniteArtinHasseLogTerm_eq_zero_of_succ_le_index
    {N r : ℕ} {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K)
    (hr : N + 1 ≤ r) :
    samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx = 0 :=
  samePrimeFiniteArtinHasseLogTerm_eq_zero_of_succ_le (p := p) (K := K) hx
    (hr.trans (le_samePrimeArtinHasseLogTermOrder (p := p) r))

set_option linter.style.longLine false in
set_option linter.longDeclaration false in
theorem samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum_eq_logTerm_of_factorial_weighted_sub_pow_mem
    (N r : ℕ) {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K)
    (hclear :
      (∑ n ∈ Finset.Icc 1 (p ^ r),
        (((p ^ r).factorial / n : ℕ) : ValuedIntegerRing p K) *
          (samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator
              (p := p) (K := K) N n (p ^ r) x -
            if n = p ^ r then x ^ (p ^ r) else 0)) ∈
        (lambdaIdeal p K) ^ ((p ^ r).factorial.factorization p * (p - 1) + (N + 1))) :
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum
        (p := p) (K := K) N (p ^ r) x hx =
      samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx := by
  classical
  let d : ℕ := p ^ r
  let num : ℕ → ValuedIntegerRing p K := fun n =>
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator
      (p := p) (K := K) N n d x
  let target : ℕ → ValuedIntegerRing p K := fun n => if n = d then x ^ d else 0
  let z : ℕ → ValuedIntegerRing p K := fun n => num n - target n
  have hd_ne : d ≠ 0 := pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero
  have hxd : x ^ d ∈ (lambdaIdeal p K) ^ d := Ideal.pow_mem_pow hx d
  have hz0 : ∀ n ∈ Finset.Icc 1 d,
      z n ∈ (lambdaIdeal p K) ^ (n.factorization p * (p - 1) + 0) := by
    intro n hnI
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hnd : n ≤ d := (Finset.mem_Icc.mp hnI).2
    have hden : n.factorization p * (p - 1) ≤ d :=
      samePrimeFiniteArtinHasse_den_exponent_le (p := p)
        (Nat.ne_zero_of_lt hn1) hnd
    have hnum_d : num n ∈ (lambdaIdeal p K) ^ d := by
      simpa [num] using
        samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator_mem_lambdaIdeal_pow
          (p := p) (K := K) N n d hx
    have htarget_d : target n ∈ (lambdaIdeal p K) ^ d := by
      by_cases hn : n = d
      · simp [target, hn, hxd]
      · simp [target, hn]
    have hz_d : z n ∈ (lambdaIdeal p K) ^ d := by
      simpa [z, sub_eq_add_neg] using
        ((lambdaIdeal p K) ^ d).add_mem hnum_d
          (((lambdaIdeal p K) ^ d).neg_mem htarget_d)
    simpa using Ideal.pow_le_pow_right hden hz_d
  have htransport :
      (∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (z a.val) (hz0 a.val a.property)) = 0 :=
    samePrimeNatDivEval_Icc_sum_eq_zero_of_factorial_weighted_sum_mem_lambdaIdeal_pow
      (p := p) (K := K) (N := N) (d := d) (s := 0) (t := N + 1) z hz0
      (by simpa [d, z, num, target] using hclear) le_rfl
  have hnum0 : ∀ a : {n // n ∈ Finset.Icc 1 d},
      num a.val ∈ (lambdaIdeal p K) ^ (a.val.factorization p * (p - 1) + 0) := by
    intro a
    have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
    have had : a.val ≤ d := (Finset.mem_Icc.mp a.property).2
    have hden : a.val.factorization p * (p - 1) ≤ d :=
      samePrimeFiniteArtinHasse_den_exponent_le (p := p)
        (Nat.ne_zero_of_lt ha1) had
    simpa [num] using
      Ideal.pow_le_pow_right hden
        (samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator_mem_lambdaIdeal_pow
          (p := p) (K := K) N a.val d hx)
  have htarget0 : ∀ a : {n // n ∈ Finset.Icc 1 d},
      target a.val ∈ (lambdaIdeal p K) ^ (a.val.factorization p * (p - 1) + 0) := by
    intro a
    by_cases ha : a.val = d
    · have hden : a.val.factorization p * (p - 1) ≤ d := by
        simpa [ha] using
          samePrimeFiniteArtinHasse_den_exponent_le (p := p) hd_ne le_rfl
      simpa [target, ha] using Ideal.pow_le_pow_right hden hxd
    · simp [target, ha]
  have heval_sub :
      (∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (z a.val) (hz0 a.val a.property))
        =
      (∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (num a.val) (hnum0 a)) -
      (∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (target a.val) (htarget0 a)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _ha
    have han : a.val ≠ 0 := by
      have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
      exact Nat.ne_zero_of_lt ha1
    have hneg : -target a.val ∈
        (lambdaIdeal p K) ^ (a.val.factorization p * (p - 1) + 0) :=
      ((lambdaIdeal p K) ^ (a.val.factorization p * (p - 1) + 0)).neg_mem (htarget0 a)
    have hz_add : z a.val = num a.val + -target a.val := by
      simp [z, sub_eq_add_neg]
    have hz_add_mem :
        num a.val + -target a.val ∈
          (lambdaIdeal p K) ^ (a.val.factorization p * (p - 1) + 0) := by
      simpa [← hz_add] using hz0 a.val a.property
    have hadd :
        samePrimeNatDivEval (p := p) (K := K) N a.val 0 han
            (num a.val + -target a.val) hz_add_mem =
          samePrimeNatDivEval (p := p) (K := K) N a.val 0 han
              (num a.val) (hnum0 a) +
            samePrimeNatDivEval (p := p) (K := K) N a.val 0 han
              (-target a.val) hneg :=
      samePrimeNatDivEval_add (p := p) (K := K) (N := N)
        (n := a.val) (s := 0) han (hnum0 a) hneg hz_add_mem
    calc
      samePrimeNatDivEval (p := p) (K := K) N a.val 0 han (z a.val) (hz0 a.val a.property)
          =
        samePrimeNatDivEval (p := p) (K := K) N a.val 0 han
          (num a.val + -target a.val) hz_add_mem :=
          samePrimeNatDivEval_eq_of_eq (p := p) (K := K) han hz_add
            (hz0 a.val a.property) hz_add_mem
      _ =
        samePrimeNatDivEval (p := p) (K := K) N a.val 0 han
            (num a.val) (hnum0 a) +
          samePrimeNatDivEval (p := p) (K := K) N a.val 0 han
            (-target a.val) hneg := hadd
      _ =
        samePrimeNatDivEval (p := p) (K := K) N a.val 0 han
            (num a.val) (hnum0 a) -
          samePrimeNatDivEval (p := p) (K := K) N a.val 0 han
            (target a.val) (htarget0 a) := by
          rw [samePrimeNatDivEval_neg (p := p) (K := K) han (htarget0 a) hneg]
          ring
  have htarget_sum :
      (∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (target a.val) (htarget0 a)) =
        samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx := by
    let a0 : {n // n ∈ Finset.Icc 1 d} := ⟨d, Finset.mem_Icc.mpr ⟨by
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd_ne
      exact Nat.succ_le_of_lt hdpos, le_rfl⟩⟩
    let targetEval : {n // n ∈ Finset.Icc 1 d} →
        ValuedIntegerRing p K ⧸ (lambdaIdeal p K) ^ (N + 1) := fun a =>
      samePrimeNatDivEval (p := p) (K := K) N a.val 0
        (by
          have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
          exact Nat.ne_zero_of_lt ha1)
        (target a.val) (htarget0 a)
    change (∑ a ∈ (Finset.Icc 1 d).attach, targetEval a) =
      samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx
    calc
      (∑ a ∈ (Finset.Icc 1 d).attach, targetEval a) = targetEval a0 := by
        refine Finset.sum_eq_single (s := (Finset.Icc 1 d).attach)
          (a := a0) (f := targetEval) ?zero ?not_mem
        · intro a _ha hne
          dsimp [targetEval]
          have han : a.val ≠ 0 := by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1
          have ha_ne : a.val ≠ d := fun ha =>
            hne (Subtype.ext ha)
          have htarget_zero : target a.val = 0 := by
            simp [target, ha_ne]
          have hzero :
              (0 : ValuedIntegerRing p K) ∈
                (lambdaIdeal p K) ^ (a.val.factorization p * (p - 1) + 0) :=
            zero_mem _
          calc
            samePrimeNatDivEval (p := p) (K := K) N a.val 0
                (by
                  have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
                  exact Nat.ne_zero_of_lt ha1)
                (target a.val) (htarget0 a)
                =
              samePrimeNatDivEval (p := p) (K := K) N a.val 0 han 0 hzero :=
                samePrimeNatDivEval_eq_of_eq (p := p) (K := K) han
                  htarget_zero (htarget0 a) hzero
            _ = 0 :=
                samePrimeNatDivEval_zero (p := p) (K := K)
                  (N := N) (n := a.val) (s := 0) han hzero
        · intro ha0
          simp [a0] at ha0
      _ = samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx := by
        dsimp [targetEval]
        have hden : d.factorization p * (p - 1) ≤ d :=
          samePrimeFiniteArtinHasse_den_exponent_le (p := p) hd_ne le_rfl
        have htarget0_d :
            x ^ d ∈ (lambdaIdeal p K) ^ (d.factorization p * (p - 1) + 0) :=
          Ideal.pow_le_pow_right hden hxd
        calc
          samePrimeNatDivEval (p := p) (K := K) N a0.val 0
              (by
                have ha1 : 1 ≤ a0.val := (Finset.mem_Icc.mp a0.property).1
                exact Nat.ne_zero_of_lt ha1)
              (target a0.val) (htarget0 a0)
              =
            samePrimeNatDivEval (p := p) (K := K) N d 0 hd_ne (x ^ d) htarget0_d :=
              samePrimeNatDivEval_eq_of_eq (p := p) (K := K) hd_ne
                (by simp [a0, target]) (htarget0 a0) htarget0_d
          _ =
            samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx := by
              simpa [d] using
                samePrimeNatDivEval_prime_pow_zero_eq_finiteArtinHasseLogTerm
                  (p := p) (K := K) N r hx (by simpa [d] using htarget0_d)
  have hdegree :
      samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum
          (p := p) (K := K) N d x hx =
      (∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (num a.val) (hnum0 a)) := by
    simpa [num] using
      samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum_eq_eval_sum
        (p := p) (K := K) N d hx
  rw [← sub_eq_zero]
  calc
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum
          (p := p) (K := K) N d x hx -
        samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx
        =
      (∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (num a.val) (hnum0 a)) -
      (∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (target a.val) (htarget0 a)) := by
        rw [hdegree, htarget_sum]
    _ =
      ∑ a ∈ (Finset.Icc 1 d).attach,
        samePrimeNatDivEval (p := p) (K := K) N a.val 0
          (by
            have ha1 : 1 ≤ a.val := (Finset.mem_Icc.mp a.property).1
            exact Nat.ne_zero_of_lt ha1)
          (z a.val) (hz0 a.val a.property) := by
        rw [heval_sub]
    _ = 0 := htransport

set_option linter.style.longLine false in
theorem samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum_eq_logTerm
    (N r : ℕ) {x : ValuedIntegerRing p K} (hx : x ∈ lambdaIdeal p K) :
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum
        (p := p) (K := K) N (p ^ r) x hx =
      samePrimeFiniteArtinHasseLogTerm (p := p) (K := K) N r x hx := by
  apply
    samePrimeFiniteArtinHasseExpCoordLogHomogeneousDegreeSum_eq_logTerm_of_factorial_weighted_sub_pow_mem
      (p := p) (K := K) N r hx
  simpa [samePrimeFiniteArtinHasseExpCoordLogHomogeneousNumerator] using
    samePrimeFiniteArtinHasseLogHomogeneousNumerator_factorial_weighted_sub_pow_mem_lambdaIdeal_pow
      (p := p) (K := K) N r hx

end DworkParameter
end PadicLogSetup
end CyclotomicUnits
end KummerCriterion

end
