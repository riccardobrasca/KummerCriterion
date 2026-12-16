module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicIntegers
import KummerCriterion.KummerCongruence.VonStaudtClausen
import TauCeti.Algebra.BigOperators.ModEq
import TauCeti.NumberTheory.DirichletCharacter.Voronoi.Progression
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.CategoryTheory.Category.Init

/-!
# Kummer congruences — Voronoi's congruence (Cohen Prop 9.5.20)

Voronoi's elementary congruence for generalized Bernoulli numbers:

 `(a^k − 1) · B_k ≡ k · a^{k−1} · ∑_{j=0}^{p−1} j^{k−1} · ⌊ja/p⌋ (mod p)`

for `a` coprime to `p`, `k ≥ 2` even with `(p−1) ∤ k` and `p ∤ (k+1)`.

This module exposes the main theorem `voronoi_congruence_mod_p`, built
from three helpers: the polynomial linear approximation, the
multiplicative permutation of residues, and the per-term binomial mod `p²`
bound. See the umbrella `KummerCriterion.KummerCongruence` for how this
combines with Step 2 to prove (Kummer's congruence).
-/

@[expose] public section

noncomputable section

namespace KummerCriterion

/-- **Voronoi polynomial identity** (helper): in any commutative ring `R`,
for `k ≥ 1` and any `x y: R`,
 `(x - p·y)^k = x^k - k · x^{k-1} · p · y + p² · z`
for some `z : R`. -/
lemma voronoi_sub_pow_linear_approx {R : Type*} [CommRing R]
    (p : R) {k : ℕ} (_hk : 1 ≤ k) (x y : R) :
    ∃ z : R,
      (x - p * y) ^ k = x ^ k - (k : R) * x ^ (k - 1) * p * y + p ^ 2 * z := by
  obtain ⟨z, hz⟩ := sq_dvd_add_pow_sub_sub (-(p * y)) x k
  refine ⟨y ^ 2 * z, ?_⟩
  linear_combination hz

/-- **Voronoi permutation** (helper): if `a` is coprime to `p` (odd prime),
then multiplication by `a` permutes residues mod `p`. Hence for any function
`f: ℕ → R` (where `R` is an additive commutative monoid),
 `∑_{j < p} f((j * a) % p) = ∑_{j < p} f(j)`. -/
lemma voronoi_permutation
    {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha_coprime : ¬ (p : ℕ) ∣ a)
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ j ∈ Finset.range p, f ((j * a) % p) = ∑ j ∈ Finset.range p, f j := by
  have hp : Nat.Prime p := hp.out
  have ha_coprime_p : Nat.Coprime a p :=
    Nat.Coprime.symm ((hp.coprime_iff_not_dvd).mpr ha_coprime)
  simpa [Nat.mul_comm] using ha_coprime_p.sum_range_mul_mod f

/-- **Voronoi sum identity mod p²** (helper): in `ℤ_[p]`, for `k ≥ 1`,
`a` coprime to `p`,
 `(a^k - 1) · ∑_{j<p} j^k - k · a^{k-1} · p · ∑_{j<p} j^{k-1} · ⌊ja/p⌋ ∈ p²·ℤ_p`.
This is the summed binomial approximation after permuting residues. -/
lemma voronoi_sum_mod_p_sq
    {p : ℕ} [hp : Fact p.Prime]
    {a : ℕ} (ha_coprime : ¬ (p : ℕ) ∣ a)
    {k : ℕ} (hk_pos : 0 < k) :
    ∃ W : ℤ_[p],
      (((a : ℤ_[p]) ^ k - 1) * ((∑ j ∈ Finset.range p, j ^ k : ℕ) : ℤ_[p]) -
          (k : ℤ_[p]) * ((a : ℤ_[p]) ^ (k - 1)) * (p : ℤ_[p]) *
            ((∑ j ∈ Finset.range p, j ^ (k - 1) * (j * a / p) : ℕ) : ℤ_[p])) =
        (p : ℤ_[p]) ^ 2 * W := by
  have hp_prime : Nat.Prime p := hp.out
  have hcop : Nat.Coprime a p :=
    Nat.Coprime.symm ((hp_prime.coprime_iff_not_dvd).mpr ha_coprime)
  have hχa : (1 : DirichletCharacter ℤ_[p] p) a = 1 :=
    MulChar.one_apply (by rw [ZMod.isUnit_iff_coprime]; exact hcop)
  have hsum1 :
      (∑ t ∈ Finset.range p,
        (1 : DirichletCharacter ℤ_[p] p) t * (t : ℤ_[p]) ^ k) =
      ((∑ j ∈ Finset.range p, j ^ k : ℕ) : ℤ_[p]) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    by_cases ht0 : t = 0
    · subst ht0; simp [MulChar.map_zero, zero_pow hk_pos.ne']
    · have hunit : IsUnit ((t : ℕ) : ZMod p) := by
        rw [ZMod.isUnit_iff_coprime]
        exact Nat.Coprime.symm ((hp_prime.coprime_iff_not_dvd).mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) ht))
      rw [MulChar.one_apply hunit, one_mul, Nat.cast_pow]
  have hsum2 :
      (∑ t ∈ Finset.range p,
        (1 : DirichletCharacter ℤ_[p] p) t * (t : ℤ_[p]) ^ (k - 1) * (a * t / p : ℕ)) =
      ((∑ j ∈ Finset.range p, j ^ (k - 1) * (j * a / p) : ℕ) : ℤ_[p]) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have hunit : IsUnit ((t : ℕ) : ZMod p) := by
        rw [ZMod.isUnit_iff_coprime]
        exact Nat.Coprime.symm ((hp_prime.coprime_iff_not_dvd).mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) ht))
      rw [MulChar.one_apply hunit, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.mul_comm a t]
  obtain ⟨W, hW⟩ :=
    (1 : DirichletCharacter ℤ_[p] p).sq_dvd_mul_sum_pow_sub_floor_sum
      (F := p) (c := a) dvd_rfl hcop (k - 1)
  have hk_cast : ((k - 1 : ℕ) : ℤ_[p]) + 1 = (k : ℤ_[p]) := by
    have h : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hk_pos)
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ℤ_[p])) h
  rw [show k - 1 + 1 = k from Nat.sub_add_cancel (Nat.succ_le_of_lt hk_pos),
    hχa, hsum1, hsum2, hk_cast] at hW
  refine ⟨W, ?_⟩
  simpa [mul_assoc] using hW

/-- **Voronoi's congruence** (Cohen Prop 9.5.20, specialized to `n = p`).

For `a, p` coprime, `k ≥ 2` even with `(p-1) ∤ k` and `p ∤ (k+1)`:
 `(a^k - 1) · B_k ≡ k · a^{k-1} · ∑_{j=0}^{p-1} j^{k-1} · ⌊ja/p⌋ (mod p)`
in `ℚ_[p]`, with the difference a multiple of `p`. -/
theorem voronoi_congruence_mod_p
    {p : ℕ} [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    {a : ℕ} (ha_coprime : ¬ (p : ℕ) ∣ a)
    {k : ℕ} (hk_two : 2 ≤ k) (hk_even : Even k) (_hk_coprime : ¬ (p - 1) ∣ k)
    (h_p_not_dvd_kPlus : ¬ (p : ℕ) ∣ (k + 1))
    (h_below_k : ∀ j, j ≤ k → ¬ (p : ℕ) ^ 3 ∣ (j + 1)) :
    ∃ z : ℤ_[p],
      ((a : ℚ_[p]) ^ k - 1) * ((bernoulli k : ℚ) : ℚ_[p]) -
          (k : ℚ_[p]) * ((a : ℚ_[p]) ^ (k - 1)) *
            ((∑ j ∈ Finset.range p, j ^ (k - 1) * (j * a / p) : ℕ) : ℚ_[p]) =
        (p : ℚ_[p]) * (z : ℚ_[p]) := by
  have hp : Nat.Prime p := hp.out
  have hp_gt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp_odd)
  have hk_pos : 0 < k := by omega
  have hpQ_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨W, hW⟩ := voronoi_sum_mod_p_sq ha_coprime hk_pos
  obtain ⟨W', hW'⟩ := sum_range_pow_sub_p_mul_bernoulli_weighted hp_odd hk_two hk_even
    (fun j hj hj_two hj_even =>
      p_mul_bernoulli_mem_padicInt_restricted hp_odd hj_two hj_even
        (fun j' hj' => h_below_k j' (Nat.le_trans hj' hj.le)))
  have hkp1_unit : IsUnit ((k + 1 : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact hp.coprime_iff_not_dvd.mpr h_p_not_dvd_kPlus
  set u : ℤ_[p] := (hkp1_unit.unit⁻¹ : (ℤ_[p])ˣ).val with hu_def
  have hu_mul : ((k + 1 : ℕ) : ℤ_[p]) * u = 1 := by
    change ((hkp1_unit.unit * hkp1_unit.unit⁻¹ : (ℤ_[p])ˣ).val : ℤ_[p]) = 1; simp
  have hu_mul_Qp : ((k + 1 : ℕ) : ℚ_[p]) * ((u : ℤ_[p]) : ℚ_[p]) = 1 := by
    simpa using congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hu_mul
  refine ⟨W - ((a : ℤ_[p]) ^ k - 1) * u * W', ?_⟩
  set S1 : ℚ_[p] := ∑ j ∈ Finset.range p, (j : ℚ_[p]) ^ k with hS1_def
  set S2 : ℚ_[p] :=
    ∑ j ∈ Finset.range p, (j : ℚ_[p]) ^ (k - 1) * ((j * a / p : ℕ) : ℚ_[p]) with hS2_def
  have hW_Q : ((a : ℚ_[p]) ^ k - 1) * S1 -
      (k : ℚ_[p]) * (a : ℚ_[p]) ^ (k - 1) * (p : ℚ_[p]) * S2 =
      (p : ℚ_[p]) ^ 2 * ((W : ℤ_[p]) : ℚ_[p]) := by
    have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hW
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_natCast, PadicInt.coe_one] at this
    rw [hS1_def, hS2_def]
    push_cast at this
    exact this
  have hkp1Q_ne : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_S1_sub : S1 - (p : ℚ_[p]) * ((bernoulli k : ℚ) : ℚ_[p]) =
      ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ 2 * ((W' : ℤ_[p]) : ℚ_[p]) := by
    have h_mul : ((k + 1 : ℕ) : ℚ_[p]) *
        (S1 - (p : ℚ_[p]) * ((bernoulli k : ℚ) : ℚ_[p])) =
        ((k + 1 : ℕ) : ℚ_[p]) *
        (((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ 2 * ((W' : ℤ_[p]) : ℚ_[p])) := by
      rw [hS1_def, hW']
      linear_combination -((p : ℚ_[p]) ^ 2 * ((W' : ℤ_[p]) : ℚ_[p])) * hu_mul_Qp
    exact mul_left_cancel₀ hkp1Q_ne h_mul
  have hS1_eq : S1 = (p : ℚ_[p]) * ((bernoulli k : ℚ) : ℚ_[p]) +
      ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ 2 * ((W' : ℤ_[p]) : ℚ_[p]) := by
    linear_combination h_S1_sub
  rw [hS1_eq] at hW_Q
  have hS2_cast : ((∑ j ∈ Finset.range p, j ^ (k - 1) * (j * a / p) : ℕ) : ℚ_[p]) = S2 := by
    rw [hS2_def]; push_cast; rfl
  have hX : ((a : ℚ_[p]) ^ k - 1) * ((bernoulli k : ℚ) : ℚ_[p]) -
      (k : ℚ_[p]) * (a : ℚ_[p]) ^ (k - 1) * S2 =
      (p : ℚ_[p]) * (((W : ℤ_[p]) : ℚ_[p]) -
        ((a : ℚ_[p]) ^ k - 1) * ((u : ℤ_[p]) : ℚ_[p]) * ((W' : ℤ_[p]) : ℚ_[p])) :=
    mul_left_cancel₀ hpQ_ne (by linear_combination hW_Q)
  rw [hS2_cast]; push_cast; linear_combination hX

end KummerCriterion
