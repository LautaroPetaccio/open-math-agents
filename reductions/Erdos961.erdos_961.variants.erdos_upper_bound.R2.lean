import FormalConjectures.ErdosProblems.«961»

-- Reduction Erdos961.erdos_961.variants.erdos_upper_bound.R2 of Erdős Problem 961 — Erdős's upper bound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The binomial-coefficient lemmas and the case analysis are adapted from the reduction R1 of this problem
-- (pull request #150710), whose lemmas follow the merged proof Erdos961.erdos_961.sylvester_schur
-- (proofs/Erdos961.erdos_961.sylvester_schur.lean, Apache-2.0).

/-!
# Erdős's bound `f(k) < 3k / log k` from primes in short intervals and a Chebyshev bound

Let `L = log k`, `K = k / L` and `n = ⌊2.99 K⌋`. Suppose `m ≥ k + 1` and every number in `[m, m + n)`
is `(k+1)`-smooth. Put `M = m + n - 1` and `C = M.choose n`. Every prime factor of `C` divides a
number of the block, so it is at most `k`; prime powers dividing `C` are at most `M`, and primes `p`
with `M < p²` divide `C` at most once. Also `m^n ≤ n^n C`.

* Case A, `m^{2/3} ≤ n - 1`: `H1` puts a prime in `(m, m + n - 1]`, which is not smooth.
* Otherwise `log (n - 1) < (2/3) log m`, so `n log m ≥ (3/2)(n log n - 2)`.
* Case B, `log m ≤ 1.98 L`: `C ≤ M^{π(√M)} · k#` and `k# ≤ 4^k` (Mathlib), so
  `log C ≤ 4 k^{0.99} L + k log 4 ≤ 1.397 k`, while `log C ≥ n log m - n log n ≥ n log n / 2 - 3 ≥ 1.475 k`.
* Case C, `log m > 1.98 L`: `C ≤ M^{π(k)}` (`choose_le_pow_pc`; the `√M` split is not used here) with `π(k) ≤ 1.45 K` (`H2`), so
  `(n - π(k)) log m ≤ n log n + π(k) log 2`, i.e. `1.53 · 1.98 k ≤ 2.99 k + 0.015 k`, false.

Inputs:
* `H1`: a prime in `(x, x + x^{2/3}]` for all large real `x` (Ingham 1937, Quart. J. Math. 8, gives any
  exponent `> 5/8`; also implied by Huxley's `7/12` and Baker–Harman–Pintz's `0.525`);
* `H2`: `π(k) ≤ 1.45 k / log k` for all large `k` (Chebyshev-type; Rosser–Schoenfeld give `1.25506`).
-/

namespace OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R2

open Filter Real Finset

/-- Primes in short intervals: for all large `x` there is a prime in `(x, x + x^{2/3}]`. -/
def H1 : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ ((2 : ℝ) / 3)

/-- A Chebyshev-type upper bound for the prime counting function. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, (Nat.primeCounting k : ℝ) ≤ 29 / 20 * k / Real.log k

lemma pc_le_succ (k : ℕ) : ((Finset.range (k + 1)).filter Nat.Prime).card ≤ k + 1 := by
  calc _ ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
    _ = k + 1 := Finset.card_range _

/-- A smooth block forces every prime factor of `(m + n - 1).choose n` to be at most `k`. -/
lemma prime_le_of_dvd_choose {k m n : ℕ} (hm : 1 ≤ m)
    (hs : ∀ i ∈ Set.Ico m (m + n), i ∈ Nat.smoothNumbers (k + 1))
    {p : ℕ} (hp : p.Prime) (hd : p ∣ (m + n - 1).choose n) : p ≤ k := by
  have hdesc : p ∣ (m + n - 1).descFactorial n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left hd _
  rw [Nat.descFactorial_eq_prod_range] at hdesc
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdesc
  rw [Finset.mem_range] at hi
  have hmem := hs (m + n - 1 - i) ⟨by omega, by omega⟩
  rw [Nat.mem_smoothNumbers] at hmem
  have := hmem.2 p ((Nat.mem_primeFactorsList hmem.1).2 ⟨hp, hpi⟩)
  omega

lemma pow_le_choose_mul {m n : ℕ} (hm : 1 ≤ m) :
    m ^ n ≤ n ^ n * (m + n - 1).choose n := by
  have h1 := Nat.pow_sub_le_descFactorial (m + n - 1) n
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have : m + n - 1 + 1 - n = m := by omega
  rw [this] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow n))

/-- `C ≤ M ^ π(k)` when every prime factor of `C = M.choose n` is at most `k`. -/
lemma choose_le_pow_pc {M n k : ℕ} (hM : 0 < M) (hnM : n ≤ M)
    (H : ∀ p, p.Prime → p ∣ M.choose n → p ≤ k) :
    M.choose n ≤ M ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  have hC : M.choose n ≠ 0 := (Nat.choose_pos hnM).ne'
  calc M.choose n = ∏ p ∈ (M.choose n).primeFactors, p ^ (M.choose n).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ ≤ ∏ _p ∈ (M.choose n).primeFactors, M :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hM
    _ = M ^ (M.choose n).primeFactors.card := Finset.prod_const _
    _ ≤ M ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
        apply Nat.pow_le_pow_right hM
        apply Finset.card_le_card
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpk := H p hpp (Nat.dvd_of_mem_primeFactors hp)
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpp⟩

/-- `C ≤ M ^ π(√M) · k#` when every prime factor of `C = M.choose n` is at most `k`. -/
lemma choose_le_split {M n k : ℕ} (hM : 0 < M) (hnM : n ≤ M)
    (H : ∀ p, p.Prime → p ∣ M.choose n → p ≤ k) :
    M.choose n ≤ M ^ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card * primorial k := by
  have hC : M.choose n ≠ 0 := (Nat.choose_pos hnM).ne'
  calc M.choose n = ∏ p ∈ (M.choose n).primeFactors, p ^ (M.choose n).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ = (∏ p ∈ (M.choose n).primeFactors.filter (fun p => p ≤ Nat.sqrt M),
          p ^ (M.choose n).factorization p) *
        (∏ p ∈ (M.choose n).primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt M),
          p ^ (M.choose n).factorization p) :=
        (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ M ^ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card * primorial k := by
        apply Nat.mul_le_mul
        · calc _ ≤ ∏ _p ∈ (M.choose n).primeFactors.filter (fun p => p ≤ Nat.sqrt M), M :=
                Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hM
            _ = M ^ ((M.choose n).primeFactors.filter (fun p => p ≤ Nat.sqrt M)).card :=
                Finset.prod_const _
            _ ≤ M ^ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card := by
                apply Nat.pow_le_pow_right hM
                apply Finset.card_le_card
                intro p hp
                simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
                exact ⟨by omega, Nat.prime_of_mem_primeFactors hp.1⟩
        · calc _ ≤ ∏ p ∈ (M.choose n).primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt M), p := by
                apply Finset.prod_le_prod'
                intro p hp
                simp only [Finset.mem_filter] at hp
                have hpp := Nat.prime_of_mem_primeFactors hp.1
                have hlt : M < p ^ 2 := Nat.sqrt_lt'.mp (by omega)
                have h1 := Nat.factorization_choose_le_one (k := n) hlt
                calc p ^ (M.choose n).factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hpp.pos h1
                  _ = p := pow_one p
            _ ≤ primorial k := by
                unfold primorial
                apply Finset.prod_le_prod_of_subset_of_one_le'
                · intro p hp
                  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
                  have hpp := Nat.prime_of_mem_primeFactors hp.1
                  have := H p hpp (Nat.dvd_of_mem_primeFactors hp.1)
                  exact ⟨by omega, hpp⟩
                · intro p hp _
                  simp only [Finset.mem_filter] at hp
                  exact hp.2.one_lt.le

/-- Chebyshev's bound `log (k#) ≤ k log 4 < 1.3863 k`, from Mathlib's `primorial_le_four_pow`. -/
lemma log_primorial_le (k : ℕ) : Real.log (primorial k) ≤ 13863 / 10000 * k := by
  have h4 : ((primorial k : ℕ) : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast primorial_le_four_pow k
  have hp0 : (0 : ℝ) < primorial k := by exact_mod_cast primorial_pos k
  have h := Real.log_le_log hp0 h4
  rw [Real.log_pow] at h
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma sq_le_aux {s E : ℝ} (_hs : 0 ≤ s) (hE : 0 ≤ E) (h : s ^ 2 ≤ 4 * E ^ 2) : s ≤ 2 * E := by
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The core: for `k` satisfying explicit numerical conditions, `n = ⌊2.99 k / log k⌋` works. -/
lemma prop_of_large {X : ℝ}
    (hX : ∀ x : ℝ, X ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ ((2 : ℝ) / 3))
    (k : ℕ) (hkX : X ≤ k) (hk1000 : 1000 ≤ (k : ℝ))
    (hπ : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) ≤ 29 / 20 * k / Real.log k)
    (ha : 100 * Real.log k ≤ k)
    (hb : 400 * (2 * Real.exp (99 / 100 * Real.log k) + 1) * Real.log k ≤ k)
    (hd : 100 * Real.log (Real.log k) ≤ Real.log k) (he : 100 ≤ Real.log k) :
    Erdos961.Erdos961Prop k ⌊299 / 100 * (k : ℝ) / Real.log k⌋₊ := by
  intro m hm
  by_contra hcon
  push Not at hcon
  set L := Real.log k with hL
  set n := ⌊299 / 100 * (k : ℝ) / L⌋₊ with hn
  have hL0 : 0 < L := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  set K := (k : ℝ) / L with hK
  have hKL : K * L = k := div_mul_cancel₀ _ hL0.ne'
  have hK100 : 100 ≤ K := by rw [hK, le_div_iff₀ hL0]; linarith
  have hKk : K ≤ k / 100 := by
    rw [hK]; exact div_le_div_of_nonneg_left hk0.le (by norm_num) he
  have hn1 : (n : ℝ) ≤ 299 / 100 * K := by
    have := Nat.floor_le (a := 299 / 100 * (k : ℝ) / L) (by positivity)
    rw [← hn] at this
    calc (n : ℝ) ≤ 299 / 100 * (k : ℝ) / L := this
      _ = 299 / 100 * K := by rw [hK]; ring
  have hn2 : 298 / 100 * K ≤ n := by
    have := Nat.sub_one_lt_floor (299 / 100 * (k : ℝ) / L)
    rw [← hn] at this
    have e : 299 / 100 * (k : ℝ) / L = 299 / 100 * K := by rw [hK]; ring
    rw [e] at this
    linarith
  have hnk : (n : ℝ) ≤ k := by linarith
  have hnk' : n ≤ k := by exact_mod_cast hnk
  have hn2' : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by omega
  have hmR : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
  have hn0 : (0 : ℝ) < n := by linarith
  have H := fun p (hp : Nat.Prime p) (hd : p ∣ (m + n - 1).choose n) =>
    prime_le_of_dvd_choose hm1 hcon hp hd
  set M := m + n - 1 with hM
  have hMpos : 0 < M := by omega
  have hnM : n ≤ M := by omega
  have hM2m : (M : ℝ) ≤ 2 * m := by
    have : M ≤ 2 * m := by omega
    exact_mod_cast this
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlogM : Real.log M ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) hm0.ne']
    exact Real.log_le_log (by linarith) hM2m
  set C := M.choose n with hC
  have hCpos : 0 < C := Nat.choose_pos hnM
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hCpos
  -- lower bound: n log m ≤ n log n + log C
  have hlow : (n : ℝ) * Real.log m ≤ n * Real.log n + Real.log C := by
    have h := pow_le_choose_mul (n := n) hm1
    have h' : ((m : ℝ)) ^ n ≤ (n : ℝ) ^ n * C := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rw [Real.log_mul (by positivity) hC0.ne', Real.log_pow, Real.log_pow] at this
    exact this
  by_cases hA : (m : ℝ) ^ ((2 : ℝ) / 3) ≤ n - 1
  · -- Case A: a prime in the block
    obtain ⟨p, hp, hp1, hp2⟩ := hX m (by linarith)
    have hpm : m < p := by exact_mod_cast hp1
    have hpM : p < m + n := by
      have : (p : ℝ) < m + n := by linarith
      exact_mod_cast this
    have hs := hcon p ⟨hpm.le, hpM⟩
    rw [Nat.mem_smoothNumbers] at hs
    have := hs.2 p ((Nat.mem_primeFactorsList hs.1).2 ⟨hp, dvd_refl p⟩)
    omega
  push Not at hA
  -- log (n - 1) < (2/3) log m
  have hlogn1 : Real.log ((n : ℝ) - 1) < 2 / 3 * Real.log m := by
    have := Real.log_lt_log (by linarith) hA
    rwa [Real.log_rpow hm0] at this
  have hdiff : (n : ℝ) * Real.log n - 2 ≤ n * Real.log ((n : ℝ) - 1) := by
    have hpos : 0 < (n : ℝ) / (n - 1) := by apply div_pos <;> linarith
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div hn0.ne' (by linarith)] at h1
    have hne : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) / (n - 1) - 1 = 1 / (n - 1) := by
      rw [div_sub_one hne]; congr 1; ring
    rw [h2] at h1
    have h3 : (n : ℝ) * (1 / (n - 1)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    have h4 := mul_le_mul_of_nonneg_left h1 hn0.le
    linarith
  have hmlow : 3 / 2 * ((n : ℝ) * Real.log n - 2) ≤ n * Real.log m := by
    have : (n : ℝ) * Real.log ((n : ℝ) - 1) ≤ n * (2 / 3 * Real.log m) :=
      mul_le_mul_of_nonneg_left hlogn1.le hn0.le
    linarith
  by_cases hB : Real.log m ≤ 198 / 100 * L
  · -- Case B
    set E := Real.exp (99 / 100 * L) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hU := choose_le_split hMpos hnM H
    have hU' : (C : ℝ) ≤ (M : ℝ) ^ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card *
        primorial k := by exact_mod_cast hU
    have hprim0 : (0 : ℝ) < primorial k := by exact_mod_cast primorial_pos k
    have hlogC : Real.log C ≤ ((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card * Real.log M +
        Real.log (primorial k) := by
      have := Real.log_le_log hC0 hU'
      rw [Real.log_mul (by positivity) hprim0.ne', Real.log_pow] at this
      exact this
    have hs : (Nat.sqrt M : ℝ) ≤ 2 * E := by
      have h1 : ((Nat.sqrt M : ℕ) : ℝ) ^ 2 ≤ M := by exact_mod_cast Nat.sqrt_le' M
      have h2 : (m : ℝ) ≤ E ^ 2 := by
        rw [hE, ← Real.exp_nat_mul]
        calc (m : ℝ) = Real.exp (Real.log m) := (Real.exp_log hm0).symm
          _ ≤ Real.exp (((2 : ℕ) : ℝ) * (99 / 100 * L)) := by
            apply Real.exp_le_exp.mpr; push_cast; linarith
      have h3 : (0 : ℝ) ≤ (Nat.sqrt M : ℝ) := by positivity
      exact sq_le_aux h3 hE0.le (by have := sq_nonneg E; linarith)
    have hpcs : (((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card : ℝ) ≤ 2 * E + 1 := by
      have : (((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card : ℝ) ≤ (Nat.sqrt M : ℝ) + 1 := by
        exact_mod_cast pc_le_succ _
      linarith
    have hlogM2 : Real.log M ≤ 2 * L := by
      have := Real.log_two_lt_d9
      linarith
    have hterm : (((Finset.range (Nat.sqrt M + 1)).filter Nat.Prime).card : ℝ) * Real.log M ≤
        (2 * E + 1) * (2 * L) :=
      mul_le_mul hpcs hlogM2 hlogM0 (by positivity)
    have hθ := log_primorial_le k
    have hlogC' : Real.log C ≤ 13963 / 10000 * k := by
      have : (2 * E + 1) * (2 * L) ≤ k / 200 := by linarith
      linarith
    -- n log n ≥ 2.9502 k
    have hlogn : L - Real.log L ≤ Real.log n := by
      have : Real.log K = L - Real.log L := by rw [hK, Real.log_div hk0.ne' hL0.ne']
      rw [← this]
      exact Real.log_le_log (by linarith) (by linarith)
    have hT : 29502 / 10000 * (k : ℝ) ≤ n * Real.log n := by
      have h1 : 99 / 100 * L ≤ Real.log n := by linarith
      have h2 : (298 / 100 * K) * (99 / 100 * L) ≤ n * Real.log n :=
        mul_le_mul hn2 h1 (by positivity) hn0.le
      linarith
    linarith
  · -- Case C
    push Not at hB
    have hU := choose_le_pow_pc hMpos hnM H
    have hU' : (C : ℝ) ≤ (M : ℝ) ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
      exact_mod_cast hU
    have hlogC : Real.log C ≤ ((Finset.range (k + 1)).filter Nat.Prime).card * Real.log M := by
      have := Real.log_le_log hC0 hU'
      rwa [Real.log_pow] at this
    have hpcK : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) ≤ 145 / 100 * K := by
      have : 29 / 20 * (k : ℝ) / L = 145 / 100 * K := by rw [hK]; ring
      linarith
    have hpc0 : (0 : ℝ) ≤ ((Finset.range (k + 1)).filter Nat.Prime).card := by positivity
    have hlogm0 : 0 < Real.log m := by linarith
    have h1 : (n : ℝ) * Real.log m ≤ n * Real.log n +
        ((Finset.range (k + 1)).filter Nat.Prime).card * (Real.log 2 + Real.log m) := by
      have : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) * Real.log M ≤
          ((Finset.range (k + 1)).filter Nat.Prime).card * (Real.log 2 + Real.log m) :=
        mul_le_mul_of_nonneg_left hlogM hpc0
      linarith
    have hlognk : Real.log n ≤ L := Real.log_le_log hn0 hnk
    have h2 : (n : ℝ) * Real.log n ≤ 299 / 100 * k := by
      have : (n : ℝ) * Real.log n ≤ (299 / 100 * K) * L :=
        mul_le_mul hn1 hlognk (Real.log_nonneg (by linarith)) (by positivity)
      linarith
    have h3a : 153 / 100 * K ≤ (n : ℝ) - ((Finset.range (k + 1)).filter Nat.Prime).card := by
      linarith
    have h3b : (0 : ℝ) ≤ 198 / 100 * L := by positivity
    have h3c : (0 : ℝ) ≤ (n : ℝ) - ((Finset.range (k + 1)).filter Nat.Prime).card := by linarith
    have h3 := mul_le_mul h3a hB.le h3b h3c
    have h4 : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) * Real.log 2 ≤ 145 / 100 * K * 1 := by
      apply mul_le_mul hpcK (by have := Real.log_two_lt_d9; linarith)
        (Real.log_nonneg (by norm_num)) (by positivity)
    linarith

lemma ev_exp (a c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, a * L ≤ Real.exp (c * L) := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)
  filter_upwards [h.eventually_ge_atTop (|a| / c + 1), eventually_gt_atTop 0] with L hL hL0
  simp only [Function.comp, pow_one, id] at hL
  have hcL : 0 < c * L := mul_pos hc hL0
  rw [le_div_iff₀ hcL] at hL
  have e : (|a| / c + 1) * (c * L) = |a| * L + c * L := by field_simp
  have : a * L ≤ |a| * L := mul_le_mul_of_nonneg_right (le_abs_self a) hL0.le
  linarith

/-- The numerical conditions of `prop_of_large`, stated in `L = log k` with `k = exp L`. -/
lemma ev_conds : ∀ᶠ L : ℝ in atTop,
    100 * L ≤ Real.exp L ∧
    400 * (2 * Real.exp (99 / 100 * L) + 1) * L ≤ Real.exp L ∧
    100 * Real.log L ≤ L ∧ 100 ≤ L := by
  filter_upwards [ev_exp 100 1 one_pos, ev_exp 1600 (1 / 100) (by norm_num),
    ev_exp 1 (1 / 100) (by norm_num), eventually_ge_atTop 100] with L ha hb hd he
  have hexp : ∀ u v : ℝ, Real.exp u * Real.exp v = Real.exp (u + v) := fun u v =>
    (Real.exp_add u v).symm
  refine ⟨by simpa using ha, ?_, ?_, he⟩
  · have e1 : Real.exp (99 / 100 * L) * Real.exp (1 / 100 * L) = Real.exp L := by
      rw [hexp]; ring_nf
    have e2 : Real.exp (1 / 100 * L) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    have e3 : 1 ≤ Real.exp (99 / 100 * L) := Real.one_le_exp (by linarith)
    have h1 : Real.exp (99 / 100 * L) * (1600 * L) ≤
        Real.exp (99 / 100 * L) * Real.exp (1 / 100 * L) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    nlinarith
  · have hL0 : 0 < L := by linarith
    have := Real.log_le_log hL0 (by simpa using hd)
    rw [Real.log_exp] at this
    linarith

theorem main : H1 → H2 → type_of% @Erdos961.erdos_961.variants.erdos_upper_bound := by
  intro h1 h2
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h1
  have hL := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually ev_conds
  have hk := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max X 1000))
  filter_upwards [hL, hk, h2] with k hc hkX hπk
  simp only [Function.comp] at hc
  obtain ⟨ha, hb, hd, he⟩ := hc
  have hkX' : X ≤ k := le_trans (le_max_left _ _) hkX
  have hk1000 : (1000 : ℝ) ≤ k := le_trans (le_max_right _ _) hkX
  have hk0 : (0 : ℝ) < k := by linarith
  rw [Real.exp_log hk0] at ha hb
  have hπ : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) ≤ 29 / 20 * k / Real.log k := by
    rw [← Nat.primesBelow_eq_filter_range, ← Nat.primesLE, Nat.primesLE_card_eq_primeCounting]
    exact hπk
  have hprop := prop_of_large hX k hkX' hk1000 hπ ha hb hd he
  have hkpos : 0 < k := by exact_mod_cast hk0
  have hf : Erdos961.f k ≤ ⌊299 / 100 * (k : ℝ) / Real.log k⌋₊ := by
    unfold Erdos961.f
    rw [dif_pos hkpos]
    classical
    exact Nat.find_min' _ hprop
  have hL0 : 0 < Real.log k := by linarith
  calc (Erdos961.f k : ℝ) ≤ (⌊299 / 100 * (k : ℝ) / Real.log k⌋₊ : ℝ) := by exact_mod_cast hf
    _ ≤ 299 / 100 * (k : ℝ) / Real.log k := Nat.floor_le (by positivity)
    _ < 3 * k / Real.log k := by
        apply div_lt_div_of_pos_right _ hL0
        linarith

end OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R2
