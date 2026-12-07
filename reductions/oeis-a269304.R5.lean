import OMAStatements.S_oeis_a269304
import Mathlib.Tactic

-- Reduction oeis-a269304.R5 of A269304: a(n) = n + n/gpf(n) + 1, where gpf(n) is the greatest prime factor of n or 1 if n = 1.
-- Credit: @LautaroPetaccio
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a269304_R5
open OMA.S_oeis_a269304

/-- Tripling closure: for every odd k at least three whose trajectory meets the
trajectory of one, the trajectory of 3k also meets the trajectory of one. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → (∃ i j : ℕ, (step^[i]) k = (step^[j]) 1) →
    ∃ i j : ℕ, (step^[i]) (3*k) = (step^[j]) 1

/-- Smaller tripled meeting: the trajectory of every odd n at least five meets
the trajectory of 3k for some odd k with 0 < k < n. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n →
    ∃ k : ℕ, 0 < k ∧ Odd k ∧ k < n ∧ ∃ i j : ℕ, (step^[i]) n = (step^[j]) (3*k)

lemma gpf_split {n : ℕ} (hn : 1 < n) :
    ∃ k, n = k * max 1 (n.primeFactors.sup id) ∧ (max 1 (n.primeFactors.sup id)).Prime ∧ 0 < k ∧
      step n = k * (max 1 (n.primeFactors.sup id) + 1) + 1 ∧
      ∀ r, r.Prime → r ∣ k → r ≤ max 1 (n.primeFactors.sup id) := by
  have hm : n.primeFactors.sup id ∈ n.primeFactors :=
    by simpa using Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hn)
  have hmax : max 1 (n.primeFactors.sup id) = n.primeFactors.sup id :=
    max_eq_right (Nat.prime_of_mem_primeFactors hm).one_lt.le
  rw [← hmax] at hm
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  let k := n / max 1 (n.primeFactors.sup id)
  have hk : k * max 1 (n.primeFactors.sup id) = n := Nat.div_mul_cancel hd
  refine ⟨k,hk.symm,hp,?_,?_,?_⟩
  · exact Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at hk; omega)
  · change n + k + 1 = _
    rw [Nat.mul_add, Nat.mul_one,hk]
  · intro r hr hdr
    have hdn : r ∣ n := hk ▸ dvd_mul_of_dvd_left hdr _
    rw [hmax]
    exact Finset.le_sup (f := id) (hr.mem_primeFactors hdn (by omega))

theorem no_even_predecessor {n m : ℕ} (hn : 4 < n) (he : 2 ∣ n) (hm : 0 < m) :
    step m ≠ n := by
  intro h
  by_cases hm1 : m = 1
  · subst m
    norm_num [step] at h
    omega
  obtain ⟨k,_,hp,hk,hs,hpr⟩ := gpf_split (n := m) (by omega)
  have even : 2 ∣ k * (max 1 (m.primeFactors.sup id) + 1) + 1 := by rwa [← hs, h]
  rcases hp.eq_two_or_odd with h2 | ho
  · rw [h2] at hs hpr
    by_cases hk1 : k = 1
    · simp [hk1] at hs
      omega
    obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd hk1
    have hr2 : r = 2 := le_antisymm (hpr _ hr hrk) hr.two_le
    rw [hr2] at hrk
    obtain ⟨u,hu⟩ := hrk
    rw [hu] at hs
    omega
  · have hdiv : 2 ∣ max 1 (m.primeFactors.sup id) + 1 := by omega
    have := dvd_mul_of_dvd_right hdiv k
    omega

theorem odd_after_six (x : ℕ) (h : 1≤x) :
    1<(step^[6]) x ∧ (step^[6]) x%2=1 := by
  have grows (n : ℕ) : x+n≤(step^[n]) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.succ_le_succ (ih.trans (Nat.le_add_right ..))
  have hh := grows 6
  refine ⟨by omega,?_⟩
  by_contra hn
  exact no_even_predecessor (by omega : 4<(step^[6]) x) (by omega)
    (by have := grows 5; omega : 0<(step^[5]) x) (Function.iterate_succ_apply' step 5 x).symm

theorem basin_step_iff (n : ℕ) :
    (∃ i j : ℕ, (step^[i]) (step n) = (step^[j]) 1) ↔ ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1 := by
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i+1,j,h⟩
  · rintro ⟨i,j,h⟩
    cases i with
    | zero => exact ⟨0,j+1, by simpa only [Function.iterate_zero_apply,
        Function.iterate_succ_apply'] using congrArg step h⟩
    | succ i => exact ⟨i,j,h⟩

theorem basin_iterate_iff (n t : ℕ) :
    (∃ i j : ℕ, (step^[i]) ((step^[t]) n) = (step^[j]) 1) ↔
      ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1 := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (basin_step_iff _).trans ih

theorem main_of_odd_basin
    (h : ∀ n : ℕ, 0 < n → n % 2 = 1 → ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1) :
    type_of% @OMA.S_oeis_a269304.main := by
  have all (n : ℕ) (hn : 1 ≤ n) : ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1 := by
    obtain ⟨hg,ho⟩ := odd_after_six n hn
    exact (basin_iterate_iff n 6).mp (h _ (by omega) ho)
  intro a b ha hb
  obtain ⟨i,u,e⟩ := all a ha
  obtain ⟨j,v,f⟩ := all b hb
  refine ⟨v+i,u+j,fun k => ?_⟩
  rw [Nat.add_comm (v+i) k, Nat.add_comm (u+j) k, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, e, f]
  simp only [← Function.iterate_add_apply]
  rw [Nat.add_comm v u]

theorem basin_odd_lt_seven (n : ℕ) (hn : n < 7) (ho : n % 2 = 1) :
    ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1 := by
  let k := n/2
  have hk : k < 3 := by dsimp [k]; omega
  have he : n = 2*k+1 := by dsimp [k]; omega
  rw [he]
  interval_cases k
  · exact ⟨0, 0, by decide +kernel⟩
  · exact ⟨0, 1, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269304.main := by
  intro closure descent
  apply main_of_odd_basin
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho
    by_cases small : n < 7
    · exact basin_odd_lt_seven n small ho
    obtain ⟨k,hk,hodd,hkn,i,j,he⟩ :=
      descent n (by omega) (Nat.odd_iff.mpr ho)
    have b : ∃ i j : ℕ, (step^[i]) (3*k) = (step^[j]) 1 := by
      by_cases h : 3≤k
      · exact closure k h hodd (ih k hkn hk (Nat.odd_iff.mp hodd))
      · have ko := Nat.odd_iff.mp hodd
        have one : k=1 := by omega
        subst k
        exact basin_odd_lt_seven 3 (by decide) (by decide)
    exact (basin_iterate_iff n i).mp (he ▸ (basin_iterate_iff (3*k) j).mpr b)

/-- The converse: the conjecture implies both hypotheses, so this split is exact. -/
theorem hypotheses_of_main (all : type_of% @OMA.S_oeis_a269304.main) : H1 ∧ H2 := by
  constructor
  · intro k hk _ _
    obtain ⟨i,j,h⟩ := all (3*k) 1 (by omega) (by decide)
    exact ⟨i,j,by simpa using h 0⟩
  · intro n hn _
    obtain ⟨i,j,h⟩ := all n 3 (by omega) (by decide)
    exact ⟨1,by decide,by decide,by omega,i,j,by simpa using h 0⟩

end OMA.R_oeis_a269304_R5
