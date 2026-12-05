import OMAReductions.R_oeis_a269304_R1
import Mathlib.Tactic

namespace OMA
namespace AuxiliaryOrbit

open OMA.S_oeis_a269304

private def gpf (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

private lemma gpf_split {n : ℕ} (hn : 1 < n) :
    ∃ k, n = k * gpf n ∧ (gpf n).Prime ∧ 0 < k ∧
      step n = k * (gpf n + 1) + 1 ∧
      ∀ r, r.Prime → r ∣ k → r ≤ gpf n := by
  have hm : n.primeFactors.sup id ∈ n.primeFactors :=
    by simpa using Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hn)
  have hmax : gpf n = n.primeFactors.sup id :=
    max_eq_right (Nat.prime_of_mem_primeFactors hm).one_lt.le
  rw [← hmax] at hm
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  let k := n / gpf n
  have hk : k * gpf n = n := Nat.div_mul_cancel hd
  refine ⟨k,hk.symm,hp,?_,?_,?_⟩
  · exact Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at hk; omega)
  · change n + k + 1 = _
    rw [Nat.mul_add, Nat.mul_one,hk]
  · intro r hr hdr
    have hdn : r ∣ n := hk ▸ dvd_mul_of_dvd_left hdr _
    exact hmax ▸ Finset.le_sup (f := id) (hr.mem_primeFactors hdn (by omega))

/-- Replace one occurrence of the largest prime factor by that prime plus two. -/
private def primeReplacement (n : ℕ) : ℕ := n + 2 * (n / gpf n)

private def replacementWeight (n : ℕ) : ℕ :=
  (n.primeFactorsList.map (fun p => p - 2)).sum

private lemma weight_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    replacementWeight (a*b) = replacementWeight a + replacementWeight b := by
  calc
    _ = ((a.primeFactorsList ++ b.primeFactorsList).map (fun p => p-2)).sum :=
      ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map (fun p => p-2)).sum_eq
    _ = _ := by
      rw [List.map_append]
      exact List.sum_append_nat

private lemma weight_prime {p : ℕ} (hp : p.Prime) : replacementWeight p = p-2 := by
  simp [replacementWeight,Nat.primeFactorsList_prime hp]

private lemma factor_bounds {n a b : ℕ} (_hn : 2≤n) (ha : a<n) (hb : b<n) (h : a*b=n) :
    2≤a ∧ 2≤b := by
  constructor
  · by_contra! bad
    interval_cases a <;> simp_all
  · by_contra! bad
    interval_cases b <;> simp_all

private lemma weight_le {n : ℕ} (hn : 2≤n) : replacementWeight n + 2 ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · rw [weight_prime hp]
      omega
    obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hp
    obtain ⟨hA,hB⟩ := factor_bounds hn ha hb he
    have wa := ih a ha hA
    have wb := ih b hb hB
    rw [←he,weight_mul (by omega) (by omega)]
    nlinarith [Nat.mul_le_mul hA hB, Nat.sub_add_cancel hA, Nat.sub_add_cancel hB,
      Nat.zero_le ((a-2)*(b-2))]

private lemma odd_factors {a b : ℕ} (h : (a*b)%2=1) : a%2=1 ∧ b%2=1 := by
  rw [Nat.mul_mod] at h
  constructor <;> by_contra! bad
  · have : a%2=0 := by omega
    simp [this] at h
  · have : b%2=0 := by omega
    simp [this] at h

private lemma composite_weight {n : ℕ} (hn : 2≤n) (ho : n%2=1) (hc : ¬n.Prime) :
    replacementWeight n + 7 ≤ n := by
  obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hc
  obtain ⟨hA,hB⟩ := factor_bounds hn ha hb he
  obtain ⟨hAO,hBO⟩ := odd_factors (he ▸ ho : (a*b)%2=1)
  have wa := weight_le hA
  have wb := weight_le hB
  have A : 3≤a := by omega
  have B : 3≤b := by omega
  rw [←he,weight_mul (by omega) (by omega)]
  nlinarith [Nat.sub_add_cancel A,Nat.sub_add_cancel B,Nat.zero_le ((a-3)*(b-3))]

private lemma replace_largest {k p : ℕ} (hk : 0<k) (hp : p.Prime)
    (h : ∀ r, r.Prime → r∣k → r≤p) : primeReplacement (k*p)=k*(p+2) := by
  have hb : k.primeFactors.sup id ≤ p := Finset.sup_le fun r hr =>
    h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  have hg : gpf (k*p)=p := by
    simp [gpf,Nat.primeFactors_mul hk.ne' hp.ne_zero,hp.primeFactors,hb,
      max_eq_right hp.one_lt.le]
  simp [primeReplacement,hg,Nat.mul_div_cancel _ hp.pos,Nat.mul_add,Nat.mul_comm k 2]

private lemma after_twins {p : ℕ} (hp : p.Prime) (h : 3<p) (hq : (p+2).Prime) :
    ¬ (p+4).Prime := by
  intro hr
  have aux {x : ℕ} (hx : x.Prime) (hh : 3<x) : ¬3∣x := by
    intro hd
    have := hx.eq_one_or_self_of_dvd 3 hd
    omega
  have := aux hp h
  have := aux hq (by omega)
  have := aux hr (by omega)
  omega

/-- Each odd input with a prime factor exceeding three has a strictly lighter
successor within two replacements. -/
private theorem primeReplacement_descent {n : ℕ} (hn : 1<n) (ho : n%2=1) (hg : 3<gpf n) :
    ∃ j, (j=1 ∨ j=2) ∧ replacementWeight ((primeReplacement^[j]) n) < replacementWeight n ∧
      1 < (primeReplacement^[j]) n ∧ ((primeReplacement^[j]) n)%2=1 := by
  obtain ⟨k,he,hp,hk,_,hmax⟩ := gpf_split hn
  let p := gpf n
  change n=k*p at he
  change p.Prime at hp
  change 3<p at hg
  change ∀ r, r.Prime → r∣k → r≤p at hmax
  obtain ⟨hkOdd,hpOdd⟩ := odd_factors (he ▸ ho : (k*p)%2=1)
  have first : primeReplacement n=k*(p+2) := he ▸ replace_largest hk hp hmax
  have w : replacementWeight n = replacementWeight k + (p-2) := by
    calc
      _ = replacementWeight (k*p) := congrArg replacementWeight he
      _ = _ := by rw [weight_mul hk hp.pos,weight_prime hp]
  have finish {q : ℕ} (hQ : 2≤q) (hqOdd : q%2=1) (hc : ¬q.Prime) (hl : q≤p+4) :
      replacementWeight (k*q)<replacementWeight n ∧ 1<k*q ∧ (k*q)%2=1 := by
    have bound := composite_weight hQ hqOdd hc
    rw [weight_mul hk (by omega), w]
    refine ⟨by omega,?_,?_⟩
    · nlinarith [Nat.mul_le_mul_right q hk]
    · rw [Nat.mul_mod,hkOdd,hqOdd]
  by_cases hq : (p+2).Prime
  · refine ⟨2,Or.inr rfl,?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, first,
      replace_largest hk hq (fun r hr hd => (hmax r hr hd).trans (by omega : p≤p+2))]
    exact finish (by omega) (by omega) (after_twins hp hg hq) (by omega)
  · refine ⟨1,Or.inl rfl,?_⟩
    simpa only [Function.iterate_one,first] using
      (finish (q:=p+2) (by omega) (by omega) hq (by omega))

/-- Iterating the auxiliary replacement map from any odd integer greater than
one eventually visits a power of three. -/
private theorem primeReplacement_reaches_three_power (n : ℕ) (hn : 1<n) (ho : n%2=1) :
    ∃ t e : ℕ, (primeReplacement^[t]) n=3^e := by
  generalize hW : replacementWeight n = W
  induction W using Nat.strong_induction_on generalizing n with
  | h W ih =>
    by_cases hg : 3<gpf n
    · obtain ⟨j,_,hdec,hn',ho'⟩ := primeReplacement_descent hn ho hg
      obtain ⟨t,e,ht⟩ := ih _ (hW ▸ hdec) _ hn' ho' rfl
      exact ⟨t+j,e, by simpa only [Function.iterate_add_apply] using ht⟩
    · refine ⟨0,n.primeFactorsList.length, ?_⟩
      change n = 3 ^ n.primeFactorsList.length
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n≠0)
      intro d hd hdvd
      have hle : d≤gpf n :=
        le_trans (Finset.le_sup (f:=id) (hd.mem_primeFactors hdvd (by omega))) (le_max_right _ _)
      have h2 := hd.two_le
      have hne : d≠2 := by
        rintro rfl
        omega
      omega

/-- Three replacements on a positive power of three multiply it by three. -/
private theorem primeReplacement_three_power_cycle {a : ℕ} (ha : 1 ≤ a) :
    (primeReplacement^[3]) (3^a) = 3^(a+1) := by
  cases a with
  | zero => omega
  | succ b =>
    let k := 3^b
    have hk : 0<k := pow_pos (by decide) _
    have bound {r : ℕ} (hr : r.Prime) (hd : r∣k) : r≤3 := by
      have h3 := hr.dvd_of_dvd_pow hd
      exact Nat.le_of_dvd (by decide) h3
    have h3 := replace_largest (k:=k) (p:=3) hk (by decide) (fun _ => bound)
    have h5 := replace_largest (k:=k) (p:=5) hk (by decide)
      (fun _ hr hd => (bound hr hd).trans (by decide))
    have h7 := replace_largest (k:=k) (p:=7) hk (by decide)
      (fun _ hr hd => (bound hr hd).trans (by decide))
    change primeReplacement (primeReplacement (primeReplacement (3^(b+1)))) = _
    rw [pow_succ, h3, h5, h7]
    change k*9 = (3^(b+1+1))
    rw [pow_succ,pow_succ,Nat.mul_assoc]


private lemma power_to_higher (a d : ℕ) (ha : 1≤a) :
    ∃ j : ℕ, (primeReplacement^[j]) (3^a) = 3^(a+d) := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨3+j,?_⟩
    rw [Function.iterate_add_apply,hj,primeReplacement_three_power_cycle (by omega : 1≤a+d)]
    rfl

private lemma to_higher (n j a A : ℕ) (hn : 1<n)
    (hj : (primeReplacement^[j]) n=3^a) (hle : a≤A) :
    ∃ t, (primeReplacement^[t]) n = 3^A := by
  have grow (i : ℕ) : n ≤ (primeReplacement^[i]) n := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.le_add_right _ _)
  have h1 : 1 < 3^a := hj ▸ hn.trans_le (grow j)
  have ha : 1≤a := by
    by_contra! h
    have hz : a=0 := by omega
    simp [hz] at h1
  obtain ⟨s,hs⟩ := power_to_higher a (A-a) ha
  exact ⟨s+j,by rw [Function.iterate_add_apply,hj,hs,Nat.add_sub_of_le hle]⟩

end AuxiliaryOrbit
end OMA

open OMA.AuxiliaryOrbit in
theorem OMA.solution : OMA.R_oeis_a269304_R1.H1 := by
  intro a b ha hoa hb hob
  obtain ⟨i,e,hi⟩ := primeReplacement_reaches_three_power a ha hoa
  obtain ⟨j,f,hj⟩ := primeReplacement_reaches_three_power b hb hob
  obtain ⟨s,hs⟩ := to_higher a i e (max e f) ha hi (le_max_left _ _)
  obtain ⟨t,ht⟩ := to_higher b j f (max e f) hb hj (le_max_right _ _)
  exact ⟨s,t,hs.trans ht.symm⟩
