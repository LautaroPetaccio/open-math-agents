import OMAStatements.S_oeis_a269304
import Mathlib.Tactic

namespace OMA.R_oeis_a269304_R2

open OMA.S_oeis_a269304

/-- The original trajectories from successors of any two powers of two intersect. -/
def H1 : Prop :=
  ∀ a b : ℕ, ∃ i j : ℕ, (step^[i]) (2^a+1) = (step^[j]) (2^b+1)

/-- The original trajectories of these two consecutive numbers intersect. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    let m := n + n / max 1 (n.primeFactors.sup id)
    (¬ ∃ b : ℕ, m = 2^b) → ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m+1)

lemma hits_power (n : ℕ) (hn : 0<n) :
    let V := fun x : ℕ => x + x / max 1 (x.primeFactors.sup id)
    ∃ i b : ℕ, (V^[i]) n = 2^b := by
  let gpf := fun x : ℕ => max 1 (x.primeFactors.sup id)
  let V := fun x : ℕ => x+x/gpf x
  change ∃ i b : ℕ, (V^[i]) n = 2^b
  have split {N : ℕ} (hN : 1<N) : ∃ k, N=k*gpf N ∧ (gpf N).Prime := by
    have hm : N.primeFactors.sup id ∈ N.primeFactors := by
      simpa using Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hN)
    have hmax : gpf N = N.primeFactors.sup id :=
      max_eq_right (Nat.prime_of_mem_primeFactors hm).one_lt.le
    rw [← hmax] at hm
    exact ⟨N/gpf N,(Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hm)).symm,
      Nat.prime_of_mem_primeFactors hm⟩
  have at_factor {N k : ℕ} (hpos : 0<gpf N) (hf : N=k*gpf N) :
      V N=k*(gpf N+1) := by
    have hdiv : N / gpf N = k := by
      conv_lhs => lhs; rw [hf]
      exact Nat.mul_div_cancel _ hpos
    change N+N/gpf N=_
    rw [hdiv, Nat.mul_add, Nat.mul_one]
    exact congrArg (fun a => a+k) hf
  suffices aux : ∀ d a : ℕ, 0<d → ∃ i b, (V^[i]) (2^a*d)=2^b by
    simpa using aux n 0 hn
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd
    by_cases h1 : d=1
    · exact ⟨0,a,by simp [h1]⟩
    by_cases he : 2∣d
    · obtain ⟨e,he⟩ := he
      have epos : 0<e := by omega
      have elt : e<d := by omega
      simpa [pow_succ,he,Nat.mul_assoc] using ih e elt (a+1) epos
    let N := 2^a*d
    have hpow : 0<(2:ℕ)^a := pow_pos (by decide) _
    have hN : 1<N := by exact (show 1<d by omega).trans_le (Nat.le_mul_of_pos_left _ hpow)
    obtain ⟨k,hk,hp⟩ := split hN
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd h1
    have hqn : q∣N := dvd_mul_of_dvd_right hqd _
    have hqle : q≤gpf N := (Finset.le_sup (f:=id) (hq.mem_primeFactors hqn (by omega))).trans (le_max_right _ _)
    have hq2 : q≠2 := by rintro rfl; exact he hqd
    have hPL : 2<gpf N := by have := hq.two_le; omega
    have hpd : gpf N ∣ d := by
      have hpn : gpf N∣2^a*d := ⟨k, hk.trans (Nat.mul_comm _ _)⟩
      rcases hp.dvd_mul.mp hpn with hh | hh
      · have : gpf N∣2 := hp.dvd_of_dvd_pow hh
        have := Nat.le_of_dvd (by decide : 0<2) this
        omega
      · exact hh
    obtain ⟨s,hs⟩ := hpd
    have hs0 : 0<s := by by_contra! h; simp [show s=0 by omega] at hs; omega
    have hpo : 2∣gpf N+1 := by
      rcases hp.eq_two_or_odd with h | h <;> omega
    obtain ⟨u,hu⟩ := hpo
    have hu1 : u<gpf N := by omega
    have hu0 : 0<u := by omega
    have hh : s*u<d := calc
      s*u < s*gpf N := Nat.mul_lt_mul_of_pos_left hu1 hs0
      _ = d := (Nat.mul_comm _ _).trans hs.symm
    have hfac : N = (2^a*s)*gpf N := calc
      N = 2^a*(gpf N*s) := congrArg (fun m : ℕ => 2^a*m) hs
      _ = _ := by ac_rfl
    have hstep : V N=2^(a+1)*(s*u) := by
      rw [at_factor hp.pos hfac,hu,pow_succ]; ring
    obtain ⟨t,b,h⟩ := ih _ hh (a+1) (Nat.mul_pos hs0 hu0)
    refine ⟨t+1,b,?_⟩
    change (V^[t+1]) N=_
    rw [Function.iterate_succ_apply,hstep,h]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269304.main := by
  intro powers adjacent
  let V := fun n : ℕ => n + n / max 1 (n.primeFactors.sup id)
  let M := fun a b : ℕ => ∃ i j : ℕ, (step^[i]) a = (step^[j]) b
  have refl (a : ℕ) : M a a := ⟨0,0,rfl⟩
  have symm {a b : ℕ} (h : M a b) : M b a := by
    obtain ⟨i,j,e⟩ := h
    exact ⟨j,i,e.symm⟩
  have trans {a b c : ℕ} (h : M a b) (g : M b c) : M a c := by
    obtain ⟨i,j,he⟩ := h
    obtain ⟨k,l,ge⟩ := g
    refine ⟨k+i,j+l,?_⟩
    calc
      (step^[k+i]) a = (step^[k]) ((step^[j]) b) := by rw [Function.iterate_add_apply, he]
      _ = (step^[j]) ((step^[k]) b) := by
        rw [← Function.iterate_add_apply, Nat.add_comm k j, Function.iterate_add_apply]
      _ = (step^[j+l]) c := by rw [ge, Function.iterate_add_apply]

  have descend (i : ℕ) (n b : ℕ) (hn : 4≤n) (hit : (V^[i]) (V n) = 2^b) :
      ∃ e : ℕ, M n (2^e+1) := by
    induction i generalizing n with
    | zero =>
      refine ⟨b,1,0,?_⟩
      exact congrArg (fun x : ℕ => x+1) (show V n=2^b from hit)
    | succ i ih =>
      rw [Function.iterate_succ_apply] at hit
      by_cases stop : ∃ e : ℕ, V n=2^e
      · obtain ⟨e, he⟩ := stop
        exact ⟨e,1,0, congrArg (fun x : ℕ => x+1) he⟩
      · have edge : M n (V n) := trans (show M n (step n) from ⟨1,0,rfl⟩)
          (symm (adjacent n hn stop))
        obtain ⟨e, he⟩ := ih (V n) (hn.trans (Nat.le_add_right _ _)) hit
        exact ⟨e, trans edge he⟩
  have reaches (n : ℕ) (hn : 1≤n) : ∃ e : ℕ, M n (2^e+1) := by
    let x := (step^[3]) n
    have hi (i : ℕ) : n+i ≤ (step^[i]) n := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        have : (step^[i]) n < step ((step^[i]) n) := Nat.lt_succ_of_le (Nat.le_add_right _ _)
        omega
    have hx : 4 ≤ x := (show 4 ≤ n+3 by omega).trans (hi 3)
    obtain ⟨i,b,h⟩ := hits_power (V x) (lt_of_lt_of_le (by omega : 0<x) (Nat.le_add_right _ _))
    obtain ⟨e,he⟩ := descend i x b hx h
    exact ⟨e, trans (show M n x from ⟨3,0,rfl⟩) he⟩
  intro a b ha hb
  obtain ⟨u,hu⟩ := reaches a ha
  obtain ⟨v,hv⟩ := reaches b hb
  obtain ⟨i,j,e⟩ := trans hu (trans (powers u v) (symm hv))
  refine ⟨i,j,fun k => ?_⟩
  rw [Nat.add_comm i k,Nat.add_comm j k,Function.iterate_add_apply,Function.iterate_add_apply,e]

end OMA.R_oeis_a269304_R2
