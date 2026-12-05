import OMAStatements.S_oeis_a269304
import Mathlib.Tactic

namespace OMA.R_oeis_a269304_R1

open OMA.S_oeis_a269304

/-- Any two odd orbits of the auxiliary map meet. -/
def H1 : Prop :=
  let U := fun n : ℕ => n + 2 * (n / max 1 (n.primeFactors.sup id))
  ∀ a b : ℕ, 1 < a → a % 2 = 1 → 1 < b → b % 2 = 1 →
    ∃ i j : ℕ, (U^[i]) a = (U^[j]) b

/-- Each odd composite and its auxiliary successor meet under the original map. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → ¬n.Prime →
    ∃ i j : ℕ, (step^[i]) n =
      (step^[j]) (n + 2 * (n / max 1 (n.primeFactors.sup id)))

lemma odd_step_of_large (n : ℕ) (hn : 4 ≤ n) : step n % 2 = 1 := by
  let p := max 1 (n.primeFactors.sup id)
  have hm : n.primeFactors.sup id ∈ n.primeFactors := by
    simpa using Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr (by omega : 1<n))
  have hmax : p = n.primeFactors.sup id :=
    max_eq_right (Nat.prime_of_mem_primeFactors hm).one_lt.le
  rw [← hmax] at hm
  have hp := Nat.prime_of_mem_primeFactors hm
  let k := n / p
  have hk : k * p = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hm)
  have hs : step n = k * (p + 1) + 1 := by
    change n+k+1=_
    rw [Nat.mul_add,Nat.mul_one,hk]
  rw [hs]
  rcases hp.eq_two_or_odd with h2 | ho
  · have hk1 : k ≠ 1 := by intro e; rw [e,h2] at hk; omega
    obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd hk1
    have hd : r ∣ n := hk ▸ dvd_mul_of_dvd_left hrk _
    have hrp : r ≤ p := hmax ▸ Finset.le_sup (f := id) (hr.mem_primeFactors hd (by omega))
    have hr2 : r = 2 := by have := hr.two_le; omega
    rw [hr2] at hrk
    obtain ⟨u, hu⟩ := hrk
    rw [hu,h2]
    omega
  · have hdiv : 2 ∣ p+1 := by omega
    have := dvd_mul_of_dvd_right hdiv k
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269304.main := by
  intro haux hcomp
  let U := fun n : ℕ => n + 2 * (n / max 1 (n.primeFactors.sup id))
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
  have edge (n : ℕ) (hn : 1<n) (ho : n%2=1) : M n (U n) := by
    by_cases hp : n.Prime
    · refine ⟨1,0,?_⟩
      change n + n / max 1 (n.primeFactors.sup id) + 1 =
        n + 2 * (n / max 1 (n.primeFactors.sup id))
      simp [hp.primeFactors, max_eq_right hp.one_lt.le, Nat.div_self hp.pos]
    · exact hcomp n hn ho hp
  have path (i n : ℕ) (hn : 1<n) (ho : n%2=1) : M n ((U^[i]) n) := by
    induction i generalizing n with
    | zero => exact refl n
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      apply trans (edge n hn ho) (ih (U n) ?_ ?_) <;> dsimp [U] <;> omega
  have odd_meet (a b : ℕ) (ha : 1<a) (hoa : a%2=1) (hb : 1<b) (hob : b%2=1) :
      M a b := by
    obtain ⟨i,j,e⟩ := haux a b ha hoa hb hob
    change (U^[i]) a = (U^[j]) b at e
    have h := path i a ha hoa
    rw [e] at h
    exact trans h (symm (path j b hb hob))
  have enter (n : ℕ) (hn : 1≤n) : ∃ y, M n y ∧ 1<y ∧ y%2=1 := by
    let x := (step^[3]) n
    have hi (i : ℕ) : n+i ≤ (step^[i]) n := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        have : (step^[i]) n < step ((step^[i]) n) := Nat.lt_succ_of_le (Nat.le_add_right _ _)
        omega
    have hx : 4 ≤ x := (show 4 ≤ n+3 by omega).trans (hi 3)
    have hy : x < step x := Nat.lt_succ_of_le (Nat.le_add_right _ _)
    refine ⟨step x,⟨4,0,?_⟩,by omega,odd_step_of_large x hx⟩
    change (step^[3+1]) n = step ((step^[3]) n)
    rw [Function.iterate_succ_apply']
  intro a b ha hb
  obtain ⟨x,hx,hx1,hxo⟩ := enter a ha
  obtain ⟨y,hy,hy1,hyo⟩ := enter b hb
  obtain ⟨i,j,e⟩ := trans hx (trans (odd_meet x y hx1 hxo hy1 hyo) (symm hy))
  refine ⟨i,j,fun k => ?_⟩
  rw [Nat.add_comm i k,Nat.add_comm j k,Function.iterate_add_apply,Function.iterate_add_apply,e]

end OMA.R_oeis_a269304_R1
