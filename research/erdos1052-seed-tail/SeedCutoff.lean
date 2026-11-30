import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# Tail bounds after removing a required prime in Erdős #1052

The source-uniqueness law removes every known child of a required seed
from the remaining parent budget. The remaining path weights split into
anchored, charged, and Mersenne contributions.
-/


/- A sharper rational bound for the contribution of large Mersenne primes. -/

open Finset

namespace OMA.MersenneTail

def weight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def upper (a : ℕ) : ℚ := 3 * ((a : ℚ) + 1) / (3 * ((a : ℚ) + 1) - 8)

theorem product_le_of_fourfold_separation (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (hge : ∀ q ∈ Q, a ≤ q)
    (hsep : ∀ q ∈ Q, ∀ r ∈ Q, q < r → 4 * q + 3 ≤ r) :
    ∏ q ∈ Q, weight q ≤ upper a := by
  classical
  generalize hc : Q.card = n
  induction n generalizing Q a with
  | zero =>
    have haQ : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [card_eq_zero.mp hc, prod_empty, upper, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    have hne : Q.Nonempty := card_pos.mp (by omega)
    let q := Q.min' hne
    have hq : q ∈ Q := min'_mem Q hne
    have haq : a ≤ q := hge q hq
    have hsub : ∀ p ∈ Q.erase q, p ∈ Q := fun _ hp => mem_of_mem_erase hp
    have hnext : ∀ p ∈ Q.erase q, 4 * q + 3 ≤ p := by
      intro p hp
      have hl : q ≤ p := min'_le Q p (hsub p hp)
      exact hsep q hq p (hsub p hp) (lt_of_le_of_ne hl (ne_of_mem_erase hp).symm)
    have hc' : (Q.erase q).card = n := by rw [card_erase_of_mem hq, hc]; rfl
    have hrest := ih (Q.erase q) (4 * q + 3) (by omega) hnext
      (fun p hp r hr => hsep p (hsub p hp) r (hsub r hr)) hc'
    have haQ : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haqQ : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hq0 : 0 ≤ weight q := by unfold weight; exact div_nonneg (by linarith) (by linarith)
    rw [← mul_prod_erase Q weight hq]
    calc
      _ ≤ weight q * upper (4 * q + 3) := mul_le_mul_of_nonneg_left hrest hq0
      _ ≤ upper q := by
        unfold weight upper
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      _ ≤ upper a := by
        unfold upper
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

theorem fourfold_separation_of_mersenne {q r k l : ℕ}
    (hq : q.Prime) (hr : r.Prime) (h4 : 4 ≤ q) (hlt : q < r)
    (hqe : q + 1 = 2 ^ k) (hre : r + 1 = 2 ^ l) :
    4 * q + 3 ≤ r := by
  have hqrepr : q = mersenne k := by unfold mersenne; omega
  have hrrepr : r = mersenne l := by unfold mersenne; omega
  have hk : k.Prime := Nat.Prime.of_mersenne (hqrepr ▸ hq)
  have hl : l.Prime := Nat.Prime.of_mersenne (hrrepr ▸ hr)
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hqe; omega
  have hl2 : l ≠ 2 := by rintro rfl; norm_num at hre; omega
  have hkl : k < l := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) h
    omega
  obtain ⟨u, hu⟩ := hk.odd_of_ne_two hk2
  obtain ⟨v, hv⟩ := hl.odd_of_ne_two hl2
  have hpow := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show k + 2 ≤ l by omega)
  rw [pow_add, hqe.symm, hre.symm] at hpow
  norm_num at hpow
  omega

theorem large_mersenne_product_le (Q : Finset ℕ) {a : ℕ} (ha : 4 ≤ a)
    (hQ : ∀ q ∈ Q, a ≤ q ∧ q.Prime ∧ ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Q, weight q ≤ upper a := by
  refine product_le_of_fourfold_separation Q a ha (fun q hq => (hQ q hq).1) ?_
  intro q hq r hr hl
  obtain ⟨haq, hqp, k, hke⟩ := hQ q hq
  obtain ⟨_, hrp, l, hle⟩ := hQ r hr
  exact fourfold_separation_of_mersenne hqp hrp (ha.trans haq) hl hke hle

end OMA.MersenneTail


namespace OMA.MersenneTail

theorem mersenne_beyond_524287 {q k : ℕ} (hq : q.Prime)
    (hge : 524288 ≤ q) (he : q + 1 = 2 ^ k) :
    2147483647 ≤ q := by
  have hqm : q = mersenne k := by unfold mersenne; omega
  have hk : k.Prime := Nat.Prime.of_mersenne (hqm ▸ hq)
  have hk20 : 20 ≤ k := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show k ≤ 19 by omega)
    norm_num at hp
    omega
  by_cases hk31 : 31 ≤ k
  · have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hk31
    norm_num at hp
    omega
  · have hx : k = 23 ∨ k = 29 := by interval_cases k <;> first | decide | norm_num at hk
    rcases hx with rfl | rfl
    · norm_num at he
      have hqv : q = 8388607 := by omega
      rw [hqv] at hq
      have hfactor := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 47) hq).mp
        (by norm_num : (47 : ℕ) ∣ 8388607)
      omega
    · norm_num at he
      have hqv : q = 536870911 := by omega
      rw [hqv] at hq
      have hfactor := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 233) hq).mp
        (by norm_num : (233 : ℕ) ∣ 536870911)
      omega

theorem product_ge_524288_le (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 524288 ≤ q ∧ q.Prime ∧ ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Q, weight q ≤ 805306368 / 805306367 := by
  have h' : ∀ q ∈ Q, 2147483647 ≤ q ∧ q.Prime ∧ ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    obtain ⟨hge, hpr, k, he⟩ := hQ q hq
    exact ⟨mersenne_beyond_524287 hpr hge he, hpr, k, he⟩
  have hb := large_mersenne_product_le Q (by decide : 4 ≤ 2147483647) h'
  norm_num [upper] at hb ⊢
  exact hb

end OMA.MersenneTail


namespace OMA.MersenneTail

theorem odd_exponent_not_multiple_three {q k : ℕ} (hq : q.Prime) (h8 : 8 ≤ q)
    (he : q + 1 = 2 ^ k) : Odd k ∧ k % 3 ≠ 0 := by
  have hqm : q = mersenne k := by unfold mersenne; omega
  have hk : k.Prime := Nat.Prime.of_mersenne (hqm ▸ hq)
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at he; omega
  have hk3 : k ≠ 3 := by rintro rfl; norm_num at he; omega
  refine ⟨hk.odd_of_ne_two hk2, ?_⟩
  intro hmod
  exact hk3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hk).mp
    (Nat.dvd_iff_mod_eq_zero.mpr hmod)).symm)

theorem sixtyfourfold_separation_of_mersenne {q r s k l m : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (h8 : 8 ≤ q)
    (hqr : q < r) (hrs : r < s)
    (hqk : q + 1 = 2 ^ k) (hrl : r + 1 = 2 ^ l) (hsm : s + 1 = 2 ^ m) :
    64 * q + 63 ≤ s := by
  have hkl : k < l := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    omega
  have hlm : l < m := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    omega
  obtain ⟨⟨u, hu⟩, hkm⟩ := odd_exponent_not_multiple_three hq h8 hqk
  obtain ⟨⟨v, hv⟩, hlmod⟩ := odd_exponent_not_multiple_three hr (by omega) hrl
  obtain ⟨⟨w, hw⟩, hmm⟩ := odd_exponent_not_multiple_three hs (by omega) hsm
  have hgap : k + 6 ≤ m := by
    by_contra! ht
    have hl' : l = k + 2 := by omega
    have hm' : m = k + 4 := by omega
    have hkcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hkcases with h | h | h
    · exact hkm h
    · apply hlmod
      rw [hl', Nat.add_mod, h]
    · apply hmm
      rw [hm', Nat.add_mod, h]
  have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hgap
  rw [pow_add, hqk.symm, hsm.symm] at hp
  norm_num at hp
  omega

def upperSix (a : ℕ) : ℚ := 63 * ((a : ℚ) + 1) / (63 * ((a : ℚ) + 1) - 160)

theorem weight_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ weight q := by
  have h : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold weight
  exact div_nonneg (by linarith) (by linarith)

theorem weight_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : weight b ≤ weight a := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold weight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem upperSix_antitone {a b : ℕ} (ha : 8 ≤ a) (hab : a ≤ b) :
    upperSix b ≤ upperSix a := by
  have ha' : (8 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold upperSix
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem product_le_of_two_spacing_bounds (Q : Finset ℕ) (a : ℕ) (ha : 8 ≤ a)
    (hge : ∀ q ∈ Q, a ≤ q)
    (hpair : ∀ q ∈ Q, ∀ r ∈ Q, q < r → 4 * q + 3 ≤ r)
    (htriple : ∀ q ∈ Q, ∀ r ∈ Q, ∀ s ∈ Q, q < r → r < s → 64 * q + 63 ≤ s) :
    ∏ q ∈ Q, weight q ≤ upperSix a := by
  classical
  generalize hc : Q.card = n
  induction n using Nat.strong_induction_on generalizing Q a with
  | h n ih =>
    by_cases hne : Q.Nonempty
    · let q := Q.min' hne
      have hq : q ∈ Q := min'_mem Q hne
      have haq := hge q hq
      have hq8 : 8 ≤ q := ha.trans haq
      have hq8' : (8 : ℚ) ≤ q := by exact_mod_cast hq8
      let T := Q.erase q
      have ht : ∀ r ∈ T, r ∈ Q := fun _ hr => mem_of_mem_erase hr
      have hqt : ∀ r ∈ T, q < r := fun r hr =>
        lt_of_le_of_ne (min'_le Q r (ht r hr)) (ne_of_mem_erase hr).symm
      rw [← mul_prod_erase Q weight hq]
      change weight q * (∏ r ∈ T, weight r) ≤ upperSix a
      by_cases hT : T.Nonempty
      · let r := T.min' hT
        have hr : r ∈ T := min'_mem T hT
        have hqr := hqt r hr
        let U := T.erase r
        have hu : ∀ s ∈ U, s ∈ T := fun _ hs => mem_of_mem_erase hs
        have hnext : ∀ s ∈ U, 64 * q + 63 ≤ s := fun s hs =>
          htriple q hq r (ht r hr) s (ht s (hu s hs)) hqr
            (lt_of_le_of_ne (min'_le T s (hu s hs)) (ne_of_mem_erase hs).symm)
        have hUcard : U.card < n := by
          have hTcard : T.card = Q.card - 1 := card_erase_of_mem hq
          have hrest : U.card = T.card - 1 := card_erase_of_mem hr
          have hQpos := card_pos.mpr hne
          omega
        have hrest := ih U.card hUcard U (64 * q + 63) (by omega) hnext
          (fun p hp s hs => hpair p (ht p (hu p hp)) s (ht s (hu s hs)))
          (fun p hp s hs t ht' => htriple p (ht p (hu p hp)) s (ht s (hu s hs))
            t (ht t (hu t ht'))) rfl
        have hmid := weight_antitone (by omega : 2 ≤ 4 * q + 3) (hpair q hq r (ht r hr) hqr)
        have hU0 : 0 ≤ ∏ s ∈ U, weight s :=
          prod_nonneg fun s hs => weight_nonneg (by have := hnext s hs; omega)
        have hW0 : 0 ≤ weight (4 * q + 3) := weight_nonneg (by omega)
        rw [← mul_prod_erase T weight hr]
        calc
          _ ≤ weight q * (weight (4 * q + 3) * upperSix (64 * q + 63)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hmid hrest hU0 hW0) (weight_nonneg (by omega))
          _ ≤ upperSix q := by
            unfold weight upperSix
            push_cast
            rw [div_mul_div_comm, div_mul_div_comm,
              div_le_div_iff₀ (mul_pos (by linarith) (mul_pos (by linarith) (by linarith))) (by linarith)]
            nlinarith
          _ ≤ upperSix a := upperSix_antitone ha haq
      · have hTempty : T = ∅ := not_nonempty_iff_eq_empty.mp hT
        rw [hTempty, prod_empty, mul_one]
        refine le_trans ?_ (upperSix_antitone ha haq)
        unfold weight upperSix
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    · rw [not_nonempty_iff_eq_empty.mp hne, prod_empty, upperSix]
      have ha' : (8 : ℚ) ≤ a := by exact_mod_cast ha
      rw [le_div_iff₀ (by linarith)]
      linarith

theorem large_mersenne_product_le_six (Q : Finset ℕ) {a : ℕ} (ha : 8 ≤ a)
    (hQ : ∀ q ∈ Q, a ≤ q ∧ q.Prime ∧ ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Q, weight q ≤ upperSix a := by
  refine product_le_of_two_spacing_bounds Q a ha (fun q hq => (hQ q hq).1) ?_ ?_
  · intro q hq r hr hl
    obtain ⟨haq, hqp, k, hke⟩ := hQ q hq
    obtain ⟨_, hrp, l, hle⟩ := hQ r hr
    exact fourfold_separation_of_mersenne hqp hrp (by omega) hl hke hle
  · intro q hq r hr s hs hqr hrs
    obtain ⟨haq, hqp, k, hke⟩ := hQ q hq
    obtain ⟨_, hrp, l, hle⟩ := hQ r hr
    obtain ⟨_, hsp, m, hme⟩ := hQ s hs
    exact sixtyfourfold_separation_of_mersenne hqp hrp hsp (ha.trans haq) hqr hrs hke hle hme

end OMA.MersenneTail


namespace OMA.MersenneTail

def smallPrimes : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}

theorem small_mersenne_mem {q k : ℕ} (hq : q.Prime)
    (hsmall : q < 524288) (he : q + 1 = 2 ^ k) :
    q ∈ smallPrimes := by
  have hqm : q = mersenne k := by unfold mersenne; omega
  have hk : k.Prime := Nat.Prime.of_mersenne (hqm ▸ hq)
  have hk20 : k < 20 := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) h
    norm_num at hp
    omega
  have hk11 : k ≠ 11 := by
    intro h
    subst k
    norm_num at he
    have hqv : q = 2047 := by omega
    rw [hqv] at hq
    have hfactor := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 23) hq).mp
      (by norm_num : (23 : ℕ) ∣ 2047)
    omega
  have hc : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 13 ∨ k = 17 ∨ k = 19 := by
    interval_cases k <;> first | decide | exact (hk11 rfl).elim | norm_num at hk
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [hqm] <;> decide

theorem one_le_weight {q : ℕ} (hq : 2 ≤ q) : 1 ≤ weight q := by
  have h : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem large_mersenne_product_le_split (Q : Finset ℕ) {a : ℕ}
    (hQ : ∀ q ∈ Q, a ≤ q ∧ q.Prime ∧ ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Q, weight q ≤ (∏ q ∈ smallPrimes.filter (fun q => a ≤ q), weight q) *
      upperSix 2147483647 := by
  classical
  let S := Q.filter (fun q => q < 524288)
  let T := Q.filter (fun q => ¬ q < 524288)
  have hsmall : S ⊆ smallPrimes.filter (fun q => a ≤ q) := by
    intro q hq
    obtain ⟨hqQ, hbound⟩ := mem_filter.mp hq
    obtain ⟨hge, hprime, k, he⟩ := hQ q hqQ
    exact mem_filter.mpr ⟨small_mersenne_mem hprime hbound he, hge⟩
  have hsmallpos : ∀ q ∈ smallPrimes.filter (fun q => a ≤ q), 2 ≤ q := by
    intro q hq
    have hs := (mem_filter.mp hq).1
    simp only [smallPrimes, mem_insert, mem_singleton] at hs
    rcases hs with h | h | h | h | h | h | h <;> omega
  have hS := prod_le_prod_of_subset_of_one_le (f := weight) hsmall
    (fun q hq => weight_nonneg (hsmallpos q (hsmall hq)))
    (fun q hq _ => one_le_weight (hsmallpos q hq))
  have hT := large_mersenne_product_le_six T (by decide : 8 ≤ 2147483647)
    (fun q hq => by
      obtain ⟨hqQ, hb⟩ := mem_filter.mp hq
      obtain ⟨_, hprime, k, he⟩ := hQ q hqQ
      exact ⟨mersenne_beyond_524287 hprime (by omega) he, hprime, k, he⟩)
  have htpos : 0 ≤ ∏ q ∈ T, weight q := prod_nonneg fun q hq =>
    weight_nonneg ((hQ q (mem_filter.mp hq).1).2.1.two_le)
  have hSpos : 0 ≤ ∏ q ∈ smallPrimes.filter (fun q => a ≤ q), weight q :=
    prod_nonneg fun q hq => weight_nonneg (hsmallpos q hq)
  have hsplit : (∏ q ∈ S, weight q) * (∏ q ∈ T, weight q) = ∏ q ∈ Q, weight q :=
    prod_filter_mul_prod_filter_not Q (fun q => q < 524288) weight
  rw [← hsplit]
  exact mul_le_mul hS hT htpos hSpos

end OMA.MersenneTail

/- Bounds for path weights in the simple-prime forest. -/

namespace OMA.Erdos1052ParentEnvelope

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti path_bound)
open scoped BigOperators

def weight (n : ℕ) : ℚ := ((n : ℚ) + 1) / ((n : ℚ) - 1)

lemma one_le_weight {n : ℕ} (hn : 2 ≤ n) : 1 ≤ weight n := by
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  rw [weight, le_div_iff₀ (by linarith)]
  linarith

/-- A distinct selected child for each path can pay for that path at its own cutoff. -/
theorem weighted_parent_paths {P C : Finset ℕ} {child lower : ℕ → ℕ}
    (hchild : ∀ p ∈ P, child p ∈ C) (hinj : Set.InjOn child (P : Set ℕ))
    (hmin : ∀ p ∈ P, lower (child p) ≤ p) (hlower : ∀ c ∈ C, 2 ≤ lower c) :
    ∏ p ∈ P, weight p ≤ ∏ c ∈ C, weight (lower c) := by
  classical
  have hP : ∀ p ∈ P, 2 ≤ p := fun p hp => (hlower _ (hchild p hp)).trans (hmin p hp)
  calc
    ∏ p ∈ P, weight p ≤ ∏ p ∈ P, weight (lower (child p)) :=
      prod_le_prod (fun p hp => one_le_weight (hP p hp) |>.trans' zero_le_one)
        (fun p hp => B_anti (hlower _ (hchild p hp)) (hmin p hp))
    _ = ∏ c ∈ P.image child, weight (lower c) := (prod_image (f := fun c => weight (lower c)) hinj).symm
    _ ≤ ∏ c ∈ C, weight (lower c) := by
      have hsub : P.image child ⊆ C := by simpa only [image_subset_iff] using hchild
      exact prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => zero_le_one.trans (one_le_weight (hlower c (hsub hc))))
        (fun c hc _ => one_le_weight (hlower c hc))

/-- An odd parent above the frontier cannot occur before the first permitted residue. -/
theorem first_parent_le {p q N : ℕ} (hp : 0 < p) (hq : N ≤ q) (hdiv : 2 * p ∣ q + 1) :
    2 * p * (N / (2 * p) + 1) - 1 ≤ q := by
  obtain ⟨k, hk⟩ := hdiv
  have hp' : 0 < 2 * p := by positivity
  have hNk : N < k * (2 * p) := by rw [mul_comm k]; omega
  have hk' := (Nat.div_lt_iff_lt_mul hp').mpr hNk
  have hmul := Nat.mul_le_mul_left (2 * p) (show N / (2 * p) + 1 ≤ k by omega)
  omega

/-- Remove a known seed prime before counting paths. Its exact singleton weight suffices. -/
theorem terminal_root_weight {Q : Finset ℕ} {g : ℕ → ℕ} {β : ℕ → ℚ} {r : ℕ}
    (hr : r ∈ Q) (hnever : ∀ q ∈ Q, g q ≠ r)
    (hpos : ∀ q ∈ Q, 0 < q)
    (hlt : ∀ q ∈ Q, g q ∈ Q → g q < q)
    (hinj : ∀ q ∈ Q, ∀ q' ∈ Q, g q ∈ Q → g q = g q' → q = q')
    (hβ : ∀ q ∈ Q, 1 + 1 / (q : ℚ) ≤ β q)
    (hstep : ∀ q ∈ Q, g q ∈ Q → (1 + 1 / (g q : ℚ)) * β q ≤ β (g q)) :
    ∏ q ∈ Q, (1 + 1 / (q : ℚ)) ≤
      (1 + 1 / (r : ℚ)) * ∏ q ∈ (Q.filter fun q => g q ∉ Q).erase r, β q := by
  classical
  have hT : ∀ q ∈ Q.erase r, q ∈ Q := fun q hq => mem_of_mem_erase hq
  have hbound := path_bound g β (Q.erase r).card (Q.erase r) rfl
    (fun q hq => hpos q (hT _ hq))
    (fun q hq hg => hlt q (hT _ hq) (hT _ hg))
    (fun q hq q' hq' hg he => hinj q (hT _ hq) q' (hT _ hq') (hT _ hg) he)
    (fun q hq => hβ q (hT _ hq))
    (fun q hq hg => hstep q (hT _ hq) (hT _ hg))
  have hEq : (Q.erase r).filter (fun q => g q ∉ Q.erase r) = (Q.filter fun q => g q ∉ Q).erase r := by
    ext q
    by_cases hq : q ∈ Q
    · simp [mem_erase, hq, hnever q hq]
    · simp [mem_erase, hq]
  rw [hEq] at hbound
  rw [← mul_prod_erase Q (fun q => 1 + 1 / (q : ℚ)) hr]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end OMA.Erdos1052ParentEnvelope

open Finset
open scoped BigOperators

namespace OMA.Erdos1052E5

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti B_step one_add_le_B path_bound)
open OMA.Erdos1052ParentEnvelope (terminal_root_weight weighted_parent_paths)

local notation "B" => OMA.MersenneTail.weight
local notation "W" => fun q : ℕ => 1 + 1 / (q : ℚ)

def mersenneCutoff (N : ℕ) : ℕ :=
  if N ≤ 7 then 7
  else if N ≤ 31 then 31
  else if N ≤ 127 then 127
  else if N ≤ 8191 then 8191
  else if N ≤ 131071 then 131071
  else if N ≤ 524287 then 524287
  else if N ≤ 2147483647 then 2147483647
  else N

theorem le_mersenneCutoff (N : ℕ) : N ≤ mersenneCutoff N := by
  unfold mersenneCutoff
  split_ifs <;> omega

theorem mersenneCutoff_le {N q k : ℕ} (hN : 5 ≤ N) (hq : N ≤ q)
    (hp : q.Prime) (hk : q + 1 = 2 ^ k) : mersenneCutoff N ≤ q := by
  by_cases hlarge : 524288 ≤ q
  · have hgap := MersenneTail.mersenne_beyond_524287 hp hlarge hk
    unfold mersenneCutoff
    split_ifs <;> omega
  · have hl := MersenneTail.small_mersenne_mem hp (by omega) hk
    simp only [MersenneTail.smallPrimes, mem_insert, mem_singleton] at hl
    unfold mersenneCutoff
    split_ifs <;> omega

/-- Splits path roots into anchors, charged pure roots, and Mersenne primes. -/
theorem root_weights_le {R O : Finset ℕ} {g parentMin : ℕ → ℕ}
    {N chargedMin budget : ℕ} (hN : 5 ≤ N) (hcharged : 2 ≤ chargedMin)
    (hQ : ∀ q ∈ R, q.Prime ∧ N ≤ q)
    (hchild : ∀ q ∈ R, g q ≠ 1 → g q ∈ O ∧ parentMin (g q) ≤ q)
    (hinj : ∀ q ∈ R, ∀ r ∈ R, g q ≠ 1 → g q = g r → q = r)
    (hparent : ∀ c ∈ O, 2 ≤ parentMin c)
    (hbound : ∀ q ∈ R, g q = 1 → 3 ∣ q + 1 → chargedMin ≤ q)
    (hcard : (R.filter (fun q => g q = 1 ∧ 3 ∣ q + 1)).card ≤ budget)
    (hmersenne : ∀ q ∈ R, g q = 1 → ¬ 3 ∣ q + 1 → ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ R, B q ≤
      (∏ c ∈ O, B (parentMin c)) * B chargedMin ^ budget *
        MersenneTail.upper (mersenneCutoff N) := by
  classical
  let A := R.filter (fun q => g q ≠ 1)
  let T := R.filter (fun q => g q = 1)
  let C := T.filter (fun q => 3 ∣ q + 1)
  let M := T.filter (fun q => ¬ (3 ∣ q + 1))
  have hA : ∀ q ∈ A, q ∈ R ∧ g q ≠ 1 := fun q hq => mem_filter.mp hq
  have hC : ∀ q ∈ C, q ∈ R ∧ g q = 1 ∧ 3 ∣ q + 1 := fun q hq => by
    obtain ⟨ht, hc⟩ := mem_filter.mp hq
    exact ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hc⟩
  have hM : ∀ q ∈ M, q ∈ R ∧ g q = 1 ∧ ¬ (3 ∣ q + 1) := fun q hq => by
    obtain ⟨ht, hc⟩ := mem_filter.mp hq
    exact ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hc⟩
  have hAp : ∏ q ∈ A, B q ≤ ∏ c ∈ O, B (parentMin c) :=
    weighted_parent_paths
      (fun q hq => (hchild q (hA q hq).1 (hA q hq).2).1)
      (fun q hq r hr he => hinj q (hA q hq).1 r (hA r hr).1 (hA q hq).2 he)
      (fun q hq => (hchild q (hA q hq).1 (hA q hq).2).2)
      hparent
  have hCcard : C.card ≤ budget := by simpa only [C, T, filter_filter, and_comm] using hcard
  have hCp : ∏ q ∈ C, B q ≤ B chargedMin ^ budget := by
    calc
      ∏ q ∈ C, B q ≤ ∏ _q ∈ C, B chargedMin :=
        prod_le_prod (fun q hq => MersenneTail.weight_nonneg (hQ q (hC q hq).1).1.two_le)
          (fun q hq => B_anti hcharged (hbound q (hC q hq).1 (hC q hq).2.1 (hC q hq).2.2))
      _ = B chargedMin ^ C.card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ (MersenneTail.one_le_weight hcharged) hCcard
  have hMp : ∏ q ∈ M, B q ≤ MersenneTail.upper (mersenneCutoff N) :=
    MersenneTail.large_mersenne_product_le M (hN.trans' (by decide) |>.trans (le_mersenneCutoff N))
      (fun q hq => by
        obtain ⟨hr, hq1, hq3⟩ := hM q hq
        obtain ⟨hp, hqN⟩ := hQ q hr
        obtain ⟨k, hk⟩ := hmersenne q hr hq1 hq3
        exact ⟨mersenneCutoff_le hN hqN hp hk, hp, k, hk⟩)
  have hsplit1 : (∏ q ∈ A, B q) * (∏ q ∈ T, B q) = ∏ q ∈ R, B q := by
    simpa only [A, T, not_ne_iff] using prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1) B
  have hsplit2 : (∏ q ∈ C, B q) * (∏ q ∈ M, B q) = ∏ q ∈ T, B q :=
    prod_filter_mul_prod_filter_not T (fun q => 3 ∣ q + 1) B
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have hpO : 0 ≤ ∏ c ∈ O, B (parentMin c) :=
    prod_nonneg fun c hc => MersenneTail.weight_nonneg (hparent c hc)
  have hpC : 0 ≤ ∏ q ∈ C, B q :=
    prod_nonneg fun q hq => MersenneTail.weight_nonneg (hQ q (hC q hq).1).1.two_le
  have hpM : 0 ≤ ∏ q ∈ M, B q :=
    prod_nonneg fun q hq => MersenneTail.weight_nonneg (hQ q (hM q hq).1).1.two_le
  have hc : 0 ≤ B chargedMin := MersenneTail.weight_nonneg hcharged
  exact mul_le_mul (mul_le_mul hAp hCp hpC hpO) hMp hpM (mul_nonneg hpO (pow_nonneg hc _))

/-- An optional terminal seed is paid at its singleton weight. -/
theorem path_weights_le {Q : Finset ℕ} {g : ℕ → ℕ} {seed : Option ℕ}
    (hQ : ∀ q ∈ Q, 2 ≤ q)
    (hg : ∀ q ∈ Q, g q ∈ Q → 2 * g q ≤ q + 1)
    (hinj : ∀ q ∈ Q, ∀ r ∈ Q, g q ∈ Q → g q = g r → q = r)
    (hseed : ∀ r, seed = some r → r ∈ Q ∧ ∀ q ∈ Q, g q ≠ r) :
    ∏ q ∈ Q, W q ≤
      (seed.elim 1 W) * ∏ q ∈ (Q.filter (fun q => g q ∉ Q)).filter (fun q => seed ≠ some q), B q := by
  classical
  have hpos : ∀ q ∈ Q, 0 < q := fun q hq => zero_lt_two.trans_le (hQ q hq)
  have hlt : ∀ q ∈ Q, g q ∈ Q → g q < q := fun q hq hgq => by
    have := hg q hq hgq
    have := hQ (g q) hgq
    omega
  have hs : ∀ q ∈ Q, g q ∈ Q → W (g q) * B q ≤ B (g q) :=
    fun q hq hgq => B_step (hQ (g q) hgq) (hg q hq hgq)
  have hw : ∀ q ∈ Q, W q ≤ B q := fun q hq => one_add_le_B (hQ q hq)
  cases seed with
  | none =>
    simpa using path_bound g B Q.card Q rfl hpos hlt hinj hw hs
  | some r =>
    obtain ⟨hr, hnever⟩ := hseed r rfl
    have hb := terminal_root_weight hr hnever hpos hlt hinj hw hs
    have heq : (Q.filter (fun q => g q ∉ Q)).filter (fun q => some r ≠ some q) =
        (Q.filter (fun q => g q ∉ Q)).erase r := by
      ext q
      simp [ne_comm, and_comm]
    rw [heq]
    exact hb

end OMA.Erdos1052E5

/- A forced seed can pay for its whole set of known children. -/

open Finset
open scoped BigOperators

namespace OMA.Erdos1052SeedCutoff

open OMA.Erdos1052E5 (path_weights_le root_weights_le mersenneCutoff)

local notation "B" => OMA.MersenneTail.weight
local notation "W" => fun q : ℕ => 1 + 1 / (q : ℚ)

/-- Removing the seed also removes the need to bound paths into any of its
known children. Source uniqueness rules out all such paths in the remainder. -/
theorem remaining_weight_after_seed {Q O D : Finset ℕ} {g parentMin : ℕ → ℕ}
    {seed N chargedMin budget : ℕ} (hN : 5 ≤ N) (hc : 2 ≤ chargedMin)
    (hq : ∀ q ∈ Q, q.Prime ∧ N ≤ q) (hs : seed ∈ Q)
    (hnever : ∀ q ∈ Q, g q ≠ seed)
    (hstep : ∀ q ∈ Q, g q ∈ Q → 2 * g q ≤ q + 1)
    (hdvd : ∀ q ∈ Q, g q ∣ q + 1)
    (hunique : ∀ c ∈ D, ∀ q ∈ Q, c ∣ q + 1 → q = seed)
    (hinj : ∀ q ∈ Q, ∀ r ∈ Q, g q ≠ 1 → g q = g r → q = r)
    (hanchor : ∀ q ∈ Q, g q ∉ Q → g q ≠ 1 →
      g q ∈ O ∧ parentMin (g q) ≤ q)
    (hparent : ∀ c ∈ O, 2 ≤ parentMin c)
    (hcharge : ∀ q ∈ Q, q ≠ seed → g q ∉ Q → g q = 1 →
      3 ∣ q + 1 → chargedMin ≤ q)
    (hcard : (Q.filter (fun q => q ≠ seed ∧ g q = 1 ∧ 3 ∣ q + 1)).card ≤ budget)
    (hmersenne : ∀ q ∈ Q, g q = 1 → ¬ 3 ∣ q + 1 → ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Q, W q ≤ W seed *
      ((∏ c ∈ O \ D, B (parentMin c)) *
        B chargedMin ^ budget * MersenneTail.upper (mersenneCutoff N)) := by
  classical
  let R := (Q.filter (fun q => g q ∉ Q)).filter (fun q => q ≠ seed)
  have hR : ∀ q ∈ R, q ∈ Q ∧ g q ∉ Q ∧ q ≠ seed := by
    intro q hq
    obtain ⟨hroot, hns⟩ := mem_filter.mp hq
    obtain ⟨hmem, hchild⟩ := mem_filter.mp hroot
    exact ⟨hmem, hchild, hns⟩
  have hpath : ∏ q ∈ Q, W q ≤ W seed * ∏ q ∈ R, B q := by
    have hEq : (Q.filter (fun q => g q ∉ Q)).filter (fun q => some seed ≠ some q) = R := by
      ext q
      simp [R, ne_comm]
    have hb := path_weights_le (Q := Q) (g := g) (seed := some seed)
      (fun q hq' => (hq q hq').1.two_le) hstep
      (fun q hq' r hr hg he =>
        hinj q hq' r hr (fun h => Nat.not_prime_one (h ▸ (hq (g q) hg).1)) he)
      (fun r hr => by
        simp only [Option.some.injEq] at hr
        subst r
        exact ⟨hs, hnever⟩)
    rw [hEq] at hb
    exact hb
  have hRanchor : ∀ q ∈ R, g q ≠ 1 → g q ∈ O \ D ∧ parentMin (g q) ≤ q := by
    intro q hq' hg
    obtain ⟨hqQ, hgQ, hqs⟩ := hR q hq'
    obtain ⟨hO, hle⟩ := hanchor q hqQ hgQ hg
    refine ⟨mem_sdiff.mpr ⟨hO, ?_⟩, hle⟩
    exact fun hD => hqs (hunique (g q) hD q hqQ (hdvd q hqQ))
  have hRcharge : ∀ q ∈ R, g q = 1 → 3 ∣ q + 1 → chargedMin ≤ q := by
    intro q hq' hg h3
    obtain ⟨hqQ, hgQ, hqs⟩ := hR q hq'
    exact hcharge q hqQ hqs hgQ hg h3
  have hRcard : (R.filter (fun q => g q = 1 ∧ 3 ∣ q + 1)).card ≤ budget := by
    refine (card_le_card ?_).trans hcard
    intro q hq'
    obtain ⟨hroot, hp⟩ := mem_filter.mp hq'
    exact mem_filter.mpr ⟨(hR q hroot).1, (hR q hroot).2.2, hp⟩
  have hroots := root_weights_le (R := R) (O := O \ D) (g := g) hN hc
    (fun q hq' => hq q (hR q hq').1) hRanchor
    (fun q hq' r hr => hinj q (hR q hq').1 r (hR r hr).1)
    (fun c hc' => hparent c (mem_sdiff.mp hc').1)
    hRcharge hRcard (fun q hq' => hmersenne q (hR q hq').1)
  exact hpath.trans (mul_le_mul_of_nonneg_left hroots (by positivity))

end OMA.Erdos1052SeedCutoff

#print axioms OMA.Erdos1052SeedCutoff.remaining_weight_after_seed
#print axioms OMA.MersenneTail.large_mersenne_product_le_split
