import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Soundness of the exponent-five search for Erdős #1052

The theorem `OMA.Erdos1052E5.checked_replay_sound` rejects a state when its
Boolean search replay succeeds and its listed subproblems have been proved.
The numerical replay and its subproblems are inputs to this module.
-/

section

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

end

section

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

end

section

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

end

section

/- Balance and search-state facts for the branch with the sole repeated odd prime `3^5`. -/

namespace OMA.Erdos1052E5

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow two_dvd_of_isUnitaryPerfect
    exists_prime_mod3 two_mul_le)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  h3P : 3 ∉ P
  s2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ m + 1 → c ∈ P
  s4 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1
  s5 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ 2 ^ m + 1
  led : (∏ p ∈ P, (p + 1)).factorization 3 = 5
  hm : 96 ≤ m
  ha : 1048576 ∣ m


/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem seed_product_mod_three {m : ℕ} (hm : 2 ∣ m) : (2 ^ m + 1) % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hm
  have hp : (2 ^ (2 * k)) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  rw [Nat.add_mod, hp]

theorem balance_ledger {P : Finset ℕ} {m : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (hm : 2 ∣ m)
    (E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 243 * ∏ p ∈ P, p) :
    (∏ p ∈ P, (p + 1)).factorization 3 = 5 := by
  have hp3 : Nat.Prime 3 := by decide
  have hl0 : ¬ 3 ∣ 2 ^ m + 1 := fun h => by
    have hmod := Nat.mod_eq_zero_of_dvd h
    rw [seed_product_mod_three hm] at hmod
    contradiction
  have hp0 : ¬ 3 ∣ ∏ p ∈ P, p := by
    intro h
    obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff hp3.prime _).mp h
    have he := (Nat.prime_dvd_prime_iff_eq hp3 (hP p hp).1).mp hpd
    exact h3P (he ▸ hp)
  have h2f : (2 ^ (m + 1) : ℕ).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hd := hp3.dvd_of_dvd_pow h
    norm_num at hd
  have h243 : (243 : ℕ).factorization 3 = 5 := Nat.factorization_pow_self (n := 5) hp3
  have h244 : (244 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h := congrArg (fun n : ℕ => n.factorization 3) E
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun p _ => by omega),
    Nat.factorization_mul (by positivity) (by decide),
    Nat.factorization_mul (by positivity)
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero),
    Nat.factorization_mul (by positivity) (by decide)] at h
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hl0,
    Nat.factorization_eq_zero_of_not_dvd hp0, h2f, h243, h244, zero_add, add_zero] using h

theorem Ctx.led_six {P : Finset ℕ} {m : ℕ} (C : Ctx P m) :
    ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := by
  rw [(by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.mpr
    fun p _ => by omega), C.led]
  decide

theorem Ctx.seed_exists {P : Finset ℕ} {m : ℕ} (C : Ctx P m) :
    ∃ q ∈ P, q ∣ 2 ^ m + 1 ∧ q % 3 = 2 := by
  have hm2 : 2 ∣ m := (by decide : 2 ∣ 1048576).trans C.ha
  obtain ⟨q, hq, hqd, hq2⟩ := exists_prime_mod3 _ (seed_product_mod_three hm2)
  have hq_ne : q ≠ 2 := by
    rintro rfl
    have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by have := C.hm; omega)
    have h2one := (Nat.dvd_add_right h2m : 2 ∣ 2 ^ m + 1 ↔ 2 ∣ 1).mp hqd
    norm_num at h2one
  exact ⟨q, C.s2 q hq hq_ne (by omega) hqd, hqd, hq2⟩

theorem prime_of_dvd_244 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 244) :
    q = 61 := by
  change q ∣ 2 ^ 2 * 61 at hd
  rcases (hq.dvd_mul).mp hd with hl | hr
  · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow hl))).elim
  · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hr

theorem Ctx.source {P : Finset ℕ} {m c : ℕ} (C : Ctx P m) (hc : c ∈ P)
    (hc61 : c ≠ 61) : c ∣ 2 ^ m + 1 ∨ ∃ q ∈ P, c ∣ q + 1 := by
  have hcp := (C.hP c hc).1
  have hcd := (Finset.dvd_prod_of_mem (fun p => p) hc).mul_left (2 ^ (m + 1) * 243)
  rw [← C.E] at hcd
  rcases hcp.dvd_mul.mp hcd with h | h
  · rcases hcp.dvd_mul.mp h with h | h
    · exact Or.inl h
    · exfalso; exact hc61 (prime_of_dvd_244 hcp (C.hP c hc).2 h)
  · exact Or.inr ((Prime.dvd_finsetProd_iff hcp.prime _).mp h)

theorem Ctx.exists_required_parent {P : Finset ℕ} {m c : ℕ} (C : Ctx P m)
    (hc : c ∈ P) (hc61 : c ≠ 61) (hn : ¬ c ∣ 2 ^ m + 1) :
    ∃ q ∈ P, c ∣ q + 1 := (C.source hc hc61).resolve_left hn

theorem Ctx.parent_size {P : Finset ℕ} {m c q : ℕ} (C : Ctx P m) (hc : c ∈ P)
    (hq : q ∈ P) (hd : c ∣ q + 1) : 2 * c ≤ q + 1 :=
  two_mul_le (C.hP c hc).1 (C.hP c hc).2 (C.hP q hq).1 (C.hP q hq).2 hd

/-- The unused exponent of 3 in the balance equation. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if S % 243 == 0 then 0 else if S % 81 == 0 then 1 else if S % 27 == 0 then 2
  else if S % 9 == 0 then 3 else if S % 3 == 0 then 4 else 5

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

theorem ledgerLeftA_eq {S : ℕ} (hS : S ≠ 0) :
    ledgerLeftA S = 5 - S.factorization 3 := by
  have hp : Nat.Prime 3 := by decide
  have hpD (k : ℕ) : S % (3 ^ k) = 0 ↔ k ≤ S.factorization 3 :=
    Nat.dvd_iff_mod_eq_zero.symm.trans (hp.pow_dvd_iff_le_factorization hS)
  simp only [ledgerLeftA, beq_iff_eq]
  change
    (if S % (3 ^ 5) = 0 then 0 else if S % (3 ^ 4) = 0 then 1
      else if S % (3 ^ 3) = 0 then 2 else if S % (3 ^ 2) = 0 then 3
      else if S % (3 ^ 1) = 0 then 4 else 5) = 5 - S.factorization 3
  simp only [hpD]
  split_ifs <;> omega

theorem Ctx.budget {P : Finset ℕ} {m : ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∑ q ∈ T, (q + 1).factorization 3) ≤ ledgerLeft X := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  have hS : succProd X ≠ 0 := by
    unfold succProd
    exact (List.prod_pos fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x).ne'
  have hTpos : (∏ q ∈ T, (q + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  have hPpos : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hD := prod_mul_dvd hXP hXn hT hTX
  have hLE := (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hTpos hS) hPpos).mpr hD
  have h3 := hLE 3 (by decide)
  rw [Nat.factorization_mul hTpos hS, Finsupp.add_apply,
    Nat.factorization_prod_apply (g := fun q => q + 1) (fun q _ => Nat.succ_ne_zero q), C.led] at h3
  rw [ledgerLeft, ledgerLeftA_eq hS]
  omega

theorem Ctx.of_unitary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (ha : 1048576 ∣ padicValNat 2 n) :
    Ctx ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))) (padicValNat 2 n) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have hpos : 0 < padicValNat 2 n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect h)
  have hm2 : 2 ∣ padicValNat 2 n := (by decide : 2 ∣ 1048576).trans ha
  have hm : 96 ≤ padicValNat 2 n := (by decide : 96 ≤ 1048576).trans (Nat.le_of_dvd hpos ha)
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h61d : 61 ∣ 1 + 3 ^ 5 := by decide
  obtain ⟨S1, S2, S3, S4, S5, S6, -, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by decide)) E
  refine ⟨hP, E, ?_, ?_, ?_, ?_, h3P, ?_, ?_, ?_, balance_ledger hP h3P hm2 E, hm, ha⟩
  · exact fun c hc hc2 hc3 => S1 c hc hc2 (hn3 hc3)
  · exact fun c hc hc2 hc3 => S3 c hc hc2 (hn3 hc3)
  · exact fun c hc hc2 hc3 => S6 c hc hc2 (hn3 hc3)
  · exact S8 61 (by decide) (by decide) (by decide) h61d
  · exact fun c hc hc2 hc3 => S2 c hc hc2 (hn3 hc3)
  · exact fun c hc hc2 hc3 => S4 c hc hc2 (hn3 hc3)
  · exact fun c hc hc2 hc3 => S5 c hc hc2 (hn3 hc3)

theorem Ctx.mem61 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : 61 ∈ P :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.S_mem C.hP
    (prime_dvd_prime_pow (z := 3) (e := 5) (by decide)) C.E
    (by decide) (by decide) (by decide) (((by decide : 61 ∣ 244).mul_left _).mul_right _)

theorem Ctx.mem31 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : 31 ∈ P :=
  C.s1 31 (by decide) (by decide) (by decide) 61 C.mem61 (by decide)

theorem Ctx.initial {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P [31, 61] [3] 3 := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact C.mem31
    · exact C.mem61
  · intro y hy
    rw [List.mem_singleton.mp hy]
    exact C.h3P
  · intro p hp hlt
    have h := (C.hP p hp).1.two_le
    have hne := (C.hP p hp).2
    omega

end OMA.Erdos1052E5

end

section

/- A complete finite-window enumeration of the next simple primes.
The enumeration and its core soundness proof adapt the sibling proof by @aroth01.
-/

namespace OMA.Erdos1052E5

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 157, 337].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 157, 337], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

/-- The remaining exponent of 3 among unselected terms, given the selected product. -/
def budgetA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0
  else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1
  else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2
  else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3
  else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

def budget (X : List ℕ) : ℕ := budgetA (succProd X)

/-- A seed is outstanding if no open selected prime passes its eligibility test. -/
def outstanding (seed : ℕ → Bool) (X : List ℕ) : Bool := !(opens X).any seed

def candsA (seed : ℕ → Bool) (out : Bool) (O : List ℕ) (B N : ℕ) : List ℕ :=
  (List.range (B + 1)).flatMap fun j =>
    ((subProdsLe (N / 3 ^ j) O).map fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1).filter fun q =>
        Nat.blt (q + 1) (2 * N) && (!(out && j == B) || seed q)

def cands (seed : ℕ → Bool) (X : List ℕ) (N : ℕ) : List ℕ :=
  candsA seed (outstanding seed X) (opens X) (budget X) N

theorem six_dvd_charge_iff {S : ℕ} (hS : S ≠ 0) (j : ℕ) :
    3 ^ 6 ∣ 3 ^ j * S ↔ 6 ≤ j + S.factorization 3 := by
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity),
    Nat.factorization_mul (by positivity) hS, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, Nat.prime_three.factorization_self, nsmul_eq_mul, mul_one]
  norm_cast

theorem budgetA_eq {S : ℕ} (hS : S ≠ 0) (hS6 : ¬ 3 ^ 6 ∣ S) :
    budgetA S = 5 - S.factorization 3 := by
  have hS5 : S.factorization 3 ≤ 5 := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hS] at hS6
    omega
  have hmod (j : ℕ) : (3 ^ j * S) % 3 ^ 6 = 0 ↔ 6 ≤ j + S.factorization 3 := by
    rw [← Nat.dvd_iff_mod_eq_zero, six_dvd_charge_iff hS]
  unfold budgetA
  simp only [beq_iff_eq, hmod]
  split_ifs <;> omega

theorem succProd_pos (X : List ℕ) : 0 < succProd X := by
  unfold succProd
  exact List.prod_pos (fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact Nat.succ_pos x)

theorem budget_eq {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) : budget X = 5 - (succProd X).factorization 3 := by
  have hdiv := prod_mul_dvd h.1 h.2.1 (T := ∅) (Finset.empty_subset P) (by simp)
  rw [Finset.prod_empty, one_mul] at hdiv
  exact budgetA_eq (succProd_pos X).ne' (fun hm => C.led_six (hm.trans hdiv))

theorem charge_le_budget {m : ℕ} {P : Finset ℕ} {X Y : List ℕ} {N j : ℕ}
    (C : Ctx P m) (h : St P X Y N)
    (hj : 3 ^ j * succProd X ∣ ∏ p ∈ P, (p + 1)) : j ≤ budget X := by
  have hN : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h6 => C.led_six (h6.trans hj)
  rw [six_dvd_charge_iff (succProd_pos X).ne'] at hN
  rw [budget_eq C h]
  omega

theorem seed_outside {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) {seed : ℕ → Bool} (seedSound : ∀ r, seed r = true → r % 3 = 2)
    (hasSeed : ∃ r ∈ P, r ∣ 2 ^ m + 1 ∧ seed r = true)
    (hout : outstanding seed X = true) :
    ∃ r ∈ P, r ∉ X ∧ seed r = true ∧ 3 ∣ r + 1 := by
  obtain ⟨r, hrP, hrDiv, hrseed⟩ := hasSeed
  have hrmod := seedSound r hrseed
  refine ⟨r, hrP, ?_, hrseed, ⟨(r + 1) / 3, by omega⟩⟩
  intro hrX
  have hrO := mem_opens hrX (by omega)
    (fun x hx => C.s4 r (C.hP r hrP).1 (C.hP r hrP).2 (by omega) hrDiv x (h.1 x hx))
  have htrue : (opens X).any seed = true := List.any_eq_true.mpr ⟨r, hrO, hrseed⟩
  simp [outstanding, htrue] at hout

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {seed : ℕ → Bool}
    (seedSound : ∀ r, seed r = true → r % 3 = 2)
    (hasSeed : ∃ r ∈ P, r ∣ 2 ^ m + 1 ∧ seed r = true)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands seed X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hst : St P X Y N := ⟨hXP, hXn, hY, hcl⟩
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hstep := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
    (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
  rw [Finset.prod_singleton] at hstep
  have hjL : j ≤ budget X :=
    charge_le_budget C hst ((Nat.mul_dvd_mul_right hjdvd _).trans hstep)
  have hseed : outstanding seed X = true → j = budget X → seed p = true := by
    intro hout hEq
    obtain ⟨r, hrP, hrX, hrseed, hr3⟩ := seed_outside C hst seedSound hasSeed hout
    by_contra hn
    have hpr : p ≠ r := fun eq => hn (eq ▸ hrseed)
    have ht : ({p, r} : Finset ℕ) ⊆ P := by simpa [Finset.insert_subset_iff] using And.intro hp hrP
    have hTP : ∀ q ∈ ({p, r} : Finset ℕ), q ∉ X := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hpX
      · exact hrX
    have hstep' := prod_mul_dvd hXP hXn ht hTP
    rw [Finset.prod_pair hpr] at hstep'
    have hd : 3 ^ (j + 1) ∣ (p + 1) * (r + 1) := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul hjdvd hr3
    have hB := charge_le_budget C hst ((Nat.mul_dvd_mul_right hd _).trans hstep')
    omega
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), List.mem_filter.mpr ⟨
      List.mem_map.mpr ⟨d, hmem, hv⟩, ?_⟩⟩
    simp only [Bool.and_eq_true, Nat.blt_eq, hpN', true_and, Bool.or_eq_true]
    by_cases hout : outstanding seed X = true
    · by_cases hj : j = budget X
      · exact Or.inr (hseed hout hj)
      · exact Or.inl (by simp [hj])
    · exact Or.inl (by simp [Bool.eq_false_of_not_eq_true hout])
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {seed : ℕ → Bool}
    (seedSound : ∀ r, seed r = true → r % 3 = 2)
    (hasSeed : ∃ r ∈ P, r ∣ 2 ^ m + 1 ∧ seed r = true)
    {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N)
    (hchk : ∀ v ∈ cands seed X N, dead X Y v = false → N' ≤ v) : St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C seedSound hasSeed h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

end OMA.Erdos1052E5

end

section

/- Reflect a finite prime enumeration through its checked arithmetic cuts. -/

namespace OMA.Erdos1052E5

def seedEligible (q : ℕ) : Bool :=
  Nat.ble 1000000000 q && q % 3 == 2 && q % 4194304 == 1

def firstSeed (n : ℕ) : ℕ :=
  4194305 + 12582912 * ((max n 1000000000 - 4194305 + 12582911) / 12582912)

def nextMersenne (n : ℕ) : ℕ :=
  if n ≤ 7 then 7 else if n ≤ 31 then 31 else if n ≤ 127 then 127
  else if n ≤ 8191 then 8191 else if n ≤ 131071 then 131071
  else if n ≤ 524287 then 524287 else if n ≤ 2147483647 then 2147483647 else n

def parentMin (q n b : ℕ) : ℕ :=
  let k := n / (2*q) + 1
  let k := if b == 0 then k + (q % 3 + 3 - k % 3) % 3 else k
  (2*q) * k - 1

def candidateMin (l : List ℕ) (n : ℕ) (ok : ℕ → Bool) : ℕ :=
  (l.filter ok).foldl min (2 * n - 1)

def liveCandidates (X Y : List ℕ) (N : ℕ) : List ℕ :=
  (cands seedEligible X N).filter (fun q => !(q == 0 || memB q X || memB q Y || comp q))

def lowCut (X : List ℕ) (n : ℕ) (l : Option (List ℕ)) : Bool :=
  if n < 5 then false else
  let o := opens X
  let b := budget X
  let reserve := outstanding seedEligible X
  let k := b - (if reserve then 1 else 0)
  let m := nextMersenne n
  let r := if reserve then firstSeed n else 1
  let a1 := if reserve then r+1 else 1
  let w := match l with
    | none => n
    | some cs => candidateMin cs n fun q => q % 3 == 2
  let p := o.map fun c =>
    match l with
    | none => parentMin c n b
    | some cs => max (parentMin c n b) (candidateMin cs n fun q => (q+1)%c == 0)
  Nat.blt
    ((2^96+1) * 244 * succProd X * a1 * (w+1)^k * (3*(m+1)) * (p.map (·+1)).prod)
    (2*2^96 * 243 * X.prod * r * (w-1)^k * (3*(m+1)-8) * (p.map (·-1)).prod)

def ledgerCut (X : List ℕ) : Bool :=
  succProd X % 729 == 0 || (outstanding seedEligible X && budget X == 0)

inductive ReplayTree
  | up
  | low
  | ledger
  | windowLow
  | advance (child : ReplayTree)
  | split (q : ℕ) (yes no : ReplayTree)
  | hole (i : ℕ)

abbrev Hole := List ℕ × List ℕ × ℕ

def replay (holes : List Hole) : ReplayTree → List ℕ → List ℕ → ℕ → Bool
  | .up, X, _, _ => upOk X
  | .low, X, _, N => lowCut X N none
  | .ledger, X, _, _ => ledgerCut X
  | .windowLow, X, Y, N => lowCut X N (some (liveCandidates X Y N))
  | .advance t, X, Y, N =>
      (liveCandidates X Y N).isEmpty && replay holes t X Y (2*N-1)
  | .split q t f, X, Y, N =>
      (minOpt (liveCandidates X Y N) == some q) &&
       replay holes t (q :: X) Y q && replay holes f X (q :: Y) q
  | .hole i, X, Y, N => holes[i]? == some (X, Y, N)

theorem liveCandidates_iff {X Y : List ℕ} {N q : ℕ} :
    q ∈ liveCandidates X Y N ↔ q ∈ cands seedEligible X N ∧ dead X Y q = false := by
  simp only [liveCandidates, List.mem_filter, Bool.not_eq_true']
  simp only [dead, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem seedEligible_mod_three {q : ℕ} (h : seedEligible q = true) : q % 3 = 2 := by
  simp only [seedEligible, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem candidate_lt {X : List ℕ} {N q : ℕ} (h : q ∈ cands seedEligible X N) : q + 1 < 2 * N := by
  unfold cands candsA at h
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
  have hf := (List.mem_filter.mp hj).2
  simp only [Bool.and_eq_true, Nat.blt_eq] at hf
  exact hf.1

theorem live_not_selected {X Y : List ℕ} {N q : ℕ} (h : q ∈ liveCandidates X Y N) :
    q ≠ 0 ∧ q ∉ X := by
  have hd := (liveCandidates_iff.mp h).2
  simp only [dead, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hd
  refine ⟨hd.1.1.1, ?_⟩
  intro hm
  rw [(memB_iff q X).mpr hm] at hd
  simp at hd

theorem replay_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hseed : ∃ q ∈ P, q ∣ 2 ^ m + 1 ∧ seedEligible q = true)
    (ledgerSound : ∀ {X Y N}, St P X Y N → ledgerCut X = true → False)
    (lowSound : ∀ {X Y N}, St P X Y N → lowCut X N none = true → False)
    (windowLowSound : ∀ {X Y N}, St P X Y N →
      lowCut X N (some (liveCandidates X Y N)) = true → False)
    (holes : List Hole) (holeSound : ∀ {X Y N}, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ (t : ReplayTree) {X Y N}, 1 ≤ N → replay holes t X Y N = true → St P X Y N → False
  | .up, _, _, _, _, h, hs => up_kill C hs h
  | .low, _, _, _, _, h, hs => lowSound hs h
  | .ledger, _, _, _, _, h, hs => ledgerSound hs h
  | .windowLow, _, _, _, _, h, hs => windowLowSound hs h
  | .advance child, X, Y, N, hn, h, hs => by
    simp only [replay, Bool.and_eq_true] at h
    obtain ⟨he, hc⟩ := h
    have hNext : St P X Y (2*N-1) := extend C (fun _ => seedEligible_mod_three) hseed hs (by omega) (by
      intro q hq hd
      have hl := liveCandidates_iff.mpr ⟨hq,hd⟩
      cases hh : liveCandidates X Y N with
      | nil => simp [hh] at hl
      | cons a l => simp [hh] at he)
    exact replay_sound C hseed @ledgerSound @lowSound @windowLowSound holes @holeSound
      child (by omega) hc hNext
  | .split q yes no, X, Y, N, hn, h, hs => by
    simp only [replay, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hmin, hyes⟩, hno⟩ := h
    obtain ⟨hql, hminq⟩ := minOpt_some _ _ hmin
    obtain ⟨hq0, hqX⟩ := live_not_selected hql
    have hqN : q < 2 * N := by
      have := candidate_lt (liveCandidates_iff.mp hql).1
      omega
    have hNext : St P X Y q := extend C (fun _ => seedEligible_mod_three) hseed hs hqN
      (fun r hr hd => hminq r (liveCandidates_iff.mpr ⟨hr, hd⟩))
    by_cases hqP : q ∈ P
    · exact replay_sound C hseed @ledgerSound @lowSound @windowLowSound holes @holeSound
        yes (by omega) hyes (incl hNext hqP hqX)
    · exact replay_sound C hseed @ledgerSound @lowSound @windowLowSound holes @holeSound
        no (by omega) hno (excl hNext hqP)
  | .hole i, X, Y, N, _, h, hs => by
    simp only [replay, beq_iff_eq] at h
    exact holeSound (List.mem_of_getElem? h) hs

end OMA.Erdos1052E5

end

section

/- Arithmetic for the first admissible prime in two residue classes. -/

namespace OMA.Erdos1052E5

theorem le_firstSeed (n : ℕ) : n ≤ firstSeed n := by
  unfold firstSeed
  have h := Nat.le_max_left n 1000000000
  have h' := Nat.le_max_right n 1000000000
  omega

theorem firstSeed_le {n q : ℕ} (hn : n ≤ q) (hmin : 1000000000 ≤ q)
    (h3 : q % 3 = 2) (hmod : q % 4194304 = 1) : firstSeed n ≤ q := by
  unfold firstSeed
  have hne : max n 1000000000 ≤ q := max_le hn hmin
  have hg := Nat.le_max_right n 1000000000
  omega

theorem le_parentMin {p n b : ℕ} (hp : 0 < p) : n ≤ parentMin p n b := by
  let k := n / (2*p) + 1
  have hpos : 0 < 2*p := by omega
  have hk : n / (2*p) < k := by simp [k]
  have hbase := (Nat.div_lt_iff_lt_mul hpos).1 hk
  rw [Nat.mul_comm] at hbase
  unfold parentMin
  change n ≤ 2*p * (if b == 0 then k + (p % 3 + 3 - k % 3) % 3 else k) - 1
  split
  · have hmul := Nat.mul_le_mul_left (2*p) (Nat.le_add_right k ((p % 3 + 3 - k % 3) % 3))
    omega
  · omega

theorem parentMin_le {p q n b : ℕ} (hp : 0 < p) (hp3 : p % 3 ≠ 0)
    (hn : n ≤ q) (hd : 2*p ∣ q+1) (hb : b = 0 → q % 3 = 1) :
    parentMin p n b ≤ q := by
  let k := n / (2*p) + 1
  obtain ⟨t, ht⟩ := hd
  have hpos : 0 < 2*p := by omega
  have hmul : n < t * (2*p) := by rw [Nat.mul_comm t]; omega
  have hkt : k ≤ t := by have := (Nat.div_lt_iff_lt_mul hpos).2 hmul; omega
  unfold parentMin
  change (2*p) * (if b == 0 then k + (p % 3 + 3 - k % 3) % 3 else k) - 1 ≤ q
  split
  · rename_i he
    have hz := hb (beq_iff_eq.mp he)
    have hcongr : (2 * p * t) % 3 = 2 := by rw [← ht]; omega
    rw [Nat.mul_mod (2*p) t, Nat.mul_mod 2 p] at hcongr
    have hrel : t % 3 = p % 3 := by
      generalize hpr : p % 3 = r at hp3 hcongr ⊢
      generalize htr : t % 3 = s at hcongr ⊢
      have hr : r < 3 := hpr ▸ Nat.mod_lt _ (by decide)
      have hs : s < 3 := htr ▸ Nat.mod_lt _ (by decide)
      interval_cases r <;> interval_cases s <;> norm_num at *
    have hrem : (t-k)%3 = (p%3 + 3 - k%3)%3 := by omega
    have hsmall := Nat.mod_le (t-k) 3
    have hceil : k + (p % 3 + 3 - k % 3) % 3 ≤ t := by omega
    have htotal := Nat.mul_le_mul_left (2*p) hceil
    omega
  · have htotal := Nat.mul_le_mul_left (2*p) hkt
    omega

end OMA.Erdos1052E5

end

section

/- Apply the verified path envelope to a partially enumerated state. -/

open Finset
open scoped BigOperators

namespace OMA.Erdos1052E5

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child two_mul_le two_pow_of_no_odd_prime)

local notation "W" => fun q : ℕ => 1 + 1 / (q : ℚ)
local notation "B" => OMA.MersenneTail.weight

theorem state_envelope {m N : ℕ} {P : Finset ℕ} {X Y : List ℕ}
    (C : Ctx P m) (st : St P X Y N) (hN : 5 ≤ N) {seed : Option ℕ}
    (hs : ∀ r, seed = some r → r ∈ P ∧ r ∉ X ∧ r ∣ 2^m+1 ∧ 3 ∣ r+1)
    {parent : ℕ → ℕ} {charged : ℕ}
    (hparent : ∀ p ∈ opens X, 2 ≤ parent p)
    (hmin : ∀ q ∈ P, q ∉ X → ∀ p ∈ opens X, p ∣ q+1 → parent p ≤ q)
    (hcharge : ∀ q ∈ P, q ∉ X → 3 ∣ q+1 → charged ≤ q)
    (hcharged : 2 ≤ charged) :
    ∏ q ∈ P.filter (fun q => q ∉ X), W q ≤
      seed.elim 1 W * ((∏ p ∈ (opens X).toFinset, B (parent p)) *
        B charged ^ (budget X - seed.isSome.toNat) * MersenneTail.upper (mersenneCutoff N)) := by
  classical
  let Q := P.filter (fun q => q ∉ X)
  have hQP : ∀ q ∈ Q, q ∈ P := fun _ hq => (mem_filter.mp hq).1
  have hQX : ∀ q ∈ Q, q ∉ X := fun _ hq => (mem_filter.mp hq).2
  have hQN : ∀ q ∈ Q, N ≤ q := fun q hq => le_of_not_gt fun h =>
    hQX q hq (st.2.2.2 q (hQP q hq) h)
  have hP3 : ∀ q ∈ P, q ≠ 3 := fun _ hp e => C.h3P (e ▸ hp)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have hgP : ∀ q ∈ P, g q ≠ 1 → (g q).Prime ∧ g q ≠ 2 ∧ g q ≠ 3 ∧ g q ∈ P := by
    intro q hq h
    obtain ⟨hp, h2, hN⟩ := (hg q).2.2.1 h
    have h3 : g q ≠ 3 := fun h3 => hN (mem_singleton.mpr h3)
    exact ⟨hp,h2,h3,C.s1 _ hp h2 h3 q hq (hg q).1⟩
  have hQprime : ∀ q ∈ Q, q.Prime := fun q hq => (C.hP q (hQP q hq)).1
  have hg1 : ∀ q ∈ Q, g q ∈ Q → g q ≠ 1 := fun q _ hq h1 =>
    Nat.not_prime_one (h1 ▸ hQprime (g q) hq)
  have hstep : ∀ q ∈ Q, g q ∈ Q → 2*g q ≤ q+1 := by
    intro q hq hgq
    exact two_mul_le (hQprime _ hgq) (C.hP _ (hQP _ hgq)).2 (hQprime _ hq)
      (C.hP _ (hQP _ hq)).2 (hg q).1
  have hinj : ∀ q ∈ Q, ∀ r ∈ Q, g q ≠ 1 → g q = g r → q = r := by
    intro q hq r hr h1 he
    obtain ⟨hp,h2,h3,-⟩ := hgP q (hQP q hq) h1
    exact C.s3 _ hp h2 h3 q (hQP q hq) r (hQP r hr) (hg q).1 (he ▸ (hg r).1)
  have hsQ : ∀ r, seed = some r → r ∈ Q ∧ ∀ q ∈ Q, g q ≠ r := by
    intro r he
    obtain ⟨hr,hrX,hrd,_⟩ := hs r he
    refine ⟨mem_filter.mpr ⟨hr,hrX⟩,fun q hq hEq => ?_⟩
    exact C.s4 r (C.hP r hr).1 (C.hP r hr).2 (hP3 r hr) hrd q (hQP q hq) (hEq ▸ (hg q).1)
  have hw := path_weights_le (seed := seed) (g := g)
    (fun q hq => (hQprime q hq).two_le) hstep
    (fun q hq r hr hgg he => hinj q hq r hr (hg1 q hq hgg) he) hsQ
  let R := (Q.filter (fun q => g q ∉ Q)).filter (fun q => seed ≠ some q)
  have hR : ∀ q ∈ R, q ∈ Q ∧ g q ∉ Q ∧ seed ≠ some q := by
    intro q hq
    obtain ⟨hq', hse⟩ := mem_filter.mp hq
    exact ⟨(mem_filter.mp hq').1,(mem_filter.mp hq').2,hse⟩
  have hopen : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := by
    intro q hq h1
    obtain ⟨hqq,hgq,_⟩ := hR q hq
    obtain ⟨hp,h2,h3,hpP⟩ := hgP q (hQP q hqq) h1
    have hpX : g q ∈ X := by
      by_contra he
      exact hgq (mem_filter.mpr ⟨hpP, he⟩)
    refine mem_opens hpX (fun he => C.hc61 q (hQP q hqq) (he ▸ (hg q).1)) ?_
    intro v hv hvd
    have he := C.s3 _ hp h2 h3 q (hQP q hqq) v (st.1 v hv) (hg q).1 hvd
    exact hQX q hqq (he ▸ hv)
  let T0 := R.filter (fun q => g q = 1 ∧ 3 ∣ q+1)
  let T := seed.elim T0 (fun r => insert r T0)
  have hT0 : ∀ q ∈ T0, q ∈ Q ∧ 3 ∣ q+1 := by
    intro q hq
    obtain ⟨hqR,_,h3⟩ := mem_filter.mp hq
    exact ⟨(hR _ hqR).1,h3⟩
  have hT : ∀ q ∈ T, q ∈ Q ∧ 3 ∣ q+1 := by
    intro q hq
    cases he : seed with
    | none => exact hT0 q (by simpa only [T,he,Option.elim_none] using hq)
    | some r =>
      have hq' : q ∈ insert r T0 := by simpa only [T,he,Option.elim_some] using hq
      rcases mem_insert.mp hq' with heq | hq'
      · subst q
        obtain ⟨hp,hx,_,h3⟩ := hs r he
        exact ⟨mem_filter.mpr ⟨hp,hx⟩,h3⟩
      · exact hT0 q hq'
  have hcard : T.card = T0.card + seed.isSome.toNat := by
    cases he : seed with
    | none => simp [T,he]
    | some r =>
      have hnot : r ∉ T0 := fun h => (hR _ (mem_filter.mp h).1).2.2 he
      simp [T,he,card_insert_of_notMem hnot,Nat.add_comm]
  have hdvd : 3 ^ T.card ∣ ∏ q ∈ T, (q+1) := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun q hq => (hT q hq).2
  have htotal := prod_mul_dvd st.1 st.2.1
    (fun q hq => hQP q (hT q hq).1) (fun q hq => hQX q (hT q hq).1)
  have hle := charge_le_budget C st ((Nat.mul_dvd_mul_right hdvd _).trans htotal)
  have hleft : T0.card ≤ budget X - seed.isSome.toNat := by omega
  have hmer : ∀ q ∈ R, g q = 1 → ¬ 3 ∣ q+1 → ∃ k, q+1=2^k := by
    intro q _ h1 h3
    apply two_pow_of_no_odd_prime
    intro p hp hp2 hpd
    have hp3 := (hg q).2.1 h1 p hp hp2 hpd
    exact h3 (mem_singleton.mp hp3 ▸ hpd)
  have hb := root_weights_le (R := R) (g := g) (N := N) (O := (opens X).toFinset)
    hN hcharged (fun q hq => ⟨hQprime q (hR q hq).1, hQN q (hR q hq).1⟩)
    (fun q hq h1 => ⟨List.mem_toFinset.mpr (hopen q hq h1),
      hmin q (hQP q (hR q hq).1) (hQX q (hR q hq).1) _ (hopen q hq h1) (hg q).1⟩)
    (fun q hq r hr => hinj q (hR q hq).1 r (hR r hr).1)
    (fun p hp => hparent p (List.mem_toFinset.mp hp))
    (fun q hq _ => hcharge q (hQP q (hR q hq).1) (hQX q (hR q hq).1)) hleft hmer
  have hseedpos : 0 ≤ seed.elim 1 W := by
    cases seed <;> simp only [Option.elim_none,Option.elim_some] <;> positivity
  exact hw.trans (mul_le_mul_of_nonneg_left hb hseedpos)

end OMA.Erdos1052E5

end

section

/- Transferring the integer cutoff comparison to a rational abundance contradiction. -/

namespace OMA.Erdos1052E5

theorem cutoff_of_rational_tail {m S Pi U V : ℕ} {w : ℚ}
    (hm : 96 ≤ m) (hPi : 0 < Pi) (hV : 0 < V)
    (hw : 0 ≤ w) (hupper : w ≤ ((S : ℚ) / Pi) * ((U : ℚ) / V))
    (hbalance : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * w = 2)
    (hnum : (2 ^ 96 + 1) * 244 * S * U < 2 * 2 ^ 96 * 243 * Pi * V) : False := by
  have hPi' : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hV' : (0 : ℚ) < V := by exact_mod_cast hV
  have h96 : (0 : ℚ) < 2 ^ (96 : ℕ) := by positivity
  have hdiv : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ (96 : ℕ) :=
    one_div_le_one_div_of_le h96 (pow_le_pow_right₀ (by norm_num) hm)
  have hfac : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤
      (1 + 1 / (2 : ℚ) ^ (96 : ℕ)) * (244 / 243) := by
    apply mul_le_mul_of_nonneg_right (add_le_add_right hdiv 1)
    norm_num
  have hrat : (1 + 1 / (2 : ℚ) ^ (96 : ℕ)) * (244 / 243) *
      ((S : ℚ) / Pi * ((U : ℚ) / V)) < 2 := by
    have heq : (1 + 1 / (2 : ℚ) ^ (96 : ℕ)) * (244 / 243) *
          ((S : ℚ) / Pi * ((U : ℚ) / V)) =
        (((2 : ℚ) ^ (96 : ℕ) + 1) * 244 * (S : ℚ) * (U : ℚ)) /
          ((2 : ℚ) ^ (96 : ℕ) * 243 * (Pi : ℚ) * (V : ℚ)) := by
      field_simp
    rw [heq, div_lt_iff₀ (by positivity)]
    have hnum' : (2 ^ 96 + 1) * 244 * S * U < 2 * (2 ^ 96 * 243 * Pi * V) := by
      simpa only [Nat.mul_assoc] using hnum
    exact_mod_cast hnum'
  have hchain := mul_le_mul hfac hupper hw (by positivity : (0 : ℚ) ≤
    (1 + 1 / (2 : ℚ) ^ (96 : ℕ)) * (244 / 243))
  rw [hbalance] at hchain
  exact lt_irrefl _ (lt_of_le_of_lt hchain hrat)

theorem weight_list_ratio (ps : List ℕ) (h : ∀ p ∈ ps, 1 ≤ p) :
    (ps.map fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)).prod =
      ↑((ps.map (· + 1)).prod : ℕ) / ↑((ps.map (· - 1)).prod : ℕ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hp' : ∀ a ∈ ps, 1 ≤ a := fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons, List.prod_cons, ih hp', Nat.cast_mul, Nat.cast_add, Nat.cast_sub hp,
      Nat.cast_one]
    exact div_mul_div_comm _ _ _ _

theorem foldl_min_le_initial (us : List ℕ) (s : ℕ) : us.foldl min s ≤ s := by
  induction us generalizing s with
  | nil => simp
  | cons a t ih => exact (ih (min s a)).trans (min_le_left s a)

theorem foldl_min_le_member (us : List ℕ) {q : ℕ} (hq : q ∈ us) (s : ℕ) :
    us.foldl min s ≤ q := by
  induction us generalizing s with
  | nil => simp at hq
  | cons a t ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (foldl_min_le_initial t _).trans (min_le_right s q)
    · exact ih hq (min s a)

theorem le_foldl_min (us : List ℕ) {s lo : ℕ} (hs : lo ≤ s)
    (h : ∀ a ∈ us, lo ≤ a) : lo ≤ us.foldl min s := by
  induction us generalizing s with
  | nil => exact hs
  | cons a t ih =>
    exact ih (le_min hs (h a List.mem_cons_self)) (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem filtered_window_min_le {l : List ℕ} {ok : ℕ → Bool} {n q : ℕ}
    (hCover : q < 2 * n - 1 → q ∈ l) (hOk : ok q = true) :
    (l.filter ok).foldl min (2 * n - 1) ≤ q := by
  by_cases hq : q < 2 * n - 1
  · exact foldl_min_le_member _ (List.mem_filter.mpr ⟨hCover hq, hOk⟩) _
  · exact (foldl_min_le_initial _ _).trans (by omega)

theorem le_filtered_window_min {l : List ℕ} {ok : ℕ → Bool} {n : ℕ}
    (hn : 1 ≤ n) (h : ∀ q ∈ l, n ≤ q) : n ≤ (l.filter ok).foldl min (2 * n - 1) :=
  le_foldl_min _ (by omega) (fun q hq => h q (List.mem_filter.mp hq).1)

end OMA.Erdos1052E5

end

section

/- Convert the frontier path envelope to its integer comparison. -/

open Finset
open scoped BigOperators

namespace OMA.Erdos1052E5

local notation "W" => fun p : ℕ => 1 + 1 / (p : ℚ)
local notation "B" => MersenneTail.weight

theorem cutoff_from_state {m N U V : ℕ} {P : Finset ℕ} {X Y : List ℕ}
    (C : Ctx P m) (st : St P X Y N) (hV : 0 < V)
    (hTail : ∏ p ∈ P.filter (fun p => p ∉ X), W p ≤ (U : ℚ) / V)
    (hcut : (2 ^ 96 + 1) * 244 * succProd X * U < 2 * 2 ^ 96 * 243 * X.prod * V) :
    False := by
  classical
  have hXP := st.1
  have hn := st.2.1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hPi : 0 < X.prod := List.prod_pos hXpos
  have hEq : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [mem_filter, List.mem_toFinset]
    exact ⟨And.right, fun hp => ⟨hXP p hp, hp⟩⟩
  have hs := prod_filter_mul_prod_filter_not P (fun p => p ∈ X) W
  rw [hEq, List.prod_toFinset _ hn, weight_list X hXpos] at hs
  have hW : (0 : ℚ) ≤ ∏ p ∈ P, W p := prod_nonneg fun p _ => by positivity
  refine cutoff_of_rational_tail C.hm hPi hV hW ?_ (balance_q C) hcut
  rw [← hs]
  exact mul_le_mul_of_nonneg_left hTail (by positivity)

theorem envelope_rational_form {N r a w k : ℕ} (hN : 5 ≤ N) (hr : 0 < r)
    (hw : 2 ≤ w) (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) :
    let M := mersenneCutoff N
    let U := a * (w + 1)^k * (3 * (M + 1)) * (ps.map (·+1)).prod
    let V := r * (w - 1)^k * (3 * (M + 1) - 8) * (ps.map (·-1)).prod
    0 < V ∧
      ((a : ℚ) / r) * ((ps.map B).prod * B w ^ k * MersenneTail.upper M) =
        (U : ℚ) / V := by
  dsimp only
  have hM := le_mersenneCutoff N
  have hM8 : 8 ≤ 3 * (mersenneCutoff N + 1) := by omega
  have hM0 : 0 < 3 * (mersenneCutoff N + 1) - 8 := by omega
  have hw0 : 0 < w - 1 := by omega
  have hP0 : 0 < (ps.map (· - 1)).prod := List.prod_pos fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hps y hy
    omega
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr (pow_pos hw0 _)) hM0) hP0, ?_⟩
  have hBps := weight_list_ratio ps (fun p hp => (by decide : 1 ≤ 2).trans (hps p hp))
  change (ps.map B).prod = ↑((ps.map (· + 1)).prod : ℕ) / ↑((ps.map (· - 1)).prod : ℕ) at hBps
  rw [hBps]
  unfold MersenneTail.weight MersenneTail.upper
  push_cast [Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_sub hM8]
  rw [div_pow]
  have hA0 : (0 : ℚ) < r := by exact_mod_cast hr
  have hw' : (2 : ℚ) ≤ w := by exact_mod_cast hw
  have hW0 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
  have hM0' : (0 : ℚ) < 3 * ((mersenneCutoff N : ℚ) + 1) - 8 := by exact_mod_cast hM0
  have hP0' : (0 : ℚ) < ((ps.map (· - 1)).prod : ℕ) := by exact_mod_cast hP0
  field_simp

end OMA.Erdos1052E5

end

section

/- Every viable prime in a search window lies at or above its computed cutoff. -/

namespace OMA.Erdos1052E5

theorem le_window_candidate {seed : ℕ → Bool} {X : List ℕ} {n q : ℕ}
    (hq : q ∈ cands seed X n) (hq0 : q ≠ 0) : n ≤ q := by
  unfold cands candsA at hq
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hq
  have hmap := (List.mem_filter.mp hj).1
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hmap
  let w := 3 ^ j * d
  have hw : 0 < w := by
    by_contra! h
    have e : w = 0 := by omega
    apply hq0
    change 2 ^ (Nat.log2 (n / w) + 1) * w - 1 = 0
    simp [e]
  have hlt : n < 2 ^ (Nat.log2 (n / w) + 1) * w :=
    (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  change n ≤ 2 ^ (Nat.log2 (n / w) + 1) * w - 1
  omega

theorem le_live_window_min {seed : ℕ → Bool} {X l : List ℕ} {ok : ℕ → Bool} {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ q ∈ l, q ∈ cands seed X n ∧ q ≠ 0) :
    n ≤ (l.filter ok).foldl min (2 * n - 1) :=
  le_filtered_window_min hn (fun q hq => le_window_candidate (hL q hq).1 (hL q hq).2)

theorem live_window_min_le {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {seed : ℕ → Bool} (seedSound : ∀ r, seed r = true → r % 3 = 2)
    (hasSeed : ∃ r ∈ P, r ∣ 2 ^ m + 1 ∧ seed r = true)
    {X Y l : List ℕ} {n q : ℕ} {ok : ℕ → Bool}
    (hst : St P X Y n) (hL : ∀ r, r ∈ cands seed X n → dead X Y r = false → r ∈ l)
    (hq : q ∈ P) (hn : n ≤ q) (hqx : q ∉ X) (hok : ok q = true) :
    (l.filter ok).foldl min (2 * n - 1) ≤ q := by
  refine filtered_window_min_le (fun hlt => ?_) hok
  obtain ⟨hc, hd⟩ := cand_mem C seedSound hasSeed hst hq (by omega) (by omega) hqx
  exact hL q hc hd

end OMA.Erdos1052E5

end

section

/- Conditions for an unseen prime to be a parent at the computed lower cutoff. -/

namespace OMA.Erdos1052E5

theorem unselected_parent_data {m N : ℕ} {P : Finset ℕ} {X Y : List ℕ}
    (C : Ctx P m) (st : St P X Y N) {p q : ℕ}
    (hq : q ∈ P) (hqX : q ∉ X) (hp : p ∈ opens X) (hd : p ∣ q + 1) :
    0 < p ∧ p % 3 ≠ 0 ∧ N ≤ q ∧ 2 * p ∣ q + 1 ∧
      (budget X = 0 → q % 3 = 1) := by
  have hpP := st.1 p (List.mem_filter.mp hp).1
  have hpp := (C.hP p hpP).1
  have hqprime := (C.hP q hq).1
  have hp3 : p ≠ 3 := fun he => C.h3P (he ▸ hpP)
  have hq3 : q ≠ 3 := fun he => C.h3P (he ▸ hq)
  have hp3mod : p % 3 ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hqN : N ≤ q := le_of_not_gt (fun h => hqX (st.2.2.2 q hq h))
  have hqodd := Nat.odd_iff.mp (hqprime.odd_of_ne_two (C.hP q hq).2)
  have h2 : 2 ∣ q + 1 := ⟨(q + 1) / 2, by omega⟩
  have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
    (C.hP p hpP).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h).symm
  refine ⟨hpp.pos, hp3mod, hqN, Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd, fun hb => ?_⟩
  have h0 : q % 3 ≠ 0 := by
    intro h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqprime).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have h1 : ¬ 3 ∣ q + 1 := by
    intro h
    have hsub := prod_mul_dvd st.1 st.2.1 (T := {q}) (Finset.singleton_subset_iff.mpr hq)
      (fun r hr => (Finset.mem_singleton.mp hr) ▸ hqX)
    rw [Finset.prod_singleton] at hsub
    have hcharge := charge_le_budget (j := 1) C st
      ((Nat.mul_dvd_mul_right h (succProd X)).trans hsub)
    omega
  contrapose! h1
  exact ⟨(q + 1) / 3, by omega⟩

end OMA.Erdos1052E5

end

section

/- Certification of the search's tests for excess powers of three. -/

namespace OMA.Erdos1052E5

theorem ledger_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {seed : ℕ → Bool} (seedSound : ∀ r, seed r = true → r % 3 = 2)
    (hasSeed : ∃ r ∈ P, r ∣ 2 ^ m + 1 ∧ seed r = true)
    (hcut : ((succProd X % 729 == 0) || (outstanding seed X && budget X == 0)) = true) :
    False := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcut
  rcases hcut with hcut | ⟨hout, hzero⟩
  · have hd := prod_mul_dvd h.1 h.2.1 (T := ∅) (Finset.empty_subset P) (by simp)
    rw [Finset.prod_empty, one_mul] at hd
    exact C.led_six ((Nat.dvd_of_mod_eq_zero hcut).trans hd)
  · obtain ⟨r, hrP, hrX, -, hr3⟩ := seed_outside C h seedSound hasSeed hout
    have hd := prod_mul_dvd h.1 h.2.1 (T := {r}) (Finset.singleton_subset_iff.mpr hrP)
      (fun q hq => Finset.mem_singleton.mp hq ▸ hrX)
    rw [Finset.prod_singleton] at hd
    have hcharge := charge_le_budget (j := 1) C h
      ((Nat.mul_dvd_mul_right hr3 (succProd X)).trans hd)
    omega

end OMA.Erdos1052E5

end

section

/- A finite sieve for seed primes in the high 2-adic exponent branches. -/

namespace OMA.Erdos1052HighSeed

private theorem seed_pow_eq {a q : ℕ} (h : q ∣ 2 ^ a + 1) :
    (2 : ZMod q) ^ a = -1 := by
  have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at h0
  linear_combination h0

theorem seed_mod_eight_of_odd {a q : ℕ} (hq : q.Prime) (ha : Odd a)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := (Nat.dvd_add_right (dvd_pow_self 2 ha.pos.ne')).mp hd
    omega
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk⟩ := ha
  refine (ZMod.exists_sq_eq_neg_two_iff hq2).mp ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
  have hn := seed_pow_eq hd
  rw [← pow_add, show k + 1 + (k + 1) = a + 1 by omega, pow_succ, hn]
  ring

theorem seed_mod_four_of_even {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : Even a)
    (hd : q ∣ 2 ^ a + 1) : q % 4 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk⟩ := ha
  have hn := seed_pow_eq hd
  have hs : ((2 : ZMod q) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, show k * 2 = a by omega, hn]
  have h := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have hodd := hq.odd_of_ne_two hq2
  have := Nat.odd_iff.mp hodd
  omega

private theorem pow_two_pow_eq_neg_one_dvd {q t : ℕ} [Fact q.Prime]
    (hq2 : q ≠ 2) {x : ZMod q} (hx : x ^ (2 : ℕ) ^ t = -1) :
    (2 : ℕ) ^ (t + 1) ∣ q - 1 := by
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    obtain h0 : (2 : ZMod q) = 0 := by linear_combination -h
    have hqD : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hqD)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  have hx2 : x ^ (2 : ℕ) ^ (t + 1) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hx]
    ring
  have hxord : orderOf x = (2 : ℕ) ^ (t + 1) :=
    orderOf_eq_prime_pow (hx ▸ hne) hx2
  rw [← hxord]
  exact ZMod.orderOf_dvd_card_sub_one hx0

theorem two_pow_succ_dvd_seed_sub_one {a q t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : (2 : ℕ) ^ t ∣ a) (hd : q ∣ 2 ^ a + 1) : (2 : ℕ) ^ (t + 1) ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk⟩ := ha
  apply pow_two_pow_eq_neg_one_dvd (x := (2 : ZMod q) ^ k) hq2
  rw [← pow_mul, mul_comm, ← hk, seed_pow_eq hd]

theorem seed_mod_eight_of_four_dvd {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : 4 ∣ a) (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  obtain ⟨u, hu⟩ := two_pow_succ_dvd_seed_sub_one (t := 2) hq hq2 ha hd
  have := hq.two_le
  change q - 1 = 8 * u at hu
  omega

theorem two_pow_succ_succ_dvd_seed_sub_one {a q t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ht : 2 ≤ t) (ha : (2 : ℕ) ^ t ∣ a) (hd : q ∣ 2 ^ a + 1) :
    (2 : ℕ) ^ (t + 2) ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h4 : 4 ∣ a := (pow_dvd_pow (2 : ℕ) ht).trans ha
  have hq8 := seed_mod_eight_of_four_dvd hq hq2 h4 hd
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
  obtain ⟨u, hu⟩ := ha
  apply pow_two_pow_eq_neg_one_dvd (t := t + 1) (x := y ^ u) hq2
  rw [← pow_mul, pow_succ (2 : ℕ), ← mul_assoc, show u * 2 ^ t * 2 = 2 * a by rw [hu]; ac_rfl,
    pow_mul, pow_two, ← hy, seed_pow_eq hd]

private theorem not_seed_of_pow {q a d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : (2 : ℕ) ^ 20 ∣ a) (hd : Odd d)
    (hdpow : (2 : ZMod q) ^ (2 ^ 20 * d : ℕ) = 1) : ¬ q ∣ 2 ^ a + 1 := by
  intro hs
  obtain ⟨k, hk⟩ := ha
  have h := seed_pow_eq hs
  have hneg : (-1 : ZMod q) = 1 := calc
    -1 = ((-1 : ZMod q) ^ d) := by rw [hd.neg_one_pow]
    _ = ((2 : ZMod q) ^ a) ^ d := by rw [h]
    _ = ((2 : ZMod q) ^ (2 ^ 20 * d : ℕ)) ^ k := by rw [← pow_mul, ← pow_mul, hk]; congr 1; ac_rfl
    _ = 1 := by rw [hdpow, one_pow]
  have h2 : (2 : ZMod q) = 0 := by linear_combination -hneg
  have hD : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h2)
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hD)

private def smallDivisors : List ℕ := [5, 97, 37, 7, 17, 5, 11, 13, 1, 30059, 5, 9871, 1, 1, 281, 5, 113, 7, 1, 191, 5, 17, 1471, 19, 7, 5, 593, 2677, 11, 89, 5, 7, 179, 13, 6317, 5, 57601, 1, 7, 11, 5, 311, 19, 20771, 41, 5, 13, 1, 2917, 131, 5, 1, 7, 23, 1, 5, 653, 67, 53, 7, 5, 11, 59, 127, 3727, 5, 7, 4019, 92227, 2129, 5, 1, 11, 7, 1, 5, 23, 13709, 1, 1]

private def primeCandidates : Finset ℕ :=
  {104857601, 155189249, 167772161, 230686721, 469762049, 595591169, 645922817, 683671553, 897581057, 935329793, 985661441, 998244353}

private theorem candidateTable : ∀ j : Fin 80,
    let q := 4194304 * (3 * j.val + 1) + 1
    let d := smallDivisors[j.val]!
    q ∈ primeCandidates ∨ (d ∣ q ∧ 2 ≤ d ∧ d < q) := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
private theorem small_candidates {a q : ℕ}
    (hq : q.Prime) (hq3 : q % 3 = 2) (hqLt : q < 1000000000)
    (ha0 : a ≠ 0) (ha : (2 : ℕ) ^ 20 ∣ a) (hd : q ∣ 2 ^ a + 1) :
    q = 167772161 ∨ q = 230686721 ∨ q = 469762049 ∨ q = 595591169 ∨ q = 645922817 ∨ q = 683671553 ∨ q = 935329793 ∨ q = 985661441 ∨ q = 998244353 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := (Nat.dvd_add_right (dvd_pow_self 2 ha0)).mp hd
    omega
  have hD := two_pow_succ_succ_dvd_seed_sub_one (t := 20) hq hq2 (by decide) ha hd
  obtain ⟨k, hk⟩ := hD
  change q - 1 = 4194304 * k at hk
  have hqp := hq.pos
  have hqEq : q = 4194304 * k + 1 := by omega
  have hk3 : k % 3 = 1 := by
    have hm := congrArg (fun p : ℕ => p % 3) hqEq
    change q % 3 = (4194304 * k + 1) % 3 at hm
    rw [hq3, Nat.add_mod, Nat.mul_mod] at hm
    norm_num at hm
    have hmk : 2 = (k % 3 + 1) % 3 := hm.trans (Nat.add_mod k 1 3)
    have hlt := Nat.mod_lt k (by decide : 0 < 3)
    generalize h : k % 3 = r at hmk hlt ⊢
    interval_cases r <;> first | rfl | norm_num at hmk
  let j : Fin 80 := ⟨k / 3, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).2
    omega⟩
  have hkshape : k = 3 * j.val + 1 := by
    dsimp only [j]
    have h := Nat.div_add_mod k 3
    rw [hk3] at h
    exact h.symm
  have hqEq' : q = 4194304 * (3 * j.val + 1) + 1 :=
    hqEq.trans (congrArg (fun d : ℕ => 4194304 * d + 1) hkshape)
  have htable := candidateTable j
  dsimp only at htable
  rw [← hqEq'] at htable
  rcases htable with hm | ⟨hd', h2, hlt⟩
  · simp only [primeCandidates, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_seed_of_pow hq (by decide) ha (d := 25) (by decide) (by reduce_mod_char) hd).elim
    · exact (not_seed_of_pow hq (by decide) ha (d := 37) (by decide) (by reduce_mod_char) hd).elim
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact (not_seed_of_pow hq (by decide) ha (d := 107) (by decide) (by reduce_mod_char) hd).elim
    · norm_num
    · norm_num
    · norm_num
  · exact (Nat.not_prime_of_dvd_of_lt hd' h2 hlt hq).elim


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
theorem seed_mod_three_ge_billion {a e q : ℕ} {P : Finset ℕ}
    (ha0 : a ≠ 0) (ha : (2 : ℕ) ^ 20 ∣ a) (he : e ≤ 7)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hq3 : q % 3 = 2) (hd : q ∣ 2 ^ a + 1) : 1000000000 ≤ q := by
  by_contra! hlt
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := e) (by decide)) E
  have near := small_candidates hq hq3 hlt ha0 ha hd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := (Nat.dvd_add_right (dvd_pow_self 2 ha0)).mp hd
    omega
  have qP := S2 q hq hq2 (by simpa only [Finset.mem_singleton] using (show q ≠ 3 by omega)) hd
  have child {p r : ℕ} (hp : p ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
      (h : r ∣ p + 1) := S1 r hr hr2 (by simpa) p hp h
  have duplicate {c p r : ℕ} (hp : p ∈ P) (hr : r ∈ P) (hc : c.Prime) (hc2 : c ≠ 2)
      (hc3 : c ≠ 3) (hp' : c ∣ p + 1) (hr' : c ∣ r + 1) (hne : p ≠ r) : False :=
    hne (S3 c hc hc2 (by simpa) p hp r hr hp' hr')
  have sq {c p : ℕ} (hp : p ∈ P) (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
      (hd : c * c ∣ p + 1) : False := S6 c hc hc2 (by simpa) p hp hd
  rcases near with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have p27962027 := child qP (r := 27962027) (by norm_num) (by decide) (by decide) (by decide)
    have p7541 := child p27962027 (r := 7541) (by norm_num) (by decide) (by decide) (by decide)
    have p419 := child p7541 (r := 419) (by norm_num) (by decide) (by decide) (by decide)
    have p103 := child p27962027 (r := 103) (by norm_num) (by decide) (by decide) (by decide)
    have p13 := child p103 (r := 13) (by norm_num) (by decide) (by decide) (by decide)
    exact duplicate p419 p13 (c := 7) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · have p8677 := child qP (r := 8677) (by norm_num) (by decide) (by decide) (by decide)
    have p4339 := child p8677 (r := 4339) (by norm_num) (by decide) (by decide) (by decide)
    exact duplicate qP p4339 (c := 7) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact sq qP (c := 5) (by decide) (by decide) (by decide) (by decide)
  · have p5783 := child qP (r := 5783) (by norm_num) (by decide) (by decide) (by decide)
    have p241 := child p5783 (r := 241) (by norm_num) (by decide) (by decide) (by decide)
    exact sq p241 (c := 11) (by decide) (by decide) (by decide) (by decide)
  · have p35884601 := child qP (r := 35884601) (by norm_num) (by decide) (by decide) (by decide)
    have p153353 := child p35884601 (r := 153353) (by norm_num) (by decide) (by decide) (by decide)
    have p419 := child p153353 (r := 419) (by norm_num) (by decide) (by decide) (by decide)
    have p13 := child p35884601 (r := 13) (by norm_num) (by decide) (by decide) (by decide)
    exact duplicate p419 p13 (c := 7) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · have p37981753 := child qP (r := 37981753) (by norm_num) (by decide) (by decide) (by decide)
    have p1657 := child p37981753 (r := 1657) (by norm_num) (by decide) (by decide) (by decide)
    have p829 := child p1657 (r := 829) (by norm_num) (by decide) (by decide) (by decide)
    have p157 := child p37981753 (r := 157) (by norm_num) (by decide) (by decide) (by decide)
    have p79 := child p157 (r := 79) (by norm_num) (by decide) (by decide) (by decide)
    exact duplicate p829 p79 (c := 5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · have p22269757 := child qP (r := 22269757) (by norm_num) (by decide) (by decide) (by decide)
    exact duplicate qP p22269757 (c := 7) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · have p7853 := child qP (r := 7853) (by norm_num) (by decide) (by decide) (by decide)
    have p17 := child p7853 (r := 17) (by norm_num) (by decide) (by decide) (by decide)
    have p11 := child p7853 (r := 11) (by norm_num) (by decide) (by decide) (by decide)
    have p367 := child qP (r := 367) (by norm_num) (by decide) (by decide) (by decide)
    have p23 := child p367 (r := 23) (by norm_num) (by decide) (by decide) (by decide)
    have p19 := child qP (r := 19) (by norm_num) (by decide) (by decide) (by decide)
    have p5 := child p19 (r := 5) (by norm_num) (by decide) (by decide) (by decide)
    let T : Finset ℕ := {985661441, 7853, 17, 11, 23, 5}
    have hT : T ⊆ P := by
      intro p hp
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hEight : (3 : ℕ) ^ 8 ∣ ∏ p ∈ T, (p + 1) := by decide
    exact budget_kernel3 hP h3P E hT ((pow_dvd_pow 3 (by omega : e + 1 ≤ 8)).trans (hEight.mul_left _))
  · have p112339 := child qP (r := 112339) (by norm_num) (by decide) (by decide) (by decide)
    have p1481 := child qP (r := 1481) (by norm_num) (by decide) (by decide) (by decide)
    have p19 := child p1481 (r := 19) (by norm_num) (by decide) (by decide) (by decide)
    exact duplicate p112339 p19 (c := 5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

end OMA.Erdos1052HighSeed

end

section

/- The qualified root for the high binary exponent branch with repeated odd core 243. -/

namespace OMA.Erdos1052E5

/-- Every actual seed of residue 2 modulo 3 satisfies this arithmetic predicate. -/
def qualifiedSeed (q : ℕ) : Bool :=
  Nat.ble 1000000000 q && q % 3 == 2 && q % 4194304 == 1

theorem qualifiedSeed_sound {q : ℕ} (h : qualifiedSeed q = true) : q % 3 = 2 := by
  simp only [qualifiedSeed, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  exact h.1.2

theorem Ctx.qualifiedSeed_exists {P : Finset ℕ} {m : ℕ} (C : Ctx P m) :
    ∃ q ∈ P, q ∣ 2 ^ m + 1 ∧ qualifiedSeed q = true := by
  obtain ⟨q, hq, hqd, hq3⟩ := C.seed_exists
  have hp := (C.hP q hq).1
  have hp2 := (C.hP q hq).2
  have hm0 : m ≠ 0 := by have := C.hm; omega
  have he :
      (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ q ∈ P, (q + 1) =
        2 ^ (m + 1) * 3 ^ 5 * ∏ q ∈ P, q := C.E
  have hlarge := OMA.Erdos1052HighSeed.seed_mod_three_ge_billion hm0 C.ha (by decide : 5 ≤ 7)
    C.hP C.h3P he hp hq3 hqd
  have hlargePower := OMA.Erdos1052HighSeed.two_pow_succ_succ_dvd_seed_sub_one
    (t := 20) hp hp2 (by decide) C.ha hqd
  obtain ⟨d, hd⟩ := hlargePower
  change q - 1 = 4194304 * d at hd
  have hqval : q = 4194304 * d + 1 := by omega
  have hqmod : q % 4194304 = 1 := by
    rw [hqval, Nat.add_mod, Nat.mul_mod]
    norm_num
  exact ⟨q, hq, hqd, by simp [qualifiedSeed, hlarge, hq3, hqmod]⟩

end OMA.Erdos1052E5

end

section

/- Justify both Boolean lower-weight cuts used by the replay. -/

open Finset
open scoped BigOperators

namespace OMA.Erdos1052E5

local notation "W" => fun p : ℕ => 1 + 1 / (p : ℚ)
local notation "B" => OMA.MersenneTail.weight

theorem low_cut_sound {m N : ℕ} {P : Finset ℕ} {X Y : List ℕ}
    (C : Ctx P m) (st : St P X Y N)
    (hseed : ∃ s ∈ P, s ∣ 2 ^ m + 1 ∧ seedEligible s = true)
    {l : Option (List ℕ)} (hl : l = none ∨ l = some (liveCandidates X Y N))
    (hcut : lowCut X N l = true) : False := by
  classical
  have hN : 5 ≤ N := by
    by_contra! hsmall
    simp [lowCut, hsmall] at hcut
  let reserved := outstanding seedEligible X
  let k := budget X - (if reserved then 1 else 0)
  let r := if reserved then firstSeed N else 1
  let a := if reserved then r + 1 else 1
  let w := match l with
    | none => N
    | some cs => candidateMin cs N (fun q => q % 3 == 2)
  let parent := fun p =>
    match l with
    | none => parentMin p N (budget X)
    | some cs => max (parentMin p N (budget X)) (candidateMin cs N (fun q => (q + 1) % p == 0))
  let ps := (opens X).map parent
  let M := mersenneCutoff N
  let U := a * (w + 1)^k * (3 * (M + 1)) * (ps.map (·+1)).prod
  let V := r * (w - 1)^k * (3 * (M + 1) - 8) * (ps.map (·-1)).prod

  have hqN : ∀ q ∈ P, q ∉ X → N ≤ q := fun q hq hx => le_of_not_gt fun h =>
    hx (st.2.2.2 q hq h)
  have hNext : ∀ {q : ℕ} {f : ℕ → Bool}, q ∈ P → q ∉ X → f q = true →
      candidateMin (liveCandidates X Y N) N f ≤ q := by
    intro q f hq hx hf
    exact live_window_min_le C (fun _ => seedEligible_mod_three) hseed st
      (fun _ hc hd => liveCandidates_iff.mpr ⟨hc, hd⟩) hq (hqN q hq hx) hx hf
  have hwN : N ≤ w := by
    rcases hl with rfl | rfl
    · exact le_rfl
    · exact le_live_window_min (seed := seedEligible) (X := X) (by omega)
        (fun _ hq => ⟨(liveCandidates_iff.mp hq).1, (live_not_selected hq).1⟩)
  have hw : 2 ≤ w := by omega
  have hParent : ∀ p ∈ opens X, 2 ≤ parent p := by
    intro p hp
    have hpP := st.1 p (List.mem_filter.mp hp).1
    have hN' : N ≤ parentMin p N (budget X) := le_parentMin (C.hP p hpP).1.pos
    have hN'' : N ≤ parent p := by
      rcases hl with rfl | rfl
      · exact hN'
      · exact hN'.trans (le_max_left _ _)
    omega
  have hParentCut : ∀ q ∈ P, q ∉ X → ∀ p ∈ opens X, p ∣ q + 1 → parent p ≤ q := by
    intro q hq hx p hp hd
    obtain ⟨hpp, hp3, hn, hdiv, hb⟩ := unselected_parent_data C st hq hx hp hd
    have hbasic := parentMin_le hpp hp3 hn hdiv hb
    rcases hl with rfl | rfl
    · exact hbasic
    · exact max_le hbasic (hNext hq hx (by simpa using Nat.mod_eq_zero_of_dvd hd))
  have hChargedCut : ∀ q ∈ P, q ∉ X → 3 ∣ q + 1 → w ≤ q := by
    intro q hq hx hd
    rcases hl with rfl | rfl
    · exact hqN q hq hx
    · have hz := Nat.mod_eq_zero_of_dvd hd
      exact hNext hq hx (by simpa using (by omega : q % 3 = 2))

  have hR : 0 < r := by
    dsimp only [r]
    split
    · have := le_firstSeed N
      omega
    · decide
  obtain ⟨seed, hSeed, hTaken, hWeight⟩ :
      ∃ seed : Option ℕ,
        (∀ s, seed = some s → s ∈ P ∧ s ∉ X ∧ s ∣ 2 ^ m + 1 ∧ 3 ∣ s + 1) ∧
        seed.isSome.toNat = (if reserved then 1 else 0) ∧
        seed.elim 1 W ≤ (a : ℚ) / r := by
    cases hres : reserved with
    | false =>
      refine ⟨none, by simp, by simp, ?_⟩
      norm_num [a, r, hres]
    | true =>
      obtain ⟨s, hsP, hsD, hsE⟩ := hseed
      have hs3 := seedEligible_mod_three hsE
      have hsX : s ∉ X := by
        intro h
        have hsO := mem_opens h (by omega)
          (fun x hx => C.s4 s (C.hP s hsP).1 (C.hP s hsP).2 (by omega) hsD x (st.1 x hx))
        have ht : (opens X).any seedEligible = true := List.any_eq_true.mpr ⟨s, hsO, hsE⟩
        simp [reserved, outstanding, ht] at hres
      have hsD3 : 3 ∣ s + 1 := ⟨(s + 1) / 3, by omega⟩
      have hsnum := hsE
      simp only [seedEligible, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hsnum
      have hsMin := firstSeed_le (hqN s hsP hsX) hsnum.1.1 hs3 hsnum.2
      have hrec : (1 : ℚ) / s ≤ 1 / (firstSeed N : ℚ) :=
        one_div_le_one_div_of_le (by exact_mod_cast (by
          have := le_firstSeed N
          omega : 0 < firstSeed N)) (by exact_mod_cast hsMin)
      refine ⟨some s, ?_, by simp, ?_⟩
      · intro t ht
        cases ht
        exact ⟨hsP, hsX, hsD, hsD3⟩
      · simp only [a, r, hres, if_true, Option.elim_some, Nat.cast_add, Nat.cast_one]
        rw [add_div, div_self (by
          have : (0 : ℚ) < firstSeed N := by exact_mod_cast (by
            have := le_firstSeed N
            omega : 0 < firstSeed N)
          exact this.ne')]
        linarith

  have hEnv := state_envelope C st hN hSeed hParent hParentCut hChargedCut hw
  have hopenN : (opens X).Nodup := (st.2.1).filter _
  have hMap : (opens X).map (fun p => B (parent p)) = ps.map B := by
    simp only [ps, List.map_map]
    rfl
  rw [hTaken, List.prod_toFinset _ hopenN, hMap] at hEnv
  change ∏ q ∈ P.filter (fun q => q ∉ X), W q ≤
    seed.elim 1 W * ((ps.map B).prod * B w ^ k * MersenneTail.upper M) at hEnv
  have hps : ∀ p ∈ ps, 2 ≤ p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hParent q hq
  have hEq := envelope_rational_form (a := a) (k := k) hN hR hw ps hps
  change 0 < V ∧ ((a : ℚ) / r) * ((ps.map B).prod * B w ^ k * MersenneTail.upper M) =
    (U : ℚ) / V at hEq
  have hpos : 0 ≤ (ps.map B).prod * B w ^ k * MersenneTail.upper M := by
    have hp0 : 0 ≤ (ps.map B).prod := List.prod_nonneg fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact MersenneTail.weight_nonneg (hps q hq)
    have hw0 := MersenneTail.weight_nonneg hw
    have hM : (5 : ℚ) ≤ M := by exact_mod_cast (hN.trans (le_mersenneCutoff N))
    have hM0 : 0 ≤ MersenneTail.upper M := by
      unfold MersenneTail.upper
      exact div_nonneg (by linarith) (by linarith)
    positivity
  have hTail := hEnv.trans (mul_le_mul_of_nonneg_right hWeight hpos)
  rw [hEq.2] at hTail
  refine cutoff_from_state C st hEq.1 hTail ?_
  have hs : ¬ N < 5 := by omega
  simp only [lowCut, if_neg hs, Nat.blt_eq] at hcut
  change (2 ^ 96 + 1) * 244 * succProd X * a * (w + 1)^k * (3 * (M + 1)) *
      (ps.map (·+1)).prod <
    2 * 2 ^ 96 * 243 * X.prod * r * (w - 1)^k * (3 * (M + 1) - 8) *
      (ps.map (·-1)).prod at hcut
  simpa only [U, V, mul_assoc] using hcut

theorem checked_replay_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List Hole) (holeSound : ∀ {X Y N}, (X,Y,N) ∈ holes → St P X Y N → False)
    (t : ReplayTree) {X Y N} (hN : 1 ≤ N) (hc : replay holes t X Y N = true)
    (st : St P X Y N) : False := by
  have seed := C.qualifiedSeed_exists
  exact replay_sound C seed
    (fun h => ledger_kill C h (fun _ => seedEligible_mod_three) seed)
    (fun h => low_cut_sound C h seed (Or.inl rfl))
    (fun h => low_cut_sound C h seed (Or.inr rfl))
    holes @holeSound t hN hc st

end OMA.Erdos1052E5

end

#print axioms OMA.Erdos1052E5.checked_replay_sound
