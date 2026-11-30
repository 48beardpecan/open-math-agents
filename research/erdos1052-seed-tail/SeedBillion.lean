import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

/-! A finite sieve for seed primes in the high 2-adic exponent branches. -/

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

#print axioms OMA.Erdos1052HighSeed.seed_mod_three_ge_billion
