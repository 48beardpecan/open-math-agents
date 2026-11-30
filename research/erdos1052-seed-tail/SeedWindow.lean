import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Powerset

/-! The contribution of a mandatory seed prime at a finite-search frontier. -/

open scoped BigOperators
open Finset

namespace OMA.Erdos1052SeedWindow

/-- The odd prime divisors other than 3 attached to a seed at the frontier. -/
def children (q : ℕ) : Finset ℕ := ((q + 1).primeFactors.erase 2).erase 3

theorem mem_children {q p : ℕ} :
    p ∈ children q ↔ p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∣ q + 1 := by
  simp only [children, mem_erase, Nat.mem_primeFactors_of_ne_zero (Nat.add_one_ne_zero q)]
  exact ⟨fun h => ⟨h.2.2.1, h.2.1, h.1, h.2.2.2⟩,
    fun h => ⟨h.2.2.1, h.2.1, h.1, h.2.2.2⟩⟩

theorem seed_mod_four {q : ℕ} (h : q % 4194304 = 1) : q % 4 = 1 := by
  rw [← Nat.mod_mod_of_dvd q (by decide : 4 ∣ 4194304), h]

/-- A seed with a new non-3 child costs at least six times the frontier in size. -/
theorem unseen_child_bound {q N p : ℕ} (h4 : q % 4 = 1) (h3 : q % 3 = 2)
    (hp : p ∈ children q) (hpN : N ≤ p) : 6 * N ≤ q + 1 := by
  obtain ⟨hprime, hne2, hne3, hpd⟩ := mem_children.mp hp
  have h2 : 2 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3d : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h6 : 6 ∣ q + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3d
  have hcop : Nat.Coprime 6 p := by
    rw [show 6 = 2 * 3 by decide, Nat.coprime_mul_iff_left]
    exact ⟨(Nat.coprime_primes Nat.prime_two hprime).2 hne2.symm,
      (Nat.coprime_primes Nat.prime_three hprime).2 hne3.symm⟩
  have h6p := hcop.mul_dvd_of_dvd_of_dvd h6 hpd
  exact (Nat.mul_le_mul_left 6 hpN).trans (Nat.le_of_dvd (by omega) h6p)

/-- If the non-3 children are all known, the seed can be reconstructed from their subset. -/
theorem seed_factorization {q : ℕ} (h4 : q % 4 = 1) (h3 : q % 3 = 2)
    (hsq : ∀ p ∈ children q, ¬ p ^ 2 ∣ q + 1) :
    1 ≤ (q + 1).factorization 3 ∧
      q + 1 = 2 * 3 ^ (q + 1).factorization 3 * ∏ p ∈ children q, p := by
  have hq : q + 1 ≠ 0 := Nat.add_one_ne_zero _
  have h2 : 2 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3d : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2mem : 2 ∈ (q + 1).primeFactors := Nat.prime_two.mem_primeFactors h2 hq
  have h3mem : 3 ∈ ((q + 1).primeFactors.erase 2) :=
    mem_erase.mpr ⟨by decide, Nat.prime_three.mem_primeFactors h3d hq⟩
  have h2v : (q + 1).factorization 2 = 1 := by
    have hpos := Nat.prime_two.factorization_pos_of_dvd hq h2
    have hnsq : ¬ 2 ^ 2 ∣ q + 1 := by
      change ¬ 4 ∣ q + 1
      omega
    have hlt := not_le.mp (mt (Nat.prime_two.pow_dvd_iff_le_factorization hq).2 hnsq)
    omega
  refine ⟨Nat.prime_three.factorization_pos_of_dvd hq h3d, ?_⟩
  calc
    q + 1 = ∏ p ∈ (q + 1).primeFactors, p ^ (q + 1).factorization p :=
      Nat.prod_primeFactors_pow_factorization hq
    _ = 2 * 3 ^ (q + 1).factorization 3 *
        ∏ p ∈ children q, p ^ (q + 1).factorization p := by
      rw [← mul_prod_erase _ _ h2mem, ← mul_prod_erase _ _ h3mem, h2v, pow_one, mul_assoc]
      rfl
    _ = _ := by
      congr 1
      apply prod_congr rfl
      intro p hp
      obtain ⟨hprime, -, -, hdvd⟩ := mem_children.mp hp
      have hpos := hprime.factorization_pos_of_dvd hq hdvd
      have hlt := not_le.mp (mt (hprime.pow_dvd_iff_le_factorization hq).2 (hsq p hp))
      rw [show (q + 1).factorization p = 1 by omega, pow_one]

/-- Selected children of an unseen seed cannot have a parent already in the selected set. -/
theorem children_open {P X : Finset ℕ} {q p : ℕ} (hXP : X ⊆ P) (hqP : q ∈ P)
    (hqX : q ∉ X) (hp : p ∈ children q)
    (huniq : ∀ r ∈ P, ∀ s ∈ P, p ∣ r + 1 → p ∣ s + 1 → r = s) :
    ∀ r ∈ X, ¬ p ∣ r + 1 := by
  intro r hr hpr
  exact hqX (huniq r (hXP hr) q hqP hpr (mem_children.mp hp).2.2.2 ▸ hr)

/-- Account for the entire 3-charge of a seed, including powers higher than the first. -/
theorem charge_add_le_after_selected {P X : Finset ℕ} {q k : ℕ} (hXP : X ⊆ P)
    (hqP : q ∈ P) (hqX : q ∉ X)
    (hledger : (∏ p ∈ P, (p + 1)).factorization 3 = k) :
    (q + 1).factorization 3 + (∏ p ∈ X, (p + 1)).factorization 3 ≤ k := by
  classical
  have hd : (∏ p ∈ insert q X, (p + 1)) ∣ ∏ p ∈ P, (p + 1) :=
    prod_dvd_prod_of_subset (insert q X) P (fun p => p + 1) (insert_subset hqP hXP)
  rw [prod_insert hqX] at hd
  have hX : (∏ p ∈ X, (p + 1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p
  have hP : (∏ p ∈ P, (p + 1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p
  have hle := (Nat.factorization_le_iff_dvd (mul_ne_zero (Nat.add_one_ne_zero q) hX) hP).2 hd 3
  rw [Nat.factorization_mul (Nat.add_one_ne_zero q) hX, Finsupp.add_apply, hledger] at hle
  exact hle

/-- A mandatory seed either has an unseen child or is determined by a nonempty subset of open anchors. -/
theorem frontier_disjunction {P X O : Finset ℕ} {q N budget : ℕ}
    (h4 : q % 4 = 1) (h3 : q % 3 = 2) (hq : 2 * 3 ^ budget < q + 1)
    (hchild : children q ⊆ P)
    (hfrontier : ∀ p ∈ P, p < N → p ∈ X)
    (hopen : ∀ p ∈ children q, p ∈ X → p ∈ O)
    (hsq : ∀ p ∈ children q, ¬ p ^ 2 ∣ q + 1)
    (hbudget : (q + 1).factorization 3 ≤ budget) :
    6 * N ≤ q + 1 ∨
      (children q ⊆ O ∧ (children q).Nonempty ∧
        1 ≤ (q + 1).factorization 3 ∧
        q + 1 = 2 * 3 ^ (q + 1).factorization 3 * ∏ p ∈ children q, p) := by
  classical
  by_cases hlarge : 6 * N ≤ q + 1
  · exact Or.inl hlarge
  right
  have hsel : children q ⊆ O := by
    intro p hp
    apply hopen p hp
    apply hfrontier p (hchild hp)
    exact lt_of_not_ge fun hge => hlarge (unseen_child_bound h4 h3 hp hge)
  obtain ⟨hj, hprod⟩ := seed_factorization h4 h3 hsq
  refine ⟨hsel, ?_, hj, hprod⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty.mp hne, prod_empty, mul_one] at hprod
  have hb := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 3) hbudget)
  omega

/-- Every surviving seed has a single residue modulo the combined period. -/
theorem seed_residue {q : ℕ} (h2 : q % 4194304 = 1) (h3 : q % 3 = 2) :
    q % 12582912 = 4194305 := by
  let k := q / 4194304
  have hq : q = 4194304 * k + 1 := by
    have hdiv := Nat.mod_add_div q 4194304
    omega
  have hk : k % 3 = 1 := by
    rw [hq, Nat.add_mod, Nat.mul_mod, show 4194304 % 3 = 1 by decide, one_mul, Nat.mod_mod] at h3
    omega
  have hq' : q = 4194305 + 12582912 * (k / 3) := by
    have hdiv := Nat.mod_add_div k 3
    omega
  rw [hq', Nat.add_mul_mod_self_left]

/-- Least number at least `N` with the combined seed residue. -/
def nextSeed (N : ℕ) : ℕ := 4194305 + 12582912 * ((N + 8388606) / 12582912)

theorem nextSeed_residue (N : ℕ) : nextSeed N % 12582912 = 4194305 := by
  rw [nextSeed, Nat.add_mul_mod_self_left]

theorem le_nextSeed (N : ℕ) : N ≤ nextSeed N := by
  have h := Nat.mod_add_div (N + 8388606) 12582912
  have hmod := Nat.mod_lt (N + 8388606) (by decide : 0 < 12582912)
  unfold nextSeed
  omega

theorem nextSeed_le {N q : ℕ} (hqN : N ≤ q) (hq : q % 12582912 = 4194305) :
    nextSeed N ≤ q := by
  have hq' := Nat.mod_add_div q 12582912
  have h := Nat.mod_add_div (N + 8388606) 12582912
  unfold nextSeed
  omega

/-- Finite numerical possibilities for a seed whose children are all open anchors. -/
def closeCandidates (O : Finset ℕ) (budget lower N : ℕ) : Finset ℕ :=
  (((O.powerset.filter (fun D => D.Nonempty)).biUnion fun D =>
      ((range (budget + 1)).filter (fun j => 1 ≤ j)).image
        (fun j => 2 * 3 ^ j * (∏ p ∈ D, p) - 1)).filter
    (fun q => lower ≤ q ∧ q + 1 < 6 * N ∧ q % 12582912 = 4194305))

set_option maxHeartbeats 500000 in
theorem nextSeed_or_close {P X O : Finset ℕ} {q N budget lower : ℕ}
    (h2 : q % 4194304 = 1) (h3 : q % 3 = 2) (hqLower : lower ≤ q)
    (hq : 2 * 3 ^ budget < q + 1)
    (hchild : children q ⊆ P)
    (hfrontier : ∀ p ∈ P, p < N → p ∈ X)
    (hopen : ∀ p ∈ children q, p ∈ X → p ∈ O)
    (hsq : ∀ p ∈ children q, ¬ p ^ 2 ∣ q + 1)
    (hbudget : (q + 1).factorization 3 ≤ budget) :
    nextSeed (max lower (6 * N - 1)) ≤ q ∨ q ∈ closeCandidates O budget lower N := by
  have hres := seed_residue h2 h3
  by_cases hlarge : 6 * N ≤ q + 1
  · have hNq : 6 * N - 1 ≤ q := Nat.sub_le_of_le_add hlarge
    have hcut : max lower (6 * N - 1) ≤ q := Nat.max_le.mpr ⟨hqLower, hNq⟩
    exact Or.inl (@nextSeed_le (max lower (6 * N - 1)) q hcut hres)
  rcases frontier_disjunction (seed_mod_four h2) h3 hq hchild hfrontier hopen hsq hbudget with
    hh | ⟨hD, hDne, hj, heq⟩
  · exact (hlarge hh).elim
  right
  unfold closeCandidates
  refine mem_filter.mpr ⟨?_, hqLower, lt_of_not_ge hlarge, hres⟩
  refine mem_biUnion.mpr ⟨children q, mem_filter.mpr ⟨mem_powerset.mpr hD, hDne⟩, ?_⟩
  refine mem_image.mpr ⟨(q + 1).factorization 3, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hbudget), hj⟩, ?_⟩
  rw [← heq, Nat.add_sub_cancel]

/-- Removing the seed lets the path bound drop all of its anchors at once. -/
theorem other_children_avoid_seed_anchors {P : Finset ℕ} {q r p : ℕ} (hqP : q ∈ P)
    (hrP : r ∈ P) (hqr : q ≠ r) (hpr : p ∣ r + 1)
    (huniq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ s ∈ P, ∀ t ∈ P,
      c ∣ s + 1 → c ∣ t + 1 → s = t) :
    p ∉ children q := by
  intro hp
  obtain ⟨hP, h2, h3, hq⟩ := mem_children.mp hp
  exact hqr (huniq p hP h2 h3 q hqP r hrP hq hpr)

/-- After choosing the seed, each other charged root consumes an additional budget unit. -/
theorem charged_card_le_after_seed {P X T : Finset ℕ} {q k : ℕ}
    (hXP : X ⊆ P) (hTP : T ⊆ P) (hqP : q ∈ P)
    (hqX : q ∉ X) (hqT : q ∉ T) (hXT : Disjoint X T)
    (hcharge : ∀ r ∈ T, 3 ∣ r + 1)
    (hledger : (∏ p ∈ P, (p + 1)).factorization 3 = k) :
    T.card ≤ k - (∏ p ∈ X, (p + 1)).factorization 3 - (q + 1).factorization 3 := by
  classical
  have hn : ∀ U : Finset ℕ, (∏ p ∈ U, (p + 1)) ≠ 0 :=
    fun U => prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p
  have hXTP : X ∪ T ⊆ P := union_subset hXP hTP
  have hqXT : q ∉ X ∪ T := by simp [hqX, hqT]
  have hj := charge_add_le_after_selected hXTP hqP hqXT hledger
  rw [prod_union hXT, Nat.factorization_mul (hn X) (hn T), Finsupp.add_apply] at hj
  have hcard : T.card ≤ (∏ p ∈ T, (p + 1)).factorization 3 := by
    rw [Nat.factorization_prod_apply (fun p _ => Nat.add_one_ne_zero p)]
    calc
      T.card = ∑ _p ∈ T, 1 := by simp
      _ ≤ _ := sum_le_sum fun p hp =>
        Nat.prime_three.factorization_pos_of_dvd (Nat.add_one_ne_zero p) (hcharge p hp)
  omega

end OMA.Erdos1052SeedWindow

#print axioms OMA.Erdos1052SeedWindow.frontier_disjunction
#print axioms OMA.Erdos1052SeedWindow.charge_add_le_after_selected
#print axioms OMA.Erdos1052SeedWindow.nextSeed_or_close
#print axioms OMA.Erdos1052SeedWindow.charged_card_le_after_seed
