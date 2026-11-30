import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib.NumberTheory.Wilson

/-!
# Exact finite progression-free numbers from nearby moduli

The interval-cover setup, shifted-modulus lower bound, first-drop lemma, and
gap bound are from the accompanying finite-interval analysis. Strengthen the
last bound to identify every omission at saturation. The resulting coprimality
criterion gives an exact endpoint and the prime-predecessor closed formula.
-/

namespace Erdos142.ShortIntervals

open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3

private lemma cardLePred {k N : ℕ} (hk : 1 < k) (hN : k ≤ N) :
    r k N ≤ N - 1 := by
  obtain ⟨S, hS, hfree, e⟩ := exists_maximizer hk N
  rw [e]
  have hne : S ≠ Icc 1 N := by
    rintro rfl
    apply (apFree_iff hk).1 hfree
    refine ⟨1, 1, by decide, fun i hi => ?_⟩
    apply mem_Icc.mpr
    omega
  have hcard := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS, hne⟩)
  simp only [Nat.card_Icc] at hcard
  omega

/-- Each disjoint interval of length `k` must omit at least one element. -/
theorem maxCard_le_sub_div {k : ℕ} (hk : 1 < k) (N : ℕ) : r k N ≤ N - N / k := by
  have cardBound (M : ℕ) : r k M ≤ M := by
    obtain ⟨S, hS, -, e⟩ := exists_maximizer hk M
    rw [e]
    simpa using card_le_card hS
  have mulBound (q : ℕ) : r k (q * k) ≤ q * (k - 1) := by
    induction q with
    | zero => simpa using cardBound 0
    | succ q ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact (r_add_le hk _ _).trans (Nat.add_le_add ih (cardLePred hk le_rfl))
  have hN : (N / k) * k + N % k = N := by simpa [Nat.mul_comm] using Nat.div_add_mod N k
  have hq : (N / k) * (k - 1) + N / k = (N / k) * k := by
    simpa using (show (N / k) * (k - 1) + (N / k) * 1 = (N / k) * k by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)])
  have h := (r_add_le hk ((N / k) * k) (N % k)).trans
    (Nat.add_le_add (mulBound (N / k)) (cardBound (N % k)))
  rw [hN] at h
  omega

private lemma le_r_of_cover {k N : ℕ} {D : Finset ℕ} (hk : 1 < k)
    (hD : D ⊆ Icc 1 N)
    (hcover : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k - 1) * d ≤ N →
      ∃ i < k, a + i * d ∈ D) :
    N - D.card ≤ r k N := by
  have hf : ((Icc 1 N \ D : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).2
    rintro ⟨a, d, hd, h⟩
    have ha := (mem_Icc.mp (mem_sdiff.mp (h 0 (by omega))).1).1
    have hlast := (mem_Icc.mp (mem_sdiff.mp (h (k - 1) (by omega))).1).2
    obtain ⟨i, hi, hmem⟩ := hcover a d (by simpa using ha) hd hlast
    exact (mem_sdiff.mp (h i hi)).2 hmem
  simpa [card_sdiff_of_subset hD, Nat.card_Icc] using card_le_r sdiff_subset hf

private lemma step_le_of_length {k N a d m : ℕ} (ha : 1 ≤ a)
    (hlast : a + (k - 1) * d ≤ N) (hN : N ≤ m * (k - 1)) : d < m := by
  by_contra! hdm
  have hmul := Nat.mul_le_mul_left (k - 1) hdm
  rw [Nat.mul_comm (k - 1) m] at hmul
  omega

/-- Any progression with a step invertible modulo its length contains a multiple of that length. -/
theorem progression_hits_multiple {k a d : ℕ} (hk : 0 < k) (hd : d.Coprime k) :
    ∃ i < k, k ∣ a + i * d := by
  let : NeZero k := ⟨hk.ne'⟩
  let u := ZMod.unitOfCoprime d hd
  let z : ZMod k := -(a : ZMod k) * (↑u⁻¹ : ZMod k)
  refine ⟨z.val, z.val_lt, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime d hd]
  change (a : ZMod k) + z * (u : ZMod k) = 0
  simp [z, mul_assoc]

private theorem divisible_card (k N : ℕ) : ((Icc 1 N).filter fun t => k ∣ t).card = N/k := by
  have hI : Icc 1 N = Ioc 0 N := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div]

/-- The disjoint-block bound is exact until a progression can first use a
step divisible by a prime factor of its length. -/
theorem maxCard_eq_sub_div_of_le_minFac_mul {k N : ℕ} (hk : 1 < k)
    (hN : N ≤ k.minFac * (k - 1)) :
    r k N = N - N / k := by
  apply le_antisymm (maxCard_le_sub_div hk N)
  let D := (Icc 1 N).filter fun t => k ∣ t
  have hD : D ⊆ Icc 1 N := filter_subset _ _
  have hcard : D.card = N / k := divisible_card k N
  rw [← hcard]
  apply le_r_of_cover hk hD
  intro a d ha hd hend
  have hstep : d < k.minFac := step_le_of_length ha hend hN
  obtain ⟨i, hi, hm⟩ := progression_hits_multiple (by omega : 0 < k)
    (Nat.coprime_of_lt_minFac hd.ne' hstep).symm
  refine ⟨i, hi, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hm⟩⟩
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i ≤ k - 1)) _).trans hend

/-- For prime progression length, the exact formula extends to a quadratic-size interval. -/
theorem maxCard_prime_eq_sub_div {p N : ℕ} (hp : p.Prime)
    (hN : N ≤ p * (p - 1)) :
    r p N = N - N / p :=
  maxCard_eq_sub_div_of_le_minFac_mul hp.one_lt (by simpa [hp.minFac_eq] using hN)
/-- Two shifted tilings force each omitted point into their corresponding
overlap. If the overlap misses 1 modulo a divisor of k, a progression
starting at 1 survives, so the disjoint-block bound is strict. -/
theorem maxCard_lt_of_divisor_step {k q s d : ℕ} (hk : 1 < k) (hs : s < k)
    (hds : k - d < s) (hd : d ∣ k) (hprog : 1 + (k - 1) * d ≤ q * k + s) :
    r k (q * k + s) < q * k + s - q := by
  let N := q * k + s
  change r k N < N - q
  have hdpos : 0 < d := by omega
  have hdle : d ≤ k := Nat.le_of_dvd (by omega) hd
  by_contra! hbad
  obtain ⟨S, hS, hfree, hc⟩ := exists_maximizer hk N
  let D := Icc 1 N \ S
  have hD : D.card ≤ q := by
    rw [hc] at hbad
    have hcard : D.card = N - S.card := by
      simp [D, card_sdiff_of_subset hS]
    omega
  have hno := (apFree_iff hk).1 hfree
  have omitted (a : ℕ) (ha : 1 ≤ a) (hend : a + (k - 1) ≤ N) :
      ∃ z ∈ D, a ≤ z ∧ z ≤ a + (k - 1) := by
    by_contra hm
    apply hno
    refine ⟨a, 1, by decide, fun i hi => ?_⟩
    rw [mul_one]
    have hI : a + i ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
    by_contra hnot
    apply hm
    exact ⟨a + i, mem_sdiff.mpr ⟨hI, hnot⟩, by omega, by omega⟩
  have blocks (i : Fin q) : (i.val + 1) * k ≤ q * k :=
    Nat.mul_le_mul_right k i.isLt
  choose g hgD hgLower hgUpper using fun i : Fin q =>
    omitted (i.val * k + 1) (by omega) (by
      have h := blocks i
      rw [Nat.add_mul, one_mul] at h
      dsimp [N]
      omega)
  choose h hhD hhLower hhUpper using fun i : Fin q =>
    omitted (i.val * k + s + 1) (by omega) (by
      have h := blocks i
      rw [Nat.add_mul, one_mul] at h
      dsimp [N]
      omega)
  have gUpper (i : Fin q) : g i ≤ (i.val + 1) * k := by
    have h := hgUpper i
    rw [Nat.add_mul, one_mul]
    omega
  have gMono : StrictMono g := by
    intro i j hij
    have h := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val by
      exact Nat.succ_le_of_lt hij)
    exact lt_of_le_of_lt (gUpper i) (h.trans_lt (by have := hgLower j; omega))
  have hMono : StrictMono h := by
    intro i j hij
    have haux := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val by
      exact Nat.succ_le_of_lt hij)
    rw [Nat.add_mul, one_mul] at haux
    have hlo := hhLower j
    have hhi := hhUpper i
    omega
  have gImage : univ.image g = D := eq_of_subset_of_card_le
    (by rintro x hx; obtain ⟨i, -, rfl⟩ := mem_image.mp hx; exact hgD i)
    (by simpa [card_image_of_injective _ gMono.injective] using hD)
  have hImage : univ.image h = D := eq_of_subset_of_card_le
    (by rintro x hx; obtain ⟨i, -, rfl⟩ := mem_image.mp hx; exact hhD i)
    (by simpa [card_image_of_injective _ hMono.injective] using hD)
  have rangeEq : Set.range g = Set.range h := by
    have equalSets := congrArg (fun U : Finset ℕ => (U : Set ℕ)) (gImage.trans hImage.symm)
    simpa [coe_image] using equalSets
  have same := (gMono.range_inj hMono).mp rangeEq
  apply hno
  refine ⟨1, d, hdpos, fun i hi => ?_⟩
  have hiLe := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
  have hm : 1 + i * d ∈ Icc 1 N := by
    apply mem_Icc.mpr
    exact ⟨by omega, (Nat.add_le_add_left hiLe 1).trans hprog⟩
  by_contra hnot
  have inD : 1 + i * d ∈ D := mem_sdiff.mpr ⟨hm, hnot⟩
  rw [← gImage] at inD
  obtain ⟨j, -, hj⟩ := mem_image.mp inD
  have hlo := hhLower j
  have hhi := gUpper j
  rw [← same, hj] at hlo
  rw [hj] at hhi
  have he : (j.val + 1) * k = j.val * k + k := by rw [Nat.add_mul, one_mul]
  have hdiv : d ∣ (j.val + 1) * k - i * d :=
    Nat.dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdiv

/-- The first interval which admits a step sharing a factor with k
already has an extremal number strictly below the disjoint-block bound. -/
theorem maxCard_lt_at_first_non_coprime_step {k : ℕ} (hk : 1 < k) :
    let N := k.minFac * (k - 1) + 1
    r k N < N - N / k := by
  let d := k.minFac
  let q := d - 1
  let s := k - d + 1
  change r k (d * (k - 1) + 1) < d * (k - 1) + 1 - (d * (k - 1) + 1) / k
  have hd2 : 2 ≤ d := (Nat.minFac_prime (by omega)).two_le
  have hdle : d ≤ k := Nat.minFac_le (by omega)
  have hs : s < k := by dsimp [s]; omega
  have hN : q * k + s = d * (k - 1) + 1 := by
    dsimp [q, s]
    rw [Nat.sub_mul, one_mul, Nat.mul_sub, mul_one, Nat.mul_comm d k]
    have hprod : k ≤ k * d := by
      simpa using Nat.mul_le_mul_left k (show 1 ≤ d by omega)
    omega
  have hdiv : (q * k + s) / k = q := by
    apply le_antisymm
    · have ht := (Nat.div_lt_iff_lt_mul (by omega)).2
        (show q * k + s < (q + 1) * k by rw [Nat.add_mul, one_mul]; omega)
      omega
    · exact (Nat.le_div_iff_mul_le (by omega)).2 (Nat.le_add_right _ _)
  rw [← hN, hdiv]
  exact maxCard_lt_of_divisor_step hk hs (by dsimp [s]; omega) (Nat.minFac_dvd k)
    (by rw [hN, Nat.mul_comm d, Nat.add_comm])

/-- At the sharp boundary for the block bound, precisely one extra omission is necessary. -/
theorem maxCard_eq_at_first_non_coprime_step {k : ℕ} (hk : 1 < k) :
    let N := k.minFac * (k - 1) + 1
    r k N = N - N / k - 1 := by
  let m := k.minFac
  let N := m * (k - 1) + 1
  change r k N = N - N / k - 1
  apply le_antisymm
  · have h := maxCard_lt_at_first_non_coprime_step hk
    change r k N < N - N / k at h
    omega
  · let M := (Icc 1 N).filter fun t => k ∣ t
    let D := insert 1 M
    have hone : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, by dsimp [N]; omega⟩
    have hD : D ⊆ Icc 1 N := insert_subset_iff.mpr ⟨hone, filter_subset _ _⟩
    have h1not : 1 ∉ M := by
      intro h
      have := Nat.dvd_one.mp (mem_filter.mp h).2
      omega
    have hCard : D.card = N / k + 1 := by
      rw [card_insert_of_notMem h1not, divisible_card]
    rw [Nat.sub_sub, ← hCard]
    apply le_r_of_cover hk hD
    intro a d ha hd hend
    have hsize : N ≤ (m + 1) * (k - 1) := by
      dsimp [N]
      rw [Nat.add_mul, one_mul]
      omega
    have hstep : d < m + 1 := step_le_of_length ha hend hsize
    rcases eq_or_lt_of_le (show d ≤ m by omega) with rfl | hlt
    · have ha1 : a = 1 := by
        dsimp [N] at hend
        rw [Nat.mul_comm m (k - 1)] at hend
        omega
      exact ⟨0, by omega, by simp [ha1, D]⟩
    · obtain ⟨i, hi, hm⟩ := progression_hits_multiple (by omega : 0 < k)
          (Nat.coprime_of_lt_minFac hd.ne' hlt).symm
      have hI : a + i * d ∈ Icc 1 N := by
        apply mem_Icc.mpr
        exact ⟨by omega, (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i ≤ k - 1)) _).trans hend⟩
      exact ⟨i, hi, mem_insert_of_mem (mem_filter.mpr ⟨hI, hm⟩)⟩

/-- Removing a terminal interval can never increase the minimum number of omissions. -/
theorem maxCard_deficiency_mono {k M N : ℕ} (hk : 1 < k) (hMN : M ≤ N) :
    M - r k M ≤ N - r k N := by
  have htail := (maxCard_le_sub_div hk (N - M)).trans (Nat.sub_le _ _)
  have hr := (r_add_le hk M (N - M)).trans (Nat.add_le_add_left htail (r k M))
  rw [Nat.add_sub_of_le hMN] at hr
  omega

private theorem first_drop_div {k : ℕ} (hk : 1 < k) :
    (k.minFac * (k - 1) + 1) / k = k.minFac - 1 := by
  let m := k.minFac
  have hm : 2 ≤ m := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have hmk : m ≤ k := Nat.minFac_le (by omega)
  have hdecomp : (m - 1) * k + (k - m + 1) = m * (k - 1) + 1 := by
    rw [Nat.sub_mul, one_mul, Nat.mul_sub, mul_one]
    have hmk' : k ≤ m * k := by
      simpa using Nat.mul_le_mul_right k (show 1 ≤ m by omega)
    omega
  change (m * (k - 1) + 1) / k = m - 1
  rw [← hdecomp, Nat.mul_comm (m - 1) k, Nat.mul_add_div (by omega : 0 < k)]
  rw [Nat.div_eq_of_lt (by omega : k - m + 1 < k), add_zero]

private theorem maxCard_le_sub_minFac_of_first_drop {k N : ℕ} (hk : 1 < k)
    (hlo : k.minFac * (k - 1) < N) : r k N ≤ N - k.minFac := by
  let m := k.minFac
  let B := m * (k - 1) + 1
  have hBL : B ≤ N := by dsimp [B, m]; omega
  have hB : m ≤ B := by
    have h := Nat.mul_le_mul_left m (show 1 ≤ k - 1 by omega)
    simpa [B] using h.trans (Nat.le_succ _)
  have hr := maxCard_eq_at_first_non_coprime_step hk
  change r k B = B - B / k - 1 at hr
  have hdiv : B / k = m - 1 := first_drop_div hk
  have hm : 2 ≤ m := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have h := maxCard_deficiency_mono hk hBL
  rw [hr, hdiv] at h
  omega

private theorem progression_hits_congruence {l a d c : ℕ} (hl : 0 < l) (hd : d.Coprime l) :
    ∃ j < l, (a + j * d) % l = c % l := by
  let : NeZero l := ⟨hl.ne'⟩
  let u := ZMod.unitOfCoprime d hd
  let z : ZMod l := ((c : ZMod l) - (a : ZMod l)) * (↑u⁻¹ : ZMod l)
  refine ⟨z.val, z.val_lt, (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime d hd]
  change (a : ZMod l) + z * (u : ZMod l) = c
  simp [z, mul_assoc]

/-- Starting the omissions at `k` lets the cover discard the next congruent
position at either end. This extends the plateau beyond the multiples-only cover. -/
private theorem maxCard_lower_with_extra_step {k N l L m : ℕ} (hk : 1 < k) (hm : 0 < m)
    (hL : 0 < L) (hLl : L < l) (hkl : k = l + L) (hmin : m < l.minFac)
    (hhi : N < 2 * k + (m - 1) * l)
    (hextra : ∀ a d, 1 ≤ a → m < d → a + (k - 1) * d ≤ N →
      ∃ j < k, ∃ i < m, a + j*d = k + i*l) : N - m ≤ r k N := by
  let S := (Finset.range m).image (fun i => k + i * l)
  let D := (Finset.Icc 1 N) ∩ S
  have hD : D ⊆ Finset.Icc 1 N := Finset.inter_subset_left
  have hcard : D.card ≤ m := calc
    D.card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ m := by simpa [S] using (Finset.card_image_le (s := Finset.range m) (f := fun i => k + i*l))
  apply (Nat.sub_le_sub_left hcard N).trans
  apply le_r_of_cover hk hD
  intro a d ha hd hend
  by_cases hdm : d ≤ m
  swap
  · obtain ⟨j, hj, i, hi, he⟩ := hextra a d ha (by omega) hend
    have hentry : a + j * d ≤ N :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : j ≤ k - 1)) a).trans hend
    refine ⟨j, hj, Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hentry⟩, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he.symm⟩
  obtain ⟨j, hj, hc⟩ := progression_hits_congruence (by omega : 0 < l)
    (Nat.coprime_of_lt_minFac hd.ne' (hdm.trans_lt hmin)).symm (c := L) (a := a)
  have hrem : (a + j*d) % l = L := hc.trans (Nat.mod_eq_of_lt hLl)
  have hx : L + ((a + j*d) / l) * l = a + j*d := by
    simpa only [hrem, Nat.mul_comm l _, Nat.add_comm] using Nat.div_add_mod (a + j*d) l
  have cover (j' i : ℕ) (hj' : j' < k) (hi : i < m) (he : a + j' * d = k + i * l) :
      ∃ j' < k, a + j' * d ∈ D := by
    have hentry : a + j' * d ≤ N :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : j' ≤ k - 1)) a).trans hend
    refine ⟨j', hj', Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hentry⟩, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he.symm⟩
  rcases hq : (a + j*d) / l with _ | i
  · rw [hq, zero_mul, add_zero] at hx
    have hjL : j < L := by
      have h := Nat.mul_le_mul_left j (show 1 ≤ d by omega)
      rw [mul_one] at h
      omega
    refine cover (j + l) (d - 1) (by omega) (by omega) ?_
    rw [Nat.add_mul, ← Nat.add_assoc, ← hx, Nat.sub_mul, one_mul]
    have hdMul := Nat.mul_le_mul_right l (show 1 ≤ d by omega)
    rw [one_mul] at hdMul
    rw [Nat.mul_comm l d]
    omega
  · rw [hq, Nat.succ_mul] at hx
    have he : a + j*d = k + i*l := by omega
    refine cover j i (by omega) ?_ he
    by_contra! hmidx
    have hafter : a + (j + L)*d ≤ N :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : j + L ≤ k - 1)) a).trans hend
    rw [Nat.add_mul, ← Nat.add_assoc, he] at hafter
    have hfirst := Nat.mul_le_mul_right l hmidx
    have hlast := Nat.mul_le_mul_left L (show 1 ≤ d by omega)
    rw [mul_one] at hlast
    have hm1 : 1 ≤ m := by omega
    have hsplit : m * l = (m - 1) * l + l := calc
      m * l = ((m - 1) + 1) * l := by rw [Nat.sub_add_cancel hm1]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    have hhi' : N < 2*k+(m-1)*l := hhi
    omega

theorem maxCard_lower_of_shifted_modulus {k N l L m : ℕ} (hk : 1 < k) (hm : 0 < m)
    (hL : 0 < L) (hLl : L < l) (hkl : k = l + L) (hmin : m < l.minFac)
    (hsteps : N ≤ (m + 1) * (k - 1))
    (hhi : N < 2 * k + (m - 1) * l) : N - m ≤ r k N := by
  apply maxCard_lower_with_extra_step hk hm hL hLl hkl hmin hhi
  intro a d ha hd hend
  have hlt := step_le_of_length ha hend hsteps
  omega

/-- In a cover with one omission per `k`-block, the gap between adjacent
omissions avoids every divisor between 2 and the number of blocks. If no
such gap can exceed `l`, the cover ends before `2*k + (m-1)*l`. -/
private theorem gap_bound_structure {k m N l : ℕ} (hk : 1 < k)
    (hm : 2 ≤ m) (hblocks : m * k ≤ N)
    (hrough : ∀ x : ℕ, l < x → x ≤ k → ∃ p : ℕ, 2 ≤ p ∧ p ≤ m ∧ p ∣ x)
    (hbad : N - m ≤ r k N) :
    N < 2*k + (m - 1)*l ∧
      (N + 1 = 2*k + (m - 1)*l → ∀ a d, 1 ≤ a → 0 < d → a + (k - 1)*d ≤ N →
        ∃ j < k, ∃ i < m, a + j*d = k + i*l) := by
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer hk N
  let D := Icc 1 N \ A
  have hD : D.card ≤ m := by
    rw [hcard] at hbad
    have hc : D.card = N - A.card := by simp [D, card_sdiff_of_subset hA]
    omega
  have hits (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d) (hend : a + (k - 1) * d ≤ N) :
      ∃ i < k, a + i * d ∈ D := by
    by_contra! h
    apply (apFree_iff hk).1 hfree
    refine ⟨a, d, hd, fun i hi => ?_⟩
    have hterm := (Nat.add_le_add_left (Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)) a).trans hend
    have hm : a + i*d ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, hterm⟩
    by_contra hanot
    exact h i hi (mem_sdiff.mpr ⟨hm, hanot⟩)
  have unit_window (a : ℕ) (ha : 1 ≤ a) (hend : a + (k - 1) ≤ N) :
      ∃ x ∈ D, a ≤ x ∧ x ≤ a + (k - 1) := by
    obtain ⟨i, hi, hmem⟩ := hits a 1 ha (by decide) (by simpa using hend)
    rw [mul_one] at hmem
    exact ⟨a + i, hmem, by omega, by omega⟩
  have blockEnd (i : Fin m) : (i.val + 1) * k ≤ N :=
    (Nat.mul_le_mul_right k i.isLt).trans hblocks
  choose g hgD hgLo hgEnd using fun i : Fin m =>
    unit_window (i.val * k + 1) (by omega) (by
      have h := blockEnd i
      rw [Nat.add_mul, one_mul] at h
      omega)
  have hgHi (i : Fin m) : g i ≤ (i.val + 1) * k := by
    have h := hgEnd i
    rw [Nat.add_mul, one_mul]
    omega
  have gMono : StrictMono g := by
    intro i j hij
    have h := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val by exact Nat.succ_le_of_lt hij)
    exact lt_of_le_of_lt (hgHi i) (h.trans_lt (by have := hgLo j; omega))
  have gImage : univ.image g = D := eq_of_subset_of_card_le
    (by rintro x hx; obtain ⟨i, -, rfl⟩ := mem_image.mp hx; exact hgD i)
    (by simpa [card_image_of_injective _ gMono.injective] using hD)
  have gGap (i j : Fin m) (hij : j.val = i.val + 1) : g j ≤ g i + k := by
    by_contra! h
    have hj := (hgHi j).trans (blockEnd j)
    obtain ⟨x, hx, hLo, hHi⟩ := unit_window (g i + 1) (by omega) (by omega)
    rw [← gImage] at hx
    obtain ⟨l, -, rfl⟩ := mem_image.mp hx
    have h₁ : i.val < l.val := gMono.lt_iff_lt.mp (by omega)
    have h₂ : l.val < j.val := gMono.lt_iff_lt.mp (by omega)
    omega
  have gapAvoid (i j : Fin m) (hij : j.val = i.val + 1)
      (p : ℕ) (hp2 : 2 ≤ p) (hpm : p ≤ m) : ¬ p ∣ (g j - g i) := by
    let b := min i.val (m - p)
    have hbi : b ≤ i.val := min_le_left _ _
    have hWindow : b + p ≤ m := by
      have hb : b ≤ m - p := min_le_right _ _
      omega
    have hjWindow : j.val < b + p := by
      dsimp [b]
      omega
    let embed (u : Fin p) : Fin m := ⟨b + u.val, by have := u.isLt; omega⟩
    let residue (u : Fin p) : Fin p :=
      ⟨(g (embed u) - (b * k + 1)) % p, Nat.mod_lt _ (by omega)⟩
    have residueSurj : Function.Surjective residue := by
      intro x
      have hEndBlock : (b + p) * k ≤ N :=
        (Nat.mul_le_mul_right k hWindow).trans hblocks
      have hprod : (b + p) * k = b*k + (k - 1)*p + p := calc
        (b + p) * k = b * k + k * p := by rw [Nat.add_mul, Nat.mul_comm p k]
        _ = b * k + ((k - 1) + 1) * p := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        _ = _ := by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      let a := b * k + 1 + x.val
      have hEnd : a + (k - 1) * p ≤ (b + p) * k := by
        have := x.isLt
        rw [hprod]
        dsimp [a]
        omega
      obtain ⟨t, ht, hmem⟩ := hits a p (by dsimp [a]; omega) (by omega) (hEnd.trans hEndBlock)
      rw [← gImage] at hmem
      obtain ⟨u, -, hu⟩ := mem_image.mp hmem
      have huLo : b ≤ u.val := by
        by_contra! h
        have hmul := Nat.mul_le_mul_right k (show u.val + 1 ≤ b by omega)
        have := hgHi u
        dsimp [a] at hu
        omega
      have huHi : u.val < b + p := by
        by_contra! h
        have hmul := Nat.mul_le_mul_right k h
        have huEnd := (Nat.add_le_add_left (Nat.mul_le_mul_right p (show t ≤ k - 1 by omega)) a).trans hEnd
        have := hgLo u
        omega
      let v : Fin p := ⟨u.val - b, by omega⟩
      have hv : embed v = u := Fin.ext (by dsimp [embed, v]; omega)
      refine ⟨v, Fin.ext ?_⟩
      change (g (embed v) - (b*k+1)) % p = x.val
      rw [hv, hu]
      have he : a + t*p - (b*k+1) = x.val + t*p := by dsimp [a]; omega
      rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
    have residueInj := Finite.injective_iff_surjective.mpr residueSurj
    intro hdiv
    obtain ⟨c, hc⟩ := hdiv
    have hmono : g i ≤ g j := gMono.monotone (show i.val ≤ j.val by omega)
    have he : g j = g i + c*p := by rw [Nat.mul_comm c p]; omega
    have hbase : b*k+1 ≤ g i := by
      have hmul := Nat.mul_le_mul_right k hbi
      have := hgLo i
      omega
    let u : Fin p := ⟨i.val - b, by omega⟩
    let v : Fin p := ⟨j.val - b, by omega⟩
    have hu : embed u = i := Fin.ext (by dsimp [embed, u]; omega)
    have hv : embed v = j := Fin.ext (by dsimp [embed, v]; omega)
    have hres : residue u = residue v := by
      apply Fin.ext
      change (g (embed u) - (b*k+1)) % p = (g (embed v) - (b*k+1)) % p
      rw [hu, hv]
      have hsub : g j - (b*k+1) = (g i - (b*k+1)) + c*p := by omega
      rw [hsub, Nat.add_mul_mod_self_right]
    have h := congrArg Fin.val (residueInj hres)
    dsimp [u, v] at h
    omega
  have gapBound (i j : Fin m) (hij : j.val = i.val + 1) : g j ≤ g i + l := by
    by_contra! h
    have hhi : g j - g i ≤ k := by have := gGap i j hij; omega
    obtain ⟨p, hp2, hpm, hdiv⟩ := hrough (g j - g i) (by omega) hhi
    exact gapAvoid i j hij p hp2 hpm hdiv
  have total : ∀ n (hn : n < m), g ⟨n, hn⟩ ≤ k + n*l := by
    intro n
    induction n with
    | zero =>
      intro hn
      simpa using hgHi ⟨0, hn⟩
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hnext := gapBound ⟨n, by omega⟩ ⟨n+1, hn⟩ rfl
      rw [Nat.succ_mul]
      omega
  let last : Fin m := ⟨m - 1, by omega⟩
  have hkN : k ≤ N := by
    have h := Nat.mul_le_mul_right k (show 1 ≤ m by omega)
    rw [one_mul] at h
    exact h.trans hblocks
  obtain ⟨x, hx, hxLo, _⟩ := unit_window (N - k + 1) (by omega) (by omega)
  rw [← gImage] at hx
  obtain ⟨u, -, rfl⟩ := mem_image.mp hx
  have hxlast : g u ≤ g last := gMono.monotone (show u.val ≤ last.val by dsimp [last]; omega)
  have htotal : g last ≤ k + (m - 1) * l := total (m - 1) last.isLt
  refine ⟨by omega, ?_⟩
  intro hsat a d ha hd hend
  obtain ⟨t, ht, hhit⟩ := hits a d ha hd hend
  rw [← gImage] at hhit
  obtain ⟨i, -, hi⟩ := mem_image.mp hhit
  have accumulate (u : Fin m) (n : ℕ) (hn : u.val + n < m) :
      g ⟨u.val + n, hn⟩ ≤ g u + n*l := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev := ih (by omega)
      have hnext := gapBound ⟨u.val + n, by omega⟩ ⟨u.val + n + 1, hn⟩ rfl
      have hindex : (⟨u.val + (n+1), hn⟩ : Fin m) = ⟨u.val + n + 1, hn⟩ :=
        Fin.ext (Nat.add_assoc _ _ _).symm
      rw [hindex, Nat.succ_mul]
      omega
  have hlastle := accumulate i (m - 1 - i.val) (by have := i.isLt; omega)
  have he : (⟨i.val + (m - 1 - i.val), by have := i.isLt; omega⟩ : Fin m) = last :=
    Fin.ext (by dsimp [last]; have := i.isLt; omega)
  rw [he] at hlastle
  have hprod : (m - 1)*l = i.val*l + (m - 1 - i.val)*l := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by have := i.isLt; omega)]
  have hiTotal := total i.val i.isLt
  change g i ≤ k + i.val*l at hiTotal
  exact ⟨t, ht, i.val, i.isLt, by omega⟩

theorem maxCard_lt_of_gap_bound {k m N l : ℕ} (hk : 1 < k)
    (hm : 2 ≤ m) (hblocks : m * k ≤ N)
    (hrough : ∀ x : ℕ, l < x → x ≤ k → ∃ p : ℕ, 2 ≤ p ∧ p ≤ m ∧ p ∣ x)
    (htail : 2 * k + (m - 1) * l ≤ N) : r k N < N - m := by
  by_contra! hbad
  exact (not_lt_of_ge htail) (gap_bound_structure hk hm hblocks hrough hbad).1

/-- At the boundary left out by the largest-gap theorem when the largest
permissible gap is `k-1`, a single new progression contributes exactly one
more required omission if `m+1` is coprime to `k-1`. -/
theorem maxCard_eq_at_gap_one_endpoint {k m : ℕ} (hk : 1 < k) (hm : 2 ≤ m)
    (hkMin : k.minFac ≤ m) (hGap : m < (k-1).minFac) :
    let N := (m+1)*(k-1)+1
    r k N = N-m-(if (m+1).Coprime (k-1) then 1 else 0) := by
  let l := k-1
  let N := (m+1)*l+1
  change r k N = N-m-(if (m+1).Coprime l then 1 else 0)
  have hl : 0 < l := by dsimp [l]; omega
  have hkl : k = l+1 := by dsimp [l]; omega
  have hGapL : m < l.minFac := hGap
  have hml := hGapL.trans_le (Nat.minFac_le hl)
  have hL : 1 < l := by omega
  have hmK : m ≤ k := by omega
  have hN : N+1 = 2*k+(m-1)*l := by
    dsimp [N]
    rw [show m+1 = (m-1)+2 by omega, hkl]
    ring
  have hNL : m*k ≤ N := by
    have h1 : (m+1)*k = N + m := by
      rw [hkl, Nat.mul_add, Nat.mul_one]
      dsimp [N]
      omega
    have h2 : (m+1)*k = m*k+k := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv : m ≤ N/k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).2 hNL
  have hupper : r k N ≤ N-m := (maxCard_le_sub_div hk N).trans (Nat.sub_le_sub_left hdiv N)
  have hrough (x : ℕ) (hx : l < x) (hxk : x ≤ k) :
      ∃ p : ℕ, 2 ≤ p ∧ p ≤ m ∧ p ∣ x := by
    have hx' : x = k := by omega
    rw [hx']
    exact ⟨k.minFac, (Nat.minFac_prime (by omega : k ≠ 1)).two_le, hkMin, Nat.minFac_dvd k⟩
  by_cases hcop : (m+1).Coprime l
  · rw [if_pos hcop]
    have hne : ¬ N-m ≤ r k N := by
      intro hbad
      have hsteps : 1 + (k-1)*(m+1) ≤ N := by
        change 1+l*(m+1) ≤ (m+1)*l+1
        rw [Nat.mul_comm l (m+1), Nat.add_comm 1]
      obtain ⟨j, hj, i, hi, he⟩ := (gap_bound_structure hk hm hNL hrough hbad).2 hN
        1 (m+1) (by decide) (by omega) hsteps
      have he' : j*(m+1) = (i+1)*l := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hD : m+1 ∣ (i+1)*l := by
        rw [← he', Nat.mul_comm j]
        exact dvd_mul_right _ _
      have hDi := hcop.dvd_mul_right.mp hD
      have hCon := Nat.le_of_dvd (by omega : 0 < i+1) hDi
      omega
    have hlow := maxCard_lower_of_shifted_modulus (k := k) (N := N-1)
      (l := l) (L := 1) (m := m) hk (by omega) (by decide) hL hkl hGap
      (by change N-1 ≤ (m+1)*l; dsimp [N]; omega) (by omega)
    have hmono := r_mono hk (show N-1 ≤ N by omega)
    omega
  · rw [if_neg hcop, Nat.sub_zero]
    apply le_antisymm hupper
    obtain ⟨p, hp, hpM, hpL⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hMp : m < p := hGap.trans_le (Nat.minFac_le_of_dvd hp.two_le hpL)
    have hpm : p ≤ m+1 := Nat.le_of_dvd (by omega) hpM
    obtain rfl : p = m+1 := by omega
    obtain ⟨j, hj⟩ := hpL
    have hjk : j < k := by
      have hjl : j ≤ l := by
        have hmul := Nat.mul_le_mul_right j (show 1 ≤ m+1 by omega)
        rw [Nat.one_mul, ← hj] at hmul
        exact hmul
      omega
    refine maxCard_lower_with_extra_step (l := l) (L := 1) hk (by omega) (by decide)
      hL hkl hGap (by omega) ?_
    intro a d ha hd hend
    have hStepBound : N ≤ (m+2)*(k-1) := by
      change (m+1)*l+1 ≤ (m+2)*l
      calc
        (m+1)*l+1 ≤ (m+1)*l+l := Nat.add_le_add_left hl ((m+1)*l)
        _ = ((m+1)+1)*l := by rw [Nat.add_mul (m+1) 1 l, Nat.one_mul]
        _ = _ := rfl
    have hdlt := step_le_of_length ha hend hStepBound
    obtain rfl : d = m+1 := by omega
    have ha1 : a = 1 := by
      change a+l*(m+1) ≤ (m+1)*l+1 at hend
      rw [Nat.mul_comm l (m+1)] at hend
      omega
    refine ⟨j, hjk, 0, by omega, ?_⟩
    rw [ha1, Nat.zero_mul, Nat.add_zero, Nat.mul_comm j, ← hj]
    omega

end Erdos142.ShortIntervals

#print axioms Erdos142.ShortIntervals.maxCard_eq_at_gap_one_endpoint

namespace Erdos142.ShortIntervals

open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- When `k-1` is the largest allowable gap, the exact disjoint-block
plateau can last through the first interval admitting a step-`m+1`
progression. The coprimality test determines which endpoint occurs. -/
theorem maxCard_eq_sub_blocks_iff_gap_one {k m N : ℕ} (hk : 1 < k) (hm : 2 ≤ m)
    (hkMin : k.minFac ≤ m) (hGap : m < (k-1).minFac) (hblocks : m*k ≤ N) :
    r k N = N-m ↔ N < (m+1)*(k-1)+1 ∨
      (N = (m+1)*(k-1)+1 ∧ ¬(m+1).Coprime (k-1)) := by
  let l := k-1
  let B := (m+1)*l+1
  change r k N = N-m ↔ N < B ∨ (N = B ∧ ¬(m+1).Coprime l)
  have hkl : k = l+1 := by dsimp [l]; omega
  have hl : 0 < l := by dsimp [l]; omega
  have hGapL : m < l.minFac := hGap
  have hml := hGapL.trans_le (Nat.minFac_le hl)
  have hL : 1 < l := by omega
  have hB : B+1 = 2*k+(m-1)*l := by
    dsimp [B]
    rw [show m+1 = (m-1)+2 by omega, hkl]
    ring
  have hrough (x : ℕ) (hx : l < x) (hxk : x ≤ k) :
      ∃ p : ℕ, 2 ≤ p ∧ p ≤ m ∧ p ∣ x := by
    have hx' : x = k := by omega
    rw [hx']
    exact ⟨k.minFac, (Nat.minFac_prime (by omega : k ≠ 1)).two_le, hkMin, Nat.minFac_dvd k⟩
  rcases lt_trichotomy N B with hlt | heq | hgt
  · have hdiv : m ≤ N/k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).2 hblocks
    have hlo := maxCard_lower_of_shifted_modulus (l := l) (L := 1) (m := m) hk (by omega)
      (by decide) hL hkl hGap (by change N ≤ (m+1)*l; dsimp [B] at hlt; omega)
      (by omega)
    exact iff_of_true (le_antisymm ((maxCard_le_sub_div hk N).trans
      (Nat.sub_le_sub_left hdiv N)) hlo) (Or.inl hlt)
  · subst N
    have hval : r k B = B-m-(if (m+1).Coprime l then 1 else 0) :=
      maxCard_eq_at_gap_one_endpoint hk hm hkMin hGap
    have hBm : m < B := by
      have hmb := Nat.mul_le_mul_left m (show 1 ≤ k by omega)
      rw [Nat.mul_one] at hmb
      have hdiff : (m+1)*k = B+m := by
        rw [hkl, Nat.mul_add, Nat.mul_one]
        dsimp [B]
        omega
      have hsum : (m+1)*k = m*k+k := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hval]
    simp only [lt_irrefl, false_or, true_and]
    constructor
    · intro h hc
      rw [if_pos hc] at h
      omega
    · intro hc
      rw [if_neg hc, Nat.sub_zero]
  · have hlt' := maxCard_lt_of_gap_bound hk hm hblocks hrough (by omega : 2*k+(m-1)*l ≤ N)
    exact iff_of_false (ne_of_lt hlt') (by omega)

theorem maxCard_fifty_at_344 : r 50 344 = 338 := by
  have h := maxCard_eq_at_gap_one_endpoint (k := 50) (m := 6)
    (by decide) (by decide) (by norm_num) (by norm_num)
  change r 50 344 = 344 - 6 - (if (7 : ℕ).Coprime 49 then 1 else 0) at h
  rw [if_neg (by decide : ¬(7 : ℕ).Coprime 49)] at h
  exact h

theorem maxCard_thirty_at_117 : r 30 117 = 113 := by
  have h := maxCard_eq_at_gap_one_endpoint (k := 30) (m := 3)
    (by decide) (by decide) (by norm_num) (by norm_num)
  change r 30 117 = 117 - 3 - (if (4 : ℕ).Coprime 29 then 1 else 0) at h
  rw [if_pos (by decide : (4 : ℕ).Coprime 29)] at h
  exact h

end Erdos142.ShortIntervals

#print axioms Erdos142.ShortIntervals.maxCard_eq_sub_blocks_iff_gap_one
#print axioms Erdos142.ShortIntervals.maxCard_fifty_at_344
#print axioms Erdos142.ShortIntervals.maxCard_thirty_at_117

namespace Erdos142.ShortIntervals

open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Exactly one more term is omitted once the `k-1` gap bound fails. -/
theorem maxCard_eq_after_gap_one_endpoint {k m : ℕ} (hk : 1 < k) (hm : 2 ≤ m)
    (hkMin : k.minFac ≤ m) (hGap : m < (k-1).minFac) :
    let N := (m+1)*(k-1)+2
    r k N = N-m-1 := by
  let l := k-1
  let B := (m+1)*l+1
  let N := B+1
  change r k N = N-m-1
  have hkl : k = l+1 := by dsimp [l]; omega
  have hl : 0 < l := by dsimp [l]; omega
  have hGapL : m < l.minFac := hGap
  have hml := hGapL.trans_le (Nat.minFac_le hl)
  have hL : 1 < l := by omega
  have hB : N = 2*k+(m-1)*l := by
    dsimp [N, B]
    rw [show m+1 = (m-1)+2 by omega, hkl]
    ring
  have hNL : m*k ≤ B := by
    have h1 : (m+1)*k = B + m := by
      rw [hkl, Nat.mul_add, Nat.mul_one]
      dsimp [B]
      omega
    have h2 : (m+1)*k = m*k+k := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hrough (x : ℕ) (hx : l < x) (hxk : x ≤ k) :
      ∃ p : ℕ, 2 ≤ p ∧ p ≤ m ∧ p ∣ x := by
    have hx' : x = k := by omega
    rw [hx']
    exact ⟨k.minFac, (Nat.minFac_prime (by omega : k ≠ 1)).two_le, hkMin, Nat.minFac_dvd k⟩
  have hU := maxCard_lt_of_gap_bound hk hm (hNL.trans (by omega : B ≤ N)) hrough (by omega)
  suffices hlow : N-m-1 ≤ r k N by omega
  by_cases hcop : (m+1).Coprime l
  · have hnext : m+1 < l.minFac := by
      by_contra! h
      have hEq : l.minFac = m+1 := by omega
      have hD : m+1 ∣ l := hEq ▸ Nat.minFac_dvd l
      exact (by omega : m+1 ≠ 1) (Nat.eq_one_of_dvd_coprimes hcop (dvd_refl (m+1)) hD)
    have hstep : N ≤ ((m+1)+1)*l := by
      change (m+1)*l+1+1 ≤ ((m+1)+1)*l
      rw [Nat.add_mul (m+1) 1 l, Nat.one_mul]
      omega
    have hhi : N < 2*k + ((m+1)-1)*l := by
      rw [Nat.add_sub_cancel, hkl]
      have hN' : N = m*l+l+2 := by dsimp [N, B]; rw [Nat.add_mul, Nat.one_mul]
      omega
    have h := maxCard_lower_of_shifted_modulus (l := l) (L := 1) (m := m+1) hk (by omega)
      (by decide) hL hkl hnext hstep hhi
    omega
  · have hval : r k B = B-m-(if (m+1).Coprime l then 1 else 0) :=
      maxCard_eq_at_gap_one_endpoint hk hm hkMin hGap
    rw [if_neg hcop, Nat.sub_zero] at hval
    have hr := r_mono hk (show B ≤ N by omega)
    omega

/-- At least `m` holes are forced once the step-`m` progression appears, as
long as every step through `m` is coprime to the predecessor modulus and
`m` is at least the least prime factor of `k`. -/
theorem maxCard_eq_band_pred_minFac {k m N : ℕ} (hk : 1 < k)
    (hkm : k.minFac ≤ m) (hml : m < (k-1).minFac)
    (hlo : m*(k-1) < N) (hhi : N ≤ (m+1)*(k-1)) :
    r k N = N-m := by
  let l := k-1
  have hkl : k = l+1 := by dsimp [l]; omega
  have hL : 0 < l := by dsimp [l]; omega
  have hGap : m < l.minFac := hml
  have hmL : m < l := hGap.trans_le (Nat.minFac_le hL)
  have hkMin : 2 ≤ k.minFac := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have hm : 2 ≤ m := hkMin.trans hkm
  have hLo : m*l < N := hlo
  have hHi : N ≤ (m+1)*l := hhi
  have hB : (m+1)*l+2 = 2*k+(m-1)*l := by
    rw [show m+1 = (m-1)+2 by omega, hkl]
    ring
  apply le_antisymm _ (maxCard_lower_of_shifted_modulus (l := l) (L := 1) (m := m)
    hk (by omega) (by decide) (by omega) hkl hGap hHi (by omega))
  by_cases hEq : m = k.minFac
  · rw [hEq]
    apply maxCard_le_sub_minFac_of_first_drop hk
    rwa [← hEq]
  · let q := m-1
    have hq : k.minFac ≤ q := by dsimp [q]; omega
    have hqm : q+1=m := by dsimp [q]; omega
    have hqk : q*k ≤ N := by
      rw [hkl, Nat.mul_add, Nat.mul_one]
      have hh : m*l = q*l+l := by rw [← hqm, Nat.add_mul, Nat.one_mul]
      omega
    have hqc : (q+1).Coprime (k-1) := by
      rw [hqm]
      exact (Nat.coprime_of_lt_minFac (by omega : m ≠ 0) hml).symm
    have hqGap : q < (k-1).minFac := by
      change q < l.minFac
      omega
    have hnot : r k N ≠ N-q := by
      intro h
      rcases (maxCard_eq_sub_blocks_iff_gap_one hk (hkMin.trans hq) hq hqGap hqk).mp h with
          hlt | ⟨_, hfalse⟩
      · rw [hqm] at hlt
        omega
      · exact hfalse hqc
    have hdiv : q ≤ N/k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).2 hqk
    have hupper := (maxCard_le_sub_div hk N).trans (Nat.sub_le_sub_left hdiv N)
    omega

/-- The band theorem for prime predecessor modulus. -/
theorem maxCard_eq_band_pred_prime {k m N : ℕ} (hk : 4 ≤ k)
    (hp : (k-1).Prime) (hm : 2 ≤ m) (hml : m < k-1)
    (hlo : m*(k-1) < N) (hhi : N ≤ (m+1)*(k-1)) :
    r k N = N-m := by
  have hodd : (k-1) % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
  exact maxCard_eq_band_pred_minFac (by omega)
    ((Nat.minFac_le_of_dvd (by decide) h2).trans hm)
    (by rwa [hp.minFac_eq]) hlo hhi

end Erdos142.ShortIntervals

#print axioms Erdos142.ShortIntervals.maxCard_eq_after_gap_one_endpoint
#print axioms Erdos142.ShortIntervals.maxCard_eq_band_pred_prime

namespace Erdos142.ShortIntervals

open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- If `k-1` is an odd prime, the maximum progression-free cardinality is
known exactly for every interval through length `(k-1)^2`. -/
theorem maxCard_eq_pred_prime_to_square {k N : ℕ} (hk : 4 ≤ k)
    (hp : (k-1).Prime) (hN : N ≤ (k-1)^2) :
    r k N = N - (N-1)/(k-1) := by
  let l := k-1
  let m := (N-1)/l
  change r k N = N-m
  have hkl : k = l+1 := by dsimp [l]; omega
  have hpL : l.Prime := hp
  have hL : 0 < l := by dsimp [l]; omega
  have hk' : 1 < k := by omega
  have hNk : N ≤ l*l := by simpa only [pow_two] using hN
  have hml : m < l := (Nat.div_lt_iff_lt_mul hL).2 (by
    have hLL := Nat.mul_pos hL hL
    omega)
  have hmlow : m*l ≤ N-1 := Nat.div_mul_le_self _ _
  have hHi' : N-1 < (m+1)*l := (Nat.div_lt_iff_lt_mul hL).1 (by
    change m < m+1
    omega)
  have hHi : N ≤ (m+1)*l := by omega
  have hU : r k N ≤ N := (maxCard_le_sub_div hk' N).trans (Nat.sub_le _ _)
  by_cases hm : m = 0
  · rw [hm, Nat.sub_zero]
    have hkN : N < k := by rw [hm, zero_add, one_mul] at hHi; omega
    apply le_antisymm hU
    have hC := le_r_of_cover hk' (N := N) (D := ∅) (Finset.empty_subset _) (by
      intro a d ha hd hend
      have hmul := Nat.mul_le_mul_left (k-1) (show 1 ≤ d by omega)
      rw [Nat.mul_one] at hmul
      omega)
    simpa only [card_empty, Nat.sub_zero] using hC
  by_cases hm1 : m = 1
  · rw [hm1]
    have hlow : m*l < N := by
      have hpos : 0 < m*l := Nat.mul_pos (by omega) hL
      omega
    have h2 : N ≤ 2*l := by simpa only [hm1] using hHi
    have hodd : l % 2 = 1 := hpL.eq_two_or_odd.resolve_left (by dsimp [l]; omega)
    have hkd : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have hkMin : k.minFac = 2 := le_antisymm (Nat.minFac_le_of_dvd (by decide) hkd)
      ((Nat.minFac_prime (by omega : k ≠ 1)).two_le)
    have hkN : k ≤ N := by rw [hm1, one_mul] at hlow; omega
    have hnDiv : N/k = 1 := by
      have hle : 1 ≤ N/k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).2 (by simpa)
      have hlt : N/k < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).2 (by omega)
      omega
    have h := maxCard_eq_sub_div_of_le_minFac_mul hk' (N := N) (by
      rw [hkMin]
      exact h2)
    simpa only [hnDiv] using h
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hmge : 2 ≤ m := Nat.succ_le_of_lt
    (lt_of_le_of_ne (Nat.succ_le_of_lt hmpos) (fun he => hm1 he.symm))
  have hlow : m*l < N := by
    have hpos := Nat.mul_pos hmpos hL
    omega
  exact maxCard_eq_band_pred_prime hk hp hmge hml hlow hHi

end Erdos142.ShortIntervals

#print axioms Erdos142.ShortIntervals.maxCard_eq_pred_prime_to_square

namespace Erdos142.ShortIntervals

open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- At the next two lengths, the maximum cardinality first grows by one
and then stays constant. -/
theorem maxCard_eq_pred_prime_square_successors {k : ℕ} (hk : 4 ≤ k)
    (hp : (k-1).Prime) :
    r k ((k-1)^2+1) = (k-1)^2+1-(k-2) ∧
      r k ((k-1)^2+2) = (k-1)^2+2-(k-1) := by
  let l := k-1
  change r k (l^2+1) = l^2+1-(k-2) ∧ r k (l^2+2) = l^2+2-l
  rw [pow_two]
  have hl : 3 ≤ l := by dsimp [l]; omega
  have hpL : l.Prime := hp
  have hlodd := hpL.eq_two_or_odd.resolve_left (by omega : l ≠ 2)
  have hkMin : k.minFac ≤ l-1 := by
    have hkEven : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by dsimp [l] at hlodd; omega)
    exact (Nat.minFac_le_of_dvd (by decide) hkEven).trans (by omega)
  have hGap : l-1 < (k-1).minFac := by change l-1 < l.minFac; rw [hpL.minFac_eq]; omega
  have hq : (l-1)+1=l := Nat.sub_add_cancel (by omega)
  have hpre : k-2=l-1 := by dsimp [l]; omega
  have hnot : ¬l.Coprime l := by
    intro h
    have he := Nat.eq_one_of_dvd_coprimes h (dvd_refl l) (dvd_refl l)
    omega
  have hB := maxCard_eq_at_gap_one_endpoint (k := k) (m := l-1)
    (by omega) (by omega) hkMin hGap
  change r k (((l-1)+1)*l+1) = ((l-1)+1)*l+1-(l-1)-
    (if ((l-1)+1).Coprime l then 1 else 0) at hB
  rw [hq, if_neg hnot, Nat.sub_zero] at hB
  have hC := maxCard_eq_after_gap_one_endpoint (k := k) (m := l-1)
    (by omega) (by omega) hkMin hGap
  change r k (((l-1)+1)*l+2) = ((l-1)+1)*l+2-(l-1)-1 at hC
  rw [hq] at hC
  exact ⟨by simpa only [hpre] using hB, by omega⟩

end Erdos142.ShortIntervals

#print axioms Erdos142.ShortIntervals.maxCard_eq_pred_prime_square_successors

namespace Erdos142.ShortIntervals

/-- Exact cardinalities through the first non-coprime step for the
predecessor modulus. Before the first non-coprime step for `k` itself,
the original disjoint-block upper bound is attained. -/
theorem maxCard_eq_to_pred_minFac_mul {k N : ℕ} (hk : 1 < k)
    (hN : N ≤ (k-1).minFac*(k-1)) :
    r k N =
      if N ≤ k.minFac*(k-1) then N - N/k else N - (N-1)/(k-1) := by
  by_cases hcut : N ≤ k.minFac*(k-1)
  · rw [if_pos hcut]
    exact maxCard_eq_sub_div_of_le_minFac_mul hk hcut
  · rw [if_neg hcut]
    let l := k-1
    let m := (N-1)/l
    change r k N = N-m
    have hl : 0 < l := by dsimp [l]; omega
    have hProd : 0 < l.minFac*l := Nat.mul_pos (Nat.minFac_pos l) hl
    have hLo : k.minFac*l < N := Nat.lt_of_not_ge hcut
    have hHi : N ≤ l.minFac*l := hN
    have hkm : k.minFac ≤ m := (Nat.le_div_iff_mul_le hl).2 (by omega)
    have hml : m < l.minFac := (Nat.div_lt_iff_lt_mul hl).2 (by omega)
    have hsub : m*l ≤ N-1 := Nat.div_mul_le_self _ _
    have hnext : N-1 < (m+1)*l := (Nat.div_lt_iff_lt_mul hl).1 (Nat.lt_succ_self m)
    exact maxCard_eq_band_pred_minFac hk hkm hml
      (by change m*l < N; omega) (by change N ≤ (m+1)*l; omega)

/-- When the modulus `k` loses its sharpness first, the first two
lengths after the predecessor-modulus range have the same cardinality. -/
theorem maxCard_eq_pred_minFac_successors {k : ℕ} (hk : 1 < k)
    (hlt : k.minFac < (k-1).minFac) :
    let T := (k-1).minFac*(k-1)
    r k (T+1) = T+2-(k-1).minFac ∧ r k (T+2) = T+2-(k-1).minFac := by
  let l := k-1
  let p := l.minFac
  let m := p-1
  have hlt' : k.minFac < p := hlt
  have hmK : k.minFac ≤ m := by dsimp [m]; omega
  have hm : 2 ≤ m := ((Nat.minFac_prime (by omega : k ≠ 1)).two_le).trans hmK
  have hGap : m < (k-1).minFac := by
    change p-1 < p
    omega
  have hq : m+1=p := by dsimp [m]; omega
  have hnot : ¬p.Coprime l := by
    intro h
    have he := Nat.eq_one_of_dvd_coprimes h (dvd_refl p) (Nat.minFac_dvd l)
    omega
  have hB := maxCard_eq_at_gap_one_endpoint (k := k) (m := m) hk hm hmK hGap
  change r k ((m+1)*l+1) = (m+1)*l+1-m-(if (m+1).Coprime l then 1 else 0) at hB
  rw [hq, if_neg hnot, Nat.sub_zero] at hB
  have hC := maxCard_eq_after_gap_one_endpoint (k := k) (m := m) hk hm hmK hGap
  change r k ((m+1)*l+2) = (m+1)*l+2-m-1 at hC
  rw [hq] at hC
  change r k (p*l+1) = p*l+2-p ∧ r k (p*l+2) = p*l+2-p
  exact ⟨by omega, by omega⟩

theorem maxCard_twenty_six_at_125 : r 26 125 = 121 := by
  have h := maxCard_eq_to_pred_minFac_mul (k := 26) (N := 125) (by decide) (by norm_num)
  norm_num at h
  exact h

theorem maxCard_twenty_six_at_126_127 : r 26 126 = 122 ∧ r 26 127 = 122 := by
  have h := maxCard_eq_pred_minFac_successors (k := 26) (by decide) (by norm_num)
  norm_num at h
  exact h

end Erdos142.ShortIntervals

#print axioms Erdos142.ShortIntervals.maxCard_eq_band_pred_minFac
#print axioms Erdos142.ShortIntervals.maxCard_eq_to_pred_minFac_mul
#print axioms Erdos142.ShortIntervals.maxCard_eq_pred_minFac_successors
#print axioms Erdos142.ShortIntervals.maxCard_twenty_six_at_125
#print axioms Erdos142.ShortIntervals.maxCard_twenty_six_at_126_127

/-
After the predecessor modulus admits its first non-coprime step, a second
nearby modulus can account exactly for the next band of interval lengths.
-/

namespace Erdos142.ShortIntervals

open OMA.R_Erdos142_erdos_142_variants_lower_R3

private theorem second_modulus_step_bound {k j m N : ℕ} (hm : 2 ≤ m)
    (hGap : 2 ≤ k-j) (hN : N < 2*k+(m-1)*j) : N ≤ (m+1)*(k-1) := by
  have hkj : k = j + (k-j) := (Nat.add_sub_of_le (by omega : j ≤ k)).symm
  have hsplit : (m + 1) * k = 2*k + (m-1)*k := by
    rw [← Nat.add_mul, show 2+(m-1)=m+1 by omega]
  have hshift : (m - 1) * k = (m - 1) * j + (m - 1) * (k - j) := by
    rw [← Nat.mul_add, ← hkj]
  have hreserve : m ≤ (m - 1) * (k - j) := by
    have hmul := Nat.mul_le_mul_left (m - 1) hGap
    rw [Nat.mul_comm (m - 1) 2] at hmul
    omega
  have hstep_eq : (m + 1) * (k - 1) = (m + 1) * k - (m + 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- The band immediately after the predecessor modulus first fails is
determined by the next largest permissible gap, when that gap is close
enough to the progression length. -/
theorem maxCard_eq_next_pred_band {k j N : ℕ} (hk : 1 < k)
    (hlt : k.minFac < (k-1).minFac) (hGap : 2 ≤ k-j) (hclose : k-j < j)
    (hjMin : (k-1).minFac < j.minFac)
    (hmax : ∀ x : ℕ, j < x → x ≤ k → x.minFac ≤ (k-1).minFac)
    (hblocks : (k-1).minFac*k ≤ 2*k+((k-1).minFac-1)*j)
    (hlo : (k-1).minFac*(k-1)+2 ≤ N) :
    r k N = N-(k-1).minFac ↔ N < 2*k+((k-1).minFac-1)*j := by
  let p := (k-1).minFac
  change p*k ≤ 2*k+(p-1)*j at hblocks
  change p*(k-1)+2 ≤ N at hlo
  change r k N = N-p ↔ N < 2*k+(p-1)*j
  have hp : 2 ≤ p := ((Nat.minFac_prime (by omega : k ≠ 1)).two_le).trans hlt.le
  have hkj : k = j+(k-j) := (Nat.add_sub_of_le (by omega : j ≤ k)).symm
  constructor
  · intro hr
    by_contra! hN
    have hrough (x : ℕ) (hx : j < x) (hxk : x ≤ k) :
        ∃ q : ℕ, 2 ≤ q ∧ q ≤ p ∧ q ∣ x :=
      ⟨x.minFac, (Nat.minFac_prime (by omega : x ≠ 1)).two_le,
        hmax x hx hxk, Nat.minFac_dvd x⟩
    exact (ne_of_lt (maxCard_lt_of_gap_bound hk hp (hblocks.trans hN) hrough hN)) hr
  · intro hN
    have hsub := (maxCard_eq_pred_minFac_successors hk hlt).2
    change r k (p*(k-1)+2) = p*(k-1)+2-p at hsub
    have hpLE : p ≤ p*(k-1)+2 := by
      have h := Nat.mul_le_mul_left p (show 1 ≤ k-1 by omega)
      rw [Nat.mul_one] at h
      omega
    have hU := maxCard_deficiency_mono hk hlo
    rw [hsub] at hU
    refine le_antisymm (by omega) ?_
    exact maxCard_lower_of_shifted_modulus hk (by omega) (by omega) hclose hkj
      hjMin (second_modulus_step_bound hp hGap hN) hN

/-- The first length beyond the second modulus band has one more omission. -/
theorem maxCard_eq_at_next_pred_band_end {k j : ℕ} (hk : 1 < k)
    (hlt : k.minFac < (k-1).minFac) (hGap : 2 ≤ k-j) (hclose : k-j < j)
    (hjMin : (k-1).minFac < j.minFac)
    (hmax : ∀ x : ℕ, j < x → x ≤ k → x.minFac ≤ (k-1).minFac)
    (hblocks : (k-1).minFac*k ≤ 2*k+((k-1).minFac-1)*j) :
    let B := 2*k+((k-1).minFac-1)*j
    r k B = B-(k-1).minFac-1 := by
  let p := (k-1).minFac
  let B := 2*k+(p-1)*j
  change p*k ≤ B at hblocks
  change r k B = B-p-1
  have hp : 3 ≤ p := by
    have h := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
    change k.minFac < p at hlt
    omega
  have hEq : p*k = p*(k-1)+p := by
    conv_lhs => rw [show k = k-1+1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have hN : p*(k-1)+2 ≤ B-1 := by omega
  have hNB : B-1 < 2*k+(p-1)*j := by change B-1 < B; omega
  have hM := (maxCard_eq_next_pred_band hk hlt hGap hclose hjMin hmax hblocks hN).2 hNB
  have hM' := r_mono hk (show B-1 ≤ B by omega)
  rw [hM] at hM'
  have hnot := (maxCard_eq_next_pred_band hk hlt hGap hclose hjMin hmax hblocks
    (show p*(k-1)+2 ≤ B by omega)).not.2 (show ¬ B < 2*k+(p-1)*j by change ¬ B < B; omega)
  have hdiv : p ≤ B/k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).2 hblocks
  have hU := (maxCard_le_sub_div hk B).trans (Nat.sub_le_sub_left hdiv B)
  omega

private theorem next_26_max (x : ℕ) (hx : 23 < x) (hx' : x ≤ 26) :
    x.minFac ≤ (26-1).minFac := by
  interval_cases x <;> norm_num

theorem maxCard_twenty_six_127_to_143 {N : ℕ} (hlo : 127 ≤ N) (hhi : N ≤ 143) :
    r 26 N = N-5 := by
  have h := maxCard_eq_next_pred_band (k := 26) (j := 23) (N := N)
    (by decide) (by norm_num) (by decide) (by decide) (by norm_num)
    next_26_max (by norm_num)
  norm_num at h
  exact (h hlo).2 (by omega)

theorem maxCard_twenty_six_at_144 : r 26 144 = 138 := by
  have h := maxCard_eq_at_next_pred_band_end (k := 26) (j := 23)
    (by decide) (by norm_num) (by decide) (by decide) (by norm_num) next_26_max (by norm_num)
  norm_num at h
  exact h

end Erdos142.ShortIntervals

#print axioms Erdos142.ShortIntervals.maxCard_eq_next_pred_band
#print axioms Erdos142.ShortIntervals.maxCard_eq_at_next_pred_band_end
#print axioms Erdos142.ShortIntervals.maxCard_twenty_six_127_to_143
#print axioms Erdos142.ShortIntervals.maxCard_twenty_six_at_144

namespace Erdos142.ShortIntervals

open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- When the predecessor is composite and the next odd candidate `k-3`
admits every step through `p = minFac (k-1)`, that candidate determines the
entire next band. Compositeness ensures enough complete blocks at its endpoint. -/
theorem maxCard_eq_next_pred_band_of_sub_three {k : ℕ} (hk : 1 < k)
    (hlt : k.minFac < (k-1).minFac) (hcomp : ¬ (k-1).Prime)
    (hrough : (k-1).minFac < (k-3).minFac) :
    let p := (k-1).minFac
    let B := 2*k+(p-1)*(k-3)
    (∀ N, p*(k-1)+2 ≤ N → (r k N = N-p ↔ N < B)) ∧ r k B = B-p-1 := by
  let l := k-1
  let p := l.minFac
  let j := k-3
  change (∀ N, p*l+2 ≤ N → (r k N = N-p ↔ N < 2*k+(p-1)*j)) ∧
    r k (2*k+(p-1)*j) = (2*k+(p-1)*j)-p-1
  have hl : 0 < l := by dsimp [l]; omega
  have hkp : 2 ≤ k.minFac := (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have hlt' : k.minFac < p := hlt
  have hp : 3 ≤ p := by omega
  have hsquare : p*p ≤ l := by
    have := Nat.minFac_sq_le_self hl hcomp
    simpa only [pow_two] using this
  have hp3 : 3*p ≤ p*p := Nat.mul_le_mul_right p hp
  have hkTen : 10 ≤ k := by dsimp [l] at hsquare; omega
  have hkj : k = j+3 := by dsimp [j]; omega
  have hclose : k-j < j := by dsimp [j]; omega
  have hgap : 2 ≤ k-j := by dsimp [j]; omega
  have hEven : k % 2 = 0 := by
    by_contra! hOdd
    have hd : 2 ∣ l := Nat.dvd_of_mod_eq_zero (by dsimp [l]; omega)
    have h2 : p ≤ 2 := Nat.minFac_le_of_dvd (by decide) hd
    omega
  have hmax (x : ℕ) (hx : j < x) (hx' : x ≤ k) : x.minFac ≤ p := by
    have hc : x = k-2 ∨ x = k-1 ∨ x = k := by dsimp [j] at hx; omega
    rcases hc with he | he | he
    · rw [he]
      have hd : 2 ∣ k-2 := Nat.dvd_of_mod_eq_zero (by omega)
      exact (Nat.minFac_le_of_dvd (by decide) hd).trans (by omega)
    · rw [he]
    · rw [he]
      exact hlt'.le
  have hpk : p*k ≤ 2*k+(p-1)*j := by
    have hE : (p-1)*k = (p-1)*j+3*(p-1) := by
      rw [hkj, Nat.mul_add, Nat.mul_comm (p-1) 3]
    have hP : p*k = (p-1)*k+k := calc
      p*k = ((p-1)+1)*k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨fun N hN => maxCard_eq_next_pred_band hk hlt hgap hclose hrough hmax hpk hN,
    maxCard_eq_at_next_pred_band_end hk hlt hgap hclose hrough hmax hpk⟩

end Erdos142.ShortIntervals

#print axioms Erdos142.ShortIntervals.maxCard_eq_next_pred_band_of_sub_three

namespace Erdos142.ShortIntervals

/-- Each odd prime occurs as the predecessor's least prime factor in
arbitrarily large examples where the second modulus band applies. -/
theorem exists_large_sub_three_example {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (L : ℕ) : ∃ k > L, k.minFac = 2 ∧ (k-1).minFac = p ∧
      ¬(k-1).Prime ∧ p < (k-3).minFac := by
  let F := (p-1).factorial
  let a := 1+(L+1)*p
  let t := F*a
  let k := t+2
  let l := t+1
  let j := t-1
  have hF : 0 < F := Nat.factorial_pos _
  have hat : a ≤ t := by
    have hm := Nat.mul_le_mul_right a (show 1 ≤ F by omega)
    simpa only [Nat.one_mul] using hm
  have hpa : p < a := by
    have hm := Nat.mul_le_mul_right p (show 1 ≤ L+1 by omega)
    rw [Nat.one_mul] at hm
    dsimp [a]
    omega
  have hLa : L < a := by
    have hm := Nat.mul_le_mul_left (L+1) (show 1 ≤ p by omega)
    rw [Nat.mul_one] at hm
    dsimp [a]
    omega
  have hF2 : 2 ∣ F := Nat.dvd_factorial (by decide) (by omega)
  have hTwo : 2 ∣ k := Nat.dvd_add (hF2.mul_right a) (dvd_refl 2)
  have hkMin : k.minFac = 2 := le_antisymm
    (Nat.minFac_le_of_dvd (by decide) hTwo)
    (Nat.minFac_prime (by dsimp [k]; omega)).two_le
  have hpl : p ∣ l := by
    let : Fact p.Prime := ⟨hp⟩
    have hFz : (F : ZMod p) = -1 := ZMod.wilsons_lemma p
    have hAz : (a : ZMod p) = 1 := by
      dsimp [a]
      push_cast
      simp
    apply (ZMod.natCast_eq_zero_iff l p).mp
    change ((F*a+1 : ℕ) : ZMod p) = 0
    push_cast
    rw [hFz, hAz]
    simp
  have hlMin : l.minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hpl)
    by_contra! h
    have hq : Nat.Prime l.minFac := Nat.minFac_prime (by dsimp [l]; omega)
    have hd : l.minFac ∣ F := Nat.dvd_factorial hq.pos (by omega)
    have hD : l.minFac ∣ 1 :=
      (Nat.dvd_add_right (hd.mul_right a)).mp (Nat.minFac_dvd l)
    exact hq.not_dvd_one hD
  have hlComp : ¬l.Prime := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp h).mp hpl
    dsimp [l] at he
    omega
  have hjMin : p < j.minFac := by
    by_contra! h
    have hq : Nat.Prime j.minFac := Nat.minFac_prime (by dsimp [j]; omega)
    rcases lt_or_eq_of_le h with hlt | heq
    · have hd : j.minFac ∣ F := Nat.dvd_factorial hq.pos (by omega)
      have he : t = j+1 := by dsimp [j]; omega
      have ht : j.minFac ∣ t := hd.mul_right a
      rw [he] at ht
      exact hq.not_dvd_one ((Nat.dvd_add_right (Nat.minFac_dvd j)).mp ht)
    · have hj : p ∣ j := heq ▸ Nat.minFac_dvd j
      have he : l = j+2 := by dsimp [l, j]; omega
      rw [he] at hpl
      have h2 : p ∣ 2 := (Nat.dvd_add_right hj).mp hpl
      exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h2)
  have hkl : k-1 = l := by rfl
  have hkj : k-3 = j := by dsimp [k, j]; omega
  refine ⟨k, by dsimp [k]; omega, hkMin, ?_⟩
  rw [hkl, hkj]
  exact ⟨hlMin, hlComp, hjMin⟩

end Erdos142.ShortIntervals

#print axioms Erdos142.ShortIntervals.exists_large_sub_three_example
