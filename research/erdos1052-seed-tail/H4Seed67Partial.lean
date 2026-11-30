import Mathlib

/-!
# A checked reduction for the zero-charge state at 67

The arithmetic certificate closes the other successors of the state through 67.
The remaining hypothesis is the child through 79.
-/

open Finset

namespace SevenCutoff

def ordinary (k j : ℕ) (U : Finset ℕ) : ℕ := 2^k*3^j*(∏f∈U,f)-1

abbrev Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop

def Step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))


abbrev State := ℕ × ℕ × ℕ × Finset ℕ
def Forest : Family
  | 0 => fun _ _ _ _ => False
  | n+1 => fun b c D X => Step (fun _ => Forest n) n b c D X

def Composite (ds : List ℕ) (q : ℕ) : Prop :=
  q < 2 ∨ ∃ d∈ds, 1 < d ∧ d < q ∧ q%d = 0

instance (ds : List ℕ) (q : ℕ) : Decidable (Composite ds q) := by
  unfold Composite
  infer_instance

theorem prime_survives (ds : List ℕ) {q : ℕ} (hp : q.Prime) : ¬ Composite ds q := by
  rintro (hlt | ⟨d,_,hlo,hhi,hd⟩)
  · exact (not_lt_of_ge hp.two_le) hlt
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega

def Local (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1
    q<z ∨ q∈({23,137,547}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
    1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
    1 ≤ k.val → z ≤ q → q ≤ H → j.val≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f ∨ Composite ds q) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
    1 ≤ k.val → b<y → y<z → y∉({23,137,547}:Finset ℕ) →
    (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ kids ∨ Composite ds y

set_option synthInstance.maxSize 2048 in
instance (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) :
    Decidable (Local ds b c D X z H e cost rate kids) := by
  dsimp only [Local]
  infer_instance

theorem verified {l b c D z H e : ℕ} {X : Finset ℕ} (ds : List ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State)
    (h : Local ds b c D X z H e cost rate kids)
    (next : ∀ s∈kids, Forest l s.1 s.2.1 s.2.2.1 s.2.2.2) :
    Forest (l+1) b c D X := by
  change Step Forest l b c D X
  obtain ⟨he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  right
  refine ⟨z,H,e,cost,rate,he,hH,hr,hbase,hprice,?_,?_,?_,hgap,?_⟩
  · intro k
    rcases hm k with ha|ha|ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl (fun hp => prime_survives ds hp ha))
  · dsimp only
    intro j U hU hj hlo hhi hmod hp
    exact prime_survives ds hp (hd j U hU hj hlo hhi hmod)
  · dsimp only
    intro k j U hU hk hlo hhi hp hordinary
    exact (hfee k j U hU hk hlo hhi hordinary).resolve_right (prime_survives ds hp)
  · dsimp only
    intro k j U hU hk hlo hhi hp hn
    exact next _ ((hkid k j U hU hk hlo hhi hn).resolve_right (prime_survives ds hp))

theorem enough {l b c D : ℕ} {X : Finset ℕ} (h : 2*(3^(c+1)*(∏f∈X,f)) ≤ D) :
    Forest (l+1) b c D X :=
  Or.inl h

/-- A compact certificate reuses named states when several branches meet. -/
abbrev Good (l : ℕ) (s : State) : Prop := Forest l s.1 s.2.1 s.2.2.1 s.2.2.2

private def prices (xs : List (ℕ × ℚ)) (fallback : ℚ) (p : ℕ) : ℚ :=
  match xs with
  | [] => fallback
  | (x,w)::rest => if p=x then w else prices rest fallback p

def firstAbove (z j : ℕ) (U : Finset ℕ) : ℕ :=
  ordinary ((z / (3^j*(∏ f ∈ U, f))).log2+1) j U

private theorem firstAbove_le {z k j : ℕ} {U : Finset ℕ} (hk : 1 ≤ k)
    (hz : z ≤ ordinary k j U) : firstAbove z j U ≤ ordinary k j U := by
  let d := 3^j*(∏ f ∈ U, f)
  have hk' : (z / d).log2 + 1 ≤ k := by
    by_cases h0 : z / d = 0
    · simpa [h0] using hk
    · by_contra! hlt
      have hpow : 2^k ≤ z/d :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ (z/d).log2)).trans (Nat.log2_self_le h0)
      have hm := (Nat.mul_le_mul_right d hpow).trans (Nat.div_mul_le_self z d)
      have hshape : ordinary k j U = 2^k*d-1 := by
        unfold ordinary d
        rw [mul_assoc]
      by_cases hd : 0 < 2^k*d
      · rw [hshape] at hz
        omega
      · have hd0 : d = 0 := by
          by_contra hn
          have h := Nat.mul_pos (by positivity : 0 < 2^k) (Nat.pos_of_ne_zero hn)
          contradiction
        exact h0 (by simp [hd0])
  unfold firstAbove ordinary
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk'))) 1

def LocalSparse (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1
    q<z ∨ q∈({23,137,547}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
    1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ j : Fin (c+1), ∀ U∈X.powerset, j.val≠0 ∨ U.Nonempty → firstAbove z j U ≤ H →
    (1 < firstAbove z j U ∧
     2/(((firstAbove z j U:ℕ):ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∨
    ∀ k : Fin ((H+1).log2+1), let q:=ordinary k j U
    1 ≤ k.val → z ≤ q → q ≤ H →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f ∨ Composite ds q) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ j : Fin (c+1), ∀ U∈X.powerset, ordinary 1 j U < z → ∀ k : Fin ((z+1).log2+1), let y:=ordinary k j U
    1 ≤ k.val → b<y → y<z → y∉({23,137,547}:Finset ℕ) →
    (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ kids ∨ Composite ds y

set_option synthInstance.maxSize 2048 in
instance (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) :
    Decidable (LocalSparse ds b c D X z H e cost rate kids) := by
  dsimp only [LocalSparse]
  infer_instance


private theorem first_dyadic_le {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (U : Finset ℕ) :
    ordinary 1 j U ≤ ordinary k j U := by
  unfold ordinary
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk))) 1

private theorem local_of_sparse {ds : List ℕ} {b c D : ℕ} {X : Finset ℕ} {z H e : ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} {kids : List State}
    (h : LocalSparse ds b c D X z H e cost rate kids) : Local ds b c D X z H e cost rate kids := by
  obtain ⟨he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  refine ⟨he,hH,hr,hbase,hprice,hm,hd,?_,hgap,?_⟩
  · intro k j U hU
    dsimp only
    intro hk hlo hhi nonempty
    have seed := firstAbove_le hk hlo
    rcases hfee j U hU nonempty (seed.trans hhi) with ⟨one,cheap⟩ | check
    · left
      have t : (1:ℚ) < (firstAbove z j U : ℕ) := by exact_mod_cast one
      have q : ((firstAbove z j U : ℕ) : ℚ) ≤ ordinary k j U := by
        exact_mod_cast seed
      exact (div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤2) (by linarith)
        (by linarith : ((firstAbove z j U : ℕ):ℚ)-1 ≤ (ordinary k j U:ℚ)-1)).trans cheap
    · exact check k hk hlo hhi
  · intro k j U hU
    dsimp only
    intro hk hb hz hnot
    exact hkid j U hU (lt_of_le_of_lt (first_dyadic_le hk j U) hz) k hk hb hz hnot

private theorem replay {l : ℕ} {s : State} (z H e : ℕ) (ds : List ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State)
    (localCheck : LocalSparse ds s.1 s.2.1 s.2.2.1 s.2.2.2 z H e cost rate kids)
    (next : ∀ t ∈ kids, Good l t) : Good (l+1) s :=
  verified ds cost rate kids (local_of_sparse localCheck) next

private theorem emptyChildren {l : ℕ} : ∀ t ∈ ([] : List State), Good l t := by simp

private theorem addChild {l : ℕ} {s : State} {xs : List State}
    (first : Good l s) (tail : ∀ t ∈ xs, Good l t) :
    ∀ t ∈ s :: xs, Good l t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact first
  · exact tail t h


private abbrev s303 : State := (79,0,268435456,{11,13,61,67,79})
private abbrev s304 : State := (127,0,34359738368,{61,67,103,109,127})
private abbrev s305 : State := (109,0,268435456,{61,67,103,109})
private abbrev s306 : State := (127,0,17179869184,{5,11,61,67,103,127})
private abbrev s307 : State := (103,0,134217728,{5,11,61,67,103})
private abbrev s308 : State := (109,0,33554432,{13,61,67,109})
private abbrev s309 : State := (67,0,16777216,{5,11,13,61,67})

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem n304 : Good 42 s304 := by
  apply replay (s := s304) 128 1853 13 [3, 5, 7, 11, 13, 23] (prices [(61,1/243),(103,1/411)] (1/926)) (1/926) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem n305 : Good 43 s305 := by
  apply replay (s := s305) 128 1123 13 [3, 5, 7, 11, 13, 23] (prices [(61,1/243),(103,1/411)] (1/561)) (1/561) [s304]
  · decide +kernel
  · exact (addChild n304 emptyChildren)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem n306 : Good 43 s306 := by
  apply replay (s := s306) 128 1374 13 [3, 5, 7, 11, 19, 23] (prices [(5,935/300687),(61,1/243),(103,1/411)] (2/1373)) (2/1373) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem n307 : Good 44 s307 := by
  apply replay (s := s307) 128 947 13 [3, 5, 7, 11, 19, 23] (prices [(5,254/103587),(61,1/243),(103,1/411)] (1/473)) (1/473) [s305,s306]
  · decide +kernel
  · exact (addChild n305 (addChild n306 emptyChildren))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem n308 : Good 44 s308 := by
  apply replay (s := s308) 110 817 7 [3, 5, 7, 11] (prices [(61,1/243)] (1/408)) (1/408) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem reducedTo79 (h79 : Good 44 s303) : Good 45 s309 := by
  apply replay (s := s309) 110 744 7 [3, 5, 7, 11, 19] (prices [(61,1/243)] (2/743)) (2/743) [s303,s307,s308]
  · decide +kernel
  · exact (addChild h79 (addChild n307 (addChild n308 emptyChildren)))

end SevenCutoff

#print axioms SevenCutoff.reducedTo79
