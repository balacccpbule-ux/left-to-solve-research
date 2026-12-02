import OMAReductions.R_oeis_a392684_R1
import Mathlib

/-!
# The large-k endpoint of Sun's LCM partition conjecture

Select the prime-power factors of k! to force the lcm. Express the remaining
weight in base twelve using divisors of k!, then split these digits to reach
the prescribed number of summands. The thresholds and all inequalities
are proved for every k ≥ 65.

Source: https://oeis.org/A392684. Credit: @balacccpbule-ux.
Afires initiated and coordinated the project.
-/

namespace FactorialEndpoint

private def Coin (D x : ℕ) : Prop :=
  ∃ e m : ℕ, e ≤ D ∧ 0 < m ∧ m ≤ 11 ∧ x = m * 12 ^ e

private theorem coin_pos {D x : ℕ} (h : Coin D x) : 0 < x := by
  obtain ⟨e,m,_,hm,_,rfl⟩ := h
  positivity

private theorem coin_split {D x : ℕ} (hx : Coin D x) (h : 1 < x) :
    ∃ y z, Coin D y ∧ Coin D z ∧ y + z = x := by
  obtain ⟨e,m,he,hm,hb,rfl⟩ := hx
  by_cases hbig : 2 ≤ m
  · refine ⟨12^e, (m-1)*12^e, ⟨e,1,he,by decide,by decide,by simp⟩,
      ⟨e,m-1,he,by omega,by omega,rfl⟩, ?_⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    simp [Nat.succ_mul, Nat.add_comm]
  · have hm1 : m = 1 := by omega
    subst m
    cases e with
    | zero => simp at h
    | succ e =>
      refine ⟨6*12^e, 6*12^e, ⟨e,6,by omega,by decide,by decide,rfl⟩,
        ⟨e,6,by omega,by decide,by decide,rfl⟩, ?_⟩
      rw [pow_succ]
      ring

/-- At most one nonzero summand per base-twelve digit. -/
private theorem digit_list (D n : ℕ) (h : n < 12 ^ D) :
    ∃ L : List ℕ, L.length ≤ D ∧ L.sum = n ∧ ∀ x ∈ L, Coin D x := by
  induction D generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst n
    exact ⟨[], by simp, by simp, by simp⟩
  | succ D ih =>
    obtain ⟨L, hlen, hsum, hcoin⟩ := ih (n/12) ((Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ, Nat.mul_comm] using h))
    let T := L.map (fun x => 12*x)
    have ht : T.sum = 12*(n/12) := by
      change (L.map (fun x => 12*x)).sum = _
      rw [← hsum]
      clear hcoin hlen hsum
      induction L with
      | nil => simp
      | cons x xs ih => simpa [Nat.mul_add] using ih
    have hc : ∀ x ∈ T, Coin (D+1) x := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      obtain ⟨e,m,he,hm,hb,rfl⟩ := hcoin v hv
      exact ⟨e+1,m,by omega,hm,hb,by ring⟩
    by_cases hz : n%12=0
    · exact ⟨T, by simp [T]; omega, by omega, hc⟩
    · refine ⟨n%12 :: T, by simp [T]; omega, by simp only [List.sum_cons]; omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨0,n%12,by omega,by omega,by omega,by simp⟩
      · exact hc _ hx

private theorem split_list {D : ℕ} (L : List ℕ) (hg : ∀ x ∈ L, Coin D x)
    (hlt : L.length < L.sum) :
    ∃ T : List ℕ, T.length = L.length + 1 ∧ T.sum = L.sum ∧ ∀ x ∈ T, Coin D x := by
  induction L with
  | nil => simp at hlt
  | cons a L ih =>
    have ha := hg a (by simp)
    have hl : ∀ x ∈ L, Coin D x := fun x hx => hg x (by simp [hx])
    by_cases hb : 1 < a
    · obtain ⟨y,z,hy,hz,h⟩ := coin_split ha hb
      refine ⟨y :: z :: L, by simp, by simp [← h, Nat.add_assoc], ?_⟩
      simpa [hy,hz] using hl
    · obtain ⟨T,ht,hs,hg'⟩ := ih hl (by simp at hlt; omega)
      refine ⟨a :: T, by simp [ht], by simp [hs], ?_⟩
      simpa [ha] using hg'

private theorem fill_length {D : ℕ} (extra : ℕ) (L : List ℕ)
    (hg : ∀ x ∈ L, Coin D x) (h : L.length + extra ≤ L.sum) :
    ∃ T : List ℕ, T.length = L.length + extra ∧ T.sum = L.sum ∧ ∀ x ∈ T, Coin D x := by
  induction extra generalizing L with
  | zero => exact ⟨L,by simp,rfl,hg⟩
  | succ n ih =>
    obtain ⟨U, hu, hs, hg'⟩ := split_list L hg (by omega)
    obtain ⟨T,ht,hts,hct⟩ := ih U hg' (by omega)
    exact ⟨T,by omega,hts.trans hs,hct⟩

/-- Reserve a factor divisible by each digit 1 through 11. Each subsequent
block of six factorial factors supplies two further powers of twelve. -/
private theorem block_dvd (q : ℕ) : 27720 * 12^(3+2*q) ∣ (12+6*q).factorial := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h := Nat.mul_dvd_mul ih (show 12^2 ∣ (6:ℕ).factorial by decide)
    have hb := h.trans (Nat.factorial_mul_factorial_dvd_factorial_add (12+6*q) 6)
    rw [show 12+6*(q+1)=12+6*q+6 by omega, show 3+2*(q+1)=3+2*q+2 by omega,
      pow_add 12 (3+2*q) 2, ← Nat.mul_assoc]
    exact hb

private theorem base_bound {q : ℕ} (hq : 8 ≤ q) : 2^(18+6*q) ≤ 12^(3+2*q) := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [show 18+6*(q+1)=18+6*q+6 by omega, show 3+2*(q+1)=3+2*q+2 by omega,
      pow_add 2 (18+6*q) 6, pow_add 12 (3+2*q) 2]
    exact Nat.mul_le_mul ih (by decide)

private theorem coin_dvd {k D x : ℕ} (h : 27720 * 12^D ∣ k.factorial)
    (hx : Coin D x) : x ∣ k.factorial := by
  obtain ⟨e,m,he,hm,hb,rfl⟩ := hx
  have md : m ∣ 27720 := by interval_cases m <;> decide
  exact (Nat.mul_dvd_mul md (pow_dvd_pow 12 he)).trans h

private theorem odd_base_bound (p : ℕ) (hp : 3 ≤ p) : p^2 ≤ 3^(p-1) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [show p+1-1=(p-1)+1 by omega, pow_succ]
    exact (show (p+1)^2 ≤ p^2 * 3 by nlinarith).trans (Nat.mul_le_mul_right 3 ih)

private theorem geometric_room (k : ℕ) (hk : 65 ≤ k) :
    (k+1)^2 * 3^k ≤ (2^(k-2))^2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-2=(k-2)+1 by omega, pow_succ 3, pow_succ 2]
    calc
      (k+1+1)^2 * (3^k*3) = ((k+1+1)^2 * 3) * 3^k := by ring
      _ ≤ (4*(k+1)^2) * 3^k := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 4*((k+1)^2*3^k) := by ring
      _ ≤ 4*(2^(k-2))^2 := Nat.mul_le_mul_left 4 ih
      _ = _ := by ring

private theorem odd_power_bound (k p : ℕ) (hk : 65 ≤ k) (hp : p.Prime) (ho : 3 ≤ p) :
    p ^ (k.factorial.factorization p) ≤ 2^(k-2) / (k+1) := by
  let e := k.factorial.factorization p
  have he : (p-1)*e ≤ k := by
    dsimp [e]
    rw [Nat.sub_one_mul_factorization_factorial hp]
    omega
  have hsq : (p^e)^2 ≤ 3^k := calc
    (p^e)^2 = (p^2)^e := by simp only [← pow_mul, Nat.mul_comm e]
    _ ≤ (3^(p-1))^e := Nat.pow_le_pow_left (odd_base_bound p ho) _
    _ ≤ 3^k := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) he
  have hh : ((k+1)*p^e)^2 ≤ (2^(k-2))^2 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ hsq).trans (geometric_room k hk)
  have ht : (k+1)*p^e ≤ 2^(k-2) := by
    by_contra! hh'
    exact (Nat.not_lt_of_ge hh) (Nat.pow_lt_pow_left hh' (by decide : (2:ℕ) ≠ 0))
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [Nat.mul_comm] using ht)

private theorem le_list_sum {a : ℕ} (L : List ℕ) (ha : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

private theorem two_power_bound (k : ℕ) (hk : 65 ≤ k) :
    2 ^ k.factorial.factorization 2 ≤ 2 ^ (k-1) := by
  have hd := Nat.getLast_digit_ne_zero 2 (show k ≠ 0 by omega)
  have hmem := List.getLast_mem (l := Nat.digits 2 k) (Nat.digits_ne_nil_iff_ne_zero.mpr (show k ≠ 0 by omega))
  have bound := le_list_sum _ hmem
  have eq := Nat.sub_one_mul_factorization_factorial (n:=k) Nat.prime_two
  norm_num at eq
  exact Nat.pow_le_pow_right (by decide) (by omega)

private def oddPart (k i : ℕ) : ℕ :=
  let p := 2*i+1
  if p.Prime then p ^ k.factorial.factorization p else 1

/-- Prime powers force the full lcm. Unused odd positions contribute one. -/
private def cover (k : ℕ) : List ℕ :=
  (2 ^ k.factorial.factorization 2) :: (List.range (k/2+1)).map (oddPart k)

private theorem cover_length (k : ℕ) : (cover k).length = k/2+2 := by simp [cover]

private theorem cover_mem_dvd {k x : ℕ} (hx : x ∈ cover k) : 0 < x ∧ x ∣ k.factorial := by
  rcases List.mem_cons.mp hx with rfl | h
  · exact ⟨by positivity, Nat.ordProj_dvd _ _⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    dsimp [oddPart]
    split_ifs
    · exact ⟨by positivity, Nat.ordProj_dvd _ _⟩
    · simp

private theorem cover_contains {k p : ℕ} (hp : p.Prime) (hd : p ∣ k.factorial) :
    p ^ k.factorial.factorization p ∈ cover k := by
  by_cases h2 : p = 2
  · subst p
    simp [cover]
  have odd := hp.odd_of_ne_two h2
  have pk := hp.dvd_factorial.mp hd
  obtain ⟨j,hj⟩ := odd
  have eq : 2*j+1=p := by omega
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  exact ⟨j,List.mem_range.mpr (by omega), by simp [oddPart,eq,hp]⟩

private theorem sum_bound (L : List ℕ) (m : ℕ) (h : ∀ a ∈ L, a ≤ m) :
    L.sum ≤ L.length * m := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ha ht

private theorem small_room (k : ℕ) (hk : 65 ≤ k) : k+2 ≤ 2^(k-2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-2=(k-2)+1 by omega,pow_succ]
    omega

private theorem cover_room (k : ℕ) (hk : 65 ≤ k) : (cover k).sum + k ≤ 2^k-2 := by
  let L := (List.range (k/2+1)).map (oddPart k)
  let B := 2^(k-2) / (k+1)
  have hsmall := small_room k hk
  have hB : 1 ≤ B := (Nat.le_div_iff_mul_le (by omega)).2 (by simp; omega)
  have hb : ∀ a ∈ L, a ≤ B := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    dsimp only [oddPart]
    split_ifs with hp
    · apply odd_power_bound k _ hk hp
      have h := hp.two_le
      omega
    · exact hB
  have hlen : L.length = k/2+1 := by simp [L]
  have sum_le : L.sum ≤ 2^(k-2) := calc
    L.sum ≤ L.length*B := sum_bound L B hb
    _ ≤ (k+1)*B := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2^(k-2) := by simpa [B, Nat.mul_comm] using Nat.div_mul_le_self (2^(k-2)) (k+1)
  have htwo := two_power_bound k hk
  have h1 : 2^(k-1) = 2^(k-2)*2 := by rw [← pow_succ]; congr 1; omega
  have h2 : 2^k = 2^(k-2)*4 := by
    conv_lhs => rw [show k=(k-2)+2 by omega,pow_add]
    rfl
  change 2^k.factorial.factorization 2 + L.sum + k ≤ 2^k-2
  omega

theorem factorial_band (k n : ℕ) (hk : 65 ≤ k) (hn : 2^k - 2 ≤ n)
    (hn' : n < 2^(k+1)) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
        Finset.univ.lcm x = k.factorial := by
  let q := (k-12)/6
  let D := 3+2*q
  have hq : 8 ≤ q := by dsimp [q]; omega
  have hlow : 12+6*q ≤ k := by dsimp [q]; omega
  have hhigh : k ≤ 17+6*q := by dsimp [q]; omega
  have hdvd : 27720*12^D ∣ k.factorial := (block_dvd q).trans (Nat.factorial_dvd_factorial hlow)
  have hmax : n < 12^D := calc
    n < 2^(k+1) := hn'
    _ ≤ 2^(18+6*q) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 12^D := base_bound hq
  let C := cover k
  let rem := n-C.sum
  have hr : C.sum + k ≤ n := (cover_room k hk).trans hn
  obtain ⟨L,hlen,hs,hcoins⟩ := digit_list D rem ((Nat.sub_le _ _).trans_lt hmax)
  have hcl : C.length = k/2+2 := cover_length k
  have capacity : C.length + L.length ≤ k := by dsimp [D,q] at hlen; omega
  have he : L.length+(k-C.length-L.length) ≤ L.sum := by dsimp [rem] at hs; omega
  obtain ⟨T,ht,hts,htc⟩ := fill_length (k-C.length-L.length) L hcoins he
  let A := C ++ T
  have ha : A.length = k := by simp only [A,List.length_append]; omega
  have hsum : A.sum = n := by simp only [A,List.sum_append]; dsimp [rem] at hs; omega
  have hparts : ∀ y ∈ A, 0 < y ∧ y ∣ k.factorial := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact cover_mem_dvd h
    · exact ⟨coin_pos (htc _ h),coin_dvd hdvd (htc _ h)⟩
  let x (i : Fin k) := A.get (i.cast ha.symm)
  have hx (i : Fin k) : x i ∈ A := List.get_mem _ _
  have hxrange (a : ℕ) (hm : a ∈ A) : ∃ i, x i = a := by
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
    exact ⟨j.cast ha, hj⟩
  refine ⟨x, fun i => (hparts _ (hx i)).1, ?_, ?_⟩
  · have eq : List.ofFn x = A := List.ext_getElem (by simp [ha]) (by
      intro i hi hi'
      simp [x,List.get_eq_getElem])
    calc
      ∑ i, x i = (List.ofFn x).sum := (Fin.sum_ofFn x).symm
      _ = n := by rw [eq,hsum]
  · apply Nat.dvd_antisymm (Finset.lcm_dvd (fun i _ => (hparts _ (hx i)).2))
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    have hpd : p ∣ k.factorial := (dvd_pow_self p he).trans hd
    obtain ⟨i,hi⟩ := hxrange _ (List.mem_append_left _ (cover_contains hp hpd))
    have member : x i ∣ Finset.univ.lcm x := Finset.dvd_lcm (Finset.mem_univ i)
    rw [hi] at member
    exact ((hp.pow_dvd_iff_dvd_ordProj (Nat.factorial_ne_zero k)).mp hd).trans member

theorem assemble (k : ℕ) (hk : 65 ≤ k) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = 2^k-2 ∧
      Finset.univ.lcm x = k.factorial := by
  apply factorial_band k _ hk le_rfl
  rw [pow_succ]
  have := Nat.two_pow_pos k
  omega

end FactorialEndpoint

theorem OMA.solution : OMA.R_oeis_a392684_R1.H1 := by
  intro k hk
  obtain ⟨x,hp,hs,hl⟩ := FactorialEndpoint.assemble k hk
  exact ⟨x,hp,hs,1,by decide,by simpa [Nat.add_comm 1, Finset.prod_range_add_one_eq_factorial] using hl⟩
