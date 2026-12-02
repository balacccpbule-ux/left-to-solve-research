import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace SquareNineThreeTerms

private theorem five_power_bound (x t b k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3)
    (hxt : t < x) (hx : x ^ 2 = t ^ 2 + 10 ^ k * b) :
    5 ^ k ≤ x + t := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hxt.le
  have hu : 0 < u := by omega
  have ten : (10 : ℕ) ^ k = 5 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [ten] at hx
  have prod : 5 ^ k ∣ u * (t + u + t) := by
    refine ⟨2 ^ k * b, ?_⟩
    nlinarith only [hx]
  have prime : Prime (5 : ℕ) := Nat.prime_iff.mp (by decide : Nat.Prime 5)
  by_cases hd : 5 ∣ u
  · have hn : ¬5 ∣ t + u + t := by omega
    have h := prime.pow_dvd_of_dvd_mul_right k hn prod
    exact (Nat.le_of_dvd hu h).trans (by omega)
  · exact Nat.le_of_dvd (by omega) (prime.pow_dvd_of_dvd_mul_left k hd prod)

private theorem growth (h : ℕ) (hh : 30 ≤ h) :
    625 * 10 ^ (2*h) < (5 : ℕ) ^ (3*h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  have aux : 625 * 100 ^ (30+k) < (125 : ℕ) ^ (30+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 30+(k+1) = (30+k)+1 by omega, pow_succ, pow_succ]
      omega
  simpa only [pow_mul, show (10:ℕ)^2=100 by decide,
    show (5:ℕ)^3=125 by decide] using aux

private theorem close_squares (z q a b : ℕ) (ha : a < q) (hb : b < q)
    (h : z^2+a=q^2+b) : z=q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have one := Nat.mul_le_mul_left q (show z+1 ≤ q by omega)
    have two := Nat.mul_le_mul_left z (show z ≤ q by omega)
    nlinarith only [one, two, ha, h]
  · have sq := Nat.pow_le_pow_left (show q+1 ≤ z by omega) 2
    nlinarith only [sq, hb, h]

set_option maxHeartbeats 1500000 in
/-- Three positive terms, with square leading coefficient and even leading
exponent, have only the polynomial-family solutions once h is at least 30. -/
theorem classify_large (A B C h n Y : ℕ)
    (ha : 1 ≤ A) (ha' : A ≤ 3) (hb : 1 ≤ B) (hb' : B ≤ 9)
    (hc : 1 ≤ C) (hc' : C ≤ 3) (hh : 30 ≤ h) (hn : n ≤ 2*h)
    (eq : Y^2 = A^2 * 10^(2*h) + B*10^n + C^2) :
    n = h ∧ B = 2*A*C ∧ Y = A*10^h+C := by
  have hT : 10 ≤ (10:ℕ)^h := by
    calc
      10 = (10:ℕ)^1 := by decide
      _ ≤ 10^h := Nat.pow_le_pow_right (by decide) (by omega)
  have hT2 : (10:ℕ)^(2*h) = (10^h)^2 := by rw [← pow_mul, Nat.mul_comm h 2]
  have hpow : (10:ℕ)^n ≤ (10^h)^2 := by
    rw [← hT2]
    exact Nat.pow_le_pow_right (by decide) hn
  have ha2 : A^2 ≤ 9 := by nlinarith
  have hc2 : C^2 ≤ 9 := by nlinarith
  have root_sq : Y^2 ≤ 18*(10^h)^2+9 := by
    have ea := Nat.mul_le_mul_right (((10:ℕ)^h)^2) ha2
    have eb := Nat.mul_le_mul hb' hpow
    rw [hT2] at eq
    nlinarith only [eq, ea, eb, hc2]
  have root_upper : Y+C < 5*10^h := by
    have rough : Y < 5*10^h := by
      by_contra hneg
      have sq := Nat.pow_le_pow_left (show 5*10^h ≤ Y by omega) 2
      nlinarith
    by_contra hneg
    have sq := Nat.pow_le_pow_left (show 5*10^h ≤ Y+C by omega) 2
    have cy := Nat.mul_le_mul_left Y hc'
    nlinarith
  have yc : C < Y := by
    have hp : 0 < (10:ℕ)^(2*h) := by positivity
    have ha2p : 1 ≤ A^2 := by nlinarith
    have e := Nat.mul_le_mul_right ((10:ℕ)^(2*h)) ha2p
    by_contra hneg
    have sq := Nat.pow_le_pow_left (show Y ≤ C by omega) 2
    omega
  have split : (10:ℕ)^(2*h) = 10^n * 10^(2*h-n) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have tail : Y^2 = C^2 + 10^n*(A^2*10^(2*h-n)+B) := by
    rw [split] at eq
    nlinarith only [eq]
  have five := five_power_bound Y C (A^2*10^(2*h-n)+B) n hc hc' yc tail
  have low : 2*n+3 ≤ 3*h := by
    by_contra hneg
    have bound : 3*h ≤ 2*n+2 := by omega
    have pg := Nat.pow_le_pow_right (by decide : 1 ≤ (5:ℕ)) bound
    have fsq := Nat.pow_lt_pow_left (show 5^n < 5*10^h by omega) (by decide : (2:ℕ) ≠ 0)
    have rearr : (5:ℕ)^(2*n+2) = 25*(5^n)^2 := by
      rw [pow_add, show (5:ℕ)^(2*n)=(5^n)^2 by rw [← pow_mul, Nat.mul_comm n 2]]
      norm_num
      ring
    rw [rearr] at pg
    have g := growth h hh
    rw [hT2] at g
    nlinarith only [pg, fsq, g]
  have nh : h ≤ n := by
    by_contra hneg
    have np : n+1 ≤ h := by omega
    have p := Nat.pow_le_pow_right (by decide : 1 ≤ (10:ℕ)) np
    rw [pow_succ] at p
    have upper : B*10^n+C^2 < 2*A*10^h+1 := by
      have e := Nat.mul_le_mul_right ((10:ℕ)^h) ha
      have b := Nat.mul_le_mul_left ((10:ℕ)^n) hb'
      nlinarith only [e, b, p, hc2, hT]
    have below : (A*10^h)^2 < Y^2 := by
      have bpos : 0 < B*10^n := by positivity
      rw [hT2] at eq
      nlinarith only [eq, bpos]
    have above : A*10^h < Y := by
      by_contra hneg
      have sq := Nat.pow_le_pow_left (show Y ≤ A*10^h by omega) 2
      omega
    have sq := Nat.pow_le_pow_left (show A*10^h+1 ≤ Y by omega) 2
    rw [hT2] at eq
    nlinarith only [eq, upper, sq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le nh
  have expbound : 2*k+3 ≤ h := by omega
  have hp : (10:ℕ)^(2*k)*1000 ≤ 10^h := by
    have p := Nat.pow_le_pow_right (by decide : 1 ≤ (10:ℕ)) expbound
    simpa only [pow_add, show (10:ℕ)^3=1000 by decide] using p
  have ident : (2*A*Y)^2 + B^2*10^(2*k) =
      (2*A^2*10^h+B*10^k)^2 + 4*A^2*C^2 := by
    have ex := congrArg (fun z : ℕ => 4*A^2*z) eq
    rw [pow_add, hT2] at ex
    rw [show (10:ℕ)^(2*k)=(10^k)^2 by rw [← pow_mul, Nat.mul_comm k 2]]
    nlinarith only [ex]
  have first : 4*A^2*C^2 < 2*A^2*10^h := by
    have bigger : 1000 ≤ (10:ℕ)^h := by
      have p := Nat.pow_le_pow_right (by decide : 1 ≤ (10:ℕ)) (show 3 ≤ h by omega)
      simpa using p
    have c := Nat.mul_le_mul_left (4*A^2) hc2
    have a := Nat.mul_le_mul_left (A^2) bigger
    have ap : 1 ≤ A^2 := by nlinarith only [ha]
    nlinarith only [c, a, ap]
  have second : B^2*10^(2*k) < 2*A^2*10^h := by
    have hb2 : B^2 ≤ 81 := by nlinarith
    have e := Nat.mul_le_mul_right ((10:ℕ)^(2*k)) hb2
    have ap : 1 ≤ A^2 := by nlinarith
    have e' := Nat.mul_le_mul_right ((10:ℕ)^h) ap
    have pos : 0 < (10:ℕ)^(2*k) := by positivity
    nlinarith only [e, e', hp, pos]
  have same : 2*A*Y = 2*A^2*10^h+B*10^k := by
    apply close_squares (2*A*Y) (2*A^2*10^h+B*10^k)
      (B^2*10^(2*k)) (4*A^2*C^2)
    · omega
    · omega
    · exact ident
  rw [same] at ident
  have cancel := Nat.add_left_cancel ident
  have digit : B*10^k = 2*A*C := by
    apply (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow, show ((10:ℕ)^k)^2 = 10^(2*k) by rw [← pow_mul, Nat.mul_comm k 2]]
    nlinarith only [cancel]
  have kz : k = 0 := by
    by_contra hk
    have dvd : 5 ∣ 2*A*C := by
      rw [← digit]
      apply dvd_mul_of_dvd_right
      exact dvd_trans (by decide : 5 ∣ (10:ℕ)) (dvd_pow_self 10 (by omega : k ≠ 0))
    interval_cases A <;> interval_cases C <;> norm_num at dvd
  subst k
  simp only [pow_zero, mul_one] at digit same
  refine ⟨by omega, digit, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*A by omega)
  nlinarith only [same, digit]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def newton : ℕ → ℕ → ℕ → ℕ
  | 0, _, guess => guess
  | fuel+1, N, guess =>
    let next := (guess+N/guess)/2
    if next<guess then newton fuel N next else guess

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_01 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 3,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^2+B*10^n.val+C^2
      let Q := newton 20 N (4*10^2)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=1 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_02 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 5,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^4+B*10^n.val+C^2
      let Q := newton 20 N (4*10^3)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=2 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_03 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 7,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^6+B*10^n.val+C^2
      let Q := newton 20 N (4*10^4)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=3 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_04 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 9,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^8+B*10^n.val+C^2
      let Q := newton 20 N (4*10^5)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=4 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_05 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 11,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^10+B*10^n.val+C^2
      let Q := newton 20 N (4*10^6)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=5 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_06 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 13,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^12+B*10^n.val+C^2
      let Q := newton 20 N (4*10^7)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=6 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_07 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 15,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^14+B*10^n.val+C^2
      let Q := newton 20 N (4*10^8)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=7 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_08 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 17,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^16+B*10^n.val+C^2
      let Q := newton 20 N (4*10^9)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=8 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_09 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 19,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^18+B*10^n.val+C^2
      let Q := newton 20 N (4*10^10)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=9 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_10 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 21,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^20+B*10^n.val+C^2
      let Q := newton 20 N (4*10^11)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=10 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_11 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 23,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^22+B*10^n.val+C^2
      let Q := newton 20 N (4*10^12)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=11 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_12 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 25,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^24+B*10^n.val+C^2
      let Q := newton 20 N (4*10^13)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=12 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_13 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 27,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^26+B*10^n.val+C^2
      let Q := newton 20 N (4*10^14)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=13 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_14 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 29,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^28+B*10^n.val+C^2
      let Q := newton 20 N (4*10^15)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=14 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_15 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 31,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^30+B*10^n.val+C^2
      let Q := newton 20 N (4*10^16)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=15 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_16 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 33,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^32+B*10^n.val+C^2
      let Q := newton 20 N (4*10^17)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=16 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_17 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 35,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^34+B*10^n.val+C^2
      let Q := newton 20 N (4*10^18)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=17 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_18 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 37,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^36+B*10^n.val+C^2
      let Q := newton 20 N (4*10^19)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=18 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_19 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 39,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^38+B*10^n.val+C^2
      let Q := newton 20 N (4*10^20)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=19 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_20 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 41,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^40+B*10^n.val+C^2
      let Q := newton 20 N (4*10^21)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=20 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_21 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 43,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^42+B*10^n.val+C^2
      let Q := newton 20 N (4*10^22)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=21 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_22 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 45,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^44+B*10^n.val+C^2
      let Q := newton 20 N (4*10^23)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=22 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_23 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 47,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^46+B*10^n.val+C^2
      let Q := newton 20 N (4*10^24)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=23 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_24 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 49,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^48+B*10^n.val+C^2
      let Q := newton 20 N (4*10^25)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=24 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_25 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 51,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^50+B*10^n.val+C^2
      let Q := newton 20 N (4*10^26)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=25 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_26 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 53,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^52+B*10^n.val+C^2
      let Q := newton 20 N (4*10^27)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=26 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_27 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 55,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^54+B*10^n.val+C^2
      let Q := newton 20 N (4*10^28)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=27 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_28 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 57,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^56+B*10^n.val+C^2
      let Q := newton 20 N (4*10^29)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=28 ∧ B=2*A*C) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_29 :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ n : Fin 59,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let N := A^2*10^58+B*10^n.val+C^2
      let Q := newton 20 N (4*10^30)
      Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → n.val=29 ∧ B=2*A*C) := by
  decide

private theorem small_check :
    ∀ a : Fin 3, ∀ c : Fin 3, ∀ b : Fin 9, ∀ h : Fin 29, ∀ n : Fin 59,
      let A := a.val+1
      let B := b.val+1
      let C := c.val+1
      let H := h.val+1
      let N := A^2*10^(2*H)+B*10^n.val+C^2
      let Q := newton 20 N (4*10^(H+1))
      n.val ≤ 2*H → Q^2≤N ∧ N<(Q+1)^2 ∧
        (Q^2=N → n.val=H ∧ B=2*A*C) := by
  intro a c b h n
  dsimp only
  intro bound
  fin_cases h

  · norm_num at bound
    exact check_01 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_02 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_03 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_04 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_05 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_06 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_07 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_08 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_09 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_10 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_11 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_12 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_13 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_14 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_15 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_16 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_17 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_18 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_19 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_20 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_21 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_22 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_23 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_24 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_25 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_26 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_27 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_28 a c b ⟨n.val,by omega⟩

  · norm_num at bound
    exact check_29 a c b ⟨n.val,by omega⟩

private theorem floor_unique (q y n : ℕ) (lo : q^2≤n) (hi : n<(q+1)^2)
    (eq : y^2=n) : q=y := by
  have root := Nat.eq_sqrt'.mpr ⟨lo,hi⟩
  rw [← eq,Nat.sqrt_eq'] at root
  exact root

/-- Complete classification, including the kernel-checked finite part. -/
theorem classify (A B C h n Y : ℕ)
    (ha : 1 ≤ A) (ha' : A ≤ 3) (hb : 1 ≤ B) (hb' : B ≤ 9)
    (hc : 1 ≤ C) (hc' : C ≤ 3) (hh : 1 ≤ h) (hn : n ≤ 2*h)
    (eq : Y^2 = A^2 * 10^(2*h) + B*10^n + C^2) :
    n=h ∧ B=2*A*C ∧ Y=A*10^h+C := by
  by_cases large : 30 ≤ h
  · exact classify_large A B C h n Y ha ha' hb hb' hc hc' large hn eq
  · have finite := small_check ⟨A-1, by omega⟩ ⟨C-1, by omega⟩
      ⟨B-1, by omega⟩ ⟨h-1, by omega⟩ ⟨n, by omega⟩
    simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb,
      Nat.sub_add_cancel hc, Nat.sub_add_cancel hh] at finite
    obtain ⟨lo,hi,family⟩ := finite hn
    have root := floor_unique _ Y _ lo hi eq
    obtain ⟨hnEq,hbEq⟩ := family (by rw [root]; exact eq)
    subst n
    subst B
    refine ⟨rfl, rfl, ?_⟩
    apply (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp
    rw [show (10:ℕ)^(2*h)=(10^h)^2 by rw [← pow_mul, Nat.mul_comm h 2]] at eq
    nlinarith only [eq]

end SquareNineThreeTerms
