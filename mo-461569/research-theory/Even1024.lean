import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace SquareNine1024

private theorem five_power_bound (x b k : ℕ) (hxt : 32<x)
    (hx : x^2=1024+10^k*b) : 5^k≤x+32 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hxt.le
  have hu : 0<u := by omega
  have ten : (10:ℕ)^k=5^k*2^k := by rw [← mul_pow]; norm_num
  rw [ten] at hx
  have prod : 5^k ∣ u*(32+u+32) := by
    refine ⟨2^k*b,?_⟩
    nlinarith only [hx]
  have prime : Prime (5:ℕ) := Nat.prime_iff.mp (by decide : Nat.Prime 5)
  by_cases hd : 5 ∣ u
  · have hn : ¬5 ∣ 32+u+32 := by omega
    have h := prime.pow_dvd_of_dvd_mul_right k hn prod
    exact (Nat.le_of_dvd hu h).trans (by omega)
  · exact Nat.le_of_dvd (by omega) (prime.pow_dvd_of_dvd_mul_left k hd prod)

private theorem growth (h : ℕ) (hh : 30≤h) :
    625*10^(2*h)<(5:ℕ)^(3*h) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
  have aux : 625*100^(30+k)<(125:ℕ)^(30+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 30+(k+1)=(30+k)+1 by omega,pow_succ,pow_succ]
      omega
  simpa only [pow_mul,show (10:ℕ)^2=100 by decide,show (5:ℕ)^3=125 by decide] using aux

private theorem close_squares (z q a b : ℕ) (ha : a<q) (hb : b<q)
    (h : z^2+a=q^2+b) : z=q := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with hl|hl
  · have one := Nat.mul_le_mul_left q (show z+1≤q by omega)
    have two := Nat.mul_le_mul_left z (show z≤q by omega)
    nlinarith only [one,two,ha,h]
  · have sq := Nat.pow_le_pow_left (show q+1≤z by omega) 2
    nlinarith only [sq,hb,h]

private theorem square_lt_root (x y : ℕ) (h : x^2<y^2) : x<y := by
  by_contra neg
  have sq := Nat.pow_le_pow_left (show y≤x by omega) 2
  omega

private theorem floor_unique (q y n : ℕ) (lo : q^2≤n) (hi : n<(q+1)^2)
    (eq : y^2=n) : q=y := by
  have root := Nat.eq_sqrt'.mpr ⟨lo,hi⟩
  rw [← eq,Nat.sqrt_eq'] at root
  exact root

private theorem add_tail_gt (a b c : ℕ) (ha : 0<a) : c<a+b+c := by omega

set_option maxHeartbeats 1000000 in
private theorem exclude_large (h n Y : ℕ) (hh : 30≤h) (hn : n≤2*h)
    (eq : Y^2=10^(2*h)+10^n+1024) : False := by
  have hT : 10000≤(10:ℕ)^h := by
    have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 4≤h by omega)
    simpa using p
  have hT2 : (10:ℕ)^(2*h)=(10^h)^2 := by rw [← pow_mul,Nat.mul_comm h 2]
  have hpow : (10:ℕ)^n≤(10^h)^2 := by
    rw [← hT2]
    exact Nat.pow_le_pow_right (by decide) hn
  have root_sq : Y^2≤2*(10^h)^2+1024 := by
    rw [hT2] at eq
    omega
  have upper : Y+32<2*10^h := by
    have rough : Y<2*10^h := by
      by_contra neg
      have sq := Nat.pow_le_pow_left (show 2*10^h≤Y by omega) 2
      nlinarith only [sq,root_sq,hT]
    by_contra neg
    have sq := Nat.pow_le_pow_left (show 2*10^h≤Y+32 by omega) 2
    nlinarith only [sq,rough,root_sq,hT]
  have yc : 32<Y := by
    have p : 0<(10:ℕ)^(2*h) := by positivity
    apply square_lt_root
    rw [eq]
    exact add_tail_gt _ _ _ p
  have split : (10:ℕ)^(2*h)=10^n*10^(2*h-n) := by
    rw [← pow_add,Nat.add_sub_of_le hn]
  have tail : Y^2=1024+10^n*(10^(2*h-n)+1) := by
    rw [split] at eq
    nlinarith only [eq]
  have five := five_power_bound Y (10^(2*h-n)+1) n yc tail
  have low : 2*n+3≤3*h := by
    by_contra neg
    have pg := Nat.pow_le_pow_right (by decide : 1≤(5:ℕ)) (show 3*h≤2*n+2 by omega)
    have sq := Nat.pow_lt_pow_left (show 5^n<5*10^h by omega) (by decide : (2:ℕ)≠0)
    have rearr : (5:ℕ)^(2*n+2)=25*(5^n)^2 := by
      rw [pow_add,show (5:ℕ)^(2*n)=(5^n)^2 by rw [← pow_mul,Nat.mul_comm n 2]]
      norm_num
      ring
    rw [rearr] at pg
    have g := growth h hh
    rw [hT2] at g
    nlinarith only [pg,sq,g]
  have nh : h≤n := by
    by_contra neg
    have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show n+1≤h by omega)
    rw [pow_succ] at p
    have lower : 10^h<Y := by
      apply square_lt_root
      rw [hT2] at eq
      omega
    have sq := Nat.pow_le_pow_left (show 10^h+1≤Y by omega) 2
    rw [hT2] at eq
    nlinarith only [sq,eq,p,hT]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le nh
  have hp : (10:ℕ)^(2*k)*1000≤10^h := by
    have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 2*k+3≤h by omega)
    simpa only [pow_add,show (10:ℕ)^3=1000 by decide] using p
  have ident : (2*Y)^2+10^(2*k)=(2*10^h+10^k)^2+4096 := by
    have ex := congrArg (fun z : ℕ => 4*z) eq
    rw [pow_add,hT2] at ex
    rw [show (10:ℕ)^(2*k)=(10^k)^2 by rw [← pow_mul,Nat.mul_comm k 2]]
    nlinarith only [ex]
  have pos : 0<(10:ℕ)^(2*k) := by positivity
  have same := close_squares (2*Y) (2*10^h+10^k) (10^(2*k)) 4096
    (by nlinarith only [hp,pos,Nat.zero_le ((10:ℕ)^k)])
    (by nlinarith only [hT,Nat.zero_le ((10:ℕ)^k)]) ident
  rw [same] at ident
  have cancel := Nat.add_left_cancel ident
  have digit : (10:ℕ)^k=64 := by
    apply (Nat.pow_left_inj (by decide : (2:ℕ)≠0)).mp
    rw [← pow_mul,Nat.mul_comm k 2]
    exact cancel
  by_cases hk : k=0
  · simp [hk] at digit
  · have dvd : 5 ∣ (10:ℕ)^k := dvd_trans (by decide : 5 ∣ (10:ℕ)) (dvd_pow_self 10 hk)
    rw [digit] at dvd
    norm_num at dvd

private def newton : ℕ→ℕ→ℕ→ℕ
  | 0,_,guess => guess
  | fuel+1,N,guess =>
    let next := (guess+N/guess)/2
    if next<guess then newton fuel N next else guess

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem finite_check : ∀ h : Fin 29, ∀ n : Fin 59,
    let H:=h.val+1
    let N:=10^(2*H)+10^n.val+1024
    let Q:=newton 20 N (4*10^(H+1))
    n.val≤2*H → Q^2≤N ∧ N<(Q+1)^2 ∧ (Q^2=N → H=2 ∧ n.val=0 ∧ Q=105) := by
  decide

/-- The even-highest-exponent 1024 branch has one solution before the
suffix restrictions are imposed, namely 105²=10⁴+1+1024. -/
theorem classify (h n Y : ℕ) (hh : 1≤h) (hn : n≤2*h)
    (eq : Y^2=10^(2*h)+10^n+1024) : h=2 ∧ n=0 ∧ Y=105 := by
  by_cases large : 30≤h
  · exact False.elim (exclude_large h n Y large hn eq)
  · have small := finite_check ⟨h-1,by omega⟩ ⟨n,by omega⟩
    simp only [Nat.sub_add_cancel hh] at small
    obtain ⟨lo,hi,out⟩ := small hn
    have same := floor_unique _ Y _ lo hi eq
    rw [same] at out
    exact out eq

theorem suffix_branch_impossible (h n Y : ℕ) (hh : 1≤h) (hn : n≤2*h)
    (hn' : 4≤n) : Y^2≠10^(2*h)+10^n+1024 := by
  intro eq
  have c := classify h n Y hh hn eq
  omega

end SquareNine1024
