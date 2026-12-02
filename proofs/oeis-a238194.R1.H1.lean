import OMAReductions.R_oeis_a238194_R1

/-!
For every index n ≥ 2 this certificate classifies square divisors p²
for all primes p ≤ 83. The reduced index starts at 2, as in R1.
Only 59 and 83 have nonempty residue lists.
-/

namespace A238194SmallPrimes

open OMA.S_oeis_a238194
open OMA.R_oeis_a238194_R1 (shift_dvd_iff no_79)

def residues (p : ℕ) : List ℕ :=
  if p = 59 then
    [257, 487, 528, 815, 897, 1176, 1225, 1373, 2050, 2198, 2247, 2526,
     2608, 2895, 2936, 3166]
  else if p = 83 then [130, 1320, 2084, 2958, 3849, 4723, 5487, 6677]
  else []

def periodTable (p : ℕ) : Prop :=
  ∀ i : Fin (p * (p - 1)), ((p * p : ℕ) : ℤ) ∣ v (2 + i.val) ↔
    2 + i.val ∈ residues p

/-- Reduce natural powers before comparing their signed sum. -/
def smallValue (p n : ℕ) : ℤ :=
  ((n^n % (p*p) : ℕ) : ℤ) +
    (-1 : ℤ)^n * ((((n-1)^(n-1)) % (p*p) : ℕ) : ℤ)

theorem smallValue_dvd (p n : ℕ) (hn : 2 ≤ n) :
    ((p*p : ℕ) : ℤ) ∣ smallValue p n ↔ ((p*p : ℕ) : ℤ) ∣ v n := by
  have castPow (a e : ℕ) :
      ((a^e % (p*p) : ℕ) : ZMod (p*p)) = (a : ZMod (p*p))^e := by
    have c := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.mod_modEq (a^e) (p*p))
    simpa only [Nat.cast_pow] using c
  have cv : ((smallValue p n : ℤ) : ZMod (p*p)) = ((v n : ℤ) : ZMod (p*p)) := by
    simp only [smallValue, v, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_sub, Int.cast_natCast, castPow, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, cv]

def testEntry (p i : ℕ) : Bool :=
  decide (((p*p : ℕ) : ℤ) ∣ smallValue p (2+i) ↔ 2+i ∈ residues p)

/-- Check a short block so kernel normalization stays within a small working set. -/
def blockOK (p j : ℕ) : Bool := (List.range 32).all fun k =>
  let i := 32*j+k
  decide (p*(p-1) ≤ i) || testEntry p i

theorem table_of_blocks (p : ℕ)
    (cert : ∀ j : Fin ((p*(p-1)+31)/32), blockOK p j.val = true) : periodTable p := by
  intro i
  have hi := i.isLt
  let j : Fin ((p*(p-1)+31)/32) := ⟨i.val/32, by omega⟩
  have chk := List.all_eq_true.mp (cert j) (i.val%32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have decomp : 32*j.val+i.val%32 = i.val := by
    dsimp [j]
    omega
  dsimp only at chk
  rw [decomp] at chk
  have ht : testEntry p i.val = true := by simpa [Nat.not_le.mpr hi] using chk
  exact (smallValue_dvd p (2+i.val) (by omega)).symm.trans (of_decide_eq_true ht)

private theorem cert2_0 (k : Fin 1) : blockOK 2 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check2 (j : Fin ((2*(2-1)+31)/32)) : blockOK 2 j.val = true := by
  have h : j.val < 1 := j.isLt
  exact (show 0+(j.val-0) = j.val by omega) ▸ cert2_0 ⟨j.val-0, by omega⟩

private theorem cert3_0 (k : Fin 1) : blockOK 3 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check3 (j : Fin ((3*(3-1)+31)/32)) : blockOK 3 j.val = true := by
  have h : j.val < 1 := j.isLt
  exact (show 0+(j.val-0) = j.val by omega) ▸ cert3_0 ⟨j.val-0, by omega⟩

private theorem cert5_0 (k : Fin 1) : blockOK 5 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check5 (j : Fin ((5*(5-1)+31)/32)) : blockOK 5 j.val = true := by
  have h : j.val < 1 := j.isLt
  exact (show 0+(j.val-0) = j.val by omega) ▸ cert5_0 ⟨j.val-0, by omega⟩

private theorem cert7_0 (k : Fin 2) : blockOK 7 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check7 (j : Fin ((7*(7-1)+31)/32)) : blockOK 7 j.val = true := by
  have h : j.val < 2 := j.isLt
  exact (show 0+(j.val-0) = j.val by omega) ▸ cert7_0 ⟨j.val-0, by omega⟩

private theorem cert11_0 (k : Fin 4) : blockOK 11 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check11 (j : Fin ((11*(11-1)+31)/32)) : blockOK 11 j.val = true := by
  have h : j.val < 4 := j.isLt
  exact (show 0+(j.val-0) = j.val by omega) ▸ cert11_0 ⟨j.val-0, by omega⟩

private theorem cert13_0 (k : Fin 5) : blockOK 13 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check13 (j : Fin ((13*(13-1)+31)/32)) : blockOK 13 j.val = true := by
  have h : j.val < 5 := j.isLt
  exact (show 0+(j.val-0) = j.val by omega) ▸ cert13_0 ⟨j.val-0, by omega⟩

private theorem cert17_0 (k : Fin 8) : blockOK 17 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert17_8 (k : Fin 1) : blockOK 17 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check17 (j : Fin ((17*(17-1)+31)/32)) : blockOK 17 j.val = true := by
  have h : j.val < 9 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert17_0 ⟨j.val-0, by omega⟩
  exact (show 8+(j.val-8) = j.val by omega) ▸ cert17_8 ⟨j.val-8, by omega⟩

private theorem cert19_0 (k : Fin 8) : blockOK 19 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert19_8 (k : Fin 3) : blockOK 19 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check19 (j : Fin ((19*(19-1)+31)/32)) : blockOK 19 j.val = true := by
  have h : j.val < 11 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert19_0 ⟨j.val-0, by omega⟩
  exact (show 8+(j.val-8) = j.val by omega) ▸ cert19_8 ⟨j.val-8, by omega⟩

private theorem cert23_0 (k : Fin 8) : blockOK 23 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert23_8 (k : Fin 8) : blockOK 23 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check23 (j : Fin ((23*(23-1)+31)/32)) : blockOK 23 j.val = true := by
  have h : j.val < 16 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert23_0 ⟨j.val-0, by omega⟩
  exact (show 8+(j.val-8) = j.val by omega) ▸ cert23_8 ⟨j.val-8, by omega⟩

private theorem cert29_0 (k : Fin 8) : blockOK 29 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert29_8 (k : Fin 8) : blockOK 29 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert29_16 (k : Fin 8) : blockOK 29 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert29_24 (k : Fin 2) : blockOK 29 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check29 (j : Fin ((29*(29-1)+31)/32)) : blockOK 29 j.val = true := by
  have h : j.val < 26 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert29_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert29_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert29_16 ⟨j.val-16, by omega⟩
  exact (show 24+(j.val-24) = j.val by omega) ▸ cert29_24 ⟨j.val-24, by omega⟩

private theorem cert31_0 (k : Fin 8) : blockOK 31 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert31_8 (k : Fin 8) : blockOK 31 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert31_16 (k : Fin 8) : blockOK 31 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert31_24 (k : Fin 6) : blockOK 31 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check31 (j : Fin ((31*(31-1)+31)/32)) : blockOK 31 j.val = true := by
  have h : j.val < 30 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert31_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert31_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert31_16 ⟨j.val-16, by omega⟩
  exact (show 24+(j.val-24) = j.val by omega) ▸ cert31_24 ⟨j.val-24, by omega⟩

private theorem cert37_0 (k : Fin 8) : blockOK 37 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert37_8 (k : Fin 8) : blockOK 37 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert37_16 (k : Fin 8) : blockOK 37 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert37_24 (k : Fin 8) : blockOK 37 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert37_32 (k : Fin 8) : blockOK 37 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert37_40 (k : Fin 2) : blockOK 37 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check37 (j : Fin ((37*(37-1)+31)/32)) : blockOK 37 j.val = true := by
  have h : j.val < 42 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert37_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert37_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert37_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert37_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert37_32 ⟨j.val-32, by omega⟩
  exact (show 40+(j.val-40) = j.val by omega) ▸ cert37_40 ⟨j.val-40, by omega⟩

private theorem cert41_0 (k : Fin 8) : blockOK 41 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert41_8 (k : Fin 8) : blockOK 41 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert41_16 (k : Fin 8) : blockOK 41 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert41_24 (k : Fin 8) : blockOK 41 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert41_32 (k : Fin 8) : blockOK 41 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert41_40 (k : Fin 8) : blockOK 41 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert41_48 (k : Fin 4) : blockOK 41 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check41 (j : Fin ((41*(41-1)+31)/32)) : blockOK 41 j.val = true := by
  have h : j.val < 52 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert41_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert41_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert41_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert41_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert41_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert41_40 ⟨j.val-40, by omega⟩
  exact (show 48+(j.val-48) = j.val by omega) ▸ cert41_48 ⟨j.val-48, by omega⟩

private theorem cert43_0 (k : Fin 8) : blockOK 43 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert43_8 (k : Fin 8) : blockOK 43 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert43_16 (k : Fin 8) : blockOK 43 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert43_24 (k : Fin 8) : blockOK 43 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert43_32 (k : Fin 8) : blockOK 43 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert43_40 (k : Fin 8) : blockOK 43 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert43_48 (k : Fin 8) : blockOK 43 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert43_56 (k : Fin 1) : blockOK 43 (56+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check43 (j : Fin ((43*(43-1)+31)/32)) : blockOK 43 j.val = true := by
  have h : j.val < 57 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert43_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert43_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert43_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert43_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert43_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert43_40 ⟨j.val-40, by omega⟩
  by_cases low48 : j.val < 56
  · exact (show 48+(j.val-48) = j.val by omega) ▸ cert43_48 ⟨j.val-48, by omega⟩
  exact (show 56+(j.val-56) = j.val by omega) ▸ cert43_56 ⟨j.val-56, by omega⟩

private theorem cert47_0 (k : Fin 8) : blockOK 47 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert47_8 (k : Fin 8) : blockOK 47 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert47_16 (k : Fin 8) : blockOK 47 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert47_24 (k : Fin 8) : blockOK 47 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert47_32 (k : Fin 8) : blockOK 47 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert47_40 (k : Fin 8) : blockOK 47 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert47_48 (k : Fin 8) : blockOK 47 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert47_56 (k : Fin 8) : blockOK 47 (56+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert47_64 (k : Fin 4) : blockOK 47 (64+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check47 (j : Fin ((47*(47-1)+31)/32)) : blockOK 47 j.val = true := by
  have h : j.val < 68 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert47_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert47_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert47_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert47_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert47_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert47_40 ⟨j.val-40, by omega⟩
  by_cases low48 : j.val < 56
  · exact (show 48+(j.val-48) = j.val by omega) ▸ cert47_48 ⟨j.val-48, by omega⟩
  by_cases low56 : j.val < 64
  · exact (show 56+(j.val-56) = j.val by omega) ▸ cert47_56 ⟨j.val-56, by omega⟩
  exact (show 64+(j.val-64) = j.val by omega) ▸ cert47_64 ⟨j.val-64, by omega⟩

private theorem cert53_0 (k : Fin 8) : blockOK 53 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_8 (k : Fin 8) : blockOK 53 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_16 (k : Fin 8) : blockOK 53 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_24 (k : Fin 8) : blockOK 53 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_32 (k : Fin 8) : blockOK 53 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_40 (k : Fin 8) : blockOK 53 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_48 (k : Fin 8) : blockOK 53 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_56 (k : Fin 8) : blockOK 53 (56+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_64 (k : Fin 8) : blockOK 53 (64+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_72 (k : Fin 8) : blockOK 53 (72+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert53_80 (k : Fin 7) : blockOK 53 (80+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check53 (j : Fin ((53*(53-1)+31)/32)) : blockOK 53 j.val = true := by
  have h : j.val < 87 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert53_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert53_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert53_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert53_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert53_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert53_40 ⟨j.val-40, by omega⟩
  by_cases low48 : j.val < 56
  · exact (show 48+(j.val-48) = j.val by omega) ▸ cert53_48 ⟨j.val-48, by omega⟩
  by_cases low56 : j.val < 64
  · exact (show 56+(j.val-56) = j.val by omega) ▸ cert53_56 ⟨j.val-56, by omega⟩
  by_cases low64 : j.val < 72
  · exact (show 64+(j.val-64) = j.val by omega) ▸ cert53_64 ⟨j.val-64, by omega⟩
  by_cases low72 : j.val < 80
  · exact (show 72+(j.val-72) = j.val by omega) ▸ cert53_72 ⟨j.val-72, by omega⟩
  exact (show 80+(j.val-80) = j.val by omega) ▸ cert53_80 ⟨j.val-80, by omega⟩

private theorem cert59_0 (k : Fin 8) : blockOK 59 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_8 (k : Fin 8) : blockOK 59 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_16 (k : Fin 8) : blockOK 59 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_24 (k : Fin 8) : blockOK 59 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_32 (k : Fin 8) : blockOK 59 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_40 (k : Fin 8) : blockOK 59 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_48 (k : Fin 8) : blockOK 59 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_56 (k : Fin 8) : blockOK 59 (56+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_64 (k : Fin 8) : blockOK 59 (64+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_72 (k : Fin 8) : blockOK 59 (72+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_80 (k : Fin 8) : blockOK 59 (80+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_88 (k : Fin 8) : blockOK 59 (88+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_96 (k : Fin 8) : blockOK 59 (96+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert59_104 (k : Fin 3) : blockOK 59 (104+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check59 (j : Fin ((59*(59-1)+31)/32)) : blockOK 59 j.val = true := by
  have h : j.val < 107 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert59_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert59_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert59_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert59_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert59_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert59_40 ⟨j.val-40, by omega⟩
  by_cases low48 : j.val < 56
  · exact (show 48+(j.val-48) = j.val by omega) ▸ cert59_48 ⟨j.val-48, by omega⟩
  by_cases low56 : j.val < 64
  · exact (show 56+(j.val-56) = j.val by omega) ▸ cert59_56 ⟨j.val-56, by omega⟩
  by_cases low64 : j.val < 72
  · exact (show 64+(j.val-64) = j.val by omega) ▸ cert59_64 ⟨j.val-64, by omega⟩
  by_cases low72 : j.val < 80
  · exact (show 72+(j.val-72) = j.val by omega) ▸ cert59_72 ⟨j.val-72, by omega⟩
  by_cases low80 : j.val < 88
  · exact (show 80+(j.val-80) = j.val by omega) ▸ cert59_80 ⟨j.val-80, by omega⟩
  by_cases low88 : j.val < 96
  · exact (show 88+(j.val-88) = j.val by omega) ▸ cert59_88 ⟨j.val-88, by omega⟩
  by_cases low96 : j.val < 104
  · exact (show 96+(j.val-96) = j.val by omega) ▸ cert59_96 ⟨j.val-96, by omega⟩
  exact (show 104+(j.val-104) = j.val by omega) ▸ cert59_104 ⟨j.val-104, by omega⟩

private theorem cert61_0 (k : Fin 8) : blockOK 61 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_8 (k : Fin 8) : blockOK 61 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_16 (k : Fin 8) : blockOK 61 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_24 (k : Fin 8) : blockOK 61 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_32 (k : Fin 8) : blockOK 61 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_40 (k : Fin 8) : blockOK 61 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_48 (k : Fin 8) : blockOK 61 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_56 (k : Fin 8) : blockOK 61 (56+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_64 (k : Fin 8) : blockOK 61 (64+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_72 (k : Fin 8) : blockOK 61 (72+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_80 (k : Fin 8) : blockOK 61 (80+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_88 (k : Fin 8) : blockOK 61 (88+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_96 (k : Fin 8) : blockOK 61 (96+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_104 (k : Fin 8) : blockOK 61 (104+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert61_112 (k : Fin 3) : blockOK 61 (112+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check61 (j : Fin ((61*(61-1)+31)/32)) : blockOK 61 j.val = true := by
  have h : j.val < 115 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert61_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert61_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert61_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert61_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert61_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert61_40 ⟨j.val-40, by omega⟩
  by_cases low48 : j.val < 56
  · exact (show 48+(j.val-48) = j.val by omega) ▸ cert61_48 ⟨j.val-48, by omega⟩
  by_cases low56 : j.val < 64
  · exact (show 56+(j.val-56) = j.val by omega) ▸ cert61_56 ⟨j.val-56, by omega⟩
  by_cases low64 : j.val < 72
  · exact (show 64+(j.val-64) = j.val by omega) ▸ cert61_64 ⟨j.val-64, by omega⟩
  by_cases low72 : j.val < 80
  · exact (show 72+(j.val-72) = j.val by omega) ▸ cert61_72 ⟨j.val-72, by omega⟩
  by_cases low80 : j.val < 88
  · exact (show 80+(j.val-80) = j.val by omega) ▸ cert61_80 ⟨j.val-80, by omega⟩
  by_cases low88 : j.val < 96
  · exact (show 88+(j.val-88) = j.val by omega) ▸ cert61_88 ⟨j.val-88, by omega⟩
  by_cases low96 : j.val < 104
  · exact (show 96+(j.val-96) = j.val by omega) ▸ cert61_96 ⟨j.val-96, by omega⟩
  by_cases low104 : j.val < 112
  · exact (show 104+(j.val-104) = j.val by omega) ▸ cert61_104 ⟨j.val-104, by omega⟩
  exact (show 112+(j.val-112) = j.val by omega) ▸ cert61_112 ⟨j.val-112, by omega⟩

private theorem cert67_0 (k : Fin 8) : blockOK 67 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_8 (k : Fin 8) : blockOK 67 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_16 (k : Fin 8) : blockOK 67 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_24 (k : Fin 8) : blockOK 67 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_32 (k : Fin 8) : blockOK 67 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_40 (k : Fin 8) : blockOK 67 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_48 (k : Fin 8) : blockOK 67 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_56 (k : Fin 8) : blockOK 67 (56+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_64 (k : Fin 8) : blockOK 67 (64+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_72 (k : Fin 8) : blockOK 67 (72+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_80 (k : Fin 8) : blockOK 67 (80+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_88 (k : Fin 8) : blockOK 67 (88+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_96 (k : Fin 8) : blockOK 67 (96+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_104 (k : Fin 8) : blockOK 67 (104+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_112 (k : Fin 8) : blockOK 67 (112+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_120 (k : Fin 8) : blockOK 67 (120+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_128 (k : Fin 8) : blockOK 67 (128+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert67_136 (k : Fin 3) : blockOK 67 (136+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check67 (j : Fin ((67*(67-1)+31)/32)) : blockOK 67 j.val = true := by
  have h : j.val < 139 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert67_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert67_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert67_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert67_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert67_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert67_40 ⟨j.val-40, by omega⟩
  by_cases low48 : j.val < 56
  · exact (show 48+(j.val-48) = j.val by omega) ▸ cert67_48 ⟨j.val-48, by omega⟩
  by_cases low56 : j.val < 64
  · exact (show 56+(j.val-56) = j.val by omega) ▸ cert67_56 ⟨j.val-56, by omega⟩
  by_cases low64 : j.val < 72
  · exact (show 64+(j.val-64) = j.val by omega) ▸ cert67_64 ⟨j.val-64, by omega⟩
  by_cases low72 : j.val < 80
  · exact (show 72+(j.val-72) = j.val by omega) ▸ cert67_72 ⟨j.val-72, by omega⟩
  by_cases low80 : j.val < 88
  · exact (show 80+(j.val-80) = j.val by omega) ▸ cert67_80 ⟨j.val-80, by omega⟩
  by_cases low88 : j.val < 96
  · exact (show 88+(j.val-88) = j.val by omega) ▸ cert67_88 ⟨j.val-88, by omega⟩
  by_cases low96 : j.val < 104
  · exact (show 96+(j.val-96) = j.val by omega) ▸ cert67_96 ⟨j.val-96, by omega⟩
  by_cases low104 : j.val < 112
  · exact (show 104+(j.val-104) = j.val by omega) ▸ cert67_104 ⟨j.val-104, by omega⟩
  by_cases low112 : j.val < 120
  · exact (show 112+(j.val-112) = j.val by omega) ▸ cert67_112 ⟨j.val-112, by omega⟩
  by_cases low120 : j.val < 128
  · exact (show 120+(j.val-120) = j.val by omega) ▸ cert67_120 ⟨j.val-120, by omega⟩
  by_cases low128 : j.val < 136
  · exact (show 128+(j.val-128) = j.val by omega) ▸ cert67_128 ⟨j.val-128, by omega⟩
  exact (show 136+(j.val-136) = j.val by omega) ▸ cert67_136 ⟨j.val-136, by omega⟩

private theorem cert71_0 (k : Fin 8) : blockOK 71 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_8 (k : Fin 8) : blockOK 71 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_16 (k : Fin 8) : blockOK 71 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_24 (k : Fin 8) : blockOK 71 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_32 (k : Fin 8) : blockOK 71 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_40 (k : Fin 8) : blockOK 71 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_48 (k : Fin 8) : blockOK 71 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_56 (k : Fin 8) : blockOK 71 (56+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_64 (k : Fin 8) : blockOK 71 (64+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_72 (k : Fin 8) : blockOK 71 (72+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_80 (k : Fin 8) : blockOK 71 (80+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_88 (k : Fin 8) : blockOK 71 (88+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_96 (k : Fin 8) : blockOK 71 (96+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_104 (k : Fin 8) : blockOK 71 (104+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_112 (k : Fin 8) : blockOK 71 (112+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_120 (k : Fin 8) : blockOK 71 (120+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_128 (k : Fin 8) : blockOK 71 (128+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_136 (k : Fin 8) : blockOK 71 (136+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_144 (k : Fin 8) : blockOK 71 (144+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert71_152 (k : Fin 4) : blockOK 71 (152+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check71 (j : Fin ((71*(71-1)+31)/32)) : blockOK 71 j.val = true := by
  have h : j.val < 156 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert71_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert71_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert71_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert71_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert71_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert71_40 ⟨j.val-40, by omega⟩
  by_cases low48 : j.val < 56
  · exact (show 48+(j.val-48) = j.val by omega) ▸ cert71_48 ⟨j.val-48, by omega⟩
  by_cases low56 : j.val < 64
  · exact (show 56+(j.val-56) = j.val by omega) ▸ cert71_56 ⟨j.val-56, by omega⟩
  by_cases low64 : j.val < 72
  · exact (show 64+(j.val-64) = j.val by omega) ▸ cert71_64 ⟨j.val-64, by omega⟩
  by_cases low72 : j.val < 80
  · exact (show 72+(j.val-72) = j.val by omega) ▸ cert71_72 ⟨j.val-72, by omega⟩
  by_cases low80 : j.val < 88
  · exact (show 80+(j.val-80) = j.val by omega) ▸ cert71_80 ⟨j.val-80, by omega⟩
  by_cases low88 : j.val < 96
  · exact (show 88+(j.val-88) = j.val by omega) ▸ cert71_88 ⟨j.val-88, by omega⟩
  by_cases low96 : j.val < 104
  · exact (show 96+(j.val-96) = j.val by omega) ▸ cert71_96 ⟨j.val-96, by omega⟩
  by_cases low104 : j.val < 112
  · exact (show 104+(j.val-104) = j.val by omega) ▸ cert71_104 ⟨j.val-104, by omega⟩
  by_cases low112 : j.val < 120
  · exact (show 112+(j.val-112) = j.val by omega) ▸ cert71_112 ⟨j.val-112, by omega⟩
  by_cases low120 : j.val < 128
  · exact (show 120+(j.val-120) = j.val by omega) ▸ cert71_120 ⟨j.val-120, by omega⟩
  by_cases low128 : j.val < 136
  · exact (show 128+(j.val-128) = j.val by omega) ▸ cert71_128 ⟨j.val-128, by omega⟩
  by_cases low136 : j.val < 144
  · exact (show 136+(j.val-136) = j.val by omega) ▸ cert71_136 ⟨j.val-136, by omega⟩
  by_cases low144 : j.val < 152
  · exact (show 144+(j.val-144) = j.val by omega) ▸ cert71_144 ⟨j.val-144, by omega⟩
  exact (show 152+(j.val-152) = j.val by omega) ▸ cert71_152 ⟨j.val-152, by omega⟩

private theorem cert73_0 (k : Fin 8) : blockOK 73 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_8 (k : Fin 8) : blockOK 73 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_16 (k : Fin 8) : blockOK 73 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_24 (k : Fin 8) : blockOK 73 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_32 (k : Fin 8) : blockOK 73 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_40 (k : Fin 8) : blockOK 73 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_48 (k : Fin 8) : blockOK 73 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_56 (k : Fin 8) : blockOK 73 (56+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_64 (k : Fin 8) : blockOK 73 (64+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_72 (k : Fin 8) : blockOK 73 (72+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_80 (k : Fin 8) : blockOK 73 (80+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_88 (k : Fin 8) : blockOK 73 (88+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_96 (k : Fin 8) : blockOK 73 (96+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_104 (k : Fin 8) : blockOK 73 (104+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_112 (k : Fin 8) : blockOK 73 (112+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_120 (k : Fin 8) : blockOK 73 (120+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_128 (k : Fin 8) : blockOK 73 (128+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_136 (k : Fin 8) : blockOK 73 (136+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_144 (k : Fin 8) : blockOK 73 (144+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_152 (k : Fin 8) : blockOK 73 (152+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert73_160 (k : Fin 5) : blockOK 73 (160+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check73 (j : Fin ((73*(73-1)+31)/32)) : blockOK 73 j.val = true := by
  have h : j.val < 165 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert73_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert73_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert73_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert73_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert73_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert73_40 ⟨j.val-40, by omega⟩
  by_cases low48 : j.val < 56
  · exact (show 48+(j.val-48) = j.val by omega) ▸ cert73_48 ⟨j.val-48, by omega⟩
  by_cases low56 : j.val < 64
  · exact (show 56+(j.val-56) = j.val by omega) ▸ cert73_56 ⟨j.val-56, by omega⟩
  by_cases low64 : j.val < 72
  · exact (show 64+(j.val-64) = j.val by omega) ▸ cert73_64 ⟨j.val-64, by omega⟩
  by_cases low72 : j.val < 80
  · exact (show 72+(j.val-72) = j.val by omega) ▸ cert73_72 ⟨j.val-72, by omega⟩
  by_cases low80 : j.val < 88
  · exact (show 80+(j.val-80) = j.val by omega) ▸ cert73_80 ⟨j.val-80, by omega⟩
  by_cases low88 : j.val < 96
  · exact (show 88+(j.val-88) = j.val by omega) ▸ cert73_88 ⟨j.val-88, by omega⟩
  by_cases low96 : j.val < 104
  · exact (show 96+(j.val-96) = j.val by omega) ▸ cert73_96 ⟨j.val-96, by omega⟩
  by_cases low104 : j.val < 112
  · exact (show 104+(j.val-104) = j.val by omega) ▸ cert73_104 ⟨j.val-104, by omega⟩
  by_cases low112 : j.val < 120
  · exact (show 112+(j.val-112) = j.val by omega) ▸ cert73_112 ⟨j.val-112, by omega⟩
  by_cases low120 : j.val < 128
  · exact (show 120+(j.val-120) = j.val by omega) ▸ cert73_120 ⟨j.val-120, by omega⟩
  by_cases low128 : j.val < 136
  · exact (show 128+(j.val-128) = j.val by omega) ▸ cert73_128 ⟨j.val-128, by omega⟩
  by_cases low136 : j.val < 144
  · exact (show 136+(j.val-136) = j.val by omega) ▸ cert73_136 ⟨j.val-136, by omega⟩
  by_cases low144 : j.val < 152
  · exact (show 144+(j.val-144) = j.val by omega) ▸ cert73_144 ⟨j.val-144, by omega⟩
  by_cases low152 : j.val < 160
  · exact (show 152+(j.val-152) = j.val by omega) ▸ cert73_152 ⟨j.val-152, by omega⟩
  exact (show 160+(j.val-160) = j.val by omega) ▸ cert73_160 ⟨j.val-160, by omega⟩

private theorem cert83_0 (k : Fin 8) : blockOK 83 (0+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_8 (k : Fin 8) : blockOK 83 (8+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_16 (k : Fin 8) : blockOK 83 (16+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_24 (k : Fin 8) : blockOK 83 (24+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_32 (k : Fin 8) : blockOK 83 (32+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_40 (k : Fin 8) : blockOK 83 (40+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_48 (k : Fin 8) : blockOK 83 (48+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_56 (k : Fin 8) : blockOK 83 (56+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_64 (k : Fin 8) : blockOK 83 (64+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_72 (k : Fin 8) : blockOK 83 (72+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_80 (k : Fin 8) : blockOK 83 (80+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_88 (k : Fin 8) : blockOK 83 (88+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_96 (k : Fin 8) : blockOK 83 (96+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_104 (k : Fin 8) : blockOK 83 (104+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_112 (k : Fin 8) : blockOK 83 (112+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_120 (k : Fin 8) : blockOK 83 (120+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_128 (k : Fin 8) : blockOK 83 (128+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_136 (k : Fin 8) : blockOK 83 (136+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_144 (k : Fin 8) : blockOK 83 (144+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_152 (k : Fin 8) : blockOK 83 (152+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_160 (k : Fin 8) : blockOK 83 (160+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_168 (k : Fin 8) : blockOK 83 (168+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_176 (k : Fin 8) : blockOK 83 (176+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_184 (k : Fin 8) : blockOK 83 (184+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_192 (k : Fin 8) : blockOK 83 (192+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_200 (k : Fin 8) : blockOK 83 (200+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem cert83_208 (k : Fin 5) : blockOK 83 (208+k.val) = true := by
  fin_cases k <;> decide +kernel

private theorem check83 (j : Fin ((83*(83-1)+31)/32)) : blockOK 83 j.val = true := by
  have h : j.val < 213 := j.isLt
  by_cases low0 : j.val < 8
  · exact (show 0+(j.val-0) = j.val by omega) ▸ cert83_0 ⟨j.val-0, by omega⟩
  by_cases low8 : j.val < 16
  · exact (show 8+(j.val-8) = j.val by omega) ▸ cert83_8 ⟨j.val-8, by omega⟩
  by_cases low16 : j.val < 24
  · exact (show 16+(j.val-16) = j.val by omega) ▸ cert83_16 ⟨j.val-16, by omega⟩
  by_cases low24 : j.val < 32
  · exact (show 24+(j.val-24) = j.val by omega) ▸ cert83_24 ⟨j.val-24, by omega⟩
  by_cases low32 : j.val < 40
  · exact (show 32+(j.val-32) = j.val by omega) ▸ cert83_32 ⟨j.val-32, by omega⟩
  by_cases low40 : j.val < 48
  · exact (show 40+(j.val-40) = j.val by omega) ▸ cert83_40 ⟨j.val-40, by omega⟩
  by_cases low48 : j.val < 56
  · exact (show 48+(j.val-48) = j.val by omega) ▸ cert83_48 ⟨j.val-48, by omega⟩
  by_cases low56 : j.val < 64
  · exact (show 56+(j.val-56) = j.val by omega) ▸ cert83_56 ⟨j.val-56, by omega⟩
  by_cases low64 : j.val < 72
  · exact (show 64+(j.val-64) = j.val by omega) ▸ cert83_64 ⟨j.val-64, by omega⟩
  by_cases low72 : j.val < 80
  · exact (show 72+(j.val-72) = j.val by omega) ▸ cert83_72 ⟨j.val-72, by omega⟩
  by_cases low80 : j.val < 88
  · exact (show 80+(j.val-80) = j.val by omega) ▸ cert83_80 ⟨j.val-80, by omega⟩
  by_cases low88 : j.val < 96
  · exact (show 88+(j.val-88) = j.val by omega) ▸ cert83_88 ⟨j.val-88, by omega⟩
  by_cases low96 : j.val < 104
  · exact (show 96+(j.val-96) = j.val by omega) ▸ cert83_96 ⟨j.val-96, by omega⟩
  by_cases low104 : j.val < 112
  · exact (show 104+(j.val-104) = j.val by omega) ▸ cert83_104 ⟨j.val-104, by omega⟩
  by_cases low112 : j.val < 120
  · exact (show 112+(j.val-112) = j.val by omega) ▸ cert83_112 ⟨j.val-112, by omega⟩
  by_cases low120 : j.val < 128
  · exact (show 120+(j.val-120) = j.val by omega) ▸ cert83_120 ⟨j.val-120, by omega⟩
  by_cases low128 : j.val < 136
  · exact (show 128+(j.val-128) = j.val by omega) ▸ cert83_128 ⟨j.val-128, by omega⟩
  by_cases low136 : j.val < 144
  · exact (show 136+(j.val-136) = j.val by omega) ▸ cert83_136 ⟨j.val-136, by omega⟩
  by_cases low144 : j.val < 152
  · exact (show 144+(j.val-144) = j.val by omega) ▸ cert83_144 ⟨j.val-144, by omega⟩
  by_cases low152 : j.val < 160
  · exact (show 152+(j.val-152) = j.val by omega) ▸ cert83_152 ⟨j.val-152, by omega⟩
  by_cases low160 : j.val < 168
  · exact (show 160+(j.val-160) = j.val by omega) ▸ cert83_160 ⟨j.val-160, by omega⟩
  by_cases low168 : j.val < 176
  · exact (show 168+(j.val-168) = j.val by omega) ▸ cert83_168 ⟨j.val-168, by omega⟩
  by_cases low176 : j.val < 184
  · exact (show 176+(j.val-176) = j.val by omega) ▸ cert83_176 ⟨j.val-176, by omega⟩
  by_cases low184 : j.val < 192
  · exact (show 184+(j.val-184) = j.val by omega) ▸ cert83_184 ⟨j.val-184, by omega⟩
  by_cases low192 : j.val < 200
  · exact (show 192+(j.val-192) = j.val by omega) ▸ cert83_192 ⟨j.val-192, by omega⟩
  by_cases low200 : j.val < 208
  · exact (show 200+(j.val-200) = j.val by omega) ▸ cert83_200 ⟨j.val-200, by omega⟩
  exact (show 208+(j.val-208) = j.val by omega) ▸ cert83_208 ⟨j.val-208, by omega⟩

theorem smallTables (p : ℕ) (hp : p.Prime) (hb : p < 85) : periodTable p := by
  have primeCases : ∀ j : Fin 85, j.val.Prime →
      j.val = 2 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 13 ∨
      j.val = 17 ∨ j.val = 19 ∨ j.val = 23 ∨ j.val = 29 ∨ j.val = 31 ∨ j.val = 37 ∨
      j.val = 41 ∨ j.val = 43 ∨ j.val = 47 ∨ j.val = 53 ∨ j.val = 59 ∨ j.val = 61 ∨
      j.val = 67 ∨ j.val = 71 ∨ j.val = 73 ∨ j.val = 79 ∨ j.val = 83 := by decide
  have h := primeCases ⟨p, hb⟩ hp
  dsimp only at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals first
    | exact (show periodTable 79 from fun i => iff_of_false (no_79 _ (by omega)) (by simp [residues]))
    | apply table_of_blocks _; first
        | exact check2
        | exact check3
        | exact check5
        | exact check7
        | exact check11
        | exact check13
        | exact check17
        | exact check19
        | exact check23
        | exact check29
        | exact check31
        | exact check37
        | exact check41
        | exact check43
        | exact check47
        | exact check53
        | exact check59
        | exact check61
        | exact check67
        | exact check71
        | exact check73
        | exact check83

/-- The whole range of indices follows by iterating the parent's one-period equivalence. -/
theorem small_square_iff (p n : ℕ) (hp : p.Prime) (hb : p < 85) (hn : 2 ≤ n) :
    ((p*p : ℕ) : ℤ) ∣ v n ↔ 2 + (n-2) % (p*(p-1)) ∈ residues p := by
  let T := p*(p-1)
  have ht : 0 < T := Nat.mul_pos hp.pos (by have := hp.two_le; omega)
  let r := 2 + (n-2) % T
  have hr : 2 ≤ r := Nat.le_add_right _ _
  have periods (k : ℕ) : ((p*p : ℕ) : ℤ) ∣ v (r+k*T) ↔ ((p*p : ℕ) : ℤ) ∣ v r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (shift_dvd_iff p (r+k*T) hp (by omega)).trans ih
  have decomp : r + (n-2)/T*T = n := by
    have e := Nat.mod_add_div (n-2) T
    dsimp [r]
    rw [Nat.mul_comm ((n-2)/T) T]
    omega
  have d := periods ((n-2)/T)
  rw [decomp] at d
  exact d.trans (smallTables p hp hb ⟨(n-2)%T, Nat.mod_lt _ ht⟩)

def liftOK (p : ℕ) : Bool := (residues p).all fun r =>
  (List.range 3).all fun k =>
    decide (r+p*(p-1)*k ≤ 7101 → r+p*(p-1)*k ∈ listed)

theorem listed_of_hit {p n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 7101)
    (h : 2 + (n-2) % (p*(p-1)) ∈ residues p) : n ∈ listed := by
  let T := p*(p-1)
  let r := 2 + (n-2)%T
  have aux (hK : (n-2)/T < 3) (hc : liftOK p = true) : n ∈ listed := by
    have row := List.all_eq_true.mp hc r h
    have entry := List.all_eq_true.mp row ((n-2)/T) (List.mem_range.mpr hK)
    have eq : r + T*((n-2)/T) = n := by
      have e := Nat.mod_add_div (n-2) T
      dsimp [r]
      omega
    have f : r + T*((n-2)/T) ≤ 7101 → r + T*((n-2)/T) ∈ listed := of_decide_eq_true entry
    rw [eq] at f
    exact f hN
  by_cases h59 : p=59
  · subst p
    exact aux (by dsimp [T]; omega) (by decide +kernel)
  by_cases h83 : p=83
  · subst p
    exact aux (by dsimp [T]; omega) (by decide +kernel)
  simp [residues, h59, h83] at h

end A238194SmallPrimes

theorem OMA.solution : OMA.R_oeis_a238194_R1.H1 := by
  intro n p hn hN hout hp _ hperiod hd
  have hb : p < 85 := by
    by_contra! h
    have hmul := Nat.mul_le_mul h (show 84 ≤ p-1 by omega)
    omega
  have ht : 0 < p*(p-1) := Nat.mul_pos hp.pos (by have := hp.two_le; omega)
  let i : Fin (p*(p-1)) := ⟨(n-2) % (p*(p-1)), Nat.mod_lt _ ht⟩
  exact hout (A238194SmallPrimes.listed_of_hit hn hN
    ((A238194SmallPrimes.smallTables p hp hb i).mp hd))
