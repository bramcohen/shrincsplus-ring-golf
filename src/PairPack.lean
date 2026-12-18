import PairCalc
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
abbrev Word := List ℕ
theorem bit (f : Word → Bool) (t : Word) (l : List Word) (i : ℕ) :
    (pack f (t::l)).testBit i = if i < 9 then (f t).toNat.testBit i else (pack f l).testBit (i-9) := by
  rw [pack,Nat.add_comm]
  exact Nat.testBit_two_pow_mul_add _ (i:=9) (by cases f t <;> decide) _
theorem por (f g : Word → Bool) (l : List Word) :
    pack f l ||| pack g l = pack (fun t => f t || g t) l := by
  induction l with
  | nil => simp [pack]
  | cons t l ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,bit,bit,bit]
    split
    · rw [← Nat.testBit_or]; cases f t <;> cases g t <;> rfl
    · rw [← Nat.testBit_or,ih]
theorem pand (f g : Word → Bool) (l : List Word) :
    pack f l &&& pack g l = pack (fun t => f t && g t) l := by
  induction l with
  | nil => simp [pack]
  | cons t l ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,bit,bit,bit]
    split
    · rw [← Nat.testBit_and]; cases f t <;> cases g t <;> rfl
    · rw [← Nat.testBit_and,ih]
theorem totalBits (f : Word → Bool) (l : List Word) (h : l.length < 511) :
    pack f l % 511 = (l.map fun t => (f t).toNat).sum := by
  induction l with
  | nil => simp [pack]
  | cons t l ih =>
    simp only [List.length_cons] at h
    have b := List.sum_le_card_nsmul (l.map fun t => (f t).toNat) 1 (by
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      cases f a <;> decide)
    simp only [List.length_map,smul_eq_mul,mul_one] at b
    simp only [pack,List.map_cons,List.sum_cons,←ih (by omega)] at *
    have : (f t).toNat ≤ 1 := by cases f t <;> decide
    omega
abbrev mask (f : Word → Bool) := pack f (words 14)
theorem countMask (f : Word → Bool) :
    (∑ r : Rank, (f (digitsOf 14 r.val)).toNat) = mask f % 511 := by
  rw [ranks (fun t => (f t).toNat),mask,totalBits _ _ (by rw [words_length 14 (by decide)]; decide)]
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
