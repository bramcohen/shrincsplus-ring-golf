import Uniform2752DrawDiv
namespace Uniform2752.CountScreen.Draw
open Uniform2753.CountScreen (Row draws draws_card)
open Uniform2753.CountScreen.Rates (hits)
open Finset
structure Entry (l : ℕ) where
 carry : ℕ
 index : ℕ
 word : (layer l).Word
def decode (l : ℕ) (x : BitVec 144) : Option (Entry l) :=
 let qr := divide l x
 if qr.1 < BitVec.ofNat 64 (hits * newCT l) then
  let c := ((qr.1 % BitVec.ofNat 64 (newCT l)).setWidth 16).toNat
  let i := (qr.2.setWidth 112).toNat
  some ⟨c, i, unrank (layer l) i⟩
 else none
def cutoff (l : ℕ) := hits * newCT l * newNX l
theorem decode_eq {l : ℕ} (hl : l < 4) (x : BitVec 144) :
  decode l x = if x.toNat < cutoff l then
   some ⟨x.toNat / newNX l % newCT l, x.toNat % newNX l,
    unrank (layer l) (x.toNat % newNX l)⟩ else none := by
 obtain ⟨n, _, _, nx, c, ct, fits⟩ := widths l hl
 obtain ⟨q, r⟩ := divide_eq hl x
 have le : hits * newCT l < 2^64 := by omega
 have small : newCT l < 2^64 := by omega
 simp only [decode, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
  BitVec.toNat_umod, q, r, Nat.mod_eq_of_lt le, Nat.mod_eq_of_lt small,
  Nat.mod_eq_of_lt ((Nat.mod_lt (x.toNat / newNX l) c).trans ct),
  Nat.mod_eq_of_lt ((Nat.mod_lt x.toNat n).trans nx), Nat.div_lt_iff_lt_mul n, cutoff]
 exact if_congr Iff.rfl rfl rfl
theorem decode_none {l : ℕ} (hl : l < 4) (x : BitVec 144) :
  decode l x = none ↔ cutoff l ≤ x.toNat := by
 rw [decode_eq hl]
 split <;> simp_all
def pack (l k c i : ℕ) := i + (c + k * newCT l) * newNX l
theorem readback {l : ℕ} (hl : l < 4) {x : BitVec 144} {v : Entry l}
  (h : decode l x = some v) :
  v.carry < newCT l ∧ v.index < newNX l ∧ (layer l).Valid v.word ∧
  rank (layer l) v.word = v.index ∧ ∃ k < hits, pack l k v.carry v.index = x.toNat := by
 rw [decode_eq hl] at h
 split at h
 · rename_i lt
   cases h
   have n := (widths l hl).1
   have c := (widths l hl).2.2.2.2.1
   have hr := Nat.mod_lt x.toNat n
   obtain ⟨digits, total, back⟩ := unrank_ok hl hr
   refine ⟨Nat.mod_lt _ c, hr, ⟨digits, total⟩, back, x.toNat / newNX l / newCT l, ?_, ?_⟩
   · rw [Nat.div_lt_iff_lt_mul c, Nat.div_lt_iff_lt_mul n]
     exact lt
   · simp only [pack, Nat.mod_add_div']
 · contradiction
def accept (l c : ℕ) (ok : (layer l).Word → Bool) (a : BitVec 256) : Bool :=
 (decode l (read a)).any fun v => v.carry == c && ok v.word
def ranks (l : ℕ) (ok : (layer l).Word → Bool) :=
 (range (layer l).words.card).filter fun i => ok (unrank (layer l) i)
theorem accept_iff {l : ℕ} (hl : l < 4) (c : ℕ) (ok : (layer l).Word → Bool)
  (a : BitVec 256) :
  accept l c ok a = true ↔ a.toNat % 2^144 ∈
   draws (2^144) hits (layer l).words.card (newCT l) c (ranks l ok) := by
 have hx := Nat.mod_lt a.toNat (show 0 < 2^144 by decide)
 have hr := Nat.mod_lt (a.toNat % 2^144) (widths l hl).1
 rw [accept, decode_eq hl, read_toNat]
 simp only [draws, ranks, mem_filter, mem_range, (counts hl).1, hx, hr, true_and]
 by_cases h : a.toNat % 2^144 < cutoff l
 · rw [if_pos h]
   unfold cutoff at h
   simp only [h, true_and, Option.any_some, Bool.and_eq_true, beq_iff_eq]
 · rw [if_neg h]
   unfold cutoff at h
   simp only [h, false_and, Option.any_none, Bool.false_eq_true]
theorem selected_iff {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
  accept l c (fun d => decide ((layer l).Screened d)) a = true ↔
   a.toNat % 2^144 ∈ selectedDraws (layer l) (newCT l) c := by
 simp only [accept_iff hl, selectedDraws, ranks, Row.goodRanks, decide_eq_true_eq]
theorem offer_iff {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
  accept l c (fun _ => true) a = true ↔ a.toNat % 2^144 ∈ allDraws (layer l) (newCT l) c := by
 simp [accept_iff hl, allDraws, ranks]
#print axioms decode_eq
#print axioms decode_none
#print axioms readback
#print axioms accept_iff
#print axioms selected_iff
#print axioms offer_iff
end Uniform2752.CountScreen.Draw
