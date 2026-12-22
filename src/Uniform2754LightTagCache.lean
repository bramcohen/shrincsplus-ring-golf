import Uniform2754LightAutoTag

/-! UNTESTED. Keep any subset of the 384 tag values of a stage.
Each retained entry is checked against a row using the previous cache.
Missing entries fall back to the same row on demand. -/
namespace Uniform2754.LightLiveFit
open Uniform2754.LightPriceDigits Uniform2754.LightCountBill

abbrev TagCache := Nat → Nat → Option Nat

def readTag (c : TagCache) (m : Nat) (row : Nat → Nat) (n : Nat) :=
  if m < 5 ∧ n < 384 then
    match c m n with
    | some v => v
    | none => row n
  else row n

def savedTag (c : TagCache) (m : Nat) (row : Nat → Nat) (n : Nat) :=
  match c m n with
  | none => true
  | some v => decide (v = row n)

theorem readTag_eq (c : TagCache) (m : Nat) (row : Nat → Nat)
    (ok : m < 5 → ∀ n < 384, savedTag c m row n = true) :
    readTag c m row = row := by
  funext n
  unfold readTag
  split
  · rename_i active
    have h := ok active.1 n active.2
    cases eq : c m n with
    | none => rfl
    | some v => simpa only [savedTag, eq, decide_eq_true_eq] using h
  · rfl

variable (u q : Nat) (last : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
  (base : Nat → Nat → Nat → Nat) (T : Nat → Nat → Nat → Counts)
  (K : Nat → Nat → Bool → Lanes) (c : TagCache)

def stageRow : Nat → Nat → Nat
  | 0 => fitRow q (4000*2^144) (base 0) last
  | m+1 =>
    let b := 7-(m+1)
    middleRow (denFixed u b) (16*radixFixed b) q (1000*advanceFixed u b q 1)
      (base (m+1)) (autoStock base (readTag c m (stageRow m)) b) (T b) (K b)

def cachedTag (m : Nat) := readTag c m (stageRow u q last base T K c m)

theorem cachedTag_eq
    (ok : ∀ m < 5, ∀ n < 384, savedTag c m (stageRow u q last base T K c m) n = true) :
    cachedTag u q last base T K c = autoTag u q (base 0) last base T K := by
  funext m
  rw [cachedTag, readTag_eq _ _ _ (ok m)]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stageRow, readTag_eq _ _ _ (ok m), ih, autoTag_succ]

#print axioms cachedTag_eq
end Uniform2754.LightLiveFit
