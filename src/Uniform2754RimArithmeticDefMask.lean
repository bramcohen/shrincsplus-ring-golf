import Uniform2754RimArithmeticDefRank
import Mathlib.Data.Nat.ModEq

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

/-- One eleven-bit digit per helper word. A surviving digit contains the
weight, so intersections cost a single bitwise AND. -/
def encode (P : Word → Bool) : List (Word × ℕ) → ℕ
  | [] => 0
  | v::L => (if P v.1 then v.2 else 0) + 2048 * encode P L

private theorem digit_and (a b x y : ℕ) (ha : a < 2048) (hb : b < 2048) :
    ((a+2048*x) &&& (b+2048*y)) = (a &&& b) + 2048 * (x &&& y) := by
  have e (u v : ℕ) : (u &&& v) % 2048 = u % 2048 &&& v % 2048 :=
    Nat.and_mod_two_pow (n:=11)
  have f (u v : ℕ) : (u &&& v) / 2048 = u / 2048 &&& v / 2048 :=
    Nat.and_div_two_pow (n:=11)
  conv_lhs => rw [← Nat.mod_add_div ((a+2048*x) &&& (b+2048*y)) 2048]
  rw [e,f,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.add_mul_div_left _ _ (by decide),
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,
    zero_add,zero_add]

theorem encode_and (P Q : Word → Bool) (L : List (Word × ℕ))
    (h : (L.map Prod.snd).sum < 2048) :
    encode P L &&& encode Q L = encode (fun v => P v && Q v) L := by
  induction L with
  | nil => simp [encode]
  | cons v L ih =>
    simp only [List.map_cons,List.sum_cons] at h
    rw [encode,encode,encode,digit_and _ _ _ _ (by split <;> omega) (by split <;> omega),
      ih (by omega)]
    cases a : P v.1 <;> cases b : Q v.1 <;> simp

private theorem encode_mod (P : Word → Bool) (L : List (Word × ℕ)) :
    encode P L ≡ (L.map fun v => if P v.1 then v.2 else 0).sum [MOD 2047] := by
  induction L with
  | nil => exact Nat.ModEq.refl _
  | cons v L ih =>
    rw [encode,List.map_cons,List.sum_cons]
    apply Nat.ModEq.add_left
    simpa only [one_mul] using (show 2048 ≡ 1 [MOD 2047] by decide).mul ih

theorem encode_count (P : Word → Bool) :
    encode P words % 2047 = (words.map fun v => if P v.1 then v.2 else 0).sum := by
  have h : (words.map fun v => if P v.1 then v.2 else 0).sum ≤ (words.map Prod.snd).sum := by
    generalize words = L
    induction L with
    | nil => exact le_rfl
    | cons v L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (by split <;> simp) ih
  rw [rankTotals.2] at h
  apply Eq.trans (show encode P words % 2047 = (words.map fun v => if P v.1 then v.2 else 0).sum % 2047 from encode_mod P words)
  exact (Nat.mod_eq_of_lt (show
    (words.map fun v => if P v.1 then v.2 else 0).sum < 2047 by omega))

def threshold (i n : ℕ) : ℕ :=
  encode (fun v => decide (v[i]?.getD 0 < n)) words

def initial : ℕ := encode (fun _ => true) words

def thresholdRow (i : ℕ) : List ℕ := (List.range 8).map (threshold i)

def thresholdAt (i n : ℕ) : ℕ :=
  (thresholdRow i)[n]?.getD (threshold i n)

theorem thresholdAt_eq (i n : ℕ) : thresholdAt i n = threshold i n := by
  unfold thresholdAt thresholdRow
  by_cases h : n < 8
  · rw [List.getElem?_eq_getElem (by simp [h]),List.getElem_map,List.getElem_range]
    rfl
  rw [List.getElem?_eq_none (by simp [Nat.le_of_not_lt h])]
  rfl

/-- For the four slots and eight thresholds, each mask is shared across
all target words and all patterns. -/
def restrict (i : ℕ) (s : Sym) (t : Word) (m : ℕ) : ℕ :=
  if s.1 then m &&& thresholdAt i (t[i]?.getD 0) else m

theorem restrict_encode (i : ℕ) (s : Sym) (t : Word) (P : Word → Bool) :
    restrict i s t (encode P words) = encode (fun v =>
      P v && (!s.1 || decide (v[i]?.getD 0 < t[i]?.getD 0))) words := by
  have h : (words.map Prod.snd).sum < 2048 := by rw [rankTotals.2]; decide
  cases e : s.1 <;> simp [restrict,thresholdAt_eq,threshold,e,encode_and _ _ _ h]

def countMask : ℕ → Pattern → Word → ℕ → ℕ
  | _, [], _, m => m % 2047
  | i, s::p, t, m => countMask (i+1) p t (restrict i s t m)

def exitMask : ℕ → Pattern → Word → ℕ → ℕ
  | _, [], _, _ => 0
  | i, s::p, t, m =>
    (if s.1 then 0 else 2^p.length * (m % 2047)) +
    exitMask (i+1) p t (restrict i s t m)

theorem countMask_aux (i : ℕ) (p : Pattern) (t : Word) (P : Word → Bool) :
    countMask i p t (encode P words) =
    encode (fun v => P v && clears i p t v) words % 2047 := by
  induction p generalizing i P with
  | nil => simp [countMask,clears]
  | cons s p ih => simp only [countMask,restrict_encode,ih,clears,Bool.and_assoc]

theorem countMask_eq (i : ℕ) (p : Pattern) (t : Word) :
    countMask i p t initial = lose i p t := by
  simp [initial,countMask_aux,encode_count,lose]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
