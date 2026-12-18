import Uniform2754RimArithmeticDefMask
import Uniform2754RimArithmeticDefPack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1600000

private theorem depart_sum (i : ℕ) (s : Sym) (p : Pattern) (t : Word)
    (P : Word → Bool) (L : List (Word × ℕ)) :
    (L.map fun v => depart i (s::p) t v.1 * (if P v.1 then v.2 else 0)).sum =
    (if s.1 then 0 else 2^p.length * (L.map fun v => if P v.1 then v.2 else 0).sum) +
    (L.map fun v => depart (i+1) p t v.1 *
      (if P v.1 && (!s.1 || decide (v.1[i]?.getD 0 < t[i]?.getD 0)) then v.2 else 0)).sum := by
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases h : s.1
    · simp only [depart,h,Bool.false_and,Bool.not_false,Bool.true_or,Bool.and_true,
        Bool.false_eq_true,↓reduceIte]
      ring
    by_cases e : t[i]?.getD 0 ≤ v.1[i]?.getD 0
    · simp [depart,h,e,not_lt_of_ge e]
    · simp [depart,h,e,lt_of_not_ge e]

theorem exitMask_aux (i : ℕ) (p : Pattern) (t : Word) (P : Word → Bool) :
    exitMask i p t (encode P words) =
    (words.map fun v => depart i p t v.1 * (if P v.1 then v.2 else 0)).sum := by
  induction p generalizing i P with
  | nil =>
    rw [exitMask]
    generalize words = L
    induction L <;> simp_all [depart]
  | cons s p ih =>
    rw [exitMask,restrict_encode,ih,encode_count,depart_sum]

theorem exitMask_eq (i : ℕ) (p : Pattern) (t : Word) :
    exitMask i p t initial = exits i p t := by
  simp only [initial,exitMask_aux,exits,↓reduceIte]

def fastX : ℕ → Pattern → Word → ℕ
  | _, [], _ => 0
  | i, s::p, t =>
    (if s.2.1 then 8 * countMask i [s] t initial + (if s.1 then 0 else 16200) else 0) +
    (if s.2.2 then 16200 + 2^i * exitMask (i+1) p t initial else 0) +
    fastX (i+1) p t

def fastY : ℕ → Pattern → Word → ℕ
  | _, [], _ => 0
  | i, s::p, t =>
    (if s.2.2 then 2^i * countMask (i+1) p t initial else 0) + fastY (i+1) p t

theorem fastX_eq (i : ℕ) (p : Pattern) (t : Word) : fastX i p t = x i p t := by
  induction p generalizing i with
  | nil => rfl
  | cons s p ih => rw [fastX,x,countMask_eq,exitMask_eq,ih]

theorem fastY_eq (i : ℕ) (p : Pattern) (t : Word) : fastY i p t = y i p t := by
  induction p generalizing i with
  | nil => rfl
  | cons s p ih => rw [fastY,y,countMask_eq,ih]

abbrev RankAtom := ℕ × ℕ × ℕ × ℕ × ℕ

def fastRanks (p : Pattern) : List RankAtom :=
  words.map fun z => (exitMask 0 p z.1 initial,countMask 0 p z.1 initial,
    fastX 0 p z.1,fastY 0 p z.1,z.2)

theorem fastRanks_eq (p : Pattern) :
    fastRanks p = words.map fun z => (a p z.1,b p z.1,x 0 p z.1,y 0 p z.1,z.2) := by
  simp only [fastRanks,exitMask_eq,countMask_eq,fastX_eq,fastY_eq,a,b]

def readRanks (L : List RankAtom) (c f B : ℕ) : ℕ :=
  (L.map fun (u,v,r,s,w) => w * (u+v*B)^c * (r+s*B)^f).sum

theorem readRanks_eq (p : Pattern) (c f B : ℕ) :
    readRanks (fastRanks p) c f B = packedRanks p c f B := by
  rw [readRanks,fastRanks_eq,List.map_map]
  rfl

#print axioms readRanks_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
