import Uniform2754RimArithmeticDefOneCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def tailLoss (i : ℕ) (s : List Bool) : ℕ :=
  (words.map fun z => z.2 * countMask i (opened s) z.1 initial).sum

def cachedLoss : ℕ → List Bool → ℕ
  | 1, [false, false, false] => 4100625
  | 1, [false, false, true] => 1778505
  | 1, [false, true, false] => 1779523
  | 1, [false, true, true] => 552262
  | 1, [true, false, false] => 1779161
  | 1, [true, false, true] => 549387
  | 1, [true, true, false] => 547577
  | 1, [true, true, true] => 67456
  | 2, [false, false] => 4100625
  | 2, [false, true] => 1778505
  | 2, [true, false] => 1779523
  | 2, [true, true] => 552262
  | 3, [false] => 4100625
  | 3, [true] => 1778505
  | 4, [] => 4100625
  | i, s => tailLoss i s

theorem cachedLoss_eq (i : ℕ) (s : List Bool) :
    cachedLoss i s = tailLoss i s := by
  unfold cachedLoss
  split <;> first | decide +kernel | rfl

theorem loss_selection (i : ℕ) (p : Pattern) :
    cachedLoss i (p.map Prod.fst) = (words.map fun z => z.2 * lose i p z.1).sum := by
  have e (t v : Word) : clears i (opened (p.map Prod.fst)) t v = clears i p t v := by
    induction p generalizing i with
    | nil => rfl
    | cons s p ih =>
      rw [List.map_cons,show opened (s.1 :: p.map Prod.fst) =
        (s.1,true,true)::opened (p.map Prod.fst) by rfl,clears,clears,ih]
  simp only [cachedLoss_eq,tailLoss,countMask_eq,lose,e]

def fastYFrom : ℕ → Pattern → ℕ
  | _, [] => 0
  | i, s::p =>
    (if s.2.2 then 2^i * cachedLoss (i+1) (p.map Prod.fst) else 0) + fastYFrom (i+1) p

private theorem y_split (i : ℕ) (s : Sym) (p : Pattern) (L : List (Word × ℕ)) :
    (L.map fun z => z.2 * y i (s::p) z.1).sum =
    (if s.2.2 then 2^i * (L.map fun z => z.2 * lose (i+1) p z.1).sum else 0) +
    (L.map fun z => z.2 * y (i+1) p z.1).sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases h : s.2.2 <;> simp only [y,h,Bool.false_eq_true,↓reduceIte] <;> ring

theorem fastYFrom_eq (i : ℕ) (p : Pattern) :
    fastYFrom i p = (words.map fun z => z.2 * y i p z.1).sum := by
  induction p generalizing i with
  | nil =>
    rw [fastYFrom]
    generalize words = L
    induction L <;> simp_all [y]
  | cons s p ih => rw [fastYFrom,loss_selection,ih,y_split]

def fastYTotal (p : Pattern) := fastYFrom 0 p

theorem fastYTotal_eq (p : Pattern) :
    fastYTotal p = (words.map fun z => z.2 * y 0 p z.1).sum := fastYFrom_eq 0 p

#print axioms fastYTotal_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
