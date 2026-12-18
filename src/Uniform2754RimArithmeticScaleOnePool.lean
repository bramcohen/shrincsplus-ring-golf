import Uniform2754RimArithmeticScaleGuard
import Uniform2754RimArithmeticScalePool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
open Pool
set_option maxHeartbeats 1500000

def parity (m : ℕ) : ℤ := (-1 : ℤ)^(((List.range 4).filter m.testBit).length)

def otherCount (z : Info) (m A B : ℕ) : ℤ :=
  five A B m (0,0) 255 (fun k => digit (getSide z k) m)

def oneRow (z : Info) (m : ℕ) : ℕ × ℤ :=
  (digit z.1.2 m, (z.1.1 : ℤ) * parity m *
    (otherCount z m 0 0 + otherCount z m 0 1 + otherCount z m 1 0 + otherCount z m 1 1))

def oneContribution (z : Info) (c : ℕ) (s : List ℕ) : ℤ :=
  (z.1.1 : ℤ) * (turns.map fun A => (turns.map fun B =>
    (s.map fun m => parity m * (digit z.1.2 m : ℤ)^c * otherCount z m A B).sum).sum).sum

theorem oneRow_eq (z : Info) (c : ℕ) (s : List ℕ) :
    eval (s.map (oneRow z)) (fun a => (a:ℤ)^c) = oneContribution z c s := by
  induction s with
  | nil => simp [eval,oneContribution]
  | cons m s ih =>
    rw [List.map_cons,eval_cons,ih]
    simp only [oneContribution,oneRow,turns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring

def byCenter (l : List Info) : Hist ℕ := l.flatMap fun z => (List.range 16).map (oneRow z)

theorem byCenter_eq (c : ℕ) (l : List Info) :
    eval (byCenter l) (fun a => (a:ℤ)^c) =
      (l.map fun z => oneContribution z c (List.range 16)).sum := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    unfold byCenter at *
    rw [List.flatMap_cons,eval_append,oneRow_eq,ih,List.map_cons,List.sum_cons]

def onePool : Hist ℕ :=
  (radix id 10 (byCenter table)).foldr collect []

theorem onePool_eq (c : ℕ) :
    guards (0,0) c 1 = eval onePool (fun a => (a:ℤ)^c) * 1020^(78-c-1) := by
  have e (l : Hist ℕ) :
      eval (l.foldr collect []) (fun a => (a:ℤ)^c) = eval l (fun a => (a:ℤ)^c) := by
    induction l with
    | nil => rfl
    | cons z l ih => rw [List.foldr_cons,eval_collect,ih,eval_cons]
  rw [onePool,e,eval_radix,byCenter_eq,guards_eq_sieve,←fastSieve_eq]
  simp only [fastSieve,pow_one,oneContribution,parity,otherCount]

#print axioms onePool_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
