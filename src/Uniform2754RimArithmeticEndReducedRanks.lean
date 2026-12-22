import Uniform2754RimArithmeticScaleGuard
import Uniform2754RimArithmeticScalePool

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
open GuardPack Pool
set_option maxHeartbeats 2000000

abbrev Data := Hist (ℕ × ℕ)

def flat (cut : Cut) : Data :=
  Pool.bind (GuardPack.table.map fun z => (z, (z.1.1:ℤ))) fun z =>
  Pool.bind (turns.map fun A => (A,1)) fun A =>
  Pool.bind (turns.map fun B => (B,1)) fun B =>
    (List.range 16).map fun mask =>
    ((digit z.1.2 mask, five A B mask cut 255 (fun k => digit (getSide z k) mask)),
     (-1 : ℤ)^(((List.range 4).filter mask.testBit).length))

private def combine : ℕ → Data → Data → Data
  | 0, L, R => L ++ R
  | _+1, [], R => R
  | _+1, L, [] => L
  | n+1, a::L, b::R =>
    if a.1 = b.1 then
      let w := a.2 + b.2
      if w = 0 then combine n L R else (a.1,w) :: combine n L R
    else if a.1.1*8192+a.1.2 < b.1.1*8192+b.1.2 then a :: combine n L (b::R)
    else b :: combine n (a::L) R

private theorem combine_eval (n : ℕ) (L R : Data) (g : ℕ × ℕ → ℤ) :
    eval (combine n L R) g = eval L g + eval R g := by
  induction n generalizing L R with
  | zero => rw [combine,eval_append]
  | succ n ih =>
    cases L with
    | nil => simp [combine,eval_nil]
    | cons a L =>
      cases R with
      | nil => simp [combine,eval_nil]
      | cons b R =>
        rw [combine]
        split
        next h =>
          simp only [eval_cons,h]
          split
          next e =>
            rw [ih]
            have hw := congrArg (fun x : ℤ => x*g b.1) e
            simp only [add_mul,zero_mul] at hw
            omega
          simp only [eval_cons,ih,add_mul]
          omega
        split <;> simp only [eval_cons,ih] <;> omega

private def pairs : List Data → List Data
  | a::b::t => combine 16384 a b :: pairs t
  | t => t

private theorem pairs_eval (xs : List Data) (g : ℕ × ℕ → ℤ) :
    eval (pairs xs).flatten g = eval xs.flatten g := by
  induction xs using pairs.induct with
  | case1 a b t ih => simp only [pairs,List.flatten_cons,eval_append,combine_eval,ih,add_assoc]
  | case2 t h => rw [pairs]; assumption

private def tidy (L : Data) : Data :=
  (Nat.rec (motive := fun _ => List Data) (L.map fun x => [x]) (fun _ ts => pairs ts) 15).flatten

private theorem tidy_eval (L : Data) (g : ℕ × ℕ → ℤ) : eval (tidy L) g = eval L g := by
  have e (n : ℕ) : eval (Nat.rec (motive := fun _ => List Data) (L.map fun x => [x])
      (fun _ ts => pairs ts) n).flatten g = eval L g := by
    induction n with
    | zero =>
      have e : (L.map fun x => [x]).flatten = L := by induction L <;> simp_all
      exact congrArg (fun xs => eval xs g) e
    | succ n ih => exact (pairs_eval _ g).trans ih
  exact e 15

def sorted (cut : Cut) := tidy (flat cut)

def moment (L : Data) (c h : ℕ) :=
  Pool.eval L (fun z => (z.1:ℤ)^c * (z.2:ℤ)^h)

theorem sorted_eq (cut : Cut) (c h : ℕ) :
    moment (sorted cut) c h = sieve cut c h := by
  rw [moment,sorted,tidy_eval,flat,←fastSieve_eq]
  simp only [eval_bind]
  simp only [Pool.eval,List.map_map,Function.comp_def,one_mul,fastSieve,mul_assoc]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
