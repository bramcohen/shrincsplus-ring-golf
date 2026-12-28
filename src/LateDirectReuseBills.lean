import LateDirectPartition

namespace Uniform2754.LateProduct.Fast.Bank.Run

def optBase (T : Ends) (n f r j s : Nat) :=
  arg (min n (j+r)) fun z => T.pool f z s

def optPeak (T : Ends) (n f r j : Nat) :=
  arg r fun x => arg j fun y => Ends.maximum (optBase T n f x y) (y+1)

def optPrice (T : Ends) (n f : Nat) (w : State) (o : Bool) (j s : Nat) :=
  arg j fun v =>
  if v < Ends.cut n then T.fine f w o v s else optBase T n f (w.x+w.y+w.z) v s

def optOther (T : Ends) (P : Table) (b n : Nat) (i : Bool) (k r f : Nat) :=
  arg k fun v => arg r fun t =>
  Ends.upper P (6+f) b n v 0 i (fun _ => optBase T n f t) (optPeak T n f t) (Ends.wide b n v t)

def optKept (T : Ends) (R : Prices) (b n : Nat) (i : Bool) (w : State) (f : Nat) :=
  arg w.k fun k => arg (w.x+w.y+w.z) fun r =>
  let c := Ends.limit n-k
  let J := optPrice T n f w
  Ends.lower R.fine (6+f) b n k c i J (fun E Z => grid false E Z 16 b n 3 w) +
    Ends.upper R.pool (6+f) b n k c i J (optPeak T n f r)
      (fun E => grid true E 0 16 b n 3 w)

def optFine (T : Span.Matrix) (n p : Nat) (w : State) (o : Bool) (j s : Nat) :=
  arg w.x fun x => arg (w.y+w.z) fun r => arg (Span.badge w.tx) fun t =>
  arg (Span.badge w.ty + Span.badge w.tz) fun a =>
    Span.fine T n p ⟨0,x,r,0,t,min a 1,a-1⟩ o j s

def optEnds (U : Span.Levels) (n b : Nat) (words : Nat → Nat) : Ends where
  fine c := optFine (U.read (4*b+c)) n (4*b+c)
  pool c := Span.readPrice (words c)

def optCoarse (T : Ends) (P : Prices) (A : Charges) (b n : Nat) :=
  pooled A n (fun i k r => Ends.sum4 (optOther T P.pool b n i k r))

def optBill (T : Ends) (P : Prices) (A : Charges) (K : Directory) (M : Map) (b n : Nat) :=
  checks A K M n (fun i w => Ends.sum4 (optKept T P b n i w))

theorem base_eq : optBase = Ends.base := by
  funext T n f r j s
  simp only [optBase,arg_eq,Ends.base]

theorem peak_eq : optPeak = Ends.peak := by
  funext T n f r j
  simp only [optPeak,arg_eq,base_eq,Ends.peak]

theorem price_eq : optPrice = Ends.price := by
  funext T n f w o j s
  simp only [optPrice,arg_eq,base_eq,Ends.price]

theorem other_eq : optOther = Ends.other := by
  funext T P b n i k r f
  simp only [optOther,arg_eq,base_eq,peak_eq,Ends.other]

theorem kept_eq : optKept = Ends.kept := by
  funext T R b n i w f
  simp only [optKept,arg_eq,price_eq,peak_eq,Ends.kept]

theorem fine_eq : optFine = Span.fine := by
  funext T n p w o j s
  let a := Span.badge w.ty + Span.badge w.tz
  have one : Span.badge (Span.badge w.tx) = Span.badge w.tx := by
    by_cases h : w.tx = 0 <;> simp [Span.badge,h]
  have two : Span.badge (min a 1) + Span.badge (a-1) = a := by
    by_cases hy : w.ty = 0 <;> by_cases hz : w.tz = 0 <;>
      simp [a,Span.badge,hy,hz]
  dsimp only [a] at two
  simp only [optFine,arg_eq,Span.fine,Span.piece,Nat.add_zero,one,two]

theorem ends_eq : optEnds = Span.rounded := by
  funext U n b words
  simp only [optEnds,Span.rounded,fine_eq]

theorem coarse_eq : optCoarse = testOther := by
  funext T P A b n
  simp only [optCoarse,testOther,other_eq]

theorem bill_eq : optBill = testKept := by
  funext T P A K M b n
  simp only [optBill,testKept,kept_eq]

theorem useOther {T : Ends} {P : Prices} {A : Charges} {b n m : Nat}
    (h : Pass (optCoarse T P A b n) m) : Pass (testOther T P A b n) m := by
  rw [coarse_eq] at h
  exact h

theorem useKept {U : Span.Levels} {P : Prices} {A : Charges} {K : Directory} {M : Map}
    {words : Nat → Nat} {b n m : Nat}
    (h : Pass (optBill (optEnds U n b words) P A K M b n) m) :
    Pass (testKept (Span.rounded U n b words) P A K M b n) m := by
  rw [bill_eq,ends_eq] at h
  exact h

end Uniform2754.LateProduct.Fast.Bank.Run
