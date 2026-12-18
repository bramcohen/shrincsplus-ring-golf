import Uniform2754ChainRepairCatalogue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Visits.Data
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def oneMask (x : Source) (k d R : Nat) (blob : Nat → Nat) (s : Nat) :=
  decide (fast x k d 1 s<R) &&
    sweep (fun i => fast x k d R s/R^i%R == subtotal R blob s i) (k+d+1)

def pair (j : Fin 11) (k d m : Nat) :=
  let f := oneMask (some j) k d (2^144) (readExact j.val k d)
  f (2*m) && f (2*m+1)

theorem pieces (j : Fin 11) (k d : Nat)
    (a : pair j k d 0=true) (b : pair j k d 1=true)
    (c : pair j k d 2=true) (e : pair j k d 3=true)
    (f : pair j k d 4=true) (g : pair j k d 5=true)
    (h : pair j k d 6=true) (l : pair j k d 7=true) :
    testExact j k d=true := by
  change sweep (oneMask (some j) k d (2^144) (readExact j.val k d)) 16=true
  unfold pair at a b c e f g h l
  simp only [Bool.and_eq_true] at a b c e f g h l
  rw [sweepEq]
  intro i t
  interval_cases i
  · exact a.1
  · exact a.2
  · exact b.1
  · exact b.2
  · exact c.1
  · exact c.2
  · exact e.1
  · exact e.2
  · exact f.1
  · exact f.2
  · exact g.1
  · exact g.2
  · exact h.1
  · exact h.2
  · exact l.1
  · exact l.2
#print axioms pieces
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Visits.Data
