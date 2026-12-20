import Uniform2754HighSourceOrderedEventOrdSourceEntry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

structure Selection (get : Nat → Nat) where
  catalog : Nat → Entry get
  tags : Nat → Nat

namespace Selection
variable {get : Nat → Nat} (a : Selection get)

def choose (s b : Nat) := a.catalog (field (a.tags b) 10 s)

def accepts (s b : Nat) := (a.choose s b).includes s b

def misses (tests n : Nat) :=
  acc (fun i => if a.accepts (field tests 16 i % 4096) (field tests 16 i / 4096)
    then 0 else 1) n

theorem accepts_at {tests n i : Nat} (h : a.misses tests n = 0) (hi : i < n) :
    a.accepts (field tests 16 i % 4096) (field tests 16 i / 4096) = true := by
  unfold misses at h
  have he := acc_zero h hi
  split at he
  · assumption
  contradiction

#print axioms accepts_at
end Selection
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
