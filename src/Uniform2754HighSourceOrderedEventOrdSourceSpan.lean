import Uniform2754HighSourceOrderedEventOrdSourceGrid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

def Span (words table charges start n : Nat) : Prop :=
  ∀ i, start ≤ i → i < start+n → failures (field words 304 i) charges (field table 1274 i) 26 = 0

theorem join {words table charges i n m : Nat} (a : Span words table charges i n)
    (b : Span words table charges (i+n) m) : Span words table charges i (n+m) := by
  intro j hl hu
  by_cases hj : j < i+n
  · exact a j hl hj
  exact b j (Nat.le_of_not_lt hj) (by rw [Nat.add_assoc]; exact hu)

theorem leaf {words table charges i w prices : Nat} (hw : field words 304 i = w)
    (hp : field table 1274 i = prices) (hf : failures w charges prices 26 = 0) :
    Span words table charges i 1 := by
  intro j hl hu
  have he : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hu) hl
  rw [he,hw,hp]
  exact hf

#print axioms join
#print axioms leaf
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
