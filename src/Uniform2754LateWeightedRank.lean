import Uniform2754LateWeightedWalk
import Uniform2754LateExactPrefixQuote

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Rank

def Node.fits (v : Node) (t : Nat) (last : Bool) : Prop :=
  rankPrice t last (v.marks.active ++ v.marks.retired) * base^(t%4+1) * 1000 ≤
    unit * v.credit * inflation (t/4)

/-- Only the terminal date can be a partial block. -/
def Certificate : Prop :=
  ∀ t < 44, ∀ v ∈ layer (t/4) (t%4),
    (∀ w ∈ v.stop (t%4), w.fits t true) ∧
    (t%4 = 3 → ∀ w ∈ v.next (t/4) (t%4), w.fits t false)

end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
