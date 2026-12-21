import Uniform2754LateWeightedRank

/-! Dates in one bank have identical alphabets, prices and fees. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

def Date (t : Nat) :=
  ∀ v ∈ layer (t/4) (t%4),
    (∀ w ∈ v.stop (t%4), w.fits t true) ∧
    (t%4 = 3 → ∀ w ∈ v.next (t/4) (t%4), w.fits t false)

structure Same (a b : Nat) : Prop where
  digits : alphabet a = alphabet b
  count : wordCount a = wordCount b
  fees : inflation a = inflation b
  rates : prices a = prices b

variable {a b t u : Nat}

theorem Same.next (h : Same a b) (v : Node) (d : Nat) :
    v.next a d = v.next b d := by
  have f : v.free a d = v.free b d := by
    funext m
    simp only [Node.free,rate,h.rates]
  have g : v.extend a d = v.extend b d := by
    funext k
    simp only [Node.extend,rate,h.rates]
  simp only [Node.next,f,g]

theorem Same.layers (h : Same a b) (d : Nat) : layer a d = layer b d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [layer,ih,h.next]

theorem Same.count_eq (h : Same a b) (f : Nat) (xs : List Nat) :
    rankCount a f xs = rankCount b f xs := by
  simp only [rankCount,below,choices,h.digits,h.count]

theorem date_transfer (h : Same (t/4) (u/4)) (e : t%4 = u%4) (proof : Date t) : Date u := by
  have eq (v : Node) (last : Bool) : v.fits t last = v.fits u last := by
    simp only [Node.fits,rankPrice,h.count_eq,h.count,e,h.fees]
  simpa only [Date,h.layers,e,h.next,eq] using proof

#print axioms date_transfer
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
