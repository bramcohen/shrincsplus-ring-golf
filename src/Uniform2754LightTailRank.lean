import Uniform2754ChainWarmProofTraceStreamSupport

/-! UNTESTED. The read index of a retained word is below ten. -/
namespace WarmCore.Intake.Light.Stream

def tailPrice (s : Setup) (n : Nat) (W : Occupancy) : Bank :=
  let ab := Setup.age s.u n
  Flow.memo fun l i g F G =>
    if gone n i g then 0 else
      Packet.fee l (Sparse.dotProd l
        (entries (Sparse.sample W s.q ab.1 ab.2) l i g F G)
        (pairs (s.stage n) l))

theorem tailPrice_eq (s : Setup) (n l i g F G : Nat) (hl : l < 10) :
    tailPrice s n (s.state n) l i g F G = s.rank n (s.state n) l i g F G := by
  simp only [tailPrice, Flow.memo_eq]
  split
  · rename_i h
    exact (valueZero (support s n i g h) s n l F G hl).symm
  · simp only [Setup.rank, rows, Flow.price, Flow.memo_eq, Sparse.dot_eq, Sparse.sample_eq]

theorem clip_tailPrice (s : Setup) (n : Nat) :
    clip s.late (tailPrice s n (s.state n)) = s.state (n+1) := by
  rw [Setup.state]
  funext k i g c F G C
  by_cases h : 9 < k+i
  · simp only [clip, if_pos h]
  · simp only [clip, if_neg h, Flow.trim, read, tailPrice_eq s n (k+i) g c G C (by omega)]
    rfl

#print axioms clip_tailPrice
end WarmCore.Intake.Light.Stream
