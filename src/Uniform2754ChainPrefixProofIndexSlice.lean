import Uniform2754ChainPrefixProofIndexRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
def atOffset (b : Block) (P : PartialPage) (j : ℕ) :=
  if j < b.fine.len then
    let a := point (b.fine.key j)
    P.kept a.1 a.2 == some (b.fine.atRow j)
  else
    let i := j-b.fine.len
    let a := pair (b.pool.key i)
    P.other a.1 a.2.1 a.2.2 == some (b.pool.atRow i)
def rangeOK (b : Block) (P : PartialPage) (j d : ℕ) :=
  decide (∀ t < d, atOffset b P (j+t) = true)

variable {b : Block} {P : PartialPage} {i d e : ℕ}

theorem glue (a : rangeOK b P i d = true) (c : rangeOK b P (i+d) e = true) :
    rangeOK b P i (d+e) = true := by
  simp only [rangeOK,decide_eq_true_eq] at *
  intro t ht
  by_cases h : t < d
  · exact a t h
  simpa only [show i+d+(t-d)=i+t by omega] using c (t-d) (by omega)

theorem acceptRange (a : rangeOK b P 0 (b.fine.len+b.pool.len) = true) :
    Accepted b P := by
  simp only [rangeOK,decide_eq_true_eq,Nat.zero_add] at a
  constructor
  · intro j hj
    have t := a j (by omega)
    simpa only [atOffset,hj,if_true,beq_iff_eq] using t
  · intro j hj
    have t := a (b.fine.len+j) (by omega)
    have ne : ¬ b.fine.len+j < b.fine.len := by omega
    simpa only [atOffset,ne,if_false,Nat.add_sub_cancel_left,beq_iff_eq] using t
#print axioms glue
#print axioms acceptRange
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
