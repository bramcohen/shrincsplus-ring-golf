import OrdinaryMask
import Program
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll trace profile token

theorem keepMarks (x : Phys) (v w : Path) (e : trace x v=trace x w) :
    realizes w (truncated x v 43) := by
  have u : cutStart x v=cutStart x w := by
    rw [trace,trace] at e
    exact congrArg Trace.same e
  rw [truncated,u]
  apply prefixMarks
  intro n a h
  rw [strip] at h
  split at h
  · rename_i c
    exact (tapEq e _ (.inl c)).symm.trans (Option.some.inj h)
  · contradiction

theorem terminalMark (x : Phys) (v : Path) (e : exactEnd x v) :
    (truncated x v 43).marks ≠ [] ∧ (truncated x v 43).rest = 2*2^0 := by
  have t : touch (edge v 42) (edge (liftPath x) 42) := by
    rw [exactEnd,wanted,preChild,preChild,preSibling] at e
    exact .inr (e.imp_right Or.inl)
  have a : strip v (liftPath x) 43 42 ≠ none := by
    rw [strip,if_pos ⟨by decide,t⟩]
    simp
  rcases trailing (strip v (liftPath x) 43) 0 0 44 with h|⟨n,l,r,u,g,m,s⟩
  · exact (a (h.2 42 (by decide) (by decide))).elim
  have k : n<43 := by
    by_contra d
    exact u (if_neg (fun z => d z.1))
  have b : n=42 := by
    by_contra d
    exact a (g 42 (by omega) (by decide))
  subst n
  exact ⟨m,s⟩

theorem trueBit (x : Phys) (v : Path) (e : exactEnd x v) :
    law (token x v) ≤ rolled x v 43 * (1/2) := by
  let p := truncated x v 43
  let y := lowPos v + 2304
  obtain ⟨m,r⟩ := terminalMark x v e
  have a : law (token x v) ≤ umean Path (fun w =>
      if realizes w p ∧ Joint.terminal w y (lastBit v) then 1 else 0) := by
    apply umean_mono
    intro w
    unfold atomCost
    split
    · rename_i h
      rw [token,token] at h
      have eq : trace x v=trace x w := congrArg Subtype.val h.symm
      have t := rawEnd v
      rw [tapEq eq 43 (.inr ⟨rfl,e⟩),rawEnd w] at t
      have z : Joint.terminal w y (lastBit v) := by
        unfold Joint.terminal
        rw [←show lowPos w=pos 16 (tag w 0) 13 2 by rw [lowPos],
          ←show lastBit w=Whole2049.bit (tag w 0) (code 16 13) 2 by rw [lastBit]]
        have vlt : lowPos v<2049 := by
          rw [←(Prod.mk.inj (rawEnd v)).1]
          exact (edge v 43).1.isLt
        rw [(Prod.mk.inj t).1,(Prod.mk.inj t).2]
        unfold aligned y
        omega
      rw [if_pos ⟨keepMarks x v w eq,z⟩]
    · split <;> norm_num
  have q := a.trans (grouped p _ y (lastBit v) r (fun h => (m h).elim))
  rw [Nat.cast_pow,Nat.cast_ofNat] at q
  exact q.trans (mul_le_mul (fullyPaid x v 43) (suffixCost _ _ _ (by decide : 0<44)).1
    (by positivity) ((massNN _).trans (fullyPaid _ _ _)))

theorem silentBit (x : Phys) (v : Path) :
    law (token x v) ≤ rolled x v 43 := by
  apply le_trans _ ((Joint.one (truncated x v 43)).trans (fullyPaid x v 43))
  apply umean_mono
  intro w
  unfold atomCost
  split
  · rename_i h
    rw [token,token] at h
    have eq : trace x v=trace x w := congrArg Subtype.val h.symm
    rw [Joint.hit,if_pos (toWire (keepMarks x v w eq))]
  · rw [Joint.hit]; split <;> norm_num
#print axioms trueBit
#print axioms silentBit
end
end Short2755.Primary.Trio.Track
