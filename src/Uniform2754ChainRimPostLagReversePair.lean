import Uniform2754ChainRimPostLagReverse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
open Finset Contacts Cover Batch Paths Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000
variable {k : Fin 3} {j x d : ℕ} {a r : Ticket}

/-- A prescribed pair at an earlier site can use a depth-nine label only
in its outer role, and it activates at the same first-zero slot as a send. -/
theorem reversePair (hx : x ≤ 512) (hit : At k j r (9,x) a) (d9 : d+1<9)
    {o : Bool} (use : (Event.path k a).site (j+1+d+1) =
      pairSite ((Event.path k r).site (j+1+d+1)) ((Event.path k r).dir (j+1+d)) o) :
    prefixEnd k j r d ∧ o=true ∧ x < 2^(8-(d+1)) := by
  have tok : (9,x) ∈ tokens := (mem_tokens _).mpr ⟨show 9<10 by decide,hx⟩
  let f := firstFrame k r j
  let w := Event.path k r
  let t := j+1
  obtain ⟨n,low,lt,target⟩ := cone (anchor k r j) d
  change f.atSite d (w.site (t+d)) ↑n at target
  have v := f.stepSite target (f.turnBit (w.dir (t+d)))
  rw [unturn,←Path.follows] at v
  let bit := (f.turnBit (w.dir (t+d))).toNat
  let y := 2*n+1024+(if o then 2-2*bit else 1)
  have alt : alternate (d+1) y := by
    have one : bit ≤ 1 := by unfold bit;cases f.turnBit (w.dir (t+d)) <;> decide
    unfold alternate y
    rw [pow_succ _ (d+1),pow_succ _ d];rw [pow_succ] at lt
    split <;> omega
  have site : f.atSite (d+1) ((Event.path k a).site (j+1+(d+1))) y := by
    rw [←Nat.add_assoc,use]
    change f.atSite (d+1) (pairSite (w.site (t+d+1)) (w.dir (t+d)) o) y
    unfold y bit
    cases z : f.reverse <;> cases h : w.dir (t+d) <;> cases o <;>
      simp [FrameOf.atSite,Geometry.same,orient,z,FrameOf.turnBit,h,pairSite] at v ⊢ <;> omega
  obtain ⟨ex,eq⟩ := (windowCases tok hit d9.le (Or.inr alt) site).1 alt
  specialize eq d9
  have bound : x < 2^(8-(d+1)) := by
    change Exception 9 x (d+1) at ex
    unfold Exception at ex
    omega
  refine ⟨⟨n,?_,target,?_⟩,?_,bound⟩
  all_goals
    unfold y bit at eq
    rw [pow_succ _ (d+1)] at eq
    try change f.turnBit (w.dir (t+d)) = false
    cases h : f.turnBit (w.dir (t+d)) <;> cases o <;> simp [h] at eq ⊢ <;> omega


def reverseSlot (k : Fin 3) (j : ℕ) (r a : Ticket) (d : ℕ) :=
  Used (unitTape (Event.path k a)) (Event.path k r) (j+1+d) () ∨
  (d+1<9 ∧ ∃ o, (Event.path k a).site (j+1+d+1) =
      pairSite ((Event.path k r).site (j+1+d+1)) ((Event.path k r).dir (j+1+d)) o)

theorem markedPrefix (hx : x ≤ 512) (hit : At k j r (9,x) a) (d9 : d<9)
    (p : reverseSlot k j r a d) :
    prefixEnd k j r d ∧ x < 2^(8-d) := by
  rcases p with u | ⟨he,o,p⟩
  · obtain ⟨y,alt,h⟩ := usedVisit u
    have tok : (9,x) ∈ tokens := (mem_tokens _).mpr ⟨show 9<10 by decide,hx⟩
    have ex : Exception 9 x d := ((windowCases tok hit d9.le (Or.inr alt) h).1 alt).1
    exact ⟨(reverseUsed hx hit d9 u).1,by unfold Exception at ex;omega⟩
  have v := reversePair hx hit he p
  exact ⟨v.1,v.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem oneSlot {y b : ℕ} {a' : Ticket}
    (hx : x ≤ 512) (hy : y ≤ 512) (hit : At k j r (9,x) a) (hit' : At k j r (9,y) a')
    (d9 : d<9) (b9 : b<9) (p : reverseSlot k j r a d) (q : reverseSlot k j r a' b) : d=b :=
  prefixUnique d9 b9 (markedPrefix hx hit d9 p).1 (markedPrefix hy hit' b9 q).1

#print axioms reversePair
#print axioms oneSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
