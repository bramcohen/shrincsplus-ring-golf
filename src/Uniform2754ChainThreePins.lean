import Uniform2754ChainThreeJourney
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired


open Coins CarrierEvent CarrierEncode.OwnerCode



variable {d a : ℕ}

def frameAt (k : Fin 3) (u : Fin 64) (d : ℕ) (t : Directions) : FrameOf :=
  let w := Coins.through t (root k u)
  ⟨Sibling w d,!w.dir d⟩

theorem frameSwap (k : Fin 3) (u : Fin 64) (hd : d < 44) (t : Directions) (b : Coins.Pair) :
    frameAt k u d (swapEnds t b) = frameAt k u d t := by
  simp only [frameAt,Sibling,Coins.through,swapSite _ _ _ hd.le,swapBit _ _ hd]

theorem actualTurn (r : Ticket) (hd : d < 46) :
    bitAt (turnTape r) d = Event.turn r d := by
  simp only [bitAt,turnTape,show 45-(45-d)=d by omega]

theorem actualRoot (k : Fin 3) (r : Ticket) (hd : d ≤ 46) :
    motion (turnTape r) (root k r.1.1) d = (Event.path k r).site d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [motion,Path.follows,ih (by omega),actualTurn _ (by omega)]
    rfl

theorem actualFrame (k : Fin 3) (r : Ticket) (hd : d < 46) :
    frameAt k r.1.1 d (turnTape r) = firstFrame k r d := by
  simp only [frameAt,firstFrame,Sibling,Coins.through,actualRoot k r hd.le,actualTurn r hd]
  rfl

def markedSite (f : FrameOf) (a : ℕ) (v : ℤ) :=
  let z := size a * f.site.val
  siteAt (if f.reverse then z + (size a - 1) - (1024+v) else z + (1024+v))

theorem markEq {f : FrameOf} {v : ℤ} {y : Site}
    (h : f.atSite a y (1024+v)) : y = markedSite f a v := by
  apply Fin.ext
  simp only [FrameOf.atSite,Geometry.orient,Geometry.same] at h
  simp only [markedSite,siteAt]
  split_ifs at h ⊢ <;> omega

def markLocation (k : Fin 3) (u : Fin 64) (hd : d < 44) (a : ℕ) (v : ℤ) : Location where
  pos t := Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal (root k u) 0
    (d+1+a) (markedSite (frameAt k u d t) a v)
  same t b := by rw [frameSwap k u hd]

theorem markLanding {r : Ticket} {b : Bucket n} {i : Fin n} {v : ℤ}
    (hd : d < 44) (hi : d+1+a ≤ 44)
    (mark : (firstFrame k r d).atSite a ((Event.path k (b i)).site (d+1+a)) (1024+v)) :
    (play (physicalSeeds k b r i)).site (d+1+a) =
      (markLocation k r.1.1 hd a v).pos (turnTape r) := by
  change (Coins.through (turnTape (b i)) (OwnerCode.offset k r.1.1 (b i).1.1)).site _ = _
  rw [trackOwner k r (b i) _ (by omega),markEq mark]
  simp only [markLocation,actualFrame k r (by omega : d < 46)]
  rfl

#print axioms markLanding

theorem markMember {r : Ticket} {b : Bucket n} {i : Fin n} {v : ℤ}
    (hd : d < 44) (hi : d+1+a ≤ 44)
    (mark : (firstFrame k r d).atSite a ((Event.path k (b i)).site (d+1+a)) (1024+v)) :
    physicalSeeds k b r i ∈
      (rootHit hi k r.1.1 (markLocation k r.1.1 hd a v)).support (turnTape r) := by
  exact memMeet.mpr ⟨laneMem k r.1.1 (b i).1.1 (turnTape (b i)),
    markLanding hd hi mark⟩

def outward (k : Fin 3) (u : Fin 64) (hd : d < 44) (a : ℕ) : Location where
  pos t := _root_.Short2755.Primary.RootGame.Alias29.step
    ((markLocation k u hd a (size a)).pos t) ((frameAt k u d t).turnBit false)
  same t b := by rw [Location.same,frameSwap k u hd]

theorem outerMember {r : Ticket} {b : Bucket n} {i : Fin n}
    (hd : d < 44) (hi : d+1+a+1 ≤ 44)
    (mark : (firstFrame k r d).atSite a ((Event.path k (b i)).site (d+1+a)) (1024+size a))
    (bit : Event.turn (b i) (d+1+a) = (firstFrame k r d).turnBit false) :
    physicalSeeds k b r i ∈
      ((rootHit (by omega : d+1+a ≤ 44) k r.1.1
        (markLocation k r.1.1 hd a (size a))).visit (by omega) hi
          (outward k r.1.1 hd a)).support (turnTape r) := by
  refine memMeet.mpr ⟨markMember hd _ mark,?_⟩
  rw [Path.follows,markLanding hd (by omega) mark]
  have turn : (play (physicalSeeds k b r i)).dir (d+1+a) = Event.turn (b i) (d+1+a) :=
    actualTurn _ (by omega)
  simp only [outward,actualFrame k r (by omega : d < 46),turn,bit]

#print axioms outerMember

variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {b : Bucket (n+1)} {p : Atom n}

theorem farTime (hj : j.val ≤ 27) (s : Fin 3) :
    j.val + 1 + Ordinary2754.Triple.far s ≤ 44 := by
  unfold Ordinary2754.Triple.far
  split <;> omega

theorem nearTime (hj : j.val ≤ 27) (s : Fin 3) :
    j.val + 1 + Ordinary2754.Triple.near s + 1 ≤ 44 := by
  unfold Ordinary2754.Triple.near
  split <;> omega

def endpoint (hj : j.val ≤ 27) (s : Fin 3) (k : Fin 3) (u : Fin 64) :=
  let a := Ordinary2754.Triple.near s
  let hi := nearTime hj s
  (rootHit (by omega : j.val+1+a ≤ 44) k u
    (markLocation k u j.isLt a (size a))).visit (by omega) hi
      (outward k u j.isLt a)

theorem Holds.left (h : Holds j s hj g k r b p) :
    physicalSeeds k b r (g 0).succ ∈
      (rootHit (farTime hj s) k r.1.1
        (markLocation k r.1.1 j.isLt (Ordinary2754.Triple.far s) 0)).support (turnTape r) :=
  markMember j.isLt (farTime hj s) h.2.2.1.2.1.2.2

theorem Holds.middle (h : Holds j s hj g k r b p) :
    physicalSeeds k b r (g 1).succ ∈
      (rootHit (by omega : j.val+1+1 ≤ 44) k r.1.1
        (markLocation k r.1.1 j.isLt 1 1)).support (turnTape r) :=
  markMember j.isLt (by omega : j.val+1+1 ≤ 44) h.2.2.1.2.2.1.2.2

theorem Holds.right (h : Holds j s hj g k r b p) :
    physicalSeeds k b r (g 2).succ ∈ (endpoint hj s k r.1.1).support (turnTape r) :=
  outerMember j.isLt (nearTime hj s) h.2.2.1.2.2.2.2.2 h.2.1

theorem Holds.extra {e : Fin 4} {l : Fin n} {i : Fin (8-e.val+1)} {x : Fin (2^i.val/2+1)}
    (h : Holds j s hj g k r b ⟨e,some (l,⟨i,x⟩)⟩) :
    physicalSeeds k b r l.succ ∈
      (rootHit (by omega : j.val+e.val+1+i.val ≤ 44) k r.1.1
        (markLocation k r.1.1 (by omega : j.val+e.val < 44) i.val x.val)).support (turnTape r) :=
  markMember (by omega : j.val+e.val < 44) (by omega : j.val+e.val+1+i.val ≤ 44)
    h.2.2.2.2.2.2.2.2

#print axioms Holds.left
#print axioms Holds.middle
#print axioms Holds.right
#print axioms Holds.extra

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
