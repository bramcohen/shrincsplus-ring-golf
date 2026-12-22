import Uniform2754ChainThreeCut
import Uniform2754ChainThreeImposed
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


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix


def lights (j : Fin 44) (k : Fin 3) (r : Ticket) (b : Bucket n) (i : Fin n) :=
  Account.live (play (physicalSeeds k b r i)) (goal 0 (turnTape r)) (alignedStart j)

theorem safeCut (hj : j.val ≤ 27) : alignedStart j ≤ 44 :=
  (alignedBounds hj).2.1.trans (by decide)

def reserveGuide (j : Fin 44) (hj : j.val ≤ 27) (k : Fin 3) (u : Fin 64)
    (p : Atom n) (i : Fin n) (lit : Bool) : Guide (alignedStart j) :=
  let fallback := basic (safeCut hj) k u lit
  match p with
  | ⟨_,none⟩ => fallback
  | ⟨e,some (l,⟨v,x⟩)⟩ =>
    if h : i = l ∧ 0 < e.val ∧ e.val ≤ remaining j then
      extraGuide k u j hj e h.2.1 h.2.2 v x
    else fallback

def assign (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (lit : Fin (n+1) → Bool) :
    Fin (n+1) → Guide (alignedStart j) :=
  Fin.cases ((imposed k u j (cut j s hj).isLt.le).atCut (cut j s hj).isLt.le
    (safeCut hj) (lit 0)) fun i =>
    if i = g 0 then farGuide j s hj k u
    else if i = g 1 then middleGuide j hj k u
    else if i = g 2 then
      (endpoint hj s k u).atCut (nearTime hj s) (safeCut hj) (lit i.succ)
    else reserveGuide j hj k u p i (lit i.succ)

variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {b : Bucket (n+1)} {p : Atom n}

def fits (j : Fin 44) (k : Fin 3) (r : Ticket) (b : Bucket n)
    (i : Fin n) (G : Guide (alignedStart j)) :=
  G.hot = lights j k r b i ∧ physicalSeeds k b r i ∈ G.support (turnTape r)

theorem basicFits (hj : j.val ≤ 27) (i : Fin (n+1)) :
    fits j k r b i (basic (safeCut hj) k r.1.1 (lights j k r b i)) :=
  ⟨basicHot ..,basicMem ..⟩

theorem Holds.reserved (h : Holds j s hj g k r b p) (i : Fin n) :
    fits j k r b i.succ (reserveGuide j hj k r.1.1 p i (lights j k r b i.succ)) := by
  obtain ⟨e,_|⟨l,v,x⟩⟩ := p
  · exact basicFits hj _
  simp only [reserveGuide]
  split
  next a =>
    obtain ⟨rfl,he,hu⟩ := a
    have m := h.extraStored he
    exact ⟨m.2.trans (livePhysical k b r (safeCut hj |>.trans (by decide)) _).symm,m.1⟩
  exact basicFits hj _


theorem Holds.assigned (h : Holds j s hj g k r b p) (i : Fin (n+1)) :
    fits j k r b i (assign j s hj g k r.1.1 p (lights j k r b) i) := by
  have hi : alignedStart j ≤ 46 := (safeCut hj).trans (by decide)
  cases i using Fin.cases with
  | zero =>
    simp only [assign,Fin.cases_zero]
    exact ⟨Journey.cutHot ..,Journey.cutMem _ _ _ h.imposed⟩
  | succ i =>
    simp only [assign,Fin.cases_succ]
    split
    next e =>
      subst i
      exact ⟨h.farCold.trans (livePhysical k b r hi _).symm,h.farStored⟩
    split
    next e =>
      subst i
      exact ⟨h.middleCold.trans (livePhysical k b r hi _).symm,h.middleStored⟩
    split
    next e =>
      subst i
      exact ⟨Journey.cutHot ..,Journey.cutMem _ _ _ h.right⟩
    exact h.reserved i

def entry (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (lit : Fin (n+1) → Bool)
    (m : ℕ → Demand (n+1)) :=
  guided k u m (assign j s hj g k u p lit)

theorem entryValid (u : Fin 64) (lit : Fin (n+1) → Bool) (m : ℕ → Demand (n+1)) :
    (entry j s hj g k u p lit m).valid (alignedStart j) :=
  guidedValid ..

theorem Holds.enter (h : Holds j s hj g k r b p) :
    (entry j s hj g k r.1.1 p (lights j k r b)
      (request j s g k (fun i => b i.succ) r (b 0) p.1.val)).contains k (alignedStart j) b r :=
  h.guided _ (fun i => (h.assigned i).1.trans (livePhysical k b r
    ((safeCut hj).trans (by decide)) i)) (fun i => (h.assigned i).2)

#print axioms Holds.reserved
#print axioms Holds.assigned
#print axioms entryValid
#print axioms Holds.enter

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
