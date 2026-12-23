import Uniform2754ChainThreeGuide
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


/-- Prescribed relative site, independent of the two bonus bits. -/
structure Location where
  pos : Directions → Site
  same : ∀ t b, pos (swapEnds t b) = pos t

def targetAt (d : ℕ) (h : d ≤ 44) : Location :=
  ⟨fun t => (goal 0 t).site d,fun t b => goalSwap t b h⟩

/-- One label, with the target tape fixed. The mass includes every
earlier mandatory stop on this label's actual path. -/
structure Journey (d : ℕ) where
  atEnd : Location
  support : Directions → Finset Seed
  mass : ℚ
  stable : ∀ t, Coins.stable (support t)
  invariant : ∀ t b, support (swapEnds t b) = support t
  sparse : ∀ t, Sparse play blank (support t) d mass
  land : ∀ t, ∀ x ∈ support t, (play x).site d = atEnd.pos t

variable {d a : ℕ}

def meetAt (S : Finset Seed) (d : ℕ) (y : Location) (t : Directions) :=
  S.filter fun x => (play x).site d = y.pos t

theorem memMeet {S : Finset Seed} {x : Seed} {y : Location} {t : Directions} :
    x ∈ meetAt S d y t ↔ x ∈ S ∧ (play x).site d = y.pos t := mem_filter

theorem meetStable (hd : d ≤ 44) {S : Finset Seed} (st : Coins.stable S)
    (y : Location) (t : Directions) : Coins.stable (meetAt S d y t) := by
  intro x hx b
  rw [memMeet] at hx ⊢
  exact ⟨st x hx.1 b,(swapSite x.2 b x.1 hd).trans hx.2⟩

def launch (hd : d ≤ 44) (S : Finset Seed) (r : ℚ) (st : Coins.stable S)
    (hn : 0 ≤ r) (bd : Density.bounded d S r) (y : Location) : Journey d where
  atEnd := y
  support := meetAt S d y
  mass := r * 2^46
  stable := meetStable hd st y
  invariant t b := by simp only [meetAt,y.same]
  sparse := by
    intro t
    apply sparseOfBound hd hn
    · intro z
      exact le_trans (Nat.cast_le.mpr (card_le_card
        (filter_subset_filter _ (filter_subset _ _)))) (bd z)
    intro x hx v hv
    exact (memMeet.mp hx).2.trans (memMeet.mp hv).2.symm
  land _ _ h := (memMeet.mp h).2

def Journey.visit (J : Journey d) (le : d ≤ a) (hi : a ≤ 44) (y : Location) : Journey a where
  atEnd := y
  support t := meetAt (J.support t) a y t
  mass := J.mass * Reentry.Partial.siteRate (a-d)
  stable t := meetStable hi (J.stable t) y t
  invariant t b := by simp only [meetAt,J.invariant,y.same]
  sparse t := Reentry.Partial.pin (J.sparse t) (filter_subset ..) le hi
    (fun x h => J.land t x (memMeet.mp h).1) (fun _ h => (memMeet.mp h).2)
  land _ _ h := (memMeet.mp h).2

#print axioms launch
#print axioms Journey.visit

def Journey.centered (J : Journey d) (finish : ∀ t, J.atEnd.pos t = (goal 0 t).site d) :
    Guide d where
  support := J.support
  hot := true
  account _ := .ordinary (.center J.mass)
  rate _ := 0
  stable := J.stable
  invariant := J.invariant
  ready := by
    intro t U sub
    rw [Account.valid] <;> try simp
    refine Credit.shrink ?_ sub
    exact ⟨J.sparse t,fun x m => (J.land t x m).trans (finish t)⟩
  state _ := rfl
  nonnegative _ := le_rfl
  bound := by intro t h; cases h

def Journey.departed (J : Journey d) (hd : d ≤ 36) (ha : d ≤ a)
    (away : ∀ t, ∀ x ∈ J.support t, Released (play x) (goal 0 t) d 2) : Guide a where
  support := J.support
  hot := false
  account _ := .ordinary (.gone d J.mass)
  rate _ := 0
  stable := J.stable
  invariant := J.invariant
  ready := by
    intro t U sub
    rw [Account.valid] <;> try simp
    refine Credit.shrink ?_ sub
    exact ⟨ha,hd,J.sparse t,fun x hx y hy =>
      (J.land t x hx).trans (J.land t y hy).symm,away t⟩
  state _ := rfl
  nonnegative _ := le_rfl
  bound := by intro t h; cases h

#print axioms Journey.centered
#print axioms Journey.departed

def relativeAt (d : ℕ) (h : d ≤ 44) (v : ℤ) : Location :=
  ⟨fun t => siteAt (((goal 0 t).site d).val + v),fun t b => by rw [goalSwap t b h]⟩

theorem relativeAway {J : Journey d} {v : ℤ} (hd : d ≤ 44)
    (e : J.atEnd = relativeAt d hd v) (ne : v ≠ 0) (l : -2 ≤ v) (r : v ≤ 2) :
    ∀ t, ∀ x ∈ J.support t, Released (play x) (goal 0 t) d 2 := by
  intro t x h
  refine ⟨v,?_,ne,by omega,by omega⟩
  rw [J.land t x h,e]
  simp only [relativeAt,siteAt,Geometry.same]
  omega

theorem physicalAt (k : Fin 3) (r : Ticket) (b : Bucket n) (i : Fin n)
    (hd : d ≤ 44) (v : ℤ) :
    (play (physicalSeeds k b r i)).site d = (relativeAt d hd v).pos (turnTape r) ↔
      Geometry.same v ((((Event.path k (b i)).site d).val:ℤ) - ((Event.path k r).site d).val) := by
  have e : Coins.backward (turnTape r) 0 (siteAt 0) = OwnerCode.offset k r.1.1 r.1.1 := by
    have z : Coins.backward (turnTape r) 0 (siteAt 0) = siteAt 0 :=
      Coins.right (turnTape r) 0 (siteAt 0)
    rw [z,OwnerCode.offset,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal]
    simp [Geometry.size]
  simp only [relativeAt,goal,e]
  change (Coins.through (turnTape (b i)) (OwnerCode.offset k r.1.1 (b i).1.1)).site d = _ ↔ _
  rw [trackOwner k r (b i) d (by omega),trackOwner k r r d (by omega),Fin.ext_iff]
  simp only [Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal,siteAt,Geometry.same]
  omega

#print axioms physicalAt

def rootHit (hd : d ≤ 44) (k : Fin 3) (u : Fin 64) (y : Location) :=
  launch hd (OwnerCode.lanes k (root k u)) (laneRate k d) (lanesStable k (root k u))
    (by unfold laneRate; positivity) (lanesBound (by omega) k (root k u)) y

def otherHit (hd : d ≤ 44) (k : Fin 3) (u : Fin 64) (y : Location) :=
  launch hd (off k (root k u)) ((offCap k d : ℚ) / 2^d) (offStable k (root k u))
    (by positivity) (offBound (u:=root k u) (Nat.mod_lt _ (Event.limits k).1) (by omega)) y

theorem rootHitMem (k : Fin 3) (r : Ticket) (b : Bucket n) (i : Fin n)
    (hd : d ≤ 44) (v : ℤ) :
    physicalSeeds k b r i ∈ (rootHit hd k r.1.1 (relativeAt d hd v)).support (turnTape r) ↔
      Geometry.same v ((((Event.path k (b i)).site d).val:ℤ) - ((Event.path k r).site d).val) := by
  have h : physicalSeeds k b r i ∈ OwnerCode.lanes k (root k r.1.1) :=
    laneMem k r.1.1 (b i).1.1 (turnTape (b i))
  simp only [rootHit,launch,memMeet,h,true_and,physicalAt]

theorem visitMem (k : Fin 3) (r : Ticket) (b : Bucket n) (i : Fin n)
    (J : Journey d) (le : d ≤ a) (ha : a ≤ 44) (v : ℤ) :
    physicalSeeds k b r i ∈
      (J.visit le ha (relativeAt a ha v)).support (turnTape r) ↔
      physicalSeeds k b r i ∈ J.support (turnTape r) ∧
      Geometry.same v ((((Event.path k (b i)).site a).val:ℤ) - ((Event.path k r).site a).val) := by
  simp only [Journey.visit,memMeet,physicalAt]

#print axioms visitMem

theorem otherHitMem (k : Fin 3) (r : Ticket) (b : Bucket n) (i : Fin n)
    (hd : d ≤ 44) (v : ℤ) :
    physicalSeeds k b r i ∈ (otherHit hd k r.1.1 (relativeAt d hd v)).support (turnTape r) ↔
      Event.owner k (b i) ≠ Event.owner k r ∧
      Geometry.same v ((((Event.path k (b i)).site d).val:ℤ) - ((Event.path k r).site d).val) := by
  have e : raw (root k r.1.1) (physicalSeeds k b r i) = root k (b i).1.1 :=
    rawOffset (root k r.1.1) (root k (b i).1.1) (turnTape (b i))
  have lim : (root k (b i).1.1).val < Event.width k := (Event.owner k (b i)).isLt
  simp only [otherHit,launch,memMeet,memOff,e,lim,true_and,physicalAt]
  simp only [ne_eq,Fin.ext_iff]
  rfl

#print axioms otherHitMem

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
