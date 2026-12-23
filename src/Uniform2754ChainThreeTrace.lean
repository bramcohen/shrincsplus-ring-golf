import Uniform2754ChainThreeAssign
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



local notation "edge" => _root_.Short2755.Primary.RootGame.Alias29.step

/-- The observations needed by a single rank test. -/
structure View where
  visit : Prop
  send : Prop
  covers : Bool → Prop

def watch (z : Site) (v : Bool) (y : Site) : View :=
  ⟨edge z v = y,edge z (!v) = y,fun c => Contacts.Pair (edge z v) (edge y c)⟩

def originOf (k : Fin 3) (u : Fin 64) (x : Seed) :=
  siteAt ((x.1.val : ℤ) + (root k u).val)

theorem recoverOrigin (k : Fin 3) (u v : Fin 64) (t : Directions) :
    originOf k u (offset k u v,t) = root k v := by
  apply Fin.ext
  simp only [originOf,OwnerCode.offset,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal,
    Geometry.size,Nat.sub_zero,pow_zero,one_mul,siteAt]
  have h := (root k v).isLt
  omega

def look (k : Fin 3) (u : Fin 64) (t : Directions) (x : Seed) (d : ℕ) :=
  watch (motion x.2 (originOf k u x) d) (bitAt x.2 d)
    (Sibling (Coins.through t (root k u)) d)

theorem lookSwap (k : Fin 3) (u : Fin 64) (t : Directions) (x : Seed)
    (b c : Coins.Pair) (hd : d < 44) :
    look k u (swapEnds t b) (rotate x c) d = look k u t x d := by
  simp only [look,rotate,originOf,Sibling,Coins.through,swapSite _ _ _ hd.le,swapBit _ _ hd]

def observed (k : Fin 3) (r x : Ticket) (d : ℕ) :=
  watch ((Event.path k x).site d) (Event.turn x d) (Sibling (Event.path k r) d)

theorem lookActual (k : Fin 3) (r : Ticket) (b : Bucket n) (i : Fin n) (hd : d < 44) :
    look k r.1.1 (turnTape r) (physicalSeeds k b r i) d = observed k r (b i) d := by
  change look k r.1.1 (turnTape r) (offset k r.1.1 (b i).1.1,turnTape (b i)) d = _
  simp only [look,observed,recoverOrigin,Sibling,Coins.through,
    actualRoot k _ (by omega : d ≤ 46),actualTurn _ (by omega : d < 46)]
  rfl

#print axioms recoverOrigin
#print axioms lookSwap
#print axioms lookActual


abbrev Trace (a : ℕ) := Fin a → View

def recordView (k : Fin 3) (u : Fin 64) (t : Directions) (x : Seed) (a : ℕ) :
    Trace a := fun i => look k u t x i.val

def Guide.restrict (G : Guide a) (ha : a ≤ 44) (k : Fin 3) (u : Fin 64)
    (P : Trace a → Prop) : Guide a where
  support t := (G.support t).filter fun x => P (recordView k u t x a)
  hot := G.hot
  account := G.account
  rate := G.rate
  stable t := by
    intro x hx c
    obtain ⟨m,h⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨G.stable t x m c,?_⟩
    have e : recordView k u t (rotate x c) a = recordView k u t x a := by
      funext i
      have hi : i.val < 44 := by omega
      simp only [recordView,look,rotate,originOf,swapSite _ _ _ hi.le,swapBit _ _ hi]
    rwa [e]
  invariant t b := by
    rw [G.invariant]
    apply filter_congr
    intro x _
    have e : recordView k u (swapEnds t b) x a = recordView k u t x a := by
      funext i
      have hi : i.val < 44 := by omega
      simp only [recordView,look,Sibling,Coins.through,swapSite _ _ _ hi.le,swapBit _ _ hi]
    rw [e]
  ready t U h := G.ready t U (h.trans (filter_subset ..))
  state := G.state
  nonnegative := G.nonnegative
  bound t h z := le_trans (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ (filter_subset _ _)))) (G.bound t h z)

#print axioms Guide.restrict


def historyOf (k : Fin 3) (r x : Ticket) (a : ℕ) : Trace a :=
  fun i => observed k r x i.val

theorem physicalView (ha : a ≤ 44) (k : Fin 3) (r : Ticket) (b : Bucket n) (i : Fin n) :
    recordView k r.1.1 (turnTape r) (physicalSeeds k b r i) a =
      historyOf k r (b i) a := by
  funext l
  exact lookActual k r b i (by omega : l.val < 44)

variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {b : Bucket (n+1)} {p : Atom n}

def slice (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (lit : Fin (n+1) → Bool)
    (m : ℕ → Demand (n+1)) (P : Fin (n+1) → Trace (alignedStart j) → Prop) :=
  guided k u m (fun i => (assign j s hj g k u p lit i).restrict (safeCut hj) k u (P i))

theorem sliceValid (u : Fin 64) (lit : Fin (n+1) → Bool) (m : ℕ → Demand (n+1))
    (P : Fin (n+1) → Trace (alignedStart j) → Prop) :
    (slice j s hj g k u p lit m P).valid (alignedStart j) := guidedValid ..

theorem Holds.sliced (h : Holds j s hj g k r b p)
    (P : Fin (n+1) → Trace (alignedStart j) → Prop)
    (ok : ∀ i, P i (historyOf k r (b i) (alignedStart j))) :
    (slice j s hj g k r.1.1 p (lights j k r b)
      (request j s g k (fun i => b i.succ) r (b 0) p.1.val) P).contains k (alignedStart j) b r := by
  refine h.guided _ (fun i => (h.assigned i).1.trans (livePhysical k b r
    ((safeCut hj).trans (by decide)) i)) ?_
  intro i
  exact mem_filter.mpr ⟨(h.assigned i).2,(physicalView (safeCut hj) k r b i).symm ▸ ok i⟩

#print axioms physicalView
#print axioms sliceValid
#print axioms Holds.sliced

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
