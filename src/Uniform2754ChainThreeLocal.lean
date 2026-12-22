import Uniform2754ChainThreeHorizon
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





namespace Counts
open Coins.Density
local notation "edge" => _root_.Short2755.Primary.RootGame.Alias29.step



/-- The allowed histories are specified by an initial site condition
and local tests on the first d edges. -/
structure Local (d : ℕ) (S : Finset Seed) where
  initial : Site → Prop
  gate : Gate
  correct : S = allowed initial gate d

variable {S : Finset Seed}

def start (I : Site → Prop) [DecidablePred I] (d : ℕ) :
    Local d (univ.filter fun x : Seed => I x.1) := by
  refine ⟨I,fun _ _ _ => True,?_⟩
  ext
  simp [memAllowed]

def lanesLocal (k : Fin 3) (u : Site) (d : ℕ) :
    Local d (OwnerCode.lanes k u) :=
  start (fun y => (siteAt ((u.val:ℤ)+y.val)).val < Event.width k) d

def Local.filter (h : Local d S) (F : Gate) :
    Local d (S.filter fun x => ∀ i < d, F i ((play x).site i) ((play x).dir i)) := by
  refine ⟨h.initial,fun i y b => h.gate i y b ∧ F i y b,?_⟩
  conv_lhs => rw [h.correct]
  ext
  simp only [mem_filter,memAllowed]
  grind

def Local.stop (h : Local d S) (le : a ≤ d) (z : Site) :
    Local d (S.filter fun x => (play x).site a = z) := by
  refine ⟨fun y => h.initial y ∧ (a = 0 → y = z),
    fun i y b => h.gate i y b ∧ (a = i+1 → edge y b = z),?_⟩
  conv_lhs => rw [h.correct]
  ext x
  simp only [mem_filter,memAllowed]
  constructor
  · rintro ⟨⟨m,v⟩,hit⟩
    refine ⟨⟨m,?_⟩,fun i hi => ⟨v i hi,?_⟩⟩
    · rintro rfl;exact hit
    rintro rfl
    rw [Path.follows] at hit
    exact hit
  rintro ⟨⟨m,e⟩,v⟩
  refine ⟨⟨m,fun i hi => (v i hi).1⟩,?_⟩
  cases a with
  | zero => exact e rfl
  | succ a => rw [Path.follows];exact (v a (by omega)).2 rfl

def fixedLocal (le : a ≤ d) (f : ℕ → Bool) :
    Local d (fixed f a) := by
  refine ⟨fun y => y = siteAt 0,fun i _ b => i < a → b = f i,?_⟩
  ext x
  simp only [fixedMem,memAllowed,play,Coins.through]
  grind

#print axioms Local.stop
#print axioms fixedLocal


def uncouple (u : Site) (i : ℕ) (z : Site) :=
  siteAt ((z.val:ℤ) + size i * u.val)

theorem rawMotion (k : Fin 3) (u : Fin 64) (x : Seed) (i : ℕ) :
    motion x.2 (originOf k u x) i = uncouple (root k u) i ((play x).site i) := by
  have e : originOf k u x = OwnerCode.raw (root k u) x := by
    unfold originOf OwnerCode.raw
    rw [add_comm]
  rw [e,←motionNormal (root k u)]
  apply Fin.ext
  simp only [uncouple,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal,
    Nat.sub_zero,siteAt,Coins.through]
  omega

def testView (k : Fin 3) (u : Fin 64) (t : Directions) (V : Trace a) : Gate :=
  fun i y b => ∀ h : i < a,
    watch (uncouple (root k u) i y) b (Sibling (Coins.through t (root k u)) i) = V ⟨i,h⟩

def Local.trace (h : Local d S) (le : a ≤ d) (k : Fin 3) (u : Fin 64) (t : Directions)
    (V : Trace a) : Local d (@Finset.filter _ (fun x => recordView k u t x a = V) (fun _ => Classical.propDecidable _) S) := by
  let p := h.filter (testView k u t V)
  refine ⟨p.initial,p.gate,Eq.trans ?_ p.correct⟩
  let _ : DecidableEq (Trace a) := fun _ _ => Classical.propDecidable _
  apply filter_congr
  intro x _
  constructor
  · intro e i _ l
    have q := congrFun e ⟨i,l⟩
    simp only [recordView,look,rawMotion] at q
    exact q
  intro e
  funext i
  simp only [recordView,look,rawMotion]
  exact e i.val (by omega) i.isLt

#print axioms Local.trace


def localHit (ha : a ≤ 44) (le : a ≤ 36) (k : Fin 3) (u : Fin 64)
    (y : Location) (t : Directions) :
    Local 36 ((rootHit ha k u y).support t) :=
  (lanesLocal k (root k u) 36).stop le (y.pos t)

def localCut (J : Journey a) (ha : a ≤ 44) (hd : d ≤ 44) (le : d ≤ 36)
    (lit : Bool) (t : Directions) (h : Local 36 (J.support t)) :
    Local 36 ((J.atCut ha hd lit).support t) := by
  cases lit
  · exact h
  exact h.stop le ((goal 0 t).site d)

def localBasic (hd : d ≤ 44) (le : d ≤ 36) (k : Fin 3) (u : Fin 64)
    (lit : Bool) (t : Directions) : Local 36 ((basic hd k u lit).support t) := by
  cases lit
  · exact lanesLocal k (root k u) 36
  exact (lanesLocal k (root k u) 36).stop le ((goal 0 t).site d)

def localEndpoint (hj : j.val ≤ 27) (s : Fin 3) (k : Fin 3) (u : Fin 64)
    (t : Directions) : Local 36 ((endpoint hj s k u).support t) := by
  let v := Ordinary2754.Triple.near s
  have h : j.val+1+v+1 ≤ 36 := by unfold v Ordinary2754.Triple.near;split <;> omega
  exact (localHit (by omega : j.val+1+v ≤ 44) (by omega) k u
    (markLocation k u j.isLt v (size v)) t).stop h ((outward k u j.isLt v).pos t)

#print axioms localEndpoint


def localReserve (hj : j.val ≤ 27) (k : Fin 3) (u : Fin 64) (p : Atom n)
    (i : Fin n) (lit : Bool) (t : Directions) :
    Local 36 ((reserveGuide j hj k u p i lit).support t) := by
  have le : alignedStart j ≤ 36 := (alignedBounds hj).2.1.trans (by decide)
  obtain ⟨e,_|⟨l,v,x⟩⟩ := p
  · exact localBasic _ le k u lit t
  simp only [reserveGuide]
  split
  · exact localHit (by omega : j.val+e.val+1+v.val ≤ 44) (by omega) k u
      (markLocation k u (by omega : j.val+e.val < 44) v.val x.val) t
  exact localBasic _ le k u lit t

def localAssign (hj : j.val ≤ 27) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (lit : Fin (n+1) → Bool)
    (i : Fin (n+1)) (t : Directions) :
    Local 36 ((assign j s hj g k u p lit i).support t) := by
  have le : alignedStart j ≤ 36 := (alignedBounds hj).2.1.trans (by decide)
  cases i using Fin.cases with
  | zero =>
    simp only [assign,Fin.cases_zero]
    apply localCut _ _ _ le
    have f : (cut j s hj).val ≤ 36 := by
      simp only [cut,Ordinary2754.Triple.near]
      split <;> omega
    exact fixedLocal f (force k u j t)
  | succ i =>
    simp only [assign,Fin.cases_succ]
    split
    · have f : j.val+1+Ordinary2754.Triple.far s ≤ 36 := by
        unfold Ordinary2754.Triple.far;split <;> omega
      exact localHit (farTime hj s) f k u
        (markLocation k u j.isLt (Ordinary2754.Triple.far s) 0) t
    split
    · exact localHit (by omega : j.val+1+1 ≤ 44) (by omega) k u
        (markLocation k u j.isLt 1 1) t
    split
    · exact localCut _ _ _ le _ t (localEndpoint hj s k u t)
    exact localReserve hj k u p i _ t

#print axioms localAssign


def profileLocal (hj : j.val ≤ 27) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (v : Profile n j) (p : Atom n) (t : Directions) (i : Fin (n+1)) :
    Local 36 ((v.pool s hj g k p).seeds t i) :=
  (localAssign hj s g k v.owner p v.lit i t).trace
    ((alignedBounds hj).2.1.trans (by decide : 28 ≤ 36)) k v.owner t (v.traces i)

theorem Local.count (L : Local d S) (hd : d ≤ 46) :
    S.card = (∑ y,table L.initial L.gate d y) * 2^(46-d) := by
  conv_lhs => rw [L.correct]
  exact cardinal _ _ hd

theorem Local.test (L : Local d S) (ha : a ≤ 36) (le : a < d) (hd : d ≤ 46) (N : ℕ) :
    peak a S ≤ N ↔
      ∑ y, table L.initial (exceeds L.initial L.gate a N) d y = 0 := by
  conv_lhs => rw [L.correct]
  exact threshold ha le hd N

#print axioms Local.count
#print axioms Local.test

theorem profileCounts (hj : j.val ≤ 27) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (v : Profile n j) (p : Atom n) (t : Directions) (i : Fin (n+1)) :
    let S := (v.pool s hj g k p).seeds t i
    ∃ I G, S = allowed I G 36 ∧
      S.card = (∑ y,table I G 36 y) * 2^10 ∧
      ∀ N, peak (alignedStart j) S ≤ N ↔
        ∑ y, table I (exceeds I G (alignedStart j) N) 36 y = 0 := by
  dsimp only
  obtain ⟨I,G,m⟩ := profileLocal hj s g k v p t i
  have h := (alignedBounds hj).2.1
  refine ⟨I,G,m,?_,?_⟩ <;> rw [m]
  · exact cardinal I G (by decide)
  exact threshold (by omega) (by omega) (by decide)

#print axioms profileCounts

end Counts
end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
