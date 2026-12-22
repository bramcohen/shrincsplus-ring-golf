import Uniform2754ChainThreeWords
import Uniform2754CompleteQuotientOff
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

/-- Seed support and the first account for one label. -/
structure Guide (d : ℕ) where
  support : Directions → Finset Seed
  hot : Bool
  account : Directions → Coins.Account
  rate : Directions → ℚ
  stable : ∀ t, Coins.stable (support t)
  invariant : ∀ t b, support (swapEnds t b) = support t
  ready : ∀ t, Account.ready (goal 0 t) d (support t) (account t)
  state : ∀ t, (account t).hot = hot
  nonnegative : ∀ t, 0 ≤ rate t
  bound : ∀ t, account t = .ordinary .fresh → Density.bounded d (support t) (rate t)

variable {d : ℕ}

def cold (S : Finset Seed) (r : ℚ) (st : Coins.stable S)
    (hn : 0 ≤ r) (bd : Density.bounded d S r) : Guide d where
  support _ := S
  hot := false
  account _ := .ordinary .fresh
  rate _ := r
  stable _ := st
  invariant _ _ := rfl
  ready _ := by intro U h;trivial
  state _ := rfl
  nonnegative _ := hn
  bound _ _ := bd

def fullRoot (k : Fin 3) (u : Fin 64) (hd : d ≤ 46) : Guide d :=
  cold (OwnerCode.lanes k (root k u)) (laneRate k d) (lanesStable k (root k u))
    (by unfold laneRate; positivity) (lanesBound hd k (root k u))

def otherRoot (k : Fin 3) (u : Fin 64) (hd : d ≤ 46) : Guide d :=
  cold (off k (root k u)) ((offCap k d : ℚ) / 2^d) (offStable k (root k u))
    (by positivity) (offBound (u:=root k u) (Nat.mod_lt _ (Event.limits k).1) hd)

def guided (k : Fin 3) (u : Fin 64) (m : ℕ → Demand n) (L : Fin n → Guide d) : Pool n where
  seeds t i := (L i).support t
  hot i := (L i).hot
  codes := codes k {u} (drawSet (choices d m))
  initial t i := (L i).account t
  density t i := (L i).rate t

theorem guidedValid (k : Fin 3) (u : Fin 64) (m : ℕ → Demand n) (L : Fin n → Guide d) :
    (guided k u m L).valid d := by
  refine ⟨⟨fun _ t i => (L i).stable t,?_,fun _ t i => (L i).ready t,
    fun _ t i => (L i).state t⟩,fun t => ⟨fun i => (L i).nonnegative t,
      fun i => (L i).bound t⟩⟩
  intro _ b t
  exact funext fun i => (L i).invariant t (fstBits b.1)

#print axioms guidedValid

/-- Restrict the starting support to a central arrival. -/
def arrived (S : Finset Seed) (d : ℕ) (t : Directions) :=
  S.filter fun x => (play x).site d = (goal 0 t).site d

theorem goalSwap (t : Directions) (b : Coins.Pair) (hd : d ≤ 44) :
    (goal 0 (swapEnds t b)).site d = (goal 0 t).site d := by
  unfold goal
  rw [swapBack _ _ _ (by decide)]
  exact swapSite _ _ _ hd

theorem centerSlice (S : Finset Seed) (r : ℚ) (t : Directions)
    (bd : Density.bounded d S r) :
    Density.bounded d (arrived S d t) r := by
  intro z
  apply le_trans _ (bd z)
  apply Nat.cast_le.mpr
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))

def following (hd : d ≤ 44) (S : Finset Seed) (r : ℚ) (st : Coins.stable S)
    (hn : 0 ≤ r) (bd : Density.bounded d S r) : Guide d where
  support := arrived S d
  hot := true
  account _ := .ordinary (.center (r * 2^46))
  rate _ := 0
  stable := by
    intro t x hx b
    simp only [arrived,mem_filter] at hx ⊢
    exact ⟨st x hx.1 b,(swapSite x.2 b x.1 hd).trans hx.2⟩
  invariant := by
    intro t b
    simp only [arrived,goalSwap t b hd]
  ready := by
    intro t
    apply centerReady hd hn (centerSlice S r t bd)
    intro x hx
    exact (mem_filter.mp hx).2
  state _ := rfl
  nonnegative _ := le_rfl
  bound := by intro t h;cases h

#print axioms following

theorem livePhysical (k : Fin 3) (b : Bucket n) (r : Ticket) (hd : d ≤ 46) (i : Fin n) :
    Account.live (play (physicalSeeds k b r i)) (goal 0 (turnTape r)) d =
      decide ((Event.path k (b i)).site d = (Event.path k r).site d) := by
  have e : backward (turnTape r) 0 (siteAt 0) = offset k r.1.1 r.1.1 := by
    have z : backward (turnTape r) 0 (siteAt 0) = siteAt 0 := Coins.right (turnTape r) 0 (siteAt 0)
    rw [z,OwnerCode.offset,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal]
    simp [Geometry.size]
  apply Bool.eq_iff_iff.mpr
  rw [Account.live,Reentry.sameCenter,Nat.add_zero,decide_eq_true_eq,goal,e]
  change (Coins.through (turnTape (b i)) (offset k r.1.1 (b i).1.1)).site d = _ ↔ _
  rw [trackOwner k r (b i) d hd,trackOwner k r r d hd,normalEq]

theorem Holds.guided {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n}
    {r : Ticket} {b : Bucket (n+1)} {p : Atom n} (h : Holds j s hj g k r b p)
    (L : Fin (n+1) → Guide (alignedStart j))
    (hot : ∀ i,(L i).hot = decide ((Event.path k (b i)).site (alignedStart j) =
      (Event.path k r).site (alignedStart j)))
    (mem : ∀ i, physicalSeeds k b r i ∈ (L i).support (turnTape r)) :
    (Project.guided k r.1.1 (request j s g k (fun i => b i.succ) r (b 0) p.1.val) L).contains
      k (alignedStart j) b r := by
  have hi := (alignedBounds hj).2.1
  refine ⟨h.record,funext fun i => ?_,mem⟩
  exact (hot i).trans (livePhysical k b r (by omega) i).symm

#print axioms Holds.guided

/-- Untouched and central labels can use the same initial root support.
Filtering central arrivals is safe because the relative site is fixed. -/
def basic (hd : d ≤ 44) (k : Fin 3) (u : Fin 64) (h : Bool) : Guide d :=
  if h then following hd (OwnerCode.lanes k (root k u)) (laneRate k d) (lanesStable k (root k u))
      (by unfold laneRate; positivity) (lanesBound (by omega) k (root k u))
  else fullRoot k u (by omega)

theorem basicHot (hd : d ≤ 44) (k : Fin 3) (u : Fin 64) (h : Bool) :
    (basic hd k u h).hot = h := by cases h <;> rfl

theorem basicMem (hd : d ≤ 44) (k : Fin 3) (r : Ticket) (b : Bucket n) (i : Fin n) :
    physicalSeeds k b r i ∈
      (basic hd k r.1.1 (Account.live (play (physicalSeeds k b r i))
        (goal 0 (turnTape r)) d)).support (turnTape r) := by
  have m : physicalSeeds k b r i ∈ OwnerCode.lanes k (root k r.1.1) :=
    laneMem k r.1.1 (b i).1.1 (turnTape (b i))
  unfold basic
  split
  next h =>
    rw [Account.live,Reentry.sameCenter,Nat.add_zero] at h
    exact mem_filter.mpr ⟨m,h⟩
  exact m

#print axioms basicMem

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
