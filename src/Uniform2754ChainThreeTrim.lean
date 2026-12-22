import Uniform2754ChainThreeWordCount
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




def hits (d : ℕ) (t : Directions) (x : Seed) :=
  decide ((play x).site d = (goal 0 t).site d)

theorem hitsEq (d : ℕ) (t : Directions) (x : Seed) :
    hits d t x = Account.live (play x) (goal 0 t) d := by
  apply Bool.eq_iff_iff.mpr
  rw [hits,decide_eq_true_eq,Account.live,Reentry.sameCenter,Nat.add_zero]

def Pool.trim (P : Pool n) (d : ℕ) : Pool n :=
  { P with seeds := fun t i => (P.seeds t i).filter fun x => hits d t x = P.hot i }

theorem Pool.trimContains (P : Pool n) (k : Fin 3) (d : ℕ) (b : Bucket n) (r : Ticket) :
    (P.trim d).contains k d b r ↔ P.contains k d b r := by
  constructor
  · exact fun h => ⟨h.1,h.2.1,fun i => (mem_filter.mp (h.2.2 i)).1⟩
  intro h
  exact ⟨h.1,h.2.1,fun i => mem_filter.mpr
    ⟨h.2.2 i,(hitsEq ..).trans (congrFun h.2.1.symm i)⟩⟩

theorem Pool.trimValid (P : Pool n) (hd : d ≤ 44) (h : P.valid d) :
    (P.trim d).valid d := by
  refine ⟨⟨?_,?_,?_,h.1.4⟩,?_⟩
  · intro u t i x hx b
    obtain ⟨m,e⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨h.1.1 u t i x m b,?_⟩
    unfold hits at e ⊢
    have same : (play (rotate x b)).site d = (play x).site d := swapSite x.2 b x.1 hd
    rw [same]
    exact e
  · intro u b t
    funext i
    simp only [trim,h.1.2 u b t]
    apply filter_congr
    intro x _
    simp only [hits,Coins.shift,goalSwap _ _ hd]
  · intro u t i U sub
    exact h.1.3 u t i U (sub.trans (filter_subset ..))
  intro t
  refine ⟨(h.2 t).nn,?_⟩
  intro i e z
  exact le_trans (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ (filter_subset _ _)))) ((h.2 t).2 i e z)

#print axioms Pool.trimContains
#print axioms Pool.trimValid


def Counts.Local.trim {S : Finset Seed} (L : Counts.Local 36 S)
    (hd : d < 36) (t : Directions) (b : Bool) :
    Counts.Local 36 (S.filter (fun x => hits d t x = b)) := by
  let F : Counts.Gate := fun i y _ => i = d → decide (y = (goal 0 t).site d) = b
  refine ⟨L.initial,(L.filter F).gate,Eq.trans ?_ (L.filter F).correct⟩
  ext x
  simp only [mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h i _ e
    subst i
    exact h
  exact fun h => h d hd rfl

def trimLocal (hj : j.val ≤ 27) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (v : Profile n j) (p : Atom n) (t : Directions) (i : Fin (n+1)) :
    let P := v.pool s hj g k p
    Counts.Local 36 ((P.trim (alignedStart j)).seeds t i) := by
  let L := Counts.profileLocal hj s g k v p t i
  have h := (alignedBounds hj).2.1
  exact L.trim (by omega : alignedStart j < 36) t _

variable {i : Fin 25} {hj : j.val ≤ 27}

def Book.trim (B : Book i j k hj s) : Book i j k hj s :=
  { B with
    p := fun a l => (B.p a l).trim (alignedStart j)
    cover := by
      intro b r e a f g h
      simpa only [Pool.trimContains] using B.cover b r e a f g h
    valid := fun a l => (B.p a l).trimValid (safeCut hj) (B.valid a l) }

theorem Book.trimPaid (B : Book i j k hj s) :
    projectedPrice i j k hj s ≤ B.trim.tighten.price := B.trim.tightPaid

#print axioms trimLocal
#print axioms Book.trimPaid


namespace Opening

theorem trimEq {t v : Directions} {P : Pool n} (h : samePrefix d t v)
    (e : P.seeds t = P.seeds v ∧ P.initial t = P.initial v) :
    (P.trim d).seeds t = (P.trim d).seeds v ∧ (P.trim d).initial t = (P.trim d).initial v := by
  refine ⟨?_,e.2⟩
  funext i
  simp only [Pool.trim,e.1]
  apply filter_congr
  intro x _
  simp only [hits,h.goalEq]

def costAt (z : Profile n j) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (W : Price) (r : Fin (alignedStart j) → Bool) :=
  rowValue (((z.pool s hj g k p).trim (alignedStart j)).tighten (alignedStart j)) (alignedStart j)
    (fun b => (CarrierSupply.binTable (n+1) (W b)).step b) (append r (fun _ => false))

theorem costEq (z : Profile n j) (g : Fin 3 ↪ Fin n) (p : Atom n) (W : Price) :
    (((z.pool s hj g k p).trim (alignedStart j)).tighten (alignedStart j)).idlePrice
      k (alignedStart j) W = Load.unitCap k * (avg (costAt z s hj g k p W) *
        Fintype.card Directions * (z.pool s hj g k p).codes.card / Fintype.card Ticket) /
        Fintype.card (Bucket (n+1)) := by
  rw [poolPrice,prefixAvg ((safeCut hj).trans (by decide : 44 ≤ 46)) _
    (fun t v h => tightenedValue _ _ _ (trimEq h (h.profileEq z hj s g k p)))]
  rfl

#print axioms costEq

end Opening
end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
