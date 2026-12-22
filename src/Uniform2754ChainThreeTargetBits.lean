import Uniform2754ChainThreeOpening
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

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix (Role)
open Coins.Account Coins.Account.CarrierPaid Coins.Account.CarrierAlign
open Coins.Account.CarrierEvent Coins.Account.CarrierEncode
namespace Project

open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept


namespace Opening
open Coins.Account


variable {d a : ℕ} {t v : Directions}

def samePrefix (d : ℕ) (t v : Directions) := ∀ i < d, bitAt t i = bitAt v i

def append (p : Fin d → Bool) (q : Fin (46-d) → Bool) : Directions :=
  fun i => if h : 45-i.val < d then p ⟨45-i.val,h⟩ else q ⟨i.val,by omega⟩

theorem first (hd : d ≤ 46) (p : Fin d → Bool) (q : Fin (46-d) → Bool) (i : Fin d) :
    bitAt (append p q) i.val = p i := by
  simp only [bitAt,append,show 45-(45-i.val)=i.val by omega,dif_pos i.isLt]

def splitTape (hd : d ≤ 46) : Directions ≃ (Fin d → Bool) × (Fin (46-d) → Bool) where
  toFun t := (fun i => bitAt t i.val,fun i => t ⟨i.val,by omega⟩)
  invFun z := append z.1 z.2
  left_inv t := by
    funext i
    simp only [append,bitAt,show 45-(45-i.val)=i.val by omega]
    split <;> rfl
  right_inv z := by
    refine Prod.ext (funext (first hd z.1 z.2)) (funext fun i => ?_)
    change append z.1 z.2 ⟨i.val,by omega⟩ = z.2 i
    simp only [append,dif_neg (by omega : ¬45-i.val < d)]

theorem prefixAvg (hd : d ≤ 46) (f : Directions → ℚ) (ok : ∀ t v, samePrefix d t v → f t = f v) :
    avg f = avg (fun p : Fin d → Bool => f (append p (fun _ => false))) := by
  rw [avgCongr (splitTape hd),avgProd]
  apply congrArg
  funext p
  have e (q : Fin (46-d) → Bool) :
      f ((splitTape hd).symm (p,q)) = f (append p (fun _ => false)) := by
    apply ok
    intro i hi
    exact (first hd p q ⟨i,hi⟩).trans (first hd p _ ⟨i,hi⟩).symm
  simp only [e]
  simp [avg]

#print axioms prefixAvg


theorem samePrefix.motionEq (h : samePrefix d t v) (z : Site) (le : a ≤ d) :
    motion t z a = motion v z a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [motion,motion,ih (by omega),h a le]

theorem samePrefix.goalEq (h : samePrefix d t v) :
    (goal 0 t).site d = (goal 0 v).site d := by
  have e (w : Directions) : Coins.backward w 0 (siteAt 0) = siteAt 0 := Coins.right w 0 _
  simp only [goal,e,Coins.through,h.motionEq _ le_rfl]

theorem samePrefix.frameEq (h : samePrefix d t v) (k : Fin 3) (u : Fin 64) (ha : a < d) :
    frameAt k u a t = frameAt k u a v := by
  simp only [frameAt,Sibling,Coins.through,h.motionEq _ ha.le,h _ ha]

theorem samePrefix.recordEq (h : samePrefix d t v) (k : Fin 3) (u : Fin 64) (x : Seed) :
    recordView k u t x d = recordView k u v x d := by
  funext i
  simp only [recordView,look,Sibling,Coins.through,h.motionEq _ i.isLt.le,h _ i.isLt]

def consistent (G : Guide d) (t v : Directions) :=
  G.support t = G.support v ∧ G.account t = G.account v

theorem samePrefix.atCut (h : samePrefix d t v) (J : Journey a) (hd : d ≤ 44) (ha : a ≤ 44)
    (lit : Bool) (m : J.support t = J.support v) :
    consistent (J.atCut ha hd lit) t v := by
  cases lit
  · exact ⟨m,rfl⟩
  refine ⟨?_,rfl⟩
  ext x
  simp only [Journey.atCut,if_true,Journey.centered,Journey.touch,memMeet,m,targetAt,h.goalEq]

theorem samePrefix.hit (h : samePrefix d t v) (k : Fin 3) (u : Fin 64) (ha : a < 44)
    (l : a < d) (i : ℕ) (z : ℤ) (hi : a+1+i ≤ 44) :
    (rootHit hi k u (markLocation k u ha i z)).support t =
      (rootHit hi k u (markLocation k u ha i z)).support v := by
  simp only [rootHit,Project.launch,meetAt,markLocation,h.frameEq k u l]


theorem samePrefix.base (h : samePrefix d t v) (hd : d ≤ 44) (k : Fin 3) (u : Fin 64)
    (lit : Bool) : consistent (basic hd k u lit) t v := by
  cases lit
  · exact ⟨rfl,rfl⟩
  refine ⟨?_,rfl⟩
  ext x
  simp only [basic,if_true,following,arrived,mem_filter,h.goalEq]

theorem samePrefix.reserve (h : samePrefix (alignedStart j) t v)
    (hj : j.val ≤ 27) (k : Fin 3) (u : Fin 64) (p : Atom n) (i : Fin n) (lit : Bool) :
    consistent (reserveGuide j hj k u p i lit) t v := by
  obtain ⟨e,_|⟨l,r,x⟩⟩ := p
  · exact h.base (safeCut hj) k u lit
  simp only [reserveGuide]
  split
  next a =>
    have m := a.2.2
    exact ⟨h.hit k u (by omega : j.val+e.val < 44) (by unfold alignedStart;omega)
      r.val x.val (by omega),rfl⟩
  exact h.base (safeCut hj) k u lit

theorem samePrefix.assigned (h : samePrefix (alignedStart j) t v) (hj : j.val ≤ 27)
    (s : Fin 3) (g : Fin 3 ↪ Fin n) (k : Fin 3) (u : Fin 64) (p : Atom n)
    (lit : Fin (n+1) → Bool) (i : Fin (n+1)) :
    consistent (assign j s hj g k u p lit i) t v := by
  have lo := (alignedBounds hj).1
  cases i using Fin.cases with
  | zero =>
    simp only [assign,Fin.cases_zero]
    apply h.atCut
    have e : force k u j t = force k u j v := by
      funext l
      unfold force
      split
      · exact h l (by omega)
      rw [h.frameEq k u lo]
    simp only [imposed,e]
  | succ i =>
    simp only [assign,Fin.cases_succ]
    split
    · exact ⟨h.hit k u j.isLt lo (Ordinary2754.Triple.far s) 0 (farTime hj s),rfl⟩
    split
    · exact ⟨h.hit k u j.isLt lo 1 1 (by omega),rfl⟩
    split
    · apply h.atCut
      ext x
      simp only [endpoint,Journey.visit,memMeet,rootHit,Project.launch,outward,
        markLocation,h.frameEq k u lo]
    exact h.reserve hj k u p i _

#print axioms samePrefix.assigned


variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {p : Atom n}

theorem samePrefix.profileEq (h : samePrefix (alignedStart j) t v)
    (z : Profile n j) (hj : j.val ≤ 27) (s : Fin 3) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (p : Atom n) :
    let P := z.pool s hj g k p
    P.seeds t = P.seeds v ∧ P.initial t = P.initial v := by
  let A := assign j s hj g k z.owner p z.lit
  have a (i) : consistent (A i) t v := h.assigned hj s g k z.owner p z.lit i
  refine ⟨?_,funext fun i => (a i).2⟩
  funext i
  ext x
  change x ∈ ((A i).restrict (safeCut hj) k z.owner (fun y => y = z.traces i)).support t ↔
    x ∈ ((A i).restrict (safeCut hj) k z.owner (fun y => y = z.traces i)).support v
  simp only [Guide.restrict,mem_filter,(a i).1,h.recordEq]

theorem tightenedValue (P : Pool n) (d : ℕ) (L : ℕ → Rolling.Step)
    (e : P.seeds t = P.seeds v ∧ P.initial t = P.initial v) :
    rowValue (P.tighten d) d L t = rowValue (P.tighten d) d L v := by
  simp only [rowValue,Pool.tighten,e.1,e.2]

def prefixValue (z : Profile n j) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (W : Price) (r : Fin (alignedStart j) → Bool) :=
  rowValue ((z.pool s hj g k p).tighten (alignedStart j)) (alignedStart j)
    (fun b => (binTable (n+1) (W b)).step b) (append r (fun _ => false))

theorem profilePrice (z : Profile n j) (W : Price) :
    ((z.pool s hj g k p).tighten (alignedStart j)).idlePrice k (alignedStart j) W =
      Load.unitCap k * (avg (prefixValue z s hj g k p W) *
        Fintype.card Directions * (z.pool s hj g k p).codes.card / Fintype.card Ticket) /
        Fintype.card (Bucket (n+1)) := by
  rw [poolPrice,prefixAvg ((safeCut hj).trans (by decide : 44 ≤ 46)) _
    (fun t v h => tightenedValue _ _ _ (h.profileEq z hj s g k p))]
  rfl

#print axioms profilePrice
end Opening
end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
