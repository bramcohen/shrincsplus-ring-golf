import Uniform2754ChainOrderedProofOutward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {d t : ℕ} {H : Ticket → Prop}

def graft (d : ℕ) (y z : Ticket) :=
  Wide.replace y (d+1) (read (Event.path 0 z) (d+1) (46-(d+1)))

theorem graftDir (y z : Ticket) (d : ℕ) (l : t < 46) :
    Event.turn (graft d y z) t = if d < t then Event.turn z t else Event.turn y t := by
  split
  next h =>
    have e := Wide.extract 0 y (d+1) (read (Event.path 0 z) (d+1) (46-(d+1))) (by omega)
    have q := congrFun e ⟨t-(d+1),by omega⟩
    simp only [read,Nat.add_sub_of_le (show d+1≤t by omega)] at q
    exact q
  exact Wide.before _ _ _ (by omega) l

theorem ungraft (d : ℕ) (y z : Ticket) :
    graft d (graft d y z) (graft d z y) = y := by
  apply Wide.draw.injective
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (graft d (graft d y z) (graft d z y)).1.1 = y.1.1
    unfold graft
    rw [Wide.owner,Wide.owner]
  · funext i
    change Event.turn (graft d (graft d y z) (graft d z y)) i.val = Event.turn y i.val
    simp only [graftDir _ _ _ i.isLt]
    split <;> rfl
  change (graft d (graft d y z) (graft d z y)).2 = y.2
  unfold graft
  rw [Wide.ranks,Wide.ranks]

def twins (d : ℕ) (out : Bool) (z : Ticket × Ticket) :=
  if Event.turn z.1 d=out then (graft d z.1 z.2,graft d z.2 z.1) else z

theorem twinsSelf (out : Bool) (l : d < 46) (z : Ticket × Ticket) :
    twins d out (twins d out z) = z := by
  by_cases eq : Event.turn z.1 d=out
  · simp only [twins,if_pos eq,graftDir _ _ _ l,lt_self_iff_false,if_false,ungraft]
  simp [twins,eq]

theorem twinsMem (out : Bool) (stable : Exposed k d H) (z : Ticket × Ticket)
    (m : z ∈ batchOf H ×ˢ batchOf H) : twins d out z ∈ batchOf H ×ˢ batchOf H := by
  simp only [mem_product,takeTicket] at m ⊢
  unfold twins
  split
  · exact ⟨stable _ (by omega : d≤d+1) _ _ _ m.1,stable _ (by omega : d≤d+1) _ _ _ m.2⟩
  exact m

theorem swapCalendar (out : Bool) (stable : Exposed k d H) (l : d < 46)
    (F : Ticket × Ticket → ℚ) :
    (∑ z ∈ batchOf H ×ˢ batchOf H, F (twins d out z)) =
      ∑ z ∈ batchOf H ×ˢ batchOf H, F z := by
  exact sum_bij' (fun z _ => twins d out z) (fun z _ => twins d out z)
    (twinsMem out stable) (twinsMem out stable)
    (fun z _ => twinsSelf out l z) (fun z _ => twinsSelf out l z) (fun _ _ => rfl)
#print axioms swapCalendar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {p : Fin 44} {g t : ℕ}

theorem graftLate (x y z : Ticket) (k : Fin 3) (p : Fin 44) (g : ℕ) (up : t ≤ 46) :
    (mask k x p g (graft (p.val+1+g) z y)).site t = (mask k x p g y).site t := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    apply congrArg
    by_cases h : p.val+1+g < i
    · rw [lateTurn h,lateTurn h]
      exact (graftDir _ _ _ (show i<46 by omega)).trans (if_pos h)
    simp only [mask,walk,travel]
    split_ifs <;> first | rfl | omega

def branch (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (z : Ticket × Ticket) :=
  let out := (firstFrame k x p.val).turnBit false
  let w := twins (p.val+1+g) out z
  if Event.turn z.1 (p.val+1+g) = out then mask k x p g w.2 else carry k x p g w.1

theorem linked (z : Ticket × Ticket)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (after : p.val+1+g < t) (up : t ≤ 46) :
    (branch k x p g z).site t = (Event.path k z.1).site t := by
  let f := firstFrame k x p.val
  by_cases e : Event.turn z.1 (p.val+1+g) = f.turnBit false
  · simp only [branch,twins,if_pos e,if_pos (show Event.turn z.1 (p.val+1+g) =
      (firstFrame k x p.val).turnBit false from e)]
    rw [graftLate _ _ _ _ _ _ up]
    exact exchange _ true start e after
  have e' : Event.turn z.1 (p.val+1+g) = f.turnBit true := by
    cases h : f.reverse <;> cases u : Event.turn z.1 (p.val+1+g) <;>
      simp [h,FrameOf.turnBit,u] at e ⊢
  have ne : Event.turn z.1 (p.val+1+g) ≠ (firstFrame k x p.val).turnBit false := e
  simp only [branch,twins,if_neg ne,carry]
  have b : (!(f.turnBit (Event.turn z.1 (p.val+1+g))))=false := by rw [e',unturn];rfl
  unfold f at b
  rw [b]
  exact exchange _ false start e' after

theorem linkedBit (z : Ticket × Ticket) (after : p.val+1+g < t) (up : t < 46) :
    (branch k x p g z).dir t = Event.turn z.1 t := by
  by_cases e : Event.turn z.1 (p.val+1+g) = (firstFrame k x p.val).turnBit false
  · simp only [branch,twins,if_pos e]
    rw [lateTurn after]
    exact (graftDir _ _ _ up).trans (if_pos after)
  simp only [branch,twins,if_neg e]
  rw [carryDir _ _ _ _ _ after.le,if_neg (by omega)]
#print axioms linked
#print axioms linkedBit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {p : Fin 44} {g i : ℕ}
def nextSite (a : Contacts.Path) (d : ℕ) := move (a.site d) (!(a.dir d))

def inside (f : FrameOf) (i : ℕ) (s : Site) :=
  ∃ y : ℕ, 2^i ≤ y ∧ y < 2^(i+1) ∧ f.atSite i s y

theorem insideMore {f : FrameOf} {s : Site} (h : inside f i s) (a : Bool) :
    inside f (i+1) (move s a) := by
  obtain ⟨y,l,u,v⟩ := h
  have w := f.stepSite v (f.turnBit a)
  rw [unturn] at w
  have d : (f.turnBit a).toNat ≤ 1 := by cases f.turnBit a <;>decide
  refine ⟨2*y+(f.turnBit a).toNat,?_,?_,by push_cast;exact w⟩
  · rw [pow_succ];omega
  rw [pow_succ _ (i+1)];omega

theorem flipTurn (f : FrameOf) (b : Bool) : (!(f.turnBit b))=f.turnBit (!b) := by
  cases h : f.reverse <;> simp [FrameOf.turnBit,h]

theorem commonSend (z : Ticket × Ticket) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (hit : inside (firstFrame k x p.val) (g+1) (nextSite (Event.path k z.1) (p.val+1+g))) :
    Event.turn z.1 (p.val+1+g) = (firstFrame k x p.val).turnBit false ∧
    nextSite (Event.path k z.1) (p.val+1+g) =
      nextSite (carry k x p g z.1) (p.val+1+g) := by
  let f := firstFrame k x p.val
  let t := p.val+1+g
  have forced : Event.turn z.1 t=f.turnBit false := by
    by_contra ne
    have he : (Event.path k z.1).dir t=f.turnBit true := by
      change Event.turn z.1 t=_
      cases h : f.reverse <;> cases r : Event.turn z.1 t <;>simp [FrameOf.turnBit,h,r] at ne ⊢
    obtain ⟨y,lo,hi,s⟩ := hit
    change f.atSite (g+1) (move ((Event.path k z.1).site t) (!((Event.path k z.1).dir t))) y at s
    rw [he,flipTurn] at s
    have a := (f.stepSite start false).symm.trans s
    have small := Nat.pow_le_pow_right (show 0<2 by decide) u
    change 2^g ≤ 256 at small
    rw [pow_succ] at lo
    rw [pow_succ,pow_succ] at hi
    change (2*(1024+(2:ℤ)^g)+0)%2049=(y:ℤ)%2049 at a
    have cs : (2:ℤ)^g=↑(2^g:ℕ) := by push_cast;rfl
    rw [cs] at a
    omega
  refine ⟨forced,?_⟩
  have b := walking (j:=p.val) (k:=k) (x:=x) (Event.path k z.1) false
    (!(f.turnBit (Event.turn z.1 t))) (le_refl g)
  change f.atSite g ((carry k x p g z.1).site t) _ at b
  have e : (carry k x p g z.1).dir t=f.turnBit true := by
    rw [carryDir _ _ _ _ _ (le_refl t),if_pos rfl,forced,flipTurn];rfl
  unfold nextSite
  change move ((Event.path k z.1).site t) (!(Event.turn z.1 t)) =
    move ((carry k x p g z.1).site t) (!((carry k x p g z.1).dir t))
  rw [forced,e,flipTurn,flipTurn]
  have q := f.stepSite b false
  have a := f.stepSite start true
  refine samePoint a ?_
  unfold FrameOf.atSite Geometry.same at q ⊢
  refine Eq.trans q ?_
  simp;omega
#print axioms commonSend
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
