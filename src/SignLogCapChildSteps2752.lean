import SignLogCapRootPoint2752

/-! See docs/reduction/SignLogCapChildSteps2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree query)
open Signer.Scan.Stores.OwnerOffer.Callback (status)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.OfferWire (ownerModel owner_heap answer)
open LogCap.OwnerPass (Context Selection pad slots Handle Prepared)
open Uniform2752.GiveUp.LogRows.Orders (Root RootModel width stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Alias29.Shortage (Ans)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def selectedAt (h : Hash) (p : Place) (a : BitVec 256) (sa : Salt) (w : MachineState) :=
  Context p a sa w ∧ (status w (h (query w)) = 1 → Selection p a w)

structure ChildSteps (h : Hash) (l : Tree) (p : Place) (c : Fin (newCT 0)) (a : BitVec 256)
    (sa : Salt) (X : OwnerData) (xs ys : List RowLabel) : Prop where
  left : ∀ j, j < width 0 → 2*j < stopStep xs ys → ∀ x, NewEntry (rowTag 0) xs j x →
    ∀ s m, Point l p c a sa (2*j) s → X (2*j) s m →
    Arrival h l p c a sa X (2*j) true x (group (rowTag 0) (rowTag 0 x) (ys.take j)) s m
  right : ∀ j, j < width 0 → 2*j+1 < stopStep xs ys → ∀ y, NewEntry (rowTag 0) ys j y →
    ∀ s m, Point l p c a sa (2*j+1) s → X (2*j+1) s m →
    Arrival h l p c a sa X (2*j+1) false y (group (rowTag 0) (rowTag 0 y) (xs.take (j+1))) s m

variable {h : Hash} {l : Tree} {p : Place} {c : Fin (newCT 0)} {a : BitVec 256}
    {sa : Salt} {X : OwnerData} {xs ys : List RowLabel} {root : Root}

theorem ChildSteps.draws (steps : ChildSteps h l p c a sa X xs ys)
    (lists : StoppedLists root (rowTag 0) xs ys) :
    RealDraws (ownerModel h p l c (selectedAt h p a sa)) h ownerStop 0 (rowTag 0) xs ys
      (Checkpoint h l p c a sa X) := by
  constructor
  · intro j small live x item u init
    change j < 12250 at small
    have cap := (List.take_sublist j ys).filter (fun z => decide (rowTag 0 z = rowTag 0 x))
    exact init.sweep (b := true) (y := x) (xs := group (rowTag 0) (rowTag 0 x) (ys.take j))
      (by omega) (Nat.le_trans cap.length_le (lists.rightCap x))
      (steps.left j small live x item)
  · intro j small live y item u init
    change j < 12250 at small
    have cap := (List.take_sublist (j+1) xs).filter (fun z => decide (rowTag 0 z = rowTag 0 y))
    exact init.sweep (b := false) (y := y) (xs := group (rowTag 0) (rowTag 0 y) (xs.take (j+1)))
      (by omega) (Nat.le_trans cap.length_le (lists.leftCap y))
      (steps.right j small live y item)

theorem physical_owner_of {Q V : Type} [DecidableEq Q] (M : RootModel Q V 0)
    (z : Q → Ans) (good : (M.rootOf z).Good 0) (ok : ¬ M.ovfOf z)
    {start s : MachineState} {n b : Nat} {S : OwnerData → List RowLabel → List RowLabel → Prop}
    (draws : ∀ {Y xs ys root}, S Y xs ys → StoppedLists root (rowTag 0) xs ys →
      RealDraws (ownerModel h p l c (selectedAt h p a sa)) h ownerStop 0 (rowTag 0) xs ys
        (Checkpoint h l p c a sa Y))
    (body : ∀ ls rs, M.left.evalPhys z = some ls → M.right.evalPhys z = some rs →
      ls.length ≤ width 0 → rs.length ≤ width 0 → ∃ X,
      S X (ls.map M.toLabel) (rs.map M.toLabel) ∧ Point l p c a sa 0 s ∧ X 0 s b)
    (callback : Handle h l (selectedAt h p a sa)) (pre : Prefix image h ownerStop start s n)
    (zero : pad s = 0) (credit : 1150000 ≤ slots s) (work : n+b ≤ 700000000) :
    Prepared h c (answer h p 0) ((M.rootOf z).order 0) start := by
  obtain ⟨ls,rs,left,right,lsize,rsize,lists⟩ := physical_lists M z good ok
  obtain ⟨Y,steps,point,data⟩ := body ls rs left right lsize rsize
  have init : Checkpoint h l p c a sa Y 0 (s,b) := ⟨s,0,b,.refl,by simp,rfl,rfl,point,data⟩
  have run := ((draws steps lists).dispatch lists).complete (s := (s,b)) clear_owner
    lists.agree (by rw [Nat.min_eq_left (Nat.zero_le _)]; exact init)
  have size : ((M.rootOf z).order 0).length ≤ 1150000 := by
    rw [Root.order,List.length_take]
    exact Nat.min_le_left _ _
  exact (owner_heap (p := p)).prepare callback run pre zero (size.trans credit) work size

theorem physical_owner {Q V : Type} [DecidableEq Q] (M : RootModel Q V 0)
    (z : Q → Ans) (good : (M.rootOf z).Good 0) (ok : ¬ M.ovfOf z)
    {start s : MachineState} {n b : Nat}
    (body : ∀ ls rs, M.left.evalPhys z = some ls → M.right.evalPhys z = some rs →
      ls.length ≤ width 0 → rs.length ≤ width 0 → ∃ X,
      ChildSteps h l p c a sa X (ls.map M.toLabel) (rs.map M.toLabel) ∧
      Point l p c a sa 0 s ∧ X 0 s b)
    (callback : Handle h l (selectedAt h p a sa)) (pre : Prefix image h ownerStop start s n)
    (zero : pad s = 0) (credit : 1150000 ≤ slots s) (work : n+b ≤ 700000000) :
    Prepared h c (answer h p 0) ((M.rootOf z).order 0) start :=
  physical_owner_of M z good ok (fun steps lists => steps.draws lists) body callback pre zero credit work

end
end Alias29.U2752.LogHeads.Bucket.Site
