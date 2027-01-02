import SignLogCapChildSpent2752
import SignLogCapChildRootHit2752
import SignLogCapChildBankReturn2752
import SignLogCapChildReturnRunning2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

def capacityCost (leaves : Nat) (cap : Nat → Nat) (i : Nat) :=
  800*cap i + (if i < leaves then 4*(cap (2*i)*cap (2*i+1)) else 2000*cap i) +
    (if 4 ≤ i then 7*((cap i)*(cap i-1)/2) else 0)

theorem pausedLimit (a : Paused h lists v s c i) :
    tested h s i ≤ c (2*i)*c (2*i+1) := by
  rcases a with ⟨_,step,cur,_⟩ | ⟨_,n,k,x,zs,saved,drawn,peer,_,suffix,_⟩
  · rw [tested_zero (n := 0) (by rw [step]; rfl) cur]
    exact Nat.zero_le _
  have sum : tested h s i ≤ n/2 * count n + k := by
    simp only [tested,saved.step,saved.cursor,Signer.OwnerTip.w,BitVec.toNat_ofNat,completedBatches]
    have bound := Nat.mod_le ((childLayout h).slot (peerIndex i n) k) (2^64)
    unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot at bound ⊢
    omega
  have both : c (drawIndex i n)*c (peerIndex i n) = c (2*i)*c (2*i+1) := by
    unfold drawIndex peerIndex
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with eq|eq
    · simp [eq]
    · simp [eq,Nat.mul_comm]
  rw [← both,drawn,peer,Nat.add_mul,Nat.one_mul]
  exact sum.trans (Nat.add_le_add_left suffix.seen _)

theorem chargeLimit (wait : Waiting h lists v (fun _ => True) s c)
    (cap : ∀ j, 2 ≤ j → j < 2*h.count → c j ≤ (childLayout h).cap j)
    (lo : 2 ≤ i) (hi : i < 2*h.count) :
    costAt h s c i ≤ capacityCost h.count (childLayout h).cap i := by
  have bound := cap i lo hi
  unfold costAt capacityCost
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ bound) ?_) ?_
  · split
    · have tests := pausedLimit (wait i lo (by omega) trivial)
      exact Nat.mul_le_mul_left _ (tests.trans (Nat.mul_le_mul
        (cap _ (by omega) (by omega)) (cap _ (by omega) (by omega))))
    · exact Nat.mul_le_mul_left _ bound
  · split
    · rw [← Nat.choose_two_right]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 bound)
    · exact le_rfl
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Finset
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)

def depthCost (leaves i a u : Nat) :=
  800*a + (if i < leaves then 4*(u*u) else 2000*a) +
    (if 4 ≤ i then 7*(a*(a-1)/2) else 0)

def costRows (leaves : Nat) : List Nat → Nat → Nat
  | [],_ => 0
  | a::as,i => i * depthCost leaves i a (as.headD 0) + costRows leaves as (2*i)

theorem depthCost_eq {leaves a : Nat} {as : List Nat}
    (row : i = 2 ∨ 4 ≤ i) (range : i = leaves ∨ 2*i ≤ leaves)
    (hj : j ∈ Ico i (2*i)) :
    capacityCost leaves (rowCap (a::as) i) j = depthCost leaves i a (as.headD 0) := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  have child (q : Nat) (low : 2*i ≤ q) (high : q < 2*(2*i)) :
      rowCap (a::as) i q = as.headD 0 := by
    rw [rowCap,if_neg (by omega)]
    cases as with
    | nil => rfl
    | cons => rw [rowCap,if_pos high]; rfl
  rw [capacityCost,depthCost,child (2*j) (by omega) (by omega),
    child (2*j+1) (by omega) (by omega),rowCap,if_pos hi]
  simp only [show (j < leaves) = (i < leaves) from propext (by omega),
    show (4 ≤ j) = (4 ≤ i) from propext (by omega)]

theorem sumCapacity {leaves : Nat} (cs : List Nat) (i : Nat)
    (row : i = 2 ∨ 4 ≤ i) (size : i*2^cs.length = 2*leaves) :
    ∑ j ∈ Ico i (2*leaves), capacityCost leaves (rowCap cs i) j = costRows leaves cs i := by
  induction cs generalizing i with
  | nil =>
    simp only [List.length_nil,pow_zero,Nat.mul_one] at size
    rw [size,Ico_self,sum_empty,costRows]
  | cons a as ih =>
    rw [List.length_cons,pow_succ,← Nat.mul_assoc] at size
    have next : 2*i*2^as.length = 2*leaves := by
      rw [Nat.mul_assoc,Nat.mul_comm 2 (i * _)]
      exact size
    have range : i = leaves ∨ 2*i ≤ leaves := by
      cases as with
      | nil => simp only [List.length_nil,pow_zero,Nat.mul_one] at size; omega
      | cons b bs =>
        rw [List.length_cons,pow_succ,← Nat.mul_assoc] at size
        have h := Nat.le_mul_of_pos_right i (by positivity : 0 < 2^bs.length)
        omega
    have rest (j : Nat) (hj : j ∈ Ico (2*i) (2*leaves)) :
        capacityCost leaves (rowCap (a::as) i) j = capacityCost leaves (rowCap as (2*i)) j := by
      have lo := (mem_Ico.mp hj).1
      simp only [capacityCost,rowCap,if_neg (by omega : ¬j < 2*i),
        if_neg (by omega : ¬2*j < 2*i),if_neg (by omega : ¬2*j+1 < 2*i)]
    rw [← sum_Ico_consecutive _ (by omega : i ≤ 2*i) (by omega : 2*i ≤ 2*leaves),
      sum_congr rfl rest,ih _ (.inr (by omega)) next,costRows]
    congr 1
    rw [sum_congr rfl (fun j hj => depthCost_eq (a := a) (as := as) row range hj),
      sum_const,Nat.card_Ico,smul_eq_mul,show 2*i-i = i by omega]

theorem capacityBudget (h : Height) :
    (∑ j ∈ Ico 2 (2*h.count), capacityCost h.count (childLayout h).cap j) +
      12332*24500 = (initial h.value.toNat).phi := by
  have eq (j : Nat) (hj : j ∈ Ico 2 (2*h.count)) :
      capacityCost h.count (childLayout h).cap j =
        capacityCost h.count (rowCap ((caps h).drop 1) 2) j := by
    have lo := (mem_Ico.mp hj).1
    change capacityCost h.count (rowCap (0 :: (caps h).drop 1) 1) j = _
    simp only [capacityCost,rowCap,if_neg (by omega : ¬j < 2*1),
      if_neg (by omega : ¬2*j < 2*1),if_neg (by omega : ¬2*j+1 < 2*1)]
  rw [sum_congr rfl eq,sumCapacity _ _ (.inl rfl) (by cases h <;> rfl)]
  cases h <;> decide
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)
open Finset

theorem spentLimit (wait : Waiting h lists v (fun _ => True) s c)
    (cap : ∀ j, 2 ≤ j → j < 2*h.count → c j ≤ (childLayout h).cap j) :
    spent h s c + 12332*24500 ≤ (initial h.value.toNat).phi := by
  rw [← capacityBudget]
  apply Nat.add_le_add_right
  exact sum_le_sum fun i hi => chargeLimit wait cap (mem_Ico.mp hi).1 (mem_Ico.mp hi).2

theorem spent_root_bump (lo : 2 ≤ j) (near : j < 4) :
    spent h s (bump c j) = spent h s c + 800 := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  refine spent_change lo (by omega) (fun i ne => by simp [bump,ne])
    (fun _ _ _ _ => rfl) ?_
  simp only [costAt,show bump c j j = c j + 1 by simp [bump],if_pos hi,if_neg (Nat.not_le.mpr near)]
  omega

theorem RootHit.limit (hit : RootHit l h g entry lists v j s c)
    (inputs : Inputs h g entry lists v) (lo : 2 ≤ j) (near : j < 4) :
    spent h s c + 800 + 12332*24500 ≤ (initial h.value.toNat).phi := by
  rw [← spent_root_bump lo near]
  apply spentLimit hit.waiting
  intro i low high
  by_cases eq : i = j
  · subst i
    have room := hit.live.trans_le (inputs.listsOK.cap j lo high)
    simpa [bump] using (show c j + 1 ≤ (childLayout h).cap j from room)
  · simp only [bump,if_neg eq,Nat.add_zero]
    exact (hit.run.frames.placed.window low high).fits

def budgetAt (h : Height) (s : MachineState) (c : Nat → Nat) (k : Nat) :=
  (initial h.value.toNat).phi - (spent h s c + 12332*k)

variable {d : Nat → Nat}

theorem RootHit.reserve (hit : RootHit l h g entry lists v j t d)
    (inputs : Inputs h g entry lists v) (lo : 2 ≤ j) (near : j < 4) (small : k < 24500)
    (cost : spent h s c + n ≤ spent h t d + 53) (budget : budgetAt h s c k ≤ m) :
    n + 12374 + ((initial h.value.toNat).phi - (spent h t d + 800 + 12332*(k+1))) ≤ m := by
  have lim := hit.limit inputs lo near
  unfold budgetAt at budget
  omega
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site (Point ordinal)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBanks)
open OwnerPath (top)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket (NewEntry group)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
variable {X : OwnerData} {reserve : Nat}

theorem RootHit.bankStep (hit : RootHit l h g entry lists v j t d)
    (inputs : Inputs h g entry lists v)
    (side : j = if b then 2 else 3) (other : r = if !b then 2 else 3)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1)
    (point : Point l p veto a sa (ordinal b (c j)) s)
    (banks : SlotBanks (childLayout h) l p s b j r (c j) (c r) ((lists j).take (c j)) ys)
    (fresh : NewEntry (bankTag 0) (lists j) (c j) y)
    (prog : Progress h j s t c d) (same : d j = c j)
    (path : Prefix SignerLog.image g ownerStop s t n) (budget : n+12374+reserve ≤ m)
    (next : ∀ w, BankReturn h g entry l p veto b (c j) y t w →
      (childLayout h).Filled (bump d j) (remaining h) (parentMod h) v w →
      SlotBanks (childLayout h) l p w b j r (c j+1) (c r) ((lists j).take (c j+1)) ys →
      X (ordinal b (c j)+1) w reserve) :
    ReadyArrival g l p veto a sa X (ordinal b (c j)) b y
      (group (bankTag 0) (bankTag 0 y) ys) s m := by
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have hi : j < 4 := by rw [side]; cases b <;> decide
  have rlo : 2 ≤ r := by rw [other]; cases b <;> decide
  have rhi : r < 4 := by rw [other]; cases b <;> decide
  have deg : top (PathWire.owner (PathWire.profile p)) = remaining h j - 1 + 1 := by
    rw [height,side]
    cases b <;> rfl
  have root := hit.rootPair side point prog
  rw [← same] at root
  obtain ⟨z,cut,_,call,ready,cache,fr,_,filled,_,addr,zero,mem⟩ :=
    hit.bumpCut inputs lo hi root deg
  have value : (lists j)[d j]'hit.live = y := by
    apply Option.some.inj
    exact (List.getElem?_eq_getElem hit.live).symm.trans (by rw [same]; exact fresh.item)
  rw [value,same] at call
  have f := hit.run.frames
  have min : 4 ≤ h.count := by cases h <;> decide
  have high : j < 2*h.count := by omega
  have room := hit.live.trans_le (inputs.listsOK.cap j lo high)
  have cap := (childCaps (h := h) lo hi).1
  have pos : (TopHash.slot t).toNat = (childLayout h).slot j (d j) :=
    (Heap.slot_eq hit.ptr).trans (f.placed.window lo high).endEq
  have unused := (childLayout h).unused lo room pos
  rw [same] at pos
  obtain ⟨ps,ends,qs,peer,left,right,apart,ours,theirs⟩ :=
    walkBanks f side other prog same height banks
  refine call.filledArrival mem filled pos addr lo cap rlo (childCaps rlo rhi).1
    (childLayout h).used_sub unused fresh (by omega) left right apart ours theirs zero
    path cut budget prog.ctrl point.ctx ready ?_
  intro link cell u ins w out fixed rw' menu full after
  exact next w ⟨z,u,link,mem,cache,fr,addr,call,cell,ins,out,fixed,rw',menu⟩ full after
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site (ordinal)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBanks)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
variable {X : OwnerData} {reserve : Nat}

def OwnerState (h : Height) (g : Hash) (l : OwnerOffer.Tree) (p : Place)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) : OwnerData :=
  fun k s m => ∃ entry c,
    Running h g entry lists v (fun _ => True) s c ∧ Inputs h g entry lists v ∧
    c 2 = (k+1)/2 ∧ c 3 = k/2 ∧
    SlotBanks (childLayout h) l p s true 2 3 (c 2) (c 3)
      ((lists 2).take (c 2)) ((lists 3).take (c 3)) ∧ budgetAt h s c k ≤ m

theorem ownerNext (side : j = if b then 2 else 3) (other : r = if !b then 2 else 3)
    (left : c 2 = (ordinal b (c j)+1)/2) (right : c 3 = ordinal b (c j)/2)
    (prog : Progress h j s t c d) (same : d j = c j)
    (run : Running h g entry lists v (fun _ => True) u (bump d j))
    (inputs : Inputs h g entry lists v)
    (banks : SlotBanks (childLayout h) l p u b j r (c j+1) (c r)
      ((lists j).take (c j+1)) ((lists r).take (c r)))
    (budget : budgetAt h u (bump d j) (ordinal b (c j)+1) ≤ m) :
    OwnerState h g l p lists v (ordinal b (c j)+1) u m := by
  have peer := prog.prior r (by rw [side,other]; cases b <;> decide)
    (by rw [side,other]; cases b <;> decide)
  refine ⟨entry,bump d j,run,inputs,?_,?_,?_,budget⟩
  · subst j r
    cases b <;> simp [ordinal,bump] at left right same peer ⊢ <;> omega
  · subst j r
    cases b <;> simp [ordinal,bump] at left right same peer ⊢ <;> omega
  · subst j r
    cases b
    · change d 3 = c 3 at same
      change d 2 = c 2 at peer
      simpa [bump,peer,same] using banks.swap
    · change d 2 = c 2 at same
      change d 3 = c 3 at peer
      simpa [bump,peer,same] using banks
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site (Point ordinal)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (SlotBanks)
open OwnerPath (top)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket (NewEntry group)
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
variable {X : OwnerData} {reserve : Nat}

theorem ownerAdvance (run : Running h g entry lists v (fun _ => True) s c)
    (inputs : Inputs h g entry lists v)
    (side : j = if b then 2 else 3) (other : r = if !b then 2 else 3)
    (height : top (PathWire.owner (PathWire.profile p)) = remaining h 2 - 1 + 1)
    (point : Point l p veto a sa (ordinal b (c j)) s)
    (banks : SlotBanks (childLayout h) l p s b j r (c j) (c r)
      ((lists j).take (c j)) ((lists r).take (c r)))
    (left : c 2 = (ordinal b (c j)+1)/2) (right : c 3 = ordinal b (c j)/2)
    (fresh : NewEntry (bankTag 0) (lists j) (c j) y)
    (small : c j < 12250) (budget : budgetAt h s c (ordinal b (c j)) ≤ m) :
    ReadyArrival g l p veto a sa (OwnerState h g l p lists v) (ordinal b (c j)) b y
      (group (bankTag 0) (bankTag 0 y) ((lists r).take (c r))) s m := by
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have hi : j < 4 := by rw [side]; cases b <;> decide
  have limit : ordinal b (c j) < 24500 := by unfold ordinal; split <;> omega
  obtain ⟨live,_⟩ := List.getElem?_eq_some_iff.mp fresh.item
  obtain ⟨z,_,path,pc,ptr,start,keep⟩ := run.rootDraw point small
  rw [← side] at ptr
  obtain ⟨t,d,n,walk,hit,moved,same,cost⟩ := start.rootHit inputs lo hi pc ptr live
  obtain ⟨first,free⟩ := Progress.unchanged (h := h) (c := c) keep (by omega : j < 128)
  have prog := first.trans moved
  have room := hit.reserve inputs lo hi limit (n := 13+n) (by omega) budget
  refine hit.bankStep inputs side other height point banks fresh prog same (path.trans walk) room ?_
  intro w ret filled after
  obtain ⟨next,ok,charge⟩ := hit.returnRunning inputs side ret filled
  apply ownerNext side other left right prog same next ok after
  rw [budgetAt,charge]
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
