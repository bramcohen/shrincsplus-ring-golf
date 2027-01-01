import ReaderOwnerAppend2752
import SignLogA5LiveMove2752

/-! See SignLogA5LiveRows2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open Stores.Owner.Heap (Active menu_update width)
open Uniform2752.Digest (Place)
variable {q : Hash} {p : Place} {z : MachineState}

theorem Layout.ordered (a : Layout h A c s) (space : Spacing h s)
    (lo : 1 ≤ j) (lt : j < k) (hi : k < 2*h.count) : limitAt s j ≤ A k := by
  have := space.ordered j k lo lt hi
  have y := a.inv.cells j lo (by omega)
  have := y.size
  have := y.count
  rw [← a.start k (by omega) hi]
  omega

theorem Layout.apart (a : Layout h A c s) (space : Spacing h s) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j)
    (entry : Alias29.U2752.Signer.OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j))
    (out : Alias29.U2752.Signer.OwnerMenu.Result q s z u h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Apart A c h s u j := by
  intro k low high ne i lt r hr
  obtain ⟨_,min,lim,max⟩ := a.span low high lt
  have bound := a.inv.cells j lo hi
  have upto := bound.room room
  have cnt := bound.count
  rw [a.start _ lo hi] at cnt
  have own := entry.apart
  have distant : A k+32*i+8*r < A j ∨ limitAt s j ≤ A k+32*i+8*r := by
    rcases lt_or_gt_of_ne ne with lt'|gt'
    · have := a.ordered space low lt' hi
      omega
    · have := a.ordered space lo gt' high
      omega
  have atWord : (w (A k+32*i+8*r)).toNat = A k+32*i+8*r := small (by omega)
  have frame : Stores.Owner.Heap.baseAt j < 0x103000 := by
    have := width h
    unfold Stores.Owner.Heap.baseAt
    omega
  refine out.frame _ (entry.outside _ (by omega)) (by omega) (by omega) ?_
  intro x found
  obtain ⟨a₀,a₁,_⟩ := Alias29.U2752.Signer.OwnerTip.search_found found
  omega

theorem ofTip (leaf : h.count ≤ j) (row : Append.Row L s t b) : Cell A c L s t j b := by
  refine ⟨row.low,row.high,row.label,row.flag,?_⟩
  intro e he
  obtain ⟨y,mem,half,l,r⟩ := row.links e he
  exact ⟨addrOf y,by rw [Target,if_neg (Nat.not_lt.mpr leaf)]; exact ⟨y,mem,half,rfl⟩,l,r⟩

structure AtTip (h : Height) (c : ℕ → ℕ) (s : MachineState) (j : ℕ) : Prop where
  active : Active h s c
  space : Spacing h s
  params : Stores.Menu.Parameters s
  pc : s.pc = h.tip
  ptr : s.getReg .x4 = framePtr j
  room : endAt s j < limitAt s j

theorem AtTip.tipBound (a : AtTip h c s j) (leaf : h.count ≤ j) (hi : j < 2*h.count) :
    c j < tipLimit h := by
  have occupied := (a.active.cells j ((width h).1.trans leaf) hi).count
  have room := a.room
  rw [a.space.tips j leaf hi,← occupied] at room
  omega

#print axioms AtTip.tipBound

theorem AtTip.entry (a : AtTip h c s j) (l : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) :
    Alias29.U2752.Signer.OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j) ∧
      Alias29.U2752.Signer.OwnerTip.read s (Stores.Owner.Heap.baseAt j+40) = j-h.count := by
  rw [← l.start j (by omega) hi]
  exact a.active.entry leaf hi a.pc a.ptr a.room a.params

theorem Book.appendTip {oracle : Hash} (a : Book A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j) (sub : L ⊆ M)
    (out : Append.ExtendedFor q oracle M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Book A (bump c j 1) M u v := by
  have := width h
  have lo : 1 ≤ j := by omega
  have l := (left.entry a.left leaf hi).1
  have r := (right.entry a.right leaf hi).1
  obtain ⟨_,_,x,y,_⟩ := out.calls
  exact a.grow lo hi left.room right.room (menu_update (j := j) (by omega) l x)
    (menu_update (j := j) (by omega) r y) out.cache sub
    (a.left.apart left.space lo hi left.room l x) (a.right.apart right.space lo hi right.room r y)
    (fun i lt => ofTip leaf (out.rows i lt))

def TipReads (q z : Hash) (p : Place) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j : ℕ) :=
  ∀ o : Fin h.count,
  (OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)).owner.toNat = o.val →
  Sides.ProbeReads q z p (OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)) o L s t

theorem Book.tipRunFor (a : Book A c L s t) (q : Hash) {oracle : Hash}
    (data : TipReads q oracle p A c L s t j) (answers : Sides.RootAnswers q oracle p)
    (la : OfferAt p s) (lb : OfferAt p t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j) (twins : t.getReg .x26 = s.getReg .x26) :
    ∃ u v len M, OwnerWalkFor q oracle p s t u v len ∧ Book A (bump c j 1) M u v ∧
      Append.BornExtendedFor q oracle p L M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j) ∧
      L ⊆ M ∧ len + Cache.credit M ≤ 264 + 7*c j + Cache.credit L := by
  obtain ⟨l,number⟩ := left.entry a.left leaf hi
  obtain ⟨r,number'⟩ := right.entry a.right leaf hi
  let o : Fin h.count := ⟨j-h.count,by omega⟩
  have same : Alias29.U2752.Signer.OwnerMenu.args t (Stores.Owner.Heap.baseAt j) (A j) (c j) =
      Alias29.U2752.Signer.OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j) := by
    rw [Alias29.U2752.Signer.OwnerMenu.args,Alias29.U2752.Signer.OwnerMenu.args,number,number']
  have own : (Alias29.U2752.Signer.OwnerMenu.args s (Stores.Owner.Heap.baseAt j) (A j) (c j)).owner.toNat = o.val := by
    have := width h
    unfold Alias29.U2752.Signer.OwnerMenu.args
    rw [number]
    exact small (by omega)
  obtain ⟨u,v,len,M,one,two,out,sub,price⟩ := Append.runBorn (o := o) q
    (data o own) answers a.cache la lb l r
    same own (a.tip leaf hi) left.active.pass right.active.pass twins
  obtain ⟨_,_,x,y,_⟩ := out.calls
  exact ⟨u,v,len,M,⟨(tipPreserves l x).1,(tipPreserves r y).1,⟨len,one,le_rfl⟩,
    len,two,le_rfl⟩,a.appendTip leaf hi left right sub out.toExtended,out,sub,price⟩

#print axioms Layout.ordered
#print axioms Layout.apart
#print axioms ofTip
#print axioms AtTip.entry
#print axioms Book.appendTip
#print axioms Book.tipRunFor
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
