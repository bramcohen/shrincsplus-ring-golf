import SignLogRetainedParent2752

/-! See SignLogRetainedSpine2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (packCell mergeWords StoredTag)
open LowerFrames (count)
open Alias29.U2752.Signer.Scan
variable {t : MachineState} {a : Word} {tag : BitVec 32}
open Attached (lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
variable {p : Place} {pairs : Lower.Pairs}

theorem rootTags (r : RootHit l I H s) :
    ∃ b, Tagged l H 2 (s.getReg .x17) b ∧ Tagged l H 3 (s.getReg .x18) b := by
  obtain ⟨y,m,cu,x17,x18⟩ := r.partner
  obtain ⟨k,hk,tagEq,rfl⟩ := tagged_mem' m
  have c4 := count_four l
  have pa2 : 2 ≤ H.pa 1 ∧ H.pa 1 < count l := by unfold Heap.pa; omega
  have kc : k < capacity l (H.pa 1) := lt_of_lt_of_le hk (r.real.room _ pa2.1 pa2.2)
  have made : H.made none 1 := .inl (by rw [cu]; exact rec_cur_ne pa2.2 kc)
  have d := r.shape.drawn 1 le_rfl (by omega)
  rw [if_pos made] at d
  have dk : (H.frame 1).step / 2 < (H.frame (H.dr 1)).recs.length := by omega
  rw [Heap.rootTag,BitVec.ofNat_toNat] at tagEq
  have mate : Tagged l H (H.pa 1) (recAddr l (H.pa 1) k) H.rootRec.tag :=
    ⟨pa2.1,pa2.2,k,hk,rfl,tagEq⟩
  have draw : Tagged l H (H.dr 1) (recAddr l (H.dr 1) ((H.frame 1).step / 2)) H.rootRec.tag :=
    ⟨by unfold Heap.dr; omega,by unfold Heap.dr; omega,_,dk,rfl,rfl⟩
  refine ⟨H.rootRec.tag,?_⟩
  rw [x17,x18]
  by_cases odd : (H.frame 1).step % 2 = 1
  · have hp : H.pa 1 = 2 := by unfold Heap.pa; omega
    have hd : H.dr 1 = 3 := by unfold Heap.dr; omega
    rw [if_pos odd,if_pos odd]
    rw [hp] at mate ⊢
    rw [hd] at draw ⊢
    exact ⟨mate,draw⟩
  · have hp : H.pa 1 = 3 := by unfold Heap.pa; omega
    have hd : H.dr 1 = 2 := by unfold Heap.dr; omega
    rw [if_neg odd,if_neg odd]
    rw [hp] at mate ⊢
    rw [hd] at draw ⊢
    exact ⟨draw,mate⟩

def TaggedLevel (l : Layer) (p : Place) (K : Heap) (pairs : Lower.Pairs) (j : ℕ) :=
  ∃ b, Tagged l K (2 * walk l (row p l) (j+1)) (pairs j).1 b ∧
    Tagged l K (2 * walk l (row p l) (j+1)+1) (pairs j).2 b

theorem Tagged.slot (q : Tagged l H j a tag) : Slot l H j a := by
  obtain ⟨lo,hi,k,hk,eq,_⟩ := q
  exact ⟨lo,hi,k,hk,eq⟩

theorem routeBound (p : Place) (l : Layer) : row p l < leaves l := by
  rw [leaves_limit]
  exact Attached.Route.row_bound p l

theorem TaggedLevel.selected (atLevel : TaggedLevel l p K pairs j) (hj : j ≤ depth p l) :
    Slot l K (walk l (row p l) j) (Lower.chosen (lower l) (row p l) j pairs) := by
  obtain ⟨_,left,right⟩ := atLevel
  have hr := routeBound p l
  have ws := walk_succ l (row p l) j
  rw [walk_bit l (r := row p l) (j := j) hj] at ws
  have small : Lower.route (lower l) (row p l) < 2^64 := by
    rcases depth_route l hr with ⟨_,d,_⟩|⟨_,d,_⟩ <;> omega
  have lim : depth p l ≤ 9 := by
    unfold depth
    rcases depth_route l hr with ⟨d,_,_⟩|⟨d,_,_⟩ <;> omega
  have bz : Lower.bit (lower l) (row p l) j = 0 ↔
      Lower.route (lower l) (row p l) / 2^j % 2 = 0 := bit_zero_iff small (by omega)
  rw [ws,Lower.chosen]
  split
  · rename_i b
    rw [bz.mp b,Nat.add_zero]
    exact left.slot
  · rename_i b
    have ne := mt bz.mpr b
    rw [show Lower.route (lower l) (row p l) / 2^j % 2 = 1 by omega]
    exact right.slot

theorem Archive.level (arc : Archive l I h K) (hit : RootHit l I K s)
    (view : View s t) (pick : Picked p l pairs t) (hj : j ≤ depth p l) :
    TaggedLevel l p K pairs j := by
  have hr := routeBound p l
  suffices go : ∀ n j : ℕ, j ≤ depth p l → depth p l - j = n → TaggedLevel l p K pairs j from
    go _ j hj rfl
  intro n
  induction n with
  | zero =>
    intro j hj e
    have eq : j = depth p l := by omega
    subst j
    unfold TaggedLevel
    have root : walk l (row p l) (depth p l + 1) = 1 := walk_root l hr
    rw [root,← pick.left,← pick.right,view.1,view.2.1]
    exact rootTags hit
  | succ n ih =>
    intro j hj e
    have hn : j+1 ≤ depth p l := by omega
    have prev : TaggedLevel l p K pairs (j+1) := ih _ hn (by omega)
    have sl := prev.selected hn
    have int := (walk_internal l hr (by omega : 1 ≤ j+1) hn).2
    have tags := (arc.parent hit.real view sl int).2
    rw [pick.trail.next j hn] at tags
    exact tags

#print axioms TaggedLevel

#print axioms rootTags
#print axioms Tagged.slot
#print axioms routeBound
#print axioms TaggedLevel.selected
#print axioms Archive.level
end Alias29.U2752.LogHeap.Logical.Traverse
end
