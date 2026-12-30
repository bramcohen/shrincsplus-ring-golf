import SignLogUpperRow2752

/-! See SignLogUpperBoard2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

def bucket (H : Heap) :=
  indices (H.frame 1).step (H.frame (H.dr 1)).recs (H.frame (H.pa 1)).recs

theorem chain_eq (l : Layer) (H : Heap) :
    H.rootChain l = (bucket H).map (recAddr l (H.pa 1)) := by
  unfold Heap.rootChain tagged Heap.rootTag bucket indices picks
  rw [BitVec.ofNat_toNat,← List.range_eq_range']
  exact congrArg (List.map (recAddr l (H.pa 1))) (List.filter_congr (fun _ _ => by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,beq_iff_eq]
    rfl))

theorem bucket_bound {i : ℕ} (hi : i ∈ bucket H) : i < (H.frame (H.pa 1)).recs.length := by
  unfold bucket indices picks at hi
  rw [← List.range_eq_range'] at hi
  exact List.mem_range.mp (List.mem_filter.mp hi).1

theorem pa_bound (l : Layer) (H : Heap) : H.pa 1 < count l := by
  have := count_four l
  unfold Heap.pa
  omega

def RootFront (l : Layer) (M : ℕ → List Label) (H : Heap) (n : ℕ) : Prop :=
  ∃ pre tail, bucket H = pre ++ tail ∧ H.rootRest l = tail.map (recAddr l (H.pa 1)) ∧
    Front (line l M 1) n ((H.frame 1).step+1) (tail.map (rootPair H))

theorem root_start (z : (H.frame 1).cur = 0)
    (tr : Front (line l M 1) n ((H.frame 1).step+1)
      (partners (H.frame 1).step (H.frame (H.dr 1)).recs (H.frame (H.pa 1)).recs 0)) :
    RootFront l M H n := by
  rw [partners,Nat.sub_zero] at tr
  exact ⟨[],bucket H,rfl,(rootRest_zero z).trans (chain_eq l H),tr⟩

theorem Board.root_front (b : Board l M H n 0) (size : Sizes l M)
    (nz : (H.frame 1).cur ≠ 0) : RootFront l M H n := by
  have tr := b.track 1 le_rfl (by have := count_four l; omega)
  simp only [OnTrack,Track,if_neg nz,if_pos rfl,counter] at tr
  obtain ⟨pre,i,tail,split,link,front⟩ := tr
  change bucket H = pre ++ i :: tail at split
  let addr := recAddr l (H.pa 1)
  have cut : H.rootChain l = pre.map addr ++ addr i :: tail.map addr := by
    rw [chain_eq,split,List.map_append,List.map_cons]
  have room := b.room size (j := H.pa 1) (by unfold Heap.pa; omega) (pa_bound l H)
  exact ⟨pre ++ [i],tail,by rw [split,List.append_assoc]; rfl,
    rootRest_row (pa_bound l H) room nz cut link,front⟩

theorem saved_pa (H : Heap) (cu : BitVec 32) :
    (H.cursored cu).pa 1 = H.pa 1 := by rw [Heap.pa,restate_step_same]; rfl

theorem saved_pair (H : Heap) (cu : BitVec 32) (i : ℕ) :
    rootPair (H.cursored cu) i = rootPair H i := by
  have dr : (H.cursored cu).dr 1 = H.dr 1 := by rw [Heap.dr,restate_step_same]; rfl
  rw [rootPair,restate_step_same,dr,saved_pa,Heap.cursored,restate_recs,restate_recs]
  rfl

theorem saved_link (root : H.active = 1) (cu : BitVec 32) :
    ((H.cursored cu).frame 1).cur = cu := by
  rw [Heap.cursored,restate_frame,if_pos root.symm]

theorem Board.save_root (b : Board l M H n 0) (root : H.active = 1)
    (nz : cu ≠ 0) {pre tail : List ℕ} {i : ℕ} (split : bucket H = pre ++ i :: tail)
    (link : cu = (recAddr l (H.pa 1) i + 28).truncate 32)
    (front : Front (line l M 1) (n+1) ((H.frame 1).step+1) (tail.map (rootPair H))) :
    Board l M (H.cursored cu) (n+1) 0 := by
  apply b.restate (t := H.top.step) (cu := cu) (fun ne => (ne root).elim) (.inl rfl)
  apply save_track
  unfold Heap.supplier Heap.other Heap.top
  rw [root]
  simp only [Track,if_neg nz,if_pos rfl,counter]
  exact ⟨pre,i,tail,split,link,front⟩

#print axioms chain_eq
#print axioms bucket_bound
#print axioms pa_bound
#print axioms root_start
#print axioms Board.root_front
#print axioms saved_pa
#print axioms saved_pair
#print axioms saved_link
#print axioms Board.save_root
end Alias29.U2752.LogHeap.Logical.Upper
