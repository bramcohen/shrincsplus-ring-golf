import SignLogUpperUpdate2752
namespace Alias29.U2752.LogHeap.Logical.Upper
section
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

structure Sizes (l : Layer) (M : ℕ → List Label) : Prop where
  pos : ∀ j, 2 ≤ j → j < count l → 0 < (M j).length
  cap : ∀ j, 2 ≤ j → j < count l → (M j).length ≤ capacity l j
  pairs : ∀ j, 2 ≤ j → j < count l / 2 → (M j).length ≤ (line l M j).allPairs.length

variable {x : Index}

theorem Sizes.demand (size : Sizes l M)
    (d : Demand (line l M 1) pack n (x::xs)) (need : Need M H j)
    (lo : 1 ≤ j) (hi : j < count l / 2) :
    counter H n 0 j < (line l M j).allPairs.length := by
  by_cases root : j = 1
  · subst j
    exact d.need
  · have two : 2 ≤ j := by omega
    rw [counter,if_neg root,if_neg (show j ≠ 0 by omega),Nat.add_zero]
    exact Nat.lt_of_lt_of_le (need j (UpPath.self j) two) (size.pairs j two hi)

theorem dr_list (M : ℕ → List Label) (H : Heap) (j : ℕ) :
    M (H.dr j) = if (H.frame j).step % 2 = 0 then M (2*j) else M (2*j+1) := by
  unfold Heap.dr
  split <;> congr 1 <;> omega

theorem pa_list (M : ℕ → List Label) (H : Heap) (j : ℕ) :
    M (H.pa j) = if (H.frame j).step % 2 = 0 then M (2*j+1) else M (2*j) := by
  unfold Heap.pa
  split <;> congr 1 <;> omega

theorem Board.descend (b : Board l M H n 0) (sh : Shape l H none)
    (need : Need M H H.active) (lo : 1 ≤ H.active) (hi : H.active < count l / 2)
    (z : H.top.cur = 0) (more : counter H n 0 H.active < (line l M H.active).allPairs.length) :
    Need M H.descend H.supplier := by
  have draw := ((b.track _ lo hi).zero z).draw more
  have no : ¬ H.made none H.active := by rw [made_none]; exact fun e => e z
  have sz := sh.drawn _ lo hi
  rw [if_neg no,Nat.add_zero] at sz
  intro j up two
  rcases UpPath.child (A := H.active) (b := H.top.step % 2) (Nat.mod_lt _ (by decide)) up with e|old
  · subst j
    change (H.frame (H.dr H.active)).recs.length < (M (H.dr H.active)).length
    rw [sz,dr_list]
    exact draw.1
  · exact need j old two

theorem Board.charge (b : Board l M H n 0) {r : Option ℕ} (sh : Shape l H r)
    (lo : 1 ≤ j) (hi : j < count l / 2) (z : (H.frame j).cur = 0) (made : H.made r j)
    (more : counter H n 0 j < (line l M j).allPairs.length) :
    Front (line l M j) (counter H n 0 j) ((H.frame j).step+1)
      (partners (H.frame j).step (H.frame (H.dr j)).recs (H.frame (H.pa j)).recs 0) := by
  have prev := (b.track j lo hi).zero z
  have a := (b.data (H.dr j) (by unfold Heap.dr; omega) (by unfold Heap.dr; omega)).2
  have c := (b.data (H.pa j) (by unfold Heap.pa; omega) (by unfold Heap.pa; omega)).2
  have drawn := sh.drawn j lo hi
  rw [if_pos made] at drawn
  rw [dr_half,dr_list,drawn] at a
  rw [pa_half,pa_list,sh.partner j lo hi] at c
  have eq := partners_row (t := (H.frame j).step) (xs := M (2*j)) (ys := M (2*j+1))
    a c (prev.draw more).1
  rw [eq]
  exact prev.charge more

theorem Board.room (b : Board l M H n u) (size : Sizes l M)
    (lo : 2 ≤ j) (hi : j < count l) : (H.frame j).recs.length ≤ capacity l j :=
  Nat.le_trans (b.data j lo hi).1 (size.cap j lo hi)
end
section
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

def operands (H : Heap) (i j : ℕ) := (valOf (H.leftRec i),valOf (H.rightRec j))

def rootPair (H : Heap) (i : ℕ) :=
  candidate (H.frame 1).step (H.frame (H.dr 1)).recs (H.frame (H.pa 1)).recs i

def Running (l : Layer) (M : ℕ → List Label) (H : Heap) (a : ℕ) (xs : List Index) : Prop :=
  ∃ n, Board l M H n 0 ∧ Need M H a ∧ Demand (line l M 1) pack n xs

def Walk (l : Layer) (M : ℕ → List Label) (c : Config) (xs : List Index) : Prop :=
  let H := c.H
  match c.phase with
  | .matched i j =>
    ∃ n, Board l M H n H.active ∧ Need M H H.active ∧ Demand (line l M 1) pack n xs ∧
      (line l M H.active).allPairs[H.top.recs.length]? = some (operands H i j)
  | .resume _ => Running l M H (H.active/2) xs
  | .stopped =>
    H.active = 1 ∧ ∃ n i tail, Board l M H n 0 ∧ Demand (line l M 1) pack n tail ∧
      i < (H.frame (H.pa 1)).recs.length ∧
      (H.frame 1).cur = (recAddr l (H.pa 1) i + 28).truncate 32 ∧
      xs = pack (rootPair H i) :: tail
  | _ => Running l M H H.active xs

theorem counter_restate (H : Heap) (t : ℕ) (cu : BitVec 32) (n u j : ℕ) :
    counter (H.restate t cu) n u j = counter H n u j := by
  unfold counter
  rw [restate_recs]

theorem save_track (tr : Track l (line l M H.active) H.active (counter H n u H.active)
    H.top.step cu (H.frame H.supplier).recs (H.frame H.other).recs) :
    OnTrack l M (H.cursored cu) n u H.active := by
  have dr : (H.cursored cu).dr H.active = H.supplier := by
    rw [Heap.dr,restate_step_same]; rfl
  have pa : (H.cursored cu).pa H.active = H.other := by
    rw [Heap.pa,restate_step_same]; rfl
  rw [OnTrack,dr,pa,Heap.cursored,counter_restate,restate_recs,restate_recs,
    restate_frame,if_pos rfl]
  exact tr

theorem Board.advance (b : Board l M H n 0)
    (done : Front (line l M H.active) (counter H n 0 H.active) (H.top.step+1) []) :
    Board l M H.advanced n 0 := by
  apply b.restate (t := H.top.step+1) (cu := 0) (fun _ => rfl) (.inl rfl)
  rw [OnTrack,counter_restate,restate_frame,if_pos rfl]
  exact done

theorem operands_saved (H : Heap) (cu : BitVec 32) (i j : ℕ) :
    operands (H.cursored cu) i j = operands H i j := by
  unfold operands Heap.leftRec Heap.rightRec Heap.lc Heap.cursored
  rw [restate_active,restate_recs,restate_recs]

theorem candidate_eq (H : Heap) (i : ℕ) :
    candidate H.top.step (H.frame H.supplier).recs (H.frame H.other).recs i =
    operands H (H.hitLeft i) (H.hitRight i) := by
  unfold candidate orient operands Heap.hitLeft Heap.hitRight Heap.leftRec Heap.rightRec
    Heap.lc Heap.supplier Heap.other
  rcases Nat.mod_two_eq_zero_or_one H.top.step with e|e <;> rw [e] <;> rfl

theorem Walk.initial (size : Sizes l M) (d : Demand (line l M 1) pack 0 xs) :
    Walk l M (initial l) xs := ⟨0,board_initial l M,need_initial l size.pos,d⟩
end
section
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

variable {c : ℕ}

def RowFront (l : Layer) (M : ℕ → List Label) (H : Heap) (c : ℕ) : Prop :=
  Front (line l M H.active) H.top.recs.length (H.top.step+1)
    (partners H.top.step (H.frame H.supplier).recs (H.frame H.other).recs c)

theorem below_count (H : Heap) (n : ℕ) (two : 2 ≤ H.active) :
    counter H n 0 H.active = H.top.recs.length := by
  rw [counter,if_neg (show H.active ≠ 1 by omega),if_neg (show H.active ≠ 0 by omega)]
  rfl

theorem Board.row_front (b : Board l M H n 0) (two : 2 ≤ H.active)
    (hi : H.active < count l / 2) (nz : H.top.cur ≠ 0) :
    RowFront l M H (H.curIdx l) := by
  have tr := b.track H.active (by omega) hi
  rw [OnTrack,below_count H n two] at tr
  have ne : (H.frame H.active).cur ≠ 0 := nz
  simp only [Track,if_neg ne,if_neg (show H.active ≠ 1 by omega)] at tr
  exact tr

theorem Board.save_row (b : Board l M H n 0) (two : 2 ≤ H.active)
    (ho : H.other < count l) (hc : c ≤ capacity l H.other)
    (rest : Front (line l M H.active) (H.top.recs.length+1) (H.top.step+1)
      (partners H.top.step (H.frame H.supplier).recs (H.frame H.other).recs c)) :
    Board l M (H.cursored ((recAddr l H.other c).truncate 32)) n H.active := by
  let addr := (recAddr l H.other c).truncate 32
  have ne : addr ≠ 0 := rec_trunc_ne ho hc
  have idx : (addr.toNat - (lists l H.other).toNat) / 32 = c := by
    have fit := lists_fit (l := l) ho
    have val := rec_toNat (l := l) ho hc
    rw [show addr = (recAddr l H.other c).truncate 32 from rfl,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,val,Nat.mod_eq_of_lt (by omega)]
    omega
  apply b.restate (t := H.top.step) (cu := addr) (fun _ => rfl) (.inr rfl)
  apply save_track
  have nr : H.active ≠ 1 := by omega
  simp only [Track,if_neg ne,if_neg nr,counter,if_pos rfl]
  rw [← idx] at rest
  exact rest

theorem Board.row (b : Board l M H n 0) (size : Sizes l M)
    (need : Need M H H.active) (d : Demand (line l M 1) pack n xs)
    (two : 2 ≤ H.active) (hi : H.active < count l / 2)
    (len : (H.frame H.other).recs.length = H.rowEnd) (front : RowFront l M H c)
    (L : Ledger) : Walk l M (rowNext l H c L) xs := by
  unfold RowFront at front
  unfold rowNext
  cases hit : firstHit (fun j => H.partTag (c+j) == H.drawnTag) (H.rowEnd-c) with
  | none =>
    rw [← len] at hit
    rw [partners_miss (c := c) (t := H.top.step) (r := (H.frame H.other).recs)
      (d := (H.frame H.supplier).recs) hit] at front
    have done : Front (line l M H.active) (counter H n 0 H.active) (H.top.step+1) [] := by
      rw [below_count H n two]; exact front
    exact ⟨n,b.advance done,need.restate _ _,d⟩
  | some i =>
    rw [← len] at hit
    rw [partners_hit (c := c) (t := H.top.step) (r := (H.frame H.other).recs)
      (d := (H.frame H.supplier).recs) hit] at front
    obtain ⟨rest,read⟩ := front.hit
    have lt := ((firstHit_some _ _ _).mp hit).1
    have ho : H.other < count l := by unfold Heap.other; omega
    have room := b.room size (j := H.other) (by unfold Heap.other; omega) ho
    have save := b.save_row two ho (by omega : c+i+1 ≤ capacity l H.other) rest
    let cu := (recAddr l H.other (c+i+1)).truncate 32
    refine ⟨n,save,need.restate _ _,d,?_⟩
    change (line l M H.active).allPairs[(H.cursored cu).top.recs.length]? =
      some (operands (H.cursored cu) (H.hitLeft (c+i)) (H.hitRight (c+i)))
    rw [operands_saved,Heap.cursored,restate_top]
    rw [candidate_eq] at read
    exact read
end
section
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
end
section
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

variable {x : Index}

theorem Board.root_miss (b : Board l M H n 0) (root : H.active = 1)
    (front : Front (line l M 1) n ((H.frame 1).step+1) []) :
    Board l M H.advanced n 0 := by
  apply b.advance
  unfold Heap.top
  rw [root]
  exact front

theorem Board.root_step (b : Board l M H n 0) (size : Sizes l M)
    (need : Need M H H.active) (d : Demand (line l M 1) pack n (x::xs))
    (root : H.active = 1) (front : RootFront l M H n)
    (L : Ledger) : Walk l M (rootNext l H L) (x::xs) := by
  obtain ⟨pre,tail,eq,chain,rest⟩ := front
  rw [rootNext,chain]
  cases tail with
  | nil =>
    exact ⟨n,b.root_miss root rest,need.restate _ _,d⟩
  | cons i tail =>
    rw [List.map_cons] at rest
    have mem : i ∈ bucket H := by rw [eq]; simp
    have addr : recAddr l (H.pa 1) i ∈ H.rootChain l := by
      rw [chain_eq]
      exact List.mem_map_of_mem mem
    have room := b.room size (j := H.pa 1) (by unfold Heap.pa; omega) (pa_bound l H)
    let cu := (recAddr l (H.pa 1) i + 28).truncate 32
    have nz : cu ≠ 0 := (tagged_link (pa_bound l H) room addr).2
    have board := b.save_root root nz eq rfl rest.hit.1
    obtain ⟨head,more⟩ := d.emit rest
    refine ⟨root,n+1,i,xs,board,more,?_,?_,?_⟩
    · change i < ((H.cursored cu).frame ((H.cursored cu).pa 1)).recs.length
      rw [saved_pa,Heap.cursored,restate_recs]
      exact bucket_bound mem
    · change ((H.cursored cu).frame 1).cur =
        (recAddr l ((H.cursored cu).pa 1) i + 28).truncate 32
      rw [saved_link root,saved_pa]
    · change x::xs = pack (rootPair (H.cursored cu) i) :: xs
      rw [saved_pair,head]

theorem Walk.at_root {c : Config} (w : Walk l M c xs) (stop : c.phase = .stopped) :
    c.H.active = 1 := by
  unfold Walk at w
  rw [stop] at w
  exact w.1

theorem Walk.emit {c : Config} (w : Walk l M c (x::xs)) (stop : c.phase = .stopped) :
    c.H.veto = false ∧ Walk l M ⟨c.H,.seek,L₀⟩ xs ∧
      ∃ i, i < (c.H.frame (c.H.pa 1)).recs.length ∧
        (c.H.frame 1).cur = (recAddr l (c.H.pa 1) i + 28).truncate 32 ∧
        x = pack (rootPair c.H i) := by
  unfold Walk at w
  rw [stop] at w
  obtain ⟨root,n,i,tail,b,d,lt,link,eq⟩ := w
  obtain ⟨head,rfl⟩ := List.cons.inj eq
  have need : Need M c.H c.H.active := by
    intro j up lo
    have := up.le
    omega
  exact ⟨b.clear,⟨n,b,need,d⟩,i,lt,link,head⟩
end
end Alias29.U2752.LogHeap.Logical.Upper
