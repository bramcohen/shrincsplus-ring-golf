import SignLogA5TreeEntry2752
import SignLogCanonCalls2752
import SignLogHT3Path2752
import SignLogA5Launch2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Attached (Layer treePC resultPC afterReveal)
open Attached.Route (shift)
open Uniform2752.Digest (Place)
open LowerLeaf (seedWords)
open Issue (Prefix TracePrefix)
variable {x : Paid} {s t d w u : MachineState} {l : Layer} {y n c : ℕ}
    {p : Place} {h : Hash} {cut : MachineState → Prop}

private theorem emptyAtCut (run : Steps image s n c t) :
    Canon.L image cut h s n = [] := by
  induction run with
  | refl => rfl
  | @step s u t i k d op step tail ih =>
    by_cases halt : cut s
    · exact Canon.stuck_calls (.inl halt) _
    · exact (Canon.ordinary_step (h := h) halt op step k).1.trans ih

theorem ordinaryTrace (path : Prefix image h cut s t n) (run : Steps image s n c t) :
    TracePrefix h cut s t n [] := by
  have eq := congrArg Prod.fst (path 0)
  rw [Nat.zero_add] at eq
  change Canon.E image cut h s n = t at eq
  intro k
  have out := (Canon.calls_split (im := image) (cut := cut) (h := h) n s k).1
  rw [eq,Nat.add_comm n k,emptyAtCut run] at out
  exact out

structure SameCall (h : Hash) (l : Layer) (s m t : MachineState) (n : ℕ) : Prop where
  path : Prefix image h (stop l) m t n
  trace : TracePrefix h (stop l) m t n []
  pc : t.pc = treePC l
  link : t.getReg .x1 = resultPC l
  stack : t.getReg .x2 = 0x18d0
  tree : s.getReg .x11 = t.getReg .x11
  seed : seedWords s = seedWords t
  pad : t.getMem 0x18f8 = 0

private theorem advanceCall (h : Hash) {m : MachineState} {prev : Layer}
    (pc : m.pc = afterReveal prev) (sp : m.getReg .x2 = 0x18d0)
    (next : (prev = .ht2 ∧ l = .ht1) ∨ (prev = .ht1 ∧ l = .ht0))
    (tree : s.getReg .x11 = m.getMem 4320 >>> shift l)
    (seed : seedWords s = seedWords m) :
    ∃ t, SameCall h l s m t 4 ∧ ∀ q, q ≠ 0x18f8 → t.getMem q = m.getMem q := by
  obtain ⟨t,steps,call,stack,keep⟩ := Attached.advance pc sp
  have cost : Attached.advanceCost prev = 4 := by
    rcases next with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  rw [cost] at steps
  have here : Direct.inside revealWindows m.pc := by rw [pc]; cases prev <;> decide
  have go : ¬ stop l m := by
    rw [stop,pc]
    rcases next with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have preRun : Prefix image h (stop l) m t 4 :=
    PathWindow.reveal_prefix (fun _ hi => PathWindow.avoid hi l) here go steps
  have toTree : Attached.TreeCall l (shift l) m t := by
    rcases next with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact call
  obtain ⟨atPc,link,index,pad⟩ := toTree
  refine ⟨t,⟨preRun,ordinaryTrace preRun (Direct.transport reveal_valid here steps),
    atPc,link,stack,tree.trans index.symm,?_,pad⟩,keep⟩
  rw [seed,seedWords,seedWords,keep 24 (by decide),keep 16 (by decide)]

theorem Entry.revealCall (entry : Entry x d w l y u s) (h : Hash) (lower : l ≠ .ht2)
    (which : p = baseAt x.p l ∨ p = chosenAt x.p l) :
    ∃ t, SameCall h l s (start x.v p y l) t 4 ∧
      ∀ q, q ≠ 0x18f8 → t.getMem q = (start x.v p y l).getMem q := by
  have low (q : Word) (hq : q.toNat < 0x18f0) :
      (start x.v p y l).getMem q =
        (decode (pay x.v 0 (BitVec.ofNat 256 p.1.val) p)).getMem q := by
    cases l
    · rfl
    · exact install_low _ _ _ _ _ hq
    · exact install_low _ _ _ _ _ hq
  have tree : s.getReg .x11 = (start x.v p y l).getMem 4320 >>> shift l := by
    rw [low 4320 (by decide)]
    exact entry.treeWord which
  have seed : seedWords s = seedWords (start x.v p y l) := by
    rw [entry.seed p,seedWords,seedWords,low 24 (by decide),low 16 (by decide)]
  cases l with
  | ht2 => exact (lower rfl).elim
  | ht1 => exact advanceCall h (prev := .ht2) rfl rfl (.inl ⟨rfl,rfl⟩) tree seed
  | ht0 => exact advanceCall h (prev := .ht1) rfl rfl (.inr ⟨rfl,rfl⟩) tree seed

theorem SameCall.build {m : MachineState} (call : SameCall h l s m t n)
    (entry : Entry x d w l y u s) (a : Uniform2752.Reuse.Mask.Addr) :
    ∃ b z qs I, Builder h l s b qs ∧ Builder h l t z qs ∧
      (∀ q ∈ qs, permitted a q) ∧ Shared l I b ∧ Shared l I z ∧
      ∃ i, Prefix image h (stop l) m z (n+(4+i)) ∧
        TracePrefix h (stop l) m z (n+(4+i)) qs ∧ i ≤ leafSteps l := by
  obtain ⟨b,z,qs,I,left,right,allowed,lhs,rhs⟩ := builders a h entry.req.pc call.pc
    entry.req.base call.stack entry.req.link call.link call.tree call.seed
  obtain ⟨i,path,tr,lim⟩ := right.path
  exact ⟨b,z,qs,I,left,right,allowed,lhs,rhs,i,call.path.trans path,call.trace.trans tr,lim⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Issue (Prefix TracePrefix)
private def walkImage : Image :=
  ⟨(((image.code.set 858 0).set 267 0).set 219 0),image.data⟩

private theorem walkCode : HT3.WalkCode walkImage :=
  ⟨ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl,
   ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl⟩

private theorem fetchWalk {s : MachineState} {op : Instruction} (read : fetch walkImage s = some op) :
    ¬ stop .ht2 s ∧ fetch image s = some op := by
  unfold fetch at read ⊢
  by_cases ok : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0
  · rw [if_pos ok] at read ⊢
    let i := (s.pc.toNat - 0x1000) / 4
    have outside : i ≠ 858 ∧ i ≠ 267 ∧ i ≠ 219 := by
      have invalid (j : ℕ) (hit : j = 858 ∨ j = 267 ∨ j = 219) :
          (match walkImage.code[j]? with
          | some w => decodeInstruction w
          | none => none) = none := by
        rcases hit with rfl|rfl|rfl <;> rfl
      by_contra bad
      have fail := invalid i (by omega)
      have badRead : some op = none := read.symm.trans fail
      cases badRead
    obtain ⟨a,b,c⟩ := outside
    constructor
    · rintro (e|e|e) <;> unfold i at a b c <;> rw [e] at a b c
      · exact a rfl
      · exact b rfl
      · exact c rfl
    · change (match (((image.code.set 858 0).set 267 0).set 219 0)[i]? with
        | some w => decodeInstruction w
        | none => none) = some op at read
      rw [List.getElem?_set_ne (Ne.symm c),List.getElem?_set_ne (Ne.symm b),
        List.getElem?_set_ne (Ne.symm a)] at read
      exact read
  · rw [if_neg ok] at read
    contradiction

private theorem transportWalk (h : Hash) {s t : MachineState} {n c : ℕ}
    (run : Steps walkImage s n c t) :
    Steps image s n c t ∧ Prefix image h (stop .ht2) s t n := by
  induction run with
  | refl => exact ⟨.refl _,.refl⟩
  | @step s u t i n c op step tail ih =>
    obtain ⟨go,same⟩ := fetchWalk op
    exact ⟨.step same step ih.1,by rw [Nat.add_comm n 1]; exact (Prefix.ordinary go same step).trans ih.2⟩

theorem topWalk (h : Hash) {s : MachineState} {r : ℕ}
    (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (row : s.getMem 4352 = HT3.word r) (path : s.getMem 0x1908 = 0x710e0)
    (heap : HT3.Children s) (table : HT3.Table s) :
    ∃ t n c, Steps image s n c t ∧ Prefix image h (stop .ht2) s t n ∧
      TracePrefix h (stop .ht2) s t n [] ∧ n ≤ 5523 ∧ c ≤ 5634 ∧
      HT3.Output r s t ∧ HT3.PathFrame s t := by
  obtain ⟨t,n,c,run,ln,lc,out,fr⟩ :=
    HT3.to_ht2_framed_of_code walkCode pc base hr row path heap table
  obtain ⟨steps,pre⟩ := transportWalk h run
  exact ⟨t,n,c,steps,pre,ordinaryTrace pre steps,ln,lc,out,fr⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Uniform2752.Digest (Place)
open LowerLeaf (seedWords)
theorem Paid.savedPath (x : Paid) : SavedPath.Data x.tree x.v := by
  obtain ⟨frame,room,_,_⟩ := x.returned.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  have start := LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid
  unfold Paid.v
  rw [start]
  apply frame.path.transfer
  intro q hq
  unfold SavedPath.region at hq
  exact LogCap.first_mem _ q (by omega)

theorem Paid.topData (x : Paid) (p : Place) (y : ℕ) :
    SavedPath.Data x.tree (start x.v p y .ht2) := by
  let a := BitVec.ofNat 256 p.1.val
  apply x.savedPath.transfer
  intro q hq
  unfold SavedPath.region at hq
  change (decode (pay x.v 0 a p)).getMem q = _
  refine (Stores.attached_frame' (t := pay x.v 0 a p) rfl rfl
    (paid_decode x.v 0 a p).1 q ?_).trans ?_
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e|e|e|e|e) <;> rw [e] at hq <;> exact absurd hq (by decide)
  · simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hq (by decide))]

variable {x : Paid} {s d w u : MachineState} {y : ℕ} {p : Place}

theorem Entry.topCall (entry : Entry x d w .ht2 y u s) (h : Hash)
    (which : p = baseAt x.p .ht2 ∨ p = chosenAt x.p .ht2) :
    let m := start x.v p y .ht2
    ∃ t n c, SameCall h .ht2 s m t n ∧ n ≤ 5523 ∧ c ≤ 5634 ∧
      Steps image m n c t ∧ HT3.Output p.2.2.2.val m t ∧ HT3.PathFrame m t := by
  intro m
  have data := x.topData p y
  have coords := Stores.A5.synthetic x.v p
  obtain ⟨t,n,c,steps,pre,trace,ln,lc,out,fr⟩ := topWalk h (s := m)
    (paid_decode x.v 0 (BitVec.ofNat 256 p.1.val) p).2 rfl p.2.2.2.isLt
    coords.row coords.cursor data.children data.table.top
  refine ⟨t,n,c,⟨pre,trace,out.pc,out.link,out.base,(entry.treeWord which).trans out.index.symm,
    ?_,out.pad⟩,ln,lc,steps,out,fr⟩
  have seed : seedWords s = seedWords m := entry.seed p
  rw [seed,seedWords,seedWords,out.frame 24 (by unfold HT3.Protected; decide),
    out.frame 16 (by unfold HT3.Protected; decide)]
end

section
open Uniform2752.Digest (Place)
theorem Paid.hasCounts (x : Paid) : LogCap.HasCounts x.v := by
  obtain ⟨frame,room,_,_⟩ := x.returned.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  have start := LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid
  unfold Paid.v
  rw [start]
  apply allCounts.preserve frame.counts
  intro q hq
  have := hq.bounds
  exact LogCap.first_mem _ q (by omega)

theorem savedLabel {tree s t : MachineState} (left : SavedPath.Data tree s)
    (right : SavedPath.Data tree t) {r : ℕ} (hr : r < 412) :
    HT3.label s r = HT3.label t r := by
  obtain ⟨lo,hi⟩ := HT3.sibling_bounds hr (Nat.zero_le _)
  have a := left.saved _ lo hi
  have b := right.saved _ lo hi
  let q := Signer.SaveTop.slot (HT3.sibling r 0)
  change HT3.value (s.getMem q) (s.getMem (q+8)) =
    HT3.value (t.getMem q) (t.getMem (q+8))
  unfold q
  rw [a.low,a.high,b.low,b.high]

theorem Entry.topTarget {x : Paid} {s t d w u : MachineState} {y : ℕ} {p : Place}
    (entry : Entry x d w .ht2 y u s) (launch : Launch x d w)
    (which : p = baseAt x.p .ht2 ∨ p = chosenAt x.p .ht2)
    (out : HT3.Output p.2.2.2.val (start x.v p y .ht2) t) :
    t.getMem 0x18f0 = s.getMem 0x18f0 := by
  have atTop : s = w := entry.prior
  have row : p.2.2.2.val = x.p.2.2.2.val := by rcases which with rfl|rfl <;> rfl
  have physical := launch.hit.saved x.scan.carry.path
  have label := savedLabel (x.topData p y) physical x.p.2.2.2.isLt
  rw [atTop,out.target,launch.top.target,row,label]
end

#print axioms Entry.topTarget
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
