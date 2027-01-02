import SignRingLaunch2752

/-! Commit the three limbs at the current row pointer, then advance
through the columns of that row. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {s t : MachineState}

def width (d j : Nat) := min (2^(d+j+1)) 2049
def buffer (j : Nat) := if j%2 = 1 then 0xa8000 else 0xb8020
def addr (j : Nat) := w (5184+8*j)
def slot (j : Nat) := w (8224+32*j)
def factor (j : Nat) := w (j*2^26 + 256)
def degree (s : MachineState) (j : Nat) :=
  if j = 45 then 35 else (extractByte (s.getMem (addr j)) 5).toNat

variable {d j i n : Nat}

theorem width_pos (d j : Nat) : 0 < width d j := lt_min (by positivity) (by decide)
theorem width_max (d j : Nat) : width d j ≤ 2049 := min_le_right _ _
theorem buffer_ok (j : Nat) : Buffer (w (buffer j)) := by
  unfold buffer
  split <;> unfold Buffer <;> decide

theorem Frame.degree_eq (f : Frame s t) (hj : j ≤ 45) : degree t j = degree s j := by
  have out : Safe (addr j) := by
    right; right; right; left
    simp only [addr,w,BitVec.toNat_ofNat]
    omega
  rw [degree,degree,f _ out]

structure Fixed (d j : Nat) (s : MachineState) : Prop where
  state : s.getReg .x2 = 0x18d0
  port : Port s
  pointer : s.getReg .x8 = addr j
  row : s.getReg .x9 = w j
  src : s.getReg .x19 = w (buffer (j+1))
  limit : s.getReg .x23 = 2049
  path : s.getReg .x30 = slot j
  height : (s.getMem 4376).toNat = d
  lo : 4 ≤ d
  hi : d ≤ 6

structure Start (d j : Nat) (s : MachineState) : Prop extends Fixed d j s where
  dst : s.getReg .x20 = w (buffer j)

structure Site (d j i n : Nat) (s : MachineState) : Prop extends Fixed d j s where
  dst : s.getReg .x20 = w (buffer j+32*i)
  count : s.getReg .x21 = w (width d j)
  index : s.getReg .x22 = w i
  base : s.getReg .x27 = factor j
  choice : if s.getReg .x31 = 0 then s.getReg .x24 = w (256*n) else n = 35
  bound : n ≤ 255

theorem Site.keep (r : Site d j i n s) (f : Hold s t) : Site d j i n t := by
  refine ⟨⟨(f.reg _ (by decide)).trans r.state,f.port r.port,
    (f.reg _ (by decide)).trans r.pointer,(f.reg _ (by decide)).trans r.row,
    (f.reg _ (by decide)).trans r.src,(f.reg _ (by decide)).trans r.limit,
    (f.reg _ (by decide)).trans r.path,?_,r.lo,r.hi⟩,
    (f.reg _ (by decide)).trans r.dst,(f.reg _ (by decide)).trans r.count,
    (f.reg _ (by decide)).trans r.index,(f.reg _ (by decide)).trans r.base,?_,r.bound⟩
  · rw [f.mem _ (by decide),r.height]
  · rw [f.reg _ (by decide),f.reg _ (by decide)]; exact r.choice

abbrev save.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x22) (.c 1#64))
  ⟨⟨{ RegFile.init with r20 := (.bin .add (.reg .x20) (.c 32#64)), r22 := e0 }, [(⟨(some (.reg .x20)), 16#64⟩, (.reg .x15)), (⟨(some (.reg .x20)), 8#64⟩, (.reg .x14)), (⟨(some (.reg .x20)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x20)), 16#64⟩ 8, .valid ⟨(some (.reg .x20)), 8#64⟩ 8, .valid ⟨(some (.reg .x20)), 0#64⟩ 8]⟩, (.ite .ltu e0 (.reg .x21) (.c 0x6afc#64) (.c 0x6cd4#64)), .branch, 6, 6⟩
theorem save : (symRun {} (part 203 6) (pc 203) 6) = some save.res := by rfl

theorem commit (hp : s.pc = pc 203) (r : Site d j i n s) (hi : i < width d j) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = (if i+1 < width d j then pc 91 else pc 209) ∧
      Site d j (i+1) n t ∧ Frame s t ∧
      ∀ off ∈ [0,8,16], t.getMem (s.getReg .x20 + off) =
        if off = 0 then s.getReg .x13 else if off = 8 then s.getReg .x14 else s.getReg .x15 := by
  have bound := width_max d j
  have room : Room (s.getReg .x20) := by
    rw [r.dst,show buffer j + 32*i = buffer j + i*2^5 by omega,← w_add,← w_shl]
    exact (buffer_ok j).room (by omega)
  have a := symRun_sound save (here 203 6 (by decide)) s hp (by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' first | apply And.intro | exact room.valid _ (by decide) (by decide))
  let t := save.res.toState s
  have f : Frame s t := by
    intro z hz
    apply memEval_frame
    simp only [save.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval] at hz <;> exact room.excluded _ (by decide) hz
  refine ⟨_,a,?_,⟨⟨r.state,⟨r.port.mode,r.port.input,r.port.len,r.port.output⟩,
    r.pointer,r.row,r.src,r.limit,r.path,?_,r.lo,r.hi⟩,?_,r.count,?_,r.base,r.choice,r.bound⟩,f,?_⟩
  · change (if (s.getReg .x22 + 1#64).ult (s.getReg .x21) then pc 91 else pc 209) = _
    simp only [r.index,r.count,w,BitVec.ult,BitVec.toNat_add,BitVec.toNat_ofNat,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · rw [f _ (by decide),r.height]
  · change s.getReg .x20 + w 32 = _
    rw [r.dst,w_add,show buffer j + 32*i + 32 = buffer j + 32*(i+1) by omega]
  · change s.getReg .x22 + w 1 = _
    rw [r.index,w_add]
  · intro off hx
    change (if s.getReg .x20 + off = s.getReg .x20 + 16 then s.getReg .x15 else
      if s.getReg .x20 + off = s.getReg .x20 + 8 then s.getReg .x14 else
      if s.getReg .x20 + off = s.getReg .x20 + 0 then s.getReg .x13 else
      s.getMem (s.getReg .x20 + off)) = _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [add_right_inj] <;> simp

theorem column (h : Hash) (hp : s.pc = pc 91) (r : Site d j i n s)
    (hj : j ≤ 45) (hi : i < width d j) :
    ∃ t, Run h s t (1+n) ∧ t.pc = (if i+1 < width d j then pc 91 else pc 209) ∧
      Site d j (i+1) n t ∧ Frame s t := by
  have sm : i < 2049 := lt_of_lt_of_le hi (width_max d j)
  have src : Buffer (s.getReg .x19) := by rw [r.src]; exact buffer_ok _
  have ok : Room (s.getReg .x30) := by
    rw [r.path]
    simp only [Room,slot,w,BitVec.toNat_ofNat]
    omega
  have start : (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 =
      w (i*2^14 + (j*2^26 + 256)) := by rw [r.index,r.base,factor,w_shl,w_add]
  obtain ⟨u,a,pu,f⟩ := body h hp r.port r.limit src ok sm r.index start
    (n:=n) (by have := r.bound; omega) r.choice
  obtain ⟨t,b,pt,g,mem,_⟩ := commit pu (r.keep f) hi
  exact ⟨t,a.trans (.steps b),pt,g,f.mem.trans mem⟩

theorem columns (h : Hash) (hj : j ≤ 45) (r : Site d j i n s)
    (hp : s.pc = if i < width d j then pc 91 else pc 209) (k : Nat)
    (endAt : i+k = width d j) :
    ∃ t, Run h s t (k*(1+n)) ∧ t.pc = pc 209 ∧ Site d j (width d j) n t ∧ Frame s t := by
  induction k generalizing i s with
  | zero =>
    rw [Nat.add_zero] at endAt
    subst i
    rw [if_neg (by omega)] at hp
    rw [Nat.zero_mul]
    exact ⟨_,.steps (Steps.refl _),hp,r,fun _ _ => rfl⟩
  | succ k ih =>
    have lt : i < width d j := by omega
    obtain ⟨u,a,pu,f,mem⟩ := column h (hp.trans (if_pos lt)) r hj lt
    obtain ⟨t,b,pt,g,out⟩ := ih f pu (by omega)
    rw [Nat.succ_mul,Nat.add_comm]
    exact ⟨_,a.trans b,pt,g,mem.trans out⟩

#print axioms commit
#print axioms column
#print axioms columns
end Alias29.U2752.Signer.Scan.RingRows
