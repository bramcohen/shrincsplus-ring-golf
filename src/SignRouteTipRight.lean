import SignRouteTipCross

/-! The left insertion and STEP update spare the parent and sibling
fields used by the next descent. All bounds use the frame index. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (FreshTip cut addr lists seekPC leafIndex)
open TopSeek (word Kept AfterZero)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Layer} {j i : Nat} {r u s t z v y x m w f g b c d e q : MachineState}
  {h : Hash} {a : BitVec 256}
open LowerFrames (Header Descent)

def InstalledPair (s b : MachineState) (j : Nat) :=
  ∀ n, n = j ∨ n = 2*j+1 → ∀ off ∈ [0,8,16,32,40],
    b.getMem (addr n + off) = s.getMem (addr n + off)

theorem Crossed.installed (cr : Crossed l j a b c d) (before : InstalledPair s b j) :
    InstalledPair s d j := by
  intro n pick off ho
  have low := cr.pair.lo
  have size := cr.pair.hi.trans_le (LowerFrames.count_le l)
  have lo := (LowerFrames.list_span cr.pair.left.le).1
  have lim : off.toNat < 64 ∧ off.toNat ≠ 24 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl <;> decide
  have p := LowerFrames.addr_nat (j := j) (by omega)
  have left := LowerFrames.addr_nat (j := 2*j) (by omega)
  have cur := LowerFrames.addr_nat (j := n) (by omega)
  unfold LowerFrames.base at p left cur
  have added : (addr n + off).toNat = (addr n).toNat + off.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have step : (addr j + 24).toNat = (addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by change (addr j).toNat + 24 < 2^64; omega)]
    rfl
  refine (cr.keep _ ?_ ?_ (.inl (by omega))).trans (before n pick off ho)
  all_goals intro eq; rw [eq] at added; omega

private theorem InstalledPair.read (mem : InstalledPair s d j)
    (n : Nat) (pick : n = j ∨ n = 2*j+1) (off : Nat) (ho : off ∈ [4,8,16]) :
    word d (addr n) off = word s (addr n) off := by
  rw [word,word,mem _ pick]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;> decide

private theorem Siblings.link (pair : Siblings l j) :
    ((if j < LowerFrames.count l / 2 then (LowerFrames.w j <<< (7 : Nat)) + 0x92000
      else 0).truncate 32).zeroExtend 64 = addr (2*j) := by
  have size := pair.hi.trans_le (LowerFrames.count_le l)
  rw [if_pos pair.inner]
  apply BitVec.eq_of_toNat_eq
  rw [LowerFrames.addr_nat (by omega),LowerFrames.base,BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bv_ofNat_toNat_of_lt (by omega),
    show (0x92000 : Word).toNat = 0x92000 from rfl]
  omega

theorem Crossed.path (cr : Crossed l j a b c d) (ready : LowerFrames.Ready l u s)
    (mem : InstalledPair s d j) (root : b.getReg .x6 = 0x92040) :
    Descent d (addr j) 1 (addr (2*j+1)) := by
  have pair := cr.pair
  have lo := pair.lo
  have size := pair.hi.trans_le (LowerFrames.count_le l)
  have tip : LowerFrames.count l / 2 ≤ 2*j+1 := Nat.le_succ_of_le pair.tips
  have top : Header d (addr j) (addr (2*j)) :=
    Header.installed ready lo pair.parent pair.link (mem.read _ (.inl rfl))
  have right : Header d (addr (2*j+1)) 0 :=
    Header.installed ready (by omega) pair.hi (by rw [if_neg (by omega)]; rfl)
      (mem.read _ (.inr rfl))
  have stable := (cr.draw.regs .x6 (by decide)).trans ((cr.saved.regs _ (by decide)).trans root)
  have nr (n : Nat) (hn : 2 ≤ n) (hi : n ≤ 1984) : addr n ≠ d.getReg .x6 := by
    intro eq
    have h := LowerFrames.addr_nat hi
    rw [eq,stable,show (0x92040 : Word).toNat = 0x92040 from rfl,LowerFrames.base] at h
    omega
  refine .draw (y := addr (2*j+1)) (nr _ lo (by omega)) top ?_ cr.draw.cursor ?_
    (.tip (nr _ (by omega) (by omega)) right)
  · intro eq
    have h := LowerFrames.addr_nat (j := 2*j) (by omega)
    rw [eq,show (0 : Word).toNat = 0 from rfl,LowerFrames.base] at h
    omega
  · rw [cr.draw.step,show TopSeek.offset 1 = 64 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,LowerFrames.addr_nat (by omega),LowerFrames.addr_nat (by omega),
      show (64 : Word).toNat = 64 from rfl]
    unfold LowerFrames.base
    omega

theorem Crossed.next (cr : Crossed l j a b c d) (ready : LowerFrames.Ready l u s)
    (before : InstalledPair s b j) (root : b.getReg .x6 = 0x92040)
    (empty : Vacant l (addr (2*j)) (lists l (2*j)) a b) :
    ∃ e, Steps image d 24 24 e ∧ Kept d e ∧ FreshTip l e (2*j+1) (leafIndex l (2*j+1)) := by
  have mem := cr.installed before
  have path := cr.path ready mem root
  have reg (x : Reg) (h : x ∉ TopSeek.scratch) (k : x ∉ [.x8,.x9,.x16,.x19]) :=
    (cr.draw.regs _ h).trans (cr.saved.regs _ k)
  have ports : TopHash.Ports d :=
    ⟨(reg _ (by decide) (by decide)).trans empty.parsed.mode,
      (reg _ (by decide) (by decide)).trans empty.parsed.src,
      (reg _ (by decide) (by decide)).trans empty.parsed.len,
      (reg _ (by decide) (by decide)).trans empty.parsed.dst,
      (reg _ (by decide) (by decide)).trans empty.parsed.radix⟩
  apply path.fresh cr.pc cr.draw.frame cr.draw.mode ports ready
    (Nat.le_succ_of_le cr.pair.tips) cr.pair.hi
  intro off ho
  apply mem _ (.inr rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho ⊢
  tauto

#print axioms Crossed.installed
#print axioms Crossed.path
#print axioms Crossed.next
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
