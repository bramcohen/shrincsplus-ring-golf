import HT3LoopFull2752

/-! A new record holds both selected child addresses. No earlier link
word can be affected by the twin scan, END update or pointer append. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopCombine (loc)
open TopHash (start slot)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1650000

variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}

private theorem retained (h : Matched.Table s n m) (out : Matched.Inserted b s t a n m)
    (lt : k < n) :
    t.getMem (Matched.old s k+16) = s.getMem (Matched.old s k+16) := by
  obtain ⟨v,f,done⟩ := out.scan
  obtain ⟨r,data,pos,e⟩ := f.saved
  obtain ⟨y,result,_,mem⟩ := done.scan
  have count := h.count
  have hi := h.space.dest.hi
  have lo := h.space.nodeFrame.lo
  have before := h.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  have width : (16 : Word).toNat = 16 := rfl
  have top : (24 : Word).toNat = 24 := rfl
  have addr : (Matched.old s k+16).toNat = (start s).toNat+32*k+16 := by
    rw [BitVec.toNat_add_of_lt (by omega),atOld,width]
  rw [mem _ (by rw [f.frame]; exact ne_of_apply_ne BitVec.toNat (by omega))]
  have orig : v.getMem (Matched.old s k+16) = s.getMem (Matched.old s k+16) := by
    rw [e.mem _ (by rw [pos]; omega),data.mem _ (.inr (by omega))]
  rcases result with ⟨_,_,same⟩ | ⟨l,live,_,_,_,mark⟩
  · rw [same,orig]
  have old := f.layout.slot_bound live
  rw [f.cursor] at old
  have newNe : Matched.old s k+16 ≠ slot s + 24 := by
    intro eq
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr
    omega
  have oldNe : Matched.old s k+16 ≠ TopTwins.slot v l + 24 := by
    intro eq
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr
    omega
  rw [mark,f.record,if_neg newNe,if_neg oldNe,orig]

private theorem append_old (h : Matched.Table s n m) (out : Matched.Appended b s t a n m)
    (apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat) (lt : k < n) :
    t.getMem (Matched.old s k+16) = s.getMem (Matched.old s k+16) := by
  obtain ⟨u,ins,_,saved⟩ := out.prior
  have count := h.count
  have hi := h.space.dest.hi
  have before := h.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  have width : (16 : Word).toNat = 16 := rfl
  let q := Matched.old s k+16
  have addr : q.toNat = (start s).toNat+32*k+16 := by
    unfold q
    rw [BitVec.toNat_add_of_lt (by omega),atOld,width]
  have field : q ≠ alignToDword (u.getReg .x4+52) := by
    intro eq
    rw [eq,alignToDword_toNat,ins.regs .x4 (by decide),
      BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 52 < 2^64; omega),
      show (52 : Word).toNat = 52 from rfl] at addr
    omega
  have arr : q ≠ alignToDword (TopCombine.used u) := by
    intro eq
    rw [eq,alignToDword_toNat,(ins.cursors h).1] at addr
    omega
  have same : t.getMem q = (TopCombine.inserted u (slot s)).getMem q := congrFun saved.mem q
  rw [TopCombine.inserted,WordMem.setWord32_eq,MachineState.getMem_setMem_ne field,
    WordMem.setWord32_eq,MachineState.getMem_setMem_ne arr] at same
  exact same.trans (retained h ins lt)

def linkWord (g : Layout) (k : Nat) := w (g.a+32*k)+16

theorem Live.append_links (live : Live g p m n s xs i j) (h : Bounds g p m)
    (out : Matched.Appended b s t a n m) :
    (∀ k < n, t.getMem (linkWord g k) = s.getMem (linkWord g k)) ∧
    extractWord32 (t.getMem (linkWord g n)) 0 = (s.getReg .x17).truncate 32 ∧
    extractWord32 (t.getMem (linkWord g n)) 1 = (s.getReg .x18).truncate 32 := by
  obtain ⟨table,pos,sep⟩ := live.table h
  have hi := g.array.2
  have apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat := by
    have := live.cur.valid.2
    rw [pos,live.cur.ready.position,small (by omega),small (by omega)]
    unfold TopBatch.Next.Layout.pos
    omega
  have record := (out.fields table apart).1
  have eq : linkWord g n = slot s+16 := by rw [linkWord,pos]
  refine ⟨?_,by rw [eq,record.left],by rw [eq,record.right]⟩
  intro k lt
  have first : start s = w g.a := by
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    rw [startRead s _ h.aligned.1 (by omega) live.cur.ready.ctl.frame,
      live.cur.ready.data.start]
  have addr : linkWord g k = Matched.old s k+16 := by
    rw [linkWord,Matched.old,first,bv_ofNat_add]
  rw [addr]
  exact append_old table out apart lt

#print axioms Live.append_links
end Alias29.U2752.HT3.Loop
