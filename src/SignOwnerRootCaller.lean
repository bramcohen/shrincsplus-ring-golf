import SignOwnerRootProgress
import OwnerLoopFull2752

/-! The last nonroot owner batch supplies the root's left list.
Reused records and freshly allocated records are both eight-byte
aligned. Filtering removes entries without changing their addresses. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items Valid w small survivors word_read)
open TopSeek (loc)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

variable {s t : MachineState} {h : Tree} {g : HT3.Loop.Layout} {q : Hash}
  {xs ys : Items} {p m r n k i j fuel blocks cycles : Nat} {b : Word}

private def Aligned (xs : Items) := ∀ x ∈ xs.map Prod.fst, x % 8 = 0

private theorem action_aligned (a : TopBatch.Next.Action g s xs i j ys k)
    (base : g.a % 8 = 0) (ok : Aligned xs) : Aligned ys := by
  cases a with
  | reuse =>
    intro x hx
    simp only [TopBatch.Next.extend,TopBatch.singleton,List.map_append,List.map_cons,
      List.map_nil,List.mem_append,List.mem_singleton] at hx
    rcases hx with keep|eq
    · exact ok x keep
    · omega
  | _ => exact ok

private theorem history_aligned (tr : OwnerLoop.History q b r g p m n fuel s xs t ys blocks cycles)
    (base : g.a % 8 = 0) (ok : Aligned xs) : Aligned ys := by
  induction tr with
  | finish => exact ok
  | turn _ _ _ act _ _ _ _ ih => exact ih (action_aligned act base ok)
  | insert _ _ _ _ _ _ _ _ ih =>
    apply ih
    intro x hx
    rw [HT3.Loop.refresh_pointers,List.mem_append,List.mem_singleton] at hx
    rcases hx with keep|eq
    · exact ok x keep
    · omega

private theorem survivor {x : Nat} (hx : x ∈ survivors xs) : (x,0) ∈ xs := by
  induction xs with
  | nil => simp [survivors] at hx
  | cons y ys ih =>
    obtain ⟨ptr,flag⟩ := y
    rw [survivors] at hx
    by_cases zero : flag = 0
    · rw [if_pos zero,List.mem_cons] at hx
      rcases hx with rfl|tail
      · exact List.mem_cons.mpr (.inl (by rw [zero]))
      · exact List.mem_cons.mpr (.inr (ih tail))
    · rw [if_neg zero] at hx
      exact List.mem_cons.mpr (.inr (ih hx))

private theorem output_slot {zs : List Nat} {d x : Nat} (out : TopBatch.Output t d zs)
    (al : d % 4 = 0) (lo : d ≤ x) (hi : x < d+4*zs.length) (ok : x % 4 = 0) :
    TopBatch.read t x ∈ zs := by
  induction zs generalizing d with
  | nil => simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hi; omega
  | cons z zs ih =>
    obtain ⟨head,tail⟩ := out
    rw [List.length_cons] at hi
    by_cases eq : x = d
    · exact List.mem_cons.mpr (.inl (eq.symm ▸ head))
    · exact List.mem_cons.mpr (.inr (ih tail (by omega) (by omega) (by omega)))

/-- The filtered output of either root child yields a readable range
without assuming the returned list is valid. -/
theorem produced (out : OwnerLoop.Batch q b r g p m s t ys blocks cycles)
    (al : g.a % 8 = 0) (low : 0x104000 ≤ g.a) (high : g.d ≤ 0x800000) :
    Suffix t (w g.d) (w (g.d+4*(survivors ys).length)) (survivors ys).length := by
  have bound := g.array.2
  have room := g.slots.2
  have len := out.size
  have retained := TopBatch.survivors_length ys
  have left := small (n := g.d) (by omega)
  have right := small (n := g.d+4*(survivors ys).length) (by omega)
  refine ⟨by omega,⟨by rw [left]; exact g.array.1,by unfold MEMORY_BYTES; omega⟩,by omega,?_⟩
  intro z lo hi ok
  have mem := output_slot (x := z.toNat) out.output g.array.1 (by omega) (by omega) ok
  have pair := survivor mem
  obtain ⟨min,_,max,_⟩ := out.current _ _ pair
  obtain ⟨_,_,_,hist,_⟩ := out.trace
  have aligned := history_aligned hist al (by intro x hx; simp at hx)
  have addr := aligned (TopBatch.read t z.toNat) (List.mem_map.mpr ⟨_,pair,rfl⟩)
  have wz : w z.toNat = z := by rw [w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [← wz,word_read]
  unfold Entry
  rw [small (by omega)]
  omega

/-- Layout of the final internal frame at the start of full. The
right child has already emitted its list farther up in memory. -/
structure Last (h : Tree) (g : HT3.Loop.Layout) (p m r : Nat) (s : MachineState) : Prop where
  pc : s.pc = loc h.seek (90+60)
  input : HT3.Loop.Input g p m s
  left : g.f = 0x101080
  root : s.getReg .x6 = 0x101040
  child : TopBatch.read s (0x101040+16) = 0x101080
  low : 0x104000 ≤ g.a
  high : g.d ≤ 0x800000
  later : g.d+4*g.cap ≤ (first s).toNat
  right : Suffix s (first s) (limit s) r

theorem Last.start (witness : Last h g p m r s)
    (out : OwnerLoop.Batch q h.seek 90 g p m s t ys blocks cycles) :
    Start h t (survivors ys).length r := by
  have frame := witness.left
  have low := witness.low
  have root := (out.regs .x6 (by decide)).trans witness.root
  have before (z : Nat) (al : z % 4 = 0) (lo : 0x101000 ≤ z)
      (hi : z < g.a) (e : z ≠ g.f+4) (d : z ≠ g.f+44) (u : z ≠ g.f+52) :
      TopBatch.read t z = TopBatch.read s z :=
    out.unchanged z ⟨al,by have := g.slots.2; have := witness.high; omega⟩
      (by omega) e d u (.inl hi)
  have head : w (g.f-64) = t.getReg .x6 := by rw [frame,root]; rfl
  have eq : TopBatch.read t (g.f+48) = g.d :=
    (before (g.f+48) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      witness.input.out
  have colStart : first t = first s := by
    change TopCombine.read t (w (0x101080+112)) = TopCombine.read s (w (0x101080+112))
    rw [word_read,word_read,before (0x101080+112) (by decide) (by decide) (by omega) (by omega)
      (by omega) (by omega)]
  have colEnd : limit t = limit s := by
    change TopCombine.read t (w (0x101080+116)) = TopCombine.read s (w (0x101080+116))
    rw [word_read,word_read,before (0x101080+116) (by decide) (by decide) (by omega) (by omega)
      (by omega) (by omega)]
  refine ⟨out.pc.trans ((if_pos head).trans (OwnerMatched.shift 79).symm),
    out.cursor.trans (head.trans root),root,?_,?_,?_⟩
  · change TopCombine.read t (w (0x101040+16)) = _
    rw [word_read,before (0x101040+16) (by decide) (by decide) (by omega) (by omega) (by omega)
      (by omega),witness.child]; rfl
  · change Suffix t (TopCombine.read t (w (0x101080+48)))
      (TopCombine.read t (w (0x101080+52))) _
    rw [word_read,word_read,← frame,eq,out.used]
    exact produced out witness.input.aligned.2 witness.low witness.high
  · rw [colStart,colEnd]
    obtain ⟨lo,space,last,valid⟩ := witness.right
    refine ⟨lo,space,last,?_⟩
    intro z l u a
    have upper := space.2
    unfold MEMORY_BYTES at upper
    have later := witness.later
    have read := out.unchanged z.toNat ⟨a,by have := space.1; omega⟩
      (by omega) (by omega) (by omega) (by omega) (.inr (by omega))
    have wz : w z.toNat = z := by rw [w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [← wz,word_read,read,← word_read,wz]
    exact valid _ l u a

theorem ready (witness : Last h g p m r s) (hash : Hash) :
    ∃ t ys blocks cycles, Run hash s t blocks ∧
      OwnerLoop.Batch hash h.seek 90 g p m s t ys blocks cycles ∧
      Start h t (survivors ys).length r ∧ Ready h t := by
  obtain ⟨u,list,b,c,path,out⟩ := OwnerLoop.full hash (Callback.batch_site h)
    witness.pc witness.input
  have start := witness.start out
  exact ⟨u,list,b,c,path.replay (R := Run hash) Run.steps Run.hash Run.trans,out,start,.start start⟩

private theorem join_word {a b : Word}
    (lo : (extractWord32 a 0).toNat = (extractWord32 b 0).toNat)
    (hi : (extractWord32 a 1).toNat = (extractWord32 b 1).toNat) : a = b := by
  apply BitVec.eq_of_toNat_eq
  simp [extractWord32,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at lo hi
  have := a.isLt
  have := b.isLt
  omega

/-- Reassemble protected doublewords on both sides of the active batch. -/
theorem Last.aligned (witness : Last h g p m r s)
    (out : OwnerLoop.Batch q h.seek 90 g p m s t ys blocks cycles)
    (z : Nat) (al : z % 8 = 0) (hi : z+8 ≤ 2^24)
    (keep : z < 0x2000 ∨ (0x2060 ≤ z ∧ z < 0x101000) ∨ g.d+4*g.cap ≤ z) :
    t.getMem (w z) = s.getMem (w z) := by
  have frame := witness.left
  have low := witness.low
  have sep := g.slots.2
  have l := out.unchanged z ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have u := out.unchanged (z+4) ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have sz := small (n := z) (by omega)
  have sx := small (n := z+4) (by omega)
  have a : alignToDword (w z) = w z := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,sz,al,Nat.sub_zero]
  have d : alignToDword (w (z+4)) = w z := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,sx,sz]; omega
  simp only [TopBatch.read,MachineState.getWord32,byteOffset_eq,a,d,sz,sx,al,
    show (z+4)%8 = 4 by omega] at l u
  exact join_word l u

theorem Last.word (witness : Last h g p m r s)
    (out : OwnerLoop.Batch q h.seek 90 g p m s t ys blocks cycles)
    (z : Nat) (al : z % 8 = 0) (lo : 0x2060 ≤ z) (hi : z+8 ≤ 0x101000) :
    t.getMem (w z) = s.getMem (w z) :=
  witness.aligned out z al (by omega) (by omega)

theorem Last.control (witness : Last h g p m r s)
    (out : OwnerLoop.Batch q h.seek 90 g p m s t ys blocks cycles)
    (ctrl : Control h s) : Control h t ∧ count t = count s := by
  refine ⟨⟨(out.regs _ (by decide)).trans ctrl.ctrl,
    (witness.word out 0x100000 (by decide) (by decide) (by decide)).trans ctrl.link,
    (out.regs _ (by decide)).trans ctrl.state,?_⟩,?_⟩
  · intro i il j jl
    change (t.getMem (w (0x28200+i*8192+j*8))).toNat = _
    rw [witness.word out _ (by omega) (by omega) (by omega)]
    exact ctrl.table i il j jl
  · change extractWord32 (t.getMem (w 0x100010)) 0 = _
    rw [witness.word out 0x100010 (by decide) (by decide) (by decide)]; rfl

/-- Run the last child, root search and all remaining offers through
the owner return. Internal insertions and callback queries are counted
separately. -/
theorem from_child (witness : Last h g p m r s) (ctrl : Control h s) (hash : Hash) :
    ∃ u t insertions offers, Run hash s u insertions ∧ Run hash u t offers ∧
      Run hash s t (insertions+offers) ∧ insertions ≤ g.cap ∧
      (count t).toNat + offers = (count s).toNat ∧
      (Callback.Back h t 0 ∨ Callback.Back h t 4 ∨ Callback.Back h t 1) := by
  obtain ⟨u,_,ins,_,pre,out,_,start⟩ := ready witness hash
  obtain ⟨ctl,budget⟩ := witness.control out ctrl
  obtain ⟨t,offers,tail,debit,_,back⟩ := finish start ctl hash
  exact ⟨u,t,ins,offers,pre,tail,pre.trans tail,out.count,
    debit.trans (congrArg BitVec.toNat budget),back⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
