import Top2752ScanUseStep

/-! At the end of the lazy join, copy END to COMPLETE. This supplies
the combine layout on the updated memory, including the two child
output lists and the still empty parent output. -/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {im : Image} {b : Word} {s t u : MachineState} {T : Leaves} {P : Nat}
  {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat}
  {Lu Ru : List Nat}

/-- The parent and its two children immediately before the COMPLETE write. -/
structure CombineStart (T : Leaves) (P : Nat) (F le re : List Ent) (lx ly : Nat → Ent → Nat × Nat)
    (cx cy : Nat) (Lu Ru : List Nat) (s : MachineState) : Prop where
  lo : 2 ≤ P
  hi : P < 412
  frame : s.getReg .x4 = addr P
  mode : s.getReg .x7 = 1
  env : Env s T P
  node : Node s P F (joinLR P) (capAt P)
  used : half s (frameAt P 48) 1 = outAt P
  stop : half s (frameAt P 56) 0 = outAt P + 4 * capacity P
  kl : Kid s (2 * P) le lx cx Lu
  kr : Kid s (2 * P + 1) re ly cy Ru

theorem CombineStart.of_loop {K : Ch} (hP : 2 ≤ P) (hP2 : P < 412)
    (loop : LoopOutW b T P K u s F)
    (used : half s (frameAt P 48) 1 = outAt P)
    (stop : half s (frameAt P 56) 0 = outAt P + 4 * capacity P)
    (kl : Kid s (2 * P) le lx cx Lu) (kr : Kid s (2 * P + 1) re ly cy Ru) :
    CombineStart T P F le re lx ly cx cy Lu Ru s :=
  ⟨hP,hP2,loop.frame,loop.mode,loop.held.env,loop.held.node,used,stop,kl,kr⟩

theorem CombineStart.bound (a : CombineStart T P F le re lx ly cx cy Lu Ru s) :
    F.length ≤ capacity P :=
  a.node.bound.trans (capAt_le a.lo)

theorem combine_capacity (hP : 2 ≤ P) (hP2 : P < 412) : 0 < capacity P := by
  rw [capacity_eq hP,Uniform2752.Top.cap,if_pos hP2]
  unfold Uniform2752.Top.row
  split_ifs <;> decide

/-- Every disjoint dword survives the completion write. -/
theorem completion_mem (hP : P < 824)
    (mem : t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem)
    (p : Word) (far : p.toNat + 8 ≤ 0x92000 + 64 * P + 44 ∨
      0x92000 + 64 * P + 48 ≤ p.toNat) : t.getMem p = s.getMem p := by
  rw [getMem_of_mem mem,TopBatch.completed,
    TopBatch.mem_other _ _ ⟨by omega,by omega⟩ p far]

/-- COMPLETE shares its dword with the field at offset 40. -/
theorem completion_low (hP : P < 824)
    (mem : t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem) :
    half t (frameAt P 40) 0 = half s (frameAt P 40) 0 := by
  rw [← read_frame t hP (off := 40) (by decide) (by decide) 0 (by decide),
    ← read_frame s hP (off := 40) (by decide) (by decide) 0 (by decide),
    TopBatch.read_congr mem,TopBatch.completed,
    TopBatch.read_other _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)]

private theorem unchanged (hP : P < 824)
    (mem : t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem)
    {i off : Nat} (hi : i < 824) (ho : off < 64) (al : off % 8 = 0)
    (ne : i ≠ P ∨ off ≠ 40) : t.getMem (frameAt i off) = s.getMem (frameAt i off) := by
  have := frame_nat hi ho
  exact completion_mem hP mem _ (by omega)

private theorem keep_node (hP : P < 824)
    (mem : t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem)
    {j c : Nat} (hj : j < 824) (hc : c ≤ 2 * capacity j)
    (p : Word) (hp : Own j c p) : t.getMem p = s.getMem p := by
  have := own_far hj hc hp
  have := lists_lo' hj
  exact completion_mem hP mem p (by omega)

private theorem keep_child (hP : P < 824)
    (mem : t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem)
    {j : Nat} (hj : j < 824) (k : Kid s j le lx cx Lu) : Kid t j le lx cx Lu := by
  refine k.keep (keep_node hP mem hj k.cap)
    (unchanged hP mem hj (by decide) (by decide) (.inr (by decide))) ?_
  intro i hi
  obtain ⟨-,al,lo,limit,base⟩ := out_facts j hj
  have := k.size
  exact (TopBatch.read_congr mem _).trans
    (TopBatch.read_other _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega))

/-- Facts about parent and child memory after the COMPLETE write.
The bound on the parent now allows the combine's new records. -/
structure CombineStored (P : Nat) (F le re : List Ent) (lx ly : Nat → Ent → Nat × Nat)
    (cx cy : Nat) (Lu Ru : List Nat) (t : MachineState) : Prop where
  st : Static t P
  node : Node t P F (joinLR P) (2 * capacity P)
  head : Head t P F.length
  empty : TopBatch.read t (0x92000 + 64 * P + 52) = outAt P
  kl : Kid t (2 * P) le lx cx Lu
  kr : Kid t (2 * P + 1) re ly cy Ru

theorem CombineStart.left (a : CombineStart T P F le re lx ly cx cy Lu Ru s) :
    TopBatch.read s (0x92000 + 64 * P + 16) = 0x92000 + 128 * P := by
  have hi := a.hi
  have h := a.env.statics P (by have := a.lo; omega) le_rfl (by omega)
  rw [frame_read s (j := P) (off := 16) (by omega) (by decide) (by decide) 0
    (by decide) (by omega),h.left,if_pos hi,addr_nat' (by omega)]
  omega

theorem CombineStart.stored (a : CombineStart T P F le re lx ly cx cy Lu Ru s)
    (mem : t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem) :
    CombineStored P F le re lx ly cx cy Lu Ru t := by
  have lo := a.lo
  have hi := a.hi
  have P8 : P < 824 := by omega
  have st := a.env.statics P (by omega) le_rfl P8
  have same (off : Nat) (ho : off < 64) (al : off % 8 = 0) (ne : off ≠ 40) :=
    unchanged P8 mem (i := P) P8 ho al (.inr ne)
  have read (k : Nat) (hk : k % 4 = 0) (lt : k < 64) (ne : k ≠ 44) :
      TopBatch.read t (0x92000 + 64 * P + k) = TopBatch.read s (0x92000 + 64 * P + k) := by
    rw [TopBatch.read_congr mem,TopBatch.completed,
      TopBatch.read_other _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)]
  have fin : TopBatch.read s (0x92000 + 64 * P + 4) = (lists P).toNat + 32 * F.length := by
    rw [frame_read s P8 (off := 0) (by decide) (by decide) 1 (by decide) (by omega)]
    exact a.node.finish
  have wide : Node s P F (joinLR P) (2 * capacity P) :=
    { a.node with bound := by have := a.bound; omega }
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,node_congr (keep_node P8 mem P8 le_rfl) wide,
    ⟨?_,?_,?_,(read 16 (by decide) (by decide) (by decide)).trans a.left⟩,?_,
    keep_child P8 mem (by omega) a.kl,keep_child P8 mem (by omega) a.kr⟩
  · rw [half,same 8 (by decide) (by decide) (by decide)]
    exact st.limit
  · rw [half,same 8 (by decide) (by decide) (by decide)]
    exact st.modulus
  · rw [half,same 16 (by decide) (by decide) (by decide)]
    exact st.left
  · rw [half,same 16 (by decide) (by decide) (by decide)]
    exact st.parent
  · exact (same 32 (by decide) (by decide) (by decide)).trans st.header
  · exact fun tip => (completion_low P8 mem).trans (st.triple tip)
  · have := a.bound
    have := wideL P P8
    rw [TopBatch.read_congr mem,TopBatch.completed,fin,TopBatch.read_same _ _ (by omega)]
  · rw [read 48 (by decide) (by decide) (by decide),
      frame_read s P8 (off := 48) (by decide) (by decide) 0 (by decide) (by omega)]
    exact a.env.outs P (by omega) le_rfl P8
  · rw [read 56 (by decide) (by decide) (by decide),
      frame_read s P8 (off := 56) (by decide) (by decide) 0 (by decide) (by omega)]
    exact a.stop
  · rw [read 52 (by decide) (by decide) (by decide),
      frame_read s P8 (off := 48) (by decide) (by decide) 1 (by decide) (by omega)]
    exact a.used

/-- The actual arguments consumed by the nine-instruction combine entry. -/
theorem CombineStart.initial (a : CombineStart T P F le re lx ly cx cy Lu Ru s) :
    TopBatch.Next.Initial
      (gP P F.length Lu.length Ru.length a.lo a.hi (by have := a.bound; omega)
        a.kl.size a.kr.size) s := by
  have lo := a.lo
  have hi := a.hi
  have P8 : P < 824 := by omega
  let t := TopBatch.completed s (0x92000 + 64 * P)
  have h := a.stored (t := t) rfl
  refine ⟨a.frame.trans (addr_w P8),?_,by rw [a.mode]; decide,combine_capacity lo hi,
    a.left,?_,?_,data_of lo hi _ h.node h.head h.kl h.kr,h.empty⟩
  · rw [a.frame,a.env.root]
    intro eq
    have := congrArg BitVec.toNat eq
    rw [addr_nat' P8,addr_nat' (by decide)] at this
    omega
  · exact (frame_read t (j := 2 * P) (off := 48) (by omega) (by decide) (by decide)
      0 (by decide) (by change 0x92000 + 128 * P + 48 = _; omega)).trans h.kl.out
  · exact (frame_read t (j := 2 * P) (off := 48) (by omega) (by decide) (by decide)
      1 (by decide) (by change 0x92000 + 128 * P + 52 = _; omega)).trans h.kl.used

#print axioms CombineStart.stored
#print axioms CombineStart.initial
end Alias29.U2752.Top.Mem
