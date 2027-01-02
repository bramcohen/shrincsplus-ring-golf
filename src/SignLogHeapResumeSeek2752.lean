import SignLogHeapOfferSync2752

/-!
After a resumed offer the search continues at the root seek of the same heap (setup note §2,
"One round", piece E).

* `High q`: `0x80000 ≤ q` and `q` outside the callback spill `[0xb2010, 0xb2070)`. Every word the
  heap realization reads, except the tree word at `0x2008`, is `High` (frames lie in
  `[0x92040, 0xb1000)`, bucket heads above `0x108000`, records in `[0xc0000, 0xfcf000)`, tip
  sources in `[0x80000, 0x92000)`).
* `chain_keepOn`, `Realizes.frame`: a realization survives any change outside `High` words, given
  the tree word and the registers `Regs` reads.
* `high_away`: a `High` word is `Away` (not touched by a completed callback) and is not `0x2008`.
* `again_seek`: at a root hit `t`, offer entry `u` with `Same u t`, and a resumed offer
  (`LowerCall.Again`) to `v`, the state `v` is `AtSeek l I H v` for the same heap `H` (the root
  cursor already holds the consumed link). The one extra hypothesis is the saved tree word
  `u.getMem 0xb2008 = I.tree` (the resume reloads `0x2008` from it).
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Again)
open Signer.Scan.Stores.UpperOffer (regs)
open LowerFrames (choose w count addr base addr_nat seekPC length resumePC)
open LogHeads.Append (Chain pointer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t u v : MachineState}

/-- Words at or above `0x80000` outside the callback spill. -/
def High (q : Word) : Prop := 0x80000 ≤ q.toNat ∧ (q.toNat < 0xb2010 ∨ 0xb2070 ≤ q.toNat)

theorem high_align {a : Word} (lo : 0x80000 ≤ a.toNat) (out : a.toNat < 0xb2010 ∨ 0xb2070 ≤ a.toNat) :
    High (alignToDword a) := by
  unfold High
  rw [alignToDword_toNat]
  omega

theorem getMem_on {P : Word → Prop} (mem : ∀ q, P q → t.getMem q = s.getMem q) {a : Word}
    (h : P a) : t.getMem a = s.getMem a := mem a h

theorem word32_on (mem : ∀ q, High q → t.getMem q = s.getMem q) {a : Word}
    (lo : 0x80000 ≤ a.toNat) (out : a.toNat < 0xb2010 ∨ 0xb2070 ≤ a.toNat) :
    t.getWord32 a = s.getWord32 a := by
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,mem _ (high_align lo out)]

theorem mem_on (mem : ∀ q, High q → t.getMem q = s.getMem q) {a : Word}
    (lo : 0x80000 ≤ a.toNat) (out : a.toNat < 0xb2010 ∨ 0xb2070 ≤ a.toNat) :
    t.getMem a = s.getMem a := mem a ⟨lo,out⟩

theorem chain_keepOn {p d : Word} {xs : List Word} (c : Chain s p xs d)
    (mem : ∀ q, High q → t.getMem q = s.getMem q)
    (hp : 0x80000 ≤ p.toNat ∧ (p.toNat < 0xb2010 ∨ 0xb2070 ≤ p.toNat))
    (hx : ∀ x ∈ xs, 0x80000 ≤ (x+28).toNat ∧ ((x+28).toNat < 0xb2010 ∨ 0xb2070 ≤ (x+28).toNat)) :
    Chain t p xs d := by
  induction c with
  | nil valid zero =>
    exact .nil valid (by unfold pointer; rw [word32_on mem hp.1 hp.2]; exact zero)
  | cons valid read node _ ih =>
    refine .cons valid (by unfold pointer; rw [word32_on mem hp.1 hp.2]; exact read) node ?_
    exact ih (hx _ (List.mem_cons_self ..)) (fun x m => hx x (List.mem_cons_of_mem _ m))

theorem frame_high {j : ℕ} (hj : 1 ≤ j) (hc : j < count l) {off : ℕ} (ho : off < 64) :
    0x80000 ≤ (addr j + w off).toNat ∧ ((addr j + w off).toNat < 0xb2010 ∨
      0xb2070 ≤ (addr j + w off).toNat) := by
  have c : count l ≤ 1984 := by cases l <;> decide
  have e := addr_nat (show j ≤ 1984 by omega)
  have b : base j = 0x92000 + 64 * j := rfl
  have cl : (addr (count l)).toNat ≤ 0xb1000 := by cases l <;> decide
  have e' := addr_nat (show count l ≤ 1984 by omega)
  have b' : base (count l) = 0x92000 + 64 * count l := rfl
  rw [BitVec.toNat_add,e,b]
  simp only [w,BitVec.toNat_ofNat]
  omega

theorem rec_high {j k : ℕ} (hj : j < count l) (hk : k ≤ capacity l j) {off : ℕ} (ho : off < 32)
    (hk' : k < capacity l j) :
    0x80000 ≤ (recAddr l j k + w off).toNat ∧ ((recAddr l j k + w off).toNat < 0xb2010 ∨
      0xb2070 ≤ (recAddr l j k + w off).toNat) := by
  have e := rec_toNat hj hk
  have fit := lists_fit hj
  have lo := lists_low (Nat.le_of_lt hj)
  rw [BitVec.toNat_add,e]
  simp only [w,BitVec.toNat_ofNat]
  omega

theorem heads_high (l : Layer) {j : ℕ} (hj : j = 2 ∨ j = 3) :
    0xb2070 ≤ (heads l j).toNat ∧ (heads l j).toNat + 512 ≤ 0x1000000 := by
  rcases hj with rfl | rfl <;> cases l <;> decide +kernel

/-- A realization survives changes outside the `High` words, given the tree word and `Regs`. -/
theorem Realizes.frame (a : Realizes l I H s) (mem : ∀ q, High q → t.getMem q = s.getMem q)
    (tree : t.getMem 0x2008 = I.tree) (same : Keeps s t) : Realizes l I H t := by
  have W := fun {j : ℕ} (lo : 1 ≤ j) (hi : j < count l) (off : ℕ) (ho : off < 64) =>
    word32_on mem (frame_high lo hi ho).1 (frame_high lo hi ho).2
  have M := fun {j : ℕ} (lo : 1 ≤ j) (hi : j < count l) (off : ℕ) (ho : off < 64) =>
    mem_on mem (frame_high lo hi ho).1 (frame_high lo hi ho).2
  refine ⟨fun j lo hi => ?_,fun j lo hi => (W lo hi 4 (by omega)).trans (a.finish j lo hi),
    fun j lo hi => (W lo hi 24 (by omega)).trans (a.step j lo hi),
    fun j lo hi => (W lo hi 28 (by omega)).trans (a.cur j lo hi),a.room,a.root,
    fun j lo hi k hk => ?_,fun j hj b hb => ?_,fun f hf k hk => ?_,tree,a.regs.congr same⟩
  · have st := a.static j lo hi
    exact ⟨(W lo hi 0 (by omega)).trans st.start,(W lo hi 8 (by omega)).trans st.limit,
      (W lo hi 12 (by omega)).trans st.modulus,(W lo hi 16 (by omega)).trans st.left,
      (W lo hi 20 (by omega)).trans st.parent,(M lo hi 32 (by omega)).trans st.header,
      fun tip => (W lo hi 40 (by omega)).trans (st.triple tip),
      (W lo hi 48 (by omega)).trans st.out,(W lo hi 52 (by omega)).trans st.used,
      (W lo hi 56 (by omega)).trans st.stop⟩
  · have kc : k < capacity l j := lt_of_lt_of_le hk (a.room j lo hi)
    have R := fun (off : ℕ) (ho : off < 32) => rec_high hi kc.le ho kc
    have r := a.recs j lo hi k hk
    have z : recAddr l j k + w 0 = recAddr l j k := by simp [w]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [mem_on mem (z ▸ (R 0 (by omega))).1 (z ▸ (R 0 (by omega))).2]; exact r.lo
    · rw [show recAddr l j k + 8 = recAddr l j k + w 8 from rfl,
        mem_on mem (R 8 (by omega)).1 (R 8 (by omega)).2]; exact r.hi
    · rw [show recAddr l j k + 16 = recAddr l j k + w 16 from rfl,
        word32_on mem (R 16 (by omega)).1 (R 16 (by omega)).2]; exact r.left
    · rw [show recAddr l j k + 20 = recAddr l j k + w 20 from rfl,
        word32_on mem (R 20 (by omega)).1 (R 20 (by omega)).2]; exact r.right
    · rw [show recAddr l j k + 24 = recAddr l j k + w 24 from rfl,
        word32_on mem (R 24 (by omega)).1 (R 24 (by omega)).2]; exact r.tag
    · rw [show recAddr l j k + 28 = recAddr l j k + w 28 from rfl,
        word32_on mem (R 28 (by omega)).1 (R 28 (by omega)).2]; exact r.link
  · obtain ⟨d,c⟩ := a.chains j hj b hb
    refine ⟨d,chain_keepOn c mem ?_ ?_⟩
    · obtain ⟨lo,hi⟩ := heads_high l hj
      rw [cell_eq,BitVec.toNat_add]
      simp only [w,BitVec.toNat_ofNat]
      omega
    · intro x m
      obtain ⟨k,hk,rfl⟩ := tagged_mem m
      have j2 : 2 ≤ j ∧ j < count l := by have := count_four l; omega
      have kc : k < capacity l j := lt_of_lt_of_le hk (a.room j j2.1 j2.2)
      exact rec_high j2.2 kc.le (by omega : 28 < 32) kc
  · have f992 : f < 992 := by revert hf; cases l <;> simp [leaves,choose] <;> omega
    have sn : (source f k).toNat = 0x80000 + 72 * f + 8 * k := by
      simp only [source,w,BitVec.toNat_ofNat]
      omega
    rw [mem_on mem (by rw [sn]; omega) (by rw [sn]; omega)]
    exact a.triples f hf k hk

theorem high_away {q : Word} (h : High q) :
    Signer.Scan.Stores.UpperOffer.Callback.Away q ∧ q ≠ 0x2008 := by
  obtain ⟨lo,out⟩ := h
  refine ⟨⟨out,by omega,by omega,?_⟩,?_⟩
  · intro e; rw [e] at lo; revert lo; decide
  · intro e; rw [e] at lo; revert lo; decide

/-- A resumed offer returns to the root seek of the same heap. -/
theorem again_seek {hash : Hash} (r : RootHit l I H t) (e : Same u t) (ag : Again hash l u v)
    (tree : u.getMem 0xb2008 = I.tree) : AtSeek l I H v := by
  have done := ag.done
  have go := ag.next
  have snap : regs v = regs u := done.snapshot
  have rg := fun (x : Reg) => e.1 x
  have pass : (regs u).pass = 0 := by
    change u.getReg .x7 = 0
    rw [rg]; exact r.real.regs.batch
  have mem : ∀ q, High q → v.getMem q = t.getMem q := by
    intro q hq
    obtain ⟨aw,ne⟩ := high_away hq
    rw [done.frame q aw ne,e.mem]
  have keep : Keeps t v := by
    have s7 := congrArg Signer.Scan.Stores.UpperOffer.Snapshot.pass snap
    have s4 := congrArg Signer.Scan.Stores.UpperOffer.Snapshot.root snap
    have s26 := congrArg Signer.Scan.Stores.UpperOffer.Snapshot.twins snap
    have s27 := congrArg Signer.Scan.Stores.UpperOffer.Snapshot.radix snap
    simp only [regs] at s7 s4 s26 s27
    intro x hx
    simp only [kept,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [done.base,r.real.regs.state]
    · rw [go.ctrl,r.real.regs.control]
    · rw [go.hash,r.real.regs.mode]
    · rw [s4,rg]
    · rw [s7,rg]
    · rw [go.src,r.real.regs.packet]
    · rw [go.len,r.real.regs.size]
    · rw [go.dst,r.real.regs.output]
    · rw [s26,rg]
    · rw [s27,rg]
  have s0 := congrArg Signer.Scan.Stores.UpperOffer.Snapshot.node snap
  simp only [regs] at s0
  refine ⟨r.real.frame mem (go.pos.trans (tree)) keep,?_,?_,?_⟩
  · rw [go.pc,if_pos pass]
    cases l <;> rfl
  · rw [r.act]; exact ⟨le_rfl,by have := count_four l; omega⟩
  · rw [s0,rg,r.frame,r.act]

end Alias29.U2752.LogHeap.Logical
