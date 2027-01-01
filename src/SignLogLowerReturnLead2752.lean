import SignLogA5TopTarget2752
import SignLogHeapOfferSync2752

/-! Couple the physical request to either isolated request before building leaves.
The two calls share the shifted parent even when their packed coordinates differ. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (parent)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {x : Paid} {s t d w u : MachineState} {l : Layer} {y : ℕ} {p : Place}

structure CallSide (l : Layer) (s t : MachineState) : Prop where
  digit : s.getMem (parent l).offset = t.getMem (parent l).offset
  shiftedParent : s.getMem 4320 >>> (parent l).shift = t.getMem 4320 >>> (parent l).shift
  target : s.getMem 0x18f0 = t.getMem 0x18f0
  pad : s.getMem 0x18f8 = t.getMem 0x18f8
  cursor : s.getMem 0x1908 = t.getMem 0x1908

noncomputable def modelDecode (x : Paid) (p : Place) :=
  decode (pay x.v 0 (BitVec.ofNat 256 p.1.val) p)

theorem Paid.modelCounts (x : Paid) (p : Place) : LogCap.HasCounts (modelDecode x p) := by
  apply allCounts.preserve x.hasCounts
  intro q cell
  have hq := cell.bounds
  let a := BitVec.ofNat 256 p.1.val
  change (decode (pay x.v 0 a p)).getMem q = _
  refine (Stores.attached_frame' (t := pay x.v 0 a p) rfl rfl
    (paid_decode x.v 0 a p).1 q ?_).trans ?_
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e|e|e|e|e) <;> rw [e] at hq <;> exact absurd hq (by decide)
  · simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hq (by decide))]

theorem Entry.modelSide (entry : Entry x d w l y u s)
    (which : p = baseAt x.p l ∨ p = chosenAt x.p l)
    (low : ∀ q : Word, q.toNat < 0x18f0 → t.getMem q = (modelDecode x p).getMem q)
    (target : t.getMem 0x18f0 = s.getMem 0x18f0)
    (pad : t.getMem 0x18f8 = 0)
    (cursor : t.getMem 0x1908 = HT3.dst (Attached.Route.cursor p l)) :
    CallSide l s t := by
  refine ⟨?_,?_,target.symm,entry.req.pad.trans pad.symm,?_⟩
  · rw [low (parent l).offset (by cases l <;> decide),
      entry.req.fields (parent l).offset (by cases l <;> unfold Attached.Route.Fields <;> decide)]
    have a := entry.req.coords
    have b : Stores.Decoded (modelDecode x p) p := Stores.A5.synthetic x.v p
    rcases which with rfl|rfl <;> cases l
    · exact a.row.trans b.row.symm
    · exact a.slot.trans b.slot.symm
    · exact a.column.trans b.column.symm
    · exact a.row.trans b.row.symm
    · exact a.slot.trans b.slot.symm
    · exact a.column.trans b.column.symm
  · rw [low 4320 (by decide),entry.req.fields 4320 (by unfold Attached.Route.Fields; decide)]
    have b : Stores.Decoded (modelDecode x p) p := Stores.A5.synthetic x.v p
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,packed_pos entry.req.coords,
      packed_pos b,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    have := x.p.1.isLt
    have := x.p.2.1.isLt
    have := x.p.2.2.1.isLt
    rcases which with rfl|rfl <;> cases l <;>
      simp only [baseAt,chosenAt,Keys.pos,parent,Stores.UpperOffer.Tree.shift,Fin.val_zero] <;> omega
  · rw [entry.req.cursor,cursor]
    rcases which with rfl|rfl <;> cases l <;> rfl

theorem install_counts (m : MachineState) (a b : ℕ) (pc : Word)
    (q : Word) (cell : CountCell q) : (install m a b pc).getMem q = m.getMem q := by
  have hq := cell.bounds
  simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
  iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hq (by decide))]

theorem install_target (m : MachineState) (a b : ℕ) (pc : Word) :
    (install m a b pc).getMem 0x18f0 = BitVec.ofNat 64 a := by
  simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by decide),MachineState.getMem_setMem_ne (by decide),
    MachineState.getMem_setMem_eq]

theorem install_cursor (m : MachineState) (a b : ℕ) (pc : Word) :
    (install m a b pc).getMem 0x1908 = HT3.dst b := by
  simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_eq]

structure ModelFields (x : Paid) (p : Place) (t : MachineState) : Prop where
  low : ∀ q : Word, q.toNat < 0x18f0 → t.getMem q = (modelDecode x p).getMem q
  table : PathData.Table t

theorem install_high (m : MachineState) (a b : ℕ) (pc : Word)
    (q : Word) (hi : 0xffb300 ≤ q.toNat) : (install m a b pc).getMem q = m.getMem q := by
  simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
  iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hi (by decide))]

theorem Entry.isolated (entry : Entry x d w l y u s) (launch : Launch x d w) (h : Hash)
    (which : p = baseAt x.p l ∨ p = chosenAt x.p l) :
    ∃ t n, SameCall h l s (start x.v p y l) t n ∧ n ≤ 5523 ∧
      CallSide l s t ∧ LogCap.HasCounts t ∧ ModelFields x p t := by
  rcases Classical.em (l = .ht2) with lower | lower
  · subst l
    obtain ⟨t,n,c,call,lim,_,_,out,_⟩ := entry.topCall h which
    have low : ∀ q : Word, q.toNat < 0x18f0 → t.getMem q = (modelDecode x p).getMem q := by
      intro q lo
      apply out.frame
      refine ⟨.inl (by omega),?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (e|e|e|e|e|e|e|e) <;> rw [e] at lo <;> exact absurd lo (by decide)
    refine ⟨t,n,call,lim,entry.modelSide which low (entry.topTarget launch which out)
      call.pad out.path,?_,low,?_⟩
    · apply allCounts.preserve (x.modelCounts p)
      intro q cell
      have hq := cell.bounds
      apply out.frame
      refine ⟨.inl (by omega),?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (e|e|e|e|e|e|e|e) <;> rw [e] at hq <;> exact absurd hq (by decide)
    · apply (x.topData p y).table.transfer
      intro q hi _
      apply out.frame
      refine ⟨.inr (by omega),?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (e|e|e|e|e|e|e|e) <;> rw [e] at hi <;> exact absurd hi (by decide)
  obtain ⟨t,call,mem⟩ := entry.revealCall h lower which
  have low : ∀ q : Word, q.toNat < 0x18f0 → t.getMem q = (modelDecode x p).getMem q := by
    intro q lo
    rw [mem q (by rintro rfl; exact absurd lo (by decide))]
    cases l with
    | ht2 => contradiction
    | ht1 | ht0 => exact install_low _ _ _ _ _ lo
  refine ⟨t,4,call,by decide,entry.modelSide which low ?_ call.pad ?_,?_,low,?_⟩
  · have ty := entry.target.resolve_left (fun e => lower e.1)
    rw [mem 0x18f0 (by decide)]
    cases l with
    | ht2 => contradiction
    | ht1 | ht0 => simp only [start,install_target,← ty,readTarget,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [mem 0x1908 (by decide)]
    cases l with
    | ht2 => contradiction
    | ht1 | ht0 => exact install_cursor _ _ _ _
  · apply allCounts.preserve (x.modelCounts p)
    intro q cell
    have hq := cell.bounds
    rw [mem q (by rintro rfl; exact absurd hq (by decide))]
    cases l with
    | ht2 => contradiction
    | ht1 | ht0 => exact install_counts _ _ _ _ q cell
  · apply (x.topData p y).table.transfer
    intro q hi _
    rw [mem q (by rintro rfl; exact absurd hi (by decide))]
    cases l with
    | ht2 => contradiction
    | ht1 | ht0 => exact install_high _ _ _ _ q hi

#print axioms install_high
#print axioms Paid.modelCounts
#print axioms Entry.modelSide
#print axioms install_counts
#print axioms install_target
#print axioms install_cursor
#print axioms Entry.isolated
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
