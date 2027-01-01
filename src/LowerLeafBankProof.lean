import LowerLeafBankCells

/-! The selected leaf fills its entire bank. Values of earlier chains survive
the remaining chains and the export to the heap. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images Alias29.Images.FieldTree
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages.Retry.A5 (TopBank LowerBank incomingBank nextBank)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t u : MachineState} {h : Hash} {d k n i j g X : ℕ}
  {seed : BitVec 128} {tree : Word}

theorem Chain.coeffs (q : Chain l h 0 n d s t) (hd : d < chains l) (hn : n ≤ 25)
    (coeffs : LeafPoly.Coefficients s n X) : LeafPoly.Coefficients t n X := by
  obtain ⟨v,_,_,packet,_,body⟩ := q.setup
  have big := buf_range l
  have same (p : Word) (lo : 0x5000 ≤ p.toNat) (hi : p.toNat < 0x5258) :
      t.getMem p = s.getMem p := by
    have safe : unaffected l 0 (slot l d 0) p := by
      unfold unaffected awayPacket
      omega
    exact (body.frame hd p safe (by unfold awayEnd; omega)).trans
      (packet.frame _ (by unfold LeafPoly.OutsidePacket; omega))
  intro r hr
  obtain ⟨a,b,c⟩ := LeafPoly.coeff_offsets (i := r) (by omega)
  rw [← coeffs r hr,LeafPoly.words,LeafPoly.words,same _ (by omega) (by omega),
    same _ (by omega) (by omega),same _ (by omega) (by omega)]

theorem Chain.small (q : Chain l h 0 n d s t) (hd : d < chains l)
    (coeffs : LeafPoly.Coefficients s n X) (ix : s.getReg .x27 = BitVec.ofNat 64 i)
    (hi : i < 12) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (hk : k ≤ rounds l) : SmallCell l t (slot l d k) := by
  obtain ⟨v,_,_,_,val,body⟩ := q.setup
  refine body.small hd ?_ hk
  have point : LeafPoly.evalPoint s = BitVec.ofNat 64 (22*i+d+1) := by
    rw [LeafPoly.evalPoint,ix,digit,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl
  have hx : 22*i+d+1 < 2^32 := by have := max_chains l; omega
  unfold SmallAcc
  rw [val,point,LeafPoly.horner_exact _ hx _ _ coeffs]
  have lt := polyAt_lt (22*i+d+1) (coefsOf n X)
  rw [LeafPoly.value_encode (lt.trans (by decide : P_F < 2^192))]
  exact lt.trans (by decide)

theorem Via.cells (q : Via l h 0 n d s t) (hn : n ≤ 25)
    (coeffs : LeafPoly.Coefficients s n X) (ix : s.getReg .x27 = BitVec.ofNat 64 i)
    (hi : i < 12) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (lo : d ≤ j) (hj : j < chains l) (hk : k ≤ rounds l) :
    SmallCell l t (slot l j k) := by
  induction q with
  | endAt => omega
  | @next d s v t hd c rest ih =>
    by_cases eq : d = j
    · subst j
      apply (c.small hd coeffs ix hi digit hk).move
      intro p hp
      have before : slot l d k < slot l (d+1) 0 := by
        cases l <;> simp only [slot,rounds,width] at hk ⊢ <;> omega
      apply rest.frame _ (earlierMark l (slot_lt hd hk) before p hp)
      unfold awayEnd
      rw [mark_nat l (slot_lt hd hk) p hp]
      have := buf_range l
      omega
    · exact ih (c.coeffs hd hn coeffs) ((c.regs .x27 (by decide)).trans ix)
        c.next.digit (by omega)

theorem ResultLeaf.bank (q : ResultLeaf l h s t seed tree g i)
    (hit : difference l s = 0) : LowerBank l t := by
  obtain ⟨u,v,_,mem,offset,first,path,out⟩ := q.traceAt
  rw [hit] at path
  have coeffs : LeafPoly.Coefficients u (digits l g) (joinAns (replies h l seed tree g)) := by
    have same : LeafPoly.words u = LeafPoly.words s := by
      unfold LeafPoly.words MachineState.getMem
      rw [mem]
    unfold LeafPoly.Coefficients
    rw [same]
    exact q.enter.values
  have hi := q.bound
  have small : i < 12 := by unfold size at hi; omega
  have hf : 12*g+i < 992 := by cases l <;> simp only [size,count] at hi <;> omega
  have hn : digits l g ≤ 25 := by unfold digits size; omega
  intro j hj k hk
  have le : k ≤ rounds l := by unfold rounds; omega
  apply (path.cells hn coeffs offset small first.digit (Nat.zero_le _) hj le).move
  intro p hp
  apply out.output.outside hf
  rw [mark_nat l (slot_lt hj le) p hp]
  have := buf_range l
  omega

theorem All.Built.bank (q : All.Built l h s t)
    (hf : (s.getMem (chosen l)).toNat < count l) : LowerBank l t := by
  obtain ⟨a,b,_,leaf,_,choice,_,keep⟩ := q.visit hf
  have hit := All.selected leaf.enter (by rw [choice]; omega)
  exact (leaf.bank hit).move (keep hit)

theorem All.Built.topBank (q : All.Built l h s t) (top : TopBank s) : TopBank t := by
  apply top.move
  apply Retained.Kept.of_frame
  exact fun p hp => q.fixed p (.inr (.inr (.inr hp.1)))

theorem All.Built.banks (q : All.Built l h s t)
    (hf : (s.getMem (chosen l)).toNat < count l)
    (top : TopBank s) (incoming : incomingBank l s) :
    TopBank t ∧ incomingBank l t ∧ nextBank l t := by
  refine ⟨q.topBank top,?_,q.bank hf⟩
  cases l with
  | ht2 => exact q.topBank top
  | ht1 => exact LowerBank.move (l := .ht2) incoming (q.other .ht2 (by intro e; cases e))
  | ht0 => exact LowerBank.move (l := .ht1) incoming (q.other .ht1 (by intro e; cases e))

#print axioms Chain.coeffs
#print axioms Chain.small
#print axioms Via.cells
#print axioms ResultLeaf.bank
#print axioms All.Built.bank
#print axioms All.Built.topBank
#print axioms All.Built.banks
end Alias29.U2752.LowerLeaf
