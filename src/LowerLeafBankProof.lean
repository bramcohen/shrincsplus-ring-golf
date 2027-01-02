import LowerLeafVisit
import SignLogScanBanks2752
namespace Alias29.U2752.LowerLeaf
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift)
open Signer.Scan
open Signer.Scan.Attached (Layer)
open LeafMark (endpointAddr endpoint_nat)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {l : Layer} {s t u : MachineState} {h : Hash} {d k i j : ℕ} {flag : Word}

def SmallAcc (s : MachineState) : Prop :=
  LeafPoly.value (LeafPoly.acc s) < 2^121 * 131

def SmallCell (l : Layer) (s : MachineState) (i : ℕ) : Prop :=
  (OwnerCodec.bytes (Reveal.lowerValue s (markAddr l i))).toNat < 2^121 * 131

theorem Turn.small (r : Turn l h flag d k s t) : SmallAcc t := by
  obtain ⟨a,live⟩ := r.live
  unfold LeafMark.live at live
  have val := live.value
  have low := (a.extractLsb' 0 121).isLt
  have rem := Nat.mod_lt (a.extractLsb' 128 64).toNat (by decide : 0 < 131)
  have small : (FoldRound.result a).toNat < 2^121 * 131 := by
    rw [FoldRound.result, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  rw [val] at small
  dsimp only [SmallAcc, LeafPoly.value, LeafPoly.acc]
  omega

theorem SmallAcc.saved (a : SmallAcc s)
    (lo : t.getMem (markAddr l i) = s.getReg .x13)
    (mid : t.getMem (markAddr l i + 8) = s.getReg .x14)
    (hi : t.getMem (markAddr l i + 16) = s.getReg .x15) : SmallCell l t i := by
  unfold SmallCell Reveal.lowerValue
  rw [lo,mid,hi]
  unfold OwnerCodec.bytes
  rw [BitVec.toNat_append,Nat.or_comm,
    nat_lor_eq_add_of_shift ((s.getReg .x14) ++ (s.getReg .x13)).isLt,
    BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (s.getReg .x13).isLt]
  dsimp only [SmallAcc, LeafPoly.value, LeafPoly.acc] at a ⊢
  omega

theorem SmallCell.move (a : SmallCell l s i)
    (keep : ∀ p : Word, p.toNat ≤ 16 →
      t.getMem (markAddr l i + p) = s.getMem (markAddr l i + p)) : SmallCell l t i := by
  have zero := keep 0 (by decide)
  rw [add_zero] at zero
  unfold SmallCell Reveal.lowerValue
  rw [zero,keep 8 (by decide),keep 16 (by decide)]
  exact a

theorem earlierMark (l : Layer) (hi : i < 1134) (before : i < j)
    (p : Word) (hp : p.toNat ≤ 16) : unaffected l 0 j (markAddr l i + p) := by
  have := buf_range l
  unfold unaffected awayPacket
  rw [mark_nat l hi p hp]
  omega

theorem ViaMarks.small (q : ViaMarks l h 0 d k s t) (hd : d < chains l)
    (a : SmallAcc s) : SmallAcc t ∧
      ∀ r, k ≤ r → r < rounds l → SmallCell l t (slot l d r) := by
  induction q with
  | endAt => exact ⟨a,fun _ lo hi => (Nat.not_lt.mpr lo hi).elim⟩
  | @next k s v t _ hk turn rest ih =>
    obtain ⟨last,cells⟩ := ih turn.small
    refine ⟨last,?_⟩
    intro r lo hi
    by_cases eq : r = k
    · subst r
      obtain ⟨x,y,z⟩ := turn.saved rfl
      apply (a.saved x y z).move
      intro p hp
      exact rest.frame _ (earlierMark l (slot_lt hd hk.le) (by unfold slot; omega) p hp)
    · exact cells r (by omega) hi

theorem Endpoint.bank (e : Endpoint l s t d) (hd : d < chains l)
    (p : Word) (hp : 0x800000 ≤ p.toNat) : t.getMem p = s.getMem p := by
  have small := lt_of_lt_of_le hd (max_chains l)
  have a := endpoint_nat small
  have add (k : Word) (hk : k.toNat ≤ 16) : (endpointAddr d+k).toNat = 0x6000+24*d+k.toNat := by
    rw [BitVec.toNat_add,a,Nat.mod_eq_of_lt (by omega)]
  have b : (endpointAddr d+8).toNat = 0x6000+24*d+8 := add _ (by decide)
  have c : (endpointAddr d+16).toNat = 0x6000+24*d+16 := add _ (by decide)
  apply e.frame <;> apply ne_of_apply_ne BitVec.toNat <;> omega

theorem Body.small (q : Body l h 0 d s t) (hd : d < chains l) (a : SmallAcc s)
    (hk : k ≤ rounds l) : SmallCell l t (slot l d k) := by
  obtain ⟨u,v,path,_,effect,_,out⟩ := q.path
  obtain ⟨last,cells⟩ := path.small hd a
  have atV : SmallCell l v (slot l d k) := by
    rcases Nat.eq_or_lt_of_le hk with eq|lt
    · subst k
      obtain ⟨x,y,z⟩ := effect.value rfl
      exact last.saved x y z
    · apply (cells k (Nat.zero_le _) lt).move
      intro p hp
      apply effect.frame
      intro _
      rw [mark_nat l (slot_lt hd lt.le) p hp]
      unfold slot
      omega
  apply atV.move
  intro p hp
  apply out.bank hd
  rw [mark_nat l (slot_lt hd hk) p hp]
  have := buf_range l
  omega
end
section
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
end
end Alias29.U2752.LowerLeaf
