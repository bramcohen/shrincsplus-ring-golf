import SignLogRetainedTopStep2752

/-! See SignLogRetainedTopArchive2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity mono)
open HT3.Frames (capacity)
open TopBatch (read Valid w)
variable {r s t u v : MachineState} {hash : Hash} {j k n m a d p : Nat} {b : Word}
  {im : Image} {g : HT3.Loop.Layout} {xs : TopBatch.Items} {cost : ExecCost}
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {x : Word}

theorem IssuedAt.paired (issued : IssuedAt hash g m k v t) : Paired v := by
  rw [Paired,TopSeek.label,TopSeek.label,TopSeek.word_eq_getWord32 issued.ready.left.align,
    TopSeek.word_eq_getWord32 issued.ready.right.align]
  exact issued.same

theorem IssuedAt.origin (issued : IssuedAt hash g m k v t) (inv : Inventory t)
    (fixed : StaticCopy r t) (lo : 2 ≤ j) (hi : j < 412)
    (site : g.f = node j) (first : start j = g.a) (out : g.d = start j+64*capacity j)
    (size : g.cap = capacity j) (fit : Fits m) (addr : w (g.a+32*k) = x) (mem : InList t j x) :
    TopOrigin hash r t j x := by
  have base := (allocation (j := j) (by omega)).1
  have left := issued.ready.left.hi
  have right := issued.ready.right.hi
  have lim : MEMORY_BYTES < 2^32 := by decide
  refine .pair hi (issued.staticCopy fixed site (by omega)) ?_ (issued.site.trans addr)
    fit issued.modulus issued.paired (by omega) (by omega) issued.record ?_
  · rw [issued.frame,site]; rfl
  apply childrenAt_of_rows inv lo hi mem
  intro q l al h away
  have endWord := Nat.le_trans h (by decide : 0x4d7210 ≤ 2^24)
  have frameBound : g.f + 52 < 0xc0000 := by
    rw [site]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left 64 (Nat.le_of_lt_succ hi)) 0x92000) 52) (by decide)
  have half (z : Nat) (loZ : q.toNat ≤ z) (hiZ : z+4 ≤ q.toNat+8) (align : z%4 = 0) : read t z = read v z := by
    have baseZ := Nat.le_trans l loZ
    have bound := Nat.lt_of_lt_of_le frameBound baseZ
    apply issued.kept z ⟨align,Nat.le_trans hiZ endWord⟩
      (.inr (Nat.le_trans (by decide : 0x2060 ≤ 0xc0000) baseZ))
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 4 ≤ 52) _) bound))
      (Nat.ne_of_gt bound)
    rcases away with prior|later
    · left
      rw [← first]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4))
        (Nat.le_trans hiZ prior)
    · right
      rw [out,size,Nat.add_assoc,← Nat.add_mul]
      exact Nat.le_trans later loZ
  have al4 : q.toNat%4 = 0 := by rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),al]
  exact mem_of_halves ⟨al,endWord⟩ (half q.toNat (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) al4)
    (half (q.toNat+4) (Nat.le_add_right _ _) (Nat.le_refl _) (by rw [Nat.add_mod_right,al4]))

theorem TopArchive.batch (old : TopArchive hash r s) (inv : Inventory s)
    (fixed : StaticCopy r s) (lo : 2 ≤ j) (hi : j < 412)
    (site : g.f = node j) (kids : g.kids = node (2*j)) (size : g.cap = cap j)
    (maxR : g.r ≤ cap j) (code : HT3.Matched.Blocks im b) (pc : s.pc = TopCombine.loc b 300)
    (input : HT3.Loop.Input g p m s) (done : HT3.Loop.Batch im b g p m s t xs cost)
    (actual : HT3.FixedBatch.Actual hash im b g p m s t xs cost) : TopArchive hash r t := by
  have hj : j < 824 := by omega
  have after := inv.batch lo hi site kids size maxR input done
    (installedBatchInsertion code pc input done)
  have fixed' := fixed.trans (StaticCopy.batch inv lo hj site code pc input done)
  have first : listStart s j = g.a := by rw [← readStart s hj,← site,input.start]
  have stop : listEnd s j = g.a+32*g.r := by rw [← readEndAt s hj,← site,input.endEq]
  have endEq : listEnd t j = g.a+32*(g.r+cost.blocks) := by
    rw [← readEndAt t hj,← site,done.endEq]
  have startEq := (inv.pool.sameStart after.pool lo hj).trans first
  have beginEq := (inv.pool.first lo hj).symm.trans first
  have out := input.out
  rw [site,(inv.pool j lo hj).2.1] at out
  rw [walkCapacity lo] at size
  apply old.oneRow inv hj
  · intro q low frame away
    exact done.memory input.toBounds q (by omega) (by rw [site]; omega) (by omega)
  constructor
  · rintro x ⟨k,pos,room⟩
    have addr : w (g.a+32*k) = x := by
      apply BitVec.eq_of_toNat_eq
      rw [first] at pos
      rw [← pos,w_nat x.isLt]
    rw [← addr]
    exact priorBatch code pc input actual (by omega)
  · intro x mem
    obtain ⟨k,pos,room⟩ := show InList t j x from mem
    by_cases lt : k < g.r
    · exact .inl ⟨k,by omega,by omega⟩
    have addr : w (g.a+32*k) = x := by
      apply BitVec.eq_of_toNat_eq
      rw [startEq] at pos
      rw [← pos,w_nat x.isLt]
    obtain ⟨v,issued⟩ := freshBatch (k := k) code input actual (by omega) (by omega)
    exact .inr (issued.origin after fixed' lo hi site beginEq out.symm size input.toBounds.fit addr mem)

#print axioms IssuedAt.paired
#print axioms IssuedAt.origin
#print axioms TopArchive.batch
end Alias29.U2752.SignerLog.HT3Walk
end
