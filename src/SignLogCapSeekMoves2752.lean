import SignLogCapSeekInvariant2752
import SignLogCapSeekWords2752
import SignLogCapSeekTwinMove2752

/-! Proofs of the move propositions of the S11 seek invariant
(docs/reduction/SignLogSeekInvariant2752.md on bramcohen/astra-w18-seek): ports and
installed fields. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

private theorem fixed_word {s t : M} (fix : Fixed s t) (q : Word) (b : q.toNat < 0x18f8) :
    t.getMem q = s.getMem q :=
  fix q (by unfold fixedAddr; omega)

theorem ports_move_holds (s t : M) : ports_move s t := by
  unfold ports_move Ports Keep
  rintro ⟨sp,r27,_,_,_,_,_,m100008⟩ ⟨fix,_,_,k4,_⟩ e2 e27 h5 h10 h11 h12 m
  have k4320 : t.getMem 4320 = s.getMem 4320 := fixed_word fix 4320 (by decide)
  refine ⟨e2.trans sp,e27.trans r27,h5,h10,h11,h12,?_,?_⟩
  · rw [m,m100008,k4320]
  · rw [k4,m100008,k4320]

private theorem height_le (l : Tree) : 2^(height l+1) ≤ 128 := by
  cases l <;> decide

theorem installed_move_holds (l : Tree) (u s t : M) : installed_move l u s t := by
  unfold installed_move Installed Keep
  rintro ⟨pool,p4320,p5120,b0,b1,tb,ix,rows,frames⟩ ⟨fix,k2,k3,_,_⟩
  refine ⟨pool,(fixed_word fix 4320 (by decide)).trans p4320,
    (fixed_word fix 5120 (by decide)).trans p5120,b0,b1,tb,ix,?_,?_⟩
  · intro q hq
    rcases hq with r|r
    · exact (k3 q r.1 r.2).trans (rows q (.inl r))
    · exact (fix q (by unfold fixedAddr; omega)).trans (rows q (.inr r))
  · intro i lo hi
    have h128 : i < 128 := lt_of_lt_of_le hi (height_le l)
    obtain ⟨a0,a8,a12,a20,rest⟩ := frames i lo hi
    have R (c : ℕ) (hc : c < 64) (av : i ≠ 1 ∨ c < 24 ∨ 32 ≤ c) :=
      rd_frame k2 i c lo h128 hc av
    refine ⟨(rd_frame0 k2 i lo h128).trans a0,(R 8 (by decide) (by omega)).trans a8,
      (R 12 (by decide) (by omega)).trans a12,(R 20 (by decide) (by omega)).trans a20,?_⟩
    by_cases top : i < 2^height l
    · rw [if_pos top] at rest ⊢
      exact ⟨(R 16 (by decide) (by omega)).trans rest.1,
        (mem_frame k2 i 32 lo h128 (by decide) (by decide) (by omega)).trans rest.2⟩
    · rw [if_neg top] at rest ⊢
      exact ⟨(R 16 (by decide) (by omega)).trans rest.1,(R 40 (by decide) (by omega)).trans rest.2⟩

/-- Keep gives the slot-and-frame keep: Fixed covers memory from 0x104000 up. -/
theorem Keep.slot {s t : M} (k : Keep s t) : SlotKeep s t :=
  ⟨fun q b => k.1 q (by unfold fixedAddr; omega),k.2.1⟩

theorem suspended_move_holds (l : Tree) (n : Counts) (s t : M) : suspended_move l n s t :=
  fun hs k => Suspended.move k.slot hs

theorem twins_move_holds (l : Tree) (n : Counts) (s t : M) : twins_move l n s t :=
  fun hs tw k => Twins.move k.slot k.2.2.2.2 hs tw

#print axioms ports_move_holds
#print axioms suspended_move_holds
#print axioms twins_move_holds
#print axioms installed_move_holds
end Alias29.U2752.LogHeads.Bucket.Site.S11
