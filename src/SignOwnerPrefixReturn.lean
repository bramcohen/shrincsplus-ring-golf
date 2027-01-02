import SignOwnerPrefixFinish

/-! The changing prefix cannot reach the owner call state or visit
data. Its block count is independent of the 32-bit offer counter. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open TopBatch (w read small)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {h : Tree} {i : Nat} {p : Word}

variable {l : HT3.Loop.Layout} {r n j : Nat} {q : Hash}

theorem Frame.retained (f : Frame l s t) (low : 0x104000 ≤ l.a) (hi : l.d ≤ 0x800000)
    (x : Word) (range : x.toNat < 0x2000 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x101000) ∨
      0xff6000 ≤ x.toNat) : t.getMem x = s.getMem x := by
  refine f.mem _ (by omega) ?_ ?_ (by omega)
  · rintro rfl; exact absurd range (by decide)
  · rintro rfl; exact absurd range (by decide)

theorem Frame.control (f : Frame l s t) (low : 0x104000 ≤ l.a) (hi : l.d ≤ 0x800000)
    (ctrl : Control h s) : Control h t ∧ count t = count s := by
  have same := f.retained low hi
  refine ⟨⟨(f.regs _ (by decide)).trans ctrl.ctrl,
    (same _ (by decide)).trans ctrl.link,(f.regs _ (by decide)).trans ctrl.state,?_⟩,?_⟩
  · intro i il j jl
    change (t.getMem (w (0x28200+i*8192+j*8))).toNat = _
    rw [same _ (by rw [small (by omega)]; omega)]
    exact ctrl.table i il j jl
  · change extractWord32 (t.getMem 0x100010) 0 = _
    rw [same 0x100010 (by decide)]; rfl

/-- The prefix completion, second allocation and offer scan all use
the same answer function. Only the last stage spends offer credit. -/
theorem from_prefix (pc : s.pc = h.seek) (a : Active h l r i s) (ctrl : Control h s)
    (hash : Hash) :
    ∃ v u t draws insertions offers,
      RingRows.Run hash s v draws ∧ RingRows.Run hash v u insertions ∧
      RingRows.Run hash u t offers ∧ RingRows.Run hash s t (draws+insertions+offers) ∧
      l.r+draws ≤ l.cap ∧ insertions ≤ l.cap ∧
      (count t).toNat+offers = (count s).toNat ∧
      (Callback.Back h t 0 ∨ Callback.Back h t 4 ∨ Callback.Back h t 1) := by
  obtain ⟨v,draws,_,path,_,out⟩ := finish pc a hash
  have pre := path.replay (R := RingRows.Run hash)
    RingRows.Run.steps RingRows.Run.hash RingRows.Run.trans
  obtain ⟨d,last,_,_,capacity,_⟩ := out.endAt
  obtain ⟨control,credit⟩ := out.frame.control a.low a.high ctrl
  obtain ⟨u,t,b,c,middle,tail,_,bound,debit,back⟩ := from_child last control hash
  exact ⟨v,u,t,draws,b,c,pre,middle,tail,(pre.trans middle).trans tail,out.capacity,
    bound.trans_eq capacity,debit.trans (congrArg BitVec.toNat credit),back⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
