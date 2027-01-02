import SignUpperDecision
import SignUpperDecode

/-! Starting after the one-block HASH, execute the draw, split,
digit loops and screen through the callback return. -/
namespace Alias29.U2752.Signer.Scan.Stores.UpperOffer.Callback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {h : Tree} {s u t : MachineState} {a : BitVec 256}

/-- The screen budget and total digit sum depend on the same level. -/
def hitCost (h : Tree) (a : BitVec 256) :=
  3146 + UpperScreen.budget (screen h) + 20 * (UpperDecode.selected h (index h a)).1

theorem hitCost_le (h : Tree) (a : BitVec 256) : hitCost h a ≤ 12179 := by
  have high : 3146 + UpperScreen.budget (screen h) + 20 * UpperDecode.total h ≤ 12179 :=
    by cases h <;> decide
  have sel := (UpperDecode.selected_spec (small h a)).1
  unfold hitCost
  omega

theorem after_hash (out : Answered h s u a) (base : s.getReg .x2 = 0x18d0)
    (tab : UpperDecode.Table h s) :
    ∃ t d c, Steps image u d c t ∧ Decision h s t a ∧ c ≤ 12179 ∧
      (¬ drawn h s a → c ≤ 73) ∧ (drawn h s a → c ≤ hitCost h a) := by
  have hpad : u.getMem 0x18f8 = s.getMem 0x18f8 :=
    out.frame _ (by unfold Outside; decide) (by decide)
  obtain ⟨w,d,c,e,_,le,save,miss|hit⟩ := OfferUpper.run out.pc out.dst (out.state.trans base)
  · obtain ⟨no,cost,_,pc,zero,_⟩ := miss
    have none := mt (matched out).mpr no
    rw [out.link] at pc
    have p : w.pc = h.pc 22 := pc.trans (by cases h <;> rfl)
    have result : w.getReg .x10 = status h s a := by rw [status,if_neg none]; exact zero
    refine ⟨w,d,c,e,⟨returned out p (save.frame.trans (out.state.trans base)) result
        (fun i _ => save.mem i),save.link.trans out.link,?_,fun yes => (none yes).elim⟩,
      by omega,fun _ => cost,fun yes => (none yes).elim⟩
    rw [refusals,if_neg (fun z => none z.1),save.mem,hpad]
  obtain ⟨yes,_,split⟩ := hit
  have good := (matched out).mp yes
  have idx : OfferUpper.rank h u = index h a := by
    rw [OfferUpper.rank,OfferZero.reply out.reply]; rfl
  obtain ⟨v,n,k,f,price,fill,digits⟩ := UpperDecode.run h split.pc
    (table_at_split out save tab) split.left split.right (split.index.trans idx) (small h a)
  have eq := passed digits
  have ra : v.getReg .x31 = h.pc 22 := fill.link.trans (split.link.trans out.link)
  have x2 := fill.frame.trans (save.frame.trans (out.state.trans base))
  have atScreen : v.pc = UpperScreen.entryPC (screen h) := fill.pc.trans (by cases h <;> rfl)
  obtain ⟨t,g,last⟩ := UpperScreen.run (screen h) atScreen x2 (by rw [ra]; cases h <;> decide)
  have keep (p : Word) (ne : p ≠ 0x18f8) : t.getMem p = v.getMem p := by
    rw [last.mem,if_neg (fun r => ne r.1)]
  have same (p : Word) (away : Unchanged p) : t.getMem p = u.getMem p := by
    have width := (UpperDecode.geometry h).2.2.1
    have zone := away.1
    exact (keep p away.2).trans ((fill.mem p (by omega)).trans (save.mem p))
  have pad : v.getMem 0x18f8 = s.getMem 0x18f8 :=
    (fill.mem _ (.inl (by decide))).trans ((save.mem _).trans hpad)
  have result : t.getReg .x10 = status h s a := by
    simp only [last.result,UpperScreen.answer,status,if_pos good,eq,pad]
  have back := returned out (last.pc.trans ra) (last.base.trans x2) result same
  have budget := UpperScreen.cost_le (screen h) (HT0Screen.digits v)
  have bound : c + k + UpperScreen.cost (screen h) (HT0Screen.digits v) ≤ hitCost h a := by
    unfold hitCost
    omega
  refine ⟨_,_,_,(e.trans f).trans g,⟨back,last.link.trans ra,?_,?_⟩,
    bound.trans (hitCost_le h a),fun bad => (bad good).elim,fun _ => bound⟩
  · simp only [last.mem,refusals,eq,pad,good,true_and]
  · exact fun _ => digits_preserved digits
      (fun p hi => keep p (by rintro rfl; exact absurd hi (by decide)))

end Alias29.U2752.Signer.Scan.Stores.UpperOffer.Callback
