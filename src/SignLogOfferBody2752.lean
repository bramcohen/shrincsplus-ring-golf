import SignLogOfferCounter2752
import SignUpperCallback
import StepsVerificationPaths
import SignLogOfferEnd2752
namespace Alias29.U2752.SignerLog.Scan.OfferPath
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer

open TargetStages (stop)
open PathWindow (Quiet slice slice_at slice_run)
open Alias29.U2752.Signer.OfferZero (program region at_region)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} (z : Signer.Scan.Attached.Layer)


open HT0Screen UpperScreen
variable {entry : MachineState} {i : Nat} {l : UpperScreen.Layer}

theorem resetMask {n c : Nat} (pc : s.pc = resetPC l)
    (run : Steps program s n c t) (le : n ≤ 1) : Travel z s n c t := by
  refine moved z (count := 1) (p := resetPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem testMask {n c : Nat} (pc : s.pc = maskPC l)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := maskPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem pairScreen (l : Layer) (pc : s.pc = rowsPC l)
    (ptr : s.getReg .x13 = word (0x420a8+8*extra l)) (init : s.getReg .x14 = 0) :
    ∃ t, Travel z s (pairsCost l (digits s)) (pairsCost l (digits s)) t ∧
      t.pc = maskPC l ∧ Keeps s t ∧ t.getReg .x14 = pairMask l (digits s) := by
  let rows := tableCode 0 (table l)
  have old : CodeAt (slice (rowsPC l) rows) (rowsPC l) rows :=
    slice_at (by cases l <;> decide) (by cases l <;> decide)
      (by unfold rows; cases l <;> decide)
  have placed : CodeAt SignerLog.image (rowsPC l) rows := by
    unfold rows
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have clear : ∀ w : MachineState, (rowsPC l).toNat ≤ w.pc.toNat →
      w.pc.toNat < (rowsPC l).toNat + 4 * rows.length → ¬ stop z w := by
    intro w lo hi
    have band := And.intro lo hi
    unfold rows at band
    rintro (e|e|e) <;> rw [e] at band <;> cases z <;> cases l <;> exact absurd band (by decide)
  obtain ⟨t,r,here,keep,value⟩ := table_run_in (n := 0) (rs := table l) (extra := extra l) (by cases l <;> decide)
    pc ptr old (by cases l <;> decide) (by cases l <;> decide)
  rw [init] at value
  obtain ⟨steps,q⟩ := slice_run placed clear r
  exact ⟨_,⟨le_rfl,steps,q⟩,here.trans (by cases l <;> rfl),keep,value⟩

theorem screened (l : Layer) (atPC : entry.pc = entryPC l) :
    ∃ t, Travel z entry (UpperScreen.screeningCost l (digits entry)) (UpperScreen.screeningCost l (digits entry)) t ∧
      Restored entry t ∧ t.pc = if passed l (digits entry) then maskPC l + 8 else refusePC l := by
  obtain ⟨s,a,keep,ptr,last⟩ := countScreen z l atPC
  unfold UpperScreen.screeningCost
  by_cases few : countBelow l (digits entry) (UpperScreen.size l) < UpperScreen.size l - 2
  · rw [if_pos few] at last
    have bad : ¬passed l (digits entry) := fun h => (not_lt.mpr h.1) few
    rw [if_pos few,if_neg bad]
    exact ⟨_,a,keep,last⟩
  rw [if_neg few] at last
  rw [if_neg few]
  have b := resetMask z last (UpperScreen.clear l last) le_rfl
  let v := (s.setReg .x14 0).setPC (rowsPC l)
  have ds : digits v = digits entry := keep.digits_eq
  obtain ⟨t,r,atEnd,out,m⟩ := pairScreen (s := v) z l rfl ptr rfl
  rw [ds] at r m
  obtain ⟨u,q,final,eq⟩ := compareMask l atEnd
  have q := testMask z atEnd q le_rfl
  have frame := out.trans final
  refine ⟨_,(((a.trans b).trans r).trans q).of_eq (by omega) (by omega),
    ⟨frame.link.trans keep.link,frame.base.trans keep.base,fun x => (frame.mem x).trans (keep.mem x)⟩,?_⟩
  have good : passed l (digits entry) ↔ pairMask l (digits entry) = full l :=
    and_iff_right (not_lt.mp few)
  simp only [eq,m,bne_iff_ne,ne_eq,ite_not,good]
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer

open TargetStages (stop)
open PathWindow (Quiet slice slice_at slice_run)
open Alias29.U2752.Signer.OfferZero (program region at_region)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} (z : Signer.Scan.Attached.Layer)


open HT0Screen UpperScreen
variable {entry : MachineState} {i : Nat} {l : UpperScreen.Layer}

theorem rejectAt {n c : Nat} (pc : s.pc = refusePC l)
    (run : Steps program s n c t) (le : n ≤ 5) : Travel z s n c t := by
  refine moved z (count := 5) (p := refusePC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem returnYes {n c : Nat} (pc : s.pc = maskPC l + 8)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := maskPC l + 8) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem returnNo {n c : Nat} (pc : s.pc = noPC l)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := noPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem returnStop {n c : Nat} (pc : s.pc = refusePC l + 20)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := refusePC l + 20) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem finishScreen (l : Layer) (atPC : entry.pc = entryPC l) (base : entry.getReg .x2 = 0x18d0)
    (even : (entry.getReg .x31).toNat % 2 = 0) :
    ∃ t, Travel z entry (UpperScreen.cost l (digits entry)) (UpperScreen.cost l (digits entry)) t ∧ Done l entry t := by
  obtain ⟨s,r,out,last⟩ := screened z l atPC
  have h : (s.getReg .x1).toNat % 2 = 0 := by rw [out.link,even]
  unfold UpperScreen.cost
  by_cases yes : passed l (digits entry)
  · rw [if_pos yes] at last ⊢
    refine ⟨_,r.trans (returnYes z last (finish last h (.inr (.inl rfl)) (yes_at l)) le_rfl),
      ⟨out.link,out.link,out.base,?_,?_⟩⟩
    · rw [UpperScreen.answer,if_pos yes]; rfl
    · intro a
      simp only [yes,not_true_eq_false,and_false,if_false]
      exact out.mem a
  rw [if_neg yes] at last ⊢
  obtain ⟨u,q,exit,link,b,mem⟩ := refused l last (out.base.trans base)
  have q := rejectAt z last q le_rfl
  have link' := link.trans out.link
  have e : (u.getReg .x1).toNat % 2 = 0 := by rw [link,h]
  rw [out.mem] at exit
  have f (a : Word) : u.getMem a =
      if a = 0x18f8 ∧ ¬passed l (digits entry) then entry.getMem 0x18f8 + 1 else entry.getMem a := by
    simp only [yes,not_false_eq_true,and_true,mem,out.mem]
  by_cases more : (entry.getMem 0x18f8 + 1).toNat < 14
  · rw [if_pos more] at exit
    refine ⟨_,r.trans (q.trans (returnNo z exit (finish exit e (.inl rfl) (no_at l)) le_rfl)),
      ⟨link',link',b.trans out.base,?_,f⟩⟩
    rw [UpperScreen.answer,if_neg yes,if_pos more]; rfl
  · rw [if_neg more] at exit
    refine ⟨_,r.trans (q.trans (returnStop z exit (finish exit e (.inr (.inr rfl)) (stop_at l)) le_rfl)),
      ⟨link',link',b.trans out.base,?_,f⟩⟩
    rw [UpperScreen.answer,if_neg yes,if_neg more]; rfl
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
open Alias29.U2752.Signer.Scan.Attached (Layer)
open TargetStages (stop)
open PathWindow (Quiet slice slice_at slice_run)
open Alias29.U2752.Signer.OfferZero (program region at_region)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} {l : OfferUpper.Level} {j v r : Nat} (z : Layer)


open Signer.Scan
open Attached.Route.LowerCall (parent)
open Stores.UpperOffer (Tree Answered Outside)
open Stores.UpperOffer.Callback (hitCost hitCost_le Decision drawn matched status returned
  refusals index small table_at_split passed screen Unchanged digits_preserved)
open Uniform2752.CountScreen
variable {h : Tree} {a : BitVec 256}

theorem afterAnswer (out : Answered h s u a) (base : s.getReg .x2 = 0x18d0)
    (tab : UpperDecode.Table h s) :
    ∃ t d c, Travel z u d c t ∧ Decision h s t a ∧ c ≤ 12179 ∧
      (¬ drawn h s a → c ≤ 73) ∧ (drawn h s a → c ≤ hitCost h a) := by
  have hpad : u.getMem 0x18f8 = s.getMem 0x18f8 :=
    out.frame _ (by unfold Stores.UpperOffer.Outside; decide) (by decide)
  obtain ⟨w,d,c,e,_,le,save,miss|hit⟩ := draw z out.pc out.dst (out.state.trans base)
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
  have idx : OfferUpper.rank h u = Stores.UpperOffer.Callback.index h a := by
    rw [OfferUpper.rank,OfferZero.reply out.reply]; rfl
  obtain ⟨v,n,k,f,price,fill,digits⟩ := decodeRows z (halves_run z) h split.pc
    (table_at_split out save tab) split.left split.right (split.index.trans idx) (small h a)
  have eq := passed digits
  have ra : v.getReg .x31 = h.pc 22 := fill.link.trans (split.link.trans out.link)
  have x2 := fill.frame.trans (save.frame.trans (out.state.trans base))
  have atScreen : v.pc = UpperScreen.entryPC (screen h) := fill.pc.trans (by cases h <;> rfl)
  obtain ⟨t,g,last⟩ := finishScreen z (screen h) atScreen x2 (by rw [ra]; cases h <;> decide)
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


theorem body (hash : Hash) : Offers.Body z hash := by
  intro s u env out
  obtain ⟨t,d,c,walk,decision,le,_⟩ := afterAnswer z out env.state
    (allCounts.tables env.tab (parent z))
  obtain ⟨p,q⟩ := walk.run.sound hash
  exact ⟨t,d,p,q,walk.bound.trans le,decision⟩
end
end Alias29.U2752.SignerLog.Scan.OfferPath
