import SignLogFloorLower2752
import SignLogFloorRing2752
import SignLogCapIssueExits2752
import SignLogCapPaidWitness2752
import SignLogCapBootFront2752
import SignLogCapInstalled2752
import SignLogPathReport2752

/-! The last payment before a full fill. A reached cut is enough to
restart the induction, regardless of which earlier requests were made.
See SignLogCapFloor2752.md. -/
namespace Alias29.U2752.SignFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest
open SignerLog (image)
open SignerLog.CapIssue (Reaches dispatch rejectPath)
open LogCap (ScanAt Ready Cut HasCounts tailEntry)
open Signer.Scan (Paying reply)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Following)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {z tree old u s t dec : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j a : Nat} {p : Place} {l : Layer}

theorem no_success {f : Nat}
    (ok : (evalWithAnswerFn h (Riscv.execute image f s)).exit = .success)
    (bad : Issued.Path h image True (fun _ => False) s) : False :=
  (bad.sound (P := fun _ => False) (fun _ e => e.elim) f).1 ok

theorem advance (d : ScanAt z tree h mark fs i j old)
    (no : ¬ Reaches u h (Cut (Ready z tree h mark) (i+1) (j+1)))
    (past : CountedPath h u s a)
    (req : Request LogCap.extra old dec p (2^25-(i+1)) (26-(j+1)) l s)
    (tab : HasCounts s) :
    ∃ v, CountedPath h u v (a + LowerLeaf.All.blocks l) ∧
      Following LogCap.extra old dec p (2^25-(i+1)) (26-(j+1)) l v ∧ HasCounts v := by
  obtain ⟨t,run,rep,counts,tag⟩ := physicalReport h req tab
  have reached := past.trans run
  rcases tag with one | zero
  · obtain ⟨v,k,c,pairs,steps,_,_,hand,next,_⟩ := SignerLog.Scan.PathWindow.report req rep one
    exact ⟨v,reached.trans (CountedPath.steps h steps),next,LogCap.carry_handoff hand counts⟩
  · have back := LogCap.lower_back d req rep counts
    obtain ⟨v,arr,cut⟩ := back.zero_reaches (h := h) LogCap.installed zero
    apply False.elim
    refine no ⟨v,reached.path.bind ?_,cut⟩
    rintro _ rfl
    exact arr

theorem paid_fill (x : ShrincsGolf.Input SignerLog.sub.sizes .sign)
    (init : z = initialState SignerLog.sub .sign x)
    (d : ScanAt z tree h mark fs i j old)
    (sel : selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (pay : Paying old u i (h (SaltWire.index z h i)) p)
    (no : ¬ Reaches u h (Cut (Ready z tree h mark) (i+1) (j+1))) :
    ∃ v, Span h u v 2838648 := by
  obtain ⟨dec,w,k,c,decode,walk,_,req,tab⟩ := LogCap.launch_with_decode x init d sel pay
  have first := CountedPath.steps h (decode.trans walk)
  obtain ⟨r,top,req1,tab1⟩ := advance d no first req tab
  obtain ⟨s',mid,req0,tab0⟩ := advance (l := .ht1) (p := p) (dec := dec) d no top req1 tab1
  obtain ⟨v,low,ring,_⟩ := advance (l := .ht0) (p := p) (dec := dec) d no mid req0 tab0
  obtain ⟨t,fill⟩ := Signer.Scan.RingRows.LogCharge.Floor.fill
    (A := LogCap.extra) (old := old) (dec := dec) (p := p)
    (n := 2^25-(i+1)) (k := 26-(j+1)) (s := v) ring h
  have all := low.span.trans fill
  have b2 : LowerLeaf.All.blocks .ht2 = 570411 := congrArg Prod.fst (LowerLeaf.All.prices .ht2)
  have b1 : LowerLeaf.All.blocks .ht1 = 917683 := congrArg Prod.fst (LowerLeaf.All.prices .ht1)
  have b0 : LowerLeaf.All.blocks .ht0 = 570411 := congrArg Prod.fst (LowerLeaf.All.prices .ht0)
  rw [b2,b1,b0] at all
  exact ⟨t,all⟩

theorem scan_floor {sk : SecretKey} {m : Message} {fuel : Nat}
    {i j : Nat} {fs : History Place} {s : MachineState}
    (d : ScanAt (tailEntry sk m) tree h mark fs i j s)
    (ok : (evalWithAnswerFn h (Riscv.execute image fuel s)).exit = .success) :
    2838648 ≤ calls h (Riscv.execute image fuel s) := by
  suffices ∀ r i j fs s fuel, 2^25 ≤ i+r →
      ScanAt (tailEntry sk m) tree h mark fs i j s →
      (evalWithAnswerFn h (Riscv.execute image fuel s)).exit = .success →
      2838648 ≤ calls h (Riscv.execute image fuel s) from
    this (2^25) i j fs s fuel (Nat.le_add_left _ _) d ok
  intro r
  induction r with
  | zero =>
    intro i j fs s fuel le scan _
    exact False.elim ((Nat.not_lt_of_ge le) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) scan.live.2))
  | succ n ih =>
    intro i j fs s fuel le d ok
    have step : 2^25 ≤ i+1+n := by rw [Nat.add_right_comm]; exact le
    let z := tailEntry sk m
    have q := LogCap.call d
    obtain ⟨r,c,v,run,_,out⟩ := dispatch d
    have path : Span h s v 1 :=
      ((Span.steps h q.prep).trans (Span.hash h q.atHash)).trans (Span.steps h run)
    obtain ⟨f,win,price⟩ := path.peel ok
    have sub : calls h (Riscv.execute image f v) ≤ calls h (Riscv.execute image fuel s) :=
      (Nat.le_add_left _ _).trans price
    refine le_trans ?_ sub
    rcases out with (again|closed)|⟨p,sel,pay⟩
    · obtain ⟨gs,next⟩ := again
      exact ih _ _ _ _ _ step next win
    · exact (no_success win (rejectPath closed.2)).elim
    · by_cases reach : Reaches v h (Cut (Ready z tree h mark) (i+1) (j+1))
      · obtain ⟨w,arr,cut⟩ := reach
        have seg : Span h v w 0 := Span.ofPath arr
        obtain ⟨g,won,paid⟩ := seg.peel win
        rw [Nat.zero_add] at paid
        rcases cut with ⟨gs,next⟩ | closed
        · exact (ih _ _ _ _ _ step next won).trans paid
        · exact (no_success won (rejectPath closed.2)).elim
      · obtain ⟨w,seg⟩ := paid_fill (z := tailEntry sk m) (sk,m) rfl d sel pay reach
        exact seg.floor win

#print axioms no_success
#print axioms advance
#print axioms paid_fill
#print axioms scan_floor
end Alias29.U2752.SignFloor
