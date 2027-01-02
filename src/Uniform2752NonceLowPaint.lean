import Uniform2752NonceLowValues

/-! See ReaderLowPaint2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan.RingRows (w)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (initial pairQuery parentAt closeAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (nodeOf menuPair menuUnary)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Position)
open Bottom (Row Site Degree)

open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin
  (SeedPort seedPacket keyRegs readSeedValue seedRegs)
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid Front Launch Retained)
open Installed (U seedCell sampled)
variable {x : Paid} {d w₀ z s t u a b v m : MachineState} {y k : ℕ}

open _root_.Alias29.U2752.Signer.Scan.RingRows (Frame degree width width_max)
open _root_.Alias29.U2752.Signer.Scan.RingRows.LogCharge (Tags)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (Computed target atWord cell labelPair)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead (Params AllAt childFits label_move)

theorem signerPaint {d' w' z' : MachineState} (ret : Retained x d' w' z' s t)
    (f : Front x d w₀ y u z a b) (launch : Launch x d w₀)
    (meta : _root_.Alias29.U2752.Signer.Scan.Stores.RingMeta.Ordinary z m) {r g o : MachineState} {j i : ℕ}
    (lo : 2 ≤ j) (hi : j ≤ 45) (par : Params ret.a r)
    (fr : Frame m r) (before : g.mem = r.mem) (tags : Tags j r g)
    (bound : i < width (_root_.Alias29.U2752.Verifier.Forward.depth ret.a) j)
    (cur : Computed x.h g o j i (degree r j))
    (above : j < 45 → AllAt ret.a
      (rowNodes (widen (packed x.p)) (U (sampled x.sk x.h) x.h)) (j+1) r) :
    ∀ c, c ≤ 46 → ∀ e, e ≤ degree r j →
      target g j c (w (initial i j+256*e)) →
      atWord o (cell c) = stageNode (widen (packed x.p)) (U (sampled x.sk x.h) x.h)
        ⟨j,lo,hi⟩ ⟨i,bound.trans_le (width_max _ _)⟩ e := by
  have head : (_root_.Alias29.U2752.Verifier.Unpack.tag ret.a).toNat = 231+(widen (packed x.p)).val*2^8 :=
    physicalHeader (p := x.p) (H := _root_.Alias29.U2752.Verifier.Unpack.tag ret.a) (ret.rowHeader f)
  have hdr : g.getMem 4096 = _root_.Alias29.U2752.Verifier.Unpack.tag ret.a := (congrFun before 4096).trans par.head
  have sm := bound.trans_le (width_max _ _)
  let col : Site := ⟨i,sm⟩
  intro c hc e he hit
  refine cur.paint (stageNode (widen (packed x.p)) (U (sampled x.sk x.h) x.h)
    ⟨j,lo,hi⟩ col) ?_ ?_ ?_ c hc e he hit
  · intro zero
    have lt : j < 45 := lt_of_le_of_ne hi (fun eq => tags.seed eq zero)
    have l : 2*i%2049 < width (_root_.Alias29.U2752.Verifier.Forward.depth ret.a) (j+1) := childFits (b := 0) bound (by decide)
    have right := childFits (b := 1) bound le_rfl
    rw [hdr,par.count lt,labelPair,label_move before,above lt _ l,above lt _ right,
      rowNodeAt _ _ (j+1) (2*i%2049) (by omega) (Nat.mod_lt _ (by decide)),
      rowNodeAt _ _ (j+1) ((2*i+1)%2049) (by omega) (Nat.mod_lt _ (by decide))]
    exact parentStepAt (sampled x.sk x.h) x.h head ⟨j,lo,hi⟩ col lt
  · intro nz v port
    have eq : j = 45 := by
      by_contra ne
      exact nz (tags.guard.trans (if_neg ne))
    subst j
    have keep : Frame r g := fun q _ => congrFun before q
    have lift : SeedPort m v i 45 := ⟨port.port,port.base,(fr.trans keep).trans port.frame⟩
    have orig := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead.params ret f launch meta
    have read := portRead x.h x.sk _ _ head col lift orig.head orig.pad (portKey f meta lift)
    rw [read,stageNode,dif_pos (show degree r 45 < 36 by exact (by decide : 35 < 36))]
    exact congrArg limbs (seedLabel (sampled x.sk x.h) x.h col (widen (packed x.p))).symm
  · rw [hdr]
    rcases eq_or_lt_of_le hi with eq|lt
    · subst j
      exact seedFollows (sampled x.sk x.h) x.h head col (tags.seed rfl)
    · rw [par.count lt]
      exact parentFollows (sampled x.sk x.h) x.h head ⟨j,lo,hi⟩ col lt
        (tags.guard.trans (if_neg lt.ne))

#print axioms signerPaint
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
