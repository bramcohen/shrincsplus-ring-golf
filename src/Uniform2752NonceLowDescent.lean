import Uniform2752NonceLowPaint

/-! See ReaderLowDescent2752. -/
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

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead (active other atWord_move layer)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (RowWay RowInput DescentLog)
open Uniform2752.Digest (Accepted)

def degreeNode (p : Position) (u : Loc → Lab) (j i e : ℕ) : _root_.Alias29.U2752.Verifier.Unary.Node :=
  if ok : (2 ≤ j ∧ j ≤ 45) ∧ i < 2049 then
    stageNode p u ⟨j,ok.1⟩ ⟨i,ok.2⟩ e
  else ⟨0,0,0⟩

structure Written (A : Accepted) (p : Position) (u : Loc → Lab)
    (j : ℕ) (s : MachineState) : Prop where
  guard : j < 45 → atWord s (cell 0) =
    degreeNode p u 45 (active A 45) (_root_.Alias29.U2752.Verifier.Forward.value A 46+13)
  sibling : ∀ m, j < m → m ≤ 45 → atWord s (cell (m+1)) =
    degreeNode p u m (other A m) (_root_.Alias29.U2752.Verifier.Forward.value A m)

theorem signerTurn {d' w' z' : MachineState} (ret : Retained x d' w' z' s t)
    (f : Front x d w₀ y u z a b) (launch : Launch x d w₀)
    (meta : _root_.Alias29.U2752.Signer.Scan.Stores.RingMeta.Ordinary z m) {r q : MachineState} {j : ℕ}
    (row : RowWay x.h (_root_.Alias29.U2752.Verifier.Forward.depth ret.a) j r q)
    (lo : 2 ≤ j) (hi : j ≤ 45) (par : Params ret.a r) (fr : Frame m r)
    (input : RowInput (_root_.Alias29.U2752.Verifier.Forward.depth ret.a) j r)
    (above : j < 45 → AllAt ret.a
      (rowNodes (widen (packed x.p)) (U (sampled x.sk x.h) x.h)) (j+1) r)
    (old : Written ret.a (widen (packed x.p)) (U (sampled x.sk x.h) x.h) j r) :
    Written ret.a (widen (packed x.p)) (U (sampled x.sk x.h) x.h) (j-1) q := by
  have data := (layer row input par hi).1
  obtain ⟨g,o,before,tags,after,line,_⟩ := row.turn
  have pad : g.getMem 4112 = 0 := (congrFun before 4112).trans par.pad
  have cells := line.cells (width_max _ _) hi (par.small hi) pad (input.setup tags)
  obtain ⟨l,r'⟩ := _root_.Alias29.U2752.Verifier.Forward.in_row (_root_.Alias29.U2752.Verifier.Forward.seed_lt ret.a) (_root_.Alias29.U2752.Verifier.Forward.route ret.a) j
  constructor
  · intro _
    rcases eq_or_lt_of_le hi with eq|lt
    · subst j
      have lim : _root_.Alias29.U2752.Verifier.Forward.value ret.a 46 ≤ 22 :=
        (_root_.Alias29.U2752.Verifier.Forward.guard_digits (_root_.Alias29.Alphabet.decode (_root_.Alias29.U2752.Verifier.RingDigits.rankOf ret.a))).2.2.1
      have tag := (tags.guard.trans (if_pos rfl)).trans par.guard
      have own := signerPaint ret f launch meta lo le_rfl par fr before tags l
        (cells.data (active ret.a 45) l) above
      rw [atWord_move after,degreeNode,dif_pos ⟨by decide,l.trans_le (width_max _ _)⟩]
      exact own 0 (by decide) (_root_.Alias29.U2752.Verifier.Forward.value ret.a 46+13)
        (show _root_.Alias29.U2752.Verifier.Forward.value ret.a 46+13 ≤ 35 by omega) (.inr ⟨rfl,tag.symm⟩)
    · exact (data.first lt).trans (old.guard lt)
  · intro n hn limit
    by_cases same : n = j
    · subst n
      have lim : _root_.Alias29.U2752.Verifier.Forward.value ret.a j ≤ degree r j := by
        have small : _root_.Alias29.U2752.Verifier.Forward.value ret.a j ≤ _root_.Alias29.U2752.Verifier.Forward.rowCap j :=
          _root_.Alias29.U2752.Verifier.Forward.digit_le (_root_.Alias29.Alphabet.decode (_root_.Alias29.U2752.Verifier.RingDigits.rankOf ret.a)) j (by omega)
        rcases eq_or_lt_of_le hi with eq|lt
        · subst j
          exact small.trans (by decide : 13 ≤ 35)
        · rw [par.count lt]
          exact small
      have alt := signerPaint ret f launch meta lo hi par fr before tags r'
        (cells.data (other ret.a j) r') above
      rw [atWord_move after,degreeNode,dif_pos ⟨⟨lo,hi⟩,r'.trans_le (width_max _ _)⟩]
      exact alt (j+1) (by omega) _ lim (.inl ⟨rfl,(tags.want.trans (par.mate hi)).symm⟩)
    · exact (data.upper n (by omega) limit).trans (old.sibling n (by omega) limit)

theorem signerDescent {d' w' z' : MachineState} (ret : Retained x d' w' z' s t)
    (f : Front x d w₀ y u z a b) (launch : Launch x d w₀)
    (meta : _root_.Alias29.U2752.Signer.Scan.Stores.RingMeta.Ordinary z m) {r q : MachineState}
    (path : DescentLog x.h (_root_.Alias29.U2752.Verifier.Forward.depth ret.a) k r q)
    (hi : k ≤ 44) (par : Params ret.a r) (fr : Frame m r)
    (input : RowInput (_root_.Alias29.U2752.Verifier.Forward.depth ret.a) (k+1) r)
    (above : k+2 ≤ 45 → AllAt ret.a
      (rowNodes (widen (packed x.p)) (U (sampled x.sk x.h) x.h)) (k+2) r)
    (old : Written ret.a (widen (packed x.p)) (U (sampled x.sk x.h) x.h) (k+1) r) :
    Written ret.a (widen (packed x.p)) (U (sampled x.sk x.h) x.h) 1 q := by
  induction path with
  | done => exact old
  | @step k r g q row rest ih =>
    have next := (layer row input par (by omega)).2
    refine ih (by omega) (par.move row.frame) (fr.trans row.frame) next ?_ ?_
    · intro _
      exact (signerRows ret f launch meta).turn row (by omega) (by omega)
        par fr input (fun _ => above (by omega))
    · exact signerTurn ret f launch meta row (by omega) (by omega)
        par fr input (fun _ => above (by omega)) old

#print axioms signerTurn
#print axioms signerDescent
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
