import SignHeadThrough

/-! Recover the count tables, payload and the two saved quotients
together on entering the first scan. -/
namespace Alias29.U2752.Signer.Scan.VisitData.SavedScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place)
open Uniform2752.Visit.HT3 (OpenScan)
open Alias29.U2752.Top (Top2752)
open HT3.Opening (Roots projected)
open PaidSign (Piece)
open Attached (Layer)
open Attached.Route.HeadTrail (Blank)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {tree old : MachineState} {h : Hash} {S : OpenScan} {t : Top2752 S.toScan}
  {p : Place} {r : Nat} {seek : Layer → Nat}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

theorem start (roots : Roots tree (S.chosen t.out)) (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = (initialState legacy2752 .sign input).getMem a) (h : Hash) :
    let z := initialState legacy2752 .sign input
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧ SavedScan z tree v S t h (2^25) 26 ([],fun _ => 0) ∧
      FixedSegment image h (Eq v) (tree.setPC 0x1018) 1 55524 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  intro z
  obtain ⟨v,j,c,hj,hc,live,high,⟨_,_,_,count,row,keep⟩,path,run⟩ := roots.start_rows state frame h
  have cache := projected.mp live.tables.2
  have choice := roots.chosen state frame
  have mem : memory z (TopTokens.mark (S.pair t.out)) (Bitmap.mem v) := by
    refine ⟨⟨⟨tree,choice,SavedPath.projected.mpr cache.data⟩,allCounts.from_rows count row keep⟩,
      Stores.Menu.payload_iff.mpr ?_⟩
    intro x hx
    exact (high x (by omega)).trans (frame x (.inl (.inr (.inr hx))))
  exact ⟨v,j,c,hj,hc,⟨roots,cache,high,⟨live.fuel,live.slot,live.paid,live.length,live.tape,
    live.ready,live.target,live.tables.1,mem⟩,choice⟩,path,run⟩

/-- The allowance includes one seed call, every digest in order and
the paid visit through owner search or the earlier retry. -/
theorem first_funded (roots : Roots tree (S.chosen t.out)) (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = (initialState legacy2752 .sign input).getMem a)
    (blank : Blank tree) (limit : r < 2^25)
    (skip : ∀ i, i < r → Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h i)) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h r)) = some p)
    (rest : Remaining (initialState legacy2752 .sign input) tree S t h (2^25 - (r+1)) 25 [] p seek) :
    let z := initialState legacy2752 .sign input
    let bound := r+2 + price p seek
    Piece image h (Endpoint h (tree.setPC 0x1018) bound
      (FundedReceipt z tree S t h (2^25 - (r+1)) 25 [] p seek)) (tree.setPC 0x1018) bound := by
  intro z bound
  obtain ⟨v,_,_,_,_,scan,path,_⟩ := start roots state frame h
  have slots : 2^25 - (r+1) + r + 1 = 2^25 := by omega
  have step := through_funded (n := 2^25 - (r+1)) (r := r) (b := 25) (old := v) (input := input)
    (h := h) (S := S) (t := t) (p := p) (st := ([],fun _ => 0))
    (by rw [slots]; exact scan) blank
    (fun i lo hi => skip _ (by omega))
    (by unfold answer; rw [show 2^25 - (2^25 - (r+1) + 1) = r by omega]; exact hit) rest
  apply reached
  rw [show bound = 1 + (r+1 + price p seek) by unfold bound; omega]
  refine Piece.bind ⟨_,path⟩ ?_
  rintro _ rfl
  refine Piece.bind (c := 0) step ?_
  exact fun _ receipt => ⟨0,.next receipt.1⟩

theorem first (roots : Roots tree (S.chosen t.out)) (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = (initialState legacy2752 .sign input).getMem a)
    (blank : Blank tree) (limit : r < 2^25)
    (skip : ∀ i, i < r → Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h i)) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h r)) = some p)
    (rest : Remaining (initialState legacy2752 .sign input) tree S t h (2^25 - (r+1)) 25 [] p seek) :
    let z := initialState legacy2752 .sign input
    let bound := r+2 + price p seek
    Piece image h (Endpoint h (tree.setPC 0x1018) bound
      (Receipt z tree S t h (2^25 - (r+1)) 25 [] p seek)) (tree.setPC 0x1018) bound := by
  exact forget_credit (first_funded roots state frame blank limit skip hit rest)

#print axioms start
#print axioms first_funded
#print axioms first
end Alias29.U2752.Signer.Scan.VisitData.SavedScan
