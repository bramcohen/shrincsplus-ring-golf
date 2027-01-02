import SignCounts2752
import SignUpperStartup
import SignHalfTable2752
import SignLogOwnerPrimed2752
import SignLogRingLegal2752
import SignLogA5Choices2752

/-! R3oOwner2752 §2. One table and legal inputs at arbitrary addresses. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Stores.Menu (High)
open RingRows.Twin (Legal)
open Attached.Route (height)
open Retry.A5 (emptyChoices)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure FixedBoot (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (v : MachineState) : Prop where
  table : Signer.HalfDecode.Table v
  frame : ∀ q : Word, 0x40000 ≤ q.toNat →
    v.getMem q = (initialState legacy2752 .sign input).getMem q

theorem initialZero (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (q : Word) (lo : 80 ≤ q.toNat) (hi : q.toNat < 0xff6000) :
    (initialState legacy2752 .sign input).getMem q = 0 := by
  have base : dataBase (legacy2752.image .sign) = 0xff6000 := Signer.base_eq
  have len : (legacy2752.image .sign).data.length = 40960 := Signer.data_length
  exact initialState_sign_getMem_zero legacy2752 input q rfl rfl lo
    (by rw [base]; exact hi) (by rw [base,len]; decide)

theorem fixedBoot (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    ∃ v, FixedBoot input v := by
  let s := (initialState legacy2752 .sign input).setPC 4332
  obtain ⟨v,_,_,_,_,_,done⟩ := Signer.Counts.run (s := s) rfl
    (fun q lo hi => initialZero input q (by omega) (by omega))
  exact ⟨v,Signer.HalfDecode.from_counts done.ht0,fun q lo => done.frame q (.inr lo)⟩

/-- Use the same completed boot for the half table and every local seek count row. -/
theorem fixedBootWithCounts (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    ∃ v, FixedBoot input v ∧ allCounts (Bitmap.mem v) := by
  let s := (initialState legacy2752 .sign input).setPC 4332
  obtain ⟨u, _, _, _, _, _, counts⟩ := Signer.Counts.run (s := s) rfl
    (fun q lo hi => initialZero input q (by omega) (by omega))
  obtain ⟨v, _, row⟩ := Signer.Narrow.run counts.pc
  exact ⟨v, ⟨Signer.HalfDecode.from_counts (row.tables counts.ht3 counts.ht0).2,
    fun q lo => (row.frame q (.inr (by omega))).trans (counts.frame q (.inr lo))⟩,
    allCounts.from_rows counts row (fun _ _ => rfl)⟩

theorem dummyPick (p : Place) :
    ∃ a, Uniform2752.Digest.pick (fun _ => 0) a = some p := by
  have pos : 0 < Alias29.rawMass p := by
    unfold Alias29.rawMass Alias29.multiplicity
    split_ifs <;> decide
  let choice : Uniform2752.Digest.Choice p := (0,⟨0,pos⟩,(0,0),0,0)
  let packet : Uniform2752.Digest.Packet := ⟨p,choice⟩
  let a := Uniform2752.Digest.layout.symm (packet,0)
  have eq : Uniform2752.Digest.layout a = (packet,0) :=
    Uniform2752.Digest.layout.apply_symm_apply _
  refine ⟨a.val,?_⟩
  rw [Uniform2752.Digest.pick,dif_pos a.property]
  change (if (Uniform2752.Digest.layout a).2 = 0 then
    some (Uniform2752.Digest.layout a).1.1 else none) = some p
  rw [eq]
  rfl

variable {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {v : MachineState} {mark : Mark} {a : BitVec 256} {p : Place}

theorem FixedBoot.primed (boot : FixedBoot input v) (sa : Salt) (target : ℕ)
    (pick : Uniform2752.Digest.pick mark a = some p) :
    let s := ownerStart v sa a p target
    Primed p a sa (s.setPC 0x69cc) ∧ Legal (height p).value.toNat (s.setPC 0x69cc) ∧
      emptyChoices (s.setPC 0x69cc) := by
  intro s
  have high : High (initialState legacy2752 .sign input) v :=
    fun q lo => boot.frame q (by omega)
  have zero := (boot.frame 0x70010 (by decide)).trans (salt_initial input)
  obtain ⟨params,ht,base⟩ := owner_parameters input high sa a p target
  have buf := startup_buffers (v := v) input (fun q lo _ => boot.frame q (by omega)) sa target pick
  have salt := salt_start zero sa a p target
  refine ⟨⟨rfl,base,ht,?_,?_,?_,?_⟩,legal_owner input high pick sa target,?_⟩
  · exact params.keep (fun _ _ => rfl) rfl
  · apply (PathData.loaded input).transfer
    intro x lo _
    exact (install_above _ _ _ _ x (by omega)).trans
      ((decode_above _ _ _ _ x (by omega)).trans (high x (by omega)))
  · exact ⟨buf.path.move (fun _ _ _ => rfl) (fun _ _ => rfl),buf.empty.transfer (fun _ _ _ => rfl)⟩
  · exact ⟨salt.lo,salt.hi,salt.pad⟩
  · intro q lo hi
    change s.getMem q = 0
    exact (install_above _ _ _ _ q (by omega)).trans
      ((decode_above v sa a p q (by omega)).trans
        ((boot.frame q (by omega)).trans (initialZero input q (by omega) (by omega))))

#print axioms initialZero
#print axioms fixedBoot
#print axioms fixedBootWithCounts
#print axioms dummyPick
#print axioms FixedBoot.primed
end Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
