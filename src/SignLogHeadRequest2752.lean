import SignLogCapBuilder2752
import SignLogCapReturn2752

/-! Four steps from each lower reveal boundary to the next tree request. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan (RetryWord)
open Signer.Scan.Attached (Layer treePC resultPC afterReveal TreeCall)
open Signer.Scan.Attached.Route (Request Saved Frame Fields Counter cursor index_word)
open SignerLog (image)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def revealEntry : Layer → Word
  | .ht1 => afterReveal .ht2
  | .ht0 => afterReveal .ht1
  | .ht2 => 0

private def args : Layer → List (BitVec 32)
  | .ht1 => [0x02013423,0x81013583,0x0135d593,0x3e0020ef]
  | .ht0 => [0x02013423,0x81013583,0x0095d593,0x7d8010ef]
  | .ht2 => []

variable {l : Layer} {s t old decoded : MachineState} {p : Place} {n b : Nat} {A : Word → Prop}

private def advance (l : Layer) (lower : l ≠ .ht2) : Result :=
  (symRun {} (args l) (revealEntry l) 4).get (by
    cases l <;> first | contradiction | decide +kernel)

theorem reveal_call (lower : l ≠ .ht2) (pc : s.pc = revealEntry l)
    (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s 4 4 t ∧ TreeCall l (Signer.Scan.Attached.Route.shift l) s t ∧
      t.getReg .x2 = 0x18d0 ∧ ∀ x, x ≠ 0x18f8 → t.getMem x = s.getMem x := by
  have code : CodeAt image (revealEntry l) (args l) := by
    cases l
    · contradiction
    · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
    · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have ex : symRun {} (args l) (revealEntry l) 4 = some (advance l lower) :=
    (Option.some_get _).symm
  have ok : (advance l lower).obligs s := by
    cases l
    · contradiction
    · change Signer.Scan.Attached.next1.res.obligs s
      simp only [Result.obligs,Signer.Scan.Attached.next1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
      decide
    · change Signer.Scan.Attached.next0.res.obligs s
      simp only [Result.obligs,Signer.Scan.Attached.next0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
      decide
  have run := symRun_sound ex code s pc ok
  have mem (x : Word) : ((advance l lower).toState s).getMem x =
      if x = 0x18f8 then 0 else s.getMem x := by
    have eq : ((advance l lower).toState s).mem = (Signer.Scan.Attached.next1.res.toState s).mem := by
      cases l <;> first | contradiction | rfl
    rw [MachineState.getMem,eq]
    change (Signer.Scan.Attached.next1.res.toState s).getMem x = _
    simp only [Result.toState_getMem,Signer.Scan.Attached.next1.res,memEval,Addr.eval,E.eval,base]
    rfl
  refine ⟨(advance l lower).toState s,?_,⟨?_,?_,?_,by rw [mem,if_pos rfl]⟩,?_,
    fun x hx => (mem x).trans (if_neg hx)⟩
  · cases l <;> first | contradiction | exact run
  · cases l <;> first | contradiction | rfl
  · cases l <;> first | contradiction | rfl
  · cases l
    · contradiction
    · change s.getMem (s.getReg .x2 + 0xfffffffffffff810#64) >>> (19 : Nat) = _
      rw [base] <;> rfl
    · change s.getMem (s.getReg .x2 + 0xfffffffffffff810#64) >>> (9 : Nat) = _
      rw [base] <;> rfl
  · cases l <;> first | contradiction | exact base

theorem reveal_request (lower : l ≠ .ht2) (pc : s.pc = revealEntry l)
    (prev : Saved A old decoded p n b s) (skip : ¬ A 0x18f8)
    (dst : s.getMem 0x1908 = Signer.Scan.HT3.dst (cursor p l)) :
    ∃ t, Steps image s 4 4 t ∧ Request A old decoded p n b l t ∧
      ∀ x, x ≠ 0x18f8 → t.getMem x = s.getMem x := by
  obtain ⟨u,run,⟨atTree,link,index,pad⟩,base,keep⟩ := reveal_call lower pc prev.base
  have frame : Frame A s u := by
    intro x hx
    apply keep
    rintro rfl
    rcases hx with a|a|a|a|a
    · exact absurd a (by unfold RetryWord; decide)
    · exact absurd a (by unfold Signer.Scan.Bitmap.Region; decide)
    · exact skip a
    · exact absurd a (by unfold Counter; decide)
    · exact absurd a (by unfold Fields; decide)
  exact ⟨u,run,⟨prev.move frame base,atTree,link,by rw [index_word frame]; exact index,
    pad,(keep _ (by decide)).trans dst⟩,keep⟩

theorem extra_skip : ¬ extra 0x18f8 := by
  rintro (prior|⟨i,hi,eq⟩)
  · rcases prior with reg|seed|pack
    · exact absurd reg (by unfold Signer.Scan.SavedPath.region; decide)
    · exact absurd seed (by decide)
    · exact absurd pack.bounds (by decide)
  · have h : 0x18f8 = (BitVec.ofNat 64 (0x58200 + 8*i)).toNat := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem from_reveal {h : Hash} (lower : l ≠ .ht2) (pc : s.pc = revealEntry l)
    (prev : Saved extra old decoded p n b s)
    (dst : s.getMem 0x1908 = Signer.Scan.HT3.dst (cursor p l))
    (body : ∀ u, Request extra old decoded p n b l u →
      (∀ x, x ≠ 0x18f8 → u.getMem x = s.getMem x) → SearchRun h extra p l u) :
    ∃ u t, Request extra old decoded p n b l u ∧ Signer.Scan.Attached.Route.Report extra p l u t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 (4 + ((rowCost l).2 - 3082492)) := by
  obtain ⟨u,run,req,mem⟩ := reveal_request lower pc prev extra_skip dst
  obtain ⟨t,out,tail⟩ := report req (body u req mem)
  exact ⟨u,t,req,out,FixedSegment.steps run tail⟩

end Alias29.U2752.LogCap
