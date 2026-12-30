import SignLogHT3Path2752
import SignLogCapNormalize2752
import SignLogCapLand2752
import SignLogSlice2752

/-! See docs/reduction/SignLogCapReenter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers.Reentry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Frame Request Keep Fields Counter cursor)
open Attached.Route.LowerCall (parent)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Shortage (Ans)
open LogCap (extra revealEntry)
open TargetStages (canonical canonical_saved start stop successPC missPC install)
open TargetStages.Issue (Prefix)
open PathWindow (slice slice_at slice_run)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

private def args : Layer → List (BitVec 32)
  | .ht1 => [0x02013423,0x81013583,0x0135d593,0x3e0020ef]
  | .ht0 => [0x02013423,0x81013583,0x0095d593,0x7d8010ef]
  | .ht2 => []

variable {l : Layer} {s t old decoded : MachineState} {p : Place} {n b : Nat} {A : Word → Prop}

private def advance (l : Layer) (lower : l ≠ .ht2) : Result :=
  (symRun {} (args l) (revealEntry l) 4).get (by
    cases l <;> first | contradiction | decide +kernel)

private theorem unique_end {u : MachineState} {j c d : Nat}
    (r : Steps image s j c t) (q : Steps image s j d u) : t = u := by
  induction r generalizing d with
  | refl => cases q; rfl
  | step op step _ ih =>
    cases q with
    | step op' step' tail =>
      cases Option.some.inj (op.symm.trans op')
      cases Option.some.inj (step.symm.trans step')
      exact ih tail

theorem reveal_prefix (h : Hash) (lower : l ≠ .ht2) (pc : s.pc = revealEntry l)
    (base : s.getReg .x2 = 0x18d0) (steps : Steps image s 4 4 t) :
    Prefix image h (stop l) s t 4 := by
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
  have site : CodeAt (slice (revealEntry l) (args l)) (revealEntry l) (args l) := by
    cases l <;> first | contradiction | exact slice_at (by decide) (by decide) (by decide)
  have clear : ∀ u : MachineState, (revealEntry l).toNat ≤ u.pc.toNat →
      u.pc.toNat < (revealEntry l).toNat + 4 * (args l).length → ¬ stop l u := by
    intro u lo hi
    rintro (eq|eq|eq) <;> rw [eq] at lo hi <;> cases l <;>
      first | contradiction | exact absurd lo (by decide) | exact absurd hi (by decide)
  obtain ⟨run,quiet⟩ := slice_run code clear (symRun_sound ex site s pc ok)
  have actual : Steps image s 4 4 ((advance l lower).toState s) := by
    cases l <;> first | contradiction | exact run
  rw [unique_end steps actual]
  cases l <;> first | contradiction | exact (quiet.sound h).1

private theorem away (x : Word) (keep : Keep extra x) :
    x ≠ 0x18f0 ∧ x ≠ 0x18f8 ∧ x ≠ 0x1908 := by
  rcases keep with a|a|a|a|a
  · refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact absurd a (by unfold RetryWord; decide)
  · refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact absurd a (by unfold Bitmap.Region; decide)
  · rcases a with a|⟨i,hi,rfl⟩
    · rcases a with reg|seed|pack
      · refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact absurd reg (by unfold SavedPath.region; decide)
      · rcases seed with rfl|rfl <;> decide
      · have bounds := pack.bounds
        refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact absurd bounds (by decide)
    · have lo : 0x58200 ≤ (BitVec.ofNat 64 (0x58200 + 8*i)).toNat := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [e] at lo <;> exact absurd lo (by decide)
  · refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact absurd a (by unfold Counter; decide)
  · refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact absurd a (by unfold Fields; decide)

private theorem preserve (s : MachineState) (target cur : ℕ) (pc x : Word)
    (a : x ≠ 0x18f0 ∧ x ≠ 0x18f8 ∧ x ≠ 0x1908) :
    (install s target cur pc).getMem x = s.getMem x := by
  simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by exact a.2.2),
    MachineState.getMem_setMem_ne (by exact a.2.1),MachineState.getMem_setMem_ne (by exact a.1)]

-- SignLogOwnerReferenceCarry2752.md
theorem restartDecoded {v tree : MachineState} {g : Hash} {mark : Uniform2752.Digest.Mark}
    (input : ShrincsGolf.Input sub.sizes .sign)
    (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (h : Hash) (lower : l ≠ .ht2) (dec : Stores.Decoded (canonical v p) p) (target : ℕ) :
    let d := canonical v p
    ∃ t, Prefix image h (stop l) (start v p target l) t 4 ∧
      Request extra d d p (2^25-1) 25 l t ∧ allCounts (Bitmap.mem t) ∧
      t.getMem 0x18f0 = BitVec.ofNat 64 target := by
  intro d
  obtain ⟨fs,scan⟩ := ready
  have high := scan.carry.high
  have paid : v.getMem 0x18d8 = 0 := BitVec.eq_of_toNat_eq scan.paid
  obtain ⟨saved,tab⟩ := TargetStages.savedDecoded input high scan.ix paid scan.carry.counts p dec
  let r := install d target (cursor p l) (revealEntry l)
  have frame : Frame extra d r := fun x hx => preserve d target (cursor p l) (revealEntry l) x (away x hx)
  have entry : start v p target l = r := by cases l <;> first | contradiction | rfl
  have prev := saved.move frame (show r.getReg .x2 = 0x18d0 from saved.base)
  obtain ⟨t,steps,req,keep⟩ := LogCap.reveal_request (l := l) (s := r) lower rfl prev
    LogCap.extra_skip rfl
  rw [entry]
  refine ⟨t,reveal_prefix (s := r) h lower rfl prev.base steps,req,tab.preserve ?_,(keep 0x18f0 (by decide)).trans ?_⟩
  · intro x hx
    have lo := hx.bounds.1
    have ne : x ≠ 0x18f0 ∧ x ≠ 0x18f8 ∧ x ≠ 0x1908 := by
      refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact absurd lo (by decide)
    exact (keep x ne.2.1).trans (preserve d target (cursor p l) (revealEntry l) x ne)
  · rfl

theorem restart {v tree : MachineState} {g : Hash} {mark : Uniform2752.Digest.Mark}
    (input : ShrincsGolf.Input sub.sizes .sign)
    (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (h : Hash) (lower : l ≠ .ht2) (zero : p.1.val = 0) (target : ℕ) :
    let d := canonical v p
    ∃ t, Prefix image h (stop l) (start v p target l) t 4 ∧
      Request extra d d p (2^25-1) 25 l t ∧ allCounts (Bitmap.mem t) ∧
      t.getMem 0x18f0 = BitVec.ofNat 64 target :=
  restartDecoded input ready h lower (TargetStages.canonical_coords v p zero) target

theorem prepared {v tree : MachineState} {g : Hash} {mark : Uniform2752.Digest.Mark}
    {ι : Type} {h : Hash} {c : Fin (newCT (parent l).idx)} {f : ι → Ans} {xs : List ι}
    (input : ShrincsGolf.Input sub.sizes .sign)
    (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (lower : l ≠ .ht2) (zero : p.1.val = 0) (target : ℕ)
    (body : ∀ t, Request extra (canonical v p) (canonical v p) p (2^25-1) 25 l t →
      allCounts (Bitmap.mem t) → t.getMem 0x18f0 = BitVec.ofNat 64 target →
      OrderedAfter h p l c f xs t) :
    Prepared h p l c f xs (start v p target l) := by
  obtain ⟨t,pre,req,tab,word⟩ := restart input ready h lower zero target
  exact ⟨t,_,_,_,_,4,pre,by decide,req,tab,body t req tab word⟩

#print axioms unique_end
#print axioms reveal_prefix
#print axioms away
#print axioms preserve
#print axioms restartDecoded
#print axioms restart
#print axioms prepared
end Alias29.U2752.SignerLog.Scan.Offers.Reentry
