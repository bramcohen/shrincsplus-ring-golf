import SignSavedPath
import SignUpperStartup
import SignMenuPayload2752

/-! The same live scan carries the selected heap, all count tables and
the high payload. No fresh table or heap hypotheses on a paid branch. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Stores.Menu (payloadMemory payload_iff)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree s t u v : MachineState} {h : Hash} {n k : ℕ}
  {mark : Mark} {p : Place} {a : BitVec 256} {st : St} {f : Stage}

namespace VisitData

def nodes (entry : MachineState) (mark : Mark) : Projection := fun m =>
  ∃ tree, Chosen entry mark tree ∧ SavedPath.projection tree m

def memory (entry : MachineState) (mark : Mark) : Projection := fun m =>
  (nodes entry mark m ∧ allCounts m) ∧ payloadMemory entry m

def inv (entry : MachineState) (h : Hash) (mark : Mark) :=
  withMemory entry h (memory entry mark)

theorem stable (entry : MachineState) (mark : Mark) :
    Stable (nodes entry mark) SavedPath.region := by
  refine ⟨SavedPath.retained,?_⟩
  rintro m m' ⟨tree,choice,proof⟩ frame
  exact ⟨tree,choice,(SavedPath.stable tree).keep m m' proof frame⟩

theorem of_rows {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (choice : Chosen (initialState legacy2752 .sign input) mark tree)
    (counted : Counted (initialState legacy2752 .sign input) mark s)
    (counts : Counts.Done u s)
    (saved : ∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (tree.setPC 0x1018) s (SaveTop.source tree) i)
    (row : Narrow.Done s t)
    (frame : ∀ x : Word, 0x10000 ≤ x.toNat → v.getMem x = t.getMem x) :
    memory (initialState legacy2752 .sign input) mark (Bitmap.mem v) := by
  have payload := counted.payload_after_rows row frame
  have high := payload_iff.mp payload
  refine ⟨⟨⟨tree,choice,SavedPath.projected.mpr ⟨?_,?_⟩⟩,
    allCounts.from_rows counts row frame⟩,payload⟩
  · intro i lo hi
    exact saved_preserve lo hi (saved i lo hi)
      (fun a ha _ => (frame _ (by omega)).trans (row.frame a (by omega)))
  · exact (PathData.loaded input).transfer fun x lo _ => high x (by omega)

theorem failed (live : Live entry h mark (inv entry h mark) (n+1) (k+1) st s)
    (site : FailureAt t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ x, RetryWord x ∨ Bitmap.Region x ∨
      (0x50040 ≤ x.toNat ∧ x.toNat < 0x56700) ∨ CountCell x → t.getMem x = s.getMem x) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after entry h mark (inv entry h mark) n k (.retry next)) t 0 := by
  refine Live.failed_with_payload live ((stable entry mark).and stable_allCounts) site base paid ix ?_
  intro x hx
  apply keep
  rcases hx with retry | bm | (heap | high) | cnt
  · exact .inl retry
  · exact .inr (.inl bm)
  · exact .inr (.inr (.inl heap))
  · exact .inl (.inr (by omega))
  · exact .inr (.inr (.inr cnt))

theorem setup {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (choice : Chosen (initialState legacy2752 .sign input) mark tree) (h : Hash) :
    let z := initialState legacy2752 .sign input
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h mark (inv z h mark) (2^25) 26 ([],fun _ => 0) v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  obtain ⟨u,j,c,hj,hc,run,⟨_,counts⟩,saved,counted⟩ := choice.run_counts
  obtain ⟨t,v,row,frame,live,cost⟩ := counted.execute_rows (BeforeSeed.initial input) h
  refine ⟨v,3647+j,c+3776,by omega,by omega,
    live.add_memory (of_rows choice counted counts saved row frame),fun fuel => ?_⟩
  rw [← Nat.add_assoc,run.execute,evalWithAnswerFn_map,cost,charge_charge]

theorem cost {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {blocks : Nat}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (treeRun : let z := initialState legacy2752 .sign (sk,m)
            ∀ u, Entry.Invocation sk m z u →
              Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → Chosen z mark t))
                u blocks)
    (fits : blocks + 1 ≤ T.setup)
    (paid : let z := initialState legacy2752 .sign (sk,m)
            PaidOnly z h mark (inv z h mark) (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState legacy2752 .sign (sk,m)
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
      PaidSign.count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  apply PaidOnly.cost sk m h fee (records_withMemory _ _ _) _ paid
  refine Entry.startup sk m treeRun ?_ fits
  intro x _ _ chosen
  obtain ⟨u,j,c,_,_,run,⟨_,counts⟩,saved,ok⟩ := chosen.run_counts
  refine ⟨_,.steps run (ok.first_of_rows (BeforeSeed.initial (sk,m)) h ?_)⟩
  intro t v row frame live
  exact live.add_memory (of_rows chosen ok counts saved row frame)

#print axioms setup
#print axioms failed
#print axioms cost
end VisitData
end Alias29.U2752.Signer.Scan
