import HT3RootScan2752
import LeafAllChain
import SignVisitData
import SignPathPads
import SignHistoryTrace

/-! Carry the path padding through the successful HT3 root return, both count
calls, the seed and a live scan up to the start of an admitted path. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.HT3.Root (Workspace Readable successCost mark accept aligned)
open LeafMark (Runs)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index

variable {entry tree s t : MachineState} {h : Hash} {n k : Nat} {token : Mark}
  {st : St} {input : ShrincsGolf.Input legacy2752.sizes .sign}

private theorem outside (i : Fin 36) : Outside (pad i) := by
  have hi : 4192 ≤ (pad i).toNat := by rw [pad_nat]; omega
  refine ⟨?_,?_,.inr hi⟩ <;> rintro eq <;> rw [eq] at hi <;> exact absurd hi (by decide)

/-- This projection can be carried along any skipped scan. A failed paid
visit needs its own preservation proof before retry. -/
def padded (entry : MachineState) (token : Mark) : Projection := fun m =>
  VisitData.memory entry token m ∧ ∀ i, m ⟨pad i,outside i⟩ = 0

def paddedInv (entry : MachineState) (h : Hash) (token : Mark) :=
  withMemory entry h (padded entry token)

theorem unpad (l : Live entry h token (paddedInv entry h token) n k st s) :
    Live entry h token (VisitData.inv entry h token) n k st s ∧ ZeroPads s :=
  ⟨l.project (P := padded entry token) (Q := VisitData.memory entry token)
    (fun _ keep => keep.1),l.tables.2.2⟩

theorem selected_setup (choice : Chosen (initialState legacy2752 .sign input) token tree)
    (zero : ZeroPads tree) (h : Hash) :
    let z := initialState legacy2752 .sign input
    ∃ v j c, Runs .sign h (tree.setPC 0x1018) v j c 1 ∧ j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h token (paddedInv z h token) (2^25) 26 ([],fun _ => 0) v ∧ SamePads tree v := by
  obtain ⟨u,j,c,hj,hc,run,⟨_,counts⟩,saved,counted,keep⟩ := choice.run_counts_high
  obtain ⟨t,v,row,frame,live,cost⟩ := counted.execute_rows (BeforeSeed.initial input) h
  have pads : SamePads tree v := by
    apply same_of_range
    intro x lo _
    exact (frame x (by omega)).trans ((row.frame x (by omega)).trans (keep x (by omega)))
  have data := VisitData.of_rows choice counted counts saved row frame
  have path : Runs .sign h u v 3647 3776 1 := cost
  exact ⟨v,_,_,LeafAll.join (LeafAll.steps (m := .sign) run) path,by omega,by omega,
    live.add_memory (P := padded _ token) ⟨data,pads.zero zero⟩,pads⟩

/-- The successful root branch, table setup and seed use one HASH in all. -/
theorem root_setup {m i j : Nat}
    (ready : Alias29.U2752.HT3.Root.Ready s 0x5808 0x1010 m n)
    (first : TopCombine.First (TopBatch.prepared s) m n i j)
    (safe : Readable s i j)
    (space : Workspace (initialState legacy2752 .sign input) s)
    (zero : ZeroPads s) (h : Hash) :
    let z := initialState legacy2752 .sign input
    ∃ v a c, Runs .sign h s v a c 1 ∧ a ≤ successCost n i j + 55508 ∧
      c ≤ successCost n i j + 55655 ∧ SamePads s v ∧
      Live z h (mark s i j) (paddedInv z h (mark s i j)) (2^25) 26 ([],fun _ => 0) v := by
  obtain ⟨u,scan,out⟩ := accept TopBatch.signer_batch TopCall.signer ready first (aligned safe)
  have next := Entry.selected (t := u) out.pc (by rw [out.flag]; decide)
  have keep : SamePads s u := fun i => congrFun out.mem (pad i)
  obtain ⟨v,a,c,run,ha,hc,live,pads⟩ :=
    selected_setup (out.chosen safe space) (keep.zero zero) h
  exact ⟨v,_,_,LeafAll.join (LeafAll.steps (m := .sign) (scan.trans next)) run,
    by omega,by omega,keep.trans pads,live⟩

def scanned (entry : MachineState) (h : Hash) (token : Mark)
    (n k : Nat) (st : St) (s t : MachineState) : Prop :=
  let a := h (SaltWire.index entry h (2^25 - (n+1)))
  match Digest.select token st.1 a with
  | none =>
    if n = 0 then t.pc = 0x136c else
      Live entry h token (paddedInv entry h token) n (k+1)
        (st.1,Function.update st.2 (Refresh.pos (2^25) n) a) t
  | some p => AttachedEntry entry h s t n k a p ∧ ZeroPads t

/-- Skip to the next live scan or exhaust the counter. On admission, include
the 310 instructions from both history tests to the HT3 path at 0x1b48. -/
theorem scan (live : Live entry h token (paddedInv entry h token) (n+1) (k+1) st s) :
    TFixed image h (scanned entry h token n k st s)
      s [SaltWire.index entry h (2^25 - (n+1))] 1 672 := by
  let a := h (SaltWire.index entry h (2^25 - (n+1)))
  refine (live.tscan (records_withMemory _ _ _)).bind (tr' := []) (b' := 0) (o' := 424) ?_
  intro t result
  unfold Scanned at result
  dsimp only at result
  cases sel : Digest.select token st.1 a with
  | none =>
    rw [sel] at result
    refine (TFixed.next ?_).weaken le_rfl (by decide)
    unfold scanned
    dsimp only
    rw [sel]
    exact result
  | some p =>
    rw [sel] at result
    obtain ⟨u,run,hit⟩ := live.attached sel (t := t) result
    refine TFixed.steps run (.next ?_)
    unfold scanned
    dsimp only
    rw [sel]
    exact ⟨hit,(attached hit).zero (unpad live).2⟩

#print axioms selected_setup
#print axioms root_setup
#print axioms scan
end Alias29.U2752.Signer.Scan.PathWire
