import SignLogStartupCode2752
import SignLogHT3Path2752
import SignSelectedSetup
import SignLogPaid2752

/-! Call HT3 on the loaded failure-log signer. After a successful return,
copy the selected tree, compute tokens and build the two count tables.
Keep the saved heap and all 27 failure-log words at the same endpoint. -/
namespace Alias29.U2752.SignerLog.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Alias29.U2752.Signer.Scan
open PaidSign (Piece)
open Uniform2752.Digest (Mark)
open Scan (initial_sign_eq)
open Log (LOG)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000

variable {s t u entry : MachineState} {mark : Mark} {h : Hash}
    {input : ShrincsGolf.Input sub.sizes .sign}

theorem start (sk : SecretKey) (m : Message) :
    let s := initialState sub .sign (sk,m)
    Steps image s 4 4 (Signer.Entry.treeState s) ∧
    Signer.Entry.Invocation sk m s (Signer.Entry.treeState s) := by
  erw [initial_sign_eq (sk,m)]
  have code : CodeAt image 0x1000 Signer.Entry.callCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have init := Signer.Entry.initial sk m
  exact ⟨symRun_sound Signer.Entry.setup code _ init.pc True.intro,Signer.Entry.arguments init⟩

private theorem dispatch (pc : t.pc = 0x1010) :
    Steps image t 1 1 (t.setPC (if t.getReg .x10 = 0 then 0x1014 else 0x1018)) := by
  have code : CodeAt image 0x1010 [0x00051463] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have op : fetch image t = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at code 0 _ rfl t pc).trans rfl
  refine .step op ?_ (.refl _)
  rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, CmpOp.eval, pc,
    show t.getReg .x0 = 0 from rfl, if_congr bne_iff_ne rfl rfl,ite_not]
  rfl

theorem miss (pc : t.pc = 0x1010) (bad : t.getReg .x10 = 0) :
    Steps image t 2 2 (t.setPC 0x136c) := by
  have path := dispatch pc
  rw [if_pos bad] at path
  have code : CodeAt image 0x1014 [0x3580006f] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have jump : fetch image (t.setPC 0x1014) = some (.base (.JAL .x0 0x358)) :=
    (CodeAt.fetch_at code 0 _ rfl _ rfl).trans rfl
  exact path.trans (.step jump rfl (.refl _))

theorem reject (pc : t.pc = 0x1010) (bad : t.getReg .x10 = 0) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+5) t) =
      ⟨.failure, halt (t.setPC 0x136c), 5, 0⟩ := by
  rw [show fuel+5 = fuel+3+2 from rfl,(miss pc bad).execute,evalWithAnswerFn_map,
    Scan.failure' rfl]
  rfl

structure AtCounts (entry : MachineState) (mark : Mark) (t u : MachineState) : Prop where
  choice : Chosen entry mark t
  tables : ∃ s, Signer.Counts.Done s u
  heap : ∀ i, 2 ≤ i → i < 824 →
    Signer.SaveTop.Saved (t.setPC 0x1018) u (Signer.SaveTop.source t) i
  setup : Counted entry mark u
  high : ∀ x : Word, 0x58000 ≤ x.toNat → u.getMem x = t.getMem x

theorem AtCounts.history (data : AtCounts entry mark t u) (i : Nat) (hi : i ≤ 26) :
    u.getMem (BitVec.ofNat 64 (0x58200+8*i)) = t.getMem (BitVec.ofNat 64 (0x58200+8*i)) := by
  apply data.high
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

/-- Include the nonzero dispatch at 0x1010. No oracle step occurs
between the selected return and the second count return at 0x1114. -/
theorem selected (pc : t.pc = 0x1010) (hit : t.getReg .x10 ≠ 0)
    (choice : Chosen (initialState sub .sign input) mark t) :
    ∃ u j c, j ≤ 51861 ∧ c ≤ 51879 ∧ Steps image t j c u ∧
      AtCounts (initialState sub .sign input) mark t u := by
  have branch := dispatch pc
  rw [if_neg hit] at branch
  rw [initial_sign_eq] at choice ⊢
  obtain ⟨u,j,c,hj,hc,run,tables,heap,setup,frame⟩ := choice.run_counts_high
  exact ⟨u,_,_,by omega,by omega,branch.trans (Code.from_copy rfl run),
    choice,tables,heap,setup,frame⟩

/-- Isolate the HT3 obligation. A nonzero return must preserve the
count word in the gap between bitmap regions. On a miss the machine
halts before any continuation or seed call. -/
theorem to_counts (sk : SecretKey) (m : Message) {blocks : Nat}
    (tree : ∀ s, Signer.Entry.Invocation sk m (initialState sub .sign (sk,m)) s →
      Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 →
        Chosen (initialState sub .sign (sk,m)) mark t ∧
        t.getMem LOG = (initialState sub .sign (sk,m)).getMem LOG)) s blocks) :
    let z := initialState sub .sign (sk,m)
    Piece image h (fun u => ∃ t, AtCounts z mark t u ∧ u.getMem LOG = z.getMem LOG) z blocks := by
  let z := initialState sub .sign (sk,m)
  let post := fun u => ∃ t, AtCounts z mark t u ∧ u.getMem LOG = z.getMem LOG
  obtain ⟨run,inv⟩ := start sk m
  have body : Piece image h post (Signer.Entry.treeState z) (blocks+0) := by
    apply (tree _ inv).bind
    rintro t ⟨pc,ok⟩
    by_cases bad : t.getReg .x10 = 0
    · have closed : FixedSegment image h (fun _ => False) t 0 5 :=
        .steps (miss pc bad) (Scan.reject' rfl)
      exact ⟨_,closed.bind (b' := 0) (o' := 0) (final := post) (fun _ no => no.elim)⟩
    · obtain ⟨choice,keep⟩ := ok bad
      obtain ⟨u,_,_,_,_,steps,data⟩ := selected pc bad choice
      exact ⟨_,.steps steps (.next ⟨t,data,(data.high LOG (by decide)).trans keep⟩)⟩
  obtain ⟨_,tail⟩ := body
  exact ⟨_,.steps run tail⟩

#print axioms start
#print axioms miss
#print axioms reject
#print axioms AtCounts.history
#print axioms selected
#print axioms to_counts
end Alias29.U2752.SignerLog.Startup
