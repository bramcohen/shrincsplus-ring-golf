import ReaderRoundSelected2752
import SignLogA5Actual2752

/-! Installed HT3 round determinism. See ReaderRoundCells2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Top (leaves triples)
open Alias29.U2752.Top.Mem (TopCompletion completeTop topSourceDeterminism topRoundDeterminism)
open Signer.Entry (treeState)
open Signer.SaveTop (source)
open Signer.Scan (chosenPair)
open SignerLog (image sub)
open SignerLog.HT3Clear (CommonPrefix dualTrace)
open SignerLog.HT3Walk (WalkReturn Inventory Records InList listStart listEnd
  installedBatchInsertion initialInventory)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def InstalledTop (sk : SecretKey) (m : Message) (h : Hash) (t : MachineState)
    (qs : List Query) : Prop :=
  ∃ s i n, CommonPrefix h (treeState (tailEntry sk m)) s i ∧
    TopCompletion (evalWithAnswerFn h (leaves sk)) s h t n qs

theorem installedTopExists (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ t qs, InstalledTop sk m h t qs := by
  have inputs : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) :=
    (loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
      .sign (sk,m) SignerLog.size_lt_limit).inputs
  have key : readBuffer (treeState (tailEntry sk m)) 0 32 = sk := (Prod.mk.inj inputs).1
  obtain ⟨s,i,path,seek⟩ := beforeTip (s := treeState (tailEntry sk m)) rfl rfl rfl key h
  obtain ⟨t,n,run,_⟩ := completeTop seek h
  exact ⟨t,_,s,i,n,path,run⟩

variable {sk sk' : SecretKey} {m m' : Message} {h g : Hash} {t v : MachineState}
  {qs rs : List Query}

theorem InstalledTop.occupied (a : InstalledTop sk m h t qs) (hit : t.getReg .x10 = 1) :
    Records t ∧ InList t 2 (t.getReg .x17) ∧ InList t 3 (t.getReg .x18) := by
  obtain ⟨z,i,n,entry,run⟩ := a
  obtain ⟨r,w,k,first,walk,_,priced,_⟩ := pricedReturn sk m h
  have path := entry.1.trans run.path
  have ref := (dualTrace priced).2.1
  have pa := path.finish (.inl run.done) (show i+n ≤ i+n+k by omega)
  have pb := ref.finish (.inl walk.2.1) (show k ≤ i+n+k by omega)
  have eq : t = w := congrArg Prod.fst (pa.symm.trans pb)
  subst w
  have inv : Inventory t := walk.1.inventory installedBatchInsertion (initialInventory first.loaded)
  refine ⟨inv.records,?_⟩
  have ptr {s : MachineState} {j : Nat} {p : Word} (same : t.mem = s.mem)
      (mem : InList s j p) : InList t j p := by
    simp only [InList,listStart,listEnd,MachineState.getMem,same]
    exact mem
  have flag : t.getReg .x10 ≠ 0 := by rw [hit]; decide
  rcases walk.2.2.2 flag with ⟨u,out,_,_,left,right⟩ | ⟨s,m,n,i,j,_,rows,out⟩
  · rw [out.regs .x17 (by decide),out.regs .x18 (by decide)]
    exact ⟨ptr out.mem left,ptr out.mem right⟩
  · have before := inv.congr out.mem.symm
    rw [out.x17,out.x18]
    exact ⟨ptr out.mem (rows.1 (before.outputs 2 le_rfl (by decide)) i out.first.left),
      ptr out.mem (rows.2 (before.outputs 3 (by decide) (by decide)) j out.first.right)⟩

theorem installedTopDeterminism (a : InstalledTop sk m h t qs) (b : InstalledTop sk' m' g v rs)
    (input : triples (evalWithAnswerFn h (leaves sk)) = triples (evalWithAnswerFn g (leaves sk')))
    (same : ∀ q ∈ qs, q ∈ rs → h q = g q) :
    qs = rs ∧ t.getReg .x10 = v.getReg .x10 ∧
      (t.getReg .x10 = 1 → chosenPair t = chosenPair v ∧
        ∀ j, 2 ≤ j → j < 824 → source t j = source v j ∧
          t.getMem (source t j) = v.getMem (source v j) ∧
          t.getMem (source t j + 8) = v.getMem (source v j + 8)) := by
  have valid := a.occupied
  obtain ⟨_,_,_,_,x⟩ := a
  obtain ⟨_,_,_,_,y⟩ := b
  obtain ⟨log,_,flag,pair⟩ := topRoundDeterminism x y input same
  refine ⟨log,flag,?_⟩
  intro hit
  obtain ⟨records,l,r⟩ := valid hit
  exact ⟨pair hit,topSourceDeterminism x y input same hit records l r⟩

#print axioms installedTopExists
#print axioms InstalledTop.occupied
#print axioms installedTopDeterminism
end Alias29.U2752.LogCap.BootProof
