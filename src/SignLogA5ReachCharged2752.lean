import SignLogA5ReachDecode2752
import SignLogA5ReachCounted2752
import SignLogA5ReachIssue2752
import SignLogCapIssueOwnerLoop2752
import SignLogCapIssueSelected2752

/-! Reduce successful paid halts to owner transitions. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Alias29.U2752.LogCap
open SignerLog.History (im)
open Signer.Scan (Paying AttachedEntry)
open Signer.Scan.Attached.Route (Ring SameSalt)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark)
open Alias29.Images.FieldTree (Node)
open Signer.TopTokens (mark)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
attribute [local irreducible] SaltWire.index SaltWire.hide

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan (reply)
open SignerLog.Scan.TargetStages.RowWindow (Charge)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)

def SelectedCheck (z tree : MachineState) (h : Hash) (tag : Mark) (m : Message)
    (pk : PublicKey) : Prop :=
  ∀ i j fs s p u d R A Y T, Arrived z h s → ScanAt z tree h tag fs i j s →
    selectPhys tag fs (h (SaltWire.index z h i)) = some p →
    Paying s u i (h (SaltWire.index z h i)) p →
    (∃ r c, Steps im (reply s (h (SaltWire.index z h i))) r c u ∧ c ≤ 413) →
    Steps im u 310 424 d →
    AttachedEntry z h s d (2^25-(i+1)) (26-(j+1)) (h (SaltWire.index z h i)) p →
    Ring extra s d p (2^25-(i+1)) (26-(j+1)) R → Tables R → SameSalt d R →
    Arrived u h R → Charge h R A 807293 32881286 → FirstSeek p R A →
    OwnerFrame z tree h tag fs i j p A → Charge h A Y 1938936 655300207 →
    SelectedReturn Y → Arrived u h Y → Arrived Y h T → Issued.Halt im T →
    (¬ Reaches u h (Cut (Ready z tree h tag) (i+1) (j+1))) →
    SameSalt A Y ∧ Y.getMem 0x70010 = 0 ∧
      ∃ k sig, TypedSig Y k sig ∧
        (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ()

theorem chargedHalt {z tree : MachineState} {h : Hash} {tag : Mark}
    {m : Message} {pk : PublicKey} (x : ShrincsGolf.Input sub.sizes .sign)
    (init : z = initialState sub .sign x)
    (walk : ∀ i j, OwnerSteps z tree h tag i j)
    (owner : SelectedCheck z tree h tag m pk) :
    PaidHalt z h m pk (fun t a => t = tree ∧ a = tag) := by
  intro n hn k hk t a fs s rel past scan i ans p sel u pay r c step cap no T run halt
  obtain ⟨ht,ha⟩ := rel
  subst tree
  subst tag
  let j := 15-(k+1)
  have avoid : ¬ Reaches u h (Cut (Ready z t h a) (i+1) (j+1)) := by
    rw [show i+1 = 2^25-n by unfold i; omega, show j+1 = 15-k by unfold j; omega]
    exact no
  obtain ⟨d,R,decode,att,pre,post,ring,tab,same⟩ :=
    ringDecoded x init scan sel pay run halt avoid
  obtain ⟨A,install,start⟩ := firstSeek h ring
  have frame := start.frame scan ring tab
  obtain ⟨I,root,move⟩ := walk i j fs s u d p R A scan sel pay decode ring tab install start frame
  obtain ⟨Y,search,last⟩ := move.finish root
  obtain ⟨_,prefixRun,_⟩ := (install.trans search).prefixRun
  have route : Arrived R h Y := arrived_of_prefix prefixRun
  have before : Arrived u h Y := Issued.Path.bind pre fun _ e => by subst e; exact route
  have afterY := Arrived.peel route post halt
  rcases last with fail|selected
  · exact (fail.absurd scan installed before afterY halt avoid).elim
  obtain ⟨keep,pad,l,sig,typed,ok⟩ := owner i j fs s p u d R A Y T past scan sel pay
    ⟨r,c,step,cap⟩ decode att ring tab same pre install start frame search selected before afterY halt avoid
  have idx : 2^25-(i+1) = n := by unfold i; omega
  change AttachedEntry z h s d (2^25-(i+1)) (26-(j+1)) ans p at att
  rw [idx] at att
  have words := ((same.trans start.salt).trans keep).read att
  have done : Issued.Path h im True (HaltResult z h m pk n) Y :=
    selected_result typed words.1 words.2 pad ok
  exact (afterY.halt_post halt done (fun _ out => out.1)).2

theorem chargedContinuations {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}
    {tree : MachineState}
    (budget : ∀ i j, OwnerSteps (tailEntry sk m) tree h (mark p) i j)
    (owner : SelectedCheck (tailEntry sk m) tree h (mark p) m (packetKey h p)) :
    Continuations sk m h p tree :=
  ⟨countedRows (sk,m) rfl (fun i j => (budget i j).budget),
    chargedHalt (sk,m) rfl budget owner⟩

#print axioms chargedHalt
#print axioms chargedContinuations
end Alias29.U2752.SignerLog.CapIssue
