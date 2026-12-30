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

def OwnerRoute (z tree : MachineState) (h : Hash) (tag : Mark) (m : Message)
    (pk : PublicKey) : Prop :=
  ∀ i j fs s p u d R T, ScanAt z tree h tag fs i j s →
    selectPhys tag fs (h (SaltWire.index z h i)) = some p →
    Paying s u i (h (SaltWire.index z h i)) p →
    AttachedEntry z h s d (2^25-(i+1)) (26-(j+1)) (h (SaltWire.index z h i)) p →
    Ring extra s d p (2^25-(i+1)) (26-(j+1)) R → Tables R → SameSalt d R →
    Arrived u h R → Arrived R h T → Issued.Halt im T →
    (¬ Reaches u h (Cut (Ready z tree h tag) (i+1) (j+1))) →
    ∃ J O S : MachineState → Prop, J R ∧
      (∀ x, J x → Arrived x h T → ∃ v, Positive h im x v ∧
        (CallerExit z tree h tag fs i j p v ∨ O v)) ∧
      (∀ v, O v → Arrived v h T → ∃ y, Arrived v h y ∧
        (CallerExit z tree h tag fs i j p y ∨ S y ∨ J y)) ∧
      (∀ y, S y → Arrived y h T → SameSalt R y ∧ y.getMem 0x70010 = 0 ∧
        ∃ k sig, TypedSig y k sig ∧
          (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ())

theorem countedHalt {z tree : MachineState} {h : Hash} {tag : Mark}
    {m : Message} {pk : PublicKey} (x : ShrincsGolf.Input sub.sizes .sign)
    (init : z = initialState sub .sign x)
    (search : ∀ i j l, AfterBuilder z tree h tag i j l)
    (owner : OwnerRoute z tree h tag m pk) :
    PaidHalt z h m pk (fun t a => t = tree ∧ a = tag) := by
  intro n hn k hk t a fs s rel past scan i ans p sel u pay r c step cap no T run halt
  obtain ⟨ht,ha⟩ := rel
  subst tree
  subst tag
  let j := 15-(k+1)
  have avoid : ¬ Reaches u h (Cut (Ready z t h a) (i+1) (j+1)) := by
    rw [show i+1 = 2^25-n by unfold i; omega, show j+1 = 15-k by unfold j; omega]
    exact no
  obtain ⟨d,R,att,pre,post,ring,tab,same⟩ :=
    countedRing x init scan sel pay run halt avoid (search i j)
  obtain ⟨J,O,S,start,seek,callback,finish⟩ :=
    owner i j fs s p u d R T scan sel pay att ring tab same pre post halt avoid
  have path : Issued.Path h im True (HaltResult z h m pk n) R := by
    refine owner_search (J := J) (O := O) (S := S) (p := p) scan LogCap.installed
      halt avoid seek callback ?_ start pre post
    intro y sy arr
    obtain ⟨keep,pad,l,sig,typed,ok⟩ := finish y sy arr
    have idx : 2^25-(i+1) = n := by unfold i; omega
    change AttachedEntry z h s d (2^25-(i+1)) (26-(j+1)) ans p at att
    rw [idx] at att
    exact selected_result typed ((same.trans keep).read att).1 ((same.trans keep).read att).2 pad ok
  exact (post.halt_post halt path (fun _ out => out.1)).2

theorem countedContinuations {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}
    {tree : MachineState}
    (search : ∀ i j l, AfterBuilder (tailEntry sk m) tree h (mark p) i j l)
    (budget : ∀ i j, OwnerWithDecode (tailEntry sk m) tree h (mark p) i j)
    (owner : OwnerRoute (tailEntry sk m) tree h (mark p) m (packetKey h p)) :
    Continuations sk m h p tree :=
  ⟨countedRows (sk,m) rfl search budget,countedHalt (sk,m) rfl search owner⟩

#print axioms countedHalt
#print axioms countedContinuations
end Alias29.U2752.SignerLog.CapIssue
