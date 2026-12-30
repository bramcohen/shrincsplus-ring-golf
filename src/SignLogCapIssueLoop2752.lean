import SignLogCapIssueRoute2752
import SignIssueWire2752
import SignStartupGuard

/-! See docs/reduction/SignLogCapIssueLoop2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest
open Alias29.U2752.LogCap
open Signer.IssueWire (wire accepts)
open Signer.Scan (atHash reply Paying)
open Alias29.U2752.SignerLog.History (im)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Loop (nonce nonce_index baseOf)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

abbrev Top := MachineState → Mark → Prop

/-- A prefix cannot end by taking any of the rejection constructors. -/
def Arrived (z : MachineState) (h : Hash) (s : MachineState) : Prop :=
  Issued.Path h im False (fun t => t = s) z

def ready (z : MachineState) (h : Hash) (top : Top) (n k : ℕ) (s : MachineState) : Prop :=
  Arrived z h s ∧ ∃ tree mark, top tree mark ∧ Ready z tree h mark (2^25-n) (15-k) s

def salt (z : MachineState) (h : Hash) (n : ℕ) := nonce (baseOf z h) (2^25) n

/-- Only an actual post-HASH route with the same pre-scan state can enter this branch. -/
def Paid (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (top : Top) : Prop :=
  ∀ n < 2^25, ∀ k < 15, ∀ tree mark fs s, top tree mark → Arrived z h s →
    ScanAt z tree h mark fs (2^25-(n+1)) (15-(k+1)) s →
    let i := 2^25-(n+1)
    let a := h (SaltWire.index z h i)
    ∀ p, selectPhys mark fs a = some p → ∀ u, Paying s u i a p →
      ∀ r c, Steps im (reply s a) r c u → c ≤ 413 →
        Issued.Path h im True (fun v => ready z h top n k v ∨
          Issued.Issue sub wire (accepts h m pk) (salt z h n) a v) u

variable {z s t tree : MachineState} {h : Hash} {m : Message} {pk : PublicKey}
    {top : Top} {mark : Mark} {fs : Uniform2752.Loop.History Place} {i j r c : ℕ}

theorem Arrived.scan (past : Arrived z h s) (d : ScanAt z tree h mark fs i j s)
    (run : Steps im (reply s (h (SaltWire.index z h i))) r c t) : Arrived z h t := by
  have q := LogCap.call d
  refine past.bind ?_
  rintro _ rfl
  exact .steps q.prep (.hash q.atHash (.steps run (.next rfl)))

theorem loop (loaded : Uniform2752.Loop.Loaded z m) (paid : Paid z h m pk top) :
    Issued.Loop sub wire h (Issued.SplitSalt.ask m) (accepts h m pk)
      (ready z h top) (2^25) 15 := by
  constructor
  · rintro n _ k _ done u ⟨_,tree,mark,_,d⟩
    have live := d.active
    unfold Active at live
    omega
  rintro n hn k hk s ⟨past,tree,mark,ok,fs,d⟩
  let i := 2^25-(n+1)
  have eq : Issued.SplitSalt.ask m (salt z h n) = SaltWire.index z h i :=
    nonce_index loaded (by decide : 2^25 ≤ 2^64) h n hn
  have q := LogCap.call d
  refine .steps q.prep (.next ⟨salt z h n, ?_, ?_⟩)
  · rw [eq]
    exact q.atHash
  rw [eq]
  obtain ⟨r,c,u,run,bound,out⟩ := dispatch d
  refine .steps run ?_
  rcases out with (again | closed) | ⟨p,sel,pay⟩
  · rw [show 2^25-(n+1)+1 = 2^25-n by omega] at again
    exact .next (.inl ⟨past.scan d run,tree,mark,ok,again⟩)
  · exact rejectPath closed.2
  · refine (paid n hn k hk tree mark fs s ok past d p sel u pay r c run bound).bind ?_
    exact fun _ result => .next (.inr result)

/-- The two remaining machine inputs are the boot and paid paths. -/
theorem signing {sk : SecretKey}
    (boot : Issued.Path h im True (ready (initialState sub .sign (sk,m)) h top (2^25) 15)
      (initialState sub .sign (sk,m)))
    (paid : Paid (initialState sub .sign (sk,m)) h m pk top) :
    Issued.Signing sub wire h sk m (Issued.SplitSalt.ask m) (accepts h m pk) (2^25) 15 := by
  have loaded := (Alias29.Images.StartupGuard.initial_inputs sub sk m rfl rfl
    layout_ok size_lt_limit).message
  exact ⟨_,boot,loop loaded paid⟩

end
end Alias29.U2752.SignerLog.CapIssue
