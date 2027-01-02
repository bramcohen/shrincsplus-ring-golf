import SignLogCapIssueRingFrame2752
import SignLogMenuSeek2752

/-! The failure frame through the ring installation (trace spec, "Failure frame and ring
installation"; SignLogInstalledGridOwnerTrace2752 on bramcohen/w2-installed-grid). The
search start keeps every frame word except 16, 24 and the 27 log words at
0x58200 + 8e. Those are the extra conjunct the spec carries through metadata, rows,
copy, menu clear and dispatch. Here it is the named premise `ExtraWord`. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner (Height)
open SignerLog.Scan.TargetStages (SearchStart)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 16000

variable {entry tree R u : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

/-- The frame words outside what a search start keeps. -/
def ExtraWord (q : Word) : Prop :=
  q = 16 ∨ q = 24 ∨ ∃ e : ℕ, e ≤ 26 ∧ q = BitVec.ofNat 64 (0x58200 + 8*e)

theorem install_frame {d : Height} (f : OwnerFrame entry tree h mark fs i j p R)
    (st : SearchStart d R u) (extra : ∀ q, ExtraWord q → u.getMem q = R.getMem q) :
    OwnerFrame entry tree h mark fs i j p u := by
  have store : ∀ q, Signer.Scan.RingRows.InputStorage q → u.getMem q = R.getMem q :=
    st.storage
  refine f.move ?_ st.ready.state
  rintro q (((retry|path|word|pack)|count)|(b1|b2|log)|rfl|rfl|rfl)
  · exact st.ready.retry q retry
  · apply store
    unfold Signer.Scan.SavedPath.region at path
    unfold Signer.Scan.RingRows.InputStorage Signer.Scan.RingRows.PathStorage
      Signer.Scan.RingRows.Storage
    omega
  · exact extra q (word.elim .inl fun e => .inr (.inl e))
  · rcases pack with pad|root
    · have b := pad.bounds
      apply store
      unfold Signer.Scan.RingRows.InputStorage Signer.Scan.RingRows.PathStorage
        Signer.Scan.RingRows.Storage
      omega
    · simp only [RootQuotientWord, List.mem_cons, List.not_mem_nil, or_false] at root
      rcases root with rfl|rfl|rfl|rfl <;> exact st.ready.fields _ (by decide) (by decide)
  · have b := count.bounds
    apply store
    unfold Signer.Scan.RingRows.InputStorage Signer.Scan.RingRows.PathStorage
      Signer.Scan.RingRows.Storage
    omega
  · exact st.ready.history q (.inl b1)
  · exact st.ready.history q (.inr b2)
  · exact extra q (.inr (.inr log))
  · exact st.ready.saved _ (by decide) (by decide) (by decide)
  · exact st.ready.saved _ (by decide) (by decide) (by decide)
  · exact st.ready.fields _ (by decide) (by decide)

#print axioms install_frame
end Alias29.U2752.LogCap
