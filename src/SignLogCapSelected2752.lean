import SignLogBootCopy2752
import SignLogBootTokens2752
import SignLogBootCounts2752
import SignLogCapSeed2752

/-! See docs/reduction/SignLogCapSelected2752.md. -/
namespace Alias29.U2752.LogCap
open SignerLog (image sub)
open SignerLog.Scan
open Alias29.U2752.Signer hiding image
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Log (LOG)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s tree v : MachineState} {mark : Mark} {sk : SecretKey} {m : Message}
    {h : Hash} {a b c : ℕ}

private abbrev tableSource : Submission :=
  submission Keygen.Image2752.image Signer.image Verifier.image

private theorem initial_empty (input : ShrincsGolf.Input tableSource.sizes .sign)
    (a : Word) (lo : 0x10000 ≤ a.toNat) (hi : a.toNat < 0x40000) :
    (initialState tableSource .sign input).getMem a = 0 := by
  have base : dataBase (tableSource.image .sign) = 0xff6000 := Signer.base_eq
  have len : (tableSource.image .sign).data.length = 40960 := Signer.data_length
  exact initialState_sign_getMem_zero tableSource input a rfl rfl (by omega)
    (by rw [base]; omega) (by rw [base,len]; decide)

private theorem away_start {a : Word} (hp : StartupWord a) :
    (a.toNat < 0x10000 ∨ 0x58000 ≤ a.toNat) ∧
    (a.toNat < 4992 ∨ 5040 ≤ a.toNat) := by
  rcases hp with h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · unfold Bitmap.Region at h
    omega
  · omega

/-- Complete path from the selected branch destination to the return
of the second count call. Keep both tables and the zero
padding used to narrow the row for HT3, and the relocated heap. -/
private theorem selected_counts_both {input : ShrincsGolf.Input tableSource.sizes .sign}
    (d : Chosen (initialState tableSource .sign input) mark s) :
    ∃ u j c, j ≤ 51860 ∧ c ≤ 51878 ∧ Steps image (s.setPC 0x1018) j c u ∧
      (∃ start, Counts.Done start u) ∧
      (∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (s.setPC 0x1018) u (SaveTop.source s) i) ∧
      Counted (initialState tableSource .sign input) mark u ∧
      ∀ a : Word, a.toNat < 32 ∨ 0x58000 ≤ a.toNat → u.getMem a = s.getMem a := by
  have tree := SaveTop.selected d.bounds
  have tree' : SaveTop.Selected (s.setPC 0x1018) (SaveTop.source s) :=
    ⟨tree.left,tree.right,tree.valid,tree.children⟩
  obtain ⟨t,copy,done⟩ := BootCopy.run rfl tree'
  obtain ⟨v,j,c,hj,hc,splitRun,splitDone⟩ :=
    BootTokens.run done.pc (done.state.trans d.state) done.base
  have same : TopTokens.pair t = chosenPair s := by
    obtain ⟨l,r,a,b⟩ := done.pair
    unfold TopTokens.pair
    rw [l,r,a,b,← tree.left,← tree.right]
    rfl
  have x2 : v.getReg .x2 = 0x18d0 :=
    (splitDone.regs _ (by decide)).trans (done.state.trans d.state)
  have empty (a : Word) (lo : 0x10000 ≤ a.toNat) (hi : a.toNat < 0x40000) :
      v.getMem a = 0 := by
    rw [splitDone.frame a (by omega),done.frame a (by omega)]
    exact (d.frame a (.inr ⟨lo,hi⟩)).trans (initial_empty input a lo hi)
  obtain ⟨u,j',c',hj',hc',build,out⟩ := BootCounts.run splitDone.pc empty
  refine ⟨_,_,_,?_,?_,(copy.trans splitRun).trans build,⟨_,out⟩,?_,⟨out.pc,
    (out.regs _ (by decide)).trans x2,?_,?_⟩,?_⟩
  · omega
  · omega
  · intro i lo hi
    apply saved_preserve lo hi (done.saved i lo hi)
    intro a ha _
    exact (out.frame a (by omega)).trans (splitDone.frame a (by omega))
  · intro a ha
    obtain ⟨outside,away⟩ := away_start ha
    rw [out.frame _ (by omega),splitDone.frame _ away,done.frame _ (by omega)]
    exact d.frame _ (.inl ha)
  · intro x
    rw [out.frame _ (by split <;> decide), ← d.selected, ← same]
    exact splitDone.stored.tokens x
  · intro a ha
    exact (out.frame a (by omega)).trans
      ((splitDone.frame a (by omega)).trans (done.frame a (by omega)))


theorem selected {input : ShrincsGolf.Input sub.sizes .sign} (h : Hash)
    (d : Chosen (initialState sub .sign input) mark tree)
    (zero : tree.getMem LOG = 0)
    (words : ∀ x : Word, x = 16 ∨ x = 24 → tree.getMem x = (initialState sub .sign input).getMem x) :
    FixedSegment image h (LogCap.Ready (initialState sub .sign input) tree h mark 0 0)
      (tree.setPC 0x1018) 1 55529 := by
  have same : initialState sub .sign input = initialState tableSource .sign input := by
    have eq (a b : List (BitVec 32)) (data : List (BitVec 8)) :
        initialState (submission Keygen.Image2752.image ⟨a,data⟩ Verifier.image) .sign input =
        initialState (submission Keygen.Image2752.image ⟨b,data⟩ Verifier.image) .sign input := rfl
    exact eq SignerLog.code Signer.code Signer.payload
  rw [same] at d words ⊢
  obtain ⟨u,j,c,_,cap,run,⟨_,built⟩,saved,counts,frame⟩ := selected_counts_both (input := input) d
  have data : SavedPath.Data tree u :=
    ⟨saved,(PathData.loaded input).transfer fun x lo _ =>
      counts.frame x (.inr (.inr (by omega)))⟩
  have low (x : Word) (hx : x = 16 ∨ x = 24) :
      u.getMem x = (initialState tableSource .sign input).getMem x :=
    (frame x (.inl (by rcases hx with rfl|rfl <;> decide))).trans (words x hx)
  have tail := counted built counts (BeforeSeed.initial input)
    ((frame LOG (by decide)).trans zero) data low h
  exact (FixedSegment.steps run tail).weaken le_rfl (by omega)

#print axioms selected
end Alias29.U2752.LogCap
