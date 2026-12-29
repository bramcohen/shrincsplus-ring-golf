import SignLogBootCopy2752
import SignLogBootTokens2752
import SignLogBootCounts2752
import SignLogCapSeed2752
import SignLogHT3Path2752

/-! See docs/reduction/SignLogIndexedBootProof2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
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

theorem keep_tokens {p : Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node}
    {t u : MachineState} (stored : TopTokens.Stored t p)
    (frame : ∀ q : Word, 4992 ≤ q.toNat → q.toNat < 5040 → u.getMem q = t.getMem q) :
    TopTokens.Stored u p := by
  constructor
  · rw [frame _ (by decide) (by decide)]
    exact stored.left
  · rw [frame _ (by decide) (by decide)]
    exact stored.right
  · rw [frame _ (by decide) (by decide),frame _ (by decide) (by decide)]
    exact stored.leftQuotient
  · rw [frame _ (by decide) (by decide),frame _ (by decide) (by decide)]
    exact stored.rightQuotient

private theorem initial_empty (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (a : Word) (lo : 0x10000 ≤ a.toNat) (hi : a.toNat < 0x40000) :
    (initialState legacy2752 .sign input).getMem a = 0 := by
  have base : dataBase (legacy2752.image .sign) = 0xff6000 := Signer.base_eq
  have len : (legacy2752.image .sign).data.length = 40960 := Signer.data_length
  exact initialState_sign_getMem_zero legacy2752 input a rfl rfl (by omega)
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
theorem selected_counts {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (d : Chosen (initialState legacy2752 .sign input) mark s) :
    ∃ u j c, j ≤ 51860 ∧ c ≤ 51878 ∧ Steps image (s.setPC 0x1018) j c u ∧
      (∃ start, Counts.Done start u) ∧
      (∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (s.setPC 0x1018) u (SaveTop.source s) i) ∧
      Counted (initialState legacy2752 .sign input) mark u ∧
      TopTokens.Stored u (chosenPair s) ∧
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
    (out.regs _ (by decide)).trans x2,?_,?_⟩,?_,?_⟩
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
  · rw [← same]
    exact keep_tokens splitDone.stored (fun q _ hi => out.frame q (by omega))
  · intro a ha
    exact (out.frame a (by omega)).trans
      ((splitDone.frame a (by omega)).trans (done.frame a (by omega)))

#print axioms keep_tokens
#print axioms selected_counts
end Alias29.U2752.LogCap.BootProof
