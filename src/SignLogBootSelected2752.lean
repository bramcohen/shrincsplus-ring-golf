import SignLogBootCopy2752
import SignLogBootTokens2752
import SignLogBootCounts2752
import SignLogBootCover2752

/-! From the selected branch to the first scan. Adapted from
SignSelectedSetup and SignSavedPath. See docs/reduction/SignLogBootSelected2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open Alias29.U2752.Signer hiding image
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Log (LOG)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s tree v : MachineState} {mark : Mark} {sk : SecretKey} {m : Message}
    {h : Hash} {a b c : ℕ}

private theorem initial_empty (input : ShrincsGolf.Input images2752.sizes .sign)
    (a : Word) (lo : 0x10000 ≤ a.toNat) (hi : a.toNat < 0x40000) :
    (initialState images2752 .sign input).getMem a = 0 := by
  have base : dataBase (images2752.image .sign) = 0xff6000 := Signer.base_eq
  have len : (images2752.image .sign).data.length = 40960 := Signer.data_length
  exact initialState_sign_getMem_zero images2752 input a rfl rfl (by omega)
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
theorem selected_counts_both {input : ShrincsGolf.Input images2752.sizes .sign}
    (d : Chosen (initialState images2752 .sign input) mark s) :
    ∃ u j c, j ≤ 51860 ∧ c ≤ 51878 ∧ Steps image (s.setPC 0x1018) j c u ∧
      (∃ start, Counts.Done start u) ∧
      (∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (s.setPC 0x1018) u (SaveTop.source s) i) ∧
      Counted (initialState images2752 .sign input) mark u ∧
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

theorem selected_counts {input : ShrincsGolf.Input images2752.sizes .sign}
    (d : Chosen (initialState images2752 .sign input) mark s) :
    ∃ u j c, j ≤ 51860 ∧ c ≤ 51878 ∧ Steps image (s.setPC 0x1018) j c u ∧
      (∃ start, Counts.Done start u) ∧
      (∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (s.setPC 0x1018) u (SaveTop.source s) i) ∧
      Counted (initialState images2752 .sign input) mark u ∧
      ∀ a : Word, 0x58000 ≤ a.toNat → u.getMem a = s.getMem a := by
  obtain ⟨u,j,c,hj,hc,run,done,saved,counted,frame⟩ := selected_counts_both d
  exact ⟨u,j,c,hj,hc,run,done,saved,counted,fun a ha => frame a (.inr ha)⟩

theorem log_empty (sk : SecretKey) (m : Message) : (tailEntry sk m).getMem LOG = 0 := by
  rw [show tailEntry sk m = initialState images2752 .sign (sk,m) from initial_sign_eq (sk,m)]
  have base : dataBase (images2752.image .sign) = 0xff6000 := Signer.base_eq
  have len : (images2752.image .sign).data.length = 40960 := Signer.data_length
  exact initialState_sign_getMem_zero images2752 (sk,m) LOG rfl rfl (by decide)
    (by rw [base]; decide) (by rw [base,len]; decide)

theorem selected_frame (d : Chosen (tailEntry sk m) mark tree)
    (log : tree.getMem LOG = (tailEntry sk m).getMem LOG) :
    ∃ u j cost, j ≤ 51860 ∧ cost ≤ 51878 ∧ Steps image (tree.setPC 0x1018) j cost u ∧
      Counted (tailEntry sk m) mark u ∧ u.getMem LOG = 0 ∧ SavedPath.Data tree u := by
  have same : tailEntry sk m = initialState images2752 .sign (sk,m) := initial_sign_eq _
  have zero := log.trans (log_empty sk m)
  rw [same] at d ⊢
  obtain ⟨u,j,cost,hj,hc,run,_,saved,counted,frame⟩ := selected_counts d
  exact ⟨u,j,cost,hj,hc,run,counted,(frame LOG (by decide)).trans zero,
    saved,(PathData.loaded (sk,m)).transfer fun x lo _ =>
      counted.frame x (.inr (.inr (by omega)))⟩

theorem selected_frame_both (d : Chosen (tailEntry sk m) mark tree)
    (words : ∀ x : Word, x = 16 ∨ x = 24 → tree.getMem x = (tailEntry sk m).getMem x)
    (log : tree.getMem LOG = (tailEntry sk m).getMem LOG) :
    ∃ u j cost, j ≤ 51860 ∧ cost ≤ 51878 ∧ Steps image (tree.setPC 0x1018) j cost u ∧
      Counted (tailEntry sk m) mark u ∧ u.getMem LOG = 0 ∧ SavedPath.Data tree u ∧
      (∀ x : Word, x = 16 ∨ x = 24 → u.getMem x = (tailEntry sk m).getMem x) := by
  have same : tailEntry sk m = initialState images2752 .sign (sk,m) := initial_sign_eq _
  have zero := log.trans (log_empty sk m)
  rw [same] at d words ⊢
  obtain ⟨u,j,cost,hj,hc,run,_,saved,counted,frame⟩ := selected_counts_both d
  refine ⟨u,j,cost,hj,hc,run,counted,(frame LOG (by decide)).trans zero,
    ⟨saved,(PathData.loaded (sk,m)).transfer fun x lo _ =>
      counted.frame x (.inr (.inr (by omega)))⟩,?_⟩
  intro x hx
  exact (frame x (.inl (by rcases hx with rfl|rfl <;> decide))).trans (words x hx)

theorem selected_gaveUp (start : Started sk m h v)
    (prefixRun : ExitLink image h (tailEntry sk m) (tree.setPC 0x1018) c)
    (d : Chosen (tailEntry sk m) mark tree)
    (log : tree.getMem LOG = (tailEntry sk m).getMem LOG)
    (budget : c + 55507 ≤ a)
    (lower : LowerPaths (tailEntry sk m) h mark (scanMemory (tailEntry sk m) h tree) v b)
    (room : Room a b) (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    RetryPrefix.gaveUp (jobPhys mark (visit sk m)) m (tailEntry sk m) (2^25) 26 h = true := by
  obtain ⟨u,j,cost,hj,_,run,counted,zero,saved⟩ := selected_frame d log
  exact counted_gaveUp start (prefixRun.trans (ExitLink.steps run)) counted zero saved
    (by omega : c + j + 3647 ≤ a) lower room miss

end Alias29.U2752.SignerLog.Scan.TargetStages
