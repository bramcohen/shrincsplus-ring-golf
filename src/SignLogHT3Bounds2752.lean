import SignLogHT3Clear2752

/-! See docs/reduction/SignLogHT3Bounds2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Clear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def restricted : Image :=
  ⟨List.replicate 4610 0x1073 ++ (Signer.image.code.drop 4610).take 645,Signer.image.data⟩

private theorem word {i : Nat} (lo : 4610 ≤ i) (hi : i < 5255) :
    restricted.code[i]? = Signer.image.code[i]? := by
  change (List.replicate 4610 0x1073 ++ (Signer.image.code.drop 4610).take 645)[i]? = _
  rw [List.getElem?_append_right (by rw [List.length_replicate]; exact lo),List.length_replicate,
    List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_sub_of_le lo]

theorem restrict_code {pc : Word} {code : List (BitVec 32)}
    (h : CodeAt Signer.image pc code) (lo : 0x5808 ≤ pc.toNat)
    (hi : pc.toNat + 4*code.length ≤ 0x621c) : CodeAt restricted pc code := by
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨a,b,c,?_⟩
  apply List.prefix_iff_eq_take.mpr
  refine (List.prefix_iff_eq_take.mp d).trans (List.ext_getElem? fun j => ?_)
  rw [List.getElem?_take,List.getElem?_take,List.getElem?_drop,List.getElem?_drop]
  split
  · exact (word (by omega) (by omega)).symm
  · rfl

variable {s t u : MachineState} {h : Hash} {k c b j : Nat}

theorem forced (hf : fetch restricted s ≠ none) :
    Inside s ∧ fetch restricted s = fetch Signer.image s := by
  have range : Inside s := by
    unfold fetch at hf
    split at hf
    next valid =>
      by_cases lo : 0x5808 ≤ s.pc.toNat
      · refine ⟨lo,?_⟩
        apply Classical.byContradiction; intro bad
        have len : restricted.code.length ≤ 5255 := by
          change (List.replicate 4610 0x1073 ++ (Signer.image.code.drop 4610).take 645).length ≤ _
          rw [List.length_append,List.length_replicate,List.length_take]
          omega
        rw [List.getElem?_eq_none (by omega)] at hf
        exact hf rfl
      · have small : (s.pc.toNat - 0x1000) / 4 < 4610 := by omega
        have pad : restricted.code[(s.pc.toNat - 0x1000) / 4]? = some 0x1073 := by
          change (List.replicate 4610 0x1073 ++ (Signer.image.code.drop 4610).take 645)[_]? = _
          rw [List.getElem?_append_left (by rw [List.length_replicate]; exact small),
            List.getElem?_replicate,if_pos small]
        rw [pad] at hf
        exact (hf rfl).elim
    next => exact (hf rfl).elim
  refine ⟨range,?_⟩
  unfold Inside at range
  unfold fetch
  rw [word (i := (s.pc.toNat - 0x1000)/4) (by omega) (by omega)]

theorem transfer (live : (evalWithAnswerFn h (Riscv.execute restricted k s)).exit = .unfinished) :
    Within h s k ∧ evalWithAnswerFn h (Riscv.execute restricted k s) =
      evalWithAnswerFn h (Riscv.execute Signer.image k s) := by
  induction k with
  | zero => exact ⟨fun n hn => absurd hn (Nat.not_lt_zero _),rfl⟩
  | succ n ih =>
    have prev : (evalWithAnswerFn h (Riscv.execute restricted n s)).exit = .unfinished := by
      apply Classical.byContradiction; intro bad
      rw [evaluated_execute_stable restricted h n s 1 bad] at live
      exact bad live
    obtain ⟨stay,eq⟩ := ih prev
    let x := (evalWithAnswerFn h (Riscv.execute restricted n s)).state
    have good : fetch restricted x ≠ none := by
      intro bad
      rw [evaluated_execute_split restricted h n s 1,resume,if_pos prev] at live
      rw [Execution.charge_exit,evaluated_fetch_none h 0 bad] at live
      cases live
    obtain ⟨here,same⟩ := forced good
    have step : Riscv.execute restricted 1 x = Riscv.execute Signer.image 1 x := by
      simp only [Riscv.execute,same]
    constructor
    · intro i lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with less|rfl
      · exact stay i less
      · rw [← eq]; exact here
    · rw [evaluated_execute_split restricted h n s 1,
        evaluated_execute_split Signer.image h n s 1,← eq]
      unfold x at step
      simp only [resume,step]

theorem restrict_run (run : ∀ fuel, evalWithAnswerFn h (Riscv.execute restricted (fuel+k) s) =
    (evalWithAnswerFn h (Riscv.execute restricted fuel t)).charge c b) :
    Within h s k ∧ LeafMark.Runs .sign h s t k c b := by
  have cut := run 0
  rw [Nat.zero_add,evaluated_execute_zero] at cut
  obtain ⟨stay,eq⟩ := transfer (h := h) (s := s) (k := k) (by rw [cut]; rfl)
  refine ⟨stay,fun fuel => ?_⟩
  change evalWithAnswerFn h (Riscv.execute Signer.image (fuel+k) s) = _
  rw [Nat.add_comm fuel k,evaluated_execute_split Signer.image h k s fuel,← eq,cut]
  rfl

theorem Within.join (a : Within h s k) (run : LeafMark.Runs .sign h s t k c b)
    (rest : Within h t j) : Within h s (k+j) := by
  intro n hn
  by_cases lt : n < k
  · exact a n lt
  have path : evalWithAnswerFn h (Riscv.execute Signer.image (n-k+k) s) =
      (evalWithAnswerFn h (Riscv.execute Signer.image (n-k) t)).charge c b := run (n-k)
  rw [Nat.sub_add_cancel (by omega)] at path
  rw [path]
  exact rest (n-k) (by omega)

end Alias29.U2752.SignerLog.HT3Clear
