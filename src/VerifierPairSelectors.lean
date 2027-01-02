import VerifierPlain2752

/-! The last nine non-padding words in a verifier control row are
addresses into the halfword selector table. Read them via x9 and
identify the actual bytes in the image at their common base. -/
namespace Alias29.U2752.Verifier.Pairs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open LayerDraw (row)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def selectorBase := base + 0x2208
abbrev Selectors (s : MachineState) := PairSelector.Half.Present s selectorBase

theorem initial (kg sg : Image) (input : ShrincsGolf.Input size .verify) :
    Selectors (initialState (submission kg sg image) .verify input) := by
  let pre := Images.alphabet ++ ((Images.ro.drop 712).take 46) ++
    List.replicate 188 0 ++ little (255^6)
  let post := List.replicate 112 0 ++ rowData ++ fieldData ++ pathData ++
    List.replicate 992 0 ++ RankFront.data
  have len : pre.length = 0x2208 := by
    simp only [pre,List.length_append,Images.alphabet,Images.ro,Images.unpack_len,
      List.length_take,List.length_drop,List.length_replicate,little]
    decide
  have placed : image.data = pre ++ PairSelector.Half.data ++ post := by
    simp only [image,data,before,routines,pre,post,List.append_assoc]
  have h := PairSelector.Half.initial kg sg image input valid.1 pre post placed
    (by rw [len])
  rw [facts.2,len] at h
  exact h

variable {s t o u : MachineState} {l : Fin 4} {v : Draw.Entry l.val}
  {x : BitVec 144} {ys : PairWrite.Ends}

theorem selector (data : LayerDraw.Rows u) (ptr : u.getReg .x9 = row l + 192)
    (i : Fin 9) :
    let a := u.getReg .x9 + BitVec.ofNat 64 (8*i.val)
    accessValid a 8 = true ∧ u.getMem a = PairSelector.Half.rowAddress selectorBase l i := by
  have facts : ∀ (k : Fin 4) (j : Fin 9),
      accessValid (row k + 192 + BitVec.ofNat 64 (8*j.val)) 8 = true ∧
      row k + 192 + BitVec.ofNat 64 (8*j.val) = row k + BitVec.ofNat 64 (8*(24+j.val)) ∧
      BitVec.ofNat 64 ((control k ++ [0]).getD (24+j.val) 0) =
        PairSelector.Half.rowAddress selectorBase k j := by decide +kernel
  obtain ⟨ok,addr,word⟩ := facts l i
  dsimp only
  rw [ptr]
  exact ⟨ok,by rw [addr]; exact (data l ⟨24+i.val,by omega⟩).trans word⟩

theorem throughPlain (d : LayerDraw.Decoded s t l x v) (r : LayerCheck.Ready s t o l v)
    (a : Plain.Done s o u l ys) (h : Selectors s) : Selectors u := by
  apply h.keep
  intro p _ lo _
  have small := (Plain.size l).2
  unfold selectorBase base at lo
  have high : 16640 ≤ p.toNat := by omega
  exact (a.mem p (by omega) (by omega)).trans
    ((r.mem p (by intro e; rw [e] at high; contradiction)
      (by intro e; rw [e] at high; contradiction)).trans
    (d.outside p (by omega) (by intro e; rw [e] at high; contradiction)
      (by unfold RankFront.output; omega)))

end Alias29.U2752.Verifier.Pairs
