import VerifierLayerRank2752

/-! Read spread, the required flags and all nine adjusted biases from
the loaded control row. Pair those reads with the decoded suffix. -/
namespace Alias29.U2752.Verifier.LayerCheck
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen hiding row
open Uniform2752.CountScreen.Coverage (spread required)
open VerifyCoverage (Reads adjusted digit)
open LayerDraw (Decoded row)
open RankFront (output)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def table (l : Fin 4) := row l + 104
def suffix (l : Fin 4) := BitVec.ofNat 64 (output + 8*(layer l.val).plain)

variable {s t u : MachineState} {l : Fin 4} {x : BitVec 144} {v : Draw.Entry l.val}

private theorem bias (data : LayerDraw.Rows u) (l : Fin 4) (i : Fin 9) :
    Reads u (table l + BitVec.ofNat 64 (8*i.val) + 16) (adjusted l.val i) := by
  have read := data l ⟨15 + i.val, by omega⟩
  have facts : ∀ j : Fin 4, ∀ k : Fin 9,
      accessValid (table j + BitVec.ofNat 64 (8*k.val) + 16) 8 = true ∧
      table j + BitVec.ofNat 64 (8*k.val) + 16 = row j + BitVec.ofNat 64 (8*(15+k.val)) ∧
      BitVec.ofNat 64 ((control j ++ [0]).getD (15+k.val) 0) = adjusted j.val k := by
    decide +kernel
  obtain ⟨ok,addr,value⟩ := facts l i
  exact ⟨ok,(congrArg u.getMem addr).trans (read.trans value)⟩

private theorem cells {d : (layer l.val).Word} (is : List (Fin 9)) (b a : Word)
    (h : ∀ i : Fin is.length,
      Reads u (b + BitVec.ofNat 64 (8*i.val) + 16) (adjusted l.val (is.get i)) ∧
      Reads u (a + BitVec.ofNat 64 (8*i.val)) (digit l.val d (is.get i))) :
    VerifyCoverage.Rows u l.val d b a is := by
  induction is generalizing b a with
  | nil => trivial
  | cons j js ih =>
    have first := h 0
    simp only [Fin.val_zero,Nat.mul_zero,BitVec.add_zero] at first
    refine ⟨first.1, first.2, ih (b+8) (a+8) ?_⟩
    intro i
    have next := h i.succ
    rw [Fin.val_succ, show 8*(i.val+1) = 8+8*i.val by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc b, ← BitVec.add_assoc a] at next
    exact next

def Keeps (t u : MachineState) : Prop :=
  ∀ q : Word, q ≠ 4416 → q ≠ 4424 → u.getMem q = t.getMem q

theorem Keeps.rows (mem : Keeps t u) (h : LayerDraw.Rows t) : LayerDraw.Rows u := by
  apply h.keep
  intro q lo _
  unfold Verifier.rows base at lo
  exact mem q (by intro eq; rw [eq] at lo; contradiction)
    (by intro eq; rw [eq] at lo; contradiction)

theorem input (d : Decoded s t l x v) (mem : Keeps t u)
    (ptr : u.getReg .x10 = table l) (digits : u.getReg .x11 = suffix l) :
    VerifyCoverage.Input u l.val v.word := by
  have data := mem.rows d.data
  have facts : ∀ j : Fin 4, accessValid (table j) 8 = true ∧
      accessValid (table j + 8) 8 = true ∧ table j + 8 = row j + 112 ∧
      BitVec.ofNat 64 ((control j ++ [0]).getD 13 0) = spread ∧
      BitVec.ofNat 64 ((control j ++ [0]).getD 14 0) = required j.val := by decide +kernel
  obtain ⟨unit,need,addr,one,two⟩ := facts l
  constructor
  · rw [ptr]
    exact ⟨unit,(data l 13).trans one⟩
  · rw [ptr]
    exact ⟨need,(congrArg u.getMem addr).trans ((data l 14).trans two)⟩
  · rw [ptr,digits]
    apply cells
    intro k
    rw [List.get_eq_getElem,List.getElem_finRange]
    let i : Fin 9 := ⟨k.val,by simpa using k.isLt⟩
    have valid : ∀ j : Fin 4, ∀ i : Fin 9,
        let q := suffix j + BitVec.ofNat 64 (8*i.val)
        accessValid q 8 = true ∧ q ≠ 4416 ∧ q ≠ 4424 := by decide +kernel
    obtain ⟨ok,a,b⟩ := valid l i
    exact ⟨bias data l i, ok, (mem _ a b).trans (d.lastNine i)⟩

end Alias29.U2752.Verifier.LayerCheck
