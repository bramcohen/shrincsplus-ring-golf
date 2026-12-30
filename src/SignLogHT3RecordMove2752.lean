import SignLogHT3RecordBank2752

/-! See docs/reduction/SignLogHT3RecordMove2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (Items read w small survivors)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

structure Move (s t : MachineState) (j : Nat) : Prop extends Growth s t j where
  lo : 2 ≤ j
  hi : j ≤ 5
  stack : t.getReg .x2 = s.getReg .x2
  caller : Launch.CallerFrame s t
  header : ∀ i, 2 ≤ i → i ≤ 11 → i ≠ j → ∀ d ∈ [24,28,44,48,52],
    read t (atFrame i+d) = read s (atFrame i+d)
  high : ∀ d, upper j ≤ d → d%4=0 → d+4 ≤ 2^24 → read t d = read s d

variable {entry s t : MachineState} {i j q : Nat}

theorem Move.partner (h : Move s t j) (a : 2 ≤ i) (b : i ≤ 4) (z : Nat) :
    CursorCost.start (atFrame (2*i)) z t = CursorCost.start (atFrame (2*i)) z s := by
  unfold CursorCost.start CursorCost.addr
  split
  · have eq : atFrame (2*i)+64 = atFrame (2*i+1) := by unfold atFrame; omega
    rw [eq,← start_read _ (by omega : 2*i+1 < 824),← start_read _ (by omega : 2*i+1 < 824)]
    exact h.start _ (by omega) (by omega)
  · rw [← start_read _ (by omega : 2*i < 824),← start_read _ (by omega : 2*i < 824)]
    exact h.start _ (by omega) (by omega)

theorem Move.grid (h : Move s t j) (v : Live entry s j) (a : 2 ≤ i) (b : i < j) :
    Grid t i := by
  have := h.hi
  have keep := h.header i a (by omega) (by omega)
  unfold Grid
  rw [keep 28 (by decide),keep 24 (by decide),h.partner a (by omega)]
  exact v.grid i a b.le (by omega)

theorem Move.array (h : Move s t j) (v : Live entry s j) (a : j < i) (b : i ≤ 11) :
    ReadyArray t i := by
  intro d n first last floor align limit k lt
  have := h.lo
  have keep := h.header i (by omega) b (by omega)
  rw [keep 48 (by decide)] at first
  rw [keep 52 (by decide)] at last
  have before := v.array i a b d n first last floor align limit k lt
  have sep := separated h.hi a
  rw [h.high _ (by omega) (by omega) (by omega)]
  exact h.extend (by omega) (by omega) _ before

theorem Move.complete (h : Move s t j) (v : Live entry s j) (a : j < i) (b : i ≤ 9) :
    read t (atFrame i+44) ≤ listEnd t i := by
  have := h.lo
  rw [h.header i (by omega) (by omega) (by omega) 44 (by decide),h.other i (by omega)
    (by omega) (by omega)]
  exact v.complete i a b

theorem Move.area (h : Move s t j) (v : Live entry s j) (a : 2 ≤ i) (b : i < 824) :
    lower i ≤ listStart t i ∧ listStart t i % 8 = 0 ∧ listEnd t i ≤ upper i := by
  obtain ⟨x,y,z⟩ := v.area i a b
  rw [h.start i a b]
  refine ⟨x,y,?_⟩
  by_cases eq : i = j
  · subst i; exact h.bound
  rw [h.other i a b eq]
  exact z

theorem Move.finish (h : Move s t j) (v : Live entry s j) (new : Links t j)
    (out : ReadyArray t j) (done : read t (atFrame j+44) ≤ listEnd t j) :
    Live entry t (j-1) := by
  have := h.lo
  refine ⟨v.caller.trans h.caller,h.stack.trans v.stack,fun _ => h.area v,
    h.toGrowth.records v h.hi new,?_,?_,?_⟩
  · intro k lo hi
    by_cases eq : k = j
    · subst k; exact out
    exact h.array v (by omega) hi
  · intro k lo hi
    by_cases eq : k = j
    · subst k; exact done
    exact h.complete v (by omega) hi
  · intro k lo hi _
    exact h.grid v lo (by omega)

theorem Move.pending (h : Move s t j) (v : Live entry s j) (new : Links t j)
    (cur : Grid t j) : Live entry t j := by
  refine ⟨v.caller.trans h.caller,h.stack.trans v.stack,fun _ => h.area v,
    h.toGrowth.records v h.hi new,fun _ => h.array v,fun _ => h.complete v,?_⟩
  intro k lo hi _
  by_cases eq : k = j
  · subst k; exact cur
  exact h.grid v lo (by omega)

#print axioms Move.finish
#print axioms Move.pending
end Alias29.U2752.SignerLog.HT3Walk.Bank
