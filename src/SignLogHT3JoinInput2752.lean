import SignLogHT3JoinLazy2752
import HT3LoopInput2752

/-!
The combine input at a full join (docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Join phase
design", "At full"). At `loc 159` of join `f` (`2 ≤ f < 412`), the state meets worker 9's
`Loop.Input`. The layout is frame `f`, list `f` with `c f` complete records, OUT of `f`, `cap f`
slots, and the two children's outputs; the parent is frame `f/2` with modulus `M (f/2)`.

* `JAt.input` : the layout and `Loop.Input` from `JAt`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel

variable {b : Word} {r q s : MachineState} {M : Nat → Nat} {pcv : Word} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem Output.get {d : Nat} {ys : List Nat} (h : TopBatch.Output s d ys) {i : Nat}
    (hi : i < ys.length) : TopBatch.read s (d + 4 * i) ∈ ys := by
  induction ys generalizing d i with
  | nil => simp at hi
  | cons p rest ih =>
    obtain ⟨hd, tl⟩ := h
    rcases i with _ | i
    · simp [hd]
    · have := ih tl (i := i) (by simp at hi; omega)
      rw [show d + 4 * (i+1) = d + 4 + 4 * i by ring]
      exact List.mem_cons_of_mem _ this

theorem w_nat {n : Nat} (h : n < 2^64) : (TopBatch.w n).toNat = n := by
  unfold TopBatch.w; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The facts about a finished child at frame `k` that the combine reads. -/
theorem child_facts (h : JAt b r M pcv f c st cur q s) {k : Nat} (fk : f < k) (hk : k < 824) :
    ∃ ys : List Nat, ys.length ≤ cap k ∧
      TopBatch.read s ((frame k).toNat + 48) = outStart q k ∧
      TopBatch.read s ((frame k).toNat + 52) = outStart q k + 4 * ys.length ∧
      ∀ i < ys.length, TopHash.Span (TopBatch.w (TopBatch.read s (outStart q k + 4 * i))) 32 := by
  have lo0 := h.lo
  obtain ⟨ys, len, used, data, slots⟩ := (h.mem.done k fk hk).out
  refine ⟨ys, len, h.mem.outW k (by omega) hk, used, fun i hi => ?_⟩
  obtain ⟨i', hi', e⟩ := slots _ (Output.get data hi)
  have lo := h.shape.listLo k (by omega) hk
  have al := h.shape.listAlign k (by omega) hk
  have tp := h.top k (by omega) hk
  rw [e]
  have wn : (TopBatch.w (listStart q k + 32 * i')).toNat = listStart q k + 32 * i' := w_nat (by omega)
  exact ⟨by rw [wn]; omega, by rw [wn]; unfold MEMORY_BYTES; omega, by rw [wn]; omega⟩

theorem divisor_nat {m : Nat} (h : Fits m) : (divisor m).toNat = m := by
  obtain ⟨_, hm, _⟩ := h
  unfold divisor; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The combine layout and input at a full join. -/
theorem JAt.input (h : JAt b r M pcv f c st cur q s) :
    ∃ g : HT3.Loop.Layout, g.f = (frame f).toNat ∧ g.a = listStart q f ∧ g.r = c f ∧
      g.d = outStart q f ∧ g.cap = cap f ∧ g.kids = (frame (2*f)).toNat ∧
      g.m ≤ cap (2*f) ∧ g.n ≤ cap (2*f+1) ∧
      HT3.Loop.Input g (frame (f/2)).toNat (M (f/2)) s := by
  have lo := h.lo; have hf := h.hi
  have FN (j : Nat) (hj : j < 824) : (frame j).toNat = 0x92000 + 64*j := frame_nat (by omega)
  have f0 := FN f (by omega); have f1 := FN (2*f) (by omega); have f2 := FN (2*f+1) (by omega)
  have f3 := FN (f/2) (by omega)
  obtain ⟨ysL, lenL, outL, usedL, spanL⟩ := child_facts h (k := 2*f) (by omega) (by omega)
  obtain ⟨ysR, lenR, outR, usedR, spanR⟩ := child_facts h (k := 2*f+1) (by omega) (by omega)
  have bnd := h.heap.bound f (by omega) le_rfl (by omega)
  have la := h.shape.listAlign f (by omega) (by omega)
  have ll := h.shape.listLo f (by omega) (by omega)
  have l1 := h.shape.listAlign (2*f) (by omega) (by omega)
  have l2 := h.shape.listAlign (2*f+1) (by omega) (by omega)
  have ap1 := h.apart f (2*f) (by omega) (by omega) (by omega)
  have ap2 := h.apart (2*f) (2*f+1) (by omega) (by omega) (by omega)
  have t0 := h.top f (by omega) (by omega)
  have t1 := h.top (2*f) (by omega) (by omega)
  have t2 := h.top (2*f+1) (by omega) (by omega)
  have cp : 0 < cap f := by unfold cap; split_ifs <;> omega
  have fw := h.words
  have mod := h.shape.modulus (f/2) (by omega) (by omega)
  -- the parent and modulus words
  have par : TopBatch.read s ((frame f).toNat + 20) = (frame (f/2)).toNat := by
    have e : hi32 s (frame f + BitVec.ofNat 64 16) = frame (f/2) := by
      unfold hi32
      rw [h.heap.static h.shape (by omega) (by omega) 16 (by decide) (by decide) (by decide)
        (by decide)]
      have l := h.shape.parent f (by omega) (by omega)
      unfold hi32 at l; exact l
    rw [read_frame s (by omega) 20 (by decide), word_hi s _ 20 16 rfl rfl, e]
  have modR : TopBatch.read s ((frame (f/2)).toNat + 12) = M (f/2) := by
    have e : hi32 s (frame (f/2) + BitVec.ofNat 64 8) = divisor (M (f/2)) := by
      unfold hi32
      rw [h.heap.static h.shape (by omega) (by omega) 8 (by decide) (by decide) (by decide)
        (by decide)]
      have l := mod.2
      unfold hi32 at l; exact l
    rw [read_frame s (by omega) 12 (by decide), word_hi s _ 12 8 rfl rfl, e, divisor_nat mod.1]
  have kidsR : TopBatch.read s ((frame f).toNat + 16) = (frame (2*f)).toNat := by
    rw [read_frame s (by omega) 16 (by decide), fw.left]
  have fr := h.mem.fresh f (by omega) le_rfl
  let g : HT3.Loop.Layout :=
    ⟨(frame f).toNat, listStart q f, c f, outStart q f, cap f, (frame (2*f)).toNat,
      outStart q (2*f), ysL.length, outStart q (2*f+1), ysR.length,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by unfold outStart; omega⟩, ⟨by unfold outStart; omega, by unfold outStart; omega⟩,
      ⟨by unfold outStart; omega, by unfold outStart; omega, by unfold outStart; omega⟩,
      ⟨by unfold outStart; omega, by unfold outStart; omega, by unfold outStart; omega⟩⟩
  refine ⟨g, rfl, rfl, rfl, rfl, rfl, rfl, lenL, lenR, ⟨⟨⟨by show 0x2060 ≤ (frame (f/2)).toNat; omega,
    by show (frame (f/2)).toNat % 8 = 0; omega,
    by show (frame (f/2)).toNat + 64 ≤ (frame f).toNat; omega⟩,
    ⟨by show (frame f).toNat % 8 = 0; omega, la⟩,
    by show listStart q f + 32 * (c f + cap f) ≤ listStart q f + 64 * cap f; omega,
    mod.1⟩, ?_, ?_, ?_, h.portsS, cp, ?_, ?_, kidsR, par, modR, h.mem.outW f (by omega) (by omega),
    fr.1, fr.2, outL, ?_, ?_, ?_, spanL, ?_⟩⟩
  · rw [h.ptr]; exact frame_w (by omega)
  · rw [h.ptr, h.x6]; exact frame_ne_one lo (by omega)
  · rw [h.mode]; decide
  · show TopBatch.read s (frame f).toNat = listStart q f
    rw [read_start s (by omega), h.heap.start f (by omega) (by omega)]
  · show TopBatch.read s ((frame f).toNat + 4) = listStart q f + 32 * c f
    rw [read_end s (by omega), h.heap.finish f (by omega) le_rfl (by omega)]
  · exact usedL
  · show TopBatch.read s ((frame (2*f)).toNat + 112) = outStart q (2*f+1)
    rw [show (frame (2*f)).toNat + 112 = (frame (2*f+1)).toNat + 48 by omega]; exact outR
  · show TopBatch.read s ((frame (2*f)).toNat + 116) = outStart q (2*f+1) + 4 * ysR.length
    rw [show (frame (2*f)).toNat + 116 = (frame (2*f+1)).toNat + 52 by omega]; exact usedR
  · exact spanR

#print axioms child_facts
#print axioms JAt.input

end Alias29.U2752.SignerLog.HT3Walk
