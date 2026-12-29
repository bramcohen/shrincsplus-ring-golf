import Top2752ScanUseTurn

/-! One recovery compare hit at PC 324. The query reads the current
node but stops at the length saved before combining. A later insertion
therefore cannot affect which index the machine reuses. -/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {im : Image} {b : Word} {T : Leaves} {P : Nat} {F le re : List Ent}
  {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat}
  {m u : MachineState} {es : List Ent} {out : List Nat} {i j : Nat}

/-- The two search exits identify the same first index as `findIdx?` on
the original prefix `F`. There is no uniqueness assumption on a pair. -/
theorem CombAt.query_findIdx (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru m es out)
    (hi : i < Lu.length) (hj : j < Ru.length)
    (q : TopBatch.Next.Query (gP P F.length Lu.length Ru.length hP hP2
      (by have := h.fcap; omega) h.kl.size h.kr.size) m u i j) :
    let found := F.findIdx? (fun e => e.li == Lu[i] && e.ri == Ru[j])
    (TopCombine.Skipped u F.length → found = none) ∧
      ∀ k < F.length, TopCombine.Skipped u k →
        TopCombine.agrees u (TopCombine.slot u k) → found = some k := by
  obtain ⟨left, _, _, lstop, lbound⟩ := kid_row hP2 (.inl rfl) h.kl i hi
  obtain ⟨right, _, _, rstop, rbound⟩ := kid_row hP2 (.inr rfl) h.kr j hj
  have x17 : u.getReg .x17 = TopBatch.w (ptrP (2 * P) Lu[i]) :=
    q.left.trans (congrArg TopBatch.w left)
  have x18 : u.getReg .x18 = TopBatch.w (ptrP (2 * P + 1) Ru[j]) :=
    q.right.trans (congrArg TopBatch.w right)
  have lx32 : Lu[i] < 2^32 := by unfold ptrP at lstop; omega
  have ry32 : Ru[j] < 2^32 := by unfold ptrP at rstop; omega
  have node := node_congr (fun p _ => getMem_of_mem q.mem p) h.node
  let same := fun e : Ent => e.li == Lu[i] && e.ri == Ru[j]
  have cmp (k : Nat) (hk : k < F.length) :
      TopCombine.agrees u (TopCombine.slot u k) ↔ same F[k] = true := by
    rw [h.pre.getElem hk]
    exact agrees_iff hP2 node le_rfl h.small (lt_of_lt_of_le hk h.pre.length_le)
      lx32 ry32 q.start x17 x18
  have skipped {k : Nat} (hk : k ≤ F.length) (prev : TopCombine.Skipped u k)
      (l : Nat) (hl : l < k) : same (F[l]'(lt_of_lt_of_le hl hk)) = false := by
    exact Bool.eq_false_iff.mpr (fun e => (prev l hl).2 ((cmp l (lt_of_lt_of_le hl hk)).mpr e))
  exact ⟨fun prev => findIdx_none same F (skipped le_rfl prev),
    fun k hk prev hit => findIdx_some same F k hk ((cmp k hk).mp hit) (skipped hk.le prev)⟩

/-- A label hit consumes the head of `pairsFrom`. The absence branch
supplies the inputs to `fresh_turn` at PC 240. On reuse the output is
already extended, and the next PC is 324 or the full-output exit 351. -/
theorem CombAt.hit_lookup (code : TopBatch.BatchImage im b) (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru m es out) (pc : m.pc = TopCombine.loc b 324)
    (room : out.length < HT3.Frames.capacity P) (hi : i < Lu.length) (hj : j < Ru.length)
    (x29 : m.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i))
    (x31 : m.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * j))
    (hit : TopCombine.label m .x29 = TopCombine.label m .x31) :
    let found := F.findIdx? (fun e => e.li == Lu[i] && e.ri == Ru[j])
    pairsFrom P le re Lu Ru i j = (Lu[i], Ru[j]) :: pairsFrom P le re Lu Ru i (j+1) ∧
    ∃ t k, Steps im m k k t ∧ k ≤ 7 * F.length + 16 ∧ RegsPreserved clob m t ∧
      ((found = none ∧ t.pc = TopCombine.loc b 240 ∧ t.mem = m.mem ∧
          CombAt T P F le re lx ly cx cy Lu Ru t es out ∧
          t.getReg .x17 = TopBatch.w (ptrP (2 * P) Lu[i]) ∧
          t.getReg .x18 = TopBatch.w (ptrP (2 * P + 1) Ru[j]) ∧
          t.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i) ∧
          t.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * (j+1))) ∨
       (∃ l, found = some l ∧ l < F.length ∧
          CombAt T P F le re lx ly cx cy Lu Ru t es (out ++ [l]) ∧
          t.mem = (TopBatch.put (TopBatch.put m (outAt P + 4 * out.length) (ptrP P l))
            (0x92000 + 64 * P + 52) (outAt P + 4 * out.length + 4)).mem ∧
          ((t.pc = TopCombine.loc b 324 ∧ out.length + 1 < HT3.Frames.capacity P ∧
              t.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i) ∧
              t.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * (j+1))) ∨
            (t.pc = TopCombine.loc b 351 ∧ out.length + 1 = HT3.Frames.capacity P)))) := by
  intro found
  constructor
  · have same := (label_iff hP hP2 h.kl h.kr i j hi hj x29 x31).mp hit
    have matchAt : agree P (atE le (Lu.getD i 0)) (atE re Ru[j]) = true := by
      rw [List.getD_eq_getElem _ _ hi]
      exact same
    rw [pairs_hit hj matchAt, List.getD_eq_getElem _ _ hi]
  obtain ⟨u,q,result⟩ := hit_step code pc (h.cursor hP hP2 room hi hj.le x29 x31) hj hit
  obtain ⟨absent, foundAt⟩ := h.query_findIdx hP hP2 hi hj q
  rcases result with ⟨t,k,run,bound,prev,dest,cur,mem,regs,left,right⟩ |
    ⟨t,k,l,run,bound,hl,prev,ok,regs,mem,exit⟩
  · exact ⟨t,k,run,bound,regs,.inl ⟨absent prev,dest,mem,h.keep mem regs,
      left.trans (congrArg TopBatch.w (kid_row hP2 (.inl rfl) h.kl i hi).1),
      right.trans (congrArg TopBatch.w (kid_row hP2 (.inr rfl) h.kr j hj).1),
      cur.left,cur.right⟩⟩
  · have len : (itemsOf m P out).length = out.length := by simp [itemsOf]
    rw [TopBatch.Next.Layout.pos, len] at mem
    rw [len] at exit
    exact ⟨t,k,run,bound,regs,.inr ⟨l,foundAt l hl prev ok,hl,
      h.put2 hP hP2 room (lt_of_lt_of_le hl h.pre.length_le) mem regs,mem,exit⟩⟩

#print axioms CombAt.query_findIdx
#print axioms CombAt.hit_lookup
end Alias29.U2752.Top.Mem
