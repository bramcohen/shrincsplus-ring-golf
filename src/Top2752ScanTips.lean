import Top2752ScanFirst
import Top2752ScanAnyMode

/-!
# Recovery at a tip: the remaining nonces

Status: proves the draw loop of a tip in recovery mode (x7 = 1) against `tipsB`; not shown: the
finish of the tip's list (`finish_list`, the output pointers and the filter) and the joins.

Definitions. `Env m T k`: the facts of `Ctx` that do not depend on the mode, for recovery at
frame `k`: the HASH ports, x6 = frame 1, tree word 0, the static words and the OUT word of
frames `1..k`, and the leaf triples. `outAt i`: the address of frame `i`'s pointer list.

Statement (`tips_loop`). At tip `j` (`412 ≤ j < 824`), from seek with x4 = frame `j`, x7 = 1,
`Env s T j` and the list `es` represented, with `es.length + m = 5`, the machine simulates
`tipsB T j m es` within `111·m + 4` steps, with a `Fair` cost. It ends at `full` (`loc b 300`)
with x4 = frame `j`, x7 = 1, `Env t T j`, the five entries represented, the registers outside
`visitRegs` kept and every word outside `Writes j 5` kept.
`tips_loop_counted` also records that the remaining `m` draws cost exactly `m` blocks.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

variable {im : Image} {b : Word}

/-- The pointer list of frame `i`. -/
def outAt (i : Nat) : Nat := (HT3.Frames.output i (lists i)).toNat

/-- The registers the environment reads. -/
def portRegs : List Reg := [.x5, .x6, .x10, .x11, .x12, .x27]

/-- The machine facts of recovery at frame `k`: frames `1..k` keep their static words and OUT. -/
structure Env (m : MachineState) (T : Leaves) (k : Nat) : Prop where
  ports : TopHash.Ports m
  root : m.getReg .x6 = addr 1
  tree : m.getMem 0x2008 = 0
  statics : ∀ i, 1 ≤ i → i ≤ k → i < 824 → Static m i
  outs : ∀ i, 1 ≤ i → i ≤ k → i < 824 → half m (frameAt i 48) 0 = outAt i
  leaves : ∀ j, 412 ≤ j → j < 824 →
    Signer.HT3Marks.Triple m (leafOf j) (T.getD (leafOf j) default)

theorem Ctx.env {m : MachineState} {T : Leaves} (h : Ctx m T)
    (outs : ∀ i, 1 ≤ i → i < 824 → half m (frameAt i 48) 0 = outAt i) : Env m T 823 :=
  ⟨h.ports, h.root, h.tree, fun i h1 _ h3 => h.statics i h1 h3, fun i h1 _ h3 => outs i h1 h3,
    h.leaves⟩

theorem Env.keep {m m' : MachineState} {T : Leaves} {k k' : Nat} (h : Env m T k) (le : k' ≤ k)
    (regs : ∀ r ∈ portRegs, m'.getReg r = m.getReg r)
    (low : ∀ p : Word, 0x2060 ≤ p.toNat → p.toNat < 0x92000 → m'.getMem p = m.getMem p)
    (stat : ∀ i, 1 ≤ i → i ≤ k' → i < 824 → ∀ off ∈ [8, 16, 32, 40, 48],
      m'.getMem (frameAt i off) = m.getMem (frameAt i off))
    (tree : m'.getMem 0x2008 = 0) : Env m' T k' := by
  have r (x : Reg) (hx : x ∈ portRegs) : m'.getReg x = m.getReg x := regs x hx
  exact ⟨⟨(r _ (by decide)).trans h.ports.mode, (r _ (by decide)).trans h.ports.src,
      (r _ (by decide)).trans h.ports.bytes, (r _ (by decide)).trans h.ports.dst,
      (r _ (by decide)).trans h.ports.radix⟩,
    (r _ (by decide)).trans h.root, tree,
    fun i h1 h2 h3 => static_congr (fun off ho => stat i h1 h2 h3 off (by simp at ho ⊢; omega))
      (h.statics i h1 (by omega) h3),
    fun i h1 h2 h3 => by
      rw [half, stat i h1 h2 h3 48 (by simp)]; exact h.outs i h1 (by omega) h3,
    fun j h1 h2 => leaf_keep (by unfold leafOf; split <;> omega)
      (fun p lo hi => low p lo hi) (h.leaves j h1 h2)⟩

theorem ports_visit : ∀ r ∈ portRegs, r ∉ visitRegs := by decide

theorem RegsPreserved.ports {m m' : MachineState} {L : List Reg} (h : RegsPreserved L m m')
    (d : ∀ r ∈ portRegs, r ∉ L) : ∀ r ∈ portRegs, m'.getReg r = m.getReg r :=
  fun r hr => h r (d r hr)

private theorem bounds : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem lists_lo' {i : Nat} (hi : i < 824) : 0xc0000 ≤ (lists i).toNat := (bounds i hi).1

theorem writes_low {j c : Nat} {p : Word} (hj : j < 824) (lo : 0x2060 ≤ p.toNat)
    (hi : p.toNat < 0x92000) : ¬ Writes j c p := by
  rintro (⟨-, h⟩ | e | ⟨h, -⟩)
  · omega
  · rw [e, addr_nat' hj] at hi; omega
  · have := lists_lo' hj; omega

theorem writes_static {j c i off : Nat} (hj : j < 824) (hi : i < 824) (ho : off ∈ [8, 16, 32, 40, 48]) :
    ¬ Writes j c (frameAt i off) := by
  have o : 8 ≤ off ∧ off < 64 := by simp at ho; omega
  have f := frame_nat hi o.2
  rintro (⟨-, h⟩ | e | ⟨h, -⟩)
  · rw [f] at h; omega
  · have := congrArg BitVec.toNat e
    rw [f, addr_nat' hj] at this; omega
  · have := lists_lo' hj; rw [f] at h; omega

theorem dest1 (b : Word) : HT3.Matched.destination b 1 = TopCombine.loc b 141 := by
  unfold HT3.Matched.destination; simp

theorem tips_loop_counted (c : HT3.Matched.Blocks im b) (T : Leaves) {j : Nat} (hj : 412 ≤ j)
    (hj' : j < 824) :
    ∀ (m : Nat) (s : MachineState) (es : List Ent), es.length + m = 5 →
      s.pc = TopCombine.loc b 141 → s.getReg .x4 = addr j → s.getReg .x7 = 1 → Env s T j →
      Node s j es tipLR 5 →
      SimRun im s (tipsB T j m es) (111 * m + 4) (fun t es' c =>
        (t.pc = TopCombine.loc b 300 ∧ t.getReg .x4 = addr j ∧ t.getReg .x7 = 1 ∧ Env t T j ∧
          Node t j es' tipLR 5 ∧ es'.length = 5 ∧ RegsPreserved visitRegs s t ∧
          (∀ p, ¬ Writes j 5 p → t.getMem p = s.getMem p) ∧ Fair c) ∧ c.blocks = m)
  | 0, s, es, len, pc, p4, p7, env, node => by
    obtain ⟨L1, L3⟩ := bounds j hj'
    rw [cap_tip hj] at L3
    obtain ⟨t, run, tpc, t4, k⟩ := seek_full c.scan pc (by omega) hj' p4 env.root
      (env.statics j (by omega) le_rfl hj') node.finish (by omega)
      (by rw [Uniform2752.Top.cap, if_neg (by omega)]; omega)
    have m0 := getMem_of_mem k.mem
    have regs : RegsPreserved visitRegs s t :=
      fun r hr => k.regs r (fun h => hr (List.mem_append_right _ h))
    refine (SimRun.of_steps_val _ run).conseq (by omega) ?_
    rintro u es' cost ⟨rfl, rfl, rfl⟩ -
    exact ⟨⟨tpc.trans (full_pc b), t4, (k.regs .x7 (by decide)).trans p7,
      env.keep le_rfl (RegsPreserved.ports regs ports_visit) (fun p _ _ => m0 p) (fun _ _ _ _ _ _ => m0 _)
        ((m0 _).trans env.tree),
      node_congr (fun p _ => m0 p) node, by omega, regs, fun p _ => m0 p, fair_steps run⟩, rfl⟩
  | m + 1, s, es, len, pc, p4, p7, env, node => by
    have run := tip_any c T hj hj' pc p4 env.root p7 env.ports node (by omega)
      (env.statics j (by omega) le_rfl hj') (env.statics (j / 2) (by omega) (by omega) (by omega))
      (env.leaves j hj hj') env.tree
    show SimRun im s (tipP T j es.length >>= fun e => tipsB T j m (es ++ [e])) _ _
    refine (SimRun.bind run (P₂ := fun _ _ _ t es' c =>
        (t.pc = TopCombine.loc b 300 ∧ t.getReg .x4 = addr j ∧ t.getReg .x7 = 1 ∧ Env t T j ∧
          Node t j es' tipLR 5 ∧ es'.length = 5 ∧ RegsPreserved visitRegs s t ∧
          (∀ p, ¬ Writes j 5 p → t.getMem p = s.getMem p) ∧ Fair c) ∧ c.blocks = m)
      (m₂ := 111 * m + 4) ?_).conseq (by omega) ?_
    · rintro t e c₁ ⟨tpc, ins, -⟩ -
      have regs : RegsPreserved visitRegs s t :=
        fun r hr => ins.regs r (fun h => hr (List.mem_append_left _ h))
      have envT : Env t T j := env.keep le_rfl (RegsPreserved.ports regs ports_visit)
        (fun p lo hi => ins.mem p (writes_low hj' lo hi))
        (fun i _ _ hi off ho => ins.mem _ (writes_static hj' hi ho)) (ins.tree.trans env.tree)
      refine (tips_loop_counted c T hj hj' m t (es ++ [e]) (by simp; omega) (tpc.trans (dest1 b))
        ins.frame ((ins.regs .x7 (by decide)).trans p7) envT ins.node).conseq le_rfl ?_
      rintro u es' c₂ ⟨⟨upc, u4, u7, envU, nodeU, lenU, regsU, memU, fU⟩, blocks⟩ -
      exact ⟨⟨upc, u4, u7, envU, nodeU, lenU, fun r hr => (regsU r hr).trans (regs r hr),
        fun p hp => (memU p hp).trans (ins.mem p hp), fU⟩, blocks⟩
    · rintro u es' cost ⟨t, e, c₁, c₂, ⟨-, -, kk, hk, ce⟩, -,
        ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, f2⟩, blocks⟩, -, e2⟩ -
      rw [e2, ce]
      refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, ?_⟩, ?_⟩
      exact Fair.add (Fair.add (fair_cost (by omega) (by omega))
        (Fair.add (fair_cost (by omega) (by omega)) (fair_cost (by omega) (by omega)))) f2
      simp only [ExecCost.add]
      omega

theorem tips_loop (c : HT3.Matched.Blocks im b) (T : Leaves) {j : Nat} (hj : 412 ≤ j)
    (hj' : j < 824) :
    ∀ (m : Nat) (s : MachineState) (es : List Ent), es.length + m = 5 →
      s.pc = TopCombine.loc b 141 → s.getReg .x4 = addr j → s.getReg .x7 = 1 → Env s T j →
      Node s j es tipLR 5 →
      SimRun im s (tipsB T j m es) (111 * m + 4) (fun t es' c =>
        t.pc = TopCombine.loc b 300 ∧ t.getReg .x4 = addr j ∧ t.getReg .x7 = 1 ∧ Env t T j ∧
        Node t j es' tipLR 5 ∧ es'.length = 5 ∧ RegsPreserved visitRegs s t ∧
        (∀ p, ¬ Writes j 5 p → t.getMem p = s.getMem p) ∧ Fair c) := by
  intro m s es len pc p4 p7 env node
  exact (tips_loop_counted c T hj hj' m s es len pc p4 p7 env node).conseq le_rfl
    fun _ _ _ h _ => h.1

#print axioms Env.keep
#print axioms tips_loop_counted
#print axioms tips_loop

end Alias29.U2752.Top.Mem
