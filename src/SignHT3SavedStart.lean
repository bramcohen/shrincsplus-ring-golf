import SignHT3SavedSource
import LeafRetainedReveal

/-! The saved path table tracks the copied heap and the static
moduli. Also retain the two quotient pairs beside the two gate tokens
through the count calls, narrowing, seed query and header reload. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.Contest Alias29.SignRetry OracleComp
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place)
open Alias29.U2752.Top (Top2752)
open Alias29.U2752.Retained (Kept)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
attribute [local irreducible] SaltWire.index SaltWire.hide

def region (a : Word) := SavedPath.region a ∨ (4992 ≤ a.toNat ∧ a.toNat < 5040)

theorem outside {a : Word} (h : region a) : Outside a := by
  rcases h with saved | words
  · exact (SavedPath.retained a saved).outside
  · refine ⟨?_, ?_, .inr (by omega)⟩ <;> rintro rfl <;> exact absurd words (by decide)

structure Cache (tree s : MachineState) (q : Node × Node) : Prop where
  data : SavedPath.Data tree s
  stored : TopTokens.Stored s q

variable {tree entry s u v : MachineState} {q : Node × Node}
  {S : OpenScan} {t : Top2752 S.toScan} {input : ShrincsGolf.Input images2752.sizes .sign}

/-- The count, narrowing, seed and scan workspaces end below the bitmap.
This also protects the signer's packing fields and retained node bank. -/
def High (s u : MachineState) : Prop :=
  ∀ x : Word, 0x58000 ≤ x.toNat → u.getMem x = s.getMem x

theorem High.trans (a : High s u) (b : High u v) : High s v :=
  fun x hx => (b x hx).trans (a x hx)

theorem High.kept (a : High s u) : Kept s u :=
  Kept.of_frame fun x hx => a x ((by decide : 0x58000 ≤ 0x830000).trans hx.1)

theorem Cache.keep (a : Cache tree s q)
    (mem : ∀ x, region x → u.getMem x = s.getMem x) : Cache tree u q := by
  refine ⟨a.data.transfer (fun x hx => mem x (.inl hx)), ?_⟩
  constructor
  · rw [mem 4992 (.inr (by decide)), a.stored.left]
  · rw [mem 5000 (.inr (by decide)), a.stored.right]
  · rw [mem 5008 (.inr (by decide)), mem 5016 (.inr (by decide)), a.stored.leftQuotient]
  · rw [mem 5024 (.inr (by decide)), mem 5032 (.inr (by decide)), a.stored.rightQuotient]

/-- Live scans can discard the salt and HASH reply words. Both pairs
of quotient words remain visible to this projection. -/
def projection (tree : MachineState) (q : Node × Node) : Projection := fun m =>
  ∃ s, Cache tree s q ∧ ∀ a : {p : Word // Outside p}, region a.val → m a = s.getMem a.val

theorem projected : projection tree q (Bitmap.mem s) ↔ Cache tree s q := by
  constructor
  · rintro ⟨v, d, eq⟩
    exact d.keep fun x hx => eq ⟨x, outside hx⟩ hx
  · exact fun a => ⟨s, a, fun _ _ => rfl⟩

private theorem bounds {a : Word} (h : StartupWord a) :
    (a.toNat < 0x10000 ∨ 0x58000 ≤ a.toNat) ∧ (a.toNat < 4992 ∨ 5040 ≤ a.toNat) := by
  rcases h with low | bitmap | high
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at low
    rcases low with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · unfold Bitmap.Region at bitmap
    omega
  · omega

/-- The save, count, seed and resume code preserves the upper caller
memory and the band above the seed state up to the count workspace.
The latter includes the tree word at 0x2008. -/
def StartupFrame (s v : MachineState) : Prop :=
  ∀ x : Word, 0x18f0 ≤ x.toNat → x.toNat < 0x10000 ∨ 0x58000 ≤ x.toNat →
    v.getMem x = s.getMem x

theorem StartupFrame.high (p : StartupFrame s v) : High s v :=
  fun x lo => p x (by omega) (.inr lo)

private theorem counts
    (d : Scan.Chosen (initialState images2752 .sign input) (TopTokens.mark (chosenPair tree)) tree) :
    ∃ u j c, Steps image (tree.setPC 0x1018) j c u ∧ j ≤ 51860 ∧ c ≤ 51878 ∧
      u.pc = 0x1114 ∧ u.getReg .x2 = 0x18d0 ∧
      BeforeSeed (initialState images2752 .sign input) u ∧ Cache tree u (chosenPair tree) ∧
      StartupFrame tree u ∧ (∃ a, Counts.Done a u) := by
  have sel := SaveTop.selected d.bounds
  have start : SaveTop.Selected (tree.setPC 0x1018) (SaveTop.source tree) :=
    ⟨sel.left, sel.right, sel.valid, sel.children⟩
  obtain ⟨a, copy, done⟩ := SaveTop.run rfl start
  have table : PathData.Table a := by
    apply (PathData.loaded input).transfer
    intro x lo _
    exact (done.frame x (by omega)).trans (d.frame x (.inl (.inr (.inr (by omega)))))
  have heap : SavedPath.Data tree a := ⟨done.saved, table⟩
  obtain ⟨b, j, c, hj, hc, splitRun, splitDone⟩ :=
    TopTokens.run done.pc (done.state.trans d.state) done.base
  have stored := splitDone.stored
  have same : TopTokens.pair a = chosenPair tree := by
    obtain ⟨l, r, x, y⟩ := done.pair
    rw [TopTokens.pair, l, r, x, y, ← sel.left, ← sel.right]
    rfl
  rw [same] at stored
  have cache : Cache tree b (chosenPair tree) := by
    refine ⟨heap.transfer ?_, stored⟩
    intro x hx
    unfold SavedPath.region at hx
    exact splitDone.frame x (by omega)
  have empty (x : Word) (lo : 0x10000 ≤ x.toNat) (hi : x.toNat < 0x40000) : b.getMem x = 0 := by
    have base : dataBase (images2752.image .sign) = 0xff6000 := base_eq
    have len : (images2752.image .sign).data.length = 40960 := data_length
    rw [splitDone.frame _ (by omega), done.frame _ (by omega), MachineState.getMem_setPC,
      d.frame _ (.inr ⟨lo, hi⟩)]
    exact initialState_sign_getMem_zero images2752 input x rfl rfl (by omega)
      (by rw [base]; omega) (by rw [base, len]; decide)
  obtain ⟨u, j', c', hj', hc', build, out⟩ := Counts.run splitDone.pc empty
  refine ⟨u, _, _, (copy.trans splitRun).trans build, by omega, by omega, out.pc,
    (out.regs _ (by decide)).trans ((splitDone.regs _ (by decide)).trans
      (done.state.trans d.state)), (BeforeSeed.initial input).keep ?_, cache.keep ?_, ?_, ⟨_, out⟩⟩
  · intro x hx
    obtain ⟨away, below⟩ := bounds hx
    exact (out.frame x (by omega)).trans ((splitDone.frame x below).trans
      ((done.frame x (by omega)).trans (d.frame x (.inl hx))))
  · intro x hx
    unfold region SavedPath.region at hx
    exact out.frame x (by omega)
  · intro x lo away
    exact (out.frame x (by omega)).trans ((splitDone.frame x (by omega)).trans
      ((done.frame x (by omega)).trans MachineState.getMem_setPC))

private theorem first (pc : s.pc = 0x1114) (state : s.getReg .x2 = 0x18d0)
    (before : BeforeSeed entry s) (data : Cache tree s q) (h : Hash) :
    ∃ v, Live entry h (TopTokens.mark q) (withMemory entry h (projection tree q))
        (2^25) 26 ([], fun _ => 0) v ∧ StartupFrame s v ∧
      (∃ a, Narrow.Done s a ∧ ∀ x : Word, 0x10000 ≤ x.toNat → v.getMem x = a.getMem x) ∧
      FixedSegment image h (Eq v) s 1 3646 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + 3647) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge 3776 1 := by
  obtain ⟨a, run, row⟩ := Narrow.run pc
  have pre : BeforeSeed entry a := before.keep fun x hx =>
    row.frame x (by have := (bounds hx).1; omega)
  have base : a.getReg .x2 = 0x18d0 := (row.regs _ (by decide)).trans state
  have ready := Seed.ready base pre.same h
  have cache : Cache tree (Seed.done a (h (SaltWire.seed entry))) q := by
    apply data.keep
    intro x hx
    unfold region SavedPath.region at hx
    refine (ready.frame x (by omega) ?_ ?_).trans (row.frame x (by omega))
    all_goals rintro rfl; exact absurd hx (by decide)
  obtain ⟨ix, paid⟩ := ready.counters pre.index pre.paid
  have resume : FirstResume entry h (TopTokens.mark q) (Seed.done a (h (SaltWire.seed entry))) :=
    ⟨ready.pc, ready.state, ix, paid, ready.saved pre.limits, ready.bitmap pre.bitmap,
      ready.table pre.table, cache.stored.tokens⟩
  obtain ⟨go, live⟩ := resume.run
  refine ⟨_, live.add_memory (projected.mpr (cache.keep ?_)), ?_, ⟨_, row, ?_⟩, ?_, fun fuel => ?_⟩
  · intro x hx
    unfold region SavedPath.region at hx
    exact resumed_mem _ _ _ (by omega)
  · intro x lo away
    exact (resumed_mem _ _ _ (by omega)).trans
      ((ready.high x lo).trans (row.frame x (by omega)))
  · intro x lo
    exact (resumed_mem _ _ _ (by omega)).trans (ready.high x (by omega))
  · refine .steps (o := 57) run
      (((Seed.call row.pc pre.same).fixed h).bind (b' := 0) (o' := 38) ?_)
    rintro _ rfl
    exact .steps (Seed.setup base _) (.steps go (.next rfl))
  · rw [show fuel + 3647 = fuel + 28 + 30 + 3589 by omega, run.execute,
      evalWithAnswerFn_map, Seed.execute row.pc base pre.same h, go.execute,
      evalWithAnswerFn_map, charge_charge, charge_charge]

/-- Start the first scan for the actual pair read by the signer.
The count tables and narrowed row come from this same execution. -/
theorem start_pair_rows
    (d : Scan.Chosen (initialState images2752 .sign input) (TopTokens.mark (chosenPair tree)) tree)
    (h : Hash) :
    let z := initialState images2752 .sign input
    let q := chosenPair tree
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h (TopTokens.mark q) (withMemory z h (projection tree q))
        (2^25) 26 ([], fun _ => 0) v ∧ StartupFrame tree v ∧
      (∃ a u w, Counts.Done a u ∧ Narrow.Done u w ∧
        ∀ x : Word, 0x10000 ≤ x.toNat → v.getMem x = w.getMem x) ∧
      FixedSegment image h (Eq v) (tree.setPC 0x1018) 1 55524 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  obtain ⟨u, j, c, run, steps, cycles, pc, base, pre, data, countFrame, ⟨a, count⟩⟩ :=
    counts d
  obtain ⟨v, live, firstFrame, ⟨w, row, keep⟩, segment, cost⟩ := first pc base pre data h
  exact ⟨v, 3647+j, c+3776, by omega, by omega, live,
    fun x lo away => (firstFrame x lo away).trans (countFrame x lo away),
    ⟨a, u, w, count, row, keep⟩, (FixedSegment.steps run segment).weaken le_rfl (by omega),
    fun fuel => by
    rw [← Nat.add_assoc, run.execute, evalWithAnswerFn_map, cost, charge_charge]⟩

/-- Keep the actual count and narrowing witnesses on the path
to the first scan, including the complete frame above the seed. -/
theorem Roots.start_rows (roots : Roots tree (S.chosen t.out))
    (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = (initialState images2752 .sign input).getMem a) (h : Hash) :
    let z := initialState images2752 .sign input
    let q := S.pair t.out
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h (TopTokens.mark q) (withMemory z h (projection tree q))
        (2^25) 26 ([], fun _ => 0) v ∧ High tree v ∧
      (∃ a u w, Counts.Done a u ∧ Narrow.Done u w ∧
        ∀ x : Word, 0x10000 ≤ x.toNat → v.getMem x = w.getMem x) ∧
      FixedSegment image h (Eq v) (tree.setPC 0x1018) 1 55524 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  have ready := roots.chosen state frame
  rw [← roots.pair] at ready
  obtain ⟨v, j, c, hj, hc, live, keep, rows, segment, run⟩ := start_pair_rows ready h
  rw [roots.pair] at live
  exact ⟨v, j, c, hj, hc, live, keep.high, rows, segment, run⟩

/-- From the successful top-tree branch to the first digest scan.
All scan items, including the saved quotients, come from the source
records and the loaded image. -/
theorem Roots.start_high (roots : Roots tree (S.chosen t.out))
    (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = (initialState images2752 .sign input).getMem a) (h : Hash) :
    let z := initialState images2752 .sign input
    let q := S.pair t.out
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h (TopTokens.mark q) (withMemory z h (projection tree q))
        (2^25) 26 ([], fun _ => 0) v ∧ High tree v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  obtain ⟨v, j, c, hj, hc, live, high, _, _, run⟩ := roots.start_rows state frame h
  exact ⟨v, j, c, hj, hc, live, high, run⟩

theorem Roots.start_kept (roots : Roots tree (S.chosen t.out))
    (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = (initialState images2752 .sign input).getMem a) (h : Hash) :
    let z := initialState images2752 .sign input
    let q := S.pair t.out
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h (TopTokens.mark q) (withMemory z h (projection tree q))
        (2^25) 26 ([], fun _ => 0) v ∧ Kept tree v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  obtain ⟨v, j, c, hj, hc, live, high, run⟩ := roots.start_high state frame h
  exact ⟨v, j, c, hj, hc, live, high.kept, run⟩

theorem Roots.start (roots : Roots tree (S.chosen t.out))
    (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = (initialState images2752 .sign input).getMem a) (h : Hash) :
    let z := initialState images2752 .sign input
    let q := S.pair t.out
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h (TopTokens.mark q) (withMemory z h (projection tree q))
        (2^25) 26 ([], fun _ => 0) v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  obtain ⟨v, j, c, hj, hc, live, _, run⟩ := roots.start_kept state frame h
  exact ⟨v, j, c, hj, hc, live, run⟩

#print axioms High.trans
#print axioms High.kept
#print axioms StartupFrame.high
#print axioms start_pair_rows
#print axioms Roots.start_rows
#print axioms Roots.start_high
#print axioms Roots.start_kept
#print axioms Cache.keep
#print axioms projected
#print axioms Roots.start
end Alias29.U2752.Signer.Scan.HT3.Opening
