import SignLogRetainedBatchBorn2752

/-! See SignLogRetainedStatic2752.md, SignLogRetainedFrameWrites2752.md and SignLogRetainedAligned2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity mono)
open HT3.Frames (capacity)
open TopBatch (read Valid w)
variable {r s t u v : MachineState} {hash : Hash} {j k n m a d p : Nat} {b : Word}
  {im : Image} {g : HT3.Loop.Layout} {xs : TopBatch.Items} {cost : ExecCost}

def FixedRead (z : Nat) : Prop :=
  Valid z ∧ 0x80000 ≤ z ∧ z < 0x9ee00 ∧
    (z < 0x92000 ∨ z%64 = 8 ∨ z%64 = 12 ∨ z%64 = 16 ∨ z%64 = 20 ∨
      z%64 = 32 ∨ z%64 = 36 ∨ z%64 = 40)

structure StaticCopy (r s : MachineState) : Prop where
  tree : s.getMem 0x2008 = r.getMem 0x2008
  fields : ∀ z, FixedRead z → read s z = read r z

theorem StaticCopy.trans (a : StaticCopy r s) (b : StaticCopy s t) : StaticCopy r t :=
  ⟨b.tree.trans a.tree,fun z hz => (b.fields z hz).trans (a.fields z hz)⟩

theorem StaticCopy.same (mem : t.mem = s.mem) : StaticCopy s t :=
  ⟨by simp only [MachineState.getMem,mem],fun z _ => TopBatch.read_congr mem z⟩

private def disjointField (k : Nat) : Prop :=
  ¬ (k = 8 ∨ k = 12 ∨ k = 16 ∨ k = 20 ∨ k = 32 ∨ k = 36 ∨ k = 40)

private theorem avoidField {z f j : Nat} (fixed : FixedRead z) (site : f = node j)
    (k : Nat) (small : k < 64) (away : disjointField k) : z ≠ f + k := by
  intro eq
  have base : 0x92000 ≤ z := by
    rw [eq,site]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have rem : z % 64 = k := by
    rw [eq,site,node,Nat.add_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
      show 0x92000 % 64 = 0 from rfl,Nat.zero_add,Nat.mod_eq_of_lt small]
  have options := fixed.2.2.2.resolve_left (Nat.not_lt_of_ge base)
  rw [rem] at options
  exact away options

private theorem frameAligned {z : Nat} (fixed : FixedRead z) (j : Nat) :
    z - z % 8 ≠ node j ∧ z - z % 8 ≠ node j + 24 := by
  have ranges : ∀ r : Fin 8, disjointField r.val ∧
      24 + r.val < 64 ∧ disjointField (24 + r.val) := by
    unfold disjointField
    decide +kernel
  have lt := Nat.mod_lt z (by decide : 0 < 8)
  obtain ⟨front,small,back⟩ := ranges ⟨_,lt⟩
  have add := (Nat.sub_add_cancel (Nat.mod_le z 8)).symm
  constructor
  · intro first
    rw [first] at add
    exact avoidField fixed (j := j) rfl _ (Nat.lt_trans lt (by decide)) front add
  · intro cursor
    rw [cursor,Nat.add_assoc] at add
    exact avoidField fixed (j := j) rfl _ small back add

private theorem frameWrites {z f j : Nat} (fixed : FixedRead z) (site : f = node j) :
    z ≠ f + 4 ∧ z ≠ f + 44 ∧ z ≠ f + 52 := by
  exact ⟨avoidField fixed site 4 (by decide) (by unfold disjointField; decide),
    avoidField fixed site 44 (by decide) (by unfold disjointField; decide),
    avoidField fixed site 52 (by decide) (by unfold disjointField; decide)⟩

theorem StaticCopy.cursor {x : Word} (ptr : s.getReg .x4 = frame j)
    (hi : j < 824) (save : TopSeek.Write s t x) : StaticCopy s t := by
  have keep (q : Word) (ne : q.toNat ≠ node j+24) : t.getMem q = s.getMem q := by
    apply save.keep
    rw [stateAddr_frame ptr]
    rintro rfl
    rw [frame_add_nat hi 24 (by decide)] at ne
    exact ne rfl
  refine ⟨keep _ (by change 0x2008 ≠ node j+24; unfold node; omega),?_⟩
  intro z hz
  apply read_of_word
  apply keep
  rw [align_nat (Nat.lt_trans hz.2.2.1 (by decide))]
  exact (frameAligned hz j).2

theorem storeOutside (inv : Inventory s) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hi : j < 824) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n) (store : Store s t u v n b) :
    ∀ q, q ≠ frame j → (¬ portArea q ∨ q = 0x2008) → ¬ listArea s j q →
      v.getMem q = s.getMem q := by
  have slotN : (TopHash.slot s).toNat = listStart s j + 32*n := by
    rw [TopHash.slot,ptr,toNat_zext32,← count] <;> rfl
  have startN : (TopHash.start s).toNat = listStart s j := by
    rw [TopHash.start,ptr,toNat_zext32] <;> rfl
  obtain ⟨low,high⟩ := allocation hi
  have first := inv.pool.first lo hi
  have lim := walkCapacity lo
  exact store_mem_tree ptr hi room store slotN startN (by omega) (by omega)

theorem StaticCopy.put (inv : Inventory s) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hi : j < 824) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n) (store : Store s t u v n b) :
    StaticCopy s v := by
  have keep := storeOutside inv ptr lo hi room count store
  have first := inv.pool.first lo hi
  have base := (allocation hi).1
  have tree : (0x2008 : Word).toNat = 0x2008 := rfl
  have fj := frame_nat (j := j) (by omega)
  refine ⟨keep _ (ne_of_apply_ne BitVec.toNat (by omega)) (.inr rfl)
    (by unfold listArea; omega),?_⟩
  intro z hz
  have pos := align_nat (n := z) (Nat.lt_trans hz.2.2.1 (by decide))
  apply read_of_word
  apply keep
  · apply ne_of_apply_ne BitVec.toNat
    rw [pos,fj]
    exact (frameAligned hz j).1
  · left
    have low := hz.2.1
    unfold portArea
    omega
  · intro inside
    have below := Nat.lt_of_le_of_lt (Nat.sub_le z (z % 8)) hz.2.2.1
    rw [← pos] at below
    have ge := inside.1
    rw [first] at ge
    exact Nat.not_lt_of_ge (Nat.le_trans (by decide : 0x9ee00 ≤ 0xc0000)
      (Nat.le_trans base ge)) below

theorem StaticCopy.tip (inv : Inventory s) (lo : 2 ≤ j) (hi : j < 824)
    (input : TopBatch.Tip s (node j) a n d)
    (done : TopBatch.FinishedTip b s t (node j) a n d) : StaticCopy s t := by
  have out := input.out.symm.trans (inv.pool j lo hi).2.1
  have base := (allocation hi).1
  have tree : (0x2008 : Word).toNat = 0x2008 := rfl
  refine ⟨done.mem _ (.inl (by unfold node; omega)) (.inl (by omega)),?_⟩
  intro z hz
  obtain ⟨saved,used⟩ := (frameWrites (j := j) hz rfl).2
  exact done.words z hz.1 saved used (.inl (by
    rw [out]
    exact Nat.lt_of_lt_of_le hz.2.2.1 (Nat.le_trans (by decide : 0x9ee00 ≤ 0xc0000)
      (Nat.le_trans base (Nat.le_add_right _ _)))))

theorem StaticCopy.batch (inv : Inventory s) (lo : 2 ≤ j) (hi : j < 824)
    (site : g.f = node j) (code : HT3.Matched.Blocks im b) (pc : s.pc = TopCombine.loc b 300)
    (input : HT3.Loop.Input g p m s) (done : HT3.Loop.Batch im b g p m s t xs cost) :
    StaticCopy s t := by
  have first := (inv.pool j lo hi).1
  rw [← site,input.start] at first
  have base := (allocation hi).1
  refine ⟨done.tree code pc input,?_⟩
  intro z hz
  obtain ⟨ne,saved,used⟩ := frameWrites hz site
  exact done.unchanged z hz.1 (.inr (Nat.le_trans (by decide : 0x2060 ≤ 0x80000) hz.2.1))
    ne saved used (.inl (by
      rw [first]
      exact Nat.lt_of_lt_of_le hz.2.2.1 (Nat.le_trans (by decide : 0x9ee00 ≤ 0xc0000) base)))

theorem BootEvents.staticCopy (events : BootEvents hash r t) (initial : Inventory r) :
    StaticCopy r t := by
  induction events with
  | start => exact ⟨rfl,fun _ _ => rfl⟩
  | read _ mem ih => exact ih.trans (.same mem)
  | write _ ptr hi save ih => exact ih.trans (.cursor ptr hi save)
  | put prev ptr lo hi room count store _ _ ih =>
    exact ih.trans (.put (prev.inventory installedBatchInsertion initial) ptr lo hi room count store)
  | tip prev lo hi _ input done ih =>
    exact ih.trans (.tip (prev.inventory installedBatchInsertion initial) lo hi input done)
  | batch prev lo hi site _ _ _ code pc input done _ ih =>
    exact ih.trans (.batch (prev.inventory installedBatchInsertion initial) lo (by omega) site code pc input done)

theorem IssuedAt.staticCopy (issued : IssuedAt hash g m k v t) (endCopy : StaticCopy r t)
    (site : g.f = node j) (base : 0xc0000 ≤ g.a) : StaticCopy r v := by
  refine ⟨issued.tree.symm.trans endCopy.tree,?_⟩
  intro z hz
  refine Eq.trans ?_ (endCopy.fields z hz)
  obtain ⟨ne,_,used⟩ := frameWrites hz site
  exact (issued.kept z hz.1 (.inr (Nat.le_trans (by decide : 0x2060 ≤ 0x80000) hz.2.1))
    ne used (.inl (Nat.lt_of_lt_of_le hz.2.2.1
      (Nat.le_trans (by decide : 0x9ee00 ≤ 0xc0000) base)))).symm

#print axioms avoidField
#print axioms frameAligned
#print axioms frameWrites
#print axioms StaticCopy.trans
#print axioms StaticCopy.same
#print axioms StaticCopy.cursor
#print axioms storeOutside
#print axioms StaticCopy.put
#print axioms StaticCopy.tip
#print axioms StaticCopy.batch
#print axioms BootEvents.staticCopy
#print axioms IssuedAt.staticCopy
end Alias29.U2752.SignerLog.HT3Walk
end
