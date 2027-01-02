import SignStoreOwnerRow

/-! All three owner-tree frame initializations, up to the search at seek.
The entry link and position are saved before allocating frames. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

inductive Height where
  | four | five | six

def Height.value : Height → Word
  | .four => 4 | .five => 5 | .six => 6

def Height.entry : Height → Word
  | .four => 0x74c0 | .five => 0x7c28 | .six => 0x840c

def Height.seek : Height → Word
  | .four => 0x7798 | .five => 0x7f7c | .six => 0x87e0

def Height.link : Height → Word
  | .four => 0x7190 | .five => 0x7248 | .six => 0x7300

def setup : Code :=
  [0x001001b7, 0x0011b023, 0x00b1b423, 0x000b0437, 0x50540413, 0x0081a823,
   0x00000293, 0x00002537, 0x04000593, 0x04050613, 0x0081b403, 0x00853423,
   0x00101337, 0x04030313, 0x00030213, 0x00100413, 0x001044b7, 0x001016b7,
   0x00000713]

private def internal (words : Code) (level : Nat) : Row :=
  ⟨words ++ (if level = 0 then [] else [BitVec.ofNat 32 (0x937 + 0x10000000*level)]) ++
    [if level = 0 then 0x60000913 else 0x60090913, 0x000109b7], false⟩

private def initial (h : Nat) : List Row :=
  [internal [0x08000793, 0x00000813, 0x00000893] (h-1),
   internal [0x20000793, 0x0004c837, 0x86080813, 0x000098b7, 0x70c88893] (h-2),
   internal [0x20000793, 0x00012837, 0x1e080813, 0x000028b7, 0x43c88893] (h-3),
   internal [if h = 4 then 0x10000793 else 0x01000793, 0x00009837, 0x3e080813,
     0x000018b7, 0x27c88893] (h-4)]

def Height.rows : Height → List Row
  | .four => initial 4 ++ [⟨[0x00000793, 0x00005837, 0xd0080813, 0x000018b7, 0x9a088893], true⟩]
  | .five => initial 5 ++
      [internal [0x10000793, 0x00001837, 0x44080813, 0x28800893] 0,
       ⟨[0x00000793, 0x00002837, 0x24080813, 0x44800893], true⟩]
  | .six => initial 6 ++
      [internal [0x01000793, 0x00001837, 0x44080813, 0x28800893] 1,
       internal [0x10000793, 0x00001837, 0x9a080813, 0x13400893] 0,
       ⟨[0x00000793, 0x00002837, 0xa6080813, 0x34c00893], true⟩]

def Height.finish (h : Height) : Code :=
  ([0x00030213, 0x00000393, 0x00000d13, 0x08300d93] : Code) ++
    (match h with
    | .four => [0x00101e37, 0x7c0e0e13]
    | .five => [0x00102e37, 0xfc0e0e13]
    | .six => [0x00103e37, 0xfc0e0e13] : Code)

def rowsCode : List Row → Nat → Code
  | [], _ => []
  | r::rs, i => r.code (2*i) ++ rowsCode rs (2*i)

def rowsCost : List Row → Nat → Nat
  | [], _ => 0
  | r::rs, i => r.cost i + rowsCost rs (2*i)

def rowsValid : List Row → Nat → Prop
  | [], _ => True
  | r::rs, i => 2*i ≤ 128 ∧ r.valid (2*i) ∧ rowsValid rs (2*i)

variable {s t : MachineState} {p : Word} {i : Nat} {h : Height}

inductive RowsTrace : List Row → Nat → MachineState → MachineState → Prop
  | nil (i : Nat) (s : MachineState) : RowsTrace [] i s s
  | cons {i : Nat} {s v w t : MachineState} {r : Row} {rs : List Row}
      (prep : Effect r.setup s v) (walk : RowTrace r.leaf (2*i) i i v w)
      (rest : RowsTrace rs (2*i) w t) : RowsTrace (r::rs) i s t

def ports (s : MachineState) := (s.getReg .x5,s.getReg .x10,s.getReg .x11,s.getReg .x12)

/-- Initialization witnesses for obtaining the stored fields without
requiring a description of the incoming heap. -/
def Installed (h : Height) (t : MachineState) : Prop :=
  ∃ v w, RowsTrace h.rows 1 v w ∧
    v.getReg .x9 = 0x104000 ∧ v.getReg .x13 = 0x101000 ∧ v.getReg .x14 = 0 ∧
    ports v = (0,0x2000,64,0x2040) ∧ ports t = ports w ∧ t.mem = w.mem

private theorem rows_run {rs : List Row} (code : CodeAt image p (rowsCode rs i))
    (valid : rowsValid rs i) (pc : s.pc = p) (c : Cursor i s) (pos : 0 < i) :
    ∃ t, Steps image s (rowsCost rs i) (rowsCost rs i) t ∧
      t.pc = p + offset (rowsCode rs i).length ∧ Fixed s t ∧ RowsTrace rs i s t := by
  induction rs generalizing s p i with
  | nil => exact ⟨_,.refl s,pc.trans (BitVec.add_zero p).symm,.refl _,.nil _ _⟩
  | cons r rs ih =>
    rw [rowsCode] at code
    rw [rowsValid] at valid
    obtain ⟨a,b⟩ := splitCode code
    obtain ⟨u,q,e,d,f,v,setup,trace⟩ := Row.run_trace a valid.2.1 pc c pos valid.1
    obtain ⟨v',w,g,k,rest⟩ := ih b valid.2.2 e d (by omega)
    refine ⟨v',q.trans w,?_,f.trans k,.cons setup trace rest⟩
    rw [g,rowsCode,List.length_append,offset_add,BitVec.add_assoc]

def Height.code (h : Height) := setup ++ (rowsCode h.rows 1 ++ h.finish)

private theorem image_at (h : Height) : CodeAt image h.entry h.code := by
  cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem valid_rows (h : Height) : rowsValid h.rows 1 := by
  cases h <;> repeat' first | refine And.intro (by decide) ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,?_⟩ | exact True.intro

abbrev beginTree.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 0x100000#64), r4 := (.c 0x101040#64), r5 := (.c 0#64), r6 := (.c 0x101040#64), r8 := (.c 1#64), r9 := (.c 0x104000#64), r10 := (.c 0x2000#64), r11 := (.c 64#64), r12 := (.c 0x2040#64), r13 := (.c 0x101000#64), r14 := (.c 0#64) }, [(⟨none, 0x2008#64⟩, (.reg .x11)), (⟨none, 0x100010#64⟩, (.bin (.st .w 0) (.ld (.c 0x100010#64)) (.c 0xb0505#64))), (⟨none, 0x100008#64⟩, (.reg .x11)), (⟨none, 0x100000#64⟩, (.reg .x1))], []⟩, (.c 0x104c#64), .fuel, 19, 19⟩
theorem beginTree : (symRun {} setup 0x1000#64 19) = some beginTree.res := by rfl
abbrev endFour.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.reg .x6), r7 := (.c 0#64), r26 := (.c 0#64), r27 := (.c 131#64), r28 := (.c 0x1017c0#64) }, [], []⟩, (.c 0x7798#64), .fuel, 6, 6⟩
theorem endFour : (symRun {} (Height.finish .four) 0x7780#64 6) = some endFour.res := by rfl
abbrev endFive.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.reg .x6), r7 := (.c 0#64), r26 := (.c 0#64), r27 := (.c 131#64), r28 := (.c 0x101fc0#64) }, [], []⟩, (.c 0x7f7c#64), .fuel, 6, 6⟩
theorem endFive : (symRun {} (Height.finish .five) 0x7f64#64 6) = some endFive.res := by rfl
abbrev endSix.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.reg .x6), r7 := (.c 0#64), r26 := (.c 0#64), r27 := (.c 131#64), r28 := (.c 0x102fc0#64) }, [], []⟩, (.c 0x87e0#64), .fuel, 6, 6⟩
theorem endSix : (symRun {} (Height.finish .six) 0x87c8#64 6) = some endSix.res := by rfl

/-- Heap traversal starts at the root in first-pass mode. -/
structure Seeking (h : Height) (t : MachineState) : Prop where
  pc : t.pc = h.seek
  ctrl : t.getReg .x3 = 0x100000
  node : t.getReg .x4 = 0x101040
  root : t.getReg .x6 = 0x101040
  pass : t.getReg .x7 = 0
  twin : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  last : t.getReg .x28 = framePtr (2^h.value.toNat * 2 - 1)

private theorem finish_run
    (code : CodeAt image (h.entry + offset setup.length + offset (rowsCode h.rows 1).length) h.finish)
    (pc : s.pc = h.entry + offset setup.length + offset (rowsCode h.rows 1).length)
    (ctrl : s.getReg .x3 = 0x100000) (root : s.getReg .x6 = 0x101040) :
    ∃ t, Steps image s 6 6 t ∧ Seeking h t ∧ Fixed s t ∧ ports t = ports s ∧ t.mem = s.mem := by
  cases h
  · exact ⟨_,symRun_sound endFour code s pc True.intro,
      ⟨rfl,ctrl,root,root,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,fun _ _ => rfl⟩,rfl,rfl⟩
  · exact ⟨_,symRun_sound endFive code s pc True.intro,
      ⟨rfl,ctrl,root,root,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,fun _ _ => rfl⟩,rfl,rfl⟩
  · exact ⟨_,symRun_sound endSix code s pc True.intro,
      ⟨rfl,ctrl,root,root,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,fun _ _ => rfl⟩,rfl,rfl⟩

def Height.cost (h : Height) : Nat := 19 + rowsCost h.rows 1 + 6

/-- Only the control words, the packet position and the node frames are
written. In particular all previously cleared menu flags survive. -/
def OutsideTree (a : Word) : Prop :=
  a ≠ 0x2008 ∧ (a.toNat < 0x100000 ∨ 0x100018 ≤ a.toNat) ∧
    (a.toNat < 0x101000 ∨ 0x103000 ≤ a.toNat)

theorem setup_tree_installed (pc : s.pc = h.entry) :
    ∃ t, Steps image s h.cost h.cost t ∧ Seeking h t ∧ Installed h t ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getMem 0x100000 = s.getReg .x1 ∧ t.getMem 0x100008 = s.getReg .x11 ∧
      t.getMem 0x2008 = s.getReg .x11 ∧
      ∀ a, OutsideTree a → t.getMem a = s.getMem a := by
  obtain ⟨start,tail⟩ := splitCode (image_at h)
  obtain ⟨bodyCode,finish⟩ := splitCode tail
  have r := symRun_reloc beginTree (by decide) start s pc True.intro
  let v := beginTree.res.st.toState s (beginTree.res.pc.eval s + (h.entry - 0x1000#64))
  have vpc : v.pc = h.entry + offset setup.length := by cases h <;> rfl
  obtain ⟨w,q,e,g,rows⟩ := rows_run bodyCode (valid_rows h) vpc ⟨rfl,rfl⟩ (by decide)
  obtain ⟨t,u,k,f,regs,mem⟩ := finish_run finish e g.ctrl g.root
  have keep : Fixed v t := g.trans f
  refine ⟨t,(r.trans q).trans u,k,⟨v,w,rows,rfl,rfl,rfl,rfl,regs,mem⟩,keep.base,?_,?_,?_,?_⟩
  · exact (keep.mem _ (by decide)).trans rfl
  · exact (keep.mem _ (by decide)).trans rfl
  · exact (keep.mem _ (by decide)).trans rfl
  · intro a ha
    refine (keep.mem a ha.2.2).trans ?_
    apply memEval_frame
    simp only [beginTree.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval]
    · exact ha.1
    all_goals rintro rfl; exact absurd ha.2.1 (by decide)

theorem setup_tree (pc : s.pc = h.entry) :
    ∃ t, Steps image s h.cost h.cost t ∧ Seeking h t ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getMem 0x100000 = s.getReg .x1 ∧ t.getMem 0x100008 = s.getReg .x11 ∧
      t.getMem 0x2008 = s.getReg .x11 ∧
      ∀ a, OutsideTree a → t.getMem a = s.getMem a := by
  obtain ⟨t,run,seek,_,more⟩ := setup_tree_installed pc
  exact ⟨t,run,seek,more⟩

#print axioms setup_tree
end Alias29.U2752.Signer.Scan.Stores.Owner
