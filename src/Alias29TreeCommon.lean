import Alias29TreeStatic
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 100000

inductive Mode where
  | key
  | sign
def Mode.image : Mode → Image | .key => Keygen.image | .sign => Sign.image
def Mode.base : Mode → Word | .key => Keygen.PC_CODE_ht_tree | .sign => Sign.PC_CODE_ht_tree
def Mode.sp : Mode → Nat | .key => 16776448 | .sign => 16736256
def Mode.ret : Mode → Word | .key => 4128 | .sign => 4136
def Mode.metaPtr : Mode → Nat | .key => 16776448 | .sign => 16776176
def Mode.profilePtr : Mode → Nat | .key => 16776576 | .sign => 16772976

theorem code (m : Mode) : CodeAt m.image m.base (unpack 32 87 Sections.CODE_ht_tree) := by
  cases m
  · exact Sections.keygen_CODE_ht_tree_at
  · exact Sections.sign_CODE_ht_tree_at

structure Entry (m : Mode) (sk : SecretKey) (s : MachineState) : Prop where
  pc : s.pc = m.base
  args : Static s sk m.metaPtr m.profilePtr
  sp : s.getReg .x2 = BitVec.ofNat 64 m.sp
  ret : s.getReg .x1 = m.ret
  layer : s.getReg .x10 = 3
  index : s.getReg .x11 = 0
  heap : s.getReg .x12 = 327680
  left : s.getReg .x13 = -1
  right : s.getReg .x14 = -1
  mptr : s.getReg .x15 = BitVec.ofNat 64 m.metaPtr
  pptr : s.getReg .x16 = BitVec.ofNat 64 m.profilePtr

variable {sk : SecretKey} {msg : Message} {t : MachineState}
theorem keyCall (tc : Pk.Invocation (initialState candidate .keygen sk) t) : Entry .key sk t :=
  ⟨tc.pc,(keyStatic sk).same tc.mem,tc.sp,tc.ret,tc.layer,tc.index,tc.heap,tc.left,tc.right,tc.metaPtr,tc.profile⟩

theorem signCall (tc : TreeCall (initialState candidate .sign (sk,msg)) t) : Entry .sign sk t := by
  have sp : (initialState candidate .sign (sk,msg)).getReg .x2 = 16736256#64 := by
    have db : dataBase (candidate.image .sign) = 16736256 := Sign.facts.2
    unfold initialState
    simp only [db]
    rfl
  exact ⟨tc.pc,(signStatic sk msg).same tc.mem,tc.sp.trans sp,tc.ret,tc.layer,tc.index,tc.heap,
    tc.left,tc.right,tc.metaPtr,tc.profile⟩

variable {A : Type} (d : Plan A) (ctx : A → MachineState → Prop)
def project (v : Option A) : Pk.Top := v.map (fun a => (d.left a,d.right a))
def projected := project d <$> d.root

def Outcome (m : Mode) (s u : MachineState) (v : Option A) (c : ExecCost) :=
  topBudget c ∧ u.pc = m.ret ∧ Pk.KgResult u (project d v) ∧
  (m = .sign → keep s u ∧ ∀ a, v = some a → ctx a u)

def Shared (sk : SecretKey) := ∀ m t, Entry m sk t →
  SimRun m.image t d.root topFuel (Outcome d ctx m t)
variable {d ctx}

theorem key (h : Shared d ctx sk) : Pk.Required (projected d) sk := by
  intro t it
  refine (SimRun.map (project d) (h .key t (keyCall it))).conseq le_rfl ?_
  rintro u v c ⟨a,⟨b,pc,res,_⟩,rfl⟩ _
  exact ⟨b,pc,res⟩

theorem links (h : Shared d ctx sk) (P : A → BitVec 256 → Loop.Guard)
    (attempts : ∀ v a, Loop.Implements (d.step v a) (stream (initialState candidate .sign (sk,msg)) a) (P v a))
    (guard : ∀ v u, Pass (initialState candidate .sign (sk,msg)) u (d.left v) (d.right v) →
      ctx v u → ∀ t, Loaded (st10 u) t (d.left v) (d.right v) → ∀ a, P v a (done t a)) :
    Links d (initialState candidate .sign (sk,msg)) ctx P := by
  refine ⟨?_,attempts,guard⟩
  intro t tc
  refine (h .sign t (signCall tc)).conseq le_rfl ?_
  rintro u v c ⟨b,pc,res,f⟩ _
  refine ⟨b,pc,?_⟩
  cases v with
  | none => exact res
  | some x =>
    change u.getReg .x10 = 1#64 ∧ Pk.NodeAt u _ (d.left x) ∧ Pk.NodeAt u _ (d.right x) at res
    obtain ⟨eq,l,r⟩ := res
    obtain ⟨fr,g⟩ := f rfl
    exact ⟨⟨fun a ha => (fr a ha).trans (congrFun tc.mem a),
      ⟨l.1,l.2.1,r.1,r.2.1⟩,by rw [eq];decide⟩,g x rfl⟩

#print axioms key
#print axioms links
end
end Alias29.Images.Tree
