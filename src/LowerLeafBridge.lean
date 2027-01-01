import LowerLeafGroup
import LowerLeafRanges
import SignRouteTree
import LowerLeafExactRing

/-! All lower signer groups up to the JALR back to the tree.
Keep execution cuts at every group, including its seed, tree index,
output words and selected buffer in the final state. -/

namespace Alias29.U2752.LowerLeaf.All
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1100000

variable {l : Layer} {h : Hash} {s t u : MachineState} {tree : Word} {g : Nat}
open LeafMark.Fold (total)

def Cut (l : Layer) (h : Hash) (tree : Word) (s t : MachineState) (g : Nat) : Prop :=
  ∃ a b, Ready l a g tree ∧ Group l h a b g tree ∧
    Segment h s a ∧ Segment h a b ∧ Segment h b t ∧ Fixed s a ∧ Stored l g b t

theorem Cut.prepend (q : Cut l h tree t u g) (first : Segment h s t)
    (kept : Fixed s t) : Cut l h tree s u g := by
  obtain ⟨a,b,ready,out,r,v,w,f,x⟩ := q
  exact ⟨a,b,ready,out,first.trans r,v,w,kept.trans f,x⟩

theorem other_buffer (out : GroupFrame l s t g tree) (hg : g < groups l)
    (m : Layer) (ne : m ≠ l) : Buffer m s t := by
  intro x lo hi
  have sizeBound := number hg
  have baseBound : 0x800000 ≤ bufferBase m := by cases m <;> decide
  have disjoint : bufferBase m + 24*1134 ≤ bufferBase l ∨
      bufferBase l + 24*1134 ≤ bufferBase m := by
    cases l <;> cases m <;> first | exact (ne rfl).elim | decide
  apply out.frame <;> omega

structure Suffix (l : Layer) (h : Hash) (tree : Word) (g : Nat) (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  prior : Prior l g s t
  other : ∀ m, m ≠ l → Buffer m s t
  cuts : ∀ i, g ≤ i → i < groups l → Cut l h tree s t i

theorem suffix (h : Hash) (sp : s.getReg .x2 = 0x18d0)
    (ready : Ready l s g tree) (hg : g < groups l) (n : Nat) (stop : g+n = groups l) :
    ∃ t k c, Exact h s t k c (total (groupBlocks l) g n) ∧
      c ≤ total (groupBound l) g n ∧ Suffix l h tree g s t := by
  induction n generalizing s g with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,k,c,run,cost,out⟩ := group_run_all h ready hg sp
    have first : Segment h s u := ⟨_,_,_,run⟩
    have head := Prior.group out.toGroupFrame hg
    have tail : ∃ t k c, Exact h u t k c (total (groupBlocks l) (g+1) n) ∧
        c ≤ total (groupBound l) (g+1) n ∧ Suffix l h tree (g+1) u t := by
      by_cases more : g+1 < groups l
      · exact ih (out.stack.trans sp) (out.next more) more (by omega)
      · have hn : n = 0 := by omega
        subst n
        refine ⟨u,0,0,.steps (Steps.refl _),Nat.le_refl _,?_,rfl,rfl,?_,fun _ _ _ _ _ => rfl,?_⟩
        · rw [out.exit (by omega),out.link]
        · exact ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
        · intro i lo hi
          omega
    obtain ⟨t,j,d,rest,price,q⟩ := tail
    rw [total,total]
    refine ⟨t,_,_,run.trans rest,Nat.add_le_add cost price,?_,q.link.trans out.link,
      q.stack.trans out.stack,head.trans q.prior,?_,?_⟩
    · rw [q.pc,out.link]
    · intro m ne x lo hi
      exact (q.other m ne x lo hi).trans (other_buffer out.toGroupFrame hg m ne x lo hi)
    · intro i lo hi
      by_cases here : i = g
      · subst i
        exact ⟨s,u,ready,out,.refl _ _,first,⟨_,_,_,rest⟩,fun _ _ => rfl,q.prior.stored⟩
      · exact (q.cuts i (by omega) hi).prepend first head.fixed

def blocks (l : Layer) := total (groupBlocks l) 0 (groups l)
def cycleBound (l : Layer) := 7 + total (groupBound l) 0 (groups l)

structure Built (l : Layer) (h : Hash) (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  fixed : Fixed s t
  other : ∀ m, m ≠ l → Buffer m s t
  cuts : ∀ g, g < groups l → Cut l h (s.getReg .x11) s t g

theorem build (h : Hash) (pc : s.pc = base l) (sp : s.getReg .x2 = 0x18d0) :
    ∃ t k c, Exact h s t k c (blocks l) ∧ c ≤ cycleBound l ∧ Built l h s t := by
  obtain ⟨a,go,ready,regs,mem⟩ := start pc
  have same := regs .x2 (by decide)
  have link := regs .x1 (by decide)
  have keep : Fixed s a := by
    intro p hp
    apply mem
    rintro rfl
    exact absurd hp (by unfold Protected; decide)
  obtain ⟨t,k,c,rest,price,q⟩ := suffix h (same.trans sp) ready
    (by cases l <;> decide) (groups l) (Nat.zero_add _)
  refine ⟨t,_,_,((Exact.steps go).trans rest).price_eq rfl rfl (Nat.zero_add _),
    Nat.add_le_add (Nat.le_refl _) price,?_,q.link.trans link,q.stack.trans same,
    keep.trans q.prior.fixed,?_,?_⟩
  · rw [q.pc,link]
  · intro m ne x lo hi
    refine (q.other m ne x lo hi).trans (mem x ?_)
    rintro rfl
    cases m <;> exact absurd lo (by decide)
  · exact fun g hg => (q.cuts _ (Nat.zero_le _) hg).prepend ⟨_,_,_,.steps go⟩ keep

theorem prices (l : Layer) :
    (blocks l,cycleBound l) = match l with
    | .ht0 => (570411,124854726)
    | .ht1 => (917683,211107625)
    | .ht2 => (570411,124854769) := by
  cases l <;> decide +kernel

#print axioms other_buffer
#print axioms build
#print axioms prices
end Alias29.U2752.LowerLeaf.All

/-! Connect the actual lower leaf builders to the lower tree prologue.
The seven entry instructions, every group and the final return are
all included in the exact trace carried by Loaded. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerLeaf.All (Built)
open LowerLeaf (Exact)
open Signer.Scan.RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1100000

variable {h : Hash} {s t u : MachineState}

namespace Signer.Scan.Attached.Route.LowerCall
open Uniform2752.Digest (Place)
variable {l : Layer} {A : Word → Prop} {old decoded : MachineState} {p : Place}
  {n b seekPrice : Nat} {I : MachineState → Nat → Prop}

def Loaded (l : Layer) (h : Hash) (s t : MachineState) : Prop :=
  ∃ a k c, LowerFrames.Leaf l (resultPC l) s a ∧ Exact h a t k c (LowerLeaf.All.blocks l) ∧
    c ≤ LowerLeaf.All.cycleBound l ∧ Built l h a t

theorem leaves_exact {a : MachineState} (h : Hash) (sp : s.getReg .x2 = 0x18d0)
    (enter : LowerFrames.Leaf l (resultPC l) s a) :
    ∃ t k c, Exact h a t k c (LowerLeaf.All.blocks l) ∧ c ≤ LowerLeaf.All.cycleBound l ∧
      LeafReturn l a t ∧ Loaded l h s t := by
  have pc : a.pc = LowerLeaf.base l := enter.pc.trans (by cases l <;> rfl)
  obtain ⟨t,k,c,path,price,out⟩ :=
    LowerLeaf.All.build h pc ((enter.kept _ (by decide)).trans sp)
  refine ⟨t,k,c,path,price,?_,a,k,c,enter,path,price,out⟩
  refine ⟨?_,out.stack,out.fixed _ (by unfold LowerLeaf.All.Protected; decide),
    out.fixed _ (by unfold LowerLeaf.All.Protected; decide),out.fixed _ (.inl (by decide)),?_⟩
  · rw [out.pc,enter.ret]
    cases l <;> decide
  · intro x hx
    apply out.fixed
    unfold Safe at hx
    unfold LowerLeaf.All.Protected
    omega

theorem leaves (h : Hash) (l : Layer) (sp : s.getReg .x2 = 0x18d0) :
    Leaves h l s (Loaded l h s) (LowerLeaf.All.blocks l) := by
  intro a enter
  obtain ⟨t,k,c,path,_,out,loaded⟩ := leaves_exact h sp enter
  exact ⟨t,_,path.ring,le_rfl,out,loaded⟩

theorem run_with_leaves (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (tab : allCounts (Bitmap.mem s))
    (start : Begin l s (Loaded l h s) I seekPrice) (search : Search h p l I) :
    ∃ t k, Run h s t k ∧ k ≤ LowerLeaf.All.blocks l + seekPrice + (LowerFrames.offers l).toNat ∧
      Report A p l s t ∧ Preserved s t :=
  run req ok tab (leaves h l req.base) start search

#print axioms leaves_exact
#print axioms leaves
#print axioms run_with_leaves
end Signer.Scan.Attached.Route.LowerCall
end Alias29.U2752
