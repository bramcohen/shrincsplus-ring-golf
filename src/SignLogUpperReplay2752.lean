import SignLogUpperBandMixed2752
import SignLogA5Triples2752
import SignLogHeapEndUnique2752

/-! See SignLogUpperReplay2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open SignerLog
open SignerLog.Scan.TargetStages (stop permitted rowHash)
open SignerLog.Scan.TargetStages.Issue (complete_unique)
open SignerLog.Scan.TargetStages.Retry
open LowerLeaf (base seedWords)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.Asked (projected)
open Signer.Scan.Attached (resultPC)
variable {p : Place} {g : Hash} {v y z : MachineState}

theorem cross_sources (pc : s.pc = base l) (sp : s.getReg .x2 = 0x18d0)
    (agree : ∀ q, permitted (.leaf p) q → h q = g q)
    (left : Leaf.Built l h s y) (right : Leaf.Built l g v z)
    (seed : seedWords s = seedWords v) (tree : s.getReg .x11 = v.getReg .x11)
    {f k : ℕ} (hf : f < leaves l) (hk : k < 9) :
    y.getMem (source f k) = z.getMem (source f k) := by
  let r := s.setReg .x1 0x136c
  have rpc : r.pc = base l := pc
  have rsp : r.getReg .x2 = 0x18d0 := sp
  obtain ⟨x,qs,_,_,a,b,_,len,_,_,_,c⟩ := Leaf.build_prefix h rpc rsp
  obtain ⟨x',_,_,_,d,e,_,_,_,_,_,j⟩ := Leaf.build_prefix g rpc rsp
  have ok := (LowerLeaf.installedQueries (.leaf p) rpc rpc rsp rsp rfl rfl b b len len).2
  have end₁ : SignerLog.Scan.TargetStages.stop l x := .inr (.inr (c.pc.trans (by rfl)))
  have end₂ : SignerLog.Scan.TargetStages.stop l x' := .inr (.inr (j.pc.trans (by rfl)))
  have eq := (complete_unique a b (.inl end₁) d e (.inl end₂)
    (fun q mem _ => agree q (ok q mem))).1
  subst x'
  exact (A5.agreement left c rfl rfl hf hk).trans (A5.agreement j right seed tree hf hk)

theorem raw_agree {D : Finset Query} {i : Fin 4} (pos : 0 < i.val)
    (u : D → Ans) (v : LogRows.R D i.val p → Ans) (q : Query) (ok : permitted (.leaf p) q) :
    rowHash p l (Alias29.Contest.extend D ∅ u) q =
      rowHash p l (InstalledRows.raw (i := i) (p := p) u v) q := by
  have off : LogRows.outside D i p q := by
    intro j e
    subst q
    have eq := congrArg Uniform2752.Reuse.Mask.Addr.rank (ok.2 _ j.property.2.1)
    rw [LogRows.addr_rank _ _ j.property.1] at eq
    exact (Nat.ne_of_gt pos) eq
  unfold rowHash projected
  rw [show InstalledRows.raw (i := i) (p := p) u v q = _ from LogRows.extend_out u v off]

theorem fixed_inputs (l : Layer) (p : Place) (h : Hash) (d : MachineState)
    (x : Word) (digits : x.toNat = upperDigits p (layerNumber l).castSucc) :
    ∃ I, Loaded l I p ∧
      ∀ (g : Hash), (∀ q, permitted (.leaf p) q → h q = g q) →
      ∀ o v z : MachineState, seedWords o = seedWords d → o.getReg .x11 = x →
      LowerFrames.Leaf l (resultPC l) o v → Leaf.Built l g v z → Source l I z := by
  let r := ((d.setPC (base l)).setReg .x2 0x18d0).setReg .x11 x
  have pc : r.pc = base l := rfl
  have sp : r.getReg .x2 = 0x18d0 := rfl
  obtain ⟨y,_,_,_,_,_,_,built⟩ := Leaf.build h pc sp
  refine ⟨⟨(inputsOf l y).triple,x⟩,⟨digits,?_⟩,?_⟩
  · intro f hf k hk
    have small : k < 9 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      omega
    change ((inputsOf l y).triple f k).toNat < 2
    rw [← (source_of l y).2 f hf k small]
    exact A5.flags built hf hk
  · intro g agree o v z seed tree lead out
    have same : seedWords r = seedWords v := by
      change seedWords d = seedWords v
      rw [← seed]
      unfold seedWords
      rw [lead.mem 24 (by decide) (by decide),lead.mem 16 (by decide) (by decide)]
    have index : r.getReg .x11 = v.getReg .x11 :=
      ((lead.kept .x11 (by decide)).trans tree).symm
    refine ⟨(out.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans
      (lead.index.trans tree),fun f hf k hk => ?_⟩
    exact (cross_sources pc sp agree built out same index hf hk).symm.trans
      ((source_of l y).2 f hf k hk)

#print axioms cross_sources
#print axioms raw_agree
#print axioms fixed_inputs
end Alias29.U2752.LogHeap.Logical.Upper
