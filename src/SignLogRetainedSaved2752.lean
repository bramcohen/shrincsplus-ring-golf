import SignLogRetainedExactEnds2752

/-! See SignLogRetainedExactEnds2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open LowerLeaf (chains rounds slot markAddr slot_lt mark_nat buf_range earlierMark
  AtMark Turn ViaMarks Body Chain Via SmallAcc)
open LeafMark (live endpointAddr)
open PairWrite (Node Ends)
variable {l : Layer} {d k j n : ℕ} {s t u v : MachineState} {h : Hash}
  {F : ℕ → Node → Node} {P : MachineState → Prop} {X Z : Node}
open LowerLeaf (PacketExit Fed pads turn_spec)
open Verifier.Reference.Selected (PlainRun Filled)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.U2752.Signer.Scan
variable {tree : Word} {f : ℕ} {q : ChainDigit.Address}
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
open Verifier
open LowerFold (firstIndex padded)
variable {i : Fin 9} {ys : PairWrite.Ends}
open LowerLeaf (AtChain ResultLeaf difference seedWords chosen digits)
open LowerLeaf.All (Buffer)
variable {m pos coeff : ℕ}
open LowerLeaf (leaf_entry)
variable {seed : BitVec 128} {g : ℕ}

theorem SavedRuns.move (marks : SavedRuns l d F s Z) (hd : d < chains l)
    (keep : Buffer l s t) : SavedRuns l d F t Z := by
  intro j hj
  obtain ⟨U,cell,run⟩ := marks j hj
  refine ⟨U,cell.move ?_,run⟩
  intro off ho
  apply keep
  all_goals
    rw [mark_nat l (slot_lt hd hj) off ho,show LowerLeaf.bufferBase l = LowerLeaf.buf l from rfl]
    omega

theorem MarkLaw.leaf (law : MarkLaw l h d P F) (hd : d < chains l)
    (ready : SetupAt l tree (12*g+pos) d ys P) (q : ResultLeaf l h s t seed tree g pos)
    (common : CommonEnds l h seed tree g pos ys) (hit : difference l s = 0) :
    SavedRuns l d F t (ys d) := by
  obtain ⟨u,v,st,mem,offset,first,path,out⟩ := q.traceAt
  have all := common s t q u v st mem first path
  rw [hit] at path first
  have coeffs : LeafPoly.Coefficients u (digits l g)
      (Alias29.Images.FieldTree.joinAns (LowerLeaf.replies h l seed tree g)) := by
    have same : LeafPoly.words u = LeafPoly.words s := by
      unfold LeafPoly.words MachineState.getMem
      rw [mem]
    unfold LeafPoly.Coefficients
    rw [same]
    exact q.enter.values
  have bound := q.bound
  have small : pos < 12 := by unfold LowerLeaf.size at bound; omega
  have hn : digits l g ≤ 25 := by unfold digits LowerLeaf.size; omega
  have leaf : u.getReg .x4 = HT3.word (12*g+pos) :=
    (leaf_entry q.enter.pc st .x4 (by decide)).trans q.enter.leaf
  have idx : u.getMem 0x2008 = tree := by
    have eq : u.getMem 0x2008 = s.getMem 0x2008 := by unfold MachineState.getMem; rw [mem]
    exact eq.trans q.enter.index
  have marks := law.via hd ready path (Nat.zero_le _) hn coeffs offset small first leaf idx all
  apply marks.move hd
  intro p lo _
  change LowerLeaf.buf l ≤ p.toNat at lo
  have := buf_range l
  have hf := LowerLeaf.small_f bound
  apply out.output.outside hf
  omega

theorem Builder.marks {qs : List Query} (b : Builder h l s t qs)
    (hf : f < LowerLeaf.count l) (selected : (s.getMem (chosen l)).toNat = f)
    (common : CommonEnds l h (seedWords s) (s.getReg .x11) (f/12) (f%12) ys)
    (hd : d < chains l) (law : MarkLaw l h d P F)
    (ready : SetupAt l (s.getReg .x11) f d ys P) : SavedRuns l d F t (ys d) := by
  obtain ⟨u,enter,built⟩ := b.cut
  obtain ⟨v,base,eq⟩ := built.origin
  obtain ⟨a,b,_,leaf,_,choice,_,keep⟩ := base.visit hf
  change a.getMem (chosen l) = u.getMem (chosen l) at choice
  rw [enter.mem (chosen l) (by cases l <;> decide) (by cases l <;> decide)] at choice
  have hit := LowerLeaf.All.selected leaf.enter (by rw [choice,selected,Nat.div_add_mod])
  change ResultLeaf l h a b (u.getMem 24 ++ u.getMem 16) (u.getReg .x11) (f/12) (f%12) at leaf
  rw [enter.mem 24 (by decide) (by decide),enter.mem 16 (by decide) (by decide),
    enter.kept .x11 (by decide)] at leaf
  have init : SetupAt l (s.getReg .x11) (12*(f/12)+f%12) d ys P := by
    rw [Nat.div_add_mod]
    exact ready
  have marks := (law.leaf hd init leaf common hit).move hd (keep hit)
  rw [eq]
  exact marks

#print axioms SavedRuns.move
#print axioms MarkLaw.leaf
#print axioms Builder.marks
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
