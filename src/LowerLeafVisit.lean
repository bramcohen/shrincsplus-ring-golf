import LowerLeafBridge

/-! At return, every one of the nine words of any chosen leaf still
agrees with its own final chain endpoints. Retain the actual leaf
execution, including the selected buffer, for subsequent reads. -/

namespace Alias29.U2752.LowerLeaf.All
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1100000

variable {l : Layer} {h : Hash} {s t u : MachineState} {tree : Word} {g : Nat}
open LeafMark (triples)
variable {i j : Nat} {seed : BitVec 128}

def Visit (l : Layer) (h : Hash) (seed : BitVec 128) (tree choice : Word)
    (g i : Nat) (s t : MachineState) : Prop :=
  ∃ a b, Segment h s a ∧ ResultLeaf l h a b seed tree g i ∧ Segment h b t ∧
    a.getMem (chosen l) = choice ∧
    (∀ j : Nat, j < 9 →
      t.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*j)) =
        b.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*j))) ∧ (difference l a = 0 → Buffer l b t)

private theorem segment (q : Batch l h seed tree g i s t) : Segment h s t := by
  induction q with
  | last _ r => exact ⟨_,_,_,r.run⟩
  | next _ r _ ih => exact Segment.trans ⟨_,_,_,r.run⟩ ih

private theorem batch_visit (q : Batch l h seed tree g j s t)
    (lo : j ≤ i) (hi : i < size l g) :
    Visit l h seed tree (s.getMem (chosen l)) g i s t := by
  induction q with
  | @last j s t last r =>
    obtain rfl : j = i := by omega
    exact ⟨s,t,.refl _ _,r,.refl _ _,rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | @next j s u t more r rest ih =>
    by_cases here : j = i
    · subst j
      have hf : 12*g+i < 992 := by cases l <;> simp only [size,count] at hi <;> omega
      have bounds := buf_range l
      refine ⟨s,u,.refl _ _,r,segment rest,rfl,?_,?_⟩
      · intro z hz
        have addr := triple_addr hf hz
        apply rest.frame
        · unfold awayPacket
          omega
        · unfold awayEnd
          omega
        · omega
        · intro _ _
          omega
      · intro hit p low high
        have range := number (l := l) (g := g) (by
          cases l <;> simp only [size,count,groups] at hi ⊢ <;> omega)
        change buf l ≤ p.toNat at low
        apply rest.frame
        · unfold awayPacket
          omega
        · unfold awayEnd
          omega
        · omega
        · rw [r.choice,r.selected hit]
          omega
    · obtain ⟨a,b,first,x,last,same,words,marks⟩ := ih (by omega)
      exact ⟨a,b,Segment.trans ⟨_,_,_,r.run⟩ first,x,last,same.trans r.choice,words,marks⟩

theorem Cut.visit (q : Cut l h tree s t g) (hi : i < size l g) :
    Visit l h (s.getMem 24 ++ s.getMem 16) tree (s.getMem (chosen l)) g i s t := by
  obtain ⟨v,w,_,group,before,_,after,kept,stored⟩ := q
  obtain ⟨u,run,prep,batch⟩ := group.trace
  rw [kept 24 (.inl (by decide)),kept 16 (.inl (by decide))] at batch
  obtain ⟨a,b,first,r,last,same,values,marks⟩ := batch_visit batch (Nat.zero_le _) hi
  have saved := prep.frame (chosen l) (by
    unfold OutsideGroup LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
    cases l <;> decide)
  have sel := same.trans saved
  refine ⟨a,b,(before.trans ⟨_,_,_,run⟩).trans first,r,last.trans after,
    sel.trans (kept.chosen l),?_,?_⟩
  · intro j hj
    exact (stored.word hi hj).trans (values j hj)
  · intro hit p lo high
    have low : (chosen l).toNat < 0x2000 := by cases l <;> decide
    have choice := group.frame (chosen l) (.inl low) (.inl (by omega)) (.inl (by cases l <;> decide))
    have selected := r.selected hit
    rw [sel] at selected
    exact (stored.marks (by rw [choice,selected]; omega) _ lo high).trans (marks hit _ lo high)

theorem Built.visit (q : Built l h s t) {f : Nat} (hf : f < count l) :
    Visit l h (s.getMem 24 ++ s.getMem 16) (s.getReg .x11) (s.getMem (chosen l))
      (f/12) (f%12) s t := by
  have hg : f/12 < groups l := by cases l <;> simp only [count,groups] at hf ⊢ <;> omega
  exact (q.cuts _ hg).visit (by unfold size; omega)

structure Available (l : Layer) (s t : MachineState) : Prop where
  triple : ∀ f, f < count l → ∀ j, j < 9 →
    t.getMem (triples f + BitVec.ofNat 64 (8*j)) = s.getMem (triples f + BitVec.ofNat 64 (8*j))
  marks : Buffer l s t

theorem available (init : LowerFrames.Ready l s t) : Available l s t := by
  have keep (p : Word) (hp : (0x80000 ≤ p.toNat ∧ p.toNat < 0x92000) ∨ 0x800000 ≤ p.toNat) :
      t.getMem p = s.getMem p := by
    apply init.mem
    · rintro rfl
      exact absurd hp (by decide)
    · rintro rfl
      exact absurd hp (by decide)
    · rw [LowerFrames.length_eq]
      have := LowerFrames.count_le l
      unfold LowerFrames.base
      omega
  constructor
  · intro f hf j hj
    have max : count l ≤ 992 := by cases l <;> decide
    apply keep
    rw [triple_addr (by omega) hj]
    omega
  · intro p lo _
    have bound : 0x800000 ≤ bufferBase l := by cases l <;> decide
    exact keep p (.inr (bound.trans lo))

theorem selected (q : AtLeaf h l s seed tree g i)
    (hit : (s.getMem (chosen l)).toNat = 12*g+i) : difference l s = 0 := by
  rw [difference,sub_eq_zero,q.leaf,← hit,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Alias29.U2752.LowerLeaf.All

/-! Project a single leaf's actual chain and export through the
initialization of the lower tree frames. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerLeaf (chosen difference digits ResultLeaf Via Dispatched AtChain)
open LowerLeaf.All (Available Segment Buffer)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1100000

variable {l : Layer} {s u t : MachineState} {h : Hash} {f : Nat}

/-- The pre-export state supplies each of the nine retained words.
If this is the selected leaf, its entire mark buffer also survives. -/
def Readback (l : Layer) (h : Hash) (s u t : MachineState) (f : Nat) : Prop :=
  ∃ a p q x y, LowerFrames.Leaf l (resultPC l) s a ∧ Segment h a p ∧
    ResultLeaf l h p q (s.getMem 24 ++ s.getMem 16) (s.getReg .x11) (f/12) (f%12) ∧
    Segment h q u ∧ Steps image p 5 5 x ∧
    AtChain l x (difference l p) (digits l (f/12)) 0 ∧
    Via l h (difference l p) (digits l (f/12)) 0 x y ∧ Dispatched l y q (f/12) (f%12) ∧
    (∀ j : Nat, j < 9 → t.getMem (LeafMark.triples f + BitVec.ofNat 64 (8*j)) =
      y.getMem (LowerLeaf.source l j)) ∧
    ((s.getMem (chosen l)).toNat = f → difference l p = 0 ∧ Buffer l q t)

theorem Loaded.read (out : Loaded l h s u) (kept : Available l u t)
    (hf : f < LowerLeaf.count l) : Readback l h s u t f := by
  obtain ⟨a,_,_,enter,_,_,built⟩ := out
  have visit := built.visit hf
  rw [enter.mem 24 (by decide) (by decide),enter.mem 16 (by decide) (by decide),
    enter.kept _ (by decide),enter.mem (chosen l) (by cases l <;> decide)
      (by cases l <;> decide)] at visit
  obtain ⟨p,q,before,result,after,choice,values,marks⟩ := visit
  obtain ⟨x,y,setup,_,chain,path,exported⟩ := result.trace
  have eq : 12*(f/12) + f%12 = f := by omega
  refine ⟨a,p,q,x,y,enter,before,result,after,setup,chain,path,exported,?_,?_⟩
  · intro j hj
    have word := values j hj
    have output := exported.output.words j hj
    rw [eq] at word output
    exact (kept.triple _ hf _ hj).trans (word.trans output)
  · intro sel
    have hit := LowerLeaf.All.selected result.enter (by rw [choice,sel,eq])
    exact ⟨hit,fun a lo hi => (kept.marks a lo hi).trans (marks hit a lo hi)⟩

theorem Initial.read (init : Initial l s u t) (out : Loaded l h s u)
    (hf : f < LowerLeaf.count l) : Readback l h s u t f :=
  out.read (LowerLeaf.All.available init.ready) hf

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
