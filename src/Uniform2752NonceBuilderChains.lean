import Uniform2752NonceBuilderRounds

/-! Preserve all earlier endpoints and compare the remaining chain suffix.
See ReaderBuilderChains2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.BuilderReplay
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan.Attached (Layer)
open LowerLeaf (chains rounds slot mark_nat slot_lt buf_range earlierMark Chain Via AtChain
  unaffected awayPacket awayEnd)
open LeafMark (endpointAddr)
open Alias29.Images.FieldTree (Node startOf coefsOf)
open Alias29.Images.Tree (htN)
open Alias29.U2754.Images (RawTable)
open Uniform2752.Reader.PlaceLayers (chainsLs treesL htN_le)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (Listed mixed Scheduled)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {h H x : Hash} {r : RawTable} {s t u : MachineState} {l : Layer}
    {n f d j coeff : ℕ} {tree flag : Word} {es : List Node} {X : Node} {co : List ℕ}

structure InputsAt (tree : Word) (f n coeff d : ℕ) (es : List Node) (s : MachineState) : Prop where
  len : es.length = d
  early : Earlier s d (TopChain.table es)
  cs : LeafPoly.Coefficients s n coeff
  leaf : s.getReg .x4 = BitVec.ofNat 64 f
  ix : s.getReg .x27 = BitVec.ofNat 64 (f%12)
  idx : s.getMem 0x2008 = tree

theorem readBefore (a : EndRead s j X) (hj : j < d) (small : j < 22)
    (mem : ∀ p, unaffected l flag (slot l d 0) p → awayEnd d p → t.getMem p = s.getMem p) :
    EndRead t j X := by
  have eq (c : Word) (hc : c ∈ ([0,8,16] : List Word)) :
      t.getMem (endpointAddr j + c) = s.getMem (endpointAddr j + c) := by
    obtain ⟨addr,bound⟩ := LowerLeaf.ep_small small hc
    have := buf_range l
    apply mem
    · exact ⟨by unfold awayPacket; omega,fun _ => Or.inl (by omega)⟩
    · unfold awayEnd
      omega
  have e := eq 0 (by decide)
  rw [BitVec.add_zero] at e
  exact ⟨e.trans a.low,(eq 8 (by decide)).trans a.middle,(eq 16 (by decide)).trans a.high⟩

theorem InputsAt.step (a : InputsAt tree f n coeff d es s) (hn : n ≤ 25)
    (hd : d < chains l) (c : Chain l h flag n d s t) (out : EndRead t d X) :
    InputsAt tree f n coeff (d+1) (es ++ [X]) t := by
  have mc := LowerLeaf.max_chains l
  have buf := buf_range l
  refine ⟨by simp [a.len],?_,?_,(c.regs _ (by decide)).trans a.leaf,
    (c.regs _ (by decide)).trans a.ix,?_⟩
  · intro j hj
    by_cases eq : j = d
    · subst j
      have last := TopChain.appendAt es X
      rw [a.len] at last
      rw [last]
      exact out
    · rw [TopChain.appendBelow es X (show j < es.length by rw [a.len]; omega)]
      exact readBefore (a.early j (by omega)) (d := d) (by omega) (by omega) (c.frame' hd)
  · intro i hi
    have ci := LeafPoly.coeff_nat (i := i) (by omega)
    have g (o : Word) (ho : o.toNat ≤ 16) :
        t.getMem (LeafPoly.coeff i + o) = s.getMem (LeafPoly.coeff i + o) := by
      have ad : (LeafPoly.coeff i + o).toNat = 0x5000 + 24*i + o.toNat := by
        rw [BitVec.toNat_add,ci,Nat.mod_eq_of_lt (by omega)]
      exact c.frame' hd _ ⟨by unfold awayPacket; omega,fun _ => Or.inl (by omega)⟩
        (by unfold awayEnd; omega)
    have zero := g 0 (by decide)
    rw [BitVec.add_zero] at zero
    unfold LeafPoly.words
    rw [zero,g 8 (by decide),g 16 (by decide)]
    exact a.cs i hi
  · have i08 : (0x2008 : Word).toNat = 8200 := rfl
    exact (c.frame' hd 0x2008 ⟨Or.inr (Or.inr i08),fun _ => Or.inl (by rw [i08]; omega)⟩
      (by unfold awayEnd; rw [i08]; omega)).trans a.idx

def block (l : Layer) (tree : Word) (f : ℕ) (co : List ℕ) (d : ℕ) (es : List Node) :=
  chainsLs (LowerLeaf.layer l) tree.toNat f co (chains l-d) d es

theorem blockStep (a : Listed x (block l tree f co d es)) (hd : d < chains l) :
    let X := startOf co f d
    let m := marks x l tree f d es 0 X
    let tail := block l tree f co (d+1) (es ++ [m.getLastD 0])
    Listed x (run l tree f d es 0 X) ∧ Listed x tail ∧
      evalWithAnswerFn x (block l tree f co d es) = m :: evalWithAnswerFn x tail := by
  intro X m tail
  have count : chains l-d = chains l-(d+1)+1 := by omega
  unfold block at a
  rw [count,chainsLs,builderWidth,Nat.add_sub_cancel] at a
  refine ⟨a.parts.1,a.parts.2.parts.1,?_⟩
  unfold block
  rw [count,chainsLs,builderWidth,Nat.add_sub_cancel,
    evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  all_goals rfl

theorem via (sched : Scheduled r H h) (ht : tree.toNat < treesL (LowerLeaf.layer l))
    (hf : f < htN (LowerLeaf.layer l)) (hn : n ≤ 25) (same : coefsOf n coeff = co)
    (path : Via l h flag n d s t) (atD : AtChain l s flag n d)
    (p : InputsAt tree f n coeff d es s) (listed : Listed (mixed r H) (block l tree f co d es)) :
    ∀ j, d ≤ j → j < chains l →
      let m := (evalWithAnswerFn (mixed r H) (block l tree f co d es)).getD (j-d) []
      EndRead t j (m.getLastD 0) ∧
        (flag = 0 → ∀ k, k ≤ rounds l → MarkRead l t (slot l j k) (m.getD k 0)) := by
  induction path generalizing es with
  | endAt => intro j lo hi; omega
  | @next d s u t hd c rest ih =>
    obtain ⟨first,tail,eq⟩ := blockStep listed hd
    obtain ⟨v,pack,q,live⟩ := chainStart (f := f) c hd p.cs same p.ix atD.digit
    have small := hf.trans_le (htN_le _)
    have start := PacketAt.ready pack hd (f := f) (by omega) p.leaf atD.digit p.idx p.early
    obtain ⟨out,cells⟩ := body sched ht hf hd q start live first
    have next := ih c.next (p.step hn hd c out) tail
    intro j lo hi
    dsimp only
    rw [eq]
    by_cases here : j = d
    · subst j
      rw [Nat.sub_self,List.getD_cons_zero]
      refine ⟨readBefore out (d := d+1) (by omega) (hd.trans_le (LowerLeaf.max_chains l))
        rest.frame,?_⟩
      intro zero k hk
      subst flag
      apply (cells rfl k hk).move
      intro off bound
      have before : slot l d k < slot l (d+1) 0 := by
        cases l <;> simp only [slot,rounds,LowerLeaf.width] at hk ⊢ <;> omega
      apply rest.frame _ (earlierMark l (slot_lt hd hk) before off bound)
      rw [mark_nat l (slot_lt hd hk) off bound]
      have := buf_range l
      unfold awayEnd
      omega
    · rw [show j-d = j-(d+1)+1 by omega,List.getD_cons_succ]
      exact next j (by omega) hi

#print axioms readBefore
#print axioms InputsAt.step
#print axioms blockStep
#print axioms via
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.BuilderReplay
