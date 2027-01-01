import ReaderInstalledKey2752
import ReaderInstalledQuarter2752

/-! The upper gate fixes all three public-key reads. ReaderInstalledProducer2752 §12. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open _root_.Alias29.U2752.Coupled (dest_same)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classify_merge classify_repeat)
open Uniform2752.Reader.PlaceLayers (cls clsK)
attribute [local irreducible] classifyQuery
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query}

theorem upperRead (a : Attached d S h sk G) (keep : Keeps G D H)
    (q : Query) (mem : q ∈ D) (hq : q ∈ (d.upper h).cells)
    (ps : (d.upper h).Presc q) : H q = h q := by
  have pc : Place (d.four S h) G.Δ G.bg G.sk G.T := by
    rw [← a.families]
    exact G.place
  have gd : GateDisj (d.four S h) G.Δ := by
    rw [← a.families]
    exact gate_disj4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.Δ G.rs G.us
  have dec : ((d.four S h) 3).decode q =
      some (⟨q,hq⟩ : {q // q ∈ (d.upper h).cells}) := by
    change (@dite _ (q ∈ (d.upper h).cells) (Classical.propDecidable _) (fun e => some ⟨q,e⟩)
      (fun _ => none)) = some (⟨q,hq⟩ : {q // q ∈ (d.upper h).cells})
    rw [dif_pos hq]
  have gate := gateAt_of_decode (d.four S h) (d.disjoint S h) (k := 3) dec
  have off : q ∉ N0 G.Δ (N1 G.fams) := by
    rw [a.families]
    apply not_mem_N0
    · rintro ⟨c,e,_⟩
      rw [(gd q _ gate).1] at e
      cases e
    · rintro ⟨s,e,bad⟩
      rw [gate] at e
      cases e
      exact bad ps
  exact (keep q mem (fun m => off (Finset.mem_filter.mp m).1)).trans (pc.2.1 q _ gate ps)

theorem rootRead (a : Attached d S h sk G) (keep : Keeps G D H) (hb : Bank.book ⊆ D)
    (p : Node × Node) (held : ∀ q ∈ rootCells h p, d.keep q ∧ d.fixed q) :
    ∀ q ∈ rootCells h p, H q = h q := by
  intro q mem
  have kind : Physical.treeKind (classifyQuery q) ∧ cls q = none := by
    simp only [rootCells,Finset.mem_insert,Finset.mem_singleton] at mem
    unfold cls
    rcases mem with rfl | rfl | rfl
    · rw [classify_merge]; exact ⟨trivial,rfl⟩
    · rw [(classify_repeat _).1]; exact ⟨trivial,rfl⟩
    · rw [(classify_repeat _).2]; exact ⟨trivial,rfl⟩
  have m : (Physical.actualUpper d.keep).mem q := .inr ⟨(held q mem).1,.inl kind.1⟩
  refine upperRead a keep q (hb (Bank.included (((Physical.actualUpper d.keep).header q m).1)))
    ((Physical.mem_upper _ (d.rawUpper h) q).mpr m) ?_
  have nc : ¬ (d.upper h).chain q := by
    change ¬ (cls q).isSome = true
    rw [kind.2]
    decide
  unfold UData.Presc
  rw [if_neg nc]
  exact (held q mem).2

/-- Compare the original root reads through a completion of the modified table. -/
theorem rootRead_of_agrees_off_free (a : Attached d S h sk G)
    (hb : Bank.book ⊆ D)
    (p : Node × Node) (held : ∀ q ∈ rootCells h p, d.keep q ∧ d.fixed q)
    (g : Hash)
    (agree : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q) :
    ∀ q ∈ rootCells h p, g q = h q := by
  intro q mem
  let H' : Hash := fun x => if x ∈ freeP G.fams G.Δ G.sk then g x else G.T x
  have complete : Keeps G D H' := by
    intro x _ hx
    exact if_neg hx
  by_cases free : q ∈ freeP G.fams G.Δ G.sk
  · have same : H' q = g q := if_pos free
    exact same.symm.trans (rootRead a complete hb p held q mem)
  · have kind : Physical.treeKind (classifyQuery q) ∧ cls q = none := by
      simp only [rootCells, Finset.mem_insert, Finset.mem_singleton] at mem
      unfold cls
      rcases mem with rfl | rfl | rfl
      · rw [classify_merge]; exact ⟨trivial, rfl⟩
      · rw [(classify_repeat _).1]; exact ⟨trivial, rfl⟩
      · rw [(classify_repeat _).2]; exact ⟨trivial, rfl⟩
    have upper : (Physical.actualUpper d.keep).mem q := .inr ⟨(held q mem).1, .inl kind.1⟩
    exact agree q (hb (Bank.included ((Physical.actualUpper d.keep).header q upper).1)) free

variable {Ω : Type} {N : ℕ} (B : Draw Ω Empty V N D)
    (ω : {o // B.usable o}) (i j : Half)

theorem lastKeeps :
    Keeps (B.gate ω i j) D (extend D ∅ (B.lastTable ω.val i j)) := by
  intro q mem off
  rw [Draw.lastTable,dif_pos ω.property]
  simp only [extend,dif_pos mem]
  change B.oracle ω i j q = _
  change q ∉ freeP (B.gate ω i j).fams (B.gate ω i j).Δ (B.gate ω i j).sk at off
  rw [B.hd,B.hk] at off
  let L := B.layer ω
  let mask := N0 L (N1 (B.gate ω i j).fams)
  let schedule := sched (schema L).service mask (B.tree ω) (B.labels ω) (key i j)
    (uses_schema (n := N) (schema L))
  apply dest_same schedule (B.gate ω i j).T (B.suffix ω)
  intro u e
  exact off (schedule.inN (B.suffix ω) u q e)

#print axioms upperRead
#print axioms rootRead
#print axioms rootRead_of_agrees_off_free
#print axioms lastKeeps
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
