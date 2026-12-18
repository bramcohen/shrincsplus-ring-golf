import TraceBase
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] lowPos wanted other lastBit edge pos Whole2049.bit Rank.endpoint
theorem echoReal (x : Phys) (v : Path) {y b : ℕ} (h : echo x v = some (y,b)) :
    Joint.terminal v y b ∧ taps x v 43 = none := by
  rw [echo] at h
  by_cases e : exactEnd x v
  · rw [if_pos e] at h; contradiction
  constructor
  case right =>
    rw [taps]
    apply if_neg
    rintro (⟨absurd,_⟩|⟨_,hit⟩)
    · exact (lt_irrefl _ absurd)
    · exact e hit
  unfold Joint.terminal aligned
  rw [←show lowPos v = pos 16 (tag v 0) 13 2 by rw [lowPos],
      ←show lastBit v = Whole2049.bit (tag v 0) (code 16 13) 2 by rw [lastBit]]
  rw [if_neg e] at h
  split at h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨⟨by assumption,fun a => e (.inl a)⟩,rfl⟩
  · split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨⟨by assumption,fun a => e (.inr a)⟩,rfl⟩
    · contradiction

theorem tapEq {x : Phys} {v w : Path} (eq : trace x v = trace x w)
    (n : ℕ) (h : (n<43 ∧ touch (edge v n) (edge (liftPath x) n)) ∨ (n=43 ∧ exactEnd x v)) :
    edge v n = edge w n := by
  have t : taps x v n = taps x w n := congrArg (fun p : Trace => p.seq n) eq
  unfold taps at t
  rw [if_pos h] at t
  split at t
  · exact Option.some.inj t
  · contradiction

theorem rawEnd (v : Path) :
    ((edge v 43).1.val,(edge v 43).2.val) = (lowPos v,lastBit v) := by
  unfold lowPos lastBit
  rw [actual _ _ _ (by decide) (by decide),wireBit _ (by decide) (by decide)]
  have e : offset 13 + 2 = 43 := by
    have a := endOffset
    rw [show 14=13+1 from rfl,nextOffset] at a
    change offset 13 +3=44 at a
    omega
  rw [e,edge]

theorem lastEq {x : Phys} {v w : Path} (eq : trace x v = trace x w)
    (h : nearEnd x v) : lowPos v%256=lowPos w%256 ∧ lastBit v=lastBit w := by
  by_cases e : exactEnd x v
  · have a := tapEq eq 43 (.inr ⟨rfl,e⟩)
    have b := rawEnd v
    rw [a,rawEnd w] at b
    rw [(Prod.mk.inj b).1,(Prod.mk.inj b).2]
    exact ⟨rfl,rfl⟩
  have t : echo x v = echo x w := congrArg Trace.endAlias eq
  have u : ∃ y b, echo x v = some (y,b) := by
    unfold echo
    rw [if_neg e]
    split
    · exact ⟨_,_,rfl⟩
    · rw [if_pos (Or.resolve_left h (by assumption))]
      exact ⟨_,_,rfl⟩
  obtain ⟨y,b,a⟩ := u
  have hv := (echoReal x v a).1
  have hw := (echoReal x w (t.symm.trans a)).1
  rw [lowPos,lowPos,lastBit,lastBit]
  exact ⟨hv.1.1.trans hw.1.1.symm,hv.2.trans hw.2.symm⟩
#print axioms traceReal
#print axioms lastEq
end
end Short2755.Primary.Trio.Track
