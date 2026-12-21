import Uniform2754ChainLateProofDpSlice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

theorem pay_slices {D : Type} (R : Sample n j → D → Prop) (cost : D → ℚ)
    (U : Finset (Sample n j)) (b : Node n j) (x : Ticket) (y : Bucket n)
    {t : ℕ} (ht : t < 46) (shape : Shape k t b x y) (rebate : Bool)
    (later : b.pair ≠ none → 0 < t)
    (v : Finset (Fin n) → ℕ → ℚ)
    (part : ∀ s : TurnSlice n, coherent t b s k rebate →
      Pays R cost (U.filter (fun d => s.accepts t b d)) (s.mass t b * (s.factor * v s.survivors s.mode))) :
    Pays R cost U (boxMass b.cell.target b.cell.lane *
      ((∑ S ∈ b.live.powerset, modeSum b.history.pending rebate (v S)) / 2^b.live.card)) := by
  refine pay_modes R cost U b x y ht shape rebate v ?_ ?_
  · intro empty S _ c
    let s : TurnSlice n := ⟨S,∅,0,(Event.path k x).site t,c,liveBits S c,1⟩
    have active : activeSet b = b.live := by simp [activeSet,empty,pairSet]
    have yes : coherent t b s k rebate := by
      refine ⟨zero_le_one,?_⟩
      intro d m _
      have a := m.1.1
      rw [shape.target] at a
      exact ⟨a _ le_rfl,.inl ⟨empty,rfl,rfl,rfl⟩⟩
    simpa only [surviving,filter_filter,TurnSlice.accepts,TurnSlice.mass,TurnSlice.target,
      TurnSlice.lane,s,active,one_mul] using part s yes
  · intro q pair S _ z
    let a := Event.turn x (t-1)
    let s : TurnSlice n := ⟨S,pendingJoin q a z.1 z.2.1,(outcome a z.1 z.2.1).val,
      (Event.path k x).site t,z.1,pairBits S (q a) (q (!a)) z,
      paidPair a rebate z.1 z.2.1 z.2.2⟩
    have active : activeSet b = insert (q a) (insert (q (!a)) b.live) := by
      rw [activeSet,pair,ordered_set q a]
      ext i
      simp only [mem_insert,mem_union,mem_singleton]
      tauto
    have ne : q a ≠ q (!a) := by
      have diff := (shape.pair q pair).1
      cases a; exact diff; exact diff.symm
    have yes : coherent t b s k rebate := by
      refine ⟨Nat.cast_nonneg _,?_⟩
      intro d m agree
      have target := m.1.1
      rw [shape.target] at target
      refine ⟨target _ le_rfl,.inr ⟨q,pair,?_⟩⟩
      have pos : 0 < t := later (by simp [pair])
      have prev : Event.turn d.1 (t-1) = a :=
        consecutive_turn k x d.1 _ (target _ (by omega)) (target _ (by omega))
      have first := agree.2.2 (q a) (by rw [active]; simp)
      have second := agree.2.2 (q (!a)) (by rw [active]; simp)
      simp only [s,pairBits,if_neg ne.symm] at first second
      dsimp only
      rw [prev,first,second]
      exact ⟨rfl,rfl,rfl⟩
    simpa only [surviving,filter_filter,TurnSlice.accepts,TurnSlice.mass,TurnSlice.target,
      TurnSlice.lane,s,active,pairCost] using part s yes

#print axioms pay_slices
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
