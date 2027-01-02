import ReaderWalkFee2752

/-! Initial signing block, ReaderC2Count2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)
open ReaderService Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
open Finset
namespace PhysicalTag
variable {sz : ShrincsGolf.Sizes} {K : Type} {q : ℕ}
    (a : PhysicalTag sz K) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (g : Game Answer) (u : ReaderAtom q)
    (c : Proposal (enlarged sz) K)

open Uniform2754.Menu (Label)

private theorem after_reads {D : Type} (p : Service sz D) (x : D → Label)
    (t : Raw sz Bool) (n i : ℕ) (hi : i ≤ n) :
    ((p.machine (reads padding t n)).run x i).1.1 = reads padding t (n-i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have strip (z : Session sz) (v : Uniform2754.Compiler.View D)
        (hz : z.1 = reads padding t (n-i)) :
        (p.next z v).1 = reads padding t (n-(i+1)) := by
      rcases z with ⟨r, es⟩
      change r = _ at hz
      subst r
      rw [show n-i = (n-(i+1))+1 by omega]
      rfl
    rw [PublicRun.run]
    let P := p.machine (reads padding t n)
    exact strip (P.run x i).1 (PublicRun.visible x (P.merge (P.run x i))) (ih (by omega))

private theorem padding_view {D : Type} (p : Service sz D) (x : D → Label)
    (t : Raw sz Bool) (n i : ℕ) (hi : i < n) (o : ShrincsGolf.Message → Lookup)
    (b : BitVec 256) :
    let w := (p.machine (reads padding t n)).run x i
    ∃ k es rel, observe (session o b w.1, w.2) = some ((Raw.ask padding k, es), rel) := by
  have ask (z : Session sz) (rel : D → Bool) (h : z.1 = reads padding t (n-i)) :
      ∃ k es, observe (session o b z, rel) = some ((Raw.ask padding k, es), rel) := by
    rcases z with ⟨r, es⟩
    change r = _ at h
    subst r
    rw [show n-i = (n-i-1)+1 by omega]
    exact ⟨_, _, rfl⟩
  let w := (p.machine (reads padding t n)).run x i
  obtain ⟨k, es, h⟩ := ask w.1 w.2 (after_reads p x t n i (Nat.le_of_lt hi))
  exact ⟨k, es, w.2, h⟩

/-- Every initial padding read is billed, even after a cache hit. -/
theorem sign_block_fee
    (sign : ∃ m k, compile pg (underCap adv q) a.coins a.pk = .sign m k)
    (i : Fin (q-4)) (h : i.val < 3115008) :
    (a.offerAt pg adv g u c i).rate.fee = floorQ := by
  have root : ∃ t, a.tree pg adv q = reads padding t 3115008 := by
    obtain ⟨m, k, e⟩ := sign
    unfold tree
    rw [e, pad]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := root
  have view : ∃ k es rel, a.walkViews pg adv g u i = some ((.ask padding k, es), rel) := by
    let o := opening (config g) u.1 u.2.1
    let p := (a.panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)
    unfold walkViews
    rw [ht]
    exact padding_view p a.x t 3115008 i.val h o a.panel.back
  obtain ⟨k, es, rel, hv⟩ := view
  rw [offerAt, hv, proposed, padding_unframed]
  exact (show (actionTable2752 6).fee = floorQ by decide +kernel)

/-- The initial sign contributes a whole block truncated by the suffix length. -/
theorem sign_block_payment (hc : a.cls = fun _ => c)
    (sign : ∃ m k, compile pg (underCap adv q) a.coins a.pk = .sign m k) :
    let s := a.tag pg adv q
    min (q-4) 3115008 • castQ floorQ ≤ s.suffixFee u.2.2 (s.cleanCore g u) := by
  dsimp only
  rw [a.walk_suffixFee pg adv g u c hc]
  let n := min (q-4) 3115008
  let e : Fin n ↪ Fin (q-4) :=
    ⟨fun j => ⟨j.val, j.isLt.trans_le (min_le_left _ _)⟩, fun _ _ h => Fin.ext (congrArg (fun j : Fin (q-4) => j.val) h)⟩
  let f := fun i : Fin (q-4) => castQ (a.offerAt pg adv g u c i).rate.fee
  calc
    n • castQ floorQ = ∑ i ∈ univ.map e, f i := by
      rw [sum_map]
      have point (j : Fin n) : f (e j) = castQ floorQ :=
        congrArg castQ (a.sign_block_fee pg adv g u c sign (e j)
          (j.isLt.trans_le (min_le_right _ _)))
      simp only [point, sum_const, card_univ, Fintype.card_fin]
    _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bot_le)

#print axioms sign_block_fee
#print axioms sign_block_payment
end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
