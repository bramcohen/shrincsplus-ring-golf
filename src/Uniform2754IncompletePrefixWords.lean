import Uniform2754IncompletePrefixAge
import Uniform2754HighSourceFibre
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem
variable {n a : ℕ} {H P : Ticket → Prop}

private theorem pairCount {α β : Type} [Fintype α] [Fintype β]
    (X Y : α → Prop) (W : Finset β) (swap : α × β → α × β)
    (inj : Function.Injective swap)
    (step : ∀ z : α × β, (Y z.1 ∧ X z.1) → Y (swap z).1 ∧ (swap z).2 ∈ W) :
    (univ.filter (fun x => Y x ∧ X x)).card * Fintype.card β ≤ (univ.filter Y).card * W.card := by
  rw [←card_univ,←card_product,←card_product]
  refine card_le_card_of_injOn swap ?_ inj.injOn
  intro z hz
  simp only [Finset.mem_coe,mem_product,mem_filter,mem_univ,true_and,and_true] at hz ⊢
  exact step z hz

theorem wordCount (seen : Exposed k a H) (time : a+n ≤ 46) (W : Finset (Bits n))
    (hit : ∀ x, H x → P x → Reentry.read (Event.path k x) a n ∈ W) :
    (univ.filter (fun x => H x ∧ P x)).card * 2^n ≤ (univ.filter H).card * W.card := by
  let swap (z : Ticket × Bits n) :=
    (Wide.replace z.1 a z.2,Reentry.read (Event.path k z.1) a n)
  have inj : Function.Injective swap := by
    refine fun z w eq => ?_
    have e : Wide.replace z.1 a z.2 = Wide.replace w.1 a w.2 := congrArg Prod.fst eq
    have u : Reentry.read (Event.path k z.1) a n = Reentry.read (Event.path k w.1) a n :=
      congrArg Prod.snd eq
    have bc : z.2 = w.2 := (Wide.extract k z.1 a z.2 time).symm.trans
      ((congrArg (fun x => Reentry.read (Event.path k x) a n) e).trans
        (Wide.extract k w.1 a w.2 time))
    rw [←bc] at e
    exact Prod.ext (Wide.replaceInj k z.1 w.1 a z.2 time e u) bc
  rw [←Reentry.bitCount n]
  exact pairCount P H W swap inj fun z hz =>
    ⟨seen a le_rfl _ z.1 z.2 hz.1,hit _ hz.1 hz.2⟩

#print axioms wordCount
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
