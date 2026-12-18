import Uniform2754TransportSwap
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {K : Type} (w : Layout K) (b c : Base) (T : Table)

theorem rebase_steps (p j i) :
    steps (changeBase b c T) p j i = steps T p j i := by
  funext d v
  unfold steps
  split
  · apply raw_other
    right
    simp only [Wire.unary]
    intro e
    have := congrArg Fin.val e
    change d = 7 at this
    omega
  · rfl

theorem rebase_q (k : K) (r s : Bool) :
    w.qchain (changeBase b c T) c k r s = w.qchain T b k r s := by
  unfold qchain
  rw [rebase_steps]
  apply congrArg (fun f => Chain.mk f _)
  funext i
  exact congrArg (fun z => label (T z)) (switch_right b c (w.pos k,w.qi k r s,i))

theorem rebase_h (k : K) (r : Bool) :
    w.hchain (changeBase b c T) c k r = w.hchain T b k r := by
  unfold hchain
  simp only [w.rebase_q,rebase_steps]
  apply congrArg (fun f => Chain.mk f _)
  funext i
  exact raw_other b c T _ (.inl (by change (0 : Fin 2) ≠ 1; decide))

theorem rebase_chains (k : K) :
    w.chains (changeBase b c T) c k = w.chains T b k := by
  unfold chains
  rw [show w.qchain (changeBase b c T) c k = w.qchain T b k from
      funext fun r => funext fun s => w.rebase_q b c T k r s,
      show w.hchain (changeBase b c T) c k = w.hchain T b k from
      funext fun r => w.rebase_h b c T k r]

theorem switch_root (r : Wire.Root) :
    switch b c ⟨r.packet,r.bound⟩ = ⟨r.packet,r.bound⟩ := by
  apply switch_other
  intro a i e
  exact Wire.separate _ r (congrArg Fin.val e)

theorem rebase_delivered (k : K) (v : Half × Half) :
    w.delivered c (changeBase b c T) k v = w.delivered b T k v := by
  unfold delivered
  simp only [w.rebase_h]
  exact congrArg (fun z => truncate (label (T z))) (switch_root b c _)

#print axioms rebase_chains
#print axioms rebase_delivered
end
end Uniform2754.Menu.Transport.QueueSite.Layout
