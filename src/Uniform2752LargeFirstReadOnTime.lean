import Uniform2752LargeFirstReadReach

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable (guard : P → Bool)

def OnTime :=
  (∀ z, 7-k.val ≤ (b.point z).start) ∧
  (∀ a, 7-k.val ≤ (p.extraPoint k t r c x a).start)

include h in
theorem on_time (i : I) (hi : i ∈ D)
    (frame : ∀ z, target (Event.path k r) (b.point z) (guard z))
    (endAt : ∀ z, guard z = true → (b.point z).start = 44) : b.OnTime := by
  constructor
  · intro z
    by_cases g : guard z = true
    · rw [endAt z g]
      omega
    apply reach_time k r (b.tape i) (b.obs z i)
    rw [(h.observe i hi z).1]
    simpa only [target,if_neg g] using frame z
  intro a
  apply reach_time k r (b.tape i) (extraLabel t c (b.naming i) a)
  have read := p.run_witness k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
    (h.active i hi) (.inr (.inl a))
  have eq : ((paths45 k (b.tape i) (extraLabel t c (b.naming i) a)).site
    (p.extraPoint k t r c x a).start).val = (p.extraPoint k t r c x a).src := read.1
  rw [eq]
  exact extra_frame (p := p) (k := k) (t := t) (r := r) (x := x) (c := c) a

#print axioms on_time
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
