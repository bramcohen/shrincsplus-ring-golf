import Uniform2752LargeFirstReadStart
import Alias29ContactsInitial
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Before the width exceeds 1024, the lifted target interval and
all admissible placements on its opposite side are disjoint. -/
theorem reach_width (w v : Path) (u s : ℕ) (hw : (w.site 0).val < u)
    (hv : (v.site 0).val < u) (hit : Donor.normalTarget w s (v.site s).val) :
    1024 < u*2^s := by
  by_contra! small
  obtain ⟨a,g,⟨x,bound,matchSite⟩,time,_⟩ := hit
  have hw' := Nat.mul_le_mul_right (2^g) (Nat.succ_le_of_lt (pathWidth w hw a))
  rw [Nat.succ_mul,mul_assoc,← pow_add,time] at hw'
  have hv' := pathWidth v hv s
  rw [Nat.mod_eq_of_lt (v.site s).isLt,Nat.mod_eq_of_lt (by omega)] at matchSite
  omega

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}

theorem reach_time (k : Fin 3) (r : Ticket) (v : Fin q → Donor.Tape45 (Event.width k))
    (l : Fin q) (s : ℕ)
    (hit : Donor.normalTarget (Event.path k r) s ((paths45 k v l).site s).val) :
    7-k.val ≤ s := by
  have width : ((paths45 k v l).site 0).val < Event.width k := by
    rw [initial_site]
    exact (v l).1.isLt
  have h := reach_width (Event.path k r) (paths45 k v l) (Event.width k) s
    (Event.owner k r).isLt width hit
  change 1024 < 16*2^k.val*2^s at h
  rw [mul_assoc,← pow_add] at h
  by_contra! early
  have bound : 2^(k.val+s) ≤ (2:ℕ)^6 := Nat.pow_le_pow_right (by decide) (by omega)
  omega
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
