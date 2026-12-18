import Uniform2754OutsideTripleOwnerTraffic
import Uniform2754OutsideTripleOverlapTight
import Uniform2754OutsideTripleInteriorSpan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window Schedule
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 21000
variable {n j : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n} {i : Fin n}
variable {e : Token} {T : List ℕ} {W : Bucket n → ℚ}
variable (D : Traffic n)

private theorem oldVisit (s : ℕ) (hs : s ∈ D.times i) {m : ℕ} (age : s+9 ≤ m) :
    s+D.toSchedule.span m i ≤ m := by
  by_cases eq : m-s=9
  · have mem : i ∈ D.toSchedule.prior m 9 :=
      mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show m-9=s by omega]⟩
    rw [Schedule.span,if_pos mem]
    omega
  by_cases eq' : m-s=10
  · have mem : i ∈ D.toSchedule.prior m 10 :=
      mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show m-10=s by omega]⟩
    unfold Schedule.span
    split_ifs <;> omega
  have := D.toSchedule.interval m i
  omega

theorem beforeToken (tight : D.Tight j T) (live : D.Live k r a)
    (mem : e ∈ tokens) (hit : At k j r e (a i)) :
    (∀ s∈D.times i ∪ D.starts i, s+D.toSchedule.span (j+e.1) i ≤ j+e.1) ∧
    (∀ s∈D.centers i, s+D.toSchedule.span (j+e.1) i ≤ j+1+e.1) := by
  have center (s) (hs : s∈D.centers i) : s+10 ≤ j+e.1 := by
    obtain ⟨v,hv,lo,_⟩ := tight.needed i s hs
    have := tight.limitSlot i v hv
    by_contra bad
    exact centerSilent (e:=e) (t:=j) (k:=k) (r:=r) (x:=a i)
      ⟨s,by omega,by omega,live.center i s hs⟩ mem hit
  have up := (D.toSchedule.interval (j+e.1) i).2
  constructor
  · intro s hs
    rcases mem_union.mp hs with h|h
    · apply D.oldVisit s h
      rcases live.visit i s h with v|v
      · exact Schedule.previous (tight.limitSlot i s h) mem hit v
      have := center s v
      omega
    have := center (s+1) (tight.startsNeeded i s h)
    omega
  intro s hs
  have := center s hs
  omega

theorem keepPrefix (tight : D.Tight j T) (paid : D.Supported k r W)
    (mem : e ∈ tokens) (hit : At k j r e (a i)) (ha : W a ≠ 0)
    {x y : Ticket} (eq : (draw k x).2 = (draw k y).2)
    (endp : (Event.path k x).site 44 = (Event.path k y).site 44)
    (old : ∀ s, s+D.toSchedule.span (j+e.1) i ≤ j+e.1 → Bridge.Visit k s x y)
    (cent : ∀ s, s+D.toSchedule.span (j+e.1) i ≤ j+1+e.1 →
      (Event.path k x).site s = (Event.path k y).site s) (d : Bucket n) :
    W (update d i x) = W (update d i y) := by
  obtain ⟨vis,cen⟩ := D.beforeToken tight (paid.seen a ha) mem hit
  exact paid.stable d i x y eq endp (fun s hs => old s (vis s hs)) (fun s hs => cent s (cen s hs))

#print axioms keepPrefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
