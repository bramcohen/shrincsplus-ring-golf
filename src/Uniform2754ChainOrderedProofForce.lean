import Uniform2754ChainOrderedProofStop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

def setAt (j d n : ℕ) (r : Ticket) : Ticket :=
  if h : j+1+n < 46 then
    if (Event.turn r (j+1+n)=Event.turn r j ↔ n=d) then r else toggle _ h r
  else r

def force (j d : ℕ) : ℕ → Ticket → Ticket
  | 0, r => r
  | n+1, r => setAt j d n (force j d n r)

theorem halfSet (j d n : ℕ) (F : Ticket → ℚ) (h : j+1+n < 46) :
    2 * keep F (pattern j d (n+1)) = keep (fun r => F (setAt j d n r)) (pattern j d n) := by
  have succ (r : Ticket) : pattern j d (n+1) r ↔
      pattern j d n r ∧ (Event.turn r (j+1+n) = Event.turn r j ↔ n=d) := by
    exact ⟨fun q => ⟨fun i hi => q i (by omega),q n (by omega)⟩,
      fun q i hi => if a : i=n then a.symm ▸ q.2 else q.1 i (by omega)⟩
  let p := (involutiveToggle (j+1+n) h).toPerm
  unfold keep
  rw [two_mul]
  conv_lhs => lhs; rw [←Equiv.sum_comp p (fun r => if pattern j d (n+1) r then F r else 0)]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  have small : pattern j d n (toggle (j+1+n) h r) ↔ pattern j d n r := by
    unfold pattern
    apply forall_congr'
    intro b
    apply forall_congr'
    intro hb
    rw [toggleTurn,toggleTurn,if_neg (by omega),if_neg (by omega)]
  change (if pattern j d (n+1) (toggle _ h r) then F (toggle _ h r) else 0) + _ = _
  simp only [setAt,dif_pos h,succ,small,toggleTurn,if_pos,if_neg (by omega : j+1+n ≠ j)]
  by_cases a : n=d <;> cases Event.turn r (j+1+n) <;> cases Event.turn r j <;> simp [a]

theorem resample (j d n : ℕ) (F : Ticket → ℚ) (h : j+1+n ≤ 46) :
    (2:ℚ)^n * keep F (pattern j d n) = ∑ r, F (force j d n r) := by
  induction n generalizing F with
  | zero => simp [keep,pattern,force]
  | succ n ih =>
    rw [pow_succ,mul_assoc,halfSet j d n F (by omega)]
    exact ih _ (by omega)

theorem forced (j d n : ℕ) (r : Ticket) (h : j+1+n ≤ 46) :
    pattern j d n (force j d n r) := by
  induction n with
  | zero => simp [pattern]
  | succ n ih =>
    intro b hb
    have sub : j+1+n < 46 := by omega
    rw [force,setAt,dif_pos sub]
    let a := force j d n r
    by_cases u : b=n
    · subst b
      split
      · assumption
      next e =>
        rw [toggleTurn,toggleTurn,if_pos rfl,if_neg (by omega)]
        change ¬(Event.turn a (j+1+n)=Event.turn a j ↔ n=d) at e
        change ((!Event.turn a (j+1+n))=Event.turn a j ↔ n=d)
        cases bx : Event.turn a (j+1+n) <;> cases by' : Event.turn a j <;> simp [bx,by'] at e ⊢ <;> exact e
    have q := ih (by omega) b (by omega)
    split
    · exact q
    rw [toggleTurn,toggleTurn,if_neg (by omega),if_neg (by omega)]
    exact q
#print axioms forced
#print axioms resample
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
