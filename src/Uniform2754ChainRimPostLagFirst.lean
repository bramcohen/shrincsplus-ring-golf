import Uniform2754ChainRimPostLagReversePair

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
open Finset Contacts Cover Batch Paths Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000

def sameRun (j d : ℕ) (r : Ticket) : Prop :=
  ∀ b < d, Event.turn r (j+1+b) = Event.turn r j

def stopRun (j d : ℕ) (r : Ticket) : Prop :=
  sameRun j d r ∧ Event.turn r (j+1+d) ≠ Event.turn r j

theorem toStopRun {k : Fin 3} {j d : ℕ} {r : Ticket}
    (hd : d<9) (p : prefixEnd k j r d) : stopRun j d r := by
  obtain ⟨m,hm,finish,bit⟩ := p
  constructor
  · intro b lt
    obtain ⟨n,_,hn,site⟩ := cone (anchor k r j) b
    by_contra bad
    have h : (firstFrame k r j).turnBit ((Event.path k r).dir (j+1+b))=false := by
      change (firstFrame k r j).turnBit (Event.turn r (j+1+b))=false
      simp only [firstFrame,FrameOf.turnBit]
      change (if !(Event.turn r j) then !(Event.turn r (j+1+b)) else Event.turn r (j+1+b))=false
      cases h : Event.turn r j <;> cases y : Event.turn r (j+1+b) <;> simp [h,y] at bad ⊢
    have s := (firstFrame k r j).stepSite site ((firstFrame k r j).turnBit ((Event.path k r).dir (j+1+b)))
    rw [unturn,←Path.follows,h] at s
    have l : (firstFrame k r j).atSite (b+1) ((Event.path k r).site (j+1+b+1))
        (↑(2*n:ℕ)) := by simpa using s
    have up : 2^(d+1) ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2)
        (show d+1≤9 by omega)).trans (by decide)
    have land := landing (y:=m) (n:=d-(b+1)) l
        (by rw [show b+1+(d-(b+1))=d by omega,show j+1+b+1+(d-(b+1))=j+1+d by omega];exact finish)
        (by omega)
    have lim : (2*n+2)*2^(d-(b+1)) ≤ m+1 := by
      rw [show 2*n+2= (n+1)*2 by omega]
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hn))
      rw [←pow_succ,←pow_add,show b+1+1+(d-(b+1))=d+1 by omega,hm]
    rw [add_mul] at lim
    have z := (index (firstFrame k r j) (Event.path k r) (j+1+b+1) (d-(b+1))).isLt
    rw [Nat.mod_eq_of_lt (by omega)] at land
    omega
  · change (if !(Event.turn r j) then !(Event.turn r (j+1+d)) else Event.turn r (j+1+d))=false at bit
    cases h : Event.turn r j <;> cases y : Event.turn r (j+1+d) <;> simp [h,y] at bit ⊢

def toggle (i : ℕ) (hi : i < 46) (r : Ticket) : Ticket :=
  ((r.1.1,⟨r.1.2.val ^^^ 2^i,Nat.xor_lt_two_pow r.1.2.isLt
    (Nat.pow_lt_pow_right (by decide) hi)⟩),r.2)

theorem toggleTurn (i : ℕ) (hi : i < 46) (r : Ticket) (b : ℕ) :
    Event.turn (toggle i hi r) b = if i=b then !(Event.turn r b) else Event.turn r b := by
  unfold Event.turn
  rw [←Nat.testBit_eq_decide_div_mod_eq,←Nat.testBit_eq_decide_div_mod_eq]
  simp only [toggle,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=b
  · simp [h]
  · simp [h]

theorem involutiveToggle (i : ℕ) (hi : i < 46) : Function.Involutive (toggle i hi) := by
  intro r
  simp [toggle]

/-- Any envelope unchanged by the next nine target turns can be used.
This condition is on the bill after grouping all history classes. -/
def StableAfter (j : ℕ) (F : Ticket → ℚ) :=
    ∀ d < 9, ∀ hi : j+1+d < 46, ∀ r, F (toggle (j+1+d) hi r) = F r

def keep (F : Ticket → ℚ) (P : Ticket → Prop) := ∑ r, if P r then F r else 0

variable {j d : ℕ} {F : Ticket → ℚ}

theorem halves (hj : j ≤ 27) (hd : d < 9) (stable : StableAfter j F) :
    keep F (sameRun j (d+1)) = keep F (stopRun j d) ∧
    2 * keep F (sameRun j (d+1)) = keep F (sameRun j d) := by
  have hi : j+1+d < 46 := by omega
  have succ (r : Ticket) : sameRun j (d+1) r ↔
      sameRun j d r ∧ Event.turn r (j+1+d) = Event.turn r j := by
    exact ⟨fun h => ⟨fun i e => h i (by omega),h d (by omega)⟩,
      fun h i e => if a : i=d then a.symm ▸ h.2 else h.1 i (by omega)⟩
  have eq : keep F (sameRun j (d+1)) = keep F (stopRun j d) := by
    let p := (involutiveToggle (j+1+d) hi).toPerm
    unfold keep
    rw [←Equiv.sum_comp p (fun r => if sameRun j (d+1) r then F r else 0)]
    apply sum_congr rfl
    intro r _
    have small : sameRun j d (toggle (j+1+d) hi r) ↔ sameRun j d r := by
      unfold sameRun
      apply forall_congr'
      intro b
      apply forall_congr'
      intro hb
      rw [toggleTurn,toggleTurn,if_neg (by omega),if_neg (by omega)]
    change (if sameRun j (d+1) (toggle (j+1+d) hi r) then F (toggle (j+1+d) hi r) else 0) = _
    rw [succ,stable d hd hi,small]
    simp only [toggleTurn,if_pos,if_neg (by omega : j+1+d ≠ j)]
    unfold stopRun
    cases Event.turn r (j+1+d) <;> cases Event.turn r j <;> simp
  refine ⟨eq,?_⟩
  rw [two_mul]
  nth_rw 2 [eq]
  unfold keep
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [succ]
  unfold stopRun
  by_cases h : Event.turn r (j+1+d)=Event.turn r j <;> simp [h]

theorem samePrice (hj : j ≤ 27) (hd : d ≤ 9) (stable : StableAfter j F) :
    (2:ℚ)^d * keep F (sameRun j d) = ∑ r, F r := by
  induction d with
  | zero => simp [keep,sameRun]
  | succ d ih =>
    rw [pow_succ,mul_assoc,(halves hj hd stable).2,ih (by omega)]

theorem stopPrice (hj : j ≤ 27) (hd : d < 9) (stable : StableAfter j F) :
    (2:ℚ)^(d+1) * keep F (stopRun j d) = ∑ r, F r := by
  rw [←(halves hj hd stable).1,samePrice hj hd stable]

#print axioms stopPrice
#print axioms toStopRun
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
