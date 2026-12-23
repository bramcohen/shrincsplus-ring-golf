import Uniform2754ChainThreePrefix
import Uniform2754ChainOrderedProofMiddle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} (j : Fin 44) (hj : j.val ≤ 27) (s : Fin 3)

def start : Fin 44 := ⟨j.val+1,by have := hj; omega⟩

def switch (r : Ticket) := toggle (j.val+1) (by have := hj; omega) r

def leaves (r : Ticket) : Bool :=
  Bool.xor (!(Event.turn r j.val)) (Event.turn r (j.val+1))

theorem switchLeaves (r : Ticket) : leaves j (switch j hj r) = !(leaves j r) := by
  unfold leaves switch
  rw [toggleTurn,toggleTurn,if_neg (by have := hj; omega : j.val+1 ≠ j.val),if_pos rfl]
  cases Event.turn r j.val <;> cases Event.turn r (j.val+1) <;> rfl

def orientTape (r : Ticket) (z : Tape k) : Tape k :=
  ((z.1.1,fun t => Bool.xor (z.1.2 t) (Event.turn r t.val)),z.2)

theorem orientTwice (r : Ticket) : Function.Involutive (orientTape (k:=k) r) := by
  intro z
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext t
  change Bool.xor (Bool.xor (z.1.2 t) (Event.turn r t.val)) (Event.turn r t.val) = z.1.2 t
  cases z.1.2 t <;> cases Event.turn r t.val <;> rfl

def exchangeBit (p : Ticket × Tape k) :=
  if Ordinary2754.Triple.near s = 1 ∧ p.2.1.2 (start j hj) ≠ leaves j p.1 then
    (switch j hj p.1, flip (start j hj) p.2)
  else p

theorem exchangeInv : Function.Involutive (exchangeBit (k:=k) j hj s) := by
  rintro ⟨r,z⟩
  by_cases h : Ordinary2754.Triple.near s = 1 ∧ z.1.2 (start j hj) ≠ leaves j r
  · have b : (flip (start j hj) z).1.2 (start j hj) ≠ leaves j (switch j hj r) := by
      rw [switchLeaves]
      simpa [flip] using h.2
    have a : switch j hj (switch j hj r) = r := involutiveToggle _ _ r
    unfold exchangeBit
    dsimp only
    rw [if_pos h]
    dsimp only
    rw [if_pos ⟨h.1,b⟩,a,flipInv (start j hj) z]
  unfold exchangeBit
  dsimp only
  rw [if_neg h,if_neg h]

def relativeTape (r : Ticket) (z : Tape k) :=
  (exchangeBit j hj s (r,orientTape r z)).2

theorem relativeWord (r : Ticket) (z : Tape k) :
    (relativeTape j hj s r z).2 = z.2 := by
  unfold relativeTape exchangeBit
  split <;> rfl

theorem relativeBit (r : Ticket) (z : Tape k) (d : ℕ) (hd : j.val+1+d < 44) :
    (relativeTape j hj s r z).1.2 ⟨_,hd⟩ =
      Bool.xor (centerBit j s r z d) (Event.turn r (j.val+1+d)) := by
  unfold relativeTape exchangeBit
  dsimp only
  by_cases before : d < Ordinary2754.Triple.near s
  · have h : d=0 ∧ Ordinary2754.Triple.near s=1 := by
      have h : Ordinary2754.Triple.near s ≤ 1 := by unfold Ordinary2754.Triple.near; split <;> decide
      omega
    obtain ⟨rfl,e⟩ := h
    rw [centerBit,if_pos before]
    have eq : (firstFrame k r j.val).turnBit false = !(Event.turn r j.val) := by
      change (if !(Event.turn r j.val) then true else false) = _
      cases Event.turn r j.val <;> rfl
    rw [eq]
    split
    next u =>
      have ne := u.2
      change (flip (start j hj) (orientTape r z)).1.2 (start j hj) = leaves j r
      simp only [flip,if_true]
      revert ne
      cases (orientTape r z).1.2 (start j hj) <;> cases leaves j r <;> decide
    next u => exact of_not_not (fun ne => u ⟨e,ne⟩)
  rw [centerBit,if_neg before,dif_pos hd]
  split
  next u =>
    have ne : (⟨_,hd⟩ : Fin 44) ≠ start j hj := by
      intro e
      have h := congrArg Fin.val e
      simp only [start] at h
      have := u.1
      omega
    simp only [flip,if_neg ne]
    rfl
  rfl

/-- Once a charge no longer distinguishes the first free direction of
the target, the relative tape is a fresh uniform draw. -/
theorem fair (F : Ticket → Tape k → ℚ)
    (stable : ∀ r z, F (switch j hj r) z = F r z) :
    avg (fun r => avg (fun z => F r (relativeTape j hj s r z))) =
      avg (fun r => avg (F r)) := by
  have e := avgCongr (exchangeInv (k:=k) j hj s).toPerm
    (fun p : Ticket × Tape k => F p.1 p.2)
  let G := fun p : Ticket × Tape k => F p.1 p.2
  let Z := fun p : Ticket × Tape k => G (exchangeBit j hj s p)
  change avg G = avg Z at e
  rw [avgProd G,avgProd Z] at e
  refine Eq.trans ?_ e.symm
  apply congrArg avg
  funext r
  have q := avgCongr (orientTwice (k:=k) r).toPerm
    (fun z : Tape k => F (exchangeBit j hj s (r,z)).1 (exchangeBit j hj s (r,z)).2)
  refine Eq.trans ?_ q.symm
  apply congrArg avg
  funext z
  change F r (relativeTape j hj s r z) = F (exchangeBit j hj s (r,orientTape r z)).1
    (relativeTape j hj s r z)
  unfold exchangeBit
  split
  · exact (stable r _).symm
  rfl

#print axioms relativeBit
#print axioms fair

theorem switchTurn (r : Ticket) (t : ℕ) (h : t ≤ j.val) :
    Event.turn (switch j hj r) t = Event.turn r t := by
  rw [switch,toggleTurn,if_neg (by omega : j.val+1 ≠ t)]

theorem switchPast (r : Ticket) :
    Late.Ordered.SamePast k j.val r (switch j hj r) := by
  refine ⟨rfl,switchTurn j hj r j.val le_rfl,?_⟩
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have b : (Event.path k (switch j hj r)).dir t = (Event.path k r).dir t :=
      switchTurn j hj r t (by omega)
    rw [Path.follows,Path.follows,ih (by omega),b]

def initial {n : ℕ} (g : Fin 3 ↪ Fin n) (k : Fin 3) (a : Bucket n) (r : Ticket) :=
  let f := firstFrame k r j.val
  let p := Event.tapes k a
  First p (Event.path k r) (Event.digits ∘ a) (Event.digits r) j.val ∧
    f.marker p (j.val+1) (Ordinary2754.Triple.far s) 0 (g 0) ∧
    f.marker p (j.val+1) 1 1 (g 1) ∧
    f.marker p (j.val+1) (Ordinary2754.Triple.near s)
      (size (Ordinary2754.Triple.near s)) (g 2)

theorem initialSwitch {n : ℕ} (g : Fin 3 ↪ Fin n) (a : Bucket n) (r : Ticket) :
    initial j s g k a (switch j hj r) ↔ initial j s g k a r := by
  have past := switchPast (k:=k) j hj r
  have sib (t : ℕ) (ht : t ≤ j.val) :
      Sibling (Event.path k (switch j hj r)) t = Sibling (Event.path k r) t := by
    have b : (Event.path k (switch j hj r)).dir t = (Event.path k r).dir t :=
      switchTurn j hj r t ht
    rw [Sibling,Sibling,past.sites t (by omega),b]
  have digit : Event.digits (switch j hj r) = Event.digits r := rfl
  simp only [initial,Late.Ordered.pastFrame past,digit,First,Direct,GoodSend,Immediate,sib j.val le_rfl]
  suffices ∀ t < j.val, Sibling (Event.path k (switch j hj r)) t = Sibling (Event.path k r) t by
    simp +contextual only [this]
  exact fun t ht => sib t ht.le

#print axioms initialSwitch

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
