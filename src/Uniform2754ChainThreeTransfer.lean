import Uniform2754ChainThreeRestart
import Alias29WaveLongScore
import Uniform2754ChainOrderedProofEdgeGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Paths Late.Ordered Cover
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.LateCount.Full
namespace Grant
variable {k : Fin 3} {n : ℕ} {j : Fin 44} {r x : Ticket} {s : Fin 3}

def routed (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (k : Fin 3) (r x y : Ticket) :=
  (route (cut j s hj) k ((firstFrame k r j.val).turnBit true) (x,y)).1

theorem matchEdge (hj : j.val ≤ 27) (y : Ticket) (i : ℕ)
    (lo : (Ordinary2754.Triple.near s) ≤ i) (hi : j.val+1+i < 44)
    (into : (Ordinary2754.Triple.near s) < i → Event.turn x (j.val+1+(Ordinary2754.Triple.near s)) = (firstFrame k r j.val).turnBit true) :
    let z := routed j s hj k r x y
    let a := Late.Ordered.carry k r j (Ordinary2754.Triple.near s) x
    center j s r z i = a.site (j.val+1+i) ∧ centerBit j s r z i = a.dir (j.val+1+i) := by
  dsimp only
  have bit (d : ℕ) (l : (Ordinary2754.Triple.near s) ≤ d) (u : d ≤ i) :
      centerBit j s r (routed j s hj k r x y) d = (Late.Ordered.carry k r j (Ordinary2754.Triple.near s) x).dir (j.val+1+d) := by
    have ht : j.val+1+d < 44 := by omega
    rw [centerBit,if_neg (not_lt.mpr l),dif_pos ht,Late.Ordered.carryDir _ _ _ _ _ (by omega)]
    rcases l.eq_or_lt with eq|lt
    · subst d
      rw [if_pos rfl]
      exact turn (k:=k) (cut j s hj) _ x y
    rw [if_neg (by omega : j.val+1+d ≠ j.val+1+(Ordinary2754.Triple.near s))]
    have h := suffix (k:=k) (cut j s hj) ((firstFrame k r j.val).turnBit true) x y ⟨_,ht⟩
      (show j.val+1+(Ordinary2754.Triple.near s) < j.val+1+d by omega)
    dsimp only at h
    rw [if_pos (show Event.turn x (cut j s hj).val = (firstFrame k r j.val).turnBit true from into (by omega))] at h
    exact h
  refine ⟨?_,bit i lo le_rfl⟩
  suffices ∀ d, (Ordinary2754.Triple.near s) ≤ d → d ≤ i →
      center j s r (routed j s hj k r x y) d = (Late.Ordered.carry k r j (Ordinary2754.Triple.near s) x).site (j.val+1+d) from
    this i lo le_rfl
  intro d l
  induction d, l using Nat.le_induction with
  | base =>
    intro _
    have h := Late.Ordered.walking (j:=j.val) (k:=k) (x:=r) (Event.path k x) false
      (!((firstFrame k r j.val).turnBit (Event.turn x (j.val+1+(Ordinary2754.Triple.near s))))) (le_refl (Ordinary2754.Triple.near s))
    simp only [Bool.toNat_false, Nat.cast_zero, sub_zero] at h
    exact samePoint (atNear j s r _ _ le_rfl) h
  | succ d l ih =>
    intro u
    rw [center,ih (by omega),bit d l (by omega),←Nat.add_assoc,Path.follows]

#print axioms matchEdge

theorem copyEdge (hj : j.val ≤ 27) (y : Ticket) (i : ℕ) (hi : i ≤ 2)
    (start : (firstFrame k r j.val).atSite (Ordinary2754.Triple.near s) ((Event.path k x).site (j.val+1+(Ordinary2754.Triple.near s))) (1024+size (Ordinary2754.Triple.near s)))
    (b : Bool)
    (hit : Late.Ordered.inside (firstFrame k r j.val) (j.val+1+i-j.val) (Late.Ordered.move ((Event.path k x).site (j.val+1+i)) b)) :
    let z := routed j s hj k r x y
    center j s r z i = (Late.Ordered.carry k r j (Ordinary2754.Triple.near s) x).site (j.val+1+i) ∧
    centerBit j s r z i = (Late.Ordered.carry k r j (Ordinary2754.Triple.near s) x).dir (j.val+1+i) := by
  have short : (Ordinary2754.Triple.near s) ≤ 8 := by unfold Ordinary2754.Triple.near; split <;> decide
  have root : (firstFrame k r j.val).atSite (Ordinary2754.Triple.near s) ((Event.path k x).site (j.val+1+(Ordinary2754.Triple.near s)))
      (↑(1024+2^(Ordinary2754.Triple.near s):ℕ)) := by push_cast; exact start
  have after := (Late.Ordered.critical (p:=j) (t:=j.val+1+i) _ le_rfl short root (by omega) (by omega) b hit).1
  apply matchEdge hj y i (by omega) (by omega)
  intro later
  have ne : Event.turn x (j.val+1+(Ordinary2754.Triple.near s)) ≠ (firstFrame k r j.val).turnBit false := by
    intro out
    have eq : (Late.Ordered.mask k r j (Ordinary2754.Triple.near s) x).site (j.val+1+i) = (Event.path k x).site (j.val+1+i) :=
      Late.Ordered.exchange _ true start out (by omega)
    rw [←eq] at hit
    exact Late.Ordered.farOutside (Late.Ordered.maskSite _ _ _ _ _) (by omega) (by omega) b hit
  cases h : (firstFrame k r j.val).reverse <;> cases u : Event.turn x (j.val+1+(Ordinary2754.Triple.near s)) <;>
    simp [h,FrameOf.turnBit,u] at ne ⊢

theorem centerService (hj : j.val ≤ 27) (y : Ticket) (i : ℕ)
    (hi : i+1 ≤ remaining j)
    (start : (firstFrame k r j.val).atSite (Ordinary2754.Triple.near s) ((Event.path k x).site (j.val+1+(Ordinary2754.Triple.near s))) (1024+size (Ordinary2754.Triple.near s)))
    (ok : service ((Event.path k x).site (j.val+1+i)) (Event.turn x (j.val+1+i))
      (Event.digits x (j.val+1+i)) (Event.path k r) (Event.digits r (j.val+1+i)) (j.val+1+i)) :
    let z := routed j s hj k r x y
    service (center j s r z i) (centerBit j s r z i) (Paths.ordinary z.2.1 (j.val+1+i))
      (Event.path k r) (Event.digits r (j.val+1+i)) (j.val+1+i) := by
  have short : (Ordinary2754.Triple.near s) ≤ 8 := by unfold Ordinary2754.Triple.near; split <;> decide
  have small : i ≤ 2 := by unfold remaining at hi; omega
  have insideS := Late.Ordered.inCone (p:=j) (k:=k) (x:=r) (t:=j.val+1+i) (by omega)
  dsimp only
  rcases ok with eq|⟨eq,ranked⟩
  · left
    rw [←eq] at insideS
    obtain ⟨a,b⟩ := copyEdge (s:=s) hj y i small start _ insideS
    have q := Late.Ordered.copyChild (p:=j) (t:=j.val+1+i) start short (by omega) (by omega)
      (by rw [Path.follows]; exact insideS)
    rw [Path.follows,Path.follows] at q
    rw [a,b]
    exact q.trans eq
  right
  rw [←eq] at insideS
  obtain ⟨a,b⟩ := copyEdge (s:=s) hj y i small start _ insideS
  have q := Late.Ordered.copySend (p:=j) (t:=j.val+1+i) start short (by omega) (by omega) insideS
  rw [a,b]
  refine ⟨q.trans eq,?_⟩
  have h := rankHeld (k:=k) j s hj x y ((firstFrame k r j.val).turnBit true) (i+1) hi
  rw [show j.val+(i+1)=j.val+1+i by omega] at h
  rw [show Paths.ordinary (routed j s hj k r x y).2.1 (j.val+1+i) = _ from h]
  exact ranked

theorem excluded {g z : ℕ} (small : z < 2^g) (u : g ≤ 8) (i : ℕ) (hi : i ≤ 2)
    (start : (firstFrame k r j.val).atSite g ((Event.path k x).site (j.val+1+g)) (↑(1024+z:ℕ)))
    (ok : service ((Event.path k x).site (j.val+1+i)) (Event.turn x (j.val+1+i))
      (Event.digits x (j.val+1+i)) (Event.path k r) (Event.digits r (j.val+1+i)) (j.val+1+i)) :
    False := by
  have insideS := Late.Ordered.inCone (p:=j) (k:=k) (x:=r) (t:=j.val+1+i) (by omega)
  rcases ok with eq|⟨eq,_⟩ <;> rw [←eq] at insideS <;>
    exact small.ne (Late.Ordered.critical (p:=j) (t:=j.val+1+i) z small.le u start
      (by omega) (by omega) _ insideS).2

theorem transfer (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n) (y : Ticket)
    (pin : pins j.val k a r (s,g)) (e : ℕ) (lo : 0 < e) (hi : e ≤ remaining j)
    (direct : Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a)
      (Event.digits r) (j.val+e)) :
    test j (s,g) a r (routed j s hj k r (a (g 2)) y) e := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e from lo)
  rw [←Nat.add_assoc] at direct
  have ex : ∃ l, service ((Event.path k (a l)).site (j.val+1+i)) (Event.turn (a l) (j.val+1+i))
      (Event.digits (a l) (j.val+1+i)) (Event.path k r) (Event.digits r (j.val+1+i)) (j.val+1+i) := by
    rcases direct with ⟨l,q⟩|⟨l,q,h⟩
    · rw [Tapes.follows] at q
      exact ⟨l,Or.inl q⟩
    exact ⟨l,Or.inr ⟨q,h⟩⟩
  obtain ⟨l,ok⟩ := ex
  unfold test
  dsimp only
  rw [←Nat.add_assoc,show 1+i-1=i by omega]
  by_cases h : l ∈ Set.range g
  · left
    obtain ⟨u,rfl⟩ := h
    have small : i ≤ 2 := by unfold remaining at hi; omega
    fin_cases u
    · exact (excluded (j:=j) (g:=Ordinary2754.Triple.far s) (z:=0) (by positivity)
        (by unfold Ordinary2754.Triple.far; split <;> decide) i small (by push_cast; exact pin.2.1.2.2) ok).elim
    · exact (excluded (j:=j) (g:=1) (z:=1) (by decide) (by decide)
        i small (by push_cast; exact pin.2.2.1.2.2) ok).elim
    exact centerService (s:=s) hj y i (by omega) pin.2.2.2.2.2 ok
  exact Or.inr ⟨l,h,ok⟩

#print axioms transfer

/-- A miss of the routed test still owes the full physical join. -/
theorem missJoined (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n) (y : Ticket)
    (pin : pins j.val k a r (s,g)) (e : ℕ) (lo : 0 < e) (hi : e ≤ remaining j)
    (miss : ¬test j (s,g) a r (routed j s hj k r (a (g 2)) y) e) :
    let t := j.val+e
    let w := Event.path k r
    Joined (Event.tapes k a) (45-t) (t+1) (Sibling w t) ∧
      ¬Visited (Event.tapes k a) (t+1) (Sibling w t) ∧
      ¬GoodSend (Event.tapes k a) w (Event.digits ∘ a) (Event.digits r) t := by
  have bad := mt (transfer hj g a y pin e lo hi) miss
  have last : j.val+e < 44 := by unfold remaining at hi; omega
  have valid := pin.1.1.1.1 (j.val+e) last
  exact ⟨Or.resolve_right valid (fun q => bad (.inr q)),fun q => bad (.inl q),
    fun q => bad (.inr q)⟩

#print axioms missJoined

theorem missArea (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n) (y : Ticket)
    (pin : pins j.val k a r (s,g)) (e : ℕ) (lo : 0 < e) (hi : e ≤ remaining j)
    (miss : ¬test j (s,g) a r (routed j s hj k r (a (g 2)) y) e)
    {q z : ℕ} (hq : n ≤ q) (v : Wave.valid q z) (J : ℕ) :
    let t := j.val+e+1
    Wave.longGoal q z t J ≤ ∑ l, Wave.score (firstFrame k r (j.val+e)) (Event.tapes k a) t J l := by
  obtain ⟨joined,unvisited,_⟩ := missJoined hj g a y pin e lo hi miss
  rw [show 45-(j.val+e) = 46-(j.val+e+1) by omega] at joined
  exact Wave.longBound (f:=firstFrame k r (j.val+e)) joined unvisited
    (by unfold remaining at hi; omega) (by simpa using hq) v J

#print axioms missArea

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
