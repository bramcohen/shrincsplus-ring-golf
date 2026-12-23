import Uniform2754ChainThreeGrant
import Alias29PinCone
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Paths
namespace Grant

variable {k : Fin 3} {n : ℕ}

def remaining (j : Fin 44) := 3 - j.val % 4

theorem sameWord (j : Fin 44) (e : ℕ) (he : e ≤ remaining j) :
    (j.val+e)/4 = j.val/4 := by
  unfold remaining at he
  omega

theorem aligned (j : Fin 44) : (j.val+1+remaining j)%4 = 0 := by
  unfold remaining
  omega

def passesUntil (h : ℕ) (test : ℕ → Prop) (e : ℕ) :=
  e ≤ h ∧ (0 < e → ¬test e) ∧
    ∀ i, 0 < i → i ≤ h → (e=0 ∨ i<e) → test i

/-- Zero denotes a wholly successful remainder, including the empty one. -/
theorem uniqueMiss (j : Fin 44) (test : ℕ → Prop) :
    ∃! e : Fin 4, passesUntil (remaining j) test e.val := by
  have ex : ∃ e : Fin 4, passesUntil (remaining j) test e.val := by
    by_cases h : ∃ e, 0 < e ∧ e ≤ remaining j ∧ ¬test e
    · obtain ⟨a,b,c⟩ := Nat.find_spec h
      refine ⟨⟨Nat.find h,Nat.lt_of_le_of_lt b (by unfold remaining; omega)⟩,b,fun _ => c,?_⟩
      intro i hi hu earlier
      change Nat.find h = 0 ∨ i < Nat.find h at earlier
      by_contra bad
      have m := Nat.find_min' h (show 0 < i ∧ i ≤ remaining j ∧ ¬test i from ⟨hi,hu,bad⟩)
      omega
    refine ⟨0,Nat.zero_le _,fun no => False.elim (Nat.lt_irrefl 0 no),?_⟩
    intro i hi hu _
    exact of_not_not (fun no => h ⟨i,hi,hu,no⟩)
  obtain ⟨e,h⟩ := ex
  refine ⟨e,h,?_⟩
  rintro d ⟨dh,dn,dp⟩
  obtain ⟨eh,en,ep⟩ := h
  apply Fin.ext
  by_contra ne
  by_cases a : 0 < d.val ∧ (e.val=0 ∨ d.val<e.val)
  · exact dn a.1 (ep d.val a.1 dh a.2)
  exact en (by omega) (dp e.val (by omega) eh (by omega))

/-- The inserted trajectory starts on the continuing target. Before the
near marker it takes oriented zero bits, then uses the routed tape. -/
def centerBit (j : Fin 44) (s : Fin 3) (r : Ticket) (z : Tape k) (d : ℕ) :=
  if d < Ordinary2754.Triple.near s then (firstFrame k r j.val).turnBit false
  else if h : j.val+1+d < 44 then z.1.2 ⟨j.val+1+d,h⟩ else false

def center (j : Fin 44) (s : Fin 3) (r : Ticket) (z : Tape k) : ℕ → Site
  | 0 => (Event.path k r).site (j.val+1)
  | d+1 => _root_.Short2755.Primary.RootGame.Alias29.step
      (center j s r z d) (centerBit j s r z d)

theorem atNear (j : Fin 44) (s : Fin 3) (r : Ticket) (z : Tape k)
    (d : ℕ) (h : d ≤ Ordinary2754.Triple.near s) :
    (firstFrame k r j.val).atSite d (center j s r z d) (size d) := by
  induction d with
  | zero => exact Partial.origin (Event.path k r) j.val
  | succ d ih =>
    have p := (firstFrame k r j.val).stepSite (ih (by omega)) false
    rw [center,centerBit,if_pos (by omega : d < Ordinary2754.Triple.near s),size_succ]
    simpa using p

theorem endpoint (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r x y : Ticket)
    (pinned : pins j.val k (Function.update a (g 2) x) r (s,g)) :
    let t := cut j s hj
    let f := firstFrame k r j.val
    let d := Ordinary2754.Triple.near s
    let z := (route t k (f.turnBit true) (x,y)).1
    let u := (Event.path k x).site t.val
    let c := center j s r z d
    let bit := Event.turn x t.val
    let next := centerBit j s r z d
    (_root_.Short2755.Primary.RootGame.Alias29.step u bit =
      _root_.Short2755.Primary.RootGame.Alias29.step c next ↔ bit = f.turnBit true) ∧
    (_root_.Short2755.Primary.RootGame.Alias29.step u (!bit) =
      _root_.Short2755.Primary.RootGame.Alias29.step c (!next) ↔ bit ≠ f.turnBit true) := by
  let d := Ordinary2754.Triple.near s
  let t := cut j s hj
  let f := firstFrame k r j.val
  let z := (route t k (f.turnBit true) (x,y)).1
  have ha : f.atSite d ((Event.path k ((Function.update a (g 2) x) (g 2))).site t.val)
      (1024 + size d) := pinned.2.2.2.2.2
  rw [Function.update_self] at ha
  have nearBit : centerBit j s r z d = z.1.2 t := by
    have hi : j.val+1+d < 44 := t.isLt
    unfold centerBit
    rw [if_neg (show ¬d < Ordinary2754.Triple.near s from lt_irrefl d), dif_pos hi]
    rfl
  dsimp only
  rw [nearBit]
  exact routedChild t f d _ _ ha (atNear j s r z d le_rfl) x y

def service (a : Site) (bit : Bool) (rank : ℕ) (w : Contacts.Path)
    (digit : ℕ) (t : ℕ) :=
  _root_.Short2755.Primary.RootGame.Alias29.step a bit = Sibling w t ∨
  (_root_.Short2755.Primary.RootGame.Alias29.step a (!bit) = Sibling w t ∧ digit ≤ rank)

/-- Slots are indexed by offset from the original failure. All tests
read the original target word and the same routed center rank vector. -/
def test (j : Fin 44) (v : Names n) (a : Bucket n) (r : Ticket)
    (z : Tape k) (e : ℕ) :=
  let t := j.val+e
  let w := Event.path k r
  service (center j v.1 r z (e-1)) (centerBit j v.1 r z (e-1))
    (Paths.ordinary z.2.1 t) w (Event.digits r t) t ∨
    ∃ l, l ∉ Set.range v.2 ∧ service ((Event.path k (a l)).site t)
      (Event.turn (a l) t) (Event.digits (a l) t) w (Event.digits r t) t

theorem rankHeld (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (x y : Ticket)
    (visit : Bool) (e : ℕ) (he : e ≤ remaining j) :
    Paths.ordinary (route (cut j s hj) k visit (x,y)).1.2.1 (j.val+e) =
      Event.digits x (j.val+e) := by
  let b : Fin 11 := ⟨j.val/4,by omega⟩
  have h : (j.val+e)/4 = b.val := sameWord j e he
  rw [Event.digits,Paths.ordinaryAt _ _ b h,Paths.ordinaryAt _ _ b h,rank]
  · rfl
  · change 4*(j.val/4) ≤ j.val+1+Ordinary2754.Triple.near s; omega

abbrev Charges (n : ℕ) (k : Fin 3) := Fin 4 → GrantFee n k

def selected (j : Fin 44) (g : Fin 3 ↪ Fin n) (F : Charges n k) : GrantFee n k :=
  fun s a r p => ∑ e : Fin 4,
    if passesUntil (remaining j) (test j (s,g) a r p.1) e.val then F e s a r p else 0

/-- The case is chosen after substitution, for each fixed auxiliary draw.
No branch multiplicity is charged, even for signed case estimates. -/
theorem restart (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (F : Charges n k)
    (cover : ∀ s a r x y (e : Fin 4),
      let p := route (cut j s hj) k ((firstFrame k r j.val).turnBit true) (x,y)
      passesUntil (remaining j) (test j (s,g) a r p.1) e.val →
      Masks.ind (pins j.val k (Function.update a (g 2) x) r (s,g)) ≤ F e s a r p) :
    occurrenceCost (shape j.val 3) k n ≤
      (n.descFactorial 3 : ℚ) * ∑ s, bill k (selected j g F s) := by
  apply shapeGrant j hj g
  intro s a r x y
  let p := route (cut j s hj) k ((firstFrame k r j.val).turnBit true) (x,y)
  obtain ⟨e,ok,unique⟩ := uniqueMiss j (test j (s,g) a r p.1)
  unfold selected
  rw [sum_eq_single e]
  · rw [if_pos ok]
    exact cover s a r x y e ok
  · intro d _ hd
    exact if_neg (fun bad => hd (unique d bad))
  · simp

#print axioms restart
#print axioms endpoint
#print axioms rankHeld
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
