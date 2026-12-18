import Uniform2754ChainLateProofHeadBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def firstCoin (m : ℕ) : Bits (m+1) ≃ Bool × Bits m where
  toFun f := (f 0,fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by funext i;cases i using Fin.cases <;> simp
  right_inv p := by simp

abbrev Passage := ℕ → Site → Bool → Prop

def passes (A : Passage) (t : ℕ) (s : Site) : ∀ {m}, Bits m → Prop
  | 0,_ => True
  | m+1,w => A t s (w 0) ∧ passes A (t+1) (Alias29.step s (w 0)) (m:=m) (fun i => w i.succ)

def propagate (A : Passage) : ℕ → ℕ → Site → ℚ
  | 0,_,_ => 1
  | m+1,t,s => avg fun b : Bool =>
      if A t s b then propagate A m (t+1) (Alias29.step s b) else 0

theorem propagateEq (A : Passage) (m t : ℕ) (s : Site) :
    avg (fun w : Bits m => if passes A t s w then (1:ℚ) else 0) =
      propagate A m t s := by
  induction m generalizing t s with
  | zero =>
    simp [passes,propagate,avgConst]
  | succ m ih =>
    rw [avgCongr (firstCoin m),avgProd,propagate]
    apply congrArg avg
    funext b
    by_cases a : A t s b
    · simpa [firstCoin,passes,a] using ih (t+1) (Alias29.step s b)
    · simp [firstCoin,passes,a,avgConst]

theorem passPath (A : Passage) (p : Path) (t m : ℕ)
    (h : ∀ i, t ≤ i → i < t+m → A i (p.site i) (p.dir i)) :
    passes A t (p.site t) (Reentry.read p t m) := by
  induction m generalizing t with
  | zero => simp [passes]
  | succ m ih =>
    rw [passes]
    constructor
    · simpa [Reentry.read] using h t le_rfl (by omega)
    have step := ih (t+1) (fun i l r => h i (by omega) (by omega))
    rw [Path.follows] at step
    have tails : (fun i : Fin m => Reentry.read p t (m+1) i.succ) =
        Reentry.read p (t+1) m := by
      funext i
      unfold Reentry.read
      congr 1
      simp
      omega
    rw [tails]
    simpa [Reentry.read] using step

#print axioms propagateEq
#print axioms passPath
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000

def startSite (k : Fin 3) (u : Fin (Event.width k)) : Site :=
  ⟨u.val,lt_of_lt_of_le u.isLt ((Event.limits k).2.trans (by decide))⟩

def rootAllowed (x : Ticket) (v : Label k j) (s : Site) :=
  ∃ y, hasLabel x y v ∧ (Event.path k y).site 0 = s

def arcAllowed (x : Ticket) (v : Label k j) : Passage :=
  fun t s d => ∃ y, hasLabel x y v ∧ (Event.path k y).site t = s ∧ (Event.path k y).dir t = d

def routeRate (x : Ticket) (v : Label k j) :=
  avg fun u : Fin (Event.width k) =>
    if rootAllowed x v (startSite k u) then
      propagate (arcAllowed x v) v.val.stop 0 (startSite k u) else 0

theorem routeUpper (x : Ticket) (v : Label k j) (hj : j < 44) :
    labelRate k j x v ≤ routeRate x v := by
  have lt := stopLe v
  have h : v.val.stop ≤ 44 := by omega
  rw [prefixRate x v h,avgProd]
  unfold routeRate
  apply avgMono
  intro u
  let y := fun w : Bits v.val.stop => liftHead k h (u,w)
  have root (w) : (Event.path k (y w)).site 0 = startSite k u := by
    apply Fin.ext
    have g := congrArg Fin.val (congrArg Prod.fst (liftEq k h (u,w)))
    exact g
  have steps (w) (m : hasLabel x (y w) v) :
      passes (arcAllowed x v) 0 (startSite k u) w := by
    have z := passPath (arcAllowed x v) (Event.path k (y w)) 0 v.val.stop
      (fun _ _ _ => ⟨y w,m,rfl,rfl⟩)
    have d : Reentry.read (Event.path k (y w)) 0 v.val.stop = w := by
      funext i
      unfold Reentry.read
      rw [zero_add]
      exact congrFun (congrArg Prod.snd (liftEq k h (u,w))) i
    rw [root w,d] at z
    exact z
  split
  · rw [← propagateEq]
    apply avgMono
    intro w
    change (if hasLabel x (y w) v then (1:ℚ) else 0) ≤ _
    split
    · rename_i m
      rw [if_pos (steps w m)]
    · split <;> norm_num
  · rename_i no
    refine le_trans ?_ (avgConst (A := Bits v.val.stop) 0).le
    apply avgMono
    intro w
    exact le_of_eq (if_neg (fun m => no ⟨y w,m,root w⟩))

#print axioms routeUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
