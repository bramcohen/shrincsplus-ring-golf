import Uniform2754ChainThreeAtoms
import Uniform2754CompleteQuotientWords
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

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired

/-- At one site a visit or immediate pair is unconditional. Otherwise
one of the senders must meet the digit threshold. -/
structure Slot (n : ℕ) where
  served : Prop
  sends : Fin n → Prop

def Slot.success (c : Slot n) (v : Fin n → ℕ) (x : ℕ) :=
  c.served ∨ ∃ i,c.sends i ∧ x ≤ v i

def before (k : Fin 3) (a : Bucket n) (r : Ticket) (t : ℕ) : Slot (n+1) :=
  let p := Event.tapes k a
  let w := Event.path k r
  ⟨Visited p (t+1) (Sibling w t) ∨ Immediate p w t,
    Fin.cons False fun i => _root_.Short2755.Primary.RootGame.Alias29.step (p.pos i t) (!(p.dir i t)) = Sibling w t⟩

def after (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (a : Bucket n) (r x : Ticket) (e : ℕ) : Slot (n+1) :=
  let t := j.val+e
  let y := Sibling (Event.path k r) t
  let z := draw k x
  let c := center j s r z (e-1)
  let d := centerBit j s r z (e-1)
  let p := Event.tapes k a
  ⟨_root_.Short2755.Primary.RootGame.Alias29.step c d = y ∨ ∃ i, i ∉ Set.range g ∧ _root_.Short2755.Primary.RootGame.Alias29.step (p.pos i t) (p.dir i t) = y,
    Fin.cons (_root_.Short2755.Primary.RootGame.Alias29.step c (!d) = y) fun i =>
      i ∉ Set.range g ∧ _root_.Short2755.Primary.RootGame.Alias29.step (p.pos i t) (!(p.dir i t)) = y⟩

def digitsAt (a : Bucket n) (x : Ticket) (t : ℕ) : Fin (n+1) → ℕ :=
  Fin.cons (Event.digits x t) fun i => Event.digits (a i) t

theorem beforeEq (k : Fin 3) (a : Bucket n) (r x : Ticket) (t : ℕ) :
    (before k a r t).success (digitsAt a x t) (Event.digits r t) ↔
    Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t ∨
      Immediate (Event.tapes k a) (Event.path k r) t := by
  simp only [Slot.success,before,digitsAt,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,
    false_and,false_or,Direct,GoodSend,Function.comp_apply]
  constructor <;> rintro ((a|a)|a)
  · exact .inl (.inl a)
  · exact .inr a
  · exact .inl (.inr a)
  · exact .inl (.inl a)
  · exact .inr a
  · exact .inl (.inr a)

theorem afterEq (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (a : Bucket n) (r x : Ticket) (e : ℕ) :
    (after j s g k a r x e).success (digitsAt a x (j.val+e)) (Event.digits r (j.val+e)) ↔
    test j (s,g) a r (draw k x) e := by
  simp only [Slot.success,after,digitsAt,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,
    test,service,Event.tapes]
  change _ ↔ (_ ∨ _ ∧ Event.digits r _ ≤ Event.digits x _) ∨ _
  grind

#print axioms beforeEq
#print axioms afterEq


inductive Demand (n : ℕ) where
  | skip
  | pass (c : Slot n)
  | miss (c : Slot n)

def Demand.admits (v : Fin n → ℕ) (x : ℕ) : Demand n → Prop
  | .skip => True
  | .pass c => c.success v x
  | .miss c => ¬ c.success v x

def request (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (a : Bucket n) (r x : Ticket) (e t : ℕ) : Demand (n+1) :=
  if t < j.val then .pass (before k a r t)
  else if t = j.val then .miss (before k a r t)
  else if e = 0 ∨ t < j.val+e then .pass (after j s g k a r x (t-j.val))
  else if t = j.val+e then .miss (after j s g k a r x e)
  else .skip

theorem requests {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n}
    {r : Ticket} {b : Bucket (n+1)} {p : Atom n} (h : Holds j s hj g k r b p)
    (t : ℕ) (ht : t < alignedStart j) :
    Demand.admits (fun i => Event.digits (b i) t) (Event.digits r t)
      (request j s g k (fun i => b i.succ) r (b 0) p.1.val t) := by
  let a := fun i : Fin n => b i.succ
  have d : (fun i => Event.digits (b i) t) = digitsAt a (b 0) t := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    simp [digitsAt,a]
  rw [d]
  have f := h.2.2.1.1
  have u := h.2.2.2.1
  unfold alignedStart at ht
  unfold request
  split
  next lo => exact (beforeEq ..).mpr (f.2.2.2 t lo)
  split
  next eq =>
    subst t
    exact fun m => ((beforeEq ..).mp m).elim f.2.1 f.2.2.1
  split
  next ok =>
    have pass := u.2.2 (t-j.val) (by omega) (by omega) (by omega)
    have v := (afterEq ..).mpr pass
    rw [Nat.add_sub_of_le (by omega : j.val ≤ t)] at v
    exact v
  split
  next eq =>
    subst t
    exact fun m => u.2.1 (by omega) ((afterEq ..).mp m)
  trivial

#print axioms requests


/-- Independent word conditions. All four positions inside the word
use the same row, including the transition through the failed slot. -/
def choices (d : ℕ) (m : ℕ → Demand n) : OwnerCode.Choices n :=
  fun i => univ.filter fun y : Paired.Row (Fin n) i =>
    ∀ t : ℕ, t < d → t/4 = i.val →
      Demand.admits (fun l => Paths.digitAt i.val (y.1 l) t) (Paths.digitAt i.val y.2 t) (m t)

theorem choicesFree {d : ℕ} (eq : d%4=0) (m : ℕ → Demand n) :
    OwnerCode.freeAfter d (choices d m) := by
  intro i hi
  apply eq_univ_of_forall
  intro y
  refine mem_filter.mpr ⟨mem_univ _,fun t ht he => ?_⟩
  omega

theorem choicesMem {d : ℕ} (eq : d%4=0) {m : ℕ → Demand n}
    {b : Bucket n} {r : Ticket}
    (h : ∀ t, t < d → Demand.admits (fun i => Event.digits (b i) t) (Event.digits r t) (m t))
    (u : DrawRanks n) :
    CarrierEncode.front d (drawOf (b,r)) u ∈ OwnerCode.drawSet (choices d m) := by
  apply OwnerCode.frontMem (choicesFree eq m) _ u
  intro i _
  refine mem_filter.mpr ⟨mem_univ _,fun t ht hi => ?_⟩
  have e := h t ht
  simp only [Event.digits,Paths.ordinaryAt _ _ i hi] at e
  exact e

theorem Holds.record {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n}
    {r : Ticket} {b : Bucket (n+1)} {p : Atom n} (h : Holds j s hj g k r b p)
    (u : DrawRanks (n+1)) :
    (OwnerCode.quotients k (b,r),CarrierEncode.front (alignedStart j) (drawOf (b,r)) u) ∈
    OwnerCode.codes k {r.1.1} (OwnerCode.drawSet (choices (alignedStart j)
      (request j s g k (fun i => b i.succ) r (b 0) p.1.val))) := by
  exact OwnerCode.codesMem k (mem_singleton_self _) (choicesMem (aligned j) (requests h) u)

#print axioms Holds.record

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
