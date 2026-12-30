import HeavyOwnerTape2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

def direction (a : Tape k) (t : ℕ) :=
  if t = 44 then a.2 else (routeOf k a.1).dir t

def path (a : Tape k) : Path :=
  let s := Nat.rec (motive := fun _ => Site) ((routeOf k a.1).site 0)
    (fun t x => step x (direction k a t))
  ⟨s,direction k a,fun _ => rfl⟩

theorem dir_before (a : Tape k) (t : ℕ) (ht : t < 44) :
    (path k a).dir t = (routeOf k a.1).dir t := if_neg ht.ne

theorem site_before (a : Tape k) (t : ℕ) (ht : t ≤ 44) :
    (path k a).site t = (routeOf k a.1).site t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega),dir_before k a t ht]

theorem unique (a b : Tape k) (owner : a.1.1 = b.1.1)
    (bits : ∀ i, i < 45 → (path k a).dir i = (path k b).dir i) : a = b := by
  refine Prod.ext ((Reentry.canonical k).2 a.1 b.1 owner ?_) (bits 44 (by decide))
  intro i hi
  rw [← dir_before k a i hi,← dir_before k b i hi]
  exact bits i (by omega)

def inside (x : Core k) (a : Fin q → Tape k) : Finset (Fin q) :=
  univ.filter fun i => (a i).1.1 = x.1

theorem inside_count (x : Core k) (a : Fin q → Tape k) (v : Trials (Fin q))
    (h : (drawAll k (All (Fin q)) v).1 = Sum.elim (fun _ => x) (fun i => (a i).1)) :
    (inside k x a).card = number k ((unpack q v).1) ((unpack q v).2) 0 := by
  unfold number
  apply congrArg Finset.card
  ext i
  simp only [inside,_root_.Uniform2752.Spill.hits,visit,mem_filter,mem_univ,true_and]
  have target : Event.owner k (v (.inl ())) = x.1 := congrArg Prod.fst (congrFun h (.inl ()))
  have helper : Event.owner k (v (.inr i)) = (a i).1.1 := congrArg Prod.fst (congrFun h (.inr i))
  rw [← target,← helper,Fin.ext_iff,Fin.ext_iff]

end Target.Owners

#print axioms Target.Owners.dir_before
#print axioms Target.Owners.site_before
#print axioms Target.Owners.unique
#print axioms Target.Owners.inside_count
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
