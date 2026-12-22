import Uniform2754OrderedGapJoin
import Uniform2754OrderedGapDotBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {P : Policy} {X Y : ℕ} {I J L M : Bill}

def delivered (n m X : ℕ) (w : Paired.Window) (F : Prices) :=
  ∑ r ∈ range m, ∑ z : Port, ∑ d ∈ range (n+1),
    Directed.bill (amount w.k X r z d) * F z.1 (Single.scatter w n (w.k+r) d z.2)

structure Pending (n u a m : ℕ) (P : Policy) (w : Paired.Window) (X : ℕ) (I L : Bill) : Prop where
  room : Room (Book.offset w.k m) X
  advance : Step n u a P I (fun F D => delivered n m X w F + L F D)

theorem pending_invoice (hu : Width u) (ha : a < 11)
    (same : ∀ j ∈ range s, forget (W j) = w)
    (plan : ∀ j ∈ range s, P a i (W j) = some m)
    (fit : Bounded s m (fun p j => v j * A j p))
    (top : ∀ j < s, ∀ p < m, headPart n u a (W j) p ≤ Directed.head p (A j p))
    (hy : fresh w ≤ 128) (lim : w.k+m ≤ 25) (pop : w.k+m ≤ n+1) :
    Pending n u a m P w (invoice u a s m i w v A)
      (incoming (range s) (fun j => Directed.state (v j)) W i)
      (fun _ D => ∑ j ∈ range s, Directed.state (v j) * remainder n u a (W j) m D) := by
  have hw : Within u a w.k i m := Capacity.within u ⟨a,ha⟩ w.k m i lim
  constructor
  · exact scatter_room fit (K:=Book.item u a w.k (fresh w) i m)
      (fun _ hp _ hj => item_size hy hw hp hj)
  intro F D dn dm cap
  have e := slice_step (range s) (fun j => Directed.state (v j)) W n u a
    (fun j _ => by unfold Directed.state;positivity) same plan F D dn dm cap
  refine e.trans ?_
  dsimp only
  rw [by_port]
  refine add_le_add ?_ le_rfl
  refine sum_le_sum fun r hr => sum_le_sum fun z _ => sum_le_sum fun d hd => ?_
  exact mul_le_mul_of_nonneg_right
    (invoice_bound hu ha fit top hw hy lim pop (mem_range.mp hr) z (Nat.le_of_lt_succ (mem_range.mp hd)))
    (cap _ _).1

theorem Pending.join (x : Pending n u a m P w X I L) (y : Pending n u a m P w Y J M)
    (eps : ℕ) :
    Step n u a P (fun F D => I F D + J F D)
      (fun F D =>
        (∑ r ∈ range m, ∑ z : Port, ∑ d ∈ range (n+1), posted n eps (X+Y) w r z d F D)
          + (L F D + M F D)) := by
  intro F D dn dm cap
  refine (x.advance.add y.advance F D dn dm cap).trans ?_
  dsimp only
  rw [add_add_add_comm]
  refine add_le_add ?_ le_rfl
  unfold delivered
  simp only [←sum_add_distrib]
  refine sum_le_sum fun r hr => sum_le_sum fun z _ => sum_le_sum fun d _ => ?_
  have eq : amount w.k (X+Y) r z d = amount w.k X r z d + amount w.k Y r z d := by
    unfold amount
    split
    · rename_i hd
      exact x.room.join y.room (Book.port_range w.k m r d z.1 z.2 (mem_range.mp hr) hd).1
    simp
  rw [←add_mul,show ∀ b c, Directed.bill b + Directed.bill c = Directed.bill (b+c) by
    intros; simp [Directed.bill,add_div],←eq]
  exact carry_bound cap (debit_bound eps _)

#print axioms pending_invoice
#print axioms Pending.join

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
