import Uniform2754OrderedGapPoolState
import Uniform2754OrderedGapMaskStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}



def route (n : ℕ) (w : Paired.Window) (r : ℕ) :=
  Single.scatter w n (w.k+r) 0 false

def arrive (q : Paired.Window) (d : ℕ) (hit : Bool) : Paired.Window :=
  {q with k := d, x := q.x-d, tx := if hit then 2 else 0}

theorem arrive_route (n : ℕ) (w : Paired.Window) (r d : ℕ) (hit : Bool) :
    arrive (route n w r) d hit = Single.scatter w n (w.k+r) d hit := by
  simp [arrive,route,Single.scatter]

def slot (z : Port) (d : ℕ) := 4*d+2*z.1.toNat+z.2.toNat

theorem slot_lt (z : Port) {d h : ℕ} (hd : d ≤ h) : slot z d < 4*(h+1) := by
  rcases z with ⟨o,hit⟩
  cases o <;> cases hit <;> simp [slot] <;> omega

def entry (n : ℕ) (w : Paired.Window) (X r : ℕ) (F : Prices) :=
  ∑ z : Port, ∑ d ∈ range (n+1),
    Directed.bill (amount w.k X r z d) * F z.1 (Single.scatter w n (w.k+r) d z.2)

def arrival (q : Paired.Window) (t : ℕ → ℕ) (F : Prices) :=
  ∑ z : Port, ∑ d ∈ range (q.x+1),
    Directed.state (t (slot z d)) * F z.1 (arrive q d z.2)

theorem entry_eq (q : Paired.Window) (X r : ℕ) (F : Prices)
    (dest : route n w r = q) (pop : w.k+r ≤ n) :
    entry n w X r F =
      ∑ z : Port, ∑ d ∈ range (q.x+1),
        Directed.bill (_root_.Uniform2754.Small.Packed.limb
          _root_.Uniform2754.Small.Packed.Columns.base X (Book.offset w.k r + slot z d)) *
          F z.1 (arrive q d z.2) := by
  subst q
  have e : (route n w r).x = w.k+r := by simp [route,Single.scatter]
  rw [e,entry]
  refine sum_congr rfl fun z _ => ?_
  have cut : (range (n+1)).filter (fun d => d ≤ w.k+r) = range (w.k+r+1) := by
    ext d
    simp only [mem_filter,mem_range]
    omega
  simp only [amount,Directed.bill,Nat.cast_ite,Nat.cast_zero,ite_div,zero_div,
    ite_mul,zero_mul,←sum_filter,cut,arrive_route,Book.port,slot,add_assoc]

#print axioms entry_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
