import Uniform2754OutsideTripleEdgeRefresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket Ranks)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

abbrev Trace := List (ℕ × Site)

def time : Trace → ℕ
  | [] => 0
  | (t,_)::_ => t

def lastSite (o : Site) : Trace → Site
  | [] => o
  | (_,x)::_ => x

def valid : Trace → Prop
  | [] => True
  | (t,_)::l => t ≤ 46 ∧ time l ≤ t ∧ valid l

def seen (k : Fin 3) (l : Trace) (x : Ticket) :=
  ∀ p ∈ l, (Event.path k x).site p.1=p.2

def fee (s : Site) (m : ℕ) (z : Site) : ℚ :=
  ((fiber s.val m z.val).card:ℚ)/2^m

def price (o : Site) : Trace → ℚ
  | [] => 1
  | (t,z)::l => fee (lastSite o l) (t-time l) z * price o l

theorem upper {l : Trace} (e : valid l) (p : ℕ × Site) (m : p ∈ l) : p.1≤time l := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    rcases a with ⟨t,z⟩
    rcases List.mem_cons.mp m with rfl|g
    · exact le_rfl
    exact (ih e.2.2 g).trans e.2.1

theorem agrees {k : Fin 3} {l : Trace} {x : Ticket} (e : seen k l x) :
    (Event.path k x).site (time l)=lastSite ((Event.path k x).site 0) l := by
  cases l with
  | nil => rfl
  | cons p l => exact e p List.mem_cons_self

theorem resampleBits (k : Fin 3) (a m : ℕ) (e : a+m ≤ 46) (f : Ticket → ℚ) :
    avg f = avg (fun x => avg fun b : Bits m => f (Wide.replace x a b)) := by
  let g := fun y : Ticket × Bits m => (Wide.replace y.1 a y.2,read (Event.path k y.1) a m)
  have inv : Function.Involutive g := by
    rintro ⟨x,b⟩
    exact Prod.ext (Terminal.digitsUndo k x b e) (Wide.extract k x a b e)
  have z := avgCongr inv.toPerm (fun p => f p.1)
  rw [avgProd (B:=Bits m),avgProd (B:=Bits m)] at z
  simp only [avgConst] at z
  exact z

theorem nextMean (k : Fin 3) (a m : ℕ) (e : a+m ≤ 46) (x : Ticket) (z : Site) :
    (avg fun b : Bits m => Masks.ind ((Event.path k (Wide.replace x a b)).site (a+m)=z)) =
      fee ((Event.path k x).site a) m z := by
  have q (b : Bits m) : (Event.path k (Wide.replace x a b)).site (a+m)=z ↔
      Reentry.endpoint ((Event.path k x).site a).val m b = z.val := by
    rw [Fin.ext_iff,position,Wide.start k x a b le_rfl (by omega),Wide.extract k x a b e]
    rfl
  simp only [avg,bitCount,fee,fiber,Masks.ind,q,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  push_cast
  rfl

#print axioms nextMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
