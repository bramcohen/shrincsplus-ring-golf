import Uniform2754ChainLateProofTightCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths

structure Traffic where
  active : ℕ
  single : Prop
  sibling : Prop
  pair : Bool → Prop
  stops : ℕ

def traffic (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (t : ℕ) : Traffic where
  active := (univ.filter (fun l => t < r l)).card
  single := ∃ l, t < r l ∧ ∃ bit, directObservation (Event.path k x) (Event.path k (y l)) t bit
  sibling := ∃ l, t < r l ∧ (Event.path k (y l)).site (t+1) = Sibling (Event.path k x) t
  pair o := ∃ l, t < r l ∧ (Event.path k (y l)).site t =
    Reentry.pairSite ((Event.path k x).site t) ((Event.path k x).dir (t-1)) o
  stops := (ending k x y r t).card

def trafficOK (T : ℕ → Traffic) (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) :=
  (∀ i ∈ d, 4*b.val+i.val < j) ∧
  (∀ i : Fin 4, 4*b.val+i.val < j → i ∉ d → (T (4*b.val+i.val)).single) ∧
  (∀ i ∈ d, ¬ (T (4*b.val+i.val)).sibling) ∧
  (needMask u d).card * 2 ≤ (T (4*b.val)).active ∧
  (∀ i ∈ needMask u d, 0 < 4*b.val+i.val ∧ ∀ o, (T (4*b.val+i.val)).pair o) ∧
  (∀ i : Fin 4, (T (4*b.val+i.val)).stops ≤ capacity j b u d i)

def trafficEdges (T : ℕ → Traffic) (j : ℕ) (b : Fin 11) (u : Bool) :=
  univ.filter (trafficOK T j b u)

theorem trafficSandwich (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) :
    edges k x y j r b u ⊆ trafficEdges (traffic k x y r) j b u ∧
    trafficEdges (traffic k x y r) j b u ⊆ tightEdges k x y j r b u := by
  constructor
  · intro d hd
    obtain ⟨lt,s,ban,count,dut⟩ := edgeLocal hd
    refine mem_filter.mpr ⟨mem_univ _,lt,s,?_,count,?_,endingBound hd⟩
    · rintro i hi ⟨l,h,e⟩
      exact ban i hi l h e
    · intro i hi
      refine ⟨(dut i hi).1,?_⟩
      obtain ⟨a,m,rfl⟩ := mem_image.mp hd
      obtain ⟨_,g,rfl⟩ := mem_filter.mp m
      exact livePair g b i hi
  · intro d hd
    obtain ⟨lt,s,ban,count,dut,c⟩ := (mem_filter.mp hd).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt,s,?_,count,?_⟩,c⟩
    · exact fun i hi l h e => ban i hi ⟨l,h,e⟩
    · intro i hi
      refine ⟨(dut i hi).1,fun o => ?_⟩
      obtain ⟨l,_,e⟩ := (dut i hi).2 o
      exact ⟨l,e⟩

#print axioms trafficSandwich
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
