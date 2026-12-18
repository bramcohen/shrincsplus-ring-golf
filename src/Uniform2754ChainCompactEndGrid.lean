import Uniform2754ChainCompactEndState
import Uniform2754ChainActiveBill
namespace Uniform2754.ChainCompact.End
open Mix Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group Paired.ChainHistory
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
set_option exponentiation.threshold 100000

/-- Raw a is the two-block count. Raw b is the one-block count. -/
def matrix (n blob : ℕ) : ChainActive.Matrix := fun one two i => row n blob two one i

def asState (v : Kind → ℕ) : State := ⟨v .center,v .one,v .two,v .fresh,v .older⟩

theorem move (v : Kind → ℕ) (t l : ℕ) (o : Outcome) :
    Mix.next (asState v) t l o =
    asState (ChainBins.Group.advance v (ChainActive.destCounts (v .center+(t+l)) o.b o.a) t l) := by
  simp [Mix.next,asState,ChainBins.Group.advance,ChainActive.destCounts,Nat.sub_sub,
    Nat.add_assoc, Nat.add_comm o.b o.a]

theorem triangle_swap (n : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ a ∈ range (n+1), ∑ b ∈ range (n+1-a), f a b =
      ∑ b ∈ range (n+1), ∑ a ∈ range (n+1-b), f a b := by
  have ext (a : ℕ) (g : ℕ → ℕ) :
      ∑ b ∈ range (n+1-a), g b = ∑ b ∈ range (n+1), if a+b ≤ n then g b else 0 := by
    rw [←sum_filter]
    congr 1
    ext b
    simp only [mem_range,mem_filter]
    omega
  simp_rw [ext]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [Nat.add_comm a b]

theorem maprange (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ (n:=n)]
    simp

theorem enumerate (n blob : ℕ) (f : Outcome → ℕ) (h : ∀ a b, f ⟨a,b,0⟩ = 0) :
    ((cells n blob).map f).sum =
    ∑ a ∈ range (n+1), ∑ b ∈ range (n+1-a), f ⟨a,b,rawAt n blob a b⟩ := by
  have trim (xs : List Outcome) :
      ((xs.filter (fun o => o.raw != 0)).map f).sum = (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons o xs ih =>
      cases o with
      | mk a b x =>
        by_cases z : x=0
        · simp [z,h,ih]
        · simp [z,ih]
  have flat (xs : List ℕ) (g : ℕ → List Outcome) :
      ((xs.flatMap g).map f).sum = (xs.map (fun a => ((g a).map f).sum)).sum := by
    induction xs <;> simp [*]
  rw [cells,trim,flat,maprange]
  apply sum_congr rfl
  intro a _
  rw [List.map_map,maprange]
  rfl

def vector (b : Prices) (s : State) (t l i : ℕ) (high : Bool) (o : Outcome) (j : ℕ) :=
  atEnd b (Mix.next s t l o) high (ChainActive.lane i (t+l) j)

theorem one_charge (b : Prices) (s : State) (t l i : ℕ) (high : Bool) (o : Outcome) :
    Cell.charge (material b s t l high o) i =
      ∑ j ∈ range 13, fieldAt 160 o.raw j * vector b s t l i high o j := by
  rw [sum_range_succ' (n:=12),add_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  by_cases h : i=0
  · simp only [Cell.charge,h,if_true,Cell.mass_eq,Cell.fixed,Cell.coeff,Cell.rawValue,
      material,vector,atEnd,ChainActive.lane,one_mul,add_mul,sum_mul]
  · simp only [Cell.charge,h,if_false,Cell.fixed,Cell.coeff,Cell.rawValue,
      material,vector,atEnd,ChainActive.lane,one_mul]

theorem cell_total (b : Prices) (s : State) (t l i : ℕ) (high : Bool)
    (os : List Outcome) :
    Cell.total (os.map (material b s t l high)) i =
      (os.map (fun o => ∑ j ∈ range 13, fieldAt 160 o.raw j * vector b s t l i high o j)).sum := by
  induction os <;> simp only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,
    Cell.total,one_charge, *]

#print axioms move
#print axioms one_charge
#print axioms cell_total
end Uniform2754.ChainCompact.End
