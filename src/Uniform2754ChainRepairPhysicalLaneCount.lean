import Uniform2754HighSourceRollingBlock
import Uniform2754ChainRepairPhysicalPoolRule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open Rolling
variable {I : Type} [Fintype I]
def census (p : I → Lane) : Census :=
  ⟨∑ i,takeBit (p i=.centered),∑ i,takeBit (p i=.a),∑ i,takeBit (p i=.b),
   ∑ i,takeBit (p i=.c),∑ i,takeBit (p i=.d)⟩

def summarize (u : I → Operation) (p : I → Lane) (a b : ℚ) : Rolling.Block :=
  ⟨∑ i,takeBit ((u i).starts=true),∑ i,takeBit ((u i).fresh=true),∑ i,takeBit ((u i).finishes=true),
   ∑ i,takeBit ((u i).tags=true),∑ i,takeBit (u i=.early),∑ i,(u i).linked (p i),a,b⟩

def taken (u : I → Operation) (p : I → Lane) (y : Lane) := ∑ i,(u i).skipBit (p i) y

def shift (u : I → Operation) (p : I → Lane) (last : Bool) := fun i => (u i).advances last (p i)

theorem changedCounts (x : Rolling.Block) (p z : Census) (j l : ℕ)
    (last : Bool) (v : x.valid) (m : Rolling.admissible x p j l)
    (k : z.centers=x.k)
    (a : z.a=x.fresh+x.early)
    (b : z.b+x.early+(if last then j else 0)=x.marks+p.a+(if last then p.b else 0))
    (c : z.c+(if last then 0 else j)=(if last then 0 else p.b))
    (d : z.d+l=p.c+p.d) : Rolling.changed last x p j l = z := by
  unfold Rolling.Block.valid at v
  unfold Rolling.admissible at m
  cases z
  dsimp only [Rolling.changed] at *
  cases last <;> simp only [Bool.false_eq_true,if_false,if_true] at b c ⊢ <;> congr 1 <;> omega

theorem aggregate (u : I → Operation) (p : I → Lane) (last : Bool)
    (h : ∀ i,(u i).agrees (p i)) {a b : ℚ} (ha : 0≤a) (hb : 0≤b) :
    let x := summarize u p a b
    let j := taken u p .b
    let w := taken u p .c + taken u p .d
    x.valid ∧ Rolling.admissible x (census p) j w ∧
    Rolling.changed last x (census p) j w = census (shift u p last) := by
  have l (i) := laws (u i) (p i) (h i)
  have h0 := sum_congr rfl (fun i (_ : i∈(univ : Finset I)) => (l i).1)
  have h1 := sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset I)) => (l i).2.1)
  have h2 := sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset I)) => (l i).2.2.1)
  have h3 := sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset I)) => (l i).2.2.2.1)
  have h4 := sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset I)) => (l i).2.2.2.2.1)
  have h5 := sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset I)) => (l i).2.2.2.2.2.1)
  have h6 := sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset I)) => (l i).2.2.2.2.2.2.1)
  have h7 := sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset I)) => (l i).2.2.2.2.2.2.2.1)
  have f0 := sum_congr rfl (fun i (_ : i∈(univ : Finset I)) => ((l i).2.2.2.2.2.2.2.2 last).1)
  have f1 := sum_congr rfl (fun i (_ : i∈(univ : Finset I)) => ((l i).2.2.2.2.2.2.2.2 last).2.1)
  have f2 := sum_congr rfl (fun i (_ : i∈(univ : Finset I)) => ((l i).2.2.2.2.2.2.2.2 last).2.2.1)
  have f3 := sum_congr rfl (fun i (_ : i∈(univ : Finset I)) => ((l i).2.2.2.2.2.2.2.2 last).2.2.2.1)
  have f4 := sum_congr rfl (fun i (_ : i∈(univ : Finset I)) => ((l i).2.2.2.2.2.2.2.2 last).2.2.2.2)
  simp only [sum_add_distrib] at h2 h3 h4 h7
  dsimp only
  have v : (summarize u p a b).valid := ⟨h7,h6,h5,ha,hb⟩
  have m : Rolling.admissible (summarize u p a b) (census p) (taken u p .b)
      (taken u p .c+taken u p .d) := by
    refine ⟨h0,h1,h2,h3,?_⟩
    dsimp only [Rolling.Block.opened,Rolling.Block.departures,summarize,taken]
    omega
  refine ⟨v,m,changedCounts _ _ _ _ _ _ v m f0 ?_ ?_ ?_ ?_⟩
  · rw [sum_add_distrib] at f1;exact f1
  · cases last <;> simp only [Bool.false_eq_true,if_false,if_true,sum_add_distrib,sum_const_zero] at f2 ⊢ <;> exact f2
  · cases last <;> simp only [Bool.false_eq_true,if_false,if_true,sum_add_distrib,sum_const_zero] at f3 ⊢ <;> exact f3
  simp only [sum_add_distrib] at f4
  exact f4

#print axioms aggregate
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

