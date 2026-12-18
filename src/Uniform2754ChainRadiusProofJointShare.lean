import Uniform2754ChainRadiusProofJointContract
import Uniform2754ChainRadiusProofJointLedger
import Uniform2754ChainRadiusProofJointHistory
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

def neutral (n : ℕ) (d : Fin 4) (s μ b A p t j : ℕ) :=
  adjust (if μ=0 then 2 else 4)
    (compressed n d s μ b A (fun _ => 0) (coords p t) j)

theorem neutralPlug (n : ℕ) (d : Fin 4) (s μ b A p t j : ℕ) (freq : Code → ℕ)
    (eb : mass freq (fun _ => 1)=b) (ea : mass freq (fun c => c.2.2.2)=A)
    (cs : List Assignment.Block) :
    plug (shell n d freq s μ p t j) cs = plug (neutral n d s μ b A p t j) cs := by
  subst b A
  rfl

def admissibleAges (b A p : ℕ) :=
  (range (p+1)).filter fun t => t ≤ A ∧ p+A ≤ b+t

theorem totalTerms (b A p : ℕ) (freq : Code → ℕ)
    (eb : mass freq (fun _ => 1)=b) (ea : mass freq (fun c => c.2.2.2)=A) :
    ages freq p = admissibleAges b A p := by
  have eq : stock freq ten .age = mass freq (fun c => c.2.2.2) := by simp [stock,feature,mass,ten]
  simp only [ages,eq,eb,ea,admissibleAges]

abbrev Table (n : ℕ) (d : Fin 4) (l : Mask) (s μ b A : ℕ) :=
  ∀ (v : Mask) (p t j : ℕ), Certificate (neutral n d s μ b A p t j) n d l v (program n d)

def tableDefault (n : ℕ) (d : Fin 4) (l : Mask) (s μ b A : ℕ) :
    Table n d l s μ b A :=
  fun v p t j => generic (neutral n d s μ b A p t j) n d l v (program n d)

def sharedTable (n u : ℕ) (d : Fin 4) (l : Mask) (s μ b A : ℕ)
    (M : Table n d l s μ b A) (p t : ℕ) : Channel :=
  fun a D k => ∑ v : Mask, ∑ j ∈ range (n+1),
    atRank t (fun y => rankPrice u v s p y j)
      (neutral n d s μ b A p t j).ctx n (M v p t j).left (M v p t j).right a D k

def lookup (b A : ℕ) (freq : Code → ℕ) (Y : ℕ → ℕ → Channel) :=
  ∑ p ∈ range (min 25 b+1), ∑ t ∈ admissibleAges b A p,
    dotCost (b-p) (lots freq (p-t) t) (Y p t)

theorem shareTable {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (u : ℕ) (l : Mask) (s μ b A : ℕ)
    (eb : mass freq (fun _ => 1)=b) (ea : mass freq (fun c => c.2.2.2)=A)
    (lim : s+b ≤ n) (M : Table n d l s μ b A) :
    histTotal n u d l freq s μ = lookup b A freq (sharedTable n u d l s μ b A M) := by
  rw [histBlendEq n u d l freq s μ (by omega),histBlend,totals,eb,lookup,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [totalTerms b A p freq eb ea,sum_comm]
  refine sum_congr rfl fun t ht => ?_
  let Y := fun v j => atRank t (fun y => rankPrice u v s p y j)
    (neutral n d s μ b A p t j).ctx n (M v p t j).left (M v p t j).right
  let F := lots freq (p-t) t
  unfold sharedTable
  rw [←dotSum univ (b-p) F (fun v a D k => ∑ j ∈ range (n+1),Y v j a D k)]
  refine sum_congr rfl fun v _ => ?_
  rw [←dotSum (range (n+1)) (b-p) F (Y v)]
  refine sum_congr rfl fun j _ => ?_
  have ph := mem_range.mp hp
  unfold admissibleAges at ht
  have th := mem_range.mp (mem_filter.mp ht).1
  have size : (neutral n d s μ b A p t j).ctx.common+(neutral n d s μ b A p t j).ctx.extra ≤ n := by
    simp only [neutral,adjust,compressed,coords]
    omega
  simp only [neutralPlug n d s μ b A p t j freq eb ea]
  rw [numberEq P hn (p-t) t _ (by omega) (by omega) _ _ _ _ size (M v p t j),dotPrice]
  rfl

#print axioms shareTable
end Joint

namespace Joint

abbrev Tables (n : ℕ) (d : Fin 4) (b A : ℕ) :=
  ∀ (l : Mask) (s μ : ℕ),Table n d l s μ b A

def forAll (n : ℕ) (d : Fin 4) (b A : ℕ) : Tables n d b A :=
  fun l s μ => tableDefault n d l s μ b A

def fromTables (n u : ℕ) (d : Fin 4) (b A : ℕ) (freq : Code → ℕ) (incoming : Bool)
    (c : ℕ) (M : Tables n d b A) : Stack :=
  fun l _ s =>
    let f := (Partial.due incoming d l).card
    if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then
      max 0 ((range (min f (n-s-b-f)+1)).sup' (by simp) (fun j =>
        lookup b A freq (sharedTable n u d l s (f+j) b A (M l s (f+j)))))
    else 0

theorem exactly {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (u : ℕ) (incoming : Bool) (M : Tables n d (n-w.k-E-L) w.x) :
    tightQuote n u d freq incoming (E+L) =
      fromTables n u d (n-w.k-E-L) w.x freq incoming (E+L) M := by
  have eb : mass freq (fun _ => 1) = n-w.k-E-L := by have := P.count; omega
  have ea : mass freq (fun c => c.2.2.2) = w.x := by
    rw [←P.hot,tierSize]
    simp [mass,ten,tier]
  funext l a s
  unfold tightQuote fromTables
  dsimp only
  simp only [eb]
  split
  · rename_i h
    have eq (μ : ℕ) := shareTable P hn u l s μ _ _ eb ea (by omega) (M l s μ)
    simp only [eq]
  rfl

#print axioms exactly
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
