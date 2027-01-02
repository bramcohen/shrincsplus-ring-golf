import Uniform2754ChainRepairReserve
import Uniform2754ChainRepairSheet
import Uniform2754ChainRepairRoster
import Uniform2754ChainRepairRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {A U : Finset (Fin n)} {r : Fin n → Run} {E : ℕ → ℕ → ℚ}
    {Y : Wide.Repair.Offer (Fin n)}

theorem boundedReserve (s : ℕ) (h : covers n E) (m : r∈traces A)
    (d : Disjoint A (marksOf Y)) (u : A ∪ marksOf Y ⊆ U)
    (D : Finset (Finset (Fin n))) (ok : ∀ T∈D,T ∪ (A ∪ marksOf Y)=U) :
    (∑ T∈D,floorCost s Y r T * terminalFee T (final r) E) ≤
    shares A r * backstop s A.card (final r).card U.card Y E := by
  let P := D.filter (fun T => final r ⊆ T)
  let f (T : Finset (Fin n)) := (T ∩ marksOf Y,T ∩ (A \ final r))
  let g (b : Finset (Fin n) × Finset (Fin n)) := joinSet U A (marksOf Y) (final r) b.1 b.2
  let cost (T) := floorCost s Y r T * terminalFee T (final r) E
  have keep : (∑ T∈D,cost T)=∑ T∈P,cost T := by
    apply Eq.symm
    refine sum_subset (filter_subset _ _) ?_
    intro T t a
    have b : ¬final r⊆T := fun p => a (mem_filter.mpr ⟨t,p⟩)
    simp only [cost,terminalFee,if_neg b,mul_zero]
  have e (T) (t : T∈P) : T=g (f T) :=
    cohort (mem_filter.mp t).2 (ok _ (mem_filter.mp t).1)
  have inj : Set.InjOn f ↑P := fun T v W w z =>
    (e T v).trans ((congrArg g z).trans (e W w).symm)
  have sub : P.image f ⊆ (marksOf Y).powerset ×ˢ (A \ final r).powerset := by
    intro b m
    obtain ⟨T,_,rfl⟩ := mem_image.mp m
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  refine le_trans ?_ (fullReserve s h m d u)
  calc
    _ = ∑ b∈P.image f,cost (g b) := by
      rw [sum_image inj,keep]
      exact sum_congr rfl fun T a => congrArg cost (e T a)
    _ ≤ ∑ b∈(marksOf Y).powerset ×ˢ (A \ final r).powerset,cost (g b) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
        mul_nonneg (costLow _ _ _ _) (terminalNN h _ _)
    _ = _ := sum_product _ _ _
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {A U K : Finset (Fin n)} {q z : ℕ} {E O : ℕ → ℕ → ℚ}
    {Y : Wide.Repair.Offer (Fin n)}
abbrev Docket (n : ℕ) := Finset (Fin n) × Wide.Repair.Offer (Fin n)
def Sheet.docket (x : Sheet n) : Docket n := (x.A,x.Y)

def runMenu (q z s : ℕ) (v : DrawRanks n) (A K : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) :=
  (menu q z s v A Y).filter (fun r => ∀ k, some K=some k → k=first r)

def docketPrice (q z s N : ℕ) (K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) (x : Docket n) :=
  avg (fun v => ∑ r∈runMenu q z s v x.1 K x.2,shares x.1 r *
    backstop s x.1.card (final r).card N x.2 E) *
  Wide.Repair.quote s q z x.1.card x.2

def ready (q z n s : ℕ) (E O : ℕ → ℕ → ℚ) :=
  ∀ U K : Finset (Fin n),∀ D : Finset (Docket n),(∀ x∈D,x.1 ∪ marksOf x.2 ⊆ U) →
    (∑ x∈D,docketPrice q z s U.card K E x) ≤ terminalFee U K O

theorem docketSum (h : covers n E) (D : Finset (Finset (Fin n)))
    (ok : ∀ T∈D,T ∪ (A ∪ marksOf Y)=U) (u : A ∪ marksOf Y ⊆ U) :
    (∑ T∈D,(Sheet.mk A Y T).fare s q z (some K) E) ≤
      docketPrice q z s U.card K E (A,Y) := by
  simp only [Sheet.fare,Sheet.fee]
  rw [←sum_mul,←avgLinear D (fun T => (Sheet.mk A Y T).playLine s q z (some K) E)]
  apply mul_le_mul_of_nonneg_right _ (quoteZero _ _ _ _ _)
  apply avgMono
  intro v
  simp only [Sheet.playLine]
  rw [sum_comm]
  apply sum_le_sum
  intro r m
  obtain ⟨t,l⟩ := mem_filter.mp (mem_filter.mp m).1
  exact boundedReserve _ h t l.distinct.2 u D ok

theorem docketPush (h : covers n E) (R : Finset (Sheet n)) (x : Docket n)
    (a : ∀ p∈R,p.docket=x) (ok : ∀ p∈R,p.support=U) (u : x.1 ∪ marksOf x.2 ⊆ U) :
    (∑ p∈R,p.fare s q z (some K) E) ≤ docketPrice q z s U.card K E x := by
  have eq (p) (e : p∈R) : p=Sheet.mk x.1 x.2 p.T := by rw [←a p e];rfl
  have inj : Set.InjOn (Sheet.T (n:=n)) ↑R := by
    intro p i r j b
    exact (eq p i).trans ((congrArg (Sheet.mk x.1 x.2) b).trans (eq r j).symm)
  have k := docketSum (s:=s) (q:=q) (z:=z) (K:=K) h (R.image Sheet.T) (by
    intro T m
    obtain ⟨p,e,rfl⟩ := mem_image.mp m
    rw [←a p e]
    exact ok p e) u
  rw [sum_image inj] at k
  refine le_trans (le_of_eq ?_) k
  exact sum_congr rfl fun p e => congrArg (fun y : Sheet n => y.fare s q z (some K) E) (eq p e)

theorem fixedReady (h : covers n E) (m : ready q z n s E O) : fixed q z n s E O := by
  intro U K R ok
  have good (x : Docket n) (e : x∈R.image Sheet.docket) : x.1 ∪ marksOf x.2 ⊆ U := by
    obtain ⟨p,v,rfl⟩ := mem_image.mp e
    rw [←ok p v]
    exact subset_union_right
  rw [←sum_fiberwise_of_maps_to (show ∀ p∈R,p.docket∈R.image Sheet.docket from
    fun p e => mem_image_of_mem Sheet.docket e)]
  refine le_trans ?_ (m U K _ good)
  exact sum_le_sum fun x e => docketPush h _ x (fun _ g => (mem_filter.mp g).2)
    (fun _ g => ok _ (mem_filter.mp g).1) (good _ e)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open BlockCut BlockCut.Correction
open _root_.Uniform2754.Transition (charge uncovered started visitsBound)
open _root_.Uniform2754.Block (total)
variable {A : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {v : DrawRanks n}

def quad (s : ℕ) (z : Rank) := fun d : Fin 4 => digit z (s+d.val)
theorem quadSum (g : s=28 ∨ s=32) (z : Rank) : _root_.Uniform2754.Block.total (quad s z)=12 := by
  let j : Fin 11 := ⟨s/4,by omega⟩
  have eq : quad s z = Paths.vec j.val ((Paths.splitRanks z).1 j) := by
    funext d
    unfold quad digit
    rw [Paths.ordinaryAt _ _ j (by dsimp [j];omega),Paths.vec,
      show 4*j.val=s by dsimp [j];omega]
  rw [eq]
  exact Wide.Repair.wordSum _ (by dsimp [j];omega) _

theorem maskExact (s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (r : Fin n → Run) :
    (holes s v A r).toFinset = misses univ
      (exactAt (fun i : ↥A => r i.val) (fun i => quad s (v.2 i.val)) (quad s v.1)) := by
  ext d
  have z : d∈([0,1,2,3]:List (Fin 4)) := by fin_cases d <;> decide
  simp only [holes,List.mem_toFinset,List.mem_filter,z,true_and,decide_eq_true_eq,
    misses,mem_filter,mem_univ,exactAt,paysBid,quad,Subtype.exists,exists_prop]

theorem maskPrice (s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (r : Fin n → Run)
    (g : s=28 ∨ s=32) (f : Finset (Fin 4) → ℚ) :
    f (holes s v A r).toFinset ≤ _root_.Uniform2754.Transition.charge (uncovered (fun i : ↥A => r i.val))
      (started (fun i : ↥A => r i.val)) f := by
  rw [maskExact]
  exact visitsBound _ _ _ (fun _ => by rw [quadSum g,quadSum g]) _
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {A U K : Finset (Fin n)} {q z : ℕ} {E O : ℕ → ℕ → ℚ}
    {Y : Wide.Repair.Offer (Fin n)} {r : Fin n → Run}

abbrev Ask := ℕ → ℕ → ℕ → Finset (Fin 4) → ℚ
abbrev Supply := ℕ → ℕ → ℕ → ℚ

def holesFor (m : Finset (Fin 4)) := ([0,1,2,3] : List (Fin 4)).filter fun d => decide (d∈m)

theorem forHoles (s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (r : Fin n → Run) :
    holesFor (holes s v A r).toFinset = holes s v A r := by
  unfold holesFor holes
  apply List.filter_congr
  intro d m
  simp only [List.mem_toFinset,List.mem_filter,m,true_and,decide_eq_true_eq]

def tender (q z s N k : ℕ) (A : Finset (Fin n)) (m : Finset (Fin 4))
    (E : ℕ → ℕ → ℚ) (Y : Wide.Repair.Offer (Fin n)) :=
  if Wide.Repair.schedule s q z (holesFor m) A Y then
    backstop s A.card k N Y E * Wide.Repair.quote s q z A.card Y
  else 0

def acceptsAsks (q z n s : ℕ) (E : ℕ → ℕ → ℚ) (P : Ask) :=
  ∀ U A : Finset (Fin n), A⊆U → ∀ k≤A.card, ∀ m,∀ D : Finset (Wide.Repair.Offer (Fin n)),
    (∀ Y∈D,marksOf Y⊆U) → (∑ Y∈D,tender q z s U.card k A m E Y) ≤ P U.card A.card k m

def incomingRuns (A K : Finset (Fin n)) := (traces A).filter fun r => first r=K

def proposal (s N : ℕ) (A K : Finset (Fin n)) (P : Ask) :=
  avg (fun v => ∑ r∈incomingRuns A K,
    shares A r * P N A.card (final r).card (holes s v A r).toFinset)

def acceptsRuns (n s : ℕ) (P : Ask) (G : Supply) :=
  ∀ U A K : Finset (Fin n),K⊆A → A⊆U → proposal s U.card A K P ≤ G U.card K.card (A.card-K.card)

theorem tenderPrice (q z s N : ℕ) (A K : Finset (Fin n))
    (E : ℕ → ℕ → ℚ) (Y : Wide.Repair.Offer (Fin n)) :
    docketPrice q z s N K E (A,Y) = avg (fun v => ∑ r∈incomingRuns A K,
      shares A r * tender q z s N (final r).card A (holes s v A r).toFinset E Y) := by
  have scale {I : Type} [Fintype I] (f : I → ℚ) (d : ℚ) :
      avg f * d=avg (fun a => f a * d) := by rw [avg,avg,←sum_mul];ring
  rw [docketPrice,scale]
  apply congrArg avg
  funext v
  simp only [runMenu,menu,incomingRuns,filter_filter,sum_mul,sum_filter,tender,forHoles]
  apply sum_congr rfl
  intro r _
  by_cases b : first r=K
  · subst K
    simp [mul_assoc]
  have p : ¬(∀ k,some K=some k → k=first r) := fun h => b (h K rfl).symm
  simp [b,p,Ne.symm b]

theorem tenderBound {P : Ask} (p : acceptsAsks q z n s E P)
    (D : Finset (Wide.Repair.Offer (Fin n))) (a : A⊆U) (u : ∀ Y∈D,marksOf Y⊆U) :
    (∑ Y∈D,docketPrice q z s U.card K E (A,Y)) ≤ proposal s U.card A K P := by
  simp_rw [tenderPrice]
  rw [←avgLinear D (fun Y v => ∑ r∈incomingRuns A K,
    shares A r * tender q z s U.card (final r).card A (holes s v A r).toFinset E Y)]
  apply avgMono
  intro v
  rw [sum_comm]
  apply sum_le_sum
  intro r m
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (p U A a _ (card_le_card (bothTraced (mem_filter.mp m).1).2)
    _ D u) (sharesNN A r)
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
