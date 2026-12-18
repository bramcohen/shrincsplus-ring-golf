import Uniform2754ChainRepairFold
import Uniform2754ChainRepairOpen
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


namespace Coins

variable {E O H : ℕ → ℕ → ℚ} {q z : ℕ} {C : ℕ → ℚ}
theorem twoSheets (f : fixed q z n 32 E O) (g : looseStart q z n 28 O C) :
    normal q z n 28 C E := by
  intro U R h
  have map : ∀ p∈R,front p∈R.image front := fun p e => mem_image_of_mem front e
  rw [←sum_fiberwise_of_maps_to map]
  refine le_trans ?_ (g U (R.image front) ?_)
  · exact sum_le_sum fun x _ => Sheet.folded f x _ (fun _ hp => (mem_filter.mp hp).2)
  intro x m
  obtain ⟨p,e,rfl⟩ := mem_image.mp m
  exact h p e

theorem oneSheet (g : looseStart q z n 32 E C) : normal q z n 32 C E := by
  intro U R h
  let S := R.filter (fun p => p.A=∅ ∧ p.ys.1=[])
  have eq (p : Roles n) :
      avg (ordinaryCharge q z 32 E p) * p.fee q z 32 =
      if p.A=∅ ∧ p.ys.1=[] then (back p).fare 32 q z none E else 0 := by
    unfold ordinaryCharge
    by_cases l : p.A=∅ ∧ p.ys.1=[]
    · simp only [Roles.fee,if_pos l,if_neg (by decide : (32:ℕ)≠28),one_mul]
      rfl
    simp [avg,l]
  rw [sum_congr rfl (fun p _ => eq p),←sum_filter]
  have u := g U (S.image back) (by
    intro y m
    obtain ⟨p,e,rfl⟩ := mem_image.mp m
    obtain ⟨b,d,t⟩ := mem_filter.mp e
    rw [←h p b]
    simp only [Roles.support,d,t,marksOf,List.flatten_nil,List.map_nil,List.toFinset_nil,
      union_empty]
    rfl)
  have inj : Set.InjOn (back (n:=n)) ↑S := by
    intro p a r b e
    obtain ⟨_,i,j⟩ := mem_filter.mp a
    obtain ⟨_,l,m⟩ := mem_filter.mp b
    refine fromBoth ?_ e
    unfold front
    rw [i,j,l,m]
    exact congrArg (fun x => (⟨∅,[],x.support⟩ : Sheet n)) e
  rw [sum_image inj] at u
  exact u

theorem stack28 (m : correct n E) (f : fixed q z n 32 E O) (g : fixed q z n 28 O H)
    (c : ∀ i≤n,allocate H i≤C i * i.factorial) : Plan.repairedCeiling q z n k 28 C :=
  normalCeiling (Or.inl rfl) m (twoSheets f (fixedStart g c))

theorem stack32 (m : correct n E) (f : fixed q z n 32 E O)
    (c : ∀ i≤n,allocate O i≤C i * i.factorial) : Plan.repairedCeiling q z n k 32 C :=
  normalCeiling (Or.inr rfl) m (oneSheet (fixedStart f c))
#print axioms stack28
#print axioms stack32
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

