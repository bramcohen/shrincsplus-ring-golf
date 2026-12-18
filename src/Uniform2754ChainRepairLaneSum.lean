import Uniform2754ChainRepairLaneCharge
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
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def directSum (A K : Finset (Fin n)) (f : StatePrice) :=
  ∑ r∈incomingRuns A K, shares A r * f (final r).card (openMask A r)

theorem peel (h : K⊆insert i A) (a : i∉A) (f : StatePrice) :
    directSum (insert i A) K f =
      directSum A (K.erase i) (byRuns (decide (i∉K)) f) := by
  unfold directSum
  rw [expand h a]
  refine sum_congr rfl fun r m => ?_
  rw [←laneSum,mul_sum]
  refine sum_congr rfl fun z v => ?_
  have eq : shares (insert i A) (Function.update r i z)=directMass z 1 * shares A r := by
    rw [shares,prod_insert a,Function.update_self,shares]
    refine congrArg (_ * ·) (prod_congr rfl fun j e => ?_)
    rw [Function.update_of_ne (show j≠i from fun b => a (b ▸ e))]
  rw [eq,atInsert a (mem_filter.mp m).1 (List.mem_toFinset.mp v) f]
  ring

theorem emptySum (f : StatePrice) : directSum (∅ : Finset (Fin n)) ∅ f=f 0 univ := by
  have no : incomingRuns (∅ : Finset (Fin n)) ∅={fun _ => Run.dark} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun a => funext fun i => out a (notMem_empty _),?_⟩
    rintro rfl
    exact complete (Subset.refl _) (by simp) (fun _ _ => rfl)
  have e : openMask (∅ : Finset (Fin n)) (fun _ => .dark)=univ := by
    ext i
    simp [openMask,uncovered,BlockCut.Correction.misses]
  rw [directSum,no,sum_singleton,e,shares,prod_empty,one_mul]
  simp [final,Run.atSlot,Reentry.Event.live]

theorem bySize (op : Bool → StatePrice → StatePrice)
    (F : Finset (Fin n) → Finset (Fin n) → StatePrice → ℚ)
    (nilF : ∀ f,F ∅ ∅ f=f 0 univ)
    (pop : ∀ {i : Fin n} {A K : Finset (Fin n)},K⊆insert i A → i∉A → ∀ f,
      F (insert i A) K f=F A (K.erase i) (op (decide (i∉K)) f))
    (h : K⊆A) (f : StatePrice) :
    F A K f=many op f K.card (A.card-K.card) 0 univ := by
  induction A using Finset.strongInductionOn generalizing K f with
  | _ A ih =>
    by_cases e : A=K
    · subst K
      rcases A.eq_empty_or_nonempty with rfl|⟨i,m⟩
      · exact nilF f
      have j := pop (K:=A) (A:=A.erase i) (i:=i) (by rw [insert_erase m])
        (notMem_erase i A) f
      rw [insert_erase m,ih _ (erase_ssubset m) (Subset.refl _)] at j
      rw [j,many,many,Nat.sub_self,Nat.sub_self,show decide (i∉A)=false from
        decide_eq_false (not_not.mpr m)]
      simp only [Function.iterate_zero,id_eq]
      conv_rhs => rw [←card_erase_add_one m,Function.iterate_succ_apply]
    obtain ⟨i,m,b⟩ := exists_of_ssubset (show K⊂A from ⟨h,fun k => e (Subset.antisymm k h)⟩)
    have sub : K⊆A.erase i := by
      intro j v
      exact mem_erase.mpr ⟨fun u => b (u ▸ v),h v⟩
    have j := pop (K:=K) (A:=A.erase i) (i:=i) (by rw [insert_erase m];exact h)
      (notMem_erase i A) f
    rw [insert_erase m,erase_eq_of_notMem b,decide_eq_true b,ih _ (erase_ssubset m) sub] at j
    have card : A.card-K.card = (A.erase i).card-K.card+1 := by
      have := card_le_card sub
      have := card_erase_add_one m
      omega
    rw [j,many,many,card,Function.iterate_succ_apply]
theorem counted (h : K⊆A) (f : StatePrice) :
    directSum A K f=many byRuns f K.card (A.card-K.card) 0 univ :=
  bySize byRuns directSum emptySum (fun {_ _ _} => peel) h f
#print axioms counted
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

