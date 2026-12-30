import Uniform2752InteriorJointGuard

/-! Every order of the canonical guard has strict OR growth. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Contacts.GuardMask
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def score {H : Type} (m : H → ℕ) : ℕ → List H → ℕ
  | i, [] => if i = 15 then 1 else 0
  | i, x :: xs => if (i ||| m x) = i then 0 else score m (i ||| m x) xs

variable {H : Type} [Fintype H] [DecidableEq H] (a : H → Contacts.End) (b : Contacts.End)

theorem joinMask (C l : List H) :
    union a b (C ++ l) = (union a b C ||| union a b l) := by
  induction C with
  | nil => simp [union]
  | cons x C ih =>
    change (mask (a x) b ||| union a b (C ++ l)) = ((mask (a x) b ||| union a b C) ||| _)
    rw [ih,Nat.or_assoc]

theorem leastScore (C l : List H) (full : union a b (C ++ l) = 15)
    (least : ∀ v : List H, (∀ x ∈ v, x ∈ l) → union a b (C ++ v) = 15 →
      l.length ≤ v.length) :
    score (fun x => mask (a x) b) (union a b C) l = 1 := by
  induction l generalizing C with
  | nil =>
    rw [List.append_nil] at full
    simp [score,full]
  | cons x l ih =>
    have grow : (union a b C ||| mask (a x) b) ≠ union a b C := by
      intro eq
      have short : union a b (C ++ l) = 15 := by
        rw [joinMask] at full ⊢
        change (union a b C ||| (mask (a x) b ||| union a b l)) = 15 at full
        rwa [← Nat.or_assoc,eq] at full
      have := least l (fun _ h => List.mem_cons_of_mem _ h) short
      simp only [List.length_cons] at this; omega
    have next : union a b (C ++ [x]) = (union a b C ||| mask (a x) b) := by
      rw [joinMask]
      simp [union]
    rw [score,if_neg grow,← next]
    apply ih
    · simpa only [List.append_assoc,List.singleton_append] using full
    intro v sub done
    have bound := least (x :: v) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub t h))
      (by simpa only [List.append_assoc,List.singleton_append] using done)
    simpa using bound

theorem guardGrowth {C : List H} (g : Contacts.Guard a b) (x : InjTuple 4 H)
    (paid : orderMass (guardMin a b C) x ≠ 0) :
    score (fun t => mask (a t) b) (union a b C) x.toList = 1 := by
  have inSet := (guardMin_card a b (C := C) g).1
  obtain ⟨_,least⟩ := guardMin_spec a b ⟨_,inSet⟩
  obtain ⟨out,full⟩ := (mem_filter.mp inSet).2
  have data : x.1.val = (guardMin a b C).card ∧ ∀ i, x.2.1 i ∈ guardMin a b C := by
    by_contra no
    exact paid (by rw [orderMass,if_neg no])
  have sub : ∀ t ∈ x.toList, t ∈ guardMin a b C := by
    intro t ht
    rw [InjTuple.toList,List.mem_ofFn] at ht
    obtain ⟨i,rfl⟩ := ht
    exact data.2 i
  have len : x.toList.length = (guardMin a b C).card := by
    simpa [InjTuple.toList] using data.1
  have same : x.toList.toFinset = guardMin a b C := by
    apply eq_of_subset_of_card_le (fun t h => sub t (List.mem_toFinset.mp h))
    rw [List.toFinset_card_of_nodup x.nodup,len]
  apply leastScore
  · rw [← same] at full
    exact (union_perm a b (List.Perm.append_left C (List.toFinset_toList x.nodup))).symm.trans full
  intro v incl done
  have mem : v.toFinset ∈ guardSets a b C := by
    refine mem_filter.mpr ⟨mem_univ _,fun t ht => out t (sub t (incl t (List.mem_toFinset.mp ht))),?_⟩
    rw [union_eq_15] at done ⊢
    simpa only [List.mem_append,mem_toList,List.mem_toFinset] using done
  rw [len]
  exact (least _ mem).trans (List.toFinset_card_le _)

#print axioms joinMask
#print axioms leastScore
#print axioms guardGrowth
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
