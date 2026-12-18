import Uniform2754ChainLateProofGeometry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def incomingPair (a : Schedule n j) (b : Fin 11) : Bool :=
  decide (0 < 4*b.val ∧ ∃ t : Fin j, t.val+1=4*b.val ∧ ∃ p, a t = .inr p)

theorem previousPair (a : Schedule n j) (b : Fin 11) (i : Fin 4)
    (h : i ∈ needMask (incomingPair a b) (doubles a b)) :
    ∃ t : Fin j, t.val+1=4*b.val+i.val ∧ ∃ p, a t = .inr p := by
  have m := (mem_filter.mp h).2
  split at m
  · rename_i z
    rw [z,add_zero]
    exact (of_decide_eq_true m).2
  · obtain ⟨_,ht,p,e⟩ := mem_filter.mp m
    exact ⟨⟨_,ht⟩,by simp;omega,p,e⟩

theorem livePair {a : Schedule n j} {y : Bucket n} {r : Fin n → ℕ}
    (g : pathPlan k x y r a) (b : Fin 11) (i : Fin 4)
    (h : i ∈ needMask (incomingPair a b) (doubles a b)) (o : Bool) :
    ∃ l : Fin n, 4*b.val+i.val < r l ∧
      (Event.path k (y l)).site (4*b.val+i.val) =
        Reentry.pairSite ((Event.path k x).site (4*b.val+i.val))
          ((Event.path k x).dir (4*b.val+i.val-1)) o := by
  obtain ⟨t,eq,p,e⟩ := previousPair a b i h
  have m := g.2.1 t
  rw [e,geometry] at m
  let bit := if o then !((Event.path k x).dir t.val) else (Event.path k x).dir t.val
  have f := (anchorSpec a (p bit)).2.1 _ (Logged.double t p bit e rfl)
  have bound := f.trans (g.1 (p bit)).1
  rw [← eq,Nat.add_sub_cancel]
  exact ⟨p bit,bound,prescribedSite (p:=Event.tapes k y) (h:=p bit) (w:=Event.path k x)
    (t:=t.val) (m bit).1 o (m bit).2⟩

theorem assignLive {a : Schedule n j} {y : Bucket n} {r : Fin n → ℕ}
    (g : pathPlan k x y r a) (b : Fin 11) :
    let d := needMask (incomingPair a b) (doubles a b)
    ∃ f : Labeling d (Fin n), ∀ w : ↥d × Bool,
      4*b.val+w.1.val.val < r (f w) ∧
      Reentry.Paired.assigned (Event.path k (y (f w))) (Event.path k x) (4*b.val) (some (w.1.val,w.2)) := by
  let d := needMask (incomingPair a b) (doubles a b)
  choose f hf using fun w : ↥d × Bool => livePair g b w.1.val w.1.property w.2
  have cert (w : ↥d × Bool) :
      Reentry.Paired.assigned (Event.path k (y (f w))) (Event.path k x) (4*b.val) (some (w.1.val,w.2)) := by
    obtain ⟨t,eq,_⟩ := previousPair a b w.1.val w.1.property
    exact ⟨by omega,(hf w).2⟩
  exact ⟨⟨f,distinctRoles (a:=fun l => Event.path k (y l)) (f:=f) cert⟩,
    fun w => ⟨(hf w).1,cert w⟩⟩
#print axioms assignLive
theorem pendingIff (a : Schedule n j) (b c : Fin 11) (h : c.val=b.val+1) :
    incomingPair a c = Reentry.Paired.pending (doubles a b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [incomingPair,Reentry.Paired.pending,decide_eq_true_eq,doubles,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨_,t,e,p,eq⟩
    have ht : 4*b.val+(3:Fin 4).val = t.val := by change 4*b.val+3=t.val;omega
    refine ⟨by omega,p,?_⟩
    rw [show (⟨4*b.val+(3:Fin 4).val,by omega⟩ : Fin j) = t from Fin.ext ht]
    exact eq
  · rintro ⟨ht,p,eq⟩
    exact ⟨by omega,⟨_,ht⟩,by change 4*b.val+3+1=4*c.val;omega,p,eq⟩

theorem pairCount {a : Schedule n j} {y : Bucket n} {r : Fin n → ℕ}
    (g : pathPlan k x y r a) (b : Fin 11) :
    (needMask (incomingPair a b) (doubles a b)).card * 2 ≤
      (univ.filter (fun i => 4*b.val < r i)).card := by
  let d := needMask (incomingPair a b) (doubles a b)
  obtain ⟨f,h⟩ := assignLive g b
  have sub : univ.image f ⊆ (univ.filter (fun i => 4*b.val < r i)) := by
    intro i m
    obtain ⟨w,_,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (Nat.le_add_right _ _) (h w).1⟩
  have ca := card_le_card sub
  rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_bool] at ca
  exact ca
#print axioms pairCount
#print axioms pendingIff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
