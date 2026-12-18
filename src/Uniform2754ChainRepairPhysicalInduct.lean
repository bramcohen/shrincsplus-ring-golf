import Uniform2754ChainRepairPhysicalFold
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
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

def blankLeg (n : ℕ) : Leg n := ⟨fun _ => .dark,[],[],fun _ => .none⟩

def recurring (g q f : ℕ) (M : Policies) (F : ℕ → Lanes n → ℚ) (bs : List ℕ) :=
  ∀ d∈bs,∀ a : Lanes n,∀ U : Finset (Leg n),
    (∀ u∈U,u.source g d=a ∧ u.valid g q f d M) →
      (∑ u∈U,u.cost g d * F (d+4) u.next) ≤ F d a

theorem sweep {I : Type} (z : I → Lanes n) (B : I → ℚ)
    {F : ℕ → Lanes n → ℚ} (base : ∀ l,0 ≤ F 36 l)
    (atEnd : ∀ i,B i ≤ F 36 (z i))
    (dates : calendar s bs) (step : recurring g q f M F bs)
    (a : Lanes n) (paths : I → List (Leg n)) (S : Finset I)
    (ok : ∀ i∈S,chainOK g q f M (z i) bs (paths i) a)
    (inj : ∀ i∈S,∀ j∈S,z i=z j → paths i=paths j → i=j) :
    ∑ i∈S,chainCost g bs (paths i)*B i ≤ F s a := by
  induction bs generalizing s a paths S with
  | nil =>
    have trivial (i) (hi : i∈S) : paths i=[] ∧ a=z i := by
      have h := ok i hi
      cases k : paths i with
      | nil => exact ⟨rfl,by rw [k] at h;exact h⟩
      | cons => simp [k,chainOK] at h
    rw [calendar] at dates
    subst s
    rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
    · rw [e,sum_empty];exact base _
    have k := trivial i hi
    rw [sum_eq_single_of_mem i hi, k.1, chainCost, one_mul, k.2]
    · exact atEnd _
    intro j hj ne
    obtain ⟨p,q⟩ := trivial j hj
    exact False.elim (ne (inj j hj i hi (q.symm.trans k.2) (p.trans k.1.symm)))
  | cons d ds ih =>
    obtain ⟨rfl,stop,tail⟩ := dates
    let head := fun i => (paths i).headD (blankLeg n)
    let U := S.image head
    have parts (i) (hi : i∈S) :
        paths i=head i::(paths i).tail ∧ (head i).source g d=a ∧
          (head i).valid g q f d M ∧ chainOK g q f M (z i) ds (paths i).tail (head i).next := by
      have h := ok i hi
      unfold head
      cases k : paths i with
      | nil => simp [k,chainOK] at h
      | cons y ys => rw [k] at h;exact ⟨rfl,h⟩
    have valid (u) (hu : u∈U) : u.source g d=a ∧ u.valid g q f d M := by
      obtain ⟨i,m,rfl⟩ := mem_image.mp hu
      exact ⟨(parts i m).2.1,(parts i m).2.2.1⟩
    refine le_trans ?_ (step d List.mem_cons_self a U valid)
    rw [←sum_fiberwise_of_maps_to (show ∀ i∈S,head i∈U from fun i hi => mem_image_of_mem head hi)]
    apply sum_le_sum
    intro u hu
    have more : recurring g q f M F ds := fun j hj => step j (List.mem_cons_of_mem _ hj)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih tail more u.next (fun i => (paths i).tail)
      (S.filter (fun i => head i=u)) ?_ ?_) (Leg.costNN ..))
    · rw [mul_sum]
      refine le_of_eq (sum_congr rfl ?_)
      intro i hi
      obtain ⟨m,j⟩ := mem_filter.mp hi
      conv_lhs => rw [(parts i m).1,chainCost,j,mul_assoc]
    · intro i hi
      obtain ⟨m,j⟩ := mem_filter.mp hi
      rw [←j];exact (parts i m).2.2.2
    intro i hi j hj r eq
    obtain ⟨mi,ei⟩ := mem_filter.mp hi
    obtain ⟨mj,ej⟩ := mem_filter.mp hj
    apply inj i mi j mj r
    exact (parts i mi).1.trans ((congrArg₂ List.cons (ei.trans ej.symm) eq).trans (parts j mj).1.symm)

#print axioms sweep
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

