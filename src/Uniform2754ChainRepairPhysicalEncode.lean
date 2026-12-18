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

theorem routeLaw {ys : Atlas (Fin n)} {w : Lanes n}
    (k : compatible g m X z bs us) (l : compatible g m' Y w bs ys)
    (e : blocksOf g m X z bs us=blocksOf g m' Y w bs ys) :
    us=ys ∧ (∀ d∈bs,m d=m' d ∧ ∀ i,X i d=Y i d) := by
  induction bs generalizing us ys with
  | nil =>
    cases us <;> cases ys <;> simp [compatible] at *
  | cons d ds ih =>
    cases us with
    | nil => simp [compatible] at k
    | cons x xs =>
      cases ys with
      | nil => simp [compatible] at l
      | cons y ys =>
        rw [blocksOf,blocksOf] at e
        obtain ⟨h,a⟩ := List.cons.inj e
        obtain ⟨b,t⟩ := ih k.2 l.2 a
        have r : x=y := congrArg Leg.row h
        exact ⟨by rw [b,r],List.forall_mem_cons.mpr ⟨⟨congrArg Leg.mask h,
          fun i => congrFun (congrArg Leg.run h) i⟩,t⟩⟩

theorem codeUnique {u' : Archive n} {v' : DrawRanks n} {z' : Lanes n}
    (e : blocksOf g u.masks u.tracks z bs u.rows=blocksOf g u'.masks u'.tracks z' bs u'.rows)
    (p : u.form bs g q f M z v) (r : u'.form bs g q f M z' v')
    (k : compatible g u.masks u.tracks z bs u.rows)
    (l : compatible g u'.masks u'.tracks z' bs u'.rows) : u=u' := by
  obtain ⟨rows,j⟩ := routeLaw k l e
  have masks : u.masks=u'.masks := by
    funext d
    by_cases b : d∈bs
    · exact (j d b).1
    rw [p.1,r.1,fullMask,fullMask,if_neg b,if_neg b]
  have tr : u.tracks=u'.tracks := by
    funext i d
    by_cases b : d∈bs
    · exact (j d b).2 i
    exact ((p.2.1 d).2 b i).trans ((r.2.1 d).2 b i).symm
  cases u;cases u';congr

theorem routed
    (p : skeleton g q f m X z M bs us)
    (k : compatible g m X z bs us) (dates : calendar s bs)
    (form : ∀ d∈bs,m d=holes d v (participants fun i => X i d) (fun i => X i d) ∧
      (fun i => X i d)∈traces (participants fun i => X i d)) :
    chainOK g q f M z bs (blocksOf g m X z bs us) (backward g m X z bs us) := by
  induction bs generalizing s us with
  | nil => cases us <;> first | rfl | simp [compatible] at k
  | cons d ds ih =>
    cases us with
    | nil => simp [compatible] at k
    | cons y ys =>
      refine ⟨rfl,⟨(form d List.mem_cons_self).2,p.1.1,p.1.2,k.1,?_⟩,
        ih p.2 k.2 dates.2.2 (fun i hi => form i (List.mem_cons_of_mem _ hi))⟩
      obtain ⟨j,key⟩ := aligned dates d List.mem_cons_self
      refine ⟨j,key.symm,rankRow (symbols v) j,?_⟩
      exact (form d List.mem_cons_self).1.trans (by rw [key,rowEq])

#print axioms routed
#print axioms codeUnique
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

