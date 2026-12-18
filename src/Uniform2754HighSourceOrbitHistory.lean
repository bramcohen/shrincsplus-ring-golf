import Uniform2754HighSourceOrbitDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ) {n : ℕ} {hn : 3 ≤ n} {hi : i<44}
    (x : Bucket 3) (b : Bucket n)

def eachVisit (lag : ℕ) (o : Owners (base s k y i) lag) :=
  ∀ j d, i+1+d≤44 → touch k y i (x j) d → ¬(realSeat j=.C ∧ d=s.b) →
    (o.plans j).rel.time.val ≤ i+1+d ∧
    ∀ z,o.future z → ∃ a,z j=some a ∧ ∀ m : Fin 47,m.val=i+1+d →
        a.site m=(Event.path k (x j)).site (i+1+d)

theorem physicalHistory (h : 0 < due s k y i hn hi b x) (cut : i≤42) (lag : ℕ) (l : lag ≤3) :
    ∃ o : Owners (base s k y i) lag, contacts o x ∧ eachVisit s k y i x lag o := by
  let V := fun j => allContacts s k y i (x j)
  obtain ⟨o,c,t,q⟩ := classifyStops s k y i x b h cut lag l V
    (fun j => realContacts s k y i (x j))
  refine ⟨o,c,?_⟩
  intro j d hi hit outside
  obtain ⟨v,m,rfl⟩ := included s k y i (x j) (realSeat j) (fixedInitial s k y i hn _ b x h j)
    d hi hit outside
  refine ⟨t j v m,?_⟩
  intro z hz
  obtain ⟨a,e,p⟩ := (q z).mp hz j v m
  refine ⟨a,e,?_⟩
  intro r hr
  rw [show r=⟨i+1+v.age,by omega⟩ from Fin.ext hr]
  exact p.trans (realContacts s k y i (x j) v m).symm
#print axioms physicalHistory
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
