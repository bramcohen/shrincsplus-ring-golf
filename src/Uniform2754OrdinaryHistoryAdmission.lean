import Uniform2754OrdinaryHistoryProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


def acceptsProbes (j : ℕ) (m : Probe → Prop) :=
  j<44 ∧ ¬(∀ b,m (.early j b)) ∧
  (∀ i < j,∀ b,m (.early i b)) ∧
  (∀ i,j ≤ i → i<44 → ∀ ys : List Bool,ys.length=45-i → m (.later i ys)) ∧
  (∀ i,m (.last i)) ∧
  ∀ z,0 ≤ z → z < size (min 11 (45-j)) → m (.cover z)

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n)

theorem acceptance : acceptsProbes j (collect k j r a) ↔ fullAt j k n a r := by
  constructor
  · rintro ⟨lt,miss,past,later,last,cover⟩
    have lose := mt (earlySome k j r a le_rfl).mpr miss
    have old (i) (hi : i < j) := (earlySome k j r a hi.le).mp (past i hi)
    refine ⟨⟨⟨?_,(Masks.splitGuard _ _).mpr last⟩,lt,fun e => lose (Or.inl e),
      fun e => lose (Or.inr e),old⟩,(allBlocked k j r a).mp cover⟩
    intro i hi
    rcases lt_or_ge i j with l|l
    · exact prefixPass _ _ _ _ hi (old i l)
    exact (laterSome k j r a l hi).mp (later i l hi)
  rintro ⟨⟨⟨valid,guard⟩,lt,d,p,old⟩,complete⟩
  refine ⟨lt,?_,fun i hi => (earlySome k j r a hi.le).mpr (old i hi),
    fun i l hi => (laterSome k j r a l hi).mpr (valid i hi),
    (Masks.splitGuard _ _).mp guard,(allBlocked k j r a).mpr complete⟩
  intro h
  exact ((earlySome k j r a le_rfl).mp h).elim d p

def assigned (k : Fin 3) (j : ℕ) (r : Ticket) (v : Names n) (h : Fin n) (x : Ticket) :=
  let f := firstFrame k r j
  let p := solo k x
  (h=v.2 0 → f.marker p (j+1) (far v.1) 0 ()) ∧
  (h=v.2 1 → f.marker p (j+1) 1 1 ()) ∧
  (h=v.2 2 → f.marker p (j+1) (near v.1) (size (near v.1)) ())

theorem admission (v : Names n) :
    pins j k a r v ↔ acceptsProbes j (collect k j r a) ∧ ∀ h,assigned k j r v h (a h) := by
  rw [acceptance]
  constructor
  · rintro ⟨e,l,m,u⟩
    refine ⟨e,?_⟩
    intro h
    exact ⟨by rintro rfl;exact l,by rintro rfl;exact m,by rintro rfl;exact u⟩
  rintro ⟨e,t⟩
  exact ⟨e,(t _).1 rfl,(t _).2.1 rfl,(t _).2.2 rfl⟩

#print axioms acceptance
#print axioms admission
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
