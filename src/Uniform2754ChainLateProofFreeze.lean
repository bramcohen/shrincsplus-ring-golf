import Uniform2754ChainLateProofStop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def frozen (k : Fin 3) (r : ℕ) (ref y : Ticket) :=
  (∀ t ≤ r, (Event.path k y).site t = (Event.path k ref).site t) ∧
  (∀ t < r, (Event.path k y).dir t = (Event.path k ref).dir t) ∧
  Event.digits y = Event.digits ref

theorem frozenExposed (k : Fin 3) (r : ℕ) (ref : Ticket) (le : r ≤ 46) :
    Exposed k r (frozen k r ref) := by
  intro a ha m y bits ok
  refine ⟨fun t ht => ?_,fun t ht => ?_,?_⟩
  · rw [Wide.start k y a bits (by omega : t ≤ a) (by omega)]
    exact ok.1 t ht
  · exact (Wide.before y a bits (by omega : t < a) (by omega)).trans (ok.2.1 t ht)
  · unfold Event.digits
    rw [Wide.ranks]
    exact ok.2.2

variable {b : Bucket n} {a : Schedule n j}
inductive Exit (k : Fin 3) (x : Ticket) (b : Bucket n) (a : Schedule n j)
    (owner i : Fin n) where
  | unused (off : Event.owner k (b i) ≠ Event.owner k x) (clear : ∀ r, ¬ Logged a i r)
  | follow (same : together k x (b i) (j+1))
  | gone (r : ℕ) (d : ℤ) (ok : releasedAt k x j b owner i r d)
      (latest : ∀ t, Logged a i t → t ≤ r)

variable {owner i : Fin n}
def Exit.status : Exit k x b a owner i → ℕ
  | .unused .. => 0
  | .follow .. => 1
  | .gone .. => 2
def Exit.stopAt : Exit k x b a owner i → ℕ
  | .unused .. => 0
  | .follow .. => j+1
  | .gone r .. => r
def Exit.offset : Exit k x b a owner i → ℤ
  | .gone _ d .. => d
  | _ => 0
def Exit.H : Exit k x b a owner i → Ticket → Prop
  | .unused .. => fun y => Event.owner k y ≠ Event.owner k x
  | .follow .. => frozen k (j+1) (b i)
  | .gone r .. => frozen k r (b i)

theorem classify (h : prior k j x b) (ok : ∀ t, selected k x b t.val (a t))
    (fallback i : Fin n) : Nonempty (Exit k x b a (selectedInner a (Event.path k x) fallback) i) := by
  rcases lastLog h ok fallback i with ⟨off,clear⟩|same|⟨r,d,g,h⟩
  · exact ⟨.unused off clear⟩
  · exact ⟨.follow same⟩
  · exact ⟨.gone r d g h⟩

theorem Exit.self (z : Exit k x b a owner i) : z.H (b i) := by
  cases z with
  | unused off _ => exact off
  | _ => exact ⟨fun _ _ => rfl,fun _ _ => rfl,rfl⟩

theorem Exit.hasLog (z : Exit k x b a owner i) {r : ℕ} (log : Logged a i r)
    {y : Ticket} (ok : z.H y) : frozen k r (b i) y := by
  have reduce (t : ℕ) (ht : r ≤ t) (g : frozen k t (b i) y) : frozen k r (b i) y :=
    ⟨fun u hu => g.1 u (hu.trans ht),fun u hu => g.2.1 u (hu.trans_le ht),g.2.2⟩
  cases z with
  | unused _ clear => exact (clear r log).elim
  | follow _ => exact reduce _ log.valid.2 ok
  | gone t _ _ latest => exact reduce t (latest r log) ok
#print axioms Exit.hasLog
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
