import ReaderPhysicalCovered2752
import Uniform2752NonceDependencies

/-! NonceMixedBirth2752. Project completed fills to the actual return. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
  (Hot Slot quarterSlot halfSlot addrOf)
open Uniform2752.Reader.PM
open MenuRisk (Width)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {p : P} {h : Height}

def Birth (o : Owner p) (t : Fin 6) (i : Rank p t) (z : Slot h) :=
  ∃ u : Fin h.count, u.val = o.val ∧
    if ht : t.val < 2 then
      ∃ k : Fin 25, k.val = i.val ∧ z = halfSlot u ⟨t.val,ht⟩ k
    else
      z = quarterSlot u ⟨(t.val-2)/2,by omega⟩ ⟨(t.val-2)%2,by omega⟩
        (cell o (Nat.le_of_not_lt ht) i).2

variable {sk : SecretKey} {q : Hash} {r e : Snapshot p} {s : MachineState}

theorem Snapshot.birthPresent {o : Owner p} {t : Fin 6} {i : Rank p t} {z : Slot r.height}
    (real : r.Realized sk q) (ret : r.Returns s) (born : Birth o t i z) (hot : Hot s z) :
    r.present o t i := by
  obtain ⟨u,eq,b⟩ := born
  have own : u = r.owner o := Fin.ext eq
  subst u
  have keep (j : Fin 70) (flag : Hot (d := r.height) s (r.owner o,j)) :
      (r.owner o,j) ∈ r.kept :=
    (Snapshot.hot_iff real _).mp ((ret.flags o j).mpr flag)
  unfold present
  by_cases ht : t.val < 2
  · rw [dif_pos ht] at b ⊢
    obtain ⟨k,same,rfl⟩ := b
    have bound : k.val < (width p).length t := same.symm ▸ i.isLt
    have recd := r.linkedOfRecord real.2.1 (r.squareBefore real) o ht k bound
      (keep _ hot) rfl
    have rank : (⟨k.val,bound⟩ : Rank p t) = i := Fin.ext same
    rw [rank] at recd
    exact ⟨_,recd⟩
  · rw [dif_neg ht] at b ⊢
    subst z
    exact keep _ hot

namespace Ordered
def tracked (l : Width.Labels (width p) Alphabet) (K : Slot h → Prop) (a : Query) :=
  publicAt p a ∨ ∃ o t i k z, Birth o t i z ∧ K z ∧ a = ringQuery (dependency l o t i k)

theorem trackedAllowed {l : Width.Labels (width p) Alphabet} {a : Query}
    (real : r.Realized sk q) (ret : r.Returns s) (same : r.present = e.present)
    (hit : tracked l (Hot (d := r.height) s) a) : allowed l e a := by
  rcases hit with pub|⟨o,t,i,k,z,born,hot,eq⟩
  · exact .inl pub
  · refine .inr ⟨o,t,i,k,?_,eq⟩
    rw [← same]
    exact Snapshot.birthPresent real ret born hot

#print axioms Snapshot.birthPresent
#print axioms trackedAllowed
end Ordered
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
