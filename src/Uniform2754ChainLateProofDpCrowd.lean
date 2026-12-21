import Uniform2754ChainLateProofDpCompatible
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

theorem last_restart {x : Ticket} {y : Bucket n} {a : Schedule n j} {r : Fin n → ℕ}
    {q : Option (Bool → Fin n)} (plan : admissibleStops k x y a r)
    (pair : pairMatches a j q) : restart k x y a j = pairSet q := by
  ext i
  simp only [restartCases plan,pairSet,mem_filter,mem_univ,true_and]
  constructor
  · rintro (⟨⟨d,e,_⟩,_⟩ | ⟨d,e,f,h,u⟩)
    · omega
    · exact ⟨f,(pair f).mpr ⟨d,e,h⟩,u⟩
  · rintro ⟨f,h,u⟩
    obtain ⟨d,e,m⟩ := (pair f).mp h
    exact .inr ⟨d,e,f,m,u⟩

variable (coarse : Bool) (b : Node n j)

def crowd := members k p (compatible k p coarse) j b

theorem last_entries (d : Sample n j) (hd : d ∈ crowd k p coarse b) :
    d.2.2.1 (Fin.last j) = (b.live,pairSet b.pair) ∧ d.2.2.2 j = smallGroup b.live := by
  obtain ⟨u,a,h,desc⟩ := (mem_filter.mp hd).2.2 le_rfl
  obtain ⟨_,plan,z,A⟩ := h
  rw [←z,←A,encode,Fin.val_last,last_restart k plan desc.2.2.1,
    eligibility,dif_neg (lt_irrefl _),if_pos rfl,desc.2.1]
  exact ⟨rfl,rfl⟩

theorem crowd_inj : Set.InjOn (tickets (n:=n) (j:=j)) (↑(crowd k p coarse b)) := by
  apply terminal_inj k p _ (fun d hd => (mem_filter.mp hd).1)
  · intro d hd e he
    funext u
    by_cases h : u.val < j
    · exact ((mem_filter.mp hd).2.1.2.1 u h).trans ((mem_filter.mp he).2.1.2.1 u h).symm
    · rw [show u = Fin.last j by apply Fin.ext; simp; omega]
      exact (last_entries k p coarse b d hd).1.trans (last_entries k p coarse b e he).1.symm
  · intro d hd e he t ht
    rcases ht.eq_or_lt with rfl | h
    · exact (last_entries k p coarse b d hd).2.trans (last_entries k p coarse b e he).2.symm
    · exact ((mem_filter.mp hd).2.1.2.2 t h).trans ((mem_filter.mp he).2.1.2.2 t h).symm

#print axioms crowd_inj
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
