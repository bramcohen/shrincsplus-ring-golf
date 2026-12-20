import Uniform2754HighSourceOrderedEventOrdBillLink

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill.Fields
variable (a : Fields) (I : Invoice a.D) (p : Phase) {rs : Fin a.m → Days4 a.D}

theorem ready (h : a.Link I p rs) : a.data.Ready I p a.q a.m := by
  refine ⟨?_,h.R,h.B,?_,h.tail,?_,h.words⟩
  · simp only [data,h.rates,List.length_ofFn]
  · intro i _ r _
    simp only [data,x,h.phase,X,h.rates]
    exact marker_eq _ r rs _ _ _ _ _ h.alpha h.beta h.zero h.miss (bit_eq p i)
  intro c _ i _ b
  simp only [data,weights,h.F,h.phase]
  exact feeWeight_eq _ _ _ _ _ h.fees b c i

theorem checks (h : a.Link I p rs) (hz : I.Z = I.T)
    (he : a.page.rejected 1 I.ceiling (a.denom I.t) = 0) :
    ∀ c ≤ 16, I.Check p a.q a.m c := by
  apply a.data.invoice I p a.q a.m (a.ready I p h) (a.denom I.t) _ he
  intro c _
  rw [size_eq,hz,h.rates,List.length_ofFn,denom,h.F,h.phase]

#print axioms checks
end Packed.Markers.Bill.Fields
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
