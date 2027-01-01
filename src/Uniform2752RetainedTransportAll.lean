import Uniform2752RetainedTransportRows1
import Uniform2752RetainedTransportRows2
import Uniform2752RetainedTransportRows3
import Uniform2752RetainedTransportRows4
import Uniform2752RetainedTransportRows5
import Uniform2752RetainedTransportRows8
import Uniform2752RetainedTransportRows13
import Uniform2752RetainedTransportRows20
import Uniform2752RetainedTransportRows33

/-! `Board.TransportSpec e j b` for every endpoint and every supported `(j, b)`
with `j < 36`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff.Board
set_option autoImplicit false

theorem transportSpec_all (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth 1 29))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : FirstCover.supported 1 j b) :
    TransportSpec e j b := by
  have h : e ∈ ({1,2,3,4,5,8,13,20,33} : Finset ℕ) :=
    (show MiddleBand.endpoints false (fourth 1 29) = ({1,2,3,4,5,8,13,20,33} : Finset ℕ)
      by decide +kernel) ▸ he
  have hj' := List.mem_range.mpr hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact spec_of_triples triples1 hj' hb
  · exact spec_of_triples triples2 hj' hb
  · exact spec_of_triples triples3 hj' hb
  · exact spec_of_triples triples4 hj' hb
  · exact spec_of_triples triples5 hj' hb
  · exact spec_of_triples triples8 hj' hb
  · exact spec_of_triples triples13 hj' hb
  · exact spec_of_triples triples20 hj' hb
  · exact spec_of_triples triples33 hj' hb

#print axioms transportSpec_all
#print axioms tables_cert
#print axioms wireBill_le
#print axioms spec_of
#print axioms spec_of_triples
#print axioms triples1
#print axioms triples13
#print axioms triples2
#print axioms triples20
#print axioms triples3
#print axioms triples33
#print axioms triples4
#print axioms triples5
#print axioms triples8

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff.Board
