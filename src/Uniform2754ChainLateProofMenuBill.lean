import Uniform2754ChainLateProofMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def ticketPrice (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ)
    (p : Profile) (key : Fin n → ℕ) :=
  if h : key ∈ menu k x y j p then
    let m := (mem_filter.mp h).2
    netCharge k x y j m.choose m.choose_spec.choose
  else 0

theorem ticketSpec {y : Bucket n} {p : Profile} {key : Fin n → ℕ}
    (h : key ∈ menu k x y j p) :
    ∃ r s, admitsKey k x y j key r ∧ peakSet k x y j r s ∧ runProfile j r s = p ∧
      ticketPrice k x y j p key = netCharge k x y j r s := by
  have m := (mem_filter.mp h).2
  rw [ticketPrice,dif_pos h]
  exact ⟨m.choose,m.choose_spec.choose,m.choose_spec.choose_spec.1,
    m.choose_spec.choose_spec.2.1,m.choose_spec.choose_spec.2.2,rfl⟩

theorem rawPos (k : Fin 3) (x y : Ticket) (j r : ℕ) :
    0 < rawFactor k x y j r := by
  unfold rawFactor
  split_ifs <;> norm_num

def menuBill (k : Fin 3) (n j : ℕ) (p : Profile) :=
  Load.unitCap k * avg (fun x => avg (fun y : Bucket n =>
    ∑ key ∈ menu k x y j p, ticketPrice k x y j p key))

theorem censusMenu (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ menuBill k n j p := by
  unfold menuBill
  rw [reprice]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply avgMono
  intro y
  refine coverRun k hn hj x p y _ _ ?nn (included k hn hj x p y) ?upper
  case upper =>
    intro key h r hr
    obtain ⟨r',s,ad,peak,_,eq⟩ := ticketSpec h
    have e := uniqueStops hr ad
    subst r'
    exact ⟨s,peak.1,peak.2.1,eq.ge⟩
  case nn =>
    intro key h
    obtain ⟨r,s,_,_,_,eq⟩ := ticketSpec h
    rw [eq]
    exact div_nonneg (prod_nonneg fun i _ => (rawPos _ _ _ _ _).le)
      (prod_nonneg fun i _ => (rawPos _ _ _ _ _).le)
#print axioms censusMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
