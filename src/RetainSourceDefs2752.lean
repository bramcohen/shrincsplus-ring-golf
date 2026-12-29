import Uniform2754LightJoinedSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bulk.Capped (grid validated)
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light (Setup)
open WarmCore.Intake.Light.Stream (Saved)
open scoped Classical
noncomputable section
set_option autoImplicit false

def setup (S : Thresholds) (t : Fin 28) (i : Fin 3) : Setup :=
  binding grid (Event.width i) (t.val+1) (S i t).1 (S i t).2

def piece (S : Thresholds) (t : Fin 28) (i : Fin 3) (p : ℕ) : ℚ :=
  Load.commonPrice i t * (∑ d, Load.unitCap i *
    finalTicket grid gridUnit i (t.val+1) (S i t).1 (S i t).2 d p) * 10^6

def cuts6 : Thresholds := settingsAt 5
def cuts7 : Thresholds := settingsAt 6
def cuts8 : Thresholds := settingsAt 7
def cuts9 : Thresholds := settingsAt 8
def cuts10 : Thresholds := settingsAt 9
def cuts11 : Thresholds := settingsAt 10
def cuts12 : Thresholds := settingsAt 11
def cuts13 : Thresholds := settingsAt 12
def cuts14 : Thresholds := settingsAt 13
def cuts15 : Thresholds := settingsAt 14
def cuts16 : Thresholds := settingsAt 15
def cuts17 : Thresholds := settingsAt 16
def cuts18 : Thresholds := settingsAt 17
def cuts19 : Thresholds := settingsAt 18
def cuts20 : Thresholds := fun i _ => ![(1,30160216959361292789537009), (1,31096842546594007268244085), (198018,935112154835912316550622073)] i
def cuts21 : Thresholds := fun i _ => ![(1,63380485402261045224320639), (1,59371745156133151712218008), (23962440,1768115932794510690956064221)] i
def cuts22 : Thresholds := fun i _ => ![(1,139534000755992838582145376), (25,118753582667970438326652552), (3037815681,3502363024888314857780908961)] i
def cuts23 : Thresholds := fun i _ => ![(1,321151302327868057520119988), (1644,248324049570311511070753319), (402621507230,7252984279725859223066852877)] i
def cuts24 : Thresholds := fun i _ => ![(1,771298939225047271234802618), (114740,541843975321809206738131757), (55682141143068,15673129381444342231777069606)] i
def cuts25 : Thresholds := fun i _ => ![(1,1929587813365831393792252397), (8345432,1231568245959615970709351131), (8021648916852248,35279585032063205964509797181)] i
def cuts26 : Thresholds := fun i _ => ![(17,5020415947362915898625513497), (631271707,2911226903090372694527219622), (1201834628217744152,82589446774328478337652772114)] i
def cuts27 : Thresholds := fun i _ => ![(702,13564546212102348400308299015), (49587737384,7146346099317707931642509702), (186989057270995255815,200777971422198908273595131560)] i
def cuts28 : Thresholds := fun i _ => ![(31439,38007132567729593270557511121), (4039489907570,18192245242497099771412656291), (30170460447115823676923,506176331740718750845648902922)] i

namespace Source2752

def ticks (S : Thresholds) (t : Fin 28) (i : Fin 3) (p : ℕ) : ℕ :=
  ⌈piece S t i p * 10^9⌉₊

def bill (S : Thresholds) (t : Fin 28) (i : Fin 3) : ℕ :=
  ∑ p ∈ range 8, ticks S t i p

abbrev guard (s : _root_.WarmCore.Intake.Light.Setup) (j : ℕ) : Prop :=
  s.test j = true ∧ ∀ k : Fin (s.q+1),
    _root_.WarmCore.Intake.Light.gross (_root_.WarmCore.Intake.Light.eligible (s.state j))
      s.q k.val + s.old j k.val < 2^192

theorem bill_le_of_paid {S : Thresholds} {t : Fin 28} {i : Fin 3} {n : ℕ}
    (a : ℕ → ℕ) (paid : ∀ p ∈ range 8, piece S t i p ≤ (a p : ℚ) / 10^9)
    (room : (∑ p ∈ range 8, a p) ≤ n) : bill S t i ≤ n := by
  unfold bill
  refine le_trans (sum_le_sum ?_) room
  intro p hp
  unfold ticks
  exact Nat.ceil_le.mpr ((le_div_iff₀ (by positivity)).mp (paid p hp))

end Source2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752
