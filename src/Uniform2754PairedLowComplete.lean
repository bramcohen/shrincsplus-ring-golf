import Uniform2754PairedLowWidthRun7DoneClosed2752
import Uniform2754PairedLowWidthRun8DoneClosed2752
import Uniform2754PairedLowWidthRun9DoneClosed2752
import Uniform2754PairedLowWidthRun10DoneClosed2752
import Uniform2754PairedLowWidthRun11DoneClosed2752
import Uniform2754PairedLowWidthRun12DoneClosed2752
import Uniform2754PairedLowWidthRun13DoneClosed2752
import Uniform2754PairedLowWidthRun14DoneClosed2752
import Uniform2754PairedLowWidthRun15DoneClosed2752
import Uniform2754PairedLowWidthRun16DoneClosed2752
import Uniform2754PairedLowWidthRun17DoneClosed2752
import Uniform2754PairedLowWidthRun18DoneClosed2752
import Uniform2754PairedLowWidthRun19DoneClosed2752
import Uniform2754PairedLowWidthRun20DoneClosed2752
import Uniform2754PairedLowWidthRun21DoneClosed2752
import Uniform2754PairedLowWidthRun22DoneClosed2752
import Uniform2754PairedLowWidthRun23DoneClosed2752
import Uniform2754PairedLowWidthRun24DoneClosed2752
import Uniform2754PairedLowWidthRun25DoneClosed2752
import Uniform2754PairedLowWidthRun26DoneClosed2752
import Uniform2754PairedLowWidthRun27DoneClosed2752
import Uniform2754PairedLowWidthRun28DoneClosed2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
set_option maxHeartbeats 5000000
theorem verified : RaisedChecks := by
  intro q lo hi
  interval_cases q
  · exact replay7
  · exact replay8
  · exact replay9
  · exact replay10
  · exact replay11
  · exact replay12
  · exact replay13
  · exact replay14
  · exact replay15
  · exact replay16
  · exact replay17
  · exact replay18
  · exact replay19
  · exact replay20
  · exact replay21
  · exact replay22
  · exact replay23
  · exact replay24
  · exact replay25
  · exact replay26
  · exact replay27
  · exact replay28
open Contacts Batch Paired
theorem primaryLowClosed : Ledger2754.charge (smallBill pairedRate) ≤ 2786815191/10^6 :=
  payRaised verified
#print axioms primaryLowClosed
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
