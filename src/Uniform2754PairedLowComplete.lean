import Uniform2754PairedLowRun7Done
import Uniform2754PairedLowRun8Done
import Uniform2754PairedLowRun9Done
import Uniform2754PairedLowRun10Done
import Uniform2754PairedLowRun11Done
import Uniform2754PairedLowRun12Done
import Uniform2754PairedLowRun13Done
import Uniform2754PairedLowRun14Done
import Uniform2754PairedLowRun15Done
import Uniform2754PairedLowRun16Done
import Uniform2754PairedLowRun17Done
import Uniform2754PairedLowRun18Done
import Uniform2754PairedLowRun19Done
import Uniform2754PairedLowRun20Done
import Uniform2754PairedLowRun21Done
import Uniform2754PairedLowRun22Done
import Uniform2754PairedLowRun23Done
import Uniform2754PairedLowRun24Done
import Uniform2754PairedLowRun25Done
import Uniform2754PairedLowRun26Done
import Uniform2754PairedLowRun27Done
import Uniform2754PairedLowRun28Done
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
