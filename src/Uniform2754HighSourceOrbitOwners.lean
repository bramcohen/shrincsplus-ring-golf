import Uniform2754HighSourceOrbitIncoming
import Uniform2754HighSourceOrbitSort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ}
structure Owners (P : Prefix s f k t) (lag : ℕ) where
 labels : Bands
 plans : Fin 3 → Plan t
 legal : ∀ i,scheduled P lag (labels i) (plans i).stop
 future : (Fin 3 → Option Trace) → Prop
variable {P : Prefix s f k t} (o : Owners P lag)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
