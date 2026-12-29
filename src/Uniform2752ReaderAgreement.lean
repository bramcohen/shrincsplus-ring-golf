import Uniform2752ReaderHonest
import Uniform2752ReaderPanel

/-! The suffix service agreement supplies the four additional states
required by the priced channel on the kept run. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Panel
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest (Programs)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame DigTab Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type} (p : Panel sz K)
    (pg : Programs sz) (sk : SecretKey) (H : Hash)
    (a : Adversary sz) (tp : Coins) (pk : PublicKey)
    (x : K × Coord → Label) (T : DigTab) (o : Message → Lookup)

theorem priced_agreement {q : ℕ} (d : Tape q) (lo : 4 ≤ q) (back : H padding = p.back)
    (ag : ∀ i ≤ q - 4,
      let u := (p.schemaAt T o).service (suffix d)
      let t := pad padding 3115008 (compile pg (underCap a q) tp pk)
      real pg sk H u t i = (u.machine t).run x i) :
    ∀ i ≤ q,
      let u := (p.channels d).responding frame T o
      let t := priced padding (fun v => (decode (sz := sz) v).2) pg a tp pk q
      real (ticketPrograms pg o) sk H u t i = (u.machine t).run x i := by
  intro i hi
  exact (p.specializes T o d).agreement pg sk H back
    (pad padding 3115008 (compile pg (underCap a q) tp pk)) x (n := q-4)
    ag i (by omega)

end
end Uniform2754.Compiler.Tape.ReaderService.Panel
