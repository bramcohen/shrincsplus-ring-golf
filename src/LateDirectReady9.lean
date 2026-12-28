import LateDirectLoad
import LateDirectState9
import LateDirectDates9
import LateDirectCharges9

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N9
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem paid8 : Paid 9 8 a8 u8 := ⟨d32,d33,d34,d35,useOther pool8,useKept kept8⟩
theorem paid9 : Paid 9 9 a9 u9 := ⟨d36,d37,d38,d39,useOther pool9,useKept kept9⟩
theorem paid10 : Paid 9 10 a10 u10 := ⟨d40,d41,d42,d43,useOther pool10,useKept kept10⟩

theorem load16 : Load 9 16 0x10fd7dbc09cc1c435838ee5a8bd48ead045df0800000000000000000000000000000000000000000000000 :=
  ⟨row 16,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x16ok,b2ok,b3ok,b4ok,b5ok,b6ok,b7ok,b8ok,b9ok,b10ok⟩⟩

theorem load32 : Load 9 32 0x7570a952f3368109b7bebe56e9c20ddc66b68fc000000000000000000000000000000000000000000000000 :=
  ⟨row 32,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x32ok,⟨b2ok.rows,b2ok.pool⟩,⟨b3ok.rows,b3ok.pool⟩,⟨b4ok.rows,b4ok.pool⟩,⟨b5ok.rows,b5ok.pool⟩,⟨b6ok.rows,b6ok.pool⟩,⟨b7ok.rows,b7ok.pool⟩,⟨b8ok.rows,b8ok.pool⟩,⟨b9ok.rows,b9ok.pool⟩,⟨b10ok.rows,b10ok.pool⟩⟩⟩

theorem load64 : Load 9 64 0x3cc4febfcd98084fe8f25a1eb822c4d5f48d9bfe3800000000000000000000000000000000000000000000000 :=
  ⟨row 64,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x64ok,⟨b2ok.rows,b2ok.pool⟩,⟨b3ok.rows,b3ok.pool⟩,⟨b4ok.rows,b4ok.pool⟩,⟨b5ok.rows,b5ok.pool⟩,⟨b6ok.rows,b6ok.pool⟩,⟨b7ok.rows,b7ok.pool⟩,⟨b8ok.rows,b8ok.pool⟩,⟨b9ok.rows,b9ok.pool⟩,⟨b10ok.rows,b10ok.pool⟩⟩⟩

end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N9
