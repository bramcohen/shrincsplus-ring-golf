import LateDirectLoad
import LateDirectState17
import LateDirectDates17
import LateDirectCharges17

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N17
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem paid8 : Paid 17 8 a8 u8 := ⟨d32,d33,d34,d35,useOther pool8,useKept kept8⟩
theorem paid9 : Paid 17 9 a9 u9 := ⟨d36,d37,d38,d39,useOther pool9,useKept kept9⟩
theorem paid10 : Paid 17 10 a10 u10 := ⟨d40,d41,d42,d43,useOther pool10,useKept kept10⟩

theorem load16 : Load 17 16 0x203442a5c512ca0c3754d50066b05190c1d737a299212bcb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ⟨row 16,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x16ok,b2ok,b3ok,b4ok,b5ok,b6ok,b7ok,b8ok,b9ok,b10ok⟩⟩

theorem load32 : Load 17 32 0xdffb23c07063b4d521f3610ab33989d54589ada22a2fd44d17c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ⟨row 32,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x32ok,⟨b2ok.rows,b2ok.pool⟩,⟨b3ok.rows,b3ok.pool⟩,⟨b4ok.rows,b4ok.pool⟩,⟨b5ok.rows,b5ok.pool⟩,⟨b6ok.rows,b6ok.pool⟩,⟨b7ok.rows,b7ok.pool⟩,⟨b8ok.rows,b8ok.pool⟩,⟨b9ok.rows,b9ok.pool⟩,⟨b10ok.rows,b10ok.pool⟩⟩⟩

theorem load64 : Load 17 64 0x72c5091fa6d425b737f76a450b936809c6c58b72b7f442ec6024a460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ⟨row 64,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x64ok,⟨b2ok.rows,b2ok.pool⟩,⟨b3ok.rows,b3ok.pool⟩,⟨b4ok.rows,b4ok.pool⟩,⟨b5ok.rows,b5ok.pool⟩,⟨b6ok.rows,b6ok.pool⟩,⟨b7ok.rows,b7ok.pool⟩,⟨b8ok.rows,b8ok.pool⟩,⟨b9ok.rows,b9ok.pool⟩,⟨b10ok.rows,b10ok.pool⟩⟩⟩

end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N17
