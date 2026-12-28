import LateDirectLoad
import LateDirectState14
import LateDirectDates14
import LateDirectCharges14

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N14
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem paid8 : Paid 14 8 a8 u8 := ⟨d32,d33,d34,d35,useOther pool8,useKept kept8⟩
theorem paid9 : Paid 14 9 a9 u9 := ⟨d36,d37,d38,d39,useOther pool9,useKept kept9⟩
theorem paid10 : Paid 14 10 a10 u10 := ⟨d40,d41,d42,d43,useOther pool10,useKept kept10⟩

theorem load16 : Load 14 16 0xf6bdfebe44a786a70b876e73b8e4bd2d92e3acb981dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ⟨row 16,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x16ok,b2ok,b3ok,b4ok,b5ok,b6ok,b7ok,b8ok,b9ok,b10ok⟩⟩

theorem load32 : Load 14 32 0xda26716fc59d72350c8aad58c3a0b2a4184b8733ac6e66e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ⟨row 32,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x32ok,⟨b2ok.rows,b2ok.pool⟩,⟨b3ok.rows,b3ok.pool⟩,⟨b4ok.rows,b4ok.pool⟩,⟨b5ok.rows,b5ok.pool⟩,⟨b6ok.rows,b6ok.pool⟩,⟨b7ok.rows,b7ok.pool⟩,⟨b8ok.rows,b8ok.pool⟩,⟨b9ok.rows,b9ok.pool⟩,⟨b10ok.rows,b10ok.pool⟩⟩⟩

theorem load64 : Load 14 64 0xe1643939367e7300c24f7969d4e11a4c564b28e209e94f22bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ⟨row 64,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x64ok,⟨b2ok.rows,b2ok.pool⟩,⟨b3ok.rows,b3ok.pool⟩,⟨b4ok.rows,b4ok.pool⟩,⟨b5ok.rows,b5ok.pool⟩,⟨b6ok.rows,b6ok.pool⟩,⟨b7ok.rows,b7ok.pool⟩,⟨b8ok.rows,b8ok.pool⟩,⟨b9ok.rows,b9ok.pool⟩,⟨b10ok.rows,b10ok.pool⟩⟩⟩

end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N14
