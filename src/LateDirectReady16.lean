import LateDirectLoad
import LateDirectState16
import LateDirectDates16
import LateDirectCharges16

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N16
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem paid8 : Paid 16 8 a8 u8 := ⟨d32,d33,d34,d35,useOther pool8,useKept kept8⟩
theorem paid9 : Paid 16 9 a9 u9 := ⟨d36,d37,d38,d39,useOther pool9,useKept kept9⟩
theorem paid10 : Paid 16 10 a10 u10 := ⟨d40,d41,d42,d43,useOther pool10,useKept kept10⟩

theorem load16 : Load 16 16 0x41a0fb98556faaf66c9b16b2991fb8ae5aeb846f9c294f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ⟨row 16,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x16ok,b2ok,b3ok,b4ok,b5ok,b6ok,b7ok,b8ok,b9ok,b10ok⟩⟩

theorem load32 : Load 16 32 0xe577d63464d0742e6cd105bd6e0c4c245a32f5fda66a7a2f98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ⟨row 32,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x32ok,⟨b2ok.rows,b2ok.pool⟩,⟨b3ok.rows,b3ok.pool⟩,⟨b4ok.rows,b4ok.pool⟩,⟨b5ok.rows,b5ok.pool⟩,⟨b6ok.rows,b6ok.pool⟩,⟨b7ok.rows,b7ok.pool⟩,⟨b8ok.rows,b8ok.pool⟩,⟨b9ok.rows,b9ok.pool⟩,⟨b10ok.rows,b10ok.pool⟩⟩⟩

theorem load64 : Load 16 64 0x3aebbb5054390bd4a6da121f4ff230e40cda3fcf062b07a97396b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ⟨row 64,prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,
    ⟨by decide +kernel,x64ok,⟨b2ok.rows,b2ok.pool⟩,⟨b3ok.rows,b3ok.pool⟩,⟨b4ok.rows,b4ok.pool⟩,⟨b5ok.rows,b5ok.pool⟩,⟨b6ok.rows,b6ok.pool⟩,⟨b7ok.rows,b7ok.pool⟩,⟨b8ok.rows,b8ok.pool⟩,⟨b9ok.rows,b9ok.pool⟩,⟨b10ok.rows,b10ok.pool⟩⟩⟩

end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N16
