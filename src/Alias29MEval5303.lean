import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval5303 : markValue 8 0 3 2 1 0 base = (0x0:Int) ∧
  markValue 8 0 3 2 1 1 base = (0x14b4ca00ab5d70b8300:Int) ∧
  markValue 8 0 3 2 1 2 base = (0x1479423be970c4141e7600000000000000b892c18b8b6d449d776f000:Int) ∧
  markValue 8 0 3 2 1 3 base = (0xf2ecc361de537e84b76d190000000000111c0296ea75a9fb44c13715000000000034ad32d91407b89f02ed33050000:Int) ∧
  markValue 8 0 3 2 2 0 base = (0x0:Int) ∧
  markValue 8 0 3 2 2 1 base = (0x650db2a621ab17cc5e1e400:Int) ∧
  markValue 8 0 3 2 2 2 base = (0x63eb2b44840a4be7f28fa908000000000320cb151370988eb8360b8054000:Int) ∧
  markValue 8 0 3 2 3 0 base = (0x0:Int) := by decide +kernel
#print axioms meval5303
end Alias29.FastRows
