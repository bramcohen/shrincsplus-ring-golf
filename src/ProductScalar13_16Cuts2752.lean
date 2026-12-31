import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell13_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `13_16`. -/
def valT_13_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 14 then
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 11 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 4 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x334fc354df79891b080496b064ecb9e6ebbabe962b22a894ebb73c8a627d3
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x136a17335ef3cbd04801997a7adbf87947673b4f05a97abecf2879b315405
                    else
                      0xca9bff76e47fd32808dc285a561dd5072623018ccc7decee12bdefba57b
                  else
                    0x47f0ca54bade8cfe236970fe6d7e405841695f38c69b086615d68d7484
            else 0
          else
            if natLeBool (k' + 1) 14 then
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x318ce0314940ccde808a9041c8ef734a6f490b6569483234e2647c5f3eeb6
                    else
                      0x21b48f51124c26928004bd23e84c27b3c691313d2cc8af63e4fed297c27e8
                  else
                    if natLeBool 11 k' then
                      0x168b9706db9d2d64f3c4c5ba1465cd6aa463e7322964984f7fde38adfaa3c
                    else
                      0xec77aee246ca93616d56d97a6d62dbcca03b7f36cf4d0e191a42246a35be
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x97382ab90f835eba962ac709bb582889ac4a4d5d23428bca1e53644dd8aa
                    else
                      0x5db9d02ff3cc07e78d1640399e92078c4b746f464b17f50706ba322160e9
                  else
                    0x37c366173ed5933a976e217021408ffc6c63acbd3c8c54168159bf4a4405
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x1f5e74c3dd3fa4f8cb723ae77180703d43f6d267e4fdeafff236fd98f694
                    else
                      0x1041ea3512a9cfd4690bab3f0f2b241ea9d7e74a28f3b970325e4c48cc43
                  else
                    if natLeBool 4 k' then
                      0x76204c78c269222f2f641f6a6c0ef379795129a34f69daed68ee941ecac
                    else
                      0x29e48fc66fe7fad38438a4cbc632883e4c925cbf953035e9e6862e0d1e3
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x83d7c9708284783c6d0ab0add8129d3693960f08ec99a668286671c364
                    else
                      0x3ea7a16d267003e9269c2a2d8053ba128c42205c445a206e33e56c64b
                  else
                    0x1a13c0ca96ae17f7f3973a972adf7efb664e14c949dc7e412e0cb29
            else 0
        else
          if natLeBool (k' + 1) 14 then
            if natLeBool 7 k' then
              if natLeBool 10 k' then
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    0x1abedecf22f8d7d14c87f70adbbec233a87080c67751959107a2e48d9ad
                  else
                    0x11e9057a0e676d28b2b686767ba6da4178fc8607691f5a3db4be31e8a73
                else
                  if natLeBool 11 k' then
                    0xbc660cd4be5e2deca31effb4cc3ad5831e30a0b4e4a82a85ff6f51fe06
                  else
                    0x792497bbd5566e4f3ce566ca1d65a23b123ba8d3d1a3aee13d79d2d597
              else
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    0x4bcca99ff8f53539c2576ddff842733b424d421859682bc49414ed7c2f
                  else
                    0x2dd2a89dcce0adb26a66ef6828737706bae710db5994b8df155e3525ac
                else
                  0x1a7c383e491935765c20c751172801dd84ddcde38ca8846b6dbebc9cce
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0xe662d4b52b6336b40d43cbe4699c7af66d873d5dbdb54b5c1c1ba0d8a
                  else
                    0x7295296375710ee939c312831489925d4a3725cd1b676f5548ada9ddd
                else
                  if natLeBool 4 k' then
                    0x316b81b25fbf0ddf0ff9f5728f18bfc2f898cbff483d4cee50be1988f
                  else
                    0x105f5bb9a543c0b03c7775417c3906be46e017fbf58b72e5442833e30
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x2f054bdb1fa05044f1ec4a05c1567199bfd042006022a895a71a9c92
                  else
                    0x13ffd3a4db52915266f22dd6a5d3f9c4e15cd05ec4ffaf655c89a56
                else
                  0x8e6d6143c144aa4d08309eff8fe1291b9e5391c9551f0ebd3fb5
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 14 then
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0xa36d64bf6de15049cb6554a55c8506294263e1ce0cef5dbf507f0595
                    else
                      0x6cc8af07965b92025946866c77de2a5225616e74f05f70fc4fd9cb23
                  else
                    if natLeBool 11 k' then
                      0x4711b8e66c7b48a8a892f498d51d6ae82e9e5bbcc4d0657bd1ef117c
                    else
                      0x2d652b6b403772ba983e60d3e4e5a4e491539fb5eac642e7f5349db4
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x1c34186e376a493c832c15d8961e45e0fe931b9a699a1c40e3efc7ae
                    else
                      0x10ebb3d74edcd9066e83b1107b34fac086dae38274d82b86f482e4cc
                  else
                    0x9b3126817a2f2640cf9c5b989d3774da8008e9d04c06ed62cf3da08
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x539a2401cd453829514c6a39969c47fe42e5e31d0420fe9d7acf8cd
                    else
                      0x2925319f3c21c2f2571137a2f94ded056ecac28b777be3e22f34c3d
                  else
                    if natLeBool 4 k' then
                      0x118601fb28f6c90e74f628d4559a2f7059610006fe7c95e90325826
                    else
                      0x5b61032017451ce9b489e6b84ec86b853c5c9c1f311b350efeaac8
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x1007900e58a0ce7c8e9743f39cd265dd45a830e7aa865daf98e4e0
                    else
                      0x6cf30e7fbf6f248023bd6add5addfc2d0050d06312978e1f0517
                  else
                    0x3011e0aad572be47c5a71e460120d7a1046fc5d49e6bf90bc6
            else 0
          else
            if natLeBool (k' + 1) 14 then
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x3865df6f5f197973bfe91e9bcf5367a61109214416dd974f74c0dd
                    else
                      0x25761553134355f64a093f826526909c50ee7bd83c468c30174b89
                  else
                    if natLeBool 11 k' then
                      0x186ad3fab53a76a84bfb3945d76a810cf7f50dfd6f6e599380305e
                    else
                      0xf8e921a8b0d7dcb1ecab9d1a7efc1043d43a90c2d7af9ff7562c1
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x9a35129512ac9af50b2a1bdac50cb4b2135451da617e9a0374437
                    else
                      0x5c37ce56b3f4c041ec654034abe1dadfdec88c68ff2793d42e308
                  else
                    0x34a969297c1b1818e18d61d6f4e848fb5fb3ff701131cd56eb4d7
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x1c3ca2a25433a8c350270ec0be75cff0c915619265fae0cdea65b
                    else
                      0xdcfe3d2c17720d9afe0282137702a408788ce3beff9b3c709dba
                  else
                    if natLeBool 4 k' then
                      0x5d483ead87afdb089e00730d8af4fdbe741e7de4482d2a2de49e
                    else
                      0x1df0c7c22487b7440e39d32afbf8d691c4eb1e946377732d4bd7
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x515861466076aba6f7644e39c66dd5ca4015c50ecc1ae71c15e
                    else
                      0x22bb5b678ab9528b3994dd583d748609c8ccd7928c6a118666
                  else
                    0xfdd390acf38c1a9bf42243065f356491eda9dbe9d71f57a
            else 0
        else
          if natLeBool (k' + 1) 14 then
            if natLeBool 7 k' then
              if natLeBool 10 k' then
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    0x1254ee28f72a72a8e5e248585cf4c4f278a76ddfd8e186ac8e11
                  else
                    0xc282faecd2a3770f514db7c2e1218f635bb9290128c52a68f8f
                else
                  if natLeBool 11 k' then
                    0x7e9180783cc225e18caf13efe04a4a0d5e526f4547dbb6b537b
                  else
                    0x507ef916ea70259ada75bb153f4ba33fb97603591fa6f0d7e88
              else
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    0x31c6792f22b484ff76cbd43f6e04cd145cfc873ebb8e34e8a0d
                  else
                    0x1db4e54994c762b472c3a6dc1d6f7a8eb6c0ad6e35c8967faf4
                else
                  0x10ed975b8c5b9d59cf5e3d537f510c99c290f7f0d8a6c781561
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x90e623cabff79aa6fe8b7037057ce189f28dd934b4c08950d8
                  else
                    0x46b50856c7220213a78319c7cfb694e0eec55daf08353a5a08
                else
                  if natLeBool 4 k' then
                    0x1dc55e5d826802e05108eb9e5cc8ff1108ae9d3417d04482d6
                  else
                    0x9888584b29c702fa16ef956f0784176937e974f49ee2ad085
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x19e3558dbf0b4521a56d9cd942662cfb256925867bf1a2e32
                  else
                    0xb0f7a08ec9899567c78024ab57a249ad04e874d6eae4fea
                else
                  0x50cce996983f59d1f1f6e75615f1500758ea7263031da
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 14 then
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x5d702047cc7ac8950c29ec8efff1c49535c1b0f53b4367edc
                    else
                      0x3df52d41d94306955825af83d8a2a2089c33bc21500f3f8d2
                  else
                    if natLeBool 11 k' then
                      0x284fb408717c9c15b355ac41cbe34d0e1d9a035fe8b84f19f
                    else
                      0x19a284b6be0e617f704ace4a9aa4d4026b099d7859ac11c9e
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0xfd99391eda3a667ef87ff088a66ce74f3e4c722af49c900c
                    else
                      0x975653242776ab56ad6d8237e111b18e4bfec842b9abf249
                  else
                    0x563b20c4709ec0ef2d1d904dc53dbdec1beaf20d164f11a4
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x2e20dabc4d3af90e35743a4aa1fb4264084d0cfe451f1712
                    else
                      0x168212d433de0ea2ee3613ea750b4dd61629cab77638dca9
                  else
                    if natLeBool 4 k' then
                      0x979ff80d2ab8b71e49a2957f48b13dc5e6ea563bc1e292b
                    else
                      0x308daf37e32f9ba0ef84ca8bc1e4eb028fd838889e77260
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x83dc5f7a32d95f386f212a7d33e7d3225386e2e0ee394b
                    else
                      0x38564391f3009f61b3b0217cdaaf8f0095896a9cab52d
                  else
                    0x19b932c24fa11759cab85d506af67e479939099093e
            else 0
          else
            if natLeBool (k' + 1) 14 then
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x1dbe69e8f81add76b2166bc180096f75c970c254a0cbc47
                    else
                      0x13b91b155e5495111a7291ee56d0086d152062531589205
                  else
                    if natLeBool 11 k' then
                      0xcd521cbe4be35d3aa93eb781a1597414f07a9d71c8bde8
                    else
                      0x8291e9f5805f48eae12ae082cc123f4ee90a4128de1782
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x50bb790ecacf8abd99b211af9f893891f5e5d8c9bc3627
                    else
                      0x302dc0d01ceae0e2abfcedbf12c7f4e0892d1be27787cc
                  else
                    0x1b73dbe2843feaa6a2af349cf7f60e1f4d194e8d01420b
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0xeaf9560329fde847ea4a9479ec5ed16e0f84245a1f085
                    else
                      0x72a88e9b5f8d5b71c649407dfc653422a430760f26f16
                  else
                    if natLeBool 4 k' then
                      0x3046dd254ec484259bbef1f28a0b03319eadf66dbe88b
                    else
                      0xf75ddd722c8326e6279e6f19b44d96dbac0b9350c788
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x29fe3d4f3ed970788a1db7411917ad1461c408db6766
                    else
                      0x11f04cbce7a08376262fb2d8910ed7f892fe0f1f291
                  else
                    0x8305cf0b1e329839a2e76c1dcef621a535ded383
            else 0
        else
          if natLeBool (k' + 1) 14 then
            if natLeBool 7 k' then
              if natLeBool 10 k' then
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    0x978a72cf71a41eb05105c3406c4449f5176c6cc8501a
                  else
                    0x648126cbb7aebd283c0244da91493e122636e6e49497
                else
                  if natLeBool 11 k' then
                    0x4167827fd30837b9ecfd07a6297a55cac6526fb4006c
                  else
                    0x2999e847d4f9cc743595e882413d92d909a8c8f523d4
              else
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    0x19ba61d0241c07fd3acbf6ea957d8b4d99303c34e344
                  else
                    0xf5b8ad6b48c9b63d99bd565c48adbc0fec2a779c9d2
                else
                  0x8c0dc52cd202f21d6aab397916f4c6da875f6ffa920
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x4af2adba87b547256541d5042300f473aec5a1546fb
                  else
                    0x24966d4134cc3937e29cac20f1d487ee7660cbd54a7
                else
                  if natLeBool 4 k' then
                    0xf6a26557706a5dc2f3882e9bbb8565ab949d89eba1
                  else
                    0x4f1036f8bc1114e5761b8fe01f8c664ef3fd39f4b9
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0xd72e4c256e3a36d4513c7786764b1e15f4298e034
                  else
                    0x5bb6bf933b75ef86f35ec65884af26476204c0c4
                else
                  0x29b908181b8573fe11a5372cc44e37a047c5fa
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 14 then
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0x307498cdec6162b0c779135508b146bed56bb8c77a
                    else
                      0x202539ff6fe5628e10db680897f13704f57ad61b0e
                  else
                    if natLeBool 11 k' then
                      0x14ecd1bd92722152605287ad313bb33d33b5631d02
                    else
                      0xd5053795a96fbe534dc4cd98aea533ddf8c748aa4
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x83c907c6550861bb6a72ef2b6419b2d9d577e6baa
                    else
                      0x4eb19a0a921918e159c22caef318014a5085cc2eb
                  else
                    0x2cdf008f2159c60ae4f32b10c7ddcaa1f5ae28988
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x1805f103e57173de2d66b05d0f3cba1b6d53b1fa9
                    else
                      0xbbbe1e89c8b10d214eab092da3280bcde3bcbd61
                  else
                    if natLeBool 4 k' then
                      0x4f2778683074ef2cdf30f1a65694750cab1d1d14
                    else
                      0x1966b9dd852d5edc99916a603b248d2d78dc0b37
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x4542782d857ed1fcf4645547c60233303ce1172
                    else
                      0x1d7252159355287405643dcbb974a4f99e6d22
                  else
                    0xd588bab38df0d1a45bc141df87097477892
            else 0
          else
            if natLeBool (k' + 1) 14 then
              if natLeBool 7 k' then
                if natLeBool 10 k' then
                  if natLeBool 12 k' then
                    if natLeBool 13 k' then
                      0xfb3360099ddc9759211c31ca2b8de9fd38be664
                    else
                      0xa630155d66db8ddb0f653b240b3091e8b5c1568
                  else
                    if natLeBool 11 k' then
                      0x6be205f37f49b94e9a63a1c47fa25c26f2305a0
                    else
                      0x4474177eab0159dd81289a1f579f87392e81eec
                else
                  if natLeBool 8 k' then
                    if natLeBool 9 k' then
                      0x2a3baff9c518bd5a86efd2e18452da8369fbc57
                    else
                      0x19267aadc5d9bfe22824e6bc8ed406c8405fd4f
                  else
                    0xe4d475fdca19a688be77fc0eeb03402b61e466
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x7a2ef4e07dcc1ce7eea8d69b6bd4ed65316dbf
                    else
                      0x3b85ce0441afad2f81dfb7236c5b83f0f0546a
                  else
                    if natLeBool 4 k' then
                      0x1907e5f3a0031884d8f65bde1c544eed0173aa
                    else
                      0x801592ce284408231753722c93d455b2f4880
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x156d6103ef0a8b391c5863378a755955a5f0c
                    else
                      0x4059c6c12c681e2953fc1d1f2a0d8545cf2
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 14 then
            if natLeBool 7 k' then
              if natLeBool 10 k' then
                if natLeBool 12 k' then
                  if natLeBool 13 k' then
                    0x4d0331ca83bc5df87ac57ce4237a693b53a05
                  else
                    0x32a39c1ec9a244d367d1d7978bb4b7d8d09b0
                else
                  if natLeBool 11 k' then
                    0x20a40b7823a205c8be5b412814721a27e682e
                  else
                    0x1489e1b0b6c6439ddad80f4a3549d1d3af37f
              else
                if natLeBool 8 k' then
                  if natLeBool 9 k' then
                    0xc8b63f5dceea56c5d8a710ce96acc0675055
                  else
                    0x760c1e5e8fc6252de09302c73f56691b42ec
                else
                  0x4211b3ebf1271837e8650e299d9230909b3e
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x22890422672ac1c2cecbba2c961a38246ab9
                  else
                    0x1051ff5aa3833a4c09ba69d296dab2523b03
                else
                  if natLeBool 4 k' then
                    0x68a1ca8374dac46f3a810cfb8eb057c1cd7
                  else
                    0x1e8630aaac2b1de45720c5a15c7f723f0b8
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x3ffa808dc1ad4b426de8300daf583c343c
                  else
                    0x93319002df8475db0bd7d1e3afecd93e
                else
                  0x0
          else 0
  else 0

theorem seed_ok_13_16 :
    ((List.range (13 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (13 - k')) (valT_13_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_13_16 :
    checkBlockStep fullLow 13 16 0 (valT_13_16 0) (valT_13_16 1) = true := by
  decide +kernel

theorem blk1_ok_13_16 :
    checkBlockStep fullLow 13 16 1 (valT_13_16 1) (valT_13_16 2) = true := by
  decide +kernel

theorem blk2_ok_13_16 :
    checkBlockStep fullLow 13 16 2 (valT_13_16 2) (valT_13_16 3) = true := by
  decide +kernel

theorem blk3_ok_13_16 :
    checkBlockStep fullLow 13 16 3 (valT_13_16 3) (valT_13_16 4) = true := by
  decide +kernel

theorem blk4_ok_13_16 :
    checkBlockStep fullLow 13 16 4 (valT_13_16 4) (valT_13_16 5) = true := by
  decide +kernel

theorem blk5_ok_13_16 :
    checkBlockStep fullLow 13 16 5 (valT_13_16 5) (valT_13_16 6) = true := by
  decide +kernel

theorem blk6_ok_13_16 :
    checkBlockStep fullLow 13 16 6 (valT_13_16 6) (valT_13_16 7) = true := by
  decide +kernel

theorem blk7_ok_13_16 :
    checkBlockStep fullLow 13 16 7 (valT_13_16 7) (valT_13_16 8) = true := by
  decide +kernel

theorem blk8_ok_13_16 :
    checkBlockStep fullLow 13 16 8 (valT_13_16 8) (valT_13_16 9) = true := by
  decide +kernel

theorem blk9_ok_13_16 :
    checkBlockStep fullLow 13 16 9 (valT_13_16 9) (valT_13_16 10) = true := by
  decide +kernel

theorem blk10_ok_13_16 :
    checkBlockStep fullLow 13 16 10 (valT_13_16 10) (valT_13_16 11) = true := by
  decide +kernel

theorem blk_all_ok_13_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 13 16 b (valT_13_16 b) (valT_13_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_13_16
  · exact blk1_ok_13_16
  · exact blk2_ok_13_16
  · exact blk3_ok_13_16
  · exact blk4_ok_13_16
  · exact blk5_ok_13_16
  · exact blk6_ok_13_16
  · exact blk7_ok_13_16
  · exact blk8_ok_13_16
  · exact blk9_ok_13_16
  · exact blk10_ok_13_16

theorem root_ok_13_16 :
    ((List.range (13 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_13_16 0 k') (Cell13_16.scalar0_13_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_13_16 :
    checkCellRadii fullLow 13 16 valT_13_16 Cell13_16.rad13_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(13, 16)`. -/
theorem cellScalar_ok_13_16 :
    checkCellScalar fullLow 13 16 valT_13_16 Cell13_16.scalar0_13_16 Cell13_16.rad13_16 = true :=
  cellScalar_of_parts seed_ok_13_16 blk_all_ok_13_16 root_ok_13_16 rad_ok_13_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell13_16.rad13_16` for Product cell `(13, 16)`. -/
theorem fullRadius_13_16 {b : ℕ} (hb : b < 11)
    (s : Fin 13 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_13_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell13_16.rad13_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 13 ≤ 28)
    cellScalar_ok_13_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(13, 16)` (`k = 0`, `i = 12`). -/
theorem scalarRootBound_13_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 13 => nuLawProd (0 : Fin 3) 13 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 13)
      Cell13_16.L13_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 13 ≤ 28) Cell13_16.V13_16 fullLow_template_le
    (cellScalar_ok_13_16 :
      checkCellScalar fullLow 13 (Event.width (0 : Fin 3))
        valT_13_16 Cell13_16.scalar0_13_16 Cell13_16.rad13_16 = true)

end

#print axioms seed_ok_13_16
#print axioms blk0_ok_13_16
#print axioms blk1_ok_13_16
#print axioms blk2_ok_13_16
#print axioms blk3_ok_13_16
#print axioms blk4_ok_13_16
#print axioms blk5_ok_13_16
#print axioms blk6_ok_13_16
#print axioms blk7_ok_13_16
#print axioms blk8_ok_13_16
#print axioms blk9_ok_13_16
#print axioms blk10_ok_13_16
#print axioms blk_all_ok_13_16
#print axioms root_ok_13_16
#print axioms rad_ok_13_16
#print axioms cellScalar_ok_13_16
#print axioms fullRadius_13_16
#print axioms scalarRootBound_13_16
end Uniform2754.ChainDetailed.Product
