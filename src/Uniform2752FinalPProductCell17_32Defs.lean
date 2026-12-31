import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ17Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell17_32
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ17
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad17_32 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x2dce97844ee0c9e2991b8c2c38b47612b
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xf3ec65f7f4e4f507960be93810bf1320f7
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x689748f23fe8c1d48b7fafea05ddd206a07
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x158dc78c031fc27de1cb70d702c613c28bfc
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x34a5710c1c83480c1789456ddf1e291173f6
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x6dcd9c98737b984ea0df128f0762b9512a64
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xcfccdac3d9a8001b0f9c0203783195693f93
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x17015be40ff0086a1660346744afa92c499fd
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x92d2a2024923595e0aaa34ee614d25a0bf3
         | 1 => 0x7d66cec0ac241a01630f1d73a40a296055
         | 2 => 0x1f79dc692bf7a9e917bd7461dbd9ff98b
         | 3 => 0x3f009211d9d0ab1251d850c5059f2ed
         | 4 => 0x59289dd9df21b3ba623229985031f
         | 5 => 0x5f1186f14d6b139734090d643b3
         | 6 => 0x5357a9ac45f6a79b45113c149
         | 7 => 0x4004ddda2b7c9c6418acbaa
         | 8 => 0x2cdef8fd1297955ddb217
         | 9 => 0x1d727b2b093c3f8572d
         | 10 => 0x12674373fa59216eb
         | 11 => 0xb1457b7fec5640
         | 12 => 0x67a3dad60bcf
         | 13 => 0x3b2f4405d3
         | 14 => 0x2127b4ca
         | 15 => 0x12478f
         | 16 => 0x9f2
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x3864978d96819f9ebcaf10f7f7c16d69f296c
         | 1 => 0xab6bd68c2ed37ffa178cc4f23dc8dd8d866
         | 2 => 0x12e4f9334942fd1de0587331cc90cf4097
         | 3 => 0x19243b1782570811f1fc8dfd157675fb
         | 4 => 0x1bafd451c028b59961b8adcbd6396c
         | 5 => 0x199f3c3277136796bad8535d60fe
         | 6 => 0x14aa4505df11ab845ab5838c89
         | 7 => 0xf101a900a831e651e07e79d
         | 8 => 0xa31e654a51bff46e5d4e9
         | 9 => 0x6877c36f812a8524aa7
         | 10 => 0x402510e9158504272
         | 11 => 0x261ca8df8a65a84
         | 12 => 0x160f0ba2e1d37
         | 13 => 0xc7f9f42c9f
         | 14 => 0x6f551739
         | 15 => 0x3d1332
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x15425783bf22a1bdbbccdfff011f6279b15ff1
         | 1 => 0x29fabcd406b0c4e8b5bfdad9a2a2643a424a
         | 2 => 0x39d1427d1fff1b78ea95f22a80fb4b9c75
         | 3 => 0x40b13d7fa2a368660e12fe38756648ef
         | 4 => 0x3e65b6c108f0d818852b57d2c495b0
         | 5 => 0x34d263288fcf33e1e26c049c1657
         | 6 => 0x2832fd925a891cc931b025931c
         | 7 => 0x1c301ccac8c89891ef087dcf
         | 8 => 0x1292f50e856af8da898ecc
         | 9 => 0xbab6e4772efbb768956
         | 10 => 0x710895aed6d0de4c0
         | 11 => 0x4271264be8bfdf9
         | 12 => 0x2622f4a126815
         | 13 => 0x15774602741
         | 14 => 0xbe31b7da
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x4289040e3c4d394294484674432e111ea1181f
         | 1 => 0x68347a31974b67864cdef634563315373038
         | 2 => 0x7ca7d8a99b7f06a9588db35754aa01e148
         | 3 => 0x7dcff5aa67b6b7b55d9221d8ae0f8e80
         | 4 => 0x6fdb243361adfa267b0839bf9d7ccd
         | 5 => 0x59439a71addeff8406b775ba303a
         | 6 => 0x413193f1d655b82252c022fb08
         | 7 => 0x2c698a27daf2dfae709985ae
         | 8 => 0x1ca9f14a4684b191ed1b70
         | 9 => 0x11bc4557493a725b308d
         | 10 => 0xa9cfdaf52f1ae3cc8
         | 11 => 0x62ed7a1cc2c5912
         | 12 => 0x386208297240c
         | 13 => 0x1f8e6fab4b3
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x9e2b9b7cf988b775d15d7620feca329d6cf678
         | 1 => 0xd4c4e9b4ba52b8be361817ea8eee410e1aeb
         | 2 => 0xe69d62b395c5281713fecdb1b55abc05dc
         | 3 => 0xd8310a69fe6d408e6af4931d0e79167f
         | 4 => 0xb5446bb9986a19ed6e1afab4e9d0bb
         | 5 => 0x8a6d5db0ee16598861f5d781e601
         | 6 => 0x61eaedbb95351ba56d955fd34a
         | 7 => 0x412bfb0f8e03015b8c86a698
         | 8 => 0x29587b444d7d756458c301
         | 9 => 0x1940b32d613c0ee8cee1
         | 10 => 0xef62ac11abf33fbec
         | 11 => 0x8a5e5fa41e4386f
         | 12 => 0x4e5e28f5962fa
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x1447cacd0e8433b70e540601ef3e28c211bc42c
         | 1 => 0x18665ad7568ec12fae0b276b9558b8938ba09
         | 2 => 0x1882a97eba585680c4a623fd8c958d41be4
         | 3 => 0x15b019d937b5e16aef7198dc81119a45e
         | 4 => 0x115ec024871e008bcb15ad3ac01599b
         | 5 => 0xcced96d9c33c31053de41ba556bd
         | 6 => 0x8d3755c34d9dd915acfae6a969
         | 7 => 0x5c2ceac028d015e5a7c99a40
         | 8 => 0x399f5c3564b0a09fa93ef2
         | 9 => 0x22cc630a7ee2598ec702
         | 10 => 0x146f7a55322b9fabcc
         | 11 => 0xbbaa13497f251b3
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x25f4d454422b71cf38cb2efb0aeb1e54179946d
         | 1 => 0x29d7f709a6803c81ff1bbc6aefd5ed00d0ce0
         | 2 => 0x278485b5e6e196861ec862a84879844a524
         | 3 => 0x2158e904908c44ad53eff1527fefe38f2
         | 4 => 0x19b95071fbd6014b327344a0dfd0238
         | 5 => 0x126cb384643982f8197013106c985
         | 6 => 0xc6b58a4f0d60edfa160d07f388
         | 7 => 0x7f8bee28854554e9ab845c63
         | 8 => 0x4eb6ef74bedb42396a419e
         | 9 => 0x2f0fa87cb92ade08ba8c
         | 10 => 0x1b6af071e4772cee0e
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x42b3935cc642703e945d5a2982bdcb06d6dc6d4
         | 1 => 0x4478eabe230b514c7a7397aa6d0736f1002a1
         | 2 => 0x3d6841a092ec76a63ce0d4c1cfb9dcb0bcf
         | 3 => 0x31c83d7be775a3f0322ced7cdab2f79d2
         | 4 => 0x2533c1b7b67e8ee54be22ae18022f8d
         | 5 => 0x19febc1216ca1c08d60ef0635c0e1
         | 6 => 0x1131230aa97068b4107222ed560
         | 7 => 0xadfd9ff36ca68adbd024e017
         | 8 => 0x6a287c9a4d8c339e859c11
         | 9 => 0x3ee6341300c64a417e37
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x7f6c0382e899b05602143b816c769743a
         | 3 => 0xeca7b7d5b369730ee238a33314b92c4e
         | 4 => 0x8b55429b13d60b58f584d5865245bcd
         | 5 => 0x2b9c2aac72a95cbb1f76547a12518c
         | 6 => 0x8eb82eae72cc42cd37991887ffab
         | 7 => 0x1573ca103f5f99f9dfaf710a196
         | 8 => 0x29c2793312643b5b9accb73f5
         | 9 => 0x462586416ca12d04f736892
         | 10 => 0x69fa57062e2b49e956b2a
         | 11 => 0x94048780267c4147c09
         | 12 => 0xc2bed94063012a404
         | 13 => 0xf496d4b8ccb0400
         | 14 => 0x12812546155e35
         | 15 => 0x15be39d3d45f
         | 16 => 0x18ef17ad75
         | 17 => 0x1c057ec4
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xb8e8f3a051e5655ff82d00fe4c7d361c38c6e
         | 1 => 0x2b4aa21cbe4faa4e7f4ba5961d18e26e7ef23
         | 2 => 0x146f18a8df595f8f18542a1e2bff14e9cccb
         | 3 => 0x4dffb98d614d3bd848873c3d065f503af3
         | 4 => 0xd5006ec93dc62b4dd63bd3776990993c
         | 5 => 0x1d2ad643b4364688668579ce670a14a
         | 6 => 0x362ccc35dc813b6b04f2439f2279a
         | 7 => 0x58d0a374753e41be9e4edf6693c
         | 8 => 0x847598ab50876464bfa8972f6
         | 9 => 0xb7be42ca29b8f4f435a4c40
         | 10 => 0xf0eed197b3093f5603bc2
         | 11 => 0x12e3451a4552a6a0d0f9
         | 12 => 0x16dd244a4515ddd502
         | 13 => 0x1ae3b83bc69ba419
         | 14 => 0x1ee1cd1428a624
         | 15 => 0x22c5e87d75a7
         | 16 => 0x2682150206
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x8b361c3e52b3d705283aba8f4fd6a73284f42ac
         | 1 => 0x2c49c13f68aa31e1f682ddce490aaced690c73
         | 2 => 0x8cd92e1a1ba07c4d2858d6a1e613b85b9f2b
         | 3 => 0x152f5ead3b5fe6827916f9883da947e6f74
         | 4 => 0x2a7d808946cc787c9032231d790685532
         | 5 => 0x4a96eee6d7faf82b15a9353024ce9f7
         | 6 => 0x761dea4d8549fb5833ba311b6287f
         | 7 => 0xac7acf88e198d0a3aef5c30bb10
         | 8 => 0xec3141c3c220f201b990af3a9
         | 9 => 0x1334620356d6220d2168a35d
         | 10 => 0x17f9403c038f99432c2d7c
         | 11 => 0x1cf04ed119d64118d0cb
         | 12 => 0x21fb3db9fd214438f8
         | 13 => 0x26ffcb19f9fc2868
         | 14 => 0x2be8098494a84c
         | 15 => 0x30a23a853f7f
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x37d93eff3ddbe4234d6870fba0f6a7daf134dee7
         | 1 => 0xad5c6a5b0bac8545cd2463a49db45c0f14327d
         | 2 => 0x1997943536dc06567542acb3c7dad2593c774
         | 3 => 0x32a93851df4bfcaf8fd6d0afb67ea51aef9
         | 4 => 0x585daa0090a90276a362a01c307ea3b75
         | 5 => 0x8bcfcdcc4c533e84589b2ef88a8b194
         | 6 => 0xccb39230145e9eb3dfd3a7c1e0c5d
         | 7 => 0x11994b8983ff548cdd3159c9bf74
         | 8 => 0x17042cfcc817d09749b64ec8cd
         | 9 => 0x1ce3898764c855935b640a97
         | 10 => 0x230e9c0314b652aa2474e2
         | 11 => 0x295f470d8a0869766313
         | 12 => 0x2fb3c0085ba85384c7
         | 13 => 0x35ef3adf7d198865
         | 14 => 0x3bf9f618586c98
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xb299b19c0d04ef061b15bdbb4dbfb96ab29d85a5
         | 1 => 0x1b4dd80b5024773a14c9596aacda63f71c9cbe8
         | 2 => 0x3729d2d02a2a5816f8fe174012959c5354aa3
         | 3 => 0x61af08e2047b49666166de9a7f773a090fe
         | 4 => 0x9cb27489e37442efe6b605ee412e2be8f
         | 5 => 0xe876c41b42b4d55aa2852879df1e403
         | 6 => 0x143c182fac0e038c517cf46013fe89
         | 7 => 0x1ac437f4167d124f0967b59b24df
         | 8 => 0x21f141f8accde0838afa297978
         | 9 => 0x29919b1f2d28e0bc66e8abef
         | 10 => 0x317528af7e3f65011cf77a
         | 11 => 0x39700f0ad22c324a0e94
         | 12 => 0x415c0d140cec619879
         | 13 => 0x4918e91125d71126
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1ad35a30072336f40547478c096cdce151f820add
         | 1 => 0x38aa2bd8a090eb4d95a392e31d36a4548886bb6
         | 2 => 0x676051f565f737409aa59b9c0f1a15de11214
         | 3 => 0xa9ac89b01e175513a6f68163a9ee7ed6aed
         | 4 => 0x100ac557cdbfb7329110cee235d81e6768
         | 5 => 0x16ba7edbca45157c4630784fe4493b5b
         | 6 => 0x1e860233c1b539f74f37ae2cd8cf3c
         | 7 => 0x273971957f3d328df872b0034731
         | 8 => 0x309978fe82afe8681465bed085
         | 9 => 0x3a69e3268ace1a8bd74b4f96
         | 10 => 0x4471f58c860882c5cde4fa
         | 11 => 0x4e7ee8556c92593dca96
         | 12 => 0x5864fee5590efea7a6
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x3765cbd9dca18360e12ea35d9ac73412f19375acc
         | 1 => 0x6994fc0e8f435ee9ac034b063cfdfbca51c0400
         | 2 => 0xb2ca95fe2ff5b5e75df3844eb276d62146432
         | 3 => 0x115393cba38b2cc94fbd9f1b075d9df853be
         | 4 => 0x191079306624591234e787c7d091086544
         | 5 => 0x22453feaf01ca7e30b22af04e9e8dbbb
         | 6 => 0x2cbb4baff0e77f30237ed524a4b425
         | 7 => 0x382dbb580da3e52d678d38ba1f7c
         | 8 => 0x44527fe6a307655ea633814d77
         | 9 => 0x50e10308320cc19e5fb0e64d
         | 10 => 0x5d965753dcc0e878a4553f
         | 11 => 0x6a37717de2d62da70a74
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x6825c3dd20d2d8f673cf9b07cd7feedab22c1c558
         | 1 => 0xb7a5d438832081db7cbc08a8d4139426aa24e08
         | 2 => 0x12579fc4f9126664e3940eb6d130a0faa0bebb
         | 3 => 0x1b2fd7854c7e210ae19559e1a9c2133ea10b
         | 4 => 0x25f1602fc789155e8a16b51ab9548f36a4
         | 5 => 0x3267b32590f249c35485894fe9dedfa6
         | 6 => 0x40464f0d3f11f10a477a82e14125f9
         | 7 => 0x4f3477f667754895cfd651dfb7b6
         | 8 => 0x5ed6dfff1abca73a37d63cee9d
         | 9 => 0x6ed65ec51d302458f3d8ab84
         | 10 => 0x7ee3f89cf8cf6ba3a1ffd8
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xb79ef830c00b7367f804d08bd421bc117107d0108
         | 1 => 0x130722315f02f51afa4e3352f2f3dca4a1016a76
         | 2 => 0x1d0369ceaf8dc16231d4d327b1462cc8555fe6
         | 3 => 0x2970dfa818e8ad405764f484590f335c7e80
         | 4 => 0x382447c4823e193fe5a1aea5cb9c59390e
         | 5 => 0x48cdeb0c82fcde23f97436c821a3f76d
         | 6 => 0x5b0743fbbbb1bc0f00de053c2dc11e
         | 7 => 0x6e6025632aa5034a30e83c10a5b3
         | 8 => 0x8268e94a222815d5d8726f2066
         | 9 => 0x96b9357b14ef85091f735282
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x165970d0774c7382f27cf90e1cc2a5592a0c
         | 3 => 0x29858b61e837891239a90bfc89e1ed0a013
         | 4 => 0x1873d3338cad54b2f2dad21d1581b506ee
         | 5 => 0x7a7bcf6053ba8c58dba5f8eed10fb47d
         | 6 => 0x190f08043ae05f69c0fe60ed8e166e6
         | 7 => 0x3c4783040ad5769ec69a7a43d3c7f
         | 8 => 0x755d77d5401c4713091db8ad028
         | 9 => 0xc52e3b5a456c59d7fb5aba5e9
         | 10 => 0x129f254cf45012a98dc986ad
         | 11 => 0x1a03138a4a2d88516ccd2b
         | 12 => 0x223a4d91968765452d12
         | 13 => 0x2afe16f31a72e1bb29
         | 14 => 0x340bf32bd19819d2
         | 15 => 0x3d29300bbf83b3
         | 16 => 0x4624546a094f
         | 17 => 0x4ed53fee05
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x20716ad47d47a9b9d7f3801af4ddd49508c73204
         | 1 => 0x7984e335615c440254c3f78d46a7b490f8db433
         | 2 => 0x395fad32837c3b4ee08258c9548e55ef103994
         | 3 => 0xdb0ed0034b4aea9400fca356ab04fc42d6a2
         | 4 => 0x256577c7fa197f2aa528f0908bbffcf2699
         | 5 => 0x51f33cd87d484a1b73d1a9133fce42ebb
         | 6 => 0x983db88c54dcaae0cb0d08512e753f1
         | 7 => 0xf9a09300b294594d5ca8b121135fb
         | 8 => 0x1745a137b5b8d4a802bf0bd6ed1d
         | 9 => 0x204955ccfb96782002fd49f673
         | 10 => 0x2a5735402b00019cc3892ada
         | 11 => 0x351d31c35b14a9540b601d
         | 12 => 0x404d27707a208e53fd7b
         | 13 => 0x4ba13e96036dfc417f
         | 14 => 0x56ddc994ab140908
         | 15 => 0x61d1926f230b49
         | 16 => 0x6c55480c0a87
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x186c5f92ed2a35f16f0ca6e625e565739a0106f73c
         | 1 => 0x7c59c68e1b68579dc82f8384d48e600ce38f7ab3
         | 2 => 0x18b90a9419dedf8ec92417f4267c5deb93f6095
         | 3 => 0x3b829be951e9fcb7bd8dc7de1de23fa3cc518
         | 4 => 0x77619cb8475df7eb02d5fc49c6ba8616582
         | 5 => 0xd19ae09617b34fb51c0c1e37422fac07d
         | 6 => 0x14bf9789619ed6bccc1c557fac1e6d67
         | 7 => 0x1e4d5c42c92083f26da09eb5f6ebe1
         | 8 => 0x298044ee87a59b47009ad48ba9ae
         | 9 => 0x35ff44c028cae1d396409a0cb6
         | 10 => 0x4369d372374fbdf669c1194a
         | 11 => 0x516213122ec37be182b613
         | 12 => 0x5f92ba688ce3755396ea
         | 13 => 0x6db1e2c367309f1be2
         | 14 => 0x7b81cfd4b16ba7db
         | 15 => 0x88d08802f0119d
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x9ccd38659f790ba19eb26ffd23495c173d0c9035ae
         | 1 => 0x1e6d91b5530f3e6659d2f8e044bb5137eb3b167f5
         | 2 => 0x47e2cc84acfbc71ed2d3362964a8905aff75482
         | 3 => 0x8e5499236d925488c1eb87caf0acb07d1665b
         | 4 => 0xf84e12c8e3f02eb3996bf34f7f0d3783cac
         | 5 => 0x188edcacdfea5c17d5048abc8b4cc0eb61
         | 6 => 0x23f6132fc8dba7af26093121525193b4
         | 7 => 0x317945eb8cbd5781333456c8eb7451
         | 8 => 0x40b613791e7756a415502c779119
         | 9 => 0x513b228479fe7c0d24917ff8b1
         | 10 => 0x6295cd404cd8d030c3340f2f
         | 11 => 0x745adaa85a80ba1687a49e
         | 12 => 0x862b32bc4f0052538adb
         | 13 => 0x97b5c4846267317a75
         | 14 => 0xa8b7aa487f74068a
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1f5865dd9288ba9b559e701666cfd373c066117a46c
         | 1 => 0x4cb060321158e43f014423482bdc320ed31b0c68e
         | 2 => 0x9af7f9bbe92efd906afaa194bae0543412f5ed0
         | 3 => 0x1127837999930bd33f4eec1f441f6f612a3791
         | 4 => 0x1b85b2865eec3a424de5fd8c41174c72ff44
         | 5 => 0x28d6040ae834416a68f83bdf400f7393e4
         | 6 => 0x38e16f74458866a2a9fbc9a86489b12b
         | 7 => 0x4b403a3a1a1e046ee1634cdd8b2bd4
         | 8 => 0x5f6fa09e958cef37a3c02155292a
         | 9 => 0x74e42b91e446d38d1efa1302b2
         | 10 => 0x8b168dfe1192a0ca105c7d3b
         | 11 => 0xa18b60f2bbdd6045928a6f
         | 12 => 0xb7d6f86fd8cc0748e33c
         | 13 => 0xcd9e98bd6c22b066ff
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x4b56c57e4fb1329b8142c14c1f2cd369396dc4fa349
         | 1 => 0x9f2c6f96e4d8ff739c323cc64105f8aec0712d6f1
         | 2 => 0x12271415c85d4d48c49dd5edbf688c996a50d618
         | 3 => 0x1dcca74ce65ab8ef4b517dd6c6f4f2840b61d9
         | 4 => 0x2d15f5fe5a683a4cf4ff8ca1a043bdfe087e
         | 5 => 0x3fe2fe8451bc021e1d1b81ddc70adae5a4
         | 6 => 0x55cee9567b279776aa660db01e1fbb98
         | 7 => 0x6e48077baeb42c1b95276731c45418
         | 8 => 0x88a7976cf34b03a981b1cafa313f
         | 9 => 0xa44449c791647368d53a2664aa
         | 10 => 0xc07e8841236b67d501431fb8
         | 11 => 0xdcc76b5be728980a2bd985
         | 12 => 0xf8a3d3bbe2b632253b6b
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x9b99f4232fe5db46c9bfddbe93e8b90cdfb1f2e38b3
         | 1 => 0x1289d9318ca5f21671e7a1ae074c7509fdda6077d7
         | 2 => 0x1f65f7f5e6a876d05426a6c6b98dc6e34b676844
         | 3 => 0x30b12ff3f1d629d1348377227e0462d1fdec3b
         | 4 => 0x4672a5a1206e8a6afe1c01216eb9ddf9c833
         | 5 => 0x605609890fb11aec0861b573d5cc14194d
         | 6 => 0x7dc20bdc9de9e7cf2ee8dce1902c44ec
         | 7 => 0x9df521f9b49d40f4c6b7d55b2c1a92
         | 8 => 0xc01f164423f81e55b7825c0c3b71
         | 9 => 0xe373bfe8a0c8a034c8c717910f
         | 10 => 0x10736cfd37d69c7a246d98b3f
         | 11 => 0x12ac216e56388145b973fe4
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1248fc65eff735e3f72c67cad4e6f551255b867a1315
         | 1 => 0x203fa4d70ada2738905f1f744e0ebf2f6792d8e9a4
         | 2 => 0x338b02b5b8837b3d81e4876d53dafe7ba92401ca
         | 3 => 0x4c6888838ebd218691636270a19d285331c1f9
         | 4 => 0x6aa705f6ab948087adeca8c408f93a233f5c
         | 5 => 0x8db32398d659b90187ddc0a52c66c36a7b
         | 6 => 0xb4b5ff3fcaeeec3c90cc1b33bf1b597b
         | 7 => 0xdeb632770056b2c5bf8e94e667ce20
         | 8 => 0x10ab2fe27f52981d6609b20bf52b7
         | 9 => 0x137b733c753f6e6c1c256dab3b9
         | 10 => 0x164e49019280bc99a70010c76
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x203dc689c60cacf5097f82d8d94927a95f6eae255f73
         | 1 => 0x357725974318ca3d56ae8877da4278089726ddce50
         | 2 => 0x518921592cec865ece210139dafc9681a4c4750b
         | 3 => 0x747a2679477bc063da2220141b0fedb2663255
         | 4 => 0x9dd11d6e6f5eb13fe793205c4b6351d372b5
         | 5 => 0xccae3ed197c5ce2335901a7756919ced63
         | 6 => 0xfff17be58f40c244dce9010c464e7f82
         | 7 => 0x1365f783a1125c1ac35b9dae4c5537a
         | 8 => 0x16ebe313f7ea8b994de80a4803e59
         | 9 => 0x1a7e80e29709eeb79d75b5c2b31
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x3efbfc6e179312dba77f68b8c925593de4d7aa
         | 3 => 0x7504609f2a277e89700fc2be5f8da4ed69eb8
         | 4 => 0x44e9d879bebd77c6cbdf6b26d7e2201460d1
         | 5 => 0x159327aa2587b6413892549459c230cb966
         | 6 => 0x469fe172fb03c5dea529c35e409c493fa
         | 7 => 0xa9e4548848bef0dcaf6ebccd5dc2a6d
         | 8 => 0x14ac9c24f070088646cf908fd63c0f
         | 9 => 0x22bc07d46bceb686a57b0fcf1dc1
         | 10 => 0x347c52938e9507c1f3ba50fd08
         | 11 => 0x4950fa1a1ca0e0d2f4f0e20d
         | 12 => 0x607945f05fb8a6dc9ac75b
         | 13 => 0x792dd65e90d254ef88c0
         | 14 => 0x92b34489d620b0285f
         | 15 => 0xac641db4efaea9ad
         | 16 => 0xc5b4ed41d5f7bf
         | 17 => 0xde34969ce189
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x5b6e900e6ae802bc1d97d86e659a04a44c0a64aaef
         | 1 => 0x1567738c2882eed661fcadd22bdfc5ea0a47a37446
         | 2 => 0xa1b1951f99db60b6aceec55eca298950b5d00427
         | 3 => 0x2695f1101511db70249ba1352314b44e5fde575
         | 4 => 0x69655d6b76365ec9e068068b7f19030380372
         | 5 => 0xe6f7ac8977f8a27bcb430288b421d163593
         | 6 => 0x1ad14ae17ecbeae78b110d763903771e55
         | 7 => 0x2bf90da01a5526f335614553ad145cb5
         | 8 => 0x419792961cd65afdb788e638ec333b
         | 9 => 0x5b00161c86a7ede0615586185cc1
         | 10 => 0x7756eb10f3a639cbb3385f59ad
         | 11 => 0x95b4cc4d24945d5403f152a5
         | 12 => 0xb53d7a9779169b482ca0a9
         | 13 => 0xd52c18814fce22ca0094
         | 14 => 0xf4d86dd32a8ab5bad8
         | 15 => 0x113b7c29456c7a17f
         | 16 => 0x1315b41bf6ac8b5
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x44d47d21af8f34697d7758e33018e20230ea49d247f7
         | 1 => 0x15e73a34acbbc3c9e599e2c9b339d1119645071332d
         | 2 => 0x45ad245cc1ef2c80964d7ef846442ebbeeeb48578
         | 3 => 0xa7b866982288d4757f3fb1ae78bae49ecf958b3
         | 4 => 0x150767477a6643d4b1b29fb91e1528465e78ae
         | 5 => 0x24ec180f7537101eb35baeccb72165624e85
         | 6 => 0x3a7a817cde47e534f8116bc16dd74f5453
         | 7 => 0x55680d79de9d1b096be3cd17ef15c089
         | 8 => 0x74f8b907836b0c2e293e2c119d60bd
         | 9 => 0x98318ad798942c00a1eb66b1939e
         | 10 => 0xbe026faaad90fe633d66f481a1
         | 11 => 0xe562d4e69e4b40fb85deafc1
         | 12 => 0x10d6255b6c26709c00c11f2
         | 13 => 0x13530a2d2a155d7e35774
         | 14 => 0x15c1fb65b62f4811e86
         | 15 => 0x181a2b003942b50e9
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1b9e7bded6e6454a2e0a77b8ade5958035ec0d5f5e522
         | 1 => 0x55c1435f48870168990f56a9c050e3b69f5cfbd9360
         | 2 => 0xca993ec0b7b3e08a3a4ad6402a0ff7cb256a27ced
         | 3 => 0x19124082eb0bf6dd68f8d56d71d3c7f6314d887c
         | 4 => 0x2bbd37b80db5523678684ba7600d89b618ce2b
         | 5 => 0x453731b287c0872bc5689e915b7bd9b979e2
         | 6 => 0x655b234cb0032235e3977b9ee7f3e73315
         | 7 => 0x8b71313e11dd10d56a7934d25f67d16c
         | 8 => 0xb6641824ac0d15229d2cde909ac655
         | 9 => 0xe4f46069c30bbdb3be654f24298f
         | 10 => 0x115dee61655e19f30de8e970d28
         | 11 => 0x147f57022407dc5f7b18a32c0
         | 12 => 0x17a2bf36bbd330877144ef1
         | 13 => 0x1ab9ded43dc7c1259d8f8
         | 14 => 0x1db8eca0b5186f5c923
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x5856f7176d11b1e6cec3340f5b3601c2cb22c826e0343
         | 1 => 0xd8224e187a6082644cc7f57fbbde94401c2500be581
         | 2 => 0x1b4c1f39904db98d7faf2331603e6502067c695af7
         | 3 => 0x30590a138bd27b36185048daa6c9780bb6ea3dc7
         | 4 => 0x4d91d62f020837a41bca59e8418aa3d4ec8bd0
         | 5 => 0x73184c082ceef55c6253c7153835f150802c
         | 6 => 0xa0515bdd316b5bbb403c34442658f5f657
         | 7 => 0xd418b2a64f26ca4ffdb56efb123c0b36
         | 8 => 0x10cfdc539fb350bdf36d29d2fb848d1
         | 9 => 0x149777e646cfceb0b780e98beb342
         | 10 => 0x1880881f5bdabb63b4e3eeb70cf
         | 11 => 0x1c754fae3b52bcdd1722f4ec3
         | 12 => 0x2062d689364c0f20e11d73a
         | 13 => 0x243920779fac47d1f8b0a
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xd453f89508b282e71aa145ad1ebea047cd624c8559920
         | 1 => 0x1c09b20fecd522370415fb3ca24a259f5c27e45b189f
         | 2 => 0x33293fcf1e2d7665b5141c77ee2ee0123330d72e99
         | 3 => 0x53fcbeec6f47cf43e9d3545b93aef2fe9d68ef9e
         | 4 => 0x7f1278308fc9f9d349f89183178b37aa703ce3
         | 5 => 0xb4104693ad7a9c779a32f12e9b02bfcaf894
         | 6 => 0xf1d9fe39b8791ab5b93b45aa681547fb32
         | 7 => 0x136d50b29cc68de3fe57b8271d005f65c
         | 8 => 0x1812b6f59c463f12d7912536a6cbda6
         | 9 => 0x1cefff518c4c53a5e3b34fc569ad2
         | 10 => 0x21e90caa1849bc6f3ef00c4f62d
         | 11 => 0x26e4b210366b5c1d0ce3a6552
         | 12 => 0x2bcd3e928a003970b6e6e7a
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x1b6892202c6ce85df020d5a9457ad34423d0deac97e4cd
         | 1 => 0x343f8a666a6fb46d9e545c6c101e6a9c94176105d7b3
         | 2 => 0x587e3ce5ad21c35ddacedc4edb99c82bcd0c83444b
         | 3 => 0x893c59a25756e7abdbc3862eba915284e51da4ba
         | 4 => 0xc68e16f442daa9d76f44955125c0f79eb373fc
         | 5 => 0x10f85e649fc64904d8119497c53b9c47c898a
         | 6 => 0x16273b8af299e943b967272c3f72d43b4d2
         | 7 => 0x1bd36155061b5175aa7539560922cdba4
         | 8 => 0x21d82259fcf2ff6ddece50def821623
         | 9 => 0x2811878113ae7c8cd6e3b686eda29
         | 10 => 0x2e5e6441b3ee343065fa7f34346
         | 11 => 0x34a171aa6a261aad963efafbf
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x3388a7b2e2e6391733b68eec216b152ef7aab02072396a
         | 1 => 0x5ae398a72eb345ea395256457175f327a4b70db5d079
         | 2 => 0x914519e173144d26b8df3d3df0b106437b253d18ef
         | 3 => 0xd75a7572ebd9285b2c6167ed0910378bf20e0796
         | 4 => 0x12c99202730c9459e7a6e7f7a74e1f4bfa27428
         | 5 => 0x18f61e51eaf3152d798f2bfcd6fb8ed93aec3
         | 6 => 0x1fd572a48bd7629279897baffdccf3684ce
         | 7 => 0x273ba0481b2b2f5f1682dd68e56d5c4db
         | 8 => 0x2efb6ccefd5bce334f18e0b57e20323
         | 9 => 0x36e9a6f6c0707f3076747d10e85e5
         | 10 => 0x3edf26cebed3446da2e97687fc0
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x5ade312c87fd8e9932ae9da68b7ac7322d46ba755bdc2c
         | 1 => 0x96afec706a819200e0ec9c9f4f3b270b12ea4284464d
         | 2 => 0xe5cda0929478a6dfeec4d8a3b04e454af6343eac3c
         | 3 => 0x148498804d61dc3a24dd8aaf97c9174cf981eb1a8
         | 4 => 0x1bcce7194cfbebe2b5a34a99cd6d503bf64cca2
         | 5 => 0x240e5b86902cf75c35007725c187a77834434
         | 6 => 0x2d16382e3139b24df6403f26a0272e85237
         | 7 => 0x36acef9874fbe437d8e07a198c38499b4
         | 8 => 0x409b30bb804820d8a972d0e8b863034
         | 9 => 0x4aad42ba46c7530db9a610b4cd410
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xb18bc76f40157b9e6822caa797a3b434566e4dcb
         | 3 => 0x149dd32509e454bd32aa2f05283407f9c87a791e
         | 4 => 0xc244288fd4e3a122f9a7b2d357c53f73b9a947
         | 5 => 0x3cd1fead056890226e75eda5c92d7f9093d78
         | 6 => 0xc718c81a5ca285afe5a685c623553af997c
         | 7 => 0x1def27be6ed3eb10d72e07e1c09fc9071a
         | 8 => 0x3a48b3054986b512e2f4ff7cbdb07af6
         | 9 => 0x61ec2eac8fd85df703baa36b64ebd6
         | 10 => 0x93f76f07b516e572a3deb0735e2d
         | 11 => 0xceb127ac6bf64c00ef9b0d8a27
         | 12 => 0x10ff9f31c3575a40a27d367f5
         | 13 => 0x1559faadc929a6706b1a96c
         | 14 => 0x19d91ebef1547de8152c5
         | 15 => 0x1e5fe3bb36225106405
         | 16 => 0x22d5b6b494886c608
         | 17 => 0x2726a94dd70ef57
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x101bc9de6ce7b98ef22a6c77d013156e9109e796a00dc
         | 1 => 0x3c562b53b06ca69085a31bb99e1fa0b6b8232d56efd9
         | 2 => 0x1c7cf778f0b3b6013eb370416301f6858052918e86b
         | 3 => 0x6cc63559417264261ee51c48d9a2bc5d20177eca0
         | 4 => 0x1291e7d74cfd48b5aa4793cd48a37df8eb87c35e
         | 5 => 0x28b1f854b2379657e911e4ede5f5015abdd668
         | 6 => 0x4b9a39ceb6f85159ca29819a512eea469c68
         | 7 => 0x7bf7735e0be66e0d50ef71c54c51c4469c
         | 8 => 0xb8ea5e90b066b837b61d9203ede41684
         | 9 => 0x1008bdc7cffd5627c7dec9005bb83ef
         | 10 => 0x15070875bc117b13f776ccfa3dfc5
         | 11 => 0x1a60c48825342f6083238a10524
         | 12 => 0x1fef21e9b706ffe89ce8e1eca
         | 13 => 0x258f6f734f8c2ab3f75449d
         | 14 => 0x2b240865632a324ffa9d6
         | 15 => 0x30947b0301e84b77522
         | 16 => 0x35cd3fbb22df61e42
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xc206eaa457c9e2ffdcdc5ac507b8e58457c04b0f6641ae
         | 1 => 0x3dbea35afdc8e3c0ada3717a6fa30c9c87fcb26d34527
         | 2 => 0xc46b63deb4d691ced67796dd4ebda5c5b6ddca55997
         | 3 => 0x1d8d0d8bef332d8d13513568fd83febe440c89763a
         | 4 => 0x3b4866fc5f3913801254ada13711ce78e8424210
         | 5 => 0x6816bfa3f3c069e4796a7ed415b0ef0cca4280
         | 6 => 0xa4dc36abba5831878215ff4c331b7217da24
         | 7 => 0xf0c68098f8ea2924758ab8253e05811df2
         | 8 => 0x149c3815c1d99788ff97bb42a2cb01e38
         | 9 => 0x1ad0f942ed2da3bd767309668ae3fce
         | 10 => 0x217ab9400476b1323b211c902eaa4
         | 11 => 0x286ad836706f0b933fdc0951798
         | 12 => 0x2f76f92eb802901ffcd696882
         | 13 => 0x367a66bf72874fd98dceffc
         | 14 => 0x3d5676704637eae7f6170
         | 15 => 0x43f2554bf5226a58a42
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x4ddb749949901d6703f25ae5e8b970c8bd541c2dca0c933
         | 1 => 0xf1be967d6caba5e6c462f66baa8148883f5040f966082
         | 2 => 0x23b23506e1f31841bfc71bd759de64d9d61a20a7ba1e
         | 3 => 0x46adb0d8d3fa314d2f941db6e6f991d2480798d40f
         | 4 => 0x7b4e6684c5ba5a81c12ec4383aa556480b9a4742
         | 5 => 0xc321152a64249cf20781d3e56dcc5ba6a66d28
         | 6 => 0x11dbd4b4723c83161b3172c52b9342507c56c
         | 7 => 0x1891ca491a8152e7edf7f72ffcc0443ccc5
         | 8 => 0x202315c8f24b8aa31a55376a27b07d15c
         | 9 => 0x28576ad797d9fca7b0c054081e15ff1
         | 10 => 0x30f5d758edd9d692be7e0574565a9
         | 11 => 0x39c918ec81b9c214e305f837941
         | 12 => 0x42a1f3469a48ba6b1251476f3
         | 13 => 0x4b5821c0d2b75207db79741
         | 14 => 0x53ca6972b75eeacecffdc
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xf90798dc18d8f96a119e24ed6a2031b68d88c43a4fc0830
         | 1 => 0x2614aaa9a5e5c5aec6b3c3db644c9680105ae3602798b6
         | 2 => 0x4cf41da098b869329fb41f01330487196027d6c10b22
         | 3 => 0x884c5595046fe5080147be6f3b7455b5193794458b
         | 4 => 0xdaae11d33278d6ef65f3bc3c0cde236c5a7fd51e
         | 5 => 0x144789155c6941599a88920f299d96741da4792
         | 6 => 0x1c3f6a057f0039de0077de965e8994cced786
         | 7 => 0x255f003adf78301b88e689609e4485a9e62
         | 8 => 0x2f6559567b72191ebb0ee202d0af1ea72
         | 9 => 0x3a0d2fd4504efc36ca1b5ce91c39331
         | 10 => 0x45134f0fbe0401649ac983e6f15fc
         | 11 => 0x503a6b13ed17a2711e3493f188d
         | 12 => 0x5b4d07fdd26945099b174b03f
         | 13 => 0x661e13cc694466848fd8432
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2568f111121ed7290909e3aec61bdd7a19314df296631810
         | 1 => 0x4f0a6ce781d1f8088f46e49e424cbb9e14f358c82c8823
         | 2 => 0x903a843230f83a1a548e3b862cb52357224601e0770f
         | 3 => 0xecc570f07a8ef45430e65d2ce3318b35d59f6c3cb2
         | 4 => 0x1663c594e58f30b6d1a278db8cbb1c60547bc8803
         | 5 => 0x1fba11130eebde4f5529044ba30a75bbc8c5b5c
         | 6 => 0x2a9d25ab3550688f8d135fd6da98b1a34aa34
         | 7 => 0x36c4a8b3cd9101b867522ff28299941c7aa
         | 8 => 0x43ddc6f69ce9c3338df78e648e905e6c5
         | 9 => 0x519467970d1fb2cbaa37bf376a734a8
         | 10 => 0x5f99457c2e728e30803024e26970e
         | 11 => 0x6da564968ba1b2bbb119b2f58f8
         | 12 => 0x7b7b9c29a494e5e20c5c8b990
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x4d44162c8c06fe31bf2d5749f416feb1f8c919642079ef2e
         | 1 => 0x934ad8cf18bc0569761dfd970d700c7c5a086241a388d3
         | 2 => 0xf979029c5a037fe0dc1d3d6d2a5903284ed3f2313993
         | 3 => 0x182e31f153f3214668b35265acb202ebf000960b0a6
         | 4 => 0x22fc225522c6337aacad8b84e9088cda491a5c503
         | 5 => 0x2fd7844d6b21f982e117f7457465d853a975d72
         | 6 => 0x3e7434280e58464330d2b2639485e0e41a5c5
         | 7 => 0x4e721186028d4572d899172a014ae911cfb
         | 8 => 0x5f69b1ba88bd23439129138f477893e3f
         | 9 => 0x70f5ac2be3ec5d451a9b175d58c7c04
         | 10 => 0x82b877370114681c8a6bab85b4d79
         | 11 => 0x945f8652ab01d7f6e55503672f8
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x914711348bf6848324fc134b91b2520ba1eac83f60239e50
         | 1 => 0x10039d1cde721f125a15dc788f5eb7fae19065261b9ddd3
         | 2 => 0x19988fdb2bf4de87b6451e9ef7a91ecc479ddd29757e7
         | 3 => 0x25f1d22629d046a98166c5a87a4c89a3bcba67677fe
         | 4 => 0x34f6f97176df20b8094939afca5e7d37586ac4d79
         | 5 => 0x465eda3659dacfe55fdcdae0583931d76e12164
         | 6 => 0x59bebb69cfac3c9e20312684caee92f7cf52c
         | 7 => 0x6e9abd81eaecf030c146828be9ff1e55176
         | 8 => 0x8473598a0ea71e1b4208b20401459044c
         | 9 => 0x9acec62b25855a691a90d8c25322b2d
         | 10 => 0xb13e9be72ea6ee02eb2ec2b524115
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1002a3e39d682c31b03ed69381f0024e80ce3c111f184962a
         | 1 => 0x1a8ce261a169737f19cae907db273a379d8147d53ebf382
         | 2 => 0x287d917bff0e480b0bb16f7c14e87962debff27db16ae
         | 3 => 0x39d7e6b71d0913cedeb64cf9bfa00e7126cf4875312
         | 4 => 0x4e5fc1467066f3bca54cd5087a862c3a72bb5fca0
         | 5 => 0x65a5fe4be8ac4ee1f877c023c2853819037080d
         | 6 => 0x7f1b8be4a8dd3eea797ef5d4511ecc396ee3b
         | 7 => 0x9a23c6a7ef7967bf0cc7783042d67563422
         | 8 => 0xb622b599f3b8f1b2fb188c0bfdd419d0a
         | 9 => 0xd286828a2b3a84a322056527dc0b6e5
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1f4454278ecbce98e3d8a99e34e7005510dd25af47a
         | 3 => 0x3a1f0d925e76687efa06876286bbdfee59fc0ddd2c
         | 4 => 0x223b7434506d80006c3e016aeaee7f1999fc3cf3e
         | 5 => 0xab760ed807dd8d0d7870b7290b7508da7ef6a36
         | 6 => 0x2312d70a620ae0a3d2e8ad6af4d6dc152c4854
         | 7 => 0x5459a2a16dc9c9c81f563b787ba6cd8abb70
         | 8 => 0xa42eae47f56b302ce160fafe96ab8929ce
         | 9 => 0x113be7caa48008a4b52a8956efd9ab602
         | 10 => 0x1a082b2107b2e6cd1fd3027d32c6c42
         | 11 => 0x24598be99921cea2eb3b9bdfc0f5d
         | 12 => 0x2fd010fe0a587cce66d065af510
         | 13 => 0x3c089f1f9c3eed791929f90d5
         | 14 => 0x48a6332bf03b86a3aa9ab07
         | 15 => 0x5556cef99359c802b5226
         | 16 => 0x61d5727d0c2176f98b0
         | 17 => 0x6dea40f16510c3410
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x2d6417c44d5cf22ef4122a5f1a24406f7b96416a113fb86
         | 1 => 0xaa1324f9f675577b333ab0c4d5579e3381dc4b406f6ce2
         | 2 => 0x5051f1cd47805378fbc64ba90e14cc2c9b45e5ad81395
         | 3 => 0x132a8d4448b3dafa6af1d0680b34d7a14e2ae22d3868
         | 4 => 0x34582c93e22019795fef0ea1053329eb8c7a794fd1
         | 5 => 0x72af8ebed92f4b7b6269f1bf2188d45997a761c3
         | 6 => 0xd501302640a9e1827f3a80386ddfd8567e760a
         | 7 => 0x15d29feaae2990b144b8ad52073100a749480
         | 8 => 0x208aa6ce4e168409e8add74538455e16d1c
         | 9 => 0x2d21cedb7f3b9593d745f787438cc231a
         | 10 => 0x3b2a9cac1a76be24ec20a97b15a1fe1
         | 11 => 0x4a32015b6b547da1924bbbd3e6fa7
         | 12 => 0x59ca92f5b017d820a4643b5e354
         | 13 => 0x6992a8c4a03aa53d1d6d8211c
         | 14 => 0x7936f03e38da336ad36bdd6
         | 15 => 0x8872d1d431dee2b32cdc4
         | 16 => 0x970f9cb9f8950a5e62d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x222efdbb8fc05d711b70a47fd5da9a5aec9f9028a945aa0cf
         | 1 => 0xae151ee97e2f0857a14bcba135e6b02a190776523cf6b98
         | 2 => 0x229c0d9ee2e79d697abd2fb94cd1fed6086db1bd34af77
         | 3 => 0x534c56fabd5c4b794306cba6c6f4a7932645f4338998
         | 4 => 0xa7123859b12cbda99c7998da52ebe405b9a08f04b2
         | 5 => 0x125458c2400dcaf27215c59702f8c783ed9b58103
         | 6 => 0x1d05e2161bd2cc82502dcf0f8cc2cfe89706ae9
         | 7 => 0x2a5ff68bfff15486c370596e3c83a40b30cb6
         | 8 => 0x3a048ca7d241eb7ae41169e799610bc7d69
         | 9 => 0x4b7680915689b9417dcb99c569d2548ed
         | 10 => 0x5e2e679c7e48923d5bab347d7cde876
         | 11 => 0x71a8c468de3a408a7f34cdb87659b
         | 12 => 0x856e48c050e1ed171fecc11c420
         | 13 => 0x9917b9df860135ea55b198323
         | 14 => 0xac4eff5a670931e32b35fc0
         | 15 => 0xbece89cdaf15532da9869
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xdb80b738efaedc03f9cb14da921c22c7b7030a47c4ba54376
         | 1 => 0x2a98bd18635a74ed98d7318cd44b2efb8fd2e7fecf7fa768
         | 2 => 0x649fd4615ea99434f17de76783c42fde9453ae4e559fbc
         | 3 => 0xc732c1d29bc36430339f7761c30ffeee4fbbb16913c8
         | 4 => 0x15b7156d9e6a1990e5bb7d439d82217900ed17dd8fe
         | 5 => 0x225ad54bc51fcfaf143397f7fc4ff38c53f363c37
         | 6 => 0x324b2635e402047fb091d04782557061ef53526
         | 7 => 0x452be32785cab33f1ae6b7e67b252de823cb0
         | 8 => 0x5a72ab7fdd3683aa091ffbdf736be913fd9
         | 9 => 0x718061d3f9e8658303973b7e79e166161
         | 10 => 0x89b4531de68cf0b6a5a117bf4c9cb4c
         | 11 => 0xa2786902ff9fe9ed8cc377f935566
         | 12 => 0xbb47b7163dacfa3513e2778a01c
         | 13 => 0xd3b119173699c17f4fe1f8201
         | 14 => 0xeb575baf00f070132c251d0
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2be15ecb70d95b947c93efbd7a1ee79830ea52bd229e969f09
         | 1 => 0x6b59e9211fb8318fa4d91c49d9f41382d57eaea69d42e088
         | 2 => 0xd8e62f094fc511e68f5ed2b5f4854a79d7843fcb3b3543
         | 3 => 0x180158db4145e7421799796afc1d6a9ea8d75627c98a5
         | 4 => 0x2681532be87d881ded8793d03c8590fbf06a9a53c8e
         | 5 => 0x391e12a8cc4ef73132555af8dd0c313c57eeeb931
         | 6 => 0x4f89898aa65aa9ca464095e65f6e77ea1735619
         | 7 => 0x69319f1d939b6755cd3555360e80087bdd9ce
         | 8 => 0x855e9ba2505bd371be176523f16b2ca84f3
         | 9 => 0xa34cdf28f9d0e8b74deec611fc8e6cd01
         | 10 => 0xc23ee4022052b7bf3795ea296114fb7
         | 11 => 0xe1880b72eaba6ff7205f317918d6a
         | 12 => 0x10091efbd69faf544ef6168d4977
         | 13 => 0x11ede093e9d61f25a120056ad5
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x69769dc29fe52c45c7fadfb08cdef7ae58b3a0af3d89ed0edd
         | 1 => 0xdecbfad96ac4939d28e4f1f879119a9050d9d24547568068
         | 2 => 0x19677d6d9847577482644267a9645c912b8032b626fb6ba
         | 3 => 0x29b1f1fc4fe535b84d9b5d3c4c23a3d98dbd7c1246e27
         | 4 => 0x3f11982dfbcbe7ca3c4bdea04f483ba84e7553c99ba
         | 5 => 0x595862a834c7af0db48b8dd2f2b3a67dc27f0be6d
         | 6 => 0x77f7fa26a76fb9901f01f1b6f7773cfc771ac7b
         | 7 => 0x9a2378e1568c098ecc241a373cf95a107bbf1
         | 8 => 0xbef0c75b3293235b0119988f6960209ac4f
         | 9 => 0xe572905ad1a5b2471204ed6a0f0a030a3
         | 10 => 0x10cc96cbd6c9562d83ae4b51cf8ba1a0
         | 11 => 0x1342d96e48e816e7a28f7e09a3c5da
         | 12 => 0x15af3339729bdfab8a344544f6b5
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xd9ce2fd38becfdde0b46c52246b8c41232f79346fb78d25550
         | 1 => 0x19f2304b26e32400038cfe18177929ba5865b4bd7c9cf2f3c
         | 2 => 0x2befb21e358742b09979239d803eb658f510e8327c1bc72
         | 3 => 0x441ef6408e38e334030648cad9b3d8249c611199ceee6
         | 4 => 0x62887bc3e35fff2fbf9fa2266d1b57a19beceb7b4b7
         | 5 => 0x86b4ba677969e0456d740d18710daeb5c20edb5df
         | 6 => 0xafcbbf90ef01ae524844434b3e502cada4bb40a
         | 7 => 0xdcbd99490704a97c4e8f9ea25cf90819545bf
         | 8 => 0x10c6631b35f90852d16a9c43ea61bf0de795
         | 9 => 0x13da785c14c6b7c66b33e8967556f6f01a
         | 10 => 0x16f7a21be1df47a0061cbb1edf2526ae
         | 11 => 0x1a0f5db34a682fa2bf261176a2324a
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1997c7929db69c96d5cbf070751751dec00b4b122dc2c63d5bb
         | 1 => 0x2d2142b9de94bed66907b3d6bde952bccf46804468d401104
         | 2 => 0x481de5e6fb29008a0d083e2b8dc6728beb65bae0f2f8f85
         | 3 => 0x6ae1ef54e9d48f7d70e193a29e4f75d19cf4151f24d7e
         | 4 => 0x9526a0c2eeae7b4532c16ad73907c306b8fb945883f
         | 5 => 0xc61bf067960e4314fd09986b139b4fc0d140d503c
         | 6 => 0xfc93959259412c93d80bb2866a75aee929903b9
         | 7 => 0x1372f66070d0f9201dc263a22214a6e8662a11
         | 8 => 0x174876d40af8c4eb8377e45401f6bbe7e39b
         | 9 => 0x1b34462e6482fe81863ea29ad64859f8f6
         | 10 => 0x1f22f825c7af0cb3e740daf056a1c56d
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x2d1f75470f8c0bd65f631184b868aaea65e03921d6a13c479e9
         | 1 => 0x4ad046e83d65fce8bc93970a670564db689e505afe8064f6f
         | 2 => 0x72114dfb4b7463e1b6c411b6004d9a8b5517e5a4c94a369
         | 3 => 0xa2e93b7d131ed242c1d85682cdd82acc02ca98c7a0ba6
         | 4 => 0xdcac3e7eab028fceae529bd83be350d20f23f2c52fb
         | 5 => 0x11e1f06d577b139cb98ce2347d29cedd79ef77c001
         | 6 => 0x165acbda7d7042f5a348da06c80459e34fa526eb
         | 7 => 0x1b19ae6f75fda62c7e7b18d24a6616a4490731
         | 8 => 0x2003186ea5167febdaf623d8fc0e6368d662
         | 9 => 0x24fd5c814fedc908851c5751fc9f8af158
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x5822059a82655fc733fca9ed7be5a5e0e209603f73a3f
         | 3 => 0xa418c80417208decae0b13766d6e66e5dbace4bd3d8b
         | 4 => 0x6064d7b41234b35932d2de1ac80f225e9e840771097
         | 5 => 0x1e0b5a8f3e9e314e0f827e8fde82e96476c256105c
         | 6 => 0x61d932b6028da7f22dfd049469513e22b17a7b1b
         | 7 => 0xea20e104a743ff5343e383ac4783afee6b8fcc
         | 8 => 0x1c599477e3428d17945e07554041366d0a382
         | 9 => 0x2f6af85f441d2f995e5ebb826e9a1408f57
         | 10 => 0x475d90272ab6a47ba1b886f8e36866653
         | 11 => 0x63555585aae92b2bb373e7fab3aa038
         | 12 => 0x82497c2777b0b1ad0ecbc35ebaba3
         | 13 => 0xa32be09bdcd282850bb412e3682
         | 14 => 0xc50156e83f2913d4629ad6e0d
         | 15 => 0xe6ee448663364d5889c7fd4
         | 16 => 0x1083b527a0283fcbff9d9e
         | 17 => 0x128554eeaa4042fa8fbd
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x7f9d82dfdcec84a65ba893e9f543e93357bbdb048b9852dbf
         | 1 => 0x1dff7ce67841b983707a36b2335949c75f3cfd7aa55b91ca0
         | 2 => 0xe2657616593908b30c35dbd49c9fe25862cb573e8897df6
         | 3 => 0x35c9a55bae5898fef557688b9467d871c89a0cbbeb348a
         | 4 => 0x923c1e1bc242ebe2c0879809351dfcc9258950f8be9d
         | 5 => 0x13f01a4ff643ae474721fc7a5006d73af972d491f3f
         | 6 => 0x24e03f5b8bb1cc7171932be1e98cb4832a35b3077
         | 7 => 0x3c369403e6174aa5abee0c434336753208db64c
         | 8 => 0x59782d54544d3e1cec0d2e1d4ecda404a0ca5
         | 9 => 0x7baf80d0e05bce8611c53cf0812cf3f2e55
         | 10 => 0xa1ac832f5dc20c0df694dfb5ba44589f0
         | 11 => 0xca3412c9a1fb3e1bdd4ba3deb1240bb
         | 12 => 0xf41d9e6f730bd215064ee9e08edcc
         | 13 => 0x11e62cefacc748796b023c7ef1bf
         | 14 => 0x14825b4943fd99c620c120a36e
         | 15 => 0x170b12e5fc5e9b79e22b4cb2
         | 16 => 0x197762c86b9f4ade84f57e
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x607b8a090ef57dfdf033cfbbcf4f35a4d99f2fc2f31d7ca0685
         | 1 => 0x1ea9ba7876508f8be80af438352e4fc12466120e92657e5c3a
         | 2 => 0x61253d59ccefcb0b344c1825c7e57d09200505467d347fcb
         | 3 => 0xe8c27bea01a737703016a0a59d5b93ef60afa2501a6b26
         | 4 => 0x1d0db951ec42384694427e5585c7c0720d1e229e366ca
         | 5 => 0x32cc1e4ca52eabb86d1e1feca29595aa89176f9ec11
         | 6 => 0x50229167d1363e6123fc3afa9d6ea968fc6ba6cf3
         | 7 => 0x7499912cfe1682ce303089b099cc91677915a83
         | 8 => 0x9f23efd073a956128bc3e54b3cc32a1b10484
         | 9 => 0xce64d74cf22d0af4f7d880a8a3ab99495c0
         | 10 => 0x100e865a380c2181651eae90903b282c46
         | 11 => 0x1354974823a4dc77bdaadee16f782418
         | 12 => 0x16a46f7414401e88e85e1743614d76
         | 13 => 0x19ecd89d48b11f6b5b12738e01b9
         | 14 => 0x1d1f97a67e6820f6c37b7ce484
         | 15 => 0x203148674c996fd824f48fd3
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x26ad682bd6e5b39ab8b22a65813d9bed1f0d9670c79340294a9d
         | 1 => 0x77aded9f3b3b0a5fe254d34ace5b777a457c112674611dc905
         | 2 => 0x1198001fa7ea702fc98922f41c3891a4eb69ffd69d482f1e7
         | 3 => 0x22ae61060896d9504cc15b53eecedbe09e0a64dac9dc8cf
         | 4 => 0x3c4062ad3a8c8ee5101f80a1d0f173a90839ea58d7d72
         | 5 => 0x5ef89c48c5301925a6c6d677fc82cf28bd15d62b93e
         | 6 => 0x8a8eb9ff06534636100532941bb64892cb7a27032
         | 7 => 0xbdf6915a36e008d389343ebc1f11d7de76265fa
         | 8 => 0xf7ab6c87069320688e18bf378c3c617ee1e1b
         | 9 => 0x135f612a61c6483e96d9451cdbbd411cf79b
         | 10 => 0x177203eaf3952a984d49b9eb4678863a1b
         | 11 => 0x1b9949e525eb7740ce5314fab8524952
         | 12 => 0x1fbef64722603200385757acca4247
         | 13 => 0x23d0450d1ed3e903a331d9a253db
         | 14 => 0x27bde42d1ea6be391a72d62260
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x7b6a34d2e90a459a50d1a2da20712d33d57d1214c99a387c76fd
         | 1 => 0x12cc2f7a7a2d1b2f5ebba3686971c0d8c8b5a5638562a5f1eb2
         | 2 => 0x25d23a9fd8cfb8147f4855d9c4616dfbb0fc532840b3562ee
         | 3 => 0x42b492c500a4471f040c1cb866e4508a3ca35febcc59d5a
         | 4 => 0x6a9953eeb0a41515482fe2fb7ccbbf7c6f19d026f9be2
         | 5 => 0x9d94453ccdbb782a262136e4e459f1e429bf610a978
         | 6 => 0xdaba79ef66e53581039ecfbea852cfff1011c4f65
         | 7 => 0x1206cce87d0b57e13b5c58affb81b15101f33ecc
         | 8 => 0x16cac967f0440cb9dfabe11d110007bea42f9e
         | 9 => 0x1bd617f11a0a5803b5d066204c2cf22dddb5
         | 10 => 0x210896e2c63201d1b6b8b9e1f3957db75a
         | 11 => 0x264546cde6d129b60b68259bb1b73975
         | 12 => 0x2b731b96d20682df7d39f09249d2d4
         | 13 => 0x307d315433fb34f1b707038fe6bc
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x127e3e49ed84d1825929feb375c3f26cddc9586745b56a794ce9d
         | 1 => 0x26ea261cdce6ee62ba559279ff2c28f7092a9f0b0cdd9bb6c9e
         | 2 => 0x46b60bf292c3996aed0313024515f7da9b56d700552743d41
         | 3 => 0x739d75b73dc290873b2fb44a740da0f18cc0ba4461ee2bd
         | 4 => 0xae43b73f277564d422b4bfeaf0ce88c1297f6528e2f4f
         | 5 => 0xf60f89a522325ad6b7390017850e0e0211c5c6a4929
         | 6 => 0x1496528540a22738d86cc003a3b50c41a9a1e8e6f5
         | 7 => 0x1a605d7340829e3a5a3f4fc6be308f7cd7307a47
         | 8 => 0x2096bba2deef95f490528c9906a2e39dc5b1c2
         | 9 => 0x2710fb3bff16658d8ed95e962c1e12da5c7f
         | 10 => 0x2da968a27d154cb945e579486e6be43d5a
         | 11 => 0x343e98e5899a4e546737b03ba054c505
         | 12 => 0x3ab40b30006567bb38073cce5a886c
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x261a7f209387f40bb449c96d5e2ca3012d56e7b4fa12cd39cc172
         | 1 => 0x4858588ee2ab5de6a1103aa3945915f1db403638dc4e8ca999b
         | 2 => 0x7a09b039d8001f56326cb0c51a8d31c48855f6ab29f70eb85
         | 3 => 0xbc87bca292f3fead49541b09bc5f7694a2128148e9e434d
         | 4 => 0x10fc892ccef5312c231cb40957b579d206eac2d987c823
         | 5 => 0x17266bd54e659472688222f1bb0d1fd2596ee06395c1
         | 6 => 0x1e1fcfee912489b83f9094db7b784754e9b615b801
         | 7 => 0x25b97467f8788711a30b64a30aba5c3d6d68526c
         | 8 => 0x2dc147cda70da883a265d759ea72483afb67ae
         | 9 => 0x3606c73c5a8229b9c80ad60212f2e3245048
         | 10 => 0x3e5dabd581fb56958c9a8dfb31c8e1bf89
         | 11 => 0x469f462ded553d8c71815513c70c2f1f
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x477ae35d3b832688d6cc5eba2b69ff90732a973c0fb8f59d56703
         | 1 => 0x7d92b59d3353529a1fe49a07f3266ed992105595a53746062f3
         | 2 => 0xc7ed99770058da3411786d9d0a2320e3e71b71828cb3e6fd5
         | 3 => 0x12749ead27d7d198adb0f10fb2296523a5946fd579545d7c
         | 4 => 0x19abf0707affe3a108ab18a4563a6fcebcd4f2ad7fa45c
         | 5 => 0x21ff31ad7f7fad72137cb9dd8faae0add25410bf3d66
         | 6 => 0x2b395a9601c4d19ff2c1421cc877dd8b4546b66bb4
         | 7 => 0x351dfcf27991611c038822bc4744e4943472f699
         | 8 => 0x3f6fb49a481795f9209acb109427805363fd58
         | 9 => 0x49f486c055909b3cdb9e94e1e2e9c34a7428
         | 10 => 0x54786c0096ded8eae5670eaa8ba93d0e7b
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x7dc47d277401278b77fd7e349ecd672e6c7692981e4d5f89f20cb
         | 1 => 0xcfc3a51ee7a5e0d9ca0afb90aaf66d293b2bb300f2e2dcd8b06
         | 2 => 0x13baa3fda472f1779bf6098ff255738f29c6414fe3a87b52ae
         | 3 => 0x1c1596d586c36e912fdea3a5a449471fc3bf25134951bac3
         | 4 => 0x25ececdd8b9091ededad9202e7a46e71c9fe6ae5566eed
         | 5 => 0x31089fed382be23a548201a04f31fa389cb53fb0d795
         | 6 => 0x3d224390302aabbe591ce7f76b29acdf8215f4f2c9
         | 7 => 0x49ede98bbcca7aa9b2b3af7e084c6f3e5cc219b5
         | 8 => 0x5720dd5abc4273766c7666eda897e8f7594965
         | 9 => 0x6476008a1be7ebeb2c7dfeb21fd4f84ee5f7
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xf004ee77590c66bf33beb90f8f5ec5d7c72de8ad56e9ada
         | 3 => 0x1c1c98e485ccf3fb142d916dac3ee51258fa64c5191dbca
         | 4 => 0x1048fa2ea9c4f79a58d116f32dab56862539dad152f181
         | 5 => 0x50417adf98663e2eaec8380c5cfa9055970aa7861c01
         | 6 => 0x102d52e1e4181cede1d4fed90305fcda791787fd679
         | 7 => 0x2662dc5080879038fca5c37366d15bcf670b7b454
         | 8 => 0x49d68da60fb96cc5a2b8441a60a6e30e8eb132d
         | 9 => 0x7abc0a270c3a2ee26ffb0169fe086d9639e23
         | 10 => 0xb7b5b28fc6c7d66811722af297407bffb87
         | 11 => 0xfe753c51a184d59420522b35d2f856761
         | 12 => 0x14c487476b94da7c24caf2ad1823f3e0
         | 13 => 0x19e7c20ecc2b8a52dcc35aa0350e57
         | 14 => 0x1f2970876a392d56bdfac8abec21
         | 15 => 0x24677016ed84f104911a5ae443
         | 16 => 0x2985a418dc59b7c663c057c5
         | 17 => 0x2e6dcfcd4077070d95d097
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x18bde4baeda509f1af53b9058917390ee457dcbabe8f18c918b0
         | 1 => 0x5554c5ffb24f1b95b9905020e35dbe8158c79ca350958290e49
         | 2 => 0x26bf95643568aa714287f42c4c98eb47c5cb0d4a0944f75d7d
         | 3 => 0x90d67f60096aac49e4b98bd90888d5151fc1aa3da3945b25
         | 4 => 0x185447e7dcace5baae2ba63a0496dd463ad5f19517196f5
         | 5 => 0x3498b258a92be8a8e5a6ca044ed1410adbcb513fdd31e
         | 6 => 0x608c1c87c258eba1bdf64c9570f9ee672a28aa48793
         | 7 => 0x9c9f734fdbaa7868bb01c95cbbd8b2d632c974a7f
         | 8 => 0xe763c758be3decbce198381f1f44ab398d2cd8b
         | 9 => 0x13e3ee98d2d7a45ea9b354e5148eac3ecca848
         | 10 => 0x19e1243baba0527a6c5f2f433c79207de658
         | 11 => 0x203b2986c0f88b51a83ae5d02768bdb35b
         | 12 => 0x26c3075c2e9fdcfe00ab9330a06b568c
         | 13 => 0x2d4fc8e677b9b4fdc02ff97ac4180f
         | 14 => 0x33bf43cf82f6aaff57b213ee5713
         | 15 => 0x39f5ff38a87d228802c692b8c7
         | 16 => 0x3fdea4f5bdba88efa25748c3
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x113711e053fec9b8007f3fc216d7c0f896b08a2aede46252aa5855
         | 1 => 0x544c3178a9f7429d89f7071e855dda618216dab85a0948a3b114
         | 2 => 0x106251ecde128eccd485fc864238ac18e25c79b77959017fe60
         | 3 => 0x26c57cff78250715691e241b492675f94b28a3cfde76c8f41
         | 4 => 0x4cb55b52ac715efe65a6f4e150a78e02a28f9151feca6be
         | 5 => 0x8518e5afd267535316c84e2ee454ce80b3f2698345f27
         | 6 => 0xd09b11e75fe7f5c3e164a82481fa910b649fcc98560
         | 7 => 0x12dcdcc2105cf060442121b3a757b5edaa223db24f
         | 8 => 0x199d266cbc403407a24ece4efb23dbbdc6a37ca7
         | 9 => 0x21111853dd7ef1cbcb71610df737eeae9206ac
         | 10 => 0x28fcb4adfa7c90c701f25f633e43e7efb69e
         | 11 => 0x31274a2312c0aa658abcf4072ab15a190c
         | 12 => 0x395e9bce2089e86b91210ed5af3c331d
         | 13 => 0x41782a2d8d70384fd787afb0170b76
         | 14 => 0x49515374b7418f2b5d4d883a51e8
         | 15 => 0x50ced07378f719b09d2a49a726
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x6a58f25048e5aa2c43cd70699428a2ef844cf318529bbe6f123a0f
         | 1 => 0x142fe37e96f88e1557ce7d60733f4c0a457964203850304d60aa1
         | 2 => 0x2ee92ca769693fdf46032781855814b4f5fc1525f7a6e1abfa4
         | 3 => 0x5b9fcd635d83428938675a56b31bda7a6afb05e021939997b
         | 4 => 0x9dfd35140ff2c4817f1eaca9199f0cccae2cc944a12cd61
         | 5 => 0xf7713d71415db6eba9204cf19c55e0e86db93dec5f96f
         | 6 => 0x166fb20c3ceb55f88cef1e3b831af4da4fee8b2b95b8
         | 7 => 0x1e9b10ff5daf71bef2dbcf8ee55d240c255d53741b
         | 8 => 0x27b893abf68d7274d51b8842e6f41ff539dd63f3
         | 9 => 0x3180e8b8d8b72c04cf98d03d878a24d83de4ff
         | 10 => 0x3bae1a30fc91dca5c3ad729cf4498694522c
         | 11 => 0x460063e95eb7c3b775498dd5fac71efb1a
         | 12 => 0x50408f7b7f88d27b843f0ecf88b095fb
         | 13 => 0x5a40aa215186cb3f80e6acf83a47a3
         | 14 => 0x63dbbfebf4592fb803b5a2b1ee17
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x14db4288ed80c01034228d8c338d5246078975ed9a0bdccb526aeba
         | 1 => 0x32336b11969489a2ea1210420955fe466d6b0fb09336c9aaf42bb
         | 2 => 0x6412e5a9c254adda7de47c8349d582cc8ecbbb85d83650101ba
         | 3 => 0xaf2c21147ee8c1478f661e9184f916639e94180ebdd70eaca
         | 4 => 0x1162447eec1e5aff22477c02d14f4ae2fd958689289a6c48
         | 5 => 0x198d91305d12906ad2124274adccfcf4410a46a5153a21
         | 6 => 0x234a3d2604d81849429f1ec58d29329d3a52521b1759
         | 7 => 0x2e5250783e5d6a7d8251760f9e97ff706de123ed11
         | 8 => 0x3a5224758cc3cd8b92f9d6f7f281423013d26984
         | 9 => 0x46f380b51ba41e4ba6c82449a1d7cd0127763a
         | 10 => 0x53e4fd80c95aea69dfbde73aa0592fdf6d81
         | 11 => 0x60de244a7bb8bf7dfd3263b6cd65e25ac8
         | 12 => 0x6da134837240e31fe46bc114c75fc83e
         | 13 => 0x79fb66275c4fded4547576c6a6c93a
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x3183cdec9e5418c39a79cd88e19ea325c283d1edb44fbebb911da1f
         | 1 => 0x6732f0a4d6caa96fd29b93591a18be4265284fdea824d517da2ea
         | 2 => 0xba131a64cd9df9ebf765b148463c4237b339e4c4e49f54d9c06
         | 3 => 0x12e3e537e812020e49fbf3992b87fea0b0e2d5bcd63e22a585
         | 4 => 0x1c4f429070ec4af7498fbc88def4fdfa203ad4486132eee0
         | 5 => 0x27c4a24f5bbe86ed8e7e934b9cd2749abddadf6ff7ab67
         | 6 => 0x34fd1d55cc3117607c68d4ed7d02a8b254e82f2e9515
         | 7 => 0x43997c7327da6cd160e16de30306c7ab286cff0c73
         | 8 => 0x53310d8314db70b4b0e4eb03363415b386b48eb9
         | 9 => 0x635c9b90a234dd91f93398b5eaa0d949636400
         | 10 => 0x73bd499104356cd30d3a1d5b57c475e3828d
         | 11 => 0x84001e837cff83191c4cdff316a0b90215
         | 12 => 0x93df47b040c5c204781b540406276d77
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x655361ab2acc27f1c432728985b1ea346aee4eed2879bb07251a11b
         | 1 => 0xbed820cd47f0c1dd316ab5ba676418bef31f8d0f525044ed1a7c8
         | 2 => 0x13fc0d20ee91492c0a8e9ba0e9074b43eada03edeb5d624c30b3
         | 3 => 0x1eb0da034f44002b656a70ae4afd50b4b0c29c636d168708de
         | 4 => 0x2c02cf6dd3c24d1633dbd95cfcef318d1a0a62a735c5e4fb
         | 5 => 0x3bb1f29740e5e226b0322d6b053cd9ca6249615c879475
         | 6 => 0x4d571ce55677a1e672e4655a5730e882d19b04f2a910
         | 7 => 0x607689285d4de0e048dc8855301da2cdaefc1c1222
         | 8 => 0x748f6f8ece5b826dc1cd679879fda23523275688
         | 9 => 0x8926dd7b23a1677b7100623543e6ed4aeff63e
         | 10 => 0x9dce19f7f4c879f7b3510c4b734ef2891228
         | 11 => 0xb225aa277c52546209c4ae43bd2b25a32f
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xbd1465a977713d0d3f6d579647bcb87a712dab02b1a3292e3e16eaf
         | 1 => 0x149d7216585a0a0de199309131fac8eb8c0b5ed1a09f7f9f603a09
         | 2 => 0x209f0659faa602fc4d53f8818a2de1b2dbdb477f1bcc04f2899c
         | 3 => 0x2feb4e31fc4e418c28e7d6dadc44c365aedabdfb355c24c3fb
         | 4 => 0x42544d704fe698991f431106804439cd9e0aa1e68c9c48ea
         | 5 => 0x5772784237c370c2bf40f6666801ce8957f0f2cd08e622
         | 6 => 0x6eb938bdb0389688ca277a3acafcbcf68aa4ad5b53d2
         | 7 => 0x878bbdb5dad50fc906e0da66a726fa4b3b218a1fbe
         | 8 => 0xa14d3e5f0a164f24f3f1f8efcb80b9cc35ead206
         | 9 => 0xbb6baf7427a9b2cc650ebb9a42d6bf18ecb7e5
         | 10 => 0xd565b4292ad674b9c04d68d814ce5214559d
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x14b3c31a84736206ea3e7583088b2b90b7a4d8bda2ab16889cb13f01
         | 1 => 0x21fbcb4678e8f76426383559bb48f7325a4dcd063c7b204ae5b91c
         | 2 => 0x3357c500123dcabfb54f62387d81797588506ca22cdb3be24d5b
         | 3 => 0x48b7a28d7a0acd88f8f92ef4e999ba61e494b5fd4b09acf768
         | 4 => 0x61bf38d1c401bcd569c873a9ff3f7cddf9f2ca68be75c0ab
         | 5 => 0x7dd7a005f32db31f7a2d7be6a4cda3624ba0f62600be15
         | 6 => 0x9c4837542031f17c7f511fcd46018d58a11a4560ea98
         | 7 => 0xbc4d7ad34a0207e36d7efd9ffac0130be037867990
         | 8 => 0xdd29d6203844addd2bc5672d4f2f69eef3e8508a
         | 9 => 0xfe302c74b3530b89355fa5a163a564cc5df51f
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x2b5bf55698a886f4142b174da60e8a1af3374ea979080ecae5
         | 3 => 0x4a0760df13c8db95ff98e658bb6d9f64a5d08af0993364469
         | 4 => 0x291fe91a63287a34e69d72b88dc42934d653e77d0fdc6c5e
         | 5 => 0xc578c6f43119679e93814bd344adabd4350043f19900f9
         | 6 => 0x26eba20dc4d7bcf8660c3a62816a23eceaef63e85d6be
         | 7 => 0x5a922bf64d706deb5eee11e3a53413b8b972c0fa00e
         | 8 => 0xab4a1fad36dae4795ba20891aef6e8858656c5e94
         | 9 => 0x1187f2db018fce207005fbd4cee01e0a3606b585
         | 10 => 0x19e472637f6c70c98e70c46eae7b3117ead546
         | 11 => 0x236eb2124092f2afaafd7e678cef6b316466
         | 12 => 0x2dc263042e3b751d82355e7be5367b392b
         | 13 => 0x387f668b2bd1975b0f4174a63d9a11be
         | 14 => 0x4350f306bb2dda160370a59ab84bfd
         | 15 => 0x4df08b5dab1b023d7e1a289f1f8b
         | 16 => 0x58265fe574e69b35a5d18e40fd
         | 17 => 0x61c843ee23e5095b5303aa62
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x46ee4ef3f360efdec2d8b01dbdd18148e68c4f3bfe00002e340c48
         | 1 => 0xe5c851ed79c9479356e51fabecfe4e8875c477807109b288c1a88
         | 2 => 0x629324a120368346c0bbce752dea6299b6e0230c1edaf239f3b0
         | 3 => 0x16600987a66feee46b8ae13e619bae49b2ef2f13e5fedf6d41d
         | 4 => 0x3ae7ff535c2335362ec28c982d4c2c34a6d8b0561998af612
         | 5 => 0x7d233852d7240d54c04b382a24bc4acf5413188f9f46647
         | 6 => 0xe2226d37cb2e3cb120a9b6d7249d3cb20baa9f45d39cd
         | 7 => 0x169a9873ebb9b234df32732952f451012d125de2a613
         | 8 => 0x20f66fec3975b0ba9362c2c28fac87ac35053a8265
         | 9 => 0x2ccbcc6b1b6fc6b21dd2d6b0caf647f0d04a30f3
         | 10 => 0x39a4390889bca101b225fc118013ee5a40045d
         | 11 => 0x470cda7d67ad40c03c479cb0c017030c05eb
         | 12 => 0x549f66018d86d5614b5915e8e095c5e0ab
         | 13 => 0x6205f3f4b5404ee0b21f2a6df38c4841
         | 14 => 0x6efba343b88831b472223a787b34a9
         | 15 => 0x7b4b7f8dd8414550c0cd3544b9c8
         | 16 => 0x86ce9a9ce6f0aa5ce641c36dad
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x2e10866a79d306b953bdb3038fc0da3be68480c855841980291a1e2a
         | 1 => 0xd697d21d522c3b8244b54627bbdf3aeecd38691e6d505d9a975e46
         | 2 => 0x2887a823d51292332355a506b4a8fc79b9f54f236f56d39a3354d
         | 3 => 0x5df19b15d100a572851e0725fd122563321b6e62c1780d72150
         | 4 => 0xb6ba850298a9e8532dc44a09a5d78be62a8e9a5806479c393
         | 5 => 0x13858991c6c26c9d45e94f545b4debc60e5c37f523c57114
         | 6 => 0x1e2eeac5ab59556f24aa82b93629e49604896e845685ab
         | 7 => 0x2b1f9a81685aec8cbc9bb2f6c07d2bc6a394246f9ab4
         | 8 => 0x39e0d6964121b7b3de9381bfcdec74845c760db211
         | 9 => 0x49e8ab27c88d07472c714c01693fdce0d618070f
         | 10 => 0x5aade50e137932b38f7ac70b6ad624df7181e8
         | 11 => 0x6bb3f73b0c43de758609749f9ba04a618f1f
         | 12 => 0x7c909f993ab7cfce011f4528fabfed70e9
         | 13 => 0x8ced72230507291addab854b73a8960a
         | 14 => 0x9c8707b8c6c350edbc0a62028dbadc
         | 15 => 0xab2b021ccc950c20f311c51a67fd
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1118debc2e77859d709e62d4d6c75758f4f764cabee04fa0cb3ae0147
         | 1 => 0x3243348c15c355fefbaa9ba79656180bc7a53e4f7286c9a0b8a00b8
         | 2 => 0x72412856093a7bb0cec6eb2e4d6b48ee478d4c6541e9bd2d648b2
         | 3 => 0xdb469c6d845139eea3dc6d024a66dbb7c6d93bc68f59d5ec994
         | 4 => 0x1746d21c908d324c5d5c1da140942a0d857df429b9f3882c6d
         | 5 => 0x23f69084a1ff1ed9bf104738a4dff284fe933f5980718dfa
         | 6 => 0x3386473351077f2f7c92313d208f2d796cc57234f9b4e1
         | 7 => 0x45785d155aa90c70162d79926ff41c878634da974cc5
         | 8 => 0x592e195adad490ad7708fcdb9fd901acd3c66f58e2
         | 9 => 0x6e017eb314b209704f229305c4007d6985916768
         | 10 => 0x83566d87ca94f1f9658d225e765656033d7f1c
         | 11 => 0x98a3f006b0b8bdab309399849d8bd3364c0c
         | 12 => 0xad77e6e1e8d377b58270ccde5ee0917838
         | 13 => 0xc177369964fcbc48591a5395042deaaf
         | 14 => 0xd45c0cb519e31d555635521c6322b1
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x34796afe7a3e571c37cc359f1a23cefe380645bfab793c02bc608fa1b
         | 1 => 0x7b31a22ec2b409667026152d90abc7aeaaf7454634391aea1364fdb
         | 2 => 0xf1045c6dcfa1ea20823b472a758e291c2ca376e668c946fe714ff
         | 3 => 0x19f4c1346038d6a219f6474cbc686a532e119134e7f61d981482
         | 4 => 0x28a4bb78f133b20aca5cbdd7f684e70d4a276f697e16f9902f
         | 5 => 0x3afcf81518e0545e0bfeb27038bc66f93e54559859fa1515
         | 6 => 0x5082772cf80c28016be987c58e00ea74b01e56bbbe5908
         | 7 => 0x6883afa3512b62020f1554accd78013c18da919d187c
         | 8 => 0x82398609969a2238842e221164dd58109fbe391a20
         | 9 => 0x9cdfe28885dacf487282c92f0ec827c8742ef108
         | 10 => 0xb7c4bd9ad743dc589ca8d3ec5413296caf6d87
         | 11 => 0xd24f7e1a196bb225eed73a48e55a4aa9b29d
         | 12 => 0xec0322890d7f2487e3083002b73907456b
         | 13 => 0x1047d50f72198c5227f0f585d1257e245
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x7aadaa41f6f747062a514d008885d9240360e4f4f216e73c27aec8020
         | 1 => 0xfa6e07ccab14e76fc21e0879217ad03e2f6a2e0f1affc7f0e505765
         | 2 => 0x1bc0d6f4f901ecb3613f02000e630184a01159a65075228daa6b4e
         | 3 => 0x2c6e6891ecb809e8533c1e694dce41697ca6918823b62f29d8b6
         | 4 => 0x41b8f750fb3ae6c39a3f7119a5c11fe245c43f00f469e5f6d8
         | 5 => 0x5b38154bc8b0302efdc82e157a6232bd598f34314c903f32
         | 6 => 0x782f40a8bace78b6e9a8ea59b615c09d67a75b23a8a20f
         | 7 => 0x97b57cf42ceb4aec75ede8c0211cd2d24d9ab5062853
         | 8 => 0xb8d77724954e1332763d65c0c13909e00991fc0ba9
         | 9 => 0xdaaefff46fe8b9632825ba5e5515b3ccd27572cb
         | 10 => 0xfc705f7a081f6431d6107f6850d7ad2ae06aed
         | 11 => 0x11d700f2fe34f7784cbb02862fe361f54ecb6
         | 12 => 0x13d2387ee8654b828ed2e70f41da51128bd
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xf80c324c8f73239d1debccef241d99072a887d14600b48a0f8580ab90
         | 1 => 0x1cac8834662f6e7ed6855d68b80cdd193ad592544fdd90e41b13d3c5
         | 2 => 0x2f5035efeffa81b6c9eff862889f0abcee106a8753ff2d3592cc6c
         | 3 => 0x47ae87330302409722231762928f8a03402b8f6b8f248caa1e7b
         | 4 => 0x65873c4eaebd5b69cb9dd19db1ca606844b1ce153e6698e472
         | 5 => 0x8822bb495d82d7b8792bddebafda26c2085dfd3a7203b269
         | 6 => 0xae7b836263471e3f68e5560bf5e93bfaffd7a0b65f8fbf
         | 7 => 0xd76ab2f1b38cdedece6092cfbb5bb779f363d1add223
         | 8 => 0x101caee9d87dc478c8671991e1f0dbe5526b3490916
         | 9 => 0x12c8ecdbda4b0c8b41bd1c2d59d79f2308da0aaa5
         | 10 => 0x156cc996c22d83a72dc26bbea418ef5f6b02d30
         | 11 => 0x17fc27880d2b39f1f7ace4529619383c54024
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1ca3d8885743ebc366d5f47a547623df67695c20a9b79d9cd4b921f05a
         | 1 => 0x31269487b003be5ccb41fa170a2509096b0860356b143b1a17c99ef6
         | 2 => 0x4cadd7582a7f35cce4a47da6bd5b5154fc2aa5ff0f6b7d8539f5b8
         | 3 => 0x6f34661209db5ddd600de477d15bbd5f52edc2ef11ee105a7bd4
         | 4 => 0x981f37528eeaea6b3230a619ffc4ad34cd807d1b1f75b58f16
         | 5 => 0xc65a79b5af744b6481ad80ca503a6632971b0caf4b75bb99
         | 6 => 0xf88d3bfe38088445f6abab2e684ab343473c1a10a626dd
         | 7 => 0x12d49f1f47ae17be6baf936de954f9216e71b83c97f6f
         | 8 => 0x16331ceda12ff9f68a34beccd05f923e0f4fc97337b
         | 9 => 0x1990a1704349bb9b6ea5ef69ce9964d6c3d702b2d
         | 10 => 0x1cdc647a6342c29f7e675ff64bcbe2ff6dfd58b
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x31bbe7279bda9497c954b9966bb67fa4779eac1973f75947ac9a1fd59e
         | 1 => 0x506c63f12c4b0e8d477d065c52ecbfd7c7a46fb7ef2805d08978d9fe
         | 2 => 0x77e4e788a68ff30c67ea83f1f7345d2c34533fa9a5c2512d6ffc80
         | 3 => 0xa7c00b7f121a44f66a10b661dc2ade17c5486b48b89ea18e6ac5
         | 4 => 0xdef3c3651aae2486ab65afa52d5b92a9b1ea569eba4eb4f181
         | 5 => 0x11bffc9cd509856130546cb8c44bd5645a82cc1b700e18bcb
         | 6 => 0x15d2a796e06005b01e7bf0af6d9582b12082534218c65f0
         | 7 => 0x1a0b4a9cae07199ef316e26ec5236d3114e661da03a0f
         | 8 => 0x1e4fd31a8883e01ca1a8052c3e75b0e2fe95a1c55ce
         | 9 => 0x22894f73bf73b4f942e934d15a70a1e80edbac020
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x8447876f87e1fa4df436bfb40fbdb9cf36baea8538e5e557526e
        | 3 => 0xb6221ecf2733002af5573f1425a8d46de3c5326cf95cbb3aa43
        | 4 => 0x5ab2d2caa225d93f91ae2fbb8e83c69c31129112220ac66eec
        | 5 => 0x18b64573b6ae6436a3be063dd6bca99be69e22d6c6cbfcd47
        | 6 => 0x48172cb953c71899dc04ddeac0da53bdb76318815c4bfb0
        | 7 => 0x9e3e2d0dddd9792d7791b9d41b71faf3bac8f3e8858d1
        | 8 => 0x11f8fcbb273c0e2e74b7e4df7c9156788e8f7750345f
        | 9 => 0x1c94f4b4411dbd4a834a2e40aec237d123f078d028
        | 10 => 0x292a85cb039eaa4271f650d99f70ab51dddc0b08
        | 11 => 0x36f2a15e3e410b3ae31cc2e8e58974bb9e245a
        | 12 => 0x451696de3b408a4f92396915a273337f1a12
        | 13 => 0x52d04286a864cc9071f58860fa2b606037
        | 14 => 0x5f7d0b4baea28bb9588379144a4af536
        | 15 => 0x6aa58abb46c3cee80fe45df65d15a0
        | 16 => 0x73fd56145c7d881db7e6333a68b2
        | 17 => 0x7b5e31d901ddf576ccc1babf09
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0x18515e5181d1dda7bd9bd5004e59efbd17932e00e24b1478c7f312aaf
        | 1 => 0x25814c2671ef26f7419e71405f07bdc66fa94e1a09804707f7e5694b
        | 2 => 0xdd7ee8edcf0b392a0f2dd38b0a9894db6c47f5bd38babdfef77bd2
        | 3 => 0x2d926684b82593980349ac0a105a31d12d3702dd4c48f6bf2ebe0
        | 4 => 0x6f96be2a65b5871232e9707e3f433a92b9997fab7df1076f0ce
        | 5 => 0xe07075a67827341ba7b6185e7ae1d5e43c249e0d7bdc55b32
        | 6 => 0x184efdac6bc5b34c0a41ee02bc29d539ac1eb07b8872cc4b
        | 7 => 0x25a72215ca2ade1c9e0393c668af8f5a1277e8fa31115d
        | 8 => 0x357ffb0629339697c0c565f01c1716ba5c882fed12a2
        | 9 => 0x47046be73ee90ef00608b7bc0388a70476dd2c7a4a
        | 10 => 0x5940f0036180cb8c36350ee63ced225625fdeb5b
        | 11 => 0x6b4728cc0dcfe3d488cc596229c203b2896d45
        | 12 => 0x7c470f0caa5142a91a236b953755ecb8e8b9
        | 13 => 0x8b9ca7056043df27b6f0b02d44afbadf44
        | 14 => 0x98d441ab08ce33ec859eb8889916f0de
        | 15 => 0xa3a84a2b3bed2c43a427bbbc0e317d
        | 16 => 0xabfb5fda8f2bdd7e167bc169e0d9
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x754fec92c3b17fae15d3dc3bf5d71bb1b0d933faa6b461865a285a5efe
        | 1 => 0x1e11a00e3dafacda477c81ba400dab8a5c5ce5d392687fd63750fb865
        | 2 => 0x52bc9dc05ccbb7feea6fc931b6681f154bd7dc2b18d994559b37a9f
        | 3 => 0xb26caf7d57d2d16c8695c82016ab5f9674eafb10bf694470af8bc
        | 4 => 0x1490abd59a1fc76d4ae0d2f724d6e72a8b7671ebfa45f879e72d
        | 5 => 0x21c4df70bea6ba0f24e6005302f6f5cb2c6534409a120e6b48
        | 6 => 0x329835869ea6be61a846755942996f07b2cd2f701ec56c2b
        | 7 => 0x466f50a767b5c1e0754c51189ff10c7657a1fa815283b1
        | 8 => 0x5c5d85a3213632e6cae214cb3d23d3669f1e46a53bba
        | 9 => 0x734b445e452505b8c3462dc4244640d09711adec23
        | 10 => 0x8a1d055749b2af193ee2ae11576428cba1ccea10
        | 11 => 0x9fd2654b9ed7acfa14c94fc35723ce0532783b
        | 12 => 0xb399af84ad4f4dec071d4d81cdd02dcd4888
        | 13 => 0xc4d861993fd925184ca1f3faf01783a939
        | 14 => 0xd32b4cca76e037033cf296e8ee2a3557
        | 15 => 0xde615bad4856f28c9b1d95e3c112cb
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x273fefc423bb3e595b165f9a2f30d207e26ef6772f0dfca13d13d1e7a08
        | 1 => 0x68c939428ac94d7d4624f59df918c699411724c75afad9b87c7cc75fe
        | 2 => 0xdcfb2ff558afed4f070e83f24e502073bece9c872abeb8adb1cd01e
        | 3 => 0x1909b8ae192aaacde5578add3397d3ddc7c33ab4ee2ea7ce720a8d
        | 4 => 0x28bfc68679b4304f446bae98ea782a60faf8fe83aaaf10edf153
        | 5 => 0x3cea03d8ab277b8434459f5b1ef771d5a4c363a8535c62c8a4
        | 6 => 0x54f402a5eedb10d4c12f767663fbb5bd8046aabbe9833378
        | 7 => 0x6fdfe936abd0aedb6f249a9479ff2734e028e4809458cc
        | 8 => 0x8c6ece651174c694abf5953109a37813d349af46d192
        | 9 => 0xa94bf764c5f1f4032b5cd1a7c396944a90a5482638
        | 10 => 0xc533dac55b247357ea39e3ece4da63b61f790c25
        | 11 => 0xdf108855ef4235f9b7d479992cb8ae5b77da51
        | 12 => 0xf60987af0547aea47dffe6ed9a82a1f8e657
        | 13 => 0x10988bf94b81aa95cb2d6da88c75953c6d6
        | 14 => 0x1193774916941109482b32bb89b6ef96a
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x70c27cfe7b0f0155206545251f8ce6f871428e84160936991efaa645b4e
        | 1 => 0xf489122fbb20fea2242863aa303bef8b3eb918869acfc8d3e3b476a71
        | 2 => 0x1c18d9eb8a8034cd01f9178f5e73ed3373b6ade1e531df9052f8e840
        | 3 => 0x2e2d18d0158483e41fb591d715de3b7321952834d64c96bff6748b
        | 4 => 0x45be8f26cdc2921d720223fa314e33bd2df34fe3e58e0fe6cd7a
        | 5 => 0x625af5a254aba2c2cb49f66554323539075cb377069c2e036e
        | 6 => 0x82fee6b0bef758d1e1d830d5043b4c4b239db23045a9f750
        | 7 => 0xa645325966f870e8b10884e8b17cf7509d3e83e54081b0
        | 8 => 0xca983e38620d24cbc5cefb4485db8928b73132246508
        | 9 => 0xee61d5403b92a293a90455648a3d0fa5eed6086b54
        | 10 => 0x110328ceb4050a78977cc557e769b2cde4316073f
        | 11 => 0x12edc025624f527ce886fbcee33c2e2c66143ce
        | 12 => 0x1497d79eaf0c34d9b567c7b5b43e1d9f6dada
        | 13 => 0x15f85571ea788385eefc9f0874895911ba6
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xfb052dcc0a62a0fae4659f7ce2883e2a8eb065814584f7b289c813d0670
        | 1 => 0x1df20dab81fc14a2efcf2c3e97e26a8e660da075f299856b6cf0ac39e7
        | 2 => 0x325e13e6bcbf02529e87bcd454bd7b519df8fec6ac14c0684f43f3cb
        | 3 => 0x4d700fef568d12c1b8055e626e41d4bc72712a1e763b27d168a3db
        | 4 => 0x6efe16d590f07b7885545a0d9617d107f5cf0ef35132d8ee548e
        | 5 => 0x961a05841bb540281e9f8c3b0d93c2384cc9737bdaf7c6f916
        | 6 => 0xc14237f32a1143c5dc515260a5fda65ac187622b44d712b8
        | 7 => 0xee9db841f45cd009a79909a0ac7c1001fd366729d1c1d9
        | 8 => 0x11c36bc85157b5fc984af4611985a5526edf1a542f503
        | 9 => 0x1482ee229ec4e884fb0af94e07826ae815294a865db
        | 10 => 0x170e6e262dfa3051636fc1ca0ab1f8a4bc66330f8
        | 11 => 0x195168ea2a690783a9c01e308063907a9638f5f
        | 12 => 0x1b3d5fc1959994ff7d1be9cbfde5063bba36c
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1e84813c3ebb91ec12da097e3cc420b1bf74728e17086d0f0a8547c9182b
        | 1 => 0x3545de6e2a858761cad747e3a37d35cf27631be5ecf4ce46f3e676af18
        | 2 => 0x53fd7387906619106fef347fb8230185216dfd5af477dd930175710d
        | 3 => 0x7ad518b370b46d1b20e265d462f323de4c2a790114378d365964d7
        | 4 => 0xa921d779849429d9f270612aee466c94367d1a5b24882b689f46
        | 5 => 0xdd603d82a23cd6048d66f2706bcedb50ad5864266e793e0a71
        | 6 => 0x1157aae241ad620cf4b7e97f3089dd587a455ef91d3913d7c
        | 7 => 0x14f137ed257bc1645751bf4c46ae06f31e2ecf0e1007bb2
        | 8 => 0x187c8ba98e494af097002bec408348e8d682a5c945ff0
        | 9 => 0x1bd6c794a043a45a5f8d375a9d2570032149b3d93e0
        | 10 => 0x1ee2c7270f02e447dd0f3b299ac222216b5641b8c
        | 11 => 0x218a731f86335ec0a684148111a82cf9887b746
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x369d15a48182c4fa82fb3d8df9d41eef52e502bc30e1c43c668673ff10e6
        | 1 => 0x59200c8d42d2f9640e67e4a248b639680860e40dd2c7ac5edfc0fb4bd8
        | 2 => 0x859e83037365907d1c1c8562d97d6fd72c5eca0d1dce034ed3ddbf34
        | 3 => 0xbbcb079be18ccdbc58e7c3cd642b106f066299da0777a2db22676b
        | 4 => 0xfa53f89c4cf8e78a7fd835d5a2b3708a4f264ea9a81b923f811d
        | 5 => 0x13effc309df187213378ad2ef6d9ba66cfcf89b1a9f81f50d5d
        | 6 => 0x18709bafe8f68727dbd448554af1b0f78d264e5b8070b65a1
        | 7 => 0x1cf7b44429079ba871fe21f65b24fa6d640ac079ff90f23
        | 8 => 0x21578dcb6987459bbe682702c1c6e1a7b0681609afa2f
        | 9 => 0x2567df94fe9bd09e266ccb62a0048b2ad2b64ae47b5
        | 10 => 0x29083a6e067ce9e1ba0f6122eb13970b5dd965cf8
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5c553fa226cbad04cb984d435bc8e39be0aa07dcf2c8715432b170e2e39d
        | 1 => 0x8edb66038acb116753d21611df635b86a96221bdb075b2da51866328b8
        | 2 => 0xcd9a5aed3584940d7d228e42ae1d5c4537351eb27b72fb9a3916c363
        | 3 => 0x1179d95190097b14c62b7a6c3fb833ccd78be835558a3482656d022
        | 4 => 0x16abe4adbb09fc36675b855b83f50991eeb6abfd5781382aa84e8
        | 5 => 0x1c3e4ac1f98949e9a540b0cc3159cdb20b4e78ff82f2185d46f
        | 6 => 0x21f7d06f29c74c9816e9a0a15b7785f7059d98b25d32b5113
        | 7 => 0x279e0f6305052f26887cdeb030e6ee18e63e45dbfe89105
        | 8 => 0x2cfad6b099cbf0c2bbd0821f4f55b580338ad069c471e
        | 9 => 0x31e011cea2d483498621b1171c2e5b290b80173f282
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf17_32 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad17_32 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf17_32 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf17_32 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf17_32 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf17_32 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf17_32 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf17_32 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf17_32 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf17_32 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf17_32 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf17_32 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf17_32 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf17_32 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf17_32 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf17_32 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf17_32 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf17_32 8 15 16
def radBank17_32 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad17_32 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank17_32.get ((j * 9 + k) * 32 + m) else 0
def quota17_32 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,29115625,46580850108), (1,718599985725,12183480128248), (2,11843215214851,20052965347272), (3,13251,37882)]
 | 1 => [(0,29115625,46580850108), (1,718599985725,12183480128248), (2,11843215214851,20052965347272), (3,13251,37882)]
 | 2 => [(0,29115625,46580850108), (1,718599985725,12183480128248), (2,11843215214851,20052965347272), (3,13251,37882)]
 | 3 => [(0,29115625,46580850108), (1,718599985725,12183480128248), (2,11843215214851,20052965347272), (3,13251,37882)]
 | 4 => [(0,926373875,1063596077466), (1,6049265331908657,17525936164484748), (2,269251361,411719308)]
 | 5 => [(0,926373875,1063596077466), (1,6049265331908657,17525936164484748), (2,269251361,411719308)]
 | 6 => [(0,289915284225,29603424156137), (1,4928889760541647,6335132769413318), (2,18299,86242)]
 | 7 => [(0,289915284225,29603424156137), (1,4928889760541647,6335132769413318), (2,18299,86242)]
 | 8 => [(0,1689969795351182,17495623676276967), (1,15805653880925785,17495623676276967)]
 | 9 => [(0,1689969795351182,17495623676276967), (1,15805653880925785,17495623676276967)]
 | 10 => [(0,12418885550434702,28989099084050157), (1,16570213533615455,28989099084050157)]
 | 11 => [(0,12418885550434702,28989099084050157), (1,16570213533615455,28989099084050157)]
 | 12 => [(0,94957236494,143579338019), (1,48622101525,143579338019)]
 | 13 => [(0,94957236494,143579338019), (1,48622101525,143579338019)]
 | 14 => [(0,19563922,23510617), (1,3946695,23510617)]
 | 15 => [(0,19563922,23510617), (1,3946695,23510617)]
 | 16 => [(0,242,257), (1,15,257)]
 | 17 => [(0,242,257), (1,15,257)]
 | _ => [(0, 1, 1)]
def scalar0_17_32 : ℕ → ℕ
 | 9 => 0x26d5ac0c4750fce3dca890d11159b453b2a4f
 | 10 => 0x3f310a4884210cf13ba75dfed54333d2fd736
 | 11 => 0x63e2da035544c88a8bf454ef75522751ca5eb
 | 12 => 0x9a38c992d2ef52359ac243481bb817326cfac
 | 13 => 0xe987c8d76df94a1625ba28a2fe94dc1d51d35
 | 14 => 0x15be2f1bd20863cb6ac6b22ab9986893060b22
 | 15 => 0x1ff0f0bad7d0ef296482a650cd780b111be102
 | 16 => 0x2e5c5d712f3a2c64d69f3bd4cc408c70a19bd6
 | 17 => 0x429622a3f026d8d495c76f4ac5b24752532c7c
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_17_32 : PairBank := eval%
 buildGuardBank 17 9 stateBankCell gBankQ17 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_17_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_17_32 : PairBank := eval%
 buildStepBankFast 17 32 9 15 rad17_32 quota17_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_17_32
def bankAt17_32 : ℕ → PairBank
 | 0 => bank0_17_32 | 1 => bank1_17_32 | 2 => bank2_17_32 | 3 => bank3_17_32
 | 4 => bank4_17_32 | 5 => bank5_17_32 | 6 => bank6_17_32 | 7 => bank7_17_32
 | 8 => bank8_17_32 | 9 => bank9_17_32 | 10 => bank10_17_32 | _ => bank11_17_32
noncomputable section
def V17_32 : ChainDetailed.Page := pageOf 17 9 bankAt17_32
def Oe17_32 : ExactOffers := exactOffersOf 17 32 rad17_32 quota17_32 sharedEBank
def O17_32 : Offers := offersOf 17 32 rad17_32 quota17_32 sharedEBank
def G17_32 : Mix.State → ℕ → ℚ := guardOf 17 gBankQ17
end
end Uniform2754.ChainDetailed.Product.Cell17_32
