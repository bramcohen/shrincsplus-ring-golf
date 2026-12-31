import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ14Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell14_16
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ14
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad14_16 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0xc5f321b6c2146c6daa37511eac80e6f8
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x54f264e8495c8cdf8d7f7b3400b8d1f275
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x28570e74fb1cbf2b7c3df0c3aedf1e4e6b3
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x8a007ad261261cda31666759b678c258735
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x157f4b589746130c6bbe524b130f62c46264
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x2d71eb03a003f6b21a7755964bca76c6a586
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x56de94350b1879599e756de1329a48c3a70f
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x9b1a1b74ae683eba32761f7d5b1f41d5eb4e
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x40a8078eff7c59d717ebab6741064b2975f
         | 1 => 0x13f794a723033dad6d4048414769ffb061
         | 2 => 0x3342d2c714480f79243f02cf952c57a3
         | 3 => 0x3907c5d9f3ce35e45863f283d781ae
         | 4 => 0x23cee80501440e15f464ad98a2dd
         | 5 => 0x10a1b17125b86afcc60e3433e5
         | 6 => 0x6858863a4be60857c521f84
         | 7 => 0x24d8facd0fbf06f762ba0
         | 8 => 0xc21bc224b73d423624
         | 9 => 0x3cce657b9ec5e7a7
         | 10 => 0x125ad33987a3eb
         | 11 => 0x56241cf87e3
         | 12 => 0x18b1f57dd
         | 13 => 0x6f2cc4
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x19e38d2af6fd5a85b810071bd90b1a962bc33
         | 1 => 0x2c3a9dddae60dfd83e0770f24583f8443e2
         | 2 => 0x28cd3bb809d153914b3c5f84f94bafe7f
         | 3 => 0x1d187f3147f4d2b45a48203208401ca
         | 4 => 0xf60d89e39a169cf636c1bdc6983e
         | 5 => 0x69457fe1577b7e3fd0d41acbca
         | 6 => 0x276bf228d61ffb93721ca9ec
         | 7 => 0xd87940bf537230feeae52
         | 8 => 0x45f079d58d60066c031
         | 9 => 0x159f7b9975a2fda9e
         | 10 => 0x6770b8764befdd
         | 11 => 0x1e1fa5e8e23c
         | 12 => 0x89676c1fb
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x9f01ef89aa7f57fe6725746aaa13798119266
         | 1 => 0xb5e03736871fa3ae90df200b8973b7fd6db
         | 2 => 0x862b34ccb4ac6363e09f42caefbd0607c
         | 3 => 0x514575743db5555761063a23dc58d74
         | 4 => 0x277637bed3af0dcd65bf091e3c634
         | 5 => 0x102491ab987b3d8696396992838
         | 6 => 0x5e36d2eafa372e17ff8fcd95
         | 7 => 0x1fcbd71c2746c2b3a5416f
         | 8 => 0xa27db66a3f01f7b42b8
         | 9 => 0x31d2c62f7e5342ae6
         | 10 => 0xecde5e52efcb3a
         | 11 => 0x44a5b524a2f1
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1f650f433f2d689f36799a1056d1a069e28c8e
         | 1 => 0x1ca412a5ce962d7a358e3c5d588a53ea1338
         | 2 => 0x12a012ad051c3512d4101e3c85c3b69507
         | 3 => 0xa3881f78349cc33f5095164891377ab
         | 4 => 0x4aebeedee1664d0325a2c6f9eb670
         | 5 => 0x1da8208bcc02203e5f8cc137c15
         | 6 => 0xa9a7072f6cd5fa4f53f896db
         | 7 => 0x3881b8076c284a7cf8343c
         | 8 => 0x11e1e64e0f2e2a895f86
         | 9 => 0x5722c5f415dd5a1b4
         | 10 => 0x19c1aa1cf816fb3
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x4b17d83039e3eb80620936e01fde2691e7a8d6
         | 1 => 0x3ad7f139b0833913358639e79b3532af67c0
         | 2 => 0x22fa3531586f0610f7d805648ca3b108ae
         | 3 => 0x11dbd463e1f01372f987800308cb1582
         | 4 => 0x7d10584258029a9e1343242c5c778
         | 5 => 0x302c1ff9b1047bd25ea533942aa
         | 6 => 0x10ee04e292dbc37e544009f75
         | 7 => 0x592f094f9c5ea44c7e1e1c
         | 8 => 0x1bfdd48d986e5aa13443
         | 9 => 0x878e202bbc14c6049
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x9ac3f84aeaa6cb9a6ad9432c884c6391ff0585
         | 1 => 0x6c421535afb404f7bb675e8b4c5c11b29637
         | 2 => 0x3bf2fbee41228f6442495b70223aafbfd0
         | 3 => 0x1ce6eff0ca1851639cba14589a6c8a1f
         | 4 => 0xc2ccd38448495587b46de85c1bf92
         | 5 => 0x49438194e7bc7d84050d0b1638d
         | 6 => 0x195a2efbf39642d331bf7f3b5
         | 7 => 0x84237bf999b1a5dd464ab3
         | 8 => 0x2927aa895a7260e6d9e1
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x122bc331bbb5221d87d00bae948a7cbc59f08b2
         | 1 => 0xb9d1ddd38ba69236c70cec9f963163a70eb5
         | 2 => 0x6104df760440575683cf7a99b3cf749e78
         | 3 => 0x2c97637b4103cb32e10818d733bb1f38
         | 4 => 0x122c2ff4d3946343ef93a21671ae6d
         | 5 => 0x6b0a0babc30f34966adad4fda44
         | 6 => 0x248419c0524638f4f4e18bdf1
         | 7 => 0xbc6f9585ed051f54cb9fee
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x20085f9cc0ad68b5c574af9c31e05c1d4843442
         | 1 => 0x130084eb0deaf2fed516e6701a837d5fe4391
         | 2 => 0x96f0014e8187c188be9d0d5bffec7565c8
         | 3 => 0x4297c26419400d32b8d829de44e95ff7
         | 4 => 0x1a5c0e2dc5a0997a5e7a4051083522
         | 5 => 0x984660ae58dd1732d2bde92249f
         | 6 => 0x3343d4f81858896e59382d12d
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x3d1f24ba561e51ba3e481afae490b86c1
         | 3 => 0x7658bcb58b9ed123f19669c84fcb9b01
         | 4 => 0x46e3c7ebca8868c34c591de2ca414bd
         | 5 => 0x166acb19b49aebf1b631ef8b0e47f8
         | 6 => 0x49f9bfa0bfe16a95f69f3a2ebf4d
         | 7 => 0xb31da35ef38587104d9af78f2f
         | 8 => 0x15e97dca52cf56fd95a37410c
         | 9 => 0x24f991626a4d20c4993fba1
         | 10 => 0x381394be01efa8ae832d3
         | 11 => 0x4e946e2295e4579fcc3
         | 12 => 0x67af5d30d711be64b
         | 13 => 0x828e296f2b17cd9
         | 14 => 0x9e65c037b343c
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x5759e67ba14b56c875310200f8d3df61d82b3
         | 1 => 0x15690307b03ebf76bf4aa02502b7f9c7c7aee
         | 2 => 0xa5d16008886432efc04a65e38c765f8f9e4
         | 3 => 0x28054e26754dbba731523eb6c3960fa4ce
         | 4 => 0x6e2579560bc91c96a62123939654bc6c
         | 5 => 0xf2d5465bfcb8b125d6f7cb966de874
         | 6 => 0x1c569a1c1864ddf45ae9e3b99abe3
         | 7 => 0x2eab040f56841a22021e88e8ba1
         | 8 => 0x45df93a27a2eba936ff80411b
         | 9 => 0x6141ec65e7209397bb8a953
         | 10 => 0x7fe9ff83969e41bf198a9
         | 11 => 0xa0e0574ab29a8e2fd3f
         | 12 => 0xc3370f3bc389ba87a
         | 13 => 0xe617cf73722f36d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x450ee2707a01a63272fc7108092ce5d74bc028e
         | 1 => 0x1674c4773d8d019cd6f2c6f6f0110e2dea3040
         | 2 => 0x483ea64014691b147824c5ef9150f2aa32d7
         | 3 => 0xaf3b3f9e335090a52e854c25ffe39bd748
         | 4 => 0x161997176548ea7f1afb4b1a0fe34ae86
         | 5 => 0x26fde250628d0a0984b455fc6738bf1
         | 6 => 0x3e03c51d0ea66ba51e2b72767725a
         | 7 => 0x5ae70db2c829582b9ff00f321d2
         | 8 => 0x7ce6dff6ea3b59ac9206e49a0
         | 9 => 0xa2fb036bfe136379106ec62
         | 10 => 0xcc010795e7f7e59291ef1
         | 11 => 0xf6dbacca8a628d3f79b
         | 12 => 0x122859d3ab00b7b521
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1c334d3c14516fef9d6744c62e5636b4ef81d3c1
         | 1 => 0x58b3705f648b10f974e5b39e71bb5698368598
         | 2 => 0xd348c1be9571f1d266970835544eb497b4df
         | 3 => 0x1a4ea58e84431c29e27981879efb9c1c82d
         | 4 => 0x2e1ffe69c04d1ca420c7eccd41e5a16da
         | 5 => 0x494d4fbab790923c6aebeba1baa8cdf
         | 6 => 0x6bbd4085acdef6564974a61bb3688
         | 7 => 0x94b66a381146d352038a036b843
         | 8 => 0xc31703832f858b09f36c33c8f
         | 9 => 0xf58b9bf6a84aae1e9d906cf
         | 10 => 0x12ab91150669a6bc6ef310
         | 11 => 0x16157de29719269408b6
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x5b037518806275145f6fed3bd2870f029c20bd0c
         | 1 => 0xe0c977334d90d761cbc7d3217e37b3dfae970b
         | 2 => 0x1c94c4b21cab370ded585a459b2b6b65c6dcc
         | 3 => 0x32e40f86301467f13e0ac7008e1a78b02eb
         | 4 => 0x52036870020fc8c8699699e85775c729d
         | 5 => 0x7a284bae77169a586637742b6ccaa44
         | 6 => 0xaabc182d8e03c866eccc2bf3ac522
         | 7 => 0xe290b1b812f529bbc9c52a35829
         | 8 => 0x120210566e21d71c4968099b2f
         | 9 => 0x161c8c9d44759d901ba10331
         | 10 => 0x1a5ec56aec277f7164a743
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xdc0df70ad11e43776b587fe2a0d00d714319860b
         | 1 => 0x1d476e944107d071f0fbaa25f831cc4b7772a94
         | 2 => 0x35bc2ca4abc2c41304e8e6f6084dfe1cca3d0
         | 3 => 0x58a197f5d199e119e80b8374335da03234c
         | 4 => 0x86a44d7191fb29cd8665e469d1322e439
         | 5 => 0xbf77bd123edf535c863c31f9f1adf83
         | 6 => 0x101fb9092cd5b5609244d033aefc10
         | 7 => 0x14c820c99a4520289f0824168bef
         | 8 => 0x19d17905ffc1d6f6cb1af5836c
         | 9 => 0x1f1bb57f9db335de410fd441
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x1c8854f7438b6499e5c392641325d301cf0efdf84
         | 1 => 0x36bd9b11ae972ed02e8d5d11f1cbcb273523d75
         | 2 => 0x5d30a79c1928e6c713319496fc5c2a0705cff
         | 3 => 0x912491f4cdee05eb46624a6808a49ff1f57
         | 4 => 0xd2c7b7fc9c8cd85ccdceabfe79d6bdb5c
         | 5 => 0x12131c5aa5623a712ae54d144bcce0c3
         | 6 => 0x17aa3fb55a0a710fdbb875d9af1f8f
         | 7 => 0x1dcde9a46afd3d28becad6db698d
         | 8 => 0x2456e66466ac7de162438764de
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x35d73818472e8e754acf41cdd89c0443d2ce6b952
         | 1 => 0x5f7dbbab8ff1a3e9ad58c33fde4b5f86e198f32
         | 2 => 0x9955135bf776722b984b8837cdb7606288877
         | 3 => 0xe434f0ce6bd9fca7ff91af20bcce7bc8af2
         | 4 => 0x13fa5ce1e39cbb35dcda67f0a857a68670
         | 5 => 0x1aa028cd65d03f453488dea56adf5354
         | 6 => 0x220d1cf970839f646527927d78a3d5
         | 7 => 0x2a128ec0443072b4de0945f2e312
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x5f39a08198213ab67027f86a718768dffb6ac6dad
         | 1 => 0x9eb48210733546f728bb128679f18e4c4ab6d46
         | 2 => 0xf30e5a194fa4ee080404a9b5a11e0e7c20c19
         | 3 => 0x15c7f5bd1e94ba92c1c9155e49e4de95a574
         | 4 => 0x1d9ba993b1e2b9e039ee239af006cca691
         | 5 => 0x26834e31595ef74cdf3d17de20cef7c8
         | 6 => 0x30496493495797784d243fd003f780
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xb9d2f1af6e10ae97463de6e79513d9c7bf2
         | 3 => 0x1677ca51e05797ca8fa8bb26b4c8edec403
         | 4 => 0xd75272ab6857f502a653b445edd61e9d7
         | 5 => 0x441afc02d8ae6c2af02d1ed950182f14
         | 6 => 0xe0cfd43de109eb8cf5f1785ffa84be
         | 7 => 0x22083ae57aedd9473b920ce52992a
         | 8 => 0x42a24b6788f88ce1f7b9ba2d47c
         | 9 => 0x70789d8aebb4b90dde2e1040b
         | 10 => 0xaa9e0feecee24944cd53278
         | 11 => 0xef236d21d10b713fc500d
         | 12 => 0x13b9a17d5aebdd5e76f8
         | 13 => 0x18d76150aecc060f25
         | 14 => 0x1e24cef9e5655bf7
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x109a56b961c6700ff2055c5a47dc0925a32a3b88
         | 1 => 0x410ccfd817c2fba1388e8b451ba150e9bad64e3
         | 2 => 0x1f7a3f562088ad9d7161cd5a85715250e57844
         | 3 => 0x799462d0ef6771b3294eec365b3e19d08197
         | 4 => 0x14eb4f0646d5d1a18a025b7182737322465
         | 5 => 0x2e21d521946978334b6865b2d16ddfc5f
         | 6 => 0x5629319faba78693b6c99be9868de21
         | 7 => 0x8dedc9f423cf6c23dd9d379da17b0
         | 8 => 0xd48db8bc3cb1c0aba75323edff0
         | 9 => 0x127ebe04f598b7d7a2eeb35836
         | 10 => 0x18546f257452058195a2f90b
         | 11 => 0x1e9ae0e2e24f529cb9cb92
         | 12 => 0x2524ce633a6e369b3bb4
         | 13 => 0x2bc96783d2e0b1610d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xd1cde722bb423e5f1becbc1314bc91ef86e28b34f
         | 1 => 0x44351ee0cddbf91bda0854d96b5eeb95bb97e3cf
         | 2 => 0xdb789a8c8264910dd17a9a7aeca24ac09be8d1
         | 3 => 0x21479ed933e7c13c4051123031209f30bb5f2
         | 4 => 0x432c77b11aa6f7d6352f399ea4613f1ee45
         | 5 => 0x768c59751fd2593a917de239f86353172
         | 6 => 0xbc97dfa33f8d803d1d10679ea0568fd
         | 7 => 0x1148243e901ea5e59708cee4293569
         | 8 => 0x17c02bbe39baa2c1704bd0c6fd11
         | 9 => 0x1eff672a544a01fa5341ac8f61
         | 10 => 0x26ce9f0c89c7d087638fe923
         | 11 => 0x2ef78db57d55f09740e84b
         | 12 => 0x374871fd5b638c366da4
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x55a88325f43bf3ea793868896b461d850cb4cc0303
         | 1 => 0x10d7384d00e51cb3b37d6fbc43859d22ea47b8105
         | 2 => 0x281fc008c38932baca2d62329193135cfed6689
         | 3 => 0x4ff4aa3fcbd4d9081393733f2f4e4b0f896cc
         | 4 => 0x8c39877d69a08b38790c5370cb6699aef4d
         | 5 => 0xdee6a39bf58741170137705d792d84225
         | 6 => 0x147b22b46fd5cbec84ff27c77d9029b5
         | 7 => 0x1c46ab9c60b3870774b311442d9323
         | 8 => 0x251a04f9db8827fc53c182fa8a3a
         | 9 => 0x2eb4acc6fa5d5003b68152f272
         | 10 => 0x38d49bfa5a5a24acb0cbdea3
         | 11 => 0x433b7b9037006688837022
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x11478242438c134ed04e0bce281a237054d9393be58
         | 1 => 0x2aaf485a0462ae5a8c6990767ef8562fc274d8795
         | 2 => 0x56dbb9f4141062d853b92a2b017bbd0e817858b
         | 3 => 0x9ab2bf2e6a369d3bf1a53615f9b75abd1f167
         | 4 => 0xf95dd41473e4f8ff2eb32666f6b4f89a8f3
         | 5 => 0x17383a0cd4239ed119ed893529cc1e2143
         | 6 => 0x2075d70f99075411db63a1252e9f0d07
         | 7 => 0x2b156abad8edfa2a1b9a1a540a6992
         | 8 => 0x36cd0dfe0ca90e4f3ae4c4c7b54e
         | 9 => 0x434cd772bd24cfcc45452dda32
         | 10 => 0x504672a5ad022752989937cd
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x29c888fa0df4e49d38dedfbd5d2f1e36f58d693f983
         | 1 => 0x58f85cf8bdbcc6d3fddc03114067179e0cf5959f0
         | 2 => 0xa35382c3092898e1a2b587fc26da3406dcb9426
         | 3 => 0x10d75ba7e219c5118db223203f13936e9e15f4
         | 4 => 0x19970b702fbfefff64be4379b3c2e87e055e
         | 5 => 0x246601d0259176ee4f4140f7af0b1c48bd
         | 6 => 0x310da65788a2050686af219aebc7bc49
         | 7 => 0x3f3c673a777dcfba59bd6e8144252d
         | 8 => 0x4e93504d96370a15fc87e424916b
         | 9 => 0x5eb0d9137975bd0daefbb9da48
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x56b1bc230d6590385fcf6c838d052b29c4bf6fda97c
         | 1 => 0xa65d46945908f24928d2b9d4fb72399e651321b8a
         | 2 => 0x11b49b23b61dfbab333d9a09a52ae11cbc5f492e
         | 3 => 0x1b9534b19d4c10d7829ddccdd4ec9ffe9bcefa
         | 4 => 0x2810cba38b2a6aee320e4cd8d8a4b2ad3c28
         | 5 => 0x36fb83ecebeea3deb583258466c6f09e68
         | 6 => 0x4800a5b46557ae315fc3404cbdf490a3
         | 7 => 0x5ab2d5589198a754a465c68d41577f
         | 8 => 0x6e9ad12f171c565a7a753ecc8bb7
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xa39cf39d63321f60470a3525511bb67e8e71cdb904d
         | 1 => 0x1224004c15ba413f8ffe434920e42eeced844e4b29
         | 2 => 0x1d22c7d3160d37644c4156b9854a4ce012b1ad5f
         | 3 => 0x2b5f967497f0ea59d1bedc88a6c2d03dda3b0f
         | 4 => 0x3cc41b07e582d3406fccd35daf24f3f392bb
         | 5 => 0x510098fac73b740ce5d207e72aa9c41fec
         | 6 => 0x679cd925e56ce767c1e847687583fa04
         | 7 => 0x800af6942c7fe8bb28cc1d3521f739
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1216935566995b7e7ff5f5ccd5bb4b08cc0d76cb7365
         | 1 => 0x1e2742778f47a76b261b2baeffcd72716a68063549
         | 2 => 0x2e30c4a9eeb5fa90b63f4122687300b1b37c739c
         | 3 => 0x423e4e94f8128d048f46184e423c1a81dca635
         | 4 => 0x5a110845ba6ab620332297852c196610feca
         | 5 => 0x752d78311f88d5203e5d9fe6ced4513468
         | 6 => 0x92f10dc649232fef93e153346f2906fe
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x237ac5274dd949afdacded30dd696c8a9aa07c
         | 3 => 0x44a1d7bdb20ae2395ad3b0bee0e9bb31455b2
         | 4 => 0x291bbd5499e66d4ddf809c7c190873c7575f
         | 5 => 0xd00a8b2f1925756ae19b20e812289f201c
         | 6 => 0x2aebed1999e911757425f30aef2286252
         | 7 => 0x67f65d3bcb63571827c021eb7bf98e8
         | 8 => 0xcb8f53b5713d2d9c8f8b1787ce1da
         | 9 => 0x1579841bccbb28914dae5edd908b
         | 10 => 0x2093d1d2e340be23fdc4e20413
         | 11 => 0x2da95471508ba0df3505c638
         | 12 => 0x3c432bf8ab751f74b1b04c
         | 13 => 0x4be4daf71eaabc87de86
         | 14 => 0x5c18491b366959fd20
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x32b894f373f0b43f256279c09630130e09cf5709ee
         | 1 => 0xc6b5e1ebb4cc3f01bd80d11f2692981ec03a022ae
         | 2 => 0x60271594b236078d858825bab4cc1e2143e98022
         | 3 => 0x173631bd13bc838f1d978e228220f679c499c5e
         | 4 => 0x3fe711d0c4ad213ba0a49f03a06f146ca42ff
         | 5 => 0x8ceca8c7c104350c2f4b0f7bfa13f5fe2c3
         | 6 => 0x107359cee2d55d5bf80705f3e3c6dd786f
         | 7 => 0x1b194b2842fdc3fbff4abefa54d29f45
         | 8 => 0x2895851809cdbc1667288c1a579d1f
         | 9 => 0x3880bba1571bc4383f518da6d02d
         | 10 => 0x4a54463f3f4c30ebac99e2a3df
         | 11 => 0x5d80648c5620adffba71e3df
         | 12 => 0x717ac8e18752af71fe603b
         | 13 => 0x85c6c125dc77d4bc81ce
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x280e4854d468564baddd29a216fa30937451d2cacd14
         | 1 => 0xd059997bd5526686b28d5b86cf65af53166f92ada9
         | 2 => 0x29e69fcd836cc6a347f47c6d50f06898628e4a449
         | 3 => 0x65a930cc09b786cb2d2be76cdd663617c3bf597
         | 4 => 0xcd33ad048d2815e9341522c09c1d2e503346c
         | 5 => 0x16a25b5c81972502090ad8d7f6d3de3ff43d
         | 6 => 0x2402281b538920acae5b2fdacd03a8e3b3
         | 7 => 0x34cb91829d3ae3cd980f289d309fbc74
         | 8 => 0x488ef65b377a9adb7b6062af636759
         | 9 => 0x5eb3104ab90017968bef5baf5ecd
         | 10 => 0x768f306ce5b4b30d105283ddfd
         | 11 => 0x8f7d87fece81579623df3524
         | 12 => 0xa8e613aa81aaf24be1c5db
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x105a829d24c699be2becd6c2184e3bb386d3aeed246eb
         | 1 => 0x33715c8f002620a72746194585edce19283382886ac
         | 2 => 0x7a9154e9e1212ac1d245f2181d425137db4a97bd2
         | 3 => 0xf43f3bda73ec175816f293d9fac5de1f24a6c06
         | 4 => 0x1ac5d05565102d3da4b0c83c5ff37423e3e41b
         | 5 => 0x2a8f0055a58cb271da5ef400fc2ca956d1fb
         | 6 => 0x3e9177194ce4350760ef159ff97047e73f
         | 7 => 0x56620d99073f9fd54ebf8ff615149f1a
         | 8 => 0x7158c3daa88b525626e73b265ccc09
         | 9 => 0x8eb08a0e3efe04e53db956bd1ad5
         | 10 => 0xad9fa8ab479482f0946eee7768
         | 11 => 0xcd67a9aa40f72c5338ea1cb5
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x34c85a9c2f907c2c6ae39df112d952bdef5a212a1c793
         | 1 => 0x82639d1e9dabeac65f7e0897bede3eee0fbc4dbc028
         | 2 => 0x10954c014a7eb879ba919e4e2dbd92d91ab382ca94
         | 3 => 0x1d89300e4b379a0f86f219ee56edc652ae9054f3
         | 4 => 0x2f9c81d21c4cfdce0683064dd39ca99682f69d
         | 5 => 0x46ef21b10f654ac76e49517d174103361bf2
         | 6 => 0x632a4acfaf18ca2a5f0780eb3349ebe0c7
         | 7 => 0x839f037ad70937e3945ad5eff89cb3c3
         | 8 => 0xa76b8b1099dedf4be043af9706d8fc
         | 9 => 0xcd9bc10dff11e7ac15f144b61e2e
         | 10 => 0xf5405697a168afb9f97b4f8c47
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x7fa29dbdfe84b4e21793a4a4d845548cf91440a37cd8e
         | 1 => 0x10fc7c73772d8214a4d9477ef9e3beaa7f3b4d2e0e63
         | 2 => 0x1f2ed63346e64eae016b7531bdc30bcc2292a8388c
         | 3 => 0x3372871a856ecc18bf0a79eeec4f55d9c2c81eed
         | 4 => 0x4e2cc32a4565c6e1d84d7bdd23a149c44edd1a
         | 5 => 0x6f3200ff5166b4115fdeb8454b110687d826
         | 6 => 0x95db845e6efbe19a27435a367621edccf1
         | 7 => 0xc1302447105515d00acfdc7ef29029a3
         | 8 => 0xf00dced1328ec62ca1d7c52d548bb6
         | 9 => 0x1214a8c12da51437bd0f82d0e0ab7
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x108d39c83a2e40e01ce6c03f473a8678f81e2d46edc2be
         | 1 => 0x1fc344cec446e08fdcf7fd0e23d8eb6b4e80db3f82f6
         | 2 => 0x36164ba62b7b9dceffd34f02eb37e46ca067f11357
         | 3 => 0x544315518517bde0a109b46cf2abebf08ca10ee9
         | 4 => 0x7a65b6dc6645c0e5e57350b44e54633f53655d
         | 5 => 0xa7f8454d5628d273674292dfb6033293d36e
         | 6 => 0xdbf7fe3980a8625906e0c22588dec5c206
         | 7 => 0x11516d2aa558ed87be6992940229d8ddf
         | 8 => 0x151e86ffc312507987177fca03dce5b
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1f3cbe454fa86d9c4aca35d2be22e69b4ec7b7c675d0c8
         | 1 => 0x376a79968164dda0e69b669d61ce84f025f8651e4e4e
         | 2 => 0x590170a2df5f1b327ea965999741bfa754f684d611
         | 3 => 0x848055694d6c73553c3676b387b98be4ff226f3b
         | 4 => 0xb9a31239cc21b315a9794adee63125a7150719
         | 5 => 0xf77622e458ec5378cab35ab71ade1ff1ad3f
         | 6 => 0x13c8a52d262515ce9848895c71352169b5f
         | 7 => 0x1872e2b1884c8ccfbbff6d03a88802f88
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x37415bfedce69a0f4fcec5b1b3589990c242f64a7aab55
         | 1 => 0x5c1cf979b06e8972b880a6d520d6083c7f072fc99b83
         | 2 => 0x8d1b2d8a26ee7fa94106f5a709f2532c4137a58f1d
         | 3 => 0xca5e522460f9b1f58b3610ae859e0fc8fc71dfb4
         | 4 => 0x1132685f4e8fa0d03a0585f5bafa81bf695d751
         | 5 => 0x165faa6df61c3085b01620dd823a60b5f6f92
         | 6 => 0x1c0ea1e861176770ac0e17c898f3a17c732
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x6c6ac3fb910102bc7160b7d3e85f277b08281ec7
         | 3 => 0xd1b9a274399c4fe2e004cd85677edd540d670cb
         | 4 => 0x7d9eb4fd1a67cd77f1dffa8b1ab3c9967d3500
         | 5 => 0x27bbf62a1230b300daf507d032896448270e1
         | 6 => 0x832a3b04ceb202e5e364ba0b2ec7caf421e
         | 7 => 0x13db475f845d22b52df5fd3c6e3fe5aac7
         | 8 => 0x26e13b5c822d527cdbd8ac510de2f2e0
         | 9 => 0x41a075289ef2546e09c41fa39defc5
         | 10 => 0x638ea474f16144d06fd464d31b6a
         | 11 => 0x8b8ad5a86359f2945d7dae48c6
         | 12 => 0xb829b3d098c0eb3d50081fbf
         | 13 => 0xe7eec10e159b66a18ab039
         | 14 => 0x119710c0370115162b6a4
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x9afdb3d71047c8e2670f36ed8591cd781ab182c07992
         | 1 => 0x25f370808fa175c868077dd3766d9d750e09bb5cd428
         | 2 => 0x125d315e1d4ff59fe97b1e441eca5d11cf08e18fd51
         | 3 => 0x46ee88f04e1d6a6ff48a6ae0c5022bc1c0f615557
         | 4 => 0xc347ce709b59c41db371cf77c028de86b29d2da
         | 5 => 0x1aea8412bb4f57844f4b5b656fd467354472ec
         | 6 => 0x3245c6c8da4d12d4828078630725a779eb61
         | 7 => 0x52d056173f7e8a9d845e287d321c6a3a5b
         | 8 => 0x7c0678ea6b9f8c6b17f08b1a91436004
         | 9 => 0xacac79053130508fb51f05bf9ff201
         | 10 => 0xe326c4bd4b26a5840fc14c082109
         | 11 => 0x11dbdfedd7376b9f75518a3c0a5
         | 12 => 0x15acb7117396c777c826b5b0d
         | 13 => 0x198d1fccb65203ce3e22adf
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x7a66d21d0490a5b9099d49e55bce981ab7beaeca9bf18b
         | 1 => 0x27cadc74436062cb0a016205b698fc46caa7c2c1f5602
         | 2 => 0x800b13edaee1fb254b2509f790bb0ddeee4733f0524
         | 3 => 0x136aa8758f3d1977c4e36f6a01bddaa1c414af3986
         | 4 => 0x27315bc40d94746f85afd36a2f6f826ce2141793
         | 5 => 0x452b6141131594f56615ec9c8fdb84a815e020
         | 6 => 0x6e0a9af440cfb2662b06f44bec772319a135
         | 7 => 0xa157a8688d8bb573ae25523c4691e31bca
         | 8 => 0xddbd5bf3d6bf20e963a8f558adf48cae
         | 9 => 0x121673dd06de958aff5d4e29fa4d4ab
         | 10 => 0x16a51bd05a787fc070cfef21e69e4
         | 11 => 0x1b682122a7f9b5b829800cbc248
         | 12 => 0x204279fb0e044b9dde5fc2ab6
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x31f92a702eedc32e983651577e4a0a21bdd4d1d2d5267f4
         | 1 => 0x9d3399ae5cd952be50840d85c49f6c775c4b97195054f
         | 2 => 0x1768dd1409abfc5a9d0f87ecb2e8662520296f1be7c1
         | 3 => 0x2ea66f8e8cb12277ea5c271a7bcd071a39cf587dff
         | 4 => 0x51d0fdedcdb5e22d926fe5b089c44c8fb93ba6ed
         | 5 => 0x820ef404cdbc61b6bb8c81cc54d343adcbcb9f
         | 6 => 0xbf3562c304f6bbb258a78ff7a1163c001495
         | 7 => 0x107fccc41fde64328e8f96cea3440cb3639
         | 8 => 0x15a63b7bcea97b504abc4951b2ddd46d2
         | 9 => 0x1b40fd7a963695e586f8911b909a9fa
         | 10 => 0x21298a3389d11cb04716ef7d49ec9
         | 11 => 0x273b7f8b9272a68f600c5530010
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xa14b8e2f43fcd9103644c8042163a8f02bf96b325a75a4c
         | 1 => 0x18e74151b4a860ba99707e1c831e839bf57307fd9a779c
         | 2 => 0x32ad4816733b2a8ed85449a681e771d50db42cb74a87
         | 3 => 0x5a429db74d4ee2a527a3b12ce6d1721e3b6a0d1085
         | 4 => 0x917fc787e448d6b6a21ea92ba086739ec91e18ff
         | 5 => 0xd8c632e391e0c27eac6672d0b889ec93011a31
         | 6 => 0x12f0caee36b6a6023609731c5610c6b8d306b
         | 7 => 0x1923c719f09aa5e0cdc5482677a7e47a0b2
         | 8 => 0x1ffa37d26a47e156a85396ee7061f4644
         | 9 => 0x27457a8fe07fe412d4a8c2574e83247
         | 10 => 0x2ed7d86b87be8376bdb71fc198f7b
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1860930e7ca87aed9ab5331d5b8f9398ad16cea2f2a188f2
         | 1 => 0x33e88d5fdff3015183d1aeab2204346ccaab174bc4c12e
         | 2 => 0x5f4b0c79bc90f01b3f68099131320049b5208c60dfe5
         | 3 => 0x9d38abc06e768331802d2426c53969ec275c343b4b
         | 4 => 0xeee6b8a3bdfb21d97dfe13d4ac81e09b8de44777
         | 5 => 0x153d023c4e17bef1df660888df16a79a9f0d581
         | 6 => 0x1c9f753374b738c4dc2dde1acbd0330ceea7b
         | 7 => 0x24e62bea9b11548259a3a48fb49031ddb25
         | 8 => 0x2dd9bd20d872b19bab9cb915b5fc3acb5
         | 9 => 0x37413d3f352352edc18497ffbfa0c57
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x32947bfff8b970c53c27a7b0d4744464912d95f0d828a1fa
         | 1 => 0x611086fcdb23d7f0b96fc0923d2a9b82e8409c6a0e8484
         | 2 => 0xa5499f6d5869f39629d1aa30891aeb9b964fe7ca482f
         | 3 => 0x10180b898666abc33f8da84f5e70f869e32bda41514
         | 4 => 0x1760ba5352060bc88336d1d693e302ca14ab6f98c
         | 5 => 0x20151187a4792feffa540a2213ed838c33c8e50
         | 6 => 0x2a03a34023b5ef539d08632a84ee9ba21db38
         | 7 => 0x34ec9f1d8d2d9aff934f9506a73794d5aa6
         | 8 => 0x408a6c9bcddd57fbcd2c8fc60774eddb0
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x5f754e4749528dcc8fad75fd7ae824b00c43db882ee06235
         | 1 => 0xa959001e208d20be0be9773a44bf1e80b77b69c56f924f
         | 2 => 0x10fff835a423cefc4b3de3a99ec8017d7dd87954c7791
         | 3 => 0x194ec0d9dec658e89cb7c1d4e3a160bb980b84121bd
         | 4 => 0x2374e85d17288ff3cbb06697a5111b54db10216e1
         | 5 => 0x2f43ea4469748f80eeb92b42fe7bb370412b815
         | 6 => 0x3c75a143167b2f4a8afc3b35b3b8de06200fa
         | 7 => 0x4ab73fa030cb3a66499f59cec08b5e95d2d
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xa8db26b2a49a634240abc662352545d188a8a6d20a491f32
         | 1 => 0x1197e587621fe67ac95115ea56cf146169f59dca73b560d
         | 2 => 0x1af378ef0cd586890d53933dd08679a842c0542a33504
         | 3 => 0x26a6fc330954357f6fdf0244760627135e41c906f69
         | 4 => 0x348dc7d76b2054a466b0a414289f9ad3c66351ec5
         | 5 => 0x445fd11189914caf947678e319fac64b036cce0
         | 6 => 0x55be3b4f03a51e61929db10ed50667a9bafdb
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x14b2c836030205616ccb22370b3a54bbf41c5ca7875
         | 3 => 0x280ea8328c122bddeafd67564f0001d85a40d9dc36
         | 4 => 0x17fec494b1849857516357e9c81f76bdefbbf7afa
         | 5 => 0x796da38263b675bc2a40179afbf2363a8128245
         | 6 => 0x190c72301bc85409ab4859998e7e3d64f399df
         | 7 => 0x3ca846e8cccb66734c0dda919cd43dc92823
         | 8 => 0x76bb92e398b86628375c19c4c74258566b
         | 9 => 0xc8583ce90908b36b17fae8e6669ba442
         | 10 => 0x12fd0ccb7a4c89048c118cc1f904559
         | 11 => 0x1a9acf24ef40cb6433c06863d7e46
         | 12 => 0x231931712082c1314092a117a97
         | 13 => 0x2c2f74333c723b00ef5375600
         | 14 => 0x3598b0b1079ecaed4aee74f
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1d9746d99017f8b69cb2125d032a7c9fe867b1aa091fe94
         | 1 => 0x73f6bfd7ff55ec91d9b9ae7449a63f285a7549f382d480
         | 2 => 0x381fe9f11faf1bcc507d012bf15f1d0ec5e11ba4a00f2
         | 3 => 0xd8c60a638f322f0e36c956e2bb9ac4bd5bfe4bafef2
         | 4 => 0x254b674fdde4d4ae1f93177b2a08d3acebaf2550ff
         | 5 => 0x523b151f4cbaac84cb574c56273d4b79c83d2210
         | 6 => 0x998cacb280931851d2cc22da51ac677e25c841
         | 7 => 0xfcdeb7c57515764adffd1c97bf75bbbd43e6
         | 8 => 0x17a96f7a0767060b806812bad4086c931a6
         | 9 => 0x20ee9fdd6c2128bfece65444142c4b63a
         | 10 => 0x2b4e952373f7cbf577bd92fab21a0a3
         | 11 => 0x36753b57871b18f0241e01d6fed11
         | 12 => 0x4211cd8c3a882f7d250e9ae3a34
         | 13 => 0x4ddb9463d88f7e2c72b794844
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x176066abcde7a791553d7f2bf70de60f15d099e44c37af9a2
         | 1 => 0x799d2037e0233e4fea91f8c8b65bbf8dcaa3e8bc4d07f7c
         | 2 => 0x1874fddd89dcc0547edb0a7f1f3a782ebb1b6aaa5f4b6d
         | 3 => 0x3b54ccacdb5d0d3a0f11aa2a1196b197caffd122780d
         | 4 => 0x77bd1cf0e839cd0147d9b3dee8a6fc0968b5cb1f84
         | 5 => 0xd345cc3258a1df12dff3172d04a96bff3897449d
         | 6 => 0x1500641478c3b5618c63a1c93d87b89b40a9e35
         | 7 => 0x1ec88ce82d02db4a383ceb7af09735d5c0bc2
         | 8 => 0x2a4b2cb12c7b7b399195763ac2c2863f221
         | 9 => 0x372e679bd2750a0f8518c64d518ed1364
         | 10 => 0x450f8955ad2d712762bd207758c2550
         | 11 => 0x538db1de49d29ec8599b8ee578771
         | 12 => 0x62503127df545768ebfa7938eb0
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x98b96926e281cfc2568dcd35cb289b653bfb8d529415298d0
         | 1 => 0x1e06d80c7eb7e9c9ff3cf16c10332f4a09af77c31346204f
         | 2 => 0x4788fd617fcf27996c8468aff49104148c4b912bb445c4
         | 3 => 0x8e878115b7b69691ce602c59d0de1aa496ceb2df7525
         | 4 => 0xf9eb3feeeed6125f74665bd71cfcba2ae93b8c4f02
         | 5 => 0x18d2ec9b2d42f715b9c5a9fa1a596641ad8f37419
         | 6 => 0x247c481a1f3cd08a8fceeccbe7472e4e362a49f
         | 7 => 0x325b98c4b87e19d639dabdeca0ece09e5286b
         | 8 => 0x420e4780dc96cafba0e4b6c5784769b8759
         | 9 => 0x5320ef6ea106f1c1ed820a6c911c326d5
         | 10 => 0x651da1a9c3553d21874a236e30c8c05
         | 11 => 0x77952cc55eba6bf4f29725c2a3d36
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1eceffb7bbc537d4b103a62a7a5cc15970a99c583f8be62abb
         | 1 => 0x4c1a386bdf8fb1ef361038af85d0a7048bd4ef021b3b1ce4
         | 2 => 0x9ad77c78717aa4a8cba4c7baa91736caeebae6ce530cfc
         | 3 => 0x113bbeef7c295cf5f75c0ba735f5d652c6215aa2e3386
         | 4 => 0x1bc615cc2ccfe00ac5ff0579b3b23f4e507e2f9296c
         | 5 => 0x295e5544fe6c4500f107175765dc8319721b399cd
         | 6 => 0x39d10e51fa56d42d3f7a52eba76301e59343bb2
         | 7 => 0x4cb769f2ac535f4cc83cfa989abdfd6cdf6a0
         | 8 => 0x618d1740e2833bc58335e717960af893d38
         | 9 => 0x77c34018e0d4efd5b0e59b9837d4d9371
         | 10 => 0x8ece14705a8574cf702f2193d61a89d
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x4a7f1877b124aafc60f46aad1719c6936260efe028d138088b
         | 1 => 0x9e9d1c738583effe45f8325c86f444ceafd22bd5f69c9aba
         | 2 => 0x12321f5354c9d38e475282a3a674715e798bcdfaf4d2156
         | 3 => 0x1e03acb73ca36a9972d76cd8b6d5d505ba130df753539
         | 4 => 0x2d98ac829d1bc2e84c1d65bd8c4de255c2ad10c91eb
         | 5 => 0x40d6bf5678087d6721fdffe3820d419a11128a5f6
         | 6 => 0x575ba611800f9fe1da63eb64ff5973670bf9981
         | 7 => 0x70952b67de38f551fad71240987f9d1aa8ddd
         | 8 => 0x8bd97285a6012e4f2f6c3aa635d825cfec7
         | 9 => 0xa87a43831dc046b22bdf4a4f4373b316a
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x9a8fb47b76dead3f22c98ef67b5962f35fc4fa2ebfe1a23c68
         | 1 => 0x12890f1331455abea764b232cffef01227420c0a586530239
         | 2 => 0x1f8ea62c10942c2348630cd70a22627c0f25bd112c1ba45
         | 3 => 0x3126f33f3a0cc3844aee3bf0417f4e6720ded11c8b7e3
         | 4 => 0x4761344d21e4ea69bbbd292411722a89ec3fe10ccd5
         | 5 => 0x61ee11bac6f1a21876edda0edfdf4afed3124e80a
         | 6 => 0x803572d45d02622e3404e1d64c60dbe0c6056ed
         | 7 => 0xa17385f62e4d8df09e5c43478e2cc89811e5c
         | 8 => 0xc4d31a98927e8e3972d5cadc485e7164e81
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x123acf7991b9272197c7d183b02502625ee57581e326ee1936a
         | 1 => 0x2055cd0ebc6033d276eac71995a33d28987fdc66e924bb43e
         | 2 => 0x33ecab8752bb0fea1d7d45ebc1debe5e25cd3fd40c06679
         | 3 => 0x4d4805733d48da682f3bfcb8242a4b6e195f565c83377
         | 4 => 0x6c3ea8082e9ff2bcf4a05649430544b74d378fb0b10
         | 5 => 0x904108ef35754aade4c085f57eec46e157a7c6802
         | 6 => 0xb877a17c0e5a4763f9564e8780885923e13a5b8
         | 7 => 0xe3e490a18f1f91476e1f3c18886a721dde5fc
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x203e5f946af719096ac68cb0e865012d5634e64c0b97778d1a5
         | 1 => 0x35be0b1baf4bb4c315b7b25224e34b7441d6e2dba929bfff4
         | 2 => 0x524f2d12af17a64445d183153c848890f02cb0148e79448
         | 3 => 0x76040e568cefda19ed1068c9882bb9bcbacd653da8390
         | 4 => 0xa06ae29b1d5c10d2c01b667a8866412d5b545e80bf6
         | 5 => 0xd0a5e60bec9611b01e0ea544b6aeb6caec63cd69a
         | 6 => 0x10591ef16b3d4e789302ce2a038631ee2c16c3c0
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x3f2cbbc788f128b92972bddafafcb7a0d28f1409b9c4e
         | 3 => 0x7a9b8800826eff17c04657560c73fa39b19b0b45fae6
         | 4 => 0x4941d3c8f0c736eb872e2942fd8c077fb37e4fe9344
         | 5 => 0x17108afc59b72868077b8c0e969630128a7c2c3681
         | 6 => 0x4bbc2f070399fe1f3191fd7072299b018bf42c1b
         | 7 => 0xb66f5d253a14e54f200e5f2533aaa8d9372694
         | 8 => 0x16364eaf02db6a1b8e2c41c3dcb147914df01
         | 9 => 0x255277546658a521f04aa6f13ed5b2666a6
         | 10 => 0x3863c1b7217100dc474fc3aa938df50be
         | 11 => 0x4ec0ae1778d242a8ecab1d7c3e5a284
         | 12 => 0x67993078a3f05bcf9b748dd12d4ca
         | 13 => 0x82167ff968b2a40a3e8aad5479f
         | 14 => 0x9d6f113d5520952fa98331d2f
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x5a2069843973bc75457abd8ceac338021ca691bbf19ef04bc
         | 1 => 0x162ae01b24aad12c5febbf4cc72f8ecb8c91151f6d536350e
         | 2 => 0xab860a52f42762b3a877aac7f37d9931903a26e62cba053
         | 3 => 0x2937b5d4d30ec00151a202ad3a335cb99ff065c30e30f0
         | 4 => 0x70ec9a1ea159d61dceafbf4e3b1bd563b13e856df386
         | 5 => 0xf7dccf925b7e19dedc01c90608494ba15a6f21982e
         | 6 => 0x1ccd6780e1a97fb09666421ced17d16d7be6f2b43
         | 7 => 0x2f3e3b6ebd3da3d7e25e747a2368af16ff0bc23
         | 8 => 0x46796b2eded6ce61bcd9389da2c006321be78
         | 9 => 0x61c38f65cb51d9bf7ca0c51f37c40b205c6
         | 10 => 0x802f30f44c03b3c3d947f0f2648f969fa
         | 11 => 0xa0c2dc97dc60040d610e8fa6b5ca310
         | 12 => 0xc2916f3d9fc10237ea54a0223ac7e
         | 13 => 0xe4c74c451fdbbbfeb051ddb1c1f
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x478363b9998d6a23248b37bb6d20dbb5684d6f82795ca39a630
         | 1 => 0x173999d4ecef888ba32bf545be856dddeed4e10a02e24fa674
         | 2 => 0x4a6b3c7ac1077f83e8971142f48761c02c77e72fc1dee8cf
         | 3 => 0xb3b064fe36e0e46f7796effd279ae761deb3a3e6faa67f
         | 4 => 0x16907cb4446cae55197e2d10d690b42c13d39b3dee93f
         | 5 => 0x27a672dfc09dc4c0c2f116de0187f72beaa1f4ada15
         | 6 => 0x3ed29f1a51dcc4b81e739b7e279aa3ccef79ec3f3
         | 7 => 0x5bc2d9e2098ab1e8d7003e902171a6edb1e722c
         | 8 => 0x7daaf89302c1217b10f8ca93d9c3ef7f03408
         | 9 => 0xa37b7b0a5f1efeed8c1481d39724d21e1ba
         | 10 => 0xcc0ebc54f730ad415219407370f40f8ef
         | 11 => 0xf647b7e71b2e02f96f5c82631cb4987
         | 12 => 0x12123e5709ab49ad84133e8e95b40b
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1d2cd0cf08a0e29f83703b0b27818f003aeb8034d5cc46db9bc9
         | 1 => 0x5b751b08fa00bdd039113d3425d6defda3d6c0410092d77fa4
         | 2 => 0xd8e93e8634636d5bdb7be4f688d0502052641bc3513a8a3c
         | 3 => 0x1ae456252ad51486206478c0f9fe81e960ba0575052e85d
         | 4 => 0x2ef5d7e460d4b01178c42d5243c7aaea5ac1a0710c115
         | 5 => 0x4a594367715d08de81cf989cbe995fc9ada5d57c28c
         | 6 => 0x6ce4a62597de2b27a477e19eac7d17248bd38ad57
         | 7 => 0x95cfdd82163be5c3552d7f609835b57fbc19453
         | 8 => 0xc3ee98a0463ca3a663b72109a04354de9a663
         | 9 => 0xf5e7b93bc7181d288681c58cdda2184390d
         | 10 => 0x12a5eda21fea9c2e55742a23e09d233778
         | 11 => 0x1600eb4f5cc4a253a2eea5c58e698955
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x5defdec2114579726d2f4c859c3ebdf90c56214f643c92dcf999
         | 1 => 0xe71d1162886dacca3e2f681efb6627cfd8a6ffd8892d03d9b2
         | 2 => 0x1d4306a149909626234e51ce274b74ed3e04c0b48d71b65b9
         | 3 => 0x33e427477076573fda110b9681e7cb9982de2be46560f9b
         | 4 => 0x534ec35833b67cd1ebfd3d070dd0cabb425736c5c12df
         | 5 => 0x7ba510b54ceff72deb8e58ccb0fa7ff0ac05b5dd0b0
         | 6 => 0xac3d7a67604dd3052e065615d765603d6730b094d
         | 7 => 0xe3dad452348579e53872aab242c92db31bb5e3b
         | 8 => 0x120ee860cd777644b1cfedf3d6e63cd204e508
         | 9 => 0x161d059f63607c90fec8bc3dc95972ef61fc
         | 10 => 0x1a4e5812fb89f3795a12ece4c31ca6fe8a
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xe290725e995175abb861db0fb533be7d7a88f0d7af7866516e30
         | 1 => 0x1e06d7d95b327cb1b3f0ff526a998aa7c13f6575e5ee14e92cf
         | 2 => 0x36e25877bd6945700d74457f5091726e9b84b425c0bb9aecd
         | 3 => 0x5a2d50d8ba0234d180fc7f7cd259393499ba40caddd2ffc
         | 4 => 0x887ed00bb4c4b0746002363f360631c47fa14b5afd0c0
         | 5 => 0xc172ce1a01c2f7cf4a08872dd2d78040b745f04cb06
         | 6 => 0x103d4327d68f9af52ca29d487af12c17b960792859
         | 7 => 0x14de64ffd303c5459a1e915b9d963fd07ce01b60
         | 8 => 0x19dad6534c4ef452c987588d871ee81d542057
         | 9 => 0x1f126e5c838391d2847ca78e5d633851a9ac
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x1d4ec56ffd44413dbbf61a6a15cdad9e96033f70a31e8ce2b1fd0
         | 1 => 0x38026d80cb73a18133e091a7fb9ebb21f10cc5fd3dd7c369343
         | 2 => 0x5efad212120bde41809c0db6a6158c9328e9e40716dec3c23
         | 3 => 0x9362ab68e2dcdee2797c1babbe595fe8ad7e307ee7941b8
         | 4 => 0xd54c95f1b8a9488d92af2cdc1d6537c8c203af8056683
         | 5 => 0x123b505281bbb726e94c807d71e3959ff89ac5f34e15
         | 6 => 0x17cc7355239fe60a8020f69cd86fe13ff01dc3af10
         | 7 => 0x1de35225b891f35fa5e699d20f36487d84e070a2
         | 8 => 0x245856578ae542289d7cc00f6fd1927b514757
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x372e64070293270a7bb7b3794c9b15eb77cdb207089ffb9049869
         | 1 => 0x617f617494fa75b9259ae591303baf293e25f50b7fdb0b4b205
         | 2 => 0x9bf882eff2820a1c7b13e39aa9d0463ec096e97d0773cd9b4
         | 3 => 0xe750d4e7546df26f966afc1d28b488d3e415c50d133f3ef
         | 4 => 0x142eeeb590a3dba9026eb84465ea164593e1adc00a76d5
         | 5 => 0x1ad0f2cabed45f764e1f8d973dfc769de4981eeb19cb
         | 6 => 0x223219e556d80a8e05e861329f91a1a08f0b81af8e
         | 7 => 0x2a22eb87ed733b09a52e6cd8aa47333ff49c8600
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x616487ab58116b457c74d8a0dd8596c7f9280b8d167466ae634fc
         | 1 => 0xa1b85280d09677b8a11dc2c442c40eb2e4fa257070d8601261f
         | 2 => 0xf6c98bd0437406a3649851c76bc4e568bc3b21910e9f89e0d
         | 3 => 0x160a6ffe33e85a222d7de820b9202dbecc4de359b4c83b95
         | 4 => 0x1dddbe937c1fb02f9d15d062c16b40dead742736395e2f
         | 5 => 0x26bbbfdc6d5dfe0c0a6b3ef7128767785f4c73d17faf
         | 6 => 0x306d8f15c9bdf6bcf065e7f8ea6921a46c179c792b
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xb9eb6ada7e345bacabe6ae5a8825963e274919f44baf587
         | 3 => 0x16b9d35e8f7bc084f9dae92d16ec63bbe8a999704c9790e
         | 4 => 0xd65f88de0351ca8637b4f0e6dca47d4d43179de8da03e
         | 5 => 0x42bfd19dd2d369bb6ffab48197d7ae900fbd907a8cfe
         | 6 => 0xd93aca8fab55b5c106663d11417238a4f265a75563
         | 7 => 0x207618c8b7cf351b4bf37a56a17e67408a3750528
         | 8 => 0x3ed5f19c7cb4562c5e79678d0ec3eb7ca0bd9c0
         | 9 => 0x68fff9a5f1d0f1d60df0b9712e8a8ccb314f0
         | 10 => 0x9ddfef132d25fabe558fb01a237cb4d0e20
         | 11 => 0xdb8796229c03be9b2456dba781ee43777
         | 12 => 0x11fa86a18d5ffc7e59ededcc523b96ed
         | 13 => 0x167eaecd6f7df7fa9e1f6fb645a951
         | 14 => 0x1b22405ce483c6bd96ad04044eeb
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x12ef310ba6df48bc6ed458087ba524852f32daeb3d1086cc24ab
         | 1 => 0x445047674089a8dbe3c3592f288d7ee7dde155925bed6461734
         | 2 => 0x1fc88d8e1b719d4e5f931cc197ee46bde36b0e6b5760d10644
         | 3 => 0x783c7e94a0b6d8a0acb1ef3564d5f9a48011efcb701c58e1
         | 4 => 0x145e03bb06b5bd63989514707544ef8a6e5dbbc3be73257
         | 5 => 0x2c55e5e13e8c7adaa04e8d4b8f22cdecbffff632b27d2
         | 6 => 0x51de6715c344e617a828cdeceb1b5d943c2df69db84
         | 7 => 0x858062168326832f1926ae34c251b022c9b761895
         | 8 => 0xc62160d0429f0641d49eb826aa504835e8747bc
         | 9 => 0x111994f43a0673fe8d07bcaa77297781d1043d
         | 10 => 0x16541895524bf8169d0055ed0c346326fb9e
         | 11 => 0x1be5e076257d148871c0a43e72b03721c7
         | 12 => 0x21a5ea715f16b73af0a6ef00f47e569c
         | 13 => 0x277013c5b6a160777a238aa14487d3
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xdd2849df8e1b7d9cda26bb46876f060a4976ce84171fbe06efc73
         | 1 => 0x45218295380a64c6534572e0a38cf370cf8ca1c7895537fc76d5
         | 2 => 0xd98c13b3f081a98a0d80bae18eb1f90876b96482eca33e948e
         | 3 => 0x2072a0fc813eabdd934d510524b23bd84d153d8b8d1514b17
         | 4 => 0x40a12e5f87647dd24594e61685d3fc8d2dedc4e80f7b066
         | 5 => 0x70c786bc8edd2906553c58ad6771d8f7b64080d5a3412
         | 6 => 0xb1a50ec1a6c4cd7a57d738a512abef48eeb7930ab6d
         | 7 => 0x102269c288eba78c331fb32987036fbd57eeb7f0fd
         | 8 => 0x15fef65fa1417c50d3b02675ee3d7c30ee5e80fd
         | 9 => 0x1c7f537654b167a1f8eefc74bc592d4fe9dbd1
         | 10 => 0x236fe256ee4ebe934a8d326514812843d883
         | 11 => 0x2a9f3f4d081dd0dcbffc2cc150348c0a93
         | 12 => 0x31e12d46cdc60eaa079c50c20ca77889
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x56d8532220c22bf888ec280fc6dc09da41c349adc26d8121942582
         | 1 => 0x10b56309d7bf1428e21503490090dcf59e8f478205588126bd76e
         | 2 => 0x272d8f943e77d6f20eea6defab0b86cd218aca3d55c3e159d7b
         | 3 => 0x4d0e84faf312f969c7dac21556649103978c0976db3c59ed6
         | 4 => 0x85a52d8d555bb172393ec3e2bdcf79c9832362dcff5dbeb
         | 5 => 0xd25fd2c0ec0af4b55e50ff00dcb632b7dd5e097b409d2
         | 6 => 0x13292d9eee0d018c5a62f1f4b9852d7a5ab3f5d6690a
         | 7 => 0x1a3e27219314c80c84af402c0b1d37102c62959e89
         | 8 => 0x222eaa6374e09456770ed95942125bab5e7d4481
         | 9 => 0x2abdb2301f880fd11127a14962f6c33ca00748
         | 10 => 0x33ae92cbab24a70809b58b0bda6e09768f1b
         | 11 => 0x3cc95ff8d31032e8fcc27f8187debe2e96
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x113098558a76e8ac642c0fc0702c7e1ae15c52698238a85868035b1
         | 1 => 0x29cc56dc1cf3741835b4d973b17dcf3c62ba4b0522f20b5b608a3
         | 2 => 0x53f3f5c530099a891250d670594d4d38203a45331ae005f9baa
         | 3 => 0x93dba35634e8547acbe56c37d35fe678f74e88333f0859725
         | 4 => 0xec0166edecaf5db1c9c6bad02bd25308bcb5b7f849589dd
         | 5 => 0x15c83f47059e6a54f5b32512f57fdb2f898d2e75b368b0
         | 6 => 0x1e34f31e6fde146a260ffcfe0547681f8dab47e7b21e
         | 7 => 0x27cc2899cb03e4e46b8993819b8da5ab0b0282a7be
         | 8 => 0x3246d74c56aa7a261c667e955e7b5092f7070bd2
         | 9 => 0x3d5aa945e7177d1f230d11373a5ee23efce0f8
         | 10 => 0x48c096bf8a5ed309b2f7439ecedbbe9e396a
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x29119de8603d66d3548378da640cbca19b17ba7eb651aaa59d3cea8
         | 1 => 0x565091ff099349756fedcdfe4fef005496711d488cf0a81e82d78
         | 2 => 0x9ca93764c774aa496909adfe56f4435cc43fe60382a79ce06fc
         | 3 => 0xffe16c09d91efb461d28cd46a8fa0ea8a96536c674366099c
         | 4 => 0x18153309679b1080640416f84bd45f19eedff2c24c3ee560
         | 5 => 0x21f9ca91a774f9ebe01f8f36cb32c0a4186cfcaa918e07
         | 6 => 0x2d721fc71185598f8e070acd105ec7572cd90c35030d
         | 7 => 0x3a2e21c907fbaa0a597c1f7e280ee901755f6213bc
         | 8 => 0x47d42e28167efae431ce6ef12bd630da7b9cc9ac
         | 9 => 0x560abce63835a8322364ae737337c12c0f1417
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x5473e642530f2d1742927a7b5a09d7c3995257394fded447b1cb4b3
         | 1 => 0xa0375e27cb3e6b7926170641c5072b7e78fc1af77ceafe8caaf15
         | 2 => 0x10e086f5f5f78f3772b202e42a1db9d914b2ec8f18d70e760851
         | 3 => 0x1a0cfde575785ed8f47602894cb3971308757cd5f18b66b696
         | 4 => 0x25865ba7432c4240b21e97715c003bd6448bbe83dd3cb259
         | 5 => 0x331a2f4291023d8472c52c75a1900517f99195199cf301
         | 6 => 0x4272dc8e31ba62c3033a9a06530b44fb9467800d94d3
         | 7 => 0x53274f684891292ea44687b30c967addffd66e063c
         | 8 => 0x64c88bd5941942d3550220820ad846aa401519ef
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x9e3a9dd54382e6057dede51e151ceb6fa6ba7bc6aeb82b0751d745c
         | 1 => 0x115cbf2a47aafe85c71a64b30e91cdf5c802330d34ef3372bff475
         | 2 => 0x1b9f8bd0745dee9618dbada110dcd89c69e2ab5bb018d5bcc122
         | 3 => 0x28c4f6eafb8dd3f88bc3a45a643b1753b42ba10b71522b29e0
         | 4 => 0x38ab8c7471e32b41edc2800ac844848d52a25735883e59c4
         | 5 => 0x4afefe92bf4d737c19c90d2dfac6b7f44433b603f7bf02
         | 6 => 0x5f492ddf50dc3be29738b8f8e435f6f5b97afe88136a
         | 7 => 0x7503f73e985d706ff1a670749867e79c979a70de2d
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x116268454dba0fc2728a0cd2582c3981c53fdea5d3e8ca9dcb80f297
         | 1 => 0x1cb4038fd301d7f9076d59d145cb28d8b0d7cad845822af90231d4
         | 2 => 0x2b9522e6a709af14041ccb815a4c5ebe371b03fb04e6df85ffe5
         | 3 => 0x3dffd904c2bfba7de663a7ffa75170a0edc3e9bffbfb404ade
         | 4 => 0x53ab96a01c34276a982b349aa0bfa2cae55539622cc75d24
         | 5 => 0x6c1b472900e8a2b00a30eb82f3d43496d5bad3d206b9dc
         | 6 => 0x86b25df3f703db6f352037f4197e6c4bf6d84f6fafb5
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x23ad96da0985c87dddb093eb717210570c71618f40048602a8
         | 3 => 0x40c309ba1fc199160bad3e8e62269ba324e81059fd96e7960
         | 4 => 0x24e418369d80b8c9b8a29452ac1835018c74c76de3050bc0
         | 5 => 0xb388c06a129a821146d5693d25dc8f2b0d88cbcbf631c2
         | 6 => 0x23bfa2a836b06f577d78fd8069bbf4ce0b6dbd637501c
         | 7 => 0x53d45749627a92ad06383812a08b618aa21f9a3d4f8
         | 8 => 0x9f79861b328ad8e97c1ed1848a1f60be678da850e
         | 9 => 0x1065eb2ef0b049cab40d9041726c28f4fe445596
         | 10 => 0x184fc000756c1d92316fb4cf6259724ae443d7
         | 11 => 0x2160153800304c19930d09b9d8880d92e7ee
         | 12 => 0x2b385d0794243ca395e875f3192ebea105
         | 13 => 0x357d236cf5b9b3e0ac978d2f965279ae
         | 14 => 0x3fdd1e65f3441ba2ce6f943596e695
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x39e3be21979526332bf69db4f1839cddcfed591dd1eea8c0113866
         | 1 => 0xc60c5f9d20c07d9df02eba4046d3c4235b94006a9076326388cc6
         | 2 => 0x58117e66f6f8d675e0e2be23ec4dace3a8032b6ab2e8067b939f
         | 3 => 0x144c66299346dfdbf0fead64c65561fa4df6ee61bdded09e1ea
         | 4 => 0x35f2f62f97dce2ceb1e29496fecce4db60cca99b5d0b0982b
         | 5 => 0x736fcdd00477655e3b384a09242338b291d50af53287edb
         | 6 => 0xd1d1713ad5cbdef5c858dc05d6feccdde73f42d3ae010
         | 7 => 0x1512c22d9abfed372b648c572dde32a4bfcb20dbf345
         | 8 => 0x1eda81c9d3c0b0b725ed04ecf6de2f3bb883feff76
         | 9 => 0x2a12854560596317d1541742a45c3434aaa2bde5
         | 10 => 0x364b9774441fcdd58041a243e90204596daad1
         | 11 => 0x4318beabece3fa56b144c5f7a9c38391d003
         | 12 => 0x501818a4cde181af278cc92c2332b8f242
         | 13 => 0x5cf6cd80a697f96b3cfa79d94f4a16d5
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x27e00250a91ab4e2be76f2a0a37f06e001d0eac8109a0a6f4abd1a84
         | 1 => 0xbf9f5b04d66ead14045e42aecb9279ada4a230bbdc2791e73d182b
         | 2 => 0x24c11528e0dad65073c7a548635617bb12519add9965c26271e70
         | 3 => 0x56031b0a70f6200997cb6c26bb9d95c8eabac8f91ec350080bb
         | 4 => 0xa879d58b61e9d26a980c31147f2e9d048e64c0226bc7b7145
         | 5 => 0x12197ca603fcec38b809c096a0118e6437017888edead722
         | 6 => 0x1c1d4974414599c9233034b737fe76996660c73f28fd70
         | 7 => 0x28536620cef413f0af72437c090b5cc13286d7d3c7c4
         | 8 => 0x364e87cd99ad044edf96b61a397d5e947773a6d135
         | 9 => 0x458d7aa334f2ac73fbafa74a09f1b94dcf4c8a83
         | 10 => 0x558e4a976aa5a3135ff7aea8f144e3f3fa27f4
         | 11 => 0x65d9f0ad992293dd26aafa4f370234f62ced
         | 12 => 0x760a10d652480ddd8d35d26a51610dbff0
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xf2b6e8b87dd0dd143f4eae351abc132005a635b8e4bb34ccaedc3f6a
         | 1 => 0x2d6cb800a84315705336665462a18ba88c0a799be1df1cf963e3db3
         | 2 => 0x685d670b3f832d982031a786a80b6246189e6c95e1e0cf78bae19
         | 3 => 0xc9cb41fe983a41b185e7e8bf4394fe54fa2f7b0f656f3ff4562
         | 4 => 0x158b9b80991ee7e682f2077a16493434317d81bce6c9092da8
         | 5 => 0x21727a97b559c9af4cf3fa9a24c166b0087c1b3d5d0ac26a
         | 6 => 0x301d235410ca6b13d7d3c501caa3f3837676c55a1e6ccf
         | 7 => 0x411912750f905b83521a4387c2844b6a3e186463b57a
         | 8 => 0x53d2664f188d9fea2aeea53732d18f907e925103a7
         | 9 => 0x67ac7d1948519550ecd58824514bc0e226b24d4c
         | 10 => 0x7c129a7f5af015604073173478ea38c65a2d52
         | 11 => 0x90812f5defe758c66c08ccd553a37617836d
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2f24d1a339273520a7ade2ba6d97e8ac2b997640e0361eff8878f935e
         | 1 => 0x701f84c8df366fd85c3c345db36818a90b03b52514f317a5293c696
         | 2 => 0xdd36c2a34bc21f7f4c57dd9f172370a2893cf2a9f9ba120f3d2a7
         | 3 => 0x17f9366bfeb5a0ecd0d33d85dde3ad096562490f7283f1e5f60b
         | 4 => 0x25baaec7cbb841fbb475ed1d00317acad2cb90b8ba129b1dfa
         | 5 => 0x36fdc3a3f0c69c347511511dc33928fad5dba844e00c4a35
         | 6 => 0x4b541b21caafd392bcc5662ed8da2c8794bf347f73e433
         | 7 => 0x621989d5efef2bd6f3b0acd508437bab4c93f1fe5a47
         | 8 => 0x7a93214a9875a3a8096c810a62f7a6cf56636334a2
         | 9 => 0x9406d2e49dcbd4c3f6292c1f0da066519f6504f0
         | 10 => 0xadca3b1246010797421561129fd0f110ed1430
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x6f188e053213d291fef0509b8aa359e7ccc474a6bc147aca5eb937bb1
         | 1 => 0xe5138e4a39ef1ec778bf6030d3fb0cf1274c79d97d79518c69ceb47
         | 2 => 0x199113e41d27aec2edbb8509d543c730396feb7ec08a4506ab3563
         | 3 => 0x2927fcfc024475dcc85a542428d99d9a87e1aaa483488554ba09
         | 4 => 0x3d277ba776d430a2227eb5279d0c22d6348dd4f5e98921c4ee
         | 5 => 0x5534d0404ce9078c2bfc357a7b9bf6a6a9e2adf18f498ef3
         | 6 => 0x70a385fa99b26decba3983c821b534b5e148fec5c1182b
         | 7 => 0x8e9a46a3977d2becb1d46133cff4afa1e3eec87fc792
         | 8 => 0xae33512ffbc37acdfdbaf39d4255a6206241267251
         | 9 => 0xce934165c2a0103c868c5c294262e2fdf6bc7571
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xe1ede8562112d440857cde2a38ecaf74f84855e3fd2407384f36cfc36
         | 1 => 0x1a555378233314352759f8d282fb793a8d1c334b8c7be29d94f6990f
         | 2 => 0x2bb7c47c3a3dd3d34fc5e1dc0023b58d5287b5f024a3d3a672d3de
         | 3 => 0x428f7900d06e66db47bb5ba199eee4298b658f7b0e6d63578406
         | 4 => 0x5ea9de6e1ab11fb0c5c9d7a5c5a3b6e410f770105c4eda3d37
         | 5 => 0x7f61c281ce7a4977e9c5419195f000b77991351fbd61064e
         | 6 => 0xa3c5362f3774c50f28dbd1f8abcb8365377af84c4d40d8
         | 7 => 0xcabf609d66431eda143f570d431aed043ea10209dba3
         | 8 => 0xf339f4bef4a0452d056810b9fe000737e03143febe
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1a34681f35ffcd9ad581c32096d3c5173f6ca49321ce153c66a8566777
         | 1 => 0x2d49a6f3c8087293a837a3fb695ae31fbe7b27c8536eaa839f379e01
         | 2 => 0x4709500bfa06094fa70b56401c718a4517ab25c94c7895782b7167
         | 3 => 0x677b148b6ec08702c9f9f6e57249ab15bc43b277ff47c1611abb
         | 4 => 0x8e17c2c5493cfcc3ddebc4ad73f163001d24fe4425ae582aa9
         | 5 => 0xb9e303dd018fb9a9ad5896999aba4e09c470a6de5d32e763
         | 6 => 0xe99b358f4ed36e069bf6251ce8fc8a1a0ebc89145ebe55
         | 7 => 0x11be75e81c150d2f6128c900afec0832215a441ab27dd
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x2dace37ef0eab6b517c07f1f4c20fdb7038c23f971fc9a6c400a56e88a
         | 1 => 0x4a501e36625e78b2f3280b78f1910ab622b1888b11c62193476eed81
         | 2 => 0x6f536be7bbbf65e739162f634ac27c22766e57b6f8bcef6a16700c
         | 3 => 0x9c65d31ddaa98ed2175ab4d1c53002890eb93edad89f8c68a410
         | 4 => 0xd0980661b13fd0759145381fb1466d4d2df529de168f67cd43
         | 5 => 0x10a86c23c049795d83365019114336426111878cc1b7162c1
         | 6 => 0x14893b8aa82f5e4016761d0a716e9c2d8602f18dc01080c
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x790684aaf854aba633cdb237c76db148deab294e7a183f2dce14
        | 3 => 0xaed485d932a9176928f43030c3e2f2f57106183858e176fe9ab
        | 4 => 0x58526a70b35eb93d6e6790dcfd65c5e503f53a42911f3b8adc
        | 5 => 0x184daae8e8485c1c85325805e5e7d74230410e6613932709a
        | 6 => 0x474a3fdc15e57af12332d7586dce4561d38064692de60f5
        | 7 => 0x9cfa2b56cbc0fae9df3256590a3b023ddafab4f0269bf
        | 8 => 0x11dd49a377552ade0021cfb41a11e10fd262208eb723
        | 9 => 0x1c72bf1ca1338423958eb6b4db1fb957292838ba39
        | 10 => 0x29034e343b8843eaef3517cf42b079b9880c24b4
        | 11 => 0x36c81ccc33b3e54c86a6716f0d77fb58a19cb3
        | 12 => 0x44ea6ce2a93abc00727223eb81aba14abcb4
        | 13 => 0x52a3e640504a37be4f330c27b9dd74eb39
        | 14 => 0x5f51a9b7943ffca68bfd1d0ff58fb79b
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0x13567270e52f75993f536a8a147880ca0caf3aeff184bafe70cbd0dd9
        | 1 => 0x237dbf039d6373cc507fe664eb07d07a7ac7de1057eeccf25d941fdb
        | 2 => 0xd78883ee0e4f5e94ce739a997a644559ffe1fc1457afadb80f3233
        | 3 => 0x2cc1931c484f3fda49ceb70a72fe52c72377ec4b86ec1d757297d
        | 4 => 0x6e2952674a5beb5f0cb42cfb652608a02c6478c65e26b6ce923
        | 5 => 0xde4f647616f583c37fbc2f6ee5aefa995bcde652503b15b43
        | 6 => 0x1821cf726096ee809a882338c102b5f730151ad0807861d5
        | 7 => 0x25704181b1119489464e391ec8938cc8e664bae1af6685
        | 8 => 0x3541a03e513027f4abfd1f483d9308f9721014aa5c41
        | 9 => 0x46c11dda513a821a698a69690e8d9b88b5b1b2a045
        | 10 => 0x58fb25b1d755768c42b9880443e54233be71c8a6
        | 11 => 0x6b010f6eba4e9fc7e5893389069bf4eac337ee
        | 12 => 0x7c026ea6231b2f56937a76c748e48a41f2cf
        | 13 => 0x8b5adc0af63539984df350afee7f9d933c
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x6fc0fb285199c2a7205e8c423a3542d82ffe2dbb1a13b7bae15bf50bf6
        | 1 => 0x1d45ea8aff0933768b66dc7110233224d05c6ec1444c63731235b3ef8
        | 2 => 0x51464b34cd435261141424ec22ad14a01d29e859e74512c7f4ae17c
        | 3 => 0xb02082a84ebafd34879aa4de871b07d96095ae953138f1a371be5
        | 4 => 0x145d4baeb7f7da55bd412d92101c3879ae86af75edeff6b6ee7d
        | 5 => 0x21834de05a79e6ecffb6fd90fe6fe933d64ba8266cba7de720
        | 6 => 0x324a54e25b485db7ce8af6729a7623b05ae593f6bbab5922
        | 7 => 0x4617f7a904114d4be5e5a279c89e46c325d27a4de7c577
        | 8 => 0x5bfff0450763cb90883a99d4794b84763dde1cdb7a87
        | 9 => 0x72eaa098d96c0d77480bcb4050518ec4873ac3bb6f
        | 10 => 0x89bc28776f6d7a0baa0b3ffb062191f45e7bdc95
        | 11 => 0x9f73a60eda36f8a73eed069a7e5effd73bcedb
        | 12 => 0xb33edb37e61345519efb088f97c19187551b
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x261720b4fa436360d4b865dfb7543f79baf0a95ea3ba189f11184a347e8
        | 1 => 0x66c61baa08e539c95cc41369a0143214d14701047d9a412191402af25
        | 2 => 0xd9e91fc4db05bc0ad68a1a84e028000a59f31ff6dfc905052571c89
        | 3 => 0x18c61310c2c0974c06cdced7691ef5a3c49992570df17114efa3af
        | 4 => 0x2869f283f98231aa26283251e86f14f194cb1cc8169b44531819
        | 5 => 0x3c8418e8bae2757a1a081901573e524c47fa15504d00c290b8
        | 6 => 0x54815c427524b0e11fda6f2aad83746c0991aeb1db6b34e5
        | 7 => 0x6f648586e043de16c2bfa30b7c67f48e01fdfe5e9e474c
        | 8 => 0x8beebcab131cdb8baaa61f025175940ea85152fab1e2
        | 9 => 0xa8caf00bb363558b7917da363834f0ec0ee84a0436
        | 10 => 0xc4b503f537a84533f39dfef5f0c2282ba9dcda1c
        | 11 => 0xde965e87ecb18a85b015d8a6dc378222127afa
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x6e4312e33915d1255d8ac768f84735377d6361b94e062b365bf24affc74
        | 1 => 0xf0bcb38220663ba4fd17b4b664902ada0bf67b1294ff182c606c68d7c
        | 2 => 0x1bc4dcd39e6a59fb965e930b478f40a30a7a9fb0446bcda2e5fcd426
        | 3 => 0x2dc1ccec5b29b1dc2f7afdf05c227a63dda6518f9148c13c252492
        | 4 => 0x453e0791747bfd2f6087c22481b8f575db516d06c05c0c7e2de1
        | 5 => 0x61c8fa38f152913bb840e64e9cb4d030169419361aec45a606
        | 6 => 0x8260449d6b388a5ec85cfb1b04afeaedb999a8474255da91
        | 7 => 0xa59f076599473fef4752833ab7eed682178ec2e339cd0b
        | 8 => 0xc9ef6886bb4f6a23698f1dcf5e20932868422e5054a6
        | 9 => 0xedba9645aaed354cb77ba82e81cd1d81f395e741e3
        | 10 => 0x10f905b9f3b698c4a2c72d0f322a67069cda47e14
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xf684efdd9c1d01503cc481c2b611a6ed772d4b8b18be24f05728f921046
        | 1 => 0x1d8d4817affaf30b225501fcab7c98c109f5896e613952dc0bc3079fe3
        | 2 => 0x31db973c5b1bda72a8fb37ca7939c95f6f74dbf647b419b08c87bb82
        | 3 => 0x4cd1a27419f298b7ce85362925f07a638c2d53b1bcc056ecca3aa3
        | 4 => 0x6e47c351cc7f4369c3fd40802498f9d30a61151ffdd2e256cfcb
        | 5 => 0x9551657679d2ed75e803b689e9d2daec6d0886fe0e38627c27
        | 6 => 0xc06d9dbb31333cf948a5c7ebd1bd0fa8105e54783392bec8
        | 7 => 0xedc36de36d9228187fd2dac0e40158a2fe45cd5e4245b1
        | 8 => 0x11b5c774c1ff7c1c9d8400fcf913098f00ffc0258eee8
        | 9 => 0x14759713065cf6d8fd76dcb66c7c407d2288f28f894
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1e0e8f9d3e669cf2c795778fd39e96d422bb0fb81b0a2a6d6eb5077dede2
        | 1 => 0x34aa66202a0d2ad344883f860230dc9b34c48396dc6b49d8929470967c
        | 2 => 0x533d82489052d0f0947010d82dd2b5c84b9a34e270b722eb893bef7f
        | 3 => 0x79f4be12bd348e442deceedff56452a0b6a7adcb6913929487d072
        | 4 => 0xa827615b20302d07c33055f3b2e9230e6158dc5c45de41407a20
        | 5 => 0xdc5349c8b959526e5615f81412d9532ed95fa2e5d4c5e6c12c
        | 6 => 0x11463364d9ce4ca124fbc8a7aa15394aca8ad4af23755bb03
        | 7 => 0x14df90f39013f347529a333a2a796965195a8bd4f5fd8ed
        | 8 => 0x186b1ecb271be9b25c36d082bd712a429566bafe0481a
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x35e71c1693b3e00757232eb39f2f5c3c1e874883264d368402cb0f51de34
        | 1 => 0x583af8023598ca03f2f0b266b874480eb18de624bf9ca3555f12edcd93
        | 2 => 0x848e01a2969fcb1258e824c8a9f7e66851aa13f36c59f31a5d586f01
        | 3 => 0xba95ed06e3281bb9e5f54a8480c2c8caaed63ff5454a5fa5d92d90
        | 4 => 0xf90330a303de8b348a53945fcd430721aefbe84ecee4c791002d
        | 5 => 0x13d9d300b0b2f855f58e83da5326427dc1d91595e1a7edbd9cf
        | 6 => 0x1859f290b64199f6e1d1c609fa4e94727fb67b25d2ac529b4
        | 7 => 0x1ce119d663d9bd9c07772974274b8739798a5e9d1010f2c
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5b47bfa069e584121be46c5a89a1636d00cd5448ede83a926b4a28b1059b
        | 1 => 0x8d9479ebabd34469d7b5b390fb8c2368d4550b51f57a9e62845ca8acdd
        | 2 => 0xcc2102e867745b1fee874f519c589edff82885cf3d34a24d57c01354
        | 3 => 0x115fbf6101f294cbeecf74fa4e8398bde6eacefedfda02145ed4bda
        | 4 => 0x1690058aa34d4094f216caf412d103e7627921d1215e87587ee04
        | 5 => 0x1c216d927d82dc6dbd1ad8d37a2d8f0ad8e7694b5be273d4f23
        | 6 => 0x21dab244aa4653209e4a4a60fc1f310e4c011813bea584c61
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf14_16 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad14_16 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf14_16 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf14_16 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf14_16 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf14_16 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf14_16 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf14_16 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf14_16 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf14_16 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf14_16 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf14_16 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf14_16 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf14_16 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf14_16 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf14_16 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf14_16 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf14_16 8 15 16
def radBank14_16 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad14_16 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank14_16.get ((j * 9 + k) * 32 + m) else 0
def quota14_16 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,385,355914), (1,8448803,57064878), (2,616783268,941570487), (3,28,143)]
 | 1 => [(0,385,355914), (1,8448803,57064878), (2,616783268,941570487), (3,28,143)]
 | 2 => [(0,385,355914), (1,8448803,57064878), (2,616783268,941570487), (3,28,143)]
 | 3 => [(0,385,355914), (1,8448803,57064878), (2,616783268,941570487), (3,28,143)]
 | 4 => [(0,12760,1324791), (1,118049627,196069068), (2,378761,975468)]
 | 5 => [(0,12760,1324791), (1,118049627,196069068), (2,378761,975468)]
 | 6 => [(0,33014399,325898586), (1,274885843,325898586), (2,28,507)]
 | 7 => [(0,33014399,325898586), (1,274885843,325898586), (2,28,507)]
 | 8 => [(0,13292965807,31612162842), (1,18319197035,31612162842)]
 | 9 => [(0,13292965807,31612162842), (1,18319197035,31612162842)]
 | 10 => [(0,1876307,2688452), (1,812145,2688452)]
 | 11 => [(0,1876307,2688452), (1,812145,2688452)]
 | 12 => [(0,1121,1261), (1,140,1261)]
 | 13 => [(0,1121,1261), (1,140,1261)]
 | 14 => [(0,1,1)]
 | _ => [(0, 1, 1)]
def scalar0_14_16 : ℕ → ℕ
 | 9 => 0x1078c836a65c5f2722fae90b4d8df1aa8b9c8
 | 10 => 0x1af409adfb31557721af55e5c2d2abee67227
 | 11 => 0x2ad018f272b923c04e26e05b41511f72a2cf8
 | 12 => 0x4263513757a68f28fc32a8a45b826357560f0
 | 13 => 0x64eafa06e40e54bf46edbc754ac1de9ad3081
 | 14 => 0x96dd3bc97510d5a178cdedea12e5db792cee4
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_14_16 : PairBank := eval%
 buildGuardBank 14 9 stateBankCell gBankQ14 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_14_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_14_16 : PairBank := eval%
 buildStepBankFast 14 16 9 15 rad14_16 quota14_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_14_16
def bankAt14_16 : ℕ → PairBank
 | 0 => bank0_14_16 | 1 => bank1_14_16 | 2 => bank2_14_16 | 3 => bank3_14_16
 | 4 => bank4_14_16 | 5 => bank5_14_16 | 6 => bank6_14_16 | 7 => bank7_14_16
 | 8 => bank8_14_16 | 9 => bank9_14_16 | 10 => bank10_14_16 | _ => bank11_14_16
noncomputable section
def V14_16 : ChainDetailed.Page := pageOf 14 9 bankAt14_16
def Oe14_16 : ExactOffers := exactOffersOf 14 16 rad14_16 quota14_16 sharedEBank
def O14_16 : Offers := offersOf 14 16 rad14_16 quota14_16 sharedEBank
def G14_16 : Mix.State → ℕ → ℚ := guardOf 14 gBankQ14
end
end Uniform2754.ChainDetailed.Product.Cell14_16
