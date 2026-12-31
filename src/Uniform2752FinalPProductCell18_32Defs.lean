import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ18Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell18_32
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ18
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad18_32 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x3d1109c4ef1054eb040fb447504c06614
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x141980419cc002c4a94b8316b648086def7
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x891eed69a1ad89c91632207088f4cfe12b2
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1c2fd73c524197031aba17508c81b2bb5f29
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x44bd24af8ebfc57023b1f0c42513e6898164
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x8f32d0a5a669833ddf1bcf9c298a1163c4a1
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x10ebe00aa94f88122a13329cbc08be85ecd5c
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1df302ec9b02038725667f729dc1fd645c254
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0xc04b902c083f954dbbebaf71547e8e42934
         | 1 => 0xa21fe92488298f7edb29e60b9148731f71
         | 2 => 0x2859b9e54eb316b7800fc51619991985e
         | 3 => 0x507066c99fd4a7cde8731971f8b2e8e
         | 4 => 0x7179fd4e2fe5f782b2927b5f09920
         | 5 => 0x78aadd0824fc867b38b6772382f
         | 6 => 0x698cef3803746b3dbc6751cda
         | 7 => 0x50eeed7ba979d514fd4a175
         | 8 => 0x38a47dc6946970b71a80a
         | 9 => 0x252044559e11d9b52ce
         | 10 => 0x172d6799fa3345147
         | 11 => 0xdf0bbcae651375
         | 12 => 0x824aaf5b3157
         | 13 => 0x4a5909dfcf
         | 14 => 0x299ee556
         | 15 => 0x16eead
         | 16 => 0xc78
         | 17 => 0x7
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x48efb187b065da913c711287016c22c40c33c
         | 1 => 0xdbd1ba9b982d90845f09cd929ba0549642f
         | 2 => 0x18214a0d8b00276b1843923dd1326ab5b3
         | 3 => 0x2004d20d0b6667e3099485bae5806715
         | 4 => 0x232daf0f9872a4f6a24349f3a5b134
         | 5 => 0x207c16befd136e5a75fe1742c305
         | 6 => 0x1a26bf0bda60d3ed09df86ee2b
         | 7 => 0x1308235078fa770fbe9d3e60
         | 8 => 0xcdd25295523b7a0d73a7e
         | 9 => 0x83a9dfba98c6e12ce75
         | 10 => 0x50c2e204a87e80f18
         | 11 => 0x2ff1037513821e4
         | 12 => 0x1bb9bc12fe811
         | 13 => 0xfb2a233c45
         | 14 => 0x8bbc8969
         | 15 => 0x4c9c0e
         | 16 => 0x297b
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1b56041e82cc84e3382888c0dd8b02acf46931
         | 1 => 0x35b0ac755e782fcc3da441379cff9e28cec1
         | 2 => 0x49b462a0f0fc0190df6ae19b0cc761d4c8
         | 3 => 0x52449e0ab356efd8df42932095d55cf7
         | 4 => 0x4f3013ccc4e2833272ea9474cb7f11
         | 5 => 0x42e91791776b9a6ac3c8625b4c22
         | 6 => 0x32d6572913afa59af1b6141754
         | 7 => 0x2398b45499846e98dc4bddd7
         | 8 => 0x176d3d13883e6fdfc9e342
         | 9 => 0xeb3d4cdc869fc0ffbec
         | 10 => 0x8e45c9d2b8c8137f1
         | 11 => 0x538e90f8eed44cd
         | 12 => 0x2fec414ce9475
         | 13 => 0x1af48852b34
         | 14 => 0xeeace672
         | 15 => 0x8248a4
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x554ab26d1834d45b98279d910263ab5d6f0bd0
         | 1 => 0x850b4b114290ecf0d131069de714a77cdaa8
         | 2 => 0x9eb5560c9f64926580f98e0d6513b90930
         | 3 => 0x9fd3f64921d19f6505bcd3ba8d1a6a0b
         | 4 => 0x8dd520d11dded88390c37d5fe40147
         | 5 => 0x70fe8bf6191283c40211a060cfb5
         | 6 => 0x52668d7f2111960eb08c13a776
         | 7 => 0x380f56a291ca9436ccb32393
         | 8 => 0x24239fe610f6c2593dfeb7
         | 9 => 0x165671afa209d8b586f7
         | 10 => 0xd5ae33492efa6d1e7
         | 11 => 0x7c61922657658bb
         | 12 => 0x46d62cc6796e6
         | 13 => 0x279e59069c9
         | 14 => 0x15d2ec048
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xca582d3304e81d219731aaa8d0ec7f3fc80a2b
         | 1 => 0x10f4b8a0a14e9cb5f0840b6d25a29c4d61795
         | 2 => 0x12551311c85f5c7e3d81c10ecd3139b0dca
         | 3 => 0x1126a0a1d0e51877d4b26be52b0ef1ffc
         | 4 => 0xe5aec993b577a0d2defc48cc9abd7d
         | 5 => 0xaf1fe23883651cf2131b716aca0d
         | 6 => 0x7bb3b751e6eeada35288180d0e
         | 7 => 0x523b1cfda3b35fb2bc41cb0d
         | 8 => 0x341c50aba0b0cefc7ec894
         | 9 => 0x1fcbe11a29bca372343f
         | 10 => 0x12d26959c08bc09c33
         | 11 => 0xadee514c2a183e0
         | 12 => 0x626ffcb053f35
         | 13 => 0x36c68a166ed
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x19e77c7088964bcace1d727d7c1cfdbac629e8b
         | 1 => 0x1f13d8b7573d7f5b0ba247ea74ea2449f7500
         | 2 => 0x1f25d9c14e751d079ab0675915b6569f375
         | 3 => 0x1b824b97e4172ec6bb98823fca87f6583
         | 4 => 0x15ff00204e6cde1b34a51193e656ae6
         | 5 => 0x1031ef971831d7cba05dea70e565a
         | 6 => 0xb2531c3b546c39b3e83fa5f5cd
         | 7 => 0x74429926c80cdd4193a7e11d
         | 8 => 0x489a3bfe11f7493553351b
         | 9 => 0x2bcdb5be6ea2872446c4
         | 10 => 0x19b3b05bea29800fb6
         | 11 => 0xebd8602f6937b3f
         | 12 => 0x84b8851a6ea42
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x306bb64ee7a6d99eebcc665c3ae34255349e828
         | 1 => 0x353ecb70da40a869cad554e9447902a8573ca
         | 2 => 0x322e5df5231dae2650c3aec2a034cc4f633
         | 3 => 0x2a45556fe2b722624d3ea5820392bbd3c
         | 4 => 0x208e885fd2457cf0c280353629cad34
         | 5 => 0x17493c81b2b3e863749eefa328617
         | 6 => 0xfad351a5f62199716c7660ccde
         | 7 => 0xa0d181b6e2c9d579bb8f3f93
         | 8 => 0x6325f9178311a4dd5bc45b
         | 9 => 0x3b396743ed7a4d6e817b
         | 10 => 0x2279c00058a0723e37
         | 11 => 0x13a56cbceec754b9
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x54fff4b0b188dfe90d143c70fe2d59855a8a9e2
         | 1 => 0x570ebd049c416aa6010d9566bd431bf034f42
         | 2 => 0x4dec9b73ceaab6065734c8b62f68db66172
         | 3 => 0x3f112b4b37bf2406de8938010281d5a87
         | 4 => 0x2f0f78f36e8c459274194619e2829b2
         | 5 => 0x20d703c299d824de69d4352eede8d
         | 6 => 0x15b161d525bf80ea9b17612d52f
         | 7 => 0xdb4eabb2bf51e9c7efdad1ab
         | 8 => 0x85ada782279437e7c06757
         | 9 => 0x4f22cbe7213c212ef318
         | 10 => 0x2dbc6d4d140dddaa3d
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xa214a41b2cc81aebed889db17bcecee42
         | 3 => 0x129116cddb46fede3c150275669ff2d90
         | 4 => 0xade9c180d1ef00f03181253780bd396
         | 5 => 0x363f9b072344d274e31fcc61151bf5
         | 6 => 0xb10b64a845f42850fa02113602cf
         | 7 => 0x1a8d41ca8f141ecd9c0edd00958
         | 8 => 0x33976e356553c8b2df8370397
         | 9 => 0x5687a7aff960df0a598c3ba
         | 10 => 0x828fc9823cbf3d8e78576
         | 11 => 0xb626c1fe3af90f1dab7
         | 12 => 0xef6c2a78d2ce0dd0a
         | 13 => 0x12c713ca8c4f59ca
         | 14 => 0x16b667b9fd97cc
         | 15 => 0x1aab3ed5f489
         | 16 => 0x1e902acfa0
         | 17 => 0x2253d723
         | 18 => 0x25e8c2
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xec2a8ff5c0d8fb7278b6ad8141aae0b655ee7
         | 1 => 0x3689f24c7e4293cbb5281a204d8768bab0ca4
         | 2 => 0x19882d3621ae5a491070b769cc07bcef4bd2
         | 3 => 0x6115de5a23697050e266f126dc369ac9c7
         | 4 => 0x1086fe660de6a802d87a5ec5d309ece79
         | 5 => 0x2422b35864881f61bb2268b5a98a656
         | 6 => 0x42fff3e5a0dfd90148b30736c2039
         | 7 => 0x6daca3e5500f2cf9a1790744ea4
         | 8 => 0xa35ae656bfb6a3771ec4211a3
         | 9 => 0xe25743ecc486f1b09505f6d
         | 10 => 0x1287ce75d97ae30073cc2f
         | 11 => 0x1738cef6e31c13d31ae0
         | 12 => 0x1c165efbc66c3076f5
         | 13 => 0x21021f4cb5a6d3a3
         | 14 => 0x25e230354c02e0
         | 15 => 0x2aa14c78d267
         | 16 => 0x2f2e84231a
         | 17 => 0x337cc93f
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xaf3531f62c57ca635af767725c6937cf121f831
         | 1 => 0x37579b3d6de8cd01a6fee459ca37ebeb85a9f4
         | 2 => 0xaf555348d2e47c7181b5f94442db60e589be
         | 3 => 0x1a4da3a55b3a239bf34fb7dad688803b1ca
         | 4 => 0x34a6274a8374c0b11821426097c762c68
         | 5 => 0x5c4463a54b45074bee20cab8143b161
         | 6 => 0x91e5d0aa15eb12a87ceb3dddd3521
         | 7 => 0xd4c645454fdcb7b9102fe3e152f
         | 8 => 0x1230ab38eb07f7635cab0cc14d
         | 9 => 0x17a3f3f315e1bed6cbe06bf2
         | 10 => 0x1d7bef76ac61d96f63b5e7
         | 11 => 0x238fa30f8f82bdcc0d53
         | 12 => 0x29b9f284722199f02c
         | 13 => 0x2fdacf00d734807a
         | 14 => 0x35d785b0f2b43d
         | 15 => 0x3b9a8be6f9d8
         | 16 => 0x4113086ed3
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x45e262f36481390393418c68f13117129f2517e4
         | 1 => 0xd7fc05c183e7ce22931ed569516025bdd7cc3a
         | 2 => 0x1fcb8c19d22c150b7aa92d8882e2b694a65e5
         | 3 => 0x3ecea2eedba8c6c6ee16e82ed607673124e
         | 4 => 0x6d5cd050ff15714108edf9d04fd6e4aed
         | 5 => 0xacc6d3722eec55781c25a0d6f775a4b
         | 6 => 0xfca35db1451605728a904a707d357
         | 7 => 0x15b1eea4d5bbe99094c774023b0a
         | 8 => 0x1c581e30f3e3796c1364e22ba0
         | 9 => 0x238aff4423bf3c9cd46a3a12
         | 10 => 0x2b187249f35ebdd3d10095
         | 11 => 0x32d1c07f77ecbdc4ef6b
         | 12 => 0x3a8d9d0fd918492cfe
         | 13 => 0x4228ee1fe51a596d
         | 14 => 0x4986d3be97d2f7
         | 15 => 0x5090426b7c3d
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xdecfb26d4cbb351bb19ff17f0c354dbffd051e77
         | 1 => 0x21f4278aa556bc6118f94cae7749e3248f48ed6
         | 2 => 0x4470aa503470534eea386ce78c4fff3021eb2
         | 3 => 0x78f8da5e526d80c59bb33d280814b4bd775
         | 4 => 0xc1c1526440668e0d25548acdb9ab45f2e
         | 5 => 0x11f0e0750324dc5b9183d646932cf188
         | 6 => 0x18f4f5e8a448da6edccf021e211220
         | 7 => 0x20fa4cdfb8e9ce464498240b3e8e
         | 8 => 0x29c7559b4435818045e0bb2870
         | 9 => 0x331ef9df52c8547d12e4c094
         | 10 => 0x3cc62f900cc02beca64e3b
         | 11 => 0x46874a832e81404d7063
         | 12 => 0x50339a7d89a3eb4fbb
         | 13 => 0x59a3e64713f33524
         | 14 => 0x62b8374da765a6
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2166174f2fd89ee6ede90856eae14843acd9544a7
         | 1 => 0x465de8dfa6bb46fdb2e034eaf36ae7838ed4b7a
         | 2 => 0x801e4d3f3d0c67dabef212bf1f45acd398d4a
         | 3 => 0xd1f057f51cfeed0f3a7bc72956799597720
         | 4 => 0x13d22f1a835b5178cadf2165a18d3ee4a5
         | 5 => 0x1c0c3a04f6cd338de8c02c854cfbe893
         | 6 => 0x25a01718da9e9fb4f8913743d15032
         | 7 => 0x304d6ec523d1d89fb298cde3ce1e
         | 8 => 0x3bcb0c41763e93a4de7979dbf2
         | 9 => 0x47ceebecd645880257f20f2f
         | 10 => 0x541387c902eea665d21c10
         | 11 => 0x605acfd80f6b9bbd14c6
         | 12 => 0x6c6f74903ce4aa2192
         | 13 => 0x78251b1230a7fa89
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x44de012f91b888e61a44b1a40f9c2bba2dca68304
         | 1 => 0x82f6e8dc6486839da2f804af391ec6115cecb06
         | 2 => 0xdd61ac54edb9d7659a5e16658862033cf936d
         | 3 => 0x156bf9591b92e017c2a93350497c5a9b3d44
         | 4 => 0x1ef2c0d2642e5bb0aec1c027e005447895
         | 5 => 0x2a44457c1d45b27a2f9af74248a30ad6
         | 6 => 0x371c8110af5961e967e33ee462623b
         | 7 => 0x45263ff85c2215c368301698c520
         | 8 => 0x54064c8fdaf276818e1bce7535
         | 9 => 0x63638d5a9fe3de1f8b1cfe96
         | 10 => 0x72ec17c35d34b65f48eec1
         | 11 => 0x8257d8ebbbea5a21d994
         | 12 => 0x9169907f22619233e1
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x814f79ce0823fb601c77f73d190f1b245c48f5037
         | 1 => 0xe393f9f43ce155fae866162042422f0a415c57d
         | 2 => 0x16b18a1c0edb2d021c6c9dc19a497a26346301
         | 3 => 0x21970484707b272047c3682d9bf5a713b990
         | 4 => 0x2ed2804cea3aad4aa9be15cb568c1880bd
         | 5 => 0x3e2225259d424103b3b606a8ccab8fc0
         | 6 => 0x4f27047b258a8ef6e2975244dd2fe9
         | 7 => 0x6173993c08570c21f93421e24552
         | 8 => 0x74979e636a4893d8bb551bcadb
         | 9 => 0x88283c255a9b778ff9038e97
         | 10 => 0x9bc4e429351435c2a0ab4d
         | 11 => 0xaf19ab11dcc31c185a82
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xe3bf0e6bd6c55990fc675b96ec857908336e194e3
         | 1 => 0x178f3cc6bc3e30c8f23e84368e01e8de00b47a0a
         | 2 => 0x23decec99bccbec79620877a050f0563eabf67
         | 3 => 0x332b5e4fd44587faf38a207c1414a7df2952
         | 4 => 0x453e0e5c06d84be7a19a140590f94ccde1
         | 5 => 0x59b387b71a0070cee26ef59b0b87d6af
         | 6 => 0x700ced166c358cefdf2b741e31f7ff
         | 7 => 0x87c00a62824622b78eac5c72af67
         | 8 => 0xa043c813c661c7366bcbb8fa81
         | 9 => 0xb918624a00ccf1414604ccef
         | 10 => 0xd1cc09eb33f82360e808b7
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1baa7b5626b9de05c93e2fd644a01bd26ac6
         | 3 => 0x32bd950541012f0c40548f6dc4d392222b1
         | 4 => 0x1db76bb5e676d974e23c52679389f71c58
         | 5 => 0x945ad6550e0a9b30b0af907e5f463868
         | 6 => 0x1e44dd0f4aef86894290f0b4ef21d46
         | 7 => 0x48a6932d3c9f4d2c8c4f98c3e5d9c
         | 8 => 0x8d31f3b37fc3f6b99480825deaa
         | 9 => 0xecdbc9f814a3c9540da0d7dbe
         | 10 => 0x16571cca9856791a9d4367bf
         | 11 => 0x1f2c1083a88c45e2839a85
         | 12 => 0x28fa6929952ab562c09d
         | 13 => 0x336d778069fd98ed6b
         | 14 => 0x3e35df3b7f786167
         | 15 => 0x490dbf39f84971
         | 16 => 0x53ba5730100c
         | 17 => 0x5e0c2094e9
         | 18 => 0x67de0b19
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x2853f92d2de2a6dbf57144adede63ae44d56af93
         | 1 => 0x95055efbbd0046f188b4ee740dfe58a638477bc
         | 2 => 0x45cbd699abce549f88e445e1f02bbc0e533609
         | 3 => 0x1097c9a7126000fa3b56576b524ff30cc97ac
         | 4 => 0x2d34f0365f02252ca4e7ecff59ba695ad2d
         | 5 => 0x62dcf0bcefa072c564deddf67cdd58149
         | 6 => 0xb75779d6b9bd2a4e2816d9b4885b6c8
         | 7 => 0x12c2c51822fd43b529c89a495ee3d8
         | 8 => 0x1bf2aadfad9de9fdc67e3bd9dc5a
         | 9 => 0x26bac2cd4f5a4a5637196af2b3
         | 10 => 0x32bd2fd38b655ec59940fb7e
         | 11 => 0x3f9791b5a48d29e46adb58
         | 12 => 0x4cec8831e185928dcb54
         | 13 => 0x5a68d991ec7cd8c865
         | 14 => 0x67c599291978f2b5
         | 15 => 0x74c87363d25393
         | 16 => 0x8142f1ee5ea3
         | 17 => 0x8d114112af
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1dec16fc48d1a2a8580a7933af93d7b9f1d2fd4e64
         | 1 => 0x9749aa4b20c490cf29ca5bbb32714d69510fe6fb
         | 2 => 0x1df749f68516ab7b89d216203b4e8e51fda030f
         | 3 => 0x47f22b59ed80812939b2d10856f5320fe035c
         | 4 => 0x900a3abb7e67f8bf5f4418dfa5e478e96bb
         | 5 => 0xfc7a7092a4e459bb05e10af6c1f8a73da
         | 6 => 0x18f4d368e413660b5415e6d0f8ef57a6
         | 7 => 0x2466ce13fe495d04cebd1e8b57aa83
         | 8 => 0x31cc734d4220af56ba81fc2f2c60
         | 9 => 0x40ba665cf5adef0282be333a54
         | 10 => 0x50bcd339149c71d8e9bf2d26
         | 11 => 0x61637c53f4d5b1a6af0ee4
         | 12 => 0x7248b2ea461fe1ee9d76
         | 13 => 0x83149818e7d5ce76c3
         | 14 => 0x937df6fb168e1928
         | 15 => 0xa349b8c412710a
         | 16 => 0xb249a137cacd
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xbf064a0f2682fd247e8f68092806b86fe67153841c
         | 1 => 0x24e93660781ae9c84a3320e1e665430d41f90044c
         | 2 => 0x56f63c5c00df73788468f40e58a550151e52756
         | 3 => 0xabd222cc57155c418cf88e0b7aeed5510e28f
         | 4 => 0x12b3d9d50ec61febca24b7a1f716b6d36ea1
         | 5 => 0x1d8d6bbe9f6577445d808aa21f46d5d63d
         | 6 => 0x2b38158ec3ef78db3b8aadeee0eb8726
         | 7 => 0x3b640be0379a6593f8ef1179fcf098
         | 8 => 0x4d9a673eecd02f54b22529275200
         | 9 => 0x6152edb0b913ff06629eaedefb
         | 10 => 0x76045c0adc1506ab1930bcf5
         | 11 => 0x8b2eb7e5c0ff74aaaa425a
         | 12 => 0xa060d1252c534ffcbe91
         | 13 => 0xb53a6c4302c91607f5
         | 14 => 0xc96c583226a94c6d
         | 15 => 0xdcb75a8ed1b1c5
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2612e2e03bc0fd6231b0bfd015a75010765ac97d28b
         | 1 => 0x5cdb84e2f7620c8f414f080892e881b4f89669340
         | 2 => 0xbb3734596a2a48a80e3c24afbe075f63d6d60fe
         | 3 => 0x14afb8d5ba52c37033a7ab19795fd068d4716c
         | 4 => 0x21236e21f8b8042e806f155daa1f5f9ab598
         | 5 => 0x311a84a93e221d67537a3cbdb253f7164c
         | 6 => 0x4450e2a657e6d1bc341640e7e9038233
         | 7 => 0x5a48b08ae2fd8731af5c7f5cf890f1
         | 8 => 0x72646d130bbd1504e47b8c9a8d64
         | 9 => 0x8bfcd877a027716b7311d630d1
         | 10 => 0xa6703b834cdc9065ba3a4ef9
         | 11 => 0xc12b84036db573667e6762
         | 12 => 0xdbaeb756c863cfffd673
         | 13 => 0xf58e47705f92fbc889
         | 14 => 0x10e72866d9fc7c7e9
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x5b549431ce8ebd9d84bed8813d4485b402d815c191a
         | 1 => 0xc077da5e006363696ebec808ce9265ff7f40a2434
         | 2 => 0x15e8164143ded363b072d8711dec24001468c087
         | 3 => 0x23e7504e3fd043e0d72cc678b1bf81541e55f5
         | 4 => 0x363ed8d7260d9190e98a875488589148022b
         | 5 => 0x4cc58e6f734a2fcac8a3f0fad62a7e2049
         | 6 => 0x67005c473d846cf970d4ecd5d5db6c25
         | 7 => 0x843f44e86aa847d08dfdd3b97a43b7
         | 8 => 0xa3b9e7cdc6652503c035b73026cb
         | 9 => 0xc4a59474244e8708804b77407b
         | 10 => 0xe643d2d71f6aa709c619288a
         | 11 => 0x107ea8bcc7499574126a61b
         | 12 => 0x1290797512a20b1c14820
         | 13 => 0x149214fc4c5ca4cc234
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xbc58edae9ffa46f738abcc974ca7a7d8e11bc162a05
         | 1 => 0x1664240b9745d1d953d7aa44e9673c37aba23b6bd0
         | 2 => 0x25db78f98b6544de69351274eb50a923a6129427
         | 3 => 0x3a9f320a105a45caf153ec90e568abfa6aa97b
         | 4 => 0x54b4724bdfcb62024b2b6ffafcb3613b6f93
         | 5 => 0x73b31d7364c9d4003df1e7193ab9427ae0
         | 6 => 0x96e13cfc9929b0d16f58d267eaf0f026
         | 7 => 0xbd55ae8bd53d5030a1476b20eae699
         | 8 => 0xe616ba5c65c6e275172b2382c077
         | 9 => 0x1103053d19c9867140b799d75d4
         | 10 => 0x13ac2054f3aca059a51c9de23
         | 11 => 0x165063fa518b4e1aaed744e
         | 12 => 0x18e550edd997fa7b3424e
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x161b32745919d6b789ee82c01d88dd62cd3f20f8eef8
         | 1 => 0x26e9d91bc12a7ec45be5a59b004baf1b5da99e9399
         | 2 => 0x3e18d3340eeba09e3a4e4c2a5a831415a2c922c4
         | 3 => 0x5bed9b9b4ef209aaab393ba039a9d7b7bd2399
         | 4 => 0x80293efb2977283c9471b881879e9442729a
         | 5 => 0xaa17e1bd36661451e116f1cb2efde51fed
         | 6 => 0xd8b5dce2042c0712fa9affa480e4c903
         | 7 => 0x10ad76d19085f85485e12eede430833
         | 8 => 0x13f49211bf2705c6cab4cdb5eff41
         | 9 => 0x174e64574eac82d8bd9d33fa837
         | 10 => 0x1aaa63c89307d00e1a7009560
         | 11 => 0x1dfa2f5e7ed8dc6f1f5ae64
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x26f04a0d2bb70dc683d7a2aa946b6ff18240e254cbc6
         | 1 => 0x40760bc0c4892d30928e2432a9a580ac7e97939a9b
         | 2 => 0x622954574aaca992c70c4099e34080f14b02d613
         | 3 => 0x8c0cc348920554b98fb4c15e6fb4f555c9d4c0
         | 4 => 0xbd8ab740a0c0ad8619f5a06bba954416e06b
         | 5 => 0xf593a0d6e5a4018e95a1b1102be023d59c
         | 6 => 0x132cc61bfebd0b4bce862b71d86196b59
         | 7 => 0x173ba9d108cd1b61cf7f4bc5519af4c
         | 8 => 0x1b6e6d6202c4e10e97ed50fe5ed81
         | 9 => 0x1faf2f9c7e55df7f8612f3518c3
         | 10 => 0x23ea7162cf8029082c0dee965
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x4bef5bfc4029f228423a23697fd3d409f110b8
         | 3 => 0x8b462f5f2faef346fbd33ededcadca3e00596
         | 4 => 0x51919f306cc4e5a5a5f76872abcaca5ac4ce
         | 5 => 0x1973a65fe4db053557730af77d97e78e63a
         | 6 => 0x5316c1e21ac29008c323983fb416f0767
         | 7 => 0xc76e5cf1c754f267793c6e799a153ff
         | 8 => 0x18398c6556ebfe8c55b4a713abd2af
         | 9 => 0x28a36997efc9340162af71534f1a
         | 10 => 0x3d540bbc73cd3bab1455dba130
         | 11 => 0x5593084fb099a49f4173e35f
         | 12 => 0x707ec5df21e08f958b8fa2
         | 13 => 0x8d2ec9e88b30ee40fde8
         | 14 => 0xaac935a8399307fa07
         | 15 => 0xc88e304a8d019482
         | 16 => 0xe5dc6cffd10721
         | 17 => 0x102316fd14b82
         | 18 => 0x11d27751bb8
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x6eb113c0ceaab5f872a84af8461dca8aa4b1c84206
         | 1 => 0x1990844b61cbf42519f43ba2e425e089745afd1865
         | 2 => 0xbf952a47404587c1fd5b291411b720fe363239ee
         | 3 => 0x2d8bf569b83e98f1c4efc14c3b6d2bf2383584d
         | 4 => 0x7c17b8a94e244e5f2122945e6453d38fddf80
         | 5 => 0x10f62383673510f7bb14d49d4eba7d37453c
         | 6 => 0x1f74a0b300c4d7f4e129d30f2bd8605e99
         | 7 => 0x338036828c3cc5ebe5bf482050ec972d
         | 8 => 0x4cb8b78f6e5d096e6125f24912cefd
         | 9 => 0x6a51ed6ca151cc1e7a0bef155237
         | 10 => 0x8b4a2f0cb2a822c4a8fc041aca
         | 11 => 0xae936d09e198bfa90654322a
         | 12 => 0xd32d4f6a9abf93e2a685fe
         | 13 => 0xf8335a1fbb3d1269cf0b
         | 14 => 0x11ce2d4e3c191957073
         | 15 => 0x1409b9c897796149d
         | 16 => 0x162de1faa8d93f1
         | 17 => 0x18347ff2b162b
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x52217344ba55f59ecfc34feb101a0d3ecc09d9ae077b
         | 1 => 0x19f447988781cd956c61b33b262cc22f2c1ee009f19
         | 2 => 0x524146c254eb14afff5614fe640295595a6deb7a8
         | 3 => 0xc57dd806b02cb3119101576a248ca17c4192c7a
         | 4 => 0x18b655bf0e47e51ab0601723369bfae388471a
         | 5 => 0x2b512f0a99055366ac631750b4ba111b7b80
         | 6 => 0x4482182e4fd7b487e303a9dac19efe03f5
         | 7 => 0x63ed8cd548f543b8ca9d9131b37abfc8
         | 8 => 0x88b4d76c31f384de88ce29c3034078
         | 9 => 0xb1b141dfeb04f3df3562cddc2a78
         | 10 => 0xdda4d498f3857d88b9ae45d0c5
         | 11 => 0x10b5b6e684ac6e27fb47ebe96
         | 12 => 0x139bde7b03a2d70d35c5380
         | 13 => 0x167db022d9b789626ff88
         | 14 => 0x194e9c062b9d814147b
         | 15 => 0x1c047e602ff7107ce
         | 16 => 0x1e9768020a5a024
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x20c565c7e1303906a4c54b9f6d7193638d5827036954e
         | 1 => 0x6551731f4fb837ad81a19275ada9fd8827abe94875a
         | 2 => 0xeeb582a8c37f1a623862fe4e889e627a6ef7a91c7
         | 3 => 0x1d7a75041f785d636d2f2deb064744fdf1e3c5e0
         | 4 => 0x3356fe74c8e94d4e1f87fe2c1cce07ba029c3e
         | 5 => 0x511fe643074ff8850dce3bea1c26a9b06bdf
         | 6 => 0x76a47a939134fc973559854785ec14ec0a
         | 7 => 0xa309ba3bf2181a808b2305fe1423f620
         | 8 => 0xd509429066563e2bec3166246652a8
         | 9 => 0x10b2d1e9d4ac98dca8072838948a3
         | 10 => 0x143fc7d769e0a70fcbb73a36bba
         | 11 => 0x17e1807e38d1f082025100da1
         | 12 => 0x1b848feccf5f16586584753
         | 13 => 0x1f1872db84df965eb198e
         | 14 => 0x228f927828daca5ebd8
         | 15 => 0x25df151b031028262
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x68825a21cf94ba20ea7d18be8124c4b460a30a558e2a3
         | 1 => 0xfee40ba46b89298010818194a1f03069be6b65b740e
         | 2 => 0x201e8e1e583261358428725cf49cf58c9b280f1d56
         | 3 => 0x38c90e5fe951f7ab2acf9aec6f06fe1762f16abe
         | 4 => 0x5af7d00c7a60794c4be34dd432a8d9ab551cbb
         | 5 => 0x86cbae4a4620b0548bd1d4a390f223824e3c
         | 6 => 0xbb89c60b48b48a5eaadc21024cfeca5935
         | 7 => 0xf7d8acdd2c96ecb0a51095e3ec0ea8a4
         | 8 => 0x13a0807078da8c1d579f2263a53f676
         | 9 => 0x1804cb3b64ce35907b8dd219b0ae0
         | 10 => 0x1c8eabeac0aef7920296f43a0c4
         | 11 => 0x2124e64731cdd23694c7ed90b
         | 12 => 0x25b1849054065c61c6555b2
         | 13 => 0x2a22120d408ff9da21c77
         | 14 => 0x2e6782ffeb54c3a8b70
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xfab273b8b1527f3d2ceea45cf937b8632dd3fd24c98ac
         | 1 => 0x2105308dd8f482233fb897383e04945d0203d48e3882
         | 2 => 0x3c226b1c47bf964141b786c5594b585d006db84d5e
         | 3 => 0x628edf4bf5578d167a7fb58e06b3f3570e3f69c8
         | 4 => 0x94e8f69d2b3ca58d3fd8aa4fa4a98776fb2c8b
         | 5 => 0xd2bfdc5cfef039d7ca6759de860847fc6d4c
         | 6 => 0x11ac1bf745fd6112e492625d5b2a7296a0e
         | 7 => 0x16b0b89f19baa57b74ae433fe2fab55ba
         | 8 => 0x1c1772cef9a4e46345b4a00c2c3cb04
         | 9 => 0x21bd83aafae7917a1c0622d263236
         | 10 => 0x27823cd63c88f80b41f15045cd9
         | 11 => 0x2d486ed81cf40063e3d72a29d
         | 12 => 0x32f7055ecc43128f0bbba19
         | 13 => 0x387920917624161f2f9c2
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x205024db1a3b9c9a0292ce4366707ebd91ec96fc88ec9b
         | 1 => 0x3d76d7f8d10e62baf995ce9e58258223be66f1a0d899
         | 2 => 0x67ebadee3005ce60cd49b074c28fde125c00819523
         | 3 => 0xa0ec3492d064417f2ed1d10874797fc301a4fc0d
         | 4 => 0xe8869f5280fd9812e9dbf8a9a04774bf8c75a2
         | 5 => 0x13d9d3760099f9a78b5aa498ec6d9e7d9c94f
         | 6 => 0x19e318c61e349a90016f73c899de3e8a064
         | 7 => 0x207c3a7ac41cbc3129e514a4820862673
         | 8 => 0x277a6048ca204ca0e55bd3d51fbb2a3
         | 9 => 0x2eb3aa7c35573e6ab85c7888eb2a9
         | 10 => 0x36019589ba75e7f54822d03cd4b
         | 11 => 0x3d423b3eb28ab282f0d948a37
         | 12 => 0x4458c9b4ac570aec074b102
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x3cae8055a6c5c05664479c58aba3c5adb50230db1bb90b
         | 1 => 0x6ad1b1b7618b895de33cc223f7c5e21e5cf7f1232137
         | 2 => 0xaa760dfaa4c604672288c93871b3a400db05df461f
         | 3 => 0xfc5a705577f71b4b3e798fac3d2e7eaccac1b0d2
         | 4 => 0x15fd226c90cfd3257f0b384171fcb677498451d
         | 5 => 0x1d2ef8b5172b76ae6c08454ef605f8eb0e5fb
         | 6 => 0x252e9e235d5248e703c39b29d1ec10e4fa5
         | 7 => 0x2dc8a49c32e36623aa4184c8f405003e0
         | 8 => 0x36c84c2c0f2b18e0782a0a1293772a2
         | 9 => 0x3ffb5bf02a939c76e11343326f99c
         | 10 => 0x49346c515533345627d6a430426
         | 11 => 0x524c0323241edfc5cd2de550d
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x6ae3301205cda3e10c74dbb3e99b4b54afd193d0fc9195
         | 1 => 0xb0f3243f07d203725c863655c0c205f603dc7da85304
         | 2 => 0x10d76762d15fb9b596a968445a99afe573c30556209
         | 3 => 0x180747ed311e2f6ede1158a3fd62011ff6e4f4bd5
         | 4 => 0x208529c42bf8a84416f3791cf6d485e5b9676d7
         | 5 => 0x2a2276b97aee86601335c0a4dd0f3a28618c1
         | 6 => 0x34a3a12f27437e222a306e0ba193c1bd13d
         | 7 => 0x3fc7be77d68c4ea797b62bd102996107f
         | 8 => 0x4b4e619ecf2ee6ed6051189c3f17f9d
         | 9 => 0x56fb7967bee380f36efbdb271f16c
         | 10 => 0x62997f109e843679d91dc985152
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xd07c18b00415048b1872a12efb5012fd50828ec1
         | 3 => 0x17e64e6ee215f03a94508a02b597ac8870a9cbbb
         | 4 => 0xdff615bbae1f0c880b2d1e5299d07efd30ab06
         | 5 => 0x45e22a81c5eb4519df3646dca84ea75674f52
         | 6 => 0xe42496d3117ddce56b7e25e76e0f2cc9491
         | 7 => 0x2239977709ebd13961da695ea6ab21c82d
         | 8 => 0x42846cae54efaa5db30830a77954c41b
         | 9 => 0x6f96350a310b4315de0ee5fc8ab70a
         | 10 => 0xa86610509ecf1d9621651853c33d
         | 11 => 0xeaf9878770935d885b233dc751
         | 12 => 0x134e50b90763487e4df05ce64
         | 13 => 0x183aa2af2b1cfa91a862b17
         | 14 => 0x1d4f294d45001c800949a
         | 15 => 0x226af7225c08a58a2b3
         | 16 => 0x27725d1d85987db42
         | 17 => 0x2c4ef6594295310
         | 18 => 0x30ef4bfe50eb2
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x12fe981fe5a7444058ae94c6ad9d280c8a39417c17d67
         | 1 => 0x4630ac18f3b40dc8d043368ebc7e2dd091ae48145799
         | 2 => 0x20e05476485b3acf2ceffec98903676bea43125185c
         | 3 => 0x7d0ee3f757b6f77d243e944c87c21bca8639fabdf
         | 4 => 0x154ba6a86185f7776487ee256dbccd2a17d54b1c
         | 5 => 0x2e929b6a911727310c3240ad5bd662da030522
         | 6 => 0x565f0e90cfefe26645b5651710c966855638
         | 7 => 0x8d69b6e15cbcbc9c572ca88deea344c5bc
         | 8 => 0xd2aa7484cb736d878ba39a2f707444d0
         | 9 => 0x123f075c484dafb96357704e1147037
         | 10 => 0x17e781ff757cd093ac9728d6f19de
         | 11 => 0x1df5bcad976bdf100fd2ef3a514
         | 12 => 0x243db7a781adb8a2722302961
         | 13 => 0x2a983b6caa53eaf67b5aafa
         | 14 => 0x30e3dc41692f65a2ea690
         | 15 => 0x37051e1d0db36aa9358
         | 16 => 0x3ce61c342112c10d4
         | 17 => 0x4275f4bde2a7014
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xe17fb4d2bc3a0646835153d6c1d133da70805997118c69
         | 1 => 0x4742edc1376bfaabf1669e63bfc7a896a6ca436967377
         | 2 => 0xe1d92d14e4d093481ca8660822b09b54ac1417e4faa
         | 3 => 0x21e436a0c49f4a374e8e6b252a13f02d6a39fa3c26
         | 4 => 0x43dac7d68a204c0c437182eea7fd70f163887de2
         | 5 => 0x76f0d9d1d3a8e4c90dc3311c38a2c6dcd1a707
         | 6 => 0xbc1cb3e9ba781b18dc78dd3f9dd787bfd887
         | 7 => 0x11263032be99d8653e73aca89c63298d368
         | 8 => 0x177602a8c335341ac9d8faf9a33104cb0
         | 9 => 0x1e7eacef124b21e88360fc64a761888
         | 10 => 0x26099b689c63f63ac0e906eab23d0
         | 11 => 0x2de1eac50e0ea68eb462ede1efd
         | 12 => 0x35d7b0f9dfa8271e2b4e39fdf
         | 13 => 0x3dc185fbdcc4e3fd24892b2
         | 14 => 0x457ceaa647810cd12f2d9
         | 15 => 0x4cee06e377db468cc5a
         | 16 => 0x53ff11456e6b4ec06
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x59fa5832d3e70cfa13bd913a8adc85e8e0ed4732adfa38d
         | 1 => 0x116306a3c9979d94ec54a78cf3ba5b73d6ebb34be75789
         | 2 => 0x28f6f04d5072a1e6c224252a357ae4a395adc07c3237
         | 3 => 0x50f0e87974ec765bb664d3895c08f84e5653d493a8
         | 4 => 0x8cf82221f5e99e5e7e288c7270a7764e8f65169b
         | 5 => 0xdec115de12e56383a69ee81f62f22641f502b6
         | 6 => 0x145c6094bf02883ae83d45eaafff5af6b724c
         | 7 => 0x1bfad8c550446a24a257abae0b7a347dabd
         | 8 => 0x248f747b7b419767705b6b174d001d49d
         | 9 => 0x2dda03dc07a6460dd3ca81183f4448b
         | 10 => 0x3799d966469a7d4c797324b15de1e
         | 11 => 0x4192a71679e8defa585ef01fa85
         | 12 => 0x4b8f16ccf08caf69488c3e362
         | 13 => 0x5561cfaa8a72a3bcc20d8ab
         | 14 => 0x5ee5807fcaedcf221479d
         | 15 => 0x67fc5de8cba4587ceaa
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x11ef2fb2f5869a71057774607cbd48dd1a0453c5c8f0da2d
         | 1 => 0x2bbdc5d6e4674adbbbc1a64b1ce12e35eec5b503bb2bb0
         | 2 => 0x583137800b93313756ac12e9675655d4819e133d7a3d
         | 3 => 0x9bebcef71673841320a080019def0880578298712e
         | 4 => 0xf9c825fe614c64d570ad4027c960fdc7e7e8b718
         | 5 => 0x1722073f15320eeba7489da93f3631e4dd86eb4
         | 6 => 0x202f37c4e03984d0c33c80a02a40319f65e9f
         | 7 => 0x2a88ca5139fcf7ccfcc65bc8e35661a5824
         | 8 => 0x35e488d833c395898372dcff316fafd87
         | 9 => 0x41f3a4f3315f925079c608268cb6e64
         | 10 => 0x4e69eb0aba1b50d48c91acbb87d28
         | 11 => 0x5b020dad7874d6f7613e569963d
         | 12 => 0x677fbe4d4eb1b4bd321464e79
         | 13 => 0x73b04e1d4ddab666abc7b64
         | 14 => 0x7f6a6c0604d571d9322ba
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2b05783d8b475088d2a7ee0e969363ed03753d6598b13bde
         | 1 => 0x5aaa5ae61c90a3c34934becd3d2d04a6cbedd54416f3c0
         | 2 => 0xa51dc160388e58d81376132a2941e3984fbad309a234
         | 3 => 0x10e9f3186ed1a34d640ee33542995b506440037e09f
         | 4 => 0x198e1aa3a2823cb0868da8c853e21996399599c21
         | 5 => 0x242af4c8dd807d903ac0a081c43a674b94a8205
         | 6 => 0x308685ce87d535e084e91e33d981ed218fbac
         | 7 => 0x3e4de2b0e82a81ce85ac85602e25a81e7df
         | 8 => 0x4d22a17d65c1d6ecedf36523e4d0c2f56
         | 9 => 0x5ca540510c5b310716e22e84102bf63
         | 10 => 0x6c7bfec87ca39811938c6da340d11
         | 11 => 0x7c56b65e8a950f0fa20afbdc41b
         | 12 => 0x8bf0879fd72f88e6797b105d4
         | 13 => 0x9b101fba7a9e11c69eae2be
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x58b91d45f2650c0a558989a8c97f64ef90e07c9cffb12e97
         | 1 => 0xa8c442eff853d3bac2a6fd53e10399c88c5ced9506314d
         | 2 => 0x11d585a31f80d89cefe726c46e141ae2fb180790d15cb
         | 3 => 0x1b9dd65eb5a46d24a54024968918798554fba2aeffd
         | 4 => 0x27e7a5c933ac57573f7db7b0664db149c4a0f8496
         | 5 => 0x3681e96b154491aae26ddef9f76a0f79d31568c
         | 6 => 0x471504579deb8b1830fadaacc7ad4b4fdf7bf
         | 7 => 0x59331e1bacaad40be6e1be0624a1cbcafb2
         | 8 => 0x6c668c78f326c9bbc39348fb947b28768
         | 9 => 0x803c4ff612408216a352c2476f26a1a
         | 10 => 0x944aa392dd2c18990b66e7f6d46c6
         | 11 => 0xa8346ef89c6f5c3e0bd54f0a98d
         | 12 => 0xbbaa8d35e8045867421001db0
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xa69dede4ccbfe285e4b470b84d90fd8aa463d5b83262de82
         | 1 => 0x1254d6a203af9c80f5a199bc70660c131bafb2907c48dbe
         | 2 => 0x1d40dd4550ace809f8a9c7d54fc70696678cfec040fc6
         | 3 => 0x2b4eb3ef5a559bcb4d9b6670e9be767602ca40f4354
         | 4 => 0x3c60b5cc59b06804c149f847c9498a6690ae135f6
         | 5 => 0x502227947985ba437bfe6ca98d6a4882e4e3ab1
         | 6 => 0x6618b3449abd2c8539af3fe64511219502819
         | 7 => 0x7db71abb73621d492180731059af4f848ad
         | 8 => 0x966c80028c059a13f233884c0a3246b4d
         | 9 => 0xafaef65a56bb32a8a341b1de3481294
         | 10 => 0xc901cc5c1d93dc90cf3cb32a28e64
         | 11 => 0xe1f8985ec910659e3f279558230
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1257d0fbeff3b67de8dbb6f646961ba8abc6af55a3e5974b1
         | 1 => 0x1e5de536f86cf687935024960b50233eb7314c05b9ed1e5
         | 2 => 0x2e3e56ce82a7cfa9ea8a9b2e0e4c5fb1c96ac2dcad889
         | 3 => 0x41fa677a1f295470cd35e41129e731004bd96353ba7
         | 4 => 0x594b9b45d226610a31d6dd75fe8efac8ac5312f11
         | 5 => 0x73b201408fd3d39c49107b8223120fe44a3f657
         | 6 => 0x908a0c4801a7509ff11f262f6cc314999ba84
         | 7 => 0xaf21745346a83d42dbe6dd247e2a8cbe42d
         | 8 => 0xcec74ab9ec28671258a08f3e9ed5e3a77
         | 9 => 0xeed69942e182487de6752c8b2f137a4
         | 10 => 0x10ebc60d641a109fa39aa2a01098da
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x23c2a96eed199643bd988659de04034bbaced5f7ba0
         | 3 => 0x419fedfbafcffa4235e8f827f7c6a3ab0f2794496a
         | 4 => 0x267040835c76abfba29918180b9cf0f72dd6df2a8
         | 5 => 0xbfe2f4e7eb89464ddd444090ea5010d3c5838c5
         | 6 => 0x27250ccd8aad644d0e3fb0dc77bba6af19a538
         | 7 => 0x5dee5b2c58a0627c37dc3d5d509c2abea942
         | 8 => 0xb67f8cc7870709a1f3bf1c868fea547aa6
         | 9 => 0x1320b0735617069bec052b725bb52d276
         | 10 => 0x1cdb001221e7dd7cf4258e71cd04b39
         | 11 => 0x283f8e5d61fe46c4cf9da1bed283e
         | 12 => 0x34e3cb5428b2a847dc0e08ea828
         | 13 => 0x425a19370f34f7ed70ed5582e
         | 14 => 0x503be5720670f67e2159ee2
         | 15 => 0x5e2f003c7b11eaa178866
         | 16 => 0x6be7b4fa8309bb2a1b6
         | 17 => 0x7928e27a405ec5fe0
         | 18 => 0x85c2f774cdfde38
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x342180191a985ca45b43d0e4fbe129acab690f303da27cf
         | 1 => 0xc0b4229186e798ed0a9ef499167ecafea165f5af4b45a6
         | 2 => 0x5a480e7986f35d5762c67741553936cf2540285a81f39
         | 3 => 0x157657d524087c95f62b7a7ac29620fde40505a165f0
         | 4 => 0x3a7724e541f47ea81837ea3c7871b8e4560d7bf4e8
         | 5 => 0x7fd588c2c40eeaa986f2c55f59ced2dc27aefd86
         | 6 => 0xed03192de07c6f65985b35bd45ed2a00caa092
         | 7 => 0x183efd47075fd5a1021bebc9bff8fdf153167
         | 8 => 0x241bb7bac710b140085586810ba6e10deff
         | 9 => 0x320593e82dfe13e6e87d857afbd2dee23
         | 10 => 0x4182c520ee43566c7225a6d81ecfc5e
         | 11 => 0x5213da69da06dbb323eb9ef0cbbd5
         | 12 => 0x63400888d2bd63ff739dbbc91f2
         | 13 => 0x749bcbcea6f94689854376897
         | 14 => 0x85cba738b1bcaf08aa38bf5
         | 15 => 0x96847e4d57f89a8e1403d
         | 16 => 0xa68a9abbbc612dfd865
         | 17 => 0xb5b00f5491b7514de
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x26b1e95eaa311d68fbc33166f3f60a98f6f35fd4dad1ec87e
         | 1 => 0xc3b052707fd8b765ed72c5a8b94496578db1c8070325f1c
         | 2 => 0x26c2869e473bafdfbd382127cf7f047997cd53defc1b15
         | 3 => 0x5d0c2d4e68837171dc4d8334e82d3e480af7b611fba1
         | 4 => 0xba408c6396df75d57acb431f94dab79225e5f34cf2
         | 5 => 0x146655d2f48829a05d653857e3142797ff9a7f8f7
         | 6 => 0x20412651c04a6a785f544cb41b1cb4c9e64def3
         | 7 => 0x2f088c7077cb2e15fc6ad111cf0485bed9b37
         | 8 => 0x4052e35699e8bcef176879c7536d96591ae
         | 9 => 0x5394c9ecf0357af99fe75498f2b9fabde
         | 10 => 0x683823a9ac94831f144f0807118c143
         | 11 => 0x7dabaec2cd4a8f7ec8238496f62c5
         | 12 => 0x936c00ff600a72545e10042a671
         | 13 => 0xa907b3b94f1c8128fb72b1751
         | 14 => 0xbe20742ff3f3b7f8cf61c16
         | 15 => 0xd26a45aca5d4e3b8fa832
         | 16 => 0xe5a9d7815cec6e6f910
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xf713bb4d23187ecd326fc63498c33d057b90242917ce14318
         | 1 => 0x2fbe4cf2a1981300fb6573660a8ed1adf70404eee54e79f2
         | 2 => 0x7078b5567d1ad76689139c3b548204059955133f018818
         | 3 => 0xde2fa71619a04c6554858e51e75b604e856f2fd600cc
         | 4 => 0x182e010f161062f7cd510315de044ff6df28cd79d75
         | 5 => 0x2632a59906119e328421a9bfa851a829cf9357f6a
         | 6 => 0x37d90186b8d158d0f5b1b2544ed15aae8c2ee68
         | 7 => 0x4cb8fe8ff44f1642764a608a1646e02bc37cf
         | 8 => 0x64381cd1c16e0a1856c18d7b85703673f3b
         | 9 => 0x7da5b232a8054522b221091bf18f27980
         | 10 => 0x984fff341189f7c6c141f3112890a50
         | 11 => 0xb3918333e58e77c7f0b0a6219b514
         | 12 => 0xced811eb577d84ad98145011b1b
         | 13 => 0xe9a79527ce99b63e5a71213b6
         | 14 => 0x1039a1e2ee309193ef736c73
         | 15 => 0x11c5e7750f9ca0024957d6
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x313f31d6bf5cabd4a9835873ab5b4343b547873377ac394ddd
         | 1 => 0x7819d06e115f5b9ac28cc2b32ad9a646e33a0e1c8baf2431
         | 2 => 0xf21bc6e4405cc106818cdf29548ce01f5753eb7da7bc2f
         | 3 => 0x1abf280e9132fa654691e7004ea529991b33fd0db9154
         | 4 => 0x2ad6443b12ede0fa7e6c0c8389ab92a5be0cde9d947
         | 5 => 0x3f756b3a10c1e58db64abcbe9746c1b42ea6a01f5
         | 6 => 0x58436d03833305a39f7992ca1f7d23c4e089a8f
         | 7 => 0x749c8f5e3d6fd1f2d7d1dda941b52e22992ef
         | 8 => 0x93b46497fac793258124626fde255c5b733
         | 9 => 0xb4b231767cd378c7cce98c6a3ff4319fd
         | 10 => 0xd6c4af706f94782012de2577392caf4
         | 11 => 0xf92dcd09fefa18fe82d505fb4060e
         | 12 => 0x11b4862359ebe87f52f6eaa4c647
         | 13 => 0x13c89dc40eeb6fefd6df59129a
         | 14 => 0x15c817bd9fcfbe207ee51a9d
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x7620b95780a350ed443151e8f76294cf3b099c88f6e32dff57
         | 1 => 0xf8ea45bd3807713b21d45b53b8aaeffd1ae56810fbc57d5f
         | 2 => 0x1c539cb3ef9859995542bee3728eb4426a6389ec461aac2
         | 3 => 0x2e6a7bb016d8f1dc61b2c58932d80847f0803ad27538b
         | 4 => 0x461c9564d33ba910698a5848061a45a5244f264c802
         | 5 => 0x633359ee98c7ccf391633aa1e2df2b88c9f04639c
         | 6 => 0x850e50eaddad7357d0d213ccfe256d65448891d
         | 7 => 0xaac8d18f49fafb6c61a15b0d870b82993be9f
         | 8 => 0xd35efeb0cf87c0cdb3e3a6d3cfd00fdffb4
         | 9 => 0xfdca5b591797522e0c3481b5845b74c93
         | 10 => 0x1291491e8dcbb86dbb4d0d1454402856
         | 11 => 0x15461f5008b801b37c7bf34b659244
         | 12 => 0x17ef609b202803e39a693da962f7
         | 13 => 0x1a834367b2ddc4d131acdbc45c
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xf39878e12310ba73c6a8ffbebcdba80336f362702499aff673
         | 1 => 0x1cf48e9c897499f2dab727231865612bc448f21f4574786e3
         | 2 => 0x30f241c6a4eb65c6e673ff15e3dc91aa488eac316aec4c5
         | 3 => 0x4bc6bf544c9980c8f9c404f9e671eb4c79dda910e9869
         | 4 => 0x6d770701b9e2a6dc569cdc5a44a2f0643ffdd0e67f2
         | 5 => 0x957acbeb2e1d4a1a4d9e320668b40df9cf242c967
         | 6 => 0xc2e01712e54a7843ed95fcbe72a14add748dc2b
         | 7 => 0xf47849b65efb1f10ffa427aab81847439795a
         | 8 => 0x128ffc0f2125233da8f54b01fffa5e87c319
         | 9 => 0x15f3a9fe44f66b79cfde66d479113a946f
         | 10 => 0x19606c74386f36d15092c3e597de31c8
         | 11 => 0x1cc65397e97d34d196eecf3320f1e4
         | 12 => 0x2017d88318224cad390b059fdfe4
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1c96a65cc2fb946d4dd70d6041050e4bd678bfe2f10c4230946
         | 1 => 0x3250ebf977b64b3a66d817cf926653d5d9372850ff5dc9c0e
         | 2 => 0x5046d80706de92fc325962501f52324dfd7fff29241f862
         | 3 => 0x76d05542718ed93d4e9a9b89ae95ef71b03b947bb495a
         | 4 => 0xa599e9138349607f78f23b5193b80b65fefdff0068d
         | 5 => 0xdbb90435e8874f694a1f529c0e081013a04987db8
         | 6 => 0x117dc3a437422e171d76a730b163931ce05532e0
         | 7 => 0x1587eba15ce204ed9af69d11aeffe8c10555a6
         | 8 => 0x19c124e7bd81fd358be595ef5c8843fa68b8
         | 9 => 0x1e11c5a3e7381bf4574cf1385b182f159e
         | 10 => 0x226470af059dbbde96f6926f8ad3f11a
         | 11 => 0x26a69a0b22ad94d7424315614ae662
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x325a2b0c48bcab953bbdf83dfca0735ae369509bee514434252
         | 1 => 0x5357478848b6ba85daa5127ab9c1f7b322fc7b790ebf7399d
         | 2 => 0x7ee2652e9e557b984eca6969e717bf703ca4e3b91e9b23e
         | 3 => 0xb4fc639b4e4e775070baefbe6a58029e21b6112c01f9e
         | 4 => 0xf4e138eac6a78998ff7e4dbde38845fd6b31e799c76
         | 5 => 0x13d2f70800d20ded17e4b7ef6974b89698173f9558
         | 6 => 0x18c245dd29ee5b4629375891bae809b8764850fd
         | 7 => 0x1dfd58daccafa9b14ef844f207f144f08af041
         | 8 => 0x2365cefc6ae5e1f8912bc9c23df97a4bb09b
         | 9 => 0x28df5f1e509a8a422870f2faaa27bd49e9
         | 10 => 0x2e50ddcdf065e2b71c4f17b5967ffb8c
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x6233da0c1d27efa19dc5b09ecfa6abb770b51d93b5a0c
         | 3 => 0xb4753c9bee8211ebac142935f1d7e4a39542f2d5a211
         | 4 => 0x696b53e95eee9ee7a0c6d39cba813737cd72671c95d
         | 5 => 0x20bff10bb3e2f4af26677acd0c9139b82f71d559ab
         | 6 => 0x6a60292863be9ad7fe3b77a85177da9a20afbe94
         | 7 => 0xfdfad3e840cf90db42dfb78d1686acf211aa77
         | 8 => 0x1eb2f69abce1344d0c70759b0cd4a525170e0
         | 9 => 0x334569ccde2f186c71be9221d38c607b1fc
         | 10 => 0x4d1166e0261ed98eeb1b5f6fec9893e3d
         | 11 => 0x6b27791ec94594aa7874eab6cc86222
         | 12 => 0x8c6936b4990b11e195a0a21b391bf
         | 13 => 0xafb38a53c8e080480f0d0cc12a8
         | 14 => 0xd3f89ae9fd4c3920268963ec0
         | 15 => 0xf84d18c1a24da164559b7c8
         | 16 => 0x11bed1200dc4ed1cff8fef
         | 17 => 0x13e3ba58d1dd48ee207f
         | 18 => 0x15ebfeedf66af056f5
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x8ec587492e7baaa2285ef4314796dff915d3f5faecbd31372
         | 1 => 0x211b5aef32ab3a7268f8c1e3f3485dda0cb1e850948b67915
         | 2 => 0xf7d8043e2f296176d45565dda264e73bcb6340f5ac1c848
         | 3 => 0x3aaa59d9490f83222487f3a8aaecfd4c90638eded81760
         | 4 => 0x9f195d2805e5923a76169188528b52459d783813872d
         | 5 => 0x15a606f386e27450b863e758694f9767bd0204c7599
         | 6 => 0x27f8d773836e7131ec835ca538425fc271cbd4049
         | 7 => 0x412c5b84fd17755a3131de14109ac5f46467258
         | 8 => 0x60b75ded48ef5a69b01698f393912ebf415ca
         | 9 => 0x858ddfc1dbf08b11db51621697bd770d96e
         | 10 => 0xae666681eb0e200883fbc50dcafa6e3b3
         | 11 => 0xd9ece7d0b1119563bca316669ddbc3b
         | 12 => 0x106e26ae271253d97b00f0868d1417
         | 13 => 0x1342d9382d0038c6aad63478b3b4
         | 14 => 0x160e100816b37521621d95cb8a
         | 15 => 0x18c3b827a8c999c4b0ba2b77
         | 16 => 0x1b5a4fe54467c81a30d4d7
         | 17 => 0x1dca9ca7b745c5b25f37
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x6a60e418a99d62ce060681789044ef2e061659ac3d936faddbb
         | 1 => 0x2192261ae970e1bf86d1d578dcc07b919ee4546b6d3e156868
         | 2 => 0x69f758bf376ec9f346edaee1651226cda69436d030ff8008
         | 3 => 0xfd42306614151da055d6361e8f0c233a17db44438d4116
         | 4 => 0x1f8d01fab52a7b18440c7174fa04c12ee82b5a5d0fdfe
         | 5 => 0x3712e56ea2ae7d11836d0059df5634da3f2d2a13086
         | 6 => 0x56c250a69f1155c3ea23f4ef3bb9137281214459e
         | 7 => 0x7e14dabb85d8a7499f1466b672206c9b93162c2
         | 8 => 0xabe428b463d32a008e0a7f647448f7f7abd63
         | 9 => 0xdeb5cc748f164d06e2fbb0cafc53edfb568
         | 10 => 0x114f82e5b448a3bd40e240af975048e9a1
         | 11 => 0x14d2aef4baa444ce77a398e8e8c31cb8
         | 12 => 0x185f58c8fad1d128223aba082a0eea
         | 13 => 0x1be31532423aba5f6f160aeb8896
         | 14 => 0x1f4eb49f4c3cd994b90898ac2c
         | 15 => 0x229618cb69566a5db474c538
         | 16 => 0x25afe682004a69985d4301
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x2a6712e856dadc0a97d3bbab868894cde5536fb27f976a79a8e1
         | 1 => 0x82a68e77c98c4a60c7cce6c66244a41bfb4bfb6c78f65f3eb2
         | 2 => 0x1327a2b2e2823b196791ec63866aeb2555c00512e5a13feb1
         | 3 => 0x25ae7fdde0410956b7bfb96c2b4ddd72409a49f2ec84058
         | 4 => 0x415aed99bdd1f27d9faa09f42cb8386cb475920a00879
         | 5 => 0x66de5a264cc17adf079272b40f1be549b49b867b1a3
         | 6 => 0x95e402c25f6bf87806bc3dfb05c03c1131f2d6507
         | 7 => 0xcd45399f5bf12a48d226de16522d4b720f9d814
         | 8 => 0x10b5b566268abfed050bbbbee610bcffab523a
         | 9 => 0x14e4b4c0554b18640151d1d12a14af428e9c
         | 10 => 0x1943cd71cd56356b1111b62759f0a55826
         | 11 => 0x1db7c8b21529af54bdf79e5ef79a1927
         | 12 => 0x2228d401e274feea227f8849cb2675
         | 13 => 0x2682e345beb06658ff19589b88cc
         | 14 => 0x2ab5a4de452c6e455440dbf41b
         | 15 => 0x2eb43a1e41b2a29c77eaeb89
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x86e7b8ee350303eca06767bfdb144d50817ceb7bedeaba62f101
         | 1 => 0x147be44294c352e73c72ec68e8b442e16e3b45fdf8e1243b5ca
         | 2 => 0x291f78239d2d3cd451be021c40558352ec2c38585d56ce200
         | 3 => 0x48668d38f3f5d0f915588354af8f3fa8d64db6006086c49
         | 4 => 0x738724a51bc3a6bb95ed7a6f35c3491ba6d300819f1f2
         | 5 => 0xaa8e70b4b94134313186d9251f1ca844768171381a1
         | 6 => 0xec77c527fdf644e27054c6ac4a69334b6e9f5e482
         | 7 => 0x1377e2d8026bbe5af5bfee7b4dc8a9c0e4b5f3d7
         | 8 => 0x189782ad172020085fd60c1e17839e88253388
         | 9 => 0x1e022e38885cdd365c70653bfff0fee08680
         | 10 => 0x239554b8005b3ed85b0d48e54f26981ff9
         | 11 => 0x2931db5d9070d79b0bfb92942d30b196
         | 12 => 0x2ebcf711910aa371a80a8819523e40
         | 13 => 0x34205f31fca8825a257169cf0e11
         | 14 => 0x394a1e01638deb22d150a5280d
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x142cf8dcfcd15d98e683cf1c9456dd55af8d1081c631bd1e613b5
         | 1 => 0x2a595795d124403c3484362a696c4edfa37642f80b403e3448f
         | 2 => 0x4ccde252104466b2c066c7e13d97c6de698d5b91882719a4c
         | 3 => 0x7d60fcd1e963659283b9536f47173eea982228ece638eb7
         | 4 => 0xbcb9559b845d42d65b78f29ac2e6664867ecfb1e21812
         | 5 => 0x10a2830eef9fe111469cc87bababc8602e79fdac7b09
         | 6 => 0x163e9de12e3188b3367ff7589a4314705a51ad19dc
         | 7 => 0x1c78db81a19f3e80047861d804673a80cde87873
         | 8 => 0x2325953363d4b0793e444d6681e9cc5e79b299
         | 9 => 0x2a19370ce44befc2da23054a2080bc91ee40
         | 10 => 0x312b413b7a94f8784c240841f61c8abc0b
         | 11 => 0x3837e77e87592c36783aeeca3f0682f5
         | 12 => 0x3f20b6b82fb7347ec5a14a5c7fb2cc
         | 13 => 0x45cc9c27609beea3648a20444515
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x298265ff120fbb3e9f224c998841a376f4ceb5dc01a43c8ede86f
         | 1 => 0x4ea4ea52909f4c80e0abdb95ee2f7691f6dce6cda2c22cf8bd7
         | 2 => 0x846fff089e43e34e3078cbc72996b102661e293c6173f4ffd
         | 3 => 0xcc4cfa79d3b6c96bea7cb6de73c7ad34986dc6608a895dd
         | 4 => 0x126258d851fb60fdaf5b74c4ea8db5060ece23a16e979b
         | 5 => 0x1906dc0a3897c4144e98edd161f4a2c714aa66291fe5
         | 6 => 0x2088895b81af58672e731f86aac56047cb4289f768
         | 7 => 0x28b4289a67b5d97f7c2e3e63e4692e6c5bd6304a
         | 8 => 0x3153ae75ff2b01f46fcd74bc2212da4a589f18
         | 9 => 0x3a32e98ac7e5aaf1c60af1753da098a3f77c
         | 10 => 0x432259ad27ca06420855f46ee00bb7465e
         | 11 => 0x4bf89b4e52381dffb8cfe2b0cb3cd8d9
         | 12 => 0x5492dacbaa5abe439c8a91ec3e6964
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x4dc6d52bc0d128771de879cf6514a0f99f3b84161436ac1cf0379
         | 1 => 0x88614a36098b27423048a02c6bd456bbea34ddb55a041c8a015
         | 2 => 0xd8cc64a83f2a0216c228eecefee5dbe529e47a253257d0fc3
         | 3 => 0x13fc75b3cfe8f2186a09abb82ec11198a58a0e4dc2322fb1
         | 4 => 0x1bc49b071793da03575f37efff1447b8bc0ab972f02ab9
         | 5 => 0x24bbf268c5c11f996bc13fab354c67dd23ee13255d02
         | 6 => 0x2ea8d5a9616ef1f6a4cb0750aca12e90128b87740f
         | 7 => 0x3949e75ea718ef1a0516e0d24aebc183207281f7
         | 8 => 0x445cfdaef5ca5f00a6ff70d8241652d0e8f853
         | 9 => 0x4fa3cc59981a2ffb1542bbbbd618f8ca1d3b
         | 10 => 0x5ae693837cc8287f3f339238b559640cff
         | 11 => 0x65f556ba38cc3685cd34f065ede0f1c8
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x88b54ca3ae334f91db2768964d98ac674e7cfeb8f51013ff7f76b
         | 1 => 0xe175d9bc7e7e839d9b686e7c8a4e3cc5c316e01302db0082422
         | 2 => 0x15610a8c7440af28bee114d4404cb0dba2d03b4d607cf1dbc3
         | 3 => 0x1e653362795591234e7cfabddb37d4437bcc74f2ba8bb130
         | 4 => 0x290036aaaadc946ec42755ea24235399c9d1a7d8918697
         | 5 => 0x34f4effa091a3d0b077f78e7422ac42eea0e583cc9d6
         | 6 => 0x41f702f43999a8d00259724913dbd593f6337db743
         | 7 => 0x4fb472a82fd8cf38f65fde0596ab2bb0d4df9551
         | 8 => 0x5ddcd86e77ae1c23113c4acd94e4b65f3cc131
         | 9 => 0x6c2607327b80269b25703d04507c0e1e00a4
         | 10 => 0x7a4e8e61ec1f4dde1919d4e57ba4b991a3
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x104c702dcc095ebfb0cc947379700d6174b3309cf670f946
         | 3 => 0x1e210422d6d237fe7c2d672bb607cd7785b4005417ea745
         | 4 => 0x115aad472fedfb0664bb3d2b690e3c08d2df149aababf4
         | 5 => 0x553a4066c41815cec1bb540dea8fa09c44804c8fad1b
         | 6 => 0x11212f5e07a802b743f88d8bdf76775b6e2fe99c245
         | 7 => 0x288c889a26026b3112945785793895de3ffc3ba70
         | 8 => 0x4dd7d74f779077c1006de394df6b9559b638647
         | 9 => 0x812cf3d706951ba809179536b1013247ee3ab
         | 10 => 0xc1133a03f7176262c2570d2b2a8b011e481
         | 11 => 0x10b1967b91d8d515dadb5f634e9753fe27
         | 12 => 0x15c693bf0f1bd4aa0445ee1d9bfc2dc5
         | 13 => 0x1b22e771b2770ff8fd1db04c7761b8
         | 14 => 0x209d3df5126e8c0041aa5884c435
         | 15 => 0x26120e5c24857ceba0b5ba079e
         | 16 => 0x2b642c0640609255930b34e6
         | 17 => 0x307c96e44baac499495876
         | 18 => 0x3549e77f9204f0dba031
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1af7e0377ff5bb2f980ace89af82f6116f8ab0ed8535a547cc91
         | 1 => 0x5bbeee08e588cb02f17c7e82bd15c9bf119113c2f363253b2a3
         | 2 => 0x29552c651a34e2c0c2f25fcb6704180d02a6668c447bac0e85
         | 3 => 0x99e71bb79bdde1886d9cdea8499c14c6fa9b5b314c6fd0d5
         | 4 => 0x19c85f63efac5a1eea5c15a0d6e42b5e8561c3b2d7c4aa5
         | 5 => 0x379de96eb7ed5eadc55fa0aedaebe49c83c44ead08c7e
         | 6 => 0x65e63cc77bda94da72de2d5a9a77d8a1a866d855821
         | 7 => 0xa508b31f30c26c140f1f8e25086d3434546c23ed3
         | 8 => 0xf3771f0d0b6845450e37f126210add0d9be2174
         | 9 => 0x14e6daccd073229fbb487bf565ba3b56eb4934
         | 10 => 0x1b2a24eeeb8f031aa88f116ca4c9d5a7792e
         | 11 => 0x21cc1b144256d3a7ef5d09c7fcdca24563
         | 12 => 0x289ba2f54dc1e824dcd33c6c075e30eb
         | 13 => 0x2f6e0eff84f635bc21511d72e7141e
         | 14 => 0x361fe2d18260789b01ca8215aab5
         | 15 => 0x3c94aeccf104503d337ec78443
         | 16 => 0x42b67335de079b204e4428db
         | 17 => 0x4874d1140ebf8a4f2f72bc
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x127de17b4665622e105e0ac12be357342080f3f9212520fcc4407f
         | 1 => 0x59ed3f834745ba89c73d686e07edeac26e643954ccbd4425bb22
         | 2 => 0x11694a901c6fc58449034348ed6fb785b3b0a647376099ea694
         | 3 => 0x291775bf3c9895422b0cd5fbd04ccbb9af059da62cb5da576
         | 4 => 0x5120343f3b5f82d23eb4654c3b430272ac3a6956b1c2d66
         | 5 => 0x8c8219192955388722747ba1110588d0bb2be5f283527
         | 6 => 0xdbdfab6d951abc19924fc72339ae01574014997b53e
         | 7 => 0x13da91ec2f693b9cb0fd1f634b8317f7fbf443ae6f
         | 8 => 0x1aed04b81100ae713da55ee63a55b08453227994
         | 9 => 0x22b8aa0120ef7a8535a8f5f6c89b22757776ee
         | 10 => 0x2afe7ecb9f031ddd805636d8d6edcecd8863
         | 11 => 0x3383326e6692c5a46abb3617cb53285e17
         | 12 => 0x3c1263257ac34b76c09e416d077c6ebe
         | 13 => 0x447fe6795428db02a72dd1c9188cb6
         | 14 => 0x4ca7de2d0d7047cba09dd1971099
         | 15 => 0x546e25622a2eaca7c7a5cac4fd
         | 16 => 0x5bbd70a9f4022954b1e0e630
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x719b761babdb6d58cc2e1ec26118fca5da766b896becb768afebdc
         | 1 => 0x157897da84d2b0379beedeb0f4f7b28c22be751f94bed995b72ef
         | 2 => 0x31c04c207739af3e5154e2dd35b40b25897676d9454e82e0189
         | 3 => 0x60f4d9b8cb4db5281949ac94ea595c8eee3b8d704e4e0dd5e
         | 4 => 0xa6e023bd9484bb50e9e3ae1ff55ca1785d8c0cfdffcb43c
         | 5 => 0x104f1604142302a61a78e2a49efee52ab2c8a0c603b370
         | 6 => 0x17a07e7c586506e21fedf6e3184651af30ae1282f6f3
         | 7 => 0x20305d5801e2bb4d06db2b0c3fa82984647ca02d60
         | 8 => 0x29ba50a599e6e44c67c7b37199eba03fc60a218d
         | 9 => 0x33f34e2e50ed0de42d1cd3a4ceb347f6a9aaeb
         | 10 => 0x3e920898a55430f584e907efc2ed9b85979d
         | 11 => 0x4953ece57219b2b7ba903ffb67bf9d0da9
         | 12 => 0x53ff8735311ba696e4e34978a56136ae
         | 13 => 0x5e65305bfaafa23cb0d907d3fd1083
         | 14 => 0x685eb8c4ddf2e6c7330b17bb0e37
         | 15 => 0x71ce8dc53079632a495af8f764
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1636b6a09911805add15326880b2ac03ff5379435ecb04f4792fa62
         | 1 => 0x354adea9573c954eacc5235e7394afd48b8ce6cfac6ddc784ad43
         | 2 => 0x69fb625221fa1f19c4024c2b80bdd135e21d2fe6e1a7747a7f4
         | 3 => 0xb92748ed490b6f74bdfcb34352ec774e1fb793c5c1a737e25
         | 4 => 0x125808424c8d041f44c430b286824eed8107da1976ad19a8
         | 5 => 0x1aecbed4ce27bbd8a734e2d17cb5e519d5cdef1cb7b299
         | 6 => 0x2522cc1758296950d6ff0785f81dfabad3621f56da77
         | 7 => 0x30afdde1202ec89c7ca5cb093cad4ef401e9b34342
         | 8 => 0x3d3bbb07b01b8ed505fd99a8797e94a60721eacb
         | 9 => 0x4a6be2779f4c41f048f1d2208562ce5826d5d0
         | 10 => 0x57eb33a8809de338f62ba1d1d1bcf4a78690
         | 11 => 0x656e298383af5a427b271aa6d6b2989f70
         | 12 => 0x72b49ec12a4526872231c7b15b267ccf
         | 13 => 0x7f8a01ad178d08498168740cf0fbdb
         | 14 => 0x8bc4a4ab216bec4e3e6ef447b891
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x34a13e6ba06c6fb2aeab2175a7a59fb75604915ede8b876bac94b80
         | 1 => 0x6d6595e51299afeaf276aa4c84ddb15fb518b1ccf0dffcf2fe3b1
         | 2 => 0xc4d60600468f65b1009a3989c90db4c151cad0fdb5e3c775620
         | 3 => 0x13f297c7b2bc5db003daae43b83bceef7c86b17b32974ad16d
         | 4 => 0x1dd94473ed23fbb33fd765cc97512bcf3294d367b9ddeb6f
         | 5 => 0x29df911238cb41d707f789ba70374b3100e6a57b419725
         | 6 => 0x37b9c4138d2183b6c799a90ebcd95a431e5cf44cfe02
         | 7 => 0x470324d6f87d0b71a668792350a941198fe044a074
         | 8 => 0x574d8ffdb59851a24374066749ec6bf62ae11f5b
         | 9 => 0x682ce5ae6724580375d6ed82a591989cc0c3b1
         | 10 => 0x793e1d54970344c44e2ea0c3de5182659a12
         | 11 => 0x8a2ae132833da0f808428cde77c70a8432
         | 12 => 0x9aaac7a9e8caeb5258ceb2163935822e
         | 13 => 0xaa831594b6d8898d38723a7e2240b6
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x6b8835eb9796b278c438b5011803a5666b6d9b8db52ae4c23b04bc2
         | 1 => 0xca10fef6908440e4a140812aa6bd3ff9dd78a543b97deb0bbb3d1
         | 2 => 0x151eb1467e5d007d1b1fd5562f4f745f04ad884c6d18a563ee7f
         | 3 => 0x2061d1658d1937ae36bfa2152c061c83ff3ff40d1d6e2127f2
         | 4 => 0x2e5ed4f646daa639d2242ae7305b5102074ae13a2da0abd6
         | 5 => 0x3ed0c3caac00ee4c88c12de5175d35628a77562b140340
         | 6 => 0x514a1189b2d8e1a1994c631a3f68308d5e3c2997a685
         | 7 => 0x6548332b695cd3af8e9238c96a05404d2705e842d0
         | 8 => 0x7a43f69639a1e4787e55d8f747473a6949eac21a
         | 9 => 0x8fbcc54a6fc4e87b66b82da5c5c4fd0ef920ea
         | 10 => 0xa53f35b6b89683fae88fbde7a767a55a90f6
         | 11 => 0xba68148549292f7659989179f4a9f57fd2
         | 12 => 0xcee5168706a62ccf3325b10bd412d55d
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xc8674efe799a535a02457c4a537cf3523ba1da08399303bc33da910
         | 1 => 0x15ce13e6d82bed91ceb6ee529f90a3874bbbbbefe958abd9bcddfa
         | 2 => 0x2271e720ad12ea5524a8f5e8e66b5a2de77ac042889a4d9b5c9b
         | 3 => 0x3285c4880e710da8b48d741f6caf6b416805fd0f05da975a55
         | 4 => 0x45d70612f5fe192933aa63659849f848c6d5a318d84f5558
         | 5 => 0x5bf71330c30babe48230d4af09630c8660edab1f666d5c
         | 6 => 0x74512bb231c4538b3835f5a7e1505c1919a48e98752b
         | 7 => 0x8e404bde709be5307e6905296c0ac830801a094cb6
         | 8 => 0xa920267e573a78781023b30470eeb091e4019cb1
         | 9 => 0xc458394cf4c7d55d71df30ebe76bad94a005d4
         | 10 => 0xdf61de85e9840f3cab7bbd06eec478c79984
         | 11 => 0xf9cac1e416874922e019b8089ab12cc193
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x15eafa12ceede507a4129423e194bdafb7924c2e4b7d633fb941eef9
         | 1 => 0x23e9aa6d790776b196d3b398d7101bdbd36f3d29498e27a13cacc4
         | 2 => 0x362be582b3524c54336fe39044703f1d01122049a28782801ee0
         | 3 => 0x4c9dc7009bc9475182fcde7f5687ca496bb54c72c6db40585f
         | 4 => 0x66dbe92d6373cf955ebf1761183339ff81ea1c2fd9d320a5
         | 5 => 0x8445f82d9ac0ef1e4ba544ecfe58a07eb2553566596a0c
         | 6 => 0xa419258932850e407fb3b8a8a28420f4fbf4b7c5f458
         | 7 => 0xc5881c10a1e870e68812bd576b60cd532e7d0d00e2
         | 8 => 0xe7cc81bca2ec981e25c1e6ac80f2e4695be63f82
         | 9 => 0x10a31d285ec280fdbe0eae2d548255d3417027a
         | 10 => 0x12c1ae7de665afaaa53e3d7d253f0a4bde5ef
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x2e207a1e8a498470aa13880855deb377817a7af24c2731fadb
         | 3 => 0x4d54f448c126ab57160dad9aac47344810f169a4f2d809a4d
         | 4 => 0x2a9f6de730626fa52371f2fb90be6b6faab10a906e7629c1
         | 5 => 0xcbcacca2cc0f6859c9d9bf37e1986b9a6f79a4af668704
         | 6 => 0x2808bdfba89707a3a058c20816076ef45bcc84ef87afb
         | 7 => 0x5cee970c79b89517e800e30a00b4c8e3172f096c26b
         | 8 => 0xaf6b57927fae22ca2890b1e81e82c18d95e39022b
         | 9 => 0x11ed2b89d4a432f23d19e958d0fba7b6602807df
         | 10 => 0x1a71821c092b6c41483d3fa7c65655c0bbbf6a
         | 11 => 0x24260da22ef3d93df86aac66c5f750f61722
         | 12 => 0x2ea47fc29611e6a7c305aa6d504e41ffbd
         | 13 => 0x398b1c5306469ccb41d41c02a62bffe4
         | 14 => 0x4483e4cf569b8c6a37c84ea4488c55
         | 15 => 0x4f4786dc3a59df30e604f9b6506b
         | 16 => 0x599dadcaecaec43db5c2e0fadd
         | 17 => 0x635be77ed766db427291fc4f
         | 18 => 0x6c63e31aa9c201e20c696e
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x4b9c5519fd5d5a1ab8a6062e1dd22d99ccf172ea8d1874ebe0bd6b
         | 1 => 0xf121fc1336864ee8d5e5e5dc7d2a17a19bbace891b9c14a689927
         | 2 => 0x664c20f3daf0cf21f65957fd504e13be70165f37eccdcf296d48
         | 3 => 0x171b7df2b4fe5820628b4cfd98800c208512e7b10c6710311de
         | 4 => 0x3ca6107ef158392f93bc0f8798da35293daa2f961dfdbe702
         | 5 => 0x808a04c903fc805d703c56bbb90fff9a0fabb0189461e1f
         | 6 => 0xe7d83653039e851d8490eb4d90fd381d5f42618708df7
         | 7 => 0x17238156697438a4baf83898fdcb459f6c449416e6a7
         | 8 => 0x21b2d7035b5c20b4f8ecab6825a19ec1df9afc2938
         | 9 => 0x2dbed3e31e55b268224c59f4c3440b537913cda9
         | 10 => 0x3ace7e574c742fb04eb52ac1591d4416eab8af
         | 11 => 0x486cf1c4039654785a9af53ccc1463788c74
         | 12 => 0x56325e0fb21c0b76cf644efd7265870fd0
         | 13 => 0x63c7ce7f0baaeae001ecbdb8de5f0101
         | 14 => 0x70e7b930d9dc3b133b05e07535fc2e
         | 15 => 0x7d5cd0070bb14fce00be26feeab3
         | 16 => 0x890006c9a5c2fdd913d723f821
         | 17 => 0x93b65e4131bf4377d23ec6f5
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x3046c2d875abab34f6b09bdc07e012991f145a25c267f07b33f5c4cc
         | 1 => 0xdebbe473b9a0bd092558c333e95ea9dd881807fccc7d0fe4f8bfb2
         | 2 => 0x29dc82fa5f398ea9b050a55c218fe87013151482f59743df8a951
         | 3 => 0x60bb6387b2b38c56ac3b33f7108b0e12b45836ff087097a5a4e
         | 4 => 0xbbba2a75f62166c6b2d4f5963ff71248a6190aa4caecc7c18
         | 5 => 0x1404fa2a331b5eec8dd9cfb4c8de82fd1287f21936784942
         | 6 => 0x1ee80861dc8a17192b8275bb0e6ea1639a1fe8a866379c
         | 7 => 0x2c1999d1c846cc40935e3aac4a10ccbb7b5b75a7825e
         | 8 => 0x3b1f9ee8e8ce153552d2abcba134c32a0632163827
         | 9 => 0x4b6d1940cff1e263b2bf59da37d4b2cc0a6d7665
         | 10 => 0x5c76531af98944dd8db66111541bd5975be24c
         | 11 => 0x6dbcd762fb86c3b5f9964fe95e8a60ac014d
         | 12 => 0x7ed50d2ac48e8ee06d3610b9207b1831df
         | 13 => 0x8f67ad137bed45a911a8870008d75339
         | 14 => 0x9f30d754f13b31f81e0f3531476cc7
         | 15 => 0xadfe0067cca59b92a6325a679755
         | 16 => 0xbbab72839324087b80bc504cf9
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x11c81c8a900b5469c9ff02dcbe85063b4cfc4ddea0e91a9e33898ef85
         | 1 => 0x33f87a39cdaf1357d98968615c21328300a2e2827e2aa317dd57306
         | 2 => 0x75bbda7db8dee32192bbc52bb52c7617c3fed7fe462af3ace3fcb
         | 3 => 0xe1692eccc86e1eda60b2b20e68c4213224336cdd3d4a95e92b5
         | 4 => 0x17e20fa58bdcb1b50bdac1a39c6a0519abbc7b2427d1e69866
         | 5 => 0x24d7cdb0c3e183c06c749821aa3acaca78d032d9e68e8c3a
         | 6 => 0x34b7347430780981b42d6347e9114e12bd25bfeeea7c24
         | 7 => 0x46fecb6f68a7ee9bd96d49dea23e523fecdaaf00d4de
         | 8 => 0x5b0c142f1dac27a75f9ca11dd2ea9f4d4f4cf0548f
         | 9 => 0x7035d2ad48aed0248f5b81b572774faa7396fafd
         | 10 => 0x85dd59c80ca2666e37840b130f222c3412958b
         | 11 => 0x9b77d7e0570a258f8108746305acf2ffbbc5
         | 12 => 0xb091ef41fc1ea8dac44c48a27c01c75e08
         | 13 => 0xc4cfc7770f2bcfe467af85ff9a00e3fc
         | 14 => 0xd7eb363c7095caec44f0b9dcb77fbd
         | 15 => 0xe9b10f5666afa11b9b47a58da371
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x365c3d9e70ddd7cf3a0d9f2faa9512e05d1fecb423ae6e0a19666fa06
         | 1 => 0x7f17fe0b18de08551f4f954e0e6b0e857967704d18f5a751cd4d2cf
         | 2 => 0xf7f9190233688c0f66e0b9c8b2575ce889114382a383641760201
         | 3 => 0x1aa6a89079d3c02d7f221e48bd959153508e220ce5691c0ec99c
         | 4 => 0x29a9cbdd849221d74226fd921c54981f7cffbd49621e37898e
         | 5 => 0x3c62824fc0f5ebefd36186b3ace8abd36d7dcc6a6a17a192
         | 6 => 0x52515e5f3cc8f8db46151dc3fe876459b857e065255f1c
         | 7 => 0x6ac02e7497f383a887c06a4166cd74c13a9ee9afa2b7
         | 8 => 0x84e39cb476805183c10f726956eba085056346e9bc
         | 9 => 0x9ff41815caaf22f52b9c7fef1cc3c5bd55a69ecc
         | 10 => 0xbb3cf6b30f3dd5fb1b149f63bf39298d7ddd02
         | 11 => 0xd623c64856738b91dbfe3566500483572293
         | 12 => 0xf02a581567fc008a4e89bd3e9cd1313286
         | 13 => 0x108edaf213c5bbeb2ef3206a33c85a922
         | 14 => 0x12023567ef4ce1c4c54209a173fed9c
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x7ec41e3aff39bf92c9210f3ae6dd3158fb8292ae5c9cedd68556af888
         | 1 => 0x101f07ea4b2f6108226807ed8bdd514829085e3dba51378f16d43e30
         | 2 => 0x1c85393df0900410f402e94dace929964e9fb523e93721da040c21
         | 3 => 0x2d940351cde5da414adc9ee7f01cabce477c6c354b0747aaa538
         | 4 => 0x4351e23bc6bf65c3df2f348b37a4bb7e978e102babf69677c6
         | 5 => 0x5d519a19f1e794742f01b373d365802cf17fee7d5c201f5e
         | 6 => 0x7ad10e395a297dea39f2be4d94b04219cfe5327cc8a3db
         | 7 => 0x9ae1d0a0e4eba5f353b44221947c9b5f132e46f0190a
         | 8 => 0xbc8bd9fae57168a4868dd6cf2e3cffee74f17edd71
         | 9 => 0xdee540878309d5096cb4d5d1b743948e37865055
         | 10 => 0x1011f8f5ba7dfdadf0586794fd3bb4f6930aa6d
         | 11 => 0x1228d661e5c351e7c4fa02d9c68dbe8e55618
         | 12 => 0x142a320f008359ac9d6b5d30b18791c94cd
         | 13 => 0x160f4af028283af427716c10b16d81423
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xffd6bc3d4e2d6f1fa1f4097441b1a6ff91421fbff5637cb94a06a4ab4
         | 1 => 0x1d7efc79bb57786bf2edd94aef48be4d1c6236b98c0341f2ebc04030
         | 2 => 0x3092d01e08c6acbe1c3ce3bc47ad001a0dbaeecfbdd65f9bf3c2ab
         | 3 => 0x4979465a633ebc4585d6a4845760ca8c6692f0d5b9e01d8701f7
         | 4 => 0x67ed4c62065a05ae55e41b704b0d7abc12ffac9831fe72075f
         | 5 => 0x8b30d6ca20ac0be8b5b71a9db56dedb1384ee2eeb0f34b40
         | 6 => 0xb23792ff312b52b4ec7c950e3f5388fbf8ad63fe1e4d30
         | 7 => 0xdbd45c212bff4888a5783b2c559fbc30b358356ae602
         | 8 => 0x106dca0e9c0b6e636cc385d6cce53f4a1fe3bfe4ee1
         | 9 => 0x1323ef766e0d7724679f7a216164435bc23c99ab5
         | 10 => 0x15d0eceaea2b39e956f3c0d4faaeacf0a2e99c1
         | 11 => 0x186887406eae164e0c8d6b59e4966c55e5a3b
         | 12 => 0x1ae10577c60ececac9fcaca4cc59d047b97
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1d7f1e35c66979ebb701acd662f1cfd7c85a9a1b3dbc4605f56c7869f2
         | 1 => 0x3281888d3bcf14e15e83edf9044c20b370ce55541f72e4109898df08
         | 2 => 0x4ea7b1da03f49692962e18df6dfe7bbd78ee2c6e2f3bdfe1ee6508
         | 3 => 0x71e7c98d1358c07814d4dcf5e39c82bac17ae9bdcbcd72e9df8a
         | 4 => 0x9b9fce1c97aeb574c0cb0b36e203aa68577e3922b1eda95078
         | 5 => 0xcab3bae8bc4dcce0a2b60cea53ffcb622197ed85ecbd4d27
         | 6 => 0xfdc282d2e849213408f42fa5fe1d22f9a7ca9f02ff3b10
         | 7 => 0x13357778340248ee349594b4efb58e0c209b923e52c42
         | 8 => 0x16a0e0c4d00ceff436c4312b1b8164d41e09c8ac9e3
         | 9 => 0x1a0a739d446b4ba69afda07b8bc8bbd45c7b9530d
         | 10 => 0x1d613873f9d7a2db3ad383dbb6d811390635ddf
         | 11 => 0x2097567047d2fe69c5bebb94cee73f6e47d9f
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x3328e08b4f18cadbf71c3cbeafd573a7e56b91e390d54d80a34cf8d461
         | 1 => 0x5290add5e3fbce8e1305cb722855c5e0a6f6a17d07680cdf40e30e6c
         | 2 => 0x7ae4737788bb9a488c5e2ff9a20ce154542ee7ef8b08443790ca53
         | 3 => 0xabb79712af705d4767ddd2c0b4fc5fba58821623fecf41006d40
         | 4 => 0xe3f6ae60e6c9ce5c20638ed67751f66ef511d66eb91425214e
         | 5 => 0x12217573beca29213eaf9f2fca3d6a4907ae97fb47bd3d0e1
         | 6 => 0x164566d1444b01f9a4acfbd8376f0465694c5fecf04efa6
         | 7 => 0x1a8ecb6c2b0626964c5ea35e7b3580d89183617b1e01c
         | 8 => 0x1ee32b9593f02adb4e8d8313d4d9ed91ce74aa0aa2c
         | 9 => 0x232b4c3fc79f08d6526e8c3af4cd5355a602a3d36
         | 10 => 0x2753b2ca4c4f3cde7b1a53bed0693a7aaea1688
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x882dcd2043c14c933e434ef6f1a96158b3248fc0ae010edfc60b
        | 3 => 0xb8ac31620cfc7031f3d7bc62e7c235ee227c0f17e3c5e41f6b0
        | 4 => 0x5b855eb21a6f73920cfc8f6bf20d01abd5deb25f65fb86b367
        | 5 => 0x18da78154bb8c19a7d482142ad2501e05c3fd27b78fcf7e34
        | 6 => 0x485ddc4705dff52077977c07df3f7e5113393728ddbfe69
        | 7 => 0x9ead7e55556944b09b678f80c71e94576a1f4fec75770
        | 8 => 0x120277f72673ec031c16a0b645752d8df5547a289247
        | 9 => 0x1ca0a0ce1abd2c26144290ab030fd9ed25f2d6863d
        | 10 => 0x2937de1bcd7a84ac2f768a6c08f3533ad3fa149a
        | 11 => 0x370110ddc6acd0498519bf8530a307223df8fd
        | 12 => 0x45258e26466f9ca4b82046c63aa79eb20b2c
        | 13 => 0x52df44a525a665d914b4603a87d9c8b110
        | 14 => 0x5f8bb36a8aaf999b3beb7acafd59895e
        | 15 => 0x6ab38d00ebf6e84bdd14bc549fe9cc
        | 16 => 0x740a7dbb703309df9741265738ed
        | 17 => 0x7b6a5dec94796171a8369ef650
        | 18 => 0x80cc4a917ce20a51625e4743
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0x1a01f7dfe1a9c95a3f58f995a04438788b9b119689586efc29cb35fee
        | 1 => 0x263435d4ec5edb72cd936d8a5f7d066a499c164e20aff13c32da81a1
        | 2 => 0xdf9079bb9b538c5a67905070a7c80612b37618d85c06489b8147a7
        | 3 => 0x2ddaabbee5d4ca202e8d86cdea90bd8afc136aa15f47aabf5d9e5
        | 4 => 0x7014f07baaa3921f4ca6769b752f25c83f1660532d263b5e55c
        | 5 => 0xe12c244978b6c7bc4e609acf8dd169a8272eef6afc762b9a1
        | 6 => 0x185e7f4e4cfbc9fdb65d6f12d9d6f634c9fec1a6bd00b524
        | 7 => 0x25b9e8a2a4301a6fa999795d16722505e4ca76e0888e39
        | 8 => 0x359541292e63f97bd1a7511a39e9ba3f7a2942fefc74
        | 9 => 0x471b53f87daff74c99f6f025adafe08132cca4ae9c
        | 10 => 0x5958a3b77a42fb4ee844f61cf3e9599d4e1212ad
        | 11 => 0x6b5eec2ee6c351447153f192cc7a2a7b7e9c43
        | 12 => 0x7c5e49389a0a3d7af1ee1fe9e4e2afff4f2b
        | 13 => 0x8bb2e3d78d1c62f9cb3d77443078f81c98
        | 14 => 0x98e92f4a82af014b13b4c5bdd84bb63b
        | 15 => 0xa3bbb475d8f691c3fb52be5d301c81
        | 16 => 0xac0d2b138b774c38415f0044e57b
        | 17 => 0xb1e0f33d368e76c41b87ec595f
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x773edac942ae5f2b95501c1b4b6266d650e560bbe9aca3e52f117578a2
        | 1 => 0x1e586454f9a37f9ce048f98438117b2c129ee94bad7b0ad6c94bbaca1
        | 2 => 0x533e407bfae9c34ed9206d88c0478655dea2eaf1551c5f2ab04d4ce
        | 3 => 0xb337d47402a25865fd1de638ad844f1ea4554a2df1c8033ce763c
        | 4 => 0x14a25ddf59a77a82626903c27d6497869a1735f96acfd7010f38
        | 5 => 0x21db63f7f7f9a32d5c193a6473e728ea9488be40f2f22786fd
        | 6 => 0x32b2e03140086d326cc0503126613f3173efef6ffdf19e2c
        | 7 => 0x468d248ffa1a467654b48dd0e03f9a7805573a0ec29bba
        | 8 => 0x5c7d6698cd5c6dd24fdfa00a64bc519bb1b9504c48fa
        | 9 => 0x736c1d9a94783f795ce31d143d39f0d32b1abecdf7
        | 10 => 0x8a3de208c354a018178700d176c7ceb9e94435ee
        | 11 => 0x9ff27ca71cce9d7a705f9dc9a40585c3426cb7
        | 12 => 0xb3b867d6acee8cfe21240b16b4c23afc0b9c
        | 13 => 0xc4f54dbbaf33f85ff4314854bbdad79030
        | 14 => 0xd34626a1ac98f8c3ef7311a8f75c9819
        | 15 => 0xde79fd788cba3e964a3d10e28cb5f0
        | 16 => 0xe689e9a17eff66509ce18cce6cc7
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x27a747d042c0cfdf46b8e45af2623bbeb7998c92938e0f5b5e277c078ff
        | 1 => 0x697beadeac7c6624019c6d5a211a9c33769f34df019fc9bcb68342443
        | 2 => 0xde0af57c232420e1ca3077553fc4b1089046fbca3538e0d7181f6f8
        | 3 => 0x19210adcde125a00304911bc67a8145742cb7127c99d318f6a52dc
        | 4 => 0x28dd47ee1e37bd989d95da135d3d680d15c5c3959579e5deead4
        | 5 => 0x3d0cf3e4853cc9c64bbc3fe3ecf975dd767c45da2d96b976cc
        | 6 => 0x551b34c8037a5c112d55181bf38d21b2a1bc77d734acf643
        | 7 => 0x7009fd4482d657189844853e2bc970d6c33593f8a85729
        | 8 => 0x8c9a61f64f0d1d43845488d82f41457e567343cd5d3f
        | 9 => 0xa977c8447d4591d2d4d47899a7ba0596121d8cf968
        | 10 => 0xc55eda1a9cdaf31c7afbeb7f2f71a66da76eef73
        | 11 => 0xdf39e1b744048e546986d577affc256d9e3d6f
        | 12 => 0xf630a018a8e6091de6724a6b944e2bcf2dfb
        | 13 => 0x109ad2fae7b083b942d9d162e7a8383fefb
        | 14 => 0x1195900c525323d68c4e1790ff89bafd2
        | 15 => 0x125150c99cfa0cfdadd4e1c946dc127
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x71a0dedcc8220ee6eb0e881c2a878db0ff537e2aa58bccfd667d1ec189f
        | 1 => 0xf5d9ddc2c68d25d8feb2e3c7045e6e6ca6a3c2cb93893ae682925c682
        | 2 => 0x1c35d8172b9ffeeb677d1920a17c80d4caefb8902f4afa4d8f970e5c
        | 3 => 0x2e520724002c9f817978389efd1949f62a2bfc4991da3465da51e5
        | 4 => 0x45eaacc4fa51820f0fb81b4626536bc0f3cd50b4706678404ba4
        | 5 => 0x628cee0c7143003e34bb95a2dd23e8db55f20c631ad3fd6d79
        | 6 => 0x8335105f0149471c6e43c0f1b7d716c7bfa496d8767e4353
        | 7 => 0xa67dcce6c0db680b158be7fb3eea697b4d287bdc54fe81
        | 8 => 0xcad1a2bcd1e9d34e714b5c20ec4eec5ce9d339013c47
        | 9 => 0xee9a94b6bd110a11336bea795c7ab4d63d6b68beed
        | 10 => 0x110697e9159103059d43513f27d07fd8a9b6a8a2b
        | 11 => 0x12f10464853c58dc38b399e31a379bc4fc9f5c0
        | 12 => 0x149ae74539d64993dd3c530bbebc8725bf1f6
        | 13 => 0x15fb2a76ff17735ef0dea0f4d6091c97e12
        | 14 => 0x170d45ec4142b2238ec7ed869d18ed1c1
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xfc95522b93594d6c0986835bda9f688495cd8dbf3fcc59017742de09680
        | 1 => 0x1e14e7927da3d22d2fe1f57bfc4f4a49a089522bbccb87732a7528160b
        | 2 => 0x328b0e5b2e2bdb1e41d70c424f261c2fada0fc7e76af8922d4132387
        | 3 => 0x4da6837ff0e5eb775af5083b5659bf9ca53b66fe8935a7fd237a09
        | 4 => 0x6f3c955b932a2418bd0c5f521977de8ed6658d142cc6d29fd3e9
        | 5 => 0x965e9c29e9cb8fede30a4fb1675087f7288b287b9608096088
        | 6 => 0xc18aba3656cf0e5879c7f3ee6559d359ca4998df2e08e636
        | 7 => 0xeee801ac4b3d0c5a79e1e3faddd0643f76179911fbb395
        | 8 => 0x11c80df302fe13ab7d2ec26bd93ac189685ca99bcca43
        | 9 => 0x1487740ee5f0b4fd7935a780da13dcf15e90c05f89d
        | 10 => 0x1712c3a6cfdc6d6745961d01d3e3098d75749055c
        | 11 => 0x19557f58c4425dc25f7fe01f34ad28b9611dc2f
        | 12 => 0x1b412d7315be935256b4463685b5a6222b208
        | 13 => 0x1ccd32b111b282e7d141fab6ce4c3daee4e
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1ead6646d3f2a3dc8bc9cd997ed3fbe73c7a24b93dc440b2199ff842b694
        | 1 => 0x357b8ef27a3decc27e6722405b3a4c8e1c1ad5f44f859802546751ec3d
        | 2 => 0x543f85803c8710564923c2801437c2cf762ef7cd756d6e1901884754
        | 3 => 0x7b221a9d3b599da6224e8a0c88ee380b12ac2f842176f3bdf4978d
        | 4 => 0xa9779530e99cf95932c43a61618620b0701c8055b8ea286b7953
        | 5 => 0xddbc1575dbfb0d307d7599a9b0fa5e876f37b9a912b8ef1625
        | 6 => 0x115d9e5fd9f15f35b914ba4753d9238e1ae34182513eaac8d
        | 7 => 0x14f73870e2246549093a3373fbd15c8668bcbe076aaf6b6
        | 8 => 0x188275a50648f328271858f06db9d226e81a3af8588a4
        | 9 => 0x1bdc7e3ab3fe48089b0df099662e66a750c0788fdf3
        | 10 => 0x1ee834b238f21fe2c20a78d0a0fb994c7bf0e051a
        | 11 => 0x218f88653026a8a76857df4152107cddc750a41
        | 12 => 0x23c3c6b4d7df77f0b34c804f9f3d77b489b94
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x36dc15166bfebdd824585f1e8119740ac5d082888053a668ecd3d7324ebf
        | 1 => 0x596f0c0e7c1e9c0a55c0d740bdab1cb4196ff201d462838ad99252ba3d
        | 2 => 0x85fc308a8a3c50e2890bfb8a16e5a17a193389b12f523542402fa7ec
        | 3 => 0xbc34fea68813d68c27b806f81859c70343484d8c404173df10d93f
        | 4 => 0xfac7213202e4582f23dce8ef395f8e631d0b5a3e49d162f8789b
        | 5 => 0x13f78b80371ff8aaa318e34ab377ac5110810767e81d9628d22
        | 6 => 0x187852635ed01c41a2cfd09a8f83dedb10b5e67eee6a9d1a6
        | 7 => 0x1cff6227a42756159f82c93fd710c2eee3937763eb39fce
        | 8 => 0x215f0a59f4599fbc0544da18fc57efbf3cfd8cfe4583b
        | 9 => 0x256f0af77b7620a7d4fef5e596938e0ae141afd7abc
        | 10 => 0x290efd6348c57842573947b716552e79fdf32f0ff
        | 11 => 0x2c276bc74254c67d2906cece758e5ec674fe80b
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5cb267851ed8ec19f626c384c91294ae743e7d412d8daade3533a508f8d6
        | 1 => 0x8f4bfbcf3d64c9fa69ad0e331ec1f37ade54a1b2a7c7b97a596123e9fe
        | 2 => 0xce1be8e6493418f823d0be8605194cf38d7a3e595c813f732521bbca
        | 3 => 0x1182c94cd82953f3aeaa9ed3a693b813b29ed4aa466b6a274928571
        | 4 => 0x16b569d9941a5c647b99879f31a638084b9d549840438e0462b96
        | 5 => 0x1c4821090509ea6fa1daeea755d1cdf371d6f541c65e0ff2869
        | 6 => 0x2201b7ae28348fbb774f930daee6992d439b0532f1ffdf3cf
        | 7 => 0x27a7cf928fe078ed088b46357689cf1687183984c7faa5f
        | 8 => 0x2d0442140ee4f3f13baafe3af0e069560cdd38a47db41
        | 9 => 0x31e90588b6416b853cd7fa5dc7201accf419603c8e9
        | 10 => 0x3632737493100805381f8f1702d8b8f583334cb6b
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf18_32 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad18_32 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf18_32 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf18_32 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf18_32 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf18_32 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf18_32 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf18_32 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf18_32 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf18_32 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf18_32 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf18_32 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf18_32 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf18_32 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf18_32 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf18_32 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf18_32 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf18_32 8 15 16
def radBank18_32 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad18_32 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank18_32.get ((j * 9 + k) * 32 + m) else 0
def quota18_32 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,48125,45312111), (1,6720650,135936333), (2,155937383,271872666), (3,303,806)]
 | 1 => [(0,48125,45312111), (1,6720650,135936333), (2,155937383,271872666), (3,303,806)]
 | 2 => [(0,48125,45312111), (1,6720650,135936333), (2,155937383,271872666), (3,303,806)]
 | 3 => [(0,48125,45312111), (1,6720650,135936333), (2,155937383,271872666), (3,303,806)]
 | 4 => [(0,48125,45312111), (1,298946912,1042178553), (2,247374922,347392851)]
 | 5 => [(0,48125,45312111), (1,298946912,1042178553), (2,247374922,347392851)]
 | 6 => [(0,336625,45312111), (1,763059202,1042178553), (2,224464,862017)]
 | 7 => [(0,336625,45312111), (1,763059202,1042178553), (2,224464,862017)]
 | 8 => [(0,270203275,3489032547), (1,71409805609,80247748581), (2,303,9269)]
 | 9 => [(0,270203275,3489032547), (1,71409805609,80247748581), (2,303,9269)]
 | 10 => [(0,23527801523,66291618393), (1,42763816870,66291618393)]
 | 11 => [(0,23527801523,66291618393), (1,42763816870,66291618393)]
 | 12 => [(0,242905817747,407219941557), (1,164314123810,407219941557)]
 | 13 => [(0,242905817747,407219941557), (1,164314123810,407219941557)]
 | 14 => [(0,23761483,30620343), (1,6858860,30620343)]
 | 15 => [(0,23761483,30620343), (1,6858860,30620343)]
 | 16 => [(0,15814,17329), (1,1515,17329)]
 | 17 => [(0,15814,17329), (1,1515,17329)]
 | 18 => [(0,1,1)]
 | _ => [(0, 1, 1)]
def scalar0_18_32 : ℕ → ℕ
 | 9 => 0x328546df49052b60688d62b5560a5205379cc
 | 10 => 0x52278b54122f293c630643babb617aaba31da
 | 11 => 0x81c90294a5552aa8635d8f1d5b9776e66e8ab
 | 12 => 0xc847388d556aa7c61262d7662b4234dba2fd3
 | 13 => 0x12f1ef3a6fe29ceda0b96f7a031ee2b270fab3
 | 14 => 0x1c35859a78b3589238b5d427f060a6b316b597
 | 15 => 0x296c13cd8744802bd0916f5bcb7c516399c3c6
 | 16 => 0x3c18e46173d475d8b77035d2d49c8fa7286028
 | 17 => 0x564833b8251ce286876d688621cbf2c5c1932d
 | 18 => 0x7abcc6a719118562d4cf27982e533371097841
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_18_32 : PairBank := eval%
 buildGuardBank 18 9 stateBankCell gBankQ18 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_18_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_18_32 : PairBank := eval%
 buildStepBankFast 18 32 9 15 rad18_32 quota18_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_18_32
def bankAt18_32 : ℕ → PairBank
 | 0 => bank0_18_32 | 1 => bank1_18_32 | 2 => bank2_18_32 | 3 => bank3_18_32
 | 4 => bank4_18_32 | 5 => bank5_18_32 | 6 => bank6_18_32 | 7 => bank7_18_32
 | 8 => bank8_18_32 | 9 => bank9_18_32 | 10 => bank10_18_32 | _ => bank11_18_32
noncomputable section
def V18_32 : ChainDetailed.Page := pageOf 18 9 bankAt18_32
def Oe18_32 : ExactOffers := exactOffersOf 18 32 rad18_32 quota18_32 sharedEBank
def O18_32 : Offers := offersOf 18 32 rad18_32 quota18_32 sharedEBank
def G18_32 : Mix.State → ℕ → ℚ := guardOf 18 gBankQ18
end
end Uniform2754.ChainDetailed.Product.Cell18_32
