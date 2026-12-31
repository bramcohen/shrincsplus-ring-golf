import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ15Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell15_32
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ15
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad15_32 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x19865003697a55ad0089a2b722d692817
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x8b20cda0e2888d7fb159c51ba516d3935c
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x3c59cddab1368b5d6c1d4e0a59f0a9f3db3
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xc80339c88845237a52f17b3bc6294dbd8f0
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1ea2055901a46d78ffca2a6c3feac9e36cf8
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x400b60c69a6f2091891222680bc0e2dd2f3b
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x797074e1fd5e81d5e09451d244b3a932a85c
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xd777a75131f5e2bad6a5fbc6bff46061517e
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x54cca90cdaaf680322c678ba25284a4c157
         | 1 => 0x4a723bb2874758598cdf904e85a5f82673
         | 2 => 0x1302a64e7d1e6011717b55c8266cdb645
         | 3 => 0x265ddbe6fbaed1ef2ae9b96e997fb4e
         | 4 => 0x36a4d25b05156f823c97d99b0bac2
         | 5 => 0x3a977345c2cd308dc67b8f3e519
         | 6 => 0x3398a3f09d36c4c595c4b6ec8
         | 7 => 0x27c71294d5c2d2b306efa74
         | 8 => 0x1bf6c4ea46f74ea107307
         | 9 => 0x1265f73d4c36ae8289f
         | 10 => 0xb85feb5895bada6b
         | 11 => 0x6f3695e357ba72
         | 12 => 0x412189ad5982
         | 13 => 0x254041e7bc
         | 14 => 0x14e5aed4
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x21739c7900b0d0ce2f97ca817eb482e65ea04
         | 1 => 0x67780d3144f311d3afe977d03fdef69bd28
         | 2 => 0xb7fff96f167346aea8c802eebd34f1592
         | 3 => 0xf63b76920df14f4ebcbd672eb844283
         | 4 => 0x11072229f7ef081aac21ec6fb72034
         | 5 => 0xfd3cb25f2c461c7bf75408c29b4
         | 6 => 0xcd05641c6cf8fbaf14df216e0
         | 7 => 0x95ebc5858c1218b6b8c17dd
         | 8 => 0x65bf52d4134c145db2956
         | 9 => 0x415117d1adec062129f
         | 10 => 0x28302f7cbd5954b68
         | 11 => 0x17ebf7379c8fce4
         | 12 => 0xdde4ddef4d3b
         | 13 => 0x7de99c78a4
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xcc2ee68e6c8dcea22ca7c0f2e60a942af523d
         | 1 => 0x19798c69427e5d82d82ca0e5bccb9236cac4
         | 2 => 0x2352198aba8f8a5ff8136a678300088ed4
         | 3 => 0x27b7a2ae5bda1b0f2b3103f18f215ca7
         | 4 => 0x2677b204204f115c23891a1f43d830
         | 5 => 0x20b0327881a1f67d8b43b2c18fcf
         | 6 => 0x18f5daae03b137e8402523fcd1
         | 7 => 0x118da45084a983e2303be240
         | 8 => 0xb987f0cbd8c9400af5e42
         | 9 => 0x74d28ae9cb13ef4da30
         | 10 => 0x46dc477d7e27fdfd5
         | 11 => 0x29b9a541ddaec61
         | 12 => 0x17fcc35e54094
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x283099ac2a676a5fb3abfaf2ecb38c186393f0
         | 1 => 0x3f75839610bb41dd34e1cb20cb9ab5c9a408
         | 2 => 0x4c5937c7d658e71d50306a244d88b4c1cd
         | 3 => 0x4d67729d8ec6ffd4ff31a30fadaf3c53
         | 4 => 0x45148826f0d3d19ebcfc7fb5d7a031
         | 5 => 0x375176aec04131636f8de91c17bc
         | 6 => 0x2886819035e5ae64165211bc96
         | 7 => 0x1bae869d79294bf3e591cdc0
         | 8 => 0x11e87e2f5e0e493ad888aa
         | 9 => 0xb1a8a5369f3b90f05ad
         | 10 => 0x6a835c114e6558b40
         | 11 => 0x3e27e44d2aaeda7
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x5ff081acd7a5c84a7d017ec504a0ee8f661283
         | 1 => 0x81ec29ffb413ac0c99326ff78e85256c225f
         | 2 => 0x8d8946c190ee3bb5bc4161b1b2f6674b5b
         | 3 => 0x853bf75d82cf5adcd9ef0e8f4d208a15
         | 4 => 0x701bd78bae042e8bdf0cbdcf5e886d
         | 5 => 0x55e339dc0cda24e3ded9e17b14f9
         | 6 => 0x3ced47d07e22f51a76ae38c4c3
         | 7 => 0x28a77145c60627d1be405b60
         | 8 => 0x19d95f1cbc570f1417397d
         | 9 => 0xfd1c469cc2f171e2fe5
         | 10 => 0x963ae2d37c8d289ce
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xc570ddd9354815f1e8fea2a5a098523299fdd3
         | 1 => 0xeeead87a5ee9a4d760739c1eb92fdc6e5584
         | 2 => 0xf11b709917c15cd7483683569f8869c2f5
         | 3 => 0xd62a201f69c326019f4580714369aa57
         | 4 => 0xac19fb80dc1c568ee2961dbbaf7e75
         | 5 => 0x7f482fa9025faf0b3ded934e855f
         | 6 => 0x57f22504189e03b9c1f3c2154b
         | 7 => 0x398aba85df871eeaf6e6eed3
         | 8 => 0x240c66b137e28939fb672a
         | 9 => 0x15cfb61f6bf1885828d8
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x17278f8464fa78b6c456c1df8b1f389fe22c1a8
         | 1 => 0x19a81f9f82ecaca7758c291b714f7baf2a2db
         | 2 => 0x185551f312c5b0d5e9eea4f4ff18ad5c7c7
         | 3 => 0x149ba1393b4a23a99d869014901eb64f6
         | 4 => 0xff2774a1ed7ad18dd0f2ffd0c54590
         | 5 => 0xb745b5140b7eb263fc22369a286b
         | 6 => 0x7bd9f54990024d872896bddb1a
         | 7 => 0x4fada40d4318ae8790bb63e4
         | 8 => 0x3145f85a3009eb23b1af4c
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x28c74ae1b658aa70f725a07ac4d09600fc1e802
         | 1 => 0x2a0e30ed229f91ae809528f59bf219a5d691e
         | 2 => 0x25dd4f753c622d230d32ac8cfed67fe12c3
         | 3 => 0x1eccf42374553b4cf44bbcb86c90a20a0
         | 4 => 0x17161d1f12fa325c501ba0ac0b6101f
         | 5 => 0x102cd8761e6d132c7f27a562ad8cc
         | 6 => 0xab93515e0cdbaa94330ba4c3c2
         | 7 => 0x6cc350872fcebf4ac3f1f316
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x4e2df546bb1bafc191bdc635bddc26b6f
         | 3 => 0x952c0e74e9a0c95b036d123b8d6c60c2
         | 4 => 0x58d4ab7d5cceb2995fde1996aac1088
         | 5 => 0x1bfeb1afac2d4e4a0071ebd7a6263e
         | 6 => 0x5c21ae786004f53538f9047db799
         | 7 => 0xde979c0071d5aa69bc35126e15
         | 8 => 0x1b2edf3c736a98226aa867c0b
         | 9 => 0x2dcda2ebb59d93bd0913835
         | 10 => 0x4561b3f76e237e8156866
         | 11 => 0x611f958deb9107f434f
         | 12 => 0x800976e03533bd8cd
         | 13 => 0xa116c65db377859
         | 14 => 0xc34d698119a62
         | 15 => 0xe5cf78ce4a3
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x705c5422f330dc9418f1f03504d1b3d0c1281
         | 1 => 0x1b176b8126e8f2fd3e79c849b73a999461834
         | 2 => 0xd000ee669805288cd4ce0295dcbc606596a
         | 3 => 0x32023839c087c9e0afc88574c8c319c144
         | 4 => 0x8948dc18779eae70d3047edfc53bf77c
         | 5 => 0x12e0dff733c0b2f9660d56f2cd9f8d0
         | 6 => 0x2330a72d159371e15bc770857af5f
         | 7 => 0x39de58daa9de0a3d14c0d0957a6
         | 8 => 0x56893ffc38e8b55a1d80cdbc1
         | 9 => 0x785222d07a828bf5ec332aa
         | 10 => 0x9e18cb6ac20f1657db26f
         | 11 => 0xc6ab2fba18ce6312b65
         | 12 => 0xf0e402f093f27d6aa
         | 13 => 0x11bbbb177270c925
         | 14 => 0x1464fde3de247a
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x574a3c37d03545fe1cb764f2cf83c4d14d85e29
         | 1 => 0x1c2bf7b8447efe5fd496a2b0b091a16dd3c8c7
         | 2 => 0x5a48d2c56d13ea04609244f8fca5455a21f1
         | 3 => 0xda6cfc979f2773e9477e7d34cef2472f05
         | 4 => 0x1b7e56c68b25af756dd5119c3b04909d9
         | 5 => 0x306de9cbe087df92cac43abf1169c34
         | 6 => 0x4ceb1151d2b65371ab33e077ce11d
         | 7 => 0x709cbe3b8e43c53653e2b96f804
         | 8 => 0x9a910ba1dfd8cd6e0c4c68932
         | 9 => 0xc97f72dc273294ec10622e8
         | 10 => 0xfc007b4e9ea1a8b748e32
         | 11 => 0x130b43f66c6a9d556d49
         | 12 => 0x1665938f8ae81c7cdc
         | 13 => 0x19bd75bad3e79755
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x236da699d49acba21b4933e32d7525b90f5f3e1b
         | 1 => 0x6ef0f4c24d78f5b0b0301d54a9110a68dd55ca
         | 2 => 0x107871eaf74f1ff21db5dfaf8118391d1b0d1
         | 3 => 0x20be9d78fcd1a502fd1395861f8309da616
         | 4 => 0x3950f6fb33dbe655e138f4ca21ad1c252
         | 5 => 0x5af572867e5e352f468292bfd0b44ee
         | 6 => 0x8586e77f3414166f2c02758381ffa
         | 7 => 0xb81b710bc264c89c8dae214f56c
         | 8 => 0xf149df8f99d05d598f5aec1f2
         | 9 => 0x12f6d6eebbaeeb270c297722
         | 10 => 0x170d95ee698184440bc621
         | 11 => 0x1b3fa518011317d2713f
         | 12 => 0x1f768a3fb6d184912d
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x71fcef6205f510cf71fb95cdd3deffe96385481a
         | 1 => 0x118a095f2403259abe0502e62849264e0dff8ba
         | 2 => 0x2399c74db0914e161454dd6e06baceee8375c
         | 3 => 0x3f47071a0ab61ce8420f7c1b69e91fc0364
         | 4 => 0x65d30b6b0815f46dfbc9a419a59f60362
         | 5 => 0x9778ebce003b60f7f71711389d8d952
         | 6 => 0xd37827aa0bce963742cbe350d633f
         | 7 => 0x11856c71410ef094b844fd478b90
         | 8 => 0x1643177f9b48bd23d022df20d1
         | 9 => 0x1b500521875bff67cf1a555f
         | 10 => 0x208c7b116e6bbbde5a1a5c
         | 11 => 0x25db6078c41d053d601f
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1130c14e852324ce742c278261f5acd4047de741d
         | 1 => 0x24809ce0680f404097a2ffae8fa64d8d0ef0540
         | 2 => 0x42dccaaad85292d2485e8d6aebdef2341d07f
         | 3 => 0x6e1c230b7dcd5ce3b86fbfab64444768e7a
         | 4 => 0xa70bd3d79ccb16b4e6987c8d898795197
         | 5 => 0xed4515b1a4d89a4c903edeb99429c2f
         | 6 => 0x13f5ceb994a6c81c522ffc0d3cbbc2
         | 7 => 0x19b3bf98e3adcd66fe4becd6c715
         | 8 => 0x1fe77043a31f2698dfc26295fa
         | 9 => 0x26694c4e1de2a6fdd9170892
         | 10 => 0x2d13cd0f9bc0359c817cf9
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x239bfa245ea1f3773348fb6562ea1596dc324ab34
         | 1 => 0x442b9f7fb01c13a2d69acd6983c3bcedb9e6422
         | 2 => 0x73dac5c1cbbaffef8262e78acb6960df858b5
         | 3 => 0xb42f4b7b0ae0f5a61cca21b03d4cda947ba
         | 4 => 0x1055876113f06d86ca4741a3a1b5333dc7
         | 5 => 0x1662e0de258d5547faf6940ab3d7a7c6
         | 6 => 0x1d4813e1b93aa54fe269fd729dd8ae
         | 7 => 0x24d86c4d994236faccac33ce915f
         | 8 => 0x2ce36a2c55551f0119ff5ef037
         | 9 => 0x353930bda61999e049874149
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x431cf07fc99d1c38d61491278e4e313269405d614
         | 1 => 0x76ceafcc987f37073454d14a3da1d1924e9c903
         | 2 => 0xbe7a6af23fddaee1bbe8cfed5c337458e9123
         | 3 => 0x11b1e8eb06a7bbaf97b667182f3a0b67cafe
         | 4 => 0x18c1b992ee058ff8268ea78f3e1b5f2c90
         | 5 => 0x20f5f503c556739be06662aeb1c9a7be
         | 6 => 0x2a1d473c11b5f4f689975315249e1e
         | 7 => 0x33fdd5f0fa17bde7521f1ea03dfc
         | 8 => 0x3e5ba3b0f0f954cdc3e7f23d6d
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x7693f4a6ac808485fd2cd7cd37d451efed53026cf
         | 1 => 0xc54b9579846510e60054312f2ffb91d78f67f97
         | 2 => 0x12dbb6f300e99607419a6c07d1d65bd2ffe885
         | 3 => 0x1b01a114827e2af4cec6e5dea7c9a5d2a0f4
         | 4 => 0x24abea7c83d81d8689d588b12da70aa273
         | 5 => 0x2fa7a41917fe896383eff8f7962ffa0b
         | 6 => 0x3bb251f46f512b869176000225173f
         | 7 => 0x48828b2ea8347fe5d1ec872abc05
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xe7bda47ce30f3a7c747232dab342f1910a6
         | 3 => 0x1ba1c671c06904c1ed28c0134b67ddd225e
         | 4 => 0x1074aeb89f82bbbbc53f06c7fab6cb7fd1
         | 5 => 0x52fd31ccd412ca776d88e7057a50a464
         | 6 => 0x1112a99065c895bb1d691275562b857
         | 7 => 0x2941936b0639b2d9be4fb083aaadc
         | 8 => 0x50a00f71a7d70cf73d5984b2374
         | 9 => 0x87df80ae0216e765095ce3840
         | 10 => 0xcdd8143f3686198116cdf5a
         | 11 => 0x1202eb3d31d4375d47139f
         | 12 => 0x17bf28bf45385a82ca70
         | 13 => 0x1de128a57897a09d83
         | 14 => 0x243a84913776c317
         | 15 => 0x2aa20e5f27a67b
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x14d20a9e392c955812ecf009057ddff792cb2fd3
         | 1 => 0x504bc6fb64b1e2079e59d9de19018b913d686ca
         | 2 => 0x2687f83eae042a59ee610d2d6671b2ea7906fe
         | 3 => 0x943dff12481c00538f52f2f825abf4fb688b
         | 4 => 0x19705e5a73925d89fc2b78701881b7d9a30
         | 5 => 0x37fad274ae5100a63018d7f34a1dd1a61
         | 6 => 0x685d37b895a92577a47b0090b32047f
         | 7 => 0xaba587aca5bf7a692b880d4192bda
         | 8 => 0x100b640efefd83588256b7627548
         | 9 => 0x164fa10993a7b5fbe90c7cd367
         | 10 => 0x1d51a54855db41a27ac59eea
         | 11 => 0x24d8b14c10e9170cd17cc0
         | 12 => 0x2cae5d0eb6b4395e79f5
         | 13 => 0x34a1c0097dba806cef
         | 14 => 0x3c88d63b5453dfbd
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x102b6d6468e8cebe5ac2b34913632adf18b400f3bc
         | 1 => 0x537f8ddab6f13562597a78948c0ecd30d2ea110c
         | 2 => 0x10ba19127437b133477f2472187288cd76f90ad
         | 3 => 0x2879610feebf31e39b40c3a882809e8bc4060
         | 4 => 0x51866aa64ad68b2651a952a9e16d69efb97
         | 5 => 0x8fa02f355850c271718ecc3c9a9a145bb
         | 6 => 0xe4252837ddcfb1713a44bc3afe6da78
         | 7 => 0x14e0eca092d0bb98cf4a0e40e2a747
         | 8 => 0x1ca90a3e9e4d9a289a8755414577
         | 9 => 0x255dcab3c121a26ea2b44d8415
         | 10 => 0x2ebc87d1dfb902a481ed1a8a
         | 11 => 0x3883fc400cd00473b76e37
         | 12 => 0x42787fc7b8429a3add87
         | 13 => 0x4c66183d53e29c2250
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x69015d52ff1e34ec8ede63044398f1bfefa281f8b6
         | 1 => 0x148da6e85c90975ea94bc4b7b34d1ebdf96f27fc2
         | 2 => 0x30d459404b27672a23451d99f9d6b942f724167
         | 3 => 0x6117791f63b1b225ff293334bd4d0a3dcc42d
         | 4 => 0xa9f962e9c07fda99c4a9e2a05c9f0635055
         | 5 => 0x10dc7583b6c310aaefe6a06d932f6bcc6e
         | 6 => 0x18c1526eb42898f35d383143ea609ca5
         | 7 => 0x2222e8a47ce9c9d794d9f26bb3dcec
         | 8 => 0x2cbe4f375df86ee6c361a07c0cc0
         | 9 => 0x38458673c2928c700eecd7d119
         | 10 => 0x44690ab32a598bc482037093
         | 11 => 0x50de06ad63a5146f873508
         | 12 => 0x5d61bcb8e51b01142257
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x151df8cf4d4417e909ad8bcc5c7e116c4e4bb760860
         | 1 => 0x33fec248801187856ccea98f12e233953a7fdda37
         | 2 => 0x698df5236f6ce5e37b16c3191cb95c6af86e7fc
         | 3 => 0xbba466450cca094dc79e0b434c223d33b4f26
         | 4 => 0x12dfd5a912fc2d499d048ee14d71ca8584ff
         | 5 => 0x1c14a96118d2a30e47e42a9db8ea05a9e0
         | 6 => 0x2735330e9d68493eb49bc98ae2051c9d
         | 7 => 0x33fb75fc5bcf3b6c9ba4e31cba889f
         | 8 => 0x420ddfe4cc8dd23eef3ca6724bec
         | 9 => 0x510c0a0f498e30d65265935000
         | 10 => 0x6097caaecf6fc02d800146bb
         | 11 => 0x705abf6460eab2d8fbddd3
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x32f572cf52360491d9d833497e5fce426db86740c20
         | 1 => 0x6c38b55c384d74fa3f0bd1657a7936ee0f210ff7d
         | 2 => 0xc642daaa8e049d2a147febeaa5c1ac9c019ef0b
         | 3 => 0x1468b38b061721588b6746509ab3a5ada78d77
         | 4 => 0x1ef755fba192cc7f83dedbe73ce51096ac85
         | 5 => 0x2bfd33b081b21ff47173ab4d357c18fcdb
         | 6 => 0x3b3722a66e4e7ac7b131229c5a6ff58d
         | 7 => 0x4c41f484a179ca11e18ff3fb054985
         | 8 => 0x5eaadec23f18cd551c89d51eb6ff
         | 9 => 0x71fc6f4fda529e4cca87287de7
         | 10 => 0x85c7423e928b14f1a7e2bbcd
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x6991562043b2c7d40664dae66e43c836577029a2dc4
         | 1 => 0xca2073d29743c0e595ed0bbd311e3a31aef8ac51b
         | 2 => 0x1578f2242bf2af63b8a6ef407bae4c4f77643554
         | 3 => 0x216655fa3b5b7b9e242d4834cc1fc9c316c497
         | 4 => 0x30732e6a08306f19e153be073a779cbfa5ca
         | 5 => 0x4268c0b63f2e8b2509df55da6eb093b3bf
         | 6 => 0x56df92291c3e8fa4b7e04d98b04e28bd
         | 7 => 0x6d5314f386801db88d0a0d77f8fbad
         | 8 => 0x853366f1ab7bf8ff2b083e77a206
         | 9 => 0x9df27c3adb37730a91cba07dbb
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xc6fad451821c184b1e376544832569b10b528ef2274
         | 1 => 0x1604b0c01ae4f7cd5a16cd2fc63705dde5a52431d4
         | 2 => 0x234e3ceab0f7bbd96c1ad9c27ade7697266f8697
         | 3 => 0x347bc304d16db9286fb5b296b9743b17bcb07b
         | 4 => 0x496ff0ae12faf74a175d574bb1d53d0a1cc2
         | 5 => 0x61c8aa37b999dfad6b44d92a4f7f859662
         | 6 => 0x7cf3b91bb30d94a2ebe4afb8ce43f3e3
         | 7 => 0x9a4586f8611d12b6aa34ca4e756db6
         | 8 => 0xb90c12d69647f3cba34f7a06ce8a
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x15f9766e1bd2d1100f2cda61f4ef9b43b96a1871a8d9
         | 1 => 0x24911f88bba5cdf3ff35fcdb970e706a2705cd534d
         | 2 => 0x37ee310a496d0f30d9ce3845d52bbcb8c941e69a
         | 3 => 0x501b1b9fedef2fa84d6481ef8ec1256f425f87
         | 4 => 0x6cc9629fe603bb939a6101cfb91fdbbbacd2
         | 5 => 0x8d62207cb51a3592a65d5076748021d184
         | 6 => 0xb12034332c016a8ff875afa979c379a3
         | 7 => 0xd729d79974995cc63c0546050e1753
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x2b0fac2b6f99ce5e476168e0c8d5ecc0a8ac07
         | 3 => 0x52268b3c1097e61d4f85d9bc42ea90a249da5
         | 4 => 0x30ec8022f0ac222c249bcedf5c6492c6ed71
         | 5 => 0xf6bbaca0e46f9e9f1672717f07e65d3498
         | 6 => 0x32c281666e3ec04d0eee8184762217f6a
         | 7 => 0x7aa947880ebf70766764d30534cbf77
         | 8 => 0xefb70e83b5f472c385fc2501ed258
         | 9 => 0x193fb94bdb1199bc24040eb7652d
         | 10 => 0x264078ef6a57332c6dc129d58e
         | 11 => 0x358da055322cb78b0fd7195d
         | 12 => 0x469b4af43ff234aa393147
         | 13 => 0x58d794e72dddc629e316
         | 14 => 0x6bb88757db53d6c5a7
         | 15 => 0x7ec3afc0ec26b943
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x3de6bfd9a362e0c91e3a2c911dd8a5b563e8107c37
         | 1 => 0xeeb91bb06ccc36c0b0596a503534042dbe723bb45
         | 2 => 0x728df7392626e58e6b2ae2d113bc52589ac74bbb
         | 3 => 0x1b8bc18508996f0905de76400712ea8a62a690d
         | 4 => 0x4ba1fb8f1c783e8a8e518be4f80690c4b2aa0
         | 5 => 0xa66f9c6e14ac8ab1fda65517e0e7c98bdc6
         | 6 => 0x1364b17373cbbca6374860ac3b8c67460e
         | 7 => 0x1fe578324f2fedd7a5a022ec8a1f6c31
         | 8 => 0x2fb4457bc1adff9b45b9549460721d
         | 9 => 0x4256389e9fe13a0692f5ba233bf5
         | 10 => 0x572c82d61199ea9fd996ce041e
         | 11 => 0x6d8e6a5f46bc62c69a39d8cc
         | 12 => 0x84da2a876528c883438fec
         | 13 => 0x9c7e568cd20f8001985b
         | 14 => 0xb3fdff82ad902e58d0
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x3012aa240541892ff4824f1b501e4ee24ae5599aba45
         | 1 => 0xf83e62558eabde92273748d017bc6147a580c6b33f
         | 2 => 0x31bafb5b5aee12fac225369648d2b6715010edc51
         | 3 => 0x78557e4c0080e82bb990c3d4955724e8b8360ae
         | 4 => 0xf262b913ce724d074739ef61846fa950cfa25
         | 5 => 0x1ab064553d709129e7943749eeed04358ab4
         | 6 => 0x2a6529dd94be16130a292982e1b625f05d
         | 7 => 0x3e13b8ebc19e498cbdf9f9272fe19ef2
         | 8 => 0x5536f3db2f77b69c104eb0fc7a986d
         | 9 => 0x6f19dc39ec6e2d47f3ab4aac0ea0
         | 10 => 0x8af64879834d2e9597ac12ea47
         | 11 => 0xa80a266e592a28af85017776
         | 12 => 0xc5a413b18898e477cc7f0e
         | 13 => 0xe32982a59b152b94fd21
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1382f5671bf819bcaa19de4c201f4125ab53e174ef29c
         | 1 => 0x3d1b3a0b700731828b7a60407890a0ae8c711479a4a
         | 2 => 0x912cc334f4e56c5286ee1a591c8a3c3ea0ff0f977
         | 3 => 0x120aa9fd94de458b66ab8d46e9b4c081590e8a61
         | 4 => 0x1f95c83541765d3bc5fcc0be7c797049660f5c
         | 5 => 0x3221ae9d9adf9652e2ad9228741b5e4b126b
         | 6 => 0x499a4a1df83e6d6b7a02a3796c8e383198
         | 7 => 0x657efcadaf478bac2dfcf94e05b88c62
         | 8 => 0x8508d9de91b3e2091efcbb0a185942
         | 9 => 0xa74ffa56b0ab4f839c853e66ddd8
         | 10 => 0xcb67f311d9015d326a1497e9e4
         | 11 => 0xf072426e140d7ee6a23b547b
         | 12 => 0x115a8751a996b303b424839
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x3ec842238310558736aed53e98dc5c44bb38fce2cb2ee
         | 1 => 0x9a96091cc42378fb7676914612aec4009e1224eaa5d
         | 2 => 0x139d387c715a9215b3ec5fc38139e6c36da907a791
         | 3 => 0x22de395e4da24b04ac72c231bb1d1d1d784baa62
         | 4 => 0x381defb2d8594adc9816c21876ba2c0a170a80
         | 5 => 0x537d6dbac4304e94828d2c4b3351ef818774
         | 6 => 0x7493043508b0b132f1c138a3f77b1ad247
         | 7 => 0x9a8ea29ac15efbff84fd8d3215f42f24
         | 8 => 0xc465fad1fc05228a912f1cdcbb95b9
         | 9 => 0xf0fa6d5360fbb5ec15bebafc930f
         | 10 => 0x11f33ffb4ff366e7dbcad00dce9
         | 11 => 0x14e11d6e2e407fab2c3cd5bc3
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x97811a3c3ae184884505f288425d0c0f84cd53862c015
         | 1 => 0x141c10e63d0b8c6e413a3047047f426bf2a655153b38
         | 2 => 0x24d7544cf4d8a49fb158630e320494adb1fb7687c3
         | 3 => 0x3cadee8a828680fdeb8eacb1889fb48380f9bbcd
         | 4 => 0x5c11900a9cd42fa0f595d424299972d3bc2851
         | 5 => 0x82ca2163581073225c8748c5318680f96f9a
         | 6 => 0xb00ff9a202eadbe3ee4e47fabca8d62645
         | 7 => 0xe2bc3ac4736add2179a2df85b9655d62
         | 8 => 0x11979998c440850ce6cfaec4865b320
         | 9 => 0x152eae32b8541234adcfeaf4595f8
         | 10 => 0x18dc4e3496047ff22db2e585340
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x139dcde8552b6fe5dbc8052f3d2eff70b8792d9bd1945a
         | 1 => 0x258f2bf27e4ce792b277f710977fc92864fde1289153
         | 2 => 0x3fd74898e599cd8bad35a84acea6dd5bd982db9e46
         | 3 => 0x634dc00de1431616d51f6439733d6541ce120a24
         | 4 => 0x900d5583b6c59d2f6e0438640a3cf9e13c2d9b
         | 5 => 0xc5735c0aecdc53a172c8a7c26e0fe3a443a5
         | 6 => 0x1024c315e9babc13ba00efa0a59610457fa
         | 7 => 0x1450dbcd0afa2d4f2ce112eb034c6f6de
         | 8 => 0x18c0c3224f1ad6b957c3fd43d2293d3
         | 9 => 0x1d5a137c136a86f5f63bbd8c8b4e5
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x24f96d755f565f619f8cfb0f0c69dc20981a8441a75c54
         | 1 => 0x4176af544ccd1757899a2378b9a2a2ca79b68340ea04
         | 2 => 0x68f83f21379cfd489b649772bea99ad7ec524babba
         | 3 => 0x9c0b3c6949514358278ded4ede5b36776051df4d
         | 4 => 0xda5888fea3b8f4728a1ee4dbbca27630075f15
         | 5 => 0x122bc7f227c443641ad3fd83e39591ddd300f
         | 6 => 0x173846d6d4f57ce21ad35e5d6b6490c6873
         | 7 => 0x1cab22b81883e456c03f59f8924fd876b
         | 8 => 0x2263478740b7d48f494c0241a3b111b
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x4155399949dbec77001ff381bef2f2894f66b0355dc89b
         | 1 => 0x6cb81b1c92a1e51fd1828c010658e3aedc8b18d934a8
         | 2 => 0xa64aad850fad1a0ba2c6ce603036d59e92f003adf3
         | 3 => 0xee2c0fca65e103c8ead3dc4b2d60cf5771c9ab54
         | 4 => 0x14372f7c2568dd25f9c88a05d1c7af419e5fff2
         | 5 => 0x1a45ecc140b9b2800289ccc4bed6c06b342d6
         | 6 => 0x20ea577ac80aae797a309e6ecbc4e4af901
         | 7 => 0x27fbf7d4312cb14a376f28b43553e7305
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x800c193e1bdf01c536280325763a06d757567baa
         | 3 => 0xf4494559a3826dcb8453d0a8c9c59fd4ad911d8
         | 4 => 0x917bee67e216462583f9cfca8b4d9ae0e29cef
         | 5 => 0x2ddb839aa4477adf462262a7369958e395e80
         | 6 => 0x96f2e8d4b013cf631cd60067c324b545d47
         | 7 => 0x16cc6208bbec4aac06ed7c35cd5761910b
         | 8 => 0x2c8e1455589b080f3ee2bba364d33c54
         | 9 => 0x4b165e71d5a67518c10096b2f45abf
         | 10 => 0x71c1cbb61534b6c794f3e85ff571
         | 11 => 0x9f430f179b48d3784cfb427e4e
         | 12 => 0xd1fa13a61da5b61eb25adbc3
         | 13 => 0x10834ee3b2562955fbee670
         | 14 => 0x1405947788bec3da2bde9
         | 15 => 0x178faefd45ae310f756
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xb811ff227253e3d257eb6b52f8be2650f5ade28ea5cc
         | 1 => 0x2c5dfe6411d79f597230f5121e102cc8fbba3fadbca3
         | 2 => 0x154a5d20cb71b68d4675bc19b2e7a40a761f2a8c54c
         | 3 => 0x51e9ff9f6bc241982bf8f0455ae4f1a0428bfe3bd
         | 4 => 0xe0ea2b4f7968ef17fdee95205f20d10ef3be3b7
         | 5 => 0x1eef318282f1f37cf6411564f2fdb26e3def7f
         | 6 => 0x39ac3b00e4e21f266961f64d541a65d799c3
         | 7 => 0x5edb0a61c4502b066cef346d0c3cfaff6b
         | 8 => 0x8ddde65b9cfc93690c885cfc7ad964ef
         | 9 => 0xc5475809644071c1aa2d16b75f9979
         | 10 => 0x1033f09532b57135c06ec4ed0fb09
         | 11 => 0x145cf237524e44c6d96eab6a8d1
         | 12 => 0x18b1680de6c12340a46961b8e
         | 13 => 0x1d16498bb4401b7adb1d85f
         | 14 => 0x21745d5c63b6ba30dd3c6
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x8ef384fc159ae052f12331d0c813bebde2fe488b02bc17
         | 1 => 0x2e2321d8c3f7aaf6e406635e93f9bd91f3a683623b8ea
         | 2 => 0x93e270752858ee2658f20ac850d9566a509b3372c77
         | 3 => 0x165d88634e78477ea63333edcebc68e8161fe7a68b
         | 4 => 0x2d0cf1ea3c9e4fda06dbf6c9a352f1d6274b04e9
         | 5 => 0x4f5e73701e7ea3dbc1298117109401d60810cd
         | 6 => 0x7e13d7ca867d8c24bb072c1cffa986d0e21b
         | 7 => 0xb89c1a228efd2c45ddd6bf987cf279571a
         | 8 => 0xfd6b5102524ebf3c4f5c5614a5b1a1ca
         | 9 => 0x14a6729bcd79ffd1f5bead291caf1aa
         | 10 => 0x19d423fb5ecf3e73a477bbc6e5b18
         | 11 => 0x1f3bb58e337544069e6955d54dd
         | 12 => 0x24bc2dcfb7da13749bed7259e
         | 13 => 0x2a38d1cc4849254f080da73
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x3a05563aeea3ea0b4fba9d25c5c8e73779632a8cece5f2a
         | 1 => 0xb5b6785c6d0bed4290fb58c947818684d9cae8b878983
         | 2 => 0x1afb7197705f7fd0b318b759133cbd24e2158385e93a
         | 3 => 0x35a6fc50a887824e7be5a4c6d3b93fa2f31aa5c539
         | 4 => 0x5dedc328065cf45ea216acba601a770f66de9165
         | 5 => 0x95158a8395f23992473a5718b0c3c0ed182781
         | 6 => 0xdae2a0ebbd59c9407e6e3c7e44d217b013c7
         | 7 => 0x12dd67f1ea75cfd2277d31d9490a1e960fb
         | 8 => 0x18ba17f60fb09f5e7aa12ca92910375dc
         | 9 => 0x1f191e1f9adb4bc26dfd9715a8ac050
         | 10 => 0x25ce878894072e470be915469d292
         | 11 => 0x2cb0f751d870871e37defc02be8
         | 12 => 0x339b8973e31a750cd4454f555
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xbab20e5d2c56edb08c3d09d0661ef98d9a89474ade5b5b6
         | 1 => 0x1cbb3113b3734ffa17c04a598534001e382fb79bd32886
         | 2 => 0x3a540954da00ededdb6772256ecf098fc673ab7098a2
         | 3 => 0x67b0fd5fc0f9d2165b1109adc3fea59c9bcf4a191d
         | 4 => 0xa6e21bb5107f4008f76ade6d546ab458014e887d
         | 5 => 0xf849c337c6b4a3098129b11bdcd400676a619d
         | 6 => 0x15aada2a599054c902e14106b57d067cefe0c
         | 7 => 0x1cba2e5730f6ea15e0bdc7827a92195b705
         | 8 => 0x248117ad6d1cdad8ebb0463ada7bd8eb0
         | 9 => 0x2cca4e12e2500ae15d36047a21d5b4c
         | 10 => 0x3561c598862d31320f46730082c5d
         | 11 => 0x3e17beb4452db409cf5d0752f74
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1c288561efdb6d449d241e8df86cdada7571816d09bb235b
         | 1 => 0x3bcd29737d3887ba253c14ffaa3676e41d7aba04ae06ba
         | 2 => 0x6d8ef277de7809077d5a19978b8bff3f67b08054d9fe
         | 3 => 0xb4735ea739228198d114aaed0c4b00f6f22761e685
         | 4 => 0x111cc908578ba31dc4072cec85f3a24f9ab775610
         | 5 => 0x184f3b707c98d759f4c2ca23a406ea789856aec
         | 6 => 0x20b96fe4ce0bfcb26a4105bf468733886bbfc
         | 7 => 0x2a249632c3d3477b5ebc958a6c0b55a5aa9
         | 8 => 0x34513c91abf1f1510f1baeace5219b0b7
         | 9 => 0x3efe78ee55c5c62585ba06f4b91889c
         | 10 => 0x49eeb980c4a39d7eb40a7a579c019
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x3a559a7dedf577a2cd6b8256068d0ecda25b023ecc92a4a9
         | 1 => 0x6fb1815d159f9f5d422aa7011994c4ea7ddc8327f2e25f
         | 2 => 0xbdda07f0716f6dbca0f3c814217673ae68e7f6a73438
         | 3 => 0x127507121f7a263b24a76c45f27e0e63383ed50a61c
         | 4 => 0x1ac6456da079d0ec892a79c26e80ad7b8b0635eae
         | 5 => 0x24b31e5db7fbbe917f54236fdcaf1c8e087011d
         | 6 => 0x3002623d0c1931e03203fd08818c7f7a1fa9a
         | 7 => 0x3c6ace882aa8f20d42f8bf608130d8309cb
         | 8 => 0x499cdcb986ae321f3cb893ab688a51125
         | 9 => 0x574a0975da1bfc4ef63183cdfbab57e
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x6df40ad0da919460f710d993155fcd2fe844fe9f0b8ba5eb
         | 1 => 0xc2ad1cd004b59e1ad0c52371121265e738531458dff9b7
         | 2 => 0x13829ac490c56521e4f84ae431858f531262929557b0d
         | 3 => 0x1d00d736c6a5e371a0128d156cd0dc666a54e7f1667
         | 4 => 0x28955574fa293f5aad2740e599101c480688243e6
         | 5 => 0x3609deaac199030eccc776214a8d31e1ac91544
         | 6 => 0x450da47dfa98327287edcae824755090bc1eb
         | 7 => 0x5541d10c94a15809ddc9d21437f81056260
         | 8 => 0x6644018629f25222588b37e0f72c68065
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xc24959c5c146ddac98aea032e60b07a7cb970aa2b05ee669
         | 1 => 0x1434fc30c7248881fe0abaebba101aa042d8bccd6f570da
         | 2 => 0x1ee86bcbb02df38645d09817cb5d2096a8a3f93567a3e
         | 3 => 0x2c44ad536ce64239501380bee5900fb695da5470c49
         | 4 => 0x3c1e630129f05193aaeab2519910e2930a66adb4a
         | 5 => 0x4e2228c68b9f84c6a1dfd4ddfb88ecad6753979
         | 6 => 0x61e30bad4d72ea23e4ec102b063905f5838f2
         | 7 => 0x76e8ae31031229e33ec9392213eefd24bfc
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x17c9c06c09da97ee01e311a86180805a8cf00380fb9
         | 3 => 0x2d6784e0e65faa206b74045d7e214d367662c6a5b7
         | 4 => 0x1b0afb9c51cf6b6e8ca96f37970b70b5adbffbde7
         | 5 => 0x88602a40aa1d5e0b2b9768091f73a189fe9f2f2
         | 6 => 0x1c0d5981c7cc1fa6663177a143d72a5b88698b
         | 7 => 0x43c5b7deabe65baca5a7871895a4473c3058
         | 8 => 0x8468435c33877c46d09dbe830360279b35
         | 9 => 0xdf10ec8280ab62fe67666697fb9275fb
         | 10 => 0x151d241d6ed3c4975568d4eb6be5db9
         | 11 => 0x1d8c769a8ea850613ee380210dd3e
         | 12 => 0x26f17985ee1fde2d8d92cf82e6a
         | 13 => 0x30fb73600318526bec0b3d7e5
         | 14 => 0x3b5e2bc720759519b858e20
         | 15 => 0x45d61720d32c4f66ba71b
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x22327573338c158a6f4a37e63e80e38d4e4cbabfc4417cd
         | 1 => 0x83ec9ed58b335ea29c6a156872d9b4c54322d5d4c930dd
         | 2 => 0x3f5201e9a43371af32ad3966f6fed83c681161a7d5ae9
         | 3 => 0xf39c43ca64d0ded9933c036054307d6d6e2439d9469
         | 4 => 0x29ccc4c3816fb454896dbd59194f720847fa571c22
         | 5 => 0x5bf7a18b84fc9acaef9510e551de5f9a79c7b4d3
         | 6 => 0xab6b223db88225226686e0b3b9b64d95dae97d
         | 7 => 0x119db22c613bcb688eba7ce2e233239b70c26
         | 8 => 0x1a56a3673ffeb5d31dc4bfe6e13c28b747a
         | 9 => 0x249d265802988638a11d74d31afc3ead0
         | 10 => 0x30192025d686f1f3bec6b2ad3ea62b2
         | 11 => 0x3c6d201e735a64b4b5b990bc0d351
         | 12 => 0x493fb1c58181ac6e2610b3ca575
         | 13 => 0x564087b7b1f475ae0d2d8f614
         | 14 => 0x632ac015cb2cc7426bc50f5
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1a91337f56be31b136cef625aff262891e2e466625d13fb00
         | 1 => 0x89375de41e8a4f22b73e14aa593111109ec83ad6a8f938c
         | 2 => 0x1b7ce51ec98372349f2b9750e33c978edf251136008657
         | 3 => 0x42815b6d8d0a1dcb507ff31dde4d7bb90e324b089f91
         | 4 => 0x85efb304a1e04d88388e6e80315798e8c2f25260e9
         | 5 => 0xebe956e474c227454eb9ee4ef745a7bdfe20940e
         | 6 => 0x176a5922e236b761489bd22adad2eae6cd99f57
         | 7 => 0x2246b792467cc015bd496b36c806aefca73cd
         | 8 => 0x2f09900f5afbb6e92b05559df8942be79ed
         | 9 => 0x3d4e6c0e2b795ba27192dd0e85827413d
         | 10 => 0x4ca78143335b8b543292da3187a9ecf
         | 11 => 0x5ca9725e045c6de0ad04de54526f3
         | 12 => 0x6cf240b85b9173b84e7165752b9
         | 13 => 0x7d2caaf4be2e46a342834f242
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xac8dc05d2648e2140d9764b7161d3a47321ac7763a8b80bed
         | 1 => 0x21c6aa7ed3323dbb737e28236456beb8ba3dab4f64dfc66d
         | 2 => 0x503c9c64530c9c3627813fb7b55c68228062ca2306c1b6
         | 3 => 0x9f849a05290b7d328ce62534082bbc48eb71f409f257
         | 4 => 0x11735226eccc526c22ebd7e406feadae74e6588c2b2
         | 5 => 0x1bb0ce3b754c04d50dc51e90b1d7544bf8e2dd0cf
         | 6 => 0x28a4efc2c7578cffe71b99d4d2d360488cbf556
         | 7 => 0x3807ef5f12f8c7b62af4afab96873fc724866
         | 8 => 0x496b477adccc30ed0f3fda65241fadea20d
         | 9 => 0x5c4e64cc7f6948acf082d8273322b648f
         | 10 => 0x702e67078ad6dfd0bfa9a2740873179
         | 11 => 0x84904d9b09307594c1711a507663d
         | 12 => 0x99068c7ba08cefc79d6fcd3eb7b
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x22b3bdab22d01cf855b0ee0815717fd63a86b55e2598625603
         | 1 => 0x5570e68f39f1e134d0047fdc2b78f47c4f71fc5f97ffd598
         | 2 => 0xad6e7221dd1653a65342f8e0cd5c0999de60754f7cf606
         | 3 => 0x13440a238abb83c0d87d5fa03781fe7820eb9ecf23504
         | 4 => 0x1effe924a07b3bfaa107a75f318f735044cb27c7d89
         | 5 => 0x2e1bf7864b03ac34f0057d78382fa140eacd3b835
         | 6 => 0x405ceff43481791a8f9f2a7dee8b09b892f919b
         | 7 => 0x554f0db239d7762ed1835f378a26158d4bb5f
         | 8 => 0x6c5e890d626d1659ef032fdf6e7dc5b4802
         | 9 => 0x84ec98bf2af4d6634cc9d175833bc6282
         | 10 => 0x9e5e5a8b6778df88dd8cb3fa2ad0fa7
         | 11 => 0xb825e97f5f37d9a91ffee5cca8e9d
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x53bd3b6d741dc39a37549c25fb269caefd6dee2ce0f08da94e
         | 1 => 0xb1d26e1b61341e78ce132d7c66a428f458e8576b7308a522
         | 2 => 0x145b86eb53febb5e87f88267393d984bd734af87b70d384
         | 3 => 0x2185f1971a6839856dd27b174d590eacc80b9e3af5e79
         | 4 => 0x32da4927c7a9f436b37b8e7fea9bb36608442993f23
         | 5 => 0x483880f73ecc13758edc0c674e3dda6d3a3440c6e
         | 6 => 0x61313cf4091608671011131d216929a82de8509
         | 7 => 0x7d20ac1cc6f5529774b0578dd249ec3d29253
         | 8 => 0x9b49935f12e9d6932fd85efd92d90c9c364
         | 9 => 0xbaeaa051c1465a648daeaa5f80b9417ab
         | 10 => 0xdb4cb7be8a9f1921fdcc2a49223c2bf
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xad77a4c23b77126174e5febdb3462883248d7020f865f036aa
         | 1 => 0x14c17a89cfc7ba393ee5b8e1b3debedd4fae6232c82280368
         | 2 => 0x2345e68ec12f838bf4fed555917676cdb46d49650708328
         | 3 => 0x36dad555fe12a3b19e0c18212d67e6da966d60642397b
         | 4 => 0x4f8dd0f176bec9fc16d4cd0911f56921128e0f64fca
         | 5 => 0x6d03a83f8636624e2adf609ae882097447f379b5e
         | 6 => 0x8e912c30f19ca1e6b78064cf41af32e72b6e120
         | 7 => 0xb35ba462fc808cb410c97cedc91531f6e9dcb
         | 8 => 0xda760a62fefc77b86161094a8ffb5a0d246
         | 9 => 0x102f6b14a9a72428c17071f7017fb60ab6
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x146f03a710290ed38d905ab357bfa1f79c077fe29c938d8a2a6
         | 1 => 0x242c2bdafc4961e671d73d948f213dae7674858a452a33f45
         | 2 => 0x39fd971d9f867b9a3f8d60483d842366c86fb849282c8da
         | 3 => 0x562fcd6f4ed319317dfc7931276d2f95e7d8102a4ba84
         | 4 => 0x789111ce90313d82b278695242dca4915eb1b366fd4
         | 5 => 0xa07eabe2c923b998773ac97e90e2529f3d8c1bb08
         | 6 => 0xcd070ee825ed3a7d117f41c7cabf5794768dd0a
         | 7 => 0xfd0f52c0ef472075426a86014564ea49fdb7d
         | 8 => 0x12f726a1722ce0f77307c9858c48cae558e2
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x241a508828461a3ace6494dcd84e27ec2e8e8d61d59dc973a06
         | 1 => 0x3c11492c2667647031d4ee0c57ab4da7ae2796371a2c95c4e
         | 2 => 0x5bdb6663afc9b3fa6b3c027f78dbe577b34d173e24fa4d7
         | 3 => 0x8387ef2bb01f2523809803e8409fbef81233a9f7b1bea
         | 4 => 0xb293fd9f109e9828e1285b332406d4403553bc0694b
         | 5 => 0xe805d9831a6980fe01cfbd0f13131c2ab8788aa6a
         | 6 => 0x1229829b558e33f2f72fe0649f1b7e96094028af
         | 7 => 0x160e41d052e001adf570d5d7a804a9a8ab038b
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x46ac4aca467793f3966d32f26f4161d929c7a295e357a
         | 3 => 0x873c722b739e4a99d311b6f35df325db2aa7255c952d
         | 4 => 0x5057a5be574bf8e5371fb1e4221f51e89a6560ac851
         | 5 => 0x1935a9dccbf07a5844a6905136b65f65152d5b2ae8
         | 6 => 0x528ce7d6c10d8c3694782e5734e88a53fffd9004
         | 7 => 0xc66742f95f0719ed8092a176a4e80059e9f7a4
         | 8 => 0x181c93efa3a75ef7af26d984d00e83d250eec
         | 9 => 0x287386dba2411951f8acd88b3812303d182
         | 10 => 0x3d0990b0c236a280d2ff0a07832bf9916
         | 11 => 0x552599b7f2c7d887d9d6a2d4c54980e
         | 12 => 0x6fe5fa13d047d2fc840eb35161f1f
         | 13 => 0x8c62ac3f9b844dcb4ee7b218690
         | 14 => 0xa9c2a5131370186aca5871fd0
         | 15 => 0xc7471a9f124ba28711d10c3
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x655e482740522c7a15ed03258572d55087021d4119a0a0461
         | 1 => 0x188ab93048502094a39dacaa2e2faf0cd4e7fd9feffbeeebb
         | 2 => 0xbc4f16ea4488fda554eedf9d5d8bd16b4c313303461da47
         | 3 => 0x2d1406f09605273ca42335bd205f09ec272e9b84cd1e78
         | 4 => 0x7b2e9bbf0596338182ae335ad8a561c63bc4ae5f7861
         | 5 => 0x10dd13b34d96572d9e42ad7b3cf834b9942bff72f7e
         | 6 => 0x1f4c5be560f82113d14a9b9b580881e1a466d6f4b
         | 7 => 0x334242b98b507d15d83a55f2e1144d8061b70a9
         | 8 => 0x4c5cfab02a5e6ae76b1d8b7d1747d52d36275
         | 9 => 0x69cf3603fcd69b5a3f49728a4a12d33da92
         | 10 => 0x8a96ddc0b50fca7756fd08cba58ebbe1d
         | 11 => 0xada6112c958be63ac6ddfb09f6d194b
         | 12 => 0xd1fd22330869d7fd08bce045fa65b
         | 13 => 0xf6b8944bc5168842bbf15153617
         | 14 => 0x11b16e29e707b274496e8f9060
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x4f1795b4b275d9d02f9a26745041cc71f5770e24cd2c34d8590
         | 1 => 0x197ffde17d8f61dd3056716e3d9eac4150f025653f110ac7b9
         | 2 => 0x5165e7ae774ad202a0be81bd050068fda6fd1c5922292a2b
         | 3 => 0xc407c57d9d48a5d394107f2575a89eb99d0df45292efdc
         | 4 => 0x18910f95c9c8948ca9da273d268d9d9918c7644550583
         | 5 => 0x2b1872746db7bb3632100e7fa5e0c79e3f7d1f21925
         | 6 => 0x442e6f02f529848d7d8c58bdb7af336ca8e29c8b7
         | 7 => 0x637594430cf29c5ce142df6ea7f71a011cb7689
         | 8 => 0x880dbad33afbcb01b4a3128cc798029a03a16
         | 9 => 0xb0cf7375864eac27d3666684b959963cf1d
         | 10 => 0xdc7cc8514b217a714e6c406351cbd53da
         | 11 => 0x109e2369012c7dd351d56cd3903bc559
         | 12 => 0x137e9a814264835e6adb383e90eaf0
         | 13 => 0x165a33aef26733bc2c8f850dec29
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x2013b24e2f372beaeb6778bc132d4a37692d704887bb5eab0f9e
         | 1 => 0x641dd48cdc6edd9499b69d11b4dd550f4b32c62c0bdba31109
         | 2 => 0xecc9407fb03604327bef2cf93f025d106303fe48ee254166
         | 3 => 0x1d4b4236beda9f79c22cc5abbf63917fbb417ea7ac58031
         | 4 => 0x3310f437a8706e2d023724e0efc1c8cfb37406c37a072
         | 5 => 0x50ba9623217864047e59b34b3c17efab1423accb6b6
         | 6 => 0x76152ac6789f1be6c18aa7632324f12c241ba8ec5
         | 7 => 0xa243b8661f82a7d59b27d4735b21010b1ac3ea0
         | 8 => 0xd3fea0bacd50d17dc1833c96a1d7cd7469387
         | 9 => 0x109cf9118e5962608ac21a1db202ac6f17df
         | 10 => 0x1423e26506a3bd94412803c957bf9597a2
         | 11 => 0x17bec17c36a8907e60bf6baad7c200b7
         | 12 => 0x1b5a425e0e50e66af13c2e384d881e
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x66f7cd41b214d2426baf4d56b41ea75e910db470c4b19aabbf01
         | 1 => 0xfc86347c9b3f0ebbc36cf0f7c9c65deadce82315829429bde9
         | 2 => 0x1fe63aefd87ebf47eef4b0005e7568af7ec1bf65916f771b7
         | 3 => 0x3876f07ecbd54a09f9c2d0a8404211c08b4fe69b626b7aa
         | 4 => 0x5a8261147a06bb7805496b2b0a209ef6204521707a64f
         | 5 => 0x8626c405c933dbaada2a38acac952be884cd6458727
         | 6 => 0xbaa6a04ab9925ea8002e69cf73ace2f20276404bf
         | 7 => 0xf6a69d8b5f8a99f8aa501ebddb3d0ea81684a47
         | 8 => 0x138756bfaeff3aa0499ae0764456d57c41e737
         | 9 => 0x17e47f893bedb59fbdcd578c06b65521ce32
         | 10 => 0x1c6633a6375469d60a56513b70475f144b
         | 11 => 0x20f3500c6028e94623075c89d086138d
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xf7d91b17d136aa2d663c62da2cdae3d88a7fbf3f203a24f7e840
         | 1 => 0x20c34c099776e0a61882627d8a4cf59c8c9e13f758cc801b6a5
         | 2 => 0x3bc436090aff22547cb771ccb716c433dab83827537b7a0ca
         | 3 => 0x620984b7fff33e7e144071889847ac0d1776983a6cbbe74
         | 4 => 0x942eac4211829644defccf3b16746040fbad9b71e85d8
         | 5 => 0xd1bfa5976582bc7614b400f3e9a2c7ba423fab08e00
         | 6 => 0x11967da0141d15ce2d38d25a36fd0cadc82b7a68d1
         | 7 => 0x169426c19d1ceef82806629658844fa584b0d5b4
         | 8 => 0x1bf28bc171162de0a7c1f8f5b08d03a14028be
         | 9 => 0x218eef235c0f88c7a0395f55e0748046bce4
         | 10 => 0x2748bafa46b89193d2b952c2a45dd1221b
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x20032ac322f134f1d03d600373a44ca1fee7fd4eb5da2417f0a15
         | 1 => 0x3d0b504ae7651bda6889b791ef8ee3fa8e20a0a71bf88824d0d
         | 2 => 0x675593091fbdac270805a1edd5a34309477ae0bf971b526b3
         | 3 => 0xa01bcd5648cfd52d88cf8e718e768697903e24980fcc85a
         | 4 => 0xe7686f9aaa5b82a54ff73bf2a85c1c8eb32b9cd565a5e
         | 5 => 0x13c1a170e7f7992882eaaaa94a4e1ec1de8c7affe32c
         | 6 => 0x19c2f7ee1985b41e588967b9667c40793523f1e895
         | 7 => 0x20527342ba54f2ef8e458ebb17624b72c45bc79f
         | 8 => 0x27453ab71279a465da069d83e8c8a196f19e83
         | 9 => 0x2e718303a0c2c78a18856065d12f0016f518
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x3c330ca4833b65044185516e41daab558a4516c5830aecd528878
         | 1 => 0x6a28b62db5514a7df9a0cdfadc450ab0b22aa9729b5a42e9925
         | 2 => 0xa98dd26d182107ca6edbf15b9e55bfff51307feed57ad1fe6
         | 3 => 0xfb1c8eda3c9bcb8bfa04c0f90a738dc906e2e5df778a806
         | 4 => 0x15e23ab8bf5e5b6562231c507757c2fa70ee587e9b63ee
         | 5 => 0x1d0b17b02673e5c3a83e08d4819d8436693f7a655839
         | 6 => 0x24ffa8918de9200a81e239ac324cf14eae47c7acc1
         | 7 => 0x2d8c6f3f16503123fb17fe792ebe9539d86d74ee
         | 8 => 0x367cb73d4e250b0a0a3ac5e9f016e9577b0248
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x6a236a01d1574c119a04ed8269150e71a19ffbf6aa0127516cedd
         | 1 => 0xafefe3d647759b336fac3a6170d02c2bb9842875917d8e6cbf3
         | 2 => 0x10c16202504ba0aeff1e55bafff3795c8cedf0ac3f3a706784
         | 3 => 0x17e97bf4be0a98a4d55c9f901ee5dec79833602182053ec6
         | 4 => 0x205d4d76f154f0d83adefdcbe981357dca38d98a45e4b7
         | 5 => 0x29edfcddca985a08a88c70bbcb5b44d73e3e36021580
         | 6 => 0x345fd656b119e67596128daa822cf07f0ccb7699d1
         | 7 => 0x3f71eaf9cd28eaeeda35abf3c83c226aa3de01a0
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xcaa030420d46e53b386740bd531eb62cbb3a107dd729208
         | 3 => 0x18695521f857804c15e98357f672bd16a92ba8e0e88cb9b
         | 4 => 0xe4ead6599571d6d75ea3d39e33c20d9787440523ad7e0
         | 5 => 0x47044d19ddfa7627c6f4120473230e8794a3d481d708
         | 6 => 0xe668df5c7ebf1d22f357dd2731a9da39c379be8efe
         | 7 => 0x225798d958f0dc1fca8cb4f00c05c13d32067e1cd
         | 8 => 0x425586c14bd23b9580a3b06d88144cab6e16975
         | 9 => 0x6ea5749259209982695b138c03336cced8b6f
         | 10 => 0xa61bf85d65225bc5400602d3d4979d583be
         | 11 => 0xe6ac4db71a1bd50bb8b628c2ff8fe1f77
         | 12 => 0x12de8216412fadc9c93e086d6a748d59
         | 13 => 0x1795a9a668da62356025ba76707ede
         | 14 => 0x1c6bf8f9694c3580c990a5814ecc
         | 15 => 0x2141f696f28f93e873d756721e
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x14ba2c3f7724fd4f082562a0dc4c8c6dd48e0f244433f88e6193
         | 1 => 0x499ef65ca8101b0c4814c5978bf3d3862cc5a9611439bff40b2
         | 2 => 0x21f971ef34cf28e986708f8cd45ac8e7685db19808cc165b1c
         | 3 => 0x80014ebb6020d35de6c147c1258805c6e1a98b7dfe194839
         | 4 => 0x159f170e918e4c494449810e17e3094acc11fdcd752af03
         | 5 => 0x2ef4a30a95ba8ab58cf21dc29792a71f4747e4f8c4e0d
         | 6 => 0x568816ba90decf8077cef7da333052704cf34fb3324
         | 7 => 0x8cdb24d26dabd5df782cab3df3485f53dd1fb2509
         | 8 => 0xd0b8bf2f38c016a5e2b2ce93e1a8a8a0a6397f7
         | 9 => 0x11fd49af7544027992799a746a91878d239041
         | 10 => 0x17761d95368baa472ee95a7078ea26b43780
         | 11 => 0x1d480e42f8a6febc0a2af68287fd51a0a5
         | 12 => 0x234830a93b07f28ba93c9807740e0a9c
         | 13 => 0x2950d5499f9aacd0aa5c84ea579c8c
         | 14 => 0x2f42566a49e8d190fc829501722f
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xee1aa7b1ee95c681d2305a9c6c476a0f730c2eb209b7eadc1348f
         | 1 => 0x49e6b9322ffccbb5a0ec7ce6b1679b340bc5f5baa5997ce5d73f
         | 2 => 0xe7a10ed1b30e6ada9a29b89082e65af5135e480084334cc863
         | 3 => 0x22730dec73171bda702248cc1a7d551df8232a47a3ac79c26
         | 4 => 0x4475c58493775f8a15123d28249f6e3e8795752cb4b30cd
         | 5 => 0x773b782b599500af4e0eaf69024e069b6f00d95e7131b
         | 6 => 0xbb7d902533800607966a90a14bc1c07f949b4557a4e
         | 7 => 0x1100c513b3c1aaf9e4f22036c0049495f56142f720
         | 8 => 0x17261c2ae2354db2ac12692390680a7e4245d4bb
         | 9 => 0x1df46b9dffeaba1fe2b292f5bb6b9edd0813ff
         | 10 => 0x253567e59b39c2028790219b7ebbd63ec1eb
         | 11 => 0x2cb556263321aa1a50c16a0b6cbfd92e4c
         | 12 => 0x34460bc289f714d97d254b9029d6bf05
         | 13 => 0x3bc036fc52bb5b7273e685f76e1c22
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x5cf82076025c4291bb4ffb1f8cc98989b4a1594d219dd12c820d4e
         | 1 => 0x11ce51c3264507bfdec506a5b3a1a36662e754919c59dbbaec840
         | 2 => 0x299fcc10fcc82a8c2470c641ca78869e30da50afe134dbf70e5
         | 3 => 0x51ac8eed490e381aee33bdfe0624ef262eae6f7e5b9eac38f
         | 4 => 0x8d5f8fb4dd445e77b612543f8e0fc8be279824b638cbdfe
         | 5 => 0xde2837636dcceb2878281c1b7fb06e0bfceffc4ff4bcc
         | 6 => 0x143404e36665ee00e8036eb1b48ae19ca22cea46f2a3
         | 7 => 0x1ba1f161f70618b396833adbebf43b7d3dcaa8d49c
         | 8 => 0x23f2bd92554fa815c18c1ac0031d98c5f47951dd
         | 9 => 0x2ce61acc878b53274d9d47547e425c36fa5acc
         | 10 => 0x363c63f8d391a6718c50ea64b898979f0d0a
         | 11 => 0x3fbb28410098d72df72702577be610543a
         | 12 => 0x492f74bdeb90e92074fcc1f1efe3f3c6
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1258458a7725e6b7a3490b237249ed2c79c6d90a614f4abcdbfba2c
         | 1 => 0x2c742c8894159f30f93bb632a4ce3c3df520e6000eb92ea701d6e
         | 2 => 0x590f1eca2cb99d15fe663482f15c13f801615454718f985c4bc
         | 3 => 0x9c8621d58015a5ff2fbb2a5fdc80d8a794fd09299c976a63e
         | 4 => 0xf9647053d02e0c73fd4838bd4384a9dbf17a819d7d2e657
         | 5 => 0x16fb4b87f9fa7943020309e1cba4258f16230bc668a712
         | 6 => 0x1fd34a7ca2f1437df4ae2bf950df5c9ae41e6fb3da20
         | 7 => 0x29e070d9a845d4f45090c1aba5b918b386803d721c
         | 8 => 0x34d7b09b0e71c98d84d569befa2f2106d0620c6f
         | 9 => 0x406ae70dbff11b6a448c4d89e5d635507bb82b
         | 10 => 0x4c4fb8dc0d0eb13b244fd30ddac6e78a94f5
         | 11 => 0x58437e6f6ea47a4be55d41e9a18d8223b7
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2bbc11c7c136d43a77daba4ed7e36748a196122ffceca36ed4d2927
         | 1 => 0x5ba8688bf0d34d3adfbf114e2930ea1c123eb01de7426835cc7cc
         | 2 => 0xa5fc89dcdd04d2aea4d3b63a571096c250bed8a40eeb6610182
         | 3 => 0x10e99fc4107712293504444863be981f60c21d41142b662788
         | 4 => 0x196d32e58decb199e9fd75ff2cd059c0c91d2c06d20e1347
         | 5 => 0x23d1b7124fa94549454df36290b4e519a917caed2ae942
         | 6 => 0x2fd943ca0826849152cb6ceb05107ecd7469d53561b3
         | 7 => 0x3d2ef6351baf2e9e422a994e6542d10f8a592639c5
         | 8 => 0x4b745cecaaef70d11a07048037f9c1a324cde419
         | 9 => 0x5a4b8efed2e014f24af16f884ba4c6a1cbced2
         | 10 => 0x695d98695267a2d4e4f9df7b709c04e92bff
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x59c94854fbe97021936a99f6b9120b84658dbe773d1eb2761c69e88
         | 1 => 0xa9eb334cae687dcf82f00a211bde935297fb0b66d1a4059d5e5c9
         | 2 => 0x11dcf30ce74f966a5689e33502a2af7246d88030efc4821a3a24
         | 3 => 0x1b8668713ffb1af0d11514da562bc4470556b3739e51210edc
         | 4 => 0x279688f58ca3e255b41eebfcafd750eb34cd386a5cac1c38
         | 5 => 0x35d69e32a5c69c40978debc989fb063bcbb9d9fe2933ae
         | 6 => 0x45eb7a531ebe69f8343299f2ed104008f7d0a6d39605
         | 7 => 0x576614104620c2639e8b4d7d7b4d8a583fa92d22bd
         | 8 => 0x69d1bee08b24c86d4e2e25ab6360f68f3a0dee65
         | 9 => 0x7cbe363d9b5d1305e57fd64815368266f376a7
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xa7fe0a233651372e6699f4f7de4d94b2fb8bb470434751d76187194
         | 1 => 0x1264c382f2bc1ebaa63bce5c9816c73ceca32c96f35b233da85c8b
         | 2 => 0x1d35d074fff9ab33643d8a4d0da3eb046ac5dec6bd1c6f18ce8e
         | 3 => 0x2b0adbe976c01a697279d2041418a198ee06d559bb81e5abd2
         | 4 => 0x3bbe8398f185b39d5f0e11e245bca29bc96caab1a5414d27
         | 5 => 0x4ef661effa3a330e4af96d113224460c03b7ad077b3526
         | 6 => 0x6435321d532aac803ec353456bbcf262e9604e9e82a9
         | 7 => 0x7aed93b06e65c6c6c85928d6787d1003ea1a151aab
         | 8 => 0x9290f3489ea0485576b4c83b8a0c7d5644eb7795
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x126f77dda7785e490236812377707126ed51d213dbe17460b11e43e4
         | 1 => 0x1e60f00629cece668173b4bd5ba250744a8737c5a9086c71ff9d3c
         | 2 => 0x2e0c5703d94f291a6122d6a32e42be4014ec7f76b5502f3f5a84
         | 3 => 0x41689bab1c6ecfe83e8770b8d5bf94dcf40ddc0facce6c5b10
         | 4 => 0x5826ff2aa66db57399eed6ee587466e9bd5b138881273c87
         | 5 => 0x71c23a5cdf41ab3e8ecd3bd791ef598dac51026778c06f
         | 6 => 0x8d94ce07b74414cd2ec748988dbb80088d2de05825b0
         | 7 => 0xaaedbbca7c9b8ae5f5bfd04eb5fe47888fdecb6f0a
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x26202360ece8625735004bbdb8da504bff03754d0cd06c316a
         | 3 => 0x43bce6620bd5e5f14ad121ce4d72162b08cad1611491d9a01
         | 4 => 0x2641f15b143cfa2cc23d6b9c7ad9164380b2eb8b6e9c3dd5
         | 5 => 0xb9577eaadae58d28a6187961425c463ad3fda5679d423b
         | 6 => 0x24c72d9655a1c6b8af416f86b8c71546c9c9772f76548
         | 7 => 0x560579733a5b0f63b2858587090440bae000060634e
         | 8 => 0xa3523c61d66464f3ee150f0ea304d46a7922d2eff
         | 9 => 0x10c470a43c3da31e7835776f525830b0ab9865db
         | 10 => 0x18d3c044cfa1c2d2e8ba2f01d5cb7ed641a75b
         | 11 => 0x220bf80b93ea1ed4cb8af67ee2c481e8524c
         | 12 => 0x2c0ca84097c4288901654926d475569bba
         | 13 => 0x3678d54d5b198afa983dc295c24cbb6e
         | 14 => 0x40fe0f0591e1adbc2d1b9e9de96e12
         | 15 => 0x4b5778ee357c976ff23d06146dc2
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x3e0d842446f77f6a1b870b13826e50cafd1fd17cc9e091a7e7c352
         | 1 => 0xd036d5d882fc398a0cc8e121f68e0d88353bb2409973961c930cd
         | 2 => 0x5b74e957fc4acc4b6e20e36fed713f51c65ce222c0faf26f44e9
         | 3 => 0x14f8711e6b7dc2349bd99e0f6f79e7f64886cdb078218d2f1fa
         | 4 => 0x378e87cbc81d393a6c0d3d1c8658e7906d89817c46076540e
         | 5 => 0x76969416216baa44a05d2b423204d78d02c9895f55807cb
         | 6 => 0xd7203731f51c8140e58b2468aaf6f3e93a7388c6571bc
         | 7 => 0x15925c50cd58cc39d369e25d088aff80b025d7361e39
         | 8 => 0x1f8a7dedf4eba3b12a9a15c35ddae5cd6fe8b6bc83
         | 9 => 0x2af5f621e921d5783d7c725ca69ec47e99722c09
         | 10 => 0x376330d6b74185bebc0e680a354fda160d51f5
         | 11 => 0x446346f3dbcc9a149632a5cb7221f1700337
         | 12 => 0x5192e388b680beeaa869c58e94aee8277d
         | 13 => 0x5e9e2c922cea0c2cf775d975cbbcf9bf
         | 14 => 0x6b418c6f01c0f5d0dc54f5781efb31
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x29dbecea93ecf967055e6139eae765da485c7f780bfba38b50031e41
         | 1 => 0xc7077d5a3bafca8365ef3b2817561637692c88c6766bfdcb81ec4b
         | 2 => 0x25f9d90bbf8a7a10c28bbc733c7868738f66beea7a13e678dd078
         | 3 => 0x58959736dfe76f3f7f276be302f734e70f7d6285140f55d4d3f
         | 4 => 0xad1b00a43e3869b7cbe4d4f552497fd115169735129663dd8
         | 5 => 0x128fe3ba5b3659b419d8bbdb7fac3508ec84945f409f8bb9
         | 6 => 0x1cc9b92ca533b551b1f738a418f7443b2072bb3cd543c2
         | 7 => 0x293cc9100a85b6bb43f993135257a5c4c62f79b18bb6
         | 8 => 0x3778b217b243dab991b41d7e1bb348b0415d4eef56
         | 9 => 0x46f96400daf154f801e9223dda69b42efe00ed0c
         | 10 => 0x573a8ae58e0974ccdb1bc79721bc7274b831f9
         | 11 => 0x67c34f692248d47068013df32e27d4418f5b
         | 12 => 0x782c0cd6cfe6d3ea452fe5c632d4a0d782
         | 13 => 0x8820058fe643236fb7b9fe0d02e654e6
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xfca4e7493fc21c305fd8ab7ad01e84d2ae5637858512cf88d4ffbaf8
         | 1 => 0x2efd213a89105de5a5a4c040712fc449b6f19a44486f9f0033d215f
         | 2 => 0x6b91fd106c6a8093cb54da217c5c5340d339d47b3fcc787ad66d8
         | 3 => 0xcf784d9eb5deb7d2239e43b7011d2efb31b5472658564356823
         | 4 => 0x161bb3465de79faf6a9e923eb24a0ec7c1801ee770baad51c6
         | 5 => 0x22441ac5f145c0f25d6fd53d15c39a9d6ebbfa4bbc663c9c
         | 6 => 0x3139923086489662953ff58c646ac4605c0bdd421eac46
         | 7 => 0x4285f98723910bd6e380d746d850927a9a80dbf6d872
         | 8 => 0x5591e46558ade577daa4163e678bf84b0f48f2d270
         | 9 => 0x69bda09b0e1671af9869eb589c783993a0ba809b
         | 10 => 0x7e7205345e39d41b809a6c8a47375d91af6f3b
         | 11 => 0x9329bc2e371a007cfe68e8d0d74d649b9c0f
         | 12 => 0xa77515b97e6a766cc9e023a04f4b4b8912
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x30dd58c0b43113bef2f8c910b1102ad091fcc87ae3a9770e0659a7345
         | 1 => 0x73b546a38ab042b07901c6f98f7076b03cf2b9ef1d61c4984d52cd6
         | 2 => 0xe3a3b43c803a166605843eefb4bd8ac08d521c4e28fa9beb6b594
         | 3 => 0x189e22ad0a75c1c08ab284c953e01868019139567d4f067915a1
         | 4 => 0x26ad633dc948d6b783cd110a545e7f905748dc5de4e2066a48
         | 5 => 0x384af40978f5597b17e907e0935445ba0149ac43b0a8805e
         | 6 => 0x4d045d92277741078143b5314631ae79b2b1257e507dc1
         | 7 => 0x643117982b635938b8594a774f14d748a063c112c7c8
         | 8 => 0x7d1237ec912800aa47b926507f423fca8d45b2a323
         | 9 => 0x96ea65a16ff011131c790f73f25dce24727ff824
         | 10 => 0xb10cba67bd699efaf20fe4ceb9b86e49592a6e
         | 11 => 0xcae439a205b66e5592b6015a6e0ff7e980bd
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x72d77b363b48270ad600e9e1aa2f2a5d9e6c2387eaf574a9d350bd1a4
         | 1 => 0xebffc85feadb1e725abe75dcf6eea870ff3cf92d1822b6c22a50428
         | 2 => 0x1a46db40d7f9e1c4efef4ec75b7af607ec2cbe1ba9c6fc57733175
         | 3 => 0x2a389aee38ecf52bf477713fa20ba2b3ad2335fcda833de2916b
         | 4 => 0x3ea423b1d831b3acf0ac28d6c1ae7a1112475fd51c1861952e
         | 5 => 0x572a44a1b9c3588ec480da7ad0f682b5faba5872ee79bedb
         | 6 => 0x73194d82a3e397e125a8b8dccb5ffc47d70c805f9a12d6
         | 7 => 0x9192cadb2a03c1752cb7009d1446ee04bc75433e8992
         | 8 => 0xb1ac89d51ec78d747a5277870ba5bbe03da6e42364
         | 9 => 0xd2879b4c42f7787ecaf4664563d239e9c001711e
         | 10 => 0xf35d9ea3d23d14436bca0298e6fb8c5f8758c0
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xe9178ed625b4e04f8ca32a3d35a45436da754284e2d94fa839269b09d
         | 1 => 0x1b17c3ec73633be8e3eb83e873e0728ed55461389ef1c37f9905b005
         | 2 => 0x2ce2e13b917f862590ec91c0c7ec84eea7c35df89d5efec1b2f67a
         | 3 => 0x443a00bbd3f538fb64543a374ffc57c41b0e1431227a3aa9d133
         | 4 => 0x60e62257cb483cc64ccdc8d1fe50c1add5f7fed041771c0297
         | 5 => 0x823c167a488035cdcf1d11024dea014a762638985e1b836a
         | 6 => 0xa7438ae0c69c678bb50baae36f53fd8406c1a8256247d2
         | 7 => 0xcee1c041fe761ad6668e74875ead9f30943deaf622b1
         | 8 => 0xf7fb79e7cffce437a1965db9cd2c52beb369cef00c
         | 9 => 0x1218b1ba8f586acecd9675f5d6e6a9498f64c5f9b
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1afe8349a5e700cd71789868be06c527fb38d89041e3e3876e052c36ff
         | 1 => 0x2e8acc15eb8f537774e6da96d8c5450f42985d2d14da0fd5407d96fa
         | 2 => 0x48df028325a3c8ec45a10589627cbc728fa116f6f54466eee06215
         | 3 => 0x69feacc91e1da326dec656e1566ad6836b2ec0a914f697a7f8b2
         | 4 => 0x915c27c0a9c3900de38303b1c94c1108e17a578aa940b4ef3f
         | 5 => 0xbdf375829b064b81c6aa80afe724753d22df62a945f6e029
         | 6 => 0xee7b55f1da612f9ef5e6c506acc9ce3ddbea1bd76a6ad6
         | 7 => 0x1219412e4b1c09360e71ab2a30e1dd4949da452c0d84b
         | 8 => 0x155ea0d91eda3634030049da16866c0965aa7379d90
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x2efe02ecfae55dd97a49df8addf34499a52e5f163948563cb1bf632062
         | 1 => 0x4c4c6e2bf1fb9295bea35b20191102d05f648910a2c1f456f2d423fc
         | 2 => 0x721d0335edc801bf7c8705e54d7d84b3b3779b3701e4d2d64f5e33
         | 3 => 0xa0182b22af655565465671bb52acc8c8000cb2285893fa983fcd
         | 4 => 0xd545e4c3ba35b7dd045c3c9f373a1f1a7d6f05bfa740555e82
         | 5 => 0x11039753cf0c8fe595090db650c257be93b1f8f4ec97bef55
         | 6 => 0x14f4b9d17d1efa91c0c36bb79cc835f389b56028402e87f
         | 7 => 0x190ccdcc6ed56817d844b6a0b72d975145cbbade6ce19
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x7cb209a0bff73904186c1157ea53493f4241cfd37fbeaf56d7a6
        | 3 => 0xb1371cb1b84bcdc1b490c48dff1908914579cb326575b15dae8
        | 4 => 0x591977340749e247d96d582a6026db6c8ff8ba1ed3d421f347
        | 5 => 0x186ff7e9d8a533afc922cf09be1e7aa131cdab93504f86641
        | 6 => 0x478d9f656a8b9af204954da06ce5cbeb4e2a2e873f48654
        | 7 => 0x9d64ee9e946b748b912c07c7e40a73d210f4b2e81739e
        | 8 => 0x11e66e63920a98a68d3104cb2f7569c67102f3b8254f
        | 9 => 0x1c7e0e08de907388780a94ec899aa3affda1e87e6a
        | 10 => 0x2910489aae4cecf37df1df56adf3e366edb49944
        | 11 => 0x36d6320d8724ea6928c4b4125f5199c2ea7ce3
        | 12 => 0x44f910752569a88b472bc4ec42eb13f6e3a6
        | 13 => 0x52b29cc43c14f175f38e2730a1b37c6285
        | 14 => 0x5f600ef28ee292bd524f769401847132
        | 15 => 0x6a89cf71235b1f786b1ad82b16ab5b
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0x14f64d0a2d75b724ef1a0d1ef5324e4d8583318292243bb832caff15b
        | 1 => 0x242600c4fe6a2d3399320c3cea382380e0132c665856dd8706e37f9a
        | 2 => 0xd97bcaeda1e139d608edb986a6b6eb8f9cdd330893d8f9c490abaa
        | 3 => 0x2d06056ad5b7c586d1502b2848aae5e5383b087874471bb4f6ee0
        | 4 => 0x6ea155bf85253182a5a72150c21a4eb335fdef242bb521035e9
        | 5 => 0xdf02c2a9b641ce1223a6dedd4364784df81c45d15fe519bf8
        | 6 => 0x1830b45a8ae677808e317364714e55c8560a734af451e994
        | 7 => 0x25825fb24b81ffa00b4fd3e2a444af5be453949d72bebc
        | 8 => 0x35563cf8fda3c334245fd2db9b4a9f5afe19889ef3cd
        | 9 => 0x46d76358ac0ad8f45cc7e4bc09042fc334ba4b7a59
        | 10 => 0x591242c334d269a10a37518466081ab1172c54ad
        | 11 => 0x6b184ae63a15e371b46683e06b5b898a19a660
        | 12 => 0x7c1930a94f30bde6562d86a15fbc7650e46c
        | 13 => 0x8b70b05327d673d671d107a21df430c4b5
        | 14 => 0x98aad74211988f48ad59b855abb0eb26
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x719177663f993fc72caf794bc3779b8e9f8037221186ca398ebe092e38
        | 1 => 0x1d888c83ee256283193c5164a7a387a8a13f39dcf0e8329aba5dbd0aa
        | 2 => 0x51c0fe09e97b21532739db53cd4da9fddaa81765c746f2f02ed8659
        | 3 => 0xb0e1ad10651ea8facd7d1497bdd01259691d98909038ff3e8bbc9
        | 4 => 0x146e32c36c853c671073e38d58d614f171208804956f7ba5f80d
        | 5 => 0x2198e970bec9bd4d0bc16fd74117048857f0f61451fc7ddb52
        | 6 => 0x326408670ff69011eda987b9e618681812830ac7bd817ca4
        | 7 => 0x4634d4728da664048223358c53d6191afc26fa0c78c3cb
        | 8 => 0x5c1ee4dea9c3e366667cc21477cc304cc7467b3c743c
        | 9 => 0x730a9f3ca397f7b5803e4be4ba1e8a227fe1a4f3e2
        | 10 => 0x89dc40218fecaaf600754f12ef1cbb793c9c8890
        | 11 => 0x9f930f577226a929665a277e9e9819d8e81b00
        | 12 => 0xb35cfc25cf3e8ed3ddc6a1ec0c2d50e7f19d
        | 13 => 0xc49f2c6ed8f05972f7f6156c97c7f306d9
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x2678283758038ba288fbd45869565d8f4d0c9b2548d79cf98d051ab7140
        | 1 => 0x676ede4f6fc1fa6fbbece87cb93c24dccbb49eb3ac31f19b49dedae8d
        | 2 => 0xdaeb2724786195f917cfd20e03e515757b251406c80308f4927c185
        | 3 => 0x18dc519d3a3c0446ab9520ba49b2202c6222e19bddd5401cd1bff6
        | 4 => 0x28863735ea9bc3f6e13209dfa6fa8c3cde302efc4c464ce6fe85
        | 5 => 0x3ca5b6b84407f5149591f255fb0fc2cd21f4399f798982fa3d
        | 6 => 0x54a739886021a686b0e48d7822c3739a706875ffb8155f75
        | 7 => 0x6f8d5128766eaa13a8c94ab3cdceb4a34f8e338e2b2103
        | 8 => 0x8c191e8c826d21592a5d542330a8b7076ee8c22ea743
        | 9 => 0xa8f5abe76d1172fbd497d71ca9a3e6ce5f32378f56
        | 10 => 0xc4df0d71e417c31055923336d7eb51f18bcf7cf3
        | 11 => 0xdebee14b5143a4b6e62cd65ac8f06e889186c4
        | 12 => 0xf5bc3e5d98e8cdfc110525dcd54b32701347
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x6f145fdd4174e64d51bf8a3f4ed0e94c39fac1d06b71042e84089b4497c
        | 1 => 0xf1fba6786c7baf544a4f5ec67bfc0e3f41170be5cc0bde43c0e6e7048
        | 2 => 0x1be07649cd05b2a357a6a73fdaa407d24515fb99e7eb059200264d77
        | 3 => 0x2de51dd550311e851f77d60b8de4caaa01ec7038e640c2e21230e1
        | 4 => 0x4568659e5c32f4470517fc74bdcebd2caee254af41c9df9ba4ce
        | 5 => 0x61f929473473bfae0e898b03db2969440a9402ad355769b442
        | 6 => 0x8294b021b36f50059624f806d4e0e8f7898fc531e8aa7207
        | 7 => 0xa5d5fe4f1efd149440b0810ac7c779a77250b31188a82c
        | 8 => 0xca274d76ca1bd9b2cd450987c92217f5348201d735bb
        | 9 => 0xedf1fee3e8868f5f6f3108cc42e25e39c021333e0b
        | 10 => 0x10fc62038a67f4bf97a9a8b5a4189ef1a816db5e6
        | 11 => 0x12e74c010720effec87118217905d6305d05f38
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xf7fe8669b3e96959f80cc27582615ad733d31fb350277362c383444c9ab
        | 1 => 0x1dae5e91f324f2c1de126080cd53d68055f12c594e37db7068f636d0e7
        | 2 => 0x32068239486823be66e74f595d81556a04f43d937cf474b940fd15a4
        | 3 => 0x4d05d259eb7de40853081034ab45edd502cfb8fe0ee1f6eb29c09d
        | 4 => 0x6e83e79099364873ddb79855140c8da2fc826ffe3d489cf925c9
        | 5 => 0x9593a77bd91d82d6e9880a96c8a4e03a03879c2593404b2bd7
        | 6 => 0xc0b3e767a45969ad82aef22270d54b7627e6c39aae95439b
        | 7 => 0xee0ba9dd7a868df3be10d6123fe96c30a10b5c214c4a96
        | 8 => 0x11ba4c017bd35533a9f2c973de5563649246eb011c61e
        | 9 => 0x147a02cc692316adea1fe90931da6eec1e512f909d4
        | 10 => 0x1705df960fa38b293e83841901bea8a487d58be4b
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1e353fe7d27d98d63d239727847f5bf242e3189e781a89c298b717390eaa
        | 1 => 0x34dd7def25ebb03cdb8976542f49cc0e3b0db03dba4b9ed9d0625ed265
        | 2 => 0x537cb08bcaaeebb298cebd1a42792f808c065100fba7a17ea74de5ff
        | 3 => 0x7a3eb27f0e8a81dd04211f084f8b10529742907d1b1376493e5984
        | 4 => 0xa87a0bbfbcb94371c6cd94703034c5bccd8b70c61e9504087ab6
        | 5 => 0xdcac2800efcc4621dfacee6c487cd01dbf71fd303ad34f7ae0
        | 6 => 0x114bfa52b837da40777d37bfc7a6e47ad141f1939d64ed735
        | 7 => 0x14e568d98376cde462d3ba1728d398aee6e5014af44ea32
        | 8 => 0x1870e488649c57d59aed91513e1c22ec90e620a2923c5
        | 9 => 0x1bcb81cf1c0aeb77578ead43778d1ac21e1d7620974
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x3622db39875d03914386d44f4e14560a89fcbb7cd99e1af4d7b4831ed78b
        | 1 => 0x58865024a81b2fee088a2c9cb8dbabbebc894ecacc19edbed77a9f4666
        | 2 => 0x84e7c4d7cb9fea79422faeeafcc84630ac87e90e12b793dd54770d75
        | 3 => 0xbafbe14120d83d4e91d65eee4d186d7d773ea37dce87083b47ce46
        | 4 => 0xf9726792e2c2ccd6cd65f33210689cd9b0cd7dc6d286f303604f
        | 5 => 0x13e126664d5c866b3545c19a8cc9c851b40ca29d0ca5a69038c
        | 6 => 0x186171fe68eb17c54612b41cbe54d4f9dcd1fb37aa95a2dea
        | 7 => 0x1ce895e8a69a975db11d0646b874d72f0a57f918e9e8a79
        | 8 => 0x2148cb4dc718afc099fd3a1cdaf2257f32aced183e226
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5ba04e311d69fa952b611838cb53452d96b2e447fcba5110582d2e0e187a
        | 1 => 0x8e001445f0006ebc995be6693f73c8bfd420718c0796de6484de733afb
        | 2 => 0xcc9d63106bb089a11e2bc16392196478fed6fd6dbc29d06d92bd6e5e
        | 3 => 0x11685c8f8202c948e961cbd6db13ed6b3bcee31c979772500992204
        | 4 => 0x16993ae4778dcd8d7dc5b80fe1f653bd6ceeababa20849e30c54d
        | 5 => 0x1c2af939d5e68f34a07a8ce94ebb6bf0333fc9028c825f63a83
        | 6 => 0x21e4557eb621ee51f1f7d12b6e890ac894b114ca5fd00c9ca
        | 7 => 0x278ada0f7278903973d1f68d52d02dee55c9ab01cdf9881
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf15_32 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad15_32 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf15_32 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf15_32 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf15_32 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf15_32 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf15_32 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf15_32 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf15_32 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf15_32 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf15_32 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf15_32 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf15_32 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf15_32 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf15_32 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf15_32 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf15_32 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf15_32 8 15 16
def radBank15_32 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad15_32 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank15_32.get ((j * 9 + k) * 32 + m) else 0
def quota15_32 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,9625,45312111), (1,43472743,634369554), (2,137803811,211456518), (3,26,93)]
 | 1 => [(0,9625,45312111), (1,43472743,634369554), (2,137803811,211456518), (3,26,93)]
 | 2 => [(0,9625,45312111), (1,43472743,634369554), (2,137803811,211456518), (3,26,93)]
 | 3 => [(0,9625,45312111), (1,43472743,634369554), (2,137803811,211456518), (3,26,93)]
 | 4 => [(0,199375,90624222), (1,2999571761,6343695540), (2,2754481,5247060)]
 | 5 => [(0,199375,90624222), (1,2999571761,6343695540), (2,2754481,5247060)]
 | 6 => [(0,5287270,135936333), (1,800532323,951554331), (2,26,217)]
 | 7 => [(0,5287270,135936333), (1,800532323,951554331), (2,26,217)]
 | 8 => [(0,1791269914,6479631873), (1,4688361959,6479631873)]
 | 9 => [(0,1791269914,6479631873), (1,4688361959,6479631873)]
 | 10 => [(0,9374606,16078491), (1,6703885,16078491)]
 | 11 => [(0,9374606,16078491), (1,6703885,16078491)]
 | 12 => [(0,74,93), (1,19,93)]
 | 13 => [(0,74,93), (1,19,93)]
 | 14 => [(0,14,15), (1,1,15)]
 | 15 => [(0,14,15), (1,1,15)]
 | _ => [(0, 1, 1)]
def scalar0_15_32 : ℕ → ℕ
 | 9 => 0x16c4141a145928d613e9586c0545a4799fd06
 | 10 => 0x2517cff35c892eda32f182d78a7ba8bac6c6a
 | 11 => 0x3ab3c3a21f624efd42fda056b41e113e24257
 | 12 => 0x5abbe5d9837bdd6664d24e54f51b7b1a63de1
 | 13 => 0x89888ea34720f2439b95a5960673158628f06
 | 14 => 0xcd135f3443b08a15c33c3ecb2620655de6cd3
 | 15 => 0x12d88548c44edd11c2e52cc7ab532e54789afa
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_15_32 : PairBank := eval%
 buildGuardBank 15 9 stateBankCell gBankQ15 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_15_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_15_32 : PairBank := eval%
 buildStepBankFast 15 32 9 15 rad15_32 quota15_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_15_32
def bankAt15_32 : ℕ → PairBank
 | 0 => bank0_15_32 | 1 => bank1_15_32 | 2 => bank2_15_32 | 3 => bank3_15_32
 | 4 => bank4_15_32 | 5 => bank5_15_32 | 6 => bank6_15_32 | 7 => bank7_15_32
 | 8 => bank8_15_32 | 9 => bank9_15_32 | 10 => bank10_15_32 | _ => bank11_15_32
noncomputable section
def V15_32 : ChainDetailed.Page := pageOf 15 9 bankAt15_32
def Oe15_32 : ExactOffers := exactOffersOf 15 32 rad15_32 quota15_32 sharedEBank
def O15_32 : Offers := offersOf 15 32 rad15_32 quota15_32 sharedEBank
def G15_32 : Mix.State → ℕ → ℚ := guardOf 15 gBankQ15
end
end Uniform2754.ChainDetailed.Product.Cell15_32
